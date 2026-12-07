// Fourth-order forward symplectic (force-gradient) integration on the production solid-harmonic FMM and classic
// particle-cell Barnes-Hut (BH) tree, with trees rebuilt at every force evaluation (plus a frozen-list BH diagnostic):
//   order      global velocity error at T against a direct-summation reference, versus step size
//   cauchy     Cauchy self-convergence ||v_h(T) - v_{h/2}(T)|| / ||v_{h/2}(T)|| as h -> 0
//   frozen_bh  frozen particle-cell BH list against its own RK4 ODE flow (curl defect & BCH commutator check)
//   energy     long-run energy error (exact direct-summation energy), versus time
//   cost       wall time per step of full-order and mixed-order (p_grad = p/2) analytic gradient vs shifted kick
// Kick variants:
//   grad       fixed box centres, analytic two-pass gradient at p_grad = p
//   grad_half  fixed box centres, mixed-order analytic gradient at p_grad = max(2, p/2)
//   com        cell centres of mass, analytic gradient formula
//   shift      fixed box centres, gradient replaced by a(x + h^2/24 a)  (Omelyan 2006; Mukherjee et al. 2023)
//   nograd     fixed box centres, no gradient term                      (c = 0)
//   bh         classic particle-cell Barnes-Hut (s/d < theta, CoM monopole + acceleration-dipole tidal walk)
//   direct     direct summation with the shifted evaluation             (no FMM error; time-stepping error only)
//
// usage: fsi_fmm order|cauchy|frozen_bh|energy|cost [key=value ...]   keys: N p pgrad theta nleaf eps T steps h seed every

#include "constants.h"
#include "fmm.h"
#include <Kokkos_Core.hpp>
#include <algorithm>
#include <chrono>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <map>
#include <random>
#include <string>
#include <vector>

using View = Kokkos::View<double*>;

struct System {
    int N = 0;
    View x, y, z, m, vx, vy, vz;
};

struct Cfg {
    int N = 512, p = 6, pgrad = -1, nleaf = 16, steps = 2000, every = 20;
    double theta = 0.5, eps = 0.02, T = 0.25, h = 0.01;
    uint64_t seed = 42;
};

// Plummer sphere in N-body units (G = M = 1, scale radius 1), equal masses, isotropic velocities (Aarseth, Henon &
// Wielen 1974 rejection sampling), truncated at r = 10; centre-of-mass position and velocity removed.
static System make_plummer(const Cfg& c) {
    System s;
    s.N = c.N;
    s.x = View("x", c.N); s.y = View("y", c.N); s.z = View("z", c.N); s.m = View("m", c.N);
    s.vx = View("vx", c.N); s.vy = View("vy", c.N); s.vz = View("vz", c.N);
    std::mt19937_64 rng(c.seed);
    std::uniform_real_distribution<double> U(0.0, 1.0);
    auto dir = [&](double r, double& a, double& b, double& d) {
        const double ct = 2 * U(rng) - 1, ph = 2 * M_PI * U(rng), st = std::sqrt(1 - ct * ct);
        a = r * st * std::cos(ph); b = r * st * std::sin(ph); d = r * ct;
    };
    double cm[6] = {0, 0, 0, 0, 0, 0};
    for (int i = 0; i < c.N; i++) {
        double r;
        do { r = 1.0 / std::sqrt(std::pow(U(rng), -2.0 / 3.0) - 1.0); } while (r > 10.0);
        double q, g;
        do { q = U(rng); g = 0.1 * U(rng); } while (g > q * q * std::pow(1 - q * q, 3.5));
        const double v = q * std::sqrt(2.0) * std::pow(1 + r * r, -0.25);
        dir(r, s.x(i), s.y(i), s.z(i));
        dir(v, s.vx(i), s.vy(i), s.vz(i));
        s.m(i) = 1.0 / c.N;
        cm[0] += s.x(i); cm[1] += s.y(i); cm[2] += s.z(i); cm[3] += s.vx(i); cm[4] += s.vy(i); cm[5] += s.vz(i);
    }
    for (int i = 0; i < c.N; i++) {
        s.x(i) -= cm[0] / c.N; s.y(i) -= cm[1] / c.N; s.z(i) -= cm[2] / c.N;
        s.vx(i) -= cm[3] / c.N; s.vy(i) -= cm[4] / c.N; s.vz(i) -= cm[5] / c.N;
    }
    return s;
}

static System copy(const System& a) {
    System s;
    s.N = a.N;
    auto dup = [](const View& v) { View w("c", v.extent(0)); Kokkos::deep_copy(w, v); return w; };
    s.x = dup(a.x); s.y = dup(a.y); s.z = dup(a.z); s.m = dup(a.m); s.vx = dup(a.vx); s.vy = dup(a.vy); s.vz = dup(a.vz);
    return s;
}

// Classic particle-cell Barnes-Hut octree (s / d < theta around cell CoM, exact cubic-spline P2P at leaves + inside
// 2.8 eps softening support, plus cell acceleration monopole & dipole for the one-way BH FSI gradient walk).
struct BHCell {
    double cx = 0, cy = 0, cz = 0, half = 0;
    double comx = 0, comy = 0, comz = 0, M = 0;
    double ax = 0, ay = 0, az = 0;
    double D[9] = {};
    int child[8] = {-1, -1, -1, -1, -1, -1, -1, -1};
    std::vector<int> pts;
    bool is_leaf = true;
};

struct ClassicBH {
    std::vector<BHCell> cells;
    std::vector<std::vector<int>> far_cells, near_pts;
    int n_leaf_max = 16;
    double theta = 0.5, h_soft = 0.056;
    Softening soft{};

    void build_tree_and_lists(const View& x, const View& y, const View& z, const View& m) {
        const int N = (int)x.extent(0);
        cells.clear();
        double lo[3] = {1e30, 1e30, 1e30}, hi[3] = {-1e30, -1e30, -1e30};
        for (int i = 0; i < N; i++) {
            lo[0] = std::min(lo[0], x(i)); hi[0] = std::max(hi[0], x(i));
            lo[1] = std::min(lo[1], y(i)); hi[1] = std::max(hi[1], y(i));
            lo[2] = std::min(lo[2], z(i)); hi[2] = std::max(hi[2], z(i));
        }
        const double span = std::max({hi[0] - lo[0], hi[1] - lo[1], hi[2] - lo[2]}) * 1.01 + 1e-12;
        BHCell root;
        root.cx = 0.5 * (lo[0] + hi[0]); root.cy = 0.5 * (lo[1] + hi[1]); root.cz = 0.5 * (lo[2] + hi[2]);
        root.half = 0.5 * span;
        root.pts.resize(N);
        for (int i = 0; i < N; i++) root.pts[i] = i;
        cells.push_back(std::move(root));
        subdivide(0, x, y, z, 0);
        update_moments(0, x, y, z, m);

        far_cells.assign(N, {});
        near_pts.assign(N, {});
        for (int i = 0; i < N; i++) {
            std::vector<int> stk = {0};
            while (!stk.empty()) {
                const int cid = stk.back(); stk.pop_back();
                const BHCell& c = cells[cid];
                const double dx = c.comx - x(i), dy = c.comy - y(i), dz = c.comz - z(i);
                const double d = std::sqrt(dx * dx + dy * dy + dz * dz);
                const double s = 2.0 * c.half;
                const bool inside = (std::abs(x(i) - c.cx) <= c.half &&
                                     std::abs(y(i) - c.cy) <= c.half &&
                                     std::abs(z(i) - c.cz) <= c.half);
                if (!inside && s < theta * d && (d - 1.7320508 * c.half) > h_soft) {
                    far_cells[i].push_back(cid);
                } else if (c.is_leaf) {
                    for (int j : c.pts) if (j != i) near_pts[i].push_back(j);
                } else {
                    for (int oct = 0; oct < 8; oct++) if (c.child[oct] >= 0) stk.push_back(c.child[oct]);
                }
            }
        }
    }

    void subdivide(int cid, const View& x, const View& y, const View& z, int depth) {
        if ((int)cells[cid].pts.size() <= n_leaf_max || depth >= 24) { cells[cid].is_leaf = true; return; }
        cells[cid].is_leaf = false;
        const double cx = cells[cid].cx, cy = cells[cid].cy, cz = cells[cid].cz, h2 = 0.5 * cells[cid].half;
        std::vector<int> b[8];
        for (int idx : cells[cid].pts) {
            const int oct = (x(idx) >= cx ? 1 : 0) | (y(idx) >= cy ? 2 : 0) | (z(idx) >= cz ? 4 : 0);
            b[oct].push_back(idx);
        }
        for (int oct = 0; oct < 8; oct++) {
            if (b[oct].empty()) continue;
            const int ch = (int)cells.size();
            cells[cid].child[oct] = ch;
            BHCell c;
            c.cx = cx + ((oct & 1) ? h2 : -h2);
            c.cy = cy + ((oct & 2) ? h2 : -h2);
            c.cz = cz + ((oct & 4) ? h2 : -h2);
            c.half = h2;
            c.pts = std::move(b[oct]);
            cells.push_back(std::move(c));
            subdivide(ch, x, y, z, depth + 1);
        }
    }

    void update_moments(int cid, const View& x, const View& y, const View& z, const View& m) {
        if (!cells[cid].is_leaf)
            for (int oct = 0; oct < 8; oct++)
                if (cells[cid].child[oct] >= 0) update_moments(cells[cid].child[oct], x, y, z, m);
        double M = 0, sx = 0, sy = 0, sz = 0;
        for (int i : cells[cid].pts) { M += m(i); sx += m(i) * x(i); sy += m(i) * y(i); sz += m(i) * z(i); }
        cells[cid].M = M;
        cells[cid].comx = sx / M; cells[cid].comy = sy / M; cells[cid].comz = sz / M;
    }

    void eval_acc_from_lists(const View& x, const View& y, const View& z, const View& m,
                             View& ax, View& ay, View& az) {
        const int N = (int)x.extent(0);
        update_moments(0, x, y, z, m);
        const Softening sf = soft;
        for (int i = 0; i < N; i++) {
            double fx = 0, fy = 0, fz = 0;
            for (int j : near_pts[i]) {
                const double rx = x(j) - x(i), ry = y(j) - y(i), rz = z(j) - z(i);
                double g, k;
                sf.spline_gk(rx * rx + ry * ry + rz * rz, g, k);
                fx += m(j) * g * rx; fy += m(j) * g * ry; fz += m(j) * g * rz;
            }
            for (int cid : far_cells[i]) {
                const BHCell& c = cells[cid];
                const double rx = c.comx - x(i), ry = c.comy - y(i), rz = c.comz - z(i);
                const double r2 = rx * rx + ry * ry + rz * rz;
                const double ir3 = 1.0 / (r2 * std::sqrt(r2));
                fx += c.M * ir3 * rx; fy += c.M * ir3 * ry; fz += c.M * ir3 * rz;
            }
            ax(i) = fx; ay(i) = fy; az(i) = fz;
        }
    }

    void eval_grad_walk_from_lists(const View& x, const View& y, const View& z, const View& m,
                                   const View& ax, const View& ay, const View& az,
                                   double coeff, View& gx, View& gy, View& gz) {
        const int N = (int)x.extent(0);
        for (auto& c : cells) {
            double sax = 0, say = 0, saz = 0;
            for (int i : c.pts) { sax += m(i) * ax(i); say += m(i) * ay(i); saz += m(i) * az(i); }
            c.ax = sax / c.M; c.ay = say / c.M; c.az = saz / c.M;
            for (int q = 0; q < 9; q++) c.D[q] = 0.0;
            for (int i : c.pts) {
                const double r[3] = {x(i) - c.comx, y(i) - c.comy, z(i) - c.comz};
                const double da[3] = {ax(i) - c.ax, ay(i) - c.ay, az(i) - c.az};
                for (int a = 0; a < 3; a++)
                    for (int b = 0; b < 3; b++) c.D[3 * a + b] += m(i) * r[a] * da[b];
            }
        }
        const Softening sf = soft;
        for (int i = 0; i < N; i++) {
            double bx = 0, by = 0, bz = 0;
            for (int j : near_pts[i]) {
                const double rx = x(j) - x(i), ry = y(j) - y(i), rz = z(j) - z(i);
                const double dax = ax(j) - ax(i), day = ay(j) - ay(i), daz = az(j) - az(i);
                double g, k;
                sf.spline_gk(rx * rx + ry * ry + rz * rz, g, k);
                const double rda = rx * dax + ry * day + rz * daz;
                bx += m(j) * (g * dax + k * rda * rx);
                by += m(j) * (g * day + k * rda * ry);
                bz += m(j) * (g * daz + k * rda * rz);
            }
            for (int cid : far_cells[i]) {
                const BHCell& c = cells[cid];
                const double rx = c.comx - x(i), ry = c.comy - y(i), rz = c.comz - z(i);
                const double dax = c.ax - ax(i), day = c.ay - ay(i), daz = c.az - az(i);
                const double r2 = rx * rx + ry * ry + rz * rz;
                const double ir = 1.0 / std::sqrt(r2), ir3 = ir * ir * ir, ir5 = ir3 * ir * ir, ir7 = ir5 * ir * ir;
                const double rda = rx * dax + ry * day + rz * daz;
                bx += c.M * (ir3 * dax - 3.0 * ir5 * rda * rx);
                by += c.M * (ir3 * day - 3.0 * ir5 * rda * ry);
                bz += c.M * (ir3 * daz - 3.0 * ir5 * rda * rz);
                const double rv[3] = {rx, ry, rz};
                double Dr[3] = {0, 0, 0}, DTr[3] = {0, 0, 0}, trD = c.D[0] + c.D[4] + c.D[8], rDr = 0;
                for (int a = 0; a < 3; a++) {
                    for (int b = 0; b < 3; b++) {
                        Dr[a]  += c.D[3 * a + b] * rv[b];
                        DTr[a] += c.D[3 * b + a] * rv[b];
                    }
                    rDr += rv[a] * Dr[a];
                }
                bx -= 3.0 * ir5 * (Dr[0] + DTr[0] + trD * rv[0]) - 15.0 * ir7 * rDr * rv[0];
                by -= 3.0 * ir5 * (Dr[1] + DTr[1] + trD * rv[1]) - 15.0 * ir7 * rDr * rv[1];
                bz -= 3.0 * ir5 * (Dr[2] + DTr[2] + trD * rv[2]) - 15.0 * ir7 * rDr * rv[2];
            }
            gx(i) = coeff * bx; gy(i) = coeff * by; gz(i) = coeff * bz;
        }
    }
};

// Force evaluations. The softening is the cubic spline with support 2.8 eps: exactly Newtonian outside it, so the
// FMM far field needs no correction once min_far_sep covers the support.
struct Forces {
    Cfg c;
    FmmParams prm;
    Softening soft{};
    ClassicBH bh;
    Kokkos::View<int*> nosid;
    View ax, ay, az, gx, gy, gz, sx, sy, sz;
    long n_eval = 0;

    explicit Forces(const Cfg& cfg) : c(cfg) {
        prm.p = c.p; prm.p_grad = c.pgrad; prm.theta = c.theta; prm.n_leaf = c.nleaf; prm.G = 1.0;
        prm.kernel = 2; prm.eps = c.eps; prm.min_far_sep = 2.8 * c.eps;
        soft.spline = 1; soft.h = 2.8 * c.eps;
        bh.theta = c.theta; bh.n_leaf_max = c.nleaf; bh.h_soft = 2.8 * c.eps; bh.soft = soft;
        ax = View("ax", c.N); ay = View("ay", c.N); az = View("az", c.N);
        gx = View("gx", c.N); gy = View("gy", c.N); gz = View("gz", c.N);
        sx = View("sx", c.N); sy = View("sy", c.N); sz = View("sz", c.N);
    }
    void fmm_acc(const System& s, bool com, View x, View y, View z) {
        prm.geometric_centers = !com;
        fmm_accelerations(x, y, z, s.m, nosid, 0, s.N, prm, ax, ay, az);
        n_eval++;
    }
    void fmm_acc_grad(const System& s, bool com, double coeff, int p_grad_override = -2) {
        prm.geometric_centers = !com;
        const int old_pg = prm.p_grad;
        if (p_grad_override != -2) prm.p_grad = p_grad_override;
        fmm_accelerations_and_gradient(s.x, s.y, s.z, s.m, nosid, 0, s.N, prm, coeff, ax, ay, az, gx, gy, gz);
        prm.p_grad = old_pg;
        n_eval += 2;
    }
    void bh_acc(const System& s, View x, View y, View z) {
        bh.build_tree_and_lists(x, y, z, s.m);
        bh.eval_acc_from_lists(x, y, z, s.m, ax, ay, az);
        n_eval++;
    }
    void bh_acc_grad(const System& s, double coeff) {
        bh.build_tree_and_lists(s.x, s.y, s.z, s.m);
        bh.eval_acc_from_lists(s.x, s.y, s.z, s.m, ax, ay, az);
        bh.eval_grad_walk_from_lists(s.x, s.y, s.z, s.m, ax, ay, az, coeff, gx, gy, gz);
        n_eval += 2;
    }
    void direct_acc(const System& s, View x, View y, View z) {
        const int N = s.N;
        auto m = s.m; auto a0 = ax, a1 = ay, a2 = az; const Softening sf = soft;
        Kokkos::parallel_for("direct_acc", N, KOKKOS_LAMBDA(int i) {
            double fx = 0, fy = 0, fz = 0;
            for (int j = 0; j < N; j++) {
                if (j == i) continue;
                const double rx = x(j) - x(i), ry = y(j) - y(i), rz = z(j) - z(i);
                double g, k;
                sf.spline_gk(rx * rx + ry * ry + rz * rz, g, k);
                fx += m(j) * g * rx; fy += m(j) * g * ry; fz += m(j) * g * rz;
            }
            a0(i) = fx; a1(i) = fy; a2(i) = fz;
        });
    }
    double energy(const System& s) {
        const int N = s.N;
        auto x = s.x, y = s.y, z = s.z, m = s.m, vx = s.vx, vy = s.vy, vz = s.vz; const Softening sf = soft;
        double E = 0;
        Kokkos::parallel_reduce("energy", N, KOKKOS_LAMBDA(int i, double& e) {
            double u = 0;
            for (int j = 0; j < N; j++) {
                if (j == i) continue;
                const double rx = x(j) - x(i), ry = y(j) - y(i), rz = z(j) - z(i);
                u -= m(j) * sf.spline_w(rx * rx + ry * ry + rz * rz);
            }
            e += 0.5 * m(i) * (vx(i) * vx(i) + vy(i) * vy(i) + vz(i) * vz(i)) + 0.5 * m(i) * u;
        }, E);
        return E;
    }
};

static void kick(System& s, double w, const View& ax, const View& ay, const View& az) {
    auto vx = s.vx, vy = s.vy, vz = s.vz;
    Kokkos::parallel_for("kick", s.N, KOKKOS_LAMBDA(int i) { vx(i) += w * ax(i); vy(i) += w * ay(i); vz(i) += w * az(i); });
}
static void drift(System& s, double w) {
    auto x = s.x, y = s.y, z = s.z, vx = s.vx, vy = s.vy, vz = s.vz;
    Kokkos::parallel_for("drift", s.N, KOKKOS_LAMBDA(int i) { x(i) += w * vx(i); y(i) += w * vy(i); z(i) += w * vz(i); });
}

// One step: kick h/6, drift h/2, modified kick 2h/3, drift h/2, kick h/6.
static void step(System& s, Forces& F, const std::string& mode, double h) {
    const bool com = mode == "com", direct = mode == "direct", is_bh = mode == "bh";
    auto acc = [&](View x, View y, View z) {
        if (direct) F.direct_acc(s, x, y, z);
        else if (is_bh) F.bh_acc(s, x, y, z);
        else F.fmm_acc(s, com, x, y, z);
    };
    acc(s.x, s.y, s.z);
    kick(s, h / 6, F.ax, F.ay, F.az);
    drift(s, h / 2);
    if (mode == "grad" || mode == "com") {
        F.fmm_acc_grad(s, com, h * h / 24, -1);
        kick(s, 2 * h / 3, F.ax, F.ay, F.az);
        kick(s, 2 * h / 3, F.gx, F.gy, F.gz);
    } else if (mode == "grad_half") {
        F.fmm_acc_grad(s, false, h * h / 24, std::max(2, F.c.p / 2));
        kick(s, 2 * h / 3, F.ax, F.ay, F.az);
        kick(s, 2 * h / 3, F.gx, F.gy, F.gz);
    } else if (mode == "bh") {
        F.bh_acc_grad(s, h * h / 24);
        kick(s, 2 * h / 3, F.ax, F.ay, F.az);
        kick(s, 2 * h / 3, F.gx, F.gy, F.gz);
    } else if (mode == "nograd") {
        acc(s.x, s.y, s.z);
        kick(s, 2 * h / 3, F.ax, F.ay, F.az);
    } else {   // shift, direct
        acc(s.x, s.y, s.z);
        const double t = h * h / 24;
        auto x = s.x, y = s.y, z = s.z, sx = F.sx, sy = F.sy, sz = F.sz, ax = F.ax, ay = F.ay, az = F.az;
        Kokkos::parallel_for("shift", s.N, KOKKOS_LAMBDA(int i) {
            sx(i) = x(i) + t * ax(i); sy(i) = y(i) + t * ay(i); sz(i) = z(i) + t * az(i);
        });
        acc(F.sx, F.sy, F.sz);
        kick(s, 2 * h / 3, F.ax, F.ay, F.az);
    }
    drift(s, h / 2);
    acc(s.x, s.y, s.z);
    kick(s, h / 6, F.ax, F.ay, F.az);
}

static double vel_err(const System& a, const System& b) {
    double num = 0, den = 0;
    for (int i = 0; i < a.N; i++) {
        num += std::pow(a.vx(i) - b.vx(i), 2) + std::pow(a.vy(i) - b.vy(i), 2) + std::pow(a.vz(i) - b.vz(i), 2);
        den += b.vx(i) * b.vx(i) + b.vy(i) * b.vy(i) + b.vz(i) * b.vz(i);
    }
    return std::sqrt(num / den);
}

static double momentum(const System& s) {
    double p[3] = {0, 0, 0};
    for (int i = 0; i < s.N; i++) { p[0] += s.m(i) * s.vx(i); p[1] += s.m(i) * s.vy(i); p[2] += s.m(i) * s.vz(i); }
    return std::sqrt(p[0] * p[0] + p[1] * p[1] + p[2] * p[2]);
}

static void run_order(const Cfg& c) {
    const System s0 = make_plummer(c);
    Forces F(c);
    const std::vector<int> ns = {2, 4, 8, 16, 32, 64, 128};
    System ref = copy(s0);
    const int nref = 4 * ns.back();
    for (int k = 0; k < nref; k++) step(ref, F, "direct", c.T / nref);
    std::printf("# order: N=%d p=%d pgrad_half=%d theta=%g nleaf=%d eps=%g T=%g; relative velocity error vs direct reference (%d steps)\n",
                c.N, c.p, std::max(2, c.p / 2), c.theta, c.nleaf, c.eps, c.T, nref);
    std::printf("# %10s %12s %12s %12s %12s %12s %12s %12s\n", "h", "direct", "grad", "com", "shift", "nograd", "grad_half", "bh");
    for (int n : ns) {
        std::printf("  %10.3e", c.T / n);
        for (const char* mode : {"direct", "grad", "com", "shift", "nograd", "grad_half", "bh"}) {
            System s = copy(s0);
            for (int k = 0; k < n; k++) step(s, F, mode, c.T / n);
            std::printf(" %12.4e", vel_err(s, ref));
        }
        std::printf("\n");
        std::fflush(stdout);
    }
}

static void run_cauchy(const Cfg& c) {
    const System s0 = make_plummer(c);
    Forces F(c);
    const std::vector<int> ns = {2, 4, 8, 16, 32, 64, 128};
    const std::vector<const char*> modes = {"direct", "grad", "grad_half", "shift", "bh"};
    std::printf("# cauchy: N=%d p=%d pgrad_half=%d theta=%g nleaf=%d eps=%g T=%g; ||v_h(T) - v_{h/2}(T)|| / ||v_{h/2}(T)||\n",
                c.N, c.p, std::max(2, c.p / 2), c.theta, c.nleaf, c.eps, c.T);
    std::printf("# %10s", "h");
    for (const char* mode : modes) std::printf(" %12s", mode);
    std::printf("\n");

    std::vector<System> cur;
    for (const char* mode : modes) {
        System s = copy(s0);
        for (int k = 0; k < ns[0]; k++) step(s, F, mode, c.T / ns[0]);
        cur.push_back(std::move(s));
    }
    for (int n : ns) {
        const int n2 = 2 * n;
        std::printf("  %10.3e", c.T / n);
        for (size_t q = 0; q < modes.size(); q++) {
            System nxt = copy(s0);
            for (int k = 0; k < n2; k++) step(nxt, F, modes[q], c.T / n2);
            std::printf(" %12.4e", vel_err(cur[q], nxt));
            cur[q] = std::move(nxt);
        }
        std::printf("\n");
        std::fflush(stdout);
    }
}

// Frozen particle-cell BH interaction list integrated against its OWN exact RK4 ODE flow!
// Isolates pure BCH commutator & non-conservative curl failure from dynamic MAC boundary crossings.
static void run_frozen_bh(const Cfg& c) {
    const System s0 = make_plummer(c);
    const int N = c.N;
    ClassicBH bh;
    bh.theta = c.theta; bh.n_leaf_max = c.nleaf; bh.h_soft = 2.8 * c.eps;
    bh.soft.spline = 1; bh.soft.h = 2.8 * c.eps;
    bh.build_tree_and_lists(s0.x, s0.y, s0.z, s0.m);

    // Measure Jacobian curl defect ||M J_a - (M J_a)^T||_F / ||M J_a||_F on the frozen BH field
    const double fd = 1e-7;
    std::vector<double> J(9 * N * N, 0.0);
    System sp = copy(s0);
    View apx("apx", N), apy("apy", N), apz("apz", N), amx("amx", N), amy("amy", N), amz("amz", N);
    for (int j = 0; j < N; j++) {
        for (int b = 0; b < 3; b++) {
            View& coord = (b == 0 ? sp.x : (b == 1 ? sp.y : sp.z));
            const double orig = coord(j);
            coord(j) = orig + fd; bh.eval_acc_from_lists(sp.x, sp.y, sp.z, sp.m, apx, apy, apz);
            coord(j) = orig - fd; bh.eval_acc_from_lists(sp.x, sp.y, sp.z, sp.m, amx, amy, amz);
            coord(j) = orig;
            for (int i = 0; i < N; i++) {
                J[(3 * i + 0) * (3 * N) + (3 * j + b)] = sp.m(i) * (apx(i) - amx(i)) / (2 * fd);
                J[(3 * i + 1) * (3 * N) + (3 * j + b)] = sp.m(i) * (apy(i) - amy(i)) / (2 * fd);
                J[(3 * i + 2) * (3 * N) + (3 * j + b)] = sp.m(i) * (apz(i) - amz(i)) / (2 * fd);
            }
        }
    }
    double asym2 = 0, norm2 = 0;
    for (int r = 0; r < 3 * N; r++) {
        for (int col = 0; col < 3 * N; col++) {
            norm2 += J[r * 3 * N + col] * J[r * 3 * N + col];
            const double d = J[r * 3 * N + col] - J[col * 3 * N + r];
            asym2 += d * d;
        }
    }
    std::printf("# frozen_bh: N=%d theta=%g nleaf=%d eps=%g T=%g; curl_defect ||MJ-(MJ)^T||_F/||MJ||_F = %.4e\n",
                N, c.theta, c.nleaf, c.eps, c.T, std::sqrt(asym2 / norm2));

    // Reference RK4 flow of the frozen BH vector field at 8192 steps
    System ref = copy(s0);
    {
        const int n_rk = 8192;
        const double hr = c.T / n_rk;
        View ax1("ax1", N), ay1("ay1", N), az1("az1", N), ax2("ax2", N), ay2("ay2", N), az2("az2", N);
        View ax3("ax3", N), ay3("ay3", N), az3("az3", N), ax4("ax4", N), ay4("ay4", N), az4("az4", N);
        View tx("tx", N), ty("ty", N), tz("tz", N);
        for (int st = 0; st < n_rk; st++) {
            bh.eval_acc_from_lists(ref.x, ref.y, ref.z, ref.m, ax1, ay1, az1);
            for (int i = 0; i < N; i++) { tx(i) = ref.x(i) + 0.5 * hr * ref.vx(i); ty(i) = ref.y(i) + 0.5 * hr * ref.vy(i); tz(i) = ref.z(i) + 0.5 * hr * ref.vz(i); }
            bh.eval_acc_from_lists(tx, ty, tz, ref.m, ax2, ay2, az2);
            for (int i = 0; i < N; i++) {
                tx(i) = ref.x(i) + 0.5 * hr * (ref.vx(i) + 0.5 * hr * ax1(i));
                ty(i) = ref.y(i) + 0.5 * hr * (ref.vy(i) + 0.5 * hr * ay1(i));
                tz(i) = ref.z(i) + 0.5 * hr * (ref.vz(i) + 0.5 * hr * az1(i));
            }
            bh.eval_acc_from_lists(tx, ty, tz, ref.m, ax3, ay3, az3);
            for (int i = 0; i < N; i++) {
                tx(i) = ref.x(i) + hr * (ref.vx(i) + 0.5 * hr * ax2(i));
                ty(i) = ref.y(i) + hr * (ref.vy(i) + 0.5 * hr * ay2(i));
                tz(i) = ref.z(i) + hr * (ref.vz(i) + 0.5 * hr * az2(i));
            }
            bh.eval_acc_from_lists(tx, ty, tz, ref.m, ax4, ay4, az4);
            for (int i = 0; i < N; i++) {
                const double vx1 = ref.vx(i), vx2 = vx1 + 0.5 * hr * ax1(i), vx3 = vx1 + 0.5 * hr * ax2(i), vx4 = vx1 + hr * ax3(i);
                const double vy1 = ref.vy(i), vy2 = vy1 + 0.5 * hr * ay1(i), vy3 = vy1 + 0.5 * hr * ay2(i), vy4 = vy1 + hr * ay3(i);
                const double vz1 = ref.vz(i), vz2 = vz1 + 0.5 * hr * az1(i), vz3 = vz1 + 0.5 * hr * az2(i), vz4 = vz1 + hr * az3(i);
                ref.x(i)  += (hr / 6.0) * (vx1 + 2 * vx2 + 2 * vx3 + vx4);
                ref.y(i)  += (hr / 6.0) * (vy1 + 2 * vy2 + 2 * vy3 + vy4);
                ref.z(i)  += (hr / 6.0) * (vz1 + 2 * vz2 + 2 * vz3 + vz4);
                ref.vx(i) += (hr / 6.0) * (ax1(i) + 2 * ax2(i) + 2 * ax3(i) + ax4(i));
                ref.vy(i) += (hr / 6.0) * (ay1(i) + 2 * ay2(i) + 2 * ay3(i) + ay4(i));
                ref.vz(i) += (hr / 6.0) * (az1(i) + 2 * az2(i) + 2 * az3(i) + az4(i));
            }
        }
    }

    std::printf("# %10s %14s %14s %14s\n", "h", "bh_walk", "chin_gradW", "dir_deriv");
    for (int ns : {2, 4, 8, 16, 32, 64, 128, 256, 512}) {
        const double h = c.T / ns;
        std::printf("  %10.3e", h);
        for (int kind = 0; kind < 3; kind++) {
            System s = copy(s0);
            View ax("ax", N), ay("ay", N), az("az", N), gx("gx", N), gy("gy", N), gz("gz", N);
            for (int st = 0; st < ns; st++) {
                bh.eval_acc_from_lists(s.x, s.y, s.z, s.m, ax, ay, az);
                kick(s, h / 6, ax, ay, az);
                drift(s, h / 2);
                bh.eval_acc_from_lists(s.x, s.y, s.z, s.m, ax, ay, az);
                const double c_g = h * h / 24.0;
                if (kind == 0) {
                    bh.eval_grad_walk_from_lists(s.x, s.y, s.z, s.m, ax, ay, az, c_g, gx, gy, gz);
                } else if (kind == 1) {
                    // Exact Chin potential gradient: c_g * m_i^{-1} grad_i(1/2 sum_j m_j |a_j|^2)
                    System q = copy(s);
                    auto W_of = [&](System& u) {
                        bh.eval_acc_from_lists(u.x, u.y, u.z, u.m, apx, apy, apz);
                        double w = 0;
                        for (int j = 0; j < N; j++) w += 0.5 * u.m(j) * (apx(j)*apx(j) + apy(j)*apy(j) + apz(j)*apz(j));
                        return w;
                    };
                    for (int i = 0; i < N; i++) {
                        double o = q.x(i); q.x(i) = o + fd; double wp = W_of(q); q.x(i) = o - fd; double wm = W_of(q); q.x(i) = o;
                        gx(i) = c_g * (wp - wm) / (2 * fd * q.m(i));
                        o = q.y(i); q.y(i) = o + fd; wp = W_of(q); q.y(i) = o - fd; wm = W_of(q); q.y(i) = o;
                        gy(i) = c_g * (wp - wm) / (2 * fd * q.m(i));
                        o = q.z(i); q.z(i) = o + fd; wp = W_of(q); q.z(i) = o - fd; wm = W_of(q); q.z(i) = o;
                        gz(i) = c_g * (wp - wm) / (2 * fd * q.m(i));
                    }
                } else {
                    // Exact directional derivative (same operator Taylor-expanded by Omelyan's shifted kick on frozen lists): c_g * (a . nabla_x) a
                    View px("px", N), py("py", N), pz("pz", N), mx("mx", N), my("my", N), mz("mz", N);
                    for (int i = 0; i < N; i++) {
                        px(i) = s.x(i) + fd * ax(i); py(i) = s.y(i) + fd * ay(i); pz(i) = s.z(i) + fd * az(i);
                        mx(i) = s.x(i) - fd * ax(i); my(i) = s.y(i) - fd * ay(i); mz(i) = s.z(i) - fd * az(i);
                    }
                    bh.eval_acc_from_lists(px, py, pz, s.m, apx, apy, apz);
                    bh.eval_acc_from_lists(mx, my, mz, s.m, amx, amy, amz);
                    for (int i = 0; i < N; i++) {
                        gx(i) = c_g * (apx(i) - amx(i)) / (2 * fd);
                        gy(i) = c_g * (apy(i) - amy(i)) / (2 * fd);
                        gz(i) = c_g * (apz(i) - amz(i)) / (2 * fd);
                    }
                }
                kick(s, 2 * h / 3, ax, ay, az);
                kick(s, 2 * h / 3, gx, gy, gz);
                drift(s, h / 2);
                bh.eval_acc_from_lists(s.x, s.y, s.z, s.m, ax, ay, az);
                kick(s, h / 6, ax, ay, az);
            }
            std::printf(" %14.4e", vel_err(s, ref));
        }
        std::printf("\n");
        std::fflush(stdout);
    }
}

static void run_energy(const Cfg& c) {
    const System s0 = make_plummer(c);
    std::printf("# energy: N=%d p=%d pgrad_half=%d theta=%g nleaf=%d eps=%g h=%g steps=%d; |E - E0| / |E0| with exact direct energy\n",
                c.N, c.p, std::max(2, c.p / 2), c.theta, c.nleaf, c.eps, c.h, c.steps);
    const std::vector<std::string> modes = {"direct", "grad", "com", "shift", "grad_half"};
    std::vector<System> S;
    std::vector<Forces> F;
    for (size_t k = 0; k < modes.size(); k++) { S.push_back(copy(s0)); F.emplace_back(c); }
    const double E0 = F[0].energy(s0);
    std::printf("# E0 = %.12f\n# %8s", E0, "t");
    for (auto& mo : modes) std::printf(" %12s", mo.c_str());
    std::printf(" %12s\n", "|P| grad_half");
    for (int k = 1; k <= c.steps; k++) {
        for (size_t q = 0; q < modes.size(); q++) step(S[q], F[q], modes[q], c.h);
        if (k % c.every == 0) {
            std::printf("  %8.3f", k * c.h);
            for (size_t q = 0; q < modes.size(); q++) std::printf(" %12.4e", (F[q].energy(S[q]) - E0) / std::fabs(E0));
            std::printf(" %12.3e\n", momentum(S[4]));
            std::fflush(stdout);
        }
    }
}

// Wall time of one acceleration solve, one full-order acc+grad solve (p_grad = p), and one mixed-order acc+grad solve
// (p_grad = max(2, p/2)). With end kicks shared between steps, a step costs acc + (acc+grad) vs 3*acc for shifted kick.
static void run_cost(const Cfg& c) {
    const System s = make_plummer(c);
    Forces F(c);
    const int pg_half = std::max(2, c.p / 2);
    auto now = [] { return std::chrono::steady_clock::now(); };
    auto sec = [](auto a, auto b) { return std::chrono::duration<double>(b - a).count(); };
    F.fmm_acc(s, false, s.x, s.y, s.z);
    F.fmm_acc_grad(s, false, 1e-4, -1);
    F.fmm_acc_grad(s, false, 1e-4, pg_half);
    double ta = 1e30, tg = 1e30, tgh = 1e30;
    for (int r = 0; r < 5; r++) {
        auto t0 = now(); F.fmm_acc(s, false, s.x, s.y, s.z); Kokkos::fence(); auto t1 = now();
        F.fmm_acc_grad(s, false, 1e-4, -1); Kokkos::fence(); auto t2 = now();
        F.fmm_acc_grad(s, false, 1e-4, pg_half); Kokkos::fence(); auto t3 = now();
        ta = std::min(ta, sec(t0, t1));
        tg = std::min(tg, sec(t1, t2));
        tgh = std::min(tgh, sec(t2, t3));
    }
    std::printf("cost N=%d p=%d pg_half=%d theta=%g nleaf=%d: acc %.4f s, acc+grad(p) %.4f s, acc+grad(p/2) %.4f s | "
                "step full/shift %.2f, step mixed/shift %.2f\n",
                c.N, c.p, pg_half, c.theta, c.nleaf, ta, tg, tgh,
                (ta + tg) / (3 * ta), (ta + tgh) / (3 * ta));
}

int main(int argc, char** argv) {
    Kokkos::initialize(argc, argv);
    {
        Cfg c;
        std::string what = argc > 1 ? argv[1] : "order";
        for (int i = 2; i < argc; i++) {
            const char* eq = std::strchr(argv[i], '=');
            if (!eq) continue;
            const std::string k(argv[i], eq - argv[i]);
            const double v = std::atof(eq + 1);
            if (k == "N") c.N = (int)v; else if (k == "p") c.p = (int)v; else if (k == "pgrad") c.pgrad = (int)v;
            else if (k == "theta") c.theta = v; else if (k == "nleaf") c.nleaf = (int)v; else if (k == "eps") c.eps = v;
            else if (k == "T") c.T = v; else if (k == "steps") c.steps = (int)v; else if (k == "h") c.h = v;
            else if (k == "seed") c.seed = (uint64_t)v; else if (k == "every") c.every = (int)v;
            else { std::fprintf(stderr, "unknown key %s\n", k.c_str()); Kokkos::finalize(); return 2; }
        }
        if (what == "order") run_order(c);
        else if (what == "cauchy") run_cauchy(c);
        else if (what == "frozen_bh") run_frozen_bh(c);
        else if (what == "energy") run_energy(c);
        else if (what == "cost") run_cost(c);
        else std::fprintf(stderr, "usage: fsi_fmm order|cauchy|frozen_bh|energy|cost [key=value ...]\n");
        fmm_release();
    }
    Kokkos::finalize();
    return 0;
}
