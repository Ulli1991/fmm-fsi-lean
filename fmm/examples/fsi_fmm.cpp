// Fourth-order forward symplectic (force-gradient) integration on the real FMM, with the tree rebuilt at every
// force evaluation. Two experiments on a softened Plummer sphere:
//   order   global velocity error at T against a direct-summation reference, versus step size
//   energy  long-run energy error (exact direct-summation energy), versus time
//   cost    wall time per step of the analytic gradient against the shifted kick
// Kick variants:
//   grad     fixed box centres, analytic two-pass gradient           (the scheme of the paper)
//   com      cell centres of mass, same gradient formula
//   shift    fixed box centres, gradient replaced by a(x + h^2/24 a)  (extrapolated evaluation)
//   nograd   fixed box centres, no gradient term                     (c = 0)
//   direct   direct summation with the shifted evaluation            (no FMM error; time-stepping error only)
//
// usage: fsi_fmm order|energy|cost [key=value ...]   keys: N p theta nleaf eps T steps h seed every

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
    int N = 1024, p = 6, nleaf = 16, steps = 2000, every = 20;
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

// Force evaluations. The softening is the cubic spline with support 2.8 eps: exactly Newtonian outside it, so the
// FMM far field needs no correction once min_far_sep covers the support.
struct Forces {
    Cfg c;
    FmmParams prm;
    Softening soft{};
    Kokkos::View<int*> nosid;
    View ax, ay, az, gx, gy, gz, sx, sy, sz;
    long n_eval = 0;

    explicit Forces(const Cfg& cfg) : c(cfg) {
        prm.p = c.p; prm.theta = c.theta; prm.n_leaf = c.nleaf; prm.G = 1.0;
        prm.kernel = 2; prm.eps = c.eps; prm.min_far_sep = 2.8 * c.eps;
        soft.spline = 1; soft.h = 2.8 * c.eps;
        ax = View("ax", c.N); ay = View("ay", c.N); az = View("az", c.N);
        gx = View("gx", c.N); gy = View("gy", c.N); gz = View("gz", c.N);
        sx = View("sx", c.N); sy = View("sy", c.N); sz = View("sz", c.N);
    }
    void fmm_acc(const System& s, bool com, View x, View y, View z) {
        prm.geometric_centers = !com;
        fmm_accelerations(x, y, z, s.m, nosid, 0, s.N, prm, ax, ay, az);
        n_eval++;
    }
    void fmm_acc_grad(const System& s, bool com, double coeff) {
        prm.geometric_centers = !com;
        fmm_accelerations_and_gradient(s.x, s.y, s.z, s.m, nosid, 0, s.N, prm, coeff, ax, ay, az, gx, gy, gz);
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

// One step: kick h/6, drift h/2, modified kick 2h/3, drift h/2, kick h/6. The end kicks are evaluated twice per
// step (once as stage 5, once as stage 1 of the next step); merging them changes cost, not the trajectory.
static void step(System& s, Forces& F, const std::string& mode, double h) {
    const bool com = mode == "com", direct = mode == "direct";
    auto acc = [&](View x, View y, View z) { direct ? F.direct_acc(s, x, y, z) : F.fmm_acc(s, com, x, y, z); };
    acc(s.x, s.y, s.z);
    kick(s, h / 6, F.ax, F.ay, F.az);
    drift(s, h / 2);
    if (mode == "grad" || mode == "com") {
        F.fmm_acc_grad(s, com, h * h / 24);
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
    // Reference: direct summation, same integrator, 4x finer than the finest step shown (error 256x smaller)
    const std::vector<int> ns = {2, 4, 8, 16, 32, 64, 128};
    System ref = copy(s0);
    const int nref = 4 * ns.back();
    for (int k = 0; k < nref; k++) step(ref, F, "direct", c.T / nref);
    std::printf("# order: N=%d p=%d theta=%g nleaf=%d eps=%g T=%g; relative velocity error vs direct reference (%d steps)\n",
                c.N, c.p, c.theta, c.nleaf, c.eps, c.T, nref);
    std::printf("# %10s %12s %12s %12s %12s %12s\n", "h", "direct", "grad", "com", "shift", "nograd");
    for (int n : ns) {
        std::printf("  %10.3e", c.T / n);
        for (const char* mode : {"direct", "grad", "com", "shift", "nograd"}) {
            System s = copy(s0);
            for (int k = 0; k < n; k++) step(s, F, mode, c.T / n);
            std::printf(" %12.4e", vel_err(s, ref));
        }
        std::printf("\n");
        std::fflush(stdout);
    }
}

static void run_energy(const Cfg& c) {
    const System s0 = make_plummer(c);
    std::printf("# energy: N=%d p=%d theta=%g nleaf=%d eps=%g h=%g steps=%d; |E - E0| / |E0| with exact direct energy\n",
                c.N, c.p, c.theta, c.nleaf, c.eps, c.h, c.steps);
    const std::vector<std::string> modes = {"direct", "grad", "com", "shift"};
    std::vector<System> S;
    std::vector<Forces> F;
    for (size_t k = 0; k < modes.size(); k++) { S.push_back(copy(s0)); F.emplace_back(c); }
    const double E0 = F[0].energy(s0);
    std::printf("# E0 = %.12f\n# %8s", E0, "t");
    for (auto& mo : modes) std::printf(" %12s", mo.c_str());
    std::printf(" %12s\n", "|P| grad");
    for (int k = 1; k <= c.steps; k++) {
        for (size_t q = 0; q < modes.size(); q++) step(S[q], F[q], modes[q], c.h);
        if (k % c.every == 0) {
            std::printf("  %8.3f", k * c.h);
            for (size_t q = 0; q < modes.size(); q++) std::printf(" %12.4e", (F[q].energy(S[q]) - E0) / std::fabs(E0));
            std::printf(" %12.3e\n", momentum(S[1]));
            std::fflush(stdout);
        }
    }
}

// Wall time of one acceleration solve and of one acceleration-plus-gradient solve. With the end kicks shared
// between steps, a step costs acc + (acc and gradient) for the analytic gradient and 3 acc for the shifted kick.
static void run_cost(const Cfg& c) {
    const System s = make_plummer(c);
    Forces F(c);
    auto now = [] { return std::chrono::steady_clock::now(); };
    auto sec = [](auto a, auto b) { return std::chrono::duration<double>(b - a).count(); };
    F.fmm_acc(s, false, s.x, s.y, s.z);
    F.fmm_acc_grad(s, false, 1e-4);
    double ta = 1e30, tg = 1e30;
    for (int r = 0; r < 5; r++) {
        auto t0 = now(); F.fmm_acc(s, false, s.x, s.y, s.z); Kokkos::fence(); auto t1 = now();
        F.fmm_acc_grad(s, false, 1e-4); Kokkos::fence(); auto t2 = now();
        ta = std::min(ta, sec(t0, t1)); tg = std::min(tg, sec(t1, t2));
    }
    std::printf("cost N=%d p=%d theta=%g nleaf=%d: acc %.4f s, acc+grad %.4f s (ratio %.2f); step analytic %.4f s, "
                "step shifted %.4f s, analytic/shifted %.2f\n",
                c.N, c.p, c.theta, c.nleaf, ta, tg, tg / ta, ta + tg, 3 * ta, (ta + tg) / (3 * ta));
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
            if (k == "N") c.N = (int)v; else if (k == "p") c.p = (int)v; else if (k == "theta") c.theta = v;
            else if (k == "nleaf") c.nleaf = (int)v; else if (k == "eps") c.eps = v; else if (k == "T") c.T = v;
            else if (k == "steps") c.steps = (int)v; else if (k == "h") c.h = v; else if (k == "seed") c.seed = (uint64_t)v;
            else if (k == "every") c.every = (int)v;
            else { std::fprintf(stderr, "unknown key %s\n", k.c_str()); Kokkos::finalize(); return 2; }
        }
        if (what == "order") run_order(c);
        else if (what == "energy") run_energy(c);
        else if (what == "cost") run_cost(c);
        else std::fprintf(stderr, "usage: fsi_fmm order|energy|cost [key=value ...]\n");
        fmm_release();
    }
    Kokkos::finalize();
    return 0;
}
