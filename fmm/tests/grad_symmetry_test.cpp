// The force-gradient field m_i g_i(x) must be the gradient of a scalar, at full and at mixed order (p_grad < p):
// its Jacobian (central differences, unchanged interaction lists) must be symmetric. A mixed-order pass that
// contracts the order-p_grad Jacobian with the full-order accelerations fails this at about 1e-4.
#include "fmm.h"
#include <Kokkos_Core.hpp>
#include <cmath>
#include <cstdio>
#include <random>
#include <vector>
using View = Kokkos::View<double*>;
int main(int argc, char** argv) {
    Kokkos::initialize(argc, argv);
    {
        const int N = 48, p = 8;
        int n_fail = 0;
        View x("x", N), y("y", N), z("z", N), m("m", N), ax("ax", N), ay("ay", N), az("az", N), gx("gx", N), gy("gy", N), gz("gz", N);
        std::mt19937_64 rng(7); std::uniform_real_distribution<double> U(-1, 1);
        for (int i = 0; i < N; i++) { x(i) = U(rng); y(i) = U(rng); z(i) = U(rng); m(i) = (1.5 + U(rng)) / N; }
        Kokkos::View<int*> nosid;
        for (int pg : {p, p / 2}) {
            FmmParams prm; prm.p = p; prm.p_grad = pg; prm.theta = 0.5; prm.n_leaf = 4; prm.G = 1.0;
            FmmStats st{};
            auto field = [&](std::vector<double>& out) {
                fmm_accelerations_and_gradient(x, y, z, m, nosid, 0, N, prm, 1.0, ax, ay, az, gx, gy, gz, -1, &st);
                out.resize(3 * N);
                for (int i = 0; i < N; i++) { out[3 * i] = m(i) * gx(i); out[3 * i + 1] = m(i) * gy(i); out[3 * i + 2] = m(i) * gz(i); }
            };
            std::vector<double> f0; field(f0);
            const long long m2l0 = st.n_m2l, p2p0 = st.n_p2p_pairs;
            bool lists_changed = false;
            const int n = 3 * N; const double d = 1e-5;
            std::vector<double> J(n * n), fp, fm;
            for (int c = 0; c < n; c++) {
                View& v = (c % 3 == 0) ? x : (c % 3 == 1) ? y : z; const int j = c / 3; const double s = v(j);
                v(j) = s + d; field(fp); lists_changed |= (st.n_m2l != m2l0 || st.n_p2p_pairs != p2p0);
                v(j) = s - d; field(fm); lists_changed |= (st.n_m2l != m2l0 || st.n_p2p_pairs != p2p0);
                v(j) = s;
                for (int r = 0; r < n; r++) J[r * n + c] = (fp[r] - fm[r]) / (2 * d);
            }
            double as = 0, tot = 0, px = 0, py = 0, pz = 0;
            for (int r = 0; r < n; r++) for (int c = 0; c < n; c++) { as += std::pow(J[r * n + c] - J[c * n + r], 2); tot += J[r * n + c] * J[r * n + c]; }
            for (int i = 0; i < N; i++) { px += f0[3 * i]; py += f0[3 * i + 1]; pz += f0[3 * i + 2]; }
            std::printf("p=%d p_grad=%d: m2l=%lld p2p=%lld lists_changed=%d  ||J-J^T||/||J|| = %.3e   |sum m g| = %.2e\n",
                        p, pg, m2l0, p2p0, (int)lists_changed, std::sqrt(as / tot), std::sqrt(px * px + py * py + pz * pz));
            const bool ok = !lists_changed && std::sqrt(as / tot) < 1e-6 && std::sqrt(px * px + py * py + pz * pz) < 1e-12;
            std::printf("  %s  gradient field symmetric (< 1e-6) and momentum-free at p_grad=%d\n", ok ? "ok  " : "FAIL", pg);
            n_fail += !ok;
        }
        fmm_release();
        if (n_fail) { Kokkos::finalize(); return 1; }
    }
    Kokkos::finalize();
    return 0;
}
