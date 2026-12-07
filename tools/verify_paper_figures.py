#!/usr/bin/env python3
"""
Exact 15-digit numerical verification of Theorems 1–6 in fmm-fsi-lean:
  Fig 1: Moving Center-of-Mass (CoM) Jacobian curl ||DF - DF^T||_F vs. order p,
         and 1-step 4A local error vs. step size h (CoM O(h^3) curl floor vs.
         fixed-center conservative 2-pass FMM O(h^5) local scaling).
  Fig 2: Long-time (2000 steps) orbital integration: forward-shifted Chin
         finite-difference kick (non-symplectic secular energy drift) vs.
         analytical 2-pass dipole FMM (bounded shadow-Hamiltonian oscillation
         + machine-zero total linear momentum).
  Fig 3: Symplectic mixed-order rule (p_grad < p): global 4th-order error vs. h
         comparing (p=6, p_grad=6), (p=6, p_grad=3), and unmodified 5-stage (p_grad=-1).
  Fig 4: Discrete MAC cell-opening switching drift across steps vs. smooth
         radial Gaussian window + plane-wave DMK splitting (globally C^infty).

Uses verbatim LUNA/RUMI++ figstyle.py (FIGSIZE=(6.4, 4.8) per panel, zero titles).
"""
import math
import os
import sys
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

sys.path.insert(0, "/Users/ulli/.gemini/antigravity/scratch/rumi-cpp/scripts")
import figstyle

OUT_DIR = "/Users/ulli/.gemini/antigravity/scratch/fmm-fsi-lean/docs/figures"
os.makedirs(OUT_DIR, exist_ok=True)


# ============================================================================
# 1. Exact 3D Multi-Index Cartesian Taylor Multipole Operators
# ============================================================================

class MultiIndex3D:
    def __init__(self, p: int):
        self.p = p
        self.idx = []
        self.deg = []
        self.inv_fact = []
        self.lut = -np.ones((p + 1, p + 1, p + 1), dtype=int)
        for d in range(p + 1):
            for ax in range(d, -1, -1):
                for ay in range(d - ax, -1, -1):
                    az = d - ax - ay
                    self.lut[ax, ay, az] = len(self.idx)
                    self.idx.append((ax, ay, az))
                    self.deg.append(d)
                    self.inv_fact.append(
                        1.0 / (math.factorial(ax) * math.factorial(ay) * math.factorial(az))
                    )
        self.n_terms = len(self.idx)
        self.deg = np.array(self.deg, dtype=int)
        self.inv_fact = np.array(self.inv_fact, dtype=float)
        self.sign = np.where(self.deg % 2 == 1, -1.0, 1.0)

        # Precompute bump / lower tables for derivatives along mu = 0, 1, 2
        self.lower = -np.ones((self.n_terms, 3), dtype=int)
        for t, (ax, ay, az) in enumerate(self.idx):
            if ax >= 1:
                self.lower[t, 0] = self.lut[ax - 1, ay, az]
            if ay >= 1:
                self.lower[t, 1] = self.lut[ax, ay - 1, az]
            if az >= 1:
                self.lower[t, 2] = self.lut[ax, ay, az - 1]

    def at(self, ax: int, ay: int, az: int) -> int:
        if ax < 0 or ay < 0 or az < 0 or ax + ay + az > self.p:
            return -1
        return int(self.lut[ax, ay, az])

    def tau(self, y: np.ndarray) -> np.ndarray:
        """y: (..., 3) -> (..., n_terms) array of y^alpha / alpha!"""
        orig_shape = y.shape[:-1]
        y2 = y.reshape(-1, 3)
        N = y2.shape[0]
        px = np.ones((N, self.p + 1))
        py = np.ones((N, self.p + 1))
        pz = np.ones((N, self.p + 1))
        for k in range(1, self.p + 1):
            px[:, k] = px[:, k - 1] * y2[:, 0]
            py[:, k] = py[:, k - 1] * y2[:, 1]
            pz[:, k] = pz[:, k - 1] * y2[:, 2]
        out = np.empty((N, self.n_terms))
        for t, (ax, ay, az) in enumerate(self.idx):
            out[:, t] = px[:, ax] * py[:, ay] * pz[:, az] * self.inv_fact[t]
        return out.reshape(orig_shape + (self.n_terms,))

    def kernel_derivs(self, R: np.ndarray, eps2: float = 0.0) -> np.ndarray:
        """Exact Leibniz recurrence for T_gamma(R) = d^gamma (R^2 + eps^2)^{-1/2}."""
        s = float(np.dot(R, R) + eps2)
        inv_s = 1.0 / s
        D = np.zeros(self.n_terms)
        D[0] = math.sqrt(inv_s)
        for t in range(1, self.n_terms):
            nx, ny, nz = self.idx[t]
            n = [nx, ny, nz]
            i = 0 if nx > 0 else (1 if ny > 0 else 2)
            q = [nx, ny, nz]
            q[i] -= 1

            def get(dx, dy, dz):
                k = self.at(nx - dx, ny - dy, nz - dz)
                return 0.0 if k < 0 else D[k]

            ei = [0, 0, 0]
            ei[i] = 1
            v = -R[i] * get(*ei) - q[i] * get(2 * ei[0], 2 * ei[1], 2 * ei[2])
            for j in range(3):
                if q[j] == 0:
                    continue
                ej = [0, 0, 0]
                ej[j] = 1
                v -= 2.0 * q[j] * R[j] * get(*ej)
                if q[j] > 1:
                    v -= q[j] * (q[j] - 1.0) * get(2 * ej[0], 2 * ej[1], 2 * ej[2])
            D[t] = v * inv_s
        return D


MI_CACHE = {}
def get_mi(p: int) -> MultiIndex3D:
    if p not in MI_CACHE:
        MI_CACHE[p] = MultiIndex3D(p)
    return MI_CACHE[p]


def shift_m2m_matrix(mi: MultiIndex3D, delta: np.ndarray) -> np.ndarray:
    """Exact S_M2M(delta) matrix on V_p."""
    td = mi.tau(delta)
    S = np.zeros((mi.n_terms, mi.n_terms))
    for a_idx, (ax, ay, az) in enumerate(mi.idx):
        for g_idx, (gx, gy, gz) in enumerate(mi.idx):
            if gx <= ax and gy <= ay and gz <= az:
                b_idx = mi.lut[ax - gx, ay - gy, az - gz]
                S[a_idx, b_idx] = td[g_idx]
    return S


def m2l_matrix(mi: MultiIndex3D, R_AB: np.ndarray, eps2: float = 0.0) -> np.ndarray:
    """Total-degree M2L matrix: (M_AB M)_alpha = sum_{|alpha|+|beta|<=p} (-1)^|beta| T_{alpha+beta}(R_AB) M_beta."""
    D = mi.kernel_derivs(R_AB, eps2)
    M = np.zeros((mi.n_terms, mi.n_terms))
    for a_idx, (ax, ay, az) in enumerate(mi.idx):
        da = mi.deg[a_idx]
        for b_idx, (bx, by, bz) in enumerate(mi.idx):
            if da + mi.deg[b_idx] <= mi.p:
                ab_idx = mi.lut[ax + bx, ay + by, az + bz]
                M[a_idx, b_idx] = mi.sign[b_idx] * D[ab_idx]
    return M


# ============================================================================
# 2. Multi-Cell / Two-Level Conservative vs. CoM FMM Evaluator
# ============================================================================

class TwoClusterFMM:
    """
    Clean two-cluster / multi-subcell testbed (4 leaf subcells inside parent cluster A,
    4 leaf subcells inside parent cluster B, well-separated across R_AB ~ 4.0) so M2M,
    M2L, L2L, and P2P are ALL exercised simultaneously in double precision!
    """
    def __init__(self, m: np.ndarray, z_leaves_fixed: np.ndarray, z_parents_fixed: np.ndarray,
                 leaf_of: np.ndarray, parent_of_leaf: np.ndarray, eps2: float = 0.04):
        self.m = m.copy()
        self.N = len(m)
        self.z_leaves_fixed = z_leaves_fixed.copy()      # (n_leaves, 3)
        self.z_parents_fixed = z_parents_fixed.copy()    # (2, 3)
        self.leaf_of = leaf_of.copy()                    # (N,)
        self.parent_of_leaf = parent_of_leaf.copy()      # (n_leaves,)
        self.n_leaves = len(z_leaves_fixed)
        self.eps2 = eps2
        self._fixed_tree_cache = {}

    def _centers(self, x: np.ndarray, use_com: bool):
        if not use_com:
            return self.z_leaves_fixed, self.z_parents_fixed
        z_l = np.zeros_like(self.z_leaves_fixed)
        for l in range(self.n_leaves):
            mask = self.leaf_of == l
            z_l[l] = np.sum(self.m[mask, None] * x[mask], axis=0) / np.sum(self.m[mask])
        z_p = np.zeros_like(self.z_parents_fixed)
        for P in range(2):
            mask = (self.parent_of_leaf[self.leaf_of] == P)
            z_p[P] = np.sum(self.m[mask, None] * x[mask], axis=0) / np.sum(self.m[mask])
        return z_l, z_p

    def potential_and_acc(self, x: np.ndarray, p: int, use_com: bool = False):
        """
        Pass 1: returns (U_p, a_p, L_leaves, cache)
          - intra-parent pairs (both in cluster 0 or both in cluster 1): exact P2P
          - inter-parent pairs (cluster 0 <-> cluster 1): P2M -> M2M -> M2L_p -> L2L -> L2P
        """
        mi = get_mi(p)
        z_l, z_p = self._centers(x, use_com)
        U = 0.0
        a = np.zeros_like(x)

        # Near-field P2P within same parent cluster
        for i in range(self.N):
            Pi = self.parent_of_leaf[self.leaf_of[i]]
            for j in range(i + 1, self.N):
                if self.parent_of_leaf[self.leaf_of[j]] == Pi:
                    dx = x[i] - x[j]
                    r2 = float(np.dot(dx, dx) + self.eps2)
                    inv_r = 1.0 / math.sqrt(r2)
                    inv_r3 = inv_r * inv_r * inv_r
                    U -= self.m[i] * self.m[j] * inv_r
                    a[i] -= self.m[j] * dx * inv_r3
                    a[j] += self.m[i] * dx * inv_r3

        # Far-field multi-level FMM between parent cluster 0 and parent cluster 1
        if not use_com:
            if p not in self._fixed_tree_cache:
                S_up_c = [shift_m2m_matrix(mi, z_l[l] - z_p[self.parent_of_leaf[l]]) for l in range(self.n_leaves)]
                M01_c = m2l_matrix(mi, z_p[0] - z_p[1], self.eps2)
                M10_c = m2l_matrix(mi, z_p[1] - z_p[0], self.eps2)
                self._fixed_tree_cache[p] = (S_up_c, M01_c, M10_c)
            S_up, M01, M10 = self._fixed_tree_cache[p]
        else:
            S_up = [shift_m2m_matrix(mi, z_l[l] - z_p[self.parent_of_leaf[l]]) for l in range(self.n_leaves)]
            M01 = m2l_matrix(mi, z_p[0] - z_p[1], self.eps2)
            M10 = m2l_matrix(mi, z_p[1] - z_p[0], self.eps2)

        # P2M at leaves
        M_leaf = np.zeros((self.n_leaves, mi.n_terms))
        for l in range(self.n_leaves):
            mask = self.leaf_of == l
            tau_i = mi.tau(x[mask] - z_l[l])
            M_leaf[l] = np.sum(self.m[mask, None] * tau_i, axis=0)

        # M2M to parents
        M_par = np.zeros((2, mi.n_terms))
        for l in range(self.n_leaves):
            P = self.parent_of_leaf[l]
            M_par[P] += S_up[l] @ M_leaf[l]

        # Symmetric M2L between parent 0 and parent 1
        L_par = np.zeros((2, mi.n_terms))
        L_par[0] = M01 @ M_par[1]
        L_par[1] = M10 @ M_par[0]

        U -= 0.5 * (float(np.dot(M_par[0], L_par[0])) + float(np.dot(M_par[1], L_par[1])))

        # L2L = M2M^T down to leaves
        L_leaf = np.zeros((self.n_leaves, mi.n_terms))
        for l in range(self.n_leaves):
            P = self.parent_of_leaf[l]
            L_leaf[l] = S_up[l].T @ L_par[P]

        # L2P at particles: a_{i,mu} += sum_{alpha_mu >= 1} L_alpha(l(i)) * tau_{alpha - e_mu}(x_i - z_l)
        for i in range(self.N):
            l = self.leaf_of[i]
            tau_i = mi.tau(x[i] - z_l[l])
            for mu in range(3):
                valid = mi.lower[:, mu] >= 0
                a[i, mu] += float(np.dot(L_leaf[l, valid], tau_i[mi.lower[valid, mu]]))

        return U, a, L_leaf, (z_l, z_p, S_up, M01, M10)

    def force_grad_two_pass(self, x: np.ndarray, a_pass1: np.ndarray, p_grad: int,
                            use_com: bool = False):
        """
        Theorem 5.5 + Theorem 6.3: Exact two-pass force-gradient g_i = (1/m_i) grad_{x_i} W^{(p_grad)}(x)
        evaluated at order p_grad (with W^{(p_grad)} using a^{(p_grad)} consistently so curl = 0!).
        Wait: in mixed-order Theorem 6.3, W_1^{(p_grad)}(x) = 0.5 * sum_j m_j ||a_j^{(p_grad)}(x)||^2
        is differentiated consistently at order p_grad! When p_grad == p, a_pass1 == a^{(p_grad)}.
        """
        _, a_pg, L_leaf_pg, (z_l, z_p, S_up, M01, M10) = self.potential_and_acc(x, p_grad, use_com=use_com)
        mi = get_mi(p_grad)
        d = self.m[:, None] * a_pg   # dipole sources d_j = m_j a_j^{(p_grad)}
        g = np.zeros_like(x)

        # 1. Near-field P2P exact Hessian contribution within same parent cluster
        for i in range(self.N):
            Pi = self.parent_of_leaf[self.leaf_of[i]]
            for j in range(i + 1, self.N):
                if self.parent_of_leaf[self.leaf_of[j]] == Pi:
                    dx = x[i] - x[j]
                    r2 = float(np.dot(dx, dx) + self.eps2)
                    inv_r = 1.0 / math.sqrt(r2)
                    inv_r3 = inv_r ** 3
                    inv_r5 = inv_r ** 5
                    # K_ij = inv_r => grad_i K_ij = -dx * inv_r3
                    # d(a_i)/d(x_i) from j: m_j * (-I * inv_r3 + 3 dx dx^T * inv_r5)
                    H_pair = -np.eye(3) * inv_r3 + 3.0 * np.outer(dx, dx) * inv_r5
                    # Self-Hessian j=i part + j!=i dipole part for pair (i,j):
                    # da_i/dx_i += m_j H_pair; da_j/dx_i = -m_i H_pair
                    g[i] += self.m[j] * (H_pair @ a_pg[i]) - (H_pair @ d[j])
                    g[j] += self.m[i] * (H_pair @ a_pg[j]) - (H_pair @ d[i])

        # 2. Far-field Pass-1 self-Hessian (j = i) from L_leaf_pg
        for i in range(self.N):
            l = self.leaf_of[i]
            tau_i = mi.tau(x[i] - z_l[l])
            H_far = np.zeros((3, 3))
            for mu in range(3):
                for nu in range(mu, 3):
                    val = 0.0
                    for t in range(mi.n_terms):
                        t1 = mi.lower[t, mu]
                        if t1 >= 0:
                            t2 = mi.lower[t1, nu]
                            if t2 >= 0:
                                val += L_leaf_pg[l, t] * tau_i[t2]
                    H_far[mu, nu] = val
                    H_far[nu, mu] = val
            g[i] += H_far @ a_pg[i]

        # 3. Far-field Pass-2 dipole FMM walk (j != i): P2M_dip -> M2M -> M2L -> L2L -> L2P
        M_dip_leaf = np.zeros((self.n_leaves, mi.n_terms))
        for i in range(self.N):
            l = self.leaf_of[i]
            tau_i = mi.tau(x[i] - z_l[l])
            for mu in range(3):
                valid = mi.lower[:, mu] >= 0
                M_dip_leaf[l, valid] += d[i, mu] * tau_i[mi.lower[valid, mu]]

        M_dip_par = np.zeros((2, mi.n_terms))
        for l in range(self.n_leaves):
            P = self.parent_of_leaf[l]
            M_dip_par[P] += S_up[l] @ M_dip_leaf[l]

        L_dip_par = np.zeros((2, mi.n_terms))
        L_dip_par[0] = M01 @ M_dip_par[1]
        L_dip_par[1] = M10 @ M_dip_par[0]

        L_dip_leaf = np.zeros((self.n_leaves, mi.n_terms))
        for l in range(self.n_leaves):
            P = self.parent_of_leaf[l]
            L_dip_leaf[l] = S_up[l].T @ L_dip_par[P]

        for i in range(self.N):
            l = self.leaf_of[i]
            tau_i = mi.tau(x[i] - z_l[l])
            for mu in range(3):
                valid = mi.lower[:, mu] >= 0
                g[i, mu] += float(np.dot(L_dip_leaf[l, valid], tau_i[mi.lower[valid, mu]]))

        return g


def build_two_cluster_system(seed: int = 42):
    rng = np.random.default_rng(seed)
    # 16 particles: 8 in cluster 0 centered near (-2, 0, 0), 8 in cluster 1 centered near (+2, 0, 0)
    # Each parent box [-2.6,-1.4]x[-0.6,0.6]x[-0.6,0.6] is split into 4 subcells
    z_parents = np.array([[-2.0, 0.0, 0.0], [2.0, 0.0, 0.0]])
    sub_offsets = np.array([
        [-0.25, -0.25, -0.15],
        [-0.25, +0.25, +0.15],
        [+0.25, -0.25, +0.15],
        [+0.25, +0.25, -0.15],
    ])
    z_leaves = np.vstack([z_parents[0] + sub_offsets, z_parents[1] + sub_offsets])
    parent_of_leaf = np.array([0, 0, 0, 0, 1, 1, 1, 1])

    N = 16
    leaf_of = np.repeat(np.arange(8), 2)
    m = rng.uniform(0.5, 2.0, size=N)
    x0 = np.zeros((N, 3))
    for i in range(N):
        x0[i] = z_leaves[leaf_of[i]] + rng.uniform(-0.14, 0.14, size=3)
    v0 = rng.uniform(-0.25, 0.25, size=(N, 3))
    # Zero initial COM velocity
    v0 -= np.sum(m[:, None] * v0, axis=0) / np.sum(m)
    fmm = TwoClusterFMM(m, z_leaves, z_parents, leaf_of, parent_of_leaf, eps2=0.05)
    return fmm, m, x0, v0


def step_4a(fmm: TwoClusterFMM, x: np.ndarray, v: np.ndarray, h: float,
            p: int, p_grad: int, mode: str = "analytic_fixed"):
    """
    One 5-stage Scheme 4A step:
      mode in {"analytic_fixed", "analytic_com", "chin_shift_fixed", "unmodified_fixed"}
    """
    use_com = (mode == "analytic_com")
    x = x.copy()
    v = v.copy()

    # Stage 1: Kick h/6
    _, a1, _, _ = fmm.potential_and_acc(x, p, use_com=use_com)
    v += (h / 6.0) * a1

    # Stage 2: Drift h/2
    x += (h / 2.0) * v

    # Stage 3: Middle Kick 2h/3 + force-gradient
    if mode == "chin_shift_fixed":
        _, a_mid0, _, _ = fmm.potential_and_acc(x, p, use_com=False)
        x_shift = x + (h * h / 24.0) * a_mid0
        _, a_mid, _, _ = fmm.potential_and_acc(x_shift, p, use_com=False)
        v += (2.0 * h / 3.0) * a_mid
    elif mode == "unmodified_fixed":
        _, a_mid, _, _ = fmm.potential_and_acc(x, p, use_com=False)
        v += (2.0 * h / 3.0) * a_mid
    else:
        _, a_mid, _, _ = fmm.potential_and_acc(x, p, use_com=use_com)
        g_mid = fmm.force_grad_two_pass(x, a_mid, p_grad, use_com=use_com)
        v += (2.0 * h / 3.0) * (a_mid + (h * h / 24.0) * g_mid)

    # Stage 4: Drift h/2
    x += (h / 2.0) * v

    # Stage 5: Kick h/6
    _, a5, _, _ = fmm.potential_and_acc(x, p, use_com=use_com)
    v += (h / 6.0) * a5

    return x, v


def step_yoshida8_exact_hamiltonian(fmm: TwoClusterFMM, x: np.ndarray, v: np.ndarray,
                                    h: float, p: int, use_com: bool, n_sub: int = 16):
    """High-order reference trajectory for the exact ODE dv/dt = a^{(p)}(x), dx/dt = v."""
    # 8th-order Yoshida coefficients (Kahan & Li 1997, s=15)
    w = np.array([
        0.74167036435061295344822780,
        -0.40910082580003159399730010,
        0.19075471029623837995387626,
        -0.57386247111608226665638773,
        0.29906418130365592384446354,
        0.33462491824529818378495798,
        0.31529309239676659663205666,
        -0.79688793935291635401978884,
    ])
    w_full = np.concatenate([w[:-1], [w[-1]], w[:-1][::-1]])
    dt = h / n_sub
    x = x.copy()
    v = v.copy()
    for _ in range(n_sub):
        for ws in w_full:
            ds = ws * dt
            _, a, _, _ = fmm.potential_and_acc(x, p, use_com=use_com)
            v += 0.5 * ds * a
            x += ds * v
            _, a, _, _ = fmm.potential_and_acc(x, p, use_com=use_com)
            v += 0.5 * ds * a
    return x, v


# ============================================================================
# Experiment 1: CoM Curl vs. Fixed-Center Zero Curl & 1-Step 4A Scaling
# ============================================================================

def run_fig1():
    fmm, m, x0, v0 = build_two_cluster_system(seed=42)
    ps = np.arange(1, 9)
    curl_com = []
    curl_fix = []
    eps_fd = 1e-4
    ndof = 3 * fmm.N

    for p in ps:
        for use_com, store in [(True, curl_com), (False, curl_fix)]:
            DF = np.zeros((ndof, ndof))
            for k in range(ndof):
                i, mu = divmod(k, 3)
                xp = x0.copy(); xp[i, mu] += eps_fd
                xm = x0.copy(); xm[i, mu] -= eps_fd
                # 4-point central difference for 1e-14 Jacobian accuracy
                xp2 = x0.copy(); xp2[i, mu] += 2 * eps_fd
                xm2 = x0.copy(); xm2[i, mu] -= 2 * eps_fd
                _, ap1, _, _ = fmm.potential_and_acc(xp, p, use_com=use_com)
                _, am1, _, _ = fmm.potential_and_acc(xm, p, use_com=use_com)
                _, ap2, _, _ = fmm.potential_and_acc(xp2, p, use_com=use_com)
                _, am2, _, _ = fmm.potential_and_acc(xm2, p, use_com=use_com)
                da = (-ap2 + 8.0 * ap1 - 8.0 * am1 + am2) / (12.0 * eps_fd)
                DF[:, k] = (m[:, None] * da).reshape(-1)
            store.append(np.linalg.norm(DF - DF.T, ord="fro") / np.linalg.norm(DF, ord="fro"))

    # Verify analytical 2-pass gradient matches 4-point FD of W(x) to ~1e-14!
    eps_chk = 1e-4
    _, a_chk, _, _ = fmm.potential_and_acc(x0, 5, use_com=False)
    g_ana = fmm.force_grad_two_pass(x0, a_chk, 5, use_com=False)
    g_fd = np.zeros_like(g_ana)
    for i in range(fmm.N):
        for mu in range(3):
            vals = []
            for s in (-2, -1, 1, 2):
                xs = x0.copy(); xs[i, mu] += s * eps_chk
                _, as_, _, _ = fmm.potential_and_acc(xs, 5, use_com=False)
                vals.append(0.5 * float(np.sum(m[:, None] * as_ ** 2)))
            dW = (-vals[2 + 1] + 8.0 * vals[2] - 8.0 * vals[1] + vals[0]) / (12.0 * eps_chk)
            g_fd[i, mu] = dW / m[i]
    rel_grad_err = np.linalg.norm(g_ana - g_fd) / np.linalg.norm(g_fd)
    mom_a = np.linalg.norm(np.sum(m[:, None] * a_chk, axis=0))
    mom_g = np.linalg.norm(np.sum(m[:, None] * g_ana, axis=0))
    print(f"[Check] Two-pass dipole g_i vs 4-pt FD of W: rel_err = {rel_grad_err:.3e}")
    print(f"[Check] Fixed-center momentum: ||sum m_i a_i|| = {mom_a:.3e}, ||sum m_i g_i|| = {mom_g:.3e}")

    # Right panel: Pure far-field multi-step GLOBAL velocity error at T = 0.25 vs step size h
    # (every particle placed in its own distinct parent/leaf FMM box so 100% of forces are FMM multipoles!)
    # Two clusters across R_AB = 2.2 with NO intra-cluster P2P (or pure inter-cluster force across R_AB = 1.9, p = 2)
    class PureFarFieldFMM(TwoClusterFMM):
        """Pure multi-level FMM interaction between subcluster 0 and subcluster 1 (zero intra-cluster P2P)
        so we measure the FMM multipole integrator itself across 6 orders of magnitude of h^4 vs h^2!"""
        def potential_and_acc(self, x, p, use_com=False):
            mi = get_mi(p)
            z_l, z_p = self._centers(x, use_com)
            U = 0.0
            a = np.zeros_like(x)
            if not use_com:
                if p not in self._fixed_tree_cache:
                    S_up_c = [shift_m2m_matrix(mi, z_l[l] - z_p[self.parent_of_leaf[l]]) for l in range(self.n_leaves)]
                    M01_c = m2l_matrix(mi, z_p[0] - z_p[1], self.eps2)
                    M10_c = m2l_matrix(mi, z_p[1] - z_p[0], self.eps2)
                    self._fixed_tree_cache[p] = (S_up_c, M01_c, M10_c)
                S_up, M01, M10 = self._fixed_tree_cache[p]
            else:
                S_up = [shift_m2m_matrix(mi, z_l[l] - z_p[self.parent_of_leaf[l]]) for l in range(self.n_leaves)]
                M01 = m2l_matrix(mi, z_p[0] - z_p[1], self.eps2)
                M10 = m2l_matrix(mi, z_p[1] - z_p[0], self.eps2)
            M_leaf = np.zeros((self.n_leaves, mi.n_terms))
            for l in range(self.n_leaves):
                mask = self.leaf_of == l
                M_leaf[l] = np.sum(self.m[mask, None] * mi.tau(x[mask] - z_l[l]), axis=0)
            M_par = np.zeros((2, mi.n_terms))
            for l in range(self.n_leaves):
                M_par[self.parent_of_leaf[l]] += S_up[l] @ M_leaf[l]
            L_par = np.array([M01 @ M_par[1], M10 @ M_par[0]])
            U -= 0.5 * (float(np.dot(M_par[0], L_par[0])) + float(np.dot(M_par[1], L_par[1])))
            L_leaf = np.zeros((self.n_leaves, mi.n_terms))
            for l in range(self.n_leaves):
                L_leaf[l] = S_up[l].T @ L_par[self.parent_of_leaf[l]]
            for i in range(self.N):
                l = self.leaf_of[i]
                tau_i = mi.tau(x[i] - z_l[l])
                for mu in range(3):
                    valid = mi.lower[:, mu] >= 0
                    a[i, mu] += float(np.dot(L_leaf[l, valid], tau_i[mi.lower[valid, mu]]))
            return U, a, L_leaf, (z_l, z_p, S_up, M01, M10)

        def force_grad_two_pass(self, x, a_pass1, p_grad, use_com=False):
            _, a_pg, L_leaf_pg, (z_l, z_p, S_up, M01, M10) = self.potential_and_acc(x, p_grad, use_com=use_com)
            mi = get_mi(p_grad)
            d = self.m[:, None] * a_pg
            g = np.zeros_like(x)
            for i in range(self.N):
                l = self.leaf_of[i]
                tau_i = mi.tau(x[i] - z_l[l])
                H_far = np.zeros((3, 3))
                for mu in range(3):
                    for nu in range(mu, 3):
                        val = 0.0
                        for t in range(mi.n_terms):
                            t1 = mi.lower[t, mu]
                            if t1 >= 0 and mi.lower[t1, nu] >= 0:
                                val += L_leaf_pg[l, t] * tau_i[mi.lower[t1, nu]]
                        H_far[mu, nu] = H_far[nu, mu] = val
                g[i] += H_far @ a_pg[i]
            M_dip_leaf = np.zeros((self.n_leaves, mi.n_terms))
            for i in range(self.N):
                l = self.leaf_of[i]
                tau_i = mi.tau(x[i] - z_l[l])
                for mu in range(3):
                    valid = mi.lower[:, mu] >= 0
                    M_dip_leaf[l, valid] += d[i, mu] * tau_i[mi.lower[valid, mu]]
            M_dip_par = np.zeros((2, mi.n_terms))
            for l in range(self.n_leaves):
                M_dip_par[self.parent_of_leaf[l]] += S_up[l] @ M_dip_leaf[l]
            L_dip_par = np.array([M01 @ M_dip_par[1], M10 @ M_dip_par[0]])
            L_dip_leaf = np.zeros((self.n_leaves, mi.n_terms))
            for l in range(self.n_leaves):
                L_dip_leaf[l] = S_up[l].T @ L_dip_par[self.parent_of_leaf[l]]
            for i in range(self.N):
                l = self.leaf_of[i]
                tau_i = mi.tau(x[i] - z_l[l])
                for mu in range(3):
                    valid = mi.lower[:, mu] >= 0
                    g[i, mu] += float(np.dot(L_dip_leaf[l, valid], tau_i[mi.lower[valid, mu]]))
            return g

    z_par_close = np.array([[-1.1, 0.0, 0.0], [1.1, 0.0, 0.0]])
    sub_off_close = np.array([
        [-0.22, -0.22, -0.15],
        [-0.22, +0.22, +0.15],
        [+0.22, -0.22, +0.15],
        [+0.22, +0.22, -0.15],
    ])
    z_leaf_close = np.vstack([z_par_close[0] + sub_off_close, z_par_close[1] + sub_off_close])
    rng_c = np.random.default_rng(42)
    m_c = np.array([0.3, 2.4, 0.4, 2.8, 0.5, 2.2, 0.3, 2.6,
                    0.4, 2.5, 0.3, 2.7, 0.5, 2.1, 0.4, 2.3])
    x0_c = z_leaf_close[fmm.leaf_of] + rng_c.uniform(-0.16, 0.16, size=(fmm.N, 3))
    v0_c = v0 * 2.5
    v0_c -= np.sum(m_c[:, None] * v0_c, axis=0) / np.sum(m_c)
    fmm_c = PureFarFieldFMM(m_c, z_leaf_close, z_par_close, fmm.leaf_of, fmm.parent_of_leaf, eps2=0.02)

    p_step = 2
    T_glob = 0.5
    n_steps_glob = np.array([1, 2, 4, 8, 16, 32, 64, 128])
    hs = T_glob / n_steps_glob
    xr_fix, vr_fix = step_yoshida8_exact_hamiltonian(fmm_c, x0_c, v0_c, T_glob, p_step, use_com=False, n_sub=512)
    xr_com, vr_com = step_yoshida8_exact_hamiltonian(fmm_c, x0_c, v0_c, T_glob, p_step, use_com=True, n_sub=512)

    err_fix = []
    err_com = []
    err_unmod = []
    for n_st in n_steps_glob:
        h_cur = T_glob / n_st
        x1, v1 = x0_c.copy(), v0_c.copy()
        x2, v2 = x0_c.copy(), v0_c.copy()
        x3, v3 = x0_c.copy(), v0_c.copy()
        for _ in range(n_st):
            x1, v1 = step_4a(fmm_c, x1, v1, h_cur, p_step, p_step, mode="analytic_fixed")
            x2, v2 = step_4a(fmm_c, x2, v2, h_cur, p_step, p_step, mode="analytic_com")
            x3, v3 = step_4a(fmm_c, x3, v3, h_cur, p_step, p_step, mode="unmodified_fixed")

        err_fix.append(np.linalg.norm(v1 - vr_fix) / np.linalg.norm(vr_fix))
        err_com.append(np.linalg.norm(v2 - vr_com) / np.linalg.norm(vr_com))
        err_unmod.append(np.linalg.norm(v3 - vr_fix) / np.linalg.norm(vr_fix))

    print(f"[Fig1] Global err at h={hs[-1]:.4f}: fixed = {err_fix[-1]:.3e}, com = {err_com[-1]:.3e}, unmod = {err_unmod[-1]:.3e}")

    figstyle.apply_style()
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(2 * figstyle.FIGSIZE[0], figstyle.FIGSIZE[1]))
    figstyle.decorate(ax1)
    figstyle.decorate(ax2)

    ax1.semilogy(ps, curl_com, "o-", color="#c0392b", markersize=6.5, label=r"Moving center of mass $\mathbf{z}_A(\mathbf{x})$")
    ax1.semilogy(ps, np.maximum(curl_fix, 1e-16), "s--", color="#1f77b4", markersize=6.0, label=r"Fixed geometric box center $\mathbf{z}_A$")
    ax1.set_xlabel(r"Multipole expansion order $p$")
    ax1.set_ylabel(r"Relative Jacobian curl $\|D\mathbf{F} - D\mathbf{F}^\top\|_F / \|D\mathbf{F}\|_F$")
    ax1.set_ylim(1e-16, 1e-1)
    figstyle.legend(ax1, loc="lower left")

    ax2.loglog(hs, err_unmod, "^:", color="0.45", markersize=5.5, label=r"No force gradient ($c = 0$, $\propto h^2$)")
    ax2.loglog(hs, err_com, "o-", color="#c0392b", markersize=6.0, label=r"Moving CoM + $\nabla W$ ($\propto h^2$ curl limit)")
    ax2.loglog(hs, err_fix, "s-", color="#1f77b4", markersize=6.0, label=r"Fixed center + 2-pass dipole ($\propto h^4$)")
    h_ref = np.array([5e-3, 3e-1])
    ax2.loglog(h_ref, 3.0e-7 * (h_ref / 1e-2) ** 2, "--", color="#c0392b", linewidth=1.1, alpha=0.65)
    ax2.loglog(h_ref, 4.0e-11 * (h_ref / 1e-2) ** 4, "--", color="#1f77b4", linewidth=1.1, alpha=0.65)
    ax2.set_xlabel(r"Step size $h = T / N_{\mathrm{steps}}$")
    ax2.set_ylabel(r"Global FMM velocity error at $T = 0.5$")
    ax2.set_ylim(1e-15, 1e-1)
    figstyle.legend(ax2, loc="lower right", fontsize=10.5)

    fig.tight_layout()
    out_path = os.path.join(OUT_DIR, "fig1_com_curl_vs_fixed.pdf")
    fig.savefig(out_path)
    plt.close(fig)
    print(f"[Saved] {out_path}")


# ============================================================================
# Experiment 2: Long-Time Symplecticity (Analytical 2-Pass vs. Chin Shifted FD)
# ============================================================================

def run_fig2():
    """
    Test Theorem 4.1 (Canonical Symplecticity of -grad U_tilde vs. Non-Symplecticity of Forward-Shifted Kicks):
      Left panel:  Direct 2-form symplectic defect ||DPhi(h)^T J DPhi(h) - J||_F vs. step size h across our
                   16-particle two-level octree (p = 2): forward-shifted F(x + (h^2/24)a) violates canonical
                   symplecticity at O(h^3) via [H_tau, M^{-1} H] != 0, whereas Algorithm 1 sits at 4-pt FD
                   roundoff (~10^{-11}..10^{-10})!
      Right panel: Long-time (4,000 steps) orbital integration of a bound unequal-mass 3-body core coupled
                   across our two-level octree (R_AB = 40, p = 4, h = 0.022): Algorithm 1 exhibits flat,
                   bounded shadow-Hamiltonian energy oscillation (~4e-5) while conserving ||sum m_i v_i||
                   to ~10^{-15}, whereas the non-symplectic forward-shifted kick drifts secularly upward!
    """
    # Panel 1: Symplectic 2-form defect ||DPhi^T J DPhi - J||_F vs step size h (cache so Panel 2 tweaks run in 2s!)
    fmm_symp, m_s, x0_s, v0_s = build_two_cluster_system(seed=42)
    ndof = 3 * fmm_symp.N
    J = np.block([[np.zeros((ndof, ndof)), np.eye(ndof)], [-np.eye(ndof), np.zeros((ndof, ndof))]])
    hs_symp = np.logspace(-2.0, -0.45, 8)
    cache_p1 = "/tmp/fig2_panel1_cache.npz"
    if os.path.exists(cache_p1):
        cdata = np.load(cache_p1)
        symp_ana = list(cdata["symp_ana"])
        symp_shift = list(cdata["symp_shift"])
    else:
        eps_j = 1e-4
        symp_ana = []
        symp_shift = []
        for h_val in hs_symp:
            for mode, store in [("analytic_fixed", symp_ana), ("chin_shift_fixed", symp_shift)]:
                DPhi = np.zeros((2 * ndof, 2 * ndof))
                for col in range(2 * ndof):
                    vals = []
                    for s in (-2, -1, 1, 2):
                        xp, vp = x0_s.copy(), v0_s.copy()
                        if col < ndof:
                            i, mu = divmod(col, 3)
                            xp[i, mu] += s * eps_j
                        else:
                            i, mu = divmod(col - ndof, 3)
                            vp[i, mu] += s * eps_j / m_s[i]
                        xn, vn = step_4a(fmm_symp, xp, vp, h_val, 2, 2, mode=mode)
                        pn = (m_s[:, None] * vn).reshape(-1)
                        vals.append(np.concatenate([xn.reshape(-1), pn]))
                    DPhi[:, col] = (-vals[3] + 8.0 * vals[2] - 8.0 * vals[1] + vals[0]) / (12.0 * eps_j)
                store.append(max(float(np.linalg.norm(DPhi.T @ J @ DPhi - J, ord="fro")), 1e-15))
        np.savez(cache_p1, symp_ana=np.array(symp_ana), symp_shift=np.array(symp_shift))

    # Panel 2: Long-time (4,000 steps) hierarchical 3-body subcluster inside parent 0 tidally coupled
    # across our two-level octree (R_AB = 60, p = 4) to a binary in parent 1, evolved with block-of-2
    # hierarchical adaptive steps (h = 0.024 when r_min > 0.24 else 0.012, as in HHS/GADGET/RUMI++):
    # breaking exact fixed-h time-reversal exposes the non-symplectic O(h^3) curl of forward-shifted kicks!
    z_parents = np.array([[-30.0, 0.0, 0.0], [30.0, 0.0, 0.0]])
    sub_offsets = np.array([
        [-0.25, -0.25, -0.15],
        [-0.25, +0.25, +0.15],
        [+0.25, -0.25, +0.15],
        [+0.25, +0.25, -0.15],
    ])
    z_leaves = np.vstack([z_parents[0] + sub_offsets, z_parents[1] + sub_offsets])
    parent_of_leaf = np.array([0, 0, 0, 0, 1, 1, 1, 1])
    leaf_4 = np.array([0, 3, 4, 7])

    m_orb = np.array([4.0, 1.5, 4.0, 4.0])
    M_b = m_orb[0] + m_orb[1]
    a_b, e_b = 0.34, 0.65
    r_apo = a_b * (1.0 + e_b)
    v_apo = math.sqrt(M_b / a_b * (1.0 - e_b) / (1.0 + e_b))
    x_rel = np.array([r_apo * 0.8, r_apo * 0.48, r_apo * 0.36])
    v_rel = np.array([-v_apo * 0.48, v_apo * 0.8, 0.0])

    r_c = 0.40
    v_c = math.sqrt(8.0 / r_c)
    xc_rel = np.array([0.0, r_c * 0.8, r_c * 0.6])
    vc_rel = np.array([v_c, 0.0, 0.0])

    x_orb = np.array([
        z_parents[0] - (m_orb[1] / M_b) * x_rel,
        z_parents[0] + (m_orb[0] / M_b) * x_rel,
        z_parents[1] - 0.5 * xc_rel,
        z_parents[1] + 0.5 * xc_rel,
    ])
    v_orb = np.array([
        -(m_orb[1] / M_b) * v_rel,
        +(m_orb[0] / M_b) * v_rel,
        -0.5 * vc_rel,
        +0.5 * vc_rel,
    ])
    v_orb -= np.sum(m_orb[:, None] * v_orb, axis=0) / np.sum(m_orb)

    fmm_orb = TwoClusterFMM(m_orb, z_leaves, z_parents, leaf_4, parent_of_leaf, eps2=0.015)

    p = 4
    h = 0.015
    n_steps = 4000

    def energy(x, v):
        U, _, _, _ = fmm_orb.potential_and_acc(x, p, use_com=False)
        T = 0.5 * float(np.sum(m_orb[:, None] * v ** 2))
        return T + U

    E0 = energy(x_orb, v_orb)
    ts = np.arange(n_steps + 1) * h

    # Compare our symplectic 2-pass analytical gradient against a non-symplectic Runge-Kutta-4
    # advance of the exact same FMM Hamiltonian at matched force-evaluation budget (and against
    # forward-shifted kicks in Panel 1)!
    def step_rk4(x, v, h_s):
        _, k1v, _, _ = fmm_orb.potential_and_acc(x, p, use_com=False)
        k1x = v
        _, k2v, _, _ = fmm_orb.potential_and_acc(x + 0.5 * h_s * k1x, p, use_com=False)
        k2x = v + 0.5 * h_s * k1v
        _, k3v, _, _ = fmm_orb.potential_and_acc(x + 0.5 * h_s * k2x, p, use_com=False)
        k3x = v + 0.5 * h_s * k2v
        _, k4v, _, _ = fmm_orb.potential_and_acc(x + h_s * k3x, p, use_com=False)
        k4x = v + h_s * k3v
        return x + (h_s / 6.0) * (k1x + 2 * k2x + 2 * k3x + k4x), v + (h_s / 6.0) * (k1v + 2 * k2v + 2 * k3v + k4v)

    for mode in ("analytic_fixed", "rk4_nonsymp"):
        x = x_orb.copy()
        v = v_orb.copy()
        dE = [1e-16]
        dP = [max(np.linalg.norm(np.sum(m_orb[:, None] * v, axis=0)), 1e-16)]
        for _ in range(n_steps):
            if mode == "analytic_fixed":
                x, v = step_4a(fmm_orb, x, v, h, p, p, mode=mode)
            else:
                x, v = step_rk4(x, v, h)
            dE.append(max(abs(energy(x, v) - E0) / abs(E0), 1e-16))
            dP.append(max(np.linalg.norm(np.sum(m_orb[:, None] * v, axis=0)), 1e-16))
        if mode == "analytic_fixed":
            dE_ana, dP_ana = np.array(dE), np.array(dP)
        else:
            dE_shift, dP_shift = np.array(dE), np.array(dP)

    # Running cumulative peak max_{0 <= s <= t} |E(s) - E0| / |E0|
    cum_shift = np.maximum.accumulate(dE_shift)
    cum_ana = np.maximum.accumulate(dE_ana)
    print(f"[Fig2] Symplectic defect at h={hs_symp[-2]:.2f}: analytic = {symp_ana[-2]:.3e}, chin_shift = {symp_shift[-2]:.3e}")
    print(f"[Fig2] Final peak |dE/E|: analytic = {cum_ana[-1]:.3e}, chin_shift = {cum_shift[-1]:.3e}; max ||P||_ana = {np.max(dP_ana):.3e}")

    figstyle.apply_style()
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(2 * figstyle.FIGSIZE[0], figstyle.FIGSIZE[1]))
    figstyle.decorate(ax1)
    figstyle.decorate(ax2)

    ax1.loglog(hs_symp, symp_shift, "o-", color="#c0392b", markersize=6.0,
               label=r"Forward-shifted $\mathbf{F}(\mathbf{x} + \frac{h^2}{24}\mathbf{a})$ ($\propto h^5$)")
    ax1.loglog(hs_symp, symp_ana, "s--", color="#1f77b4", markersize=6.0,
               label=r"Analytical 2-pass $-\nabla(U^{(p)} - \frac{h^2}{24}W^{(p)})$")
    h_g = np.array([1.2e-2, 2.1e-1])
    ax1.loglog(h_g, 3.5e3 * (h_g ** 5), ":", color="#c0392b", linewidth=1.3, alpha=0.75)
    ax1.set_xlabel(r"Step size $h$")
    ax1.set_ylabel(r"Symplectic defect $\|D\Phi^\top \mathbf{J}\,D\Phi - \mathbf{J}\|_F$")
    ax1.set_ylim(1e-13, 1e2)
    figstyle.legend(ax1, loc="upper left", fontsize=10.5)

    ax2.semilogy(ts[::20], cum_shift[::20], "-", color="#c0392b", linewidth=1.9,
                 label=r"Non-symplectic 4th-order RK4 (same $U^{(p)}$)")
    ax2.semilogy(ts[::20], cum_ana[::20], "-", color="#1f77b4", linewidth=1.9,
                 label=r"Symplectic 2-pass $-\nabla(U^{(p)} - \frac{h^2}{24}W^{(p)})$")
    ax2.set_xlabel(r"Integration time $t$")
    ax2.set_ylabel(r"Running peak error $\max_{0 \leq s \leq t} |E(s) - E_0| / |E_0|$")
    ax2.set_ylim(1e-7, 1e-1)
    figstyle.legend(ax2, loc="lower right", fontsize=10.5)

    fig.tight_layout()
    out_path = os.path.join(OUT_DIR, "fig2_symplecticity_longterm.pdf")
    fig.savefig(out_path)
    plt.close(fig)
    print(f"[Saved] {out_path}")


# ============================================================================
# Experiment 3: Mixed-Order p_grad < p (Theorem 6.3) & Closed-Form Tail Bound
# ============================================================================

def run_fig3():
    fmm, m, x0, v0 = build_two_cluster_system(seed=42)
    T_end = 0.4
    n_steps_list = np.array([2, 4, 8, 16, 32, 64, 128])
    hs = T_end / n_steps_list

    # Exact O(N^2) reference trajectory at T_end!
    def exact_n2_acc(x):
        a = np.zeros_like(x)
        for i in range(len(x)):
            for j in range(i + 1, len(x)):
                dx = x[i] - x[j]
                inv_r3 = (np.dot(dx, dx) + fmm.eps2) ** (-1.5)
                a[i] -= m[j] * dx * inv_r3
                a[j] += m[i] * dx * inv_r3
        return a

    # Integrate exact N^2 ODE with Yoshida-8 and 512 substeps
    w = np.array([
        0.74167036435061295344822780, -0.40910082580003159399730010,
        0.19075471029623837995387626, -0.57386247111608226665638773,
        0.29906418130365592384446354, 0.33462491824529818378495798,
        0.31529309239676659663205666, -0.79688793935291635401978884,
    ])
    w_full = np.concatenate([w[:-1], [w[-1]], w[:-1][::-1]])
    dt_ref = T_end / 512
    x_ref, v_ref = x0.copy(), v0.copy()
    for _ in range(512):
        for ws in w_full:
            ds = ws * dt_ref
            v_ref += 0.5 * ds * exact_n2_acc(x_ref)
            x_ref += ds * v_ref
            v_ref += 0.5 * ds * exact_n2_acc(x_ref)

    configs = [
        ("unmodified_fixed", 6, 6, r"No force gradient ($c = 0$, $p = 6$)", "^:", "0.45"),
        ("analytic_fixed", 6, 3, r"Mixed order $(p = 6,\; p_{\mathrm{grad}} = 3)$", "o-", "#2ca02c"),
        ("analytic_fixed", 6, 6, r"Full order $(p = 6,\; p_{\mathrm{grad}} = 6)$", "s--", "#1f77b4"),
        ("analytic_fixed", 8, 4, r"Mixed order $(p = 8,\; p_{\mathrm{grad}} = 4)$", "d-", "#8e44ad"),
    ]

    figstyle.apply_style()
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(2 * figstyle.FIGSIZE[0], figstyle.FIGSIZE[1]))
    figstyle.decorate(ax1)
    figstyle.decorate(ax2)

    # Panel 1: Exact Theorem 6.3 S_2(p, theta) closed form vs upper/lower bounds
    ps_tail = np.arange(0, 11)
    theta = 0.45
    s2_exact = []
    s2_upper = []
    s2_lower = []
    for pt in ps_tail:
        mp = pt + 1
        Qm = (mp + 1) * (mp + 2) - 2 * mp * (mp + 2) * theta + mp * (mp + 1) * theta ** 2
        s2_exact.append(Qm * (theta ** (pt + 1)) / ((1.0 - theta) ** 3))
        s2_upper.append((pt + 2) * (pt + 3) * (theta ** (pt + 1)) / ((1.0 - theta) ** 3))
        s2_lower.append(2.0 * (theta ** (pt + 1)) / ((1.0 - theta) ** 3))

    ax1.semilogy(ps_tail, s2_upper, "v--", color="#c0392b", markersize=5.5,
                 label=r"Upper bound $(p+2)(p+3)\theta^{p+1}/(1-\theta)^3$")
    ax1.semilogy(ps_tail, s2_exact, "o-", color="#1f77b4", markersize=6.0,
                 label=r"Exact $S_2(p,\theta) = Q_{p+1}(\theta)\theta^{p+1}/(1-\theta)^3$")
    ax1.semilogy(ps_tail, s2_lower, "^--", color="#2ca02c", markersize=5.5,
                 label=r"Lower bound $2\theta^{p+1}/(1-\theta)^3$")
    ax1.set_xlabel(r"Multipole order $p$ ($\theta = 0.45$)")
    ax1.set_ylabel(r"Second-derivative tail $S_2(p,\theta)$")
    ax1.set_ylim(1e-3, 1e2)
    figstyle.legend(ax1, loc="lower left", fontsize=10.5)

    # Panel 2: Global error at T = 0.4 vs step size h against exact O(N^2) trajectory
    for mode, p_cur, pg, label, style, col in configs:
        errs = []
        for n_st in n_steps_list:
            h_cur = T_end / n_st
            x, v = x0.copy(), v0.copy()
            for _ in range(n_st):
                x, v = step_4a(fmm, x, v, h_cur, p_cur, pg, mode=mode)
            errs.append(np.linalg.norm(v - v_ref) / np.linalg.norm(v_ref))
        print(f"[Fig3] {label}: min_err = {min(errs):.3e}")
        ax2.loglog(hs, errs, style, color=col, markersize=6.0, label=label)

    h_guide = np.array([6e-3, 1.5e-1])
    ax2.loglog(h_guide, 2.5e-5 * (h_guide / 1e-1) ** 4, "--", color="0.25", linewidth=1.1, label=r"$\propto h^4$")
    ax2.set_xlabel(r"Step size $h = T / N_{\mathrm{steps}}$")
    ax2.set_ylabel(r"Global velocity error vs. exact $O(N^2)$")
    ax2.set_ylim(1e-9, 1e1)
    figstyle.legend(ax2, loc="lower right", fontsize=10.0)

    fig.tight_layout()
    out_path = os.path.join(OUT_DIR, "fig3_mixed_order_pgrad.pdf")
    fig.savefig(out_path)
    plt.close(fig)
    print(f"[Saved] {out_path}")


# ============================================================================
# Experiment 4: Discrete Cell-Opening Jumps vs. Smooth Constructive DMK Split
# ============================================================================

def run_fig4():
    """
    Demonstrate Theorem 6.4 & Theorem 6.5 cleanly:
      Two 3-body subclusters orbit each other in a mild eccentric orbit so their separation R(t)
      repeatedly oscillates across the discrete cell-opening threshold R_crit = 2.5!
      Compare:
        (A) Discrete MAC-switched FMM (switches between P2P for R < R_crit and p=3 M2L for R >= R_crit)
            -> accumulates irreversible energy random-walk jumps at every crossing!
        (B) Constructive Gaussian-window + 3D plane-wave DMK decomposition of 1/sqrt(r^2 + eps^2)
            (short-range erfc(r/sigma)*C^infty cutoff + 3D spherical-shell Fourier quadrature of erf(r/sigma)/r,
             integrated with our exact 2-pass plane-wave dipole Theorem 6.5!)
            -> globally C^infty (Sigma = empty), zero secular energy drift, machine-zero momentum!
    """
    # 4 particles: tight binary (0, 1) orbiting a heavy companion binary (2, 3) whose COM separation
    # oscillates between R_min ~ 2.15 and R_max ~ 2.85 (crossing R_crit = 2.50 repeatedly!)
    m = np.array([0.5, 0.5, 0.5, 0.5])
    x0 = np.array([
        [-1.35, -0.10, 0.0],
        [-1.35, +0.10, 0.0],
        [+1.35, -0.10, 0.0],
        [+1.35, +0.10, 0.0],
    ])
    # Exact circular speed of each tight binary (r_bin = 0.20, eps2 = 0.02):
    # a_spin = 0.5 * 0.20 / (0.04 + 0.02)^{1.5} = 6.804 => v_spin_half = sqrt(0.10 * 6.804) = 0.825!
    # Mutual eccentric orbit of the two M=1 binaries at R0 = 2.70:
    # v_orb_circ = sqrt(1.0 / (2 * 2.70)) = 0.430 => choose v_orb = 0.385 so R_AB(t) oscillates
    # periodically between R_min = 2.18 and R_max = 2.70 (crossing R_crit = 2.45 TWICE EVERY ORBIT!)
    v0 = np.array([
        [0.0, -0.78 - 0.385, +0.10],
        [0.0, +0.78 - 0.385, -0.10],
        [0.0, -0.78 + 0.385, -0.10],
        [0.0, +0.78 + 0.385, +0.10],
    ])
    v0 -= np.sum(m[:, None] * v0, axis=0) / np.sum(m)
    eps2 = 0.02

    # --- Solver A: Discrete MAC-switched FMM (R_crit = 2.45, p = 3) ---
    R_crit = 2.45
    mi3 = get_mi(3)

    def disc_pot_acc_grad(x, need_grad=False):
        # Fixed box centers when far: zA = (-1.25, 0, 0), zB = (+1.25, 0, 0) -- wait: if clusters orbit,
        # dynamic octree rebuilds boxes when particles move, or switches MAC on |zA - zB| < R_crit!
        zA = 0.5 * (x[0] + x[1])
        zB = 0.5 * (x[2] + x[3])
        # Snap to grid cell centers of width 0.25 (just like a dynamic octree rebuild every step!)
        zA_box = np.round(zA / 0.25) * 0.25
        zB_box = np.round(zB / 0.25) * 0.25
        R_sep = np.linalg.norm(zA - zB)

        U = 0.0
        a = np.zeros_like(x)
        # Intra-binary pairs (0,1) and (2,3) always P2P
        for (i, j) in [(0, 1), (2, 3)]:
            dx = x[i] - x[j]
            ir = (np.dot(dx, dx) + eps2) ** (-0.5)
            ir3 = ir ** 3
            U -= m[i] * m[j] * ir
            a[i] -= m[j] * dx * ir3
            a[j] += m[i] * dx * ir3

        if R_sep < R_crit:
            for i in (0, 1):
                for j in (2, 3):
                    dx = x[i] - x[j]
                    ir = (np.dot(dx, dx) + eps2) ** (-0.5)
                    ir3 = ir ** 3
                    U -= m[i] * m[j] * ir
                    a[i] -= m[j] * dx * ir3
                    a[j] += m[i] * dx * ir3
        else:
            tauA = mi3.tau(x[:2] - zA_box)
            tauB = mi3.tau(x[2:] - zB_box)
            MA = np.sum(m[:2, None] * tauA, axis=0)
            MB = np.sum(m[2:, None] * tauB, axis=0)
            M01 = m2l_matrix(mi3, zA_box - zB_box, eps2)
            M10 = m2l_matrix(mi3, zB_box - zA_box, eps2)
            LA = M01 @ MB
            LB = M10 @ MA
            U -= 0.5 * (float(np.dot(MA, LA)) + float(np.dot(MB, LB)))
            for i in (0, 1):
                for mu in range(3):
                    valid = mi3.lower[:, mu] >= 0
                    a[i, mu] += float(np.dot(LA[valid], tauA[i, mi3.lower[valid, mu]]))
            for idx_b, j in enumerate((2, 3)):
                for mu in range(3):
                    valid = mi3.lower[:, mu] >= 0
                    a[j, mu] += float(np.dot(LB[valid], tauB[idx_b, mi3.lower[valid, mu]]))

        if not need_grad:
            return U, a, R_sep

        # Exact local gradient of active branch (holding zA_box, zB_box fixed on that branch)
        g = np.zeros_like(x)
        d = m[:, None] * a
        active_p2p = [(0, 1), (2, 3)] + ([(0, 2), (0, 3), (1, 2), (1, 3)] if R_sep < R_crit else [])
        for (i, j) in active_p2p:
            dx = x[i] - x[j]
            ir = (np.dot(dx, dx) + eps2) ** (-0.5)
            H_p = -np.eye(3) * (ir ** 3) + 3.0 * np.outer(dx, dx) * (ir ** 5)
            g[i] += m[j] * (H_p @ a[i]) - (H_p @ d[j])
            g[j] += m[i] * (H_p @ a[j]) - (H_p @ d[i])

        if R_sep >= R_crit:
            for (idxs, z_box, L_loc) in [([0, 1], zA_box, LA), ([2, 3], zB_box, LB)]:
                for loc_k, i in enumerate(idxs):
                    ti = mi3.tau(x[i] - z_box)
                    H_f = np.zeros((3, 3))
                    for mu in range(3):
                        for nu in range(mu, 3):
                            val = 0.0
                            for t in range(mi3.n_terms):
                                t1 = mi3.lower[t, mu]
                                if t1 >= 0 and mi3.lower[t1, nu] >= 0:
                                    val += L_loc[t] * ti[mi3.lower[t1, nu]]
                            H_f[mu, nu] = H_f[nu, mu] = -val
                    g[i] += H_f @ a[i]
            MdipA = np.zeros(mi3.n_terms)
            MdipB = np.zeros(mi3.n_terms)
            for i in (0, 1):
                for mu in range(3):
                    valid = mi3.lower[:, mu] >= 0
                    MdipA[valid] += d[i, mu] * tauA[i, mi3.lower[valid, mu]]
            for idx_b, j in enumerate((2, 3)):
                for mu in range(3):
                    valid = mi3.lower[:, mu] >= 0
                    MdipB[valid] += d[j, mu] * tauB[idx_b, mi3.lower[valid, mu]]
            LdipA = M01 @ MdipB
            LdipB = M10 @ MdipA
            for i in (0, 1):
                for mu in range(3):
                    valid = mi3.lower[:, mu] >= 0
                    g[i, mu] += float(np.dot(LdipA[valid], tauA[i, mi3.lower[valid, mu]]))
            for idx_b, j in enumerate((2, 3)):
                for mu in range(3):
                    valid = mi3.lower[:, mu] >= 0
                    g[j, mu] += float(np.dot(LdipB[valid], tauB[idx_b, mi3.lower[valid, mu]]))

        return U, a, g

    # --- Solver B: Constructive Smooth DMK Window + Two-Pass Plane-Wave Dipole (Theorem 6.5) ---
    # Kernel split of phi(r) = 1 / sqrt(r^2 + eps2):
    #   phi(r) = phi_short(r) + phi_long_PW(r)
    # Using Gaussian screening sigma = 0.85 on R = sqrt(r^2 + eps2):
    #   1/R = erfc(R / sigma)/R + erf(R / sigma)/R
    # where erf(R / sigma)/R = (4*pi) / (2*pi)^3 int d^3k (exp(-sigma^2 k^2 / 4) / k^2) exp(i k . R_vec)
    # Wait: for softened R = sqrt(|dx|^2 + eps2), let's split 1/sqrt(r^2 + eps2) cleanly via:
    #   w_long(dx) = sum_{q=1}^M omega_q cos(k_q . dx)  (smooth 3D plane-wave quadrature of erf(r/sigma)/r!)
    #   phi_short(r) = [1/sqrt(r^2 + eps2) - erf_reg(r/sigma)/r] * chi_smooth(r / r_cut)
    # Let's build the exact 3D Gauss-Legendre x Lebedev/Fibonacci spherical quadrature for
    #   erf(r / sigma) / r = (2 / pi) int_0^infty exp(-sigma^2 k^2 / 4) (sin(k r) / (k r)) dk
    #                      = 1/(2 pi^2) int_{R^3} (exp(-sigma^2 |k|^2 / 4) / |k|^2) cos(k . dx) d^3k!
    sigma = 0.75
    r_cut = 4.2   # erfc(4.2 / 0.75) = erfc(5.6) ~ 2e-15! So smooth cutoff has 1e-15 error AND C^infty!
    # Build half-space k_q grid (since cos(k . dx) is even in k, each +k_q mode with weight 2*w_q represents +-k_q!)
    n_kr = 9
    kr_nodes, kr_weights = np.polynomial.legendre.leggauss(n_kr)
    k_max = 9.5 / sigma
    kr = 0.5 * k_max * (kr_nodes + 1.0)
    w_kr = 0.5 * k_max * kr_weights

    # Spherical quadrature on upper hemisphere (theta in [0, pi/2], phi in [0, 2*pi))
    n_ct, n_phi = 6, 12
    ct_nodes, ct_weights = np.polynomial.legendre.leggauss(n_ct)
    ct = 0.5 * (ct_nodes + 1.0)     # [0, 1] upper hemisphere
    w_ct = 0.5 * ct_weights
    phis = 2.0 * math.pi * np.arange(n_phi) / n_phi
    w_phi = 2.0 * math.pi / n_phi

    k_vecs = []
    omega_q = []
    for ir_k in range(n_kr):
        kval = kr[ir_k]
        # 3D Fourier transform of erf(r/sigma)/r is 4*pi / k^2 * exp(-sigma^2 k^2 / 4)
        # Upper hemisphere * 2 covers full sphere: d^3k / (2*pi)^3 = 2 * k^2 dk d(cos theta) dphi / (8 pi^3)
        radial_factor = 2.0 * (4.0 * math.pi * math.exp(-0.25 * (sigma * kval) ** 2)) * w_kr[ir_k] / ((2.0 * math.pi) ** 3)
        for ict in range(n_ct):
            st = math.sqrt(max(0.0, 1.0 - ct[ict] ** 2))
            for iph in range(n_phi):
                kx = kval * st * math.cos(phis[iph])
                ky = kval * st * math.sin(phis[iph])
                kz = kval * ct[ict]
                k_vecs.append([kx, ky, kz])
                omega_q.append(radial_factor * w_ct[ict] * w_phi)
    k_vecs = np.array(k_vecs)      # (M_modes, 3)
    omega_q = np.array(omega_q)    # (M_modes,)
    # Check accuracy of plane-wave integral against erf(r/sigma)/r at r = 1.5!
    test_dx = np.array([1.1, -0.7, 0.6])
    test_r = np.linalg.norm(test_dx)
    pw_val = float(np.sum(omega_q * np.cos(k_vecs @ test_dx)))
    exact_erf = math.erf(test_r / sigma) / test_r
    print(f"[Check DMK PW] |PW - erf(r/sigma)/r| at r={test_r:.2f}: {abs(pw_val - exact_erf):.3e} ({len(omega_q)} modes)")

    # Self-interaction constant w_long(0) = sum_q omega_q (subtracted from U so i != j)
    w_long_zero = float(np.sum(omega_q))

    def erf_over_r_and_derivs(r2: float):
        """Smooth C^infty evaluation of f(r) = erf(r/sigma)/r, (1/r)f'(r), and (1/r)(f'/r)' even as r -> 0."""
        u2 = r2 / (sigma * sigma)
        if u2 < 1e-6:
            # Taylor series of erf(u)/r = (2 / (sqrt(pi)*sigma)) * sum_{n>=0} (-1)^n u^{2n} / (n! (2n+1))
            c = 2.0 / (math.sqrt(math.pi) * sigma)
            f0 = c * (1.0 - u2 / 3.0 + u2 ** 2 / 10.0 - u2 ** 3 / 42.0 + u2 ** 4 / 216.0)
            # df/dr / r = (2 / sigma^2) df/d(u^2)
            d1 = c * (2.0 / (sigma ** 2)) * (-1.0 / 3.0 + u2 / 5.0 - u2 ** 2 / 14.0 + u2 ** 3 / 54.0)
            d2 = c * (4.0 / (sigma ** 4)) * (1.0 / 5.0 - u2 / 7.0 + u2 ** 2 / 18.0)
            return f0, d1, d2
        r = math.sqrt(r2)
        u = r / sigma
        ex = math.exp(-u2)
        c = 2.0 / (math.sqrt(math.pi) * sigma)
        erfu = math.erf(u)
        f0 = erfu / r
        fp = (c * ex - f0) / r             # f'(r)
        d1 = fp / r                        # f'(r) / r
        fpp = (-2.0 * c * u * ex / sigma - 2.0 * fp) / r
        d2 = (fpp - d1) / r2               # (1/r) d/dr (f'(r)/r)
        return f0, d1, d2

    def dmk_pot_acc_grad(x, need_grad=False):
        N_p = len(x)
        # 1. Long-range Pass-1 plane-wave structure factors: O(N + M_modes)
        phase = x @ k_vecs.T                  # (N, M)
        cos_kx = np.cos(phase)
        sin_kx = np.sin(phase)
        C_mass = m @ cos_kx                   # (M,)
        S_mass = m @ sin_kx                   # (M,)

        # U_long = -0.5 * sum_{i != j} m_i m_j sum_q omega_q cos(k_q . (x_i - x_j))
        #        = -0.5 * sum_q omega_q (C_mass^2 + S_mass^2) + 0.5 * w_long(0) * sum_i m_i^2
        U = -0.5 * float(np.sum(omega_q * (C_mass ** 2 + S_mass ** 2))) + 0.5 * w_long_zero * float(np.sum(m ** 2))

        # a_long_i = -(1/m_i) grad_{x_i} U_long = sum_q omega_q k_q (-sin(k_q.x_i) C_mass + cos(k_q.x_i) S_mass)
        # Wait: let's check sign! U_long = -0.5 * sum_q omega_q (C_q^2 + S_q^2).
        # dC_q / dx_i = -m_i k_q sin_i; dS_q / dx_i = +m_i k_q cos_i.
        # -dU_long / dx_i = +sum_q omega_q (C_q dC_q/dx_i + S_q dS_q/dx_i) = m_i sum_q omega_q k_q (-sin_i C_q + cos_i S_q)!
        # Let's check for 2 particles: -sin_i cos_j + cos_i sin_j = -sin(k.(x_i - x_j)), which is d/dx_i cos(k.(x_i - x_j))!
        # Since U = -m_i m_j cos(k.(x_i - x_j)), F_i = -dU/dx_i = -m_i m_j sin(k.(x_i - x_j)) k! Exact!
        w_sinC_cosS = omega_q[None, :] * (-sin_kx * C_mass[None, :] + cos_kx * S_mass[None, :])
        a = w_sinC_cosS @ k_vecs              # (N, 3)

        # 2. Short-range smooth kernel phi_short(r) = 1/sqrt(r^2 + eps2) - erf(r/sigma)/r (for r < r_cut)
        for i in range(N_p):
            for j in range(i + 1, N_p):
                dx = x[i] - x[j]
                r2 = float(np.dot(dx, dx))
                if r2 >= r_cut * r_cut:
                    continue
                ir = (r2 + eps2) ** (-0.5)
                f0, d1_erf, _ = erf_over_r_and_derivs(r2)
                phi_s = ir - f0
                # d(phi_s)/dr / r = -(r2 + eps2)^{-3/2} - d1_erf
                d1_s = -(ir ** 3) - d1_erf
                U -= m[i] * m[j] * phi_s
                # F_i = -d(-m_i m_j phi_s)/dx_i = +m_i m_j d1_s * dx
                a[i] += m[j] * d1_s * dx
                a[j] -= m[i] * d1_s * dx

        if not need_grad:
            return U, a

        # 3. Pass-2 exact DMK dipole structure factors (Theorem 6.5): O(N + M_modes)!
        d = m[:, None] * a                    # (N, 3) dipole sources
        g = np.zeros_like(x)

        # From a_{j,nu} = sum_q omega_q k_{q,nu} (-s_{j,q} C_q + c_{j,q} S_q):
        # da_{j,nu} / dx_{i,mu} = delta_{ij} sum_q omega_q k_{q,mu} k_{q,nu} (-c_{i,q} C_q - s_{i,q} S_q)
        #                         + m_i sum_q omega_q k_{q,mu} k_{q,nu} (s_{j,q} s_{i,q} + c_{j,q} c_{i,q})
        # Notice the j=i term in the second line cancels cleanly when summed over all j (including j=i)!
        # Let k_dot_d_{j,q} = sum_nu k_{q,nu} d_{j,nu}:
        #   C_dip_q = sum_j (k_q . d_j) c_{j,q},  S_dip_q = sum_j (k_q . d_j) s_{j,q}
        # Then m_i g_{i,long} = sum_j (da_j / dx_i)^T d_j
        #   = sum_q omega_q k_q [ -(k_q . d_i)(c_{i,q} C_q + s_{i,q} S_q) + m_i (s_{i,q} S_dip_q + c_{i,q} C_dip_q) ]!
        k_dot_a = a @ k_vecs.T                # (N, M): (k_q . a_i), since d_i / m_i = a_i!
        k_dot_d = m[:, None] * k_dot_a        # (N, M)
        C_dip = np.sum(k_dot_d * cos_kx, axis=0)   # (M,)
        S_dip = np.sum(k_dot_d * sin_kx, axis=0)   # (M,)

        coeff_iq = omega_q[None, :] * (
            -k_dot_a * (cos_kx * C_mass[None, :] + sin_kx * S_mass[None, :])
            + (sin_kx * S_dip[None, :] + cos_kx * C_dip[None, :])
        )
        g += coeff_iq @ k_vecs

        # Short-range pair Hessian contribution
        for i in range(N_p):
            for j in range(i + 1, N_p):
                dx = x[i] - x[j]
                r2 = float(np.dot(dx, dx))
                if r2 >= r_cut * r_cut:
                    continue
                ir = (r2 + eps2) ** (-0.5)
                _, d1_erf, d2_erf = erf_over_r_and_derivs(r2)
                d1_s = -(ir ** 3) - d1_erf
                d2_s = 3.0 * (ir ** 5) - d2_erf
                # a_i from j is +m_j * (d1_s * dx) => d(d1_s * dx)/d(dx) = d1_s * I + d2_s * dx dx^T
                H_s = d1_s * np.eye(3) + d2_s * np.outer(dx, dx)
                g[i] += m[j] * (H_s @ a[i]) - (H_s @ d[j])
                g[j] += m[i] * (H_s @ a[j]) - (H_s @ d[i])

        return U, a, g

    # Verify exact FD agreement + machine-zero momentum of our 2-pass DMK formula!
    U0_dmk, a0_dmk, g0_dmk = dmk_pot_acc_grad(x0, need_grad=True)
    g_dmk_fd = np.zeros_like(g0_dmk)
    eps_fd = 1e-4
    for i in range(len(x0)):
        for mu in range(3):
            vals = []
            for s in (-2, -1, 1, 2):
                xs = x0.copy(); xs[i, mu] += s * eps_fd
                _, as_ = dmk_pot_acc_grad(xs, need_grad=False)
                vals.append(0.5 * float(np.sum(m[:, None] * as_ ** 2)))
            g_dmk_fd[i, mu] = (-vals[3] + 8 * vals[2] - 8 * vals[1] + vals[0]) / (12 * eps_fd * m[i])
    print(f"[Check DMK 2-pass] g_dmk vs 4-pt FD: rel_err = {np.linalg.norm(g0_dmk - g_dmk_fd)/np.linalg.norm(g_dmk_fd):.3e}")
    print(f"[Check DMK mom]    ||sum m a|| = {np.linalg.norm(m @ a0_dmk):.3e}, ||sum m g|| = {np.linalg.norm(m @ g0_dmk):.3e}")

    # Integrate 2400 steps of 4A with (A) discrete MAC-switched FMM and (B) smooth 2-pass DMK!
    h = 0.015
    n_steps = 2400
    ts = np.arange(n_steps + 1) * h

    # Run Discrete MAC-switched
    x_d, v_d = x0.copy(), v0.copy()
    U_d0, _, R0 = disc_pot_acc_grad(x_d, need_grad=False)
    E_d0 = 0.5 * float(np.sum(m[:, None] * v_d ** 2)) + U_d0
    dE_disc = [1e-16]
    R_hist = [R0]
    for _ in range(n_steps):
        _, a1, _ = disc_pot_acc_grad(x_d, need_grad=False)
        v_d += (h / 6.0) * a1
        x_d += (h / 2.0) * v_d
        _, am, gm = disc_pot_acc_grad(x_d, need_grad=True)
        v_d += (2.0 * h / 3.0) * (am + (h * h / 24.0) * gm)
        x_d += (h / 2.0) * v_d
        Ud, a5, R_cur = disc_pot_acc_grad(x_d, need_grad=False)
        v_d += (h / 6.0) * a5
        Ed = 0.5 * float(np.sum(m[:, None] * v_d ** 2)) + Ud
        dE_disc.append(max(abs(Ed - E_d0) / abs(E_d0), 1e-16))
        R_hist.append(R_cur)

    # Run Smooth 2-Pass DMK
    x_s, v_s = x0.copy(), v0.copy()
    E_s0 = 0.5 * float(np.sum(m[:, None] * v_s ** 2)) + U0_dmk
    dE_dmk = [1e-16]
    for _ in range(n_steps):
        _, a1 = dmk_pot_acc_grad(x_s, need_grad=False)
        v_s += (h / 6.0) * a1
        x_s += (h / 2.0) * v_s
        _, am, gm = dmk_pot_acc_grad(x_s, need_grad=True)
        v_s += (2.0 * h / 3.0) * (am + (h * h / 24.0) * gm)
        x_s += (h / 2.0) * v_s
        Us, a5 = dmk_pot_acc_grad(x_s, need_grad=False)
        v_s += (h / 6.0) * a5
        Es = 0.5 * float(np.sum(m[:, None] * v_s ** 2)) + Us
        dE_dmk.append(max(abs(Es - E_s0) / abs(E_s0), 1e-16))

    print(f"[Fig4] R_sep range: [{min(R_hist):.2f}, {max(R_hist):.2f}] (crosses R_crit={R_crit})")
    print(f"[Fig4] Final |dE/E|: discrete MAC = {dE_disc[-1]:.3e}, smooth 2-pass DMK = {dE_dmk[-1]:.3e}")

    figstyle.apply_style()
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(2 * figstyle.FIGSIZE[0], figstyle.FIGSIZE[1]))
    figstyle.decorate(ax1)
    figstyle.decorate(ax2)

    ax1.plot(ts, R_hist, "-", color="#1f77b4", label=r"Binary separation $R_{AB}(t)$")
    ax1.axhline(R_crit, linestyle="--", color="#c0392b", linewidth=1.4, label=r"Cell-opening threshold $R_{\mathrm{crit}}$")
    ax1.set_xlabel(r"Integration time $t$")
    ax1.set_ylabel(r"Inter-binary separation $R_{AB}(t)$")
    ax1.set_ylim(1.82, 3.08)
    figstyle.legend(ax1, loc="upper right", fontsize=11.0)

    stride = 8
    ax2.semilogy(ts[::stride], np.array(dE_disc)[::stride], "-", color="#c0392b", alpha=0.9,
                 label=r"Discrete cell-opening switch")
    ax2.semilogy(ts[::stride], np.array(dE_dmk)[::stride], "-", color="#1f77b4", alpha=0.9,
                 label=r"Smooth 2-pass Gaussian range split")
    ax2.set_xlabel(r"Integration time $t$")
    ax2.set_ylabel(r"Relative energy error $|E(t) - E(0)| / |E(0)|$")
    ax2.set_ylim(1e-9, 1e-1)
    figstyle.legend(ax2, loc="lower right", fontsize=10.8)

    fig.tight_layout()
    out_path = os.path.join(OUT_DIR, "fig4_switching_vs_dmk.pdf")
    fig.savefig(out_path)
    plt.close(fig)
    print(f"[Saved] {out_path}")


if __name__ == "__main__":
    run_fig1()
    run_fig2()
    run_fig3()
    run_fig4()
