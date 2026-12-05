# `fmm-fsi-lean` — Formal Lean 4 Proofs of 4th-Order FSI & HHS-FSI on FMM

Self-contained, machine-checked Lean 4 formalization (**18 theorems, zero `sorry`, zero `Classical.choice`, zero external Mathlib dependencies**) of the mathematical foundations for coupling a conservative **Fast Multipole Method (FMM)** to Chin (1997) / Rantala et al. (2021, 2023) **4th-order Forward Symplectic Integrators (`FSI`)** and **Hierarchical Hamiltonian Splitting (`HHS-FSI`)** in `rumi-cpp`.

Companion mathematical derivations & standalone harmonic prototypes:
- [docs/FMM_FSI_MATH.md](docs/FMM_FSI_MATH.md) — Self-contained proofs of Theorems 1–6 (Chin `4A` BCH, curl vs symplecticity, MAC switching defects, center-of-mass vs geometric-center solid harmonics, and Rantala Pass-2 dipole decomposition).
- `tools/fmm/` (`harmonics.h`, `harm_test.cpp`, `fmm_sph.cpp`, `fmm_ref.cpp`) — Standalone solid-harmonic recurrences, rotation/translation identity checks, and reference FMM prototypes.

---

## Quick Verification (`< 2 s`, Zero Dependencies)

```bash
lake build
# or directly with Lean 4 (>= 4.15.0):
lean FmmFsiTheorems.lean
```

---

## Theorem Summary (`FmmFsiTheorems.lean`)

1. **Theorem 1a (`fsi4A_bch_order4_exact`, `fsi4A_uncorrected_deg3_defect`):**
   - In the free non-commutative associative $\mathbb{Q}$-algebra $\mathbb{Q}\langle A, B\rangle$ (no commutativity or conservativity assumed), Chin's 5-stage forward scheme `4A` matches $\exp(h(A+B))$ identically across **all 31 non-commuting words of degree $\le 4$** ($\mathcal{O}(h^5)$ local error), whereas omitting $[B,[A,B]]$ leaves exact degree-3 defect $-\tfrac{1}{72}[B,[A,B]]$.
2. **Theorem 1b (`liouville_double_commutator`, `chin_minus_rantala_eq_curl`, `bh_curl_defect_witness`):**
   - Derives the exact Liouville operator double commutator $[L_F,[L_T,L_F]]$ for arbitrary position-dependent forces and proves that Rantala's transpose potential-gradient kick $\tilde{\mathbf{a}}^{\text{pot}}$ equals Chin's true 4th-order kick $\tilde{\mathbf{a}}^{\text{Chin}}$ **if and only if** the force curl $\partial_j F_i - \partial_i F_j = 0$ (explaining why center-of-mass Barnes-Hut breaks 4th-order convergence).
3. **Theorem 2 (`switching_defect_formula`, `switching_defect_nonzero_witness`):**
   - Proves that crossing a discrete MAC/octree switching surface mid-step at $t^* = \xi h$ introduces a non-zero $\mathcal{O}(h[\mathbf{a}])$ velocity defect $(1 - \xi - W)h[\mathbf{a}]$ for $\xi \notin \{0, \tfrac{1}{6}, \tfrac{5}{6}, 1\}$.
4. **Theorem 3 (`com_chain_rule_telescoping`, `com_l2p_momentum_conservation`, `fixed_center_zero_curl_defect`):**
   - Proves telescoping cancellation of all interior multipole shells $k < p$ under center-of-mass chain differentiation, exact cell-pair `L2P` momentum conservation $\sum m_i \mathbf{a}_i = \mathbf{0}$ at every order $p$, and identically **zero curl** ($\partial_j F_i = \partial_i F_j$) when expanding about fixed geometric octree box centers ($\partial \mathbf{z}_A / \partial \mathbf{x} = \mathbf{0}$).
5. **Theorem 4 (`drift_symplectic`, `kick_symplectic_iff_symmetric`, `fsi4A_symplectic`, `chin_jacobian_antisym_eq_commutator`, `chin_not_symplectic_witness`):**
   - Proves $D\Phi^\top J D\Phi = J$ for the 5-stage `4A` map under any symmetric-Hessian modified potential $-\nabla \widetilde{U}$, and exhibits the exact antisymmetric Jacobian defect $\tau(H M^{-1}\widetilde{H} - \widetilde{H} M^{-1} H) \ne 0$ of Chin (2005)'s shifted-position kick.
6. **Theorem 5 & 6 (`rantala_fmm_dipole_decomposition`, `hhs_slow_fast_grad_momentum_zero`, `pairwise_hold_hhs_commutator_reduction`):**
   - Proves the exact algebraic split of the 4th-order FSI and bipartite Slow–Fast `HHS-FSI` force-gradient into one Pass-2 acceleration-weighted dipole FMM pass ($\mathbf{d}_j = \chi_S(j) m_j \mathbf{a}_j$) plus local leaf-Hessian contraction, with exact momentum conservation $\sum_i m_i \mathbf{g}_i = \mathbf{0}$.
