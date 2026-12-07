# `fmm-fsi-lean` — Technical Notes, Production FMM Benchmarks, and Lean 4 Algebra Checks for Fourth-Order FMM + `HHS-FSI`

Self-contained mathematical derivations, standalone production solid-harmonic FMM benchmarks, and Lean 4.15 operator/ring checks (`0 sorry`, `0 Classical.choice`, zero external dependencies) for coupling a Fast Multipole Method (`FMM` and distributed `LET-FMM`) to fourth-order forward symplectic integrators (`FSI`) and hierarchical Hamiltonian splitting (`HHS-FSI`) in `rumi-cpp`.

Companion files:
- [docs/fmm_fsi_primer.pdf](docs/fmm_fsi_primer.pdf) ([docs/fmm_fsi_primer.tex](docs/fmm_fsi_primer.tex)) — Self-contained technical note deriving the five-stage positive operator splitting, the $O(N)$ two-pass dipole FMM gradient, the 3D Hessian remainder bound ($\propto \theta^{p-1}$), two-pass plane-wave range-splitting formulas, and empirical comparisons against Omelyan (2006) / Mukherjee et al. (2023) shifted evaluations on the production solid-harmonic FMM.
- [fmm/](fmm/) — Standalone production 3D solid-harmonic FMM extracted from `rumi-cpp` (`fmm/src/`), 60-check direct-summation unit suite (`fmm/tests/fmm_test.cpp`), and benchmark driver (`fmm/examples/fsi_fmm.cpp`) comparing `grad`, `com`, `shift`, `nograd`, and `direct` in `order`, `energy`, and `cost` modes.
- [docs/FMM_FSI_MATH.md](docs/FMM_FSI_MATH.md) — Concise summary of the operator and multipole derivations.

> **Scope of `FmmFsiTheorems.lean`:** `FmmFsiTheorems.lean` verifies the non-commutative degree-4 operator splitting identity (`fsi4A_bch_order4_exact`, `hhs_subintegrator_order4_exact`) across all 31 words of degree $\le 4$, along with ring- and finite-sum-level encodings of the Leibniz commutator, shift transpose, index-telescoping, and LET partition identities. It guards against sign and index errors in the algebra; it does **not** formalize real analysis (derivatives, Taylor remainders, or series convergence).

---

## Quick Verification (`< 5 s`, Zero External Dependencies)

```bash
lake build
# or directly with Lean 4 (>= 4.15.0):
lean FmmFsiTheorems.lean
```

---

## Machine-Checked Theorem Inventory (`FmmFsiTheorems.lean`)

1. **Theorem 1a & Recursive `HHS` Sub-Integrator Induction (`fsi4A_bch_order4_exact`, `fsi5_unmodified_defect_eq_6`, `hhs_subintegrator_order4_exact`):**
   - In the free non-commutative associative algebra $\mathbb{Z}\langle A, B\rangle_{\le 4}$ (no commutativity or curl-free assumption on $A$ or $B$), Chin/Suzuki's 5-stage forward scheme `4A` kills $[A, [A, B]]$ identically by stage symmetry and, with $+\tfrac{h^3}{72}[B, [A, B]]$ in the middle stage, matches $\exp(h(A+B))$ across **all 31 non-commuting words of degree $\le 4$**.
   - Substituting *any* recursive sub-integrator $\Phi_{h/2}(A)$ that agrees with $\exp(\tfrac{h}{2}A)$ through degree 4 preserves exact degree-4 agreement across all 31 words without requiring $[A, [A, B]]$.
2. **Theorem 1b (`liouville_double_commutator_from_leibniz`, `chin_minus_rantala_eq_curl`, `bh_curl_defect_witness`):**
   - Defines an actual **Leibniz differential algebra** (`Derivation A` satisfying $D(fg) = (Df)g + f(Dg)$ and operator-commuting partials) and applies the true differential operators $\mathcal{L}_T(g) = \sum_j v_j \partial_{x_j}g$ and $\mathcal{L}_F(g) = \sum_i m_i a_i \partial_{p_i}g$. Lean expands $[\mathcal{L}_F, [\mathcal{L}_T, \mathcal{L}_F]](\psi)$ via the product rule, cancels all second- and third-order partials of $\psi$, and proves equivalence of Rantala's modified-potential kick with the exact BCH commutator iff $\partial_j F_i = \partial_i F_j$.
3. **Theorem 3 (`com_3d_multiindex_telescoping`, `com_l2p_momentum_conservation`):**
   - Over **3D multi-indices** $(\alpha, \beta \in \mathbb{N}^3)$ truncated at $|\alpha| + |\beta| \le p$, shifting $\alpha \mapsto \alpha - e_\gamma$ along *every* spatial axis $\gamma \in \{0, 1, 2\}$ cancels all interior 3D harmonic/Taylor shells $|\alpha| + |\beta| \le p - 1$ and isolates strictly the outer boundary shell $|\alpha| + |\beta| = p$, while mutual `L2P` forces conserve total momentum identically at every order $p$.
4. **Theorem 4 (`fsi4A_symplectic`, `chin_jet_antisym_eq_commutator`, `chin_jet_not_symplectic_witness`):**
   - Defines first-order vector jets `Jet n R` with Fréchet chain-rule composition `(G.comp F).jac = G.jac * F.jac`, composes Omelyan (2006)'s shifted evaluation $\mathbf{x} \mapsto \mathbf{x} - \tau \mathbf{M}^{-1}\nabla U(\mathbf{x})$ with $-\nabla U$ inside the jet algebra, and checks its antisymmetric Jacobian commutator $\tau(H M^{-1}\widetilde{H} - \widetilde{H} M^{-1} H)$ (which scales as $\mathcal{O}(\tau^2) = \mathcal{O}(h^4)$, yielding an $\mathcal{O}(h^5)$ one-step symplectic defect).
5. **Theorem 5 (`l2l_eq_m2m_transpose`, `m2lTrunc_symmetric`, `multilevel_fmm_kernel_symmetric`, `multilevel_pass2_dipole_exact_frechet`, `asymmetric_m2l_breaks_symmetry_witness`):**
   - Constructs normalized solid-harmonic / polynomial FMM operators at arbitrary truncation order $p : \mathbb{N}$ (`D_low` basis lowering, `M2M` upward shift, `L2L` downward shift, parity-symmetric total-degree $n + k \le p$ `M2L`), proves `L2L = M2M^T` with zero shift truncation error, proves symmetry of the composed multi-level operator $W^\top \mathrm{M2L}_p W$ under symmetric interaction lists (with an explicit counterexample for asymmetric lists), and proves that Pass-2 dipole `P2M_dip → M2M → M2L_p → L2L → L2P` + Pass-1 leaf-Hessian $L_c''$ reproduces the **exact** Fréchet gradient of $\tfrac{1}{2}\sum_j \chi_j m_j (a_j^{(p)})^2$ at every order $p$ with zero boundary-shell mismatch.
6. **Theorem 6 (`multipole_hessian_tail_closed_form`, `multipole_hessian_strict_bounds`):**
   - Proves by induction on $N : \mathbb{N}$ the exact closed-form identity for the 2nd-derivative multipole geometric tail $(1-\theta)^3\sum_{k=p+1}^{p+N}(k+1)(k+2)\theta^k = P_{p+1}(\theta) - P_{p+1+N}(\theta)$ and proves via positive quadratic completion over rational $\theta = a/b \in (0, 1)$ the strict bound $0 < \sum_{k=p+1}^{p+N} \binom{k+2}{2}\theta^k < \binom{p+3}{2}\frac{\theta^{p+1}}{(1-\theta)^3}$.
7. **Theorem 7 (`position_forces_commute_from_leibniz`, `hhs_commutator_collapse_from_leibniz`, `pelupessy_slow_only_grad_fails_witness`):**
   - Proves from the Leibniz algebra that $[\mathcal{L}_{U_{\mathrm{out}}}, \mathcal{L}_{U_{\mathrm{in}}}](\psi) = 0$, collapsing $[\mathcal{L}_{U_{\mathrm{out}}}, [\mathcal{L}_T + \mathcal{L}_{U_{\mathrm{in}}}, \mathcal{L}_{U_{\mathrm{out}}}]]$ to $[\mathcal{L}_{U_{\mathrm{out}}}, [\mathcal{L}_T, \mathcal{L}_{U_{\mathrm{out}}}]]$ (explaining why FROST Alg. 3 / `hhs_cc_step` needs zero $[U_{FF}, [T_F, U_{SF}]]$ cross-Hessians), and proves via a concrete 2-body witness that omitting $T_F$ (Pelupessy's slow-only sum) leaves a non-zero $\mathcal{O}(h^3)$ BCH defect.
8. **Theorem 8 (`let_fmm_pass2_bitwise_sufficiency`):**
   - Proves over any spatial cell partition $\mathrm{owner} : \mathrm{Fin}\,C \to \mathrm{Fin}\,R_{\mathrm{ranks}}$ that restricting both Pass-1 `P2P ∪ M2L` and Pass-2 dipole `P2P ∪ M2L` to the Locally Essential Tree closure `inLET r B` yields identically the global single-rank FSI acceleration and Pass-2 gradient on every rank-$r$ owned cell.
9. **Theorem 9 (`noether_force_grad_zero_momentum`, `dmk_planewave_pass1_zero_momentum`, `dmk_planewave_pass2_exact_frechet`, `dmk_planewave_pass2_zero_momentum`):**
   - Proves over any commutative ring that uniform translation invariance $\sum_i \partial_{x_i} a_j = 0$ implies $\sum_i m_i g_i = 0$ identically for arbitrary mask weights $\chi \in R^N$, and checks the ring-level two-pass plane-wave dipole structure-factor identities $(C_q^{\mathrm{dip}}, S_q^{\mathrm{dip}})$ ($O(NM)$ by direct summation of $M$ modes over $N$ particles) and zero-momentum cancellation in Pass 1 and Pass 2.
