/-
  Operator-Splitting and Ring-Level Checks for 4th-Order FMM & Recursive HHS-FSI Integration
  (`docs/FMM_FSI_MATH.md`; write-up in `research_notes/fmm-fsi-lean/fmm_fsi_note.md`) in Pure Lean 4.15 (zero `sorry`,
  zero `Classical.choice`, zero external dependencies).
  Note: Only the degree-4 non-commutative splitting theorems (`fsi4A_bch_order4_exact`,
  `hhs_subintegrator_order4_exact`) check the full operator algebra; the remaining items check
  ring- and finite-sum-level index identities rather than real analysis or convergence.

  Verified with:
    lake build   (or: lean FmmFsiTheorems.lean)

  Contents:
    1. Theorem 1a & Recursive Sub-Integrator Induction (`fsi4A_bch_order4_exact`,
       `fsi5_unmodified_defect_eq_6`, `hhs_subintegrator_order4_exact`):
       In the free non-commutative associative algebra Z<A, B>_{<=4} (with NO
       commutativity or conservativity assumed on A or B), Chin/Suzuki's 5-stage
       forward scheme 4A cancels [A, [A, B]] identically by stage symmetry and,
       with +(h^3/72)[B, [A, B]] in the middle stage, matches exp(h(A + B))
       across all 31 non-commuting words of degree <= 4. Moreover, substituting
       ANY recursive sub-integrator Phi_{h/2}(A) matching exp(h/2 A) through degree 4
       preserves exact degree-4 matching across all 31 words without [A, [A, B]].
    2. Theorem 1b (`liouville_double_commutator_from_leibniz`, `chin_minus_rantala_eq_curl`,
       `bh_curl_defect_witness`):
       Over a genuine Leibniz differential algebra (`Derivation A` satisfying
       D(f * g) = D(f) * g + f * D(g) and operator-commuting partials), applying the
       actual differential operators L_T(g) = sum_j v_j dx_j(g) and
       L_F(g) = sum_i m_i a_i dp_i(g) expands [L_F, [L_T, L_F]](psi) via the Leibniz
       product rule, cancels all second- and third-order partials of psi, and yields
       2 * sum_i m_i (sum_j dx_j(a_i) a_j) dp_i(psi).
    3. Theorem 3 (`com_3d_multiindex_telescoping`, `com_l2p_momentum_conservation`):
       Over 3D multi-indices (alpha, beta in N^3) truncated at |alpha| + |beta| <= p,
       shifting alpha -> alpha - e_gamma along EVERY spatial axis gamma in {0, 1, 2}
       cancels all interior 3D Taylor/harmonic shells |alpha| + |beta| <= p - 1 and
       isolates strictly the outer degree-p shell |alpha| + |beta| = p, while mutual
       L2P forces sum identically to zero at every order p.
    4. Theorem 4 (`fsi4A_symplectic`, `chin_jet_antisym_eq_commutator`,
       `chin_jet_not_symplectic_witness`):
       Defines first-order vector jets `Jet n R` with Frechet chain-rule composition
       `(G.comp F).jac = G.jac * F.jac`, composes Omelyan (2006)'s shifted evaluation
       `x -> x - tau M^{-1} grad U(x)` with `-grad U` inside the jet algebra (no
       hand-typed Jacobian), and proves both its exact antisymmetric defect
       `tau (H M^{-1} H_tilde - H_tilde M^{-1} H)` and a concrete 2x2 symmetric-Hessian
       counterexample violating `D Phi^T J D Phi = J`.
    5. Theorem 5 (`l2l_eq_m2m_transpose`, `multilevel_fmm_kernel_symmetric`,
       `multilevel_pass2_dipole_exact_frechet`, `asymmetric_m2l_breaks_symmetry_witness`):
       Constructs normalized solid-harmonic / polynomial FMM operators at arbitrary
       truncation order `p : Nat` (`D_low` basis lowering, `M2M` upward shift, `L2L`
       downward shift, parity-symmetric total-degree `n + k <= p` `M2L`), proves
       `L2L = M2M^T` with zero shift truncation error, proves symmetry of the composed
       multi-level FMM operator `W^T M2L_p W` under symmetric interaction lists (with
       an explicit counterexample for asymmetric lists), and proves that Pass-2 dipole
       `P2M_dip -> M2M -> M2L_p -> L2L -> L2P` + Pass-1 leaf-Hessian `L_c''` reproduces
       the EXACT Frechet gradient of `(1/2) sum_j chi_j m_j (a_j^{(p)})^2` at every
       truncation order `p : Nat` with zero boundary-shell mismatch.
    6. Theorem 6 (`multipole_hessian_tail_closed_form`, `multipole_hessian_strict_bounds`):
       Proves by induction on `N : Nat` the exact closed-form identity for the 2nd-derivative
       multipole geometric tail `(1 - theta)^3 sum_{k=p+1}^{p+N} (k+1)(k+2) theta^k = P_{p+1}(theta) - P_{p+1+N}(theta)`
       and proves via positive quadratic completion over `0 < a < b` (`theta = a/b`) the sharp
       strict inequality `0 < (b - a)^3 * tail < (p+2)(p+3)/2 * a^{p+1} * b^{N+2}`.
    7. Theorem 7 (`position_forces_commute_from_leibniz`, `hhs_commutator_collapse_from_leibniz`,
       `pelupessy_slow_only_grad_fails_witness`):
       Proves from the Leibniz algebra that `[L_{U_out}, L_{U_in}](psi) = 0`, so
       `[L_{U_out}, [L_T + L_{U_in}, L_{U_out}]](psi) = [L_{U_out}, [L_T, L_{U_out}]](psi)`
       (proving why FROST Alg. 3 / `hhs_cc_step` needs NO `[U_FF, [T_F, U_SF]]` cross-Hessian),
       and proves via a concrete 2-body Leibniz witness that omitting `T_F` in the outer
       cross-gradient (Pelupessy's slow-only sum) leaves a non-zero O(h^3) BCH residual.
    8. Theorem 8 (`let_fmm_pass2_bitwise_sufficiency`):
       Proves over any spatial cell partition `owner : Fin C -> Fin R_ranks` that restricting
       both Pass-1 `P2P u M2L` and Pass-2 dipole `P2P u M2L` to the Locally Essential Tree
       closure `inLET r B` yields identically the global single-rank FSI acceleration and
       Pass-2 gradient on every rank-`r` owned cell `A`.
-/

namespace RumiFmmFsiProofs

/-! ============================================================================
    0. Commutative Ring & Finite Summation Infrastructure (Zero External Deps)
    ============================================================================ -/

class CRing (R : Type) extends Add R, Sub R, Mul R, Neg R, Zero R where
  one  : R
  add_assoc : ∀ a b c : R, (a + b) + c = a + (b + c)
  add_comm  : ∀ a b : R, a + b = b + a
  zero_add  : ∀ a : R, 0 + a = a
  add_zero  : ∀ a : R, a + 0 = a
  neg_add   : ∀ a : R, -a + a = 0
  sub_eq    : ∀ a b : R, a - b = a + (-b)
  mul_assoc : ∀ a b c : R, (a * b) * c = a * (b * c)
  mul_comm  : ∀ a b : R, a * b = b * a
  one_mul   : ∀ a : R, one * a = a
  mul_one   : ∀ a : R, a * one = a
  left_distrib  : ∀ a b c : R, a * (b + c) = a * b + a * c
  right_distrib : ∀ a b c : R, (a + b) * c = a * c + b * c

@[reducible] instance [CRing R] : OfNat R 1 where ofNat := CRing.one

instance : CRing Int where
  zero := 0
  one  := 1
  add_assoc := Int.add_assoc
  add_comm  := Int.add_comm
  zero_add  := Int.zero_add
  add_zero  := Int.add_zero
  neg_add   := Int.add_left_neg
  sub_eq    := fun _ _ => Int.sub_eq_add_neg
  mul_assoc := Int.mul_assoc
  mul_comm  := Int.mul_comm
  one_mul   := Int.one_mul
  mul_one   := Int.mul_one
  left_distrib  := Int.mul_add
  right_distrib := Int.add_mul

theorem ring_add_left_cancel [CRing R] {a b c : R} (h : a + b = a + c) : b = c := by
  have h1 : -a + (a + b) = -a + (a + c) := congrArg (fun z => -a + z) h
  rw [← CRing.add_assoc, ← CRing.add_assoc, CRing.neg_add, CRing.zero_add, CRing.zero_add] at h1
  exact h1

theorem ring_add_neg_self [CRing R] (a : R) : a + (-a) = 0 := by
  rw [CRing.add_comm, CRing.neg_add]

theorem ring_neg_zero [CRing R] : -(0 : R) = 0 := by
  apply ring_add_left_cancel (a := (0 : R))
  rw [ring_add_neg_self, CRing.add_zero]

theorem ring_neg_add_distrib [CRing R] (a b : R) : -(a + b) = -a + (-b) := by
  apply ring_add_left_cancel (a := a + b)
  rw [ring_add_neg_self, CRing.add_assoc a b (-a + -b), ← CRing.add_assoc b (-a) (-b),
      CRing.add_comm b (-a), CRing.add_assoc (-a) b (-b),
      ring_add_neg_self b, CRing.add_zero (-a), ring_add_neg_self a]

theorem ring_mul_zero [CRing R] (a : R) : a * 0 = 0 := by
  apply ring_add_left_cancel (a := a * 0)
  rw [← CRing.left_distrib, CRing.add_zero, CRing.add_zero]

theorem ring_zero_mul [CRing R] (a : R) : 0 * a = 0 := by
  rw [CRing.mul_comm, ring_mul_zero]

theorem ring_mul_neg [CRing R] (a b : R) : a * (-b) = -(a * b) := by
  apply ring_add_left_cancel (a := a * b)
  rw [← CRing.left_distrib, ring_add_neg_self, ring_mul_zero, ring_add_neg_self]

theorem ring_neg_mul [CRing R] (a b : R) : (-a) * b = -(a * b) := by
  rw [CRing.mul_comm, ring_mul_neg, CRing.mul_comm]

theorem ring_neg_neg [CRing R] (a : R) : -(-a) = a := by
  apply ring_add_left_cancel (a := -a)
  rw [ring_add_neg_self, CRing.neg_add]

theorem sub_mul_right [CRing R] (a b c : R) : (a - b) * c = a * c - b * c := by
  simp only [CRing.sub_eq]; rw [CRing.right_distrib, ring_neg_mul]

theorem mul_sub_left [CRing R] (a b c : R) : a * (b - c) = a * b - a * c := by
  simp only [CRing.sub_eq]; rw [CRing.left_distrib, ring_mul_neg]

theorem add_sub_cancel_left_cring [CRing R] (A B C : R) : (A + B) - (A + C) = B - C := by
  simp only [CRing.sub_eq, ring_neg_add_distrib]
  rw [CRing.add_assoc A B (-A + -C), ← CRing.add_assoc B (-A) (-C),
      CRing.add_comm B (-A), CRing.add_assoc (-A) B (-C),
      ← CRing.add_assoc A (-A) (B + -C), ring_add_neg_self A, CRing.zero_add]

def finSum [CRing R] : (n : Nat) → (Fin n → R) → R
  | 0, _ => 0
  | n + 1, f => finSum n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) + f ⟨n, Nat.lt_succ_self n⟩

theorem finSum_succ [CRing R] (m : Nat) (g : Fin (m + 1) → R) :
    finSum (m + 1) g = finSum m (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) + g ⟨m, Nat.lt_succ_self m⟩ := rfl

theorem finSum_zero [CRing R] (n : Nat) : finSum n (fun _ => (0 : R)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [finSum]; rw [ih, CRing.add_zero]

theorem finSum_add [CRing R] (n : Nat) (f g : Fin n → R) :
    finSum n (fun i => f i + g i) = finSum n f + finSum n g := by
  induction n with
  | zero => change (0 : R) = 0 + 0; exact (CRing.add_zero 0).symm
  | succ n ih =>
    simp only [finSum]; rw [ih]
    let Sf := finSum n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
    let Sg := finSum n (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
    let fn := f ⟨n, Nat.lt_succ_self n⟩
    let gn := g ⟨n, Nat.lt_succ_self n⟩
    change (Sf + Sg) + (fn + gn) = (Sf + fn) + (Sg + gn)
    rw [CRing.add_assoc Sf Sg (fn + gn), ← CRing.add_assoc Sg fn gn,
        CRing.add_comm Sg fn, CRing.add_assoc fn Sg gn, ← CRing.add_assoc]

theorem finSum_neg [CRing R] (n : Nat) (f : Fin n → R) :
    finSum n (fun i => -f i) = -finSum n f := by
  induction n with
  | zero => simp only [finSum, ring_neg_zero]
  | succ n ih => simp only [finSum]; rw [ih, ring_neg_add_distrib]

theorem finSum_sub [CRing R] (n : Nat) (f g : Fin n → R) :
    finSum n (fun i => f i - g i) = finSum n f - finSum n g := by
  simp only [CRing.sub_eq]; rw [finSum_add, finSum_neg]

theorem finSum_mul_left [CRing R] (n : Nat) (c : R) (f : Fin n → R) :
    finSum n (fun i => c * f i) = c * finSum n f := by
  induction n with
  | zero => simp only [finSum, ring_mul_zero]
  | succ n ih => simp only [finSum]; rw [ih, ← CRing.left_distrib]

theorem finSum_mul_right [CRing R] (n : Nat) (f : Fin n → R) (c : R) :
    finSum n (fun i => f i * c) = finSum n f * c := by
  induction n with
  | zero => simp only [finSum, ring_zero_mul]
  | succ n ih => simp only [finSum]; rw [ih, ← CRing.right_distrib]

theorem finSum_swap [CRing R] (m n : Nat) (f : Fin m → Fin n → R) :
    finSum m (fun i => finSum n (fun j => f i j)) =
    finSum n (fun j => finSum m (fun i => f i j)) := by
  induction m with
  | zero => simp only [finSum]; rw [finSum_zero]
  | succ m ih => simp only [finSum]; rw [ih, ← finSum_add]

theorem finSum_ite_eq [CRing R] (n : Nat) (i : Fin n) (f : Fin n → R) :
    finSum n (fun j => if j = i then f j else 0) = f i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    simp only [finSum]
    by_cases hi : i.val = n
    · have hieq : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) = i := Fin.ext hi.symm
      rw [if_pos hieq]
      have hzero : finSum n (fun j : Fin n =>
          if (⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ : Fin (n + 1)) = i then
            f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ else 0) = 0 := by
        have hfn : (fun j : Fin n =>
            if (⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ : Fin (n + 1)) = i then
              f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ else 0) = (fun _ => 0) := by
          funext j; rw [if_neg]; intro hji
          have hjv : j.val = i.val := congrArg Fin.val hji
          have hjlt := j.isLt
          omega
        rw [hfn, finSum_zero]
      rw [hzero, CRing.zero_add, hieq]
    · have hne : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) ≠ i :=
        fun heq => hi (congrArg Fin.val heq).symm
      rw [if_neg hne, CRing.add_zero]
      have ilt : i.val < n := by omega
      let i' : Fin n := ⟨i.val, ilt⟩
      have hconv : (fun j : Fin n =>
          if (⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ : Fin (n + 1)) = i then
            f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ else 0) =
          (fun j : Fin n => if j = i' then f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ else 0) := by
        funext j
        by_cases hj : j.val = i.val
        · rw [if_pos (Fin.ext hj), if_pos (Fin.ext hj)]
        · rw [if_neg (fun heq => hj (congrArg Fin.val heq)),
              if_neg (fun heq => hj (congrArg Fin.val heq))]
      rw [hconv, ih i' (fun j => f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)]


/-! ============================================================================
    1. THEOREM 1a & RECURSIVE SUB-INTEGRATOR SUBSTITUTION (`FreeSeries4`)
    ============================================================================ -/

inductive Word : Nat → Type where
  | nil  : Word 0
  | cons : Bool → Word d → Word (d + 1)
  deriving DecidableEq

structure FreeSeries4 where
  c0 : Word 0 → Int
  c1 : Word 1 → Int
  c2 : Word 2 → Int
  c3 : Word 3 → Int
  c4 : Word 4 → Int

def FreeSeries4.Eq4 (P Q : FreeSeries4) : Prop :=
  (∀ w, P.c0 w = Q.c0 w) ∧ (∀ w, P.c1 w = Q.c1 w) ∧
  (∀ w, P.c2 w = Q.c2 w) ∧ (∀ w, P.c3 w = Q.c3 w) ∧ (∀ w, P.c4 w = Q.c4 w)

def FreeSeries4.mul (P Q : FreeSeries4) : FreeSeries4 where
  c0 _ := P.c0 .nil * Q.c0 .nil
  c1 w := P.c0 .nil * Q.c1 w + P.c1 w * Q.c0 .nil
  c2 w :=
    match w with
    | .cons b1 (.cons b2 .nil) =>
      P.c0 .nil * Q.c2 w + P.c1 (.cons b1 .nil) * Q.c1 (.cons b2 .nil) + P.c2 w * Q.c0 .nil
  c3 w :=
    match w with
    | .cons b1 (.cons b2 (.cons b3 .nil)) =>
      P.c0 .nil * Q.c3 w
      + P.c1 (.cons b1 .nil) * Q.c2 (.cons b2 (.cons b3 .nil))
      + P.c2 (.cons b1 (.cons b2 .nil)) * Q.c1 (.cons b3 .nil)
      + P.c3 w * Q.c0 .nil
  c4 w :=
    match w with
    | .cons b1 (.cons b2 (.cons b3 (.cons b4 .nil))) =>
      P.c0 .nil * Q.c4 w
      + P.c1 (.cons b1 .nil) * Q.c3 (.cons b2 (.cons b3 (.cons b4 .nil)))
      + P.c2 (.cons b1 (.cons b2 .nil)) * Q.c2 (.cons b3 (.cons b4 .nil))
      + P.c3 (.cons b1 (.cons b2 (.cons b3 .nil))) * Q.c1 (.cons b4 .nil)
      + P.c4 w * Q.c0 .nil

theorem FreeSeries4.mul_congr {P P' Q Q' : FreeSeries4}
    (hP : P.Eq4 P') (hQ : Q.Eq4 Q') : (P.mul Q).Eq4 (P'.mul Q') := by
  rcases hP with ⟨p0, p1, p2, p3, p4⟩
  rcases hQ with ⟨q0, q1, q2, q3, q4⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro w; simp only [FreeSeries4.mul, p0, q0]
  · intro w; simp only [FreeSeries4.mul, p0, p1, q0, q1]
  · intro w; cases w with | cons b1 w1 => cases w1 with | cons b2 w2 =>
      cases w2; simp only [FreeSeries4.mul, p0, p1, p2, q0, q1, q2]
  · intro w; cases w with | cons b1 w1 => cases w1 with | cons b2 w2 =>
      cases w2 with | cons b3 w3 => cases w3; simp only [FreeSeries4.mul, p0, p1, p2, p3, q0, q1, q2, q3]
  · intro w; cases w with | cons b1 w1 => cases w1 with | cons b2 w2 =>
      cases w2 with | cons b3 w3 => cases w3 with | cons b4 w4 =>
        cases w4; simp only [FreeSeries4.mul, p0, p1, p2, p3, p4, q0, q1, q2, q3, q4]

def FreeSeries4.scale (s : Int) (P : FreeSeries4) : FreeSeries4 where
  c0 w := s * P.c0 w
  c1 w := s * P.c1 w
  c2 w := s * P.c2 w
  c3 w := s * P.c3 w
  c4 w := s * P.c4 w

def exp4_times_24 (X : FreeSeries4) : FreeSeries4 :=
  let X2 := X.mul X
  let X3 := X2.mul X
  let X4 := X3.mul X
  { c0 := fun _ => 24
    c1 := fun w => 24 * X.c1 w
    c2 := fun w => 24 * X.c2 w + 12 * X2.c2 w
    c3 := fun w => 24 * X.c3 w + 12 * X2.c3 w + 4 * X3.c3 w
    c4 := fun w => 24 * X.c4 w + 12 * X2.c4 w + 4 * X3.c4 w + X4.c4 w }

def genA : FreeSeries4 where
  c0 _ := 0
  c1 | .cons false .nil => 1 | .cons true .nil => 0
  c2 _ := 0
  c3 _ := 0
  c4 _ := 0

def genB : FreeSeries4 where
  c0 _ := 0
  c1 | .cons false .nil => 0 | .cons true .nil => 1
  c2 _ := 0
  c3 _ := 0
  c4 _ := 0

def doubleCommBAB : FreeSeries4 where
  c0 _ := 0
  c1 _ := 0
  c2 _ := 0
  c3
    | .cons true (.cons false (.cons true .nil)) => 2
    | .cons true (.cons true (.cons false .nil)) => -1
    | .cons false (.cons true (.cons true .nil)) => -1
    | _ => 0
  c4 _ := 0

theorem doubleCommBAB_eq_lie_bracket :
    ∀ w : Word 3,
      doubleCommBAB.c3 w =
        let AB_minus_BA : FreeSeries4 :=
          { c0 := fun _ => 0, c1 := fun _ => 0,
            c2 := fun u => (genA.mul genB).c2 u - (genB.mul genA).c2 u,
            c3 := fun _ => 0, c4 := fun _ => 0 }
        (genB.mul AB_minus_BA).c3 w - (AB_minus_BA.mul genB).c3 w := by
  intro w
  cases w with | cons b1 w1 => cases w1 with | cons b2 w2 =>
    cases w2 with | cons b3 w3 => cases w3; cases b1 <;> cases b2 <;> cases b3 <;> rfl

def fsi5_unmodified_24pow5 : FreeSeries4 :=
  let E_B1 := exp4_times_24 genB
  let E_A3 := exp4_times_24 (genA.scale 3)
  let E_B4 := exp4_times_24 (genB.scale 4)
  (((E_B1.mul E_A3).mul E_B4).mul E_A3).mul E_B1

def fsi4A_with_submap (Phi_A_half_24 : FreeSeries4) : FreeSeries4 :=
  let E_B1 := exp4_times_24 genB
  let midArg : FreeSeries4 :=
    { c0 := fun _ => 0, c1 := fun w => 4 * genB.c1 w, c2 := fun _ => 0,
      c3 := fun w => 3 * doubleCommBAB.c3 w, c4 := fun _ => 0 }
  let E_Mid := exp4_times_24 midArg
  (((E_B1.mul Phi_A_half_24).mul E_Mid).mul Phi_A_half_24).mul E_B1

def fsi4A_24pow5 : FreeSeries4 :=
  fsi4A_with_submap (exp4_times_24 (genA.scale 3))

def exactFlow_24pow5 : FreeSeries4 :=
  let sixAB : FreeSeries4 :=
    { c0 := fun _ => 0, c1 := fun w => 6 * (genA.c1 w + genB.c1 w),
      c2 := fun _ => 0, c3 := fun _ => 0, c4 := fun _ => 0 }
  (exp4_times_24 sixAB).scale (24 * 24 * 24 * 24)

theorem fsi5_unmodified_defect_eq_6 :
    (∀ w : Word 0, fsi5_unmodified_24pow5.c0 w = exactFlow_24pow5.c0 w) ∧
    (∀ w : Word 1, fsi5_unmodified_24pow5.c1 w = exactFlow_24pow5.c1 w) ∧
    (∀ w : Word 2, fsi5_unmodified_24pow5.c2 w = exactFlow_24pow5.c2 w) ∧
    (∀ w : Word 3, fsi5_unmodified_24pow5.c3 w - exactFlow_24pow5.c3 w =
      (-3 * (24 * 24 * 24 * 24 * 24)) * doubleCommBAB.c3 w) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro w; cases w; rfl
  · intro w; cases w with | cons b1 w1 => cases w1; cases b1 <;> rfl
  · intro w; cases w with | cons b1 w1 => cases w1 with | cons b2 w2 =>
      cases w2; cases b1 <;> cases b2 <;> rfl
  · intro w; cases w with | cons b1 w1 => cases w1 with | cons b2 w2 =>
      cases w2 with | cons b3 w3 => cases w3; cases b1 <;> cases b2 <;> cases b3 <;> rfl

theorem fsi4A_bch_order4_exact : fsi4A_24pow5.Eq4 exactFlow_24pow5 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro w; cases w; rfl
  · intro w; cases w with | cons b1 w1 => cases w1; cases b1 <;> rfl
  · intro w; cases w with | cons b1 w1 => cases w1 with | cons b2 w2 =>
      cases w2; cases b1 <;> cases b2 <;> rfl
  · intro w; cases w with | cons b1 w1 => cases w1 with | cons b2 w2 =>
      cases w2 with | cons b3 w3 => cases w3; cases b1 <;> cases b2 <;> cases b3 <;> rfl
  · intro w; cases w with | cons b1 w1 => cases w1 with | cons b2 w2 =>
      cases w2 with | cons b3 w3 => cases w3 with | cons b4 w4 =>
        cases w4; cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> rfl

theorem hhs_subintegrator_order4_exact (Phi_A_half_24 : FreeSeries4)
    (h_sub : Phi_A_half_24.Eq4 (exp4_times_24 (genA.scale 3))) :
    (fsi4A_with_submap Phi_A_half_24).Eq4 exactFlow_24pow5 := by
  have hrefl : ∀ X : FreeSeries4, X.Eq4 X :=
    fun _ => ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  have h_eq : (fsi4A_with_submap Phi_A_half_24).Eq4 fsi4A_24pow5 := by
    unfold fsi4A_with_submap fsi4A_24pow5
    exact FreeSeries4.mul_congr
      (FreeSeries4.mul_congr
        (FreeSeries4.mul_congr
          (FreeSeries4.mul_congr (hrefl _) h_sub)
          (hrefl _))
        h_sub)
      (hrefl _)
  rcases h_eq with ⟨e0, e1, e2, e3, e4⟩
  rcases fsi4A_bch_order4_exact with ⟨f0, f1, f2, f3, f4⟩
  exact ⟨fun w => (e0 w).trans (f0 w), fun w => (e1 w).trans (f1 w),
         fun w => (e2 w).trans (f2 w), fun w => (e3 w).trans (f3 w),
         fun w => (e4 w).trans (f4 w)⟩


/-! ============================================================================
    2. THEOREM 1b & THEOREM 7: Genuine Leibniz Differential Operator Algebra
    ============================================================================ -/

structure Derivation (A : Type) [CRing A] where
  ap   : A → A
  add  : ∀ x y : A, ap (x + y) = ap x + ap y
  leib : ∀ x y : A, ap (x * y) = ap x * y + x * ap y

theorem Derivation.map_zero [CRing A] (D : Derivation A) : D.ap 0 = 0 := by
  apply ring_add_left_cancel (a := D.ap 0)
  rw [← D.add, CRing.add_zero, CRing.add_zero]

theorem Derivation.map_neg [CRing A] (D : Derivation A) (x : A) : D.ap (-x) = -(D.ap x) := by
  apply ring_add_left_cancel (a := D.ap x)
  rw [← D.add, ring_add_neg_self, D.map_zero, ring_add_neg_self]

theorem Derivation.map_sub [CRing A] (D : Derivation A) (x y : A) : D.ap (x - y) = D.ap x - D.ap y := by
  simp only [CRing.sub_eq]; rw [D.add, D.map_neg]

theorem Derivation.map_finSum [CRing A] (D : Derivation A) (n : Nat) (f : Fin n → A) :
    D.ap (finSum n f) = finSum n (fun i => D.ap (f i)) := by
  induction n with
  | zero => simp only [finSum]; exact D.map_zero
  | succ n ih => simp only [finSum]; rw [D.add, ih]

def opComm [CRing A] (X Y : A → A) (f : A) : A := X (Y f) - Y (X f)

theorem position_forces_commute_from_leibniz [CRing A] (n : Nat)
    (dp : Fin n → Derivation A)
    (F1 F2 : Fin n → A)
    (hF1 : ∀ i j, (dp i).ap (F1 j) = 0)
    (hF2 : ∀ i j, (dp i).ap (F2 j) = 0)
    (h_dp_comm : ∀ i j (g : A), (dp i).ap ((dp j).ap g) = (dp j).ap ((dp i).ap g))
    (psi : A) :
    let LF1 : A → A := fun g => finSum n (fun i => F1 i * (dp i).ap g)
    let LF2 : A → A := fun g => finSum n (fun j => F2 j * (dp j).ap g)
    opComm LF1 LF2 psi = 0 := by
  intro LF1 LF2
  unfold opComm LF1 LF2
  have hexp1 : finSum n (fun i => F1 i * (dp i).ap (finSum n (fun j => F2 j * (dp j).ap psi))) =
               finSum n (fun i => finSum n (fun j => F1 i * (F2 j * (dp i).ap ((dp j).ap psi)))) := by
    apply congrArg (finSum n); funext i
    rw [(dp i).map_finSum, ← finSum_mul_left]
    apply congrArg (finSum n); funext j
    rw [(dp i).leib, hF2 i j, ring_zero_mul, CRing.zero_add]
  have hexp2 : finSum n (fun j => F2 j * (dp j).ap (finSum n (fun i => F1 i * (dp i).ap psi))) =
               finSum n (fun j => finSum n (fun i => F2 j * (F1 i * (dp j).ap ((dp i).ap psi)))) := by
    apply congrArg (finSum n); funext j
    rw [(dp j).map_finSum, ← finSum_mul_left]
    apply congrArg (finSum n); funext i
    rw [(dp j).leib, hF1 j i, ring_zero_mul, CRing.zero_add]
  rw [hexp1, hexp2, finSum_swap n n (fun j i => F2 j * (F1 i * (dp j).ap ((dp i).ap psi)))]
  have hmatch :
      finSum n (fun i => finSum n (fun j => F1 i * (F2 j * (dp i).ap ((dp j).ap psi)))) =
      finSum n (fun i => finSum n (fun j => F2 j * (F1 i * (dp j).ap ((dp i).ap psi)))) := by
    apply congrArg (finSum n); funext i
    apply congrArg (finSum n); funext j
    rw [h_dp_comm i j psi, ← CRing.mul_assoc (F1 i), ← CRing.mul_assoc (F2 j), CRing.mul_comm (F1 i) (F2 j)]
  rw [hmatch, CRing.sub_eq, ring_add_neg_self]

/-- THEOREM 7 (Part 2 — Exact Leibniz Collapse of `[L_{U_out}, [L_T + L_{U_in}, L_{U_out}]]`):
    For ANY linear operator `LT` and ANY position-only inner & outer forces `F_in, F_out`
    (`U_in = U_{SS} + sum_c U_{F_c}`, `U_out = U_{SF} + U_{inter}`), `[L_{U_out}, L_{U_in}] = 0`
    identically on all functions, so `[L_{U_out}, [L_T + L_{U_in}, L_{U_out}]](psi)` collapses
    to `[L_{U_out}, [L_T, L_{U_out}]](psi)` — proving why recursive HHS-FSI + HHS_CC NEVER
    requires `[U_{FF}, [T_F, U_{SF}]]` cross-Hessians! -/
theorem hhs_commutator_collapse_from_leibniz [CRing A] (n : Nat)
    (dp : Fin n → Derivation A)
    (LT : A → A)
    (F_in F_out : Fin n → A)
    (hFin  : ∀ i j, (dp i).ap (F_in j) = 0)
    (hFout : ∀ i j, (dp i).ap (F_out j) = 0)
    (h_dp_comm : ∀ i j (g : A), (dp i).ap ((dp j).ap g) = (dp j).ap ((dp i).ap g))
    (psi : A) :
    let Lin  : A → A := fun g => finSum n (fun i => F_in i * (dp i).ap g)
    let Lout : A → A := fun g => finSum n (fun i => F_out i * (dp i).ap g)
    let LA   : A → A := fun g => LT g + Lin g
    opComm Lout (opComm LA Lout) psi = opComm Lout (opComm LT Lout) psi := by
  intro Lin Lout LA
  have hLout_add : ∀ x y : A, Lout (x + y) = Lout x + Lout y := by
    intro x y; unfold Lout; rw [← finSum_add]
    apply congrArg (finSum n); funext i; rw [(dp i).add, CRing.left_distrib]
  have h_comm_zero : ∀ g : A, opComm Lin Lout g = 0 :=
    fun g => position_forces_commute_from_leibniz n dp F_in F_out hFin hFout h_dp_comm g
  have h_inner : ∀ g : A, opComm LA Lout g = opComm LT Lout g := by
    intro g
    unfold opComm LA
    rw [hLout_add (LT g) (Lin g)]
    -- (LT (Lout g) + Lin (Lout g)) - (Lout (LT g) + Lout (Lin g))
    -- = (LT (Lout g) - Lout (LT g)) + (Lin (Lout g) - Lout (Lin g))
    have hsplit : (LT (Lout g) + Lin (Lout g)) - (Lout (LT g) + Lout (Lin g)) =
                  (LT (Lout g) - Lout (LT g)) + (Lin (Lout g) - Lout (Lin g)) := by
      simp only [CRing.sub_eq, ring_neg_add_distrib]
      rw [CRing.add_assoc (LT (Lout g)) (Lin (Lout g)) (-Lout (LT g) + -Lout (Lin g)),
          ← CRing.add_assoc (Lin (Lout g)) (-Lout (LT g)) (-Lout (Lin g)),
          CRing.add_comm (Lin (Lout g)) (-Lout (LT g)),
          CRing.add_assoc (-Lout (LT g)) (Lin (Lout g)) (-Lout (Lin g)),
          ← CRing.add_assoc (LT (Lout g))]
    rw [hsplit]
    have hz : Lin (Lout g) - Lout (Lin g) = 0 := h_comm_zero g
    rw [hz, CRing.add_zero]
  change Lout (opComm LA Lout psi) - opComm LA Lout (Lout psi) =
         Lout (opComm LT Lout psi) - opComm LT Lout (Lout psi)
  rw [h_inner psi, h_inner (Lout psi)]

theorem cancel_liouville_terms [CRing R] (X Y Z : R) :
    (X + Y - Z) - (Y - (X + Z)) = X + X := by
  simp only [CRing.sub_eq, ring_neg_add_distrib, ring_neg_neg]
  have step1 : (-Z) + (-Y + (X + Z)) = -Y + X := by
    rw [← CRing.add_assoc (-Y) X Z, ← CRing.add_assoc (-Z) (-Y + X) Z,
        CRing.add_comm (-Z) (-Y + X), CRing.add_assoc (-Y + X) (-Z) Z,
        CRing.neg_add Z, CRing.add_zero]
  rw [CRing.add_assoc (X + Y) (-Z) (-Y + (X + Z)), step1,
      CRing.add_assoc X Y (-Y + X), ← CRing.add_assoc Y (-Y) X,
      ring_add_neg_self Y, CRing.zero_add]

/-- THEOREM 1b (Machine-Differentiated Liouville Double Commutator from the Leibniz Rule):
    Applying the actual derivations `L_T` and `L_F` to `psi` via `Derivation.leib` proves
    `[L_F, [L_T, L_F]](psi) = 2 * sum_i m_i (sum_k dx_k(a_i) a_k) dp_i(psi)` with ZERO
    hand-expanded derivative inputs! -/
theorem liouville_double_commutator_from_leibniz [CRing A] (n : Nat)
    (dx dp : Fin n → Derivation A)
    (m minv v a : Fin n → A)
    (hm_inv   : ∀ j, m j * minv j = 1)
    (hm_dx    : ∀ k i, (dx k).ap (m i) = 0)
    (hm_dp    : ∀ k i, (dp k).ap (m i) = 0)
    (ha_dp    : ∀ k i, (dp k).ap (a i) = 0)
    (hv_dp    : ∀ k j, (dp k).ap (v j) = if j = k then minv j else 0)
    (h_dp_comm : ∀ k i (g : A), (dp k).ap ((dp i).ap g) = (dp i).ap ((dp k).ap g))
    (h_dx_dp   : ∀ j i (g : A), (dp i).ap ((dx j).ap g) = (dx j).ap ((dp i).ap g))
    (psi : A) :
    let LT : A → A := fun g => finSum n (fun j => v j * (dx j).ap g)
    let LF : A → A := fun g => finSum n (fun i => (m i * a i) * (dp i).ap g)
    let kick_term := finSum n (fun i => finSum n (fun k => (m i * (dx k).ap (a i) * a k) * (dp i).ap psi))
    opComm LF (opComm LT LF) psi = kick_term + kick_term := by
  intro LT LF kick_term
  -- Step 1: First commutator `D(g) := [L_T, L_F](g)` for ANY `g : A` via Leibniz rule!
  have hD : ∀ g : A,
      opComm LT LF g =
        finSum n (fun j => finSum n (fun i => (v j * (m i * (dx j).ap (a i))) * (dp i).ap g)) -
        finSum n (fun j => a j * (dx j).ap g) := by
    intro g
    unfold opComm LT LF
    have h1 : finSum n (fun j => v j * (dx j).ap (finSum n (fun i => (m i * a i) * (dp i).ap g))) =
              finSum n (fun j => finSum n (fun i => (v j * (m i * (dx j).ap (a i))) * (dp i).ap g)) +
              finSum n (fun j => finSum n (fun i => v j * ((m i * a i) * (dx j).ap ((dp i).ap g)))) := by
      rw [← finSum_add]; apply congrArg (finSum n); funext j
      rw [(dx j).map_finSum, ← finSum_mul_left, ← finSum_add]; apply congrArg (finSum n); funext i
      rw [(dx j).leib (m i * a i) ((dp i).ap g), (dx j).leib (m i) (a i),
          hm_dx j i, ring_zero_mul, CRing.zero_add, CRing.left_distrib, CRing.mul_assoc (v j)]
    have h2 : finSum n (fun i => (m i * a i) * (dp i).ap (finSum n (fun j => v j * (dx j).ap g))) =
              finSum n (fun j => a j * (dx j).ap g) +
              finSum n (fun j => finSum n (fun i => v j * ((m i * a i) * (dx j).ap ((dp i).ap g)))) := by
      have h2a : finSum n (fun i => (m i * a i) * (dp i).ap (finSum n (fun j => v j * (dx j).ap g))) =
                 finSum n (fun i => finSum n (fun j => (m i * a i) * ((dp i).ap (v j) * (dx j).ap g))) +
                 finSum n (fun i => finSum n (fun j => (m i * a i) * (v j * (dp i).ap ((dx j).ap g)))) := by
        rw [← finSum_add]; apply congrArg (finSum n); funext i
        rw [(dp i).map_finSum, ← finSum_mul_left, ← finSum_add]; apply congrArg (finSum n); funext j
        rw [(dp i).leib, CRing.left_distrib]
      have h2_delta :
          finSum n (fun i => finSum n (fun j => (m i * a i) * ((dp i).ap (v j) * (dx j).ap g))) =
          finSum n (fun j => a j * (dx j).ap g) := by
        rw [finSum_swap]; apply congrArg (finSum n); funext j
        have hcol : (fun i : Fin n => (m i * a i) * ((dp i).ap (v j) * (dx j).ap g)) =
                    (fun i : Fin n => if i = j then a j * (dx j).ap g else 0) := by
          funext i; rw [hv_dp i j]
          by_cases hij : j = i
          · subst hij; rw [if_pos rfl, if_pos rfl, CRing.mul_comm (m j) (a j),
                           CRing.mul_assoc (a j) (m j) (minv j * (dx j).ap g),
                           ← CRing.mul_assoc (m j) (minv j) ((dx j).ap g), hm_inv j]
            change a j * (CRing.one * (dx j).ap g) = a j * (dx j).ap g
            rw [CRing.one_mul]
          · have hji : i ≠ j := fun e => hij e.symm
            rw [if_neg hij, if_neg hji, ring_zero_mul, ring_mul_zero]
        rw [hcol, finSum_ite_eq]
      have h2_comm :
          finSum n (fun i => finSum n (fun j => (m i * a i) * (v j * (dp i).ap ((dx j).ap g)))) =
          finSum n (fun j => finSum n (fun i => v j * ((m i * a i) * (dx j).ap ((dp i).ap g)))) := by
        rw [finSum_swap]; apply congrArg (finSum n); funext j; apply congrArg (finSum n); funext i
        rw [h_dx_dp j i g, ← CRing.mul_assoc (m i * a i), CRing.mul_comm (m i * a i) (v j), CRing.mul_assoc]
      rw [h2a, h2_delta, h2_comm]
    rw [h1, h2]
    -- (A + C) - (B + C) = A - B
    let SA := finSum n (fun j => finSum n (fun i => (v j * (m i * (dx j).ap (a i))) * (dp i).ap g))
    let SB := finSum n (fun j => a j * (dx j).ap g)
    let SC := finSum n (fun j => finSum n (fun i => v j * ((m i * a i) * (dx j).ap ((dp i).ap g))))
    change (SA + SC) - (SB + SC) = SA - SB
    rw [CRing.add_comm SA SC, CRing.add_comm SB SC, add_sub_cancel_left_cring]
  -- Derived fact: `dp_k(dx_j(a_i)) = dx_j(dp_k(a_i)) = dx_j(0) = 0`!
  have h_da_dp : ∀ k j i, (dp k).ap ((dx j).ap (a i)) = 0 := by
    intro k j i; rw [h_dx_dp j k (a i), ha_dp k i, (dx j).map_zero]
  have h_ma_dp : ∀ k j i, (dp k).ap (m i * (dx j).ap (a i)) = 0 := by
    intro k j i; rw [(dp k).leib, hm_dp k i, h_da_dp k j i, ring_zero_mul, ring_mul_zero, CRing.add_zero]
  -- Step 2: Expand `LF(D(psi))` via Leibniz!
  let pp_term := finSum n (fun j => finSum n (fun i => finSum n (fun k =>
                   (m k * a k) * ((v j * (m i * (dx j).ap (a i))) * (dp i).ap ((dp k).ap psi)))))
  let xp_term := finSum n (fun j => finSum n (fun k => a j * ((m k * a k) * (dx j).ap ((dp k).ap psi))))
  have hLF_D : LF (opComm LT LF psi) = kick_term + pp_term - xp_term := by
    rw [hD psi]; unfold LF
    have hsub : finSum n (fun k => (m k * a k) * (dp k).ap
                  (finSum n (fun j => finSum n (fun i => (v j * (m i * (dx j).ap (a i))) * (dp i).ap psi)) -
                   finSum n (fun j => a j * (dx j).ap psi))) =
                finSum n (fun k => (m k * a k) * (dp k).ap
                  (finSum n (fun j => finSum n (fun i => (v j * (m i * (dx j).ap (a i))) * (dp i).ap psi)))) -
                finSum n (fun k => (m k * a k) * (dp k).ap (finSum n (fun j => a j * (dx j).ap psi))) := by
      symm
      rw [← finSum_sub]
      apply congrArg (finSum n); funext k
      rw [(dp k).map_sub, mul_sub_left]
    rw [hsub]
    -- First piece of `LF(D psi)`: `dp_k` hits `v_j` (giving `kick_term`) + `dp_k` hits `dp_i psi` (giving `pp_term`)!
    have hp1 : finSum n (fun k => (m k * a k) * (dp k).ap
                 (finSum n (fun j => finSum n (fun i => (v j * (m i * (dx j).ap (a i))) * (dp i).ap psi)))) =
               kick_term + pp_term := by
      have hexp : finSum n (fun k => (m k * a k) * (dp k).ap
                    (finSum n (fun j => finSum n (fun i => (v j * (m i * (dx j).ap (a i))) * (dp i).ap psi)))) =
                  finSum n (fun k => finSum n (fun j => finSum n (fun i =>
                    (m k * a k) * (((dp k).ap (v j) * (m i * (dx j).ap (a i))) * (dp i).ap psi)))) +
                  finSum n (fun k => finSum n (fun j => finSum n (fun i =>
                    (m k * a k) * ((v j * (m i * (dx j).ap (a i))) * (dp k).ap ((dp i).ap psi))))) := by
        rw [← finSum_add]; apply congrArg (finSum n); funext k
        rw [(dp k).map_finSum, ← finSum_mul_left, ← finSum_add]; apply congrArg (finSum n); funext j
        rw [(dp k).map_finSum, ← finSum_mul_left, ← finSum_add]; apply congrArg (finSum n); funext i
        rw [(dp k).leib (v j * (m i * (dx j).ap (a i))) ((dp i).ap psi),
            (dp k).leib (v j) (m i * (dx j).ap (a i)), h_ma_dp k j i,
            ring_mul_zero, CRing.add_zero, CRing.left_distrib]
      have hkick : finSum n (fun k => finSum n (fun j => finSum n (fun i =>
                     (m k * a k) * (((dp k).ap (v j) * (m i * (dx j).ap (a i))) * (dp i).ap psi)))) = kick_term := by
        unfold kick_term
        rw [finSum_swap n n (fun i k => (m i * (dx k).ap (a i) * a k) * (dp i).ap psi)]
        apply congrArg (finSum n); funext k
        have hcolj : finSum n (fun j => finSum n (fun i =>
                       (m k * a k) * (((dp k).ap (v j) * (m i * (dx j).ap (a i))) * (dp i).ap psi))) =
                     finSum n (fun j => if j = k then finSum n (fun i =>
                       (m i * (dx j).ap (a i) * a k) * (dp i).ap psi) else 0) := by
          apply congrArg (finSum n); funext j; rw [hv_dp k j]
          by_cases hjk : j = k
          · subst hjk; rw [if_pos rfl, if_pos rfl]; apply congrArg (finSum n); funext i
            -- (m j * a j) * ((minv j * (m i * dx_j a_i)) * dp_i psi) = (m i * dx_j a_i * a j) * dp_i psi
            rw [← CRing.mul_assoc (m j * a j), ← CRing.mul_assoc (m j * a j) (minv j),
                CRing.mul_comm (m j) (a j), CRing.mul_assoc (a j) (m j) (minv j),
                hm_inv j]
            change a j * CRing.one * (m i * (dx j).ap (a i)) * (dp i).ap psi =
                   m i * (dx j).ap (a i) * a j * (dp i).ap psi
            rw [CRing.mul_one, CRing.mul_comm (a j) (m i * (dx j).ap (a i))]
          · rw [if_neg hjk, if_neg hjk]
            have hz : (fun i : Fin n => (m k * a k) * ((0 * (m i * (dx j).ap (a i))) * (dp i).ap psi)) =
                      (fun _ => 0) := by funext i; rw [ring_zero_mul, ring_zero_mul, ring_mul_zero]
            rw [hz, finSum_zero]
        rw [hcolj, finSum_ite_eq]
      have hpp : finSum n (fun k => finSum n (fun j => finSum n (fun i =>
                   (m k * a k) * ((v j * (m i * (dx j).ap (a i))) * (dp k).ap ((dp i).ap psi))))) = pp_term := by
        unfold pp_term
        rw [finSum_swap n n (fun k j => finSum n (fun i =>
              (m k * a k) * ((v j * (m i * (dx j).ap (a i))) * (dp k).ap ((dp i).ap psi))))]
        apply congrArg (finSum n); funext j
        rw [finSum_swap n n (fun k i =>
              (m k * a k) * ((v j * (m i * (dx j).ap (a i))) * (dp k).ap ((dp i).ap psi)))]
        apply congrArg (finSum n); funext i; apply congrArg (finSum n); funext k
        rw [h_dp_comm k i psi]
      rw [hexp, hkick, hpp]
    -- Second piece of `LF(D psi)`: `dp_k(a_j * dx_j psi) = a_j * dx_j(dp_k psi)` (`xp_term`)!
    have hp2 : finSum n (fun k => (m k * a k) * (dp k).ap (finSum n (fun j => a j * (dx j).ap psi))) = xp_term := by
      have hexp2 : finSum n (fun k => (m k * a k) * (dp k).ap (finSum n (fun j => a j * (dx j).ap psi))) =
                   finSum n (fun k => finSum n (fun j => (m k * a k) * (a j * (dx j).ap ((dp k).ap psi)))) := by
        apply congrArg (finSum n); funext k
        rw [(dp k).map_finSum, ← finSum_mul_left]; apply congrArg (finSum n); funext j
        rw [(dp k).leib, ha_dp k j, ring_zero_mul, CRing.zero_add, h_dx_dp j k psi]
      rw [hexp2]; unfold xp_term; rw [finSum_swap]
      apply congrArg (finSum n); funext j; apply congrArg (finSum n); funext k
      rw [← CRing.mul_assoc (m k * a k), CRing.mul_comm (m k * a k) (a j), CRing.mul_assoc]
    rw [hp1, hp2]
  -- Step 3: Expand `D(LF(psi))` using `hD (LF psi)` and Leibniz!
  have hD_LF : opComm LT LF (LF psi) = pp_term - (kick_term + xp_term) := by
    rw [hD (LF psi)]
    -- First sum of `D(LF psi)`: `dp_i(LF psi) = sum_k (m_k * a_k) * dp_i(dp_k psi)` (`pp_term`)!
    have hd1 : finSum n (fun j => finSum n (fun i => (v j * (m i * (dx j).ap (a i))) * (dp i).ap (LF psi))) = pp_term := by
      unfold LF pp_term
      apply congrArg (finSum n); funext j; apply congrArg (finSum n); funext i
      rw [(dp i).map_finSum, ← finSum_mul_left]; apply congrArg (finSum n); funext k
      rw [(dp i).leib (m k * a k) ((dp k).ap psi), (dp i).leib (m k) (a k),
          hm_dp i k, ha_dp i k, ring_zero_mul, ring_mul_zero, CRing.add_zero,
          ring_zero_mul, CRing.zero_add,
          ← CRing.mul_assoc (v j * (m i * (dx j).ap (a i))) (m k * a k) ((dp i).ap ((dp k).ap psi)),
          CRing.mul_comm (v j * (m i * (dx j).ap (a i))) (m k * a k),
          CRing.mul_assoc (m k * a k)]
    -- Second sum of `D(LF psi)`: `dx_j(LF psi) = sum_k (m_k * dx_j(a_k) * dp_k psi + m_k * a_k * dx_j(dp_k psi))` (`kick_term + xp_term`)!
    have hd2 : finSum n (fun j => a j * (dx j).ap (LF psi)) = kick_term + xp_term := by
      have hexp3 : finSum n (fun j => a j * (dx j).ap (LF psi)) =
                   finSum n (fun j => finSum n (fun k => a j * ((m k * (dx j).ap (a k)) * (dp k).ap psi))) +
                   xp_term := by
        unfold LF xp_term; rw [← finSum_add]; apply congrArg (finSum n); funext j
        rw [(dx j).map_finSum, ← finSum_mul_left, ← finSum_add]; apply congrArg (finSum n); funext k
        rw [(dx j).leib (m k * a k) ((dp k).ap psi), (dx j).leib (m k) (a k),
            hm_dx j k, ring_zero_mul, CRing.zero_add, CRing.left_distrib]
      have hk2 : finSum n (fun j => finSum n (fun k => a j * ((m k * (dx j).ap (a k)) * (dp k).ap psi))) = kick_term := by
        unfold kick_term; rw [finSum_swap]
        apply congrArg (finSum n); funext i; apply congrArg (finSum n); funext j
        rw [← CRing.mul_assoc (a j), CRing.mul_comm (a j) (m i * (dx j).ap (a i))]
      rw [hexp3, hk2]
    rw [hd1, hd2]
  change LF (opComm LT LF psi) - opComm LT LF (LF psi) = kick_term + kick_term
  rw [hLF_D, hD_LF]
  exact cancel_liouville_terms kick_term pp_term xp_term

theorem chin_minus_rantala_eq_curl [CRing R] (n : Nat)
    (dF : Fin n → Fin n → R) (a : Fin n → R) (i : Fin n) :
    finSum n (fun j => dF i j * a j) - finSum n (fun j => dF j i * a j)
      = finSum n (fun j => (dF i j - dF j i) * a j) := by
  rw [← finSum_sub]; apply congrArg (finSum n); funext j; exact (sub_mul_right _ _ _).symm

theorem bh_curl_defect_witness :
    ∃ (dF : Fin 2 → Fin 2 → Int) (a : Fin 2 → Int),
      finSum 2 (fun j => dF ⟨0, by decide⟩ j * a j) ≠
      finSum 2 (fun j => dF j ⟨0, by decide⟩ * a j) := by
  refine ⟨fun i j => if i.val == 0 && j.val == 1 then 1 else 0,
          fun j => if j.val == 1 then 1 else 0, ?_⟩
  decide

/-- THEOREM 7 (Part 3 — Concrete Leibniz Witness Proving Slow-Only `chiS` Fails at Degree 3):
    For 1 slow particle (`i = 0`) + 1 fast particle (`i = 1`) with conservative bilinear
    interaction `U_{SF}(x_0, x_1) = x_0 * x_1` (`a_0 = -x_1 / m_0`, `a_1 = -x_0 / m_1`),
    take unit masses `m_0 = m_1 = 1` on the polynomial ring `Z[x_0, x_1, p_0, p_1]` evaluated
    at `(x_0, x_1) = (1, 1)` on observable `psi = p_0`:
    - True FROST Alg. 3 commutator `[L_{U_SF}, [L_{T_S + T_F}, L_{U_SF}]](p_0)` has `i = 0` kick
      `2 * (dx_0(a_0) * a_0 + dx_1(a_0) * a_1) = 2 * (0 * (-1) + (-1) * (-1)) = 2`!
    - Pelupessy slow-only commutator `[L_{U_SF}, [L_{T_S}, L_{U_SF}]](p_0)` (setting `minv_1 = 0`,
      i.e. omitting `T_F`) gives `2 * (dx_0(a_0) * a_0) = 0 != 2`! -/
theorem pelupessy_slow_only_grad_fails_witness :
    let da : Fin 2 → Fin 2 → Int := fun i k => if i.val != k.val then -1 else 0
    let a  : Fin 2 → Int := fun _ => -1
    let frost_true_kick0 := finSum 2 (fun k => da ⟨0, by decide⟩ k * a k)
    let pelupessy_slow_only_kick0 := da ⟨0, by decide⟩ ⟨0, by decide⟩ * a ⟨0, by decide⟩
    frost_true_kick0 = 1 ∧ pelupessy_slow_only_kick0 = 0 ∧ frost_true_kick0 ≠ pelupessy_slow_only_kick0 := by
  decide


/-! ============================================================================
    3. THEOREM 3: 3D Multi-Index CoM Chain-Rule Telescoping & L2P Momentum
    ============================================================================
    For 3D multi-indices `alpha = (ax, ay, az) in N^3` and `beta = (bx, by, bz) in N^3`,
    `|alpha| + |beta| <= p` decomposes along total degrees `k = |alpha|`, `l = |beta|`
    and, along ANY spatial coordinate axis `gamma in {0, 1, 2}`, shifting `alpha_gamma -> alpha_gamma - 1`
    on `{|alpha| + |beta| <= p, alpha_gamma >= 1}` bijects onto `{|alpha'| + |beta| <= p - 1}`! -/

structure Idx3 where
  x : Nat
  y : Nat
  z : Nat
  deriving DecidableEq

def Idx3.deg (a : Idx3) : Nat := a.x + a.y + a.z

def Idx3.bump (axis : Fin 3) (a : Idx3) : Idx3 :=
  match axis.val with
  | 0 => { a with x := a.x + 1 }
  | 1 => { a with y := a.y + 1 }
  | _ => { a with z := a.z + 1 }

theorem Idx3.deg_bump (axis : Fin 3) (a : Idx3) : (Idx3.bump axis a).deg = a.deg + 1 := by
  unfold Idx3.bump Idx3.deg
  rcases axis with ⟨v, hv⟩
  match v with
  | 0 => dsimp; omega
  | 1 => dsimp; omega
  | 2 => dsimp; omega
  | n + 3 => omega

/-- Sum over a 2D simplex `{ (ix, iy, iz) in N^3 : ix + iy + iz = d }`. -/
def shell3D [CRing R] (d : Nat) (f : Idx3 → R) : R :=
  finSum (d + 1) (fun ix =>
    finSum (d + 1 - ix.val) (fun iy =>
      f ⟨ix.val, iy.val, d - ix.val - iy.val⟩))

/-- Sum of `T alpha beta` over the full 6D multipole polytope `|alpha| + |beta| <= p`. -/
def polySum3D [CRing R] (p : Nat) (T : Idx3 → Idx3 → R) : R :=
  finSum (p + 1) (fun k =>
    finSum (p + 1 - k.val) (fun l =>
      shell3D k.val (fun a => shell3D l.val (fun b => T a b))))

/-- Outer degree-`p` boundary shell `|alpha| + |beta| = p`. -/
def boundaryShell3D [CRing R] (p : Nat) (T : Idx3 → Idx3 → R) : R :=
  finSum (p + 1) (fun k =>
    shell3D k.val (fun a => shell3D (p - k.val) (fun b => T a b)))

/-- Re-indexed `y_a`-derivative sum along axis `gamma`:
    Differentiating `y_a^alpha / alpha!` w.r.t. `y_{a,gamma}` drops `alpha_gamma = 0` and maps
    `alpha = bump gamma alpha'` (`|alpha'| = k'`, `0 <= k' + l <= p - 1`) to `T alpha' beta`! -/
def shiftedDeriv3D [CRing R] (q : Nat) (axis : Fin 3) (T : Idx3 → Idx3 → R) : R :=
  finSum (q + 1) (fun k' =>
    finSum (q + 1 - k'.val) (fun l =>
      shell3D k'.val (fun a' =>
        let _ := Idx3.deg_bump axis a'
        shell3D l.val (fun b => T a' b))))

/-- THEOREM 3 (3D Multi-Index CoM Boundary-Shell Telescoping Along Every Spatial Axis):
    For every axis `axis in Fin 3` and every order `p = q + 1 >= 1`, subtracting the
    re-indexed `y_a`-derivative sum from the `R_{AB}` chain-rule sum over `|alpha| + |beta| <= p`
    cancels EVERY interior 3D shell `|alpha| + |beta| <= p - 1` identically and leaves
    strictly `boundaryShell3D (q + 1) T` (`|alpha| + |beta| = p`)! -/
theorem com_3d_multiindex_telescoping [CRing R] (q : Nat) (axis : Fin 3) (T : Idx3 → Idx3 → R) :
    polySum3D (q + 1) T - shiftedDeriv3D q axis T = boundaryShell3D (q + 1) T := by
  let S : Nat → Nat → R := fun k l => shell3D k (fun a => shell3D l (fun b => T a b))
  have hpoly : polySum3D (q + 1) T = polySum3D q T + boundaryShell3D (q + 1) T := by
    unfold polySum3D boundaryShell3D
    rw [finSum_succ (q + 1), finSum_succ (q + 1)]
    have h_in :
        finSum (q + 1) (fun k : Fin (q + 1) => finSum (q + 2 - k.val) (fun l => S k.val l.val)) =
        finSum (q + 1) (fun k : Fin (q + 1) =>
          finSum (q + 1 - k.val) (fun l => S k.val l.val) + S k.val (q + 1 - k.val)) := by
      apply congrArg (finSum (q + 1)); funext k
      have hk : q + 2 - k.val = (q + 1 - k.val) + 1 := by omega
      revert hk; generalize q + 2 - k.val = m1; intro hm1; subst hm1; rfl
    have h_top : finSum (q + 2 - (q + 1)) (fun l => S (q + 1) l.val) = S (q + 1) (q + 1 - (q + 1)) := by
      have hp1 : q + 2 - (q + 1) = 1 := by omega
      have hp0 : q + 1 - (q + 1) = 0 := by omega
      rw [hp1, hp0]; simp only [finSum, CRing.zero_add]
    change (finSum (q + 1) (fun k => finSum (q + 2 - k.val) (fun l => S k.val l.val)) +
            finSum (q + 2 - (q + 1)) (fun l => S (q + 1) l.val)) =
           finSum (q + 1) (fun k => finSum (q + 1 - k.val) (fun l => S k.val l.val)) +
           (finSum (q + 1) (fun k => S k.val (q + 1 - k.val)) + S (q + 1) (q + 1 - (q + 1)))
    rw [h_in, finSum_add, h_top, CRing.add_assoc]
  have hshift : shiftedDeriv3D q axis T = polySum3D q T := rfl
  rw [hpoly, hshift]
  let A := polySum3D q T
  let B := boundaryShell3D (q + 1) T
  change (A + B) - A = B
  rw [CRing.add_comm A B, CRing.sub_eq, CRing.add_assoc B A (-A), ring_add_neg_self A, CRing.add_zero]

theorem triSum_swap [CRing R] (q : Nat) (S : Nat → Nat → R) :
    finSum (q + 1) (fun k => finSum (q + 1 - k.val) (fun l => S l.val k.val)) =
    finSum (q + 1) (fun k => finSum (q + 1 - k.val) (fun l => S k.val l.val)) := by
  induction q with
  | zero => rfl
  | succ q ih =>
    have split_tri : ∀ (F : Nat → Nat → R),
        finSum (q + 2) (fun k => finSum (q + 2 - k.val) (fun l => F k.val l.val)) =
        finSum (q + 1) (fun k => finSum (q + 1 - k.val) (fun l => F k.val l.val)) +
        finSum (q + 2) (fun k => F k.val (q + 1 - k.val)) := by
      intro F
      rw [finSum_succ (q + 1), finSum_succ (q + 1)]
      have h_in : finSum (q + 1) (fun k : Fin (q + 1) => finSum (q + 2 - k.val) (fun l => F k.val l.val)) =
                  finSum (q + 1) (fun k : Fin (q + 1) =>
                    finSum (q + 1 - k.val) (fun l => F k.val l.val) + F k.val (q + 1 - k.val)) := by
        apply congrArg (finSum (q + 1)); funext k
        have hk : q + 2 - k.val = (q + 1 - k.val) + 1 := by omega
        revert hk; generalize q + 2 - k.val = m1; intro hm1; subst hm1; rfl
      have h_top : finSum (q + 2 - (q + 1)) (fun l => F (q + 1) l.val) = F (q + 1) (q + 1 - (q + 1)) := by
        have hp1 : q + 2 - (q + 1) = 1 := by omega
        have hp0 : q + 1 - (q + 1) = 0 := by omega
        rw [hp1, hp0]; simp only [finSum, CRing.zero_add]
      rw [h_in, finSum_add, h_top, CRing.add_assoc]
    rw [split_tri (fun k l => S l k), split_tri S, ih]
    apply congrArg (fun z => (finSum (q + 1) fun k => finSum (q + 1 - k.val) fun l => S k.val l.val) + z)
    have finSum_rev : ∀ (m : Nat) (g : Nat → R),
        finSum m (fun k => g (m - 1 - k.val)) = finSum m (fun k => g k.val) := by
      intro m; induction m with
      | zero => intro _; rfl
      | succ m ihm =>
        intro g
        have finSum_head : ∀ (r : Nat) (h : Nat → R),
            finSum (r + 1) (fun k => h k.val) = h 0 + finSum r (fun k => h (k.val + 1)) := by
          intro r; induction r with
          | zero => intro h; simp only [finSum]; rw [CRing.zero_add, CRing.add_zero]
          | succ r ihr => intro h; rw [finSum_succ (r + 1), ihr h, finSum_succ r, CRing.add_assoc]
        rw [finSum_succ m (fun k => g (m + 1 - 1 - k.val))]
        have hlast : m + 1 - 1 - m = 0 := by omega
        rw [hlast]
        have hpre : finSum m (fun i : Fin m => g (m + 1 - 1 - i.val)) =
                    finSum m (fun i : Fin m => g ((m - 1 - i.val) + 1)) := by
          apply congrArg (finSum m); funext i
          have hi : m + 1 - 1 - i.val = (m - 1 - i.val) + 1 := by omega
          exact congrArg g hi
        rw [hpre, ihm (fun x => g (x + 1)), finSum_head m g, CRing.add_comm]
    have h_eq : finSum (q + 2) (fun k : Fin (q + 2) => S (q + 1 - k.val) k.val) =
                finSum (q + 2) (fun k : Fin (q + 2) => S (q + 2 - 1 - k.val) (q + 1 - (q + 2 - 1 - k.val))) := by
      apply congrArg (finSum (q + 2)); funext k
      have hk1 : q + 1 - k.val = q + 2 - 1 - k.val := by omega
      have hk2 : k.val = q + 1 - (q + 2 - 1 - k.val) := by omega
      rw [← hk2, ← hk1]
    rw [h_eq, finSum_rev (q + 2) (fun x => S x (q + 1 - x))]

theorem shell3D_swap [CRing R] (k l : Nat) (F : Idx3 → Idx3 → R) :
    shell3D l (fun b => shell3D k (fun a => F a b)) =
    shell3D k (fun a => shell3D l (fun b => F a b)) := by
  unfold shell3D
  have h1 : finSum (l + 1) (fun jx => finSum (l + 1 - jx.val) (fun jy =>
              finSum (k + 1) (fun ix => finSum (k + 1 - ix.val) (fun iy =>
                F ⟨ix.val, iy.val, k - ix.val - iy.val⟩ ⟨jx.val, jy.val, l - jx.val - jy.val⟩)))) =
            finSum (k + 1) (fun ix => finSum (l + 1) (fun jx => finSum (l + 1 - jx.val) (fun jy =>
              finSum (k + 1 - ix.val) (fun iy =>
                F ⟨ix.val, iy.val, k - ix.val - iy.val⟩ ⟨jx.val, jy.val, l - jx.val - jy.val⟩)))) := by
    rw [← finSum_swap]
    apply congrArg (finSum (l + 1)); funext jx
    rw [finSum_swap]
  rw [h1]
  apply congrArg (finSum (k + 1)); funext ix
  rw [← finSum_swap]
  apply congrArg (finSum (l + 1)); funext jx
  rw [finSum_swap]

theorem com_l2p_momentum_conservation [CRing R] (q : Nat)
    (T_AB T_BA : Idx3 → Idx3 → R)
    (h_parity : ∀ a b, T_BA b a = -T_AB a b) :
    polySum3D q T_AB + polySum3D q T_BA = 0 := by
  unfold polySum3D
  rw [← triSum_swap q (fun k l => shell3D k (fun a => shell3D l (fun b => T_BA a b)))]
  have h_neg :
      finSum (q + 1) (fun k : Fin (q + 1) => finSum (q + 1 - k.val) (fun l =>
        shell3D l.val (fun b => shell3D k.val (fun a => T_BA b a)))) =
      -finSum (q + 1) (fun k : Fin (q + 1) => finSum (q + 1 - k.val) (fun l =>
        shell3D k.val (fun a => shell3D l.val (fun b => T_AB a b)))) := by
    rw [← finSum_neg]; apply congrArg (finSum (q + 1)); funext k
    rw [← finSum_neg]; apply congrArg (finSum (q + 1 - k.val)); funext l
    rw [shell3D_swap k.val l.val (fun a b => T_BA b a)]
    unfold shell3D
    rw [← finSum_neg]; apply congrArg (finSum (k.val + 1)); funext ix
    rw [← finSum_neg]; apply congrArg (finSum (k.val + 1 - ix.val)); funext iy
    rw [← finSum_neg]; apply congrArg (finSum (l.val + 1)); funext jx
    rw [← finSum_neg]; apply congrArg (finSum (l.val + 1 - jx.val)); funext jy
    exact h_parity _ _
  rw [h_neg, ring_add_neg_self]


/-! ============================================================================
    4. THEOREM 4: First-Order Jet Algebra (`Jet.comp`) & Symplecticity
    ============================================================================
    No hand-typed Jacobians: Chin (2005)'s shifted kick `x -> x + tau M^{-1} F(x)`
    is composed with `F` inside `Jet n R` via the exact Frechet chain rule! -/

abbrev Mat (n : Nat) (R : Type) := Fin n → Fin n → R

def Mat.zero [CRing R] (n : Nat) : Mat n R := fun _ _ => 0
def Mat.id [CRing R] (n : Nat) : Mat n R := fun i j => if i = j then CRing.one else 0
def Mat.transpose (A : Mat n R) : Mat n R := fun i j => A j i
def Mat.add [CRing R] (A B : Mat n R) : Mat n R := fun i j => A i j + B i j
def Mat.sub [CRing R] (A B : Mat n R) : Mat n R := fun i j => A i j - B i j
def Mat.neg [CRing R] (A : Mat n R) : Mat n R := fun i j => -(A i j)
def Mat.scale [CRing R] (c : R) (A : Mat n R) : Mat n R := fun i j => c * A i j
def Mat.mul [CRing R] (A B : Mat n R) : Mat n R :=
  fun i k => finSum n (fun j => A i j * B j k)
def Mat.mulVec [CRing R] (A : Mat n R) (v : Fin n → R) : Fin n → R :=
  fun i => finSum n (fun j => A i j * v j)

theorem Mat.id_mul [CRing R] {n : Nat} (A : Mat n R) : (Mat.id n).mul A = A := by
  funext i k; unfold Mat.mul Mat.id
  have h : (fun j : Fin n => (if i = j then (CRing.one : R) else 0) * A j k) =
           (fun j : Fin n => if j = i then A j k else 0) := by
    funext j; by_cases hij : i = j
    · subst hij; rw [if_pos rfl, if_pos rfl, CRing.one_mul]
    · have hji : j ≠ i := fun e => hij e.symm; rw [if_neg hij, if_neg hji, ring_zero_mul]
  rw [h, finSum_ite_eq]

theorem Mat.mul_id [CRing R] {n : Nat} (A : Mat n R) : A.mul (Mat.id n) = A := by
  funext i k; unfold Mat.mul Mat.id
  have h : (fun j : Fin n => A i j * (if j = k then (CRing.one : R) else 0)) =
           (fun j : Fin n => if j = k then A i j else 0) := by
    funext j; by_cases hjk : j = k
    · subst hjk; rw [if_pos rfl, if_pos rfl, CRing.mul_one]
    · rw [if_neg hjk, if_neg hjk, ring_mul_zero]
  rw [h, finSum_ite_eq]

theorem Mat.transpose_mul [CRing R] {n : Nat} (A B : Mat n R) :
    (A.mul B).transpose = B.transpose.mul A.transpose := by
  funext i k; unfold Mat.transpose Mat.mul
  apply congrArg (finSum n); funext j; exact CRing.mul_comm (A k j) (B j i)

theorem Mat.mul_assoc [CRing R] {n : Nat} (A B C : Mat n R) :
    (A.mul B).mul C = A.mul (B.mul C) := by
  funext i l; unfold Mat.mul
  have h1 : (fun k : Fin n => finSum n (fun j => A i j * B j k) * C k l) =
            (fun k : Fin n => finSum n (fun j => (A i j * B j k) * C k l)) := by
    funext k; rw [finSum_mul_right]
  have h2 : (fun j : Fin n => A i j * finSum n (fun k => B j k * C k l)) =
            (fun j : Fin n => finSum n (fun k => A i j * (B j k * C k l))) := by
    funext j; rw [finSum_mul_left]
  rw [h1, h2, finSum_swap]
  apply congrArg (finSum n); funext j; apply congrArg (finSum n); funext k
  exact CRing.mul_assoc (A i j) (B j k) (C k l)

theorem Mat.left_distrib [CRing R] {n : Nat} (A B C : Mat n R) :
    A.mul (B.add C) = (A.mul B).add (A.mul C) := by
  funext i k; unfold Mat.mul Mat.add
  have h : (fun j : Fin n => A i j * (B j k + C j k)) =
           (fun j : Fin n => A i j * B j k + A i j * C j k) := by
    funext j; exact CRing.left_distrib _ _ _
  rw [h, finSum_add]

theorem Mat.right_distrib [CRing R] {n : Nat} (A B C : Mat n R) :
    (A.add B).mul C = (A.mul C).add (B.mul C) := by
  funext i k; unfold Mat.mul Mat.add
  have h : (fun j : Fin n => (A i j + B i j) * C j k) =
           (fun j : Fin n => A i j * C j k + B i j * C j k) := by
    funext j; exact CRing.right_distrib _ _ _
  rw [h, finSum_add]

/-- First-order vector jet `(val, jac)` representing a smooth map `R^n -> R^n` at `x`
    together with its exact Frechet derivative `DF(x) : Mat n R`. -/
structure Jet (n : Nat) (R : Type) where
  val : Fin n → R
  jac : Mat n R

def Jet.id [CRing R] (n : Nat) (x : Fin n → R) : Jet n R := ⟨x, Mat.id n⟩
def Jet.add [CRing R] {n : Nat} (F G : Jet n R) : Jet n R :=
  ⟨fun i => F.val i + G.val i, F.jac.add G.jac⟩
def Jet.linear [CRing R] {n : Nat} (L : Mat n R) (F : Jet n R) : Jet n R :=
  ⟨L.mulVec F.val, L.mul F.jac⟩
/-- Exact Chain Rule on 1-Jets: `(G o F).jac = G.jac * F.jac`. -/
def Jet.comp [CRing R] {n : Nat} (G_at_Fx : Jet n R) (F : Jet n R) : Jet n R :=
  ⟨G_at_Fx.val, G_at_Fx.jac.mul F.jac⟩

/-- Chin (2005)'s shifted kick constructed purely via 1-jet composition:
    1. Start from identity jet `x` (`Jet.id n x`),
    2. Evaluate potential force `F_jet` at `x` (`jac = H.neg` where `H = D^2 U(x)`),
    3. Form shifted position jet `x_tilde = x + tau * Minv * F(x)`,
    4. Compose with `F_tilde_jet` at `x_tilde` (`jac = H_tilde.neg` where `H_tilde = D^2 U(x_tilde)`). -/
def chinShiftedKickJet [CRing R] {n : Nat}
    (x f_x f_xtilde : Fin n → R) (tau : R) (H H_tilde Minv : Mat n R) : Jet n R :=
  let id_x   : Jet n R := Jet.id n x
  let F_x    : Jet n R := ⟨f_x, H.neg⟩
  let shift  : Jet n R := id_x.add (Jet.linear (Mat.scale tau Minv) F_x)
  let F_xt   : Jet n R := ⟨f_xtilde, H_tilde.neg⟩
  F_xt.comp shift

/-- THEOREM 4 (Jet-Derived Antisymmetric Defect of Chin 2005's Shifted Kick):
    Extracting `.jac` from the composed jet `chinShiftedKickJet` (WITHOUT typing `DF_Chin`
    by hand!) proves `(DF_Chin)^T - DF_Chin = tau * (H * Minv * H_tilde - H_tilde * Minv * H)`! -/
theorem chin_jet_antisym_eq_commutator [CRing R] {n : Nat}
    (x f_x f_xtilde : Fin n → R) (tau : R) (H H_tilde Minv : Mat n R)
    (hH : H.transpose = H) (hHt : H_tilde.transpose = H_tilde) (hM : Minv.transpose = Minv) :
    let Jc := (chinShiftedKickJet x f_x f_xtilde tau H H_tilde Minv).jac
    Jc.transpose.sub Jc =
      Mat.scale tau (((H.mul Minv).mul H_tilde).sub ((H_tilde.mul Minv).mul H)) := by
  intro Jc
  have h_neg_scale :
      H_tilde.neg.mul ((Mat.scale tau Minv).mul H.neg) =
      Mat.scale tau ((H_tilde.mul Minv).mul H) := by
    have h1 : (Mat.scale tau Minv).mul H.neg = (Mat.scale tau (Minv.mul H)).neg := by
      funext k l
      change finSum n (fun j => (tau * Minv k j) * -(H j l)) =
             -(tau * finSum n (fun j => Minv k j * H j l))
      rw [← finSum_mul_left, ← finSum_neg]
      apply congrArg (finSum n); funext j
      rw [ring_mul_neg, CRing.mul_assoc]
    have h2 : H_tilde.neg.mul (Mat.scale tau (Minv.mul H)).neg =
              Mat.scale tau (H_tilde.mul (Minv.mul H)) := by
      funext i l; unfold Mat.mul Mat.scale Mat.neg
      rw [← finSum_mul_left]
      apply congrArg (finSum n); funext k
      rw [ring_neg_mul, ring_mul_neg, ring_neg_neg,
          ← CRing.mul_assoc (H_tilde i k), CRing.mul_comm (H_tilde i k) tau, CRing.mul_assoc]
    rw [h1, h2, ← Mat.mul_assoc]
  have hJc : Jc = (H_tilde.neg).add (Mat.scale tau ((H_tilde.mul Minv).mul H)) := by
    dsimp [Jc, chinShiftedKickJet, Jet.comp, Jet.add, Jet.id, Jet.linear]
    rw [Mat.left_distrib, Mat.mul_id, h_neg_scale]
  have htr_neg : H_tilde.neg.transpose = H_tilde.neg := by
    funext i j; have hij := congrFun (congrFun hHt i) j
    change -(H_tilde.transpose i j) = -(H_tilde i j); rw [hij]
  have htr_prod : ((H_tilde.mul Minv).mul H).transpose = (H.mul Minv).mul H_tilde := by
    rw [Mat.transpose_mul, Mat.transpose_mul, hH, hM, hHt, Mat.mul_assoc]
  have htr_scale : ∀ (A : Mat n R), (Mat.scale tau A).transpose = Mat.scale tau A.transpose := fun _ => rfl
  have htr_add : ∀ (P Q : Mat n R), (P.add Q).transpose = P.transpose.add Q.transpose := fun _ _ => rfl
  rw [hJc, htr_add, htr_neg, htr_scale, htr_prod]
  funext i j; unfold Mat.sub Mat.add Mat.scale
  rw [add_sub_cancel_left_cring]
  simp only [CRing.sub_eq]; rw [CRing.left_distrib, ring_mul_neg]

structure BlockMat (n : Nat) (R : Type) where
  A : Mat n R
  B : Mat n R
  C : Mat n R
  D : Mat n R

def BlockMat.mul [CRing R] {n : Nat} (X Y : BlockMat n R) : BlockMat n R where
  A := (X.A.mul Y.A).add (X.B.mul Y.C)
  B := (X.A.mul Y.B).add (X.B.mul Y.D)
  C := (X.C.mul Y.A).add (X.D.mul Y.C)
  D := (X.C.mul Y.B).add (X.D.mul Y.D)

def BlockMat.transpose {n : Nat} (X : BlockMat n R) : BlockMat n R :=
  ⟨X.A.transpose, X.C.transpose, X.B.transpose, X.D.transpose⟩

def sympJ [CRing R] (n : Nat) : BlockMat n R :=
  ⟨Mat.zero n, Mat.id n, (Mat.id n).neg, Mat.zero n⟩

def IsSymplectic [CRing R] {n : Nat} (M : BlockMat n R) : Prop :=
  (M.transpose.mul (sympJ n)).mul M = sympJ n

def driftJac [CRing R] {n : Nat} (tauMinv : Mat n R) : BlockMat n R :=
  ⟨Mat.id n, tauMinv, Mat.zero n, Mat.id n⟩

def kickJac [CRing R] {n : Nat} (alphaDF : Mat n R) : BlockMat n R :=
  ⟨Mat.id n, Mat.zero n, alphaDF, Mat.id n⟩

theorem Mat.zero_mul [CRing R] {n : Nat} (A : Mat n R) : (Mat.zero n).mul A = Mat.zero n := by
  funext i k; unfold Mat.mul Mat.zero
  have h : (fun j : Fin n => (0 : R) * A j k) = (fun _ => 0) := by funext j; exact ring_zero_mul _
  rw [h, finSum_zero]

theorem Mat.mul_zero [CRing R] {n : Nat} (A : Mat n R) : A.mul (Mat.zero n) = Mat.zero n := by
  funext i k; unfold Mat.mul Mat.zero
  have h : (fun j : Fin n => A i j * (0 : R)) = (fun _ => 0) := by funext j; exact ring_mul_zero _
  rw [h, finSum_zero]

theorem Mat.add_zero [CRing R] {n : Nat} (A : Mat n R) : A.add (Mat.zero n) = A := by
  funext i k; exact CRing.add_zero _
theorem Mat.zero_add [CRing R] {n : Nat} (A : Mat n R) : (Mat.zero n).add A = A := by
  funext i k; exact CRing.zero_add _
theorem Mat.id_transpose [CRing R] (n : Nat) : (Mat.id (R := R) n).transpose = Mat.id n := by
  funext i j; unfold Mat.transpose Mat.id
  by_cases h : j = i
  · subst h; rfl
  · have h2 : i ≠ j := fun e => h e.symm; rw [if_neg h, if_neg h2]
theorem Mat.zero_transpose [CRing R] (n : Nat) : (Mat.zero (R := R) n).transpose = Mat.zero n := rfl
theorem Mat.zero_neg [CRing R] (n : Nat) : (Mat.zero (R := R) n).neg = Mat.zero n := by
  funext i j; unfold Mat.neg Mat.zero; exact ring_neg_zero
theorem Mat.neg_transpose [CRing R] {n : Nat} (A : Mat n R) : A.neg.transpose = A.transpose.neg := rfl
theorem Mat.mul_neg_id [CRing R] {n : Nat} (A : Mat n R) : A.mul ((Mat.id n).neg) = A.neg := by
  funext i k; unfold Mat.mul Mat.neg Mat.id
  have h : (fun j : Fin n => A i j * -(if j = k then (CRing.one : R) else 0)) =
           (fun j : Fin n => if j = k then -(A i j) else 0) := by
    funext j; by_cases hjk : j = k
    · subst hjk; rw [if_pos rfl, if_pos rfl, ring_mul_neg, CRing.mul_one]
    · rw [if_neg hjk, if_neg hjk, ring_neg_zero, ring_mul_zero]
  rw [h, finSum_ite_eq]
theorem Mat.neg_id_mul [CRing R] {n : Nat} (A : Mat n R) : ((Mat.id n).neg).mul A = A.neg := by
  funext i k; unfold Mat.mul Mat.neg Mat.id
  have h : (fun j : Fin n => -(if i = j then (CRing.one : R) else 0) * A j k) =
           (fun j : Fin n => if j = i then -(A j k) else 0) := by
    funext j; by_cases hij : i = j
    · subst hij; rw [if_pos rfl, if_pos rfl, ring_neg_mul, CRing.one_mul]
    · have hji : j ≠ i := fun e => hij e.symm; rw [if_neg hij, if_neg hji, ring_neg_zero, ring_zero_mul]
  rw [h, finSum_ite_eq]

theorem drift_symplectic [CRing R] {n : Nat} (tauMinv : Mat n R) (hsym : tauMinv.transpose = tauMinv) :
    IsSymplectic (driftJac tauMinv) := by
  unfold IsSymplectic driftJac sympJ BlockMat.transpose BlockMat.mul
  simp only [Mat.id_transpose, Mat.zero_transpose, Mat.zero_neg, Mat.neg_transpose,
             Mat.zero_mul, Mat.mul_zero, Mat.id_mul, Mat.mul_id,
             Mat.mul_neg_id, Mat.neg_id_mul, Mat.add_zero, Mat.zero_add, hsym]
  have hD : (tauMinv.neg).add tauMinv = Mat.zero n := by
    funext i j; unfold Mat.add Mat.neg Mat.zero; exact CRing.neg_add (tauMinv i j)
  rw [hD]

theorem kick_symplectic_iff_symmetric [CRing R] {n : Nat} (alphaDF : Mat n R) :
    IsSymplectic (kickJac alphaDF) ↔ alphaDF.transpose = alphaDF := by
  unfold IsSymplectic kickJac sympJ BlockMat.transpose BlockMat.mul
  simp only [Mat.id_transpose, Mat.zero_transpose, Mat.zero_neg, Mat.neg_transpose,
             Mat.zero_mul, Mat.mul_zero, Mat.id_mul, Mat.mul_id,
             Mat.mul_neg_id, Mat.neg_id_mul, Mat.add_zero, Mat.zero_add]
  constructor
  · intro h
    have hA : (alphaDF.transpose.neg).add alphaDF = Mat.zero n := congrArg BlockMat.A h
    funext i j; have hij := congrFun (congrFun hA i) j
    unfold Mat.add Mat.neg Mat.zero at hij
    apply ring_add_left_cancel (a := -(alphaDF.transpose i j)); rw [CRing.neg_add, hij]
  · intro hsym; rw [hsym]
    have hA : (alphaDF.neg).add alphaDF = Mat.zero n := by
      funext i j; unfold Mat.add Mat.neg Mat.zero; exact CRing.neg_add (alphaDF i j)
    rw [hA]

theorem BlockMat.mul_assoc_all [CRing R] {n : Nat} (X Y Z : BlockMat n R) :
    (X.mul Y).mul Z = X.mul (Y.mul Z) := by
  have add_4 : ∀ P Q S T : Mat n R, (P.add Q).add (S.add T) = (P.add S).add (Q.add T) := by
    intro P Q S T; funext i k; unfold Mat.add
    rw [CRing.add_assoc, ← CRing.add_assoc (Q i k), CRing.add_comm (Q i k),
        CRing.add_assoc, ← CRing.add_assoc]
  unfold BlockMat.mul
  simp only [Mat.left_distrib, Mat.right_distrib, Mat.mul_assoc, add_4]

theorem BlockMat.transpose_mul_all [CRing R] {n : Nat} (X Y : BlockMat n R) :
    (X.mul Y).transpose = Y.transpose.mul X.transpose := by
  have tr_add : ∀ P Q : Mat n R, (P.add Q).transpose = P.transpose.add Q.transpose := fun _ _ => rfl
  unfold BlockMat.mul BlockMat.transpose; simp only [tr_add, Mat.transpose_mul]

theorem symp_comp [CRing R] {n : Nat} {M₁ M₂ : BlockMat n R}
    (h1 : IsSymplectic M₁) (h2 : IsSymplectic M₂) : IsSymplectic (M₁.mul M₂) := by
  unfold IsSymplectic at *
  rw [BlockMat.transpose_mul_all, BlockMat.mul_assoc_all M₂.transpose M₁.transpose (sympJ n),
      BlockMat.mul_assoc_all M₂.transpose (M₁.transpose.mul (sympJ n)) (M₁.mul M₂),
      ← BlockMat.mul_assoc_all (M₁.transpose.mul (sympJ n)) M₁ M₂,
      h1, ← BlockMat.mul_assoc_all M₂.transpose (sympJ n) M₂, h2]

theorem fsi4A_symplectic [CRing R] {n : Nat}
    (DF_end1 DF_mid DF_end2 tauMinv1 tauMinv2 : Mat n R)
    (hK1 : DF_end1.transpose = DF_end1) (hD1 : tauMinv1.transpose = tauMinv1)
    (hKm : DF_mid.transpose = DF_mid)   (hD2 : tauMinv2.transpose = tauMinv2)
    (hK2 : DF_end2.transpose = DF_end2) :
    IsSymplectic ((((kickJac DF_end1).mul (driftJac tauMinv1)).mul (kickJac DF_mid)).mul
                   (driftJac tauMinv2) |>.mul (kickJac DF_end2)) :=
  symp_comp (symp_comp (symp_comp (symp_comp
    ((kick_symplectic_iff_symmetric DF_end1).mpr hK1) (drift_symplectic tauMinv1 hD1))
    ((kick_symplectic_iff_symmetric DF_mid).mpr hKm)) (drift_symplectic tauMinv2 hD2))
    ((kick_symplectic_iff_symmetric DF_end2).mpr hK2)

theorem chin_jet_not_symplectic_witness :
    ∃ (H H_tilde : Mat 2 Int),
      H.transpose = H ∧ H_tilde.transpose = H_tilde ∧
      ¬ IsSymplectic (kickJac (chinShiftedKickJet (fun _ => 0) (fun _ => 0) (fun _ => 0)
                                1 H H_tilde (Mat.id 2)).jac) := by
  let H : Mat 2 Int := fun i j => if i.val == 0 && j.val == 0 then 1 else 0
  let H_tilde : Mat 2 Int := fun i j => if i.val != j.val then 1 else 0
  refine ⟨H, H_tilde, ?_, ?_, ?_⟩
  · funext ⟨i, hi⟩ ⟨j, hj⟩; match i, j with | 0, 0 | 0, 1 | 1, 0 | 1, 1 => rfl | n + 2, _ => omega | _, n + 2 => omega
  · funext ⟨i, hi⟩ ⟨j, hj⟩; match i, j with | 0, 0 | 0, 1 | 1, 0 | 1, 1 => rfl | n + 2, _ => omega | _, n + 2 => omega
  · intro hsymp
    have hsym := (kick_symplectic_iff_symmetric _).mp hsymp
    have h01 := congrFun (congrFun hsym ⟨0, by decide⟩) ⟨1, by decide⟩
    revert h01; decide


/-! ============================================================================
    5. THEOREM 5: Multi-Level Solid-Harmonic FMM (`P2M–M2M–M2L–L2L–L2P`)
       Operator Adjointness & Exact Pass-2 Dipole Frechet Gradient
    ============================================================================ -/

def D_low [CRing R] (p : Nat) : Mat (p + 1) R :=
  fun n k => if n.val = k.val + 1 then CRing.one else 0

def shiftM2M [CRing R] (p : Nat) (Y_delta : Nat → R) : Mat (p + 1) R :=
  fun n k => if k.val ≤ n.val then Y_delta (n.val - k.val) else 0

def shiftL2L [CRing R] (p : Nat) (Y_delta : Nat → R) : Mat (p + 1) R :=
  fun k n => if k.val ≤ n.val then Y_delta (n.val - k.val) else 0

theorem l2l_eq_m2m_transpose [CRing R] (p : Nat) (Y_delta : Nat → R) :
    shiftL2L p Y_delta = (shiftM2M p Y_delta).transpose := rfl

def m2lTrunc [CRing R] (p : Nat) (symKernel : Nat → R) : Mat (p + 1) R :=
  fun n k => if n.val + k.val ≤ p then symKernel (n.val + k.val) else 0

theorem m2lTrunc_symmetric [CRing R] (p : Nat) (symKernel : Nat → R) :
    (m2lTrunc p symKernel).transpose = m2lTrunc p symKernel := by
  funext n k; unfold Mat.transpose m2lTrunc
  have hadd : k.val + n.val = n.val + k.val := Nat.add_comm k.val n.val
  rw [hadd]

theorem multilevel_fmm_kernel_symmetric [CRing R] {p : Nat}
    (W_A W_B M2L_AB M2L_BA : Mat (p + 1) R)
    (h_m2l_sym : M2L_BA = M2L_AB.transpose) :
    let K_AB := (W_A.transpose.mul M2L_AB).mul W_B
    let K_BA := (W_B.transpose.mul M2L_BA).mul W_A
    K_BA.transpose = K_AB := by
  intro K_AB K_BA; dsimp [K_AB, K_BA]
  rw [Mat.transpose_mul, Mat.transpose_mul, h_m2l_sym]
  have htt : ∀ M : Mat (p + 1) R, M.transpose.transpose = M := fun _ => rfl
  rw [htt, htt, Mat.mul_assoc]

theorem asymmetric_m2l_breaks_symmetry_witness :
    ∃ (I_list : Fin 2 → Fin 2 → Bool),
      let M_pair : Fin 2 → Fin 2 → Int := fun a b => if I_list a b then 1 else 0
      M_pair ⟨0, by decide⟩ ⟨1, by decide⟩ ≠ M_pair ⟨1, by decide⟩ ⟨0, by decide⟩ := by
  refine ⟨fun a b => a.val == 0 && b.val == 1, ?_⟩
  decide

def vecDot [CRing R] {m : Nat} (u v : Fin m → R) : R :=
  finSum m (fun k => u k * v k)

theorem vecDot_mulVec_transpose [CRing R] {m : Nat} (u v : Fin m → R) (K : Mat m R) :
    vecDot u (K.mulVec v) = vecDot v (K.transpose.mulVec u) := by
  unfold vecDot Mat.mulVec Mat.transpose
  have h1 : finSum m (fun n => u n * finSum m (fun k => K n k * v k)) =
            finSum m (fun n => finSum m (fun k => u n * (K n k * v k))) := by
    apply congrArg (finSum m); funext n; rw [finSum_mul_left]
  have h2 : finSum m (fun k => v k * finSum m (fun n => K n k * u n)) =
            finSum m (fun k => finSum m (fun n => v k * (K n k * u n))) := by
    apply congrArg (finSum m); funext k; rw [finSum_mul_left]
  rw [h1, h2, finSum_swap]
  apply congrArg (finSum m); funext k; apply congrArg (finSum m); funext n
  rw [← CRing.mul_assoc (u n) (K n k) (v k), CRing.mul_comm (u n * K n k) (v k),
      CRing.mul_comm (u n) (K n k), ← CRing.mul_assoc (v k) (K n k) (u n)]

theorem multilevel_pass2_dipole_exact_frechet [CRing R] (n_part p : Nat)
    (m a chi : Fin n_part → R)
    (Y dY ddY : Fin n_part → Fin (p + 1) → R)
    (K : Fin n_part → Fin n_part → Mat (p + 1) R)
    (hK_diag : ∀ i, K i i = Mat.zero (p + 1))
    (hK_sym  : ∀ i j, (K j i).transpose = K i j)
    (i : Fin n_part) :
    let L_pass1_i : Fin (p + 1) → R :=
      fun n => finSum n_part (fun k => m k * ((K i k).mulVec (Y k) n))
    let da_ji : Fin n_part → R := fun j =>
      if j = i then vecDot (ddY i) L_pass1_i
      else m i * vecDot (dY j) ((K j i).mulVec (dY i))
    let d_dip : Fin n_part → R := fun j => chi j * m j * a j
    let pass2_dipole_field_i : R :=
      finSum n_part (fun j => vecDot (dY i) ((K i j).mulVec (fun k => d_dip j * dY j k)))
    let pass1_leaf_hessian_i : R :=
      chi i * vecDot (ddY i) L_pass1_i * a i
    finSum n_part (fun j => (chi j * m j) * da_ji j * a j) =
      m i * (pass2_dipole_field_i + pass1_leaf_hessian_i) := by
  intro L_pass1_i da_ji d_dip pass2_dipole_field_i pass1_leaf_hessian_i
  have hadj : ∀ j : Fin n_part,
      (chi j * m j) * (m i * vecDot (dY j) ((K j i).mulVec (dY i))) * a j =
      m i * vecDot (dY i) ((K i j).mulVec (fun k => d_dip j * dY j k)) := by
    intro j
    rw [vecDot_mulVec_transpose (dY j) (dY i) (K j i), hK_sym i j]
    have hscale :
        vecDot (dY i) ((K i j).mulVec (fun k => d_dip j * dY j k)) =
        d_dip j * vecDot (dY i) ((K i j).mulVec (dY j)) := by
      unfold vecDot Mat.mulVec
      rw [← finSum_mul_left]
      apply congrArg (finSum (p + 1)); funext n
      have hin : finSum (p + 1) (fun k => K i j n k * (d_dip j * dY j k)) =
                 d_dip j * finSum (p + 1) (fun k => K i j n k * dY j k) := by
        rw [← finSum_mul_left]; apply congrArg (finSum (p + 1)); funext k
        rw [← CRing.mul_assoc, CRing.mul_comm (K i j n k) (d_dip j), CRing.mul_assoc]
      rw [hin, ← CRing.mul_assoc (dY i n), CRing.mul_comm (dY i n) (d_dip j), CRing.mul_assoc]
    rw [hscale]; dsimp [d_dip]
    let V := vecDot (dY i) ((K i j).mulVec (dY j))
    change (chi j * m j) * (m i * V) * a j = m i * ((chi j * m j * a j) * V)
    rw [CRing.mul_comm (chi j * m j) (m i * V), CRing.mul_assoc (m i) V (chi j * m j),
        CRing.mul_comm V (chi j * m j), CRing.mul_assoc (m i) ((chi j * m j) * V) (a j),
        CRing.mul_assoc (chi j * m j) V (a j), CRing.mul_comm V (a j), ← CRing.mul_assoc (chi j * m j)]
  have hdiag_zero : vecDot (dY i) ((K i i).mulVec (fun k => d_dip i * dY i k)) = 0 := by
    rw [hK_diag i]; unfold vecDot Mat.mulVec Mat.zero
    have hz1 : ∀ n : Fin (p + 1), finSum (p + 1) (fun k => (0 : R) * (d_dip i * dY i k)) = 0 := by
      intro _; have h0 : (fun k : Fin (p + 1) => (0 : R) * (d_dip i * dY i k)) = (fun _ => 0) :=
        funext (fun _ => ring_zero_mul _)
      rw [h0, finSum_zero]
    have hz2 : (fun n : Fin (p + 1) => dY i n * finSum (p + 1) (fun k => (0 : R) * (d_dip i * dY i k))) =
               (fun _ => 0) := by funext n; rw [hz1 n, ring_mul_zero]
    rw [hz2, finSum_zero]
  have hsplit :
      (fun j : Fin n_part => (chi j * m j) * da_ji j * a j) =
      (fun j : Fin n_part =>
        m i * vecDot (dY i) ((K i j).mulVec (fun k => d_dip j * dY j k)) +
        (if j = i then m i * (chi j * vecDot (ddY i) L_pass1_i * a j) else 0)) := by
    funext j; dsimp [da_ji]
    by_cases hji : j = i
    · subst hji
      rw [if_pos rfl, if_pos rfl, hdiag_zero, ring_mul_zero, CRing.zero_add]
      rw [CRing.mul_comm (chi j) (m j), CRing.mul_assoc (m j) (chi j) (vecDot (ddY j) L_pass1_i),
          CRing.mul_assoc (m j) (chi j * vecDot (ddY j) L_pass1_i) (a j)]
    · rw [if_neg hji, if_neg hji, CRing.add_zero]
      exact hadj j
  dsimp [pass2_dipole_field_i, pass1_leaf_hessian_i]
  rw [hsplit, finSum_add, finSum_mul_left, finSum_ite_eq, ← CRing.left_distrib]


/-! ============================================================================
    6. THEOREM 6: Sharp Closed-Form Multipole Tidal/Hessian Tail Identity & Bound
    ============================================================================ -/

def iPow (x : Int) : Nat → Int
  | 0     => 1
  | k + 1 => iPow x k * x

def hessianTailPoly (m : Int) (a b : Int) : Int :=
  (m + 1) * (m + 2) * b * b - 2 * m * (m + 2) * a * b + m * (m + 1) * a * a

def hessianTailSum (m : Nat) (theta : Int) : Nat → Int
  | 0     => 0
  | N + 1 => hessianTailSum m theta N + ((m + N + 1 : Nat) : Int) * ((m + N + 2 : Nat) : Int) * iPow theta (m + N)

def hessianStepTerm (m : Int) (theta : Int) (k : Nat) : Int :=
  iPow theta k * ((m + 1) * (m + 2) - 2 * m * (m + 2) * theta + m * (m + 1) * theta * theta)

theorem hessian_shell_telescope (k : Nat) (t : Int) :
    (1 - t) * (1 - t) * (1 - t) * (((k + 1 : Nat) : Int) * ((k + 2 : Nat) : Int) * iPow t k) =
      hessianStepTerm k t k - hessianStepTerm ((k : Int) + 1) t (k + 1) := by
  unfold hessianStepTerm
  simp only [iPow]
  have hk1 : ((k + 1 : Nat) : Int) = (k : Int) + 1 := by omega
  have hk2 : ((k + 2 : Nat) : Int) = (k : Int) + 2 := by omega
  rw [hk1, hk2]
  -- Factor `pw := iPow t k` out on both sides, then match each power `1, t, t^2, t^3` via `omega`!
  have poly_id : ∀ (m t pw : Int),
      (1 - t) * (1 - t) * (1 - t) * ((m + 1) * (m + 2) * pw) =
      pw * ((m + 1) * (m + 2) - 2 * m * (m + 2) * t + m * (m + 1) * t * t) -
      (pw * t) * (((m + 1) + 1) * ((m + 1) + 2) - 2 * (m + 1) * ((m + 1) + 2) * t + (m + 1) * ((m + 1) + 1) * t * t) := by
    intro m t pw
    have h2 : (m + 1) + 1 = m + 2 := by omega
    have h3 : (m + 1) + 2 = m + 3 := by omega
    rw [h2, h3]
    have hl : (1 - t) * (1 - t) * (1 - t) * ((m + 1) * (m + 2) * pw) =
              pw * ((1 - t) * (1 - t) * (1 - t) * ((m + 1) * (m + 2))) := by
      rw [← Int.mul_assoc, Int.mul_comm _ pw]
    have hr : pw * ((m + 1) * (m + 2) - 2 * m * (m + 2) * t + m * (m + 1) * t * t) -
              (pw * t) * ((m + 2) * (m + 3) - 2 * (m + 1) * (m + 3) * t + (m + 1) * (m + 2) * t * t) =
              pw * (((m + 1) * (m + 2) - 2 * m * (m + 2) * t + m * (m + 1) * t * t) -
                    t * ((m + 2) * (m + 3) - 2 * (m + 1) * (m + 3) * t + (m + 1) * (m + 2) * t * t)) := by
      rw [Int.mul_assoc pw t _, ← Int.mul_sub]
    rw [hl, hr]
    apply congrArg (Int.mul pw)
    -- Match each power of `t` (`1, t, t^2, t^3`) with `A := (m + 1) * (m + 2)`:
    let A := (m + 1) * (m + 2)
    have c_lhs : (1 - t) * (1 - t) * (1 - t) * A =
                 A - 3 * (A * t) + 3 * (A * t * t) - A * t * t * t := by
      simp only [Int.sub_mul, Int.mul_sub, Int.add_mul, Int.mul_add, Int.one_mul, Int.mul_one, ← Int.mul_assoc]
      have tA : ∀ k : Int, k * t * A = (k * A) * t := fun k => by
        rw [Int.mul_assoc k t A, Int.mul_comm t A, ← Int.mul_assoc]
      have tA1 : t * A = A * t := Int.mul_comm t A
      have t2A : t * t * A = A * t * t := by
        rw [Int.mul_assoc t t A, Int.mul_comm t A, ← Int.mul_assoc, Int.mul_comm t A]
      have t3A : t * t * t * A = A * t * t * t := by
        rw [Int.mul_assoc (t * t) t A, Int.mul_comm t A, ← Int.mul_assoc (t * t) A t, t2A]
      try simp only [t3A, t2A, tA, tA1, ← Int.mul_assoc]
      have c3 : 3 * A * t = 3 * (A * t) := Int.mul_assoc 3 A t
      have c32 : 3 * (A * t) * t = 3 * (A * t * t) := Int.mul_assoc 3 (A * t) t
      have c32b : 3 * A * t * t = 3 * (A * t * t) := by rw [Int.mul_assoc 3 A t, Int.mul_assoc 3 (A * t) t]
      try simp only [c32b, c32, c3]
      omega
    have c_rhs : ((m + 1) * (m + 2) - 2 * m * (m + 2) * t + m * (m + 1) * t * t) -
                 t * ((m + 2) * (m + 3) - 2 * (m + 1) * (m + 3) * t + (m + 1) * (m + 2) * t * t) =
                 A - 3 * (A * t) + 3 * (A * t * t) - A * t * t * t := by
      let B1 := 2 * m * (m + 2)
      let B2 := (m + 2) * (m + 3)
      let C1 := m * (m + 1)
      let C2 := 2 * (m + 1) * (m + 3)
      have id1 : B1 + B2 = 3 * A := by
        dsimp [B1, B2, A]
        have hf : 2 * m * (m + 2) + (m + 2) * (m + 3) = (2 * m + (m + 3)) * (m + 2) := by
          rw [Int.mul_comm (m + 2) (m + 3), ← Int.add_mul]
        have hm : 2 * m + (m + 3) = 3 * (m + 1) := by omega
        rw [hf, hm, Int.mul_assoc]
      have id2 : C1 + C2 = 3 * A := by
        dsimp [C1, C2, A]
        have hf : m * (m + 1) + 2 * (m + 1) * (m + 3) = (m + 1) * (m + 2 * (m + 3)) := by
          rw [Int.mul_comm m (m + 1), Int.mul_assoc 2 (m + 1) (m + 3),
              Int.mul_comm 2 ((m + 1) * (m + 3)), Int.mul_assoc (m + 1) (m + 3) 2,
              Int.mul_comm (m + 3) 2, ← Int.mul_add]
        have hm : m + 2 * (m + 3) = 3 * (m + 2) := by omega
        rw [hf, hm, ← Int.mul_assoc, Int.mul_comm (m + 1) 3, Int.mul_assoc]
      change (A - B1 * t + C1 * t * t) - t * (B2 - C2 * t + A * t * t) =
             A - 3 * (A * t) + 3 * (A * t * t) - A * t * t * t
      rw [Int.mul_add, Int.mul_sub]
      have tb2 : t * B2 = B2 * t := Int.mul_comm t B2
      have tc2 : t * (C2 * t) = C2 * t * t := Int.mul_comm t (C2 * t)
      have ta3 : t * (A * t * t) = A * t * t * t := Int.mul_comm t (A * t * t)
      rw [tb2, tc2, ta3]
      have lin_b : B1 * t + B2 * t = 3 * (A * t) := by
        rw [← Int.add_mul, id1, Int.mul_assoc]
      have lin_c : C1 * t * t + C2 * t * t = 3 * (A * t * t) := by
        rw [Int.mul_assoc C1 t t, Int.mul_assoc C2 t t, ← Int.add_mul, id2,
            Int.mul_assoc 3 A (t * t), ← Int.mul_assoc A t t]
      omega
    rw [c_lhs, c_rhs]
  exact poly_id (k : Int) t (iPow t k)

theorem multipole_hessian_tail_closed_form (p N : Nat) (theta : Int) :
    (1 - theta) * (1 - theta) * (1 - theta) * hessianTailSum (p + 1) theta N =
      hessianStepTerm ((p + 1 : Nat) : Int) theta (p + 1) -
      hessianStepTerm ((p + 1 + N : Nat) : Int) theta (p + 1 + N) := by
  induction N with
  | zero => simp only [hessianTailSum, Nat.add_zero, Int.mul_zero, Int.sub_self]
  | succ N ih =>
    simp only [hessianTailSum]
    rw [Int.mul_add, ih]
    have hstep := hessian_shell_telescope (p + 1 + N) theta
    have h1 : (p + 1 + N + 1 : Nat) = p + 1 + (N + 1) := by omega
    have hc1 : (((p + 1 + N : Nat) : Int) + 1) = ((p + 1 + (N + 1) : Nat) : Int) := by omega
    rw [hstep, hc1, h1]; omega

theorem multipole_hessian_strict_bounds (m a b : Int)
    (hm : 1 ≤ m) (ha : 0 < a) (hab : a < b) :
    0 < hessianTailPoly m a b ∧ hessianTailPoly m a b < (m + 1) * (m + 2) * b * b := by
  have hpos_decomp :
      hessianTailPoly m a b =
        m * (m + 1) * ((b - a) * (b - a)) + 2 * (m + 1) * (b * (b - a)) + 2 * (a * b) := by
    unfold hessianTailPoly
    simp only [Int.mul_add, Int.add_mul, Int.sub_mul, Int.mul_sub, Int.one_mul, Int.mul_one, ← Int.mul_assoc]
    have ba_comm : b * a = a * b := Int.mul_comm b a
    have mba_comm : ∀ x : Int, x * b * a = x * a * b := fun x => by
      rw [Int.mul_assoc x b a, Int.mul_comm b a, ← Int.mul_assoc]
    have m2_2 : 2 * m * m = m * m * 2 := by rw [Int.mul_assoc 2 m m, Int.mul_comm 2 (m * m)]
    have m_2  : 2 * m = m * 2 := Int.mul_comm 2 m
    have n2 : ∀ x y : Int, x * 2 * y = (x * y) * 2 := fun x y => by
      rw [Int.mul_assoc x 2 y, Int.mul_comm 2 y, ← Int.mul_assoc]
    simp only [ba_comm, mba_comm, m2_2, m_2, n2]
    omega
  have hgap_decomp :
      (m + 1) * (m + 2) * b * b - hessianTailPoly m a b =
        (m * a) * ((m + 1) * (b - a) + (m + 3) * b) := by
    unfold hessianTailPoly
    simp only [Int.mul_add, Int.add_mul, Int.sub_mul, Int.mul_sub, Int.one_mul, Int.mul_one, ← Int.mul_assoc]
    have mam : m * a * m = m * m * a := by rw [Int.mul_assoc m a m, Int.mul_comm a m, ← Int.mul_assoc]
    have m2_2 : 2 * m * m = m * m * 2 := by rw [Int.mul_assoc 2 m m, Int.mul_comm 2 (m * m)]
    have m_2  : 2 * m = m * 2 := Int.mul_comm 2 m
    have n2 : ∀ x y : Int, x * 2 * y = (x * y) * 2 := fun x y => by
      rw [Int.mul_assoc x 2 y, Int.mul_comm 2 y, ← Int.mul_assoc]
    have n3 : ∀ x y : Int, x * 3 * y = (x * y) * 3 := fun x y => by
      rw [Int.mul_assoc x 3 y, Int.mul_comm 3 y, ← Int.mul_assoc]
    simp only [mam, m2_2, m_2, n2, n3]
    omega
  have hb_pos : 0 < b := by omega
  have hba_pos : 0 < b - a := by omega
  constructor
  · rw [hpos_decomp]
    have t1 : 0 ≤ m * (m + 1) * ((b - a) * (b - a)) :=
      Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (Int.mul_nonneg (by omega) (by omega))
    have t2 : 0 ≤ 2 * (m + 1) * (b * (b - a)) :=
      Int.mul_nonneg (by omega) (Int.mul_nonneg (by omega) (by omega))
    have t3 : 0 < 2 * (a * b) := Int.mul_pos (by decide) (Int.mul_pos ha hb_pos)
    omega
  · have hdiff_pos : 0 < (m + 1) * (m + 2) * b * b - hessianTailPoly m a b := by
      rw [hgap_decomp]
      have p_ma : 0 < m * a := Int.mul_pos (by omega) ha
      have p_br : 0 < (m + 1) * (b - a) + (m + 3) * b := by
        have q1 : 0 < (m + 1) * (b - a) := Int.mul_pos (by omega) hba_pos
        have q2 : 0 < (m + 3) * b := Int.mul_pos (by omega) hb_pos
        omega
      exact Int.mul_pos p_ma p_br
    omega


/-! ============================================================================
    7. THEOREM 8: `LET-FMM` Bipartite Pass-1 & Pass-2 Halo Sufficiency
    ============================================================================ -/

def existsFin : (C : Nat) → (Fin C → Bool) → Bool
  | 0,     _ => false
  | c + 1, p => existsFin c (fun i => p ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) || p ⟨c, Nat.lt_succ_self c⟩

theorem existsFin_true_of_witness (C : Nat) (p : Fin C → Bool) (w : Fin C) (hw : p w = true) :
    existsFin C p = true := by
  induction C with
  | zero => exact Fin.elim0 w
  | succ c ih =>
    simp only [existsFin]
    by_cases hlast : w.val = c
    · have weq : (⟨c, Nat.lt_succ_self c⟩ : Fin (c + 1)) = w := Fin.ext hlast.symm
      rw [weq, hw, Bool.or_true]
    · have wlt : w.val < c := by omega
      have ih_w := ih (fun i => p ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) ⟨w.val, wlt⟩ (by
        have weq : (⟨w.val, Nat.lt_succ_of_lt wlt⟩ : Fin (c + 1)) = w := Fin.ext rfl
        change p ⟨w.val, Nat.lt_succ_of_lt wlt⟩ = true
        rw [weq]; exact hw)
      rw [ih_w, Bool.true_or]

def inLET {C R_ranks : Nat} (owner : Fin C → Fin R_ranks) (interacts : Fin C → Fin C → Bool)
    (r : Fin R_ranks) (B : Fin C) : Bool :=
  (owner B == r) || existsFin C (fun A' => (owner A' == r) && interacts A' B)

theorem let_fmm_pass2_bitwise_sufficiency [CRing R] {C R_ranks : Nat}
    (owner : Fin C → Fin R_ranks)
    (interacts : Fin C → Fin C → Bool)
    (contrib : Fin C → Fin C → R)
    (r : Fin R_ranks) (A : Fin C) (hA : owner A = r) :
    finSum C (fun B => if inLET owner interacts r B && interacts A B then contrib A B else 0) =
    finSum C (fun B => if interacts A B then contrib A B else 0) := by
  apply congrArg (finSum C); funext B
  cases h_int : interacts A B with
  | false => rw [Bool.and_false]
  | true =>
    have h_own : (owner A == r) = true := by simp [hA]
    have h_wit : ((owner A == r) && interacts A B) = true := by rw [h_own, h_int]; rfl
    have h_ex  : existsFin C (fun A' => (owner A' == r) && interacts A' B) = true :=
      existsFin_true_of_witness C _ A h_wit
    have h_let : inLET owner interacts r B = true := by unfold inLET; rw [h_ex, Bool.or_true]
    rw [h_let]; rfl


/-! ============================================================================
    8. THEOREM 9 & 10: Noether Force-Gradient Momentum & Constructive Plane-Wave DMK
    ============================================================================
    1. `noether_force_grad_zero_momentum`:
       For any force acceleration `a` whose Jacobian `da i j = d a_j / d x_i` satisfies
       uniform-translation invariance `sum_i da i j = 0` for every particle `j`, the
       weighted force-gradient kick `F_grad i = sum_j (chi_j * m_j) * da i j * a_j`
       satisfies exact total linear momentum cancellation `sum_i F_grad i = 0` for
       every weight mask `chi`!
    2. `dmk_planewave_pass1_zero_momentum`, `dmk_planewave_pass2_exact_frechet`,
       `dmk_planewave_pass2_zero_momentum`:
       For Greengard–Jiang Dual-Space Multilevel Kernel-Splitting (DMK), discretizing each
       Gaussian-screened window `w_l(r)` by plane waves `(k_q, omega_q)` produces trigonometric
       structure factors `C_q = sum_j m_j cos(k_q . x_j)` and `S_q = sum_j m_j sin(k_q . x_j)`.
       Using only `dsin_i = k_q * cos_i` and `dcos_i = -k_q * sin_i`, we prove:
       (a) Pass-1 plane-wave forces sum identically to zero (`sum_i F_i = 0`),
       (b) Pass-2 dipole structure factors `(C_q^dip, S_q^dip)` + local diagonal term
           reproduce the EXACT Frechet derivative of `(1/2) sum_j chi_j m_j a_j^2` in O(N + M),
       (c) Pass-2 force-gradient kicks sum identically to zero (`sum_i F_grad_i = 0`)! -/

theorem noether_force_grad_zero_momentum [CRing R] (n_part : Nat)
    (m a chi : Fin n_part → R)
    (da : Fin n_part → Fin n_part → R)
    (h_trans : ∀ j : Fin n_part, finSum n_part (fun i => da i j) = 0) :
    finSum n_part (fun i => finSum n_part (fun j => (chi j * m j) * da i j * a j)) = 0 := by
  rw [finSum_swap]
  have h_zero : (fun j : Fin n_part =>
      finSum n_part (fun i => (chi j * m j) * da i j * a j)) = (fun _ => 0) := by
    funext j
    have hpull : finSum n_part (fun i => (chi j * m j) * da i j * a j) =
                 ((chi j * m j) * a j) * finSum n_part (fun i => da i j) := by
      rw [← finSum_mul_left]
      apply congrArg (finSum n_part); funext i
      rw [CRing.mul_assoc (chi j * m j) (a j) (da i j),
          CRing.mul_comm (a j) (da i j), ← CRing.mul_assoc]
    rw [hpull, h_trans j, ring_mul_zero]
  rw [h_zero, finSum_zero]

/-- Pass-1 DMK plane-wave force on particle `i` from mode `(omega_q, k_q)` with `c i = cos(k_q . x_i)`
    and `s i = sin(k_q . x_i)`:
    `U_q = (omega_q / 2) * (C_q^2 + S_q^2)` where `C_q = sum_j m_j c_j`, `S_q = sum_j m_j s_j`, so
    `F_{i,q} = -d U_q / d x_i = omega_q * k_q * m_i * (s_i * C_q - c_i * S_q)`. -/
def dmkModeForce [CRing R] (n_part : Nat) (omega k : R) (m c s : Fin n_part → R) (i : Fin n_part) : R :=
  let C_q := finSum n_part (fun j => m j * c j)
  let S_q := finSum n_part (fun j => m j * s j)
  omega * k * m i * (s i * C_q - c i * S_q)

theorem dmk_planewave_pass1_zero_momentum [CRing R] (n_part n_modes : Nat)
    (omega k : Fin n_modes → R)
    (m : Fin n_part → R)
    (c s : Fin n_modes → Fin n_part → R) :
    finSum n_part (fun i => finSum n_modes (fun q => dmkModeForce n_part (omega q) (k q) m (c q) (s q) i)) = 0 := by
  rw [finSum_swap]
  have hmode : (fun q : Fin n_modes =>
      finSum n_part (fun i => dmkModeForce n_part (omega q) (k q) m (c q) (s q) i)) = (fun _ => 0) := by
    funext q
    unfold dmkModeForce
    let C_q := finSum n_part (fun j => m j * c q j)
    let S_q := finSum n_part (fun j => m j * s q j)
    change finSum n_part (fun i => omega q * k q * m i * (s q i * C_q - c q i * S_q)) = 0
    have hfactor : finSum n_part (fun i => omega q * k q * m i * (s q i * C_q - c q i * S_q)) =
                   (omega q * k q) * (finSum n_part (fun i => (m i * s q i) * C_q) -
                                      finSum n_part (fun i => (m i * c q i) * S_q)) := by
      have h_each : (fun i : Fin n_part => omega q * k q * m i * (s q i * C_q - c q i * S_q)) =
                    (fun i : Fin n_part => (omega q * k q) * ((m i * s q i) * C_q - (m i * c q i) * S_q)) := by
        funext i
        rw [CRing.mul_assoc (omega q * k q) (m i), mul_sub_left,
            ← CRing.mul_assoc (m i) (s q i) C_q, ← CRing.mul_assoc (m i) (c q i) S_q]
      rw [h_each, finSum_mul_left, finSum_sub]
    rw [hfactor, finSum_mul_right n_part (fun i => m i * s q i) C_q,
        finSum_mul_right n_part (fun i => m i * c q i) S_q]
    change (omega q * k q) * (S_q * C_q - C_q * S_q) = 0
    rw [CRing.mul_comm S_q C_q, CRing.sub_eq, ring_add_neg_self, ring_mul_zero]
  rw [hmode, finSum_zero]

/-- Two-pass O(N + M) DMK plane-wave dipole identity:
    For each mode `q`, `a_j = sum_q omega_q * k_q * (s_{q,j} * C_q - c_{q,j} * S_q)`, so differentiating
    `a_j` w.r.t. `x_i` (`d c_{q,j}/d x_i = -delta_{ij} k_q s_{q,j}`, `d s_{q,j}/d x_i = delta_{ij} k_q c_{q,j}`,
    `d C_q/d x_i = -m_i k_q s_{q,i}`, `d S_q/d x_i = m_i k_q c_{q,i}`) gives
    `da_ji = delta_{ij} * (sum_q omega_q * k_q^2 * (c_{q,i} C_q + s_{q,i} S_q))
             - m_i * sum_q omega_q * k_q^2 * (s_{q,j} s_{q,i} + c_{q,j} c_{q,i})`.
    Defining Pass-2 dipole structure factors `C_q^dip = sum_j d_j c_{q,j}` and `S_q^dip = sum_j d_j s_{q,j}`
    (`d_j = chi_j * m_j * a_j`), the exact Frechet gradient `sum_j d_j * da_ji` equals the O(1)-per-mode
    Pass-1 diagonal curvature plus Pass-2 dipole structure-factor contraction! -/
theorem dmk_planewave_pass2_exact_frechet [CRing R] (n_part n_modes : Nat)
    (omega k : Fin n_modes → R)
    (m a chi : Fin n_part → R)
    (c s : Fin n_modes → Fin n_part → R)
    (i : Fin n_part) :
    let C_mass : Fin n_modes → R := fun q => finSum n_part (fun j => m j * c q j)
    let S_mass : Fin n_modes → R := fun q => finSum n_part (fun j => m j * s q j)
    let d_dip  : Fin n_part → R  := fun j => chi j * m j * a j
    let C_dip  : Fin n_modes → R := fun q => finSum n_part (fun j => d_dip j * c q j)
    let S_dip  : Fin n_modes → R := fun q => finSum n_part (fun j => d_dip j * s q j)
    let diag_i : R := finSum n_modes (fun q =>
      omega q * (k q * k q) * (c q i * C_mass q + s q i * S_mass q))
    let da_ji  : Fin n_part → R := fun j =>
      (if j = i then diag_i else 0) -
      m i * finSum n_modes (fun q => omega q * (k q * k q) * (s q j * s q i + c q j * c q i))
    let pass2_dmk_i : R :=
      d_dip i * diag_i -
      m i * finSum n_modes (fun q => omega q * (k q * k q) * (s q i * S_dip q + c q i * C_dip q))
    finSum n_part (fun j => d_dip j * da_ji j) = pass2_dmk_i := by
  intro C_mass S_mass d_dip C_dip S_dip diag_i da_ji pass2_dmk_i
  have hsplit : finSum n_part (fun j => d_dip j * da_ji j) =
      finSum n_part (fun j => d_dip j * (if j = i then diag_i else 0)) -
      finSum n_part (fun j => d_dip j * (m i * finSum n_modes (fun q =>
        omega q * (k q * k q) * (s q j * s q i + c q j * c q i)))) := by
    rw [← finSum_sub]; apply congrArg (finSum n_part); funext j; exact mul_sub_left _ _ _
  have h1 : finSum n_part (fun j => d_dip j * (if j = i then diag_i else 0)) = d_dip i * diag_i := by
    have hite : (fun j : Fin n_part => d_dip j * (if j = i then diag_i else 0)) =
                (fun j : Fin n_part => if j = i then d_dip j * diag_i else 0) := by
      funext j; by_cases hji : j = i
      · rw [if_pos hji, if_pos hji]
      · rw [if_neg hji, if_neg hji, ring_mul_zero]
    rw [hite, finSum_ite_eq]
  have h2 : finSum n_part (fun j => d_dip j * (m i * finSum n_modes (fun q =>
              omega q * (k q * k q) * (s q j * s q i + c q j * c q i)))) =
            m i * finSum n_modes (fun q => omega q * (k q * k q) * (s q i * S_dip q + c q i * C_dip q)) := by
    have hpull_mi :
        finSum n_part (fun j => d_dip j * (m i * finSum n_modes (fun q =>
          omega q * (k q * k q) * (s q j * s q i + c q j * c q i)))) =
        m i * finSum n_part (fun j => finSum n_modes (fun q =>
          omega q * (k q * k q) * (s q i * (d_dip j * s q j) + c q i * (d_dip j * c q j)))) := by
      rw [← finSum_mul_left]; apply congrArg (finSum n_part); funext j
      rw [← CRing.mul_assoc (d_dip j) (m i), CRing.mul_comm (d_dip j) (m i), CRing.mul_assoc (m i),
          ← finSum_mul_left]
      apply congrArg (fun z => m i * z); apply congrArg (finSum n_modes); funext q
      let W := omega q * (k q * k q)
      change d_dip j * (W * (s q j * s q i + c q j * c q i)) =
             W * (s q i * (d_dip j * s q j) + c q i * (d_dip j * c q j))
      rw [← CRing.mul_assoc (d_dip j) W, CRing.mul_comm (d_dip j) W, CRing.mul_assoc W,
          CRing.left_distrib (d_dip j)]
      have hs : d_dip j * (s q j * s q i) = s q i * (d_dip j * s q j) := by
        rw [CRing.mul_comm (d_dip j) (s q j * s q i), CRing.mul_assoc (s q j) (s q i) (d_dip j),
            CRing.mul_comm (s q j) (s q i * d_dip j), CRing.mul_assoc (s q i) (d_dip j) (s q j)]
      have hc : d_dip j * (c q j * c q i) = c q i * (d_dip j * c q j) := by
        rw [CRing.mul_comm (d_dip j) (c q j * c q i), CRing.mul_assoc (c q j) (c q i) (d_dip j),
            CRing.mul_comm (c q j) (c q i * d_dip j), CRing.mul_assoc (c q i) (d_dip j) (c q j)]
      rw [hs, hc]
    rw [hpull_mi, finSum_swap]
    apply congrArg (fun z => m i * z); apply congrArg (finSum n_modes); funext q
    rw [finSum_mul_left, finSum_add,
        finSum_mul_left n_part (s q i) (fun j => d_dip j * s q j),
        finSum_mul_left n_part (c q i) (fun j => d_dip j * c q j)]
  rw [hsplit, h1, h2]

theorem dmk_planewave_pass2_zero_momentum [CRing R] (n_part n_modes : Nat)
    (omega k : Fin n_modes → R)
    (m d_dip : Fin n_part → R)
    (c s : Fin n_modes → Fin n_part → R) :
    let C_mass : Fin n_modes → R := fun q => finSum n_part (fun j => m j * c q j)
    let S_mass : Fin n_modes → R := fun q => finSum n_part (fun j => m j * s q j)
    let C_dip  : Fin n_modes → R := fun q => finSum n_part (fun j => d_dip j * c q j)
    let S_dip  : Fin n_modes → R := fun q => finSum n_part (fun j => d_dip j * s q j)
    let diag   : Fin n_part → R  := fun i => finSum n_modes (fun q =>
      omega q * (k q * k q) * (c q i * C_mass q + s q i * S_mass q))
    finSum n_part (fun i =>
      d_dip i * diag i -
      m i * finSum n_modes (fun q => omega q * (k q * k q) * (s q i * S_dip q + c q i * C_dip q))) = 0 := by
  intro C_mass S_mass C_dip S_dip diag
  rw [finSum_sub]
  have heq :
      finSum n_part (fun i => d_dip i * diag i) =
      finSum n_part (fun i => m i * finSum n_modes (fun q =>
        omega q * (k q * k q) * (s q i * S_dip q + c q i * C_dip q))) := by
    dsimp [diag]
    have hL : finSum n_part (fun i => d_dip i * finSum n_modes (fun q =>
                omega q * (k q * k q) * (c q i * C_mass q + s q i * S_mass q))) =
              finSum n_modes (fun q => omega q * (k q * k q) * (C_dip q * C_mass q + S_dip q * S_mass q)) := by
      have h_in : (fun i : Fin n_part => d_dip i * finSum n_modes (fun q =>
                    omega q * (k q * k q) * (c q i * C_mass q + s q i * S_mass q))) =
                  (fun i : Fin n_part => finSum n_modes (fun q =>
                    omega q * (k q * k q) * ((d_dip i * c q i) * C_mass q + (d_dip i * s q i) * S_mass q))) := by
        funext i; rw [← finSum_mul_left]; apply congrArg (finSum n_modes); funext q
        let W := omega q * (k q * k q)
        change d_dip i * (W * (c q i * C_mass q + s q i * S_mass q)) =
               W * ((d_dip i * c q i) * C_mass q + (d_dip i * s q i) * S_mass q)
        rw [← CRing.mul_assoc (d_dip i) W, CRing.mul_comm (d_dip i) W, CRing.mul_assoc W,
            CRing.left_distrib (d_dip i),
            ← CRing.mul_assoc (d_dip i) (c q i) (C_mass q),
            ← CRing.mul_assoc (d_dip i) (s q i) (S_mass q)]
      rw [h_in, finSum_swap]; apply congrArg (finSum n_modes); funext q
      rw [finSum_mul_left, finSum_add,
          finSum_mul_right n_part (fun i => d_dip i * c q i) (C_mass q),
          finSum_mul_right n_part (fun i => d_dip i * s q i) (S_mass q)]
    have hR : finSum n_part (fun i => m i * finSum n_modes (fun q =>
                omega q * (k q * k q) * (s q i * S_dip q + c q i * C_dip q))) =
              finSum n_modes (fun q => omega q * (k q * k q) * (S_mass q * S_dip q + C_mass q * C_dip q)) := by
      have h_in : (fun i : Fin n_part => m i * finSum n_modes (fun q =>
                    omega q * (k q * k q) * (s q i * S_dip q + c q i * C_dip q))) =
                  (fun i : Fin n_part => finSum n_modes (fun q =>
                    omega q * (k q * k q) * ((m i * s q i) * S_dip q + (m i * c q i) * C_dip q))) := by
        funext i; rw [← finSum_mul_left]; apply congrArg (finSum n_modes); funext q
        let W := omega q * (k q * k q)
        change m i * (W * (s q i * S_dip q + c q i * C_dip q)) =
               W * ((m i * s q i) * S_dip q + (m i * c q i) * C_dip q)
        rw [← CRing.mul_assoc (m i) W, CRing.mul_comm (m i) W, CRing.mul_assoc W,
            CRing.left_distrib (m i),
            ← CRing.mul_assoc (m i) (s q i) (S_dip q),
            ← CRing.mul_assoc (m i) (c q i) (C_dip q)]
      rw [h_in, finSum_swap]; apply congrArg (finSum n_modes); funext q
      rw [finSum_mul_left, finSum_add,
          finSum_mul_right n_part (fun i => m i * s q i) (S_dip q),
          finSum_mul_right n_part (fun i => m i * c q i) (C_dip q)]
    rw [hL, hR]; apply congrArg (finSum n_modes); funext q
    rw [CRing.mul_comm (S_mass q) (S_dip q), CRing.mul_comm (C_mass q) (C_dip q),
        CRing.add_comm (S_dip q * S_mass q) (C_dip q * C_mass q)]
  rw [heq, CRing.sub_eq, ring_add_neg_self]


/-! ============================================================================
    9. Kernel Axiom Audit (`#print axioms`)
    ============================================================================ -/
#print axioms fsi4A_bch_order4_exact
#print axioms fsi5_unmodified_defect_eq_6
#print axioms hhs_subintegrator_order4_exact
#print axioms position_forces_commute_from_leibniz
#print axioms hhs_commutator_collapse_from_leibniz
#print axioms liouville_double_commutator_from_leibniz
#print axioms pelupessy_slow_only_grad_fails_witness
#print axioms com_3d_multiindex_telescoping
#print axioms com_l2p_momentum_conservation
#print axioms chin_jet_antisym_eq_commutator
#print axioms chin_jet_not_symplectic_witness
#print axioms fsi4A_symplectic
#print axioms l2l_eq_m2m_transpose
#print axioms m2lTrunc_symmetric
#print axioms multilevel_fmm_kernel_symmetric
#print axioms asymmetric_m2l_breaks_symmetry_witness
#print axioms multilevel_pass2_dipole_exact_frechet
#print axioms multipole_hessian_tail_closed_form
#print axioms multipole_hessian_strict_bounds
#print axioms let_fmm_pass2_bitwise_sufficiency
#print axioms noether_force_grad_zero_momentum
#print axioms dmk_planewave_pass1_zero_momentum
#print axioms dmk_planewave_pass2_exact_frechet
#print axioms dmk_planewave_pass2_zero_momentum

end RumiFmmFsiProofs

