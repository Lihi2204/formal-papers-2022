module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Dyro, Edward Schmerling, Nikos
   Arechiga, Marco Pavone, "Second-Order Sensitivity Analysis for Bilevel Optimization",
   arXiv:2205.02329, https://arxiv.org/abs/2205.02329. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Papers.arxiv_2205_02329.ConvexityAndModels

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Parameter Loss Landscape in Unconstrained Inverse Optimal Control (Section 5.3)

Formalizes discrete-time LTI dynamics, box control constraints, and unconstrained discrete-time
LTI Inverse Optimal Control (Section 5.3, Eq. (9)–(10)) of Dyro–Schmerling–Aréchiga–Pavone
(`arXiv:2205.02329`), wiring the lower-level first-order optimality condition directly through
`secondOrder_ift_eq` (`sections/experiments.tex:55`):

1. **Discrete-time LTI dynamics**: `ltiStateStep`, `ltiRollout`, `ltiZeroInputRollout`,
   `ltiForcedRollout`, superposition (`ltiRollout_eq_zeroInput_add_linear`), and linearity
   (`ltiForcedRollout_add`, `ltiForcedRollout_smul`).
2. **Box control constraints**: `boxControlSet` and `convex_boxControlSet`.
3. **Unconstrained discrete-time LTI IOC (Eq. (9)–(10))**: lower objective `ltiIOCLowerObj`,
   positive-definite control Hessian `ltiIOCHessianCtrl` (`posDef_ltiIOCHessianCtrl`), unique
   affine optimal trajectory (`ltiIOCOptimalControl`, `ltiIOCOptimalState`,
   `ltiIOCLowerObj_strict_min`), vanishing stacked parameter Hessian
   (`stackedHessianMap_ltiIOCOptimalControl`), global convexity of the upper IOC tracking loss
   (`convexOn_unconstrained_lti_ioc`), and direct FOOC / Second-Order IFT wiring
   (`partialGradX_ltiIOCLowerObj`, `partialGradX_ltiIOCLowerObj_sol`,
   `secondOrder_ift_ltiIOCOptimalControl`).

## Source correspondence & errata

Corresponds to `sections/experiments.tex` (Section 5.3, lines
33–68, Eq. (9)–(10)). Box-constrained IOC non-convexity and log-barrier smoothing are
formalized in `Papers.arxiv_2205_02329.ConstrainedIOCAndBarriers`. Source discrepancies: None.
-/

public section

namespace Papers.arxiv_2205_02329

open AdjointSensitivity Filter Topology
open scoped Matrix ContDiff

/-! ### 1. Discrete-Time LTI Dynamics and Rollout Superposition -/

section LTIDynamics

variable {N : ℕ} {XIdx UIdx : Type*} [Fintype XIdx] [Fintype UIdx]

/-- Single discrete-time LTI transition `x^{(t+1)} = A x^{(t)} + B u^{(t)}`. -/
def ltiStateStep (A : Matrix XIdx XIdx ℝ) (B : Matrix XIdx UIdx ℝ)
    (x : XIdx → ℝ) (u : UIdx → ℝ) : XIdx → ℝ := A *ᵥ x + B *ᵥ u

/-- Definitional expansion of `Papers.arxiv_2205_02329.ltiStateStep`. -/
theorem ltiStateStep_def (A : Matrix XIdx XIdx ℝ) (B : Matrix XIdx UIdx ℝ)
    (x : XIdx → ℝ) (u : UIdx → ℝ) : ltiStateStep A B x u = A *ᵥ x + B *ᵥ u := by rfl

@[simp, grind =]
theorem ltiStateStep_apply (A : Matrix XIdx XIdx ℝ) (B : Matrix XIdx UIdx ℝ)
    (x : XIdx → ℝ) (u : UIdx → ℝ) (i : XIdx) :
    ltiStateStep A B x u i = (A *ᵥ x) i + (B *ᵥ u) i := by rfl

private def ltiRolloutAux (A : Matrix XIdx XIdx ℝ) (B : Matrix XIdx UIdx ℝ)
    (x₀ : XIdx → ℝ) (U : Fin N → (UIdx → ℝ)) : (k : ℕ) → k < N + 1 → (XIdx → ℝ)
  | 0, _ => x₀
  | k + 1, hk =>
    ltiStateStep A B (ltiRolloutAux A B x₀ U k (Nat.lt_of_succ_lt hk))
      (U ⟨k, Nat.lt_of_succ_lt_succ hk⟩)

/-- Recursive discrete-time LTI state rollout `[x^{(0)}, ..., x^{(N)}]` over horizon `N`. -/
def ltiRollout (A : Matrix XIdx XIdx ℝ) (B : Matrix XIdx UIdx ℝ)
    (x₀ : XIdx → ℝ) (U : Fin N → (UIdx → ℝ)) (t : Fin (N + 1)) : XIdx → ℝ :=
  ltiRolloutAux A B x₀ U t.1 t.2

@[simp, grind =]
theorem ltiRollout_zero (A : Matrix XIdx XIdx ℝ) (B : Matrix XIdx UIdx ℝ)
    (x₀ : XIdx → ℝ) (U : Fin N → (UIdx → ℝ)) : ltiRollout A B x₀ U 0 = x₀ := by rfl

@[simp, grind =]
theorem ltiRollout_succ (A : Matrix XIdx XIdx ℝ) (B : Matrix XIdx UIdx ℝ)
    (x₀ : XIdx → ℝ) (U : Fin N → (UIdx → ℝ)) (t : Fin N) :
    ltiRollout A B x₀ U t.succ =
      ltiStateStep A B (ltiRollout A B x₀ U t.castSucc) (U t) := by rfl

private def ltiZeroInputRolloutAux (A : Matrix XIdx XIdx ℝ) (x₀ : XIdx → ℝ) :
    (k : ℕ) → k < N + 1 → (XIdx → ℝ)
  | 0, _ => x₀
  | k + 1, hk => A *ᵥ ltiZeroInputRolloutAux A x₀ k (Nat.lt_of_succ_lt hk)

/-- Zero-input discrete-time LTI rollout `x^{(t+1)} = A x^{(t)}` starting from `x₀`. -/
def ltiZeroInputRollout (A : Matrix XIdx XIdx ℝ) (x₀ : XIdx → ℝ)
    (t : Fin (N + 1)) : XIdx → ℝ := ltiZeroInputRolloutAux A x₀ t.1 t.2

@[simp, grind =]
theorem ltiZeroInputRollout_zero (A : Matrix XIdx XIdx ℝ) (x₀ : XIdx → ℝ) :
    ltiZeroInputRollout (N := N) A x₀ 0 = x₀ := by rfl

@[simp, grind =]
theorem ltiZeroInputRollout_succ (A : Matrix XIdx XIdx ℝ) (x₀ : XIdx → ℝ) (t : Fin N) :
    ltiZeroInputRollout A x₀ t.succ = A *ᵥ ltiZeroInputRollout A x₀ t.castSucc := by rfl

/-- Forced discrete-time LTI rollout `ltiRollout A B 0 U` from zero initial state. -/
def ltiForcedRollout (A : Matrix XIdx XIdx ℝ) (B : Matrix XIdx UIdx ℝ)
    (U : Fin N → (UIdx → ℝ)) : Fin (N + 1) → (XIdx → ℝ) := ltiRollout A B 0 U

/-- Definitional expansion of `Papers.arxiv_2205_02329.ltiForcedRollout`. -/
theorem ltiForcedRollout_def (A : Matrix XIdx XIdx ℝ) (B : Matrix XIdx UIdx ℝ)
    (U : Fin N → (UIdx → ℝ)) : ltiForcedRollout A B U = ltiRollout A B 0 U := by rfl

@[simp, grind =]
theorem ltiForcedRollout_zero (A : Matrix XIdx XIdx ℝ) (B : Matrix XIdx UIdx ℝ)
    (U : Fin N → (UIdx → ℝ)) : ltiForcedRollout A B U 0 = 0 := by simp [ltiForcedRollout]

@[simp, grind =]
theorem ltiForcedRollout_succ (A : Matrix XIdx XIdx ℝ) (B : Matrix XIdx UIdx ℝ)
    (U : Fin N → (UIdx → ℝ)) (t : Fin N) :
    ltiForcedRollout A B U t.succ =
      ltiStateStep A B (ltiForcedRollout A B U t.castSucc) (U t) := by simp [ltiForcedRollout]

/-- **LTI superposition**: `ltiRollout` decomposes into zero-input plus forced trajectories. -/
theorem ltiRollout_eq_zeroInput_add_linear (A : Matrix XIdx XIdx ℝ) (B : Matrix XIdx UIdx ℝ)
    (x₀ : XIdx → ℝ) (U : Fin N → (UIdx → ℝ)) (t : Fin (N + 1)) :
    ltiRollout A B x₀ U t = ltiZeroInputRollout A x₀ t + ltiForcedRollout A B U t := by
  induction t using Fin.induction with
  | zero => simp
  | succ t ih =>
    simp only [ltiRollout_succ, ltiZeroInputRollout_succ, ltiForcedRollout_succ,
      ltiStateStep_def, ih, Matrix.mulVec_add]
    abel

/-- Additivity of the forced LTI rollout in the control sequence `U`. -/
theorem ltiForcedRollout_add (A : Matrix XIdx XIdx ℝ) (B : Matrix XIdx UIdx ℝ)
    (U V : Fin N → (UIdx → ℝ)) (t : Fin (N + 1)) :
    ltiForcedRollout A B (U + V) t = ltiForcedRollout A B U t + ltiForcedRollout A B V t := by
  induction t using Fin.induction with
  | zero => simp
  | succ t ih =>
    simp only [ltiForcedRollout_succ, ltiStateStep_def, ih, Pi.add_apply, Matrix.mulVec_add]
    abel

/-- Homogeneity of the forced LTI rollout in the control sequence `U`. -/
theorem ltiForcedRollout_smul (A : Matrix XIdx XIdx ℝ) (B : Matrix XIdx UIdx ℝ)
    (c : ℝ) (U : Fin N → (UIdx → ℝ)) (t : Fin (N + 1)) :
    ltiForcedRollout A B (c • U) t = c • ltiForcedRollout A B U t := by
  induction t using Fin.induction with
  | zero => simp
  | succ t ih =>
    simp only [ltiForcedRollout_succ, ltiStateStep_def, ih, Pi.smul_apply, Matrix.mulVec_smul,
      smul_add]

@[simp]
theorem ltiForcedRollout_input_zero (A : Matrix XIdx XIdx ℝ) (B : Matrix XIdx UIdx ℝ)
    (t : Fin (N + 1)) : ltiForcedRollout A B (0 : Fin N → (UIdx → ℝ)) t = 0 := by
  simpa using ltiForcedRollout_smul A B (0 : ℝ) (0 : Fin N → (UIdx → ℝ)) t

end LTIDynamics

/-! ### 2. Box Control Constraint Set -/

section BoxControl

/-- Box control constraint set `U = {u | ‖u‖_∞ ≤ u_lim}` over horizon `N` (`experiments.tex:39`). -/
def boxControlSet {N : ℕ} {UIdx : Type*} (u_lim : ℝ) : Set (Fin N → (UIdx → ℝ)) :=
  {U | ∀ t i, |U t i| ≤ u_lim}

/-- Definitional expansion of `Papers.arxiv_2205_02329.boxControlSet`. -/
theorem boxControlSet_def {N : ℕ} {UIdx : Type*} (u_lim : ℝ) :
    boxControlSet (N := N) (UIdx := UIdx) u_lim = {U | ∀ t i, |U t i| ≤ u_lim} := by rfl

@[simp, grind =]
theorem mem_boxControlSet_iff {N : ℕ} {UIdx : Type*} (u_lim : ℝ) (U : Fin N → (UIdx → ℝ)) :
    U ∈ boxControlSet u_lim ↔ ∀ t i, |U t i| ≤ u_lim := by rfl

/-- Convexity of the `ℓ_∞` box control constraint set `boxControlSet u_lim`. -/
theorem convex_boxControlSet {N : ℕ} {UIdx : Type*} (u_lim : ℝ) :
    Convex ℝ (boxControlSet (N := N) (UIdx := UIdx) u_lim) := by
  intro U hU V hV a b ha hb hab t i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  calc |a * U t i + b * V t i|
      ≤ |a * U t i| + |b * V t i| := abs_add_le _ _
    _ = a * |U t i| + b * |V t i| := by
        rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    _ ≤ a * u_lim + b * u_lim := by gcongr; exacts [hU t i, hV t i]
    _ = u_lim := by linear_combination u_lim * hab

end BoxControl

/-! ### 3. Unconstrained Discrete-Time LTI Inverse Optimal Control (Eq. (9)–(10)) -/

section UnconstrainedIOC

variable {N : ℕ} {XIdx UIdx : Type*} [Fintype XIdx] [Fintype UIdx]

/-- Flatten a horizon-`N` control sequence `Fin N → (UIdx → ℝ)` to `(Fin N × UIdx) → ℝ`. -/
def flattenCtrl (U : Fin N → (UIdx → ℝ)) : (Fin N × UIdx) → ℝ := fun ti ↦ U ti.1 ti.2

omit [Fintype UIdx] in
@[simp, grind =]
theorem flattenCtrl_apply (U : Fin N → (UIdx → ℝ)) (t : Fin N) (i : UIdx) :
    flattenCtrl U (t, i) = U t i := by rfl

/-- Unflatten `(Fin N × UIdx) → ℝ` back to `Fin N → (UIdx → ℝ)`. -/
def unflattenCtrl (u : (Fin N × UIdx) → ℝ) : Fin N → (UIdx → ℝ) := fun t i ↦ u (t, i)

omit [Fintype UIdx] in
@[simp, grind =]
theorem unflattenCtrl_apply (u : (Fin N × UIdx) → ℝ) (t : Fin N) (i : UIdx) :
    unflattenCtrl u t i = u (t, i) := by rfl

/-- Flatten a horizon-`N` state sequence `Fin N → (XIdx → ℝ)` to `(Fin N × XIdx) → ℝ`. -/
def flattenState (X : Fin N → (XIdx → ℝ)) : (Fin N × XIdx) → ℝ := fun ti ↦ X ti.1 ti.2

/-- Unflatten `(Fin N × XIdx) → ℝ` back to `Fin N → (XIdx → ℝ)`. -/
def unflattenState (x : (Fin N × XIdx) → ℝ) : Fin N → (XIdx → ℝ) := fun t i ↦ x (t, i)

/-- Parameter index `(Fin N × XIdx) ⊕ (Fin N × UIdx)` stacking `X_ref` and `U_ref`. -/
abbrev IOCParamIdx (N : ℕ) (XIdx UIdx : Type*) := (Fin N × XIdx) ⊕ (Fin N × UIdx)

/-- Pack reference trajectories `(X_ref, U_ref)` into `p : IOCParamIdx N XIdx UIdx → ℝ`. -/
def packIOCParam (X_ref : Fin N → (XIdx → ℝ)) (U_ref : Fin N → (UIdx → ℝ)) :
    IOCParamIdx N XIdx UIdx → ℝ := Sum.elim (flattenState X_ref) (flattenCtrl U_ref)

/-- Extract the reference state trajectory `X_ref` from `p : IOCParamIdx N XIdx UIdx → ℝ`. -/
def unpackIOCParamX (p : IOCParamIdx N XIdx UIdx → ℝ) : Fin N → (XIdx → ℝ) :=
  fun t i ↦ p (Sum.inl (t, i))

/-- Extract the reference control trajectory `U_ref` from `p : IOCParamIdx N XIdx UIdx → ℝ`. -/
def unpackIOCParamU (p : IOCParamIdx N XIdx UIdx → ℝ) : Fin N → (UIdx → ℝ) :=
  fun t j ↦ p (Sum.inr (t, j))

/-- Lower-level quadratic tracking objective `J(X, U, X_ref, U_ref)` (Eq. (9)–(10)). -/
def ltiIOCLowerObj (A : Matrix XIdx XIdx ℝ) (B : Matrix XIdx UIdx ℝ) (x₀ : XIdx → ℝ)
    (Q : Matrix XIdx XIdx ℝ) (R : Matrix UIdx UIdx ℝ)
    (U : Fin N → (UIdx → ℝ)) (X_ref : Fin N → (XIdx → ℝ)) (U_ref : Fin N → (UIdx → ℝ)) : ℝ :=
  ∑ t : Fin N,
    (dotProduct (ltiRollout A B x₀ U t.succ - X_ref t)
        (Q *ᵥ (ltiRollout A B x₀ U t.succ - X_ref t)) +
      dotProduct (U t - U_ref t) (R *ᵥ (U t - U_ref t)))

/-- Definitional expansion of `Papers.arxiv_2205_02329.ltiIOCLowerObj`. -/
theorem ltiIOCLowerObj_def (A : Matrix XIdx XIdx ℝ) (B : Matrix XIdx UIdx ℝ) (x₀ : XIdx → ℝ)
    (Q : Matrix XIdx XIdx ℝ) (R : Matrix UIdx UIdx ℝ)
    (U : Fin N → (UIdx → ℝ)) (X_ref : Fin N → (XIdx → ℝ)) (U_ref : Fin N → (UIdx → ℝ)) :
    ltiIOCLowerObj A B x₀ Q R U X_ref U_ref =
      ∑ t : Fin N,
        (dotProduct (ltiRollout A B x₀ U t.succ - X_ref t)
            (Q *ᵥ (ltiRollout A B x₀ U t.succ - X_ref t)) +
          dotProduct (U t - U_ref t) (R *ᵥ (U t - U_ref t))) := by rfl

/-- Linear rollout sensitivity matrix `Ψ : Matrix (Fin N × XIdx) (Fin N × UIdx) ℝ` mapping
flattened control sequences `u` to forced states `(x^{(1)}, ..., x^{(N)})`. -/
def ltiRolloutMatrix [DecidableEq UIdx] (A : Matrix XIdx XIdx ℝ) (B : Matrix XIdx UIdx ℝ) :
    Matrix (Fin N × XIdx) (Fin N × UIdx) ℝ :=
  Matrix.of fun ti sj ↦
    ltiForcedRollout A B (unflattenCtrl (Pi.single sj 1)) ti.1.succ ti.2

/-- Matrix-vector action of `ltiRolloutMatrix A B` reproduces `ltiForcedRollout A B`. -/
theorem ltiRolloutMatrix_mulVec [DecidableEq UIdx]
    (A : Matrix XIdx XIdx ℝ) (B : Matrix XIdx UIdx ℝ)
    (u : (Fin N × UIdx) → ℝ) (t : Fin N) (i : XIdx) :
    (ltiRolloutMatrix A B *ᵥ u) (t, i) =
      ltiForcedRollout A B (unflattenCtrl u) t.succ i := by
  have hsum : ∀ s : Finset (Fin N × UIdx),
      ltiForcedRollout A B (unflattenCtrl (∑ sj ∈ s, u sj • Pi.single sj 1)) t.succ i =
        ∑ sj ∈ s, u sj *
          ltiForcedRollout A B (unflattenCtrl (Pi.single sj 1)) t.succ i := by
    intro s
    induction s using Finset.induction with
    | empty =>
      have h0 : unflattenCtrl (0 : (Fin N × UIdx) → ℝ) = 0 := rfl
      simp [h0]
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      have hadd : unflattenCtrl (u a • Pi.single a 1 + ∑ sj ∈ s, u sj • Pi.single sj 1) =
          u a • unflattenCtrl (Pi.single a 1) +
            unflattenCtrl (∑ sj ∈ s, u sj • Pi.single sj 1) := rfl
      rw [hadd, ltiForcedRollout_add, ltiForcedRollout_smul, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, ih]
  conv_rhs => rw [show u = ∑ sj ∈ Finset.univ, u sj • Pi.single sj 1 from by
    ext x; simp [Pi.single_apply]]
  rw [hsum, Matrix.mulVec, dotProduct]
  exact Finset.sum_congr rfl fun sj _ ↦ by simp [ltiRolloutMatrix, mul_comm]

/-- Horizon-block-diagonal state weighting matrix `Q̄ = I_N ⊗ Q`. -/
def blockDiagStateMatrix (Q : Matrix XIdx XIdx ℝ) : Matrix (Fin N × XIdx) (Fin N × XIdx) ℝ :=
  Matrix.of fun ti sj ↦ if ti.1 = sj.1 then Q ti.2 sj.2 else 0

/-- Horizon-block-diagonal control weighting matrix `R̄ = I_N ⊗ R`. -/
def blockDiagCtrlMatrix (R : Matrix UIdx UIdx ℝ) : Matrix (Fin N × UIdx) (Fin N × UIdx) ℝ :=
  Matrix.of fun ti sj ↦ if ti.1 = sj.1 then R ti.2 sj.2 else 0

private lemma dotProduct_blockDiag {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ)
    (X : Fin N → (ι → ℝ)) :
    dotProduct (fun ti : Fin N × ι ↦ X ti.1 ti.2)
        ((Matrix.of fun ti sj : Fin N × ι ↦ if ti.1 = sj.1 then M ti.2 sj.2 else 0) *ᵥ
          (fun ti : Fin N × ι ↦ X ti.1 ti.2)) =
      ∑ t : Fin N, dotProduct (X t) (M *ᵥ (X t)) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.of_apply]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simp only [ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

private lemma isSymm_blockDiag {ι : Type*} {M : Matrix ι ι ℝ} (hM : M.IsSymm) :
    (Matrix.of fun ti sj : Fin N × ι ↦ if ti.1 = sj.1 then M ti.2 sj.2 else 0).IsSymm := by
  ext ⟨t, i⟩ ⟨s, j⟩; dsimp [Matrix.transpose]; split_ifs <;> simp_all [hM.apply]

private lemma posSemidef_isSymm {ι : Type*} {M : Matrix ι ι ℝ} (hM : M.PosSemidef) : M.IsSymm := by
  change Mᵀ = M; simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hM.isHermitian.eq

private lemma posDef_isSymm {ι : Type*} {M : Matrix ι ι ℝ} (hM : M.PosDef) : M.IsSymm :=
  posSemidef_isSymm hM.posSemidef

omit [Fintype XIdx] in
private lemma posSemidef_blockDiagStateMatrix [Finite XIdx] {Q : Matrix XIdx XIdx ℝ}
    (hQ : Q.PosSemidef) :
    (blockDiagStateMatrix (N := N) Q).PosSemidef := by
  let := Fintype.ofFinite XIdx
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (isSymm_blockDiag (posSemidef_isSymm hQ)).eq fun x ↦ ?_
  have hx : (fun ti : Fin N × XIdx ↦ unflattenState x ti.1 ti.2) = x := rfl
  rw [star_trivial, ← hx, blockDiagStateMatrix, dotProduct_blockDiag]
  exact Finset.sum_nonneg fun t _ ↦ hQ.dotProduct_mulVec_nonneg (unflattenState x t)

omit [Fintype UIdx] in
private lemma posDef_blockDiagCtrlMatrix [Finite UIdx] {R : Matrix UIdx UIdx ℝ}
    (hR : R.PosDef) :
    (blockDiagCtrlMatrix (N := N) R).PosDef := by
  let := Fintype.ofFinite UIdx
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (isSymm_blockDiag (posDef_isSymm hR)).eq fun u hu ↦ ?_
  have hu' : (fun ti : Fin N × UIdx ↦ unflattenCtrl u ti.1 ti.2) = u := rfl
  rw [star_trivial, ← hu', blockDiagCtrlMatrix, dotProduct_blockDiag]
  obtain ⟨⟨t₀, j₀⟩, hj₀⟩ : ∃ tj, u tj ≠ 0 := Function.ne_iff.mp hu
  have ht₀ : unflattenCtrl u t₀ ≠ 0 := fun h ↦ hj₀ (congrFun h j₀)
  refine Finset.sum_pos' (fun t _ ↦ hR.posSemidef.dotProduct_mulVec_nonneg _)
    ⟨t₀, Finset.mem_univ t₀, ?_⟩
  simpa only [star_trivial] using hR.dotProduct_mulVec_pos ht₀

/-- Induced trajectory-level control Hessian `H_ctrl = 2 • (Ψᵀ * Q̄ * Ψ + R̄)`. -/
def ltiIOCHessianCtrl [DecidableEq UIdx]
    (A : Matrix XIdx XIdx ℝ) (B : Matrix XIdx UIdx ℝ)
    (Q : Matrix XIdx XIdx ℝ) (R : Matrix UIdx UIdx ℝ) :
    Matrix (Fin N × UIdx) (Fin N × UIdx) ℝ :=
  (2 : ℝ) • ((ltiRolloutMatrix A B)ᵀ * blockDiagStateMatrix Q * ltiRolloutMatrix A B +
    blockDiagCtrlMatrix R)

private lemma isSymm_ltiIOCHessianCtrl [DecidableEq UIdx]
    (A : Matrix XIdx XIdx ℝ) (B : Matrix XIdx UIdx ℝ)
    {Q : Matrix XIdx XIdx ℝ} (hQ : Q.IsSymm)
    {R : Matrix UIdx UIdx ℝ} (hR : R.IsSymm) :
    (ltiIOCHessianCtrl (N := N) A B Q R).IsSymm := by
  rw [Matrix.IsSymm, ltiIOCHessianCtrl, blockDiagStateMatrix, blockDiagCtrlMatrix,
    Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, (isSymm_blockDiag hQ).eq, (isSymm_blockDiag hR).eq,
    Matrix.mul_assoc]

/-- When `Q.PosSemidef` and `R.PosDef`, `ltiIOCHessianCtrl A B Q R` is positive definite
(hence invertible). -/
theorem posDef_ltiIOCHessianCtrl [DecidableEq UIdx]
    (A : Matrix XIdx XIdx ℝ) (B : Matrix XIdx UIdx ℝ)
    {Q : Matrix XIdx XIdx ℝ} (hQ : Q.PosSemidef)
    {R : Matrix UIdx UIdx ℝ} (hR : R.PosDef) :
    (ltiIOCHessianCtrl (N := N) A B Q R).PosDef := by
  have hQbar := posSemidef_blockDiagStateMatrix (N := N) hQ
  have hRbar := posDef_blockDiagCtrlMatrix (N := N) hR
  have hΨQΨ : ((ltiRolloutMatrix (N := N) A B)ᵀ * blockDiagStateMatrix (N := N) Q *
      ltiRolloutMatrix (N := N) A B).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hQbar.conjTranspose_mul_mul_same (ltiRolloutMatrix (N := N) A B)
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun u hu ↦ ?_
  · rw [ltiIOCHessianCtrl, two_smul]
    exact (hΨQΨ.isHermitian.add hRbar.isHermitian).add (hΨQΨ.isHermitian.add hRbar.isHermitian)
  · rw [ltiIOCHessianCtrl, two_smul, Matrix.add_mulVec, dotProduct_add,
      Matrix.add_mulVec, dotProduct_add, star_trivial]
    have h1 := hΨQΨ.dotProduct_mulVec_nonneg u
    have h2 := hRbar.dotProduct_mulVec_pos hu
    simp only [star_trivial] at h1 h2; linarith

/-- Parameter-to-linear-term coupling matrix `C_ioc` for the unconstrained LTI IOC lower QP. -/
def ltiIOCCouplingMatrix [DecidableEq UIdx]
    (A : Matrix XIdx XIdx ℝ) (B : Matrix XIdx UIdx ℝ)
    (Q : Matrix XIdx XIdx ℝ) (R : Matrix UIdx UIdx ℝ) :
    Matrix (Fin N × UIdx) (IOCParamIdx N XIdx UIdx) ℝ :=
  (2 : ℝ) • Matrix.of fun ij p ↦ match p with
    | Sum.inl ti =>
      ((ltiRolloutMatrix (N := N) A B)ᵀ * blockDiagStateMatrix (N := N) Q) ij ti
    | Sum.inr sj => blockDiagCtrlMatrix (N := N) R ij sj

/-- Constant linear-term offset `d_ioc` arising from initial state `x₀`. -/
def ltiIOCOffsetVec [DecidableEq UIdx]
    (A : Matrix XIdx XIdx ℝ) (B : Matrix XIdx UIdx ℝ) (x₀ : XIdx → ℝ)
    (Q : Matrix XIdx XIdx ℝ) : (Fin N × UIdx) → ℝ :=
  -((2 : ℝ) • (((ltiRolloutMatrix A B)ᵀ * blockDiagStateMatrix Q) *ᵥ
    flattenState fun t : Fin N ↦ ltiZeroInputRollout A x₀ t.succ))

/-- Closed-form unique optimal control `U⋆(p)` for unconstrained discrete-time LTI IOC. -/
noncomputable def ltiIOCOptimalControl [DecidableEq UIdx]
    (A : Matrix XIdx XIdx ℝ) (B : Matrix XIdx UIdx ℝ) (x₀ : XIdx → ℝ)
    (Q : Matrix XIdx XIdx ℝ) (R : Matrix UIdx UIdx ℝ)
    (p : IOCParamIdx N XIdx UIdx → ℝ) : Fin N → (UIdx → ℝ) :=
  unflattenCtrl (linearParamQPSol (ltiIOCHessianCtrl A B Q R)
    (ltiIOCCouplingMatrix A B Q R) (ltiIOCOffsetVec A B x₀ Q) p)

/-- Closed-form optimal state trajectory `X⋆(p) = ltiRollout A B x₀ (U⋆(p))`. -/
noncomputable def ltiIOCOptimalState [DecidableEq UIdx]
    (A : Matrix XIdx XIdx ℝ) (B : Matrix XIdx UIdx ℝ) (x₀ : XIdx → ℝ)
    (Q : Matrix XIdx XIdx ℝ) (R : Matrix UIdx UIdx ℝ)
    (p : IOCParamIdx N XIdx UIdx → ℝ) : Fin (N + 1) → (XIdx → ℝ) :=
  ltiRollout A B x₀ (ltiIOCOptimalControl A B x₀ Q R p)

private lemma dotProduct_mulVec_left {m n : Type*} [Fintype m] [Fintype n]
    (w : m → ℝ) (M : Matrix m n ℝ) (u : n → ℝ) :
    dotProduct w (M *ᵥ u) = dotProduct u (Mᵀ *ᵥ w) := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]

/-- Quadratic decomposition of `ltiIOCLowerObj` in terms of `linearParamQPObj` up to a
control-independent offset. -/
theorem ltiIOCLowerObj_eq_linearParamQPObj_add_const [DecidableEq UIdx]
    (A : Matrix XIdx XIdx ℝ) (B : Matrix XIdx UIdx ℝ) (x₀ : XIdx → ℝ)
    {Q : Matrix XIdx XIdx ℝ} (hQ : Q.IsSymm)
    {R : Matrix UIdx UIdx ℝ} (hR : R.IsSymm)
    (U : Fin N → (UIdx → ℝ)) (p : IOCParamIdx N XIdx UIdx → ℝ) :
    ltiIOCLowerObj A B x₀ Q R U (unpackIOCParamX p) (unpackIOCParamU p) =
      linearParamQPObj (ltiIOCHessianCtrl A B Q R) (ltiIOCCouplingMatrix A B Q R)
        (ltiIOCOffsetVec A B x₀ Q) (flattenCtrl U) p +
      ltiIOCLowerObj A B x₀ Q R 0 (unpackIOCParamX p) (unpackIOCParamU p) := by
  let xFree : (Fin N × XIdx) → ℝ :=
    flattenState fun t : Fin N ↦ ltiZeroInputRollout A x₀ t.succ
  let xRef : (Fin N × XIdx) → ℝ := flattenState (unpackIOCParamX p)
  let uRef : (Fin N × UIdx) → ℝ := flattenCtrl (unpackIOCParamU p)
  let Qbar := blockDiagStateMatrix (N := N) Q
  let Rbar := blockDiagCtrlMatrix (N := N) R
  have hQbar_symm : Qbarᵀ = Qbar := (isSymm_blockDiag hQ).eq
  have hRbar_symm : Rbarᵀ = Rbar := (isSymm_blockDiag hR).eq
  let Ψ := ltiRolloutMatrix (N := N) A B
  let u := flattenCtrl U
  have hstate : ∀ V : Fin N → (UIdx → ℝ),
      flattenState (fun t : Fin N ↦ ltiRollout A B x₀ V t.succ - unpackIOCParamX p t) =
        Ψ *ᵥ flattenCtrl V + (xFree - xRef) := fun V ↦ by
    ext ⟨t, i⟩
    simp only [flattenState, Pi.sub_apply, Pi.add_apply, ltiRollout_eq_zeroInput_add_linear,
      ltiRolloutMatrix_mulVec, xFree, xRef, Ψ]
    change ltiZeroInputRollout A x₀ t.succ i + ltiForcedRollout A B V t.succ i -
        unpackIOCParamX p t i =
      ltiForcedRollout A B V t.succ i +
        (ltiZeroInputRollout A x₀ t.succ i - unpackIOCParamX p t i)
    ring
  have hobj_sum : ∀ V : Fin N → (UIdx → ℝ),
      ltiIOCLowerObj A B x₀ Q R V (unpackIOCParamX p) (unpackIOCParamU p) =
        dotProduct (Ψ *ᵥ flattenCtrl V + (xFree - xRef))
          (Qbar *ᵥ (Ψ *ᵥ flattenCtrl V + (xFree - xRef))) +
          dotProduct (flattenCtrl V - uRef) (Rbar *ᵥ (flattenCtrl V - uRef)) := fun V ↦ by
    rw [ltiIOCLowerObj_def, Finset.sum_add_distrib, ← dotProduct_blockDiag Q,
      ← dotProduct_blockDiag R]
    change dotProduct (flattenState fun t : Fin N ↦ ltiRollout A B x₀ V t.succ -
        unpackIOCParamX p t) (Qbar *ᵥ flattenState fun t : Fin N ↦
          ltiRollout A B x₀ V t.succ - unpackIOCParamX p t) +
      dotProduct (flattenCtrl V - uRef) (Rbar *ᵥ (flattenCtrl V - uRef)) = _
    rw [hstate V]
  have hquadQ : dotProduct (Ψ *ᵥ u) (Qbar *ᵥ (Ψ *ᵥ u)) =
      dotProduct u ((Ψᵀ * Qbar * Ψ) *ᵥ u) := by
    rw [dotProduct_comm, dotProduct_mulVec_left, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  have hcrossQ1 : ∀ w, dotProduct (Ψ *ᵥ u) (Qbar *ᵥ w) = dotProduct u ((Ψᵀ * Qbar) *ᵥ w) :=
    fun w ↦ by rw [dotProduct_comm, dotProduct_mulVec_left, ← Matrix.mulVec_mulVec]
  have hcrossQ2 : ∀ w, dotProduct w (Qbar *ᵥ (Ψ *ᵥ u)) = dotProduct u ((Ψᵀ * Qbar) *ᵥ w) :=
    fun w ↦ by rw [dotProduct_mulVec_left, hQbar_symm, hcrossQ1 w]
  have hcrossR : dotProduct uRef (Rbar *ᵥ u) = dotProduct u (Rbar *ᵥ uRef) := by
    rw [dotProduct_mulVec_left, hRbar_symm]
  have hC_mul : ltiIOCCouplingMatrix A B Q R *ᵥ p + ltiIOCOffsetVec A B x₀ Q =
      (2 : ℝ) • ((Ψᵀ * Qbar) *ᵥ (xRef - xFree) + Rbar *ᵥ uRef) := by
    ext ij
    simp only [ltiIOCCouplingMatrix, ltiIOCOffsetVec, Matrix.smul_mulVec, Matrix.mulVec,
      dotProduct, Fintype.sum_sum_type, Matrix.of_apply, Pi.add_apply, Pi.neg_apply,
      Pi.smul_apply, smul_eq_mul, Matrix.mulVec_sub, Pi.sub_apply, xRef, xFree, uRef,
      unpackIOCParamX, unpackIOCParamU, flattenState, flattenCtrl, Ψ, Qbar, Rbar]
    ring
  rw [hobj_sum U, hobj_sum 0, show flattenCtrl (0 : Fin N → (UIdx → ℝ)) = 0 from rfl,
    Matrix.mulVec_zero, zero_add, zero_sub, Matrix.mulVec_neg, neg_dotProduct, dotProduct_neg,
    neg_neg, linearParamQPObj_def, hC_mul]
  simp only [ltiIOCHessianCtrl, Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.mulVec_add,
    Matrix.mulVec_sub, dotProduct_add, add_dotProduct, dotProduct_sub, sub_dotProduct,
    dotProduct_smul, smul_dotProduct, smul_eq_mul]
  rw [hquadQ, hcrossQ1, hcrossQ1, hcrossQ2, hcrossQ2, hcrossR,
    dotProduct_comm ((Ψᵀ * Qbar) *ᵥ xRef) u, dotProduct_comm ((Ψᵀ * Qbar) *ᵥ xFree) u,
    dotProduct_comm (Rbar *ᵥ uRef) u]
  simp only [Ψ, Qbar, Rbar, xFree, xRef, uRef]
  ring

/-- **Unique global optimality of `ltiIOCOptimalControl`** when `Q.PosSemidef` and `R.PosDef`. -/
theorem ltiIOCLowerObj_strict_min [DecidableEq UIdx]
    (A : Matrix XIdx XIdx ℝ) (B : Matrix XIdx UIdx ℝ) (x₀ : XIdx → ℝ)
    {Q : Matrix XIdx XIdx ℝ} (hQ : Q.PosSemidef)
    {R : Matrix UIdx UIdx ℝ} (hR : R.PosDef)
    (X_ref : Fin N → (XIdx → ℝ)) (U_ref : Fin N → (UIdx → ℝ)) :
    let UStar := ltiIOCOptimalControl A B x₀ Q R (packIOCParam X_ref U_ref)
    ∀ U : Fin N → (UIdx → ℝ), U ≠ UStar →
      ltiIOCLowerObj A B x₀ Q R UStar X_ref U_ref <
        ltiIOCLowerObj A B x₀ Q R U X_ref U_ref := by
  intro UStar U hne
  let p := packIOCParam X_ref U_ref
  have hmin := linearParamQPObj_strict_min (posDef_ltiIOCHessianCtrl A B hQ hR)
    (ltiIOCCouplingMatrix A B Q R) (ltiIOCOffsetVec A B x₀ Q) p (flattenCtrl U)
    (fun heq ↦ hne (by ext t i; exact congrFun heq (t, i)))
  change ltiIOCLowerObj A B x₀ Q R UStar (unpackIOCParamX p) (unpackIOCParamU p) <
    ltiIOCLowerObj A B x₀ Q R U (unpackIOCParamX p) (unpackIOCParamU p)
  rw [ltiIOCLowerObj_eq_linearParamQPObj_add_const A B x₀ (posSemidef_isSymm hQ)
      (posDef_isSymm hR) UStar p,
    ltiIOCLowerObj_eq_linearParamQPObj_add_const A B x₀ (posSemidef_isSymm hQ)
      (posDef_isSymm hR) U p]
  change linearParamQPObj (ltiIOCHessianCtrl A B Q R) (ltiIOCCouplingMatrix A B Q R)
      (ltiIOCOffsetVec A B x₀ Q) (linearParamQPSol (ltiIOCHessianCtrl A B Q R)
        (ltiIOCCouplingMatrix A B Q R) (ltiIOCOffsetVec A B x₀ Q) p) p + _ < _
  linarith

/-- **Section 5.3**: the stacked Hessian `H_p U⋆` of the unconstrained LTI IOC optimal control
vanishes identically. -/
theorem stackedHessianMap_ltiIOCOptimalControl [DecidableEq XIdx] [DecidableEq UIdx]
    (A : Matrix XIdx XIdx ℝ) (B : Matrix XIdx UIdx ℝ) (x₀ : XIdx → ℝ)
    (Q : Matrix XIdx XIdx ℝ) (R : Matrix UIdx UIdx ℝ)
    (p : IOCParamIdx N XIdx UIdx → ℝ) :
    stackedHessianMap
      (fun p' ↦ flattenCtrl (ltiIOCOptimalControl A B x₀ Q R p')) p = 0 :=
  stackedHessianMap_linearParamQPSol (ltiIOCHessianCtrl A B Q R)
    (ltiIOCCouplingMatrix A B Q R) (ltiIOCOffsetVec A B x₀ Q) p

/-- **Section 5.3 (`experiments.tex:55`)**: the unconstrained upper IOC tracking loss is
globally convex (`ConvexOn ℝ Set.univ`) in `p = (X_ref, U_ref)`. -/
theorem convexOn_unconstrained_lti_ioc [DecidableEq UIdx]
    (A : Matrix XIdx XIdx ℝ) (B : Matrix XIdx UIdx ℝ) (x₀ : XIdx → ℝ)
    (Q : Matrix XIdx XIdx ℝ) (R : Matrix UIdx UIdx ℝ)
    (X_e : Fin (N + 1) → (XIdx → ℝ)) (U_e : Fin N → (UIdx → ℝ)) :
    ConvexOn ℝ Set.univ (fun p : IOCParamIdx N XIdx UIdx → ℝ ↦
      ∑ t : Fin (N + 1), ∑ i : XIdx,
        (X_e t i - ltiIOCOptimalState A B x₀ Q R p t i) ^ 2 +
      ∑ t : Fin N, ∑ j : UIdx,
        (U_e t j - ltiIOCOptimalControl A B x₀ Q R p t j) ^ 2) := by
  classical
  let H := ltiIOCHessianCtrl (N := N) A B Q R
  let C := ltiIOCCouplingMatrix (N := N) A B Q R
  let d := ltiIOCOffsetVec (N := N) A B x₀ Q
  let Ψ := ltiRolloutMatrix (N := N) A B
  let xFree : (Fin N × XIdx) → ℝ :=
    flattenState fun t : Fin N ↦ ltiZeroInputRollout A x₀ t.succ
  have hU_term : ConvexOn ℝ Set.univ (fun p : IOCParamIdx N XIdx UIdx → ℝ ↦
      ∑ t : Fin N, ∑ j : UIdx,
        (U_e t j - ltiIOCOptimalControl A B x₀ Q R p t j) ^ 2) := by
    refine (convexOn_unconstrained_qp_tracking H C d (flattenCtrl U_e)).congr fun p _ ↦ ?_
    simp only [Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun j _ ↦ sub_sq_comm _ _
  have hX_succ_term : ConvexOn ℝ Set.univ (fun p : IOCParamIdx N XIdx UIdx → ℝ ↦
      ∑ t : Fin N, ∑ i : XIdx,
        (X_e t.succ i - ltiIOCOptimalState A B x₀ Q R p t.succ i) ^ 2) := by
    let CX : Matrix (Fin N × XIdx) (IOCParamIdx N XIdx UIdx) ℝ := Ψ * H⁻¹ * C
    let dX : (Fin N × XIdx) → ℝ := Ψ *ᵥ (H⁻¹ *ᵥ d) + xFree
    refine (convexOn_unconstrained_qp_tracking (1 : Matrix (Fin N × XIdx) (Fin N × XIdx) ℝ)
      CX dX (flattenState fun t : Fin N ↦ X_e t.succ)).congr fun p _ ↦ ?_
    simp only [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    rw [ltiIOCOptimalState, ltiRollout_eq_zeroInput_add_linear, Pi.add_apply,
      ltiIOCOptimalControl, ← ltiRolloutMatrix_mulVec]
    change (linearParamQPSol (1 : Matrix (Fin N × XIdx) (Fin N × XIdx) ℝ) CX dX p (t, i) -
        X_e t.succ i) ^ 2 =
      (X_e t.succ i - (xFree (t, i) + (Ψ *ᵥ linearParamQPSol H C d p) (t, i))) ^ 2
    rw [linearParamQPSol_def, linearParamQPSol_def, inv_one, Matrix.one_mulVec]
    simp only [CX, dX, xFree, Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mul_assoc,
      Pi.add_apply]
    ring
  refine ((convexOn_const (∑ i : XIdx, (X_e 0 i - x₀ i) ^ 2) convex_univ).add
    hX_succ_term).add hU_term |>.congr fun p _ ↦ ?_
  simp only [Pi.add_apply, Fin.sum_univ_succ, ltiIOCOptimalState, ltiRollout_zero, add_assoc]

private lemma contDiff_matrix_mulVec {r c : Type*} [Fintype r] [Fintype c] (M : Matrix r c ℝ) :
    ContDiff ℝ 2 (fun x : c → ℝ ↦ M *ᵥ x) :=
  contDiff_pi.mpr fun _ ↦ ContDiff.sum fun j _ ↦ contDiff_const.mul
    (ContinuousLinearMap.proj (R := ℝ) j : (c → ℝ) →L[ℝ] ℝ).contDiff

private lemma coordJacobian_matrix_mulVec {r c : Type*} [Fintype c] [DecidableEq c]
    (M : Matrix r c ℝ) (x : c → ℝ) :
    coordJacobian (fun x' : c → ℝ ↦ M *ᵥ x') x = M := by
  ext i j
  let pr : c → (c → ℝ) →L[ℝ] ℝ := fun k ↦ ContinuousLinearMap.proj (R := ℝ) k
  have hfd : HasFDerivAt (fun x' : c → ℝ ↦ ∑ k : c, M i k * x' k)
      (∑ k : c, M i k • pr k) x :=
    HasFDerivAt.fun_sum fun k _ ↦ (pr k).hasFDerivAt.const_mul (M i k)
  rw [coordJacobian_apply, show (fun x' : c → ℝ ↦ (M *ᵥ x') i) =
    fun x' ↦ ∑ k : c, M i k * x' k from rfl, hfd.fderiv, sum_apply]
  simp [pr, Pi.single_apply]

/-- **Section 5.3**: the control partial gradient (`partialGradX`) of the unconstrained LTI IOC
lower objective `ltiIOCLowerObj` matches the linearly parameterized QP FOOC `linearParamQPFOOC`
whenever `Q` and `R` are symmetric. -/
theorem partialGradX_ltiIOCLowerObj [DecidableEq UIdx]
    (A : Matrix XIdx XIdx ℝ) (B : Matrix XIdx UIdx ℝ) (x₀ : XIdx → ℝ)
    {Q : Matrix XIdx XIdx ℝ} (hQ : Q.IsSymm)
    {R : Matrix UIdx UIdx ℝ} (hR : R.IsSymm)
    (u : (Fin N × UIdx) → ℝ) (p : IOCParamIdx N XIdx UIdx → ℝ) :
    partialGradX
      (fun u' p' ↦ ltiIOCLowerObj A B x₀ Q R (unflattenCtrl u')
        (unpackIOCParamX p') (unpackIOCParamU p')) u p =
      linearParamQPFOOC (ltiIOCHessianCtrl A B Q R) (ltiIOCCouplingMatrix A B Q R)
        (ltiIOCOffsetVec A B x₀ Q) u p := by
  have hgrad : partialGradX
      (fun u' p' ↦ ltiIOCLowerObj A B x₀ Q R (unflattenCtrl u')
        (unpackIOCParamX p') (unpackIOCParamU p')) u p =
      partialGradX (linearParamQPObj (ltiIOCHessianCtrl A B Q R)
        (ltiIOCCouplingMatrix A B Q R) (ltiIOCOffsetVec A B x₀ Q)) u p := by
    ext i
    rw [partialGradX_apply, show (fun u' ↦ ltiIOCLowerObj A B x₀ Q R (unflattenCtrl u')
        (unpackIOCParamX p) (unpackIOCParamU p)) =
      fun u' ↦ linearParamQPObj (ltiIOCHessianCtrl A B Q R) (ltiIOCCouplingMatrix A B Q R)
        (ltiIOCOffsetVec A B x₀ Q) u' p +
        ltiIOCLowerObj A B x₀ Q R 0 (unpackIOCParamX p) (unpackIOCParamU p) from
      funext fun u' ↦ ltiIOCLowerObj_eq_linearParamQPObj_add_const A B x₀ hQ hR
        (unflattenCtrl u') p, partialGradX_apply, fderiv_add_const]
  rw [hgrad]
  exact partialGradX_linearParamQPObj (isSymm_ltiIOCHessianCtrl A B hQ hR)
    (ltiIOCCouplingMatrix A B Q R) (ltiIOCOffsetVec A B x₀ Q) u p

/-- **Section 5.3**: when `Q.PosSemidef` and `R.PosDef`, the unconstrained LTI IOC optimal
control satisfies `partialGradX ... (flattenCtrl (ltiIOCOptimalControl A B x₀ Q R p)) p = 0`. -/
theorem partialGradX_ltiIOCLowerObj_sol [DecidableEq UIdx]
    (A : Matrix XIdx XIdx ℝ) (B : Matrix XIdx UIdx ℝ) (x₀ : XIdx → ℝ)
    {Q : Matrix XIdx XIdx ℝ} (hQ : Q.PosSemidef)
    {R : Matrix UIdx UIdx ℝ} (hR : R.PosDef)
    (p : IOCParamIdx N XIdx UIdx → ℝ) :
    partialGradX
      (fun u' p' ↦ ltiIOCLowerObj A B x₀ Q R (unflattenCtrl u')
        (unpackIOCParamX p') (unpackIOCParamU p'))
      (flattenCtrl (ltiIOCOptimalControl A B x₀ Q R p)) p = 0 := by
  rw [partialGradX_ltiIOCLowerObj A B x₀ (posSemidef_isSymm hQ) (posDef_isSymm hR)]
  exact linearParamQPFOOC_sol (posDef_ltiIOCHessianCtrl A B hQ hR).det_pos.ne'.isUnit
    (ltiIOCCouplingMatrix A B Q R) (ltiIOCOffsetVec A B x₀ Q) p

/-- **Section 5.3 (`experiments.tex:55`)**: applying the Second-Order Implicit Function Theorem
(`secondOrder_ift_eq`, Theorem 2) directly to the unconstrained LTI IOC first-order optimality
residual `k(u, p) = ∇_u J(u, p)` yields `stackedHessianMap (fun p' ↦ flattenCtrl (U⋆ p')) p = 0`. -/
theorem secondOrder_ift_ltiIOCOptimalControl [DecidableEq XIdx] [DecidableEq UIdx]
    (A : Matrix XIdx XIdx ℝ) (B : Matrix XIdx UIdx ℝ) (x₀ : XIdx → ℝ)
    {Q : Matrix XIdx XIdx ℝ} (hQ : Q.PosSemidef)
    {R : Matrix UIdx UIdx ℝ} (hR : R.PosDef)
    (p : IOCParamIdx N XIdx UIdx → ℝ) :
    stackedHessianMap
      (fun p' ↦ flattenCtrl (ltiIOCOptimalControl A B x₀ Q R p')) p = 0 := by
  let H := ltiIOCHessianCtrl (N := N) A B Q R
  let C := ltiIOCCouplingMatrix (N := N) A B Q R
  let d := ltiIOCOffsetVec (N := N) A B x₀ Q
  let k : ((Fin N × UIdx) → ℝ) → (IOCParamIdx N XIdx UIdx → ℝ) → ((Fin N × UIdx) → ℝ) :=
    partialGradX (fun u' p' ↦ ltiIOCLowerObj A B x₀ Q R (unflattenCtrl u')
      (unpackIOCParamX p') (unpackIOCParamU p'))
  let uStar : (IOCParamIdx N XIdx UIdx → ℝ) → ((Fin N × UIdx) → ℝ) :=
    fun p' ↦ flattenCtrl (ltiIOCOptimalControl A B x₀ Q R p')
  have hk_eq : k = linearParamQPFOOC H C d := by
    funext u' p'
    exact partialGradX_ltiIOCLowerObj A B x₀ (posSemidef_isSymm hQ) (posDef_isSymm hR) u' p'
  have hk_cd : ContDiffAt ℝ 2 (Function.uncurry k) (uStar p, p) := by
    rw [hk_eq, show Function.uncurry (linearParamQPFOOC H C d) =
        fun qp : ((Fin N × UIdx) → ℝ) × (IOCParamIdx N XIdx UIdx → ℝ) ↦
          H *ᵥ qp.1 - (C *ᵥ qp.2 + d) from by ext ⟨u', p'⟩ i; simp [linearParamQPFOOC_def]]
    exact (((contDiff_matrix_mulVec H).comp contDiff_fst).sub
      (((contDiff_matrix_mulVec C).comp contDiff_snd).add contDiff_const)).contDiffAt
  have hJacX_eq : ∀ u' p', partialJacX (linearParamQPFOOC H C d) u' p' = H := fun u' p' ↦ by
    rw [partialJacX_def, show (fun z' ↦ linearParamQPFOOC H C d z' p') =
      fun z' ↦ H *ᵥ z' - (C *ᵥ p' + d) from by ext z' i; simp [linearParamQPFOOC_def]]
    ext i j
    simp only [coordJacobian_apply, Pi.sub_apply, fderiv_sub_const]
    exact congrFun (congrFun (coordJacobian_matrix_mulVec H u') i) j
  have hJacU_eq : ∀ u' p', partialJacU (linearParamQPFOOC H C d) u' p' = -C := fun u' p' ↦ by
    rw [partialJacU_def, show (fun q' ↦ linearParamQPFOOC H C d u' q') =
      fun q' ↦ -(C *ᵥ q') + (H *ᵥ u' - d) from by ext q' i; simp [linearParamQPFOOC_def]; ring]
    ext i j
    simp only [coordJacobian_apply, Pi.add_apply, Pi.neg_apply, fderiv_add_const, fderiv_fun_neg,
      neg_apply, Matrix.neg_apply]
    exact congrArg Neg.neg (congrFun (congrFun (coordJacobian_matrix_mulVec C p') i) j)
  have hdet : IsUnit (partialJacX k (uStar p) p).det := by
    rw [hk_eq, hJacX_eq]
    exact (posDef_ltiIOCHessianCtrl A B hQ hR).det_pos.ne'.isUnit
  have hift := secondOrder_ift_eq hk_cd (contDiff_linearParamQPSol H C d).contDiffAt
    (Filter.Eventually.of_forall fun p' ↦ partialGradX_ltiIOCLowerObj_sol A B x₀ hQ hR p') hdet
  rw [hift, hk_eq, stackedHessianSnd_eq_stackedJacobian, stackedMixedDerivSwap_eq_stackedJacobian,
    stackedMixedDeriv_eq_stackedJacobian, stackedHessianFst_eq_stackedJacobian]
  simp_rw [hJacU_eq, hJacX_eq, stackedJacobian_const]
  simp

end UnconstrainedIOC

end Papers.arxiv_2205_02329
