module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ewa M. Bednarczuk and Giovanni Bruccola, "Finding global solutions for a class of possibly
nonconvex QCQP problems through the S-lemma", arXiv:2206.00618 (v1),
https://arxiv.org/abs/2206.00618. Original paper copyright (c) 2022 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2206_00618.TwoConstraintPencil
public import Papers.arxiv_2206_00618.SDPRelaxation
public import Papers.arxiv_2206_00618.ScalarQCQP

/-!
# Strong-Convexity Projection `(P1)` and Two-Constraint Comparison Results

Formalization of the strong-convexity projection S-QCQP problem `(P1)` and the `m = 2`
comparison results from Section 6 of Bednarczuk and Bruccola (`arXiv:2206.00618v1`):

1. **Strong-convexity projection S-QCQP problem `(P1)` (`\eqref{problem1a}`)**:
   minimize `J(x) = (1/2) ‖x - z‖²` subject to `f_k(x) = a_k ‖x‖² + b_kᵀ x + c_k ≤ 0` for
   `k : m`, together with variable shift `P.shiftCenter` (`x̄ = x - z`) reducing any `z ≠ 0`
   instance to zero center `P.center = 0`, global minimum attainment
   (`P1Problem.exists_globalMin_of_feasible`), and KKT characterization
   (`P1Problem.isGlobalMin_iff_exists_isKKT`, `P1Problem.isGlobalMin_of_isKKT`), plus the
   exact nonzero-multiplier conditions (`not_exists_isKKTZeroCenter_zero_of_not_isFeasible_zero`,
   `P1Problem.kkt_multiplier_ne_zero_of_not_isFeasible_center`) and an unconditional
   non-degenerate witness (`exists_p1_kkt_witness`).
2. **Comparison results for `m = 2` and Locatelli's counterexample**:
   - Schur-complement characterization of definite homogenized pencils for scalar quadratic
     functionals (`posDef_homogMatrix_scalar_iff`).
   - Fritz-John necessity (`ScalarQCQP.exists_isFritzJohn_of_posDef_homogPencil`) and
     KKT equivalence (`ScalarQCQP.isGlobalMin_iff_exists_isKKT_of_posDef_homogPencil`) for
     2-constraint scalar QCQPs under a definite homogenized pencil (`2 ≤ n`).
   - Locatelli's 1D non-exactness counterexample (`locatelli_example_sdp2_not_exact`).

## Main declarations

- `Papers.arxiv_2206_00618.P1Problem`, `Papers.arxiv_2206_00618.P1Problem.shiftCenter`,
  `Papers.arxiv_2206_00618.P1Problem.toScalarQCQP`,
  `Papers.arxiv_2206_00618.P1Problem.IsFeasible`,
  `Papers.arxiv_2206_00618.P1Problem.IsGlobalMin`,
  `Papers.arxiv_2206_00618.P1Problem.HasSlater`, `Papers.arxiv_2206_00618.P1Problem.IsKKT`,
  `Papers.arxiv_2206_00618.P1Problem.IsKKTZeroCenter`,
  `Papers.arxiv_2206_00618.P1Problem.exists_globalMin_of_feasible`,
  `Papers.arxiv_2206_00618.P1Problem.isGlobalMin_iff_exists_isKKT`,
  `Papers.arxiv_2206_00618.P1Problem.isGlobalMin_of_isKKT`,
  `Papers.arxiv_2206_00618.not_exists_isKKTZeroCenter_zero_of_not_isFeasible_zero`,
  `Papers.arxiv_2206_00618.P1Problem.kkt_multiplier_ne_zero_of_not_isFeasible_center`,
  `Papers.arxiv_2206_00618.exists_p1_kkt_witness`.
- `Papers.arxiv_2206_00618.posDef_homogMatrix_scalar_iff`,
  `Papers.arxiv_2206_00618.ScalarQCQP.exists_isFritzJohn_of_posDef_homogPencil`,
  `Papers.arxiv_2206_00618.ScalarQCQP.isGlobalMin_iff_exists_isKKT_of_posDef_homogPencil`,
  `Papers.arxiv_2206_00618.locatelli_example_sdp2_not_exact`.

## Source correspondence

`BednarczukBruccola.tex` (`arXiv:2206.00618v1`), Section 6:
- `\eqref{problem1a}`, `\eqref{kktp1}`, `\eqref{kktp2}`, `\eqref{kktp9}`, center shift (line 1003):
  `P1Problem`, `P1Problem.shiftCenter`, `P1Problem.IsKKT`, `P1Problem.IsKKTZeroCenter`,
  `P1Problem.exists_globalMin_of_feasible`, `P1Problem.isGlobalMin_iff_exists_isKKT`,
  `not_exists_isKKTZeroCenter_zero_of_not_isFeasible_zero`,
  `P1Problem.kkt_multiplier_ne_zero_of_not_isFeasible_center`.
- `\label{jeyam2}` and Remark 6: `posDef_homogMatrix_scalar_iff`,
  `ScalarQCQP.exists_isFritzJohn_of_posDef_homogPencil`,
  `ScalarQCQP.isGlobalMin_iff_exists_isKKT_of_posDef_homogPencil`.
- Example 14 (Locatelli 2016): `locatelli_example_sdp2_not_exact`.

## Formalization notes

Same KKT multiplier `γ ≥ 0` note as in general and scalar QCQP characterizations: when
`P.center` is feasible (for example `0` when `P.center = 0`), `γ = 0` is a valid KKT multiplier at
`x* = P.center`, whereas whenever `¬ P.IsFeasible P.center` every KKT multiplier is necessarily
nonzero (`P1Problem.kkt_multiplier_ne_zero_of_not_isFeasible_center`).
See `Papers/arxiv_2206_00618/README.md` (`## Formalization Notes`).
-/

public section

noncomputable section

open Set
open scoped Matrix MatrixOrder

namespace Papers.arxiv_2206_00618

/-! ### Problem `(P1)` and Strong-Convexity Attainment (`\eqref{problem1a}`) -/

section P1

/-- The strong-convexity S-QCQP problem `\eqref{problem1a}`:
minimize `J(x) = (1/2) ‖x - z‖²` subject to `f_k(x) = a_k ‖x‖² + b_kᵀ x + c_k ≤ 0`.
Here `P.lin k` is `b_k` directly (without a factor of `2`). -/
@[ext]
structure P1Problem (n m : Type*) where
  /-- Target point `z ∈ ℝⁿ`. -/
  center : n → ℝ
  /-- Quadratic coefficients `a_k`. -/
  quadCoeff : m → ℝ
  /-- Linear vectors `b_k` in `a_k ‖x‖² + b_kᵀ x + c_k`. -/
  lin : m → n → ℝ
  /-- Constant terms `c_k`. -/
  const : m → ℝ

variable {n m : Type*} [Fintype n]

/-- Objective function `J(x) = (1/2) ((x - z) ⬝ᵥ (x - z))` of `\eqref{problem1a}`. -/
@[expose]
def P1Problem.objEval (P : P1Problem n m) (x : n → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ((x - P.center) ⬝ᵥ (x - P.center))

/-- Definitional unfolding of `P1Problem.objEval`. -/
lemma P1Problem.objEval_def (P : P1Problem n m) (x : n → ℝ) :
    P.objEval x = (1 / 2 : ℝ) * ((x - P.center) ⬝ᵥ (x - P.center)) :=
  rfl

/-- Evaluation formula for `P1Problem.objEval`. -/
@[grind =]
lemma P1Problem.objEval_apply (P : P1Problem n m) (x : n → ℝ) :
    P.objEval x = (1 / 2 : ℝ) * ((x - P.center) ⬝ᵥ (x - P.center)) :=
  rfl

/-- Constraint evaluation `f_k(x) = a_k (x ⬝ᵥ x) + b_k ⬝ᵥ x + c_k` of `\eqref{problem1a}`. -/
@[expose]
def P1Problem.conEval (P : P1Problem n m) (k : m) (x : n → ℝ) : ℝ :=
  P.quadCoeff k * (x ⬝ᵥ x) + P.lin k ⬝ᵥ x + P.const k

/-- Definitional unfolding of `P1Problem.conEval`. -/
lemma P1Problem.conEval_def (P : P1Problem n m) (k : m) (x : n → ℝ) :
    P.conEval k x = P.quadCoeff k * (x ⬝ᵥ x) + P.lin k ⬝ᵥ x + P.const k :=
  rfl

/-- Evaluation formula for `P1Problem.conEval`. -/
@[grind =]
lemma P1Problem.conEval_apply (P : P1Problem n m) (k : m) (x : n → ℝ) :
    P.conEval k x = P.quadCoeff k * (x ⬝ᵥ x) + P.lin k ⬝ᵥ x + P.const k :=
  rfl

/-- Primal feasibility for `P1Problem`. -/
@[expose]
def P1Problem.IsFeasible (P : P1Problem n m) (x : n → ℝ) : Prop :=
  ∀ k : m, P.conEval k x ≤ 0

/-- Definitional unfolding of `P1Problem.IsFeasible`. -/
lemma P1Problem.isFeasible_def (P : P1Problem n m) (x : n → ℝ) :
    P.IsFeasible x = ∀ k : m, P.conEval k x ≤ 0 :=
  rfl

/-- Global minimality for `P1Problem`. -/
@[expose]
def P1Problem.IsGlobalMin (P : P1Problem n m) (xStar : n → ℝ) : Prop :=
  P.IsFeasible xStar ∧ ∀ x : n → ℝ, P.IsFeasible x → P.objEval xStar ≤ P.objEval x

/-- Definitional unfolding of `P1Problem.IsGlobalMin`. -/
lemma P1Problem.isGlobalMin_def (P : P1Problem n m) (xStar : n → ℝ) :
    P.IsGlobalMin xStar =
      (P.IsFeasible xStar ∧ ∀ x : n → ℝ, P.IsFeasible x → P.objEval xStar ≤ P.objEval x) :=
  rfl

/-- Slater strict feasibility for `P1Problem`. -/
@[expose]
def P1Problem.HasSlater (P : P1Problem n m) : Prop :=
  ∃ x₀ : n → ℝ, ∀ k : m, P.conEval k x₀ < 0

/-- Definitional unfolding of `P1Problem.HasSlater`. -/
lemma P1Problem.hasSlater_def (P : P1Problem n m) :
    P.HasSlater = ∃ x₀ : n → ℝ, ∀ k : m, P.conEval k x₀ < 0 :=
  rfl

/-- Variable shift `x̄ = x - z` reducing a problem `(P1)` with arbitrary center `z` to a
zero-center problem `P.shiftCenter` with `center = 0`, quadratic coefficients `a_k`,
shifted linear vectors `2 a_k z + b_k`, and shifted constants `f_k(z)`. -/
@[expose]
def P1Problem.shiftCenter (P : P1Problem n m) : P1Problem n m where
  center := 0
  quadCoeff := P.quadCoeff
  lin := fun k ↦ (2 * P.quadCoeff k) • P.center + P.lin k
  const := fun k ↦ P.conEval k P.center

@[simp, grind =]
lemma P1Problem.shiftCenter_center (P : P1Problem n m) : P.shiftCenter.center = 0 := rfl

@[simp, grind =]
lemma P1Problem.shiftCenter_quadCoeff (P : P1Problem n m) (k : m) :
    P.shiftCenter.quadCoeff k = P.quadCoeff k := rfl

@[simp, grind =]
lemma P1Problem.shiftCenter_lin (P : P1Problem n m) (k : m) :
    P.shiftCenter.lin k = (2 * P.quadCoeff k) • P.center + P.lin k := rfl

@[simp, grind =]
lemma P1Problem.shiftCenter_const (P : P1Problem n m) (k : m) :
    P.shiftCenter.const k = P.conEval k P.center := rfl

@[simp, grind =]
lemma P1Problem.shiftCenter_objEval (P : P1Problem n m) (x : n → ℝ) :
    P.shiftCenter.objEval (x - P.center) = P.objEval x := by
  simp [P1Problem.objEval_def]

@[simp, grind =]
lemma P1Problem.shiftCenter_conEval (P : P1Problem n m) (k : m) (x : n → ℝ) :
    P.shiftCenter.conEval k (x - P.center) = P.conEval k x := by
  have hcomm : P.center ⬝ᵥ x = x ⬝ᵥ P.center := dotProduct_comm P.center x
  have hcomm2 : P.lin k ⬝ᵥ P.center = P.center ⬝ᵥ P.lin k := dotProduct_comm _ _
  simp only [P1Problem.conEval_def, P1Problem.shiftCenter_quadCoeff, P1Problem.shiftCenter_lin,
    P1Problem.shiftCenter_const, add_dotProduct, smul_dotProduct, dotProduct_sub, sub_dotProduct,
    smul_eq_mul, hcomm, hcomm2]
  ring

lemma P1Problem.shiftCenter_isFeasible_iff (P : P1Problem n m) (x : n → ℝ) :
    P.shiftCenter.IsFeasible (x - P.center) ↔ P.IsFeasible x := by
  simp [P1Problem.isFeasible_def]

lemma P1Problem.shiftCenter_isGlobalMin_iff (P : P1Problem n m) (xStar : n → ℝ) :
    P.shiftCenter.IsGlobalMin (xStar - P.center) ↔ P.IsGlobalMin xStar := by
  simp only [P1Problem.isGlobalMin_def, P.shiftCenter_isFeasible_iff, P.shiftCenter_objEval]
  refine and_congr_right fun _ ↦ ⟨fun h x hx ↦ h (x - P.center)
    ((P.shiftCenter_isFeasible_iff x).mpr hx) |>.trans_eq (P.shiftCenter_objEval x),
    fun h y hy ↦ ?_⟩
  have hy' : P.IsFeasible (y + P.center) := by
    rw [← P.shiftCenter_isFeasible_iff, add_sub_cancel_right]
    exact hy
  have hmin := h (y + P.center) hy'
  rwa [← P.shiftCenter_objEval (y + P.center), add_sub_cancel_right] at hmin

/-- Conversion of `P1Problem` to `ScalarQCQP` preserving feasibility and objective ordering. -/
@[expose]
def P1Problem.toScalarQCQP (P : P1Problem n m) : ScalarQCQP n m where
  obj :=
    { quadCoeff := 1 / 2
      lin := (-1 / 2 : ℝ) • P.center
      const := (1 / 2 : ℝ) * (P.center ⬝ᵥ P.center) }
  con := fun k ↦
    { quadCoeff := P.quadCoeff k
      lin := (1 / 2 : ℝ) • P.lin k
      const := P.const k }

@[grind =]
lemma P1Problem.toScalarQCQP_obj (P : P1Problem n m) :
    P.toScalarQCQP.obj =
      { quadCoeff := 1 / 2
        lin := (-1 / 2 : ℝ) • P.center
        const := (1 / 2 : ℝ) * (P.center ⬝ᵥ P.center) } := rfl

@[grind =]
lemma P1Problem.toScalarQCQP_con (P : P1Problem n m) (k : m) :
    P.toScalarQCQP.con k =
      { quadCoeff := P.quadCoeff k
        lin := (1 / 2 : ℝ) • P.lin k
        const := P.const k } := rfl

@[grind =]
lemma P1Problem.toScalarQCQP_obj_eval (P : P1Problem n m) (x : n → ℝ) :
    P.toScalarQCQP.obj.eval x = P.objEval x := by
  have hcomm : P.center ⬝ᵥ x = x ⬝ᵥ P.center := dotProduct_comm P.center x
  rw [P1Problem.toScalarQCQP_obj, ScalarQuadFunc.eval_def, P1Problem.objEval_def]
  simp only [smul_dotProduct, sub_dotProduct, dotProduct_sub, smul_eq_mul, hcomm]
  ring

@[grind =]
lemma P1Problem.toScalarQCQP_con_eval (P : P1Problem n m) (k : m) (x : n → ℝ) :
    (P.toScalarQCQP.con k).eval x = P.conEval k x := by
  rw [P1Problem.toScalarQCQP_con, ScalarQuadFunc.eval_def, P1Problem.conEval_def]
  simp only [smul_dotProduct, smul_eq_mul]
  ring

@[grind =]
lemma P1Problem.toScalarQCQP_isFeasible_iff (P : P1Problem n m) (x : n → ℝ) :
    P.toScalarQCQP.IsFeasible x ↔ P.IsFeasible x := by
  rw [ScalarQCQP.isFeasible_def, P1Problem.isFeasible_def]
  simp only [P.toScalarQCQP_con_eval]

@[grind =]
lemma P1Problem.toScalarQCQP_isGlobalMin_iff (P : P1Problem n m) (xStar : n → ℝ) :
    P.toScalarQCQP.IsGlobalMin xStar ↔ P.IsGlobalMin xStar := by
  rw [ScalarQCQP.isGlobalMin_def, P1Problem.isGlobalMin_def, P.toScalarQCQP_isFeasible_iff]
  simp only [P.toScalarQCQP_isFeasible_iff, P.toScalarQCQP_obj_eval]

@[grind =]
lemma P1Problem.toScalarQCQP_hasSlater_iff (P : P1Problem n m) :
    P.toScalarQCQP.HasSlater ↔ P.HasSlater := by
  rw [ScalarQCQP.hasSlater_def, P1Problem.hasSlater_def]
  simp only [P.toScalarQCQP_con_eval]

/-- **Existence of a global minimizer for `(P1)`**: because `J(x) = (1/2) ‖x - z‖²` is coercive
with compact sublevel sets and the feasible set `{x | P.IsFeasible x}` is closed, every nonempty
feasible `(P1)` attains a global minimum. -/
theorem P1Problem.exists_globalMin_of_feasible (P : P1Problem n m)
    (hne : ∃ x₀ : n → ℝ, P.IsFeasible x₀) :
    ∃ xStar : n → ℝ, P.IsGlobalMin xStar := by
  obtain ⟨x₀, hx₀⟩ := hne
  let F : Set (n → ℝ) := {x | P.IsFeasible x}
  have hF_closed : IsClosed F := by
    have hF_eq : F = ⋂ k : m, {x : n → ℝ | P.conEval k x ≤ 0} := by
      ext x; simp [F, P1Problem.isFeasible_def]
    rw [hF_eq]
    refine isClosed_iInter fun k ↦ isClosed_le ?_ continuous_const
    have hcont : Continuous fun x : n → ℝ ↦
        P.quadCoeff k * (x ⬝ᵥ x) + P.lin k ⬝ᵥ x + P.const k := by
      dsimp [dotProduct]
      fun_prop
    have hfun : P.conEval k = fun x : n → ℝ ↦
        P.quadCoeff k * (x ⬝ᵥ x) + P.lin k ⬝ᵥ x + P.const k :=
      funext fun x ↦ P.conEval_def k x
    rwa [hfun]
  let R : ℝ := Real.sqrt (2 * P.objEval x₀)
  let K : Set (n → ℝ) := F ∩ Metric.closedBall P.center R
  have hK_compact : IsCompact K :=
    (isCompact_closedBall P.center R).inter_left hF_closed
  have hx₀_K : x₀ ∈ K := by
    refine ⟨hx₀, ?_⟩
    rw [Metric.mem_closedBall, dist_eq_norm, pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
    intro i
    have hsq_le : (x₀ i - P.center i) ^ 2 ≤ (x₀ - P.center) ⬝ᵥ (x₀ - P.center) := by
      have hterm : (x₀ i - P.center i) ^ 2 = (x₀ - P.center) i * (x₀ - P.center) i := by
        simp [sq]
      rw [hterm]
      exact Finset.single_le_sum (fun j _ ↦ mul_self_nonneg ((x₀ - P.center) j)) (Finset.mem_univ i)
    have h2 : (x₀ i - P.center i) ^ 2 ≤ 2 * P.objEval x₀ := by
      rw [P1Problem.objEval_def]; linarith
    rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt h2
  have hobj_cont : Continuous P.objEval := by
    have hsq : Continuous fun x : n → ℝ ↦ (1 / 2 : ℝ) * ((x - P.center) ⬝ᵥ (x - P.center)) := by
      dsimp [dotProduct]
      fun_prop
    have hfun : P.objEval = fun x : n → ℝ ↦ (1 / 2 : ℝ) * ((x - P.center) ⬝ᵥ (x - P.center)) :=
      funext fun x ↦ P.objEval_def x
    rwa [hfun]
  obtain ⟨xStar, hxStar_K, hxStar_min⟩ :=
    hK_compact.exists_isMinOn ⟨x₀, hx₀_K⟩ hobj_cont.continuousOn
  refine ⟨xStar, hxStar_K.1, fun x hx ↦ ?_⟩
  by_cases hx_K : x ∈ K
  · exact hxStar_min hx_K
  · have hx_ball : x ∉ Metric.closedBall P.center R := fun hb ↦ hx_K ⟨hx, hb⟩
    rw [Metric.mem_closedBall, dist_eq_norm, not_le] at hx_ball
    have hlt_coord : ∃ i : n, R < ‖(x - P.center) i‖ := by
      by_contra! hle
      have hnorm : ‖x - P.center‖ ≤ R := (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr hle
      exact (not_le_of_gt hx_ball) hnorm
    obtain ⟨i, hi⟩ := hlt_coord
    rw [Real.norm_eq_abs, Pi.sub_apply] at hi
    have hR2 : R ^ 2 < (x i - P.center i) ^ 2 := by
      have h1 : R ^ 2 < |x i - P.center i| ^ 2 := by
        nlinarith [Real.sqrt_nonneg (2 * P.objEval x₀)]
      rwa [sq_abs] at h1
    have hobj_gt : P.objEval x₀ < P.objEval x := by
      have hterm : (x i - P.center i) ^ 2 ≤ (x - P.center) ⬝ᵥ (x - P.center) := by
        have h1 : (x i - P.center i) ^ 2 = (x - P.center) i * (x - P.center) i := by simp [sq]
        rw [h1]
        exact Finset.single_le_sum (fun j _ ↦ mul_self_nonneg _) (Finset.mem_univ i)
      have hnn : 0 ≤ 2 * P.objEval x₀ := by
        rw [P1Problem.objEval_def]
        have hdot : 0 ≤ (x₀ - P.center) ⬝ᵥ (x₀ - P.center) :=
          dotProduct_self_star_nonneg (x₀ - P.center)
        linarith
      have hRsq : R ^ 2 = 2 * P.objEval x₀ := Real.sq_sqrt hnn
      have hobj0 : 2 * P.objEval x₀ < (x - P.center) ⬝ᵥ (x - P.center) := by linarith
      simp only [P1Problem.objEval_def] at hobj0 ⊢
      linarith
    exact le_trans (hxStar_min hx₀_K) (le_of_lt hobj_gt)

variable [Fintype m]

/-- KKT conditions `\eqref{kktp1}` / `\eqref{kktp2}` for `P1Problem`:
1. `0 ≤ γ k` for all `k`;
2. `(1 + 2 ∑ k, γ_k a_k) x* = z - ∑ k, γ_k b_k` (stationarity);
3. `γ_k f_k(x*) = 0` for all `k` (complementarity);
4. `0 ≤ 1 + 2 ∑ k, γ_k a_k` (dual feasibility);
5. `P.IsFeasible x*` (primal feasibility). -/
@[expose]
def P1Problem.IsKKT (P : P1Problem n m) (xStar : n → ℝ) (γ : m → ℝ) : Prop :=
  (∀ k : m, 0 ≤ γ k) ∧
    (1 + 2 * ∑ k : m, γ k * P.quadCoeff k) • xStar = P.center - ∑ k : m, γ k • P.lin k ∧
    (∀ k : m, γ k * P.conEval k xStar = 0) ∧
    0 ≤ 1 + 2 * ∑ k : m, γ k * P.quadCoeff k ∧
    P.IsFeasible xStar

/-- Definitional unfolding of `P1Problem.IsKKT`. -/
lemma P1Problem.isKKT_def (P : P1Problem n m) (xStar : n → ℝ) (γ : m → ℝ) :
    P.IsKKT xStar γ =
      ((∀ k : m, 0 ≤ γ k) ∧
        (1 + 2 * ∑ k : m, γ k * P.quadCoeff k) • xStar = P.center - ∑ k : m, γ k • P.lin k ∧
        (∀ k : m, γ k * P.conEval k xStar = 0) ∧
        0 ≤ 1 + 2 * ∑ k : m, γ k * P.quadCoeff k ∧
        P.IsFeasible xStar) :=
  rfl

/-- Characterization of `P1Problem.IsKKT`. -/
@[simp, grind =]
lemma P1Problem.isKKT_iff (P : P1Problem n m) (xStar : n → ℝ) (γ : m → ℝ) :
    P.IsKKT xStar γ ↔
      (∀ k : m, 0 ≤ γ k) ∧
        (1 + 2 * ∑ k : m, γ k * P.quadCoeff k) • xStar = P.center - ∑ k : m, γ k • P.lin k ∧
        (∀ k : m, γ k * P.conEval k xStar = 0) ∧
        0 ≤ 1 + 2 * ∑ k : m, γ k * P.quadCoeff k ∧
        P.IsFeasible xStar :=
  Iff.rfl

/-- KKT conditions `\eqref{kktp9}` for `P1Problem` when `z = 0`, using `w = 1 + 2 ∑ k, γ_k a_k`:
1. `0 ≤ γ k` for all `k`;
2. `0 ≤ w` (dual feasibility);
3. `P.IsFeasible x*` (primal feasibility);
4. `γ_k f_k(x*) = 0` (complementarity);
5. `∑ k, γ_k b_k = -(w • x*)` (stationarity). -/
@[expose]
def P1Problem.IsKKTZeroCenter (P : P1Problem n m) (xStar : n → ℝ) (γ : m → ℝ) : Prop :=
  let w : ℝ := 1 + 2 * ∑ k : m, γ k * P.quadCoeff k
  (∀ k : m, 0 ≤ γ k) ∧
    0 ≤ w ∧
    P.IsFeasible xStar ∧
    (∀ k : m, γ k * P.conEval k xStar = 0) ∧
    ∑ k : m, γ k • P.lin k = -(w • xStar)

/-- Definitional unfolding of `P1Problem.IsKKTZeroCenter`. -/
lemma P1Problem.isKKTZeroCenter_def (P : P1Problem n m) (xStar : n → ℝ) (γ : m → ℝ) :
    P.IsKKTZeroCenter xStar γ =
      ((∀ k : m, 0 ≤ γ k) ∧
        0 ≤ 1 + 2 * ∑ k : m, γ k * P.quadCoeff k ∧
        P.IsFeasible xStar ∧
        (∀ k : m, γ k * P.conEval k xStar = 0) ∧
        ∑ k : m, γ k • P.lin k = -((1 + 2 * ∑ k : m, γ k * P.quadCoeff k) • xStar)) :=
  rfl

/-- Characterization of `P1Problem.IsKKTZeroCenter`. -/
@[simp, grind =]
lemma P1Problem.isKKTZeroCenter_iff (P : P1Problem n m) (xStar : n → ℝ) (γ : m → ℝ) :
    P.IsKKTZeroCenter xStar γ ↔
      (∀ k : m, 0 ≤ γ k) ∧
        0 ≤ 1 + 2 * ∑ k : m, γ k * P.quadCoeff k ∧
        P.IsFeasible xStar ∧
        (∀ k : m, γ k * P.conEval k xStar = 0) ∧
        ∑ k : m, γ k • P.lin k = -((1 + 2 * ∑ k : m, γ k * P.quadCoeff k) • xStar) :=
  Iff.rfl

/-- If `0` is infeasible for `P`, then `x* = 0` cannot satisfy `P.IsKKTZeroCenter` for any
multiplier `γ`. -/
theorem not_exists_isKKTZeroCenter_zero_of_not_isFeasible_zero (P : P1Problem n m)
    (h0 : ¬ P.IsFeasible 0) (γ : m → ℝ) :
    ¬ P.IsKKTZeroCenter 0 γ := fun hkkt ↦
  h0 hkkt.2.2.1

/-- If `P.center` is infeasible for `P` and `(xStar, γ)` satisfies `P.IsKKT`, then `γ ≠ 0`
(so the nonzero multiplier condition `γ ∈ ℝ₊^m \ {0}` holds precisely when `P.center` is
infeasible). -/
theorem P1Problem.kkt_multiplier_ne_zero_of_not_isFeasible_center (P : P1Problem n m)
    (hc : ¬ P.IsFeasible P.center) {xStar : n → ℝ} {γ : m → ℝ}
    (hkkt : P.IsKKT xStar γ) :
    γ ≠ 0 := by
  intro hγ
  have hstat := hkkt.2.1
  have hfeas := hkkt.2.2.2.2
  simp only [hγ, Pi.zero_apply, zero_mul, Finset.sum_const_zero, mul_zero, add_zero, one_smul,
    zero_smul, sub_zero] at hstat
  exact hc (hstat ▸ hfeas)

/-- When `P.center = 0`, `P.IsKKTZeroCenter xStar γ ↔ P.IsKKT xStar γ`. -/
lemma P1Problem.isKKTZeroCenter_iff_isKKT (P : P1Problem n m) (hz : P.center = 0)
    (xStar : n → ℝ) (γ : m → ℝ) :
    P.IsKKTZeroCenter xStar γ ↔ P.IsKKT xStar γ := by
  rw [P1Problem.isKKTZeroCenter_def, P1Problem.isKKT_def, hz, zero_sub]
  refine and_congr_right fun _ ↦ ?_
  have hstat_iff :
      ∑ k : m, γ k • P.lin k = -((1 + 2 * ∑ k : m, γ k * P.quadCoeff k) • xStar) ↔
        (1 + 2 * ∑ k : m, γ k * P.quadCoeff k) • xStar = -∑ k : m, γ k • P.lin k :=
    ⟨fun h ↦ by rw [h, neg_neg], fun h ↦ by rw [h, neg_neg]⟩
  rw [hstat_iff]
  tauto

/-- Equivalence of KKT conditions under center shift `x̄ = x - z`. -/
lemma P1Problem.shiftCenter_isKKTZeroCenter_iff (P : P1Problem n m) (xStar : n → ℝ) (γ : m → ℝ) :
    P.shiftCenter.IsKKTZeroCenter (xStar - P.center) γ ↔ P.IsKKT xStar γ := by
  rw [P1Problem.isKKTZeroCenter_def, P1Problem.isKKT_def]
  simp only [P1Problem.shiftCenter_quadCoeff, P1Problem.shiftCenter_lin,
    P1Problem.shiftCenter_isFeasible_iff, P1Problem.shiftCenter_conEval]
  refine and_congr_right fun _ ↦ ?_
  have hlin_sum (i : n) :
      ∑ k : m, γ k * (2 * P.quadCoeff k * P.center i + P.lin k i) =
        (2 * ∑ k : m, γ k * P.quadCoeff k) * P.center i + ∑ k : m, γ k * P.lin k i := by
    calc ∑ k : m, γ k * (2 * P.quadCoeff k * P.center i + P.lin k i)
        = ∑ k : m, ((2 * (γ k * P.quadCoeff k)) * P.center i + γ k * P.lin k i) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_; ring
      _ = (∑ k : m, 2 * (γ k * P.quadCoeff k)) * P.center i + ∑ k : m, γ k * P.lin k i := by
          rw [Finset.sum_add_distrib, Finset.sum_mul]
      _ = (2 * ∑ k : m, γ k * P.quadCoeff k) * P.center i + ∑ k : m, γ k * P.lin k i := by
          rw [Finset.mul_sum]
  have hstat_iff :
      ∑ k : m, γ k • ((2 * P.quadCoeff k) • P.center + P.lin k) =
        -((1 + 2 * ∑ k : m, γ k * P.quadCoeff k) • (xStar - P.center)) ↔
      (1 + 2 * ∑ k : m, γ k * P.quadCoeff k) • xStar = P.center - ∑ k : m, γ k • P.lin k := by
    constructor <;> intro h <;> ext i <;> have hi := congr_fun h i <;>
      simp only [Finset.sum_apply, Pi.smul_apply, Pi.add_apply, Pi.neg_apply, Pi.sub_apply,
        smul_eq_mul] at hi ⊢
    · rw [hlin_sum i] at hi; linarith
    · rw [hlin_sum i]; linarith
  rw [hstat_iff]
  tauto

/-- Exact equivalence between `P.IsKKT xStar γ` and `P.toScalarQCQP.IsScalarKKT xStar γ`
whenever `P.IsFeasible xStar`. -/
lemma P1Problem.isKKT_iff_isScalarKKT (P : P1Problem n m) {xStar : n → ℝ}
    (hfeas : P.IsFeasible xStar) (γ : m → ℝ) :
    P.IsKKT xStar γ ↔ P.toScalarQCQP.IsScalarKKT xStar γ := by
  rw [P1Problem.isKKT_def, ScalarQCQP.isScalarKKT_def]
  simp only [P.toScalarQCQP_obj, P.toScalarQCQP_con]
  have h2sum (i : n) :
      (2 : ℝ) * ∑ k : m, γ k * ((1 / 2 : ℝ) * P.lin k i) = ∑ k : m, γ k * P.lin k i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  have hstat_iff :
      (1 + 2 * ∑ k : m, γ k * P.quadCoeff k) • xStar = P.center - ∑ k : m, γ k • P.lin k ↔
      2 • ((-1 / 2 : ℝ) • P.center) + 2 • ∑ k : m, γ k • ((1 / 2 : ℝ) • P.lin k) +
        (2 * ((1 / 2 : ℝ) + ∑ k : m, γ k * P.quadCoeff k)) • xStar = 0 := by
    constructor <;> intro h <;> ext i <;> have hi := congr_fun h i <;>
      simp only [two_smul, Pi.smul_apply, Pi.sub_apply, Pi.add_apply, Finset.sum_apply,
        smul_eq_mul, Pi.zero_apply] at hi ⊢
    · have h2sum' : 2 * ∑ k : m, γ k * (1 / 2 * P.lin k i) = ∑ k : m, γ k * P.lin k i := by
        simpa only [one_div] using h2sum i
      linarith
    · have h2sum' : 2 * ∑ k : m, γ k * (1 / 2 * P.lin k i) = ∑ k : m, γ k * P.lin k i := by
        simpa only [one_div] using h2sum i
      linarith
  have hdual_iff : 0 ≤ 1 + 2 * ∑ k : m, γ k * P.quadCoeff k ↔
      0 ≤ (1 / 2 : ℝ) + ∑ k : m, γ k * P.quadCoeff k := by
    constructor <;> intro h <;> linarith
  have hcomp_eval : ∀ k : m,
      ({ quadCoeff := P.quadCoeff k, lin := (1 / 2 : ℝ) • P.lin k, const := P.const k } :
          ScalarQuadFunc n).eval xStar = P.conEval k xStar := fun k ↦ by
    rw [ScalarQuadFunc.eval_def, P1Problem.conEval_def]
    dsimp
    rw [smul_dotProduct, smul_eq_mul]
    ring
  simp_rw [hcomp_eval]
  rw [hstat_iff, hdual_iff]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · rintro ⟨h1, h2, h3, _⟩
    exact ⟨h3, h1, h2⟩
  · rintro ⟨h3, h1, h2⟩
    exact ⟨h1, h2, h3, hfeas⟩

/-- **Necessary and sufficient KKT conditions for `(P1)`** when `m + 1 < n` and Slater holds. -/
theorem P1Problem.isGlobalMin_iff_exists_isKKT (P : P1Problem n m)
    (hdim : Fintype.card m + 1 < Fintype.card n) (hSlater : P.HasSlater)
    {xStar : n → ℝ} (hfeas : P.IsFeasible xStar) :
    P.IsGlobalMin xStar ↔ ∃ γ : m → ℝ, P.IsKKT xStar γ := by
  rw [← P.toScalarQCQP_isGlobalMin_iff,
    P.toScalarQCQP.isGlobalMin_iff_exists_isScalarKKT hdim
      (P.toScalarQCQP_hasSlater_iff.mpr hSlater)
      ((P.toScalarQCQP_isFeasible_iff xStar).mpr hfeas)]
  exact exists_congr fun γ ↦ (P.isKKT_iff_isScalarKKT hfeas γ).symm

/-- Sufficiency of `P.IsKKT xStar γ` without needing Slater or dimension assumptions. -/
theorem P1Problem.isGlobalMin_of_isKKT (P : P1Problem n m) {xStar : n → ℝ} {γ : m → ℝ}
    (hkkt : P.IsKKT xStar γ) :
    P.IsGlobalMin xStar := by
  have hfeas : P.IsFeasible xStar := hkkt.2.2.2.2
  rw [← P.toScalarQCQP_isGlobalMin_iff]
  exact P.toScalarQCQP.isGlobalMin_of_isScalarKKT
    ((P.toScalarQCQP_isFeasible_iff xStar).mpr hfeas)
    ((P.isKKT_iff_isScalarKKT hfeas γ).mp hkkt)

/-- **Unconditional non-degenerate witness for `(P1)`**: on `Fin 3` with `m = 1` (`m + 1 = 2 < 3`),
taking target `z = (1/2, 0, 0) ≠ 0` and nonconvex constraint `f₁(x) = -‖x‖² + 1 ≤ 0`, `z` is
infeasible (`f₁(z) = 3/4 > 0`), Slater's condition holds at `(2, 0, 0)`, `x* = (1, 0, 0) ≠ 0` is a
global minimizer, and `γ = 1/4 ≠ 0` satisfies `P.IsKKT x* γ` with `w = 1 + 2 γ a₁ = 1/2 ≥ 0`. -/
theorem exists_p1_kkt_witness :
    ∃ (P : P1Problem (Fin 3) (Fin 1)) (xStar : Fin 3 → ℝ) (γ : Fin 1 → ℝ),
      P.center ≠ 0 ∧
      xStar ≠ 0 ∧
      γ ≠ 0 ∧
      ¬ P.IsFeasible P.center ∧
      P.HasSlater ∧
      P.IsGlobalMin xStar ∧
      P.IsKKT xStar γ := by
  let P : P1Problem (Fin 3) (Fin 1) :=
    { center := ![1 / 2, 0, 0]
      quadCoeff := fun _ ↦ -1
      lin := fun _ ↦ 0
      const := fun _ ↦ 1 }
  let xStar : Fin 3 → ℝ := ![1, 0, 0]
  let γ : Fin 1 → ℝ := fun _ ↦ 1 / 4
  have hc_ne : P.center ≠ 0 := by
    intro h
    have h0 := congrFun h 0
    simp [P] at h0
  have hx_ne : xStar ≠ 0 := by
    intro h
    have h0 := congrFun h 0
    simp [xStar] at h0
  have hγ_ne : γ ≠ 0 := by
    intro h
    have h0 := congrFun h 0
    norm_num [γ] at h0
  have hc_infeas : ¬ P.IsFeasible P.center := by
    intro h
    have h0 := h 0
    simp only [P, P1Problem.conEval_def, dotProduct, Fin.sum_univ_three,
      Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply] at h0
    norm_num at h0
  have hSlater : P.HasSlater := by
    refine ⟨![2, 0, 0], fun _ ↦ ?_⟩
    simp only [P, P1Problem.conEval_def, dotProduct, Fin.sum_univ_three,
      Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply]
    norm_num
  have hkkt : P.IsKKT xStar γ := by
    rw [P1Problem.isKKT_def]
    refine ⟨fun _ ↦ by norm_num [γ], ?_, fun _ ↦ ?_, ?_, fun _ ↦ ?_⟩
    · ext i
      fin_cases i
      · simp [P, xStar, γ]; norm_num
      · simp [P, xStar, γ]
      · simp [P, xStar, γ]
    · simp only [P, xStar, γ, P1Problem.conEval_def, dotProduct, Fin.sum_univ_three,
        Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply]
      norm_num
    · simp [P, γ]; norm_num
    · simp only [P, xStar, P1Problem.conEval_def, dotProduct, Fin.sum_univ_three,
        Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply]
      norm_num
  exact ⟨P, xStar, γ, hc_ne, hx_ne, hγ_ne, hc_infeas, hSlater, P.isGlobalMin_of_isKKT hkkt, hkkt⟩

end P1

/-! ### Comparison Results (`m = 2`) and Locatelli's Counterexample -/

section Comparison

/-- **Definite pencil condition for scalar quadratic functionals**:
for scalar matrices `H_k = [[a_k I, b_k], [b_kᵀ, c_k]]`, the linear combination
`γ₁ H₁ + γ₂ H₂` is positive definite if and only if
`γ₁ a₁ + γ₂ a₂ > 0` and `(γ₁ c₁ + γ₂ c₂)(γ₁ a₁ + γ₂ a₂) - ‖γ₁ b₁ + γ₂ b₂‖² > 0`
(when `n` is nonempty). -/
theorem posDef_homogMatrix_scalar_iff {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    (f₁ f₂ : ScalarQuadFunc n) (γ₁ γ₂ : ℝ) :
    (γ₁ • f₁.toQuadFunc.homogMatrix + γ₂ • f₂.toQuadFunc.homogMatrix).PosDef ↔
      0 < γ₁ * f₁.quadCoeff + γ₂ * f₂.quadCoeff ∧
        0 < (γ₁ * f₁.const + γ₂ * f₂.const) * (γ₁ * f₁.quadCoeff + γ₂ * f₂.quadCoeff) -
          (γ₁ • f₁.lin + γ₂ • f₂.lin) ⬝ᵥ (γ₁ • f₁.lin + γ₂ • f₂.lin) := by
  let a : ℝ := γ₁ * f₁.quadCoeff + γ₂ * f₂.quadCoeff
  let b : n → ℝ := γ₁ • f₁.lin + γ₂ • f₂.lin
  let c : ℝ := γ₁ * f₁.const + γ₂ * f₂.const
  have hmat : γ₁ • f₁.toQuadFunc.homogMatrix + γ₂ • f₂.toQuadFunc.homogMatrix =
      Matrix.homogQuadMatrix (a • (1 : Matrix n n ℝ)) b c := by
    rw [QuadFunc.homogMatrix_def, QuadFunc.homogMatrix_def, ScalarQuadFunc.toQuadFunc_quad,
      ScalarQuadFunc.toQuadFunc_lin, ScalarQuadFunc.toQuadFunc_const,
      ScalarQuadFunc.toQuadFunc_quad, ScalarQuadFunc.toQuadFunc_lin,
      ScalarQuadFunc.toQuadFunc_const]
    ext (i | u) (j | v) <;> simp [Matrix.smul_apply, a, b, c]; ring
  rw [hmat, Matrix.posDef_iff_dotProduct_mulVec]
  have hsymm : (Matrix.homogQuadMatrix (a • (1 : Matrix n n ℝ)) b c).IsSymm :=
    (Matrix.isSymm_one.smul a).homogQuadMatrix b c
  constructor
  · rintro ⟨_, hpos⟩
    obtain ⟨i₀⟩ := ‹Nonempty n›
    have ha_pos : 0 < a := by
      let z₀ : n ⊕ Unit → ℝ := Pi.single i₀ (1 : ℝ) ⊕ᵥ (fun _ : Unit ↦ (0 : ℝ))
      have hne : z₀ ≠ 0 := fun hzero ↦ by
        have := congr_fun hzero (Sum.inl i₀)
        simp [z₀] at this
      have h1 := hpos hne
      simp only [z₀, star_trivial, Matrix.sumElim_dotProduct_homogQuadMatrix_mulVec] at h1
      have hidot : Pi.single i₀ (1 : ℝ) ⬝ᵥ (a • (1 : Matrix n n ℝ)) *ᵥ Pi.single i₀ 1 = a := by
        simp only [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct]
        rw [Finset.sum_eq_single i₀]
        · simp
        · intro j _ hj; simp [hj]
        · intro hi; exact absurd (Finset.mem_univ i₀) hi
      rw [hidot] at h1
      simpa using h1
    refine ⟨ha_pos, ?_⟩
    let v : n → ℝ := (-1 / a) • b
    let z₁ : n ⊕ Unit → ℝ := v ⊕ᵥ (fun _ : Unit ↦ (1 : ℝ))
    have hne2 : z₁ ≠ 0 := fun hzero ↦ by
      have := congr_fun hzero (Sum.inr ())
      simp [z₁] at this
    have h2 := hpos hne2
    simp only [z₁, star_trivial, Matrix.sumElim_dotProduct_homogQuadMatrix_mulVec] at h2
    have hquad : v ⬝ᵥ (a • (1 : Matrix n n ℝ)) *ᵥ v = (b ⬝ᵥ b) / a := by
      simp only [v, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_dotProduct,
        smul_eq_mul]
      have ha_ne : a ≠ 0 := ne_of_gt ha_pos
      field_simp [ha_ne]
    have hlin : 2 * (1 : ℝ) * (b ⬝ᵥ v) = -2 * (b ⬝ᵥ b) / a := by
      simp only [v, dotProduct_smul, smul_eq_mul]
      ring
    rw [hquad, hlin, one_pow, mul_one] at h2
    have hmul : 0 < a * (b ⬝ᵥ b / a + -2 * (b ⬝ᵥ b) / a + c) := mul_pos ha_pos h2
    have hident : a * (b ⬝ᵥ b / a + -2 * (b ⬝ᵥ b) / a + c) = c * a - b ⬝ᵥ b := by
      have ha_ne : a ≠ 0 := ne_of_gt ha_pos
      field_simp [ha_ne]
      ring
    linarith
  · rintro ⟨ha_pos, hdet_pos⟩
    refine ⟨Matrix.isHermitian_iff_isSymm.mpr hsymm, fun z hz ↦ ?_⟩
    let x := z ∘ Sum.inl
    let t := z (Sum.inr ())
    have hz_eq : z = x ⊕ᵥ fun _ : Unit ↦ t := by
      ext (i | ⟨⟩) <;> rfl
    rw [hz_eq, star_trivial, Matrix.sumElim_dotProduct_homogQuadMatrix_mulVec]
    have hx_eq : x ⬝ᵥ (a • (1 : Matrix n n ℝ)) *ᵥ x = a * (x ⬝ᵥ x) := by
      simp [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    rw [hx_eq]
    by_cases ht0 : t = 0
    · rw [ht0]
      have hx_ne : x ≠ 0 := fun h0 ↦ hz (funext fun
        | Sum.inl i => congr_fun h0 i
        | Sum.inr () => ht0)
      have hxx : 0 < x ⬝ᵥ x := by
        by_contra! hle
        exact hx_ne (dotProduct_self_eq_zero.mp (le_antisymm hle (dotProduct_self_star_nonneg x)))
      have hmul := mul_pos ha_pos hxx
      linarith
    · have hident :
          a * (x ⬝ᵥ x) + 2 * t * (b ⬝ᵥ x) + c * t ^ 2 =
            a * ((x + (t / a) • b) ⬝ᵥ (x + (t / a) • b)) +
              (c * a - b ⬝ᵥ b) * t ^ 2 / a := by
        have hcomm : b ⬝ᵥ x = x ⬝ᵥ b := dotProduct_comm b x
        have ha_ne : a ≠ 0 := ne_of_gt ha_pos
        simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
          hcomm]
        field_simp [ha_ne]
        ring
      have h1 : 0 ≤ a * ((x + (t / a) • b) ⬝ᵥ (x + (t / a) • b)) :=
        mul_nonneg (le_of_lt ha_pos) (dotProduct_self_star_nonneg _)
      have h2 : 0 < (c * a - b ⬝ᵥ b) * t ^ 2 / a := by
        have ht2 : 0 < t ^ 2 := sq_pos_of_ne_zero ht0
        exact div_pos (mul_pos hdet_pos ht2) ha_pos
      linarith

/-- **Scalar specialization of two-constraint Fritz-John necessity** (Remark 6 / `\label{jeyam2}`
without Slater): for `P : ScalarQCQP n (Fin 2)` with `2 ≤ Fintype.card n`, if there exist
`γ₁, γ₂ ∈ ℝ` satisfying `(γ₁ a₁ + γ₂ a₂) > 0` and
`(γ₁ c₁ + γ₂ c₂)(γ₁ a₁ + γ₂ a₂) - ‖γ₁ b₁ + γ₂ b₂‖² > 0`, and `xStar` is a global minimizer of
`P`, then Fritz-John conditions hold at `xStar`. -/
theorem ScalarQCQP.exists_isFritzJohn_of_posDef_homogPencil {n : Type*} [Fintype n] [DecidableEq n]
    (P : ScalarQCQP n (Fin 2)) (hdim : 2 ≤ Fintype.card n) {xStar : n → ℝ}
    (hmin : P.IsGlobalMin xStar) {γ₁ γ₂ : ℝ}
    (ha_pos : 0 < γ₁ * (P.con 0).quadCoeff + γ₂ * (P.con 1).quadCoeff)
    (hschur : 0 <
      (γ₁ * (P.con 0).const + γ₂ * (P.con 1).const) *
        (γ₁ * (P.con 0).quadCoeff + γ₂ * (P.con 1).quadCoeff) -
        (γ₁ • (P.con 0).lin + γ₂ • (P.con 1).lin) ⬝ᵥ
          (γ₁ • (P.con 0).lin + γ₂ • (P.con 1).lin)) :
    ∃ (γ₀ : ℝ) (γ : Fin 2 → ℝ), P.toQCQP.IsFritzJohn xStar γ₀ γ := by
  have : Nonempty n := Fintype.card_pos_iff.mp (by omega)
  have hpd :
      (γ₁ • (P.toQCQP.con 0).homogMatrix + γ₂ • (P.toQCQP.con 1).homogMatrix).PosDef := by
    rw [P.toQCQP_con, P.toQCQP_con, posDef_homogMatrix_scalar_iff]
    exact ⟨ha_pos, hschur⟩
  exact P.toQCQP.exists_isFritzJohn_of_posDef_homogPencil hdim
    ((P.toQCQP_isGlobalMin_iff xStar).mpr hmin) hpd

/-- **Scalar specialization of the two-constraint definite-pencil KKT characterization**:
for `P : ScalarQCQP n (Fin 2)` with `2 ≤ Fintype.card n` and Slater's condition, if there exist
`γ₁, γ₂ ∈ ℝ` satisfying `(γ₁ a₁ + γ₂ a₂) > 0` and
`(γ₁ c₁ + γ₂ c₂)(γ₁ a₁ + γ₂ a₂) - ‖γ₁ b₁ + γ₂ b₂‖² > 0`, then a feasible `xStar` is a global
minimizer of `P` if and only if `P.IsScalarKKT xStar` holds. -/
theorem ScalarQCQP.isGlobalMin_iff_exists_isKKT_of_posDef_homogPencil {n : Type*} [Fintype n]
    (P : ScalarQCQP n (Fin 2)) (hdim : 2 ≤ Fintype.card n) (hSlater : P.HasSlater)
    {xStar : n → ℝ} (hfeas : P.IsFeasible xStar) {γ₁ γ₂ : ℝ}
    (ha_pos : 0 < γ₁ * (P.con 0).quadCoeff + γ₂ * (P.con 1).quadCoeff)
    (hschur : 0 <
      (γ₁ * (P.con 0).const + γ₂ * (P.con 1).const) *
        (γ₁ * (P.con 0).quadCoeff + γ₂ * (P.con 1).quadCoeff) -
        (γ₁ • (P.con 0).lin + γ₂ • (P.con 1).lin) ⬝ᵥ
          (γ₁ • (P.con 0).lin + γ₂ • (P.con 1).lin)) :
    P.IsGlobalMin xStar ↔ ∃ γ : Fin 2 → ℝ, P.IsScalarKKT xStar γ := by
  classical
  have : Nonempty n := Fintype.card_pos_iff.mp (by omega)
  have hpd :
      (γ₁ • (P.toQCQP.con 0).homogMatrix + γ₂ • (P.toQCQP.con 1).homogMatrix).PosDef := by
    rw [P.toQCQP_con, P.toQCQP_con, posDef_homogMatrix_scalar_iff]
    exact ⟨ha_pos, hschur⟩
  rw [← P.toQCQP_isGlobalMin_iff,
    P.toQCQP.isGlobalMin_iff_exists_isKKT_of_posDef_homogPencil hdim
      (P.toQCQP_hasSlater_iff.mpr hSlater) ((P.toQCQP_isFeasible_iff xStar).mpr hfeas) hpd]
  exact exists_congr fun γ ↦ (P.isScalarKKT_iff_isKKT xStar γ).symm

/-- **Locatelli's 1D non-exactness counterexample**: for the 1-dimensional S-QCQP minimizing
`-x² + x` subject to `x² - 1 ≤ 0` and `-x ≤ 0`, Slater's condition holds (at `x₀ = 1/2`), `x* = 0`
achieves the primal optimal value `0`, whereas `(x = 0, y = 1)` is a global minimizer of `(SDP2)`
with strictly smaller relaxation value `-1 < 0` (so `(SDP2)` is not exact when `n = 1 ≤ m + 1 = 3`).
-/
theorem locatelli_example_sdp2_not_exact :
    ∃ P : ScalarQCQP (Fin 1) (Fin 2),
      P.HasSlater ∧
      P.IsGlobalMin 0 ∧
      P.obj.eval 0 = 0 ∧
      P.toDiagQCQP.IsBenSDPGlobalMin 0 (fun _ ↦ 1) ∧
      P.toDiagQCQP.benSDPObj 0 (fun _ ↦ 1) = -1 := by
  let P : ScalarQCQP (Fin 1) (Fin 2) :=
    { obj := { quadCoeff := -1, lin := fun _ ↦ 1 / 2, const := 0 }
      con := ![
        { quadCoeff := 1, lin := 0, const := -1 },
        { quadCoeff := 0, lin := fun _ ↦ -1 / 2, const := 0 }
      ] }
  refine ⟨P, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun _ ↦ 1 / 2, fun k ↦ ?_⟩
    fin_cases k
    · simp only [P, ScalarQuadFunc.eval_apply, dotProduct, Fin.sum_univ_one]
      norm_num
    · simp only [P, ScalarQuadFunc.eval_apply, dotProduct, Fin.sum_univ_one]
      norm_num
  · rw [ScalarQCQP.isGlobalMin_def, ScalarQCQP.isFeasible_def]
    refine ⟨fun k ↦ ?_, fun x hx ↦ ?_⟩
    · fin_cases k <;> simp [P]
    · have h1 : (P.con 0).eval x ≤ 0 := hx 0
      have h2 : (P.con 1).eval x ≤ 0 := hx 1
      rw [ScalarQuadFunc.eval_def] at h1 h2 ⊢
      simp only [P, Matrix.cons_val_zero, Matrix.cons_val_one, dotProduct, Finset.univ_unique,
        Fin.default_eq_zero, Finset.sum_singleton, Pi.zero_apply, mul_zero, add_zero, zero_mul,
        zero_add] at h1 h2 ⊢
      nlinarith
  · simp [P]
  · rw [DiagQCQP.isBenSDPGlobalMin_iff, DiagQCQP.isBenSDPFeasible_iff]
    refine ⟨⟨fun k ↦ ?_, fun _ ↦ by simp⟩, fun x y ⟨hcon, _⟩ ↦ ?_⟩
    · fin_cases k <;>
        simp [P, ScalarQCQP.toDiagQCQP_con, ScalarQuadFunc.toDiagQuadFunc_diagCoeff,
          ScalarQuadFunc.toDiagQuadFunc_lin, ScalarQuadFunc.toDiagQuadFunc_const, dotProduct]
    · have hcon0 := hcon 0
      have hcon1 := hcon 1
      simp only [P, ScalarQCQP.toDiagQCQP_con, ScalarQuadFunc.toDiagQuadFunc_diagCoeff,
        ScalarQuadFunc.toDiagQuadFunc_lin, ScalarQuadFunc.toDiagQuadFunc_const,
        Matrix.cons_val_zero, Matrix.cons_val_one, dotProduct, Finset.univ_unique,
        Fin.default_eq_zero, Finset.sum_singleton, Pi.zero_apply, mul_zero, add_zero, zero_mul,
        zero_add] at hcon0 hcon1
      rw [ScalarQCQP.benSDPObj_apply, ScalarQCQP.benSDPObj_apply]
      simp only [P, dotProduct, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
        Pi.zero_apply]
      linarith
  · rw [ScalarQCQP.benSDPObj_apply]
    simp [P]

end Comparison

end Papers.arxiv_2206_00618
