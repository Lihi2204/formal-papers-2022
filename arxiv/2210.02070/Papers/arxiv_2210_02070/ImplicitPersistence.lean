module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastian Bock, Martin Georg Weiß,
   "Non-Convergence and Limit Cycles in the Adam optimizer", arXiv:2210.02070 (v1),
   https://arxiv.org/abs/2210.02070v1, DOI: https://doi.org/10.1007/978-3-030-30484-3_20. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_02070.Defs
public import Mathlib.Analysis.Calculus.ImplicitFunction.ProdDomain
public import Mathlib.Analysis.SpecialFunctions.Sqrt

import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# Implicit Function Persistence and Local Attractivity for `ε > 0`

Formalization of Step 3 (`ICANN_2019.tex`, lines 411–452) of Bock and Weiß (`arXiv:2210.02070v1`):
1. Exact factorization `det(D(T̄²)(x̃₁) - I) = 8 (β₁ + 1) (β₁ + β₂) (β₂ - 1)`, proving invertibility
   of the Implicit Function Theorem Jacobian for all `α > 0`, `c > 0`, and `β₁, β₂ ∈ (0, 1)`
   (removing the spurious exceptional curvature `ĉ` of `\label{eq:cException}`), together with a
   concrete rational counterexample to the misstated determinant expression on line 434.
2. Joint `C^∞` smoothness of the parameterized scalar quadratic Adam map
   `((m, v, w), ε) ↦ T̄(m, v, w; α, β₁, β₂, ε)` on the positive-radicand domain, and persistence of
   the autonomous 2-limit-cycle `x⋆(ε)` for small `|ε| < ε₀` via
   `HasStrictFDerivAt.implicitFunctionOfProdDomain`.
3. Persistence of local attractivity: when `IsLocallyAttractiveCycle β₁ β₂` holds, there exist
   `ε₁ > 0`, an invertible conjugating matrix `P`, `δ > 0`, `L₀ ∈ [0, 1)`, and `η > 0` such that
   for every `|ε| < ε₁`, `Tbar_ε²` maps the adapted closed ball `{x | ‖P⁻¹ (x - x⋆(ε))‖ ≤ δ}`
   into itself as an `L₀`-contraction while keeping both square-root radicands bounded below by `η`.

## Main declarations

- `det_cycleJacobian_sub_one`, `det_cycleJacobian_sub_one_ne_zero`,
  `counterexample_paper_det_formula`.
- `contDiffAt_quadAutonomousMap_prod`, `exists_autonomous_twoCycle_curve`.
- `exists_autonomous_contractive_ball`.

## Source correspondence

Anchored to `ICANN_2019.tex` (`arXiv:2210.02070v1`), Section 3,
Step 3 (lines 411–452):
- Determinant calculation (lines 431–448): `det_cycleJacobian_sub_one`,
  `det_cycleJacobian_sub_one_ne_zero`, `counterexample_paper_det_formula`.
- Implicit Function Theorem persistence (lines 412–430, 449–450):
  `contDiffAt_quadAutonomousMap_prod`, `exists_autonomous_twoCycle_curve`.
- Continuous eigenvalue / contraction persistence (lines 450–451):
  `exists_autonomous_contractive_ball`.

## Formalization Notes

See `README.md#formalization-notes` (`counterexample_paper_det_formula`).
-/

public section

namespace Papers.arxiv_2210_02070

open Optimization Matrix Filter
open scoped Topology

/-! ### Determinant of `D(T̄²)(x̃₁) - I` and counterexample to line 434 -/

/-- Exact determinant identity `det(D(T̄²)(x̃₁) - I) = 8 (β₁ + 1) (β₁ + β₂) (β₂ - 1)` for
`α ≠ 0`, `c ≠ 0`, and `β₁ ≠ ±1` (correcting the Maple expression in `ICANN_2019.tex:434`). -/
theorem det_cycleJacobian_sub_one {α β₁ β₂ c : ℝ}
    (hα : α ≠ 0) (hc : c ≠ 0) (hb1 : β₁ ≠ 1) (hb1' : β₁ ≠ -1) :
    (cycleJacobian α β₁ β₂ c - 1).det = 8 * (β₁ + 1) * (β₁ + β₂) * (β₂ - 1) := by
  have hb1_sub : β₁ - 1 ≠ 0 := sub_ne_zero.mpr hb1
  have hb1_add : β₁ + 1 ≠ 0 := by
    intro h
    apply hb1'
    linarith
  rw [Matrix.det_fin_three]
  simp only [Matrix.sub_apply, Matrix.one_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte, sub_zero]
  change (-(β₁ + 2) * β₁ - 1) * (3 * β₂ ^ 2 - 2 * β₂ - 1) *
      (2 * β₁ ^ 2 + (8 * β₂ - 6) * β₁ + 6 * β₂ ^ 2 - 6 * β₂ + 1 - 1) -
    (-(β₁ + 2) * β₁ - 1) *
      (2 * c ^ 2 * (β₁ - 1) * (β₁ + (3 / 2 : ℝ) * β₂ - (1 / 2 : ℝ)) * (β₂ - 1) * α / (β₁ + 1)) *
      (2 * (2 * β₁ + 3 * β₂ - 1) * (β₁ + 1) * β₂ / (c ^ 2 * α * (β₁ - 1))) -
    (2 * (β₁ + 1) * β₂ / (α * c)) * (-2 * (β₂ - 1) * α * β₁ * c) *
      (2 * β₁ ^ 2 + (8 * β₂ - 6) * β₁ + 6 * β₂ ^ 2 - 6 * β₂ + 1 - 1) +
    (2 * (β₁ + 1) * β₂ / (α * c)) *
      (2 * c ^ 2 * (β₁ - 1) * (β₁ + (3 / 2 : ℝ) * β₂ - (1 / 2 : ℝ)) * (β₂ - 1) * α / (β₁ + 1)) *
      (2 * β₁ * (β₁ + 1) * (1 - β₁ - 2 * β₂) / (c * (β₁ - 1))) +
    (c * (β₁ - 1) * (β₁ + 2 * β₂ - 1)) * (-2 * (β₂ - 1) * α * β₁ * c) *
      (2 * (2 * β₁ + 3 * β₂ - 1) * (β₁ + 1) * β₂ / (c ^ 2 * α * (β₁ - 1))) -
    (c * (β₁ - 1) * (β₁ + 2 * β₂ - 1)) * (3 * β₂ ^ 2 - 2 * β₂ - 1) *
      (2 * β₁ * (β₁ + 1) * (1 - β₁ - 2 * β₂) / (c * (β₁ - 1))) =
    8 * (β₁ + 1) * (β₁ + β₂) * (β₂ - 1)
  field_simp
  ring

/-- Non-vanishing of `det(D(T̄²)(x̃₁) - I)` for all `α > 0`, `c > 0`, and `β₁, β₂ ∈ (0, 1)`,
showing that `∂F/∂x(x̃₁, 0)` is invertible unconditionally without excluding
`exceptionalCurvature`. -/
theorem det_cycleJacobian_sub_one_ne_zero {α β₁ β₂ c : ℝ}
    (hα : 0 < α) (hc : 0 < c) (hb1 : 0 < β₁) (hb1' : β₁ < 1)
    (hb2 : 0 < β₂) (hb2' : β₂ < 1) :
    (cycleJacobian α β₁ β₂ c - 1).det ≠ 0 := by
  rw [det_cycleJacobian_sub_one hα.ne' hc.ne' hb1'.ne (by linarith)]
  have h1 : 0 < β₁ + 1 := by linarith
  have h2 : 0 < β₁ + β₂ := by linarith
  have h3 : β₂ - 1 < 0 := by linarith
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) h1.ne') h2.ne') h3.ne

/-- Concrete counterexample at `(α, β₁, β₂, c) = (1, 1 / 2, 1 / 2, 1)` showing that
`det(D(T̄²)(x̃₁) - I) = -6` whereas the polynomial formula printed in `ICANN_2019.tex:434`
evaluates to `-21 / 4`. -/
theorem counterexample_paper_det_formula :
    let α : ℝ := 1
    let β₁ : ℝ := 1 / 2
    let β₂ : ℝ := 1 / 2
    let c : ℝ := 1
    (cycleJacobian α β₁ β₂ c - 1).det = -6 ∧
      4 * (β₁ + β₂) * (β₂ - 1) * (β₁ + 1) *
        (2 + β₁ ^ 3 * α * c + (3 * β₂ * c * α - 2 * α * c - 2 * β₂) * β₁ ^ 2 +
          3 * (β₂ - 1) * (α * c - 2 * β₂) * β₁) = -21 / 4 ∧
      (cycleJacobian α β₁ β₂ c - 1).det ≠
        4 * (β₁ + β₂) * (β₂ - 1) * (β₁ + 1) *
          (2 + β₁ ^ 3 * α * c + (3 * β₂ * c * α - 2 * α * c - 2 * β₂) * β₁ ^ 2 +
            3 * (β₂ - 1) * (α * c - 2 * β₂) * β₁) := by
  dsimp only
  have hdet : (cycleJacobian 1 (1 / 2) (1 / 2) 1 - 1).det = -6 := by
    rw [det_cycleJacobian_sub_one (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  have hform :
      4 * ((1 / 2 : ℝ) + 1 / 2) * ((1 / 2 : ℝ) - 1) * ((1 / 2 : ℝ) + 1) *
        (2 + (1 / 2 : ℝ) ^ 3 * 1 * 1 +
          (3 * (1 / 2 : ℝ) * 1 * 1 - 2 * 1 * 1 - 2 * (1 / 2 : ℝ)) * (1 / 2 : ℝ) ^ 2 +
          3 * ((1 / 2 : ℝ) - 1) * (1 * 1 - 2 * (1 / 2 : ℝ)) * (1 / 2 : ℝ)) = -21 / 4 := by
    norm_num
  refine ⟨hdet, hform, ?_⟩
  rw [hdet, hform]
  norm_num

/-! ### Smoothness and Implicit Function Theorem persistence for `ε > 0` -/

private noncomputable def quadParamMap (cfg : AdamParams) (c : ℝ) (p : ℝ × (Fin 3 → ℝ)) :
    Fin 3 → ℝ :=
  quadAutonomousMap { cfg with eps := p.1 } c p.2

private lemma quadParamMap_apply (cfg : AdamParams) (c : ℝ) (ε : ℝ) (x : Fin 3 → ℝ) :
    quadParamMap cfg c (ε, x) = quadAutonomousMap { cfg with eps := ε } c x :=
  rfl

private noncomputable def quadTwoStepParamMap (cfg : AdamParams) (c : ℝ) (p : ℝ × (Fin 3 → ℝ)) :
    Fin 3 → ℝ :=
  quadParamMap cfg c (p.1, quadParamMap cfg c p)

/-- Joint `C^n` smoothness (`n : WithTop ℕ∞`, including `C^∞`) of the parameterized autonomous
quadratic Adam map `((m, v, w), ε) ↦ T̄(m, v, w; α, β₁, β₂, ε)` wherever the denominator radicand
`β₂ v + (1 - β₂) (c w)² + ε` is strictly positive. -/
theorem contDiffAt_quadAutonomousMap_prod (cfg : AdamParams) (c : ℝ) {n : WithTop ℕ∞}
    {q : (Fin 3 → ℝ) × ℝ}
    (hv : 0 < cfg.beta2 * q.1 1 + (1 - cfg.beta2) * (c * q.1 2) ^ 2 + q.2) :
    ContDiffAt ℝ n
      (fun p : (Fin 3 → ℝ) × ℝ ↦ quadAutonomousMap { cfg with eps := p.2 } c p.1) q := by
  have hx0 : ContDiffAt ℝ n (fun p : (Fin 3 → ℝ) × ℝ ↦ p.1 0) q :=
    (contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) 0).contDiffAt.comp q contDiffAt_fst
  have hx1 : ContDiffAt ℝ n (fun p : (Fin 3 → ℝ) × ℝ ↦ p.1 1) q :=
    (contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) 1).contDiffAt.comp q contDiffAt_fst
  have hx2 : ContDiffAt ℝ n (fun p : (Fin 3 → ℝ) × ℝ ↦ p.1 2) q :=
    (contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) 2).contDiffAt.comp q contDiffAt_fst
  have heps : ContDiffAt ℝ n (fun p : (Fin 3 → ℝ) × ℝ ↦ p.2) q := contDiffAt_snd
  have hm : ContDiffAt ℝ n
      (fun p : (Fin 3 → ℝ) × ℝ ↦ cfg.beta1 * p.1 0 + (1 - cfg.beta1) * (c * p.1 2)) q :=
    (contDiffAt_const.mul hx0).add (contDiffAt_const.mul (contDiffAt_const.mul hx2))
  have hv' : ContDiffAt ℝ n
      (fun p : (Fin 3 → ℝ) × ℝ ↦ cfg.beta2 * p.1 1 + (1 - cfg.beta2) * (c * p.1 2) ^ 2) q :=
    (contDiffAt_const.mul hx1).add (contDiffAt_const.mul ((contDiffAt_const.mul hx2).pow 2))
  have hrad : ContDiffAt ℝ n
      (fun p : (Fin 3 → ℝ) × ℝ ↦ cfg.beta2 * p.1 1 + (1 - cfg.beta2) * (c * p.1 2) ^ 2 + p.2) q :=
    hv'.add heps
  have hsqrt : ContDiffAt ℝ n
      (fun p : (Fin 3 → ℝ) × ℝ ↦
        Real.sqrt (cfg.beta2 * p.1 1 + (1 - cfg.beta2) * (c * p.1 2) ^ 2 + p.2)) q :=
    hrad.sqrt hv.ne'
  have hsqrt_ne :
      Real.sqrt (cfg.beta2 * q.1 1 + (1 - cfg.beta2) * (c * q.1 2) ^ 2 + q.2) ≠ 0 :=
    (Real.sqrt_pos.mpr hv).ne'
  have hw : ContDiffAt ℝ n
      (fun p : (Fin 3 → ℝ) × ℝ ↦
        p.1 2 - cfg.lr * ((cfg.beta1 * p.1 0 + (1 - cfg.beta1) * (c * p.1 2)) /
          Real.sqrt (cfg.beta2 * p.1 1 + (1 - cfg.beta2) * (c * p.1 2) ^ 2 + p.2))) q :=
    hx2.sub (contDiffAt_const.mul (hm.div hsqrt hsqrt_ne))
  rw [contDiffAt_pi]
  intro i
  fin_cases i
  · exact hm
  · exact hv'
  · exact hw

private lemma contDiffAt_quadParamMap (cfg : AdamParams) (c : ℝ) {n : WithTop ℕ∞}
    {p : ℝ × (Fin 3 → ℝ)}
    (hv : 0 < cfg.beta2 * p.2 1 + (1 - cfg.beta2) * (c * p.2 2) ^ 2 + p.1) :
    ContDiffAt ℝ n (quadParamMap cfg c) p :=
  (contDiffAt_quadAutonomousMap_prod cfg c (q := (p.2, p.1)) hv).comp p
    (contDiffAt_snd.prodMk contDiffAt_fst)

private lemma contDiffAt_quadTwoStepParamMap (cfg : AdamParams) (c : ℝ) {n : WithTop ℕ∞}
    {p : ℝ × (Fin 3 → ℝ)}
    (hv1 : 0 < cfg.beta2 * p.2 1 + (1 - cfg.beta2) * (c * p.2 2) ^ 2 + p.1)
    (hv2 : 0 < cfg.beta2 * (quadParamMap cfg c p) 1 +
      (1 - cfg.beta2) * (c * (quadParamMap cfg c p) 2) ^ 2 + p.1) :
    ContDiffAt ℝ n (quadTwoStepParamMap cfg c) p :=
  (contDiffAt_quadParamMap cfg c (p := (p.1, quadParamMap cfg c p)) hv2).comp p
    (contDiffAt_fst.prodMk (contDiffAt_quadParamMap cfg c hv1))

private lemma explicitCycleV_pos {α β₁ c : ℝ}
    (hα : 0 < α) (hc : 0 < c) (hb1 : β₁ < 1) (hb1' : -1 < β₁) :
    0 < explicitCycleV α β₁ c := by
  rw [explicitCycleV_def, show β₁ ^ 2 - 2 * β₁ + 1 = (β₁ - 1) ^ 2 by ring]
  have hb1_sub : β₁ - 1 ≠ 0 := sub_ne_zero.mpr hb1.ne
  have hb1_add : 0 < β₁ + 1 := by linarith
  positivity

private lemma explicitCyclePt₁_radicand_eq (cfg : AdamParams) (c : ℝ) (hb1' : -1 < cfg.beta1) :
    cfg.beta2 * (explicitCyclePt₁ cfg.lr cfg.beta1 c) 1 +
      (1 - cfg.beta2) * (c * (explicitCyclePt₁ cfg.lr cfg.beta1 c) 2) ^ 2 + 0 =
      explicitCycleV cfg.lr cfg.beta1 c := by
  have hb1_add : cfg.beta1 + 1 ≠ 0 := by linarith
  simp only [explicitCyclePt₁_one, explicitCyclePt₁_two, explicitCycleV_def, explicitCycleW_def]
  field_simp
  ring

private lemma explicitCyclePt₂_radicand_eq (cfg : AdamParams) (c : ℝ) (hb1' : -1 < cfg.beta1) :
    cfg.beta2 * (explicitCyclePt₂ cfg.lr cfg.beta1 c) 1 +
      (1 - cfg.beta2) * (c * (explicitCyclePt₂ cfg.lr cfg.beta1 c) 2) ^ 2 + 0 =
      explicitCycleV cfg.lr cfg.beta1 c := by
  have hb1_add : cfg.beta1 + 1 ≠ 0 := by linarith
  simp only [explicitCyclePt₂_one, explicitCyclePt₂_two, explicitCycleV_def, explicitCycleW_def]
  field_simp
  ring

private lemma explicitCyclePt₁_ne_explicitCyclePt₂ {α β₁ c : ℝ}
    (hα : 0 < α) (hb1 : β₁ < 1) (hb1' : -1 < β₁) :
    explicitCyclePt₁ α β₁ c ≠ explicitCyclePt₂ α β₁ c := by
  intro h
  have h2 := congrFun h 2
  simp only [explicitCyclePt₁_two, explicitCyclePt₂_two, explicitCycleW_def] at h2
  have hb1_sub : β₁ - 1 ≠ 0 := sub_ne_zero.mpr hb1.ne
  have hb1_add : β₁ + 1 ≠ 0 := by linarith
  have hnum : α * (β₁ - 1) = 0 :=
    (div_eq_zero_iff.mp (by linarith)).resolve_right hb1_add
  rcases mul_eq_zero.mp hnum with hα0 | hb0
  · exact hα.ne' hα0
  · exact hb1_sub hb0

private noncomputable def matrixCLM (M : Matrix (Fin 3) (Fin 3) ℝ) :
    (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
  (Matrix.toLin' M).toContinuousLinearMap

private lemma matrixCLM_apply (M : Matrix (Fin 3) (Fin 3) ℝ) (v : Fin 3 → ℝ) :
    matrixCLM M v = M.mulVec v :=
  rfl

private lemma matrixCLM_one : matrixCLM 1 = ContinuousLinearMap.id ℝ (Fin 3 → ℝ) := by
  ext v i
  simp [matrixCLM_apply]

private lemma matrixCLM_sub (M N : Matrix (Fin 3) (Fin 3) ℝ) :
    matrixCLM (M - N) = matrixCLM M - matrixCLM N := by
  ext v i
  simp [matrixCLM_apply, Matrix.sub_mulVec]

private lemma matrixCLM_mul (M N : Matrix (Fin 3) (Fin 3) ℝ) :
    matrixCLM (M * N) = (matrixCLM M).comp (matrixCLM N) := by
  ext v i
  simp [matrixCLM_apply, Matrix.mulVec_mulVec]

private noncomputable def matrixCLE (M : Matrix (Fin 3) (Fin 3) ℝ) (hM : IsUnit M.det) :
    (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ) :=
  let e : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ) :=
    { toLinearMap := Matrix.toLin' M
      invFun := M⁻¹.mulVec
      left_inv := fun v ↦ by simp [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hM]
      right_inv := fun v ↦ by simp [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hM] }
  e.toContinuousLinearEquiv

private lemma matrixCLE_toCLM (M : Matrix (Fin 3) (Fin 3) ℝ) (hM : IsUnit M.det) :
    (matrixCLE M hM).toContinuousLinearMap = matrixCLM M :=
  rfl

private lemma matrixCLE_symm_toCLM (M : Matrix (Fin 3) (Fin 3) ℝ) (hM : IsUnit M.det) :
    (matrixCLE M hM).symm.toContinuousLinearMap = matrixCLM M⁻¹ :=
  rfl

private lemma isInvertible_matrixCLM (M : Matrix (Fin 3) (Fin 3) ℝ) (hM : IsUnit M.det) :
    (matrixCLM M).IsInvertible := by
  rw [← matrixCLE_toCLM M hM]
  exact ContinuousLinearMap.isInvertible_equiv

private noncomputable def signDiag : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal ![1, -1, 1]

private lemma signDiag_mul_self : signDiag * signDiag = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [signDiag, Matrix.mul_apply, Fin.sum_univ_three]

private lemma det_signDiag : IsUnit signDiag.det := by
  rw [signDiag, Matrix.det_diagonal, Fin.prod_univ_three]
  norm_num

/-- Implicit Function Theorem persistence of the autonomous 2-limit-cycle (`ICANN_2019.tex`,
lines 411–450): for any `HasStrictAdamDecay cfg` and `c > 0`, there exist `ε₀ > 0` and a
continuous branch `xStar : ℝ → Fin 3 → ℝ` on `Metric.ball 0 ε₀` with `xStar 0 = x̃₁` such that for
every `|ε| < ε₀`, `xStar ε` is a nontrivial 2-cycle point of
`quadAutonomousMap { cfg with eps := ε } c` with strictly positive denominator radicands at both
steps. -/
theorem exists_autonomous_twoCycle_curve {cfg : AdamParams} {c : ℝ}
    (hcfg : HasStrictAdamDecay cfg) (hc : 0 < c)
    (hcycle :
      quadAutonomousMap { cfg with eps := 0 } c (explicitCyclePt₁ cfg.lr cfg.beta1 c) =
        explicitCyclePt₂ cfg.lr cfg.beta1 c ∧
      quadAutonomousMap { cfg with eps := 0 } c (explicitCyclePt₂ cfg.lr cfg.beta1 c) =
        explicitCyclePt₁ cfg.lr cfg.beta1 c)
    (hderiv :
      HasStrictFDerivAt
        (fun x ↦ quadAutonomousMap { cfg with eps := 0 } c
          (quadAutonomousMap { cfg with eps := 0 } c x))
        (Matrix.toLin' (Matrix.diagonal ![1, -1, 1] *
          cycleJacobian cfg.lr cfg.beta1 cfg.beta2 c *
          Matrix.diagonal ![1, -1, 1])).toContinuousLinearMap
        (explicitCyclePt₁ cfg.lr cfg.beta1 c)) :
    ∃ (ε₀ : ℝ) (xStar : ℝ → Fin 3 → ℝ),
      0 < ε₀ ∧
      ContinuousOn xStar (Metric.ball 0 ε₀) ∧
      xStar 0 = explicitCyclePt₁ cfg.lr cfg.beta1 c ∧
      ∀ ε, |ε| < ε₀ →
        quadAutonomousMap { cfg with eps := ε } c
          (quadAutonomousMap { cfg with eps := ε } c (xStar ε)) = xStar ε ∧
        quadAutonomousMap { cfg with eps := ε } c (xStar ε) ≠ xStar ε ∧
        0 < (xStar ε) 1 + ε ∧
        0 < (quadAutonomousMap { cfg with eps := ε } c (xStar ε)) 1 + ε := by
  rcases hcfg with ⟨hlr, hb1, hb1', hb2, hb2'⟩
  let x₁ := explicitCyclePt₁ cfg.lr cfg.beta1 c
  have hv_pos : 0 < explicitCycleV cfg.lr cfg.beta1 c :=
    explicitCycleV_pos hlr hc hb1' (by linarith)
  have hrad1 : 0 < cfg.beta2 * x₁ 1 + (1 - cfg.beta2) * (c * x₁ 2) ^ 2 + 0 := by
    rw [explicitCyclePt₁_radicand_eq cfg c (by linarith)]
    exact hv_pos
  have hrad2 :
      0 < cfg.beta2 * (quadParamMap cfg c (0, x₁)) 1 +
        (1 - cfg.beta2) * (c * (quadParamMap cfg c (0, x₁)) 2) ^ 2 + 0 := by
    rw [quadParamMap_apply, hcycle.1, explicitCyclePt₂_radicand_eq cfg c (by linarith)]
    exact hv_pos
  let F : ℝ × (Fin 3 → ℝ) → Fin 3 → ℝ := fun p ↦ quadTwoStepParamMap cfg c p - p.2
  have hF_smooth : ContDiffAt ℝ 2 F (0, x₁) :=
    (contDiffAt_quadTwoStepParamMap cfg c hrad1 hrad2).sub contDiffAt_snd
  have dfu : HasStrictFDerivAt F (fderiv ℝ F (0, x₁)) (0, x₁) :=
    hF_smooth.hasStrictFDerivAt_fderiv (by norm_num)
  have hslice_chain :
      HasStrictFDerivAt (fun x : Fin 3 → ℝ ↦ F (0, x))
        ((fderiv ℝ F (0, x₁)) ∘L ContinuousLinearMap.inr ℝ ℝ (Fin 3 → ℝ)) x₁ := by
    have hinr : HasStrictFDerivAt (fun x : Fin 3 → ℝ ↦ ((0 : ℝ), x))
        (ContinuousLinearMap.inr ℝ ℝ (Fin 3 → ℝ)) x₁ :=
      (hasStrictFDerivAt_const (0 : ℝ) x₁).prodMk (hasStrictFDerivAt_id x₁)
    simpa [Function.comp_def] using dfu.comp x₁ hinr
  let J₁ := signDiag * cycleJacobian cfg.lr cfg.beta1 cfg.beta2 c * signDiag
  have hslice_direct :
      HasStrictFDerivAt (fun x : Fin 3 → ℝ ↦ F (0, x)) (matrixCLM (J₁ - 1)) x₁ := by
    rw [matrixCLM_sub, matrixCLM_one]
    exact hderiv.sub (hasStrictFDerivAt_id x₁)
  have hpart_eq :
      (fderiv ℝ F (0, x₁)) ∘L ContinuousLinearMap.inr ℝ ℝ (Fin 3 → ℝ) =
        matrixCLM (J₁ - 1) :=
    hslice_chain.hasFDerivAt.unique hslice_direct.hasFDerivAt
  have hJ₁_sub_eq :
      J₁ - 1 = signDiag * (cycleJacobian cfg.lr cfg.beta1 cfg.beta2 c - 1) * signDiag := by
    simp only [J₁, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, signDiag_mul_self]
  have hdet_ne : (J₁ - 1).det ≠ 0 := by
    rw [hJ₁_sub_eq, Matrix.det_mul, Matrix.det_mul]
    exact mul_ne_zero (mul_ne_zero det_signDiag.ne_zero
      (det_cycleJacobian_sub_one_ne_zero hlr hc hb1 hb1' hb2 hb2')) det_signDiag.ne_zero
  have if₂u :
      ((fderiv ℝ F (0, x₁)) ∘L ContinuousLinearMap.inr ℝ ℝ (Fin 3 → ℝ)).IsInvertible := by
    rw [hpart_eq]
    exact isInvertible_matrixCLM _ (isUnit_iff_ne_zero.mpr hdet_ne)
  let φ := dfu.implicitFunctionDataOfProdDomain if₂u
  let xStar := dfu.implicitFunctionOfProdDomain if₂u
  have hxStar_zero : xStar 0 = x₁ :=
    ((dfu.eventually_apply_eq_iff_implicitFunctionOfProdDomain if₂u).self_of_nhds).mp rfl
  have hFu_zero : F (0, x₁) = 0 := by
    change quadAutonomousMap { cfg with eps := 0 } c
      (quadAutonomousMap { cfg with eps := 0 } c x₁) - x₁ = 0
    rw [hcycle.1, hcycle.2, sub_self]
  have hev_eq : ∀ᶠ ε in 𝓝 (0 : ℝ),
      quadAutonomousMap { cfg with eps := ε } c
        (quadAutonomousMap { cfg with eps := ε } c (xStar ε)) = xStar ε := by
    filter_upwards [dfu.eventually_apply_implicitFunctionOfProdDomain if₂u] with ε hε
    rw [hFu_zero] at hε
    exact sub_eq_zero.mp hε
  have hxStar_contAt : ContinuousAt xStar 0 :=
    (dfu.hasStrictFDerivAt_implicitFunctionOfProdDomain if₂u).continuousAt
  have hcont_target : ∀ᶠ ε in 𝓝 (0 : ℝ), (F (0, x₁), ε) ∈ φ.toOpenPartialHomeomorph.target := by
    have hmap : Continuous (fun ε : ℝ ↦ (F (0, x₁), ε)) :=
      continuous_const.prodMk continuous_id
    have hmem0 : (F (0, x₁), (0 : ℝ)) ∈ φ.toOpenPartialHomeomorph.target := by
      simpa [φ] using φ.map_pt_mem_toOpenPartialHomeomorph_target
    exact hmap.continuousAt.preimage_mem_nhds (φ.toOpenPartialHomeomorph.open_target.mem_nhds hmem0)
  have hstep1_contAt :
      ContinuousAt (fun ε : ℝ ↦ quadAutonomousMap { cfg with eps := ε } c (xStar ε)) 0 := by
    have h1 : ContinuousAt (quadParamMap cfg c) ((fun x : ℝ ↦ (id x, xStar x)) 0) := by
      convert (contDiffAt_quadParamMap cfg c (p := (0, x₁)) (n := 1) hrad1).continuousAt using 2
      rfl
    exact ContinuousAt.comp (g := quadParamMap cfg c) (f := fun x : ℝ ↦ (id x, xStar x))
      h1 (continuousAt_id.prodMk hxStar_contAt)
  have hev_ne : ∀ᶠ ε in 𝓝 (0 : ℝ),
      quadAutonomousMap { cfg with eps := ε } c (xStar ε) ≠ xStar ε := by
    have hne0 : quadAutonomousMap { cfg with eps := 0 } c (xStar 0) ≠ xStar 0 := by
      rw [hxStar_zero, hcycle.1]
      exact (explicitCyclePt₁_ne_explicitCyclePt₂ hlr hb1' (by linarith)).symm
    exact ((hstep1_contAt.sub hxStar_contAt).eventually
      (isOpen_ne.mem_nhds (sub_ne_zero.mpr hne0))).mono fun _ hε ↦ sub_ne_zero.mp hε
  have hev_rad2 : ∀ᶠ ε in 𝓝 (0 : ℝ), 0 < (xStar ε) 1 + ε := by
    have hc2 : ContinuousAt (fun ε : ℝ ↦ (xStar ε) 1 + ε) 0 :=
      ((continuous_apply 1).continuousAt.comp hxStar_contAt).add continuousAt_id
    have hpos0 : 0 < (xStar 0) 1 + 0 := by
      rw [hxStar_zero]
      dsimp only [x₁]
      rw [explicitCyclePt₁_one, add_zero]
      exact hv_pos
    exact hc2.eventually (Ioi_mem_nhds hpos0)
  have hev_rad1 : ∀ᶠ ε in 𝓝 (0 : ℝ),
      0 < (quadAutonomousMap { cfg with eps := ε } c (xStar ε)) 1 + ε := by
    have hc1 : ContinuousAt
        (fun ε : ℝ ↦ (quadAutonomousMap { cfg with eps := ε } c (xStar ε)) 1 + ε) 0 :=
      ((continuous_apply 1).continuousAt.comp hstep1_contAt).add continuousAt_id
    have hpos0 : 0 < (quadAutonomousMap { cfg with eps := 0 } c (xStar 0)) 1 + 0 := by
      rw [hxStar_zero, hcycle.1, explicitCyclePt₂_one, add_zero]
      exact hv_pos
    exact hc1.eventually (Ioi_mem_nhds hpos0)
  obtain ⟨ε₀, hε₀_pos, hε₀⟩ := Metric.nhds_basis_ball.eventually_iff.mp
    (hcont_target.and (hev_eq.and (hev_ne.and (hev_rad2.and hev_rad1))))
  have hxStar_eq : ∀ t : ℝ, xStar t = (φ.toOpenPartialHomeomorph.symm (F (0, x₁), t)).2 := by
    intro t
    simp [xStar, φ, HasStrictFDerivAt.implicitFunctionOfProdDomain_def,
      ImplicitFunctionData.implicitFunction_apply]
  refine ⟨ε₀, xStar, hε₀_pos, ?_, hxStar_zero, ?_⟩
  · intro ε hε
    have hsymm : ContinuousWithinAt φ.toOpenPartialHomeomorph.symm
        φ.toOpenPartialHomeomorph.target (F (0, x₁), ε) :=
      φ.toOpenPartialHomeomorph.continuousOn_symm _ (hε₀ hε).1
    have hpair : ContinuousWithinAt (fun t : ℝ ↦ (F (0, x₁), t)) (Metric.ball 0 ε₀) ε :=
      (continuous_const.prodMk continuous_id).continuousWithinAt
    have hmaps : Set.MapsTo (fun t : ℝ ↦ (F (0, x₁), t)) (Metric.ball 0 ε₀)
        φ.toOpenPartialHomeomorph.target := fun t ht ↦ (hε₀ ht).1
    exact (continuous_snd.continuousAt.comp_continuousWithinAt (hsymm.comp hpair hmaps)).congr
      (fun t _ ↦ hxStar_eq t) (hxStar_eq ε)
  · intro ε hε
    have hball : ε ∈ Metric.ball (0 : ℝ) ε₀ := by
      simpa [Metric.mem_ball, Real.dist_eq] using hε
    rcases hε₀ hball with ⟨_, h1, h2, h3, h4⟩
    exact ⟨h1, h2, h3, h4⟩

/-! ### Persistence of local attractivity on an adapted closed ball -/

private def posScaleDiag (α c : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal ![c, α * c ^ 2, 1]

private lemma det_posScaleDiag {α c : ℝ} (hα : 0 < α) (hc : 0 < c) :
    IsUnit (posScaleDiag α c).det := by
  rw [posScaleDiag, Matrix.det_diagonal, Fin.prod_univ_three]
  change IsUnit (c * (α * c ^ 2) * 1)
  exact isUnit_iff_ne_zero.mpr (by positivity)

private lemma cycleJacobian_conj_posScaleDiag {α β₁ β₂ c : ℝ}
    (hα : α ≠ 0) (hc : c ≠ 0) (hb1 : β₁ ≠ 1) (hb1' : β₁ ≠ -1) :
    (posScaleDiag α c)⁻¹ * cycleJacobian α β₁ β₂ c * posScaleDiag α c =
      reducedCycleJacobian β₁ β₂ := by
  have hb1_sub : β₁ - 1 ≠ 0 := sub_ne_zero.mpr hb1
  have hb1_add : β₁ + 1 ≠ 0 := by
    intro h
    apply hb1'
    linarith
  have hinv : (posScaleDiag α c)⁻¹ = Matrix.diagonal ![c⁻¹, (α * c ^ 2)⁻¹, 1] := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j
    rw [posScaleDiag]
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three] <;>
      field_simp
  ext i j
  rw [hinv, posScaleDiag]
  fin_cases i <;> fin_cases j <;>
    simp only [Nat.succ_eq_add_one, Nat.reduceAdd, _root_.mul_inv_rev, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk, Fin.isValue, Matrix.mul_diagonal, Matrix.diagonal_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, one_mul, mul_one]
  · change c⁻¹ * (-(β₁ + 2) * β₁) * c = -(β₁ + 2) * β₁
    field_simp
  · change c⁻¹ * (2 * (β₁ + 1) * β₂ / (α * c)) * (α * c ^ 2) = 2 * (β₁ + 1) * β₂
    field_simp
  · change c⁻¹ * (c * (β₁ - 1) * (β₁ + 2 * β₂ - 1)) = (β₁ - 1) * (β₁ + 2 * β₂ - 1)
    field_simp
  · change (c ^ 2)⁻¹ * α⁻¹ * (-2 * (β₂ - 1) * α * β₁ * c) * c = -2 * (β₂ - 1) * β₁
    field_simp
  · change (c ^ 2)⁻¹ * α⁻¹ * (3 * β₂ ^ 2 - 2 * β₂) * (α * c ^ 2) = 3 * β₂ ^ 2 - 2 * β₂
    field_simp
  · change (c ^ 2)⁻¹ * α⁻¹ *
        (2 * c ^ 2 * (β₁ - 1) * (β₁ + (3 / 2 : ℝ) * β₂ - (1 / 2 : ℝ)) * (β₂ - 1) * α / (β₁ + 1)) =
      2 * (β₁ - 1) * (β₁ + (3 / 2 : ℝ) * β₂ - (1 / 2 : ℝ)) * (β₂ - 1) / (β₁ + 1)
    field_simp
  · change (2 * β₁ * (β₁ + 1) * (1 - β₁ - 2 * β₂) / (c * (β₁ - 1))) * c =
      2 * β₁ * (β₁ + 1) * (1 - β₁ - 2 * β₂) / (β₁ - 1)
    field_simp
  · change (2 * (2 * β₁ + 3 * β₂ - 1) * (β₁ + 1) * β₂ / (c ^ 2 * α * (β₁ - 1))) * (α * c ^ 2) =
      2 * (2 * β₁ + 3 * β₂ - 1) * (β₁ + 1) * β₂ / (β₁ - 1)
    field_simp
  · change 2 * β₁ ^ 2 + (8 * β₂ - 6) * β₁ + 6 * β₂ ^ 2 - 6 * β₂ + 1 =
      2 * β₁ ^ 2 + (8 * β₂ - 6) * β₁ + 6 * β₂ ^ 2 - 6 * β₂ + 1
    rfl

private lemma opNorm_matrixCLM_le (M : Matrix (Fin 3) (Fin 3) ℝ) {K : ℝ} (hK : 0 ≤ K)
    (hrow : ∀ i : Fin 3, ∑ j : Fin 3, |M i j| ≤ K) :
    ‖matrixCLM M‖ ≤ K := by
  refine ContinuousLinearMap.opNorm_le_bound _ hK fun v ↦ ?_
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg hK (norm_nonneg v))]
  intro i
  rw [matrixCLM_apply, Matrix.mulVec, dotProduct, Real.norm_eq_abs]
  calc
    |∑ j : Fin 3, M i j * v j| ≤ ∑ j : Fin 3, |M i j * v j| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j : Fin 3, |M i j| * ‖v j‖ := by simp [abs_mul, Real.norm_eq_abs]
    _ ≤ ∑ j : Fin 3, |M i j| * ‖v‖ := Finset.sum_le_sum fun j _ ↦
        mul_le_mul_of_nonneg_left (norm_le_pi_norm v j) (abs_nonneg _)
    _ = (∑ j : Fin 3, |M i j|) * ‖v‖ := by rw [← Finset.sum_mul]
    _ ≤ K * ‖v‖ := mul_le_mul_of_nonneg_right (hrow i) (norm_nonneg v)

private lemma exists_contractive_nbhd {cfg : AdamParams} {c r L₀ η : ℝ}
    (hcfg : HasStrictAdamDecay cfg) (hc : 0 < c)
    (hcycle :
      quadAutonomousMap { cfg with eps := 0 } c (explicitCyclePt₁ cfg.lr cfg.beta1 c) =
        explicitCyclePt₂ cfg.lr cfg.beta1 c ∧
      quadAutonomousMap { cfg with eps := 0 } c (explicitCyclePt₂ cfg.lr cfg.beta1 c) =
        explicitCyclePt₁ cfg.lr cfg.beta1 c)
    (hderiv :
      HasStrictFDerivAt
        (fun x ↦ quadAutonomousMap { cfg with eps := 0 } c
          (quadAutonomousMap { cfg with eps := 0 } c x))
        (Matrix.toLin' (Matrix.diagonal ![1, -1, 1] *
          cycleJacobian cfg.lr cfg.beta1 cfg.beta2 c *
          Matrix.diagonal ![1, -1, 1])).toContinuousLinearMap
        (explicitCyclePt₁ cfg.lr cfg.beta1 c))
    {P : Matrix (Fin 3) (Fin 3) ℝ} (hP_det : IsUnit P.det)
    (hr_nonneg : 0 ≤ r) (hr_lt_L₀ : r < L₀)
    (hP_rows : ∀ i : Fin 3,
      ∑ j : Fin 3, |(P⁻¹ * (Matrix.diagonal (![1, -1, 1] : Fin 3 → ℝ) *
        cycleJacobian cfg.lr cfg.beta1 cfg.beta2 c *
        Matrix.diagonal (![1, -1, 1] : Fin 3 → ℝ)) * P) i j| ≤ r)
    (hη_lt : η < explicitCycleV cfg.lr cfg.beta1 c) :
    ∃ (ε_a δ_x : ℝ), 0 < ε_a ∧ 0 < δ_x ∧
      ∀ {ε : ℝ} {x : Fin 3 → ℝ}, |ε| < ε_a → ‖x - explicitCyclePt₁ cfg.lr cfg.beta1 c‖ ≤ δ_x →
        DifferentiableAt ℝ (quadTwoStepParamMap cfg c) (ε, x) ∧
        ‖(matrixCLE P hP_det).symm.toContinuousLinearMap ∘L
          ((fderiv ℝ (quadTwoStepParamMap cfg c) (ε, x)) ∘L
            ContinuousLinearMap.inr ℝ ℝ (Fin 3 → ℝ)) ∘L
          (matrixCLE P hP_det).toContinuousLinearMap‖ ≤ L₀ ∧
        η ≤ cfg.beta2 * x 1 + (1 - cfg.beta2) * (c * x 2) ^ 2 + ε ∧
        η ≤ cfg.beta2 * (quadParamMap cfg c (ε, x)) 1 +
          (1 - cfg.beta2) * (c * (quadParamMap cfg c (ε, x)) 2) ^ 2 + ε := by
  rcases hcfg with ⟨hlr, hb1, hb1', hb2, hb2'⟩
  let x₁ := explicitCyclePt₁ cfg.lr cfg.beta1 c
  let eP := matrixCLE P hP_det
  have hv_pos : 0 < explicitCycleV cfg.lr cfg.beta1 c :=
    explicitCycleV_pos hlr hc hb1' (by linarith)
  have hrad1 : 0 < cfg.beta2 * x₁ 1 + (1 - cfg.beta2) * (c * x₁ 2) ^ 2 + 0 := by
    rw [explicitCyclePt₁_radicand_eq cfg c (by linarith)]
    exact hv_pos
  have hrad2 :
      0 < cfg.beta2 * (quadParamMap cfg c (0, x₁)) 1 +
        (1 - cfg.beta2) * (c * (quadParamMap cfg c (0, x₁)) 2) ^ 2 + 0 := by
    rw [quadParamMap_apply, hcycle.1, explicitCyclePt₂_radicand_eq cfg c (by linarith)]
    exact hv_pos
  have hΨ_c2 : ContDiffAt ℝ 2 (quadTwoStepParamMap cfg c) (0, x₁) :=
    contDiffAt_quadTwoStepParamMap cfg c hrad1 hrad2
  have hΨ_c1 : ContDiffAt ℝ 1 (quadTwoStepParamMap cfg c) (0, x₁) :=
    hΨ_c2.of_le (by norm_num)
  obtain ⟨u_set, hu_nhds, p_tay, hp_tay⟩ := hΨ_c1 1 le_rfl
  simp only [Set.insert_eq_of_mem (Set.mem_univ _), nhdsWithin_univ] at hu_nhds
  have hev_fderiv : ∀ᶠ q in 𝓝 ((0 : ℝ), x₁),
      HasFDerivAt (quadTwoStepParamMap cfg c)
        ((continuousMultilinearCurryFin1 ℝ (ℝ × (Fin 3 → ℝ)) (Fin 3 → ℝ)) (p_tay q 1)) q :=
    hp_tay.eventually_hasFDerivAt one_ne_zero hu_nhds
  have hev_diff : ∀ᶠ p in 𝓝 ((0 : ℝ), x₁), DifferentiableAt ℝ (quadTwoStepParamMap cfg c) p :=
    hev_fderiv.mono fun _ hq ↦ hq.differentiableAt
  have hp1_cont : ContinuousAt
      (fun q : ℝ × (Fin 3 → ℝ) ↦
        (continuousMultilinearCurryFin1 ℝ (ℝ × (Fin 3 → ℝ)) (Fin 3 → ℝ)) (p_tay q 1)) (0, x₁) :=
    (continuousMultilinearCurryFin1 ℝ (ℝ × (Fin 3 → ℝ)) (Fin 3 → ℝ)).continuousAt.comp
      ((hp_tay.cont 1 le_rfl).continuousAt hu_nhds)
  have hfderiv_cont :
      ContinuousAt (fun p : ℝ × (Fin 3 → ℝ) ↦ fderiv ℝ (quadTwoStepParamMap cfg c) p) (0, x₁) :=
    hp1_cont.congr (hev_fderiv.mono fun _ hq ↦ hq.fderiv.symm)
  let conjOp : (ℝ × (Fin 3 → ℝ)) → (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) := fun p ↦
    eP.symm.toContinuousLinearMap ∘L
      ((fderiv ℝ (quadTwoStepParamMap cfg c) p) ∘L ContinuousLinearMap.inr ℝ ℝ (Fin 3 → ℝ)) ∘L
      eP.toContinuousLinearMap
  have hconj_cont : ContinuousAt conjOp (0, x₁) :=
    continuousAt_const.clm_comp ((hfderiv_cont.clm_comp continuousAt_const).clm_comp
      continuousAt_const)
  let J₁ := Matrix.diagonal (![1, -1, 1] : Fin 3 → ℝ) * cycleJacobian cfg.lr cfg.beta1 cfg.beta2 c *
    Matrix.diagonal (![1, -1, 1] : Fin 3 → ℝ)
  have hconj_zero :
      conjOp (0, x₁) = matrixCLM (P⁻¹ * J₁ * P) := by
    have hslice_chain :
        HasStrictFDerivAt (fun x : Fin 3 → ℝ ↦ quadTwoStepParamMap cfg c (0, x))
          ((fderiv ℝ (quadTwoStepParamMap cfg c) (0, x₁)) ∘L
            ContinuousLinearMap.inr ℝ ℝ (Fin 3 → ℝ)) x₁ := by
      have hinr : HasStrictFDerivAt (fun x : Fin 3 → ℝ ↦ ((0 : ℝ), x))
          (ContinuousLinearMap.inr ℝ ℝ (Fin 3 → ℝ)) x₁ :=
        (hasStrictFDerivAt_const (0 : ℝ) x₁).prodMk (hasStrictFDerivAt_id x₁)
      simpa [Function.comp_def] using (hΨ_c2.hasStrictFDerivAt_fderiv (by norm_num)).comp x₁ hinr
    have hpart0 :
        (fderiv ℝ (quadTwoStepParamMap cfg c) (0, x₁)) ∘L
          ContinuousLinearMap.inr ℝ ℝ (Fin 3 → ℝ) =
        matrixCLM J₁ :=
      hslice_chain.hasFDerivAt.unique hderiv.hasFDerivAt
    dsimp only [conjOp]
    rw [hpart0, matrixCLE_symm_toCLM, matrixCLE_toCLM, ← matrixCLM_mul, ← matrixCLM_mul]
    simp only [J₁, Matrix.mul_assoc]
  have hconj_norm0 : ‖conjOp (0, x₁)‖ ≤ r := by
    rw [hconj_zero]
    exact opNorm_matrixCLM_le _ hr_nonneg hP_rows
  have hev_norm : ∀ᶠ p in 𝓝 ((0 : ℝ), x₁), ‖conjOp p‖ ≤ L₀ :=
    (continuous_norm.continuousAt.comp hconj_cont).eventually
      (Iic_mem_nhds (lt_of_le_of_lt hconj_norm0 hr_lt_L₀))
  have hev_rad1 : ∀ᶠ p : ℝ × (Fin 3 → ℝ) in 𝓝 (0, x₁),
      η ≤ cfg.beta2 * p.2 1 + (1 - cfg.beta2) * (c * p.2 2) ^ 2 + p.1 := by
    have hc1 : ContinuousAt
        (fun p : ℝ × (Fin 3 → ℝ) ↦ cfg.beta2 * p.2 1 + (1 - cfg.beta2) * (c * p.2 2) ^ 2 + p.1)
        (0, x₁) := by
      fun_prop
    exact hc1.eventually
      (Ici_mem_nhds (by linarith [explicitCyclePt₁_radicand_eq cfg c (by linarith)]))
  have hev_rad2 : ∀ᶠ p : ℝ × (Fin 3 → ℝ) in 𝓝 (0, x₁),
      η ≤ cfg.beta2 * (quadParamMap cfg c p) 1 +
        (1 - cfg.beta2) * (c * (quadParamMap cfg c p) 2) ^ 2 + p.1 := by
    have hq1 : ContinuousAt (quadParamMap cfg c) (0, x₁) :=
      (contDiffAt_quadParamMap cfg c (n := 1) hrad1).continuousAt
    have hcoord1 : ContinuousAt (fun p : ℝ × (Fin 3 → ℝ) ↦ (quadParamMap cfg c p) 1) (0, x₁) :=
      (continuous_apply 1).continuousAt.comp hq1
    have hcoord2 : ContinuousAt (fun p : ℝ × (Fin 3 → ℝ) ↦ (quadParamMap cfg c p) 2) (0, x₁) :=
      (continuous_apply 2).continuousAt.comp hq1
    have hc2 : ContinuousAt
        (fun p : ℝ × (Fin 3 → ℝ) ↦
          cfg.beta2 * (quadParamMap cfg c p) 1 +
            (1 - cfg.beta2) * (c * (quadParamMap cfg c p) 2) ^ 2 + p.1) (0, x₁) := by
      fun_prop
    have hval2 : η < cfg.beta2 * (quadParamMap cfg c (0, x₁)) 1 +
        (1 - cfg.beta2) * (c * (quadParamMap cfg c (0, x₁)) 2) ^ 2 + 0 := by
      rw [quadParamMap_apply, hcycle.1, explicitCyclePt₂_radicand_eq cfg c (by linarith)]
      exact hη_lt
    exact hc2.eventually (Ici_mem_nhds hval2)
  have hev_prod := hev_diff.and (hev_norm.and (hev_rad1.and hev_rad2))
  rw [nhds_prod_eq, Filter.eventually_prod_iff] at hev_prod
  rcases hev_prod with ⟨P_eps, hP_eps, P_x, hP_x, hP_imp⟩
  obtain ⟨ε_a, hε_a_pos, hε_a⟩ := Metric.nhds_basis_ball.eventually_iff.mp hP_eps
  obtain ⟨δ_x, hδ_x_pos, hδ_x⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp hP_x
  refine ⟨ε_a, δ_x, hε_a_pos, hδ_x_pos, fun {ε x} hε hx ↦ ?_⟩
  have hε_ball : ε ∈ Metric.ball (0 : ℝ) ε_a := by
    simpa [Metric.mem_ball, Real.dist_eq] using hε
  have hx_ball : x ∈ Metric.closedBall x₁ δ_x := by
    simpa [Metric.mem_closedBall, dist_eq_norm] using hx
  exact hP_imp (hε_a hε_ball) (hδ_x hx_ball)

private lemma contractive_ball_at_eps {cfg : AdamParams} {c ε δ_x δ L₀ η : ℝ}
    {P : Matrix (Fin 3) (Fin 3) ℝ} (hP_det : IsUnit P.det)
    (hδ_pos : 0 < δ) (hL₀_nonneg : 0 ≤ L₀) (hL₀_lt : L₀ < 1)
    (hδ_bound : (‖(matrixCLE P hP_det).toContinuousLinearMap‖ + 1) * δ ≤ δ_x / 2)
    (hnbhd : ∀ {x : Fin 3 → ℝ}, ‖x - explicitCyclePt₁ cfg.lr cfg.beta1 c‖ ≤ δ_x →
      DifferentiableAt ℝ (quadTwoStepParamMap cfg c) (ε, x) ∧
      ‖(matrixCLE P hP_det).symm.toContinuousLinearMap ∘L
        ((fderiv ℝ (quadTwoStepParamMap cfg c) (ε, x)) ∘L
          ContinuousLinearMap.inr ℝ ℝ (Fin 3 → ℝ)) ∘L
        (matrixCLE P hP_det).toContinuousLinearMap‖ ≤ L₀ ∧
      η ≤ cfg.beta2 * x 1 + (1 - cfg.beta2) * (c * x 2) ^ 2 + ε ∧
      η ≤ cfg.beta2 * (quadParamMap cfg c (ε, x)) 1 +
        (1 - cfg.beta2) * (c * (quadParamMap cfg c (ε, x)) 2) ^ 2 + ε)
    {xStar_ε : Fin 3 → ℝ}
    (hxStar_dist : ‖xStar_ε - explicitCyclePt₁ cfg.lr cfg.beta1 c‖ ≤ δ_x / 2)
    (hfix :
      quadAutonomousMap { cfg with eps := ε } c
        (quadAutonomousMap { cfg with eps := ε } c xStar_ε) = xStar_ε) :
    let Φ := fun x ↦ quadAutonomousMap { cfg with eps := ε } c
      (quadAutonomousMap { cfg with eps := ε } c x)
    let B := {x : Fin 3 → ℝ | ‖P⁻¹.mulVec (x - xStar_ε)‖ ≤ δ}
    (∀ x ∈ B, Φ x ∈ B) ∧
    (∀ x ∈ B, ∀ y ∈ B, ‖P⁻¹.mulVec (Φ x - Φ y)‖ ≤ L₀ * ‖P⁻¹.mulVec (x - y)‖) ∧
    (∀ x ∈ B,
      η ≤ cfg.beta2 * x 1 + (1 - cfg.beta2) * (c * x 2) ^ 2 + ε ∧
      η ≤ cfg.beta2 * (quadAutonomousMap { cfg with eps := ε } c x 1) +
        (1 - cfg.beta2) * (c * (quadAutonomousMap { cfg with eps := ε } c x 2)) ^ 2 + ε) := by
  dsimp only
  let eP := matrixCLE P hP_det
  let x₁ := explicitCyclePt₁ cfg.lr cfg.beta1 c
  let Φ : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun x ↦
    quadAutonomousMap { cfg with eps := ε } c (quadAutonomousMap { cfg with eps := ε } c x)
  let B : Set (Fin 3 → ℝ) := {x : Fin 3 → ℝ | ‖P⁻¹.mulVec (x - xStar_ε)‖ ≤ δ}
  have hB_close : ∀ x ∈ B, ‖x - x₁‖ ≤ δ_x := by
    intro x hx
    have hx_diff : x - xStar_ε = eP.toContinuousLinearMap (P⁻¹.mulVec (x - xStar_ε)) := by
      change x - xStar_ε = P.mulVec (P⁻¹.mulVec (x - xStar_ε))
      simp [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv P hP_det]
    have h1 : ‖x - xStar_ε‖ ≤ δ_x / 2 := by
      calc
        ‖x - xStar_ε‖ = ‖eP.toContinuousLinearMap (P⁻¹.mulVec (x - xStar_ε))‖ := by
          conv_lhs => rw [hx_diff]
        _ ≤ ‖eP.toContinuousLinearMap‖ * ‖P⁻¹.mulVec (x - xStar_ε)‖ :=
          eP.toContinuousLinearMap.le_opNorm _
        _ ≤ ‖eP.toContinuousLinearMap‖ * δ := mul_le_mul_of_nonneg_left hx (norm_nonneg _)
        _ ≤ (‖eP.toContinuousLinearMap‖ + 1) * δ :=
          mul_le_mul_of_nonneg_right (by linarith) hδ_pos.le
        _ ≤ δ_x / 2 := hδ_bound
    calc
      ‖x - x₁‖ = ‖(x - xStar_ε) + (xStar_ε - x₁)‖ := by congr 1; abel
      _ ≤ ‖x - xStar_ε‖ + ‖xStar_ε - x₁‖ := norm_add_le _ _
      _ ≤ δ_x / 2 + δ_x / 2 := add_le_add h1 hxStar_dist
      _ = δ_x := add_halves δ_x
  have hlip : ∀ x ∈ B, ∀ y ∈ B, ‖P⁻¹.mulVec (Φ x - Φ y)‖ ≤ L₀ * ‖P⁻¹.mulVec (x - y)‖ := by
    let g : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun z ↦
      eP.symm.toContinuousLinearMap (quadTwoStepParamMap cfg c (ε, eP.toContinuousLinearMap z))
    let C : Set (Fin 3 → ℝ) := Metric.closedBall (P⁻¹.mulVec xStar_ε) δ
    have hC_in_B : ∀ z ∈ C, eP.toContinuousLinearMap z ∈ B := by
      intro z hz
      change ‖P⁻¹.mulVec (P.mulVec z - xStar_ε)‖ ≤ δ
      have hsub : P⁻¹.mulVec (P.mulVec z - xStar_ε) = z - P⁻¹.mulVec xStar_ε := by
        rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul P hP_det,
          Matrix.one_mulVec]
      rw [hsub]
      simpa [C, Metric.mem_closedBall, dist_eq_norm] using hz
    have hg_deriv : ∀ z ∈ C,
        HasFDerivWithinAt g
          (eP.symm.toContinuousLinearMap ∘L
            ((fderiv ℝ (quadTwoStepParamMap cfg c) (ε, eP.toContinuousLinearMap z)) ∘L
              ContinuousLinearMap.inr ℝ ℝ (Fin 3 → ℝ)) ∘L
            eP.toContinuousLinearMap) C z := by
      intro z hz
      obtain ⟨hdiff_p, _, _, _⟩ := hnbhd (hB_close _ (hC_in_B z hz))
      have hslice : HasFDerivAt (fun x : Fin 3 → ℝ ↦ quadTwoStepParamMap cfg c (ε, x))
          ((fderiv ℝ (quadTwoStepParamMap cfg c) (ε, eP.toContinuousLinearMap z)) ∘L
            ContinuousLinearMap.inr ℝ ℝ (Fin 3 → ℝ)) (eP.toContinuousLinearMap z) := by
        have hinr : HasFDerivAt (fun x : Fin 3 → ℝ ↦ (ε, x))
            (ContinuousLinearMap.inr ℝ ℝ (Fin 3 → ℝ)) (eP.toContinuousLinearMap z) :=
          (hasFDerivAt_const ε _).prodMk (hasFDerivAt_id _)
        simpa [Function.comp_def] using hdiff_p.hasFDerivAt.comp (eP.toContinuousLinearMap z) hinr
      exact (eP.symm.toContinuousLinearMap.hasFDerivAt.comp z
        (hslice.comp z eP.toContinuousLinearMap.hasFDerivAt)).hasFDerivWithinAt
    have hg_bound : ∀ z ∈ C,
        ‖eP.symm.toContinuousLinearMap ∘L
          ((fderiv ℝ (quadTwoStepParamMap cfg c) (ε, eP.toContinuousLinearMap z)) ∘L
            ContinuousLinearMap.inr ℝ ℝ (Fin 3 → ℝ)) ∘L
          eP.toContinuousLinearMap‖ ≤ L₀ := by
      intro z hz
      obtain ⟨_, hnorm_p, _, _⟩ := hnbhd (hB_close _ (hC_in_B z hz))
      exact hnorm_p
    have hgz : ∀ x : Fin 3 → ℝ, g (P⁻¹.mulVec x) = P⁻¹.mulVec (Φ x) := by
      intro x
      dsimp only [g, Φ]
      rw [matrixCLE_toCLM, matrixCLM_apply, Matrix.mulVec_mulVec,
        Matrix.mul_nonsing_inv P hP_det, Matrix.one_mulVec]
      rfl
    intro x hx y hy
    have hzx : P⁻¹.mulVec x ∈ C := by
      rw [Metric.mem_closedBall, dist_eq_norm, ← Matrix.mulVec_sub]
      exact hx
    have hzy : P⁻¹.mulVec y ∈ C := by
      rw [Metric.mem_closedBall, dist_eq_norm, ← Matrix.mulVec_sub]
      exact hy
    have hmvt := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le hg_deriv hg_bound
      (convex_closedBall _ _) hzy hzx
    rw [hgz x, hgz y, ← Matrix.mulVec_sub, ← Matrix.mulVec_sub] at hmvt
    exact hmvt
  refine ⟨?_, hlip, ?_⟩
  · intro x hx
    change ‖P⁻¹.mulVec (Φ x - xStar_ε)‖ ≤ δ
    have hxStar_in_B : xStar_ε ∈ B := by
      change ‖P⁻¹.mulVec (xStar_ε - xStar_ε)‖ ≤ δ
      simp [hδ_pos.le]
    calc
      ‖P⁻¹.mulVec (Φ x - xStar_ε)‖ = ‖P⁻¹.mulVec (Φ x - Φ xStar_ε)‖ := by
        dsimp only [Φ]
        rw [hfix]
      _ ≤ L₀ * ‖P⁻¹.mulVec (x - xStar_ε)‖ := hlip x hx xStar_ε hxStar_in_B
      _ ≤ L₀ * δ := mul_le_mul_of_nonneg_left hx hL₀_nonneg
      _ ≤ 1 * δ := mul_le_mul_of_nonneg_right hL₀_lt.le hδ_pos.le
      _ = δ := one_mul δ
  · intro x hx
    obtain ⟨_, _, hrad1_p, hrad2_p⟩ := hnbhd (hB_close x hx)
    exact ⟨hrad1_p, hrad2_p⟩

/-- Persistence of local attractivity for `ε > 0` (`ICANN_2019.tex`, lines 450–451): when the
reduced Jacobian `J₀(β₁, β₂)` satisfies `IsLocallyAttractiveCycle cfg.beta1 cfg.beta2`, there exist
`ε₁ > 0`, a continuous 2-cycle branch `xStar`, an invertible matrix `P`, `δ > 0`, `L₀ ∈ [0, 1)`, and
`η > 0` such that for every `|ε| < ε₁`, the two-step autonomous map
`Φ x = T̄_ε(T̄_ε(x))` maps the adapted closed ball `B = {x | ‖P⁻¹ (x - xStar ε)‖ ≤ δ}` into itself,
contracts `B` by `L₀` in the `‖P⁻¹ ·‖` norm, and keeps both denominator radicands bounded below
by `η` across all of `B`. -/
theorem exists_autonomous_contractive_ball {cfg : AdamParams} {c : ℝ}
    (hcfg : HasStrictAdamDecay cfg) (hc : 0 < c)
    (hcycle :
      quadAutonomousMap { cfg with eps := 0 } c (explicitCyclePt₁ cfg.lr cfg.beta1 c) =
        explicitCyclePt₂ cfg.lr cfg.beta1 c ∧
      quadAutonomousMap { cfg with eps := 0 } c (explicitCyclePt₂ cfg.lr cfg.beta1 c) =
        explicitCyclePt₁ cfg.lr cfg.beta1 c)
    (hderiv :
      HasStrictFDerivAt
        (fun x ↦ quadAutonomousMap { cfg with eps := 0 } c
          (quadAutonomousMap { cfg with eps := 0 } c x))
        (Matrix.toLin' (Matrix.diagonal ![1, -1, 1] *
          cycleJacobian cfg.lr cfg.beta1 cfg.beta2 c *
          Matrix.diagonal ![1, -1, 1])).toContinuousLinearMap
        (explicitCyclePt₁ cfg.lr cfg.beta1 c))
    (hattr : IsLocallyAttractiveCycle cfg.beta1 cfg.beta2) :
    ∃ (ε₁ : ℝ) (xStar : ℝ → Fin 3 → ℝ) (P : Matrix (Fin 3) (Fin 3) ℝ) (δ L₀ η : ℝ),
      0 < ε₁ ∧ IsUnit P.det ∧ 0 < δ ∧ 0 ≤ L₀ ∧ L₀ < 1 ∧ 0 < η ∧
      ContinuousOn xStar (Metric.ball 0 ε₁) ∧
      xStar 0 = explicitCyclePt₁ cfg.lr cfg.beta1 c ∧
      ∀ ε, |ε| < ε₁ →
        let Φ := fun x ↦ quadAutonomousMap { cfg with eps := ε } c
          (quadAutonomousMap { cfg with eps := ε } c x)
        let B := {x : Fin 3 → ℝ | ‖P⁻¹.mulVec (x - xStar ε)‖ ≤ δ}
        Φ (xStar ε) = xStar ε ∧
        quadAutonomousMap { cfg with eps := ε } c (xStar ε) ≠ xStar ε ∧
        (∀ x ∈ B, Φ x ∈ B) ∧
        (∀ x ∈ B, ∀ y ∈ B, ‖P⁻¹.mulVec (Φ x - Φ y)‖ ≤ L₀ * ‖P⁻¹.mulVec (x - y)‖) ∧
        (∀ x ∈ B,
          η ≤ cfg.beta2 * x 1 + (1 - cfg.beta2) * (c * x 2) ^ 2 + ε ∧
          η ≤ cfg.beta2 * (quadAutonomousMap { cfg with eps := ε } c x 1) +
            (1 - cfg.beta2) * (c * (quadAutonomousMap { cfg with eps := ε } c x 2)) ^ 2 + ε) := by
  obtain ⟨ε₀, xStar, hε₀_pos, hxStar_cont, hxStar_zero, hxStar_prop⟩ :=
    exists_autonomous_twoCycle_curve hcfg hc hcycle hderiv
  rcases hcfg with ⟨hlr, hb1, hb1', hb2, hb2'⟩
  rcases hattr with ⟨W, r, hW_det, hr_lt, hr_rows⟩
  have hr_nonneg : 0 ≤ r := le_trans (Finset.sum_nonneg fun j _ ↦ abs_nonneg _) (hr_rows 0)
  let D := posScaleDiag cfg.lr c
  have hD_det : IsUnit D.det := det_posScaleDiag hlr hc
  let P := signDiag * (D * W)
  have hP_det : IsUnit P.det := by
    rw [Matrix.det_mul, Matrix.det_mul]
    exact det_signDiag.mul (hD_det.mul hW_det)
  have hPW_inv : (D * W)⁻¹ = W⁻¹ * D⁻¹ := by
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc W, Matrix.mul_nonsing_inv W hW_det,
      Matrix.one_mul, Matrix.mul_nonsing_inv D hD_det]
  have hDW_det : IsUnit (D * W).det := by
    rw [Matrix.det_mul]; exact hD_det.mul hW_det
  have hP_inv : P⁻¹ = W⁻¹ * D⁻¹ * signDiag := by
    refine Matrix.inv_eq_right_inv ?_
    calc
      (signDiag * (D * W)) * (W⁻¹ * D⁻¹ * signDiag)
        = signDiag * ((D * W) * (W⁻¹ * D⁻¹)) * signDiag := by simp only [Matrix.mul_assoc]
      _ = signDiag * ((D * W) * (D * W)⁻¹) * signDiag := by rw [hPW_inv]
      _ = signDiag * signDiag := by
          rw [Matrix.mul_nonsing_inv (D * W) hDW_det, Matrix.mul_one]
      _ = 1 := signDiag_mul_self
  have hP_conj :
      P⁻¹ * (Matrix.diagonal (![1, -1, 1] : Fin 3 → ℝ) *
        cycleJacobian cfg.lr cfg.beta1 cfg.beta2 c *
        Matrix.diagonal (![1, -1, 1] : Fin 3 → ℝ)) * P =
        W⁻¹ * reducedCycleJacobian cfg.beta1 cfg.beta2 * W := by
    have hS : Matrix.diagonal (![1, -1, 1] : Fin 3 → ℝ) = signDiag := rfl
    rw [hS, hP_inv]
    calc
      (W⁻¹ * D⁻¹ * signDiag) *
          (signDiag * cycleJacobian cfg.lr cfg.beta1 cfg.beta2 c * signDiag) *
          (signDiag * (D * W))
        = W⁻¹ * D⁻¹ * (signDiag * signDiag) * cycleJacobian cfg.lr cfg.beta1 cfg.beta2 c *
            (signDiag * signDiag) * D * W := by
          simp only [Matrix.mul_assoc]
      _ = W⁻¹ * (D⁻¹ * cycleJacobian cfg.lr cfg.beta1 cfg.beta2 c * D) * W := by
          rw [signDiag_mul_self, Matrix.mul_one, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
      _ = W⁻¹ * reducedCycleJacobian cfg.beta1 cfg.beta2 * W := by
          rw [cycleJacobian_conj_posScaleDiag hlr.ne' hc.ne' hb1'.ne (by linarith)]
  let L₀ : ℝ := (r + 1) / 2
  have hL₀_nonneg : 0 ≤ L₀ := by dsimp only [L₀]; linarith
  have hL₀_lt : L₀ < 1 := by dsimp only [L₀]; linarith
  have hr_lt_L₀ : r < L₀ := by dsimp only [L₀]; linarith
  have hv_pos : 0 < explicitCycleV cfg.lr cfg.beta1 c :=
    explicitCycleV_pos hlr hc hb1' (by linarith)
  let η : ℝ := explicitCycleV cfg.lr cfg.beta1 c / 2
  have hη_pos : 0 < η := half_pos hv_pos
  have hη_lt : η < explicitCycleV cfg.lr cfg.beta1 c := half_lt_self hv_pos
  have hP_rows : ∀ i : Fin 3,
      ∑ j : Fin 3, |(P⁻¹ * (Matrix.diagonal (![1, -1, 1] : Fin 3 → ℝ) *
        cycleJacobian cfg.lr cfg.beta1 cfg.beta2 c *
        Matrix.diagonal (![1, -1, 1] : Fin 3 → ℝ)) * P) i j| ≤ r := by
    intro i
    rw [hP_conj]
    exact hr_rows i
  obtain ⟨ε_a, δ_x, hε_a_pos, hδ_x_pos, hnbhd⟩ :=
    exists_contractive_nbhd ⟨hlr, hb1, hb1', hb2, hb2'⟩ hc hcycle hderiv hP_det
      hr_nonneg hr_lt_L₀ hP_rows hη_lt
  let x₁ := explicitCyclePt₁ cfg.lr cfg.beta1 c
  have hxStar_contAt : ContinuousAt xStar 0 :=
    hxStar_cont.continuousAt (Metric.ball_mem_nhds 0 hε₀_pos)
  have hev_xStar_close : ∀ᶠ ε in 𝓝 (0 : ℝ), ‖xStar ε - x₁‖ ≤ δ_x / 2 := by
    have hsub : ContinuousAt (fun ε : ℝ ↦ xStar ε - x₁) 0 := hxStar_contAt.sub continuousAt_const
    have h0 : ‖xStar 0 - x₁‖ < δ_x / 2 := by
      rw [hxStar_zero, sub_self, norm_zero]
      exact half_pos hδ_x_pos
    exact (continuous_norm.continuousAt.comp hsub).eventually (Iic_mem_nhds h0)
  obtain ⟨ε_b, hε_b_pos, hε_b⟩ := Metric.nhds_basis_ball.eventually_iff.mp hev_xStar_close
  let ε₁ : ℝ := min ε₀ (min ε_a ε_b)
  have hε₁_pos : 0 < ε₁ := lt_min hε₀_pos (lt_min hε_a_pos hε_b_pos)
  let eP := matrixCLE P hP_det
  let δ : ℝ := (δ_x / 2) / (‖eP.toContinuousLinearMap‖ + 1)
  have hden_pos : 0 < ‖eP.toContinuousLinearMap‖ + 1 := by
    linarith [norm_nonneg eP.toContinuousLinearMap]
  have hδ_pos : 0 < δ := div_pos (half_pos hδ_x_pos) hden_pos
  have hδ_bound : (‖eP.toContinuousLinearMap‖ + 1) * δ ≤ δ_x / 2 := by
    dsimp only [δ]
    rw [mul_div_cancel₀ _ hden_pos.ne']
  refine ⟨ε₁, xStar, P, δ, L₀, η, hε₁_pos, hP_det, hδ_pos, hL₀_nonneg, hL₀_lt, hη_pos, ?_,
    hxStar_zero, ?_⟩
  · exact hxStar_cont.mono (Metric.ball_subset_ball (min_le_left _ _))
  · intro ε hε
    have hε₀_lt : |ε| < ε₀ := lt_of_lt_of_le hε (min_le_left _ _)
    have hε_a_lt : |ε| < ε_a :=
      lt_of_lt_of_le hε (le_trans (min_le_right _ _) (min_le_left _ _))
    have hε_b_lt : |ε| < ε_b :=
      lt_of_lt_of_le hε (le_trans (min_le_right _ _) (min_le_right _ _))
    obtain ⟨hfix, hne_cycle, _, _⟩ := hxStar_prop ε hε₀_lt
    have hxStar_dist : ‖xStar ε - x₁‖ ≤ δ_x / 2 :=
      hε_b (by simpa [Metric.mem_ball, Real.dist_eq] using hε_b_lt)
    obtain ⟨hmaps, hlip, hrad⟩ := contractive_ball_at_eps hP_det hδ_pos hL₀_nonneg hL₀_lt
      hδ_bound (fun hx ↦ hnbhd hε_a_lt hx) hxStar_dist hfix
    exact ⟨hfix, hne_cycle, hmaps, hlip, hrad⟩

end Papers.arxiv_2210_02070
