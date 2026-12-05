module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elvis Han Cui, "D-optimal Approximate
   Design for Binary Regression and Quantal Response in Toxicology Studies", arXiv:2209.13191
   (v1), https://arxiv.org/abs/2209.13191. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_13191.BinaryRegression
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Order.LocalExtr

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Tactic

/-!
# Two-Parameter Binary Regression and the WC Equation

Formalizes Section 2 (`sec:two_para_reg`, L246–312, L407–421) of Elvis Han Cui, *D-optimal
Approximate Design for Binary Regression and Quantal Response in Toxicology Studies*
(`arXiv:2209.13191v1`), under standard Lean axioms: balanced two-point designs, WC equation,
Lemma 2 (`symm_density_reflect`, symmetry), WC reductions, and sensitivity criteria.

## Formalization Notes

In `OptimalDesign.tex` (`arXiv:2209.13191v1`), L261 and L304 omit the `1 / 4` prefactor carried from
L249, and L283 writes `\eta_1^*`, `2a - \eta_2^*` for `\eta_i^*`, `2a - \eta_{3-i}^*`. Theorems
here use `(1 / 4 : ℝ)` and corrected indices.
-/

public section
open PaperLib
open scoped BigOperators Matrix
namespace Papers.arxiv_2209_13191

/-! ### 1. Two-Parameter Regression and Balanced Two-Point Designs -/

section BalancedTwoPoint
/-- Linear predictor `η(x) = β₀ + β₁ * x` for two-parameter binary regression. -/
def twoParamEta (β₀ β₁ x : ℝ) : ℝ := β₀ + β₁ * x
theorem twoParamEta_def : twoParamEta = fun β₀ β₁ x ↦ β₀ + β₁ * x := by rfl
@[simp] theorem twoParamEta_apply (β₀ β₁ x : ℝ) : twoParamEta β₀ β₁ x = β₀ + β₁ * x := by rfl

/-- Inverse linear-predictor map `x(η) = (η - β₀) / β₁`. -/
noncomputable def twoParamX (β₀ β₁ η : ℝ) : ℝ := (η - β₀) / β₁
theorem twoParamX_def : twoParamX = fun β₀ β₁ η ↦ (η - β₀) / β₁ := by rfl
@[simp] theorem twoParamX_apply (β₀ β₁ η : ℝ) : twoParamX β₀ β₁ η = (η - β₀) / β₁ := by rfl

theorem twoParamEta_twoParamX {β₀ β₁ η : ℝ} (hβ₁ : β₁ ≠ 0) :
    twoParamEta β₀ β₁ (twoParamX β₀ β₁ η) = η := by simp; field_simp [hβ₁]; ring
theorem twoParamX_twoParamEta {β₀ β₁ x : ℝ} (hβ₁ : β₁ ≠ 0) :
    twoParamX β₀ β₁ (twoParamEta β₀ β₁ x) = x := by simp; field_simp [hβ₁]
theorem twoParamX_sub_twoParamX (β₀ β₁ η₁ η₂ : ℝ) :
    twoParamX β₀ β₁ η₁ - twoParamX β₀ β₁ η₂ = (η₁ - η₂) / β₁ := by simp; ring

/-- Regression vector `![1, x]` for two-parameter binary regression with intercept and slope. -/
def twoParamRegVec (x : ℝ) : Fin 2 → ℝ := ![1, x]
theorem twoParamRegVec_def : twoParamRegVec = fun x ↦ ![1, x] := by rfl
@[simp] theorem twoParamRegVec_apply (x : ℝ) : twoParamRegVec x = ![1, x] := by rfl

/-- Equally weighted two-point design assigning weight `1 / 2` to `x₁` and `x₂`. -/
noncomputable def balancedTwoPointDesign (x₁ x₂ : ℝ) : ProbabilityTheory.DiscreteDesign ℝ :=
  ProbabilityTheory.DiscreteDesign.mix (ProbabilityTheory.DiscreteDesign.dirac x₁)
    (ProbabilityTheory.DiscreteDesign.dirac x₂)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)

theorem balancedTwoPointDesign_def :
    balancedTwoPointDesign = fun x₁ x₂ ↦
      ProbabilityTheory.DiscreteDesign.mix (ProbabilityTheory.DiscreteDesign.dirac x₁)
        (ProbabilityTheory.DiscreteDesign.dirac x₂)
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1) := by rfl

@[simp] theorem balancedTwoPointDesign_apply (x₁ x₂ z : ℝ) :
    balancedTwoPointDesign x₁ x₂ z =
      (1 / 2 : ℝ) * @ite ℝ (x₁ = z) (Classical.propDecidable _) 1 0 +
        (1 / 2 : ℝ) * @ite ℝ (x₂ = z) (Classical.propDecidable _) 1 0 := by
  simp only [balancedTwoPointDesign, ProbabilityTheory.DiscreteDesign.mix_apply,
    ProbabilityTheory.DiscreteDesign.dirac_apply]; ring

theorem balancedTwoPointDesign_comm (x₁ x₂ : ℝ) :
    balancedTwoPointDesign x₁ x₂ = balancedTwoPointDesign x₂ x₁ :=
  DFunLike.ext _ _ fun z ↦ by simp only [balancedTwoPointDesign_apply]; ring

theorem balancedTwoPointDesign_eq_iff (a b c d : ℝ) :
    balancedTwoPointDesign a b = balancedTwoPointDesign c d ↔
      (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.elim (fun ⟨rfl, rfl⟩ ↦ rfl)
    fun ⟨rfl, rfl⟩ ↦ balancedTwoPointDesign_comm _ _⟩
  have ha := DFunLike.congr_fun h a; have hb := DFunLike.congr_fun h b
  by_cases hab : a = b
  · subst hab; by_cases hac : c = a <;> by_cases had : d = a
    · exact Or.inl ⟨hac.symm, had.symm⟩
    all_goals simp [hac, had] at ha
  · have hacd : c = a ∨ d = a := by
      by_contra hn; push Not at hn; simp [hn.1, hn.2, Ne.symm hab] at ha
    have hbcd : c = b ∨ d = b := by
      by_contra hn; push Not at hn; simp [hn.1, hn.2, hab] at hb
    rcases hacd with rfl | rfl <;> rcases hbcd with h' | h' <;> simp_all

private lemma binaryInfoMatrix_balancedTwoPoint_max (w : ℝ → ℝ) (x₁ x₂ : ℝ) :
    binaryInfoMatrix w twoParamRegVec (balancedTwoPointDesign x₁ x₂) =
      (1 / 2 : ℝ) • Matrix.of
        ![![max (w x₁) 0 + max (w x₂) 0, max (w x₁) 0 * x₁ + max (w x₂) 0 * x₂],
          ![max (w x₁) 0 * x₁ + max (w x₂) 0 * x₂,
            max (w x₁) 0 * x₁ ^ 2 + max (w x₂) 0 * x₂ ^ 2]] := by
  have helem (x : ℝ) : ProbabilityTheory.elemInfoMatrix (binaryRegressor w twoParamRegVec x) =
      max (w x) 0 • ProbabilityTheory.elemInfoMatrix (twoParamRegVec x) := by
    rw [binaryRegressor_apply, ProbabilityTheory.elemInfoMatrix_smul]
    by_cases hw : 0 ≤ w x
    · rw [Real.sq_sqrt hw, max_eq_left hw]
    · rw [Real.sqrt_eq_zero_of_nonpos (le_of_not_ge hw), zero_pow two_ne_zero,
        max_eq_right (le_of_not_ge hw)]
  rw [binaryInfoMatrix_apply, balancedTwoPointDesign, ProbabilityTheory.infoMatrix_mix,
    ProbabilityTheory.infoMatrix_dirac, ProbabilityTheory.infoMatrix_dirac, helem, helem]; norm_num
  ext i j; fin_cases i <;> fin_cases j <;> simp [ProbabilityTheory.elemInfoMatrix_apply] <;> ring

/-- Explicit `2 × 2` matrix formula for the balanced two-point Fisher information matrix
when `0 ≤ w x₁` and `0 ≤ w x₂`. -/
theorem binaryInfoMatrix_balancedTwoPoint {w : ℝ → ℝ} {x₁ x₂ : ℝ}
    (hw₁ : 0 ≤ w x₁) (hw₂ : 0 ≤ w x₂) :
    binaryInfoMatrix w twoParamRegVec (balancedTwoPointDesign x₁ x₂) =
      (1 / 2 : ℝ) • Matrix.of
        ![![w x₁ + w x₂, w x₁ * x₁ + w x₂ * x₂],
          ![w x₁ * x₁ + w x₂ * x₂, w x₁ * x₁ ^ 2 + w x₂ * x₂ ^ 2]] := by
  rw [binaryInfoMatrix_balancedTwoPoint_max, max_eq_left hw₁, max_eq_left hw₂]

private lemma det_binaryInfoMatrix_balancedTwoPoint_max (w : ℝ → ℝ) (x₁ x₂ : ℝ) :
    (binaryInfoMatrix w twoParamRegVec (balancedTwoPointDesign x₁ x₂)).det =
      (1 / 4 : ℝ) * max (w x₁) 0 * max (w x₂) 0 * (x₁ - x₂) ^ 2 := by
  rw [binaryInfoMatrix_balancedTwoPoint_max, Matrix.det_smul, Fintype.card_fin, Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; ring

/-- Determinant of the balanced two-point Fisher information matrix in covariates `(x₁, x₂)`. -/
theorem det_binaryInfoMatrix_balancedTwoPoint {w : ℝ → ℝ} {x₁ x₂ : ℝ}
    (hw₁ : 0 ≤ w x₁) (hw₂ : 0 ≤ w x₂) :
    (binaryInfoMatrix w twoParamRegVec (balancedTwoPointDesign x₁ x₂)).det =
      (1 / 4 : ℝ) * w x₁ * w x₂ * (x₁ - x₂) ^ 2 := by
  rw [det_binaryInfoMatrix_balancedTwoPoint_max, max_eq_left hw₁, max_eq_left hw₂]

/-- Determinant of the balanced two-point Fisher information matrix in linear predictors
`(η₁, η₂)` with `ηᵢ = β₀ + β₁ xᵢ` (`β₁ ≠ 0`). -/
theorem det_binaryInfoMatrix_balancedTwoPoint_eta {f F : ℝ → ℝ} {β₀ β₁ η₁ η₂ : ℝ}
    (hβ₁ : β₁ ≠ 0) (hF₁0 : 0 ≤ F η₁) (hF₁1 : F η₁ ≤ 1)
    (hF₂0 : 0 ≤ F η₂) (hF₂1 : F η₂ ≤ 1) :
    (binaryInfoMatrix (fun x ↦ fisherWeight f F (twoParamEta β₀ β₁ x)) twoParamRegVec
        (balancedTwoPointDesign (twoParamX β₀ β₁ η₁) (twoParamX β₀ β₁ η₂))).det =
      (1 / 4 : ℝ) * fisherWeight f F η₁ * fisherWeight f F η₂ * ((η₁ - η₂) / β₁) ^ 2 := by
  rw [det_binaryInfoMatrix_balancedTwoPoint (w := fun x ↦ fisherWeight f F (twoParamEta β₀ β₁ x))
    (by rw [twoParamEta_twoParamX hβ₁]; exact fisherWeight_nonneg f F hF₁0 hF₁1)
    (by rw [twoParamEta_twoParamX hβ₁]; exact fisherWeight_nonneg f F hF₂0 hF₂1),
    twoParamEta_twoParamX hβ₁, twoParamEta_twoParamX hβ₁, twoParamX_sub_twoParamX]
end BalancedTwoPoint

/-! ### 2. WC Weight and WC Equation (`eq:WC`) -/

section WCEquation
/-- The Wong–Cui weight `W(η) = 2 f'(η) / f(η) - f(η) / F(η) + f(η) / S(η)`. -/
noncomputable def wcWeight (f f' F S : ℝ → ℝ) (η : ℝ) : ℝ :=
  2 * f' η / f η - f η / F η + f η / S η
theorem wcWeight_def :
    wcWeight = fun f f' F S η ↦ 2 * f' η / f η - f η / F η + f η / S η := by rfl
@[simp] theorem wcWeight_apply (f f' F S : ℝ → ℝ) (η : ℝ) :
    wcWeight f f' F S η = 2 * f' η / f η - f η / F η + f η / S η := by rfl

/-- The two-parameter WC equation `W(η₁) + 2 / (η₁ - η₂) = 0` (`eq:WC`). -/
def wcEquation (f f' F S : ℝ → ℝ) (η₁ η₂ : ℝ) : Prop :=
  wcWeight f f' F S η₁ + 2 / (η₁ - η₂) = 0
theorem wcEquation_def :
    wcEquation = fun f f' F S η₁ η₂ ↦ wcWeight f f' F S η₁ + 2 / (η₁ - η₂) = 0 := by rfl
@[simp] theorem wcEquation_iff (f f' F S : ℝ → ℝ) (η₁ η₂ : ℝ) :
    wcEquation f f' F S η₁ η₂ ↔ wcWeight f f' F S η₁ + 2 / (η₁ - η₂) = 0 := by rfl

private lemma hasDerivAt_sq_fun {g : ℝ → ℝ} {g' x : ℝ} (hg : HasDerivAt g g' x) :
    HasDerivAt (fun s ↦ (g s) ^ 2) (2 * g x * g') x :=
  ((hg.fun_mul hg).congr_deriv (by ring)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun s ↦ sq (g s))

private lemma hasDerivAt_fisherWeight {F f f' : ℝ → ℝ} {η : ℝ}
    (hF : HasDerivAt F (f η) η) (hf : HasDerivAt f (f' η) η) (hF0 : 0 < F η) (hF1 : F η < 1) :
    HasDerivAt (fun s ↦ fisherWeight f F s)
      ((2 * f η * f' η * (F η * (1 - F η)) -
        (f η) ^ 2 * (f η * (1 - F η) + F η * (-f η))) / (F η * (1 - F η)) ^ 2) η := by
  simpa only [fisherWeight_apply] using (hasDerivAt_sq_fun hf).fun_div
    (hF.fun_mul (((hasDerivAt_const η (1 : ℝ)).fun_sub hF).congr_deriv (by ring)))
    (mul_pos hF0 (sub_pos.mpr hF1)).ne'

/-- Derivative of `log det M` with respect to `η₁` at `F η₁, F η₂ ∈ (0, 1)` equals the
left-hand side of the WC equation `wcWeight f f' F S η₁ + 2 / (η₁ - η₂)`. -/
theorem hasDerivAt_log_twoParamDet {F f f' S : ℝ → ℝ} {η₁ η₂ β₁ : ℝ}
    (hF : HasDerivAt F (f η₁) η₁) (hf : HasDerivAt f (f' η₁) η₁) (hS : S η₁ = 1 - F η₁)
    (hf1 : 0 < f η₁) (hF10 : 0 < F η₁) (hF11 : F η₁ < 1)
    (hf2 : 0 < f η₂) (hF20 : 0 < F η₂) (hF21 : F η₂ < 1) (hη : η₁ ≠ η₂) (hβ₁ : β₁ ≠ 0) :
    HasDerivAt (fun s ↦ Real.log
      ((1 / 4 : ℝ) * fisherWeight f F s * fisherWeight f F η₂ * ((s - η₂) / β₁) ^ 2))
      (wcWeight f f' F S η₁ + 2 / (η₁ - η₂)) η₁ := by
  have hw2 := fisherWeight_pos hf2.ne' ⟨hF20, hF21⟩
  have h_lin : HasDerivAt (fun s ↦ (s - η₂) / β₁) (1 / β₁) η₁ :=
    (((hasDerivAt_id η₁ : HasDerivAt (fun s : ℝ ↦ s) 1 η₁).fun_sub
      (hasDerivAt_const η₁ η₂)).fun_div (hasDerivAt_const η₁ β₁) hβ₁).congr_deriv
      (by field_simp [hβ₁]; ring)
  have hval : 0 < (1 / 4 : ℝ) * fisherWeight f F η₁ * fisherWeight f F η₂ *
      ((η₁ - η₂) / β₁) ^ 2 :=
    mul_pos (mul_pos (mul_pos (by norm_num) (fisherWeight_pos hf1.ne' ⟨hF10, hF11⟩)) hw2)
      (sq_pos_of_ne_zero (div_ne_zero (sub_ne_zero.mpr hη) hβ₁))
  refine (((((hasDerivAt_fisherWeight hF hf hF10 hF11).const_mul (1 / 4 : ℝ)).fun_mul
    (hasDerivAt_const η₁ (fisherWeight f F η₂))).fun_mul
    (hasDerivAt_sq_fun h_lin)).log hval.ne').congr_deriv ?_
  rw [wcWeight_apply, hS, fisherWeight_apply, fisherWeight_apply]
  field_simp [hf1.ne', hF10.ne', (sub_pos.mpr hF11).ne', hw2.ne', sub_ne_zero.mpr hη, hβ₁]; ring

/-- Vanishing of the derivative of `log det M` in `η₁` is equivalent to `wcEquation`. -/
theorem deriv_log_twoParamDet_eq_zero_iff {F f f' S : ℝ → ℝ} {η₁ η₂ β₁ : ℝ}
    (hF : HasDerivAt F (f η₁) η₁) (hf : HasDerivAt f (f' η₁) η₁) (hS : S η₁ = 1 - F η₁)
    (hf1 : 0 < f η₁) (hF10 : 0 < F η₁) (hF11 : F η₁ < 1)
    (hf2 : 0 < f η₂) (hF20 : 0 < F η₂) (hF21 : F η₂ < 1) (hη : η₁ ≠ η₂) (hβ₁ : β₁ ≠ 0) :
    deriv (fun s ↦ Real.log
      ((1 / 4 : ℝ) * fisherWeight f F s * fisherWeight f F η₂ * ((s - η₂) / β₁) ^ 2)) η₁ = 0 ↔
      wcEquation f f' F S η₁ η₂ := by
  rw [(hasDerivAt_log_twoParamDet hF hf hS hf1 hF10 hF11 hf2 hF20 hF21 hη hβ₁).deriv,
    wcEquation_iff]

/-- Any interior local maximizer `(η₁*, η₂*)` of the two-point determinant satisfies the system of
two WC equations `wcEquation f f' F S η₁* η₂* ∧ wcEquation f f' F S η₂* η₁*`. -/
theorem isLocalMax_implies_wcEquation {F f f' S : ℝ → ℝ} {β₀ β₁ η₁_star η₂_star : ℝ}
    (hF1 : HasDerivAt F (f η₁_star) η₁_star) (hf1 : HasDerivAt f (f' η₁_star) η₁_star)
    (hS1 : S η₁_star = 1 - F η₁_star) (hf1_pos : 0 < f η₁_star)
    (hF10 : 0 < F η₁_star) (hF11 : F η₁_star < 1)
    (hF2 : HasDerivAt F (f η₂_star) η₂_star) (hf2 : HasDerivAt f (f' η₂_star) η₂_star)
    (hS2 : S η₂_star = 1 - F η₂_star) (hf2_pos : 0 < f η₂_star)
    (hF20 : 0 < F η₂_star) (hF21 : F η₂_star < 1) (hη : η₁_star ≠ η₂_star) (hβ₁ : β₁ ≠ 0)
    (hmax : IsLocalMax (fun p : ℝ × ℝ ↦
      (binaryInfoMatrix (fun x ↦ fisherWeight f F (twoParamEta β₀ β₁ x)) twoParamRegVec
        (balancedTwoPointDesign (twoParamX β₀ β₁ p.1) (twoParamX β₀ β₁ p.2))).det)
      (η₁_star, η₂_star)) :
    wcEquation f f' F S η₁_star η₂_star ∧ wcEquation f f' F S η₂_star η₁_star := by
  let detObj : ℝ × ℝ → ℝ := fun p ↦
    (binaryInfoMatrix (fun x ↦ fisherWeight f F (twoParamEta β₀ β₁ x)) twoParamRegVec
      (balancedTwoPointDesign (twoParamX β₀ β₁ p.1) (twoParamX β₀ β₁ p.2))).det
  have hslice : ∀ {a b : ℝ}, HasDerivAt F (f a) a → HasDerivAt f (f' a) a → S a = 1 - F a →
      0 < f a → 0 < F a → F a < 1 → 0 < f b → 0 < F b → F b < 1 → a ≠ b →
      (∀ᶠ s in nhds a, detObj (s, b) ≤ detObj (a, b)) → wcEquation f f' F S a b := by
    intro a b hFa hfa hSa hfa0 ha0 ha1 hfb0 hb0 hb1 hab hs_max
    have hp : 0 < (1 / 4 : ℝ) * fisherWeight f F a * fisherWeight f F b * ((a - b) / β₁) ^ 2 :=
      mul_pos (mul_pos (mul_pos (by norm_num) (fisherWeight_pos hfa0.ne' ⟨ha0, ha1⟩))
        (fisherWeight_pos hfb0.ne' ⟨hb0, hb1⟩))
        (sq_pos_of_ne_zero (div_ne_zero (sub_ne_zero.mpr hab) hβ₁))
    have hc : ContinuousAt (fun s ↦ (1 / 4 : ℝ) * fisherWeight f F s * fisherWeight f F b *
        ((s - b) / β₁) ^ 2) a :=
      ((continuousAt_const.mul (hasDerivAt_fisherWeight hFa hfa ha0 ha1).continuousAt).mul
        continuousAt_const).mul (((continuousAt_id.sub continuousAt_const).div_const β₁).pow 2)
    have hlog_max : IsLocalMax (fun s ↦ Real.log ((1 / 4 : ℝ) * fisherWeight f F s *
        fisherWeight f F b * ((s - b) / β₁) ^ 2)) a := by
      filter_upwards [hs_max, hFa.continuousAt.eventually (Ioi_mem_nhds ha0),
        hFa.continuousAt.eventually (Iio_mem_nhds ha1), hc.eventually (Ioi_mem_nhds hp)]
        with s hs h0 h1 hpos
      refine Real.log_le_log hpos ?_
      simpa only [← det_binaryInfoMatrix_balancedTwoPoint_eta (f := f) (F := F) (β₀ := β₀)
        hβ₁ h0.le h1.le hb0.le hb1.le, ← det_binaryInfoMatrix_balancedTwoPoint_eta (f := f)
        (F := F) (β₀ := β₀) hβ₁ ha0.le ha1.le hb0.le hb1.le] using hs
    exact (wcEquation_iff _ _ _ _ _ _).mpr (hlog_max.hasDerivAt_eq_zero
      (hasDerivAt_log_twoParamDet hFa hfa hSa hfa0 ha0 ha1 hfb0 hb0 hb1 hab hβ₁))
  refine ⟨hslice hF1 hf1 hS1 hf1_pos hF10 hF11 hf2_pos hF20 hF21 hη (hmax.comp_of_tendsto
      (g := fun s ↦ (s, η₂_star)) (continuousAt_id.prodMk continuousAt_const)),
    hslice hF2 hf2 hS2 hf2_pos hF20 hF21 hf1_pos hF10 hF11 hη.symm ?_⟩
  filter_upwards [hmax.comp_of_tendsto (g := fun t ↦ (η₁_star, t))
    (continuousAt_const.prodMk continuousAt_id)] with t ht
  dsimp only [Function.comp_apply] at ht; simpa only [detObj, balancedTwoPointDesign_comm] using ht

/-- Derivative of `log det M` with respect to covariate `x₁` for a differentiable predictor `η`
with `HasDerivAt η η'₁ x₁` (`x₁ ≠ x₂`). -/
theorem hasDerivAt_log_twoParamDet_nonlinear {F f f' S η : ℝ → ℝ} {x₁ x₂ η'₁ : ℝ}
    (hη : HasDerivAt η η'₁ x₁) (hF : HasDerivAt F (f (η x₁)) (η x₁))
    (hf : HasDerivAt f (f' (η x₁)) (η x₁)) (hS : S (η x₁) = 1 - F (η x₁))
    (hf1 : 0 < f (η x₁)) (hF10 : 0 < F (η x₁)) (hF11 : F (η x₁) < 1)
    (hf2 : 0 < f (η x₂)) (hF20 : 0 < F (η x₂)) (hF21 : F (η x₂) < 1) (hx : x₁ ≠ x₂) :
    HasDerivAt (fun s ↦ Real.log
      ((1 / 4 : ℝ) * fisherWeight f F (η s) * fisherWeight f F (η x₂) * (s - x₂) ^ 2))
      (wcWeight f f' F S (η x₁) * η'₁ + 2 / (x₁ - x₂)) x₁ := by
  have hw2 := fisherWeight_pos hf2.ne' ⟨hF20, hF21⟩
  have hfw := (hasDerivAt_fisherWeight hF hf hF10 hF11).comp x₁ hη
  have h_lin : HasDerivAt (fun s ↦ s - x₂) 1 x₁ :=
    ((hasDerivAt_id x₁).fun_sub (hasDerivAt_const x₁ x₂)).congr_deriv (by ring)
  have hval : 0 < (1 / 4 : ℝ) * fisherWeight f F (η x₁) * fisherWeight f F (η x₂) *
      (x₁ - x₂) ^ 2 :=
    mul_pos (mul_pos (mul_pos (by norm_num) (fisherWeight_pos hf1.ne' ⟨hF10, hF11⟩)) hw2)
      (sq_pos_of_ne_zero (sub_ne_zero.mpr hx))
  refine ((((hfw.const_mul (1 / 4 : ℝ)).fun_mul
    (hasDerivAt_const x₁ (fisherWeight f F (η x₂)))).fun_mul
    (hasDerivAt_sq_fun h_lin)).log hval.ne').congr_deriv ?_
  dsimp only [Function.comp_apply]
  rw [wcWeight_apply, hS, fisherWeight_apply, fisherWeight_apply]
  field_simp [hf1.ne', hF10.ne', (sub_pos.mpr hF11).ne', hw2.ne', sub_ne_zero.mpr hx]; ring

/-- Any interior local maximizer `(x₁*, x₂*)` of the two-point determinant for a differentiable
nonlinear predictor `η` satisfies `W(η(xᵢ*)) η'(xᵢ*) + 2 / (xᵢ* - x_{3-i}*) = 0`. -/
theorem isLocalMax_implies_nonlinear_wcEquation {F f f' S η : ℝ → ℝ}
    {x₁_star x₂_star η'₁ η'₂ : ℝ}
    (hη1 : HasDerivAt η η'₁ x₁_star) (hη2 : HasDerivAt η η'₂ x₂_star)
    (hF1 : HasDerivAt F (f (η x₁_star)) (η x₁_star))
    (hf1 : HasDerivAt f (f' (η x₁_star)) (η x₁_star)) (hS1 : S (η x₁_star) = 1 - F (η x₁_star))
    (hf1_pos : 0 < f (η x₁_star)) (hF10 : 0 < F (η x₁_star)) (hF11 : F (η x₁_star) < 1)
    (hF2 : HasDerivAt F (f (η x₂_star)) (η x₂_star))
    (hf2 : HasDerivAt f (f' (η x₂_star)) (η x₂_star)) (hS2 : S (η x₂_star) = 1 - F (η x₂_star))
    (hf2_pos : 0 < f (η x₂_star)) (hF20 : 0 < F (η x₂_star)) (hF21 : F (η x₂_star) < 1)
    (hx : x₁_star ≠ x₂_star)
    (hmax : IsLocalMax (fun p : ℝ × ℝ ↦
      (binaryInfoMatrix (fun x ↦ fisherWeight f F (η x)) twoParamRegVec
        (balancedTwoPointDesign p.1 p.2)).det)
      (x₁_star, x₂_star)) :
    wcWeight f f' F S (η x₁_star) * η'₁ + 2 / (x₁_star - x₂_star) = 0 ∧
      wcWeight f f' F S (η x₂_star) * η'₂ + 2 / (x₂_star - x₁_star) = 0 := by
  let detObj : ℝ × ℝ → ℝ := fun p ↦
    (binaryInfoMatrix (fun x ↦ fisherWeight f F (η x)) twoParamRegVec
      (balancedTwoPointDesign p.1 p.2)).det
  have hslice : ∀ {a b η'a : ℝ}, HasDerivAt η η'a a →
      HasDerivAt F (f (η a)) (η a) → HasDerivAt f (f' (η a)) (η a) → S (η a) = 1 - F (η a) →
      0 < f (η a) → 0 < F (η a) → F (η a) < 1 →
      0 < f (η b) → 0 < F (η b) → F (η b) < 1 → a ≠ b →
      (∀ᶠ s in nhds a, detObj (s, b) ≤ detObj (a, b)) →
      wcWeight f f' F S (η a) * η'a + 2 / (a - b) = 0 := by
    intro a b η'a hηa hFa hfa hSa hfa0 ha0 ha1 hfb0 hb0 hb1 hab hs_max
    have hp : 0 < (1 / 4 : ℝ) * fisherWeight f F (η a) * fisherWeight f F (η b) * (a - b) ^ 2 :=
      mul_pos (mul_pos (mul_pos (by norm_num) (fisherWeight_pos hfa0.ne' ⟨ha0, ha1⟩))
        (fisherWeight_pos hfb0.ne' ⟨hb0, hb1⟩)) (sq_pos_of_ne_zero (sub_ne_zero.mpr hab))
    have hcF : ContinuousAt (fun s ↦ F (η s)) a :=
      hFa.continuousAt.comp hηa.continuousAt
    have hcw : ContinuousAt (fun s ↦ fisherWeight f F (η s)) a :=
      (hasDerivAt_fisherWeight hFa hfa ha0 ha1).continuousAt.comp hηa.continuousAt
    have hc : ContinuousAt (fun s ↦ (1 / 4 : ℝ) * fisherWeight f F (η s) *
        fisherWeight f F (η b) * (s - b) ^ 2) a :=
      ((continuousAt_const.mul hcw).mul continuousAt_const).mul
        ((continuousAt_id.sub continuousAt_const).pow 2)
    have hlog_max : IsLocalMax (fun s ↦ Real.log ((1 / 4 : ℝ) * fisherWeight f F (η s) *
        fisherWeight f F (η b) * (s - b) ^ 2)) a := by
      filter_upwards [hs_max, hcF.eventually (Ioi_mem_nhds ha0),
        hcF.eventually (Iio_mem_nhds ha1), hc.eventually (Ioi_mem_nhds hp)]
        with s hs h0 h1 hpos
      refine Real.log_le_log hpos ?_
      dsimp only [detObj] at hs
      have hws : 0 ≤ fisherWeight f F (η s) := fisherWeight_nonneg f F h0.le h1.le
      have hwa : 0 ≤ fisherWeight f F (η a) := fisherWeight_nonneg f F ha0.le ha1.le
      have hwb : 0 ≤ fisherWeight f F (η b) := fisherWeight_nonneg f F hb0.le hb1.le
      rw [det_binaryInfoMatrix_balancedTwoPoint (w := fun x ↦ fisherWeight f F (η x)) hws hwb,
        det_binaryInfoMatrix_balancedTwoPoint (w := fun x ↦ fisherWeight f F (η x)) hwa hwb] at hs
      exact hs
    exact hlog_max.hasDerivAt_eq_zero
      (hasDerivAt_log_twoParamDet_nonlinear hηa hFa hfa hSa hfa0 ha0 ha1 hfb0 hb0 hb1 hab)
  refine ⟨hslice hη1 hF1 hf1 hS1 hf1_pos hF10 hF11 hf2_pos hF20 hF21 hx
      (hmax.comp_of_tendsto (g := fun s ↦ (s, x₂_star))
        (continuousAt_id.prodMk continuousAt_const)),
    hslice hη2 hF2 hf2 hS2 hf2_pos hF20 hF21 hf1_pos hF10 hF11 hx.symm ?_⟩
  filter_upwards [hmax.comp_of_tendsto (g := fun t ↦ (x₁_star, t))
    (continuousAt_const.prodMk continuousAt_id)] with t ht
  dsimp only [Function.comp_apply] at ht; simpa only [detObj, balancedTwoPointDesign_comm] using ht
end WCEquation

/-! ### 3. Lemma 2: Symmetry of D-Optimal Designs -/

section SymmetryLemma
/-- Squared distance between design points is preserved under reflection `η ↦ 2 * a - η`. -/
theorem twoParamX_symm_sq_sub_eq (a β₀ β₁ η₁_star η₂_star : ℝ) :
    (twoParamX β₀ β₁ η₁_star - twoParamX β₀ β₁ η₂_star) ^ 2 =
      (twoParamX β₀ β₁ (2 * a - η₂_star) - twoParamX β₀ β₁ (2 * a - η₁_star)) ^ 2 := by
  simp only [twoParamX_sub_twoParamX]; ring

/-- Symmetry `∀ s, f (a + s) = f (a - s)` implies `f (2 * a - η) = f η`. -/
theorem symm_density_reflect {f : ℝ → ℝ} {a : ℝ} (hf_symm : ∀ s, f (a + s) = f (a - s)) (η : ℝ) :
    f (2 * a - η) = f η := by
  simpa [show a + (a - η) = 2 * a - η by ring, show a - (a - η) = η by ring] using hf_symm (a - η)

/-- For a symmetric integrable density integrating to `1` around `a`, the CDF and survival
function exchange under reflection: `F η = S (2 * a - η)` and `S η = F (2 * a - η)`. -/
theorem symm_cdf_reflect {f F S : ℝ → ℝ} {a : ℝ}
    (hf_int : MeasureTheory.Integrable f MeasureTheory.volume)
    (hf_tot : ∫ s, f s = 1) (hf_symm : ∀ s, f (a + s) = f (a - s))
    (hF : ∀ η, F η = ∫ s in Set.Iic η, f s) (hS : ∀ η, S η = 1 - F η) (η : ℝ) :
    F η = S (2 * a - η) ∧ S η = F (2 * a - η) := by
  have hmain : ∀ t : ℝ, F t = S (2 * a - t) := fun t ↦ by
    have hcomp : (∫ s in Set.Iic (2 * a - t), f s) + (∫ s in Set.Ioi (2 * a - t), f s) = 1 := by
      simpa [Set.compl_Iic, hf_tot] using MeasureTheory.integral_add_compl
        (measurableSet_Iic : MeasurableSet (Set.Iic (2 * a - t))) hf_int
    have hpre : (fun s : ℝ ↦ 2 * a - s) ⁻¹' Set.Ici (2 * a - t) = Set.Iic t := Set.ext fun s ↦ by
      simp only [Set.mem_preimage, Set.mem_Ici, Set.mem_Iic, sub_le_sub_iff_left]
    have hemb : ∫ s in (fun s : ℝ ↦ 2 * a - s) ⁻¹' Set.Ici (2 * a - t), f (2 * a - s) =
        ∫ s in Set.Ici (2 * a - t), f s :=
      (MeasureTheory.Measure.measurePreserving_sub_left MeasureTheory.volume
        (2 * a)).setIntegral_preimage_emb (Homeomorph.subLeft (2 * a)).measurableEmbedding
        f (Set.Ici (2 * a - t))
    rw [hF, show S (2 * a - t) = ∫ s in Set.Ioi (2 * a - t), f s by rw [hS, hF]; linarith,
      ← MeasureTheory.integral_Ici_eq_integral_Ioi, ← hemb, hpre]
    exact MeasureTheory.setIntegral_congr_fun measurableSet_Iic fun s _ ↦
      (symm_density_reflect hf_symm s).symm
  exact ⟨hmain η, by rw [hS, hmain η, hS]; ring⟩

/-- **Lemma 2** (`OptimalDesign.tex` L268–298): for a symmetric integrable density `f` around `a`,
the balanced two-point design `(x₁*, x₂*)` and its reflected design `(x₁', x₂')` have equal
Fisher information matrix determinants. -/
theorem det_binaryInfoMatrix_symm_reflect {f F S : ℝ → ℝ} {a β₀ β₁ η₁_star η₂_star : ℝ}
    (hf_int : MeasureTheory.Integrable f MeasureTheory.volume)
    (hf_tot : ∫ s, f s = 1) (hf_symm : ∀ s, f (a + s) = f (a - s))
    (hF : ∀ η, F η = ∫ s in Set.Iic η, f s) (hS : ∀ η, S η = 1 - F η) (hβ₁ : β₁ ≠ 0) :
    let η₁' := 2 * a - η₂_star; let η₂' := 2 * a - η₁_star
    (binaryInfoMatrix (fun x ↦ fisherWeight f F (twoParamEta β₀ β₁ x)) twoParamRegVec
        (balancedTwoPointDesign (twoParamX β₀ β₁ η₁_star) (twoParamX β₀ β₁ η₂_star))).det =
      (binaryInfoMatrix (fun x ↦ fisherWeight f F (twoParamEta β₀ β₁ x)) twoParamRegVec
        (balancedTwoPointDesign (twoParamX β₀ β₁ η₁') (twoParamX β₀ β₁ η₂'))).det := by
  intro η₁' η₂'
  have hw_reflect (η : ℝ) : fisherWeight f F η = fisherWeight f F (2 * a - η) := by
    obtain ⟨hFη, hSη⟩ := symm_cdf_reflect hf_int hf_tot hf_symm hF hS η
    simp only [fisherWeight_apply]
    rw [symm_density_reflect hf_symm η, ← hS η, hSη, ← hS (2 * a - η), ← hFη, mul_comm]
  rw [det_binaryInfoMatrix_balancedTwoPoint_max, det_binaryInfoMatrix_balancedTwoPoint_max]
  simp only [twoParamEta_twoParamX hβ₁]
  rw [hw_reflect η₁_star, hw_reflect η₂_star,
    twoParamX_symm_sq_sub_eq a β₀ β₁ η₁_star η₂_star]; ring

/-- Non-uniqueness of maximizers (`OptimalDesign.tex` L266): if `η₁* + η₂* ≠ 2 * a` and `β₁ ≠ 0`,
then the reflected balanced two-point design is distinct from the original design. -/
theorem balancedTwoPointDesign_symm_ne {a β₀ β₁ η₁_star η₂_star : ℝ}
    (hβ₁ : β₁ ≠ 0) (hne : η₁_star + η₂_star ≠ 2 * a) :
    balancedTwoPointDesign (twoParamX β₀ β₁ η₁_star) (twoParamX β₀ β₁ η₂_star) ≠
      balancedTwoPointDesign
        (twoParamX β₀ β₁ (2 * a - η₂_star)) (twoParamX β₀ β₁ (2 * a - η₁_star)) := by
  intro heq
  rcases (balancedTwoPointDesign_eq_iff _ _ _ _).mp heq with ⟨h1, _⟩ | ⟨h1, h2⟩
  · have h1' := congrArg (twoParamEta β₀ β₁) h1
    rw [twoParamEta_twoParamX hβ₁, twoParamEta_twoParamX hβ₁] at h1'; exact hne (by linarith)
  · have h1' := congrArg (twoParamEta β₀ β₁) h1; have h2' := congrArg (twoParamEta β₀ β₁) h2
    rw [twoParamEta_twoParamX hβ₁, twoParamEta_twoParamX hβ₁] at h1' h2'; exact hne (by linarith)
end SymmetryLemma

/-! ### 4. Symmetric and Asymmetric WC Reductions -/

section WCReductions
/-- Symmetric specialization of `eq:WC` at `η₁ = η`, `η₂ = -η` (`η ≠ 0`): `W(η) + 1 / η = 0`. -/
theorem symmetric_wcEquation_iff (f f' F S : ℝ → ℝ) {η : ℝ} (hη : η ≠ 0) :
    wcEquation f f' F S η (-η) ↔ wcWeight f f' F S η + 1 / η = 0 := by
  rw [wcEquation_iff, show (2 : ℝ) / (η - -η) = 1 / η by field_simp [hη]; ring]

/-- Determinant of a symmetric balanced two-point design `(η, -η)` under a symmetric density
`f (-s) = f s` with `F (-s) = S s = 1 - F s`. -/
theorem det_binaryInfoMatrix_symmetricTwoPoint {f F S : ℝ → ℝ} {β₀ β₁ η : ℝ}
    (hf_symm : ∀ s, f (-s) = f s) (hF_symm : ∀ s, F (-s) = S s) (hS : ∀ s, S s = 1 - F s)
    (hF0 : 0 ≤ F η) (hF1 : F η ≤ 1) (hβ₁ : β₁ ≠ 0) :
    (binaryInfoMatrix (fun x ↦ fisherWeight f F (twoParamEta β₀ β₁ x)) twoParamRegVec
        (balancedTwoPointDesign (twoParamX β₀ β₁ η) (twoParamX β₀ β₁ (-η)))).det =
      (1 / 4 : ℝ) * (f η) ^ 4 / (F η ^ 2 * S η ^ 2) * (2 * η / β₁) ^ 2 := by
  rw [det_binaryInfoMatrix_balancedTwoPoint_eta hβ₁ hF0 hF1
    (by rw [hF_symm, hS]; linarith) (by rw [hF_symm, hS]; linarith)]
  have hw_neg : fisherWeight f F (-η) = fisherWeight f F η := by
    simp only [fisherWeight_apply]; rw [hf_symm η, hF_symm η, hS η]; ring
  rw [hw_neg, fisherWeight_apply, ← hS η, show η - -η = 2 * η by ring]; ring

/-- Derivative of the symmetric two-point log-determinant
`log ((1 / 4) * f(s)^4 / (F(s)^2 * S(s)^2) * (2 * s / β₁)^2)` equals `2 * (W(η) + 1 / η)`. -/
theorem hasDerivAt_log_symmetricTwoParamDet {F f f' S : ℝ → ℝ} {η β₁ : ℝ}
    (hF : HasDerivAt F (f η) η) (hf : HasDerivAt f (f' η) η) (hS : ∀ s, S s = 1 - F s)
    (hf_pos : 0 < f η) (hF0 : 0 < F η) (hF1 : F η < 1) (hη : η ≠ 0) (hβ₁ : β₁ ≠ 0) :
    HasDerivAt
      (fun s ↦ Real.log ((1 / 4 : ℝ) * (f s) ^ 4 / (F s ^ 2 * S s ^ 2) * (2 * s / β₁) ^ 2))
      (2 * (wcWeight f f' F S η + 1 / η)) η := by
  have hS_pos : 0 < S η := by rw [hS]; linarith
  have h_S : HasDerivAt S (-f η) η := (((hasDerivAt_const η (1 : ℝ)).fun_sub hF).congr_deriv
    (by ring)).congr_of_eventuallyEq (Filter.Eventually.of_forall hS)
  have hf4 : HasDerivAt (fun s ↦ (f s) ^ 4) (4 * (f η) ^ 3 * f' η) η :=
    (((hasDerivAt_sq_fun hf).fun_mul (hasDerivAt_sq_fun hf)).congr_deriv
      (by ring)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ by ring)
  have h_lin : HasDerivAt (fun s ↦ 2 * s / β₁) (2 / β₁) η :=
    (((hasDerivAt_id η : HasDerivAt (fun s : ℝ ↦ s) 1 η).const_mul 2).fun_div
      (hasDerivAt_const η β₁) hβ₁).congr_deriv (by field_simp [hβ₁]; ring)
  refine ((((hf4.const_mul (1 / 4 : ℝ)).fun_div ((hasDerivAt_sq_fun hF).fun_mul
    (hasDerivAt_sq_fun h_S)) (mul_ne_zero (pow_ne_zero 2 hF0.ne')
    (pow_ne_zero 2 hS_pos.ne'))).fun_mul (hasDerivAt_sq_fun h_lin)).log
    (mul_pos (div_pos (mul_pos (by norm_num) (pow_pos hf_pos 4)) (mul_pos (pow_pos hF0 2)
      (pow_pos hS_pos 2))) (sq_pos_of_ne_zero (div_ne_zero (mul_ne_zero two_ne_zero hη)
      hβ₁))).ne').congr_deriv ?_
  rw [wcWeight_apply]; field_simp [hf_pos.ne', hF0.ne', hS_pos.ne', hη, hβ₁]; ring

/-- Asymmetric reduction (`OptimalDesign.tex` L409–420): for `η₁ ≠ η₂`, the system of two WC
equations holds if and only if `W(η₁) ≠ 0`, `η₂ = η₁ + 2 / W(η₁)`, and
`W(η₁) = -W(2 / W(η₁) + η₁)`. -/
theorem asymmetric_wcEquation_iff (f f' F S : ℝ → ℝ) {η₁ η₂ : ℝ} (hη : η₁ ≠ η₂) :
    (wcEquation f f' F S η₁ η₂ ∧ wcEquation f f' F S η₂ η₁) ↔
      (wcWeight f f' F S η₁ ≠ 0 ∧ η₂ = η₁ + 2 / wcWeight f f' F S η₁ ∧
        wcWeight f f' F S η₁ = -wcWeight f f' F S (2 / wcWeight f f' F S η₁ + η₁)) := by
  have h12 : η₁ - η₂ ≠ 0 := sub_ne_zero.mpr hη
  refine ⟨fun ⟨hw1, hw2⟩ ↦ ?_, fun ⟨hW1, hη2, hself⟩ ↦ ?_⟩
  · rw [wcEquation_iff] at hw1 hw2
    have hW1 : wcWeight f f' F S η₁ ≠ 0 := fun h0 ↦ by
      rw [h0, zero_add, div_eq_zero_iff] at hw1; exact hw1.elim (by norm_num) h12
    have hη2 : η₂ = η₁ + 2 / wcWeight f f' F S η₁ := by
      have h2 := (div_eq_iff h12).mp (eq_neg_of_add_eq_zero_right hw1)
      have := (eq_div_iff hW1).mpr (by linarith : (η₂ - η₁) * wcWeight f f' F S η₁ = 2)
      linarith
    rw [show η₂ - η₁ = 2 / wcWeight f f' F S η₁ by linarith,
      show (2 : ℝ) / (2 / wcWeight f f' F S η₁) = wcWeight f f' F S η₁ by field_simp [hW1],
      hη2, add_comm η₁] at hw2
    exact ⟨hW1, hη2, by linarith⟩
  · rw [wcEquation_iff, wcEquation_iff,
      show η₁ - η₂ = -(2 / wcWeight f f' F S η₁) by linarith,
      show η₂ - η₁ = 2 / wcWeight f f' F S η₁ by linarith]
    refine ⟨by field_simp [hW1]; ring, ?_⟩
    rw [hη2, add_comm η₁, show (2 : ℝ) / (2 / wcWeight f f' F S η₁) = wcWeight f f' F S η₁ by
      field_simp [hW1]]; linarith
end WCReductions

/-! ### 5. Affine Invariance and Symmetric Two-Point Sensitivity Criterion -/

section SensitivityCriterion
private def affineRegMatrix (β₀ β₁ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![1, 0], ![β₀, β₁]]
private lemma twoParamRegVec_affine (β₀ β₁ x : ℝ) :
    twoParamRegVec (β₀ + β₁ * x) = affineRegMatrix β₀ β₁ *ᵥ twoParamRegVec x := by
  ext i; fin_cases i <;> simp [affineRegMatrix, twoParamRegVec_apply, Matrix.mulVec, dotProduct]
private lemma elemInfoMatrix_mulVec_eq (T : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → ℝ) :
    ProbabilityTheory.elemInfoMatrix (T *ᵥ v) = T * ProbabilityTheory.elemInfoMatrix v * Tᵀ := by
  ext i j; simp only [ProbabilityTheory.elemInfoMatrix_apply, Matrix.mul_apply,
    Matrix.transpose_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
private lemma mulVec_dotProduct (A : Matrix (Fin 2) (Fin 2) ℝ) (u v : Fin 2 → ℝ) :
    (A *ᵥ u) ⬝ᵥ v = u ⬝ᵥ (Aᵀ *ᵥ v) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Fin.sum_univ_two]; ring

private lemma binaryInfoMatrix_balancedTwoPoint_affine {w wEta : ℝ → ℝ}
    {β₀ β₁ η₁ η₂ : ℝ} (hβ₁ : β₁ ≠ 0) (hw : ∀ x, w x = wEta (β₀ + β₁ * x)) :
    let T := affineRegMatrix β₀ β₁
    binaryInfoMatrix wEta twoParamRegVec (balancedTwoPointDesign η₁ η₂) =
      T * binaryInfoMatrix w twoParamRegVec
        (balancedTwoPointDesign (twoParamX β₀ β₁ η₁) (twoParamX β₀ β₁ η₂)) * Tᵀ := by
  intro T
  have hreg (η : ℝ) : binaryRegressor wEta twoParamRegVec η =
      T *ᵥ binaryRegressor w twoParamRegVec (twoParamX β₀ β₁ η) := by
    rw [binaryRegressor_apply, binaryRegressor_apply, Matrix.mulVec_smul,
      ← twoParamRegVec_affine, hw, ← twoParamEta_apply, twoParamEta_twoParamX hβ₁]
  rw [binaryInfoMatrix_apply, binaryInfoMatrix_apply, balancedTwoPointDesign,
    balancedTwoPointDesign, ProbabilityTheory.infoMatrix_mix, ProbabilityTheory.infoMatrix_mix,
    ProbabilityTheory.infoMatrix_dirac, ProbabilityTheory.infoMatrix_dirac,
    ProbabilityTheory.infoMatrix_dirac, ProbabilityTheory.infoMatrix_dirac, hreg η₁, hreg η₂]
  norm_num; simp only [Matrix.mul_add, Matrix.add_mul, elemInfoMatrix_mulVec_eq, Matrix.mul_smul,
    smul_mul_assoc]

/-- Affine invariance of the D-optimality sensitivity function under `η = β₀ + β₁ * x`. -/
theorem sensitivity_balancedTwoPoint_affine {w wEta : ℝ → ℝ} {β₀ β₁ η₁ η₂ x : ℝ}
    (hβ₁ : β₁ ≠ 0) (hw : ∀ z, w z = wEta (β₀ + β₁ * z)) :
    let x₁ := (η₁ - β₀) / β₁; let x₂ := (η₂ - β₀) / β₁
    sensitivity w twoParamRegVec (balancedTwoPointDesign x₁ x₂) x =
      sensitivity wEta twoParamRegVec (balancedTwoPointDesign η₁ η₂) (β₀ + β₁ * x) := by
  intro x₁ x₂
  let T := affineRegMatrix β₀ β₁
  have hT_unit : IsUnit T.det :=
    isUnit_iff_ne_zero.mpr <| by simpa [T, affineRegMatrix, Matrix.det_fin_two] using hβ₁
  have hTt_unit : IsUnit Tᵀ.det := by rw [Matrix.det_transpose]; exact hT_unit
  rw [sensitivity_apply, sensitivity_apply, hw x,
    binaryInfoMatrix_balancedTwoPoint_affine hβ₁ hw, Matrix.mul_inv_rev, Matrix.mul_inv_rev,
    twoParamRegVec_affine, mulVec_dotProduct, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    show affineRegMatrix β₀ β₁ = T from rfl, twoParamX_apply, twoParamX_apply]
  simp only [mul_assoc, Matrix.nonsing_inv_mul _ hT_unit, mul_one]
  rw [← mul_assoc Tᵀ (Tᵀ)⁻¹ _, Matrix.mul_nonsing_inv _ hTt_unit, one_mul]

/-- Closed-form sensitivity function for a symmetric balanced two-point design `(η*, -η*)`
when `wEta (-η*) = wEta η* > 0` and `η* ≠ 0`. -/
theorem sensitivity_symmetricTwoPoint_eq {wEta : ℝ → ℝ} {η_star η : ℝ}
    (hw_pos : 0 < wEta η_star) (hw_symm : wEta (-η_star) = wEta η_star) (hη : η_star ≠ 0) :
    sensitivity wEta twoParamRegVec (balancedTwoPointDesign η_star (-η_star)) η =
      wEta η / wEta η_star * (1 + (η / η_star) ^ 2) - 2 := by
  let ws := wEta η_star
  let M := binaryInfoMatrix wEta twoParamRegVec (balancedTwoPointDesign η_star (-η_star))
  have hM_eq : M = Matrix.of ![![ws, 0], ![0, ws * η_star ^ 2]] := by
    dsimp only [M]; rw [binaryInfoMatrix_balancedTwoPoint hw_pos.le (hw_symm.symm ▸ hw_pos.le),
      hw_symm]; ext i j; fin_cases i <;> fin_cases j <;> simp [ws] <;> ring
  have hMinv : M⁻¹ = Matrix.of ![![1 / ws, 0], ![0, 1 / (ws * η_star ^ 2)]] :=
    Matrix.inv_eq_right_inv <| by
      rw [hM_eq]; ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two] <;> dsimp [ws] <;> field_simp [hw_pos.ne', hη]
  rw [sensitivity_apply, hMinv]
  simp only [twoParamRegVec_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, show (Fintype.card (Fin 2) : ℝ) = 2 by norm_num]
  dsimp [ws]; field_simp [hw_pos.ne', hη]; ring

/-- Global D-optimality criterion for a symmetric two-point design `(±η* - β₀) / β₁` via the
Kiefer–Wolfowitz equivalence theorem (`thm:equivalence`). -/
theorem isLocallyDOptimal_symmetricTwoPoint_iff {w wEta : ℝ → ℝ} {β₀ β₁ η_star : ℝ}
    (hw_nonneg : ∀ η, 0 ≤ wEta η) (hw_pos : 0 < wEta η_star)
    (hw_symm : wEta (-η_star) = wEta η_star) (hη : η_star ≠ 0)
    (hw : ∀ x, w x = wEta (β₀ + β₁ * x)) (hβ₁ : β₁ ≠ 0) :
    ProbabilityTheory.IsLocallyDOptimal (binaryRegressor w twoParamRegVec)
        (balancedTwoPointDesign ((η_star - β₀) / β₁) ((-η_star - β₀) / β₁)) ↔
      ∀ η : ℝ, wEta η * (1 + (η / η_star) ^ 2) ≤ 2 * wEta η_star := by
  let x₁ := (η_star - β₀) / β₁; let x₂ := (-η_star - β₀) / β₁
  let ξ := balancedTwoPointDesign x₁ x₂
  have hw1 : w x₁ = wEta η_star := by rw [hw]; congr 1; dsimp [x₁]; field_simp [hβ₁]; ring
  have hw2 : w x₂ = wEta η_star := by
    rw [hw, ← hw_symm]; congr 1; dsimp [x₂]; field_simp [hβ₁]; ring
  have hpos : (binaryInfoMatrix w twoParamRegVec ξ).PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨binaryInfoMatrix_isHermitian w twoParamRegVec ξ, fun {v} hv ↦ ?_⟩
    have hform : star v ⬝ᵥ (binaryInfoMatrix w twoParamRegVec ξ *ᵥ v) =
        (1 / 2 : ℝ) * wEta η_star * ((v 0 + v 1 * x₁) ^ 2 + (v 0 + v 1 * x₂) ^ 2) := by
      rw [show ξ = balancedTwoPointDesign x₁ x₂ from rfl,
        binaryInfoMatrix_balancedTwoPoint (hw1 ▸ hw_pos.le) (hw2 ▸ hw_pos.le), hw1, hw2]
      simp only [star_trivial, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.smul_apply,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul]; ring
    rw [hform]; refine mul_pos (mul_pos (by norm_num) hw_pos) (lt_of_le_of_ne
      (add_nonneg (sq_nonneg _) (sq_nonneg _)) fun h0 ↦ hv ?_)
    have hsq1 : v 0 + v 1 * x₁ = 0 := by nlinarith [sq_nonneg (v 0 + v 1 * x₂)]
    have hsq2 : v 0 + v 1 * x₂ = 0 := by nlinarith [sq_nonneg (v 0 + v 1 * x₁)]
    have hxdiff : x₁ - x₂ ≠ 0 := by
      rw [show x₁ - x₂ = 2 * η_star / β₁ by dsimp [x₁, x₂]; field_simp [hβ₁]; ring]
      exact div_ne_zero (mul_ne_zero two_ne_zero hη) hβ₁
    have hv1 : v 1 = 0 := (mul_eq_zero.mp (by linarith)).resolve_right hxdiff
    have hv0 : v 0 = 0 := by rw [hv1, zero_mul, add_zero] at hsq1; exact hsq1
    ext i; fin_cases i <;> [exact hv0; exact hv1]
  rw [equivalence_theorem w twoParamRegVec ξ (fun x ↦ by rw [hw x]; exact hw_nonneg _) hpos]
  refine ⟨fun hx η ↦ ?_, fun hη_le x ↦ ?_⟩
  · have h_eq := sensitivity_balancedTwoPoint_affine hβ₁ hw (η₁ := η_star) (η₂ := -η_star)
      (x := (η - β₀) / β₁)
    rw [show β₀ + β₁ * ((η - β₀) / β₁) = η by field_simp [hβ₁]; ring,
      sensitivity_symmetricTwoPoint_eq hw_pos hw_symm hη] at h_eq
    have := h_eq ▸ hx ((η - β₀) / β₁)
    rw [sub_nonpos, div_mul_eq_mul_div, div_le_iff₀ hw_pos] at this; linarith
  · rw [sensitivity_balancedTwoPoint_affine hβ₁ hw, sensitivity_symmetricTwoPoint_eq hw_pos
      hw_symm hη, sub_nonpos, div_mul_eq_mul_div, div_le_iff₀ hw_pos]
    linarith [hη_le (β₀ + β₁ * x)]
end SensitivityCriterion

end Papers.arxiv_2209_13191
