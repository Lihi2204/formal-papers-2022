module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. Jon Ryu, Alankrita Bhatt, "On Confidence
   Sequences for Bounded Random Processes via Universal Gambling Strategies", arXiv:2207.12382,
   https://arxiv.org/abs/2207.12382, DOI: https://doi.org/10.1109/tit.2024.3448461. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_12382.ExpFamilyKernel
public import Papers.arxiv_2207_12382.KTPotential

import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Probability.Density
import TauCeti.Probability.Distributions.Beta.Basic

/-!
# Conjugate Exponential-Family Prior and Lower-Bound Universal Portfolio Functional

This module develops the piecewise exponential-family conjugate prior on `(0, 1)`, its infinite-
mass boundary counterexample at `η₀₁ = -1`, the order-`n` lower-bound universal portfolio (LBUP)
wealth bound, its integral comparison against constant-bettor mixture wealth, and the general-
hyperparameter convex-numerator and convex-sublevel theory from `arXiv:2207.12382`, proved under
standard Lean axioms:

1. **Conjugate prior**: `lbupPriorUnnorm`, `lbupPriorDenom`, `lbupPriorDensity`, and
   `lbupPriorMeasure` on `(0, 1)`, normalization for `-1 < η₀₁, η₀₂`, probability-measure and
   integral-transfer bridges, and all-zero specialization to `ProbabilityTheory.betaMeasure 1 1`.
2. **Boundary non-integrability at `η₀₁ = -1`**: infinite Lebesgue integral and failure of
   `IntegrableOn` on `(0, 1)` for `lbupPriorUnnorm n m 0 (-1) 0 0`.
3. **Order-`n` LBUP functional**: `lbupWealthBound`, boundary and constant-sequence evaluations,
   continuity on `(0, 1)`, and integral lower bound against `constBettorWealth`.
4. **Convex numerator and sublevel convexity**: change-of-variables representation of
   `lbupPriorDenom * ∫ constBettorWealth ∂lbupPriorMeasure`, its convexity on `(0, 1)`, and
   convexity of strict sublevel sets of the mixture integral.

## Main declarations

* `Papers.arxiv_2207_12382.lbupPriorUnnorm`, `Papers.arxiv_2207_12382.lbupPriorDenom`,
  `Papers.arxiv_2207_12382.lbupPriorDensity`, `Papers.arxiv_2207_12382.lbupPriorMeasure`
* `Papers.arxiv_2207_12382.setIntegral_lbupPriorUnnorm_Ioo`,
  `Papers.arxiv_2207_12382.isProbabilityMeasure_lbupPriorMeasure`,
  `Papers.arxiv_2207_12382.integral_lbupPriorMeasure_eq`,
  `Papers.arxiv_2207_12382.lbupPriorMeasure_zero_eq_betaMeasure_one_one`
* `Papers.arxiv_2207_12382.not_integrableOn_lbupPriorUnnorm_neg_one`,
  `Papers.arxiv_2207_12382.lintegral_lbupPriorUnnorm_neg_one_eq_top`
* `Papers.arxiv_2207_12382.lbupWealthBound`,
  `Papers.arxiv_2207_12382.continuousOn_lbupWealthBound`,
  `Papers.arxiv_2207_12382.lbupWealthBound_le_integral_constBettorWealth`
* `Papers.arxiv_2207_12382.lbupPriorDenom_mul_integral_constBettorWealth_eq`,
  `Papers.arxiv_2207_12382.convexOn_lbupPriorDenom_mul_integral_constBettorWealth`,
  `Papers.arxiv_2207_12382.convex_sublevel_integral_constBettorWealth_lbupPriorMeasure`

## Source correspondence (`arXiv:2207.12382`)

* `\eqref{eq:general_prior}` (`main_text.tex:912–923`) — `lbupPriorUnnorm`, `lbupPriorDenom`,
  `lbupPriorDensity`, `lbupPriorMeasure`, `setIntegral_lbupPriorUnnorm_Ioo`,
  `isProbabilityMeasure_lbupPriorMeasure`, `lbupPriorMeasure_zero_eq_betaMeasure_one_one`
* `\label{thm:lbup}`, `\eqref{eq:lbup_wealth}` (`main_text.tex:925–954`) — `lbupWealthBound`,
  `lbupWealthBound_le_integral_constBettorWealth`
* `\label{cor:lbup_interval}` (`main_text.tex:978–1009`) —
  `lbupPriorDenom_mul_integral_constBettorWealth_eq`,
  `convexOn_lbupPriorDenom_mul_integral_constBettorWealth`,
  `convex_sublevel_integral_constBettorWealth_lbupPriorMeasure`

## Formalization Notes (`arXiv:2207.12382`)

* **`\eqref{eq:general_prior}` (`main_text.tex:912–918`)**: defining the normalized prior density
  for arbitrary real `η₀₁, η₀₂ ∈ ℝ` omits `-1 < η₀₁` and `-1 < η₀₂`; at `η₀₁ = -1` (with
  `ρ₀₁ = ρ₀₂ = 0`, `η₀₂ = 0`), the unnormalized kernel has infinite Lebesgue integral on `(0, 1)`
  (`not_integrableOn_lbupPriorUnnorm_neg_one`, `lintegral_lbupPriorUnnorm_neg_one_eq_top`).
-/

public section
noncomputable section

namespace Papers.arxiv_2207_12382

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

/-! ### Section 1: Conjugate Exponential-Family Prior on `(0, 1)` -/

/-- Unnormalized piecewise exponential-family conjugate prior kernel on `(0, 1)` split at `m`. -/
def lbupPriorUnnorm (n : ℕ) (m : ℝ) (ρ₀₁ : Fin (2 * n - 1) → ℝ) (η₀₁ : ℝ)
    (ρ₀₂ : Fin (2 * n - 1) → ℝ) (η₀₂ b : ℝ) : ℝ :=
  (Set.Ioo m 1).indicator (fun b' ↦ expFamilyKernel n ρ₀₁ η₀₁ ((1 - b') / (1 - m))) b +
    (Set.Ioc 0 m).indicator (fun b' ↦ expFamilyKernel n ρ₀₂ η₀₂ (b' / m)) b

/-- Unapplied characterization of `lbupPriorUnnorm`. -/
theorem lbupPriorUnnorm_def (n : ℕ) (m : ℝ) (ρ₀₁ : Fin (2 * n - 1) → ℝ) (η₀₁ : ℝ)
    (ρ₀₂ : Fin (2 * n - 1) → ℝ) (η₀₂ : ℝ) :
    lbupPriorUnnorm n m ρ₀₁ η₀₁ ρ₀₂ η₀₂ = fun b ↦
      (Set.Ioo m 1).indicator (fun b' ↦ expFamilyKernel n ρ₀₁ η₀₁ ((1 - b') / (1 - m))) b +
        (Set.Ioc 0 m).indicator (fun b' ↦ expFamilyKernel n ρ₀₂ η₀₂ (b' / m)) b := by rfl

@[simp, grind =] theorem lbupPriorUnnorm_apply (n : ℕ) (m : ℝ) (ρ₀₁ : Fin (2 * n - 1) → ℝ)
    (η₀₁ : ℝ) (ρ₀₂ : Fin (2 * n - 1) → ℝ) (η₀₂ b : ℝ) :
    lbupPriorUnnorm n m ρ₀₁ η₀₁ ρ₀₂ η₀₂ b =
      (Set.Ioo m 1).indicator (fun b' ↦ expFamilyKernel n ρ₀₁ η₀₁ ((1 - b') / (1 - m))) b +
        (Set.Ioc 0 m).indicator (fun b' ↦ expFamilyKernel n ρ₀₂ η₀₂ (b' / m)) b := by rfl

/-- Normalizing denominator `(1 - m) * Z_n(ρ₀₁, η₀₁) + m * Z_n(ρ₀₂, η₀₂)` of the prior. -/
def lbupPriorDenom (n : ℕ) (m : ℝ) (ρ₀₁ : Fin (2 * n - 1) → ℝ) (η₀₁ : ℝ)
    (ρ₀₂ : Fin (2 * n - 1) → ℝ) (η₀₂ : ℝ) : ℝ :=
  (1 - m) * expFamilyNorm n ρ₀₁ η₀₁ + m * expFamilyNorm n ρ₀₂ η₀₂

/-- Definitional formula for `lbupPriorDenom`. -/
theorem lbupPriorDenom_def (n : ℕ) (m : ℝ) (ρ₀₁ : Fin (2 * n - 1) → ℝ) (η₀₁ : ℝ)
    (ρ₀₂ : Fin (2 * n - 1) → ℝ) (η₀₂ : ℝ) :
    lbupPriorDenom n m ρ₀₁ η₀₁ ρ₀₂ η₀₂ =
      (1 - m) * expFamilyNorm n ρ₀₁ η₀₁ + m * expFamilyNorm n ρ₀₂ η₀₂ := by rfl

@[simp, grind =] theorem lbupPriorDenom_zero (n : ℕ) (m : ℝ) : lbupPriorDenom n m 0 0 0 0 = 1 := by
  rw [lbupPriorDenom_def, expFamilyNorm_zero_zero]; ring

/-- Normalized conjugate prior density `lbupPriorUnnorm / lbupPriorDenom` on `(0, 1)`. -/
def lbupPriorDensity (n : ℕ) (m : ℝ) (ρ₀₁ : Fin (2 * n - 1) → ℝ) (η₀₁ : ℝ)
    (ρ₀₂ : Fin (2 * n - 1) → ℝ) (η₀₂ b : ℝ) : ℝ :=
  lbupPriorUnnorm n m ρ₀₁ η₀₁ ρ₀₂ η₀₂ b / lbupPriorDenom n m ρ₀₁ η₀₁ ρ₀₂ η₀₂

/-- Unapplied characterization of `lbupPriorDensity`. -/
theorem lbupPriorDensity_def (n : ℕ) (m : ℝ) (ρ₀₁ : Fin (2 * n - 1) → ℝ) (η₀₁ : ℝ)
    (ρ₀₂ : Fin (2 * n - 1) → ℝ) (η₀₂ : ℝ) :
    lbupPriorDensity n m ρ₀₁ η₀₁ ρ₀₂ η₀₂ = fun b ↦
      lbupPriorUnnorm n m ρ₀₁ η₀₁ ρ₀₂ η₀₂ b / lbupPriorDenom n m ρ₀₁ η₀₁ ρ₀₂ η₀₂ := by rfl

@[simp, grind =] theorem lbupPriorDensity_apply (n : ℕ) (m : ℝ) (ρ₀₁ : Fin (2 * n - 1) → ℝ)
    (η₀₁ : ℝ) (ρ₀₂ : Fin (2 * n - 1) → ℝ) (η₀₂ b : ℝ) :
    lbupPriorDensity n m ρ₀₁ η₀₁ ρ₀₂ η₀₂ b =
      lbupPriorUnnorm n m ρ₀₁ η₀₁ ρ₀₂ η₀₂ b / lbupPriorDenom n m ρ₀₁ η₀₁ ρ₀₂ η₀₂ := by rfl

/-- Conjugate prior measure on `ℝ` carried on `(0, 1)` with density `lbupPriorDensity`. -/
def lbupPriorMeasure (n : ℕ) (m : ℝ) (ρ₀₁ : Fin (2 * n - 1) → ℝ) (η₀₁ : ℝ)
    (ρ₀₂ : Fin (2 * n - 1) → ℝ) (η₀₂ : ℝ) : Measure ℝ :=
  (volume.restrict (Set.Ioo (0 : ℝ) 1)).withDensity
    (fun b ↦ ENNReal.ofReal (lbupPriorDensity n m ρ₀₁ η₀₁ ρ₀₂ η₀₂ b))

/-- Definitional formula for `lbupPriorMeasure`. -/
theorem lbupPriorMeasure_def (n : ℕ) (m : ℝ) (ρ₀₁ : Fin (2 * n - 1) → ℝ) (η₀₁ : ℝ)
    (ρ₀₂ : Fin (2 * n - 1) → ℝ) (η₀₂ : ℝ) :
    lbupPriorMeasure n m ρ₀₁ η₀₁ ρ₀₂ η₀₂ = (volume.restrict (Set.Ioo (0 : ℝ) 1)).withDensity
      (fun b ↦ ENNReal.ofReal (lbupPriorDensity n m ρ₀₁ η₀₁ ρ₀₂ η₀₂ b)) := by rfl

/-- Nonnegativity of `lbupPriorUnnorm` for `m ∈ Set.Ioo 0 1`. -/
theorem lbupPriorUnnorm_nonneg (n : ℕ) {m : ℝ} (hm : m ∈ Set.Ioo 0 1)
    (ρ₀₁ : Fin (2 * n - 1) → ℝ) (η₀₁ : ℝ) (ρ₀₂ : Fin (2 * n - 1) → ℝ) (η₀₂ b : ℝ) :
    0 ≤ lbupPriorUnnorm n m ρ₀₁ η₀₁ ρ₀₂ η₀₂ b := by
  rw [lbupPriorUnnorm_apply]
  exact add_nonneg
    (Set.indicator_nonneg (s := Set.Ioo m 1) (fun _ hb' ↦ expFamilyKernel_nonneg ρ₀₁ η₀₁
      (div_nonneg (sub_nonneg.mpr hb'.2.le) (sub_nonneg.mpr hm.2.le))) b)
    (Set.indicator_nonneg (s := Set.Ioc 0 m) (fun _ hb' ↦ expFamilyKernel_nonneg ρ₀₂ η₀₂
      (div_nonneg hb'.1.le hm.1.le)) b)

/-- Nonnegativity of `lbupPriorDenom` for `m ∈ Set.Ioo 0 1`. -/
theorem lbupPriorDenom_nonneg (n : ℕ) {m : ℝ} (hm : m ∈ Set.Ioo 0 1)
    (ρ₀₁ : Fin (2 * n - 1) → ℝ) (η₀₁ : ℝ) (ρ₀₂ : Fin (2 * n - 1) → ℝ) (η₀₂ : ℝ) :
    0 ≤ lbupPriorDenom n m ρ₀₁ η₀₁ ρ₀₂ η₀₂ :=
  add_nonneg (mul_nonneg (sub_nonneg.mpr hm.2.le) (expFamilyNorm_nonneg n ρ₀₁ η₀₁))
    (mul_nonneg hm.1.le (expFamilyNorm_nonneg n ρ₀₂ η₀₂))

/-- Strict positivity of `lbupPriorDenom` when `m ∈ Set.Ioo 0 1`, `-1 < η₀₁`, and `-1 < η₀₂`. -/
theorem lbupPriorDenom_pos (n : ℕ) {m : ℝ} (hm : m ∈ Set.Ioo 0 1)
    (ρ₀₁ : Fin (2 * n - 1) → ℝ) {η₀₁ : ℝ} (hη₀₁ : -1 < η₀₁)
    (ρ₀₂ : Fin (2 * n - 1) → ℝ) {η₀₂ : ℝ} (hη₀₂ : -1 < η₀₂) :
    0 < lbupPriorDenom n m ρ₀₁ η₀₁ ρ₀₂ η₀₂ :=
  add_pos (mul_pos (sub_pos.mpr hm.2) (expFamilyNorm_pos ρ₀₁ hη₀₁))
    (mul_pos hm.1 (expFamilyNorm_pos ρ₀₂ hη₀₂))

/-- Nonnegativity of `lbupPriorDensity` for `m ∈ Set.Ioo 0 1`. -/
theorem lbupPriorDensity_nonneg (n : ℕ) {m : ℝ} (hm : m ∈ Set.Ioo 0 1)
    (ρ₀₁ : Fin (2 * n - 1) → ℝ) (η₀₁ : ℝ) (ρ₀₂ : Fin (2 * n - 1) → ℝ) (η₀₂ b : ℝ) :
    0 ≤ lbupPriorDensity n m ρ₀₁ η₀₁ ρ₀₂ η₀₂ b :=
  div_nonneg (lbupPriorUnnorm_nonneg n hm ρ₀₁ η₀₁ ρ₀₂ η₀₂ b)
    (lbupPriorDenom_nonneg n hm ρ₀₁ η₀₁ ρ₀₂ η₀₂)

private lemma measurable_expFamilyKernel (n : ℕ) (ρ : Fin (2 * n - 1) → ℝ) (η : ℝ) :
    Measurable (expFamilyKernel n ρ η) := by rw [funext (expFamilyKernel_def n ρ η)]; fun_prop

private lemma measurable_lbupPriorUnnorm (n : ℕ) (m : ℝ) (ρ₀₁ : Fin (2 * n - 1) → ℝ) (η₀₁ : ℝ)
    (ρ₀₂ : Fin (2 * n - 1) → ℝ) (η₀₂ : ℝ) :
    Measurable (lbupPriorUnnorm n m ρ₀₁ η₀₁ ρ₀₂ η₀₂) := by
  rw [lbupPriorUnnorm_def]
  exact (((measurable_expFamilyKernel n ρ₀₁ η₀₁).comp (by fun_prop)).indicator
    measurableSet_Ioo).add
      (((measurable_expFamilyKernel n ρ₀₂ η₀₂).comp (by fun_prop)).indicator measurableSet_Ioc)

private lemma measurable_lbupPriorDensity (n : ℕ) (m : ℝ) (ρ₀₁ : Fin (2 * n - 1) → ℝ) (η₀₁ : ℝ)
    (ρ₀₂ : Fin (2 * n - 1) → ℝ) (η₀₂ : ℝ) :
    Measurable (lbupPriorDensity n m ρ₀₁ η₀₁ ρ₀₂ η₀₂) :=
  (measurable_lbupPriorUnnorm n m ρ₀₁ η₀₁ ρ₀₂ η₀₂).div_const _

private lemma integrableOn_comp_upper_iff {f : ℝ → ℝ} {m : ℝ} (hm : m ∈ Set.Ioo 0 1) :
    IntegrableOn (fun b ↦ f ((1 - b) / (1 - m))) (Set.Ioo m 1) volume ↔
      IntegrableOn f (Set.Ioo (0 : ℝ) 1) volume := by
  rw [← intervalIntegrable_iff_integrableOn_Ioo_of_le hm.2.le,
    ← intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
  have hmul := IntervalIntegrable.comp_mul_left_iff (f := f) (a := 0) (b := 1)
    (c := (1 - m)⁻¹) (inv_ne_zero (sub_pos.mpr hm.2).ne')
  have hsub := IntervalIntegrable.comp_sub_left_iff (f := fun u ↦ f ((1 - m)⁻¹ * u))
    (a := 0) (b := 1 - m) 1
  rw [zero_div, div_inv_eq_mul, one_mul] at hmul; rw [sub_zero, sub_sub_cancel] at hsub
  simp_rw [div_eq_inv_mul, ← hmul, ← hsub]
  exact ⟨IntervalIntegrable.symm, IntervalIntegrable.symm⟩

private lemma integrableOn_comp_lower_iff {f : ℝ → ℝ} {m : ℝ} (hm : m ∈ Set.Ioo 0 1) :
    IntegrableOn (fun b ↦ f (b / m)) (Set.Ioc 0 m) volume ↔
      IntegrableOn f (Set.Ioo (0 : ℝ) 1) volume := by
  rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le hm.1.le,
    ← intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
  have hmul := IntervalIntegrable.comp_mul_left_iff (f := f) (a := 0) (b := 1)
    (c := m⁻¹) (inv_ne_zero hm.1.ne')
  rw [zero_div, div_inv_eq_mul, one_mul] at hmul
  simpa only [div_eq_inv_mul] using hmul

private lemma setIntegral_comp_upper (f : ℝ → ℝ) {m : ℝ} (hm : m ∈ Set.Ioo 0 1) :
    ∫ b in Set.Ioo m 1, f ((1 - b) / (1 - m)) = (1 - m) * ∫ x in Set.Ioo (0 : ℝ) 1, f x := by
  have hm1 : 1 - m ≠ 0 := (sub_pos.mpr hm.2).ne'
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hm.2.le]
  simp_rw [sub_div (1 : ℝ)]
  rw [intervalIntegral.integral_comp_sub_div f hm1 (1 / (1 - m)), sub_self, ← sub_div,
    div_self hm1, smul_eq_mul, intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo]

private lemma setIntegral_comp_lower (f : ℝ → ℝ) {m : ℝ} (hm : m ∈ Set.Ioo 0 1) :
    ∫ b in Set.Ioc 0 m, f (b / m) = m * ∫ x in Set.Ioo (0 : ℝ) 1, f x := by
  rw [← intervalIntegral.integral_of_le hm.1.le, intervalIntegral.integral_comp_div f hm.1.ne',
    zero_div, div_self hm.1.ne', smul_eq_mul, intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo]

private lemma integrableOn_indicator_of_subset {s t : Set ℝ} {f : ℝ → ℝ}
    (hs : MeasurableSet s) (hst : s ⊆ t) (hf : IntegrableOn f s volume) :
    IntegrableOn (s.indicator f) t volume := by
  rw [IntegrableOn, integrable_indicator_iff hs]
  rwa [IntegrableOn, Measure.restrict_restrict hs, Set.inter_eq_self_of_subset_left hst]

private lemma setIntegral_indicator_sum {m : ℝ} (hm : m ∈ Set.Ioo 0 1) {f₁ f₂ : ℝ → ℝ}
    (hf₁ : IntegrableOn f₁ (Set.Ioo m 1) volume) (hf₂ : IntegrableOn f₂ (Set.Ioc 0 m) volume) :
    ∫ b in Set.Ioo (0 : ℝ) 1, ((Set.Ioo m 1).indicator f₁ b + (Set.Ioc 0 m).indicator f₂ b) =
      (∫ b in Set.Ioo m 1, f₁ b) + ∫ b in Set.Ioc 0 m, f₂ b := by
  have hsub₁ : Set.Ioo m 1 ⊆ Set.Ioo (0 : ℝ) 1 := fun _ hb ↦ ⟨hm.1.trans hb.1, hb.2⟩
  have hsub₂ : Set.Ioc 0 m ⊆ Set.Ioo (0 : ℝ) 1 := fun _ hb ↦ ⟨hb.1, hb.2.trans_lt hm.2⟩
  rw [integral_add (integrableOn_indicator_of_subset measurableSet_Ioo hsub₁ hf₁)
      (integrableOn_indicator_of_subset measurableSet_Ioc hsub₂ hf₂),
    setIntegral_indicator measurableSet_Ioo, Set.inter_eq_self_of_subset_right hsub₁,
    setIntegral_indicator measurableSet_Ioc, Set.inter_eq_self_of_subset_right hsub₂]

/-- Integrability of `lbupPriorUnnorm` on `(0, 1)` when `m ∈ Set.Ioo 0 1` and `-1 < η₀₁, η₀₂`. -/
theorem integrableOn_lbupPriorUnnorm_Ioo (n : ℕ) {m : ℝ} (hm : m ∈ Set.Ioo 0 1)
    (ρ₀₁ : Fin (2 * n - 1) → ℝ) {η₀₁ : ℝ} (hη₀₁ : -1 < η₀₁)
    (ρ₀₂ : Fin (2 * n - 1) → ℝ) {η₀₂ : ℝ} (hη₀₂ : -1 < η₀₂) :
    IntegrableOn (lbupPriorUnnorm n m ρ₀₁ η₀₁ ρ₀₂ η₀₂) (Set.Ioo (0 : ℝ) 1) volume :=
  (integrableOn_indicator_of_subset (t := Set.Ioo (0 : ℝ) 1) measurableSet_Ioo
    (fun _ hb ↦ ⟨hm.1.trans hb.1, hb.2⟩)
    ((integrableOn_comp_upper_iff hm).mpr
      ((integrableOn_expFamilyKernel_iff n ρ₀₁ η₀₁).mpr hη₀₁))).add
  (integrableOn_indicator_of_subset (t := Set.Ioo (0 : ℝ) 1) measurableSet_Ioc
    (fun _ hb ↦ ⟨hb.1, hb.2.trans_lt hm.2⟩)
    ((integrableOn_comp_lower_iff hm).mpr
      ((integrableOn_expFamilyKernel_iff n ρ₀₂ η₀₂).mpr hη₀₂)))

/-- Exact normalization integral of `lbupPriorUnnorm` over `(0, 1)` for `m ∈ Set.Ioo 0 1`,
`-1 < η₀₁`, and `-1 < η₀₂`. -/
theorem setIntegral_lbupPriorUnnorm_Ioo (n : ℕ) {m : ℝ} (hm : m ∈ Set.Ioo 0 1)
    (ρ₀₁ : Fin (2 * n - 1) → ℝ) {η₀₁ : ℝ} (hη₀₁ : -1 < η₀₁)
    (ρ₀₂ : Fin (2 * n - 1) → ℝ) {η₀₂ : ℝ} (hη₀₂ : -1 < η₀₂) :
    ∫ b in Set.Ioo (0 : ℝ) 1, lbupPriorUnnorm n m ρ₀₁ η₀₁ ρ₀₂ η₀₂ b =
      lbupPriorDenom n m ρ₀₁ η₀₁ ρ₀₂ η₀₂ := by
  simp_rw [lbupPriorUnnorm_apply]
  rw [setIntegral_indicator_sum hm
      ((integrableOn_comp_upper_iff hm).mpr
        ((integrableOn_expFamilyKernel_iff n ρ₀₁ η₀₁).mpr hη₀₁))
      ((integrableOn_comp_lower_iff hm).mpr
        ((integrableOn_expFamilyKernel_iff n ρ₀₂ η₀₂).mpr hη₀₂)),
    setIntegral_comp_upper (expFamilyKernel n ρ₀₁ η₀₁) hm,
    setIntegral_comp_lower (expFamilyKernel n ρ₀₂ η₀₂) hm,
    ← expFamilyNorm_def, ← expFamilyNorm_def, ← lbupPriorDenom_def]

/-- For `m ∈ Set.Ioo 0 1` and `-1 < η₀₁, η₀₂`, `lbupPriorDensity` integrates to `1` on `(0, 1)`. -/
theorem setIntegral_lbupPriorDensity_Ioo (n : ℕ) {m : ℝ} (hm : m ∈ Set.Ioo 0 1)
    (ρ₀₁ : Fin (2 * n - 1) → ℝ) {η₀₁ : ℝ} (hη₀₁ : -1 < η₀₁)
    (ρ₀₂ : Fin (2 * n - 1) → ℝ) {η₀₂ : ℝ} (hη₀₂ : -1 < η₀₂) :
    ∫ b in Set.Ioo (0 : ℝ) 1, lbupPriorDensity n m ρ₀₁ η₀₁ ρ₀₂ η₀₂ b = 1 := by
  simp_rw [lbupPriorDensity_apply]
  rw [integral_div, setIntegral_lbupPriorUnnorm_Ioo n hm ρ₀₁ hη₀₁ ρ₀₂ hη₀₂]
  exact div_self (lbupPriorDenom_pos n hm ρ₀₁ hη₀₁ ρ₀₂ hη₀₂).ne'

/-- When `m ∈ Set.Ioo 0 1` and `-1 < η₀₁, η₀₂`, `lbupPriorMeasure` is a probability measure. -/
theorem isProbabilityMeasure_lbupPriorMeasure (n : ℕ) {m : ℝ} (hm : m ∈ Set.Ioo 0 1)
    (ρ₀₁ : Fin (2 * n - 1) → ℝ) {η₀₁ : ℝ} (hη₀₁ : -1 < η₀₁)
    (ρ₀₂ : Fin (2 * n - 1) → ℝ) {η₀₂ : ℝ} (hη₀₂ : -1 < η₀₂) :
    IsProbabilityMeasure (lbupPriorMeasure n m ρ₀₁ η₀₁ ρ₀₂ η₀₂) where
  measure_univ := by
    have hint : IntegrableOn (lbupPriorDensity n m ρ₀₁ η₀₁ ρ₀₂ η₀₂) (Set.Ioo (0 : ℝ) 1) volume :=
      (integrableOn_lbupPriorUnnorm_Ioo n hm ρ₀₁ hη₀₁ ρ₀₂ hη₀₂).div_const _
    rw [lbupPriorMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hint
        (Filter.Eventually.of_forall (lbupPriorDensity_nonneg n hm ρ₀₁ η₀₁ ρ₀₂ η₀₂)),
      setIntegral_lbupPriorDensity_Ioo n hm ρ₀₁ hη₀₁ ρ₀₂ hη₀₂, ENNReal.ofReal_one]

/-- Almost every sample from `lbupPriorMeasure` lies in `(0, 1)`. -/
theorem ae_mem_Ioo_lbupPriorMeasure (n : ℕ) (m : ℝ)
    (ρ₀₁ : Fin (2 * n - 1) → ℝ) (η₀₁ : ℝ) (ρ₀₂ : Fin (2 * n - 1) → ℝ) (η₀₂ : ℝ) :
    ∀ᵐ b ∂lbupPriorMeasure n m ρ₀₁ η₀₁ ρ₀₂ η₀₂, b ∈ Set.Ioo (0 : ℝ) 1 :=
  (withDensity_absolutelyContinuous (volume.restrict (Set.Ioo (0 : ℝ) 1)) _).ae_le
    (ae_restrict_mem measurableSet_Ioo)

/-- Integrability against `lbupPriorMeasure` transfers to `lbupPriorDensity`-weighted Lebesgue
integrability on `(0, 1)`. -/
theorem integrable_lbupPriorMeasure_iff (n : ℕ) {m : ℝ} (hm : m ∈ Set.Ioo 0 1)
    (ρ₀₁ : Fin (2 * n - 1) → ℝ) (η₀₁ : ℝ) (ρ₀₂ : Fin (2 * n - 1) → ℝ) (η₀₂ : ℝ) {g : ℝ → ℝ} :
    Integrable g (lbupPriorMeasure n m ρ₀₁ η₀₁ ρ₀₂ η₀₂) ↔
      IntegrableOn (fun b ↦ lbupPriorDensity n m ρ₀₁ η₀₁ ρ₀₂ η₀₂ b * g b)
        (Set.Ioo (0 : ℝ) 1) volume :=
  TauCeti.Probability.integrable_withDensity_ofReal_iff
    (measurable_lbupPriorDensity n m ρ₀₁ η₀₁ ρ₀₂ η₀₂).aemeasurable
    (Filter.Eventually.of_forall (lbupPriorDensity_nonneg n hm ρ₀₁ η₀₁ ρ₀₂ η₀₂))

/-- Integration against `lbupPriorMeasure` reduces to Lebesgue integration on `(0, 1)` weighted
by `lbupPriorDensity`. -/
theorem integral_lbupPriorMeasure_eq (n : ℕ) {m : ℝ} (hm : m ∈ Set.Ioo 0 1)
    (ρ₀₁ : Fin (2 * n - 1) → ℝ) (η₀₁ : ℝ) (ρ₀₂ : Fin (2 * n - 1) → ℝ) (η₀₂ : ℝ) (g : ℝ → ℝ) :
    ∫ b, g b ∂lbupPriorMeasure n m ρ₀₁ η₀₁ ρ₀₂ η₀₂ =
      ∫ b in Set.Ioo (0 : ℝ) 1, lbupPriorDensity n m ρ₀₁ η₀₁ ρ₀₂ η₀₂ b * g b :=
  TauCeti.Probability.integral_withDensity_ofReal
    (measurable_lbupPriorDensity n m ρ₀₁ η₀₁ ρ₀₂ η₀₂).aemeasurable
    (Filter.Eventually.of_forall (lbupPriorDensity_nonneg n hm ρ₀₁ η₀₁ ρ₀₂ η₀₂)) g

/-- With all-zero hyperparameters, `lbupPriorMeasure n m 0 0 0 0` equals the uniform `Beta(1, 1)`
law `ProbabilityTheory.betaMeasure 1 1`. -/
theorem lbupPriorMeasure_zero_eq_betaMeasure_one_one (n : ℕ) (m : ℝ) :
    lbupPriorMeasure n m 0 0 0 0 = ProbabilityTheory.betaMeasure 1 1 := by
  rw [lbupPriorMeasure_def, TauCeti.Probability.betaMeasure_eq_withDensity_restrict_Ioo 1 1]
  refine withDensity_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with b hb
  have hunnorm : lbupPriorUnnorm n m 0 0 0 0 b = 1 := by
    rw [lbupPriorUnnorm_apply]
    by_cases hbm : m < b
    · have hmem : b ∈ Set.Ioo m 1 := ⟨hbm, hb.2⟩
      rw [Set.indicator_of_mem hmem,
        Set.indicator_of_notMem (fun h : b ∈ Set.Ioc 0 m ↦ not_le_of_gt hbm h.2),
        expFamilyKernel_zero_zero, add_zero]
    · have hmem : b ∈ Set.Ioc 0 m := ⟨hb.1, not_lt.mp hbm⟩
      rw [Set.indicator_of_notMem (fun h : b ∈ Set.Ioo m 1 ↦ hbm h.1),
        Set.indicator_of_mem hmem, expFamilyKernel_zero_zero, zero_add]
  rw [lbupPriorDensity_apply, hunnorm, lbupPriorDenom_zero, div_one, ENNReal.ofReal_one,
    ProbabilityTheory.betaPDF_of_pos_lt_one hb.1 hb.2, ProbabilityTheory.beta_one_left zero_lt_one]
  simp

/-! ### Section 2: Infinite-Mass Boundary Counterexample at `η₀₁ = -1` -/

/-- At `η₀₁ = -1` (with `ρ₀₁ = 0`, `ρ₀₂ = 0`, `η₀₂ = 0`), `lbupPriorUnnorm` is not integrable on
`(0, 1)` for any `n : ℕ` and `m ∈ Set.Ioo 0 1`. -/
theorem not_integrableOn_lbupPriorUnnorm_neg_one (n : ℕ) {m : ℝ} (hm : m ∈ Set.Ioo 0 1) :
    ¬ IntegrableOn (lbupPriorUnnorm n m 0 (-1) 0 0) (Set.Ioo (0 : ℝ) 1) volume := by
  intro hint
  have hsub : Set.Ioo m 1 ⊆ Set.Ioo (0 : ℝ) 1 := fun _ hb ↦ ⟨hm.1.trans hb.1, hb.2⟩
  have hint_upper : IntegrableOn
      (fun b ↦ expFamilyKernel n 0 (-1) ((1 - b) / (1 - m))) (Set.Ioo m 1) volume := by
    refine (hint.mono_set hsub).congr_fun (fun b hb ↦ ?_) measurableSet_Ioo
    rw [lbupPriorUnnorm_apply, Set.indicator_of_mem hb,
      Set.indicator_of_notMem (fun h : b ∈ Set.Ioc 0 m ↦ not_le_of_gt hb.1 h.2), add_zero]
  exact lt_irrefl (-1 : ℝ) ((integrableOn_expFamilyKernel_iff n 0 (-1)).mp
    ((integrableOn_comp_upper_iff hm).mp hint_upper))

/-- At `η₀₁ = -1` (with `ρ₀₁ = 0`, `ρ₀₂ = 0`, `η₀₂ = 0`), the lower Lebesgue integral of
`lbupPriorUnnorm` on `(0, 1)` equals `⊤` for every `n : ℕ` and `m ∈ Set.Ioo 0 1`. -/
theorem lintegral_lbupPriorUnnorm_neg_one_eq_top (n : ℕ) {m : ℝ} (hm : m ∈ Set.Ioo 0 1) :
    ∫⁻ b in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (lbupPriorUnnorm n m 0 (-1) 0 0 b) = ⊤ := by
  by_contra hne
  exact not_integrableOn_lbupPriorUnnorm_neg_one n hm
    ⟨(measurable_lbupPriorUnnorm n m 0 (-1) 0 0).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal
        (Filter.Eventually.of_forall (lbupPriorUnnorm_nonneg n hm 0 (-1) 0 0))).mpr
        (lt_top_iff_ne_top.mpr hne)⟩

/-! ### Section 3: LBUP Wealth Lower-Bound Functional and Core Mixture Inequality -/

/-- Order-`n` lower-bound universal portfolio (LBUP) normalized wealth lower bound. -/
def lbupWealthBound (n : ℕ) (m : ℝ) {t : ℕ} (y : Fin t → ℝ) (ρ₀₁ : Fin (2 * n - 1) → ℝ)
    (η₀₁ : ℝ) (ρ₀₂ : Fin (2 * n - 1) → ℝ) (η₀₂ : ℝ) : ℝ :=
  ((1 - m) * expFamilyNorm n (lbupRho n y m + ρ₀₁) (lbupEta n y m + η₀₁) +
      m * expFamilyNorm n (lbupRho n (fun i ↦ 1 - y i) (1 - m) + ρ₀₂)
        (lbupEta n (fun i ↦ 1 - y i) (1 - m) + η₀₂)) /
    lbupPriorDenom n m ρ₀₁ η₀₁ ρ₀₂ η₀₂

/-- Definitional formula for `lbupWealthBound`. -/
theorem lbupWealthBound_def (n : ℕ) (m : ℝ) {t : ℕ} (y : Fin t → ℝ) (ρ₀₁ : Fin (2 * n - 1) → ℝ)
    (η₀₁ : ℝ) (ρ₀₂ : Fin (2 * n - 1) → ℝ) (η₀₂ : ℝ) :
    lbupWealthBound n m y ρ₀₁ η₀₁ ρ₀₂ η₀₂ =
      ((1 - m) * expFamilyNorm n (lbupRho n y m + ρ₀₁) (lbupEta n y m + η₀₁) +
          m * expFamilyNorm n (lbupRho n (fun i ↦ 1 - y i) (1 - m) + ρ₀₂)
            (lbupEta n (fun i ↦ 1 - y i) (1 - m) + η₀₂)) /
        lbupPriorDenom n m ρ₀₁ η₀₁ ρ₀₂ η₀₂ := by rfl

/-- Nonnegativity of `lbupWealthBound` for `m ∈ Set.Ioo 0 1`. -/
theorem lbupWealthBound_nonneg (n : ℕ) {m : ℝ} (hm : m ∈ Set.Ioo 0 1) {t : ℕ} (y : Fin t → ℝ)
    (ρ₀₁ : Fin (2 * n - 1) → ℝ) (η₀₁ : ℝ) (ρ₀₂ : Fin (2 * n - 1) → ℝ) (η₀₂ : ℝ) :
    0 ≤ lbupWealthBound n m y ρ₀₁ η₀₁ ρ₀₂ η₀₂ :=
  div_nonneg (lbupPriorDenom_nonneg n hm _ _ _ _) (lbupPriorDenom_nonneg n hm _ _ _ _)

/-- At horizon `t = 0`, `lbupWealthBound` equals `1` when `m ∈ Set.Ioo 0 1` and `-1 < η₀₁, η₀₂`. -/
theorem lbupWealthBound_zero (n : ℕ) {m : ℝ} (hm : m ∈ Set.Ioo 0 1) (y : Fin 0 → ℝ)
    (ρ₀₁ : Fin (2 * n - 1) → ℝ) {η₀₁ : ℝ} (hη₀₁ : -1 < η₀₁)
    (ρ₀₂ : Fin (2 * n - 1) → ℝ) {η₀₂ : ℝ} (hη₀₂ : -1 < η₀₂) :
    lbupWealthBound n m y ρ₀₁ η₀₁ ρ₀₂ η₀₂ = 1 := by
  rw [lbupWealthBound_def, lbupRho_zero, lbupEta_zero, lbupRho_zero, lbupEta_zero, zero_add,
    zero_add, zero_add, zero_add, ← lbupPriorDenom_def]
  exact div_self (lbupPriorDenom_pos n hm ρ₀₁ hη₀₁ ρ₀₂ hη₀₂).ne'

/-- At the constant sequence `y = fun _ ↦ m` (`1 ≤ n`, `m ∈ Set.Ioo 0 1`, `-1 < η₀₁, η₀₂`),
`lbupWealthBound` evaluates to `1`. -/
theorem lbupWealthBound_self_const {n : ℕ} (hn : 1 ≤ n) {m : ℝ} (hm : m ∈ Set.Ioo 0 1) (t : ℕ)
    (ρ₀₁ : Fin (2 * n - 1) → ℝ) {η₀₁ : ℝ} (hη₀₁ : -1 < η₀₁)
    (ρ₀₂ : Fin (2 * n - 1) → ℝ) {η₀₂ : ℝ} (hη₀₂ : -1 < η₀₂) :
    lbupWealthBound n m (fun _ : Fin t ↦ m) ρ₀₁ η₀₁ ρ₀₂ η₀₂ = 1 := by
  have hm0 : m ≠ 0 := hm.1.ne'
  have hm1 : 1 - m ≠ 0 := (sub_pos.mpr hm.2).ne'
  have h2n : 2 * n ≠ 0 := by omega
  have hrho₁ : lbupRho n (fun _ : Fin t ↦ m) m = 0 := by
    ext k; simp [lbupRho_apply, div_self hm0, zero_pow h2n, zero_pow (Nat.succ_ne_zero k.val)]
  have hrho₂ : lbupRho n (fun _ : Fin t ↦ 1 - m) (1 - m) = 0 := by
    ext k; simp [lbupRho_apply, div_self hm1, zero_pow h2n, zero_pow (Nat.succ_ne_zero k.val)]
  rw [lbupWealthBound_def, hrho₁, hrho₂,
    show lbupEta n (fun _ : Fin t ↦ m) m = 0 by simp [lbupEta_def, div_self hm0, zero_pow h2n],
    show lbupEta n (fun _ : Fin t ↦ 1 - m) (1 - m) = 0 by
      simp [lbupEta_def, div_self hm1, zero_pow h2n],
    zero_add, zero_add, zero_add, zero_add, ← lbupPriorDenom_def]
  exact div_self (lbupPriorDenom_pos n hm ρ₀₁ hη₀₁ ρ₀₂ hη₀₂).ne'

private lemma continuousOn_lbupRho {n t : ℕ} (y : Fin t → ℝ) :
    ContinuousOn (fun m : ℝ ↦ lbupRho n y m) (Set.Ioo (0 : ℝ) 1) := by
  rw [continuousOn_pi]; intro k; simp_rw [lbupRho_apply]
  refine continuousOn_finsetSum _ fun i _ ↦ ?_
  have hdiv : ContinuousOn (fun m : ℝ ↦ 1 - y i / m) (Set.Ioo (0 : ℝ) 1) :=
    continuousOn_const.sub (continuousOn_const.div continuousOn_id fun _ hm ↦ hm.1.ne')
  exact (hdiv.pow _).sub (hdiv.pow _)

private lemma continuousOn_lbupEta {n t : ℕ} (y : Fin t → ℝ) :
    ContinuousOn (fun m : ℝ ↦ lbupEta n y m) (Set.Ioo (0 : ℝ) 1) := by
  simp_rw [lbupEta_def]
  exact continuousOn_finsetSum _ fun i _ ↦
    (continuousOn_const.sub
      (continuousOn_const.div continuousOn_id fun _ (hm : _ ∈ Set.Ioo (0 : ℝ) 1) ↦ hm.1.ne')).pow _

/-- Parametric continuity of `m ↦ lbupWealthBound n m y ρ₀₁ η₀₁ ρ₀₂ η₀₂` on `Set.Ioo 0 1` when
`-1 < η₀₁` and `-1 < η₀₂`. -/
theorem continuousOn_lbupWealthBound (n : ℕ) {t : ℕ} (y : Fin t → ℝ)
    (ρ₀₁ : Fin (2 * n - 1) → ℝ) {η₀₁ : ℝ} (hη₀₁ : -1 < η₀₁)
    (ρ₀₂ : Fin (2 * n - 1) → ℝ) {η₀₂ : ℝ} (hη₀₂ : -1 < η₀₂) :
    ContinuousOn (fun m ↦ lbupWealthBound n m y ρ₀₁ η₀₁ ρ₀₂ η₀₂) (Set.Ioo 0 1) := by
  simp_rw [lbupWealthBound_def]
  have hflip : MapsTo (fun m : ℝ ↦ 1 - m) (Set.Ioo (0 : ℝ) 1) (Set.Ioo (0 : ℝ) 1) :=
    fun m hm ↦ ⟨sub_pos.mpr hm.2, sub_lt_self 1 hm.1⟩
  have hc_flip : ContinuousOn (fun m : ℝ ↦ 1 - m) (Set.Ioo (0 : ℝ) 1) :=
    continuousOn_const.sub continuousOn_id
  have hnorm₁ := continuousOn_expFamilyNorm (n := n) (s := Set.Ioo (0 : ℝ) 1)
    (ρ := fun m ↦ lbupRho n y m + ρ₀₁) (η := fun m ↦ lbupEta n y m + η₀₁)
    ((continuousOn_lbupRho y).add continuousOn_const)
    ((continuousOn_lbupEta y).add continuousOn_const)
    fun m _ ↦ by linarith [lbupEta_nonneg n y m]
  have hnorm₂ := continuousOn_expFamilyNorm (n := n) (s := Set.Ioo (0 : ℝ) 1)
    (ρ := fun m ↦ lbupRho n (fun i ↦ 1 - y i) (1 - m) + ρ₀₂)
    (η := fun m ↦ lbupEta n (fun i ↦ 1 - y i) (1 - m) + η₀₂)
    (((continuousOn_lbupRho (fun i ↦ 1 - y i)).comp hc_flip hflip).add continuousOn_const)
    (((continuousOn_lbupEta (fun i ↦ 1 - y i)).comp hc_flip hflip).add continuousOn_const)
    fun m _ ↦ by linarith [lbupEta_nonneg n (fun i ↦ 1 - y i) (1 - m)]
  have hden : ContinuousOn (fun m ↦ lbupPriorDenom n m ρ₀₁ η₀₁ ρ₀₂ η₀₂) (Set.Ioo (0 : ℝ) 1) := by
    simp_rw [lbupPriorDenom_def]
    exact (hc_flip.mul continuousOn_const).add (continuousOn_id.mul continuousOn_const)
  exact ((hc_flip.mul hnorm₁).add (continuousOn_id.mul hnorm₂)).div hden
    fun m hm ↦ (lbupPriorDenom_pos n hm ρ₀₁ hη₀₁ ρ₀₂ hη₀₂).ne'

/-- Mixture wealth lower bound for the order-`n` conjugate-prior portfolio: for `1 ≤ n`,
`m ∈ Set.Ioo 0 1`, `-1 < η₀₁, η₀₂`, `0 ≤ w₀`, and `y i ∈ Set.Icc 0 1`, `w₀ * lbupWealthBound`
lower-bounds the `lbupPriorMeasure`-mixture of `constBettorWealth` at odds `1 / m, 1 / (1 - m)`. -/
theorem lbupWealthBound_le_integral_constBettorWealth {n : ℕ} (hn : 1 ≤ n) {m : ℝ}
    (hm : m ∈ Set.Ioo 0 1) {t : ℕ} (y : Fin t → ℝ) (hy : ∀ i, y i ∈ Set.Icc 0 1)
    (ρ₀₁ : Fin (2 * n - 1) → ℝ) {η₀₁ : ℝ} (hη₀₁ : -1 < η₀₁)
    (ρ₀₂ : Fin (2 * n - 1) → ℝ) {η₀₂ : ℝ} (hη₀₂ : -1 < η₀₂) {w₀ : ℝ} (hw₀ : 0 ≤ w₀) :
    w₀ * lbupWealthBound n m y ρ₀₁ η₀₁ ρ₀₂ η₀₂ ≤
      ∫ b, constBettorWealth w₀ b (1 / m) (1 / (1 - m)) y
        ∂lbupPriorMeasure n m ρ₀₁ η₀₁ ρ₀₂ η₀₂ := by
  have hη₁ : -1 < lbupEta n y m + η₀₁ := by linarith [lbupEta_nonneg n y m]
  have hη₂ : -1 < lbupEta n (fun i ↦ 1 - y i) (1 - m) + η₀₂ := by
    linarith [lbupEta_nonneg n (fun i ↦ 1 - y i) (1 - m)]
  let P : ℝ → ℝ := fun b ↦ ∏ i : Fin t, (b * (y i / m) + (1 - b) * ((1 - y i) / (1 - m)))
  have hrhs : (fun b ↦ lbupPriorDensity n m ρ₀₁ η₀₁ ρ₀₂ η₀₂ b *
        constBettorWealth w₀ b (1 / m) (1 / (1 - m)) y) =
      fun b ↦ (w₀ / lbupPriorDenom n m ρ₀₁ η₀₁ ρ₀₂ η₀₂) *
        (lbupPriorUnnorm n m ρ₀₁ η₀₁ ρ₀₂ η₀₂ b * P b) := by
    ext b; rw [lbupPriorDensity_apply, constBettorWealth_def]
    rw [show (∏ i : Fin t, (1 / m * y i * b + 1 / (1 - m) * (1 - y i) * (1 - b))) = P b from
      Finset.prod_congr rfl fun i _ ↦ by ring]; ring
  rw [integral_lbupPriorMeasure_eq n hm, hrhs, integral_const_mul, lbupWealthBound_def,
    ← lbupPriorDenom_def, ← setIntegral_lbupPriorUnnorm_Ioo n hm _ hη₁ _ hη₂, mul_div_left_comm,
    mul_comm _ (w₀ / lbupPriorDenom n m ρ₀₁ η₀₁ ρ₀₂ η₀₂)]
  refine mul_le_mul_of_nonneg_left (setIntegral_mono_on
    (integrableOn_lbupPriorUnnorm_Ioo n hm _ hη₁ _ hη₂)
    ((integrableOn_lbupPriorUnnorm_Ioo n hm ρ₀₁ hη₀₁ ρ₀₂ hη₀₂).mul_continuousOn_of_subset
      (Continuous.continuousOn (by dsimp [P]; fun_prop))
      measurableSet_Ioo isCompact_Icc Ioo_subset_Icc_self)
    measurableSet_Ioo fun b hb ↦ le_trans ?_ (mul_le_mul_of_nonneg_left
      (prod_twoHorseGain_ge_expFamilyKernel hn hm ⟨hb.1.le, hb.2.le⟩ y hy)
      (lbupPriorUnnorm_nonneg n hm ρ₀₁ η₀₁ ρ₀₂ η₀₂ b)))
    (div_nonneg hw₀ (lbupPriorDenom_pos n hm ρ₀₁ hη₀₁ ρ₀₂ hη₀₂).le)
  by_cases hbm : m < b
  · have hmem : b ∈ Set.Ioo m 1 := ⟨hbm, hb.2⟩
    have hnot : b ∉ Set.Ioc 0 m := fun h ↦ not_le_of_gt hbm h.2
    simp only [lbupPriorUnnorm_apply, Set.indicator_of_mem hmem, Set.indicator_of_notMem hnot,
      add_zero]
    rw [← expFamilyKernel_mul n (lbupRho n y m) ρ₀₁ (lbupEta n y m) η₀₁
      (div_pos (sub_pos.mpr hb.2) (sub_pos.mpr hm.2)), mul_comm]
  · have hmem : b ∈ Set.Ioc 0 m := ⟨hb.1, not_lt.mp hbm⟩
    have hnot : b ∉ Set.Ioo m 1 := fun h ↦ hbm h.1
    simp only [lbupPriorUnnorm_apply, Set.indicator_of_notMem hnot, Set.indicator_of_mem hmem,
      zero_add]
    rw [← expFamilyKernel_mul n (lbupRho n (fun i ↦ 1 - y i) (1 - m)) ρ₀₂
      (lbupEta n (fun i ↦ 1 - y i) (1 - m)) η₀₂ (div_pos hb.1 hm.1), mul_comm]

/-! ### Section 4: General-Hyperparameter Convex-Numerator and Sublevel Convexity -/

/-- Exact change-of-variables formula for `lbupPriorDenom` times the `lbupPriorMeasure`-mixture
of `constBettorWealth 1 · (1 / m) (1 / (1 - m)) y` when `m ∈ Set.Ioo 0 1` and `-1 < η₀₁, η₀₂`. -/
theorem lbupPriorDenom_mul_integral_constBettorWealth_eq (n : ℕ) {m : ℝ}
    (hm : m ∈ Set.Ioo 0 1) {t : ℕ} (y : Fin t → ℝ)
    (ρ₀₁ : Fin (2 * n - 1) → ℝ) {η₀₁ : ℝ} (hη₀₁ : -1 < η₀₁)
    (ρ₀₂ : Fin (2 * n - 1) → ℝ) {η₀₂ : ℝ} (hη₀₂ : -1 < η₀₂) :
    lbupPriorDenom n m ρ₀₁ η₀₁ ρ₀₂ η₀₂ * ∫ b, constBettorWealth 1 b (1 / m) (1 / (1 - m)) y
        ∂lbupPriorMeasure n m ρ₀₁ η₀₁ ρ₀₂ η₀₂ =
      (∫ x in Set.Ioo (0 : ℝ) 1,
          ((1 - m) * ∏ i : Fin t, (x + (1 - x) * (y i / m))) * expFamilyKernel n ρ₀₁ η₀₁ x) +
        ∫ x in Set.Ioo (0 : ℝ) 1,
          (m * ∏ i : Fin t, (x + (1 - x) * ((1 - y i) / (1 - m)))) *
            expFamilyKernel n ρ₀₂ η₀₂ x := by
  have hm0 : m ≠ 0 := hm.1.ne'; have hm1 : 1 - m ≠ 0 := (sub_pos.mpr hm.2).ne'
  let f₁ : ℝ → ℝ := fun x ↦
    (∏ i : Fin t, (x + (1 - x) * (y i / m))) * expFamilyKernel n ρ₀₁ η₀₁ x
  let f₂ : ℝ → ℝ := fun x ↦
    (∏ i : Fin t, (x + (1 - x) * ((1 - y i) / (1 - m)))) * expFamilyKernel n ρ₀₂ η₀₂ x
  have hint_f₁ : IntegrableOn f₁ (Set.Ioo (0 : ℝ) 1) volume :=
    ((integrableOn_expFamilyKernel_iff n ρ₀₁ η₀₁).mpr hη₀₁).continuousOn_mul_of_subset
      (Continuous.continuousOn (by fun_prop)) isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self
  have hint_f₂ : IntegrableOn f₂ (Set.Ioo (0 : ℝ) 1) volume :=
    ((integrableOn_expFamilyKernel_iff n ρ₀₂ η₀₂).mpr hη₀₂).continuousOn_mul_of_subset
      (Continuous.continuousOn (by fun_prop)) isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self
  rw [integral_lbupPriorMeasure_eq n hm, ← integral_const_mul]
  have hcongr : (fun b ↦ lbupPriorDenom n m ρ₀₁ η₀₁ ρ₀₂ η₀₂ *
        (lbupPriorDensity n m ρ₀₁ η₀₁ ρ₀₂ η₀₂ b * constBettorWealth 1 b (1 / m) (1 / (1 - m)) y)) =
      fun b ↦ (Set.Ioo m 1).indicator (fun b' ↦ f₁ ((1 - b') / (1 - m))) b +
        (Set.Ioc 0 m).indicator (fun b' ↦ f₂ (b' / m)) b := by
    ext b; rw [lbupPriorDensity_apply, ← mul_assoc,
      mul_div_cancel₀ _ (lbupPriorDenom_pos n hm ρ₀₁ hη₀₁ ρ₀₂ hη₀₂).ne',
      lbupPriorUnnorm_apply, constBettorWealth_def, one_mul, add_mul]
    congr 1
    · by_cases hb : b ∈ Set.Ioo m 1
      · rw [Set.indicator_of_mem hb, Set.indicator_of_mem hb]; dsimp [f₁]; rw [mul_comm]
        exact congrArg (· * _) (Finset.prod_congr rfl fun i _ ↦ by field_simp [hm0, hm1]; ring)
      · simp [Set.indicator_of_notMem hb]
    · by_cases hb : b ∈ Set.Ioc 0 m
      · rw [Set.indicator_of_mem hb, Set.indicator_of_mem hb]; dsimp [f₂]; rw [mul_comm]
        exact congrArg (· * _) (Finset.prod_congr rfl fun i _ ↦ by field_simp [hm0, hm1]; ring)
      · simp [Set.indicator_of_notMem hb]
  rw [hcongr, setIntegral_indicator_sum hm ((integrableOn_comp_upper_iff hm).mpr hint_f₁)
      ((integrableOn_comp_lower_iff hm).mpr hint_f₂),
    setIntegral_comp_upper f₁ hm, setIntegral_comp_lower f₂ hm,
    ← integral_const_mul, ← integral_const_mul]
  simp only [f₁, f₂, mul_assoc]

private lemma antitone_convex_mul {S : Set ℝ} (hS : Convex ℝ S) {f g : ℝ → ℝ}
    (hf_nn : ∀ m ∈ S, 0 ≤ f m) (hg_nn : ∀ m ∈ S, 0 ≤ g m)
    (hf_anti : AntitoneOn f S) (hg_anti : AntitoneOn g S)
    (hf_conv : ConvexOn ℝ S f) (hg_conv : ConvexOn ℝ S g) :
    (∀ m ∈ S, 0 ≤ f m * g m) ∧ AntitoneOn (fun m ↦ f m * g m) S ∧
      ConvexOn ℝ S (fun m ↦ f m * g m) := by
  refine ⟨fun m hm ↦ mul_nonneg (hf_nn m hm) (hg_nn m hm),
    fun u hu v hv huv ↦ mul_le_mul (hf_anti hu hv huv) (hg_anti hu hv huv)
      (hg_nn v hv) (hf_nn u hu), ⟨hS, fun u hu v hv a b ha hb hab ↦ ?_⟩⟩
  have hw := hS hu hv ha hb hab; have h1 := hf_conv.2 hu hv ha hb hab
  have h2 := hg_conv.2 hu hv ha hb hab; simp only [smul_eq_mul] at hw h1 h2 ⊢
  have hprod := mul_le_mul h1 h2 (hg_nn _ hw)
    (add_nonneg (mul_nonneg ha (hf_nn u hu)) (mul_nonneg hb (hf_nn v hv)))
  have hdiff : 0 ≤ (f u - f v) * (g u - g v) := by
    rcases le_total u v with huv | hvu
    · exact mul_nonneg (sub_nonneg.mpr (hf_anti hu hv huv)) (sub_nonneg.mpr (hg_anti hu hv huv))
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hf_anti hv hu hvu))
        (sub_nonpos.mpr (hg_anti hv hu hvu))
  have halg : (a + b) * (a * (f u * g u) + b * (f v * g v)) -
      (a * f u + b * f v) * (a * g u + b * g v) = a * b * ((f u - f v) * (g u - g v)) := by ring
  rw [hab, one_mul] at halg; linarith [mul_nonneg (mul_nonneg ha hb) hdiff]

private lemma convexOn_inv_Ioo : ConvexOn ℝ (Set.Ioo (0 : ℝ) 1) (fun m ↦ 1 / m) := by
  refine ⟨convex_Ioo 0 1, fun u hu v hv a b ha hb hab ↦ ?_⟩
  have hw : a • u + b • v ∈ Set.Ioo (0 : ℝ) 1 := (convex_Ioo 0 1) hu hv ha hb hab
  simp only [smul_eq_mul] at hw ⊢
  have hu0 : 0 < u := hu.1; have hv0 : 0 < v := hv.1; have hw0 : 0 < a * u + b * v := hw.1
  have hdiff : a * (1 / u) + b * (1 / v) - 1 / (a * u + b * v) =
      (a * b * (u - v) ^ 2) / (u * v * (a * u + b * v)) := by
    calc a * (1 / u) + b * (1 / v) - 1 / (a * u + b * v)
        = ((a * u + b * v) * (a * v + b * u) - 1 * (u * v)) /
            (u * v * (a * u + b * v)) := by field_simp
      _ = (a * b * (u - v) ^ 2) / (u * v * (a * u + b * v)) := by
          rw [show (1 : ℝ) = (a + b) ^ 2 by rw [hab]; norm_num]; ring
  linarith [show 0 ≤ (a * b * (u - v) ^ 2) / (u * v * (a * u + b * v)) by positivity]

private lemma convexOn_upper_branch_prod {t : ℕ} (y : Fin t → ℝ) (hy : ∀ i, 0 ≤ y i)
    {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) : ConvexOn ℝ (Set.Ioo (0 : ℝ) 1)
      (fun m ↦ (1 - m) * ∏ i : Fin t, (x + (1 - x) * (y i / m))) := by
  have hS : Convex ℝ (Set.Ioo (0 : ℝ) 1) := convex_Ioo 0 1
  have hprod : ∀ s : Finset (Fin t),
      (∀ m ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ ∏ i ∈ s, (x + (1 - x) * (y i / m))) ∧
        AntitoneOn (fun m ↦ ∏ i ∈ s, (x + (1 - x) * (y i / m))) (Set.Ioo (0 : ℝ) 1) ∧
        ConvexOn ℝ (Set.Ioo (0 : ℝ) 1) (fun m ↦ ∏ i ∈ s, (x + (1 - x) * (y i / m))) := by
    intro s; classical
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.prod_empty]
      exact ⟨fun _ _ ↦ zero_le_one, antitoneOn_const, convexOn_const (1 : ℝ) hS⟩
    | insert i s his ih =>
      simp_rw [Finset.prod_insert his]
      have hc_nn : 0 ≤ (1 - x) * y i := mul_nonneg (sub_nonneg.mpr hx.2.le) (hy i)
      have hfac_eq : (fun m : ℝ ↦ x + (1 - x) * (y i / m)) =
          fun m ↦ x + ((1 - x) * y i) * (1 / m) := by ext m; ring
      refine antitone_convex_mul hS
        (fun m hm ↦ add_nonneg hx.1.le
          (mul_nonneg (sub_nonneg.mpr hx.2.le) (div_nonneg (hy i) hm.1.le))) ih.1
        (hfac_eq ▸ fun u hu v _ huv ↦
          add_le_add_right (mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le hu.1 huv) hc_nn) x)
        ih.2.1 (hfac_eq ▸ (convexOn_const x hS).add (convexOn_inv_Ioo.smul hc_nn)) ih.2.2
  exact (antitone_convex_mul hS (fun _ hm ↦ sub_nonneg.mpr hm.2.le) (hprod Finset.univ).1
    (fun _ _ _ _ huv ↦ sub_le_sub_left huv 1) (hprod Finset.univ).2.1
    ⟨hS, fun u _ v _ a b _ _ hab ↦ by simp only [smul_eq_mul]; linarith⟩
    (hprod Finset.univ).2.2).2.2

private lemma convexOn_integral_upper_branch (n : ℕ) {t : ℕ} (y : Fin t → ℝ)
    (hy : ∀ i, 0 ≤ y i) (ρ₀ : Fin (2 * n - 1) → ℝ) {η₀ : ℝ} (hη₀ : -1 < η₀) :
    ConvexOn ℝ (Set.Ioo (0 : ℝ) 1) (fun m ↦ ∫ x in Set.Ioo (0 : ℝ) 1,
      ((1 - m) * ∏ i : Fin t, (x + (1 - x) * (y i / m))) * expFamilyKernel n ρ₀ η₀ x) := by
  let G : ℝ → ℝ → ℝ := fun m x ↦
    ((1 - m) * ∏ i : Fin t, (x + (1 - x) * (y i / m))) * expFamilyKernel n ρ₀ η₀ x
  have hint : ∀ m, IntegrableOn (G m) (Set.Ioo (0 : ℝ) 1) volume := fun m ↦
    ((integrableOn_expFamilyKernel_iff n ρ₀ η₀).mpr hη₀).continuousOn_mul_of_subset
      (Continuous.continuousOn (by fun_prop)) isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self
  refine ⟨convex_Ioo 0 1, fun u hu v hv a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]; rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add ((hint u).const_mul a) ((hint v).const_mul b)]
  refine setIntegral_mono_on (hint (a * u + b * v))
    (((hint u).const_mul a).add ((hint v).const_mul b)) measurableSet_Ioo fun x hx ↦ ?_
  have hconv := (convexOn_upper_branch_prod y hy hx).2 hu hv ha hb hab
  simp only [smul_eq_mul] at hconv
  have hmul := mul_le_mul_of_nonneg_right hconv (expFamilyKernel_nonneg ρ₀ η₀ hx.1.le)
  dsimp [G]; linarith

/-- For `-1 < η₀₁, η₀₂` and outcomes `y i ∈ Set.Icc 0 1`, the numerator
`m ↦ lbupPriorDenom * ∫ constBettorWealth 1 b (1 / m) (1 / (1 - m)) y ∂lbupPriorMeasure`
is convex on `Set.Ioo 0 1`. -/
theorem convexOn_lbupPriorDenom_mul_integral_constBettorWealth (n : ℕ) {t : ℕ}
    (y : Fin t → ℝ) (hy : ∀ i, y i ∈ Set.Icc 0 1)
    (ρ₀₁ : Fin (2 * n - 1) → ℝ) {η₀₁ : ℝ} (hη₀₁ : -1 < η₀₁)
    (ρ₀₂ : Fin (2 * n - 1) → ℝ) {η₀₂ : ℝ} (hη₀₂ : -1 < η₀₂) :
    ConvexOn ℝ (Set.Ioo (0 : ℝ) 1) (fun m ↦ lbupPriorDenom n m ρ₀₁ η₀₁ ρ₀₂ η₀₂ *
      ∫ b, constBettorWealth 1 b (1 / m) (1 / (1 - m)) y
        ∂lbupPriorMeasure n m ρ₀₁ η₀₁ ρ₀₂ η₀₂) := by
  have h₁ := convexOn_integral_upper_branch n y (fun i ↦ (hy i).1) ρ₀₁ hη₀₁
  have h₂_base := convexOn_integral_upper_branch n (fun i ↦ 1 - y i)
    (fun i ↦ sub_nonneg.mpr (hy i).2) ρ₀₂ hη₀₂
  have h₂ : ConvexOn ℝ (Set.Ioo (0 : ℝ) 1) (fun m ↦ ∫ x in Set.Ioo (0 : ℝ) 1,
      (m * ∏ i : Fin t, (x + (1 - x) * ((1 - y i) / (1 - m)))) *
        expFamilyKernel n ρ₀₂ η₀₂ x) := by
    refine ⟨convex_Ioo 0 1, fun u hu v hv a b ha hb hab ↦ ?_⟩
    have step := h₂_base.2 ⟨sub_pos.mpr hu.2, sub_lt_self 1 hu.1⟩
      ⟨sub_pos.mpr hv.2, sub_lt_self 1 hv.1⟩ ha hb hab
    simp only [smul_eq_mul] at step ⊢
    rw [show a * (1 - u) + b * (1 - v) = 1 - (a * u + b * v) by linarith] at step
    simpa only [sub_sub_cancel] using step
  exact (h₁.add h₂).congr fun m hm ↦
    (lbupPriorDenom_mul_integral_constBettorWealth_eq n hm y ρ₀₁ hη₀₁ ρ₀₂ hη₀₂).symm

/-- For `-1 < η₀₁, η₀₂`, outcomes `y i ∈ Set.Icc 0 1`, and any threshold `c : ℝ`, the strict
sublevel set of `m ↦ ∫ constBettorWealth 1 b (1 / m) (1 / (1 - m)) y ∂lbupPriorMeasure` on
`Set.Ioo 0 1` is convex. -/
theorem convex_sublevel_integral_constBettorWealth_lbupPriorMeasure (n : ℕ) {t : ℕ}
    (y : Fin t → ℝ) (hy : ∀ i, y i ∈ Set.Icc 0 1)
    (ρ₀₁ : Fin (2 * n - 1) → ℝ) {η₀₁ : ℝ} (hη₀₁ : -1 < η₀₁)
    (ρ₀₂ : Fin (2 * n - 1) → ℝ) {η₀₂ : ℝ} (hη₀₂ : -1 < η₀₂) (c : ℝ) :
    Convex ℝ {m ∈ Set.Ioo (0 : ℝ) 1 | (∫ b, constBettorWealth 1 b (1 / m) (1 / (1 - m)) y
      ∂lbupPriorMeasure n m ρ₀₁ η₀₁ ρ₀₂ η₀₂) < c} := by
  have hconv := convexOn_lbupPriorDenom_mul_integral_constBettorWealth n y hy ρ₀₁ hη₀₁ ρ₀₂ hη₀₂
  intro u hu v hv a b ha hb hab
  have hw_mem : a • u + b • v ∈ Set.Ioo (0 : ℝ) 1 := (convex_Ioo 0 1) hu.1 hv.1 ha hb hab
  refine ⟨hw_mem, ?_⟩
  have hstep := hconv.2 hu.1 hv.1 ha hb hab; simp only [smul_eq_mul] at hw_mem hstep ⊢
  have hdu := mul_lt_mul_of_pos_left hu.2 (lbupPriorDenom_pos n hu.1 ρ₀₁ hη₀₁ ρ₀₂ hη₀₂)
  have hdv := mul_lt_mul_of_pos_left hv.2 (lbupPriorDenom_pos n hv.1 ρ₀₁ hη₀₁ ρ₀₂ hη₀₂)
  have hdw_pos := lbupPriorDenom_pos n hw_mem ρ₀₁ hη₀₁ ρ₀₂ hη₀₂
  have hden_aff : a * lbupPriorDenom n u ρ₀₁ η₀₁ ρ₀₂ η₀₂ +
      b * lbupPriorDenom n v ρ₀₁ η₀₁ ρ₀₂ η₀₂ =
      lbupPriorDenom n (a * u + b * v) ρ₀₁ η₀₁ ρ₀₂ η₀₂ := by
    simp only [lbupPriorDenom_def]; linear_combination expFamilyNorm n ρ₀₁ η₀₁ * hab
  rcases ha.eq_or_lt with rfl | ha_pos
  · rw [zero_add] at hab; subst hab
    simp only [zero_mul, one_mul, zero_add] at hstep hdw_pos ⊢
    exact lt_of_mul_lt_mul_left (hstep.trans_lt hdv) hdw_pos.le
  · refine lt_of_mul_lt_mul_left (hstep.trans_lt ?_) hdw_pos.le
    linarith [mul_lt_mul_of_pos_left hdu ha_pos, mul_le_mul_of_nonneg_left hdv.le hb,
      show a * (lbupPriorDenom n u ρ₀₁ η₀₁ ρ₀₂ η₀₂ * c) +
          b * (lbupPriorDenom n v ρ₀₁ η₀₁ ρ₀₂ η₀₂ * c) =
        (a * lbupPriorDenom n u ρ₀₁ η₀₁ ρ₀₂ η₀₂ +
          b * lbupPriorDenom n v ρ₀₁ η₀₁ ρ₀₂ η₀₂) * c by ring, congrArg (· * c) hden_aff]

end Papers.arxiv_2207_12382

end
