module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gaspard Beugnot, Julien Mairal, Alessandro
   Rudi, "On the Benefits of Large Learning Rates for Kernel Methods", arXiv:2202.13733 (v1),
   https://arxiv.org/abs/2202.13733. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Sign
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Papers.arxiv_2202_13733.SamplingOperators

import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Real

/-!
# RKHS Binary Classification Optimality and Population Covariance

Population binary classification error, population square-loss risk, RKHS norm proxy loss,
low-noise margin conditions, statistical optimality under strict Hilbert-norm proximity, population
covariance operators, excess square-loss risk decomposition, and a concrete noisy two-class RKHS
witness for `arXiv:2202.13733v1` under standard Lean axioms.

## Main declarations
- `binaryClassifierError`, `binaryTestError`, `rkhsPopLoss`, `rkhsRegPopLoss`, `hilbertPopLoss`,
  `hilbertPopLoss_eq_populationLoss_id`: population binary error, square-loss risk, regularized
  population risk, and RKHS Hilbert-norm proxy loss.
- `omegaPos`, `omegaNeg`, `StrongMarginCondition`, `PopOptimumMargin`,
  `popOptimumMargin_of_abs_sub_le`, `sign_eq_of_norm_sub_lt`,
  `small_hilbert_norm_zero_test_error`, `small_hilbert_norm_statistically_optimal`: positive and
  negative margin regions, low-noise margin assumptions, pointwise sign recovery, zero test error in
  the separable regime, and Bayes-risk optimality in the general noisy binary regime.
- `popCovOp`, `inner_popCovOp`, `opNormSq_popCovOp`, `isSelfAdjoint_popCovOp`,
  `isPositive_popCovOp`, `integrable_rankOne_rkhsFeature`, `rkhsPopLoss_sub_eq_populationLoss`,
  `rkhsPopLoss_sub_sInf_eq_populationLoss`: Bochner-integrated population covariance operator and
  excess population square-loss risk identity.
- `exists_noisy_two_class_rkhs_witness`: concrete two-class RKHS witness over `Bool` with noisy
  labels achieving nonzero Bayes risk `1 / 8` and zero excess classification error.

## Source correspondence
- `arXiv:2202.13733v1`, `main.tex` (`\label{ex:intro_classif}` lines 83–102,
  `\label{sec:application_kernel_low_noise}`, `\label{eq:def_test_error}` line 460,
  `\label{eq:def_pop_loss}` line 465, `\label{eq:def_empirical_risk_quadratic}` line 479);
  `sections/appendix.tex` (`\label{sec:appendix_low_noise_loucas_results}` lines 34–94,
  `\label{asmpt:strong_margin_condition_a1}`,
  `\label{asmpt:statistical_optimality_empirical_loss_a4}`, `\label{eq:def_Omega_space_pos_neg}`,
  `\label{lem:small_hilbert_norm_statistically_optimal}`,
  `\label{sec:appendix_comparison_spectral_filters}` lines 96–112,
  `\label{eq:def_population_covariance}`).

## Formalization notes
1. **Strict Hilbert-norm proximity (`sections/appendix.tex`
   `\label{lem:small_hilbert_norm_statistically_optimal}` line 74, `arXiv:2202.13733v1`)**: The
   weak inequality `‖θ - νStar‖ ≤ δ / (2 * C_K)` permits `θ(x) = 0` at equality, where
   `Real.sign 0 = 0 ≠ ±1`; strict proximity `‖θ - νStar‖ < δ / (2 * C_K)` gives strict sign
   separation and zero excess classification error (`sign_eq_of_norm_sub_lt`,
   `small_hilbert_norm_zero_test_error`, `small_hilbert_norm_statistically_optimal`). Also,
   `\label{asmpt:strong_margin_condition_a1}` writes `g*(x) ≥ δ`, whereas two-class classification
   on `Ω_+ ∪ Ω_-` (lines 64–91) uses `|g*(x)| ≥ δ` (`StrongMarginCondition`), implied by
   `g*(x) ≥ δ` via `strongMarginCondition_of_ge`.
-/

public section
open scoped InnerProductSpace ENNReal NNReal
namespace Papers.arxiv_2202_13733

section PopulationLosses
section ClassifierError
variable {X : Type*} [MeasurableSpace X]
/-- Population binary classification error `ρ.real {p | Real.sign (f p.1) ≠ p.2}` of `f : X → ℝ`. -/
noncomputable def binaryClassifierError (ρ : MeasureTheory.Measure (X × ℝ)) (f : X → ℝ) : ℝ :=
  ρ.real {p : X × ℝ | Real.sign (f p.1) ≠ p.2}
/-- Definitional unfolding of `binaryClassifierError`. -/
theorem binaryClassifierError_def (ρ : MeasureTheory.Measure (X × ℝ)) (f : X → ℝ) :
    binaryClassifierError ρ f = ρ.real {p : X × ℝ | Real.sign (f p.1) ≠ p.2} := by rfl
/-- Nonnegativity of `binaryClassifierError`. -/
@[simp] theorem binaryClassifierError_nonneg (ρ : MeasureTheory.Measure (X × ℝ)) (f : X → ℝ) :
    0 ≤ binaryClassifierError ρ f := by
  rw [binaryClassifierError_def]; exact MeasureTheory.measureReal_nonneg
/-- Upper bound `binaryClassifierError ρ f ≤ 1` when `ρ` is a probability measure. -/
theorem binaryClassifierError_le_one (ρ : MeasureTheory.Measure (X × ℝ))
    [MeasureTheory.IsProbabilityMeasure ρ] (f : X → ℝ) :
    binaryClassifierError ρ f ≤ 1 := by
  rw [binaryClassifierError_def, ← MeasureTheory.isProbabilityMeasure_iff_real.mp ‹_›]
  exact MeasureTheory.measureReal_mono (Set.subset_univ _)
end ClassifierError

section RKHSPopulationLosses
variable {X : Type*} (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [RKHS ℝ H X ℝ]
  [MeasurableSpace X]
/-- Population binary classification test error of an RKHS predictor `θ : H` under `ρ`. -/
noncomputable def binaryTestError (ρ : MeasureTheory.Measure (X × ℝ)) (θ : H) : ℝ :=
  binaryClassifierError ρ θ
/-- Definitional unfolding of `binaryTestError`. -/
theorem binaryTestError_def (ρ : MeasureTheory.Measure (X × ℝ)) (θ : H) :
    binaryTestError H ρ θ = binaryClassifierError ρ θ := by rfl
/-- Nonnegativity of `binaryTestError`. -/
@[simp] theorem binaryTestError_nonneg (ρ : MeasureTheory.Measure (X × ℝ)) (θ : H) :
    0 ≤ binaryTestError H ρ θ := by
  rw [binaryTestError_def]; exact binaryClassifierError_nonneg ρ θ
/-- Upper bound `binaryTestError H ρ θ ≤ 1` when `ρ` is a probability measure. -/
theorem binaryTestError_le_one (ρ : MeasureTheory.Measure (X × ℝ))
    [MeasureTheory.IsProbabilityMeasure ρ] (θ : H) :
    binaryTestError H ρ θ ≤ 1 := by
  rw [binaryTestError_def]; exact binaryClassifierError_le_one ρ θ
/-- The range of `binaryTestError H ρ` is bounded below by `0`. -/
theorem bddBelow_range_binaryTestError (ρ : MeasureTheory.Measure (X × ℝ)) :
    BddBelow (Set.range (binaryTestError H ρ)) :=
  ⟨0, by rintro y ⟨θ, rfl⟩; exact binaryTestError_nonneg H ρ θ⟩
/-- Nonnegativity of the infimum binary test error `sInf (Set.range (binaryTestError H ρ))`. -/
theorem sInf_range_binaryTestError_nonneg (ρ : MeasureTheory.Measure (X × ℝ)) :
    0 ≤ sInf (Set.range (binaryTestError H ρ)) :=
  le_csInf ⟨binaryTestError H ρ 0, 0, rfl⟩
    (by rintro y ⟨θ, rfl⟩; exact binaryTestError_nonneg H ρ θ)
/-- Population square-loss risk `∫ p, (1 / 2) * (θ p.1 - p.2) ^ 2 ∂ρ` on an RKHS `H`. -/
noncomputable def rkhsPopLoss (ρ : MeasureTheory.Measure (X × ℝ)) (θ : H) : ℝ :=
  ∫ p : X × ℝ, (1 / 2 : ℝ) * (θ p.1 - p.2) ^ 2 ∂ρ
/-- Definitional unfolding of `rkhsPopLoss`. -/
theorem rkhsPopLoss_def (ρ : MeasureTheory.Measure (X × ℝ)) (θ : H) :
    rkhsPopLoss H ρ θ = ∫ p : X × ℝ, (1 / 2 : ℝ) * (θ p.1 - p.2) ^ 2 ∂ρ := by rfl
/-- Nonnegativity of `rkhsPopLoss H ρ θ`. -/
theorem rkhsPopLoss_nonneg (ρ : MeasureTheory.Measure (X × ℝ)) (θ : H) :
    0 ≤ rkhsPopLoss H ρ θ := by
  rw [rkhsPopLoss_def]; exact MeasureTheory.integral_nonneg fun p ↦ by positivity
/-- The range of `rkhsPopLoss H ρ` is bounded below by `0`. -/
theorem bddBelow_range_rkhsPopLoss (ρ : MeasureTheory.Measure (X × ℝ)) :
    BddBelow (Set.range (rkhsPopLoss H ρ)) :=
  ⟨0, by rintro y ⟨θ, rfl⟩; exact rkhsPopLoss_nonneg H ρ θ⟩
/-- Tikhonov-regularized population square-loss risk `rkhsPopLoss H ρ θ + (lam / 2) * ‖θ‖ ^ 2`. -/
noncomputable def rkhsRegPopLoss (ρ : MeasureTheory.Measure (X × ℝ)) (lam : ℝ) (θ : H) : ℝ :=
  rkhsPopLoss H ρ θ + (lam / 2) * ‖θ‖ ^ 2
/-- Definitional unfolding of `rkhsRegPopLoss`. -/
theorem rkhsRegPopLoss_def (ρ : MeasureTheory.Measure (X × ℝ)) (lam : ℝ) (θ : H) :
    rkhsRegPopLoss H ρ lam θ = rkhsPopLoss H ρ θ + (lam / 2) * ‖θ‖ ^ 2 := by rfl
/-- Reduction of `rkhsRegPopLoss` at `lam = 0` to `rkhsPopLoss`. -/
@[simp] theorem rkhsRegPopLoss_zero (ρ : MeasureTheory.Measure (X × ℝ)) (θ : H) :
    rkhsRegPopLoss H ρ 0 θ = rkhsPopLoss H ρ θ := by simp [rkhsRegPopLoss_def]
/-- Nonnegativity of `rkhsRegPopLoss H ρ lam θ` when `0 ≤ lam`. -/
theorem rkhsRegPopLoss_nonneg (ρ : MeasureTheory.Measure (X × ℝ)) {lam : ℝ} (hlam : 0 ≤ lam)
    (θ : H) : 0 ≤ rkhsRegPopLoss H ρ lam θ := by
  rw [rkhsRegPopLoss_def]; exact add_nonneg (rkhsPopLoss_nonneg H ρ θ) (by positivity)
end RKHSPopulationLosses

section HilbertProxyLoss
variable {H : Type*} [NormedAddCommGroup H]
/-- Norm-squared proxy loss `(1 / 2) * ‖θ - νStar‖ ^ 2` around `νStar : H`. -/
noncomputable def hilbertPopLoss (νStar θ : H) : ℝ := (1 / 2 : ℝ) * ‖θ - νStar‖ ^ 2
/-- Definitional unfolding of `hilbertPopLoss`. -/
theorem hilbertPopLoss_def (νStar θ : H) :
    hilbertPopLoss νStar θ = (1 / 2 : ℝ) * ‖θ - νStar‖ ^ 2 := by rfl
/-- Nonnegativity of `hilbertPopLoss νStar θ`. -/
theorem hilbertPopLoss_nonneg (νStar θ : H) : 0 ≤ hilbertPopLoss νStar θ := by
  rw [hilbertPopLoss_def]; positivity
/-- Identification of `hilbertPopLoss` with `populationLoss (ContinuousLinearMap.id ℝ H)`. -/
@[simp] theorem hilbertPopLoss_eq_populationLoss_id [InnerProductSpace ℝ H] (νStar θ : H) :
    hilbertPopLoss νStar θ = populationLoss (ContinuousLinearMap.id ℝ H) νStar θ := by
  rw [hilbertPopLoss_def, populationLoss_def, opNormSq_def, ContinuousLinearMap.id_apply,
    real_inner_self_eq_norm_sq]
end HilbertProxyLoss
end PopulationLosses

section LowNoiseClassification
section MarginSets
variable {X : Type*}
/-- Positive margin region `{x | δ ≤ gStar x}` for a regression function `gStar : X → ℝ`. -/
def omegaPos (gStar : X → ℝ) (δ : ℝ) : Set X := {x | δ ≤ gStar x}
/-- Definitional unfolding of `omegaPos`. -/
theorem omegaPos_def (gStar : X → ℝ) (δ : ℝ) : omegaPos gStar δ = {x | δ ≤ gStar x} := by rfl
/-- Membership characterization for `omegaPos`. -/
@[simp, grind =] theorem mem_omegaPos_iff (gStar : X → ℝ) (δ : ℝ) (x : X) :
    x ∈ omegaPos gStar δ ↔ δ ≤ gStar x := Iff.rfl
/-- Negative margin region `{x | gStar x ≤ -δ}` for a regression function `gStar : X → ℝ`. -/
def omegaNeg (gStar : X → ℝ) (δ : ℝ) : Set X := {x | gStar x ≤ -δ}
/-- Definitional unfolding of `omegaNeg`. -/
theorem omegaNeg_def (gStar : X → ℝ) (δ : ℝ) : omegaNeg gStar δ = {x | gStar x ≤ -δ} := by rfl
/-- Membership characterization for `omegaNeg`. -/
@[simp, grind =] theorem mem_omegaNeg_iff (gStar : X → ℝ) (δ : ℝ) (x : X) :
    x ∈ omegaNeg gStar δ ↔ gStar x ≤ -δ := Iff.rfl
/-- Equivalence between `δ ≤ |gStar x|` and membership in `omegaPos gStar δ ∪ omegaNeg gStar δ`. -/
theorem abs_ge_iff_mem_omegaPos_or_omegaNeg (gStar : X → ℝ) (δ : ℝ) (x : X) :
    δ ≤ |gStar x| ↔ x ∈ omegaPos gStar δ ∪ omegaNeg gStar δ := by
  rw [le_abs, Set.mem_union, mem_omegaPos_iff, mem_omegaNeg_iff]
  exact or_congr_right ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
/-- Disjointness of `omegaPos gStar δ` and `omegaNeg gStar δ` when `0 < δ`. -/
theorem disjoint_omegaPos_omegaNeg (gStar : X → ℝ) {δ : ℝ} (hδ : 0 < δ) :
    Disjoint (omegaPos gStar δ) (omegaNeg gStar δ) :=
  Set.disjoint_left.mpr fun x hpos hneg ↦ by
    rw [mem_omegaPos_iff] at hpos; rw [mem_omegaNeg_iff] at hneg; linarith
/-- Two-class strong margin condition `0 < δ < 1` and `∀ x, δ ≤ |gStar x|`. -/
def StrongMarginCondition (gStar : X → ℝ) (δ : ℝ) : Prop :=
  0 < δ ∧ δ < 1 ∧ ∀ x : X, δ ≤ |gStar x|
/-- Simp and grind characterization of `StrongMarginCondition`. -/
@[simp, grind =] theorem strongMarginCondition_iff (gStar : X → ℝ) (δ : ℝ) :
    StrongMarginCondition gStar δ ↔ 0 < δ ∧ δ < 1 ∧ ∀ x : X, δ ≤ |gStar x| := Iff.rfl
/-- One-sided margin `∀ x, δ ≤ gStar x` with `0 < δ < 1` implies `StrongMarginCondition`. -/
theorem strongMarginCondition_of_ge {gStar : X → ℝ} {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hge : ∀ x : X, δ ≤ gStar x) : StrongMarginCondition gStar δ :=
  ⟨hδ0, hδ1, fun x ↦ (hge x).trans (le_abs_self (gStar x))⟩
end MarginSets

section MarginOptimality
variable {X H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [RKHS ℝ H X ℝ]
/-- Margin alignment condition `∀ x, δ / 2 ≤ Real.sign (gStar x) * νStar x` for `νStar : H`. -/
def PopOptimumMargin (gStar : X → ℝ) (νStar : H) (δ : ℝ) : Prop :=
  ∀ x : X, δ / 2 ≤ Real.sign (gStar x) * νStar x
/-- Simp and grind characterization of `PopOptimumMargin`. -/
@[simp, grind =] theorem popOptimumMargin_iff (gStar : X → ℝ) (νStar : H) (δ : ℝ) :
    PopOptimumMargin gStar νStar δ ↔ ∀ x : X, δ / 2 ≤ Real.sign (gStar x) * νStar x := Iff.rfl
/-- Uniform `L_∞` approximation `|νStar x - gStar x| ≤ δ / 2` under `StrongMarginCondition` implies
`PopOptimumMargin gStar νStar δ`. -/
theorem popOptimumMargin_of_abs_sub_le {gStar : X → ℝ} {νStar : H} {δ : ℝ}
    (hMargin : StrongMarginCondition gStar δ) (hApprox : ∀ x : X, |νStar x - gStar x| ≤ δ / 2) :
    PopOptimumMargin gStar νStar δ := fun x ↦ by
  obtain ⟨hδ, _, hAbs⟩ := hMargin
  have hsub := abs_le.mp (hApprox x)
  rcases (abs_ge_iff_mem_omegaPos_or_omegaNeg gStar δ x).mp (hAbs x) with hx | hx
  · rw [mem_omegaPos_iff] at hx
    rw [Real.sign_of_pos (lt_of_lt_of_le hδ hx), one_mul]; linarith
  · rw [mem_omegaNeg_iff] at hx
    rw [Real.sign_of_neg (lt_of_le_of_lt hx (neg_lt_zero.mpr hδ)), neg_one_mul]; linarith
/-- Exact realization `∀ x, νStar x = gStar x` under `StrongMarginCondition` implies
`PopOptimumMargin gStar νStar δ`. -/
theorem popOptimumMargin_of_eq {gStar : X → ℝ} {νStar : H} {δ : ℝ}
    (hMargin : StrongMarginCondition gStar δ) (hEq : ∀ x : X, νStar x = gStar x) :
    PopOptimumMargin gStar νStar δ :=
  popOptimumMargin_of_abs_sub_le hMargin fun x ↦ by
    rw [hEq x, sub_self, abs_zero]; linarith [hMargin.1]
/-- Pointwise evaluation bound, strict positivity on `omegaPos`, strict negativity on `omegaNeg`,
nonvanishing, and exact sign agreement `Real.sign (θ x) = Real.sign (gStar x)` under strict
Hilbert-norm proximity `‖θ - νStar‖ < δ / (2 * C_K)`. -/
theorem sign_eq_of_norm_sub_lt [CompleteSpace H] {gStar : X → ℝ} {νStar θ : H} {δ C_K : ℝ}
    (hCK_pos : 0 < C_K) (hCK : ∀ x : X, ‖rkhsFeature H x‖ ≤ C_K)
    (hMargin : StrongMarginCondition gStar δ) (hOpt : PopOptimumMargin gStar νStar δ)
    (hNorm : ‖θ - νStar‖ < δ / (2 * C_K)) (x : X) :
    |(θ - νStar) x| < δ / 2 ∧ (x ∈ omegaPos gStar δ → 0 < θ x) ∧
      (x ∈ omegaNeg gStar δ → θ x < 0) ∧ θ x ≠ 0 ∧ Real.sign (θ x) = Real.sign (gStar x) := by
  have heval : |(θ - νStar) x| < δ / 2 :=
    (norm_eval_le_of_norm_rkhsFeature_le hCK (θ - νStar) x).trans_lt <| by
      have hmul := mul_lt_mul_of_pos_left hNorm hCK_pos
      rwa [show C_K * (δ / (2 * C_K)) = δ / 2 by field_simp [hCK_pos.ne']] at hmul
  have hdiff : -(δ / 2) < θ x - νStar x ∧ θ x - νStar x < δ / 2 := by
    rwa [RKHS.coe_sub, Pi.sub_apply, abs_lt] at heval
  have hpos : x ∈ omegaPos gStar δ → 0 < θ x := fun hx ↦ by
    rw [mem_omegaPos_iff] at hx
    have hg : 0 < gStar x := lt_of_lt_of_le hMargin.1 hx
    have hν := hOpt x; rw [Real.sign_of_pos hg, one_mul] at hν; linarith
  have hneg : x ∈ omegaNeg gStar δ → θ x < 0 := fun hx ↦ by
    rw [mem_omegaNeg_iff] at hx
    have hg : gStar x < 0 := lt_of_le_of_lt hx (neg_lt_zero.mpr hMargin.1)
    have hν := hOpt x; rw [Real.sign_of_neg hg, neg_one_mul] at hν; linarith
  refine ⟨heval, hpos, hneg, ?_⟩
  rcases (abs_ge_iff_mem_omegaPos_or_omegaNeg gStar δ x).mp (hMargin.2.2 x) with hx | hx
  · have hθ := hpos hx
    have hg : 0 < gStar x := lt_of_lt_of_le hMargin.1 hx
    exact ⟨hθ.ne', by rw [Real.sign_of_pos hθ, Real.sign_of_pos hg]⟩
  · have hθ := hneg hx
    have hg : gStar x < 0 := lt_of_le_of_lt hx (neg_lt_zero.mpr hMargin.1)
    exact ⟨hθ.ne, by rw [Real.sign_of_neg hθ, Real.sign_of_neg hg]⟩
end MarginOptimality

section StatisticalOptimality
private lemma real_sign_eq_ite :
    Real.sign = fun r : ℝ ↦ if r < 0 then -1 else if 0 < r then 1 else 0 := by
  ext r; obtain hr | rfl | hr := lt_trichotomy r 0
  · simp [Real.sign_of_neg hr, hr]
  · simp
  · simp [Real.sign_of_pos hr, hr, hr.not_gt]
private lemma measurable_real_sign : Measurable Real.sign := by
  rw [real_sign_eq_ite]
  exact Measurable.ite measurableSet_Iio measurable_const
    (Measurable.ite measurableSet_Ioi measurable_const measurable_const)
private lemma abs_real_sign_le_one (r : ℝ) : |Real.sign r| ≤ 1 := by
  rcases Real.sign_apply_eq r with h | h | h <;> rw [h] <;> norm_num
private lemma real_sign_mul_self (r : ℝ) : Real.sign r * r = |r| := by
  obtain hr | rfl | hr := lt_trichotomy r 0
  · rw [Real.sign_of_neg hr, abs_of_neg hr]; ring
  · simp
  · rw [Real.sign_of_pos hr, abs_of_pos hr, one_mul]
private lemma half_one_sub_sign_mul_le_indicator {X : Type*} (f : X → ℝ) {p : X × ℝ}
    (hp : p.2 = 1 ∨ p.2 = -1) :
    (1 - Real.sign (f p.1) * p.2) / 2 ≤
      ({q : X × ℝ | Real.sign (f q.1) ≠ q.2} : Set (X × ℝ)).indicator 1 p := by
  rcases hp with hy | hy <;> rcases Real.sign_apply_eq (f p.1) with hs | hs | hs <;>
    simp [Set.indicator_apply, hy, hs] <;> norm_num
private lemma half_one_sub_sign_mul_eq_indicator {X : Type*} {f : X → ℝ} (hf0 : ∀ x, f x ≠ 0)
    {p : X × ℝ} (hp : p.2 = 1 ∨ p.2 = -1) :
    (1 - Real.sign (f p.1) * p.2) / 2 =
      ({q : X × ℝ | Real.sign (f q.1) ≠ q.2} : Set (X × ℝ)).indicator 1 p := by
  rcases hp with hy | hy <;>
    rcases Real.sign_apply_eq_of_ne_zero (f p.1) (hf0 p.1) with hs | hs <;>
    simp [Set.indicator_apply, hy, hs] <;> norm_num
private lemma integrable_sign_mul_snd {X : Type*} [MeasurableSpace X]
    {ρ : MeasureTheory.Measure (X × ℝ)} [MeasureTheory.IsFiniteMeasure ρ]
    (hBin : ∀ᵐ p ∂ρ, p.2 = 1 ∨ p.2 = -1) {f : X → ℝ} (hf : Measurable f) :
    MeasureTheory.Integrable (fun p : X × ℝ ↦ Real.sign (f p.1) * p.2) ρ := by
  have hm : Measurable fun p : X × ℝ ↦ Real.sign (f p.1) * p.2 :=
    ((measurable_real_sign.comp hf).comp measurable_fst).mul measurable_snd
  refine MeasureTheory.Integrable.of_bound hm.aestronglyMeasurable 1 (hBin.mono fun p hp ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul]
  rcases hp with hy | hy <;> rw [hy] <;> simpa using abs_real_sign_le_one (f p.1)
private lemma half_one_sub_integral_le_binaryClassifierError {X : Type*} [MeasurableSpace X]
    {ρ : MeasureTheory.Measure (X × ℝ)} [MeasureTheory.IsProbabilityMeasure ρ]
    (hBin : ∀ᵐ p ∂ρ, p.2 = 1 ∨ p.2 = -1) {f : X → ℝ} (hf : Measurable f) :
    (1 / 2 : ℝ) * (1 - ∫ p : X × ℝ, Real.sign (f p.1) * p.2 ∂ρ) ≤ binaryClassifierError ρ f := by
  let E : Set (X × ℝ) := {p : X × ℝ | Real.sign (f p.1) ≠ p.2}
  have hE : MeasurableSet E :=
    (measurableSet_eq_fun ((measurable_real_sign.comp hf).comp measurable_fst) measurable_snd).compl
  have hIndInt : MeasureTheory.Integrable (E.indicator (1 : (X × ℝ) → ℝ)) ρ :=
    MeasureTheory.Integrable.of_bound (measurable_const.indicator hE).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun p ↦ by by_cases hp : p ∈ E <;> simp [hp])
  have hProdInt := integrable_sign_mul_snd hBin hf
  have hLhsInt : MeasureTheory.Integrable
      (fun p : X × ℝ ↦ (1 / 2 : ℝ) * (1 - Real.sign (f p.1) * p.2)) ρ :=
    ((MeasureTheory.integrable_const (1 : ℝ)).sub hProdInt).const_mul (1 / 2 : ℝ)
  have hle : ∫ p : X × ℝ, (1 / 2 : ℝ) * (1 - Real.sign (f p.1) * p.2) ∂ρ ≤
      ∫ p : X × ℝ, E.indicator 1 p ∂ρ :=
    MeasureTheory.integral_mono_ae hLhsInt hIndInt (hBin.mono fun p hp ↦ by
      simpa [div_eq_inv_mul, one_div] using half_one_sub_sign_mul_le_indicator f hp)
  rw [MeasureTheory.integral_const_mul,
    MeasureTheory.integral_sub (MeasureTheory.integrable_const 1) hProdInt,
    MeasureTheory.integral_const, MeasureTheory.isProbabilityMeasure_iff_real.mp ‹_›, smul_eq_mul,
    mul_one, MeasureTheory.integral_indicator_one hE] at hle
  exact hle

variable {X H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [RKHS ℝ H X ℝ] [MeasurableSpace X]
/-- In the noiseless separable setting `∀ᵐ p ∂ρ, p.2 = Real.sign (gStar p.1)`, strict Hilbert-norm
proximity `‖θ - νStar‖ < δ / (2 * C_K)` implies zero binary test error and zero excess error. -/
theorem small_hilbert_norm_zero_test_error {ρ : MeasureTheory.Measure (X × ℝ)} {gStar : X → ℝ}
    {νStar θ : H} {δ C_K : ℝ} (hSep : ∀ᵐ p ∂ρ, p.2 = Real.sign (gStar p.1)) (hCK_pos : 0 < C_K)
    (hCK : ∀ x : X, ‖rkhsFeature H x‖ ≤ C_K) (hMargin : StrongMarginCondition gStar δ)
    (hOpt : PopOptimumMargin gStar νStar δ) (hNorm : ‖θ - νStar‖ < δ / (2 * C_K)) :
    binaryTestError H ρ θ = 0 ∧
      binaryTestError H ρ θ - sInf (Set.range (binaryTestError H ρ)) = 0 := by
  have hsign (x : X) : Real.sign (θ x) = Real.sign (gStar x) :=
    (sign_eq_of_norm_sub_lt hCK_pos hCK hMargin hOpt hNorm x).2.2.2.2
  have hnull : ρ {p : X × ℝ | Real.sign (θ p.1) ≠ p.2} = 0 :=
    MeasureTheory.measure_mono_null
      (fun p (hp : Real.sign (θ p.1) ≠ p.2) ↦ by
        change ¬p.2 = Real.sign (gStar p.1); rw [← hsign p.1]; exact hp.symm)
      (MeasureTheory.ae_iff.mp hSep)
  have hB0 : binaryTestError H ρ θ = 0 := by
    rw [binaryTestError_def, binaryClassifierError_def, MeasureTheory.measureReal_def, hnull,
      ENNReal.toReal_zero]
  have hsInf0 : sInf (Set.range (binaryTestError H ρ)) = 0 :=
    le_antisymm (hB0 ▸ csInf_le (bddBelow_range_binaryTestError H ρ) ⟨θ, rfl⟩)
      (sInf_range_binaryTestError_nonneg H ρ)
  exact ⟨hB0, by rw [hB0, hsInf0, sub_zero]⟩
/-- In the general noisy binary classification setting where labels lie in `{-1, 1}` a.e. and
`gStar` is the conditional expectation of `p.2` given `p.1`, strict Hilbert-norm proximity
`‖θ - νStar‖ < δ / (2 * C_K)` implies that `θ` attains the exact Bayes risk
`(1 / 2) * (1 - ∫ p, |gStar p.1| ∂ρ)`, minimizes `binaryClassifierError ρ` over all measurable
classifiers, and achieves zero excess classification error over `H`. -/
theorem small_hilbert_norm_statistically_optimal {ρ : MeasureTheory.Measure (X × ℝ)}
    [MeasureTheory.IsProbabilityMeasure ρ] {gStar : X → ℝ} {νStar θ : H} {δ C_K : ℝ}
    (hBin : ∀ᵐ p ∂ρ, p.2 = 1 ∨ p.2 = -1)
    (hgInt : MeasureTheory.Integrable (fun p : X × ℝ ↦ gStar p.1) ρ)
    (hReg : ∀ h : X → ℝ, Measurable h → (∀ x, |h x| ≤ 1) →
      ∫ p, h p.1 * p.2 ∂ρ = ∫ p, h p.1 * gStar p.1 ∂ρ)
    (hMeasθ : Measurable (θ : X → ℝ)) (hCK_pos : 0 < C_K)
    (hCK : ∀ x : X, ‖rkhsFeature H x‖ ≤ C_K) (hMargin : StrongMarginCondition gStar δ)
    (hOpt : PopOptimumMargin gStar νStar δ) (hNorm : ‖θ - νStar‖ < δ / (2 * C_K)) :
    binaryTestError H ρ θ = (1 / 2 : ℝ) * (1 - ∫ p, |gStar p.1| ∂ρ) ∧
      (∀ f : X → ℝ, Measurable f → binaryTestError H ρ θ ≤ binaryClassifierError ρ f) ∧
      ((∀ θ' : H, Measurable (θ' : X → ℝ)) →
        binaryTestError H ρ θ - sInf (Set.range (binaryTestError H ρ)) = 0) := by
  have hpt := sign_eq_of_norm_sub_lt hCK_pos hCK hMargin hOpt hNorm
  let Eθ : Set (X × ℝ) := {p : X × ℝ | Real.sign (θ p.1) ≠ p.2}
  have hEθ : MeasurableSet Eθ :=
    (measurableSet_eq_fun ((measurable_real_sign.comp hMeasθ).comp measurable_fst)
      measurable_snd).compl
  have hProdθ := integrable_sign_mul_snd hBin hMeasθ
  have hEqInd : ∫ p : X × ℝ, Eθ.indicator 1 p ∂ρ =
      ∫ p : X × ℝ, (1 / 2 : ℝ) * (1 - Real.sign (θ p.1) * p.2) ∂ρ :=
    MeasureTheory.integral_congr_ae (hBin.mono fun p hp ↦ by
      simpa [Eθ, div_eq_inv_mul, one_div] using
        (half_one_sub_sign_mul_eq_indicator (fun x ↦ (hpt x).2.2.2.1) hp).symm)
  have hsθ : Measurable fun x : X ↦ Real.sign (θ x) := measurable_real_sign.comp hMeasθ
  have hRegθ : ∫ p : X × ℝ, Real.sign (θ p.1) * p.2 ∂ρ = ∫ p : X × ℝ, |gStar p.1| ∂ρ := by
    rw [hReg (fun x ↦ Real.sign (θ x)) hsθ fun x ↦ abs_real_sign_le_one (θ x)]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
    dsimp only; rw [(hpt p.1).2.2.2.2, real_sign_mul_self]
  have hBayes : binaryTestError H ρ θ = (1 / 2 : ℝ) * (1 - ∫ p, |gStar p.1| ∂ρ) := by
    rw [binaryTestError_def, binaryClassifierError_def, ← MeasureTheory.integral_indicator_one hEθ,
      hEqInd, MeasureTheory.integral_const_mul,
      MeasureTheory.integral_sub (MeasureTheory.integrable_const 1) hProdθ,
      MeasureTheory.integral_const, MeasureTheory.isProbabilityMeasure_iff_real.mp ‹_›,
      smul_eq_mul, mul_one, hRegθ]
  have hMin : ∀ f : X → ℝ, Measurable f → binaryTestError H ρ θ ≤ binaryClassifierError ρ f := by
    intro f hf
    have hsf : Measurable fun x : X ↦ Real.sign (f x) := measurable_real_sign.comp hf
    have hIntProdG : MeasureTheory.Integrable
        (fun p : X × ℝ ↦ Real.sign (f p.1) * gStar p.1) ρ :=
      hgInt.norm.mono'
        ((hsf.comp measurable_fst).aestronglyMeasurable.mul hgInt.aestronglyMeasurable)
        (Filter.Eventually.of_forall fun p ↦ by
          rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
          exact mul_le_of_le_one_left (abs_nonneg _) (abs_real_sign_le_one (f p.1)))
    have hleInt : ∫ p : X × ℝ, Real.sign (f p.1) * gStar p.1 ∂ρ ≤ ∫ p : X × ℝ, |gStar p.1| ∂ρ :=
      MeasureTheory.integral_mono hIntProdG hgInt.abs fun p ↦
        (le_abs_self _).trans (by
          rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (abs_real_sign_le_one (f p.1)))
    have hRegF := hReg (fun x ↦ Real.sign (f x)) hsf fun x ↦ abs_real_sign_le_one (f x)
    linarith [hBayes, hRegF, half_one_sub_integral_le_binaryClassifierError hBin hf]
  refine ⟨hBayes, hMin, fun hMeasAll ↦ ?_⟩
  have hsInf : sInf (Set.range (binaryTestError H ρ)) = binaryTestError H ρ θ :=
    le_antisymm (csInf_le (bddBelow_range_binaryTestError H ρ) ⟨θ, rfl⟩)
      (le_csInf ⟨binaryTestError H ρ θ, θ, rfl⟩ (by
        rintro y ⟨θ', rfl⟩; rw [binaryTestError_def]; exact hMin θ' (hMeasAll θ')))
  rw [hsInf, sub_self]
end StatisticalOptimality
end LowNoiseClassification

section PopulationCovariance
private lemma continuous_diag_rankOne {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] :
    Continuous fun v : V ↦ InnerProductSpace.rankOne ℝ v v := by
  rw [continuous_iff_continuousAt]; intro v₀
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have hsub (u : V) : InnerProductSpace.rankOne ℝ u u - InnerProductSpace.rankOne ℝ v₀ v₀ =
      InnerProductSpace.rankOne ℝ (u - v₀) u + InnerProductSpace.rankOne ℝ v₀ (u - v₀) := by
    simp only [map_sub, sub_apply]; abel
  have hbound (u : V) :
      ‖InnerProductSpace.rankOne ℝ u u - InnerProductSpace.rankOne ℝ v₀ v₀‖ ≤
        ‖u - v₀‖ * (‖u‖ + ‖v₀‖) := by
    rw [hsub]
    refine (norm_add_le _ _).trans ?_
    rw [InnerProductSpace.norm_rankOne, InnerProductSpace.norm_rankOne]; ring_nf; rfl
  have hlim : Filter.Tendsto (fun u : V ↦ ‖u - v₀‖ * (‖u‖ + ‖v₀‖)) (nhds v₀) (nhds 0) := by
    have h0 : (0 : ℝ) = ‖v₀ - v₀‖ * (‖v₀‖ + ‖v₀‖) := by simp
    rw [h0]
    exact ((continuous_id.sub continuous_const).norm.mul
      (continuous_norm.add continuous_const)).continuousAt
  exact squeeze_zero (fun _ ↦ norm_nonneg _) hbound hlim

section CovOpProperties
variable {X : Type*} (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [RKHS ℝ H X ℝ] [MeasurableSpace X]
/-- Population covariance operator `∫ x, φ(x) ⊗ φ(x) ∂ρ_X` on a complete real RKHS `H`. -/
noncomputable def popCovOp (ρ_X : MeasureTheory.Measure X) : H →L[ℝ] H :=
  ∫ x, InnerProductSpace.rankOne ℝ (rkhsFeature H x) (rkhsFeature H x) ∂ρ_X
/-- Definitional unfolding of `popCovOp`. -/
theorem popCovOp_def (ρ_X : MeasureTheory.Measure X) :
    popCovOp H ρ_X = ∫ x, InnerProductSpace.rankOne ℝ (rkhsFeature H x) (rkhsFeature H x) ∂ρ_X :=
  by rfl

section CovOpTheorems
variable {H}
/-- Bilinear form identity `⟪u, popCovOp H ρ_X v⟫_ℝ = ∫ x, u x * v x ∂ρ_X` when `x ↦ φ(x) ⊗ φ(x)`
is Bochner integrable with respect to `ρ_X`. -/
theorem inner_popCovOp {ρ_X : MeasureTheory.Measure X}
    (hInt : MeasureTheory.Integrable
      (fun x ↦ InnerProductSpace.rankOne ℝ (rkhsFeature H x) (rkhsFeature H x)) ρ_X)
    (u v : H) :
    ⟪u, popCovOp H ρ_X v⟫_ℝ = ∫ x, u x * v x ∂ρ_X := by
  let L : (H →L[ℝ] H) →L[ℝ] ℝ := (innerSL ℝ u).comp (ContinuousLinearMap.apply ℝ H v)
  have hcomm : ∫ x, L (InnerProductSpace.rankOne ℝ (rkhsFeature H x) (rkhsFeature H x)) ∂ρ_X =
      L (popCovOp H ρ_X) := by
    rw [popCovOp_def]; exact L.integral_comp_comm hInt
  rw [show ⟪u, popCovOp H ρ_X v⟫_ℝ = L (popCovOp H ρ_X) from rfl, ← hcomm]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only [L]
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply, innerSL_apply_apply,
    InnerProductSpace.rankOne_apply, inner_smul_right, inner_rkhsFeature_left,
    inner_rkhsFeature_right, mul_comm]
/-- Quadratic form identity `opNormSq (popCovOp H ρ_X) θ = ∫ x, (θ x) ^ 2 ∂ρ_X` under Bochner
integrability of `x ↦ φ(x) ⊗ φ(x)`. -/
theorem opNormSq_popCovOp {ρ_X : MeasureTheory.Measure X}
    (hInt : MeasureTheory.Integrable
      (fun x ↦ InnerProductSpace.rankOne ℝ (rkhsFeature H x) (rkhsFeature H x)) ρ_X)
    (θ : H) :
    opNormSq (popCovOp H ρ_X) θ = ∫ x, (θ x) ^ 2 ∂ρ_X := by
  rw [opNormSq_def, inner_popCovOp hInt θ θ]; simp_rw [sq]
/-- Self-adjointness of `popCovOp H ρ_X` on `H`. -/
theorem isSelfAdjoint_popCovOp (ρ_X : MeasureTheory.Measure X) :
    IsSelfAdjoint (popCovOp H ρ_X) := by
  by_cases hInt : MeasureTheory.Integrable
      (fun x ↦ InnerProductSpace.rankOne ℝ (rkhsFeature H x) (rkhsFeature H x)) ρ_X
  · rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    intro u v; rw [real_inner_comm]
    change ⟪v, popCovOp H ρ_X u⟫_ℝ = ⟪u, popCovOp H ρ_X v⟫_ℝ
    rw [inner_popCovOp hInt v u, inner_popCovOp hInt u v]
    exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x ↦ mul_comm _ _)
  · rw [popCovOp_def, MeasureTheory.integral_undef hInt]; exact IsSelfAdjoint.zero _
/-- Positive semidefiniteness of `popCovOp H ρ_X` as a continuous linear operator on `H`. -/
theorem isPositive_popCovOp (ρ_X : MeasureTheory.Measure X) :
    (popCovOp H ρ_X).IsPositive := by
  rw [ContinuousLinearMap.isPositive_iff']
  refine ⟨isSelfAdjoint_popCovOp ρ_X, fun θ ↦ ?_⟩
  by_cases hInt : MeasureTheory.Integrable
      (fun x ↦ InnerProductSpace.rankOne ℝ (rkhsFeature H x) (rkhsFeature H x)) ρ_X
  · rw [real_inner_comm, inner_popCovOp hInt θ θ]
    exact MeasureTheory.integral_nonneg fun x ↦ mul_self_nonneg (θ x)
  · rw [popCovOp_def, MeasureTheory.integral_undef hInt]; simp
/-- Bochner integrability of `x ↦ φ(x) ⊗ φ(x)` under a finite measure `ρ_X` when `rkhsFeature H` is
`AEStronglyMeasurable` and uniformly bounded by `C_K`. -/
theorem integrable_rankOne_rkhsFeature {ρ_X : MeasureTheory.Measure X}
    [MeasureTheory.IsFiniteMeasure ρ_X]
    (hMeas : MeasureTheory.AEStronglyMeasurable (rkhsFeature H) ρ_X) {C_K : ℝ}
    (hCK : ∀ x : X, ‖rkhsFeature H x‖ ≤ C_K) :
    MeasureTheory.Integrable
      (fun x ↦ InnerProductSpace.rankOne ℝ (rkhsFeature H x) (rkhsFeature H x)) ρ_X :=
  MeasureTheory.Integrable.of_bound (continuous_diag_rankOne.comp_aestronglyMeasurable hMeas)
    (C_K * C_K) (Filter.Eventually.of_forall fun x ↦ by
      rw [InnerProductSpace.norm_rankOne]
      exact mul_self_le_mul_self (norm_nonneg _) (hCK x))
/-- Bochner integrability of `x ↦ φ(x) ⊗ φ(x)` on a topological measurable space when
`rkhsFeature H` is continuous and uniformly bounded by `C_K`. -/
theorem integrable_rankOne_rkhsFeature_of_continuous [TopologicalSpace X] [OpensMeasurableSpace X]
    [SecondCountableTopologyEither X H] {ρ_X : MeasureTheory.Measure X}
    [MeasureTheory.IsFiniteMeasure ρ_X] (hCont : Continuous (rkhsFeature H)) {C_K : ℝ}
    (hCK : ∀ x : X, ‖rkhsFeature H x‖ ≤ C_K) :
    MeasureTheory.Integrable
      (fun x ↦ InnerProductSpace.rankOne ℝ (rkhsFeature H x) (rkhsFeature H x)) ρ_X :=
  integrable_rankOne_rkhsFeature hCont.aestronglyMeasurable hCK
/-- Excess population square-loss risk identity
`rkhsPopLoss H ρ θ - rkhsPopLoss H ρ νStar = populationLoss (popCovOp H (ρ.map Prod.fst)) νStar θ`
under covariance integrability, square-loss integrability, and first-order optimality of `νStar`. -/
theorem rkhsPopLoss_sub_eq_populationLoss {ρ : MeasureTheory.Measure (X × ℝ)} {νStar : H}
    (hIntCov : MeasureTheory.Integrable
      (fun x : X ↦ InnerProductSpace.rankOne ℝ (rkhsFeature H x) (rkhsFeature H x))
      (ρ.map Prod.fst))
    (hIntLoss : ∀ θ' : H, MeasureTheory.Integrable
      (fun p : X × ℝ ↦ (1 / 2 : ℝ) * (θ' p.1 - p.2) ^ 2) ρ)
    (hNormal : ∀ h : H, ∫ p : X × ℝ, h p.1 * (p.2 - νStar p.1) ∂ρ = 0) (θ : H) :
    rkhsPopLoss H ρ θ - rkhsPopLoss H ρ νStar =
      populationLoss (popCovOp H (ρ.map Prod.fst)) νStar θ := by
  let h : H := θ - νStar
  let L : (H →L[ℝ] H) →L[ℝ] ℝ := (innerSL ℝ h).comp (ContinuousLinearMap.apply ℝ H h)
  have hSqEq : (fun x : X ↦ (h x) ^ 2) =
      fun x : X ↦ L (InnerProductSpace.rankOne ℝ (rkhsFeature H x) (rkhsFeature H x)) := by
    ext x; dsimp only [L]
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply, innerSL_apply_apply,
      InnerProductSpace.rankOne_apply, inner_smul_right, inner_rkhsFeature_left,
      inner_rkhsFeature_right, sq]
  have hSqMapInt : MeasureTheory.Integrable (fun x : X ↦ (h x) ^ 2) (ρ.map Prod.fst) := by
    rw [hSqEq]; exact L.integrable_comp hIntCov
  have hSqInt : MeasureTheory.Integrable (fun p : X × ℝ ↦ (h p.1) ^ 2) ρ :=
    (MeasureTheory.integrable_map_measure hSqMapInt.aestronglyMeasurable
      measurable_fst.aemeasurable).mp hSqMapInt
  have hHalfSqInt : MeasureTheory.Integrable (fun p : X × ℝ ↦ (1 / 2 : ℝ) * (h p.1) ^ 2) ρ :=
    hSqInt.const_mul (1 / 2 : ℝ)
  have hDiffPt (p : X × ℝ) :
      (1 / 2 : ℝ) * (θ p.1 - p.2) ^ 2 - (1 / 2 : ℝ) * (νStar p.1 - p.2) ^ 2 =
        (1 / 2 : ℝ) * (h p.1) ^ 2 - h p.1 * (p.2 - νStar p.1) := by
    have hp : h p.1 = θ p.1 - νStar p.1 := by dsimp only [h]; rw [RKHS.coe_sub, Pi.sub_apply]
    rw [hp]; ring
  have hCrossInt : MeasureTheory.Integrable (fun p : X × ℝ ↦ h p.1 * (p.2 - νStar p.1)) ρ := by
    have hEq : (fun p : X × ℝ ↦ h p.1 * (p.2 - νStar p.1)) =
        fun p : X × ℝ ↦ (1 / 2 : ℝ) * (h p.1) ^ 2 -
          ((1 / 2 : ℝ) * (θ p.1 - p.2) ^ 2 - (1 / 2 : ℝ) * (νStar p.1 - p.2) ^ 2) := by
      ext p; linarith [hDiffPt p]
    rw [hEq]; exact hHalfSqInt.sub ((hIntLoss θ).sub (hIntLoss νStar))
  rw [rkhsPopLoss_def, rkhsPopLoss_def, ← MeasureTheory.integral_sub (hIntLoss θ) (hIntLoss νStar)]
  simp_rw [hDiffPt]
  rw [MeasureTheory.integral_sub hHalfSqInt hCrossInt, hNormal h, sub_zero,
    MeasureTheory.integral_const_mul,
    ← MeasureTheory.integral_map measurable_fst.aemeasurable hSqMapInt.aestronglyMeasurable,
    populationLoss_def, opNormSq_popCovOp hIntCov h]
/-- Excess population square-loss risk over the global infimum `sInf (Set.range (rkhsPopLoss H ρ))`
equals `populationLoss (popCovOp H (ρ.map Prod.fst)) νStar θ`. -/
theorem rkhsPopLoss_sub_sInf_eq_populationLoss {ρ : MeasureTheory.Measure (X × ℝ)} {νStar : H}
    (hIntCov : MeasureTheory.Integrable
      (fun x : X ↦ InnerProductSpace.rankOne ℝ (rkhsFeature H x) (rkhsFeature H x))
      (ρ.map Prod.fst))
    (hIntLoss : ∀ θ' : H, MeasureTheory.Integrable
      (fun p : X × ℝ ↦ (1 / 2 : ℝ) * (θ' p.1 - p.2) ^ 2) ρ)
    (hNormal : ∀ h : H, ∫ p : X × ℝ, h p.1 * (p.2 - νStar p.1) ∂ρ = 0) (θ : H) :
    rkhsPopLoss H ρ θ - sInf (Set.range (rkhsPopLoss H ρ)) =
      populationLoss (popCovOp H (ρ.map Prod.fst)) νStar θ := by
  have hsInf : sInf (Set.range (rkhsPopLoss H ρ)) = rkhsPopLoss H ρ νStar :=
    le_antisymm (csInf_le (bddBelow_range_rkhsPopLoss H ρ) ⟨νStar, rfl⟩)
      (le_csInf ⟨rkhsPopLoss H ρ νStar, νStar, rfl⟩ (by
        rintro y ⟨θ', rfl⟩
        have hsub := rkhsPopLoss_sub_eq_populationLoss hIntCov hIntLoss hNormal θ'
        linarith [populationLoss_nonneg (isPositive_popCovOp (ρ.map Prod.fst)) νStar θ']))
  rw [hsInf]
  exact rkhsPopLoss_sub_eq_populationLoss hIntCov hIntLoss hNormal θ
end CovOpTheorems
end CovOpProperties
end PopulationCovariance

section TwoClassWitness
private noncomputable def boolNoisyMeasure : MeasureTheory.Measure (Bool × ℝ) :=
  ((7 / 16 : ℝ≥0) : ℝ≥0∞) • MeasureTheory.Measure.dirac (true, (1 : ℝ)) +
    ((1 / 16 : ℝ≥0) : ℝ≥0∞) • MeasureTheory.Measure.dirac (true, (-1 : ℝ)) +
    ((7 / 16 : ℝ≥0) : ℝ≥0∞) • MeasureTheory.Measure.dirac (false, (-1 : ℝ)) +
    ((1 / 16 : ℝ≥0) : ℝ≥0∞) • MeasureTheory.Measure.dirac (false, (1 : ℝ))
private lemma isProbabilityMeasure_boolNoisyMeasure :
    MeasureTheory.IsProbabilityMeasure boolNoisyMeasure := by
  rw [MeasureTheory.isProbabilityMeasure_iff]
  simp only [boolNoisyMeasure, FunLike.coe_add, FunLike.coe_smul,
    Pi.add_apply, Pi.smul_apply, MeasureTheory.Measure.dirac_apply_of_mem (Set.mem_univ _),
    smul_eq_mul, mul_one, ← ENNReal.coe_add]
  exact congr_arg ENNReal.ofNNReal (Subtype.ext (by norm_num))
private lemma integrable_boolNoisyMeasure (F : Bool × ℝ → ℝ) :
    MeasureTheory.Integrable F boolNoisyMeasure := by
  have hd (a : Bool × ℝ) (w : ℝ≥0) :
      MeasureTheory.Integrable F ((w : ℝ≥0∞) • MeasureTheory.Measure.dirac a) :=
    (MeasureTheory.integrable_dirac (by simp)).smul_measure ENNReal.coe_ne_top
  exact (((hd _ _).add_measure (hd _ _)).add_measure (hd _ _)).add_measure (hd _ _)
private lemma integral_boolNoisyMeasure (F : Bool × ℝ → ℝ) :
    ∫ p, F p ∂boolNoisyMeasure =
      (7 / 16 : ℝ) * F (true, 1) + (1 / 16 : ℝ) * F (true, -1) +
        (7 / 16 : ℝ) * F (false, -1) + (1 / 16 : ℝ) * F (false, 1) := by
  have hd (a : Bool × ℝ) (w : ℝ≥0) :
      MeasureTheory.Integrable F ((w : ℝ≥0∞) • MeasureTheory.Measure.dirac a) :=
    (MeasureTheory.integrable_dirac (by simp)).smul_measure ENNReal.coe_ne_top
  dsimp only [boolNoisyMeasure]
  rw [MeasureTheory.integral_add_measure (((hd _ _).add_measure (hd _ _)).add_measure (hd _ _))
      (hd _ _),
    MeasureTheory.integral_add_measure ((hd _ _).add_measure (hd _ _)) (hd _ _),
    MeasureTheory.integral_add_measure (hd _ _) (hd _ _)]
  simp [MeasureTheory.integral_smul_measure]
private lemma measurable_of_bool (f : Bool → ℝ) : Measurable f := by
  have hf : f = fun b : Bool ↦ if b = true then f true else f false := by
    ext b; cases b <;> simp
  rw [hf]
  exact Measurable.ite (measurableSet_singleton true) measurable_const measurable_const

/-- Concrete two-class RKHS witness over `Bool` with a noisy binary probability measure where both
`omegaPos` and `omegaNeg` are nonempty, `StrongMarginCondition`, `PopOptimumMargin`, and
`small_hilbert_norm_statistically_optimal` hold jointly at `θ ≠ νStar`, the Bayes risk equals
`1 / 8 > 0`, and excess binary test error is `0`. -/
theorem exists_noisy_two_class_rkhs_witness :
    let K : Matrix Bool Bool (ℝ →L[ℝ] ℝ) :=
      RKHS.outerKernel ℝ (fun b : Bool ↦ if b then (1 : ℝ) else -1)
    let H := RKHS.OfKernel K
    ∃ (ρ : MeasureTheory.Measure (Bool × ℝ)) (_ : MeasureTheory.IsProbabilityMeasure ρ)
      (gStar : Bool → ℝ) (δ C_K : ℝ) (νStar θ : H),
      gStar true = 3 / 4 ∧ gStar false = -(3 / 4) ∧
      (omegaPos gStar δ).Nonempty ∧ (omegaNeg gStar δ).Nonempty ∧
      (∀ᵐ p ∂ρ, p.2 = 1 ∨ p.2 = -1) ∧
      MeasureTheory.Integrable (fun p : Bool × ℝ ↦ gStar p.1) ρ ∧
      (∀ h : Bool → ℝ, Measurable h → (∀ b, |h b| ≤ 1) →
        ∫ p, h p.1 * p.2 ∂ρ = ∫ p, h p.1 * gStar p.1 ∂ρ) ∧
      0 < C_K ∧ (∀ b : Bool, ‖rkhsFeature H b‖ ≤ C_K) ∧
      StrongMarginCondition gStar δ ∧ PopOptimumMargin gStar νStar δ ∧
      θ ≠ νStar ∧ ‖θ - νStar‖ < δ / (2 * C_K) ∧
      binaryTestError H ρ θ = 1 / 8 ∧
      sInf (Set.range (binaryTestError H ρ)) = 1 / 8 ∧
      binaryTestError H ρ θ - sInf (Set.range (binaryTestError H ρ)) = 0 := by
  intro K H
  let _ : MeasureTheory.IsProbabilityMeasure boolNoisyMeasure :=
    isProbabilityMeasure_boolNoisyMeasure
  let ψ : Bool → ℝ := fun b ↦ if b then 1 else -1
  let gStar : Bool → ℝ := fun b ↦ if b then 3 / 4 else -(3 / 4)
  let φ : H := rkhsFeature H true
  have hK_eval (b b' : Bool) : K b' b 1 = ψ b * ψ b' := by
    dsimp only [K]
    rw [RKHS.outerKernel_apply, InnerProductSpace.rankOne_apply, RCLike.inner_apply,
      conj_trivial, smul_eq_mul, one_mul]
  have hfeat_eval (b b' : Bool) : rkhsFeature H b b' = ψ b * ψ b' := by
    rw [rkhsFeature_apply, RKHS.OfKernel.kernel_ofKernel, hK_eval]
  have hfeat_norm (b : Bool) : ‖rkhsFeature H b‖ = 1 := by
    have hsq : ‖rkhsFeature H b‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, inner_rkhsFeature_left, hfeat_eval]
      cases b <;> norm_num [ψ]
    nlinarith [norm_nonneg (rkhsFeature H b)]
  have hφ_eval (b : Bool) : φ b = ψ b := by
    dsimp only [φ]; rw [hfeat_eval, show ψ true = 1 from rfl, one_mul]
  let νStar : H := (3 / 4 : ℝ) • φ
  let θ : H := (5 / 8 : ℝ) • φ
  have hν_eq (b : Bool) : νStar b = gStar b := by
    simp only [νStar, RKHS.coe_smul, Pi.smul_apply, smul_eq_mul, hφ_eval]
    cases b <;> norm_num [ψ, gStar]
  have hMargin : StrongMarginCondition gStar (1 / 2) :=
    ⟨by norm_num, by norm_num, fun b ↦ by cases b <;> norm_num [gStar]⟩
  have hOpt : PopOptimumMargin gStar νStar (1 / 2) := popOptimumMargin_of_eq hMargin hν_eq
  have hSubNorm : ‖θ - νStar‖ = 1 / 8 := by
    have hsub : θ - νStar = (-1 / 8 : ℝ) • φ := by dsimp only [θ, νStar]; rw [← sub_smul]; norm_num
    rw [hsub, norm_smul, Real.norm_eq_abs, show ‖φ‖ = 1 from hfeat_norm true]; norm_num
  have hθ_ne : θ ≠ νStar := fun heq ↦ by
    rw [heq, sub_self, norm_zero] at hSubNorm; norm_num at hSubNorm
  have hNormLt : ‖θ - νStar‖ < (1 / 2 : ℝ) / (2 * 1) := by rw [hSubNorm]; norm_num
  have hBin : ∀ᵐ p ∂boolNoisyMeasure, p.2 = 1 ∨ p.2 = -1 := by
    rw [MeasureTheory.ae_iff]
    change boolNoisyMeasure {p : Bool × ℝ | ¬(p.2 = 1 ∨ p.2 = -1)} = 0
    simp [boolNoisyMeasure]
  have hReg : ∀ h : Bool → ℝ, Measurable h → (∀ b, |h b| ≤ 1) →
      ∫ p, h p.1 * p.2 ∂boolNoisyMeasure = ∫ p, h p.1 * gStar p.1 ∂boolNoisyMeasure := by
    intro h _ _; rw [integral_boolNoisyMeasure, integral_boolNoisyMeasure]; norm_num [gStar]; ring
  have hCK : ∀ b : Bool, ‖rkhsFeature H b‖ ≤ 1 := fun b ↦ (hfeat_norm b).le
  have hOptThm := small_hilbert_norm_statistically_optimal hBin
    (integrable_boolNoisyMeasure _) hReg (measurable_of_bool θ) one_pos hCK hMargin hOpt hNormLt
  have hIntAbs : ∫ p : Bool × ℝ, |gStar p.1| ∂boolNoisyMeasure = 3 / 4 := by
    rw [integral_boolNoisyMeasure]; norm_num [gStar]
  have hErr : binaryTestError H boolNoisyMeasure θ = 1 / 8 := by
    rw [hOptThm.1, hIntAbs]; norm_num
  have hExcess :
      binaryTestError H boolNoisyMeasure θ - sInf (Set.range (binaryTestError H boolNoisyMeasure)) =
        0 := hOptThm.2.2 fun θ' ↦ measurable_of_bool θ'
  exact ⟨boolNoisyMeasure, isProbabilityMeasure_boolNoisyMeasure, gStar, 1 / 2, 1, νStar, θ,
    rfl, rfl, ⟨true, by simp; norm_num [gStar]⟩, ⟨false, by simp; norm_num [gStar]⟩, hBin,
    integrable_boolNoisyMeasure _, hReg, one_pos, hCK, hMargin, hOpt, hθ_ne, hNormLt, hErr,
    by linarith [hErr, hExcess], hExcess⟩
end TwoClassWitness
end Papers.arxiv_2202_13733
