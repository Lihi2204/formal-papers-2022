module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anton Malandii, Stan Uryasev, "Support
   Vector Regression: Risk Quadrangle Framework", arXiv:2212.09178 (v1),
   https://arxiv.org/abs/2212.09178v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_09178.Defs
public import Mathlib.Probability.Independence.Basic

import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.MetricSpace.ProperSpace
import TauCeti.Probability.Distributions.Affine
import TauCeti.Probability.Quantile.Map

/-!
# SVR Estimation and Conditional-Statistic Optimality

Formalizes Section 4.3 of Anton Malandii and Stan Uryasev,
*Support Vector Regression: Risk Quadrangle Framework* (`arXiv:2212.09178v1`),
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2212_09178.regression_theorem_euclidean`,
  `Papers.arxiv_2212_09178.least_squares_regression_optimal`,
  `Papers.arxiv_2212_09178.quantilePinballLoss`,
  `Papers.arxiv_2212_09178.quantile_regression_optimal`,
  `Papers.arxiv_2212_09178.vapnik_conditional_statistic_optimal`: conditional-statistic
  regression optimality for general expectation-type losses, least squares, quantile regression,
  and Vapnik `ε`-insensitive loss.
* `Papers.arxiv_2212_09178.homoskedastic_cvarNorm_optimal`,
  `Papers.arxiv_2212_09178.homoskedastic_affine_stochNuSVRObj_optimal`,
  `Papers.arxiv_2212_09178.svr_estimation_vanishing_reg_tendsto`,
  `Papers.arxiv_2212_09178.svr_estimation_vanishing_reg_tendsto_integral`,
  `Papers.arxiv_2212_09178.svr_estimation_asymptotic_unbiased`,
  `Papers.arxiv_2212_09178.lemma_4_13_statistic_estimation`: homoskedastic CVaR-norm
  optimality, vanishing-regularization consistency, asymptotic unbiasedness, and general
  statistic estimation.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2212.09178v1`):
* Section 4.3 (`Theorem 4.6` `\label{Regression Theorem}`, `Examples 4.1–4.2`,
  Eq. `(4.14)` `\label{conditional statistic true}`, `Property 4.1` `\label{svr estimation eq}`,
  `Lemma 4.7` `\label{lemma}`).

## Formalization notes

See `Papers/arxiv_2212_09178/README.md` (`## Formalization Notes`) and
`Papers/arxiv_2212_09178/EstimationErrata.lean` for verified compiled-source discrepancies in
Property 4.1 and Lemma 4.7.
-/

public section

namespace Papers.arxiv_2212_09178

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace

private lemma map_prob {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P] {f : Ω → E} (hf : AEMeasurable f P) :
    IsProbabilityMeasure (P.map f) := (Measure.isProbabilityMeasure_map_iff hf).mpr ‹_›

private lemma map_int_id {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {f : Ω → ℝ}
    (hf : Integrable f P) : Integrable id (P.map f) :=
  (integrable_map_measure aestronglyMeasurable_id hf.aemeasurable).mpr hf

private lemma meas_vapnikLoss (ε : ℝ) : Measurable (vapnikLoss ε) := by
  rw [show vapnikLoss ε = fun z ↦ max (|z| - ε) 0 from funext (vapnikLoss_apply ε)]; fun_prop

section GeneralizedRegression
variable {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}

/-- **Theorem 4.6 (`\label{Regression Theorem}`, Eqs. `(4.10)–(4.11)`)**: conditional-statistic
optimality for expectation-type regression losses on `EuclideanSpace ℝ (Fin n)`. -/
theorem regression_theorem_euclidean (P : Measure Ω) [IsProbabilityMeasure P]
    {X : Ω → EuclideanSpace ℝ (Fin n)} {Y : Ω → ℝ}
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    {ℓ : ℝ → ℝ} (hℓ_nonneg : ∀ z, 0 ≤ ℓ z) (hℓ_meas : Measurable ℓ)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf_meas : Measurable f)
    (hf_int : Integrable (fun ω ↦ ℓ (Y ω - f (X ω))) P)
    (hopt : ∀ᵐ x ∂(P.map X), ∀ c : ℝ,
      Integrable (fun y ↦ ℓ (y - c)) (condDistrib Y X P x) →
        ∫ y, ℓ (y - f x) ∂(condDistrib Y X P x) ≤ ∫ y, ℓ (y - c) ∂(condDistrib Y X P x)) :
    (∀ g : EuclideanSpace ℝ (Fin n) → ℝ, Measurable g →
      Integrable (fun ω ↦ ℓ (Y ω - g (X ω))) P →
        ∫ ω, ℓ (Y ω - f (X ω)) ∂P ≤ ∫ ω, ℓ (Y ω - g (X ω)) ∂P) ∧
    (∀ᵐ ω ∂P, Integrable (fun y ↦ ℓ (y - f (X ω))) (condDistrib Y X P (X ω)) ∧
      (∀ c : ℝ, Integrable (fun y ↦ ℓ (y - c)) (condDistrib Y X P (X ω)) →
        ∫ y, ℓ (y - f (X ω)) ∂(condDistrib Y X P (X ω)) ≤
          ∫ y, ℓ (y - c) ∂(condDistrib Y X P (X ω))) ∧
      IsMinOn (fun c : ℝ ↦ ∫⁻ y, ENNReal.ofReal (ℓ (y - c)) ∂(condDistrib Y X P (X ω)))
        univ (f (X ω))) :=
  expectation_regression_optimal_of_ae_condDistrib P hX hY hℓ_nonneg hℓ_meas hf_meas hf_int hopt

/-- **Example 4.1 (`Least Squares`, Eq. `(4.12)`)**: if `Y ∈ L²(P)` and
`f x = ∫ y, y ∂(condDistrib Y X P x)` for `(P.map X)`-a.e. `x`, then `f` minimizes
`g ↦ ∫ ω, (Y ω - g (X ω)) ^ 2 ∂P` over all measurable predictors `g` with `g ∘ X ∈ L²(P)`. -/
theorem least_squares_regression_optimal (P : Measure Ω) [IsProbabilityMeasure P]
    {X : Ω → EuclideanSpace ℝ (Fin n)} {Y : Ω → ℝ}
    (hX : AEMeasurable X P) (hY : MemLp Y 2 P)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf_meas : Measurable f)
    (hf_lp : MemLp (fun ω ↦ f (X ω)) 2 P)
    (hf_cond : ∀ᵐ x ∂(P.map X), f x = ∫ y, y ∂(condDistrib Y X P x)) :
    ∀ g : EuclideanSpace ℝ (Fin n) → ℝ, Measurable g → MemLp (fun ω ↦ g (X ω)) 2 P →
      ∫ ω, (Y ω - f (X ω)) ^ 2 ∂P ≤ ∫ ω, (Y ω - g (X ω)) ^ 2 ∂P := by
  have hf_int : Integrable (fun ω ↦ (Y ω - f (X ω)) ^ 2) P := (hY.sub hf_lp).integrable_sq
  have hdis : ∀ᵐ x ∂(P.map X), Integrable (fun y ↦ (y - f x) ^ 2) (condDistrib Y X P x) :=
    ((integrable_map_measure ((measurable_snd.sub (hf_meas.comp measurable_fst)).pow_const
      2).aestronglyMeasurable (hX.prodMk hY.aemeasurable)).mpr hf_int).condDistrib_ae_map
      hX hY.aemeasurable
  have hopt : ∀ᵐ x ∂(P.map X), ∀ c : ℝ,
      Integrable (fun y ↦ (y - c) ^ 2) (condDistrib Y X P x) →
        ∫ y, (y - f x) ^ 2 ∂(condDistrib Y X P x) ≤ ∫ y, (y - c) ^ 2 ∂(condDistrib Y X P x) := by
    filter_upwards [hf_cond, hdis] with x hfx hx_int c _
    have hsub : Integrable (fun y ↦ y - f x) (condDistrib Y X P x) :=
      Integrable.mono' ((integrable_const (1 : ℝ)).add hx_int)
        (measurable_id.sub measurable_const).aestronglyMeasurable (Eventually.of_forall fun y ↦ by
          simp only [Pi.add_apply, Real.norm_eq_abs]
          nlinarith [sq_nonneg (|y - f x| - 1 / 2), abs_nonneg (y - f x), sq_abs (y - f x)])
    have hmean0 : ∫ y, (y - f x) ∂(condDistrib Y X P x) = 0 := by
      rw [integral_sub ((hsub.add (integrable_const (f x))).congr
          (Eventually.of_forall fun y ↦ by simp)) (integrable_const (f x)),
        integral_const, probReal_univ, one_smul, ← hfx, sub_self]
    have hlin : ∫ y, (2 * (f x - c) * (y - f x) + (f x - c) ^ 2) ∂(condDistrib Y X P x) =
        (f x - c) ^ 2 := by
      rw [integral_add (hsub.const_mul (2 * (f x - c))) (integrable_const ((f x - c) ^ 2)),
        integral_const_mul, hmean0, mul_zero, zero_add, integral_const, probReal_univ, one_smul]
    have hadd := integral_add hx_int
      ((hsub.const_mul (2 * (f x - c))).add (integrable_const ((f x - c) ^ 2)))
    simp only [Pi.add_apply] at hadd
    rw [show (fun y ↦ (y - c) ^ 2) =
        fun y ↦ (y - f x) ^ 2 + (2 * (f x - c) * (y - f x) + (f x - c) ^ 2) by ext y; ring,
      hadd, hlin]; nlinarith [sq_nonneg (f x - c)]
  exact fun g hg hg_lp ↦ (regression_theorem_euclidean P hX hY.aemeasurable (fun z ↦ sq_nonneg z)
    (measurable_id.pow_const 2) hf_meas hf_int hopt).1 g hg (hY.sub hg_lp).integrable_sq

/-- Asymmetric Koenker–Bassett quantile pinball loss
`ℓ_α(z) = (α / (1 - α)) * max z 0 + max (-z) 0`. -/
noncomputable def quantilePinballLoss (α z : ℝ) : ℝ :=
  (α / (1 - α)) * max z 0 + max (-z) 0

theorem quantilePinballLoss_def (α z : ℝ) :
    quantilePinballLoss α z = (α / (1 - α)) * max z 0 + max (-z) 0 := by rfl

@[simp, grind =]
theorem quantilePinballLoss_apply (α z : ℝ) :
    quantilePinballLoss α z = (α / (1 - α)) * max z 0 + max (-z) 0 := by rfl

private lemma quantilePinballLoss_eq_sub (α z : ℝ) (hα : α ∈ Ioo 0 1) :
    quantilePinballLoss α z = (1 - α)⁻¹ * max z 0 - z := by
  have h1 : 1 - α ≠ 0 := sub_ne_zero.mpr hα.2.ne'
  rw [quantilePinballLoss_apply]; rcases le_total z 0 with hz | hz
  · rw [max_eq_right hz, max_eq_left (neg_nonneg.mpr hz)]; ring
  · rw [max_eq_left hz, max_eq_right (neg_nonpos.mpr hz)]; field_simp [h1]; ring

private lemma quantilePinballLoss_nonneg {α : ℝ} (hα : α ∈ Ioo 0 1) (z : ℝ) :
    0 ≤ quantilePinballLoss α z :=
  add_nonneg (mul_nonneg (div_nonneg hα.1.le (sub_pos.mpr hα.2).le) (le_max_right _ _))
    (le_max_right _ _)

/-- For `α ∈ (0, 1)` and an integrable probability measure `μ` on `ℝ`, the global minimizers of
`t ↦ ∫ y, quantilePinballLoss α (y - t) ∂μ` coincide with `erealQuantileInterval μ α`. -/
theorem argmin_integral_quantilePinballLoss_eq_quantileInterval {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hμ : Integrable id μ) {α : ℝ} (hα : α ∈ Ioo 0 1) :
    {c : ℝ | IsMinOn (fun t ↦ ∫ y, quantilePinballLoss α (y - t) ∂μ) univ c} =
      erealQuantileInterval μ α := by
  have h_eq : ∀ t : ℝ, ∫ y, quantilePinballLoss α (y - t) ∂μ =
      rockafellarUryasevObj μ α t - ∫ y, y ∂μ := fun t ↦ by
    have hmax : Integrable (fun y : ℝ ↦ (1 - α)⁻¹ * max (y - t) 0) μ :=
      ((hμ.sub (integrable_const t)).sup (integrable_const 0)).const_mul (1 - α)⁻¹
    have hsub := integral_sub (hmax.add (integrable_const t)) hμ
    simp only [Pi.add_apply, id_eq] at hsub
    rw [show (fun y ↦ quantilePinballLoss α (y - t)) =
        fun y ↦ ((1 - α)⁻¹ * max (y - t) 0 + t) - y by
        ext y; rw [quantilePinballLoss_eq_sub α (y - t) hα]; ring,
      hsub, integral_add hmax (integrable_const t), integral_const_mul, integral_const,
      probReal_univ, one_smul, rockafellarUryasevObj_apply]; ring
  rw [← argmin_rockafellarUryasevObj_eq_erealQuantileInterval hμ hα]; ext c
  simp only [mem_ofPred_eq, isMinOn_iff, mem_univ, true_implies, h_eq, sub_le_sub_iff_right]

private lemma condDistrib_ae_integrable_id (P : Measure Ω) [IsProbabilityMeasure P]
    {X : Ω → EuclideanSpace ℝ (Fin n)} {Y : Ω → ℝ}
    (hX : AEMeasurable X P) (hY : Integrable Y P) :
    ∀ᵐ x ∂(P.map X), Integrable id (condDistrib Y X P x) :=
  ((integrable_map_measure measurable_snd.aestronglyMeasurable
    (hX.prodMk hY.aemeasurable)).mpr hY).condDistrib_ae_map hX hY.aemeasurable

/-- **Example 4.2 (`Quantile Regression`, Eq. `(4.13)`)**: if `α ∈ (0, 1)`, `Y` is integrable, and
measurable `f` satisfies `f x ∈ erealQuantileInterval (condDistrib Y X P x) α` `(P.map X)`-a.e.,
then `f` minimizes pinball regression error over all measurable `g` with integrable `g ∘ X`. -/
theorem quantile_regression_optimal (P : Measure Ω) [IsProbabilityMeasure P]
    {X : Ω → EuclideanSpace ℝ (Fin n)} {Y : Ω → ℝ}
    (hX : AEMeasurable X P) (hY : Integrable Y P)
    {α : ℝ} (hα : α ∈ Ioo 0 1)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf_meas : Measurable f)
    (hf_int : Integrable (fun ω ↦ f (X ω)) P)
    (hf_cond : ∀ᵐ x ∂(P.map X), f x ∈ erealQuantileInterval (condDistrib Y X P x) α) :
    ∀ g : EuclideanSpace ℝ (Fin n) → ℝ, Measurable g → Integrable (fun ω ↦ g (X ω)) P →
      ∫ ω, quantilePinballLoss α (Y ω - f (X ω)) ∂P ≤
        ∫ ω, quantilePinballLoss α (Y ω - g (X ω)) ∂P := by
  have hℓ_meas : Measurable (quantilePinballLoss α) := by
    rw [show quantilePinballLoss α = fun z ↦ (α / (1 - α)) * max z 0 + max (-z) 0 from
      funext (quantilePinballLoss_apply α)]; fun_prop
  have hloss_int : ∀ h : EuclideanSpace ℝ (Fin n) → ℝ, Measurable h →
      Integrable (fun ω ↦ h (X ω)) P →
      Integrable (fun ω ↦ quantilePinballLoss α (Y ω - h (X ω))) P := fun h hh hh_int ↦
    Integrable.mono' ((hY.sub hh_int).norm.const_mul (α / (1 - α) + 1))
      (hℓ_meas.aestronglyMeasurable.comp_aemeasurable
        (hY.aemeasurable.sub (hh.comp_aemeasurable hX))) (Eventually.of_forall fun ω ↦ by
        simp only [Pi.sub_apply]
        rw [Real.norm_of_nonneg (quantilePinballLoss_nonneg hα _), quantilePinballLoss_apply,
          Real.norm_eq_abs]
        have hc : 0 ≤ α / (1 - α) := div_nonneg hα.1.le (sub_pos.mpr hα.2).le
        nlinarith [max_le (le_abs_self (Y ω - h (X ω))) (abs_nonneg _),
          max_le (neg_le_abs (Y ω - h (X ω))) (abs_nonneg _)])
  have hopt : ∀ᵐ x ∂(P.map X), ∀ c : ℝ,
      Integrable (fun y ↦ quantilePinballLoss α (y - c)) (condDistrib Y X P x) →
        ∫ y, quantilePinballLoss α (y - f x) ∂(condDistrib Y X P x) ≤
          ∫ y, quantilePinballLoss α (y - c) ∂(condDistrib Y X P x) := by
    filter_upwards [hf_cond, condDistrib_ae_integrable_id P hX hY] with x hfx hx_int c _
    rw [← argmin_integral_quantilePinballLoss_eq_quantileInterval hx_int hα] at hfx
    exact hfx (mem_univ c)
  exact fun g hg hg_int ↦ (regression_theorem_euclidean P hX hY.aemeasurable
    (quantilePinballLoss_nonneg hα) hℓ_meas hf_meas (hloss_int f hf_meas hf_int) hopt).1
    g hg (hloss_int g hg hg_int)

private lemma vapnikLoss_eq_add_max {ε : ℝ} (hε : 0 ≤ ε) (z : ℝ) :
    vapnikLoss ε z = max (z - ε) 0 + max (-z - ε) 0 := by
  rw [vapnikLoss_apply]; rcases le_total 0 z with hz | hz
  · rw [abs_of_nonneg hz, max_eq_right (show -z - ε ≤ 0 by linarith), add_zero]
  · rw [abs_of_nonpos hz, max_eq_right (show z - ε ≤ 0 by linarith), zero_add]

private lemma isProbabilityMeasure_neg {μ : Measure ℝ} [IsProbabilityMeasure μ] :
    IsProbabilityMeasure μ.neg := Measure.neg_def (μ := μ) ▸ map_prob measurable_neg.aemeasurable

private lemma integrable_id_neg {μ : Measure ℝ} (hμ : Integrable id μ) : Integrable id μ.neg :=
  Measure.neg_def (μ := μ) ▸ map_int_id hμ.neg

private lemma rvExpectedShortfall_neg_eq (P : Measure Ω) (β : ℝ) {ξ : Ω → ℝ}
    (hξ : AEMeasurable ξ P) :
    expectedShortfall (P.map ξ).neg β = rvExpectedShortfall P β (fun ω ↦ -ξ ω) := by
  rw [rvExpectedShortfall_apply, Measure.neg_def,
    AEMeasurable.map_map_of_aemeasurable measurable_neg.aemeasurable hξ]; rfl

private lemma neg_mem_quantileInterval_neg_iff {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {α : ℝ} (hα : α ∈ Ico (0 : ℝ) 1) (x : ℝ) :
    -x ∈ erealQuantileInterval μ.neg ((1 + α) / 2) ↔ x ∈ erealQuantileInterval μ ((1 - α) / 2) := by
  have hβ₁ : (1 - α) / 2 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hα.2], by linarith [hα.1]⟩
  have hβ₂ : (1 + α) / 2 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hα.1], by linarith [hα.2]⟩
  rw [erealQuantileInterval_eq_Icc _ hβ₂, erealQuantileInterval_eq_Icc _ hβ₁, mem_Icc, mem_Icc,
    Measure.quantile_neg hβ₂.1 hβ₂.2, Measure.upperQuantile_neg hβ₂.1 hβ₂.2,
    show 1 - (1 + α) / 2 = (1 - α) / 2 by ring]
  exact ⟨fun ⟨_, _⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨_, _⟩ ↦ ⟨by linarith, by linarith⟩⟩

private noncomputable def symmDualBound (P : Measure Ω) (α : ℝ) (ξ : Ω → ℝ) : ℝ :=
  ((1 - α) / 2) *
    (rvExpectedShortfall P ((1 + α) / 2) ξ + rvExpectedShortfall P ((1 + α) / 2) (fun ω ↦ -ξ ω))

private lemma integrable_vapnikLoss {P : Measure Ω} [IsFiniteMeasure P]
    {Z : Ω → ℝ} (hZ : Integrable Z P) (ε : ℝ) :
    Integrable (fun ω ↦ vapnikLoss ε (Z ω)) P :=
  ((hZ.abs.sub (integrable_const ε)).sup (integrable_const 0)).congr
    (Eventually.of_forall fun _ ↦ (vapnikLoss_apply _ _).symm)

private lemma vapnikErrorReal_sub_split {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : Ω → ℝ} (hξ : Integrable ξ P) {ε : ℝ} (hε : 0 ≤ ε) (d : ℝ) :
    vapnikErrorReal P ε (fun ω ↦ ξ ω - d) =
      (∫ y, max (y - (d + ε)) 0 ∂(P.map ξ)) + ∫ y, max (y - (ε - d)) 0 ∂((P.map ξ).neg) := by
  have h1 : Integrable (fun ω ↦ max (ξ ω - (d + ε)) 0) P :=
    (hξ.sub (integrable_const _)).sup (integrable_const 0)
  have h2 : Integrable (fun ω ↦ max (-ξ ω - (ε - d)) 0) P :=
    (hξ.neg.sub (integrable_const _)).sup (integrable_const 0)
  have hm2 : ∫ ω, max (-ξ ω - (ε - d)) 0 ∂P = ∫ y, max (y - (ε - d)) 0 ∂((P.map ξ).neg) := by
    rw [Measure.neg_def,
      integral_map measurable_neg.aemeasurable (Continuous.aestronglyMeasurable (by fun_prop)),
      integral_map hξ.aemeasurable (Continuous.aestronglyMeasurable (by fun_prop))]
  rw [vapnikErrorReal_apply, show (fun ω ↦ vapnikLoss ε (ξ ω - d)) =
      fun ω ↦ max (ξ ω - (d + ε)) 0 + max (-ξ ω - (ε - d)) 0 by
      ext ω; rw [vapnikLoss_eq_add_max hε (ξ ω - d)]; congr 1 <;> congr 1 <;> ring,
    integral_add h1 h2,
    integral_map hξ.aemeasurable (Continuous.aestronglyMeasurable (by fun_prop)), hm2]

private lemma symmDualBound_sub_eq_add (P : Measure Ω) {α : ℝ} {ξ : Ω → ℝ}
    (hξ : AEMeasurable ξ P) (ε c : ℝ) :
    symmDualBound P α ξ - (1 - α) * ε =
      (1 - (1 + α) / 2) * (expectedShortfall (P.map ξ) ((1 + α) / 2) - (c + ε)) +
        (1 - (1 + α) / 2) * (expectedShortfall (P.map ξ).neg ((1 + α) / 2) - (ε - c)) := by
  rw [symmDualBound, rvExpectedShortfall_apply (P := P) (X := ξ),
    ← rvExpectedShortfall_neg_eq P ((1 + α) / 2) hξ]; ring

private lemma symmDualBound_sub_le_vapnikErrorReal (P : Measure Ω) [IsProbabilityMeasure P]
    {α : ℝ} (hα : α ∈ Ico (0 : ℝ) 1) {ξ : Ω → ℝ} (hξ : Integrable ξ P)
    {ε : ℝ} (hε : 0 ≤ ε) (d : ℝ) :
    symmDualBound P α ξ - (1 - α) * ε ≤ vapnikErrorReal P ε (fun ω ↦ ξ ω - d) := by
  have _ := map_prob hξ.aemeasurable; have _ := isProbabilityMeasure_neg (μ := P.map ξ)
  have hβ₂ : (1 + α) / 2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hα.1], by linarith [hα.2]⟩
  rw [vapnikErrorReal_sub_split hξ hε d, symmDualBound_sub_eq_add P hξ.aemeasurable ε d]
  exact add_le_add (one_sub_mul_expectedShortfall_sub_le (map_int_id hξ) hβ₂ (d + ε))
    (one_sub_mul_expectedShortfall_sub_le (integrable_id_neg (map_int_id hξ)) hβ₂ (ε - d))

private lemma vapnikErrorReal_add_mul_eq_symmDualBound_iff (P : Measure Ω)
    [IsProbabilityMeasure P] {α : ℝ} (hα : α ∈ Ico (0 : ℝ) 1) {ξ : Ω → ℝ} (hξ : Integrable ξ P)
    {ε : ℝ} (hε : 0 ≤ ε) (c : ℝ) :
    vapnikErrorReal P ε (fun ω ↦ ξ ω - c) + (1 - α) * ε = symmDualBound P α ξ ↔
      c - ε ∈ rvQuantileInterval P ((1 - α) / 2) ξ ∧
        c + ε ∈ rvQuantileInterval P ((1 + α) / 2) ξ := by
  let μ := P.map ξ; have _ := map_prob hξ.aemeasurable
  have _ := isProbabilityMeasure_neg (μ := μ); have hμ := map_int_id hξ
  have hβ₂ : (1 + α) / 2 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hα.1], by linarith [hα.2]⟩
  have hβ₂c : (1 + α) / 2 ∈ Icc (0 : ℝ) 1 := ⟨hβ₂.1.le, hβ₂.2.le⟩
  have h1 : c + ε ∈ rvQuantileInterval P ((1 + α) / 2) ξ ↔
      (1 - (1 + α) / 2) * (expectedShortfall μ ((1 + α) / 2) - (c + ε)) =
        ∫ y, max (y - (c + ε)) 0 ∂μ := by
    rw [rvQuantileInterval_def, mem_erealQuantileInterval_iff_measureReal hβ₂, ← mem_Icc,
      one_sub_mul_expectedShortfall_sub_eq_iff hμ hβ₂c]
  have h2 : c - ε ∈ rvQuantileInterval P ((1 - α) / 2) ξ ↔
      (1 - (1 + α) / 2) * (expectedShortfall μ.neg ((1 + α) / 2) - (ε - c)) =
        ∫ y, max (y - (ε - c)) 0 ∂μ.neg := by
    rw [rvQuantileInterval_def, ← neg_mem_quantileInterval_neg_iff hα,
      show -(c - ε) = ε - c by ring, mem_erealQuantileInterval_iff_measureReal hβ₂, ← mem_Icc,
      one_sub_mul_expectedShortfall_sub_eq_iff (integrable_id_neg hμ) hβ₂c]
  have hb1 := one_sub_mul_expectedShortfall_sub_le hμ hβ₂c (c + ε)
  have hb2 := one_sub_mul_expectedShortfall_sub_le (integrable_id_neg hμ) hβ₂c (ε - c)
  rw [h1, h2]; refine ⟨fun heq ↦ ?_, fun ⟨he2, he1⟩ ↦ ?_⟩
  · have hsum : symmDualBound P α ξ - (1 - α) * ε = vapnikErrorReal P ε (fun ω ↦ ξ ω - c) :=
      by linarith
    rw [vapnikErrorReal_sub_split hξ hε c, symmDualBound_sub_eq_add P hξ.aemeasurable ε c] at hsum
    exact ⟨by linarith, by linarith⟩
  · have hsum := congrArg₂ (· + ·) he1 he2
    rw [← vapnikErrorReal_sub_split hξ hε c,
      ← symmDualBound_sub_eq_add P hξ.aemeasurable ε c] at hsum; linarith

/-- Every member of `vapnikShiftedQuantileStatistic μ ε α₀ id` with `0 ≤ ε`, `α₀ ∈ [0, 1)` is a
global minimizer of `t ↦ ∫ y, vapnikLoss ε (y - t) ∂μ`. -/
theorem isMinOn_integral_vapnikLoss_of_mem_vapnikShiftedQuantileStatistic {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hμ : Integrable id μ) {ε α₀ c : ℝ} (hε : 0 ≤ ε)
    (hα₀ : α₀ ∈ Ico 0 1) (hc : c ∈ vapnikShiftedQuantileStatistic μ ε α₀ id) :
    IsMinOn (fun t ↦ ∫ y, vapnikLoss ε (y - t) ∂μ) univ c := by
  have heq := (vapnikErrorReal_add_mul_eq_symmDualBound_iff μ hα₀ hμ hε c).mpr
    (mem_vapnikShiftedQuantileStatistic_iff.mp hc)
  intro t _; have hlb := symmDualBound_sub_le_vapnikErrorReal μ hα₀ hμ hε t
  simp only [id_eq] at heq hlb; dsimp only [mem_ofPred_eq]
  rw [← vapnikErrorReal_apply μ ε (fun y ↦ y - c), ← vapnikErrorReal_apply μ ε (fun y ↦ y - t)]
  linarith

/-- If `c ∈ vapnikShiftedQuantileStatistic μ ε α₀ id` with `α₀ ∈ [0, 1)`, then
`α₀ ∈ vapnikAlphaSet μ ε id`. -/
theorem mem_vapnikAlphaSet_of_mem_vapnikShiftedQuantileStatistic {μ : Measure ℝ} {ε α₀ c : ℝ}
    (hα₀ : α₀ ∈ Ico 0 1) (hc : c ∈ vapnikShiftedQuantileStatistic μ ε α₀ id) :
    α₀ ∈ vapnikAlphaSet μ ε id := by
  rw [mem_vapnikShiftedQuantileStatistic_iff] at hc
  exact mem_vapnikAlphaSet_iff.mpr ⟨hα₀, c + ε, hc.2, c - ε, hc.1, by ring⟩

/-- **Vapnik Conditional Statistic (`\label{conditional statistic true}`, Eq. `(4.14)`)**: if
`0 ≤ ε`, `Y` is integrable, and measurable `f` satisfies
`f x ∈ vapnikShiftedQuantileStatistic (condDistrib Y X P x) ε (α x) id` with `α x ∈ [0, 1)` for
`(P.map X)`-a.e. `x`, then `f` globally minimizes `vapnikErrorReal P ε`. -/
theorem vapnik_conditional_statistic_optimal (P : Measure Ω) [IsProbabilityMeasure P]
    {X : Ω → EuclideanSpace ℝ (Fin n)} {Y : Ω → ℝ}
    (hX : AEMeasurable X P) (hY : Integrable Y P)
    {ε : ℝ} (hε : 0 ≤ ε)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf_meas : Measurable f)
    (hf_int : Integrable (fun ω ↦ f (X ω)) P)
    (α : EuclideanSpace ℝ (Fin n) → ℝ)
    (hα : ∀ᵐ x ∂(P.map X), α x ∈ Ico 0 1)
    (hf_cond : ∀ᵐ x ∂(P.map X),
      f x ∈ vapnikShiftedQuantileStatistic (condDistrib Y X P x) ε (α x) id) :
    ∀ g : EuclideanSpace ℝ (Fin n) → ℝ, Measurable g → Integrable (fun ω ↦ g (X ω)) P →
      vapnikErrorReal P ε (fun ω ↦ Y ω - f (X ω)) ≤
        vapnikErrorReal P ε (fun ω ↦ Y ω - g (X ω)) := by
  have hopt : ∀ᵐ x ∂(P.map X), ∀ c : ℝ,
      Integrable (fun y ↦ vapnikLoss ε (y - c)) (condDistrib Y X P x) →
        ∫ y, vapnikLoss ε (y - f x) ∂(condDistrib Y X P x) ≤
          ∫ y, vapnikLoss ε (y - c) ∂(condDistrib Y X P x) := by
    filter_upwards [condDistrib_ae_integrable_id P hX hY, hα, hf_cond] with x hx_int hxα hfx c _
    exact isMinOn_integral_vapnikLoss_of_mem_vapnikShiftedQuantileStatistic
      hx_int hε hxα hfx (mem_univ c)
  intro g hg hg_int
  simpa only [vapnikErrorReal_apply] using (regression_theorem_euclidean P hX hY.aemeasurable
    (fun z ↦ by rw [vapnikLoss_apply]; exact le_max_right _ _) (meas_vapnikLoss ε) hf_meas
    (integrable_vapnikLoss (hY.sub hf_int) ε) hopt).1 g hg
    (integrable_vapnikLoss (hY.sub hg_int) ε)

end GeneralizedRegression

section HomoskedasticAndSVREstimation
variable {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}

private lemma condDistrib_add_of_indepFun {E : Type*} [MeasurableSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P] {X : Ω → E} {ξ : Ω → ℝ}
    (hX : AEMeasurable X P) (hξ : AEMeasurable ξ P) (hInd : IndepFun X ξ P)
    {f₀ : E → ℝ} (hf₀ : Measurable f₀) :
    condDistrib (fun ω ↦ f₀ (X ω) + ξ ω) X P =ᵐ[P.map X] fun x ↦ (P.map ξ).map (· + f₀ x) := by
  let φ : E × ℝ → E × ℝ := fun p ↦ (p.1, p.2 + f₀ p.1)
  have hκm : Measurable (fun p : E × ℝ ↦ p.2 + f₀ p.1) :=
    measurable_snd.add (hf₀.comp measurable_fst)
  let κ : Kernel E ℝ :=
    (Kernel.id.prod (Kernel.const E (P.map ξ))).map (fun p : E × ℝ ↦ p.2 + f₀ p.1)
  have _ : IsMarkovKernel (Kernel.const E (P.map ξ)) := ⟨fun _ ↦ map_prob hξ⟩
  have _ : IsMarkovKernel κ := Kernel.IsMarkovKernel.map _ hκm
  have hκ_eq : ∀ x : E, κ x = (P.map ξ).map (· + f₀ x) := fun x ↦ by
    rw [Kernel.map_apply _ hκm, Kernel.prod_apply, Kernel.id_apply, Kernel.const_apply]
    refine Measure.ext fun t ht ↦ ?_
    rw [Measure.map_apply hκm ht, Measure.map_apply (measurable_add_const (f₀ x)) ht,
      Measure.prod_apply (ht.preimage hκm),
      lintegral_dirac' _ (measurable_measure_prodMk_left (ht.preimage hκm))]; rfl
  have hcomp : P.map (fun ω ↦ (X ω, f₀ (X ω) + ξ ω)) = (P.map X) ⊗ₘ κ := by
    have hφm : Measurable φ := measurable_fst.prodMk hκm
    rw [show P.map (fun ω ↦ (X ω, f₀ (X ω) + ξ ω)) = ((P.map X).prod (P.map ξ)).map φ by
      rw [← hInd.map_prod_eq_prod_map_map hX hξ,
        AEMeasurable.map_map_of_aemeasurable hφm.aemeasurable (hX.prodMk hξ)]
      congr 1; funext ω; exact Prod.ext rfl (add_comm _ _)]
    refine Measure.ext_prod fun {s} {t} hs ht ↦ ?_
    rw [Measure.map_apply hφm (hs.prod ht), Measure.compProd_apply_prod hs ht,
      Measure.prod_apply ((hs.prod ht).preimage hφm), ← lintegral_indicator hs]
    congr 1; ext x; by_cases hx : x ∈ s
    · rw [indicator_of_mem hx, hκ_eq x, Measure.map_apply (measurable_add_const (f₀ x)) ht]
      congr 1; ext y; simp [φ, hx]
    · rw [indicator_of_notMem hx, show Prod.mk x ⁻¹' (φ ⁻¹' (s ×ˢ t)) = ∅ by
        ext y; simp [φ, hx], measure_empty]
  exact (condDistrib_ae_eq_of_measure_eq_compProd hX ((hf₀.comp_aemeasurable hX).add hξ)
    hcomp).mono fun x hx ↦ hx.trans (hκ_eq x)

private lemma integrable_inner {P : Measure Ω}
    {X : Ω → EuclideanSpace ℝ (Fin n)} (hX : Integrable X P) (w : EuclideanSpace ℝ (Fin n)) :
    Integrable (fun ω ↦ ⟪w, X ω⟫) P :=
  (hX.norm.const_mul ‖w‖).mono'
    ((continuous_const.inner continuous_id).comp_aestronglyMeasurable hX.aestronglyMeasurable)
    (Eventually.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact abs_real_inner_le_norm w (X ω))

private lemma integrable_linearResidual {P : Measure Ω} [IsFiniteMeasure P]
    {X : Ω → EuclideanSpace ℝ (Fin n)} {Y : Ω → ℝ}
    (hX : Integrable X P) (hY : Integrable Y P) (w : EuclideanSpace ℝ (Fin n)) (b : ℝ) :
    Integrable (linearResidual X Y w b) P :=
  (hY.sub ((integrable_inner hX w).add (integrable_const b))).congr
    (Eventually.of_forall fun _ ↦ by simp)

private lemma vapnikErrorReal_eq_integral_map {P : Measure Ω} {Z : Ω → ℝ}
    (hZ : Integrable Z P) (ε : ℝ) :
    vapnikErrorReal P ε Z = ∫ x, max (x - ε) 0 ∂(P.map (fun ω ↦ |Z ω|)) := by
  rw [vapnikErrorReal_apply,
    integral_map hZ.abs.aemeasurable (Continuous.aestronglyMeasurable (by fun_prop))]
  simp only [vapnikLoss_apply]

/-- At `α = 0`, the non-scaled CVaR norm equals `E[|Z|]`. -/
theorem cvarNorm_zero_eq_integral_abs {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : Ω → ℝ} (hZ : Integrable Z P) : cvarNorm P 0 Z = ∫ ω, |Z ω| ∂P := by
  rw [cvarNorm_apply, sub_zero, one_mul, rvExpectedShortfall_apply, expectedShortfall_zero]
  simpa only [id_eq] using integral_map hZ.abs.aemeasurable aestronglyMeasurable_id

/-- Upper bound for the non-scaled CVaR norm via the Rockafellar–Uryasev / Vapnik objective. -/
theorem cvarNorm_le_vapnikErrorReal_add_mul (P : Measure Ω) [IsProbabilityMeasure P]
    {α : ℝ} (hα : α ∈ Ico (0 : ℝ) 1) {Z : Ω → ℝ} (hZ : Integrable Z P) (t : ℝ) :
    cvarNorm P α Z ≤ vapnikErrorReal P t Z + (1 - α) * t := by
  have _ := map_prob hZ.abs.aemeasurable
  have hle := one_sub_mul_expectedShortfall_sub_le (map_int_id hZ.abs) ⟨hα.1, hα.2.le⟩ t
  rw [← vapnikErrorReal_eq_integral_map hZ t] at hle
  rw [cvarNorm_apply, rvExpectedShortfall_apply]; linarith

/-- Existence of a nonnegative `α`-quantile `ε` of `|Z|` attaining the non-scaled CVaR norm. -/
theorem exists_nonneg_vapnikErrorReal_add_mul_eq_cvarNorm (P : Measure Ω)
    [IsProbabilityMeasure P] {α : ℝ} (hα : α ∈ Ico (0 : ℝ) 1) {Z : Ω → ℝ}
    (hZ : Integrable Z P) :
    ∃ ε : ℝ, 0 ≤ ε ∧ ε ∈ rvQuantileInterval P α (fun ω ↦ |Z ω|) ∧
      vapnikErrorReal P ε Z + (1 - α) * ε = cvarNorm P α Z := by
  let μ := P.map (fun ω ↦ |Z ω|); have _ := map_prob hZ.abs.aemeasurable
  rcases hα.1.eq_or_lt with rfl | h0
  · obtain ⟨m, hm0, hm_ess, hm_q⟩ := exists_eq_coe_and_erealQuantileInterval_zero_eq_singleton
      ((ae_map_iff hZ.abs.aemeasurable measurableSet_Ici).mpr
        (Eventually.of_forall fun ω ↦ abs_nonneg (Z ω)))
    have h1 := integral_congr_ae (((ae_map_iff hZ.abs.aemeasurable measurableSet_Ici).mp
      ((ae_essInf_le (f := fun x : ℝ ↦ (x : EReal)) (μ := μ)).mono fun x hx ↦
        EReal.coe_le_coe_iff.mp (hm_ess.symm.le.trans hx))).mono fun ω hω ↦
      show vapnikLoss m (Z ω) + m = |Z ω| by
        simp only [vapnikLoss_apply, max_eq_left (sub_nonneg.mpr hω), sub_add_cancel])
    refine ⟨m, hm0, mem_rvQuantileInterval_iff.mpr (by rw [hm_q]; exact mem_singleton m), ?_⟩
    rw [cvarNorm_zero_eq_integral_abs hZ, sub_zero, one_mul, vapnikErrorReal_apply, ← h1,
      integral_add (integrable_vapnikLoss hZ m) (integrable_const m),
      integral_const, probReal_univ, one_smul]
  · let t := valueAtRisk μ α
    have ht_mem : t ∈ erealQuantileInterval μ α := by
      rw [erealQuantileInterval_eq_Icc μ ⟨h0, hα.2⟩, mem_Icc]; dsimp [t]; rw [valueAtRisk_apply]
      exact ⟨le_rfl, Measure.quantile_le_upperQuantile μ h0 hα.2⟩
    have ht0 : 0 ≤ t := by
      by_contra hlt; push Not at hlt
      have hle := ((mem_erealQuantileInterval_iff_measureReal ⟨h0, hα.2⟩).mp ht_mem).2
      have h0m : μ (Iic t) = 0 := by
        rw [Measure.map_apply_of_aemeasurable hZ.abs.aemeasurable measurableSet_Iic,
          show (fun ω ↦ |Z ω|) ⁻¹' Iic t = ∅ by
            ext ω; simp [not_le.mpr (hlt.trans_le (abs_nonneg _))], measure_empty]
      rw [cdf_eq_real, Measure.real, h0m] at hle; simp at hle; linarith
    have hru := rockafellarUryasevObj_valueAtRisk (map_int_id hZ.abs) ⟨h0, hα.2⟩
    rw [rockafellarUryasevObj_apply, ← vapnikErrorReal_eq_integral_map hZ t] at hru
    have hmul := congrArg ((1 - α) * ·) hru
    rw [mul_add, mul_inv_cancel_left₀ (sub_ne_zero.mpr hα.2.ne')] at hmul
    refine ⟨t, ht0, mem_rvQuantileInterval_iff.mpr ht_mem, ?_⟩
    rw [cvarNorm_apply, rvExpectedShortfall_apply]; linarith

private lemma symmDualBound_le_cvarNorm_sub (P : Measure Ω) [IsProbabilityMeasure P]
    {α : ℝ} (hα : α ∈ Ico (0 : ℝ) 1) {ξ : Ω → ℝ} (hξ : Integrable ξ P) (d : ℝ) :
    symmDualBound P α ξ ≤ cvarNorm P α (fun ω ↦ ξ ω - d) := by
  obtain ⟨ε, hε, _, heq⟩ :=
    exists_nonneg_vapnikErrorReal_add_mul_eq_cvarNorm P hα (hξ.sub (integrable_const d))
  change vapnikErrorReal P ε (fun ω ↦ ξ ω - d) + (1 - α) * ε =
    cvarNorm P α (fun ω ↦ ξ ω - d) at heq
  linarith [symmDualBound_sub_le_vapnikErrorReal P hα hξ hε d]

private lemma cvarNorm_sub_eq_symmDualBound_of_mem_cvarNormStatistic (P : Measure Ω)
    [IsProbabilityMeasure P] {α : ℝ} (hα : α ∈ Ico (0 : ℝ) 1) {ξ : Ω → ℝ}
    (hξ : Integrable ξ P) {c : ℝ} (hc : c ∈ cvarNormStatistic P α ξ) :
    cvarNorm P α (fun ω ↦ ξ ω - c) = symmDualBound P α ξ := by
  rcases mem_cvarNormStatistic_iff.mp hc with ⟨u, hu, v, hv, huv⟩
  have hex : ∃ u' ∈ rvQuantileInterval P ((1 - α) / 2) ξ,
      ∃ v' ∈ rvQuantileInterval P ((1 + α) / 2) ξ, (u' + v') / 2 = c ∧ u' ≤ v' := by
    rcases hα.1.eq_or_lt with rfl | h0
    · have hhalf : (1 - (0 : ℝ)) / 2 = (1 + 0) / 2 := by ring
      rw [mem_rvQuantileInterval_iff] at hu hv
      have hc_mem : c ∈ erealQuantileInterval (P.map ξ) ((1 + 0) / 2) := by
        rw [← show (1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v = c by simp only [smul_eq_mul]; linarith]
        exact (convex_erealQuantileInterval (P.map ξ) ((1 + 0) / 2)) (hhalf ▸ hu) hv
          (by norm_num) (by norm_num) (by norm_num)
      exact ⟨c, mem_rvQuantileInterval_iff.mpr (by rwa [hhalf]),
        c, mem_rvQuantileInterval_iff.mpr hc_mem, by ring, le_rfl⟩
    · have hβ₁ : (1 - α) / 2 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hα.2], by linarith⟩
      have hβ₂ : (1 + α) / 2 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith [hα.2]⟩
      have hu' := hu; have hv' := hv
      rw [mem_rvQuantileInterval_iff, erealQuantileInterval_eq_Icc _ hβ₁, mem_Icc] at hu'
      rw [mem_rvQuantileInterval_iff, erealQuantileInterval_eq_Icc _ hβ₂, mem_Icc] at hv'
      exact ⟨u, hu, v, hv, huv, hu'.2.trans
        ((Measure.upperQuantile_le_quantile (P.map ξ) hβ₁.1 (by linarith) hβ₂.2).trans hv'.1)⟩
  rcases hex with ⟨u', hu', v', hv', huv', _⟩
  let ε := (v' - u') / 2; have hε : 0 ≤ ε := by dsimp [ε]; linarith
  have hvap := (vapnikErrorReal_add_mul_eq_symmDualBound_iff P hα hξ hε c).mpr
    ⟨by rwa [show c - ε = u' by dsimp [ε]; linarith],
      by rwa [show c + ε = v' by dsimp [ε]; linarith]⟩
  exact le_antisymm (hvap ▸ cvarNorm_le_vapnikErrorReal_add_mul P hα
    (hξ.sub (integrable_const c)) ε) (symmDualBound_le_cvarNorm_sub P hα hξ c)

/-- Minimizers of `d ↦ cvarNorm P α (ξ - d)` coincide with `cvarNormStatistic P α ξ`. -/
theorem isMinOn_cvarNorm_sub_iff_mem_cvarNormStatistic (P : Measure Ω)
    [IsProbabilityMeasure P] {α : ℝ} (hα : α ∈ Ico (0 : ℝ) 1) {ξ : Ω → ℝ}
    (hξ : Integrable ξ P) {c : ℝ} :
    IsMinOn (fun d : ℝ ↦ cvarNorm P α (fun ω ↦ ξ ω - d)) univ c ↔
      c ∈ cvarNormStatistic P α ξ := by
  refine ⟨fun hmin ↦ ?_, fun hc d _ ↦ ?_⟩
  · have hβ₁ : (1 - α) / 2 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hα.2], by linarith [hα.1]⟩
    have hβ₂ : (1 + α) / 2 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hα.1], by linarith [hα.2]⟩
    obtain ⟨u₀, hu₀⟩ := erealQuantileInterval_nonempty (P.map ξ) hβ₁
    obtain ⟨v₀, hv₀⟩ := erealQuantileInterval_nonempty (P.map ξ) hβ₂
    have hc₀ : (u₀ + v₀) / 2 ∈ cvarNormStatistic P α ξ := mem_cvarNormStatistic_iff.mpr
      ⟨u₀, mem_rvQuantileInterval_iff.mpr hu₀, v₀, mem_rvQuantileInterval_iff.mpr hv₀, rfl⟩
    have hle₀ := hmin (mem_univ ((u₀ + v₀) / 2)); dsimp only [mem_ofPred_eq] at hle₀
    rw [cvarNorm_sub_eq_symmDualBound_of_mem_cvarNormStatistic P hα hξ hc₀] at hle₀
    obtain ⟨ε, hε, _, heq_vap⟩ :=
      exists_nonneg_vapnikErrorReal_add_mul_eq_cvarNorm P hα (hξ.sub (integrable_const c))
    obtain ⟨hmu, hmv⟩ := (vapnikErrorReal_add_mul_eq_symmDualBound_iff P hα hξ hε c).mp
      (heq_vap.trans (le_antisymm hle₀ (symmDualBound_le_cvarNorm_sub P hα hξ c)))
    exact mem_cvarNormStatistic_iff.mpr ⟨c - ε, hmu, c + ε, hmv, by ring⟩
  · dsimp only; rw [cvarNorm_sub_eq_symmDualBound_of_mem_cvarNormStatistic P hα hξ hc]
    exact symmDualBound_le_cvarNorm_sub P hα hξ d

private lemma cvarNormStatistic_map_add_right {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (α c : ℝ) :
    cvarNormStatistic (μ.map (· + c)) α id = (· + c) '' cvarNormStatistic μ α id := by
  ext y; simp only [mem_cvarNormStatistic_iff, rvQuantileInterval_def, Measure.map_id,
    erealQuantileInterval_map_add_right, mem_image]
  exact ⟨fun ⟨u, ⟨u', hu', _⟩, v, ⟨v', hv', _⟩, _⟩ ↦
      ⟨(u' + v') / 2, ⟨u', hu', v', hv', rfl⟩, by linarith⟩,
    fun ⟨z, ⟨u', hu', v', hv', _⟩, _⟩ ↦
      ⟨u' + c, ⟨u', hu', rfl⟩, v' + c, ⟨v', hv', rfl⟩, by linarith⟩⟩

/-- **Homoskedastic CVaR-Norm Optimality (`Section 4.3`)**: under the homoskedastic model
`Y = ⟪w₀, X⟫ + b₀ + ξ` with `X ⊥ ξ`, any `c ∈ cvarNormStatistic P α ξ` makes
`f x = ⟪w₀, x⟫ + b₀ + c` globally optimal for `cvarNorm P α (Y - g ∘ X)` over all measurable
predictors `g` with integrable `g ∘ X`. -/
theorem homoskedastic_cvarNorm_optimal (P : Measure Ω) [IsProbabilityMeasure P]
    {X : Ω → EuclideanSpace ℝ (Fin n)} {ξ : Ω → ℝ}
    (hX : Integrable X P) (hξ : Integrable ξ P) (hInd : IndepFun X ξ P)
    (w₀ : EuclideanSpace ℝ (Fin n)) (b₀ : ℝ)
    {α : ℝ} (hα : α ∈ Ico (0 : ℝ) 1) {c : ℝ} (hc : c ∈ cvarNormStatistic P α ξ) :
    let f : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ ⟪w₀, x⟫ + b₀ + c
    let Y : Ω → ℝ := fun ω ↦ ⟪w₀, X ω⟫ + b₀ + ξ ω
    ∀ g : EuclideanSpace ℝ (Fin n) → ℝ, Measurable g → Integrable (fun ω ↦ g (X ω)) P →
      cvarNorm P α (fun ω ↦ Y ω - f (X ω)) ≤ cvarNorm P α (fun ω ↦ Y ω - g (X ω)) := by
  intro f Y g hg_meas hg_int
  let f₀ : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ ⟪w₀, x⟫ + b₀
  have hY_int : Integrable Y P := ((integrable_inner hX w₀).add (integrable_const b₀)).add hξ
  obtain ⟨t, ht0, _, hZg_eq⟩ :=
    exists_nonneg_vapnikErrorReal_add_mul_eq_cvarNorm P hα (hY_int.sub hg_int)
  let φ : EuclideanSpace ℝ (Fin n) × ℝ → ℝ := fun z ↦ vapnikLoss t (z.2 - g z.1)
  have hφm : Measurable φ :=
    (meas_vapnikLoss t).comp (measurable_snd.sub (hg_meas.comp measurable_fst))
  have hφ_map : Integrable φ (P.map fun ω ↦ (X ω, Y ω)) :=
    (integrable_map_measure hφm.aestronglyMeasurable
      (hX.aemeasurable.prodMk hY_int.aemeasurable)).mpr
      (integrable_vapnikLoss (hY_int.sub hg_int) t)
  have hae_lb : ∀ᵐ x ∂(P.map X),
      symmDualBound P α ξ - (1 - α) * t ≤ ∫ y, φ (x, y) ∂(condDistrib Y X P x) := by
    filter_upwards [condDistrib_add_of_indepFun P hX.aemeasurable hξ.aemeasurable hInd
      ((continuous_const.inner continuous_id).add continuous_const).measurable] with x hx
    change condDistrib Y X P x = (P.map ξ).map (· + f₀ x) at hx; dsimp only [φ]
    have hψ : Measurable (fun y : ℝ ↦ vapnikLoss t (y - g x)) :=
      (meas_vapnikLoss t).comp (measurable_id.sub_const _)
    have hψ₁ : Measurable (fun y : ℝ ↦ vapnikLoss t (y + f₀ x - g x)) :=
      (meas_vapnikLoss t).comp ((measurable_id.add_const _).sub_const _)
    rw [hx, integral_map (measurable_add_const (f₀ x)).aemeasurable hψ.aestronglyMeasurable,
      integral_map hξ.aemeasurable hψ₁.aestronglyMeasurable,
      show (fun ω ↦ vapnikLoss t (ξ ω + f₀ x - g x)) =
          fun ω ↦ vapnikLoss t (ξ ω - (g x - f₀ x)) by ext ω; congr 1; ring,
      ← vapnikErrorReal_apply]
    exact symmDualBound_sub_le_vapnikErrorReal P hα hξ ht0 (g x - f₀ x)
  have _ := map_prob hX.aemeasurable
  have htot_lb := integral_mono_ae (integrable_const _)
    (hφ_map.integral_condDistrib_map hX.aemeasurable hY_int.aemeasurable) hae_lb
  rw [integral_const, probReal_univ, one_smul, ← Measure.integral_compProd (by
      rwa [compProd_map_condDistrib hX.aemeasurable hY_int.aemeasurable]),
    compProd_map_condDistrib hX.aemeasurable hY_int.aemeasurable,
    integral_map (hX.aemeasurable.prodMk hY_int.aemeasurable) hφm.aestronglyMeasurable,
    ← vapnikErrorReal_apply] at htot_lb
  change vapnikErrorReal P t (fun ω ↦ Y ω - g (X ω)) + (1 - α) * t =
    cvarNorm P α (fun ω ↦ Y ω - g (X ω)) at hZg_eq
  rw [show (fun ω ↦ Y ω - f (X ω)) = fun ω ↦ ξ ω - c by ext ω; simp only [Y, f]; ring,
    cvarNorm_sub_eq_symmDualBound_of_mem_cvarNormStatistic P hα hξ hc]
  linarith

/-- **Homoskedastic Affine `ν`-SVR Optimality**: under `Y = ⟪w₀, X⟫ + b₀ + ξ` with `X ⊥ ξ`
and `c ∈ cvarNormStatistic P α ξ`, `(w₀, b₀ + c)` globally minimizes `stochNuSVRObj P X Y α 0`. -/
theorem homoskedastic_affine_stochNuSVRObj_optimal (P : Measure Ω) [IsProbabilityMeasure P]
    {X : Ω → EuclideanSpace ℝ (Fin n)} {ξ : Ω → ℝ}
    (hX : Integrable X P) (hξ : Integrable ξ P) (hInd : IndepFun X ξ P)
    (w₀ : EuclideanSpace ℝ (Fin n)) (b₀ : ℝ)
    {α : ℝ} (hα : α ∈ Ico (0 : ℝ) 1) {c : ℝ} (hc : c ∈ cvarNormStatistic P α ξ) :
    let Y : Ω → ℝ := fun ω ↦ ⟪w₀, X ω⟫ + b₀ + ξ ω
    IsMinOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ stochNuSVRObj P X Y α 0 p.1 p.2)
      univ (w₀, b₀ + c) := by
  intro Y p _; dsimp only [mem_ofPred_eq]
  simp only [stochNuSVRObj_apply, zero_div, zero_mul, add_zero]
  have hres : ∀ w b, linearResidual X Y w b = fun ω ↦ Y ω - (⟪w, X ω⟫ + b) := fun w b ↦ by
    ext ω; exact linearResidual_apply X Y w b ω
  rw [hres, hres,
    show (fun ω ↦ Y ω - (⟪w₀, X ω⟫ + (b₀ + c))) = fun ω ↦ Y ω - (⟪w₀, X ω⟫ + b₀ + c) by
      ext ω; ring]
  exact homoskedastic_cvarNorm_optimal P hX hξ hInd w₀ b₀ hα hc (fun x ↦ ⟪p.1, x⟫ + p.2)
    ((continuous_const.inner continuous_id).add continuous_const).measurable
    ((integrable_inner hX p.1).add (integrable_const p.2))

private lemma abs_vapnikLoss_sub_le (t a b : ℝ) :
    |vapnikLoss t a - vapnikLoss t b| ≤ |a - b| := by
  have hs : ∀ u v : ℝ, max (|u| - t) 0 - max (|v| - t) 0 ≤ |u - v| := fun u v ↦
    sub_le_iff_le_add.mpr (max_le
      (by linarith [abs_sub_abs_le_abs_sub u v, le_max_left (|v| - t) 0])
      (by linarith [le_max_right (|v| - t) 0, abs_nonneg (u - v)]))
  rw [vapnikLoss_apply, vapnikLoss_apply, abs_sub_le_iff]
  exact ⟨hs a b, by simpa only [abs_sub_comm] using hs b a⟩

private lemma cvarNorm_abs_sub_le_local {P : Measure Ω} [IsProbabilityMeasure P]
    {α : ℝ} (hα : α ∈ Ico (0 : ℝ) 1) {Z₁ Z₂ : Ω → ℝ}
    (hZ₁ : Integrable Z₁ P) (hZ₂ : Integrable Z₂ P) :
    |cvarNorm P α Z₁ - cvarNorm P α Z₂| ≤ ∫ ω, |Z₁ ω - Z₂ ω| ∂P := by
  have hs : ∀ {A B : Ω → ℝ}, Integrable A P → Integrable B P →
      cvarNorm P α A - cvarNorm P α B ≤ ∫ ω, |A ω - B ω| ∂P := fun {A B} hA hB ↦ by
    obtain ⟨t, _, _, _⟩ := exists_nonneg_vapnikErrorReal_add_mul_eq_cvarNorm P hα hB
    have hAt := cvarNorm_le_vapnikErrorReal_add_mul P hα hA t
    have hLA := integrable_vapnikLoss hA t; have hLB := integrable_vapnikLoss hB t
    have hdiff : vapnikErrorReal P t A - vapnikErrorReal P t B ≤ ∫ ω, |A ω - B ω| ∂P := by
      rw [vapnikErrorReal_apply, vapnikErrorReal_apply, ← integral_sub hLA hLB]
      exact (integral_mono (hLA.sub hLB) (hLA.sub hLB).abs fun _ ↦ le_abs_self _).trans
        (integral_mono (hLA.sub hLB).abs (hA.sub hB).abs fun _ ↦ abs_vapnikLoss_sub_le t _ _)
    linarith
  rw [abs_sub_le_iff]; exact ⟨hs hZ₁ hZ₂, by simpa only [abs_sub_comm] using hs hZ₂ hZ₁⟩

private lemma continuous_cvarNorm_linearResidual {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → EuclideanSpace ℝ (Fin n)} {Y : Ω → ℝ}
    (hX : Integrable X P) (hY : Integrable Y P) {α : ℝ} (hα : α ∈ Ico (0 : ℝ) 1) :
    Continuous (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
      cvarNorm P α (linearResidual X Y p.1 p.2)) := by
  let C : ℝ := (∫ ω, ‖X ω‖ ∂P) + 1
  have hMX : 0 ≤ ∫ ω, ‖X ω‖ ∂P := integral_nonneg fun _ ↦ norm_nonneg _
  refine Metric.continuous_iff.mpr fun p δ hδ ↦ ⟨δ / C, div_pos hδ (by linarith), fun q hq ↦ ?_⟩
  rw [Real.dist_eq]; rw [dist_eq_norm, Prod.norm_def, Real.norm_eq_abs] at hq
  have h1 : ‖p.1 - q.1‖ < δ / C := by rw [norm_sub_rev]; exact (le_max_left _ _).trans_lt hq
  have h2 : |p.2 - q.2| < δ / C := by rw [abs_sub_comm]; exact (le_max_right _ _).trans_lt hq
  have hint : ∫ ω, |linearResidual X Y q.1 q.2 ω - linearResidual X Y p.1 p.2 ω| ∂P ≤
      ‖p.1 - q.1‖ * (∫ ω, ‖X ω‖ ∂P) + |p.2 - q.2| := by
    have hadd := integral_add (hX.norm.const_mul ‖p.1 - q.1‖) (integrable_const |p.2 - q.2|)
    simp only [integral_const_mul, integral_const, probReal_univ, one_smul] at hadd
    refine (integral_mono ((integrable_linearResidual hX hY q.1 q.2).sub
        (integrable_linearResidual hX hY p.1 p.2)).abs
      ((hX.norm.const_mul _).add (integrable_const _)) fun ω ↦ ?_).trans_eq hadd
    dsimp only [Pi.sub_apply, Pi.add_apply]; rw [linearResidual_apply, linearResidual_apply,
      show Y ω - (⟪q.1, X ω⟫ + q.2) - (Y ω - (⟪p.1, X ω⟫ + p.2)) =
        ⟪p.1 - q.1, X ω⟫ + (p.2 - q.2) by rw [inner_sub_left]; ring]
    exact (abs_add_le _ _).trans (add_le_add (abs_real_inner_le_norm (p.1 - q.1) (X ω)) le_rfl)
  have hc := cvarNorm_abs_sub_le_local hα (integrable_linearResidual hX hY q.1 q.2)
    (integrable_linearResidual hX hY p.1 p.2)
  have hlt := add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_right h1.le hMX) h2
  rw [show (δ / C) * (∫ ω, ‖X ω‖ ∂P) + δ / C = δ by dsimp [C]; field_simp] at hlt; linarith

private lemma convexOn_cvarNorm_linearResidual {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → EuclideanSpace ℝ (Fin n)} {Y : Ω → ℝ}
    (hX : Integrable X P) (hY : Integrable Y P) {α : ℝ} (hα : α ∈ Ico (0 : ℝ) 1) :
    ConvexOn ℝ univ (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
      cvarNorm P α (linearResidual X Y p.1 p.2)) := by
  refine ⟨convex_univ, fun p _ q _ s t hs ht hst ↦ ?_⟩
  simp only [smul_eq_mul]; let r := s • p + t • q
  have hpt : ∀ ω, |linearResidual X Y r.1 r.2 ω| ≤
      s * |linearResidual X Y p.1 p.2 ω| + t * |linearResidual X Y q.1 q.2 ω| := fun ω ↦ by
    rw [show linearResidual X Y r.1 r.2 ω =
        s * linearResidual X Y p.1 p.2 ω + t * linearResidual X Y q.1 q.2 ω by
      simp only [linearResidual_apply, r, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
        Prod.smul_snd, inner_add_left, real_inner_smul_left, smul_eq_mul]
      linarith [show Y ω = (s + t) * Y ω by rw [hst, one_mul]]]
    exact (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul, abs_of_nonneg hs, abs_of_nonneg ht])
  have hr_int := integrable_linearResidual hX hY r.1 r.2
  have hp_int := integrable_linearResidual hX hY p.1 p.2
  have hq_int := integrable_linearResidual hX hY q.1 q.2
  rcases hα.1.eq_or_lt with rfl | h0
  · rw [cvarNorm_zero_eq_integral_abs hr_int, cvarNorm_zero_eq_integral_abs hp_int,
      cvarNorm_zero_eq_integral_abs hq_int]
    have hadd := integral_add (hp_int.abs.const_mul s) (hq_int.abs.const_mul t)
    simp only [integral_const_mul] at hadd
    exact (integral_mono hr_int.abs ((hp_int.abs.const_mul s).add (hq_int.abs.const_mul t))
      hpt).trans_eq hadd
  · have hα_oo : α ∈ Ioo (0 : ℝ) 1 := ⟨h0, hα.2⟩
    have hm := rvExpectedShortfall_mono_ae hα_oo hr_int.abs
      ((hp_int.abs.const_mul s).add (hq_int.abs.const_mul t)) (Eventually.of_forall hpt)
    have ha := (rvExpectedShortfall_add_le hα_oo (hp_int.abs.const_mul s)
      (hq_int.abs.const_mul t)).trans_eq (by
        rw [rvExpectedShortfall_const_mul_of_nonneg hα_oo hp_int.abs hs,
          rvExpectedShortfall_const_mul_of_nonneg hα_oo hq_int.abs ht])
    rw [cvarNorm_apply, cvarNorm_apply, cvarNorm_apply]
    nlinarith [mul_le_mul_of_nonneg_left (hm.trans ha) (sub_nonneg.mpr hα.2.le)]

/-- **Property 4.1 (`\label{svr estimation eq}`, Eqs. `(4.15)–(4.16)`, deterministic vanishing
regularization)**: if `(w*, b*)` is the unique unregularized minimizer of
`stochNuSVRObj P X Y α 0`, and `(w_k, b_k)` minimizes `stochNuSVRObj P X Y α (lam k)` with
`0 ≤ lam k` and `lam k → 0`, then `(w_k, b_k) → (w*, b*)`. -/
theorem svr_estimation_vanishing_reg_tendsto {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → EuclideanSpace ℝ (Fin n)} {Y : Ω → ℝ}
    (hX : Integrable X P) (hY : Integrable Y P) {α : ℝ} (hα : α ∈ Ico (0 : ℝ) 1)
    {wStar : EuclideanSpace ℝ (Fin n)} {bStar : ℝ}
    (hmin : IsMinOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
      stochNuSVRObj P X Y α 0 p.1 p.2) univ (wStar, bStar))
    (huniq : ∀ p : EuclideanSpace ℝ (Fin n) × ℝ,
      IsMinOn (fun q ↦ stochNuSVRObj P X Y α 0 q.1 q.2) univ p → p = (wStar, bStar))
    {lam : ℕ → ℝ} (hlam_nonneg : ∀ k, 0 ≤ lam k) (hlam_tendsto : Tendsto lam atTop (𝓝 0))
    {p : ℕ → EuclideanSpace ℝ (Fin n) × ℝ}
    (hp_min : ∀ k, IsMinOn (fun q ↦ stochNuSVRObj P X Y α (lam k) q.1 q.2) univ (p k)) :
    Tendsto p atTop (𝓝 (wStar, bStar)) := by
  let f₀ : EuclideanSpace ℝ (Fin n) × ℝ → ℝ := fun q ↦ cvarNorm P α (linearResidual X Y q.1 q.2)
  have hf₀_min : IsMinOn f₀ univ (wStar, bStar) := fun q _ ↦ by
    simpa only [f₀, stochNuSVRObj_apply, zero_div, zero_mul, add_zero] using hmin (mem_univ q)
  have hf₀_strict : ∀ q, q ≠ (wStar, bStar) → f₀ (wStar, bStar) < f₀ q := fun q hne ↦
    lt_of_le_of_ne (hf₀_min (mem_univ q)) fun heq ↦ hne (huniq q fun r _ ↦ by
      change stochNuSVRObj P X Y α 0 q.1 q.2 ≤ stochNuSVRObj P X Y α 0 r.1 r.2
      simpa only [f₀, stochNuSVRObj_apply, zero_div, zero_mul, add_zero] using
        heq.symm.trans_le (hf₀_min (mem_univ r)))
  rw [Metric.tendsto_atTop]; intro r hr
  obtain ⟨q₀, hq₀_mem, hq₀_min⟩ := (isCompact_sphere (wStar, bStar) r).exists_isMinOn
    ⟨(wStar, bStar + r), by simp [Prod.norm_def, Real.norm_eq_abs, abs_of_pos hr, hr.le]⟩
    (continuous_cvarNorm_linearResidual hX hY hα).continuousOn
  let δ := f₀ q₀ - f₀ (wStar, bStar)
  have hδ : 0 < δ := sub_pos.mpr (hf₀_strict q₀ fun heq ↦ by
    rw [Metric.mem_sphere, heq, dist_self] at hq₀_mem; exact hr.ne hq₀_mem)
  have hrad : ∀ q, r ≤ dist q (wStar, bStar) → δ ≤ f₀ q - f₀ (wStar, bStar) := fun q hqr ↦ by
    have hd : 0 < dist q (wStar, bStar) := hr.trans_le hqr
    let t := r / dist q (wStar, bStar)
    have ht0 : 0 ≤ t := div_nonneg hr.le hd.le; have ht1 : t ≤ 1 := (div_le_one hd).mpr hqr
    let u := (1 - t) • (wStar, bStar) + t • q
    have hu_mem : u ∈ Metric.sphere (wStar, bStar) r := by
      rw [Metric.mem_sphere, dist_eq_norm, show u - (wStar, bStar) = t • (q - (wStar, bStar)) by
          refine Prod.ext ?_ ?_ <;> [ext i; skip] <;> simp [u] <;> ring,
        norm_smul, Real.norm_of_nonneg ht0, ← dist_eq_norm]
      dsimp [t]; exact div_mul_cancel₀ _ hd.ne'
    have hconv := (convexOn_cvarNorm_linearResidual hX hY hα).2 (mem_univ (wStar, bStar))
      (mem_univ q) (sub_nonneg.mpr ht1) ht0 (sub_add_cancel 1 t)
    simp only [smul_eq_mul] at hconv
    change f₀ u ≤ (1 - t) * f₀ (wStar, bStar) + t * f₀ q at hconv
    have hqu : f₀ q₀ ≤ f₀ u := hq₀_min hu_mem
    have h0_le : 0 ≤ f₀ q - f₀ (wStar, bStar) := sub_nonneg.mpr (hf₀_min (mem_univ q))
    dsimp only [δ]; nlinarith [hqu, mul_le_mul_of_nonneg_right ht1 h0_le]
  have hlim_reg : Tendsto (fun k ↦ (lam k / 2) * ‖wStar‖ ^ 2) atTop (𝓝 0) := by
    simpa only [zero_div, zero_mul] using (hlam_tendsto.div_const 2).mul_const (‖wStar‖ ^ 2)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hlim_reg.eventually (gt_mem_nhds hδ))
  refine ⟨N, fun k hk ↦ ?_⟩; by_contra hge; push Not at hge
  have hpk_le := hp_min k (mem_univ (wStar, bStar)); dsimp only [mem_ofPred_eq] at hpk_le
  simp only [stochNuSVRObj_apply] at hpk_le
  have hreg_nn : 0 ≤ (lam k / 2) * ‖(p k).1‖ ^ 2 :=
    mul_nonneg (div_nonneg (hlam_nonneg k) zero_le_two) (sq_nonneg _)
  linarith [hrad (p k) hge, hN k hk]

private lemma one_sub_mul_integral_abs_le_cvarNorm {P : Measure Ω} [IsProbabilityMeasure P]
    {α : ℝ} (hα : α ∈ Ico (0 : ℝ) 1) {Z : Ω → ℝ} (hZ : Integrable Z P) :
    (1 - α) * ∫ ω, |Z ω| ∂P ≤ cvarNorm P α Z := by
  have _ := map_prob hZ.abs.aemeasurable
  have hle := integral_le_expectedShortfall (map_int_id hZ.abs) hα
  rw [integral_map hZ.abs.aemeasurable (f := fun x : ℝ ↦ x) aestronglyMeasurable_id] at hle
  rw [cvarNorm_apply, rvExpectedShortfall_apply]
  exact mul_le_mul_of_nonneg_left hle (sub_nonneg.mpr hα.2.le)

/-- **Property 4.1 (`\label{svr estimation eq}`, Eqs. `(4.15)–(4.16)`, fixed-population
vanishing-regularization expectation convergence)**: if `(w*, b*)` is the unique unregularized
minimizer of `stochNuSVRObj P X Y α 0` (`α ∈ [0, 1)`), `lam k ω → 0` `Q`-a.e. (`0 ≤ lam k ω`),
and `p k ω` minimizes `stochNuSVRObj P X Y α (lam k ω)` `Q`-a.e., then `E[p k] → (w*, b*)`.
Minimizers `p k ω` are automatically uniformly bounded by a deterministic constant depending only
on `(P, X, Y, α, w*)` (note that the empirical-sample `X^l` version in `main.tex:968-977`
additionally requires i.i.d. sampling / uniform integrability omitted in the source). -/
theorem svr_estimation_vanishing_reg_tendsto_integral
    {Ω' : Type*} [MeasurableSpace Ω'] {Q : Measure Ω'} [IsProbabilityMeasure Q]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → EuclideanSpace ℝ (Fin n)} {Y : Ω → ℝ}
    (hX : Integrable X P) (hY : Integrable Y P) {α : ℝ} (hα : α ∈ Ico (0 : ℝ) 1)
    {wStar : EuclideanSpace ℝ (Fin n)} {bStar : ℝ}
    (hmin : IsMinOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
      stochNuSVRObj P X Y α 0 p.1 p.2) univ (wStar, bStar))
    (huniq : ∀ p : EuclideanSpace ℝ (Fin n) × ℝ,
      IsMinOn (fun q ↦ stochNuSVRObj P X Y α 0 q.1 q.2) univ p → p = (wStar, bStar))
    {lam : ℕ → Ω' → ℝ} (hlam_nonneg : ∀ k, ∀ᵐ ω ∂Q, 0 ≤ lam k ω)
    (hlam_tendsto : ∀ᵐ ω ∂Q, Tendsto (fun k ↦ lam k ω) atTop (𝓝 0))
    {p : ℕ → Ω' → EuclideanSpace ℝ (Fin n) × ℝ}
    (hp_meas : ∀ k, AEStronglyMeasurable (p k) Q)
    (hp_min : ∀ k, ∀ᵐ ω ∂Q,
      IsMinOn (fun q ↦ stochNuSVRObj P X Y α (lam k ω) q.1 q.2) univ (p k ω)) :
    Tendsto (fun k ↦ ∫ ω, p k ω ∂Q) atTop (𝓝 (wStar, bStar)) := by
  let M : ℝ := max ‖wStar‖
    ((1 - α)⁻¹ * cvarNorm P α Y + (∫ ω₀, |Y ω₀| ∂P) + ‖wStar‖ * ∫ ω₀, ‖X ω₀‖ ∂P)
  have hdet : ∀ (lval : ℝ) (q : EuclideanSpace ℝ (Fin n) × ℝ), 0 ≤ lval →
      IsMinOn (fun r ↦ stochNuSVRObj P X Y α lval r.1 r.2) univ q → ‖q‖ ≤ M := by
    intro lval q hl hq
    have hw_le : ‖q.1‖ ≤ ‖wStar‖ := by
      rcases hl.eq_or_lt with rfl | hl_pos
      · rw [huniq q hq]
      · have hm0 := hmin (mem_univ q); have hqm := hq (mem_univ (wStar, bStar))
        dsimp only [mem_ofPred_eq] at hm0 hqm
        simp only [stochNuSVRObj_apply, zero_div, zero_mul, add_zero] at hm0 hqm
        have hsq : ‖q.1‖ ^ 2 ≤ ‖wStar‖ ^ 2 :=
          (mul_le_mul_iff_right₀ (half_pos hl_pos)).mp (by linarith)
        by_contra hlt; push Not at hlt; nlinarith [norm_nonneg wStar]
    have hcvar_le : cvarNorm P α (linearResidual X Y q.1 q.2) ≤ cvarNorm P α Y := by
      have hq0 := hq (mem_univ (0, 0)); dsimp only [mem_ofPred_eq] at hq0
      simp only [stochNuSVRObj_apply, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, mul_zero, add_zero, show linearResidual X Y 0 0 = Y by ext ω₀; simp] at hq0
      linarith [mul_nonneg (div_nonneg hl zero_le_two) (sq_nonneg ‖q.1‖)]
    have hZ_int := integrable_linearResidual hX hY q.1 q.2
    have h1α : 0 < 1 - α := sub_pos.mpr hα.2
    have hint_Z : ∫ ω₀, |linearResidual X Y q.1 q.2 ω₀| ∂P ≤ (1 - α)⁻¹ * cvarNorm P α Y :=
      (mul_le_mul_iff_right₀ h1α).mp (by
        rw [← mul_assoc, mul_inv_cancel₀ h1α.ne', one_mul]
        exact (one_sub_mul_integral_abs_le_cvarNorm hα hZ_int).trans hcvar_le)
    have hint_b := integral_mono (integrable_const |q.2|)
      ((hZ_int.abs.add hY.abs).add (hX.norm.const_mul ‖wStar‖)) fun ω₀ ↦ by
      have h3 := (abs_real_inner_le_norm q.1 (X ω₀)).trans
        (mul_le_mul_of_nonneg_right hw_le (norm_nonneg _))
      have hq2 : q.2 = Y ω₀ - linearResidual X Y q.1 q.2 ω₀ - ⟪q.1, X ω₀⟫ := by
        rw [linearResidual_apply]; ring
      have htri : |q.2| ≤ |Y ω₀| + |linearResidual X Y q.1 q.2 ω₀| + |⟪q.1, X ω₀⟫| :=
        calc |q.2| = |(Y ω₀ - linearResidual X Y q.1 q.2 ω₀) - ⟪q.1, X ω₀⟫| := congrArg abs hq2
          _ ≤ |Y ω₀ - linearResidual X Y q.1 q.2 ω₀| + |⟪q.1, X ω₀⟫| := abs_sub _ _
          _ ≤ |Y ω₀| + |linearResidual X Y q.1 q.2 ω₀| + |⟪q.1, X ω₀⟫| :=
              add_le_add (abs_sub _ _) le_rfl
      dsimp only [Pi.add_apply]; linarith
    have hint_rhs :
        ∫ x, (((fun a ↦ |linearResidual X Y q.1 q.2 a|) + fun a ↦ |Y a|) +
          fun x ↦ ‖wStar‖ * ‖X x‖) x ∂P =
          (∫ a, |linearResidual X Y q.1 q.2 a| ∂P) + (∫ a, |Y a| ∂P) +
            ‖wStar‖ * ∫ x, ‖X x‖ ∂P := by
      have h12 : Integrable (fun a ↦ |linearResidual X Y q.1 q.2 a| + |Y a|) P :=
        hZ_int.abs.add hY.abs
      simp only [Pi.add_apply]
      rw [integral_add h12 (hX.norm.const_mul ‖wStar‖),
        integral_add hZ_int.abs hY.abs, integral_const_mul]
    rw [integral_const, probReal_univ, one_smul, hint_rhs] at hint_b
    rw [Prod.norm_def, Real.norm_eq_abs]; exact max_le_max hw_le (by linarith)
  have hlim := tendsto_integral_of_dominated_convergence (fun _ ↦ M) hp_meas (integrable_const M)
      (fun k ↦ ((hlam_nonneg k).and (hp_min k)).mono fun ω ⟨hnn, hpm⟩ ↦
        hdet (lam k ω) (p k ω) hnn hpm)
      (by filter_upwards [ae_all_iff.mpr hlam_nonneg, hlam_tendsto, ae_all_iff.mpr hp_min]
            with ω hnn hlt hpm
          exact svr_estimation_vanishing_reg_tendsto hX hY hα hmin huniq hnn hlt hpm)
  rwa [integral_const, probReal_univ, one_smul] at hlim

/-- **Property 4.1 (`\label{svr estimation eq}`, Eqs. `(4.15)–(4.17)`, repaired homoskedastic
statement)**: under the homoskedastic residual-independence assumption
`IndepFun X (linearResidual X Y w* b*) P`, if `(w*, b*)` minimizes `stochNuSVRObj P X Y α 0`
(`α ∈ [0, 1)`), then
`⟪w*, x⟫ + b* ∈ cvarNormStatistic (condDistrib Y X P x) α id` `(P.map X)`-a.e., and there exist
`ε ∈ q_α(|Z*|)` and `α* ∈ vapnikAlphaSet P ε Z*` satisfying
`⟪w*, x⟫ + b* ∈ cvarNormStatistic (condDistrib Y X P x) α* id` `(P.map X)`-a.e. Paired with
`errata_4_heteroskedastic_counterexample`, showing Eqs. `(4.16)–(4.17)` fail in general
heteroskedastic models even when Theorem 4.6's condition `(4.10)` holds. -/
theorem svr_estimation_asymptotic_unbiased (P : Measure Ω) [IsProbabilityMeasure P]
    {X : Ω → EuclideanSpace ℝ (Fin n)} {Y : Ω → ℝ}
    (hX : Integrable X P) (hY : Integrable Y P) {α : ℝ} (hα : α ∈ Ico (0 : ℝ) 1)
    {wStar : EuclideanSpace ℝ (Fin n)} {bStar : ℝ}
    (hmin : IsMinOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
      stochNuSVRObj P X Y α 0 p.1 p.2) univ (wStar, bStar))
    (hInd : IndepFun X (linearResidual X Y wStar bStar) P) :
    (∀ᵐ x ∂(P.map X), ⟪wStar, x⟫ + bStar ∈ cvarNormStatistic (condDistrib Y X P x) α id) ∧
      ∃ ε ∈ rvQuantileInterval P α (fun ω ↦ |linearResidual X Y wStar bStar ω|),
        ∃ αStar ∈ vapnikAlphaSet P ε (linearResidual X Y wStar bStar),
          ∀ᵐ x ∂(P.map X),
            ⟪wStar, x⟫ + bStar ∈ cvarNormStatistic (condDistrib Y X P x) αStar id := by
  let ZStar := linearResidual X Y wStar bStar
  have hZ_int : Integrable ZStar P := integrable_linearResidual hX hY wStar bStar
  have hmin_c : IsMinOn (fun d : ℝ ↦ cvarNorm P α (fun ω ↦ ZStar ω - d)) univ 0 := fun d _ ↦ by
    have hstep := hmin (mem_univ (wStar, bStar + d)); dsimp only [mem_ofPred_eq] at hstep
    simp only [stochNuSVRObj_apply, zero_div, zero_mul, add_zero] at hstep
    change cvarNorm P α (fun ω ↦ ZStar ω - 0) ≤ cvarNorm P α (fun ω ↦ ZStar ω - d)
    rwa [show (fun ω ↦ ZStar ω - 0) = linearResidual X Y wStar bStar by ext ω; simp [ZStar],
      show (fun ω ↦ ZStar ω - d) = linearResidual X Y wStar (bStar + d) by
        ext ω; simp [ZStar]; ring]
  have h0_mem : 0 ∈ cvarNormStatistic P α ZStar :=
    (isMinOn_cvarNorm_sub_iff_mem_cvarNormStatistic P hα hZ_int).mp hmin_c
  obtain ⟨ε, hε_nn, hε_q, heq_vap⟩ :=
    exists_nonneg_vapnikErrorReal_add_mul_eq_cvarNorm P hα hZ_int
  have hZ0_eq : cvarNorm P α ZStar = symmDualBound P α ZStar := by
    simpa only [sub_zero] using
      cvarNorm_sub_eq_symmDualBound_of_mem_cvarNormStatistic P hα hZ_int h0_mem
  obtain ⟨hme1, he1⟩ := (vapnikErrorReal_add_mul_eq_symmDualBound_iff P hα hZ_int hε_nn 0).mp
    (by simpa only [sub_zero] using heq_vap.trans hZ0_eq)
  rw [zero_sub] at hme1; rw [zero_add] at he1
  let f₀ : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ ⟪wStar, x⟫ + bStar
  have hcond := condDistrib_add_of_indepFun P hX.aemeasurable hZ_int.aemeasurable hInd (f₀ := f₀)
    ((continuous_const.inner continuous_id).add continuous_const).measurable
  rw [show (fun ω ↦ f₀ (X ω) + ZStar ω) = Y by
    ext ω; simp only [f₀, ZStar, linearResidual_apply]; ring] at hcond
  have _ := map_prob hZ_int.aemeasurable
  have hae : ∀ᵐ x ∂(P.map X),
      ⟪wStar, x⟫ + bStar ∈ cvarNormStatistic (condDistrib Y X P x) α id :=
    hcond.mono fun x hx ↦ by
      change condDistrib Y X P x = (P.map ZStar).map (· + f₀ x) at hx
      rw [hx, cvarNormStatistic_map_add_right]
      exact ⟨0, by simpa only [cvarNormStatistic_def, rvQuantileInterval_def, Measure.map_id]
        using h0_mem, by simp [f₀]⟩
  exact ⟨hae, ε, hε_q, α, mem_vapnikAlphaSet_iff.mpr ⟨hα, ε, he1, -ε, hme1, by ring⟩, hae⟩

/-- **Lemma 4.7 (`\label{lemma}`, Eqs. `(4.19)–(4.20)`, repaired homoskedastic shift-equivariant
statement)**: under the homoskedastic model `Y = ⟪w₀, X⟫ + b₀ + ξ` (`X ⊥ ξ`) and a
translation-equivariant law-level statistic `S_law : Measure ℝ → Set ℝ`, for any `α ∈ [0, 1)` and
`c* ∈ cvarNormStatistic P α ξ`, `c*` is a CVaR-norm shift minimizer and
`0 ∈ S_law (P.map (ξ - c*))` iff
`⟪w₀, x⟫ + b₀ + c* ∈ S_law (condDistrib Y X P x) ∩ cvarNormStatistic (condDistrib Y X P x) α id`
`(P.map X)`-a.e.; when `cvarNormStatistic P α ξ = {c*}`, this holds iff the intersection is
nonempty `(P.map X)`-a.e. Paired with `errata_4_heteroskedastic_counterexample`, showing `(4.19)`
can fail everywhere under `(4.10)` and `(4.20)` in heteroskedastic models. -/
theorem lemma_4_13_statistic_estimation (P : Measure Ω) [IsProbabilityMeasure P]
    {X : Ω → EuclideanSpace ℝ (Fin n)} {ξ : Ω → ℝ}
    (hX : AEMeasurable X P) (hξ : Integrable ξ P) (hInd : IndepFun X ξ P)
    (w₀ : EuclideanSpace ℝ (Fin n)) (b₀ : ℝ)
    {α : ℝ} (hα : α ∈ Ico (0 : ℝ) 1) {cStar : ℝ} (hc : cStar ∈ cvarNormStatistic P α ξ)
    (S_law : Measure ℝ → Set ℝ)
    (hS_shift : ∀ (c : ℝ) (μ : Measure ℝ), IsProbabilityMeasure μ →
      S_law (μ.map (· + c)) = (· + c) '' S_law μ) :
    let Y : Ω → ℝ := fun ω ↦ ⟪w₀, X ω⟫ + b₀ + ξ ω
    let ZStar : Ω → ℝ := fun ω ↦ ξ ω - cStar
    IsMinOn (fun d : ℝ ↦ cvarNorm P α (fun ω ↦ ξ ω - d)) univ cStar ∧
    ((0 ∈ S_law (P.map ZStar)) ↔
      ∀ᵐ x ∂(P.map X), ⟪w₀, x⟫ + b₀ + cStar ∈
        S_law (condDistrib Y X P x) ∩ cvarNormStatistic (condDistrib Y X P x) α id) ∧
    (cvarNormStatistic P α ξ = {cStar} →
      ((0 ∈ S_law (P.map ZStar)) ↔
        ∀ᵐ x ∂(P.map X),
          (S_law (condDistrib Y X P x) ∩
            cvarNormStatistic (condDistrib Y X P x) α id).Nonempty)) := by
  intro Y ZStar; let μ := P.map ξ
  have _ := map_prob hξ.aemeasurable; have _ := map_prob hX
  let f₀ : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ ⟪w₀, x⟫ + b₀
  have hcond := condDistrib_add_of_indepFun P hX hξ.aemeasurable hInd (f₀ := f₀)
    ((continuous_const.inner continuous_id).add continuous_const).measurable
  have h0_iff_c : 0 ∈ S_law (P.map ZStar) ↔ cStar ∈ S_law μ := by
    rw [show P.map ZStar = μ.map (· + (-cStar)) by
        rw [AEMeasurable.map_map_of_aemeasurable (measurable_add_const (-cStar)).aemeasurable
          hξ.aemeasurable]; congr 1,
      hS_shift (-cStar) μ inferInstance, mem_image]
    exact ⟨fun ⟨u, hu, heq⟩ ↦ by convert hu; linarith, fun hcS ↦ ⟨cStar, hcS, by ring⟩⟩
  have hstat_eq : cvarNormStatistic μ α id = cvarNormStatistic P α ξ := by
    simp only [cvarNormStatistic_def, rvQuantileInterval_def, Measure.map_id, μ]
  have hpart1 : (0 ∈ S_law (P.map ZStar)) ↔
      ∀ᵐ x ∂(P.map X), ⟪w₀, x⟫ + b₀ + cStar ∈
        S_law (condDistrib Y X P x) ∩ cvarNormStatistic (condDistrib Y X P x) α id := by
    rw [h0_iff_c]; refine ⟨fun hcS ↦ hcond.mono fun x hx ↦ ?_, fun hae ↦ ?_⟩
    · change condDistrib Y X P x = μ.map (· + f₀ x) at hx
      rw [hx, hS_shift (f₀ x) μ inferInstance, cvarNormStatistic_map_add_right]
      exact ⟨⟨cStar, hcS, add_comm _ _⟩, ⟨cStar, hstat_eq ▸ hc, add_comm _ _⟩⟩
    · obtain ⟨x, hx_cond, hx_mem⟩ := (hcond.and hae).exists
      change condDistrib Y X P x = μ.map (· + f₀ x) at hx_cond
      rw [hx_cond, hS_shift (f₀ x) μ inferInstance] at hx_mem
      rcases hx_mem.1 with ⟨u, hu, heq⟩
      exact (show u = cStar by dsimp [f₀] at heq; linarith) ▸ hu
  refine ⟨(isMinOn_cvarNorm_sub_iff_mem_cvarNormStatistic P hα hξ).mpr hc, hpart1, fun hc_u ↦ ?_⟩
  refine ⟨fun h0 ↦ (hpart1.mp h0).mono fun x hx ↦ ⟨_, hx⟩, fun hae ↦ hpart1.mpr ?_⟩
  filter_upwards [hcond, hae] with x hx_cond hx_ne
  change condDistrib Y X P x = μ.map (· + f₀ x) at hx_cond
  rw [hx_cond, cvarNormStatistic_map_add_right, hstat_eq, hc_u] at hx_ne ⊢
  rcases hx_ne with ⟨z, hzS, v, hv, rfl⟩; rw [mem_singleton_iff] at hv; rw [hv] at hzS
  exact ⟨by convert hzS using 1; ring, ⟨cStar, rfl, add_comm _ _⟩⟩


end HomoskedasticAndSVREstimation

end Papers.arxiv_2212_09178
