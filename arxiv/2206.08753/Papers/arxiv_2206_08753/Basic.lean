module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrei N. Soklakov, "Information Geometry
   of Risks and Returns", arXiv:2206.08753 (v1), https://arxiv.org/abs/2206.08753. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Measure.Dirac.Def
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.Probability.ConditionalProbability

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import TauCeti.InformationTheory.KullbackLeibler.ChangeOfReference

/-!
# Information Geometry of Risks and Returns: Core Definitions and Specific Risk

Formalization in Lean 4 under standard Lean axioms of the foundational concepts from Andrei N.
Soklakov, *Information Geometry of Risks and Returns* (`arXiv:2206.08753v1`): payoff pricing,
investor equivalence between payoffs and implied views, Arrow–Pratt relative risk aversion,
parametric sensitivities, the exponential score product as the risk-neutral limit of CRRA-optimal
products, specific risk and portfolio risk as expected-return spreads, and the
Bayesian/Jeffrey/entropic inference hierarchy.

## Main declarations

- Pricing, implied views, and risk aversion: `price`, `price_const`, `price_one`, `price_add`,
  `price_smul`, `price_pos`, `impliedMeasure`, `impliedMeasure_absolutelyContinuous`,
  `isProbabilityMeasure_impliedMeasure`, `rnDeriv_impliedMeasure`, `impliedMeasure_smul`,
  `integral_impliedMeasure`, `impliedMeasure_one`, `likelihoodPayoff`, `likelihoodPayoff_nonneg`,
  `price_likelihoodPayoff`, `impliedMeasure_likelihoodPayoff`, `likelihoodPayoff_impliedMeasure`,
  `arrowPrattRRA`, `logUtility`, `arrowPrattRRA_eq_one_sub_logUtility`.
- Parametric sensitivity, score product, and specific risk: `marketMeasure`,
  `marketMeasure_absolutelyContinuous`, `isProbabilityMeasure_marketMeasure`,
  `integral_marketMeasure`, `impliedMeasure_marketMeasure_ratio`,
  `likelihoodPayoff_marketMeasure`, `score`, `score_eq_deriv_div`, `crraProduct`,
  `price_crraProduct`, `scoreProduct`, `scoreProduct_pos`, `price_scoreProduct`,
  `hasDerivAt_price_marketMeasure`, `deriv_price_marketMeasure`, `integral_score_eq_zero`,
  `tendsto_crraProduct_scoreProduct`, `specificSensitivity_eq_integral_score`,
  `specificSensitivity_eq_spread`, `distRisk`, `distRisk_self`, `specificRisk`,
  `specificRisk_smul`, `specificRisk_one`, `specificRisk_scoreProduct_eq_specificSensitivity`,
  `portfolioRisk`, `portfolioRisk_eq_integral_sub`, `portfolioRisk_add`, `portfolioRisk_smul`,
  `portfolioRisk_one`.
- Bayesian, Jeffrey, and entropic inference hierarchy: `bayesianLikelihood`,
  `price_bayesianLikelihood`, `impliedMeasure_bayesianLikelihood_indicator`, `jeffreyLikelihood`,
  `jeffreyLikelihood_dirac`, `price_jeffreyLikelihood`, `bind_impliedMeasure_bayesianLikelihood_eq`,
  `impliedMeasure_exp_mul_eq_tilted`, `klDiv_tilted_le_of_integral_eq`,
  `eq_tilted_of_klDiv_eq_of_integral_eq`, `absolutelyContinuous_cond_of_compl_null`,
  `klDiv_cond_eq`, `klDiv_cond_eq_add`, `klDiv_cond_le`, `eq_cond_of_klDiv_eq`,
  `klDiv_bayesianLikelihood_indicator_le`, `eq_bayesianLikelihood_indicator_of_klDiv_eq`,
  `jeffreyPartitionLikelihood`, `jeffreyPartitionLikelihood_def`,
  `jeffreyPartitionLikelihood_apply`, `price_jeffreyPartitionLikelihood`,
  `impliedMeasure_jeffreyPartitionLikelihood_eq_sum`, `isProbabilityMeasure_jeffreyPartition`,
  `absolutelyContinuous_jeffreyPartition`, `klDiv_jeffreyPartition_eq`,
  `klDiv_jeffreyPartition_eq_add`, `klDiv_jeffreyPartition_le`, `eq_jeffreyPartition_of_klDiv_eq`.

## Source correspondence

- Section 2: `price`, `impliedMeasure`,
  `likelihoodPayoff`, `arrowPrattRRA`, `logUtility`.
- Section 3, , and Appendix A.3: `marketMeasure`, `impliedMeasure_marketMeasure_ratio`,
  `likelihoodPayoff_marketMeasure`, `hasDerivAt_price_marketMeasure`,
  `deriv_price_marketMeasure`, `score`, `crraProduct`, `scoreProduct`, `integral_score_eq_zero`,
  `tendsto_crraProduct_scoreProduct`, `specificSensitivity_eq_integral_score`,
  `specificSensitivity_eq_spread`, `distRisk`, `specificRisk`, `portfolioRisk`.
- Appendix A.2: `bayesianLikelihood`,
  `impliedMeasure_bayesianLikelihood_indicator`, `jeffreyLikelihood`,
  `bind_impliedMeasure_bayesianLikelihood_eq`, `impliedMeasure_exp_mul_eq_tilted`,
  `klDiv_tilted_le_of_integral_eq`, `eq_tilted_of_klDiv_eq_of_integral_eq`,
  `klDiv_cond_eq`, `klDiv_cond_eq_add`, `klDiv_cond_le`, `eq_cond_of_klDiv_eq`,
  `klDiv_bayesianLikelihood_indicator_le`, `eq_bayesianLikelihood_indicator_of_klDiv_eq`,
  `jeffreyPartitionLikelihood`, `price_jeffreyPartitionLikelihood`,
  `impliedMeasure_jeffreyPartitionLikelihood_eq_sum`, `klDiv_jeffreyPartition_eq`,
  `klDiv_jeffreyPartition_eq_add`, `klDiv_jeffreyPartition_le`, `eq_jeffreyPartition_of_klDiv_eq`.

## Formalization notes

None.
-/

@[expose] public section

open Filter MeasureTheory InformationTheory
open scoped ENNReal Topology

namespace Papers.arxiv_2206_08753

section Helpers

variable {Ω : Type*} [MeasurableSpace Ω]

private lemma integral_withDensity_ofReal (m : Measure Ω) {w : Ω → ℝ}
    (hw_meas : AEMeasurable w m) (hw_nonneg : ∀ᵐ x ∂m, 0 ≤ w x) (g : Ω → ℝ) :
    ∫ x, g x ∂(m.withDensity fun x ↦ ENNReal.ofReal (w x)) = ∫ x, w x * g x ∂m := by
  let w' := hw_meas.mk w
  have h_eq : (fun x ↦ ENNReal.ofReal (w x)) =ᵐ[m] (fun x ↦ ENNReal.ofReal (w' x)) :=
    hw_meas.ae_eq_mk.mono fun x hx ↦ congrArg ENNReal.ofReal hx
  rw [withDensity_congr_ae h_eq, integral_withDensity_eq_integral_toReal_smul
    hw_meas.measurable_mk.ennreal_ofReal (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae ?_
  filter_upwards [hw_meas.ae_eq_mk, hw_nonneg] with x hxw hx0
  rw [← hxw, ENNReal.toReal_ofReal hx0, smul_eq_mul]

private lemma isProbabilityMeasure_withDensity_ofReal (m : Measure Ω) {w : Ω → ℝ}
    (hw_nonneg : ∀ᵐ x ∂m, 0 ≤ w x) (hw_one : ∫ x, w x ∂m = 1) :
    IsProbabilityMeasure (m.withDensity fun x ↦ ENNReal.ofReal (w x)) := by
  have hw_int : Integrable w m := integrable_of_integral_eq_one hw_one
  refine ⟨?_⟩
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hw_int hw_nonneg, hw_one, ENNReal.ofReal_one]

private lemma mul_score_eq_deriv {f : ℝ → ℝ} {u : Set ℝ} {σ : ℝ} (hu : u ∈ 𝓝 σ)
    (hf_nonneg : ∀ s ∈ u, 0 ≤ f s) (hf_diff : ∀ s ∈ u, DifferentiableAt ℝ f s) :
    f σ * deriv (fun s ↦ Real.log (f s)) σ = deriv f σ := by
  have hσ : σ ∈ u := mem_of_mem_nhds hu
  rcases eq_or_lt_of_le (hf_nonneg σ hσ) with h0 | hpos
  · have hmin : IsLocalMin f σ := by
      filter_upwards [hu] with s hs; simpa [← h0] using hf_nonneg s hs
    rw [← h0, zero_mul, hmin.deriv_eq_zero]
  · rw [((hf_diff σ hσ).hasDerivAt.log hpos.ne').deriv, mul_div_cancel₀ _ hpos.ne']

private lemma tendsto_rpow_div_score {f : ℝ → ℝ} {s₀ : ℝ}
    (hf_pos : 0 < f s₀) (hf_diff : DifferentiableAt ℝ f s₀) :
    Tendsto (fun ε ↦ (f (s₀ + ε) / f s₀) ^ (1 / ε)) (𝓝[≠] 0)
      (𝓝 (Real.exp (deriv (fun s ↦ Real.log (f s)) s₀))) := by
  have h_add : Tendsto (fun ε : ℝ ↦ s₀ + ε) (𝓝[≠] 0) (𝓝 s₀) := by
    simpa using (continuous_const_add s₀).continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds : 𝓝[≠] (0 : ℝ) ≤ 𝓝 0)
  have hf_ev_pos : ∀ᶠ ε in 𝓝[≠] 0, 0 < f (s₀ + ε) :=
    (hf_diff.continuousAt.tendsto.comp h_add) (eventually_gt_nhds hf_pos)
  have h_log_deriv : HasDerivAt (fun s ↦ Real.log (f s)) (deriv f s₀ / f s₀) s₀ :=
    hf_diff.hasDerivAt.log hf_pos.ne'
  have h_slope : Tendsto (fun ε ↦ slope (fun s ↦ Real.log (f s)) s₀ (s₀ + ε)) (𝓝[≠] 0)
      (𝓝 (deriv (fun s ↦ Real.log (f s)) s₀)) := by
    rw [h_log_deriv.deriv]
    refine (hasDerivAt_iff_tendsto_slope.mp h_log_deriv).comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h_add ?_)
    filter_upwards [eventually_mem_nhdsWithin] with ε hε
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hε; simp [hε]
  refine ((Real.continuous_exp.tendsto _).comp h_slope).congr' ?_
  filter_upwards [hf_ev_pos, eventually_mem_nhdsWithin] with ε hε_pos _
  dsimp only [Function.comp_def]
  rw [slope_def_field, add_sub_cancel_left, Real.rpow_def_of_pos (div_pos hε_pos hf_pos),
    Real.log_div hε_pos.ne' hf_pos.ne']
  ring_nf

end Helpers

/-! ### 1. Payoff Pricing, Implied Views, Likelihood Products, and Risk Aversion -/

section PricingAndViews

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Market price of a payoff function `F` under a measure `m`. -/
noncomputable def price (m : Measure Ω) (F : Ω → ℝ) : ℝ := ∫ x, F x ∂m

theorem price_def (m : Measure Ω) (F : Ω → ℝ) : price m F = ∫ x, F x ∂m := rfl

@[simp, grind =]
theorem price_apply (m : Measure Ω) (F : Ω → ℝ) : price m F = ∫ x, F x ∂m := rfl

/-- Constant payoff `c` has price `c` under any probability measure. -/
theorem price_const (m : Measure Ω) [IsProbabilityMeasure m] (c : ℝ) :
    price m (fun _ ↦ c) = c := by simp [price]

/-- The unit payoff `1` has price `1` under any probability measure. -/
theorem price_one (m : Measure Ω) [IsProbabilityMeasure m] :
    price m (fun _ ↦ (1 : ℝ)) = 1 := price_const m 1

/-- Linearity of `price` under addition of integrable payoffs. -/
theorem price_add {m : Measure Ω} {F₁ F₂ : Ω → ℝ}
    (h₁ : Integrable F₁ m) (h₂ : Integrable F₂ m) :
    price m (fun x ↦ F₁ x + F₂ x) = price m F₁ + price m F₂ :=
  integral_add h₁ h₂

/-- Positive homogeneity (notional scaling) of `price`. -/
theorem price_smul (m : Measure Ω) (c : ℝ) (F : Ω → ℝ) :
    price m (fun x ↦ c * F x) = c * price m F :=
  integral_const_mul c F

/-- An integrable payoff that is strictly positive `m`-a.e. has strictly positive price under any
nonzero measure `m`. -/
theorem price_pos (m : Measure Ω) [NeZero m] {F : Ω → ℝ}
    (h_int : Integrable F m) (h_pos : ∀ᵐ x ∂m, 0 < F x) :
    0 < price m F := by
  rw [price_def, integral_pos_iff_support_of_nonneg_ae (h_pos.mono fun _ hx ↦ hx.le) h_int]
  by_contra h_not
  simp only [not_lt, nonpos_iff_eq_zero] at h_not
  have h_null : ∀ᵐ x ∂m, F x = 0 := by rw [ae_iff]; convert h_not using 2; ext x; simp
  have h_false : ∀ᵐ x ∂m, False :=
    (h_pos.and h_null).mono fun _ ⟨hx0, hx1⟩ ↦ hx0.ne' hx1
  exact absurd (ae_iff.mp h_false) (by simpa using NeZero.ne m)

/-- Investor-implied view (probability measure) induced by a payoff `F` relative to `m`. -/
noncomputable def impliedMeasure (m : Measure Ω) (F : Ω → ℝ) : Measure Ω :=
  m.withDensity (fun x ↦ ENNReal.ofReal (F x / price m F))

theorem impliedMeasure_def (m : Measure Ω) (F : Ω → ℝ) :
    impliedMeasure m F = m.withDensity (fun x ↦ ENNReal.ofReal (F x / price m F)) := rfl

/-- The investor-implied view `impliedMeasure m F` is absolutely continuous with respect to `m`. -/
theorem impliedMeasure_absolutelyContinuous (m : Measure Ω) (F : Ω → ℝ) :
    impliedMeasure m F ≪ m :=
  withDensity_absolutelyContinuous _ _

/-- For an `m`-a.e. nonnegative payoff `F` with strictly positive price, `impliedMeasure m F` is a
probability measure. -/
theorem isProbabilityMeasure_impliedMeasure (m : Measure Ω) {F : Ω → ℝ}
    (h_nonneg : ∀ᵐ x ∂m, 0 ≤ F x) (h_pos : 0 < price m F) :
    IsProbabilityMeasure (impliedMeasure m F) :=
  isProbabilityMeasure_withDensity_ofReal m (h_nonneg.mono fun _ hx ↦ div_nonneg hx h_pos.le)
    (by rw [integral_div, ← price_def, div_self h_pos.ne'])

/-- Radon–Nikodym derivative of `impliedMeasure m F` with respect to a `σ`-finite measure `m`. -/
theorem rnDeriv_impliedMeasure (m : Measure Ω) [SigmaFinite m] {F : Ω → ℝ} (hF : AEMeasurable F m) :
    (impliedMeasure m F).rnDeriv m =ᵐ[m] fun x ↦ ENNReal.ofReal (F x / price m F) :=
  Measure.rnDeriv_withDensity₀ m (hF.div_const (price m F)).ennreal_ofReal

/-- Notional invariance of the investor-implied view under positive scalar multiplication of `F`. -/
theorem impliedMeasure_smul (m : Measure Ω) {c : ℝ} (hc : 0 < c) (F : Ω → ℝ) :
    impliedMeasure m (fun x ↦ c * F x) = impliedMeasure m F := by
  simp only [impliedMeasure_def, price_smul]; congr 1; ext x; rw [mul_div_mul_left _ _ hc.ne']

/-- Expectation formula under the investor-implied view `impliedMeasure m F`. -/
theorem integral_impliedMeasure (m : Measure Ω) {F : Ω → ℝ}
    (hF_meas : AEMeasurable F m) (hF_nonneg : ∀ᵐ x ∂m, 0 ≤ F x) (g : Ω → ℝ) :
    ∫ x, g x ∂(impliedMeasure m F) = (∫ x, F x * g x ∂m) / price m F := by
  have h_nonneg' : ∀ᵐ x ∂m, 0 ≤ F x / price m F :=
    hF_nonneg.mono fun _ hx ↦ div_nonneg hx (integral_nonneg_of_ae hF_nonneg)
  rw [impliedMeasure_def, integral_withDensity_ofReal m (hF_meas.div_const _) h_nonneg']
  simp_rw [div_mul_eq_mul_div]; exact integral_div (price m F) (fun x ↦ F x * g x)

/-- The unit payoff `1` induces the market measure `m` itself when `m` is a probability measure. -/
@[simp]
theorem impliedMeasure_one (m : Measure Ω) [IsProbabilityMeasure m] :
    impliedMeasure m (fun _ ↦ (1 : ℝ)) = m := by simp [impliedMeasure_def]

/-- Likelihood product payoff `b / m` connecting prior `m` and believed posterior `b`. -/
noncomputable def likelihoodPayoff (m b : Measure Ω) (x : Ω) : ℝ := (b.rnDeriv m x).toReal

theorem likelihoodPayoff_def (m b : Measure Ω) :
    likelihoodPayoff m b = fun x ↦ (b.rnDeriv m x).toReal := rfl

@[simp, grind =]
theorem likelihoodPayoff_apply (m b : Measure Ω) (x : Ω) :
    likelihoodPayoff m b x = (b.rnDeriv m x).toReal := rfl

/-- The likelihood product payoff is pointwise nonnegative. -/
theorem likelihoodPayoff_nonneg (m b : Measure Ω) (x : Ω) : 0 ≤ likelihoodPayoff m b x :=
  ENNReal.toReal_nonneg

/-- For a probability belief `b ≪ m`, the likelihood product has market price `1`. -/
theorem price_likelihoodPayoff (m b : Measure Ω) [SigmaFinite m] [IsProbabilityMeasure b]
    (hbm : b ≪ m) : price m (likelihoodPayoff m b) = 1 := by
  simp only [price_apply, likelihoodPayoff_apply, Measure.integral_toReal_rnDeriv hbm,
    probReal_univ]

/-- Left inverse of investor equivalence: the implied view of `likelihoodPayoff m b` recovers `b`
whenever `b ≪ m` is a probability measure. -/
theorem impliedMeasure_likelihoodPayoff (m b : Measure Ω) [SigmaFinite m]
    [IsProbabilityMeasure b] (hbm : b ≪ m) : impliedMeasure m (likelihoodPayoff m b) = b := by
  rw [impliedMeasure_def, price_likelihoodPayoff m b hbm]
  have h_ae : (fun x ↦ ENNReal.ofReal (likelihoodPayoff m b x / 1)) =ᵐ[m] b.rnDeriv m :=
    (Measure.rnDeriv_lt_top b m).mono fun x hx ↦ by
      simp [likelihoodPayoff_apply, ENNReal.ofReal_toReal hx.ne]
  rw [withDensity_congr_ae h_ae, Measure.withDensity_rnDeriv_eq b m hbm]

/-- Right inverse of investor equivalence: the likelihood payoff of `impliedMeasure m F` equals
the normalized payoff `F / price m F` `m`-a.e. -/
theorem likelihoodPayoff_impliedMeasure (m : Measure Ω) [SigmaFinite m] {F : Ω → ℝ}
    (hF_meas : AEMeasurable F m) (hF_nonneg : ∀ᵐ x ∂m, 0 ≤ F x) :
    likelihoodPayoff m (impliedMeasure m F) =ᵐ[m] fun x ↦ F x / price m F := by
  have h_price_nn : 0 ≤ price m F := integral_nonneg_of_ae hF_nonneg
  filter_upwards [rnDeriv_impliedMeasure m hF_meas, hF_nonneg] with x hx hFx
  rw [likelihoodPayoff_apply, hx, ENNReal.toReal_ofReal (div_nonneg hFx h_price_nn)]

/-- Arrow–Pratt relative risk aversion `-y U''(y) / U'(y)` of utility `U` at wealth `y`. -/
noncomputable def arrowPrattRRA (U : ℝ → ℝ) (y : ℝ) : ℝ := -y * deriv (deriv U) y / deriv U y

theorem arrowPrattRRA_def (U : ℝ → ℝ) (y : ℝ) :
    arrowPrattRRA U y = -y * deriv (deriv U) y / deriv U y := rfl

@[simp, grind =]
theorem arrowPrattRRA_apply (U : ℝ → ℝ) (y : ℝ) :
    arrowPrattRRA U y = -y * deriv (deriv U) y / deriv U y := rfl

/-- Utility expressed in log-payoff coordinates `u(z) = U(exp z)`. -/
noncomputable def logUtility (U : ℝ → ℝ) (z : ℝ) : ℝ := U (Real.exp z)

theorem logUtility_def (U : ℝ → ℝ) (z : ℝ) : logUtility U z = U (Real.exp z) := rfl

@[simp, grind =]
theorem logUtility_apply (U : ℝ → ℝ) (z : ℝ) : logUtility U z = U (Real.exp z) := rfl

/-- Log-coordinate identity `R(y) = 1 - u''(log y) / u'(log y)` for `u = logUtility U` (`y > 0`). -/
theorem arrowPrattRRA_eq_one_sub_logUtility {U : ℝ → ℝ} {y : ℝ} (hy : 0 < y)
    (hU : DifferentiableAt ℝ U y) (hU' : DifferentiableAt ℝ (deriv U) y) (hne : deriv U y ≠ 0) :
    arrowPrattRRA U y =
      1 - deriv (deriv (logUtility U)) (Real.log y) / deriv (logUtility U) (Real.log y) := by
  set z₀ := Real.log y
  have hz₀ : Real.exp z₀ = y := Real.exp_log hy
  have hU'_exp : ContinuousAt (deriv U) (Real.exp z₀) := by rw [hz₀]; exact hU'.continuousAt
  have h_ne_ev : ∀ᶠ z in 𝓝 z₀, deriv U (Real.exp z) ≠ 0 :=
    (hU'_exp.comp Real.continuous_exp.continuousAt).eventually_ne (by simpa [hz₀] using hne)
  have h_ev_eq : ∀ᶠ z in 𝓝 z₀, deriv (logUtility U) z = deriv U (Real.exp z) * Real.exp z :=
    h_ne_ev.mono fun z hz ↦
      ((differentiableAt_of_deriv_ne_zero hz).hasDerivAt.comp z (Real.hasDerivAt_exp z)).deriv
  have h_d1 : deriv (logUtility U) z₀ = deriv U y * y := by
    have hUz₀ : HasDerivAt U (deriv U y) (Real.exp z₀) := by rw [hz₀]; exact hU.hasDerivAt
    have hc : HasDerivAt (logUtility U) (deriv U y * Real.exp z₀) z₀ :=
      hUz₀.comp z₀ (Real.hasDerivAt_exp z₀)
    rw [hz₀] at hc; exact hc.deriv
  have h_d2_has : HasDerivAt (fun z ↦ deriv U (Real.exp z) * Real.exp z)
      ((deriv (deriv U) y * y) * y + deriv U y * y) z₀ := by
    have hU'z₀ : HasDerivAt (deriv U) (deriv (deriv U) y) (Real.exp z₀) := by
      rw [hz₀]; exact hU'.hasDerivAt
    have h1 : HasDerivAt (fun z ↦ deriv U (Real.exp z)) (deriv (deriv U) y * Real.exp z₀) z₀ :=
      hU'z₀.comp z₀ (Real.hasDerivAt_exp z₀)
    have h2 : HasDerivAt Real.exp y z₀ := by rw [← hz₀]; exact Real.hasDerivAt_exp z₀
    have hm := h1.mul h2; rwa [hz₀] at hm
  have h_d2 : deriv (deriv (logUtility U)) z₀ = (deriv (deriv U) y * y) * y + deriv U y * y := by
    rw [EventuallyEq.deriv_eq h_ev_eq, h_d2_has.deriv]
  rw [arrowPrattRRA_apply, h_d1, h_d2]
  have h_mul_ne : deriv U y * y ≠ 0 := mul_ne_zero hne hy.ne'
  field_simp [h_mul_ne]; ring

end PricingAndViews

/-! ### 2. Parametric Sensitivity, Exponential Score Product, and Specific Risk -/

section ParametricRisk

/-- Log-density score `∂_σ log p(σ, x)`. -/
noncomputable def score {Ω : Type*} (p : ℝ → Ω → ℝ) (σ : ℝ) (x : Ω) : ℝ :=
  deriv (fun s ↦ Real.log (p s x)) σ

theorem score_def {Ω : Type*} (p : ℝ → Ω → ℝ) (σ : ℝ) :
    score p σ = fun x ↦ deriv (fun s ↦ Real.log (p s x)) σ := rfl

@[simp, grind =]
theorem score_apply {Ω : Type*} (p : ℝ → Ω → ℝ) (σ : ℝ) (x : Ω) :
    score p σ x = deriv (fun s ↦ Real.log (p s x)) σ := rfl

/-- Logarithmic derivative expression `score p σ x = ∂_σ p(σ, x) / p(σ, x)` when `0 < p σ x`
and `s ↦ p s x` is differentiable at `σ`. -/
theorem score_eq_deriv_div {Ω : Type*} {p : ℝ → Ω → ℝ} {σ : ℝ} {x : Ω}
    (hp_pos : 0 < p σ x) (hp_diff : DifferentiableAt ℝ (fun s ↦ p s x) σ) :
    score p σ x = deriv (fun s ↦ p s x) σ / p σ x :=
  (hp_diff.hasDerivAt.log hp_pos.ne').deriv

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Parametric market-implied measure `m_σ` with density `p σ` w.r.t. reference measure `μ`. -/
noncomputable def marketMeasure (μ : Measure Ω) (p : ℝ → Ω → ℝ) (σ : ℝ) : Measure Ω :=
  μ.withDensity (fun x ↦ ENNReal.ofReal (p σ x))

theorem marketMeasure_def (μ : Measure Ω) (p : ℝ → Ω → ℝ) (σ : ℝ) :
    marketMeasure μ p σ = μ.withDensity (fun x ↦ ENNReal.ofReal (p σ x)) := rfl

/-- The parametric market measure `marketMeasure μ p σ` is absolutely continuous w.r.t. `μ`. -/
theorem marketMeasure_absolutelyContinuous (μ : Measure Ω) (p : ℝ → Ω → ℝ) (σ : ℝ) :
    marketMeasure μ p σ ≪ μ :=
  withDensity_absolutelyContinuous _ _

/-- When `p σ` is `μ`-a.e. nonnegative with integral `1`, `marketMeasure μ p σ` is a probability
measure. -/
theorem isProbabilityMeasure_marketMeasure (μ : Measure Ω) (p : ℝ → Ω → ℝ) (σ : ℝ)
    (hp_nonneg : ∀ᵐ x ∂μ, 0 ≤ p σ x) (hp_one : ∫ x, p σ x ∂μ = 1) :
    IsProbabilityMeasure (marketMeasure μ p σ) :=
  isProbabilityMeasure_withDensity_ofReal μ hp_nonneg hp_one

/-- Expectation formula under the parametric market measure `marketMeasure μ p σ`. -/
theorem integral_marketMeasure (μ : Measure Ω) (p : ℝ → Ω → ℝ) (σ : ℝ)
    (hp_meas : AEMeasurable (p σ) μ) (hp_nonneg : ∀ᵐ x ∂μ, 0 ≤ p σ x) (g : Ω → ℝ) :
    ∫ x, g x ∂(marketMeasure μ p σ) = ∫ x, p σ x * g x ∂μ :=
  integral_withDensity_ofReal μ hp_meas hp_nonneg g

/-- Under a parameter shift `δ`, the investor-implied view of the density ratio
`p (σ + δ) / p σ` relative to `marketMeasure μ p σ` recovers `marketMeasure μ p (σ + δ)`. -/
theorem impliedMeasure_marketMeasure_ratio (μ : Measure Ω) (p : ℝ → Ω → ℝ) (σ δ : ℝ)
    (hpσ_meas : AEMeasurable (p σ) μ)
    (hpσ_pos : ∀ᵐ x ∂μ, 0 < p σ x) (hpδ_nn : ∀ᵐ x ∂μ, 0 ≤ p (σ + δ) x)
    (hpδ_one : ∫ x, p (σ + δ) x ∂μ = 1) :
    impliedMeasure (marketMeasure μ p σ) (fun x ↦ p (σ + δ) x / p σ x) =
      marketMeasure μ p (σ + δ) := by
  have hpσ_nn : ∀ᵐ x ∂μ, 0 ≤ p σ x := hpσ_pos.mono fun _ hx ↦ hx.le
  have hpδ_int : Integrable (p (σ + δ)) μ := integrable_of_integral_eq_one hpδ_one
  have hprice : price (marketMeasure μ p σ) (fun x ↦ p (σ + δ) x / p σ x) = 1 := by
    rw [price_apply, integral_marketMeasure μ p σ hpσ_meas hpσ_nn,
      integral_congr_ae (hpσ_pos.mono fun _ hx ↦ mul_div_cancel₀ _ hx.ne'), hpδ_one]
  rw [impliedMeasure_def, hprice, marketMeasure_def, marketMeasure_def]
  simp only [div_one]
  rw [← withDensity_mul₀ (f := fun x ↦ ENNReal.ofReal (p σ x))
    (g := fun x ↦ ENNReal.ofReal (p (σ + δ) x / p σ x))
    hpσ_meas.ennreal_ofReal (hpδ_int.aemeasurable.div hpσ_meas).ennreal_ofReal]
  refine withDensity_congr_ae ?_
  filter_upwards [hpσ_pos, hpδ_nn] with x hxσ _
  simp only [Pi.mul_apply]
  rw [← ENNReal.ofReal_mul hxσ.le, mul_div_cancel₀ _ hxσ.ne']

/-- The likelihood payoff between `marketMeasure μ p σ` and `marketMeasure μ p (σ + δ)` equals
the density ratio `p (σ + δ) / p σ` almost everywhere under `marketMeasure μ p σ`. -/
theorem likelihoodPayoff_marketMeasure (μ : Measure Ω) [SigmaFinite μ]
    (p : ℝ → Ω → ℝ) (σ δ : ℝ)
    (hpσ_meas : AEMeasurable (p σ) μ) (hpδ_meas : AEMeasurable (p (σ + δ)) μ)
    (hpσ_pos : ∀ᵐ x ∂μ, 0 < p σ x) (hpδ_nn : ∀ᵐ x ∂μ, 0 ≤ p (σ + δ) x)
    (hpδ_one : ∫ x, p (σ + δ) x ∂μ = 1) :
    likelihoodPayoff (marketMeasure μ p σ) (marketMeasure μ p (σ + δ)) =ᵐ[marketMeasure μ p σ]
      fun x ↦ p (σ + δ) x / p σ x := by
  have hpσ_nn : ∀ᵐ x ∂μ, 0 ≤ p σ x := hpσ_pos.mono fun _ hx ↦ hx.le
  have hprice : price (marketMeasure μ p σ) (fun x ↦ p (σ + δ) x / p σ x) = 1 := by
    rw [price_apply, integral_marketMeasure μ p σ hpσ_meas hpσ_nn,
      integral_congr_ae (hpσ_pos.mono fun _ hx ↦ mul_div_cancel₀ _ hx.ne'), hpδ_one]
  have h_meas : AEMeasurable (fun x ↦ p (σ + δ) x / p σ x) (marketMeasure μ p σ) :=
    (hpδ_meas.div hpσ_meas).mono_ac (marketMeasure_absolutelyContinuous μ p σ)
  have h_nn : ∀ᵐ x ∂(marketMeasure μ p σ), 0 ≤ p (σ + δ) x / p σ x :=
    marketMeasure_absolutelyContinuous μ p σ
      ((hpσ_pos.and hpδ_nn).mono fun _ ⟨h1, h2⟩ ↦ div_nonneg h2 h1.le)
  have : SigmaFinite (marketMeasure μ p σ) := by rw [marketMeasure_def]; infer_instance
  rw [← impliedMeasure_marketMeasure_ratio μ p σ δ hpσ_meas hpσ_pos hpδ_nn hpδ_one]
  simpa only [hprice,
    div_one] using likelihoodPayoff_impliedMeasure (marketMeasure μ p σ) h_meas h_nn

/-- Normalized CRRA-optimal investment product `F_R^δ` for parameter shift `δ` and risk aversion
`R`. -/
noncomputable def crraProduct (μ : Measure Ω) (p : ℝ → Ω → ℝ) (σ R δ : ℝ) (x : Ω) : ℝ :=
  (p (σ + δ) x / p σ x) ^ (1 / R) /
    price (marketMeasure μ p σ) (fun y ↦ (p (σ + δ) y / p σ y) ^ (1 / R))

theorem crraProduct_def (μ : Measure Ω) (p : ℝ → Ω → ℝ) (σ R δ : ℝ) :
    crraProduct μ p σ R δ = fun x ↦ (p (σ + δ) x / p σ x) ^ (1 / R) /
      price (marketMeasure μ p σ) (fun y ↦ (p (σ + δ) y / p σ y) ^ (1 / R)) := rfl

@[simp, grind =]
theorem crraProduct_apply (μ : Measure Ω) (p : ℝ → Ω → ℝ) (σ R δ : ℝ) (x : Ω) :
    crraProduct μ p σ R δ x = (p (σ + δ) x / p σ x) ^ (1 / R) /
      price (marketMeasure μ p σ) (fun y ↦ (p (σ + δ) y / p σ y) ^ (1 / R)) := rfl

/-- The CRRA-optimal product `crraProduct μ p σ R δ` has unit price under `marketMeasure μ p σ`. -/
theorem price_crraProduct (μ : Measure Ω) (p : ℝ → Ω → ℝ) (σ R δ : ℝ)
    [NeZero (marketMeasure μ p σ)]
    (h_int : Integrable (fun y ↦ (p (σ + δ) y / p σ y) ^ (1 / R)) (marketMeasure μ p σ))
    (h_pos : ∀ᵐ y ∂(marketMeasure μ p σ), 0 < (p (σ + δ) y / p σ y) ^ (1 / R)) :
    price (marketMeasure μ p σ) (crraProduct μ p σ R δ) = 1 := by
  simp only [price_apply, crraProduct_apply, integral_div]
  exact div_self (price_pos (marketMeasure μ p σ) h_int h_pos).ne'

/-- Normalized exponential score product `F_0 = exp(Score) / Price[exp(Score)]`. -/
noncomputable def scoreProduct (μ : Measure Ω) (p : ℝ → Ω → ℝ) (σ : ℝ) (x : Ω) : ℝ :=
  Real.exp (score p σ x) / price (marketMeasure μ p σ) (fun y ↦ Real.exp (score p σ y))

theorem scoreProduct_def (μ : Measure Ω) (p : ℝ → Ω → ℝ) (σ : ℝ) :
    scoreProduct μ p σ = fun x ↦ Real.exp (score p σ x) /
      price (marketMeasure μ p σ) (fun y ↦ Real.exp (score p σ y)) := rfl

@[simp, grind =]
theorem scoreProduct_apply (μ : Measure Ω) (p : ℝ → Ω → ℝ) (σ : ℝ) (x : Ω) :
    scoreProduct μ p σ x = Real.exp (score p σ x) /
      price (marketMeasure μ p σ) (fun y ↦ Real.exp (score p σ y)) := rfl

/-- Strict positivity of `scoreProduct μ p σ x` when `exp(score p σ)` is integrable under
`marketMeasure μ p σ`. -/
theorem scoreProduct_pos {μ : Measure Ω} {p : ℝ → Ω → ℝ} {σ : ℝ} [NeZero (marketMeasure μ p σ)]
    (h_int : Integrable (fun y ↦ Real.exp (score p σ y)) (marketMeasure μ p σ)) (x : Ω) :
    0 < scoreProduct μ p σ x :=
  div_pos (Real.exp_pos _) (integral_exp_pos h_int)

/-- The exponential score product has unit price under `marketMeasure μ p σ`. -/
theorem price_scoreProduct (μ : Measure Ω) (p : ℝ → Ω → ℝ) (σ : ℝ)
    [NeZero (marketMeasure μ p σ)]
    (h_int : Integrable (fun y ↦ Real.exp (score p σ y)) (marketMeasure μ p σ)) :
    price (marketMeasure μ p σ) (scoreProduct μ p σ) = 1 := by
  simp only [price_apply, scoreProduct_apply, integral_div]
  exact div_self (integral_exp_pos h_int).ne'

/-- Differentiability of the parametric portfolio price `s ↦ price (marketMeasure μ p s) F` at
`σ` under dominated differentiation of the family of market densities `p s`. -/
theorem hasDerivAt_price_marketMeasure {μ : Measure Ω} {p : ℝ → Ω → ℝ} {F : Ω → ℝ}
    {σ : ℝ} {u : Set ℝ} {bound : Ω → ℝ} (hu : u ∈ 𝓝 σ)
    (hp_meas : ∀ᶠ s in 𝓝 σ, AEStronglyMeasurable (p s) μ)
    (hp_nonneg : ∀ᵐ x ∂μ, ∀ s ∈ u, 0 ≤ p s x)
    (hp_diff : ∀ᵐ x ∂μ, ∀ s ∈ u, DifferentiableAt ℝ (fun t ↦ p t x) s)
    (hp'_meas : AEStronglyMeasurable (fun x ↦ deriv (fun s ↦ p s x) σ) μ)
    (hF_meas : AEStronglyMeasurable F μ) (h_int : Integrable (fun x ↦ p σ x * F x) μ)
    (h_bound : ∀ᵐ x ∂μ, ∀ s ∈ u, ‖deriv (fun t ↦ p t x) s * F x‖ ≤ bound x)
    (h_bound_int : Integrable bound μ) :
    HasDerivAt (fun s ↦ price (marketMeasure μ p s) F)
      (∫ x, deriv (fun s ↦ p s x) σ * F x ∂μ) σ := by
  refine ((hasDerivAt_integral_of_dominated_loc_of_deriv_le hu
    (hp_meas.mono fun s hs ↦ hs.mul hF_meas) h_int (hp'_meas.mul hF_meas) h_bound
    h_bound_int (hp_diff.mono fun x hx s hs ↦ (hx s hs).hasDerivAt.mul_const (F x))).2
      ).congr_of_eventuallyEq ?_
  filter_upwards [hu, hp_meas] with s hs_u hs_meas
  exact integral_marketMeasure μ p s hs_meas.aemeasurable (hp_nonneg.mono fun x hx ↦ hx s hs_u) F

/-- Parametric price sensitivity formula: under dominated differentiability of `s ↦ p s x`,
`deriv (fun s ↦ price (marketMeasure μ p s) F) σ = ∫ x, deriv (fun s ↦ p s x) σ * F x ∂μ`. -/
theorem deriv_price_marketMeasure {μ : Measure Ω} {p : ℝ → Ω → ℝ} {F : Ω → ℝ}
    {σ : ℝ} {u : Set ℝ} {bound : Ω → ℝ} (hu : u ∈ 𝓝 σ)
    (hp_meas : ∀ᶠ s in 𝓝 σ, AEStronglyMeasurable (p s) μ)
    (hp_nonneg : ∀ᵐ x ∂μ, ∀ s ∈ u, 0 ≤ p s x)
    (hp_diff : ∀ᵐ x ∂μ, ∀ s ∈ u, DifferentiableAt ℝ (fun t ↦ p t x) s)
    (hp'_meas : AEStronglyMeasurable (fun x ↦ deriv (fun s ↦ p s x) σ) μ)
    (hF_meas : AEStronglyMeasurable F μ) (h_int : Integrable (fun x ↦ p σ x * F x) μ)
    (h_bound : ∀ᵐ x ∂μ, ∀ s ∈ u, ‖deriv (fun t ↦ p t x) s * F x‖ ≤ bound x)
    (h_bound_int : Integrable bound μ) :
    deriv (fun s ↦ price (marketMeasure μ p s) F) σ =
      ∫ x, deriv (fun s ↦ p s x) σ * F x ∂μ :=
  (hasDerivAt_price_marketMeasure hu hp_meas hp_nonneg hp_diff hp'_meas hF_meas h_int
    h_bound h_bound_int).deriv

private lemma integrable_score_marketMeasure {μ : Measure Ω} {p : ℝ → Ω → ℝ}
    {σ : ℝ} {u : Set ℝ} {bound : Ω → ℝ} (hu : u ∈ 𝓝 σ)
    (hp_meas : AEStronglyMeasurable (p σ) μ) (hp_nonneg : ∀ᵐ x ∂μ, ∀ s ∈ u, 0 ≤ p s x)
    (hp_diff : ∀ᵐ x ∂μ, ∀ s ∈ u, DifferentiableAt ℝ (fun t ↦ p t x) s)
    (hp'_meas : AEStronglyMeasurable (fun x ↦ deriv (fun s ↦ p s x) σ) μ)
    (h_bound : ∀ᵐ x ∂μ, ∀ s ∈ u, ‖deriv (fun t ↦ p t x) s‖ ≤ bound x)
    (h_bound_int : Integrable bound μ) :
    Integrable (score p σ) (marketMeasure μ p σ) := by
  have hσ : σ ∈ u := mem_of_mem_nhds hu
  have hm_pos : ∀ᵐ x ∂(marketMeasure μ p σ), 0 < p σ x := by
    rw [marketMeasure_def, ae_withDensity_iff' hp_meas.aemeasurable.ennreal_ofReal]
    exact Eventually.of_forall fun _ hx ↦ ENNReal.ofReal_ne_zero_iff.mp hx
  have hm_diff : ∀ᵐ x ∂(marketMeasure μ p σ), DifferentiableAt ℝ (fun t ↦ p t x) σ :=
    marketMeasure_absolutelyContinuous μ p σ (hp_diff.mono fun x hx ↦ hx σ hσ)
  have hm_score : score p σ =ᵐ[marketMeasure μ p σ]
      fun x ↦ hp'_meas.mk (fun y ↦ deriv (fun s ↦ p s y) σ) x / hp_meas.mk (p σ) x := by
    filter_upwards [hm_pos, hm_diff, marketMeasure_absolutelyContinuous μ p σ hp'_meas.ae_eq_mk,
      marketMeasure_absolutelyContinuous μ p σ hp_meas.ae_eq_mk] with x hx_pos hx_diff hx1 hx0
    rw [score_eq_deriv_div hx_pos hx_diff, ← hx1, ← hx0]
  have h_meas : AEStronglyMeasurable (score p σ) (marketMeasure μ p σ) :=
    ((hp'_meas.stronglyMeasurable_mk.measurable.div
      hp_meas.stronglyMeasurable_mk.measurable).aestronglyMeasurable).congr hm_score.symm
  refine ⟨h_meas, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm, marketMeasure_def, lintegral_withDensity_eq_lintegral_mul₀'
    hp_meas.aemeasurable.ennreal_ofReal h_meas.aemeasurable.eNorm]
  have h_ae : (fun x ↦ ENNReal.ofReal (p σ x)) * (fun x ↦ ‖score p σ x‖ₑ) =ᵐ[μ]
      (fun x ↦ ‖deriv (fun t ↦ p t x) σ‖ₑ) :=
    (hp_nonneg.and hp_diff).mono fun x ⟨hx_nn, hx_df⟩ ↦ by
      dsimp only [Pi.mul_apply]
      rw [← Real.eNorm_eq_ofReal (hx_nn σ hσ), ← eNorm_mul, score_apply,
        mul_score_eq_deriv hu hx_nn hx_df]
  rw [lintegral_congr_ae h_ae]
  refine lt_of_le_of_lt (lintegral_mono_ae ?_) h_bound_int.2
  filter_upwards [h_bound] with x hx
  have hbx : 0 ≤ bound x := (norm_nonneg _).trans (hx σ hσ)
  rw [eNorm_eq_nnNorm, eNorm_eq_nnNorm, ENNReal.coe_le_coe, ← NNReal.coe_le_coe,
    coe_nnNorm, coe_nnNorm, Real.norm_of_nonneg hbx]
  exact hx σ hσ

/-- Vanishing expectation of the score under the market-implied probability measure
`marketMeasure μ p σ` when `∫ x, p s x ∂μ = 1` near `σ`. -/
theorem integral_score_eq_zero {μ : Measure Ω} {p : ℝ → Ω → ℝ} {σ : ℝ} {u : Set ℝ}
    {bound : Ω → ℝ} (hu : u ∈ 𝓝 σ) (hp_meas : ∀ᶠ s in 𝓝 σ, AEStronglyMeasurable (p s) μ)
    (hp_nonneg : ∀ᵐ x ∂μ, ∀ s ∈ u, 0 ≤ p s x)
    (hp_diff : ∀ᵐ x ∂μ, ∀ s ∈ u, DifferentiableAt ℝ (fun t ↦ p t x) s)
    (hp'_meas : AEStronglyMeasurable (fun x ↦ deriv (fun s ↦ p s x) σ) μ)
    (h_bound : ∀ᵐ x ∂μ, ∀ s ∈ u, ‖deriv (fun t ↦ p t x) s‖ ≤ bound x)
    (h_bound_int : Integrable bound μ) (hp_one : ∀ᶠ s in 𝓝 σ, ∫ x, p s x ∂μ = 1) :
    ∫ x, score p σ x ∂(marketMeasure μ p σ) = 0 := by
  have hpσ_nonneg : ∀ᵐ x ∂μ, 0 ≤ p σ x := hp_nonneg.mono fun x hx ↦ hx σ (mem_of_mem_nhds hu)
  have hpσ_int : Integrable (p σ) μ := integrable_of_integral_eq_one hp_one.self_of_nhds
  have h_has : HasDerivAt (fun s ↦ ∫ x, p s x ∂μ) (∫ x, deriv (fun s ↦ p s x) σ ∂μ) σ :=
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le hu hp_meas hpσ_int hp'_meas
      h_bound h_bound_int (hp_diff.mono fun x hx s hs ↦ (hx s hs).hasDerivAt)).2
  have h_int_deriv : ∫ x, deriv (fun s ↦ p s x) σ ∂μ = 0 :=
    h_has.unique ((hasDerivAt_const σ (1 : ℝ)).congr_of_eventuallyEq hp_one)
  have h_ae : (fun x ↦ p σ x * score p σ x) =ᵐ[μ] (fun x ↦ deriv (fun s ↦ p s x) σ) :=
    (hp_nonneg.and hp_diff).mono fun _ ⟨h1, h2⟩ ↦ mul_score_eq_deriv hu h1 h2
  rw [integral_marketMeasure μ p σ hpσ_int.aemeasurable hpσ_nonneg, integral_congr_ae h_ae,
    h_int_deriv]

/-- Risk-neutral limit `ε → 0` of `crraProduct μ p σ ε ε x₀` equals `scoreProduct μ p σ x₀`
under dominated convergence. -/
theorem tendsto_crraProduct_scoreProduct {μ : Measure Ω} {p : ℝ → Ω → ℝ} {σ : ℝ} (x₀ : Ω)
    [NeZero (marketMeasure μ p σ)] (hp_meas : ∀ᶠ s in 𝓝 σ, AEMeasurable (p s) μ)
    (hp_nonneg : ∀ᶠ s in 𝓝 σ, ∀ᵐ y ∂μ, 0 ≤ p s y)
    (hp_diff : ∀ᵐ y ∂(marketMeasure μ p σ), DifferentiableAt ℝ (fun s ↦ p s y) σ)
    (hp_pos₀ : 0 < p σ x₀) (hp_diff₀ : DifferentiableAt ℝ (fun s ↦ p s x₀) σ) {bound : Ω → ℝ}
    (h_bound : ∀ᶠ ε in 𝓝[≠] 0,
      ∀ᵐ y ∂(marketMeasure μ p σ), (p (σ + ε) y / p σ y) ^ (1 / ε) ≤ bound y)
    (h_bound_int : Integrable bound (marketMeasure μ p σ)) :
    Tendsto (fun ε ↦ crraProduct μ p σ ε ε x₀) (𝓝[≠] 0) (𝓝 (scoreProduct μ p σ x₀)) := by
  set m := marketMeasure μ p σ
  let F : ℝ → Ω → ℝ := fun ε y ↦ (p (σ + ε) y / p σ y) ^ (1 / ε)
  have h_add : Tendsto (fun ε : ℝ ↦ σ + ε) (𝓝[≠] 0) (𝓝 σ) := by
    simpa using (continuous_const_add σ).continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds : 𝓝[≠] (0 : ℝ) ≤ 𝓝 0)
  have hF_meas : ∀ᶠ ε in 𝓝[≠] 0, AEStronglyMeasurable (F ε) m :=
    (h_add.eventually hp_meas).mono fun ε hε ↦
      (((hε.mono_ac (marketMeasure_absolutelyContinuous μ p σ)).div
        (hp_meas.self_of_nhds.mono_ac (marketMeasure_absolutelyContinuous μ p σ))).pow_const
          (1 / ε)).aestronglyMeasurable
  have hF_bound : ∀ᶠ ε in 𝓝[≠] 0, ∀ᵐ y ∂m, ‖F ε y‖ ≤ bound y := by
    filter_upwards [h_bound, h_add.eventually hp_nonneg] with ε hε_b hε_nn
    filter_upwards [hε_b, marketMeasure_absolutelyContinuous μ p σ hp_nonneg.self_of_nhds,
      marketMeasure_absolutelyContinuous μ p σ hε_nn] with y hy_b hyσ hyε
    rwa [Real.norm_of_nonneg (Real.rpow_nonneg (div_nonneg hyε hyσ) (1 / ε))]
  have hm_pos : ∀ᵐ y ∂m, 0 < p σ y := by
    rw [show m = μ.withDensity (fun x ↦ ENNReal.ofReal (p σ x)) from rfl,
      ae_withDensity_iff' hp_meas.self_of_nhds.ennreal_ofReal]
    exact Eventually.of_forall fun _ hy ↦ ENNReal.ofReal_ne_zero_iff.mp hy
  have hF_lim : ∀ᵐ y ∂m, Tendsto (fun ε ↦ F ε y) (𝓝[≠] 0) (𝓝 (Real.exp (score p σ y))) :=
    (hm_pos.and hp_diff).mono fun _ ⟨hy_pos, hy_diff⟩ ↦ tendsto_rpow_div_score hy_pos hy_diff
  obtain ⟨u, hu⟩ := exists_seq_tendsto (𝓝[≠] (0 : ℝ))
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((hu.eventually hF_meas).and (hu.eventually hF_bound))
  have hu_lim : ∀ᵐ y ∂m, Tendsto (fun n ↦ F (u n) y) atTop (𝓝 (Real.exp (score p σ y))) :=
    hF_lim.mono fun y hy ↦ hy.comp hu
  have h_exp_meas : AEStronglyMeasurable (fun y ↦ Real.exp (score p σ y)) m :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun n ↦ (hN (n + N) (Nat.le_add_left N n)).1)
      (hu_lim.mono fun y hy ↦ hy.comp (tendsto_add_atTop_nat N))
  have h_exp_bound : ∀ᵐ y ∂m, ‖Real.exp (score p σ y)‖ ≤ bound y := by
    filter_upwards [ae_all_iff.2 fun n ↦ (hN (n + N) (Nat.le_add_left N n)).2, hu_lim]
      with y hy_b hy_l
    exact le_of_tendsto (hy_l.comp (tendsto_add_atTop_nat N)).norm (Eventually.of_forall hy_b)
  have h_exp_int : Integrable (fun y ↦ Real.exp (score p σ y)) m :=
    h_bound_int.mono' h_exp_meas h_exp_bound
  exact (tendsto_rpow_div_score hp_pos₀ hp_diff₀).div
    (tendsto_integral_filter_of_dominated_convergence bound hF_meas hF_bound h_bound_int hF_lim)
    (integral_exp_pos h_exp_int).ne'

/-- Specific sensitivity `∂_σ Price[F] / Price[F]` equals the expectation of the score under
the portfolio-implied view `impliedMeasure (marketMeasure μ p σ) F`. -/
theorem specificSensitivity_eq_integral_score {μ : Measure Ω} {p : ℝ → Ω → ℝ} {F : Ω → ℝ}
    {σ : ℝ} {u : Set ℝ} {bound : Ω → ℝ} (hu : u ∈ 𝓝 σ)
    (hp_meas : ∀ᶠ s in 𝓝 σ, AEStronglyMeasurable (p s) μ)
    (hp_nonneg : ∀ᵐ x ∂μ, ∀ s ∈ u, 0 ≤ p s x)
    (hp_diff : ∀ᵐ x ∂μ, ∀ s ∈ u, DifferentiableAt ℝ (fun t ↦ p t x) s)
    (hp'_meas : AEStronglyMeasurable (fun x ↦ deriv (fun s ↦ p s x) σ) μ)
    (hF_meas : AEStronglyMeasurable F μ) (hF_nonneg : ∀ᵐ x ∂μ, 0 ≤ F x)
    (h_int : Integrable (fun x ↦ p σ x * F x) μ)
    (h_bound : ∀ᵐ x ∂μ, ∀ s ∈ u, ‖deriv (fun t ↦ p t x) s * F x‖ ≤ bound x)
    (h_bound_int : Integrable bound μ) :
    deriv (fun s ↦ price (marketMeasure μ p s) F) σ / price (marketMeasure μ p σ) F =
      ∫ x, score p σ x ∂(impliedMeasure (marketMeasure μ p σ) F) := by
  have hpσ_nn : ∀ᵐ x ∂μ, 0 ≤ p σ x := hp_nonneg.mono fun x hx ↦ hx σ (mem_of_mem_nhds hu)
  have h_ae : (fun x ↦ deriv (fun s ↦ p s x) σ * F x) =ᵐ[μ]
      (fun x ↦ p σ x * (F x * score p σ x)) := by
    filter_upwards [hp_nonneg, hp_diff] with x hx_nn hx_df
    rw [score_apply, ← mul_score_eq_deriv hu hx_nn hx_df]; ring
  rw [deriv_price_marketMeasure hu hp_meas hp_nonneg hp_diff hp'_meas hF_meas h_int h_bound
      h_bound_int, integral_congr_ae h_ae,
    ← integral_marketMeasure μ p σ hp_meas.self_of_nhds.aemeasurable hpσ_nn]
  exact (integral_impliedMeasure (marketMeasure μ p σ)
    (hF_meas.aemeasurable.mono_ac (marketMeasure_absolutelyContinuous μ p σ))
    (marketMeasure_absolutelyContinuous μ p σ hF_nonneg) (score p σ)).symm

/-- Specific sensitivity `∂_σ Price[F] / Price[F]` expressed as the spread in expected
log-return on `scoreProduct μ p σ` between the portfolio-implied view and the market view. -/
theorem specificSensitivity_eq_spread {μ : Measure Ω} {p : ℝ → Ω → ℝ} {F : Ω → ℝ}
    {σ : ℝ} {u : Set ℝ} {bound : Ω → ℝ} (hu : u ∈ 𝓝 σ)
    (hp_meas : ∀ᶠ s in 𝓝 σ, AEStronglyMeasurable (p s) μ)
    (hp_nonneg : ∀ᵐ x ∂μ, ∀ s ∈ u, 0 ≤ p s x)
    (hp_diff : ∀ᵐ x ∂μ, ∀ s ∈ u, DifferentiableAt ℝ (fun t ↦ p t x) s)
    (hp'_meas : AEStronglyMeasurable (fun x ↦ deriv (fun s ↦ p s x) σ) μ)
    (h_bound : ∀ᵐ x ∂μ, ∀ s ∈ u, ‖deriv (fun t ↦ p t x) s‖ ≤ bound x)
    (h_bound_int : Integrable bound μ) (hp_one : ∀ᶠ s in 𝓝 σ, ∫ x, p s x ∂μ = 1)
    (hF_meas : AEStronglyMeasurable F μ) (hF_nonneg : ∀ᵐ x ∂μ, 0 ≤ F x)
    (h_int : Integrable (fun x ↦ p σ x * F x) μ)
    (h_bound_mul : Integrable (fun x ↦ bound x * ‖F x‖) μ)
    (hF_pos : 0 < price (marketMeasure μ p σ) F)
    (h_exp_int : Integrable (fun y ↦ Real.exp (score p σ y)) (marketMeasure μ p σ))
    (h_score_int : Integrable (score p σ) (impliedMeasure (marketMeasure μ p σ) F)) :
    deriv (fun s ↦ price (marketMeasure μ p s) F) σ / price (marketMeasure μ p σ) F =
      ∫ x, Real.log (scoreProduct μ p σ x) ∂(impliedMeasure (marketMeasure μ p σ) F) -
        ∫ x, Real.log (scoreProduct μ p σ x) ∂(marketMeasure μ p σ) := by
  set m := marketMeasure μ p σ
  set β := impliedMeasure m F
  have hm_prob : IsProbabilityMeasure m :=
    isProbabilityMeasure_marketMeasure μ p σ
      (hp_nonneg.mono fun x hx ↦ hx σ (mem_of_mem_nhds hu)) hp_one.self_of_nhds
  have hβ_prob : IsProbabilityMeasure β :=
    isProbabilityMeasure_impliedMeasure m (marketMeasure_absolutelyContinuous μ p σ hF_nonneg)
      hF_pos
  have hZ_pos : 0 < price m (fun y ↦ Real.exp (score p σ y)) := integral_exp_pos h_exp_int
  have h_log_sp : ∀ x, Real.log (scoreProduct μ p σ x) =
      score p σ x - Real.log (price m (fun y ↦ Real.exp (score p σ y))) := fun x ↦ by
    rw [scoreProduct_apply, Real.log_div (Real.exp_pos _).ne' hZ_pos.ne', Real.log_exp]
  have hm_score_int : Integrable (score p σ) m :=
    integrable_score_marketMeasure hu hp_meas.self_of_nhds hp_nonneg hp_diff hp'_meas
      h_bound h_bound_int
  have h_int_β : ∫ x, Real.log (scoreProduct μ p σ x) ∂β =
      ∫ x, score p σ x ∂β - Real.log (price m (fun y ↦ Real.exp (score p σ y))) := by
    simp_rw [h_log_sp]; rw [integral_sub h_score_int (integrable_const _)]; simp
  have h_int_m : ∫ x, Real.log (scoreProduct μ p σ x) ∂m =
      -Real.log (price m (fun y ↦ Real.exp (score p σ y))) := by
    simp_rw [h_log_sp]
    rw [integral_sub hm_score_int (integrable_const _),
      integral_score_eq_zero hu hp_meas hp_nonneg hp_diff hp'_meas h_bound h_bound_int hp_one]; simp
  rw [h_int_β, h_int_m, sub_neg_eq_add, sub_add_cancel]
  refine specificSensitivity_eq_integral_score hu hp_meas hp_nonneg hp_diff hp'_meas
    hF_meas hF_nonneg h_int ?_ h_bound_mul
  filter_upwards [h_bound] with x hx s hs
  rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hx s hs) (norm_nonneg _)

/-- General specific risk of a belief `β` relative to market `m` w.r.t. risk scenario `S`. -/
noncomputable def distRisk (m : Measure Ω) (S : Ω → ℝ) (β : Measure Ω) : ℝ :=
  ∫ x, Real.log (S x) ∂β - ∫ x, Real.log (S x) ∂m

theorem distRisk_def (m : Measure Ω) (S : Ω → ℝ) (β : Measure Ω) :
    distRisk m S β = ∫ x, Real.log (S x) ∂β - ∫ x, Real.log (S x) ∂m := rfl

@[simp, grind =]
theorem distRisk_apply (m : Measure Ω) (S : Ω → ℝ) (β : Measure Ω) :
    distRisk m S β = ∫ x, Real.log (S x) ∂β - ∫ x, Real.log (S x) ∂m := rfl

/-- The market measure itself carries zero distributional risk with respect to any scenario `S`. -/
theorem distRisk_self (m : Measure Ω) (S : Ω → ℝ) : distRisk m S m = 0 := sub_self _

/-- Specific risk (risk per unit price) of a portfolio payoff `F` w.r.t. risk product `S`. -/
noncomputable def specificRisk (m : Measure Ω) (S F : Ω → ℝ) : ℝ :=
  distRisk m S (impliedMeasure m F)

theorem specificRisk_def (m : Measure Ω) (S F : Ω → ℝ) :
    specificRisk m S F = distRisk m S (impliedMeasure m F) := rfl

@[simp, grind =]
theorem specificRisk_apply (m : Measure Ω) (S F : Ω → ℝ) :
    specificRisk m S F = distRisk m S (impliedMeasure m F) := rfl

/-- Notional invariance of specific risk under positive scalar multiplication of the payoff. -/
theorem specificRisk_smul (m : Measure Ω) (S : Ω → ℝ) {c : ℝ} (hc : 0 < c) (F : Ω → ℝ) :
    specificRisk m S (fun x ↦ c * F x) = specificRisk m S F := by
  rw [specificRisk_def, impliedMeasure_smul m hc F, ← specificRisk_def]

/-- The unit payoff `1` carries zero specific risk under any probability measure `m`. -/
theorem specificRisk_one (m : Measure Ω) [IsProbabilityMeasure m] (S : Ω → ℝ) :
    specificRisk m S (fun _ ↦ 1) = 0 := by simp

/-- Specific risk with respect to `scoreProduct μ p σ` equals the ordinary specific sensitivity
`∂_σ Price[F] / Price[F]`. -/
theorem specificRisk_scoreProduct_eq_specificSensitivity {μ : Measure Ω} {p : ℝ → Ω → ℝ}
    {F : Ω → ℝ} {σ : ℝ} {u : Set ℝ} {bound : Ω → ℝ} (hu : u ∈ 𝓝 σ)
    (hp_meas : ∀ᶠ s in 𝓝 σ, AEStronglyMeasurable (p s) μ)
    (hp_nonneg : ∀ᵐ x ∂μ, ∀ s ∈ u, 0 ≤ p s x)
    (hp_diff : ∀ᵐ x ∂μ, ∀ s ∈ u, DifferentiableAt ℝ (fun t ↦ p t x) s)
    (hp'_meas : AEStronglyMeasurable (fun x ↦ deriv (fun s ↦ p s x) σ) μ)
    (h_bound : ∀ᵐ x ∂μ, ∀ s ∈ u, ‖deriv (fun t ↦ p t x) s‖ ≤ bound x)
    (h_bound_int : Integrable bound μ) (hp_one : ∀ᶠ s in 𝓝 σ, ∫ x, p s x ∂μ = 1)
    (hF_meas : AEStronglyMeasurable F μ) (hF_nonneg : ∀ᵐ x ∂μ, 0 ≤ F x)
    (h_int : Integrable (fun x ↦ p σ x * F x) μ)
    (h_bound_mul : Integrable (fun x ↦ bound x * ‖F x‖) μ)
    (hF_pos : 0 < price (marketMeasure μ p σ) F)
    (h_exp_int : Integrable (fun y ↦ Real.exp (score p σ y)) (marketMeasure μ p σ))
    (h_score_int : Integrable (score p σ) (impliedMeasure (marketMeasure μ p σ) F)) :
    specificRisk (marketMeasure μ p σ) (scoreProduct μ p σ) F =
      deriv (fun s ↦ price (marketMeasure μ p s) F) σ / price (marketMeasure μ p σ) F := by
  rw [specificRisk_def, distRisk_def]
  exact (specificSensitivity_eq_spread hu hp_meas hp_nonneg hp_diff hp'_meas h_bound
    h_bound_int hp_one hF_meas hF_nonneg h_int h_bound_mul hF_pos h_exp_int h_score_int).symm

/-- Total portfolio risk `Price[F] * specificRisk m S F` of payoff `F` w.r.t. `S`. -/
noncomputable def portfolioRisk (m : Measure Ω) (S F : Ω → ℝ) : ℝ :=
  price m F * specificRisk m S F

theorem portfolioRisk_def (m : Measure Ω) (S F : Ω → ℝ) :
    portfolioRisk m S F = price m F * specificRisk m S F := rfl

@[simp, grind =]
theorem portfolioRisk_apply (m : Measure Ω) (S F : Ω → ℝ) :
    portfolioRisk m S F = price m F * specificRisk m S F := rfl

/-- Integral representation `∫ F * log S dm - Price[F] * ∫ log S dm` of total portfolio risk. -/
theorem portfolioRisk_eq_integral_sub (m : Measure Ω) (S : Ω → ℝ) {F : Ω → ℝ}
    (hF_int : Integrable F m) (hF_nonneg : ∀ᵐ x ∂m, 0 ≤ F x) :
    portfolioRisk m S F =
      ∫ x, F x * Real.log (S x) ∂m - price m F * ∫ x, Real.log (S x) ∂m := by
  by_cases h_zero : price m F = 0
  · have hF_ae : F =ᵐ[m] 0 := (integral_eq_zero_iff_of_nonneg_ae hF_nonneg hF_int).mp h_zero
    have h_mul_ae : (fun x ↦ F x * Real.log (S x)) =ᵐ[m] 0 := hF_ae.mono fun _ hx ↦ by simp [hx]
    rw [portfolioRisk_def, h_zero, zero_mul, integral_congr_ae h_mul_ae]; simp
  · rw [portfolioRisk_def, specificRisk_def, distRisk_def,
      integral_impliedMeasure m hF_int.aemeasurable hF_nonneg (fun x ↦ Real.log (S x)),
      mul_sub, mul_div_cancel₀ _ h_zero]

/-- Additivity of total portfolio risk for nonnegative integrable payoffs. -/
theorem portfolioRisk_add (m : Measure Ω) (S : Ω → ℝ) {F₁ F₂ : Ω → ℝ}
    (hF₁_int : Integrable F₁ m) (hF₂_int : Integrable F₂ m)
    (hF₁_nonneg : ∀ᵐ x ∂m, 0 ≤ F₁ x) (hF₂_nonneg : ∀ᵐ x ∂m, 0 ≤ F₂ x)
    (h_int₁ : Integrable (fun x ↦ F₁ x * Real.log (S x)) m)
    (h_int₂ : Integrable (fun x ↦ F₂ x * Real.log (S x)) m) :
    portfolioRisk m S (fun x ↦ F₁ x + F₂ x) = portfolioRisk m S F₁ + portfolioRisk m S F₂ := by
  have h_nn : ∀ᵐ x ∂m, 0 ≤ F₁ x + F₂ x :=
    (hF₁_nonneg.and hF₂_nonneg).mono fun _ ⟨h1, h2⟩ ↦ add_nonneg h1 h2
  rw [portfolioRisk_eq_integral_sub m S (by simpa [Pi.add_def] using hF₁_int.add hF₂_int) h_nn,
    portfolioRisk_eq_integral_sub m S hF₁_int hF₁_nonneg,
    portfolioRisk_eq_integral_sub m S hF₂_int hF₂_nonneg, price_add hF₁_int hF₂_int]
  have h_eq : (fun x ↦ (F₁ x + F₂ x) * Real.log (S x)) =
      (fun x ↦ F₁ x * Real.log (S x) + F₂ x * Real.log (S x)) := by ext x; ring
  rw [h_eq, integral_add h_int₁ h_int₂]; ring

/-- Nonnegative homogeneity of total portfolio risk. -/
theorem portfolioRisk_smul (m : Measure Ω) (S : Ω → ℝ) {c : ℝ} (hc : 0 ≤ c) (F : Ω → ℝ) :
    portfolioRisk m S (fun x ↦ c * F x) = c * portfolioRisk m S F := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · simp
  · rw [portfolioRisk_def, price_smul, specificRisk_smul m S hc_pos F, mul_assoc,
      ← portfolioRisk_def]

/-- The unit payoff `1` has zero total portfolio risk under any probability measure `m`. -/
theorem portfolioRisk_one (m : Measure Ω) [IsProbabilityMeasure m] (S : Ω → ℝ) :
    portfolioRisk m S (fun _ ↦ 1) = 0 := by simp

end ParametricRisk

/-! ### 3. Bayesian, Jeffrey, and Entropic Inference Hierarchy -/

section InferenceHierarchy

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Normalized Bayesian likelihood `L(x, d) / ∫ L(ω, d) dP(ω)` for observation `d`. -/
noncomputable def bayesianLikelihood {Υ : Type*} (P : Measure Ω) (L : Ω → Υ → ℝ)
    (d : Υ) (x : Ω) : ℝ := L x d / ∫ ω, L ω d ∂P

theorem bayesianLikelihood_def {Υ : Type*} (P : Measure Ω) (L : Ω → Υ → ℝ) (d : Υ) :
    bayesianLikelihood P L d = fun x ↦ L x d / ∫ ω, L ω d ∂P := rfl

@[simp, grind =]
theorem bayesianLikelihood_apply {Υ : Type*} (P : Measure Ω) (L : Ω → Υ → ℝ) (d : Υ) (x : Ω) :
    bayesianLikelihood P L d x = L x d / ∫ ω, L ω d ∂P := rfl

/-- Unit price of `bayesianLikelihood P L d` under `P` when `∫ ω, L ω d ∂P ≠ 0`. -/
theorem price_bayesianLikelihood {Υ : Type*} (P : Measure Ω) (L : Ω → Υ → ℝ) (d : Υ)
    (h_ne : ∫ ω, L ω d ∂P ≠ 0) : price P (bayesianLikelihood P L d) = 1 := by
  simp only [price_apply, bayesianLikelihood_apply, integral_div]; exact div_self h_ne

/-- Bayes' conditional-measure rule in likelihood-product form: for a finite prior `P` and a
measurable event `D` with `P D ≠ 0`, the implied measure of `bayesianLikelihood` for the
indicator likelihood `S.indicator 1` coincides with `ProbabilityTheory.cond P D`. -/
theorem impliedMeasure_bayesianLikelihood_indicator (P : Measure Ω) [IsFiniteMeasure P]
    {D : Set Ω} (hD : MeasurableSet D) (hPD : P D ≠ 0) :
    impliedMeasure P (bayesianLikelihood P (fun x (S : Set Ω) ↦ S.indicator (1 : Ω → ℝ) x) D) =
      ProbabilityTheory.cond P D := by
  have hPD_top : P D ≠ ⊤ := measure_ne_top P D
  have hPD_pos : 0 < P.real D := ENNReal.toReal_pos hPD hPD_top
  have h_int_ind : ∫ ω, D.indicator (1 : Ω → ℝ) ω ∂P = P.real D := integral_indicator_one hD
  rw [impliedMeasure_def, price_bayesianLikelihood P _ D (by rw [h_int_ind]; exact hPD_pos.ne')]
  ext A hA
  rw [withDensity_apply _ hA, ProbabilityTheory.cond_apply hD P A]
  have h_fn : (fun x ↦ ENNReal.ofReal
      (bayesianLikelihood P (fun x (S : Set Ω) ↦ S.indicator (1 : Ω → ℝ) x) D x / 1)) =
      D.indicator (fun _ ↦ (P D)⁻¹) := by
    ext x; simp only [bayesianLikelihood_apply, div_one, h_int_ind]
    by_cases hx : x ∈ D
    · simp only [Set.indicator_of_mem hx, Pi.one_apply, one_div]
      rw [ENNReal.ofReal_inv_of_pos hPD_pos, measureReal_def, ENNReal.ofReal_toReal hPD_top]
    · simp [hx]
  rw [h_fn, lintegral_indicator hD, Measure.restrict_restrict hD, lintegral_const,
    Measure.restrict_apply_univ, Set.inter_comm]

/-- Jeffrey's likelihood averaging normalized Bayesian likelihoods over observation law `P_obs`. -/
noncomputable def jeffreyLikelihood {Υ : Type*} [MeasurableSpace Υ]
    (P : Measure Ω) (L : Ω → Υ → ℝ) (P_obs : Measure Υ) (x : Ω) : ℝ :=
  ∫ y, bayesianLikelihood P L y x ∂P_obs

theorem jeffreyLikelihood_def {Υ : Type*} [MeasurableSpace Υ]
    (P : Measure Ω) (L : Ω → Υ → ℝ) (P_obs : Measure Υ) :
    jeffreyLikelihood P L P_obs = fun x ↦ ∫ y, bayesianLikelihood P L y x ∂P_obs := rfl

@[simp, grind =]
theorem jeffreyLikelihood_apply {Υ : Type*} [MeasurableSpace Υ]
    (P : Measure Ω) (L : Ω → Υ → ℝ) (P_obs : Measure Υ) (x : Ω) :
    jeffreyLikelihood P L P_obs x = ∫ y, bayesianLikelihood P L y x ∂P_obs := rfl

/-- Under an ideal point-mass observation `Measure.dirac d`, Jeffrey's likelihood reduces to
`bayesianLikelihood P L d`. -/
theorem jeffreyLikelihood_dirac {Υ : Type*} [MeasurableSpace Υ] [MeasurableSingletonClass Υ]
    (P : Measure Ω) (L : Ω → Υ → ℝ) (d : Υ) (x : Ω) :
    jeffreyLikelihood P L (Measure.dirac d) x = bayesianLikelihood P L d x :=
  integral_dirac _ d

/-- Unit price of `jeffreyLikelihood P L P_obs` under `P` via Fubini's theorem when `P_obs` is a
probability measure. -/
theorem price_jeffreyLikelihood {Υ : Type*} [MeasurableSpace Υ]
    (P : Measure Ω) [SFinite P] (L : Ω → Υ → ℝ) (P_obs : Measure Υ) [IsProbabilityMeasure P_obs]
    (h_int : Integrable (Function.uncurry fun x y ↦ bayesianLikelihood P L y x) (P.prod P_obs))
    (h_ne : ∀ᵐ y ∂P_obs, ∫ ω, L ω y ∂P ≠ 0) :
    price P (jeffreyLikelihood P L P_obs) = 1 := by
  simp only [price_apply, jeffreyLikelihood_apply]; rw [integral_integral_swap h_int]
  have h_ae : (fun y ↦ ∫ x, bayesianLikelihood P L y x ∂P) =ᵐ[P_obs] fun _ ↦ (1 : ℝ) :=
    h_ne.mono fun y hy ↦ price_bayesianLikelihood P L y hy
  rw [integral_congr_ae h_ae]; simp

/-- Jeffrey's posterior product theorem: mixing the Bayesian posteriors
`impliedMeasure P (bayesianLikelihood P L y)` against an observation probability distribution
`P_obs` via `Measure.bind` equals `impliedMeasure P (jeffreyLikelihood P L P_obs)`. -/
theorem bind_impliedMeasure_bayesianLikelihood_eq {Υ : Type*} [MeasurableSpace Υ]
    (P : Measure Ω) [SFinite P] (L : Ω → Υ → ℝ) (P_obs : Measure Υ) [IsProbabilityMeasure P_obs]
    (h_nn : ∀ᵐ y ∂P_obs, ∀ᵐ x ∂P, 0 ≤ L x y) (h_pos : ∀ᵐ y ∂P_obs, 0 < ∫ ω, L ω y ∂P)
    (h_int : Integrable (Function.uncurry fun x y ↦ bayesianLikelihood P L y x) (P.prod P_obs)) :
    P_obs.bind (fun y ↦ impliedMeasure P (bayesianLikelihood P L y)) =
      impliedMeasure P (jeffreyLikelihood P L P_obs) := by
  let f : Ω × Υ → ℝ := Function.uncurry fun x y ↦ bayesianLikelihood P L y x
  let g : Ω × Υ → ℝ := h_int.aestronglyMeasurable.mk f
  have hg_meas : Measurable g := h_int.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hfg : f =ᵐ[P.prod P_obs] g := h_int.aestronglyMeasurable.ae_eq_mk
  have hfg_y : ∀ᵐ y ∂P_obs, ∀ᵐ x ∂P, f (x, y) = g (x, y) :=
    Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae_eq_comp hfg)
  have hfg_x : ∀ᵐ x ∂P, ∀ᵐ y ∂P_obs, f (x, y) = g (x, y) := Measure.ae_ae_of_ae_prod hfg
  have hg_nn_x : ∀ᵐ x ∂P, ∀ᵐ y ∂P_obs, 0 ≤ g (x, y) := by
    rw [Measure.ae_ae_comm (p := fun x y ↦ 0 ≤ g (x, y)) (measurableSet_Ici.preimage hg_meas)]
    filter_upwards [h_nn, h_pos, hfg_y] with y hy_nn hy_pos hy_fg
    exact (hy_nn.and hy_fg).mono fun x ⟨hx_nn, hx_fg⟩ ↦ hx_fg ▸ div_nonneg hx_nn hy_pos.le
  have hf_nn_x : ∀ᵐ x ∂P, ∀ᵐ y ∂P_obs, 0 ≤ f (x, y) :=
    (hg_nn_x.and hfg_x).mono fun x ⟨hx_nn, hx_fg⟩ ↦
      (hx_nn.and hx_fg).mono fun y ⟨hy_nn, hy_fg⟩ ↦ hy_fg.symm ▸ hy_nn
  let κ : Υ → Measure Ω := fun y ↦ P.withDensity (fun x ↦ ENNReal.ofReal (g (x, y)))
  have hκ_meas : Measurable κ := Measure.measurable_of_measurable_coe _ fun s hs ↦ by
    simp_rw [κ, withDensity_apply _ hs]
    exact Measurable.lintegral_prod_left (f := fun x y ↦ ENNReal.ofReal (g (x, y)))
      hg_meas.ennreal_ofReal
  have hκ_ae : (fun y ↦ impliedMeasure P (bayesianLikelihood P L y)) =ᵐ[P_obs] κ := by
    filter_upwards [h_pos, hfg_y] with y hy_pos hy_fg
    rw [impliedMeasure_def, price_bayesianLikelihood P L y hy_pos.ne']
    exact withDensity_congr_ae (hy_fg.mono fun x hx ↦ by
      simp only [div_one]; exact congrArg ENNReal.ofReal hx)
  rw [Measure.bind_congr_right hκ_ae, impliedMeasure_def,
    price_jeffreyLikelihood P L P_obs h_int (h_pos.mono fun _ h ↦ h.ne')]
  ext s hs
  rw [Measure.bind_apply hs hκ_meas.aemeasurable, withDensity_apply _ hs]
  simp_rw [κ, withDensity_apply _ hs]
  rw [← lintegral_lintegral_swap (μ := P.restrict s) (ν := P_obs)
    (f := fun x y ↦ ENNReal.ofReal (g (x, y))) hg_meas.ennreal_ofReal.aemeasurable]
  refine lintegral_congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [h_int.prod_right_ae, hf_nn_x, hfg_x] with x hx_int hx_nn hx_fg
  simp only [jeffreyLikelihood_apply, div_one]
  change (∫⁻ y, ENNReal.ofReal (g (x, y)) ∂P_obs) = ENNReal.ofReal (∫ y, f (x, y) ∂P_obs)
  rw [ofReal_integral_eq_lintegral_ofReal hx_int hx_nn]
  exact lintegral_congr_ae (hx_fg.mono fun y hy ↦ congrArg ENNReal.ofReal hy.symm)

/-- Canonical entropic likelihood identity: for any prior `P`, observable `g`, and multiplier `c`,
`impliedMeasure P (fun x ↦ Real.exp (c * g x))` equals `P.tilted (fun x ↦ c * g x)`. -/
theorem impliedMeasure_exp_mul_eq_tilted (P : Measure Ω) {g : Ω → ℝ} {c : ℝ} :
    impliedMeasure P (fun x ↦ Real.exp (c * g x)) = P.tilted (fun x ↦ c * g x) :=
  rfl

/-- Entropic inference optimality: among all probability measures `q ≪ P` matching the tilted
expectation of `g`, the exponential tilting `P.tilted (fun x ↦ c * g x)` satisfies Csiszár's
Pythagorean identity and minimizes Kullback–Leibler divergence to `P`. -/
theorem klDiv_tilted_le_of_integral_eq (P q : Measure Ω)
    [IsProbabilityMeasure P] [IsProbabilityMeasure q] (hqP : q ≪ P) {g : Ω → ℝ} {c : ℝ}
    (hgq : Integrable g q) (hg_tilted : Integrable g (P.tilted fun x ↦ c * g x))
    (h_exp : Integrable (fun x ↦ Real.exp (c * g x)) P)
    (h_eq : ∫ x, g x ∂q = ∫ x, g x ∂(P.tilted fun x ↦ c * g x)) :
    klDiv q P = klDiv q (P.tilted fun x ↦ c * g x) + klDiv (P.tilted fun x ↦ c * g x) P ∧
      klDiv (P.tilted fun x ↦ c * g x) P ≤ klDiv q P := by
  set π := P.tilted fun x ↦ c * g x
  have hπ_prob : IsProbabilityMeasure π := isProbabilityMeasure_tilted h_exp
  have hqπ : q ≪ π := hqP.trans (absolutelyContinuous_tilted h_exp)
  have hπP : π ≪ P := tilted_absolutelyContinuous P _
  have h_llr : llr π P =ᵐ[P] fun x ↦ c * g x - Real.log (∫ z, Real.exp (c * g z) ∂P) :=
    log_rnDeriv_tilted_left_self h_exp
  have h_int_q : Integrable (llr π P) q :=
    (integrable_congr (hqP.ae_eq h_llr)).mpr ((hgq.const_mul c).sub (integrable_const _))
  have h_int_π : Integrable (llr π P) π :=
    (integrable_congr (hπP.ae_eq h_llr)).mpr ((hg_tilted.const_mul c).sub (integrable_const _))
  have h_int_eq : ∫ x, llr π P x ∂q = ∫ x, llr π P x ∂π := by
    rw [integral_congr_ae (hqP.ae_eq h_llr), integral_congr_ae (hπP.ae_eq h_llr),
      integral_sub (hgq.const_mul c) (integrable_const _),
      integral_sub (hg_tilted.const_mul c) (integrable_const _),
      integral_const_mul, integral_const_mul, h_eq]; simp
  have h_pyth := TauCeti.klDiv_eq_klDiv_add_klDiv hqπ hπP h_int_q h_int_π h_int_eq
  exact ⟨h_pyth, h_pyth ▸ le_add_self⟩

/-- Uniqueness of the entropic inference posterior: among probability measures `q ≪ P` matching
the tilted expectation of `g`, `klDiv q P = klDiv (P.tilted fun x ↦ c * g x) P` implies
`q = P.tilted fun x ↦ c * g x`. -/
theorem eq_tilted_of_klDiv_eq_of_integral_eq (P q : Measure Ω)
    [IsProbabilityMeasure P] [IsProbabilityMeasure q] (hqP : q ≪ P) {g : Ω → ℝ} {c : ℝ}
    (hgq : Integrable g q) (hg_tilted : Integrable g (P.tilted fun x ↦ c * g x))
    (h_exp : Integrable (fun x ↦ Real.exp (c * g x)) P)
    (h_eq : ∫ x, g x ∂q = ∫ x, g x ∂(P.tilted fun x ↦ c * g x))
    (h_kl : klDiv q P = klDiv (P.tilted fun x ↦ c * g x) P) :
    q = P.tilted fun x ↦ c * g x := by
  set π := P.tilted fun x ↦ c * g x
  have hπ_prob : IsProbabilityMeasure π := isProbabilityMeasure_tilted h_exp
  have hπP : π ≪ P := tilted_absolutelyContinuous P _
  have h_llr : llr π P =ᵐ[P] fun x ↦ c * g x - Real.log (∫ z, Real.exp (c * g z) ∂P) :=
    log_rnDeriv_tilted_left_self h_exp
  have h_int_π : Integrable (llr π P) π :=
    (integrable_congr (hπP.ae_eq h_llr)).mpr ((hg_tilted.const_mul c).sub (integrable_const _))
  have h_pyth := (klDiv_tilted_le_of_integral_eq P q hqP hgq hg_tilted h_exp h_eq).1
  have h_add : klDiv q π + klDiv π P = 0 + klDiv π P := by rw [← h_pyth, zero_add, h_kl]
  exact klDiv_eq_zero_iff.mp ((ENNReal.add_left_inj (klDiv_ne_top hπP h_int_π)).mp h_add)

section

open scoped Function

private lemma cond_eq_withDensity_indicator (P : Measure Ω) {D : Set Ω}
    (hD : MeasurableSet D) :
    ProbabilityTheory.cond P D = P.withDensity (D.indicator fun _ ↦ (P D)⁻¹) := by
  rw [withDensity_indicator hD, withDensity_const]
  rfl

private lemma llr_cond_eq_indicator (P : Measure Ω) [SigmaFinite P] {D : Set Ω}
    (hD : MeasurableSet D) :
    llr (ProbabilityTheory.cond P D) P =ᵐ[P] D.indicator (fun _ ↦ -Real.log (P.real D)) := by
  have h_rn : (ProbabilityTheory.cond P D).rnDeriv P =ᵐ[P] D.indicator (fun _ ↦ (P D)⁻¹) := by
    rw [cond_eq_withDensity_indicator P hD]
    exact Measure.rnDeriv_withDensity P (measurable_const.indicator hD)
  filter_upwards [h_rn] with x hx
  rw [llr_def]
  dsimp only
  rw [hx]
  by_cases hxD : x ∈ D
  · simp only [Set.indicator_of_mem hxD, ENNReal.toReal_inv, ← measureReal_def, Real.log_inv]
  · simp [hxD]

private lemma integrable_finset_sum' {ι : Type*} (s : Finset ι) {μ : Measure Ω} {f : ι → Ω → ℝ}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hfa : Integrable (f a) μ := hf a (Finset.mem_insert_self a s)
    have hfs : Integrable (fun x ↦ ∑ i ∈ s, f i x) μ :=
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simpa [Finset.sum_insert ha, Pi.add_def] using hfa.add hfs

private lemma integral_finset_sum' {ι : Type*} (s : Finset ι) {μ : Measure Ω} {f : ι → Ω → ℝ}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, ∑ i ∈ s, f i x ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hfa : Integrable (f a) μ := hf a (Finset.mem_insert_self a s)
    have hfs : Integrable (fun x ↦ ∑ i ∈ s, f i x) μ :=
      integrable_finset_sum' s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert ha]
    rw [integral_add hfa hfs, ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma lintegral_finset_sum' {ι : Type*} (s : Finset ι) {μ : Measure Ω}
    {f : ι → Ω → ℝ≥0∞} (hf : ∀ i ∈ s, Measurable (f i)) :
    ∫⁻ x, ∑ i ∈ s, f i x ∂μ = ∑ i ∈ s, ∫⁻ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hfa : Measurable (f a) := hf a (Finset.mem_insert_self a s)
    simp_rw [Finset.sum_insert ha]
    rw [lintegral_add_left hfa, ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma measure_finset_sum_apply {ι : Type*} (s : Finset ι) (ν : ι → Measure Ω)
    (A : Set Ω) :
    (∑ i ∈ s, ν i) A = ∑ i ∈ s, ν i A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- Any measure `q ≪ P` assigning zero mass to `Dᶜ` is absolutely continuous with respect to
the conditional measure `ProbabilityTheory.cond P D`. -/
theorem absolutelyContinuous_cond_of_compl_null (P q : Measure Ω) [IsFiniteMeasure P]
    (hqP : q ≪ P) {D : Set Ω} (hD : MeasurableSet D) (hqD : q Dᶜ = 0) :
    q ≪ ProbabilityTheory.cond P D := by
  refine Measure.AbsolutelyContinuous.mk fun A _ hA ↦ ?_
  rw [ProbabilityTheory.cond_apply hD P A] at hA
  have hP_inv_ne : (P D)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr (measure_ne_top P D)
  have hPDA : P (D ∩ A) = 0 := (mul_eq_zero.mp hA).resolve_left hP_inv_ne
  have hqDA : q (D ∩ A) = 0 := hqP hPDA
  have h_sub : A ⊆ (D ∩ A) ∪ Dᶜ := fun x hx ↦ by
    by_cases hxD : x ∈ D
    · exact Or.inl ⟨hxD, hx⟩
    · exact Or.inr hxD
  exact measure_mono_null h_sub (measure_union_null hqDA hqD)

/-- Kullback–Leibler divergence from the conditional measure `ProbabilityTheory.cond P D` to a
probability prior `P` equals `ENNReal.ofReal (-Real.log (P.real D))`. -/
theorem klDiv_cond_eq (P : Measure Ω) [IsProbabilityMeasure P] {D : Set Ω}
    (hD : MeasurableSet D) (hPD : P D ≠ 0) :
    klDiv (ProbabilityTheory.cond P D) P = ENNReal.ofReal (-Real.log (P.real D)) := by
  have : IsProbabilityMeasure (ProbabilityTheory.cond P D) :=
    ProbabilityTheory.cond_isProbabilityMeasure hPD
  have h_ac : ProbabilityTheory.cond P D ≪ P := ProbabilityTheory.cond_absolutelyContinuous
  have h_llr : llr (ProbabilityTheory.cond P D) P =ᵐ[ProbabilityTheory.cond P D]
      fun _ ↦ -Real.log (P.real D) := by
    filter_upwards [h_ac.ae_eq (llr_cond_eq_indicator P hD),
      ProbabilityTheory.ae_cond_mem hD] with x hx hxD
    simpa [hxD] using hx
  have h_int : Integrable (llr (ProbabilityTheory.cond P D) P) (ProbabilityTheory.cond P D) :=
    (integrable_const _).congr h_llr.symm
  rw [klDiv_of_ac_of_integrable h_ac h_int, integral_congr_ae h_llr, integral_const,
    probReal_univ, probReal_univ, one_smul, add_sub_cancel_right]

/-- Csiszár's Pythagorean identity for Bayesian conditionalization: for any probability measure
`q ≪ P` supported on `D` (`q Dᶜ = 0`), `klDiv q P` decomposes as
`klDiv q (ProbabilityTheory.cond P D) + klDiv (ProbabilityTheory.cond P D) P`. -/
theorem klDiv_cond_eq_add (P q : Measure Ω) [IsProbabilityMeasure P] [IsProbabilityMeasure q]
    (hqP : q ≪ P) {D : Set Ω} (hD : MeasurableSet D) (hPD : P D ≠ 0) (hqD : q Dᶜ = 0) :
    klDiv q P =
      klDiv q (ProbabilityTheory.cond P D) + klDiv (ProbabilityTheory.cond P D) P := by
  set P_star := ProbabilityTheory.cond P D
  have : IsProbabilityMeasure P_star := ProbabilityTheory.cond_isProbabilityMeasure hPD
  have hq_star : q ≪ P_star := absolutelyContinuous_cond_of_compl_null P q hqP hD hqD
  have hstar_P : P_star ≪ P := ProbabilityTheory.cond_absolutelyContinuous
  have hq_mem : ∀ᵐ x ∂q, x ∈ D := ae_iff.mpr hqD
  have h_llr_q : llr P_star P =ᵐ[q] fun _ ↦ -Real.log (P.real D) := by
    filter_upwards [hqP.ae_eq (llr_cond_eq_indicator P hD), hq_mem] with x hx hxD
    simpa [hxD] using hx
  have h_llr_star : llr P_star P =ᵐ[P_star] fun _ ↦ -Real.log (P.real D) := by
    filter_upwards [hstar_P.ae_eq (llr_cond_eq_indicator P hD),
      ProbabilityTheory.ae_cond_mem hD] with x hx hxD
    simpa [hxD] using hx
  have h_int_q : Integrable (llr P_star P) q := (integrable_const _).congr h_llr_q.symm
  have h_int_star : Integrable (llr P_star P) P_star := (integrable_const _).congr h_llr_star.symm
  have h_eq : ∫ x, llr P_star P x ∂q = ∫ x, llr P_star P x ∂P_star := by
    rw [integral_congr_ae h_llr_q, integral_congr_ae h_llr_star, integral_const, integral_const,
      probReal_univ, probReal_univ]
  exact TauCeti.klDiv_eq_klDiv_add_klDiv hq_star hstar_P h_int_q h_int_star h_eq

/-- Minimum-KL optimality of Bayesian conditionalization: among all probability measures `q ≪ P`
with `q Dᶜ = 0`, `ProbabilityTheory.cond P D` minimizes `klDiv · P`. -/
theorem klDiv_cond_le (P q : Measure Ω) [IsProbabilityMeasure P] [IsProbabilityMeasure q]
    (hqP : q ≪ P) {D : Set Ω} (hD : MeasurableSet D) (hPD : P D ≠ 0) (hqD : q Dᶜ = 0) :
    klDiv (ProbabilityTheory.cond P D) P ≤ klDiv q P := by
  rw [klDiv_cond_eq_add P q hqP hD hPD hqD]
  exact le_add_self

/-- Uniqueness of the Bayesian conditionalization minimum-KL posterior: if `q ≪ P` is a
probability measure with `q Dᶜ = 0` and `klDiv q P = klDiv (ProbabilityTheory.cond P D) P`,
then `q = ProbabilityTheory.cond P D`. -/
theorem eq_cond_of_klDiv_eq (P q : Measure Ω) [IsProbabilityMeasure P] [IsProbabilityMeasure q]
    (hqP : q ≪ P) {D : Set Ω} (hD : MeasurableSet D) (hPD : P D ≠ 0) (hqD : q Dᶜ = 0)
    (h_kl : klDiv q P = klDiv (ProbabilityTheory.cond P D) P) :
    q = ProbabilityTheory.cond P D := by
  set P_star := ProbabilityTheory.cond P D
  have : IsProbabilityMeasure P_star := ProbabilityTheory.cond_isProbabilityMeasure hPD
  have h_ne_top : klDiv P_star P ≠ ⊤ := by
    rw [klDiv_cond_eq P hD hPD]
    exact ENNReal.ofReal_ne_top
  have h_pyth := klDiv_cond_eq_add P q hqP hD hPD hqD
  have h_add : klDiv q P_star + klDiv P_star P = 0 + klDiv P_star P := by
    rw [← h_pyth, zero_add, h_kl]
  exact klDiv_eq_zero_iff.mp ((ENNReal.add_left_inj h_ne_top).mp h_add)

/-- Minimum-KL Pythagorean identity and optimality for the implied measure of the indicator
Bayesian likelihood `bayesianLikelihood P (fun x S ↦ S.indicator 1 x) D`. -/
theorem klDiv_bayesianLikelihood_indicator_le (P q : Measure Ω)
    [IsProbabilityMeasure P] [IsProbabilityMeasure q] (hqP : q ≪ P)
    {D : Set Ω} (hD : MeasurableSet D) (hPD : P D ≠ 0) (hqD : q Dᶜ = 0) :
    klDiv q P = klDiv q (impliedMeasure P (bayesianLikelihood P
        (fun x (S : Set Ω) ↦ S.indicator (1 : Ω → ℝ) x) D)) +
        klDiv (impliedMeasure P (bayesianLikelihood P
          (fun x (S : Set Ω) ↦ S.indicator (1 : Ω → ℝ) x) D)) P ∧
      klDiv (impliedMeasure P (bayesianLikelihood P
        (fun x (S : Set Ω) ↦ S.indicator (1 : Ω → ℝ) x) D)) P ≤ klDiv q P := by
  rw [impliedMeasure_bayesianLikelihood_indicator P hD hPD]
  exact ⟨klDiv_cond_eq_add P q hqP hD hPD hqD, klDiv_cond_le P q hqP hD hPD hqD⟩

/-- Uniqueness of the Bayesian likelihood-product posterior under KL minimization. -/
theorem eq_bayesianLikelihood_indicator_of_klDiv_eq (P q : Measure Ω)
    [IsProbabilityMeasure P] [IsProbabilityMeasure q] (hqP : q ≪ P)
    {D : Set Ω} (hD : MeasurableSet D) (hPD : P D ≠ 0) (hqD : q Dᶜ = 0)
    (h_kl : klDiv q P = klDiv (impliedMeasure P (bayesianLikelihood P
      (fun x (S : Set Ω) ↦ S.indicator (1 : Ω → ℝ) x) D)) P) :
    q = impliedMeasure P (bayesianLikelihood P
      (fun x (S : Set Ω) ↦ S.indicator (1 : Ω → ℝ) x) D) := by
  rw [impliedMeasure_bayesianLikelihood_indicator P hD hPD] at h_kl ⊢
  exact eq_cond_of_klDiv_eq P q hqP hD hPD hqD h_kl

/-- Likelihood payoff for Jeffrey's rule on a finite measurable partition `E` with target
probabilities `w`: `∑ i, (E i).indicator (fun _ ↦ w i / P.real (E i))`. -/
noncomputable def jeffreyPartitionLikelihood {ι : Type*} [Fintype ι] (P : Measure Ω)
    (E : ι → Set Ω) (w : ι → ℝ) (x : Ω) : ℝ :=
  ∑ i, (E i).indicator (fun _ ↦ w i / P.real (E i)) x

theorem jeffreyPartitionLikelihood_def {ι : Type*} [Fintype ι] (P : Measure Ω)
    (E : ι → Set Ω) (w : ι → ℝ) :
    jeffreyPartitionLikelihood P E w =
      fun x ↦ ∑ i, (E i).indicator (fun _ ↦ w i / P.real (E i)) x := rfl

@[simp, grind =]
theorem jeffreyPartitionLikelihood_apply {ι : Type*} [Fintype ι] (P : Measure Ω)
    (E : ι → Set Ω) (w : ι → ℝ) (x : Ω) :
    jeffreyPartitionLikelihood P E w x =
      ∑ i, (E i).indicator (fun _ ↦ w i / P.real (E i)) x := rfl

/-- Unit price of `jeffreyPartitionLikelihood P E w` under `P` when each `E i` is measurable with
`P (E i) ≠ 0` and `∑ i, w i = 1`. -/
theorem price_jeffreyPartitionLikelihood {ι : Type*} [Fintype ι] (P : Measure Ω)
    [IsFiniteMeasure P] (E : ι → Set Ω) (hE_meas : ∀ i, MeasurableSet (E i))
    (hPE : ∀ i, P (E i) ≠ 0) (w : ι → ℝ) (hw_sum : ∑ i, w i = 1) :
    price P (jeffreyPartitionLikelihood P E w) = 1 := by
  simp only [price_apply, jeffreyPartitionLikelihood_apply]
  rw [integral_finset_sum' Finset.univ fun i _ ↦ (integrable_const _).indicator (hE_meas i)]
  have h_term : ∀ i : ι,
      ∫ x, (E i).indicator (fun _ ↦ w i / P.real (E i)) x ∂P = w i := fun i ↦ by
    have hPE_pos : 0 < P.real (E i) := ENNReal.toReal_pos (hPE i) (measure_ne_top P (E i))
    rw [integral_indicator_const _ (hE_meas i), smul_eq_mul, mul_div_cancel₀ _ hPE_pos.ne']
  simp_rw [h_term]
  exact hw_sum

/-- Jeffrey's partition updating rule in likelihood-product form: the implied measure of
`jeffreyPartitionLikelihood P E w` equals the `w`-weighted mixture of conditional measures
`∑ i, ENNReal.ofReal (w i) • ProbabilityTheory.cond P (E i)`. -/
theorem impliedMeasure_jeffreyPartitionLikelihood_eq_sum {ι : Type*} [Fintype ι]
    (P : Measure Ω) [IsFiniteMeasure P] (E : ι → Set Ω) (hE_meas : ∀ i, MeasurableSet (E i))
    (hPE : ∀ i, P (E i) ≠ 0) (w : ι → ℝ) (hw_nn : ∀ i, 0 ≤ w i) (hw_sum : ∑ i, w i = 1) :
    impliedMeasure P (jeffreyPartitionLikelihood P E w) =
      ∑ i, ENNReal.ofReal (w i) • ProbabilityTheory.cond P (E i) := by
  rw [impliedMeasure_def, price_jeffreyPartitionLikelihood P E hE_meas hPE w hw_sum]
  ext A hA
  rw [withDensity_apply _ hA, measure_finset_sum_apply Finset.univ _ A]
  simp only [div_one, jeffreyPartitionLikelihood_apply]
  have h_fn : (fun x ↦ ENNReal.ofReal (∑ i, (E i).indicator (fun _ ↦ w i / P.real (E i)) x)) =
      fun x ↦ ∑ i, (E i).indicator (fun _ ↦ ENNReal.ofReal (w i / P.real (E i))) x := by
    ext x
    rw [ENNReal.ofReal_sum_of_nonneg fun i _ ↦
      Set.indicator_nonneg (fun _ _ ↦ div_nonneg (hw_nn i) measureReal_nonneg) _]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hx : x ∈ E i <;> simp [hx]
  rw [h_fn, lintegral_finset_sum' Finset.univ fun i _ ↦ measurable_const.indicator (hE_meas i)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hPE_pos : 0 < P.real (E i) := ENNReal.toReal_pos (hPE i) (measure_ne_top P (E i))
  rw [lintegral_indicator (hE_meas i), Measure.restrict_restrict (hE_meas i), lintegral_const,
    Measure.restrict_apply_univ, smul_apply, smul_eq_mul,
    ProbabilityTheory.cond_apply (hE_meas i) P A, Set.inter_comm (E i) A, div_eq_mul_inv,
    ENNReal.ofReal_mul (hw_nn i), ENNReal.ofReal_inv_of_pos hPE_pos, measureReal_def,
    ENNReal.ofReal_toReal (measure_ne_top P (E i)), mul_assoc]

/-- Under nonnegative partition weights summing to `1`, the implied measure of
`jeffreyPartitionLikelihood P E w` is a probability measure. -/
theorem isProbabilityMeasure_jeffreyPartition {ι : Type*} [Fintype ι] (P : Measure Ω)
    [IsFiniteMeasure P] (E : ι → Set Ω) (hE_meas : ∀ i, MeasurableSet (E i))
    (hPE : ∀ i, P (E i) ≠ 0) (w : ι → ℝ) (hw_nn : ∀ i, 0 ≤ w i) (hw_sum : ∑ i, w i = 1) :
    IsProbabilityMeasure (impliedMeasure P (jeffreyPartitionLikelihood P E w)) :=
  isProbabilityMeasure_impliedMeasure P
    (ae_of_all _ fun _ ↦ Finset.sum_nonneg fun i _ ↦
      Set.indicator_nonneg (fun _ _ ↦ div_nonneg (hw_nn i) measureReal_nonneg) _)
    (by rw [price_jeffreyPartitionLikelihood P E hE_meas hPE w hw_sum]; exact zero_lt_one)

private lemma impliedMeasure_jeffreyPartitionLikelihood_real {ι : Type*} [Fintype ι]
    (P : Measure Ω) [IsFiniteMeasure P] (E : ι → Set Ω) (hE_meas : ∀ i, MeasurableSet (E i))
    (hE_disj : Pairwise (Disjoint on E)) (hPE : ∀ i, P (E i) ≠ 0) (w : ι → ℝ)
    (hw_nn : ∀ i, 0 ≤ w i) (hw_sum : ∑ i, w i = 1) (i : ι) :
    (impliedMeasure P (jeffreyPartitionLikelihood P E w)).real (E i) = w i := by
  rw [measureReal_def,
    impliedMeasure_jeffreyPartitionLikelihood_eq_sum P E hE_meas hPE w hw_nn hw_sum,
    measure_finset_sum_apply Finset.univ _ (E i), Finset.sum_eq_single i]
  · rw [smul_apply, smul_eq_mul,
      ProbabilityTheory.cond_apply_self (hPE i) (measure_ne_top P (E i)), mul_one,
      ENNReal.toReal_ofReal (hw_nn i)]
  · intro j _ hji
    rw [smul_apply, smul_eq_mul, ProbabilityTheory.cond_apply (hE_meas j) P (E i),
      (hE_disj hji).inter_eq, measure_empty, mul_zero, mul_zero]
  · intro hni
    exact absurd (Finset.mem_univ i) hni

private lemma llr_jeffreyPartition_eq_sum {ι : Type*} [Fintype ι] (P : Measure Ω)
    [IsFiniteMeasure P] (E : ι → Set Ω) (hE_meas : ∀ i, MeasurableSet (E i))
    (hE_disj : Pairwise (Disjoint on E)) (hE_univ : (⋃ i, E i) = Set.univ)
    (hPE : ∀ i, P (E i) ≠ 0) (w : ι → ℝ) (hw_nn : ∀ i, 0 ≤ w i) (hw_sum : ∑ i, w i = 1) :
    llr (impliedMeasure P (jeffreyPartitionLikelihood P E w)) P =ᵐ[P]
      fun x ↦ ∑ i, (E i).indicator (fun _ ↦ Real.log (w i / P.real (E i))) x := by
  have h_meas : Measurable (jeffreyPartitionLikelihood P E w) :=
    Finset.measurable_fun_sum _ fun i _ ↦ measurable_const.indicator (hE_meas i)
  have h_price := price_jeffreyPartitionLikelihood P E hE_meas hPE w hw_sum
  filter_upwards [rnDeriv_impliedMeasure P h_meas.aemeasurable] with x hx
  have h_nn : 0 ≤ jeffreyPartitionLikelihood P E w x := Finset.sum_nonneg fun i _ ↦
    Set.indicator_nonneg (fun _ _ ↦ div_nonneg (hw_nn i) measureReal_nonneg) _
  rw [llr_def]
  dsimp only
  rw [hx, h_price, div_one, ENNReal.toReal_ofReal h_nn]
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hE_univ.symm ▸ Set.mem_univ x)
  have h_disj : ∀ j ∈ Finset.univ, j ≠ i → x ∉ E j :=
    fun j _ hji hxj ↦ Set.disjoint_left.mp (hE_disj hji) hxj hi
  have h1 : jeffreyPartitionLikelihood P E w x = w i / P.real (E i) := by
    rw [jeffreyPartitionLikelihood_apply,
      Finset.sum_eq_single i (fun j hj hji ↦ Set.indicator_of_notMem (h_disj j hj hji) _)
        (fun hni ↦ absurd (Finset.mem_univ i) hni), Set.indicator_of_mem hi]
  have h2 : (∑ j, (E j).indicator (fun _ ↦ Real.log (w j / P.real (E j))) x) =
      Real.log (w i / P.real (E i)) := by
    rw [Finset.sum_eq_single i (fun j hj hji ↦ Set.indicator_of_notMem (h_disj j hj hji) _)
        (fun hni ↦ absurd (Finset.mem_univ i) hni), Set.indicator_of_mem hi]
  rw [h1, h2]

private lemma integrable_and_integral_llr_jeffreyPartition {ι : Type*} [Fintype ι]
    (P m : Measure Ω) [IsFiniteMeasure P] [IsFiniteMeasure m] (hmP : m ≪ P)
    (E : ι → Set Ω) (hE_meas : ∀ i, MeasurableSet (E i))
    (hE_disj : Pairwise (Disjoint on E)) (hE_univ : (⋃ i, E i) = Set.univ)
    (hPE : ∀ i, P (E i) ≠ 0) (w : ι → ℝ) (hw_nn : ∀ i, 0 ≤ w i) (hw_sum : ∑ i, w i = 1)
    (hm_marg : ∀ i, m.real (E i) = w i) :
    Integrable (llr (impliedMeasure P (jeffreyPartitionLikelihood P E w)) P) m ∧
      ∫ x, llr (impliedMeasure P (jeffreyPartitionLikelihood P E w)) P x ∂m =
        ∑ i, w i * Real.log (w i / P.real (E i)) := by
  let g : Ω → ℝ := fun x ↦ ∑ i, (E i).indicator (fun _ ↦ Real.log (w i / P.real (E i))) x
  have hg_term : ∀ i ∈ (Finset.univ : Finset ι),
      Integrable ((E i).indicator fun _ ↦ Real.log (w i / P.real (E i))) m :=
    fun i _ ↦ (integrable_const _).indicator (hE_meas i)
  have hg_int : Integrable g m := integrable_finset_sum' Finset.univ hg_term
  have h_ae : llr (impliedMeasure P (jeffreyPartitionLikelihood P E w)) P =ᵐ[m] g :=
    hmP.ae_eq (llr_jeffreyPartition_eq_sum P E hE_meas hE_disj hE_univ hPE w hw_nn hw_sum)
  refine ⟨hg_int.congr h_ae.symm, ?_⟩
  rw [integral_congr_ae h_ae, integral_finset_sum' Finset.univ hg_term]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_indicator_const _ (hE_meas i), smul_eq_mul, hm_marg i]

/-- Any probability measure `q ≪ P` matching the partition marginals `∀ i, q.real (E i) = w i` is
absolutely continuous with respect to Jeffrey's posterior
`impliedMeasure P (jeffreyPartitionLikelihood P E w)`. -/
theorem absolutelyContinuous_jeffreyPartition (P q : Measure Ω) [IsFiniteMeasure P]
    [IsProbabilityMeasure q] (hqP : q ≪ P) {ι : Type*} [Fintype ι] (E : ι → Set Ω)
    (hE_meas : ∀ i, MeasurableSet (E i)) (hE_univ : (⋃ i, E i) = Set.univ)
    (hPE : ∀ i, P (E i) ≠ 0) (w : ι → ℝ) (hw_nn : ∀ i, 0 ≤ w i) (hw_sum : ∑ i, w i = 1)
    (hq_marg : ∀ i, q.real (E i) = w i) :
    q ≪ impliedMeasure P (jeffreyPartitionLikelihood P E w) := by
  set P_star := impliedMeasure P (jeffreyPartitionLikelihood P E w)
  refine Measure.AbsolutelyContinuous.mk fun A _ hA ↦ ?_
  have h_sub : A ⊆ ⋃ i, E i ∩ A := fun x hx ↦ by
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hE_univ.symm ▸ Set.mem_univ x)
    exact Set.mem_iUnion.mpr ⟨i, hi, hx⟩
  refine measure_mono_null h_sub (measure_iUnion_null fun i ↦ ?_)
  by_cases hw0 : w i = 0
  · have hqEi : q (E i) = 0 :=
      (measureReal_eq_zero_iff (measure_ne_top q (E i))).mp (by rw [hq_marg i, hw0])
    exact measure_mono_null Set.inter_subset_left hqEi
  · have hw_pos : 0 < w i := lt_of_le_of_ne (hw_nn i) (Ne.symm hw0)
    have hPstar_iA : P_star (E i ∩ A) = 0 :=
      measure_mono_null Set.inter_subset_right hA
    rw [show P_star = ∑ j, ENNReal.ofReal (w j) • ProbabilityTheory.cond P (E j) from
      impliedMeasure_jeffreyPartitionLikelihood_eq_sum P E hE_meas hPE w hw_nn hw_sum,
      measure_finset_sum_apply Finset.univ _ (E i ∩ A)] at hPstar_iA
    have h_term_le :
        (ENNReal.ofReal (w i) • ProbabilityTheory.cond P (E i)) (E i ∩ A) ≤
          ∑ j, (ENNReal.ofReal (w j) • ProbabilityTheory.cond P (E j)) (E i ∩ A) :=
      Finset.single_le_sum
        (f := fun j ↦ (ENNReal.ofReal (w j) • ProbabilityTheory.cond P (E j)) (E i ∩ A))
        (fun _ _ ↦ zero_le) (Finset.mem_univ i)
    have h_term_zero :
        ENNReal.ofReal (w i) * ProbabilityTheory.cond P (E i) (E i ∩ A) = 0 := by
      have h_le0 := le_zero_iff.mp (h_term_le.trans_eq hPstar_iA)
      rwa [smul_apply, smul_eq_mul] at h_le0
    have h_cond_zero : ProbabilityTheory.cond P (E i) (E i ∩ A) = 0 :=
      (mul_eq_zero.mp h_term_zero).resolve_left (ENNReal.ofReal_pos.mpr hw_pos).ne'
    rw [ProbabilityTheory.cond_apply (hE_meas i) P (E i ∩ A), ← Set.inter_assoc,
      Set.inter_self] at h_cond_zero
    have hP_inv_ne : (P (E i))⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr (measure_ne_top P (E i))
    exact hqP ((mul_eq_zero.mp h_cond_zero).resolve_left hP_inv_ne)

/-- Kullback–Leibler divergence from Jeffrey's partition posterior to a probability prior `P`
equals `ENNReal.ofReal (∑ i, w i * Real.log (w i / P.real (E i)))`. -/
theorem klDiv_jeffreyPartition_eq (P : Measure Ω) [IsProbabilityMeasure P]
    {ι : Type*} [Fintype ι] (E : ι → Set Ω) (hE_meas : ∀ i, MeasurableSet (E i))
    (hE_disj : Pairwise (Disjoint on E)) (hE_univ : (⋃ i, E i) = Set.univ)
    (hPE : ∀ i, P (E i) ≠ 0) (w : ι → ℝ) (hw_nn : ∀ i, 0 ≤ w i) (hw_sum : ∑ i, w i = 1) :
    klDiv (impliedMeasure P (jeffreyPartitionLikelihood P E w)) P =
      ENNReal.ofReal (∑ i, w i * Real.log (w i / P.real (E i))) := by
  set P_star := impliedMeasure P (jeffreyPartitionLikelihood P E w)
  have : IsProbabilityMeasure P_star :=
    isProbabilityMeasure_jeffreyPartition P E hE_meas hPE w hw_nn hw_sum
  have hstar_P : P_star ≪ P := impliedMeasure_absolutelyContinuous P _
  have hstar_marg : ∀ i, P_star.real (E i) = w i :=
    impliedMeasure_jeffreyPartitionLikelihood_real P E hE_meas hE_disj hPE w hw_nn hw_sum
  obtain ⟨h_int, h_val⟩ := integrable_and_integral_llr_jeffreyPartition P P_star hstar_P E
    hE_meas hE_disj hE_univ hPE w hw_nn hw_sum hstar_marg
  rw [klDiv_of_ac_of_integrable hstar_P h_int, h_val, probReal_univ, probReal_univ,
    add_sub_cancel_right]

/-- Csiszár's Pythagorean identity for Jeffrey partition conditionalization: for any probability
measure `q ≪ P` matching the partition constraints `∀ i, q.real (E i) = w i`, `klDiv q P`
decomposes as `klDiv q P* + klDiv P* P`, where
`P* = impliedMeasure P (jeffreyPartitionLikelihood P E w)`. -/
theorem klDiv_jeffreyPartition_eq_add (P q : Measure Ω) [IsProbabilityMeasure P]
    [IsProbabilityMeasure q] (hqP : q ≪ P) {ι : Type*} [Fintype ι] (E : ι → Set Ω)
    (hE_meas : ∀ i, MeasurableSet (E i)) (hE_disj : Pairwise (Disjoint on E))
    (hE_univ : (⋃ i, E i) = Set.univ) (hPE : ∀ i, P (E i) ≠ 0) (w : ι → ℝ)
    (hw_nn : ∀ i, 0 ≤ w i) (hw_sum : ∑ i, w i = 1) (hq_marg : ∀ i, q.real (E i) = w i) :
    klDiv q P = klDiv q (impliedMeasure P (jeffreyPartitionLikelihood P E w)) +
      klDiv (impliedMeasure P (jeffreyPartitionLikelihood P E w)) P := by
  set P_star := impliedMeasure P (jeffreyPartitionLikelihood P E w)
  have : IsProbabilityMeasure P_star :=
    isProbabilityMeasure_jeffreyPartition P E hE_meas hPE w hw_nn hw_sum
  have hq_star : q ≪ P_star :=
    absolutelyContinuous_jeffreyPartition P q hqP E hE_meas hE_univ hPE w hw_nn hw_sum hq_marg
  have hstar_P : P_star ≪ P := impliedMeasure_absolutelyContinuous P _
  have hstar_marg : ∀ i, P_star.real (E i) = w i :=
    impliedMeasure_jeffreyPartitionLikelihood_real P E hE_meas hE_disj hPE w hw_nn hw_sum
  obtain ⟨h_int_q, h_val_q⟩ := integrable_and_integral_llr_jeffreyPartition P q hqP E
    hE_meas hE_disj hE_univ hPE w hw_nn hw_sum hq_marg
  obtain ⟨h_int_star, h_val_star⟩ := integrable_and_integral_llr_jeffreyPartition P P_star hstar_P
    E hE_meas hE_disj hE_univ hPE w hw_nn hw_sum hstar_marg
  exact TauCeti.klDiv_eq_klDiv_add_klDiv hq_star hstar_P h_int_q h_int_star
    (h_val_q.trans h_val_star.symm)

/-- Minimum-KL optimality of Jeffrey partition conditionalization: among all probability measures
`q ≪ P` with `∀ i, q.real (E i) = w i`, `impliedMeasure P (jeffreyPartitionLikelihood P E w)`
minimizes `klDiv · P`. -/
theorem klDiv_jeffreyPartition_le (P q : Measure Ω) [IsProbabilityMeasure P]
    [IsProbabilityMeasure q] (hqP : q ≪ P) {ι : Type*} [Fintype ι] (E : ι → Set Ω)
    (hE_meas : ∀ i, MeasurableSet (E i)) (hE_disj : Pairwise (Disjoint on E))
    (hE_univ : (⋃ i, E i) = Set.univ) (hPE : ∀ i, P (E i) ≠ 0) (w : ι → ℝ)
    (hw_nn : ∀ i, 0 ≤ w i) (hw_sum : ∑ i, w i = 1) (hq_marg : ∀ i, q.real (E i) = w i) :
    klDiv (impliedMeasure P (jeffreyPartitionLikelihood P E w)) P ≤ klDiv q P := by
  rw [klDiv_jeffreyPartition_eq_add P q hqP E hE_meas hE_disj hE_univ hPE w hw_nn hw_sum hq_marg]
  exact le_add_self

/-- Uniqueness of Jeffrey's partition conditionalization as the minimum-KL posterior: if `q ≪ P`
is a probability measure matching `∀ i, q.real (E i) = w i` and achieving
`klDiv q P = klDiv (impliedMeasure P (jeffreyPartitionLikelihood P E w)) P`, then
`q = impliedMeasure P (jeffreyPartitionLikelihood P E w)`. -/
theorem eq_jeffreyPartition_of_klDiv_eq (P q : Measure Ω) [IsProbabilityMeasure P]
    [IsProbabilityMeasure q] (hqP : q ≪ P) {ι : Type*} [Fintype ι] (E : ι → Set Ω)
    (hE_meas : ∀ i, MeasurableSet (E i)) (hE_disj : Pairwise (Disjoint on E))
    (hE_univ : (⋃ i, E i) = Set.univ) (hPE : ∀ i, P (E i) ≠ 0) (w : ι → ℝ)
    (hw_nn : ∀ i, 0 ≤ w i) (hw_sum : ∑ i, w i = 1) (hq_marg : ∀ i, q.real (E i) = w i)
    (h_kl : klDiv q P = klDiv (impliedMeasure P (jeffreyPartitionLikelihood P E w)) P) :
    q = impliedMeasure P (jeffreyPartitionLikelihood P E w) := by
  set P_star := impliedMeasure P (jeffreyPartitionLikelihood P E w)
  have : IsProbabilityMeasure P_star :=
    isProbabilityMeasure_jeffreyPartition P E hE_meas hPE w hw_nn hw_sum
  have h_ne_top : klDiv P_star P ≠ ⊤ := by
    rw [klDiv_jeffreyPartition_eq P E hE_meas hE_disj hE_univ hPE w hw_nn hw_sum]
    exact ENNReal.ofReal_ne_top
  have h_pyth :=
    klDiv_jeffreyPartition_eq_add P q hqP E hE_meas hE_disj hE_univ hPE w hw_nn hw_sum hq_marg
  have h_add : klDiv q P_star + klDiv P_star P = 0 + klDiv P_star P := by
    rw [← h_pyth, zero_add, h_kl]
  exact klDiv_eq_zero_iff.mp ((ENNReal.add_left_inj h_ne_top).mp h_add)

end

end InferenceHierarchy

end Papers.arxiv_2206_08753
