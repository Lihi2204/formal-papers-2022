module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yufei Bo, Yiheng Duan, Shuo Shao, Meixia
   Tao, "Learning Based Joint Coding-Modulation for Digital Semantic Communication Systems",
   arXiv:2208.05704 (v1), https://arxiv.org/abs/2208.05704. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_05704.Defs
public import TauCeti.Probability.Distributions.Gumbel.Basic
import TauCeti.Probability.Distributions.Gumbel.PDF
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Probability.StrongLaw
import TauCeti.Probability.Quantile
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Gumbel-Max Random Coding and Gradient Estimation for BPSK Modulation

This module formalizes Section III-C of Bo, Duan, Shao, and Tao (`arXiv:2208.05704v1`) under
standard Lean axioms:

- Inverse transform sampling `g = -log(-log u)` for `u ~ Uniform(0, 1)` generating
  `Gumbel(0, 1)`.
- Single-coordinate BPSK Gumbel-max decision rule (Eq. (13)) and proof that
  it induces the exact `Bernoulli(p)` distribution for all `p in [0, 1]`.
- Multi-coordinate BPSK Gumbel-max random coding map `y_theta(x, g)` and proof that its pushforward
  under i.i.d. `Gumbel(0, 1)` pairs equals the product Bernoulli encoder distribution
  `bpskEncoderPMF` (Eq. (9)).
- Reparameterization expectation identity, differentiation and vector-parameter gradient interchange
  under the Gumbel expectation (`hasFDerivAt_integral_gumbelReparam`,
  `hasGradientAt_integral_gumbelReparam`, `gradient_integral_gumbelSoftmax_eq`), unbiasedness and
  strong-law consistency of the vector-valued Monte Carlo gradient estimator, and the
  Gumbel-Softmax continuous temperature relaxation limit as `tau -> 0+`.

## Main declarations

- `Papers.arxiv_2208_05704.gumbelInvTransform` / `map_gumbelInvTransform_uniform`: inverse
  transform sampling for `Gumbel(0, 1)`.
- `Papers.arxiv_2208_05704.gumbelMaxBpsk` / `gumbelMaxBpsk_prob_true` / `gumbelMaxBpsk_law`:
  single-coordinate BPSK Gumbel-max rule (Eq. (13)) and its exact `Bernoulli(p)` law.
- `Papers.arxiv_2208_05704.gumbelPairPiMeasure` / `gumbelMaxCodeword` /
  `map_gumbelMaxCodeword_eq_bpskEncoderPMF`: `n`-dimensional Gumbel-max random coding map
  `y_theta(x, g)` reproducing `bpskEncoderPMF` (Eq. (9)).
- `Papers.arxiv_2208_05704.integral_bpskEncoder_eq_integral_gumbel` /
  `hasFDerivAt_integral_gumbelReparam` / `hasGradientAt_integral_gumbelReparam` /
  `hasDerivAt_integral_gumbelReparam` / `gradient_integral_gumbelSoftmax_eq` /
  `mcGradEstimator` / `expected_mcGradEstimator` / `mcGradEstimator_tendsto_ae`:
  expectation reparameterization, vector-parameter Fréchet/gradient interchange under the Gumbel
  integral, and Monte Carlo gradient estimator unbiasedness and almost-sure convergence.
- `Papers.arxiv_2208_05704.gumbelSoftmaxBpsk` / `ae_gumbelPairPiMeasure_no_tie` /
  `tendsto_gumbelSoftmaxBpsk_zero` / `tendsto_integral_gumbelSoftmax_zero`: continuous
  Gumbel-Softmax relaxation, almost-sure absence of ties, and its zero-temperature limit.

## Source correspondence

- `conference_101719.tex` Section III-C (lines 278–309),
  Eq. (13), and Eq. (9).

## Formalization Notes

None.
-/

public section

open scoped ENNReal NNReal Topology unitInterval
open MeasureTheory ProbabilityTheory Filter

namespace Papers.arxiv_2208_05704

section InverseTransformSampling

/-- Inverse cumulative distribution transform `g = -log(-log u)` mapping `u in (0, 1)` to a
standard `Gumbel(0, 1)` variate (Section III-C, line 297). -/
noncomputable def gumbelInvTransform (u : ℝ) : ℝ :=
  -Real.log (-Real.log u)

/-- Definitional unfolding of `gumbelInvTransform`. -/
lemma gumbelInvTransform_def (u : ℝ) :
    gumbelInvTransform u = -Real.log (-Real.log u) := by rw [gumbelInvTransform]

/-- Measurability of `gumbelInvTransform`. -/
lemma measurable_gumbelInvTransform : Measurable gumbelInvTransform :=
  (Real.measurable_log.comp Real.measurable_log.neg).neg

/-- On `(0, 1)`, `gumbelInvTransform` coincides with the quantile function of `Gumbel(0, 1)`. -/
theorem gumbelInvTransform_eq_quantile {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    gumbelInvTransform u = (TauCeti.Probability.gumbelMeasure 0 1).quantile u := by
  rw [TauCeti.Probability.quantile_gumbelMeasure zero_lt_one 0 hu, gumbelInvTransform_def]
  ring

/-- Pushing `Uniform(0, 1)` forward along `g = -log(-log u)` yields `Gumbel(0, 1)`
(Section III-C, line 297). -/
theorem map_gumbelInvTransform_uniform :
    (volume.restrict (Set.Ioo (0 : ℝ) 1)).map gumbelInvTransform =
      TauCeti.Probability.gumbelMeasure 0 1 := by
  have hae : gumbelInvTransform =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)]
      (TauCeti.Probability.gumbelMeasure 0 1).quantile := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    exact gumbelInvTransform_eq_quantile hu
  rw [Measure.map_congr hae]
  exact @Measure.map_quantile_volume_Ioo (TauCeti.Probability.gumbelMeasure 0 1)
    (TauCeti.Probability.isProbabilityMeasure_gumbelMeasure zero_lt_one 0)

end InverseTransformSampling

section SingleCoordinateGumbelMax

/-- Single-coordinate BPSK Gumbel-max decision rule (Eq. (13)):
selects `true` (`+1`) iff `log p + g₁ > log(1 - p) + g₂` for `p in (0, 1)`, with continuous
boundary extensions `false` (`-1`) at `p <= 0` and `true` (`+1`) at `p >= 1`. -/
noncomputable def gumbelMaxBpsk (p g₁ g₂ : ℝ) : Bool :=
  if p ≤ 0 then false
  else if 1 ≤ p then true
  else decide (Real.log (1 - p) + g₂ < Real.log p + g₁)

/-- Definitional unfolding of `gumbelMaxBpsk`. -/
lemma gumbelMaxBpsk_def (p g₁ g₂ : ℝ) :
    gumbelMaxBpsk p g₁ g₂ =
      if p ≤ 0 then false
      else if 1 ≤ p then true
      else decide (Real.log (1 - p) + g₂ < Real.log p + g₁) := by rw [gumbelMaxBpsk]

@[simp]
lemma gumbelMaxBpsk_of_nonpos {p : ℝ} (hp : p ≤ 0) (g₁ g₂ : ℝ) :
    gumbelMaxBpsk p g₁ g₂ = false := by
  simp [gumbelMaxBpsk_def, hp]

@[simp]
lemma gumbelMaxBpsk_of_one_le {p : ℝ} (hp0 : 0 < p) (hp1 : 1 ≤ p) (g₁ g₂ : ℝ) :
    gumbelMaxBpsk p g₁ g₂ = true := by
  simp [gumbelMaxBpsk_def, not_le.mpr hp0, hp1]

lemma gumbelMaxBpsk_of_mem_Ioo {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (g₁ g₂ : ℝ) :
    gumbelMaxBpsk p g₁ g₂ = decide (Real.log (1 - p) + g₂ < Real.log p + g₁) := by
  simp [gumbelMaxBpsk_def, not_le.mpr hp0, not_le.mpr hp1]

lemma gumbelMaxBpsk_eq_true_iff_of_mem_Ioo {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (g₁ g₂ : ℝ) :
    gumbelMaxBpsk p g₁ g₂ = true ↔ Real.log (1 - p) + g₂ < Real.log p + g₁ := by
  rw [gumbelMaxBpsk_of_mem_Ioo hp0 hp1, decide_eq_true_eq]

/-- On `p in (0, 1)` away from ties, `bpskVal (gumbelMaxBpsk p g₁ g₂)` equals `+1` when
`log p + g₁ > log(1 - p) + g₂` and `-1` when `log p + g₁ < log(1 - p) + g₂`, matching the
`argmax_{+1, -1}` rule in Eq. (13). -/
theorem gumbelMaxBpsk_argmax_of_mem_Ioo {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {g₁ g₂ : ℝ}
    (hne : Real.log p + g₁ ≠ Real.log (1 - p) + g₂) :
    (bpskVal (gumbelMaxBpsk p g₁ g₂) = 1 ↔ Real.log (1 - p) + g₂ < Real.log p + g₁) ∧
      (bpskVal (gumbelMaxBpsk p g₁ g₂) = -1 ↔ Real.log p + g₁ < Real.log (1 - p) + g₂) := by
  rw [gumbelMaxBpsk_of_mem_Ioo hp0 hp1]
  by_cases hlt : Real.log (1 - p) + g₂ < Real.log p + g₁
  · simp [hlt, not_lt.mpr hlt.le]
    norm_num
  · have hgt : Real.log p + g₁ < Real.log (1 - p) + g₂ :=
      lt_of_le_of_ne (le_of_not_gt hlt) hne
    simp [hlt, hgt]
    norm_num

/-- Measurability of `gumbelMaxBpsk p` in `(g₁, g₂)`. -/
lemma measurable_gumbelMaxBpsk (p : ℝ) :
    Measurable (fun g : ℝ × ℝ ↦ gumbelMaxBpsk p g.1 g.2) := by
  simp only [gumbelMaxBpsk_def]
  split_ifs
  · exact measurable_const
  · exact measurable_const
  · have hdec : (fun g : ℝ × ℝ ↦ decide (Real.log (1 - p) + g.2 < Real.log p + g.1)) =
        fun g : ℝ × ℝ ↦ if Real.log (1 - p) + g.2 < Real.log p + g.1 then true else false := by
      ext g
      by_cases h : Real.log (1 - p) + g.2 < Real.log p + g.1 <;> simp [h]
    rw [hdec]
    exact Measurable.ite
      (measurableSet_lt (measurable_const.add measurable_snd)
        (measurable_const.add measurable_fst))
      measurable_const measurable_const

private lemma gumbelMeasure_zero_one_singleton (x : ℝ) :
    TauCeti.Probability.gumbelMeasure 0 1 {x} = 0 := by
  rw [TauCeti.Probability.gumbelMeasure_eq_withDensity,
    withDensity_apply _ (measurableSet_singleton x)]
  simp

private lemma gumbelMeasure_zero_one_Iio (x : ℝ) :
    TauCeti.Probability.gumbelMeasure 0 1 (Set.Iio x) =
      ENNReal.ofReal (Real.exp (-Real.exp (-x))) := by
  have hunion : Set.Iio x ∪ {x} = Set.Iic x := Set.Iio_union_right
  have hdisj : Disjoint (Set.Iio x) {x} :=
    Set.disjoint_singleton_right.mpr (lt_irrefl x)
  have hmeas : TauCeti.Probability.gumbelMeasure 0 1 (Set.Iic x) =
      TauCeti.Probability.gumbelMeasure 0 1 (Set.Iio x) := by
    rw [← hunion, measure_union hdisj (measurableSet_singleton x),
      gumbelMeasure_zero_one_singleton, add_zero]
  rw [← hmeas, TauCeti.Probability.gumbelMeasure_Iic zero_lt_one 0 x]
  simp

private lemma exp_neg_exp_sub_log_ratio {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (x : ℝ) :
    Real.exp (-Real.exp (-(x + (Real.log p - Real.log (1 - p))))) =
      Real.exp (-((1 - p) / p * Real.exp (-x))) := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  congr 2
  have hexp : Real.exp (-(x + (Real.log p - Real.log (1 - p)))) =
      Real.exp (-x) * (Real.exp (Real.log p))⁻¹ * Real.exp (Real.log (1 - p)) := by
    rw [show -(x + (Real.log p - Real.log (1 - p))) =
      -x + (-Real.log p) + Real.log (1 - p) by ring]
    rw [Real.exp_add, Real.exp_add, Real.exp_neg (Real.log p)]
  rw [hexp, Real.exp_log hp0, Real.exp_log h1p]
  ring

private lemma hasDerivAt_gumbelMaxAntideriv {p : ℝ} (hp0 : 0 < p) (x : ℝ) :
    HasDerivAt (fun t ↦ p * Real.exp (-((1 / p) * Real.exp (-t))))
      (Real.exp (-x) * Real.exp (-((1 / p) * Real.exp (-x)))) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ -t) (-1) x := (hasDerivAt_id x).neg
  have h2 : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (Real.exp (-x) * (-1)) x :=
    Real.hasDerivAt_exp (-x) |>.comp x h1
  have h3 : HasDerivAt (fun t : ℝ ↦ -((1 / p) * Real.exp (-t)))
      (-((1 / p) * (Real.exp (-x) * (-1)))) x :=
    (h2.const_mul (1 / p)).neg
  have h4 : HasDerivAt (fun t : ℝ ↦ p * Real.exp (-((1 / p) * Real.exp (-t))))
      (p * (Real.exp (-((1 / p) * Real.exp (-x))) * (-((1 / p) * (Real.exp (-x) * (-1)))))) x :=
    ((Real.hasDerivAt_exp _).comp x h3).const_mul p
  convert h4 using 1
  have hp_ne : p ≠ 0 := hp0.ne'
  field_simp [hp_ne]

private lemma tendsto_gumbelMaxAntideriv_atBot {p : ℝ} (hp0 : 0 < p) :
    Tendsto (fun t ↦ p * Real.exp (-((1 / p) * Real.exp (-t)))) atBot (𝓝 0) := by
  have h1 : Tendsto (fun t : ℝ ↦ -t) atBot atTop := tendsto_neg_atBot_atTop
  have h2 : Tendsto (fun t : ℝ ↦ Real.exp (-t)) atBot atTop :=
    Real.tendsto_exp_atTop.comp h1
  have h3 : Tendsto (fun t : ℝ ↦ (1 / p) * Real.exp (-t)) atBot atTop :=
    h2.const_mul_atTop (one_div_pos.mpr hp0)
  have h4 : Tendsto (fun t : ℝ ↦ -((1 / p) * Real.exp (-t))) atBot atBot :=
    tendsto_neg_atTop_atBot.comp h3
  have h5 : Tendsto (fun t : ℝ ↦ Real.exp (-((1 / p) * Real.exp (-t)))) atBot (𝓝 0) :=
    Real.tendsto_exp_atBot.comp h4
  simpa using h5.const_mul p

private lemma tendsto_gumbelMaxAntideriv_atTop (p : ℝ) :
    Tendsto (fun t ↦ p * Real.exp (-((1 / p) * Real.exp (-t)))) atTop (𝓝 p) := by
  have h1 : Tendsto (fun t : ℝ ↦ -t) atTop atBot := tendsto_neg_atTop_atBot
  have h2 : Tendsto (fun t : ℝ ↦ Real.exp (-t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp h1
  have h3 : Tendsto (fun t : ℝ ↦ -((1 / p) * Real.exp (-t))) atTop (𝓝 0) := by
    simpa using (h2.const_mul (1 / p)).neg
  have h4 : Tendsto (fun t : ℝ ↦ Real.exp (-((1 / p) * Real.exp (-t)))) atTop (𝓝 1) := by
    have hcomp : Tendsto (Real.exp ∘ fun t : ℝ ↦ -((1 / p) * Real.exp (-t))) atTop (𝓝 1) := by
      simpa using (Real.continuous_exp.tendsto 0).comp h3
    exact hcomp
  simpa using h4.const_mul p

private lemma gumbelMaxBpsk_prob_true_of_mem_Ioo {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ((TauCeti.Probability.gumbelMeasure 0 1).prod (TauCeti.Probability.gumbelMeasure 0 1)).real
      {g : ℝ × ℝ | gumbelMaxBpsk p g.1 g.2 = true} = p := by
  let μ := TauCeti.Probability.gumbelMeasure 0 1
  have hμ_prob : IsProbabilityMeasure μ :=
    TauCeti.Probability.isProbabilityMeasure_gumbelMeasure zero_lt_one 0
  let c := Real.log p - Real.log (1 - p)
  have hE_eq : {g : ℝ × ℝ | gumbelMaxBpsk p g.1 g.2 = true} =
      {g : ℝ × ℝ | g.2 < g.1 + c} := by
    ext ⟨g₁, g₂⟩
    simp only [Set.mem_ofPred_eq, gumbelMaxBpsk_eq_true_iff_of_mem_Ioo hp0 hp1, c]
    constructor <;> intro h <;> linarith
  have hE_meas : MeasurableSet {g : ℝ × ℝ | g.2 < g.1 + c} :=
    measurableSet_lt measurable_snd (measurable_fst.add measurable_const)
  let ψ : ℝ → ℝ := fun x ↦ Real.exp (-((1 - p) / p * Real.exp (-x)))
  have hψ_meas : Measurable ψ :=
    (((Real.measurable_exp.comp measurable_id.neg).const_mul ((1 - p) / p)).neg).exp
  have hψ_nonneg : ∀ x, 0 ≤ ψ x := fun x ↦ Real.exp_nonneg _
  have hψ_le_one : ∀ x, ψ x ≤ 1 := by
    intro x
    rw [Real.exp_le_one_iff]
    have h1p : 0 ≤ 1 - p := sub_nonneg.mpr hp1.le
    exact neg_nonpos.mpr (mul_nonneg (div_nonneg h1p hp0.le) (Real.exp_nonneg _))
  have hψ_int : Integrable ψ μ :=
    Integrable.of_bound hψ_meas.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (hψ_nonneg x)]
        exact hψ_le_one x)
  have hprod : (μ.prod μ) {g : ℝ × ℝ | g.2 < g.1 + c} = ∫⁻ x, ENNReal.ofReal (ψ x) ∂μ := by
    rw [Measure.prod_apply hE_meas]
    refine lintegral_congr fun x ↦ ?_
    have hpre : Prod.mk x ⁻¹' {g : ℝ × ℝ | g.2 < g.1 + c} = Set.Iio (x + c) := by
      ext y
      simp
    rw [hpre, gumbelMeasure_zero_one_Iio, exp_neg_exp_sub_log_ratio hp0 hp1]
  have hreal : (μ.prod μ).real {g : ℝ × ℝ | g.2 < g.1 + c} = ∫ x, ψ x ∂μ := by
    rw [Measure.real, hprod,
      ← ofReal_integral_eq_lintegral_ofReal hψ_int (Filter.Eventually.of_forall hψ_nonneg),
      ENNReal.toReal_ofReal (integral_nonneg hψ_nonneg)]
  rw [hE_eq, hreal, TauCeti.Probability.integral_gumbelMeasure_eq 0 1 ψ]
  have hintegrand : (fun x ↦ TauCeti.Probability.gumbelPDFReal 0 1 x • ψ x) =
      fun x ↦ Real.exp (-x) * Real.exp (-((1 / p) * Real.exp (-x))) := by
    ext x
    rw [smul_eq_mul, TauCeti.Probability.gumbelPDFReal_of_pos zero_lt_one 0 x]
    simp only [sub_zero, div_one, ψ]
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    have hp_ne : p ≠ 0 := hp0.ne'
    field_simp [hp_ne]
    ring
  rw [hintegrand]
  have hf'_int : Integrable (fun x ↦ Real.exp (-x) * Real.exp (-((1 / p) * Real.exp (-x))))
      volume := by
    rw [← hintegrand]
    have hbdd := (TauCeti.Probability.integrable_gumbelPDFReal 0 1).bdd_mul
      hψ_meas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (hψ_nonneg x)]
        exact hψ_le_one x)
    refine hbdd.congr (Filter.Eventually.of_forall fun x ↦ ?_)
    simp [smul_eq_mul, mul_comm]
  have hftc := integral_of_hasDerivAt_of_tendsto (hasDerivAt_gumbelMaxAntideriv hp0) hf'_int
    (tendsto_gumbelMaxAntideriv_atBot hp0) (tendsto_gumbelMaxAntideriv_atTop p)
  simpa using hftc

/-- Under independent `g₁, g₂ ~ Gumbel(0, 1)`, the single-coordinate BPSK Gumbel-max rule
outputs `true` (`+1`) with exact probability `p` for all `p in [0, 1]`. -/
theorem gumbelMaxBpsk_prob_true {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ((TauCeti.Probability.gumbelMeasure 0 1).prod (TauCeti.Probability.gumbelMeasure 0 1)).real
      {g : ℝ × ℝ | gumbelMaxBpsk p g.1 g.2 = true} = p := by
  let μ := TauCeti.Probability.gumbelMeasure 0 1
  have hμ_prob : IsProbabilityMeasure μ :=
    TauCeti.Probability.isProbabilityMeasure_gumbelMeasure zero_lt_one 0
  rcases eq_or_lt_of_le hp0 with rfl | hp0'
  · simp
  · rcases eq_or_lt_of_le hp1 with rfl | hp1'
    · have huniv : {g : ℝ × ℝ | gumbelMaxBpsk 1 g.1 g.2 = true} = Set.univ := by
        ext g
        simp
      rw [huniv, probReal_univ]
    · exact gumbelMaxBpsk_prob_true_of_mem_Ioo hp0' hp1'

/-- Under independent `g₁, g₂ ~ Gumbel(0, 1)`, the single-coordinate BPSK Gumbel-max rule
outputs `false` (`-1`) with exact probability `1 - p` for all `p in [0, 1]`. -/
theorem gumbelMaxBpsk_prob_false {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ((TauCeti.Probability.gumbelMeasure 0 1).prod (TauCeti.Probability.gumbelMeasure 0 1)).real
      {g : ℝ × ℝ | gumbelMaxBpsk p g.1 g.2 = false} = 1 - p := by
  let μ := TauCeti.Probability.gumbelMeasure 0 1
  have hμ_prob : IsProbabilityMeasure μ :=
    TauCeti.Probability.isProbabilityMeasure_gumbelMeasure zero_lt_one 0
  have hcompl : {g : ℝ × ℝ | gumbelMaxBpsk p g.1 g.2 = false} =
      {g : ℝ × ℝ | gumbelMaxBpsk p g.1 g.2 = true}ᶜ := by
    ext g
    simp
  have hmeas : MeasurableSet {g : ℝ × ℝ | gumbelMaxBpsk p g.1 g.2 = true} :=
    (measurable_gumbelMaxBpsk p) (measurableSet_singleton true)
  rw [hcompl, Measure.real, measure_compl hmeas (measure_ne_top _ _), measure_univ,
    ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one]
  exact congrArg (1 - ·) (gumbelMaxBpsk_prob_true hp0 hp1)

/-- For every `p in [0, 1]`, the pushforward of `Gumbel(0, 1) x Gumbel(0, 1)` under
`gumbelMaxBpsk p` is `ProbabilityTheory.bernoulliMeasure true false ⟨p, ⟨hp0, hp1⟩⟩`. -/
theorem gumbelMaxBpsk_law {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ((TauCeti.Probability.gumbelMeasure 0 1).prod (TauCeti.Probability.gumbelMeasure 0 1)).map
      (fun g ↦ gumbelMaxBpsk p g.1 g.2) =
        ProbabilityTheory.bernoulliMeasure true false ⟨p, ⟨hp0, hp1⟩⟩ := by
  let μ := TauCeti.Probability.gumbelMeasure 0 1
  have hμ_prob : IsProbabilityMeasure μ :=
    TauCeti.Probability.isProbabilityMeasure_gumbelMeasure zero_lt_one 0
  refine Measure.ext_iff_singleton.mpr fun b ↦ ?_
  rw [Measure.map_apply (measurable_gumbelMaxBpsk p) (measurableSet_singleton b)]
  cases b
  · have hfalse : (fun g : ℝ × ℝ ↦ gumbelMaxBpsk p g.1 g.2) ⁻¹' {false} =
        {g : ℝ × ℝ | gumbelMaxBpsk p g.1 g.2 = false} := rfl
    rw [hfalse, ← ofReal_measureReal, gumbelMaxBpsk_prob_false hp0 hp1,
      bernoulliMeasure_apply_of_notMem_of_mem ⟨p, ⟨hp0, hp1⟩⟩ (measurableSet_singleton false)
        (by simp) (Set.mem_singleton false),
      ← ENNReal.ofReal_coe_nnreal]
    rfl
  · have htrue : (fun g : ℝ × ℝ ↦ gumbelMaxBpsk p g.1 g.2) ⁻¹' {true} =
        {g : ℝ × ℝ | gumbelMaxBpsk p g.1 g.2 = true} := rfl
    rw [htrue, ← ofReal_measureReal, gumbelMaxBpsk_prob_true hp0 hp1,
      bernoulliMeasure_apply_of_mem_of_notMem ⟨p, ⟨hp0, hp1⟩⟩ (measurableSet_singleton true)
        (Set.mem_singleton true) (by simp),
      ← ENNReal.ofReal_coe_nnreal]
    rfl

end SingleCoordinateGumbelMax

section MultiCoordGumbelMax

/-- Joint distribution of `n` independent `Gumbel(0, 1) x Gumbel(0, 1)` pairs `g = (g¹, ..., gⁿ)`
used in the Gumbel-max random coding reparameterization (Section III-C, lines 292–295). -/
noncomputable def gumbelPairPiMeasure (n : ℕ) : Measure (Fin n → ℝ × ℝ) :=
  Measure.pi fun _ ↦
    (TauCeti.Probability.gumbelMeasure 0 1).prod (TauCeti.Probability.gumbelMeasure 0 1)

/-- Definitional unfolding of `gumbelPairPiMeasure`. -/
lemma gumbelPairPiMeasure_def (n : ℕ) :
    gumbelPairPiMeasure n = Measure.pi fun _ ↦
      (TauCeti.Probability.gumbelMeasure 0 1).prod (TauCeti.Probability.gumbelMeasure 0 1) := by
  rw [gumbelPairPiMeasure]

instance instIsProbabilityMeasure_gumbelPairPiMeasure (n : ℕ) :
    IsProbabilityMeasure (gumbelPairPiMeasure n) := by
  have : IsProbabilityMeasure (TauCeti.Probability.gumbelMeasure 0 1) :=
    TauCeti.Probability.isProbabilityMeasure_gumbelMeasure zero_lt_one 0
  rw [gumbelPairPiMeasure_def]
  infer_instance

/-- Coordinate-wise `n`-dimensional Gumbel-max random coding map `y_theta(x, g)` producing a
BPSK codeword in `Fin n -> Bool` from marginal probabilities `p = (p¹, ..., pⁿ)` and Gumbel
pairs `g = ((g¹₁, g¹₂), ..., (gⁿ₁, gⁿ₂))` (Section III-C, lines 285–291, Eq. (13)). -/
noncomputable def gumbelMaxCodeword {n : ℕ} (p : Fin n → ℝ) (g : Fin n → ℝ × ℝ) : Fin n → Bool :=
  fun i ↦ gumbelMaxBpsk (p i) (g i).1 (g i).2

/-- Definitional unfolding of `gumbelMaxCodeword`. -/
lemma gumbelMaxCodeword_def {n : ℕ} (p : Fin n → ℝ) (g : Fin n → ℝ × ℝ) :
    gumbelMaxCodeword p g = fun i ↦ gumbelMaxBpsk (p i) (g i).1 (g i).2 := by
  funext i
  rw [gumbelMaxCodeword]

@[simp]
lemma gumbelMaxCodeword_apply {n : ℕ} (p : Fin n → ℝ) (g : Fin n → ℝ × ℝ) (i : Fin n) :
    gumbelMaxCodeword p g i = gumbelMaxBpsk (p i) (g i).1 (g i).2 := by
  rw [gumbelMaxCodeword]

/-- Constellation-valued `n`-dimensional Gumbel-max codeword in `{-1, +1}^n`
(Section III-C, line 285). -/
noncomputable def gumbelMaxBpskVec {n : ℕ} (p : Fin n → ℝ) (g : Fin n → ℝ × ℝ) : Fin n → ℝ :=
  bpskVec (gumbelMaxCodeword p g)

/-- Definitional unfolding of `gumbelMaxBpskVec`. -/
lemma gumbelMaxBpskVec_def {n : ℕ} (p : Fin n → ℝ) (g : Fin n → ℝ × ℝ) :
    gumbelMaxBpskVec p g = bpskVec (gumbelMaxCodeword p g) := by
  rw [gumbelMaxBpskVec]

@[simp]
lemma gumbelMaxBpskVec_apply {n : ℕ} (p : Fin n → ℝ) (g : Fin n → ℝ × ℝ) (i : Fin n) :
    gumbelMaxBpskVec p g i = bpskVal (gumbelMaxBpsk (p i) (g i).1 (g i).2) := by
  rw [gumbelMaxBpskVec_def, bpskVec_apply, gumbelMaxCodeword_apply]

/-- Measurability of `gumbelMaxCodeword p`. -/
lemma measurable_gumbelMaxCodeword {n : ℕ} (p : Fin n → ℝ) :
    Measurable (gumbelMaxCodeword p) :=
  Measurable.of_eval fun i ↦ (measurable_gumbelMaxBpsk (p i)).comp (measurable_pi_apply i)

private lemma bernoulliMeasure_singleton_eq_bpskCoordFactor {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (b : Bool) :
    ProbabilityTheory.bernoulliMeasure true false ⟨p, ⟨hp0, hp1⟩⟩ {b} =
      ENNReal.ofReal (bpskCoordFactor p b) := by
  cases b
  · rw [bernoulliMeasure_apply_of_notMem_of_mem ⟨p, ⟨hp0, hp1⟩⟩ (measurableSet_singleton false)
      (by simp) (Set.mem_singleton false), ← ENNReal.ofReal_coe_nnreal]
    simp
  · rw [bernoulliMeasure_apply_of_mem_of_notMem ⟨p, ⟨hp0, hp1⟩⟩ (measurableSet_singleton true)
      (Set.mem_singleton true) (by simp), ← ENNReal.ofReal_coe_nnreal]
    simp

/-- Pushing `gumbelPairPiMeasure n` forward through `gumbelMaxCodeword p` produces the exact
product Bernoulli BPSK encoder distribution `bpskEncoderPMF p hp0 hp1` (Eq. (10)). -/
theorem map_gumbelMaxCodeword_eq_bpskEncoderPMF {n : ℕ} (p : Fin n → ℝ)
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1) :
    (gumbelPairPiMeasure n).map (gumbelMaxCodeword p) =
      (bpskEncoderPMF p hp0 hp1).toMeasure := by
  have hμ_prob : IsProbabilityMeasure (TauCeti.Probability.gumbelMeasure 0 1) :=
    TauCeti.Probability.isProbabilityMeasure_gumbelMeasure zero_lt_one 0
  have hcode : gumbelMaxCodeword p = fun g i ↦ gumbelMaxBpsk (p i) (g i).1 (g i).2 := rfl
  have hpi : (gumbelPairPiMeasure n).map (gumbelMaxCodeword p) =
      Measure.pi fun i ↦
        ProbabilityTheory.bernoulliMeasure true false ⟨p i, ⟨hp0 i, hp1 i⟩⟩ := by
    rw [gumbelPairPiMeasure_def, hcode,
      Measure.pi_map_pi fun i ↦ (measurable_gumbelMaxBpsk (p i)).aemeasurable]
    congr 1
    funext i
    exact gumbelMaxBpsk_law (hp0 i) (hp1 i)
  rw [hpi]
  refine Measure.ext_iff_singleton.mpr fun z ↦ ?_
  rw [Measure.pi_singleton, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton z),
    bpskEncoderPMF_apply, bpskJointWeight_def,
    ENNReal.ofReal_prod_of_nonneg fun i _ ↦ bpskCoordFactor_nonneg (hp0 i) (hp1 i) (z i)]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  exact bernoulliMeasure_singleton_eq_bpskCoordFactor (hp0 i) (hp1 i) (z i)

end MultiCoordGumbelMax

section ReparameterizationAndGumbelSoftmax

/-- Reparameterization expectation identity (Section III-C, line 305):
`E_{p_en(z | x, theta)}[h(z)] = E_{p(g)}[h(y_theta(x, g))]`. -/
theorem integral_bpskEncoder_eq_integral_gumbel {Θ 𝒳 : Type*} {n : ℕ}
    (p : Θ → 𝒳 → Fin n → ℝ) (hp0 : ∀ θ x i, 0 ≤ p θ x i) (hp1 : ∀ θ x i, p θ x i ≤ 1)
    (h : (Fin n → Bool) → ℝ) (θ : Θ) (x : 𝒳) :
    ∫ z, h z ∂(bpskEncoderPMF (p θ x) (hp0 θ x) (hp1 θ x)).toMeasure =
      ∫ g, h (gumbelMaxCodeword (p θ x) g) ∂gumbelPairPiMeasure n := by
  rw [← map_gumbelMaxCodeword_eq_bpskEncoderPMF (p θ x) (hp0 θ x) (hp1 θ x)]
  exact integral_map (measurable_gumbelMaxCodeword (p θ x)).aemeasurable
    Measurable.of_discrete.aestronglyMeasurable

/-- Fréchet derivative identity under the Gumbel-max reparameterization (Section III-C, line 305):
`D_theta E_{p_en(z | x, theta)}[h(z)] = D_theta E_{p(g)}[h(y_theta(x, g))]`. -/
theorem fderiv_integral_bpskEncoder_eq {Θ 𝒳 : Type*} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    {n : ℕ} (p : Θ → 𝒳 → Fin n → ℝ) (hp0 : ∀ θ x i, 0 ≤ p θ x i) (hp1 : ∀ θ x i, p θ x i ≤ 1)
    (h : (Fin n → Bool) → ℝ) (θ₀ : Θ) (x : 𝒳) :
    fderiv ℝ (fun θ ↦ ∫ z, h z ∂(bpskEncoderPMF (p θ x) (hp0 θ x) (hp1 θ x)).toMeasure) θ₀ =
      fderiv ℝ (fun θ ↦ ∫ g, h (gumbelMaxCodeword (p θ x) g) ∂gumbelPairPiMeasure n) θ₀ := by
  have hfun : (fun θ ↦ ∫ z, h z ∂(bpskEncoderPMF (p θ x) (hp0 θ x) (hp1 θ x)).toMeasure) =
      fun θ ↦ ∫ g, h (gumbelMaxCodeword (p θ x) g) ∂gumbelPairPiMeasure n :=
    funext fun θ ↦ integral_bpskEncoder_eq_integral_gumbel p hp0 hp1 h θ x
  rw [hfun]

/-- Vector-parameter gradient identity under the Gumbel-max reparameterization
(Section III-C, line 305):
`nabla_theta E_{p_en(z | x, theta)}[h(z)] = nabla_theta E_{p(g)}[h(y_theta(x, g))]`. -/
theorem gradient_integral_bpskEncoder_eq {Θ 𝒳 : Type*}
    [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ]
    {n : ℕ} (p : Θ → 𝒳 → Fin n → ℝ) (hp0 : ∀ θ x i, 0 ≤ p θ x i) (hp1 : ∀ θ x i, p θ x i ≤ 1)
    (h : (Fin n → Bool) → ℝ) (θ₀ : Θ) (x : 𝒳) :
    gradient (fun θ ↦ ∫ z, h z ∂(bpskEncoderPMF (p θ x) (hp0 θ x) (hp1 θ x)).toMeasure) θ₀ =
      gradient (fun θ ↦ ∫ g, h (gumbelMaxCodeword (p θ x) g) ∂gumbelPairPiMeasure n) θ₀ := by
  have hfun : (fun θ ↦ ∫ z, h z ∂(bpskEncoderPMF (p θ x) (hp0 θ x) (hp1 θ x)).toMeasure) =
      fun θ ↦ ∫ g, h (gumbelMaxCodeword (p θ x) g) ∂gumbelPairPiMeasure n :=
    funext fun θ ↦ integral_bpskEncoder_eq_integral_gumbel p hp0 hp1 h θ x
  rw [hfun]

/-- Derivative identity under the Gumbel-max reparameterization (Section III-C, line 305):
`d/dtheta E_{p_en(z | x, theta)}[h(z)] = d/dtheta E_{p(g)}[h(y_theta(x, g))]`. -/
theorem deriv_integral_bpskEncoder_eq {𝒳 : Type*} {n : ℕ}
    (p : ℝ → 𝒳 → Fin n → ℝ) (hp0 : ∀ θ x i, 0 ≤ p θ x i) (hp1 : ∀ θ x i, p θ x i ≤ 1)
    (h : (Fin n → Bool) → ℝ) (θ₀ : ℝ) (x : 𝒳) :
    deriv (fun θ ↦ ∫ z, h z ∂(bpskEncoderPMF (p θ x) (hp0 θ x) (hp1 θ x)).toMeasure) θ₀ =
      deriv (fun θ ↦ ∫ g, h (gumbelMaxCodeword (p θ x) g) ∂gumbelPairPiMeasure n) θ₀ := by
  have hfun : (fun θ ↦ ∫ z, h z ∂(bpskEncoderPMF (p θ x) (hp0 θ x) (hp1 θ x)).toMeasure) =
      fun θ ↦ ∫ g, h (gumbelMaxCodeword (p θ x) g) ∂gumbelPairPiMeasure n :=
    funext fun θ ↦ integral_bpskEncoder_eq_integral_gumbel p hp0 hp1 h θ x
  rw [hfun]

/-- Fréchet differentiation under the Gumbel noise expectation (Section III-C, lines 305–307):
for vector parameters `theta` in an arbitrary normed space `Theta`, under dominated Fréchet
differentiability, `D_theta E_{p(g)}[F(theta, g)] = E_{p(g)}[D_theta F(theta, g)]`. -/
theorem hasFDerivAt_integral_gumbelReparam {Θ E : Type*}
    [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} {θ₀ : Θ} {s : Set Θ}
    {F : Θ → (Fin n → ℝ × ℝ) → E} {F' : Θ → (Fin n → ℝ × ℝ) → (Θ →L[ℝ] E)}
    {bound : (Fin n → ℝ × ℝ) → ℝ}
    (hs : s ∈ 𝓝 θ₀)
    (hF_meas : ∀ᶠ θ in 𝓝 θ₀, AEStronglyMeasurable (F θ) (gumbelPairPiMeasure n))
    (hF_int : Integrable (F θ₀) (gumbelPairPiMeasure n))
    (hF'_meas : AEStronglyMeasurable (F' θ₀) (gumbelPairPiMeasure n))
    (h_bound : ∀ᵐ g ∂gumbelPairPiMeasure n, ∀ θ ∈ s, ‖F' θ g‖ ≤ bound g)
    (bound_int : Integrable bound (gumbelPairPiMeasure n))
    (h_diff : ∀ᵐ g ∂gumbelPairPiMeasure n, ∀ θ ∈ s, HasFDerivAt (F · g) (F' θ g) θ) :
    HasFDerivAt (fun θ ↦ ∫ g, F θ g ∂gumbelPairPiMeasure n)
      (∫ g, F' θ₀ g ∂gumbelPairPiMeasure n) θ₀ :=
  hasFDerivAt_integral_of_dominated_of_fderiv_le hs hF_meas hF_int hF'_meas
    h_bound bound_int h_diff

/-- Vector-parameter gradient interchange under the Gumbel noise expectation
(Section III-C, lines 305–307): for `theta` in a real Hilbert space `Theta`, under dominated
differentiability, `nabla_theta E_{p(g)}[F(theta, g)] = E_{p(g)}[nabla_theta F(theta, g)]`. -/
theorem hasGradientAt_integral_gumbelReparam {Θ : Type*}
    [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ]
    {n : ℕ} {θ₀ : Θ} {s : Set Θ}
    {F : Θ → (Fin n → ℝ × ℝ) → ℝ} {F' : Θ → (Fin n → ℝ × ℝ) → Θ}
    {bound : (Fin n → ℝ × ℝ) → ℝ}
    (hs : s ∈ 𝓝 θ₀)
    (hF_meas : ∀ᶠ θ in 𝓝 θ₀, AEStronglyMeasurable (F θ) (gumbelPairPiMeasure n))
    (hF_int : Integrable (F θ₀) (gumbelPairPiMeasure n))
    (hF'_meas : AEStronglyMeasurable (F' θ₀) (gumbelPairPiMeasure n))
    (h_bound : ∀ᵐ g ∂gumbelPairPiMeasure n, ∀ θ ∈ s, ‖F' θ g‖ ≤ bound g)
    (bound_int : Integrable bound (gumbelPairPiMeasure n))
    (h_diff : ∀ᵐ g ∂gumbelPairPiMeasure n, ∀ θ ∈ s, HasGradientAt (F · g) (F' θ g) θ) :
    HasGradientAt (fun θ ↦ ∫ g, F θ g ∂gumbelPairPiMeasure n)
      (∫ g, F' θ₀ g ∂gumbelPairPiMeasure n) θ₀ := by
  let L : Θ →L[ℝ] StrongDual ℝ Θ :=
    (InnerProductSpace.toDual ℝ Θ).toLinearIsometry.toContinuousLinearMap
  have hθ₀ : θ₀ ∈ s := mem_of_mem_nhds hs
  have hF'_int : Integrable (F' θ₀) (gumbelPairPiMeasure n) := by
    refine Integrable.mono' bound_int hF'_meas ?_
    filter_upwards [h_bound] with g hg
    exact hg θ₀ hθ₀
  have hL_meas : AEStronglyMeasurable (fun g ↦ L (F' θ₀ g)) (gumbelPairPiMeasure n) :=
    L.continuous.comp_aestronglyMeasurable hF'_meas
  have hL_bound : ∀ᵐ g ∂gumbelPairPiMeasure n, ∀ θ ∈ s, ‖L (F' θ g)‖ ≤ bound g := by
    filter_upwards [h_bound] with g hg θ hθ
    have hnorm : ‖L (F' θ g)‖ = ‖F' θ g‖ :=
      (InnerProductSpace.toDual ℝ Θ).norm_map (F' θ g)
    rw [hnorm]
    exact hg θ hθ
  have hL_diff : ∀ᵐ g ∂gumbelPairPiMeasure n, ∀ θ ∈ s,
      HasFDerivAt (F · g) (L (F' θ g)) θ := by
    filter_upwards [h_diff] with g hg θ hθ
    exact (hg θ hθ).hasFDerivAt
  have hfderiv := hasFDerivAt_integral_gumbelReparam hs hF_meas hF_int hL_meas hL_bound bound_int
    hL_diff
  rw [hasGradientAt_iff_hasFDerivAt]
  convert hfderiv using 1
  exact (ContinuousLinearMap.integral_comp_comm L hF'_int).symm

/-- Equality form of `hasGradientAt_integral_gumbelReparam`:
`gradient (fun theta ↦ E_{p(g)}[F(theta, g)]) theta_0 = E_{p(g)}[F'(theta_0, g)]`. -/
theorem gradient_integral_gumbelReparam_eq {Θ : Type*}
    [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ]
    {n : ℕ} {θ₀ : Θ} {s : Set Θ}
    {F : Θ → (Fin n → ℝ × ℝ) → ℝ} {F' : Θ → (Fin n → ℝ × ℝ) → Θ}
    {bound : (Fin n → ℝ × ℝ) → ℝ}
    (hs : s ∈ 𝓝 θ₀)
    (hF_meas : ∀ᶠ θ in 𝓝 θ₀, AEStronglyMeasurable (F θ) (gumbelPairPiMeasure n))
    (hF_int : Integrable (F θ₀) (gumbelPairPiMeasure n))
    (hF'_meas : AEStronglyMeasurable (F' θ₀) (gumbelPairPiMeasure n))
    (h_bound : ∀ᵐ g ∂gumbelPairPiMeasure n, ∀ θ ∈ s, ‖F' θ g‖ ≤ bound g)
    (bound_int : Integrable bound (gumbelPairPiMeasure n))
    (h_diff : ∀ᵐ g ∂gumbelPairPiMeasure n, ∀ θ ∈ s, HasGradientAt (F · g) (F' θ g) θ) :
    gradient (fun θ ↦ ∫ g, F θ g ∂gumbelPairPiMeasure n) θ₀ =
      ∫ g, F' θ₀ g ∂gumbelPairPiMeasure n :=
  (hasGradientAt_integral_gumbelReparam hs hF_meas hF_int hF'_meas h_bound bound_int
    h_diff).gradient

/-- Differentiation under the Gumbel noise expectation (Section III-C, lines 305–307):
under dominated differentiability in `theta`,
`d/dtheta E_{p(g)}[F(theta, g)] = E_{p(g)}[d/dtheta F(theta, g)]`. -/
theorem hasDerivAt_integral_gumbelReparam {n : ℕ} {θ₀ : ℝ} {s : Set ℝ}
    {F F' : ℝ → (Fin n → ℝ × ℝ) → ℝ} {bound : (Fin n → ℝ × ℝ) → ℝ}
    (hs : s ∈ 𝓝 θ₀)
    (hF_meas : ∀ᶠ θ in 𝓝 θ₀, AEStronglyMeasurable (F θ) (gumbelPairPiMeasure n))
    (hF_int : Integrable (F θ₀) (gumbelPairPiMeasure n))
    (hF'_meas : AEStronglyMeasurable (F' θ₀) (gumbelPairPiMeasure n))
    (h_bound : ∀ᵐ g ∂gumbelPairPiMeasure n, ∀ θ ∈ s, ‖F' θ g‖ ≤ bound g)
    (bound_int : Integrable bound (gumbelPairPiMeasure n))
    (h_diff : ∀ᵐ g ∂gumbelPairPiMeasure n, ∀ θ ∈ s, HasDerivAt (F · g) (F' θ g) θ) :
    HasDerivAt (fun θ ↦ ∫ g, F θ g ∂gumbelPairPiMeasure n)
      (∫ g, F' θ₀ g ∂gumbelPairPiMeasure n) θ₀ :=
  (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hF_meas hF_int hF'_meas
    h_bound bound_int h_diff).2

/-- Continuous BPSK Gumbel-Softmax relaxation at temperature `tau > 0` (Section III-C, line 303):
`y_tau(p, g₁, g₂) = (exp((log p + g₁)/tau) - exp((log(1 - p) + g₂)/tau)) /
(exp((log p + g₁)/tau) + exp((log(1 - p) + g₂)/tau)) in (-1, 1)`. -/
noncomputable def gumbelSoftmaxBpsk (τ p g₁ g₂ : ℝ) : ℝ :=
  let l₁ := Real.exp ((Real.log p + g₁) / τ)
  let l₂ := Real.exp ((Real.log (1 - p) + g₂) / τ)
  (l₁ - l₂) / (l₁ + l₂)

/-- Definitional unfolding of `gumbelSoftmaxBpsk`. -/
lemma gumbelSoftmaxBpsk_def (τ p g₁ g₂ : ℝ) :
    gumbelSoftmaxBpsk τ p g₁ g₂ =
      (Real.exp ((Real.log p + g₁) / τ) - Real.exp ((Real.log (1 - p) + g₂) / τ)) /
        (Real.exp ((Real.log p + g₁) / τ) + Real.exp ((Real.log (1 - p) + g₂) / τ)) := by
  rw [gumbelSoftmaxBpsk]

/-- For every `tau`, `p`, `g₁`, `g₂`, the Gumbel-Softmax relaxation lies strictly in `(-1, 1)`. -/
lemma gumbelSoftmaxBpsk_mem_Ioo (τ p g₁ g₂ : ℝ) :
    gumbelSoftmaxBpsk τ p g₁ g₂ ∈ Set.Ioo (-1 : ℝ) 1 := by
  rw [gumbelSoftmaxBpsk_def, Set.mem_Ioo]
  have h1 : 0 < Real.exp ((Real.log p + g₁) / τ) := Real.exp_pos _
  have h2 : 0 < Real.exp ((Real.log (1 - p) + g₂) / τ) := Real.exp_pos _
  have hsum : 0 < Real.exp ((Real.log p + g₁) / τ) + Real.exp ((Real.log (1 - p) + g₂) / τ) :=
    add_pos h1 h2
  refine ⟨?_, ?_⟩
  · rw [lt_div_iff₀ hsum]
    linarith
  · rw [div_lt_one hsum]
    linarith

/-- For `tau > 0`, `p` differentiable at `theta_0` with `0 < p theta_0 < 1`, `gumbelSoftmaxBpsk`
is differentiable in `theta` at `theta_0` (for arbitrary normed parameter space `Theta`). -/
lemma differentiableAt_gumbelSoftmaxBpsk {Θ : Type*} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    {τ : ℝ} {p : Θ → ℝ} {θ₀ : Θ}
    (hp : DifferentiableAt ℝ p θ₀) (hp0 : 0 < p θ₀) (hp1 : p θ₀ < 1) (g₁ g₂ : ℝ) :
    DifferentiableAt ℝ (fun θ ↦ gumbelSoftmaxBpsk τ (p θ) g₁ g₂) θ₀ := by
  have hl₁ : DifferentiableAt ℝ (fun θ ↦ Real.exp ((Real.log (p θ) + g₁) / τ)) θ₀ := by
    simpa only [div_eq_mul_inv] using
      (((hp.log hp0.ne').add_const g₁).fun_mul (differentiableAt_const τ⁻¹)).exp
  have hl₂ : DifferentiableAt ℝ (fun θ ↦ Real.exp ((Real.log (1 - p θ) + g₂) / τ)) θ₀ := by
    simpa only [div_eq_mul_inv] using
      ((((hp.const_sub 1).log (sub_pos.mpr hp1).ne').add_const g₂).fun_mul
        (differentiableAt_const τ⁻¹)).exp
  have hden : Real.exp ((Real.log (p θ₀) + g₁) / τ) +
      Real.exp ((Real.log (1 - p θ₀) + g₂) / τ) ≠ 0 :=
    (add_pos (Real.exp_pos _) (Real.exp_pos _)).ne'
  simpa only [gumbelSoftmaxBpsk, div_eq_mul_inv] using
    (hl₁.fun_sub hl₂).fun_mul ((hl₁.fun_add hl₂).fun_inv hden)

private lemma tendsto_exp_neg_div_nhdsGT_zero {d : ℝ} (hd : d < 0) :
    Tendsto (fun τ : ℝ ↦ Real.exp (d / τ)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hinv : Tendsto (fun τ : ℝ ↦ τ⁻¹) (𝓝[>] (0 : ℝ)) atTop := tendsto_inv_nhdsGT_zero
  have hmul : Tendsto (fun τ : ℝ ↦ d * τ⁻¹) (𝓝[>] (0 : ℝ)) atBot :=
    hinv.const_mul_atTop_of_neg hd
  have hexp : Tendsto (fun τ : ℝ ↦ Real.exp (d * τ⁻¹)) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    Real.tendsto_exp_atBot.comp hmul
  simpa only [div_eq_mul_inv] using hexp

/-- Zero-temperature limit of the BPSK Gumbel-Softmax relaxation (Section III-C, line 303):
as `tau -> 0+`, `gumbelSoftmaxBpsk tau p g₁ g₂` converges to the hard BPSK Gumbel-max output
`bpskVal (gumbelMaxBpsk p g₁ g₂)` for every `p in (0, 1)` away from ties. -/
theorem tendsto_gumbelSoftmaxBpsk_zero {p g₁ g₂ : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hne : Real.log p + g₁ ≠ Real.log (1 - p) + g₂) :
    Tendsto (fun τ ↦ gumbelSoftmaxBpsk τ p g₁ g₂) (𝓝[>] (0 : ℝ))
      (𝓝 (bpskVal (gumbelMaxBpsk p g₁ g₂))) := by
  set a := Real.log p + g₁
  set b := Real.log (1 - p) + g₂
  by_cases hlt : b < a
  · have hb : gumbelMaxBpsk p g₁ g₂ = true :=
      (gumbelMaxBpsk_eq_true_iff_of_mem_Ioo hp0 hp1 g₁ g₂).mpr hlt
    rw [hb, bpskVal_true]
    have hrew : (fun τ ↦ gumbelSoftmaxBpsk τ p g₁ g₂) =
        fun τ ↦ (1 - Real.exp ((b - a) / τ)) / (1 + Real.exp ((b - a) / τ)) := by
      ext τ
      rw [gumbelSoftmaxBpsk_def]
      have ha_ne : Real.exp (a / τ) ≠ 0 := (Real.exp_pos _).ne'
      have hexp : Real.exp (b / τ) = Real.exp (a / τ) * Real.exp ((b - a) / τ) := by
        rw [← Real.exp_add]
        congr 1
        ring
      rw [hexp]
      calc
        (Real.exp (a / τ) - Real.exp (a / τ) * Real.exp ((b - a) / τ)) /
            (Real.exp (a / τ) + Real.exp (a / τ) * Real.exp ((b - a) / τ))
          = (Real.exp (a / τ) * (1 - Real.exp ((b - a) / τ))) /
              (Real.exp (a / τ) * (1 + Real.exp ((b - a) / τ))) := by ring
        _ = (1 - Real.exp ((b - a) / τ)) / (1 + Real.exp ((b - a) / τ)) :=
            mul_div_mul_left _ _ ha_ne
    rw [hrew]
    have hlim := tendsto_exp_neg_div_nhdsGT_zero (sub_neg.mpr hlt)
    have hnum : Tendsto (fun τ ↦ 1 - Real.exp ((b - a) / τ)) (𝓝[>] (0 : ℝ)) (𝓝 (1 : ℝ)) := by
      simpa using tendsto_const_nhds.sub hlim
    have hden : Tendsto (fun τ ↦ 1 + Real.exp ((b - a) / τ)) (𝓝[>] (0 : ℝ)) (𝓝 (1 : ℝ)) := by
      simpa using tendsto_const_nhds.add hlim
    have hdiv : Tendsto (fun τ ↦ (1 - Real.exp ((b - a) / τ)) / (1 + Real.exp ((b - a) / τ)))
        (𝓝[>] (0 : ℝ)) (𝓝 ((1 : ℝ) / 1)) :=
      hnum.div hden one_ne_zero
    simpa only [div_one] using hdiv
  · have hgt : a < b := lt_of_le_of_ne (le_of_not_gt hlt) hne
    have hb : gumbelMaxBpsk p g₁ g₂ = false := by
      rw [gumbelMaxBpsk_of_mem_Ioo hp0 hp1, decide_eq_false_iff_not]
      exact hlt
    rw [hb, bpskVal_false]
    have hrew : (fun τ ↦ gumbelSoftmaxBpsk τ p g₁ g₂) =
        fun τ ↦ (Real.exp ((a - b) / τ) - 1) / (Real.exp ((a - b) / τ) + 1) := by
      ext τ
      rw [gumbelSoftmaxBpsk_def]
      have hb_ne : Real.exp (b / τ) ≠ 0 := (Real.exp_pos _).ne'
      have hexp : Real.exp (a / τ) = Real.exp (b / τ) * Real.exp ((a - b) / τ) := by
        rw [← Real.exp_add]
        congr 1
        ring
      rw [hexp]
      calc
        (Real.exp (b / τ) * Real.exp ((a - b) / τ) - Real.exp (b / τ)) /
            (Real.exp (b / τ) * Real.exp ((a - b) / τ) + Real.exp (b / τ))
          = (Real.exp (b / τ) * (Real.exp ((a - b) / τ) - 1)) /
              (Real.exp (b / τ) * (Real.exp ((a - b) / τ) + 1)) := by ring
        _ = (Real.exp ((a - b) / τ) - 1) / (Real.exp ((a - b) / τ) + 1) :=
            mul_div_mul_left _ _ hb_ne
    rw [hrew]
    have hlim := tendsto_exp_neg_div_nhdsGT_zero (sub_neg.mpr hgt)
    have hnum : Tendsto (fun τ ↦ Real.exp ((a - b) / τ) - 1) (𝓝[>] (0 : ℝ)) (𝓝 (-1 : ℝ)) := by
      simpa using hlim.sub tendsto_const_nhds
    have hden : Tendsto (fun τ ↦ Real.exp ((a - b) / τ) + 1) (𝓝[>] (0 : ℝ)) (𝓝 (1 : ℝ)) := by
      simpa using hlim.add tendsto_const_nhds
    have hdiv : Tendsto (fun τ ↦ (Real.exp ((a - b) / τ) - 1) / (Real.exp ((a - b) / τ) + 1))
        (𝓝[>] (0 : ℝ)) (𝓝 ((-1 : ℝ) / 1)) :=
      hnum.div hden one_ne_zero
    simpa only [div_one] using hdiv

/-- Coordinate-wise `n`-dimensional Gumbel-Softmax continuous relaxation in `(-1, 1)^n`
(Section III-C, line 303). -/
noncomputable def gumbelSoftmaxCodeword {n : ℕ} (τ : ℝ) (p : Fin n → ℝ)
    (g : Fin n → ℝ × ℝ) : Fin n → ℝ :=
  fun i ↦ gumbelSoftmaxBpsk τ (p i) (g i).1 (g i).2

/-- Definitional unfolding of `gumbelSoftmaxCodeword`. -/
lemma gumbelSoftmaxCodeword_def {n : ℕ} (τ : ℝ) (p : Fin n → ℝ) (g : Fin n → ℝ × ℝ) :
    gumbelSoftmaxCodeword τ p g = fun i ↦ gumbelSoftmaxBpsk τ (p i) (g i).1 (g i).2 := by
  funext i
  rw [gumbelSoftmaxCodeword]

@[simp]
lemma gumbelSoftmaxCodeword_apply {n : ℕ} (τ : ℝ) (p : Fin n → ℝ) (g : Fin n → ℝ × ℝ) (i : Fin n) :
    gumbelSoftmaxCodeword τ p g i = gumbelSoftmaxBpsk τ (p i) (g i).1 (g i).2 := by
  rw [gumbelSoftmaxCodeword]

/-- Measurability of `gumbelSoftmaxCodeword tau p` in `g`. -/
lemma measurable_gumbelSoftmaxCodeword {n : ℕ} (τ : ℝ) (p : Fin n → ℝ) :
    Measurable (gumbelSoftmaxCodeword τ p) := by
  refine Measurable.of_eval fun i ↦ ?_
  have hg1 : Measurable (fun g : Fin n → ℝ × ℝ ↦ (g i).1) :=
    measurable_fst.comp (measurable_pi_apply i)
  have hg2 : Measurable (fun g : Fin n → ℝ × ℝ ↦ (g i).2) :=
    measurable_snd.comp (measurable_pi_apply i)
  have hl1 : Measurable (fun g : Fin n → ℝ × ℝ ↦
      Real.exp ((Real.log (p i) + (g i).1) / τ)) :=
    (((measurable_const.add hg1).div_const τ)).exp
  have hl2 : Measurable (fun g : Fin n → ℝ × ℝ ↦
      Real.exp ((Real.log (1 - p i) + (g i).2) / τ)) :=
    (((measurable_const.add hg2).div_const τ)).exp
  exact (hl1.sub hl2).div (hl1.add hl2)

/-- As `tau -> 0+`, the `n`-dimensional Gumbel-Softmax surrogate `gumbelSoftmaxCodeword tau p g`
converges to the discrete BPSK constellation vector `gumbelMaxBpskVec p g` whenever
`0 < p i < 1` and `log (p i) + (g i).1 != log (1 - p i) + (g i).2` for each `i`. -/
theorem tendsto_gumbelSoftmaxCodeword_zero {n : ℕ} {p : Fin n → ℝ}
    (hp0 : ∀ i, 0 < p i) (hp1 : ∀ i, p i < 1) {g : Fin n → ℝ × ℝ}
    (hne : ∀ i, Real.log (p i) + (g i).1 ≠ Real.log (1 - p i) + (g i).2) :
    Tendsto (fun τ ↦ gumbelSoftmaxCodeword τ p g) (𝓝[>] (0 : ℝ))
      (𝓝 (gumbelMaxBpskVec p g)) := by
  rw [tendsto_pi_nhds]
  intro i
  simpa only [gumbelSoftmaxCodeword_apply, gumbelMaxBpskVec_apply] using
    tendsto_gumbelSoftmaxBpsk_zero (hp0 i) (hp1 i) (hne i)

/-- Under the product Gumbel measure `gumbelPairPiMeasure n`, ties
`log (p i) + (g i).1 = log (1 - p i) + (g i).2` occur with probability zero across all
coordinates `i`. -/
theorem ae_gumbelPairPiMeasure_no_tie {n : ℕ} (p : Fin n → ℝ) :
    ∀ᵐ g ∂gumbelPairPiMeasure n,
      ∀ i, Real.log (p i) + (g i).1 ≠ Real.log (1 - p i) + (g i).2 := by
  rw [ae_all_iff]
  intro i
  rw [ae_iff]
  let μ := TauCeti.Probability.gumbelMeasure 0 1
  have : IsProbabilityMeasure μ :=
    TauCeti.Probability.isProbabilityMeasure_gumbelMeasure zero_lt_one 0
  let s : Set (ℝ × ℝ) := {q | Real.log (p i) + q.1 = Real.log (1 - p i) + q.2}
  have hs : MeasurableSet s :=
    measurableSet_eq_fun (measurable_const.add measurable_fst) (measurable_const.add measurable_snd)
  have hpre : {g : Fin n → ℝ × ℝ | ¬Real.log (p i) + (g i).1 ≠ Real.log (1 - p i) + (g i).2} =
      Function.eval i ⁻¹' s := by ext g; simp [s]
  rw [hpre, gumbelPairPiMeasure_def,
    (measurePreserving_eval (fun _ : Fin n ↦ μ.prod μ) i).measure_preimage hs.nullMeasurableSet,
    Measure.prod_apply hs]
  have hzero : ∀ x, μ (Prod.mk x ⁻¹' s) = 0 := fun x ↦ by
    have hslice : Prod.mk x ⁻¹' s = {x + (Real.log (p i) - Real.log (1 - p i))} := by
      ext y; simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_singleton_iff, s]
      constructor <;> intro h <;> linarith
    rw [hslice, gumbelMeasure_zero_one_singleton]
  simp [hzero]

/-- Dominated convergence limit of the Gumbel-Softmax expected objective as `tau -> 0+`: for any
continuous readout `h : (Fin n -> R) -> R` and interior marginal probabilities `0 < p i < 1`,
the relaxed expectation converges to the discrete BPSK Gumbel-max expectation. -/
theorem tendsto_integral_gumbelSoftmax_zero {n : ℕ} {p : Fin n → ℝ}
    (hp0 : ∀ i, 0 < p i) (hp1 : ∀ i, p i < 1) {h : (Fin n → ℝ) → ℝ} (hh : Continuous h) :
    Tendsto (fun τ ↦ ∫ g, h (gumbelSoftmaxCodeword τ p g) ∂gumbelPairPiMeasure n)
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ g, h (gumbelMaxBpskVec p g) ∂gumbelPairPiMeasure n)) := by
  obtain ⟨C, hC⟩ := (isCompact_univ_pi fun _ : Fin n ↦
    isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn hh.continuousOn
  refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ max C 0)
    (Filter.Eventually.of_forall fun τ ↦
      (hh.measurable.comp (measurable_gumbelSoftmaxCodeword τ p)).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun τ ↦ Filter.Eventually.of_forall fun g ↦
      (hC _ fun i _ ↦ Set.Ioo_subset_Icc_self
        (gumbelSoftmaxBpsk_mem_Ioo τ (p i) (g i).1 (g i).2)).trans (le_max_left C 0))
    (integrable_const (max C 0)) ?_
  filter_upwards [ae_gumbelPairPiMeasure_no_tie p] with g hg
  exact (hh.tendsto _).comp (tendsto_gumbelSoftmaxCodeword_zero hp0 hp1 hg)

private lemma aestronglyMeasurable_comp_gumbelSoftmaxCodeword {n : ℕ} (τ : ℝ) (p : Fin n → ℝ)
    {h : (Fin n → ℝ) → ℝ} (hh : Continuous h) :
    AEStronglyMeasurable (fun g ↦ h (gumbelSoftmaxCodeword τ p g)) (gumbelPairPiMeasure n) :=
  (hh.measurable.comp (measurable_gumbelSoftmaxCodeword τ p)).aestronglyMeasurable

private lemma integrable_comp_gumbelSoftmaxCodeword {n : ℕ} (τ : ℝ) (p : Fin n → ℝ)
    {h : (Fin n → ℝ) → ℝ} (hh : Continuous h) :
    Integrable (fun g ↦ h (gumbelSoftmaxCodeword τ p g)) (gumbelPairPiMeasure n) := by
  obtain ⟨C, hC⟩ := (isCompact_univ_pi fun _ : Fin n ↦
    isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn hh.continuousOn
  exact Integrable.of_bound (aestronglyMeasurable_comp_gumbelSoftmaxCodeword τ p hh) (max C 0)
    (Filter.Eventually.of_forall fun g ↦
      (hC _ fun i _ ↦ Set.Ioo_subset_Icc_self
        (gumbelSoftmaxBpsk_mem_Ioo τ (p i) (g i).1 (g i).2)).trans (le_max_left C 0))

/-- Fréchet differentiation under the Gumbel-Softmax expected readout (Section III-C,
lines 304–308) for vector parameters `theta` in an arbitrary normed space `Theta`. -/
theorem hasFDerivAt_integral_gumbelSoftmax {Θ : Type*}
    [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    {n : ℕ} {τ : ℝ} {θ₀ : Θ} {s : Set Θ} {p : Θ → Fin n → ℝ}
    {h : (Fin n → ℝ) → ℝ} {F' : Θ → (Fin n → ℝ × ℝ) → (Θ →L[ℝ] ℝ)}
    {bound : (Fin n → ℝ × ℝ) → ℝ}
    (hs : s ∈ 𝓝 θ₀) (hh : Continuous h)
    (hF'_meas : AEStronglyMeasurable (F' θ₀) (gumbelPairPiMeasure n))
    (h_bound : ∀ᵐ g ∂gumbelPairPiMeasure n, ∀ θ ∈ s, ‖F' θ g‖ ≤ bound g)
    (bound_int : Integrable bound (gumbelPairPiMeasure n))
    (h_diff : ∀ᵐ g ∂gumbelPairPiMeasure n, ∀ θ ∈ s,
      HasFDerivAt (fun t ↦ h (gumbelSoftmaxCodeword τ (p t) g)) (F' θ g) θ) :
    HasFDerivAt (fun θ ↦ ∫ g, h (gumbelSoftmaxCodeword τ (p θ) g) ∂gumbelPairPiMeasure n)
      (∫ g, F' θ₀ g ∂gumbelPairPiMeasure n) θ₀ :=
  hasFDerivAt_integral_gumbelReparam hs
    (Filter.Eventually.of_forall fun θ ↦
      aestronglyMeasurable_comp_gumbelSoftmaxCodeword τ (p θ) hh)
    (integrable_comp_gumbelSoftmaxCodeword τ (p θ₀) hh)
    hF'_meas h_bound bound_int h_diff

/-- Equality form of `hasFDerivAt_integral_gumbelSoftmax`:
`fderiv R (fun theta ↦ E_{p(g)}[h(y_tau(theta, g))]) theta_0 = E_{p(g)}[F'(theta_0, g)]`. -/
theorem fderiv_integral_gumbelSoftmax_eq {Θ : Type*}
    [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    {n : ℕ} {τ : ℝ} {θ₀ : Θ} {s : Set Θ} {p : Θ → Fin n → ℝ}
    {h : (Fin n → ℝ) → ℝ} {F' : Θ → (Fin n → ℝ × ℝ) → (Θ →L[ℝ] ℝ)}
    {bound : (Fin n → ℝ × ℝ) → ℝ}
    (hs : s ∈ 𝓝 θ₀) (hh : Continuous h)
    (hF'_meas : AEStronglyMeasurable (F' θ₀) (gumbelPairPiMeasure n))
    (h_bound : ∀ᵐ g ∂gumbelPairPiMeasure n, ∀ θ ∈ s, ‖F' θ g‖ ≤ bound g)
    (bound_int : Integrable bound (gumbelPairPiMeasure n))
    (h_diff : ∀ᵐ g ∂gumbelPairPiMeasure n, ∀ θ ∈ s,
      HasFDerivAt (fun t ↦ h (gumbelSoftmaxCodeword τ (p t) g)) (F' θ g) θ) :
    fderiv ℝ (fun θ ↦ ∫ g, h (gumbelSoftmaxCodeword τ (p θ) g) ∂gumbelPairPiMeasure n) θ₀ =
      ∫ g, F' θ₀ g ∂gumbelPairPiMeasure n :=
  (hasFDerivAt_integral_gumbelSoftmax hs hh hF'_meas h_bound bound_int h_diff).fderiv

/-- Vector-parameter gradient differentiation under the Gumbel-Softmax expected readout
(Section III-C, lines 304–308) for `theta` in a real Hilbert space `Theta`. -/
theorem hasGradientAt_integral_gumbelSoftmax {Θ : Type*}
    [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ]
    {n : ℕ} {τ : ℝ} {θ₀ : Θ} {s : Set Θ} {p : Θ → Fin n → ℝ}
    {h : (Fin n → ℝ) → ℝ} {F' : Θ → (Fin n → ℝ × ℝ) → Θ} {bound : (Fin n → ℝ × ℝ) → ℝ}
    (hs : s ∈ 𝓝 θ₀) (hh : Continuous h)
    (hF'_meas : AEStronglyMeasurable (F' θ₀) (gumbelPairPiMeasure n))
    (h_bound : ∀ᵐ g ∂gumbelPairPiMeasure n, ∀ θ ∈ s, ‖F' θ g‖ ≤ bound g)
    (bound_int : Integrable bound (gumbelPairPiMeasure n))
    (h_diff : ∀ᵐ g ∂gumbelPairPiMeasure n, ∀ θ ∈ s,
      HasGradientAt (fun t ↦ h (gumbelSoftmaxCodeword τ (p t) g)) (F' θ g) θ) :
    HasGradientAt (fun θ ↦ ∫ g, h (gumbelSoftmaxCodeword τ (p θ) g) ∂gumbelPairPiMeasure n)
      (∫ g, F' θ₀ g ∂gumbelPairPiMeasure n) θ₀ :=
  hasGradientAt_integral_gumbelReparam hs
    (Filter.Eventually.of_forall fun θ ↦
      aestronglyMeasurable_comp_gumbelSoftmaxCodeword τ (p θ) hh)
    (integrable_comp_gumbelSoftmaxCodeword τ (p θ₀) hh)
    hF'_meas h_bound bound_int h_diff

/-- Vector-parameter gradient interchange for the expected Gumbel-Softmax readout
(Section III-C, lines 304–308): under dominated differentiability in `theta : Theta`,
`nabla_theta E_{p(g)}[h(y_tau(theta, g))] = E_{p(g)}[F'(theta_0, g)]`. -/
theorem gradient_integral_gumbelSoftmax_eq {Θ : Type*}
    [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ]
    {n : ℕ} {τ : ℝ} {θ₀ : Θ} {s : Set Θ} {p : Θ → Fin n → ℝ}
    {h : (Fin n → ℝ) → ℝ} {F' : Θ → (Fin n → ℝ × ℝ) → Θ} {bound : (Fin n → ℝ × ℝ) → ℝ}
    (hs : s ∈ 𝓝 θ₀) (hh : Continuous h)
    (hF'_meas : AEStronglyMeasurable (F' θ₀) (gumbelPairPiMeasure n))
    (h_bound : ∀ᵐ g ∂gumbelPairPiMeasure n, ∀ θ ∈ s, ‖F' θ g‖ ≤ bound g)
    (bound_int : Integrable bound (gumbelPairPiMeasure n))
    (h_diff : ∀ᵐ g ∂gumbelPairPiMeasure n, ∀ θ ∈ s,
      HasGradientAt (fun t ↦ h (gumbelSoftmaxCodeword τ (p t) g)) (F' θ g) θ) :
    gradient (fun θ ↦ ∫ g, h (gumbelSoftmaxCodeword τ (p θ) g) ∂gumbelPairPiMeasure n) θ₀ =
      ∫ g, F' θ₀ g ∂gumbelPairPiMeasure n :=
  (hasGradientAt_integral_gumbelSoftmax hs hh hF'_meas h_bound bound_int h_diff).gradient

/-- Vector-parameter gradient interchange for the expected Gumbel-Softmax readout expressed
directly via `gradient` on both sides (Section III-C, lines 305–306):
`nabla_theta E_{p(g)}[h(y_tau(theta, g))] = E_{p(g)}[nabla_theta h(y_tau(theta, g))]`. -/
theorem gradient_integral_gumbelSoftmax_eq_integral_gradient {Θ : Type*}
    [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ]
    {n : ℕ} {τ : ℝ} {θ₀ : Θ} {s : Set Θ} {p : Θ → Fin n → ℝ}
    {h : (Fin n → ℝ) → ℝ} {F' : Θ → (Fin n → ℝ × ℝ) → Θ} {bound : (Fin n → ℝ × ℝ) → ℝ}
    (hs : s ∈ 𝓝 θ₀) (hh : Continuous h)
    (hF'_meas : AEStronglyMeasurable (F' θ₀) (gumbelPairPiMeasure n))
    (h_bound : ∀ᵐ g ∂gumbelPairPiMeasure n, ∀ θ ∈ s, ‖F' θ g‖ ≤ bound g)
    (bound_int : Integrable bound (gumbelPairPiMeasure n))
    (h_diff : ∀ᵐ g ∂gumbelPairPiMeasure n, ∀ θ ∈ s,
      HasGradientAt (fun t ↦ h (gumbelSoftmaxCodeword τ (p t) g)) (F' θ g) θ) :
    gradient (fun θ ↦ ∫ g, h (gumbelSoftmaxCodeword τ (p θ) g) ∂gumbelPairPiMeasure n) θ₀ =
      ∫ g, gradient (fun t ↦ h (gumbelSoftmaxCodeword τ (p t) g)) θ₀ ∂gumbelPairPiMeasure n := by
  rw [gradient_integral_gumbelSoftmax_eq hs hh hF'_meas h_bound bound_int h_diff]
  refine integral_congr_ae ?_
  have hθ₀ : θ₀ ∈ s := mem_of_mem_nhds hs
  filter_upwards [h_diff] with g hg
  exact (hg θ₀ hθ₀).gradient.symm

/-- Under dominated differentiability, the 1D scalar derivative of the expected Gumbel-Softmax
readout equals the expectation of the pointwise derivative. -/
theorem deriv_integral_gumbelSoftmax_eq {n : ℕ} {τ θ₀ : ℝ} {s : Set ℝ} {p : ℝ → Fin n → ℝ}
    {h : (Fin n → ℝ) → ℝ} {F' : ℝ → (Fin n → ℝ × ℝ) → ℝ} {bound : (Fin n → ℝ × ℝ) → ℝ}
    (hs : s ∈ 𝓝 θ₀) (hh : Continuous h)
    (hF'_meas : AEStronglyMeasurable (F' θ₀) (gumbelPairPiMeasure n))
    (h_bound : ∀ᵐ g ∂gumbelPairPiMeasure n, ∀ θ ∈ s, ‖F' θ g‖ ≤ bound g)
    (bound_int : Integrable bound (gumbelPairPiMeasure n))
    (h_diff : ∀ᵐ g ∂gumbelPairPiMeasure n, ∀ θ ∈ s,
      HasDerivAt (fun t ↦ h (gumbelSoftmaxCodeword τ (p t) g)) (F' θ g) θ) :
    deriv (fun θ ↦ ∫ g, h (gumbelSoftmaxCodeword τ (p θ) g) ∂gumbelPairPiMeasure n) θ₀ =
      ∫ g, F' θ₀ g ∂gumbelPairPiMeasure n :=
  (hasDerivAt_integral_gumbelReparam hs
    (Filter.Eventually.of_forall fun θ ↦
      aestronglyMeasurable_comp_gumbelSoftmaxCodeword τ (p θ) hh)
    (integrable_comp_gumbelSoftmaxCodeword τ (p θ₀) hh)
    hF'_meas h_bound bound_int h_diff).deriv

/-- The `N`-sample Monte Carlo gradient estimator `(1 / N) • sum_{m=1}^N grad_m`
for vector-valued (or scalar) gradient samples in `E` (Section III-C, line 307). -/
noncomputable def mcGradEstimator {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {N : ℕ} (gradSample : Fin N → E) : E :=
  (1 / (N : ℝ)) • ∑ m : Fin N, gradSample m

/-- Definitional unfolding of `mcGradEstimator`. -/
lemma mcGradEstimator_def {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {N : ℕ} (gradSample : Fin N → E) :
    mcGradEstimator gradSample = (1 / (N : ℝ)) • ∑ m : Fin N, gradSample m := by
  rw [mcGradEstimator]

/-- Unbiasedness of the `N`-sample Monte Carlo gradient estimator: for `0 < N` and identically
distributed integrable vector-valued gradient samples, the expectation of the sample average
equals the single-sample expected gradient. -/
theorem expected_mcGradEstimator {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    {N : ℕ} (hN : 0 < N) (gradSample : ℕ → Ω → E)
    (hint : Integrable (gradSample 0) P)
    (hident : ∀ m, IdentDistrib (gradSample m) (gradSample 0) P P) :
    ∫ ω, mcGradEstimator (fun m : Fin N ↦ gradSample m.1 ω) ∂P =
      ∫ ω, gradSample 0 ω ∂P := by
  simp only [mcGradEstimator_def]
  rw [integral_smul,
    integral_finsetSum Finset.univ fun m _ ↦ (hident m.1).integrable_iff.mpr hint]
  simp only [fun m : Fin N ↦ (hident m.1).integral_eq, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin]
  rw [← Nat.cast_smul_eq_nsmul ℝ N, smul_smul, one_div,
    inv_mul_cancel₀ (Nat.cast_ne_zero (R := ℝ).mpr hN.ne'), one_smul]

/-- Strong law of large numbers for the vector-valued Monte Carlo gradient estimator: for
pairwise independent, identically distributed integrable gradient samples in a Banach space `E`,
the `N`-sample average converges almost surely to the expected gradient as `N` tends to
infinity. -/
theorem mcGradEstimator_tendsto_ae {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E]
    (gradSample : ℕ → Ω → E) (hint : Integrable (gradSample 0) P)
    (hindep : Pairwise fun i j ↦ IndepFun (gradSample i) (gradSample j) P)
    (hident : ∀ m, IdentDistrib (gradSample m) (gradSample 0) P P) :
    ∀ᵐ ω ∂P, Tendsto (fun N : ℕ ↦ mcGradEstimator (fun m : Fin N ↦ gradSample m.1 ω))
      atTop (𝓝 (∫ ω', gradSample 0 ω' ∂P)) := by
  filter_upwards [strong_law_ae gradSample hint hindep hident] with ω hω
  refine hω.congr fun N ↦ ?_
  simp only [mcGradEstimator_def, Fin.sum_univ_eq_sum_range (fun m ↦ gradSample m ω),
    one_div]

/-- Unbiasedness of the Monte Carlo Gumbel-Softmax gradient estimator (Section III-C,
lines 306–307): for `0 < N` and identically distributed Gumbel noise samples `g_1, ..., g_N`
with law `gumbelPairPiMeasure n`, the expected Monte Carlo average equals
`gradient (fun theta ↦ E_{p(g)}[h(y_tau(theta, g))]) theta_0`. -/
theorem expected_mcGradEstimator_gumbelSoftmax {Ω Θ : Type*}
    [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ]
    [MeasurableSpace Θ] [BorelSpace Θ] [SecondCountableTopology Θ]
    {N n : ℕ} (hN : 0 < N) {τ : ℝ} {θ₀ : Θ} {s : Set Θ} {p : Θ → Fin n → ℝ}
    {h : (Fin n → ℝ) → ℝ} {F' : Θ → (Fin n → ℝ × ℝ) → Θ} {bound : (Fin n → ℝ × ℝ) → ℝ}
    (hs : s ∈ 𝓝 θ₀) (hh : Continuous h)
    (hF'_meas : Measurable (F' θ₀))
    (h_bound : ∀ᵐ g ∂gumbelPairPiMeasure n, ∀ θ ∈ s, ‖F' θ g‖ ≤ bound g)
    (bound_int : Integrable bound (gumbelPairPiMeasure n))
    (h_diff : ∀ᵐ g ∂gumbelPairPiMeasure n, ∀ θ ∈ s,
      HasGradientAt (fun t ↦ h (gumbelSoftmaxCodeword τ (p t) g)) (F' θ g) θ)
    (gSample : ℕ → Ω → (Fin n → ℝ × ℝ))
    (hident_g : ∀ m, IdentDistrib (gSample m) (gSample 0) P P)
    (hlaw0 : Measure.map (gSample 0) P = gumbelPairPiMeasure n) :
    ∫ ω, mcGradEstimator (fun m : Fin N ↦ F' θ₀ (gSample m.1 ω)) ∂P =
      gradient (fun θ ↦ ∫ g, h (gumbelSoftmaxCodeword τ (p θ) g) ∂gumbelPairPiMeasure n) θ₀ := by
  have hF'_int : Integrable (F' θ₀) (gumbelPairPiMeasure n) :=
    Integrable.mono' bound_int hF'_meas.aestronglyMeasurable
      (h_bound.mono fun g hg ↦ hg θ₀ (mem_of_mem_nhds hs))
  have hint0 : Integrable (fun ω ↦ F' θ₀ (gSample 0 ω)) P :=
    (integrable_map_measure hF'_meas.aestronglyMeasurable (hident_g 0).aemeasurable_fst).mp
      (hlaw0 ▸ hF'_int)
  rw [expected_mcGradEstimator hN (fun m ω ↦ F' θ₀ (gSample m ω)) hint0
    (fun m ↦ (hident_g m).comp hF'_meas)]
  change ∫ ω, F' θ₀ (gSample 0 ω) ∂P = _
  rw [← integral_map (hident_g 0).aemeasurable_fst hF'_meas.aestronglyMeasurable, hlaw0]
  exact (gradient_integral_gumbelSoftmax_eq hs hh hF'_meas.aestronglyMeasurable
    h_bound bound_int h_diff).symm

/-- Almost-sure convergence of the Monte Carlo Gumbel-Softmax gradient estimator (Section III-C,
lines 306–307): for pairwise i.i.d. Gumbel noise samples `g_m ~ gumbelPairPiMeasure n`,
`(1 / N) • sum_{m=1}^N F'(theta_0, g_m)` converges almost surely as `N -> infinity` to
`gradient (fun theta ↦ E_{p(g)}[h(y_tau(theta, g))]) theta_0`. -/
theorem mcGradEstimator_gumbelSoftmax_tendsto_ae {Ω Θ : Type*}
    [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ]
    [MeasurableSpace Θ] [BorelSpace Θ] [SecondCountableTopology Θ]
    {n : ℕ} {τ : ℝ} {θ₀ : Θ} {s : Set Θ} {p : Θ → Fin n → ℝ}
    {h : (Fin n → ℝ) → ℝ} {F' : Θ → (Fin n → ℝ × ℝ) → Θ} {bound : (Fin n → ℝ × ℝ) → ℝ}
    (hs : s ∈ 𝓝 θ₀) (hh : Continuous h)
    (hF'_meas : Measurable (F' θ₀))
    (h_bound : ∀ᵐ g ∂gumbelPairPiMeasure n, ∀ θ ∈ s, ‖F' θ g‖ ≤ bound g)
    (bound_int : Integrable bound (gumbelPairPiMeasure n))
    (h_diff : ∀ᵐ g ∂gumbelPairPiMeasure n, ∀ θ ∈ s,
      HasGradientAt (fun t ↦ h (gumbelSoftmaxCodeword τ (p t) g)) (F' θ g) θ)
    (gSample : ℕ → Ω → (Fin n → ℝ × ℝ))
    (hindep_g : Pairwise fun i j ↦ IndepFun (gSample i) (gSample j) P)
    (hident_g : ∀ m, IdentDistrib (gSample m) (gSample 0) P P)
    (hlaw0 : Measure.map (gSample 0) P = gumbelPairPiMeasure n) :
    ∀ᵐ ω ∂P, Tendsto
      (fun N : ℕ ↦ mcGradEstimator (fun m : Fin N ↦ F' θ₀ (gSample m.1 ω)))
      atTop
      (𝓝 (gradient (fun θ ↦
        ∫ g, h (gumbelSoftmaxCodeword τ (p θ) g) ∂gumbelPairPiMeasure n) θ₀)) := by
  have hint0 : Integrable (fun ω ↦ F' θ₀ (gSample 0 ω)) P :=
    (integrable_map_measure hF'_meas.aestronglyMeasurable (hident_g 0).aemeasurable_fst).mp
      (hlaw0 ▸ Integrable.mono' bound_int hF'_meas.aestronglyMeasurable
        (h_bound.mono fun g hg ↦ hg θ₀ (mem_of_mem_nhds hs)))
  have heq : ∫ ω', F' θ₀ (gSample 0 ω') ∂P =
      gradient (fun θ ↦ ∫ g, h (gumbelSoftmaxCodeword τ (p θ) g) ∂gumbelPairPiMeasure n) θ₀ := by
    rw [← integral_map (hident_g 0).aemeasurable_fst hF'_meas.aestronglyMeasurable, hlaw0]
    exact (gradient_integral_gumbelSoftmax_eq hs hh hF'_meas.aestronglyMeasurable
      h_bound bound_int h_diff).symm
  simpa only [heq] using
    mcGradEstimator_tendsto_ae (fun m ω ↦ F' θ₀ (gSample m ω)) hint0
      (fun _ _ hij ↦ (hindep_g hij).comp hF'_meas hF'_meas)
      (fun m ↦ (hident_g m).comp hF'_meas)

end ReparameterizationAndGumbelSoftmax

end Papers.arxiv_2208_05704
