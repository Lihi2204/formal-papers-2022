module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michał Balcerek, Krzysztof Burnecki,
   Samudrajit Thapa, Agnieszka Wyłomańska, Aleksei Chechkin, "Fractional Brownian motion with
   random Hurst exponent: accelerating diffusion and persistence transitions", arXiv:2206.03818
   (v1), https://arxiv.org/abs/2206.03818v1, DOI: https://doi.org/10.1063/5.0101913. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.StochasticProcess.KolmogorovContinuity.Brownian
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Probability.Moments.IntegrableExpMul
public import Papers.arxiv_2206_03818.Defs

import PaperLib.Analysis.GibbsMeasuresAs.Thermodynamics
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Constructions.Cylinders
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import TauCeti.MeasureTheory.Integral.Bind
import TauCeti.MeasureTheory.Measure.Mixture.Basic
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Borel
import TauCeti.Probability.Distributions.Gaussian.Continuity
import TauCeti.Probability.Moments.Mixture

/-!
# General Theory of Fractional Brownian Motion with Random Hurst Exponent

This module formalizes Section 2 (and the log-log MSD convexity claim of Section 5.2) of
Balcerek et al. (`arXiv:2206.03818v1`) on canonical `Mathlib`, `TauCeti`, and `PaperLib`
carriers, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2206_03818.fbmPathKernel`,
  `Papers.arxiv_2206_03818.instIsMarkovKernelFbmPathKernel`,
  `Papers.arxiv_2206_03818.isFractionalBrownianMotion_fbmPathKernel`: measurable Markov kernel on
  the continuous path space `C(ℝ≥0, ℝ)` realizing fractional Brownian motion at every `h ∈ (0, 1)`.
* `Papers.arxiv_2206_03818.exists_isFBMRE_of_law`,
  `Papers.arxiv_2206_03818.nonvacuity_isFBMRE_twoPoint`: intended-domain non-vacuity witnesses
  for `IsFBMRE` (arbitrary law supported on `(0, 1)` and concrete symmetric two-point witness).
* `Papers.arxiv_2206_03818.isFBMRE_stationary_increments`,
  `Papers.arxiv_2206_03818.isFBMRE_integral_fgnIncrement`: stationary zero-mean increments.
* `Papers.arxiv_2206_03818.isFBMRE_map_eval`,
  `Papers.arxiv_2206_03818.isFBMRE_hasLaw_eval_one`,
  `Papers.arxiv_2206_03818.isFBMRE_map_eval_eq_withDensity`,
  `Papers.arxiv_2206_03818.fbmrePDF_withDensity_eq`: Gaussian mixture marginal law and PDF.
* `Papers.arxiv_2206_03818.gaussianAbsMomentConst_eq_stdGaussianAbsMoment`,
  `Papers.arxiv_2206_03818.isFBMRE_condExp_abs_rpow`,
  `Papers.arxiv_2206_03818.isFBMRE_integral_abs_rpow`: `q`-th absolute moment via conditional
  expectation and the Hurst exponent MGF.
* `Papers.arxiv_2206_03818.isFBMRE_integral_sq`,
  `Papers.arxiv_2206_03818.isFBMRE_variance_eval`,
  `Papers.arxiv_2206_03818.convexOn_log_fbmreMSD_exp`,
  `Papers.arxiv_2206_03818.log_fbmreMSD_exp_dirac`,
  `Papers.arxiv_2206_03818.strictConvexOn_log_fbmreMSD_exp`: mean squared displacement, linear
  log-log scaling for constant Hurst parameter, and strict log-log convexity for random Hurst laws.
* `Papers.arxiv_2206_03818.isFBMRE_covariance_fgnIncrement`,
  `Papers.arxiv_2206_03818.isFBMRE_integral_fgnIncrement_mul`,
  `Papers.arxiv_2206_03818.fbmreACVF_eq_mgf`: increment autocovariance function and MGF form.

## Source correspondence

Compiled source `Chaos_text.tex` (`arXiv:2206.03818v1`):
* Section 2 (ll. 201–215): `fbmPathKernel`, `isFractionalBrownianMotion_fbmPathKernel`,
  `exists_isFBMRE_of_law`, `nonvacuity_isFBMRE_twoPoint`, `isFBMRE_stationary_increments`.
* `\label{for1}` (ll. 217–221): `isFBMRE_map_eval`, `isFBMRE_map_eval_eq_withDensity`,
  `fbmrePDF_withDensity_eq`.
* `\label{for2}`–`\label{cq}` (ll. 223–250): `gaussianAbsMomentConst_eq_stdGaussianAbsMoment`,
  `isFBMRE_condExp_abs_rpow`, `isFBMRE_integral_abs_rpow`, `mgf_id_eq_integral`.
* `\label{for3}` (ll. 252–255) and Section 5.2 (l. 825): `isFBMRE_integral_sq`,
  `isFBMRE_variance_eval`, `convexOn_log_fbmreMSD_exp`, `log_fbmreMSD_exp_dirac`,
  `strictConvexOn_log_fbmreMSD_exp`.
* `\label{for4}` (ll. 256–262): `isFBMRE_covariance_fgnIncrement`, `fbmreACVF_eq_mgf`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2206_03818

open Filter MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal Topology

/-! ### Rational-grid continuous-path regularizer and canonical FBM Markov kernel -/

section CanonicalKernel

private noncomputable def ratPt (k m : ℕ) : ℝ≥0 := (k : ℝ≥0) / ((m : ℝ≥0) + 1)

private noncomputable def qSeq (t : ℝ≥0) (n : ℕ) : ℝ≥0 :=
  ratPt (Nat.floor ((t : ℝ) * ((n : ℝ) + 1))) n

private lemma qSeq_le (t : ℝ≥0) (n : ℕ) : qSeq t n ≤ t := by
  rw [← NNReal.coe_le_coe]
  simp only [qSeq, ratPt, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_add, NNReal.coe_one]
  exact (div_le_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)).mpr (Nat.floor_le (by positivity))

private lemma sub_lt_qSeq (t : ℝ≥0) (n : ℕ) :
    (t : ℝ) - 1 / ((n : ℝ) + 1) < (qSeq t n : ℝ) := by
  simp only [qSeq, ratPt, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_add, NNReal.coe_one]
  have hlt := Nat.lt_floor_add_one ((t : ℝ) * ((n : ℝ) + 1))
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [sub_lt_iff_lt_add, ← add_div, lt_div_iff₀ hn]
  exact hlt

private lemma tendsto_qSeq (t : ℝ≥0) : Tendsto (qSeq t) atTop (𝓝 t) := by
  rw [← NNReal.tendsto_coe]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le ?_ tendsto_const_nhds
    (fun n ↦ (sub_lt_qSeq t n).le) (fun n ↦ NNReal.coe_le_coe.mpr (qSeq_le t n))
  have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) := by
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  simpa using tendsto_const_nhds.sub h0

private def GoodRatPath (ω : ℝ≥0 → ℝ) : Prop :=
  ∀ N k : ℕ, ∃ m : ℕ, ∀ k₁ m₁ k₂ m₂ : ℕ,
    ratPt k₁ m₁ ≤ N → ratPt k₂ m₂ ≤ N →
    dist (ratPt k₁ m₁) (ratPt k₂ m₂) < 1 / ((m : ℝ) + 1) →
    |ω (ratPt k₁ m₁) - ω (ratPt k₂ m₂)| < 1 / ((k : ℝ) + 1)

private lemma measurableSet_goodRatPath : MeasurableSet {ω : ℝ≥0 → ℝ | GoodRatPath ω} := by
  simp only [GoodRatPath, Set.ofPred_forall]
  refine MeasurableSet.iInter fun N ↦ MeasurableSet.iInter fun k ↦ ?_
  have hex : {ω : ℝ≥0 → ℝ | ∃ m : ℕ, ∀ k₁ m₁ k₂ m₂ : ℕ,
      ratPt k₁ m₁ ≤ N → ratPt k₂ m₂ ≤ N →
      dist (ratPt k₁ m₁) (ratPt k₂ m₂) < 1 / ((m : ℝ) + 1) →
      |ω (ratPt k₁ m₁) - ω (ratPt k₂ m₂)| < 1 / ((k : ℝ) + 1)} =
      ⋃ m : ℕ, ⋂ k₁ : ℕ, ⋂ m₁ : ℕ, ⋂ k₂ : ℕ, ⋂ m₂ : ℕ,
        {ω : ℝ≥0 → ℝ | ratPt k₁ m₁ ≤ N → ratPt k₂ m₂ ≤ N →
          dist (ratPt k₁ m₁) (ratPt k₂ m₂) < 1 / ((m : ℝ) + 1) →
          |ω (ratPt k₁ m₁) - ω (ratPt k₂ m₂)| < 1 / ((k : ℝ) + 1)} := by
    ext ω; simp
  rw [hex]
  refine MeasurableSet.iUnion fun m ↦ MeasurableSet.iInter fun k₁ ↦
    MeasurableSet.iInter fun m₁ ↦ MeasurableSet.iInter fun k₂ ↦
    MeasurableSet.iInter fun m₂ ↦ ?_
  by_cases hcond :
      ratPt k₁ m₁ ≤ N ∧ ratPt k₂ m₂ ≤ N ∧ dist (ratPt k₁ m₁) (ratPt k₂ m₂) < 1 / ((m : ℝ) + 1)
  · have hset : {ω : ℝ≥0 → ℝ | ratPt k₁ m₁ ≤ N → ratPt k₂ m₂ ≤ N →
        dist (ratPt k₁ m₁) (ratPt k₂ m₂) < 1 / ((m : ℝ) + 1) →
        |ω (ratPt k₁ m₁) - ω (ratPt k₂ m₂)| < 1 / ((k : ℝ) + 1)} =
        {ω : ℝ≥0 → ℝ | |ω (ratPt k₁ m₁) - ω (ratPt k₂ m₂)| < 1 / ((k : ℝ) + 1)} := by
      ext ω
      simp only [Set.mem_ofPred_eq]
      exact ⟨fun h ↦ h hcond.1 hcond.2.1 hcond.2.2, fun h _ _ _ ↦ h⟩
    rw [hset]
    exact measurableSet_lt (by fun_prop) measurable_const
  · have hset : {ω : ℝ≥0 → ℝ | ratPt k₁ m₁ ≤ N → ratPt k₂ m₂ ≤ N →
        dist (ratPt k₁ m₁) (ratPt k₂ m₂) < 1 / ((m : ℝ) + 1) →
        |ω (ratPt k₁ m₁) - ω (ratPt k₂ m₂)| < 1 / ((k : ℝ) + 1)} = Set.univ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]; tauto
    rw [hset]
    exact MeasurableSet.univ

private noncomputable def pathRegFun (ω : ℝ≥0 → ℝ) (t : ℝ≥0) : ℝ := by
  classical
  exact if GoodRatPath ω then limUnder atTop (fun n ↦ ω (qSeq t n)) else 0

private lemma pathRegFun_of_good {ω : ℝ≥0 → ℝ} (hω : GoodRatPath ω) (t : ℝ≥0) :
    pathRegFun ω t = limUnder atTop (fun n ↦ ω (qSeq t n)) := by
  classical
  exact ite_eq_left hω

private lemma pathRegFun_of_not_good {ω : ℝ≥0 → ℝ} (hω : ¬GoodRatPath ω) (t : ℝ≥0) :
    pathRegFun ω t = 0 := by
  classical
  exact ite_eq_right hω

private lemma tendsto_pathRegFun_of_good {ω : ℝ≥0 → ℝ} (hω : GoodRatPath ω) (t : ℝ≥0) :
    Tendsto (fun n ↦ ω (qSeq t n)) atTop (𝓝 (pathRegFun ω t)) := by
  rw [pathRegFun_of_good hω t]
  obtain ⟨N, hN⟩ := exists_nat_ge (t : ℝ)
  have hcauchy : CauchySeq (fun n ↦ ω (qSeq t n)) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
    obtain ⟨m, hm⟩ := hω N k
    have hq_cauchy := (tendsto_qSeq t).cauchySeq
    rw [Metric.cauchySeq_iff] at hq_cauchy
    obtain ⟨M, hM⟩ := hq_cauchy (1 / ((m : ℝ) + 1)) (by positivity)
    refine ⟨M, fun n hn l hl ↦ ?_⟩
    have hn_le : qSeq t n ≤ N :=
      (qSeq_le t n).trans (NNReal.coe_le_coe.mp (by simpa using hN))
    have hl_le : qSeq t l ≤ N :=
      (qSeq_le t l).trans (NNReal.coe_le_coe.mp (by simpa using hN))
    rw [Real.dist_eq]
    exact (hm _ n _ l hn_le hl_le (hM n hn l hl)).trans hk
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hcauchy
  exact tendsto_nhds_limUnder ⟨L, hL⟩

private lemma continuous_pathRegFun (ω : ℝ≥0 → ℝ) : Continuous (pathRegFun ω) := by
  by_cases hω : GoodRatPath ω
  · rw [Metric.continuous_iff]
    intro t₀ ε hε
    obtain ⟨N, hN⟩ := exists_nat_ge ((t₀ : ℝ) + 1)
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (half_pos hε)
    obtain ⟨m, hm⟩ := hω N k
    refine ⟨min 1 (1 / (2 * ((m : ℝ) + 1))), lt_min one_pos (by positivity), fun t ht ↦ ?_⟩
    have ht1 : dist t t₀ < 1 := lt_of_lt_of_le ht (min_le_left _ _)
    have htm : dist t t₀ < 1 / (2 * ((m : ℝ) + 1)) := lt_of_lt_of_le ht (min_le_right _ _)
    have ht_le : (t : ℝ) ≤ N := by
      have hdist := abs_sub_lt_iff.mp (NNReal.dist_eq t t₀ ▸ ht1)
      linarith
    have ht₀_le : (t₀ : ℝ) ≤ N := by linarith
    have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hgap : (1 / ((m : ℝ) + 1) - dist t t₀) / 2 > 0 := by
      have h2 : dist t t₀ < 1 / ((m : ℝ) + 1) := by
        calc dist t t₀ < 1 / (2 * ((m : ℝ) + 1)) := htm
          _ < 1 / ((m : ℝ) + 1) := by gcongr; linarith
      linarith
    have hq_t : ∀ᶠ n in atTop, dist (qSeq t n) t < (1 / ((m : ℝ) + 1) - dist t t₀) / 2 :=
      (tendsto_qSeq t).eventually (Metric.ball_mem_nhds t hgap)
    have hq_t₀ : ∀ᶠ n in atTop, dist (qSeq t₀ n) t₀ < (1 / ((m : ℝ) + 1) - dist t t₀) / 2 :=
      (tendsto_qSeq t₀).eventually (Metric.ball_mem_nhds t₀ hgap)
    have hbound : ∀ᶠ n in atTop,
        dist (ω (qSeq t n)) (ω (qSeq t₀ n)) ≤ 1 / ((k : ℝ) + 1) := by
      filter_upwards [hq_t, hq_t₀] with n hn hn₀
      have hqn : qSeq t n ≤ N := (qSeq_le t n).trans (NNReal.coe_le_coe.mp (by simpa using ht_le))
      have hqn₀ : qSeq t₀ n ≤ N :=
        (qSeq_le t₀ n).trans (NNReal.coe_le_coe.mp (by simpa using ht₀_le))
      have hdist : dist (qSeq t n) (qSeq t₀ n) < 1 / ((m : ℝ) + 1) := by
        calc dist (qSeq t n) (qSeq t₀ n)
            ≤ dist (qSeq t n) t + dist t t₀ + dist t₀ (qSeq t₀ n) := dist_triangle4 _ _ _ _
          _ < (1 / ((m : ℝ) + 1) - dist t t₀) / 2 + dist t t₀ +
                (1 / ((m : ℝ) + 1) - dist t t₀) / 2 := by
              rw [dist_comm t₀ (qSeq t₀ n)]; gcongr
          _ = 1 / ((m : ℝ) + 1) := by
              have hhalf : ∀ x y : ℝ, (x - y) / 2 + y + (x - y) / 2 = x := fun x y ↦ by ring
              exact hhalf _ _
      rw [Real.dist_eq]
      exact (hm _ n _ n hqn hqn₀ hdist).le
    have hlim_dist : Tendsto (fun n ↦ dist (ω (qSeq t n)) (ω (qSeq t₀ n))) atTop
        (𝓝 (dist (pathRegFun ω t) (pathRegFun ω t₀))) :=
      (tendsto_pathRegFun_of_good hω t).dist (tendsto_pathRegFun_of_good hω t₀)
    have hle : dist (pathRegFun ω t) (pathRegFun ω t₀) ≤ 1 / ((k : ℝ) + 1) :=
      le_of_tendsto hlim_dist hbound
    linarith
  · have hzero : pathRegFun ω = fun _ ↦ 0 := funext (pathRegFun_of_not_good hω)
    rw [hzero]
    exact continuous_const

private noncomputable def pathReg (ω : ℝ≥0 → ℝ) : C(ℝ≥0, ℝ) :=
  ContinuousMap.mk (pathRegFun ω) (continuous_pathRegFun ω)

private lemma measurable_pathReg : Measurable pathReg := by
  classical
  rw [ContinuousMap.measurable_iff_eval]
  intro t
  have hmeas : ∀ n : ℕ, Measurable (fun ω : ℝ≥0 → ℝ ↦ if GoodRatPath ω then ω (qSeq t n) else 0) :=
    fun n ↦ Measurable.ite measurableSet_goodRatPath (measurable_pi_apply _) measurable_const
  refine measurable_of_tendsto_metrizable hmeas (tendsto_pi_nhds.mpr fun ω ↦ ?_)
  by_cases hω : GoodRatPath ω
  · simp only [hω, ↓reduceIte, pathReg, ContinuousMap.coe_mk]
    exact tendsto_pathRegFun_of_good hω t
  · simp only [hω, ↓reduceIte, pathReg, ContinuousMap.coe_mk, pathRegFun_of_not_good hω t]
    exact tendsto_const_nhds

private lemma pathReg_eq_of_ratPt_eq {ω₁ ω₂ : ℝ≥0 → ℝ}
    (h : ∀ k m : ℕ, ω₁ (ratPt k m) = ω₂ (ratPt k m)) :
    pathReg ω₁ = pathReg ω₂ := by
  have hgood : GoodRatPath ω₁ ↔ GoodRatPath ω₂ := by
    simp only [GoodRatPath, h]
  ext t
  by_cases h₂ : GoodRatPath ω₂
  · have h₁ : GoodRatPath ω₁ := hgood.mpr h₂
    simp only [pathReg, ContinuousMap.coe_mk, pathRegFun_of_good h₁, pathRegFun_of_good h₂]
    have hfun : (fun n ↦ ω₁ (qSeq t n)) = fun n ↦ ω₂ (qSeq t n) := funext fun n ↦ h _ _
    rw [hfun]
  · have h₁ : ¬GoodRatPath ω₁ := fun h₁ ↦ h₂ (hgood.mp h₁)
    simp only [pathReg, ContinuousMap.coe_mk, pathRegFun_of_not_good h₁,
      pathRegFun_of_not_good h₂]

private lemma pathReg_of_continuous {f : ℝ≥0 → ℝ} (hf : Continuous f) :
    pathReg f = ContinuousMap.mk f hf := by
  have hgood : GoodRatPath f := by
    intro N k
    have hu : UniformContinuousOn f (Set.Icc (0 : ℝ≥0) N) :=
      isCompact_Icc.uniformContinuousOn_of_continuous hf.continuousOn
    rw [Metric.uniformContinuousOn_iff] at hu
    obtain ⟨δ, hδ, hdu⟩ := hu (1 / ((k : ℝ) + 1)) (by positivity)
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hδ
    refine ⟨m, fun k₁ m₁ k₂ m₂ hk₁ hk₂ hdist ↦ ?_⟩
    rw [← Real.dist_eq]
    exact hdu _ ⟨zero_le, hk₁⟩ _ ⟨zero_le, hk₂⟩ (hdist.trans hm)
  ext t
  simp only [pathReg, ContinuousMap.coe_mk]
  have h1 : Tendsto (fun n ↦ f (qSeq t n)) atTop (𝓝 (pathRegFun f t)) :=
    tendsto_pathRegFun_of_good hgood t
  have h2 : Tendsto (fun n ↦ f (qSeq t n)) atTop (𝓝 (f t)) :=
    hf.continuousAt.tendsto.comp (tendsto_qSeq t)
  exact tendsto_nhds_unique h1 h2

private noncomputable def clampHurst (h : ℝ) : Set.Ioo (0 : ℝ) 1 :=
  if hh : h ∈ Set.Ioo (0 : ℝ) 1 then ⟨h, hh⟩ else ⟨1 / 2, by norm_num⟩

private lemma clampHurst_eq_of_mem {h : ℝ} (hh : h ∈ Set.Ioo (0 : ℝ) 1) :
    clampHurst h = ⟨h, hh⟩ := by
  simp [clampHurst, hh]

private lemma measurable_clampHurst : Measurable clampHurst := by
  rw [← (MeasurableEmbedding.subtype_coe measurableSet_Ioo).measurable_comp_iff]
  have hcoe : (Subtype.val ∘ clampHurst) =
      fun h : ℝ ↦ if h ∈ Set.Ioo (0 : ℝ) 1 then h else 1 / 2 := by
    ext h; simp [clampHurst]; split_ifs <;> rfl
  rw [hcoe]
  exact Measurable.ite measurableSet_Ioo measurable_id measurable_const

private noncomputable def fbmRawLaw (u : Set.Ioo (0 : ℝ) 1) : Measure (ℝ≥0 → ℝ) :=
  gaussianProcessLaw (fun _ : ℝ≥0 ↦ (0 : ℝ)) (fbmCov u.1)
    (isCovarianceKernel_fbmCov u.2.1 u.2.2.le)

private lemma continuous_fbmCov_entry (s t : ℝ≥0) :
    Continuous (fun u : Set.Ioo (0 : ℝ) 1 ↦ fbmCov u.1 s t) := by
  have hrpow (x : ℝ≥0) : Continuous (fun u : Set.Ioo (0 : ℝ) 1 ↦ (x : ℝ) ^ (2 * u.1)) := by
    by_cases hx : x = 0
    · subst hx
      have h0 : (fun u : Set.Ioo (0 : ℝ) 1 ↦ ((0 : ℝ≥0) : ℝ) ^ (2 * u.1)) = fun _ ↦ 0 := by
        ext u
        simp [Real.zero_rpow (by linarith [u.2.1] : 2 * u.1 ≠ 0)]
      rw [h0]
      exact continuous_const
    · have hxpos : (x : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr hx
      exact continuous_const.rpow (continuous_const.mul continuous_subtype_val) fun _ ↦ Or.inl hxpos
  have hdiff : Continuous (fun u : Set.Ioo (0 : ℝ) 1 ↦ |(t : ℝ) - (s : ℝ)| ^ (2 * u.1)) := by
    by_cases hst : (t : ℝ) = (s : ℝ)
    · have h0 : (fun u : Set.Ioo (0 : ℝ) 1 ↦ |(t : ℝ) - (s : ℝ)| ^ (2 * u.1)) = fun _ ↦ 0 := by
        ext u
        simp [hst, Real.zero_rpow (by linarith [u.2.1] : 2 * u.1 ≠ 0)]
      rw [h0]
      exact continuous_const
    · exact continuous_const.rpow (continuous_const.mul continuous_subtype_val)
        fun _ ↦ Or.inl (abs_ne_zero.mpr (sub_ne_zero.mpr hst))
  simp_rw [fbmCov_apply]
  exact continuous_const.mul (((hrpow s).add (hrpow t)).sub hdiff)

private lemma measurable_fbmRawLaw : Measurable fbmRawLaw := by
  have (u : Set.Ioo (0 : ℝ) 1) : IsProbabilityMeasure (fbmRawLaw u) := by
    dsimp [fbmRawLaw]; infer_instance
  refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
    generateFrom_measurableCylinders.symm isPiSystem_measurableCylinders ?_
  intro c hc
  rw [mem_measurableCylinders] at hc
  obtain ⟨I, S, hS, rfl⟩ := hc
  have hcyl : (fun u : Set.Ioo (0 : ℝ) 1 ↦ fbmRawLaw u (cylinder I S)) =
      fun u ↦ gaussianProjectiveFamily (fun _ : ℝ≥0 ↦ (0 : ℝ)) (fbmCov u.1) I S := by
    ext u; exact gaussianProcessLaw_cylinder (fun _ : ℝ≥0 ↦ (0 : ℝ)) (fbmCov u.1) _ I hS
  rw [hcyl]
  refine (Measure.measurable_coe hS).comp ?_
  have hcont_mg : Continuous (fun u : Set.Ioo (0 : ℝ) 1 ↦
      (multivariateGaussian (WithLp.toLp 2 (I.restrict (fun _ : ℝ≥0 ↦ (0 : ℝ))))
        (Matrix.of fun i j : I ↦ fbmCov u.1 i j)).toProbabilityMeasure) := by
    refine Continuous.multivariateGaussian continuous_const ?_ fun u ↦
      isCovarianceKernel_fbmCov u.2.1 u.2.2.le I
    exact continuous_pi fun i ↦ continuous_pi fun j ↦ continuous_fbmCov_entry i.1 j.1
  have hcont_fam : Continuous (fun u : Set.Ioo (0 : ℝ) 1 ↦
      (gaussianProjectiveFamily (fun _ : ℝ≥0 ↦ (0 : ℝ)) (fbmCov u.1) I).toProbabilityMeasure) := by
    let e : EuclideanSpace ℝ I → I → ℝ := ⇑(MeasurableEquiv.toLp 2 (I → ℝ)).symm
    have he_cont : Continuous e :=
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : I ↦ ℝ)).continuous
    have hmap := ProbabilityMeasure.continuous_map he_cont |>.comp hcont_mg
    refine hmap.congr fun u ↦ ?_
    ext T hT
    simp [gaussianProjectiveFamily_def, ProbabilityMeasure.toMeasure_map, e]
  exact (Continuous.measurable_probabilityMeasure hcont_fam).subtype_val

/-- Canonical Markov kernel on `C(ℝ≥0, ℝ)` whose fiber at every `h ∈ (0, 1)` is the law of a
continuous fractional Brownian motion with Hurst exponent `h`. -/
noncomputable def fbmPathKernel : Kernel ℝ C(ℝ≥0, ℝ) where
  toFun h := (fbmRawLaw (clampHurst h)).map pathReg
  measurable' :=
    (Measure.measurable_map pathReg measurable_pathReg).comp
      (measurable_fbmRawLaw.comp measurable_clampHurst)

/-- `fbmPathKernel` is a Markov kernel. -/
instance instIsMarkovKernelFbmPathKernel : IsMarkovKernel fbmPathKernel where
  isProbabilityMeasure h := by
    change IsProbabilityMeasure ((fbmRawLaw (clampHurst h)).map pathReg)
    have : IsProbabilityMeasure (fbmRawLaw (clampHurst h)) := by
      dsimp [fbmRawLaw]; infer_instance
    have : AEMeasurable pathReg (fbmRawLaw (clampHurst h)) := measurable_pathReg.aemeasurable
    infer_instance

private lemma covariance_congr_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f₁ f₂ g₁ g₂ : Ω → ℝ} (hf : f₁ =ᵐ[P] f₂) (hg : g₁ =ᵐ[P] g₂) :
    cov[f₁, g₁; P] = cov[f₂, g₂; P] := by
  simp only [covariance, integral_congr_ae hf, integral_congr_ae hg]
  refine integral_congr_ae ?_
  filter_upwards [hf, hg] with ω hωf hωg
  rw [hωf, hωg]

/-- For every `h ∈ (0, 1)`, the canonical coordinate process on `C(ℝ≥0, ℝ)` under
`fbmPathKernel h` is a fractional Brownian motion with Hurst exponent `h`. -/
theorem isFractionalBrownianMotion_fbmPathKernel {h : ℝ} (hh : h ∈ Set.Ioo (0 : ℝ) 1) :
    IsFractionalBrownianMotion h (fun t (γ : C(ℝ≥0, ℝ)) ↦ γ t) (fbmPathKernel h) := by
  obtain ⟨Q, hQ, X, hX_fbm, hX_cont, _, _⟩ :=
    exists_continuous_isFractionalBrownianMotion hh.1 hh.2.le
  let Z : ℝ≥0 → (ℝ≥0 → ℝ) → ℝ := fun t ω ↦ (hX_fbm.aemeasurable t).mk (X t) ω
  have hZ_meas : ∀ t, Measurable (Z t) := fun t ↦ (hX_fbm.aemeasurable t).measurable_mk
  have hXZ : ∀ t, X t =ᵐ[Q] Z t := fun t ↦ (hX_fbm.aemeasurable t).ae_eq_mk
  have hZ_gp : IsGaussianProcess Z Q := hX_fbm.isGaussianProcess.congr hXZ
  have hZ_mean : ∀ t, ∫ ω, Z t ω ∂Q = 0 := fun t ↦ by
    rw [← integral_congr_ae (hXZ t), hX_fbm.integral_eval t]
  have hZ_cov : ∀ s t, cov[Z s, Z t; Q] = fbmCov h s t := fun s t ↦ by
    have heq (r : ℝ≥0) : cov[Z r, Z t; Q] = cov[X r, Z t; Q] :=
      covariance_congr_ae (hXZ r).symm EventuallyEq.rfl
    rw [heq s, covariance_congr_ae EventuallyEq.rfl (hXZ t).symm,
      hX_fbm.covariance_eval s t]
  obtain ⟨hK, hQ_law⟩ := map_eq_gaussianProcessLaw_of_isGaussianProcess hZ_meas hZ_gp hZ_mean hZ_cov
  have hlaw_eq : fbmRawLaw ⟨h, hh⟩ = Q.map (fun ω t ↦ Z t ω) := by
    rw [hQ_law]
    rfl
  have hXCont_aem :
      AEMeasurable (fun ω ↦ ContinuousMap.mk (fun t ↦ X t ω) (hX_cont ω)) Q := by
    have hcomp_meas : Measurable (fun ω ↦ pathReg (fun t ↦ Z t ω)) :=
      measurable_pathReg.comp (measurable_pi_iff.mpr hZ_meas)
    refine ⟨_, hcomp_meas, ?_⟩
    have hrat : ∀ᵐ ω ∂Q, ∀ p : ℕ × ℕ, Z (ratPt p.1 p.2) ω = X (ratPt p.1 p.2) ω :=
      ae_all_iff.mpr fun p ↦ (hXZ (ratPt p.1 p.2)).symm
    filter_upwards [hrat] with ω hω
    refine (Eq.symm ?_)
    calc pathReg (fun t ↦ Z t ω)
        = pathReg (fun t ↦ X t ω) := pathReg_eq_of_ratPt_eq fun k m ↦ hω (k, m)
      _ = ContinuousMap.mk (fun t ↦ X t ω) (hX_cont ω) := pathReg_of_continuous (hX_cont ω)
  have hkern_eq :
      fbmPathKernel h = Q.map (fun ω ↦ ContinuousMap.mk (fun t ↦ X t ω) (hX_cont ω)) := by
    change (fbmRawLaw (clampHurst h)).map pathReg = _
    rw [clampHurst_eq_of_mem hh, hlaw_eq,
      Measure.map_map measurable_pathReg (measurable_pi_iff.mpr hZ_meas)]
    refine Measure.map_congr ?_
    have hrat : ∀ᵐ ω ∂Q, ∀ p : ℕ × ℕ, Z (ratPt p.1 p.2) ω = X (ratPt p.1 p.2) ω :=
      ae_all_iff.mpr fun p ↦ (hXZ (ratPt p.1 p.2)).symm
    filter_upwards [hrat] with ω hω
    calc pathReg (fun t ↦ Z t ω)
        = pathReg (fun t ↦ X t ω) := pathReg_eq_of_ratPt_eq fun k m ↦ hω (k, m)
      _ = ContinuousMap.mk (fun t ↦ X t ω) (hX_cont ω) := pathReg_of_continuous (hX_cont ω)
  rw [hkern_eq]
  refine
    { isGaussianProcess := ⟨fun I ↦ ?_⟩
      integral_eval := fun t ↦ ?_
      covariance_eval := fun s t ↦ ?_
      ae_continuous := .of_forall fun γ ↦ γ.continuous }
  · have hproj : Measurable (fun (γ : C(ℝ≥0, ℝ)) ↦ I.restrict (fun t ↦ γ t)) :=
      measurable_pi_iff.mpr fun i ↦ ContinuousMap.measurable_eval i.1
    refine ⟨hproj.aemeasurable, ?_⟩
    rw [AEMeasurable.map_map_of_aemeasurable hproj.aemeasurable hXCont_aem]
    exact (hX_fbm.isGaussianProcess.hasGaussianLaw I).isGaussian_map
  · rw [integral_map hXCont_aem (ContinuousMap.measurable_eval t).aestronglyMeasurable]
    exact hX_fbm.integral_eval t
  · rw [covariance_map (ContinuousMap.measurable_eval s).aestronglyMeasurable
      (ContinuousMap.measurable_eval t).aestronglyMeasurable hXCont_aem]
    exact hX_fbm.covariance_eval s t

/-- **Intended-domain non-vacuity of `IsFBMRE`**: every probability measure `μ` on `ℝ` supported on
`(0, 1)` is realized as the Hurst exponent law of an FBMRE on `ℝ × C(ℝ≥0, ℝ)`. -/
theorem exists_isFBMRE_of_law {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : μ (Set.Ioo (0 : ℝ) 1)ᶜ = 0) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (H : Ω → ℝ) (X : ℝ≥0 → Ω → ℝ),
      IsFBMRE H X P ∧ P.map H = μ := by
  refine ⟨ℝ × C(ℝ≥0, ℝ), inferInstance, μ ⊗ₘ fbmPathKernel, Prod.fst, fun t ω ↦ ω.2 t, ?_, ?_⟩
  · refine
      { isProbabilityMeasure := inferInstance
        measurable_hurst := measurable_fst
        hurst_mem_Ioo := Measure.ae_compProd_of_ae_fst fbmPathKernel measurableSet_Ioo
          (ae_iff.mpr hμ)
        measurable_process := fun t ↦ (ContinuousMap.measurable_eval t).comp measurable_snd
        continuous_paths := fun ω ↦ ω.2.continuous
        exists_condKernel := ⟨fbmPathKernel, instIsMarkovKernelFbmPathKernel, ?_, ?_⟩ }
    · have hid : (fun ω : ℝ × C(ℝ≥0, ℝ) ↦
          (ω.1, ContinuousMap.mk (fun t ↦ ω.2 t) ω.2.continuous)) = id := by
        ext ω <;> rfl
      have hfst : (μ ⊗ₘ fbmPathKernel).map Prod.fst = μ := Measure.fst_compProd μ fbmPathKernel
      rw [hid, Measure.map_id, hfst]
    · have hfst : (μ ⊗ₘ fbmPathKernel).map Prod.fst = μ := Measure.fst_compProd μ fbmPathKernel
      rw [hfst]
      filter_upwards [ae_iff.mpr hμ] with h hh
      exact isFractionalBrownianMotion_fbmPathKernel hh
  · exact Measure.fst_compProd μ fbmPathKernel

/-- **Concrete non-vacuity of `IsFBMRE`**: there exists an FBMRE on `ℝ × C(ℝ≥0, ℝ)` whose random
Hurst exponent follows the symmetric non-degenerate two-point law
`twoPointHurstMeasure (1 / 4) (3 / 4) (1 / 2)` supported on `{1 / 4, 3 / 4} ⊆ (0, 1)`. -/
theorem nonvacuity_isFBMRE_twoPoint :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (H : Ω → ℝ) (X : ℝ≥0 → Ω → ℝ),
      IsFBMRE H X P ∧ P.map H = twoPointHurstMeasure (1 / 4) (3 / 4) (1 / 2) := by
  have : IsProbabilityMeasure (twoPointHurstMeasure (1 / 4) (3 / 4) (1 / 2)) := by
    refine ⟨?_⟩
    simp only [twoPointHurstMeasure_apply, add_apply, smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.mem_univ, Set.indicator_of_mem, Pi.one_apply,
      mul_one]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  have hsupp : twoPointHurstMeasure (1 / 4) (3 / 4) (1 / 2) (Set.Ioo (0 : ℝ) 1)ᶜ = 0 := by
    simp [twoPointHurstMeasure_apply, Measure.dirac_apply']
    norm_num
  exact exists_isFBMRE_of_law hsupp

end CanonicalKernel

/-! ### Path law, stationary increments, and marginal PDF -/

section MarginalsAndStationarity

private def pathOf {Ω : Type*} {mΩ : MeasurableSpace Ω} {H : Ω → ℝ}
    {X : ℝ≥0 → Ω → ℝ} {P : Measure Ω} (hX : IsFBMRE H X P) (ω : Ω) : C(ℝ≥0, ℝ) :=
  ContinuousMap.mk (fun t ↦ X t ω) (hX.continuous_paths ω)

private lemma measurable_pathOf {Ω : Type*} {mΩ : MeasurableSpace Ω} {H : Ω → ℝ}
    {X : ℝ≥0 → Ω → ℝ} {P : Measure Ω} (hX : IsFBMRE H X P) :
    Measurable (pathOf hX) :=
  ContinuousMap.measurable_iff_eval.mpr hX.measurable_process

private lemma isProbabilityMeasure_map_hurst {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {H : Ω → ℝ} {X : ℝ≥0 → Ω → ℝ} {P : Measure Ω} (hX : IsFBMRE H X P) :
    IsProbabilityMeasure (P.map H) := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  exact ⟨by rw [Measure.map_apply hX.measurable_hurst MeasurableSet.univ,
    Set.preimage_univ, measure_univ]⟩

private lemma map_hurst_compl_Ioo_eq_zero {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {H : Ω → ℝ} {X : ℝ≥0 → Ω → ℝ} {P : Measure Ω} (hX : IsFBMRE H X P) :
    (P.map H) (Set.Ioo (0 : ℝ) 1)ᶜ = 0 := by
  rw [Measure.map_apply hX.measurable_hurst measurableSet_Ioo.compl]
  exact ae_iff.mp hX.hurst_mem_Ioo

private lemma ae_hurst_mem_Ioo {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {H : Ω → ℝ} {X : ℝ≥0 → Ω → ℝ} {P : Measure Ω} (hX : IsFBMRE H X P) :
    ∀ᵐ h ∂(P.map H), h ∈ Set.Ioo (0 : ℝ) 1 :=
  ae_iff.mpr (map_hurst_compl_Ioo_eq_zero hX)

private lemma map_pathOf_eq_bind {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {H : Ω → ℝ} {X : ℝ≥0 → Ω → ℝ} {P : Measure Ω} (hX : IsFBMRE H X P)
    {κ : Kernel ℝ C(ℝ≥0, ℝ)} [IsMarkovKernel κ]
    (hκ : P.map (fun ω ↦ (H ω, pathOf hX ω)) = (P.map H) ⊗ₘ κ) :
    P.map (pathOf hX) = (P.map H).bind κ := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have : IsProbabilityMeasure (P.map H) := isProbabilityMeasure_map_hurst hX
  have hsnd : (P.map (fun ω ↦ (H ω, pathOf hX ω))).snd = P.map (pathOf hX) := by
    change (P.map (fun ω ↦ (H ω, pathOf hX ω))).map Prod.snd = P.map (pathOf hX)
    rw [Measure.map_map measurable_snd (hX.measurable_hurst.prodMk (measurable_pathOf hX))]
    rfl
  rw [← hsnd, hκ, Measure.snd_compProd]

private lemma fbmCov_increment_cov (h : ℝ) (s t τ Δ : ℝ≥0) :
    fbmCov h (s + τ + Δ) (t + τ + Δ) - fbmCov h (s + τ + Δ) (t + τ) -
        (fbmCov h (s + τ) (t + τ + Δ) - fbmCov h (s + τ) (t + τ)) =
      fgnACVF h |(t : ℝ) - (s : ℝ)| (Δ : ℝ) := by
  simp only [fbmCov_apply, fgnACVF_apply, NNReal.coe_add]
  have h1 : (t : ℝ) + (τ : ℝ) + (Δ : ℝ) - ((s : ℝ) + (τ : ℝ) + (Δ : ℝ)) =
      (t : ℝ) - (s : ℝ) := by ring
  have h2 : (t : ℝ) + (τ : ℝ) - ((s : ℝ) + (τ : ℝ) + (Δ : ℝ)) =
      (t : ℝ) - (s : ℝ) - (Δ : ℝ) := by ring
  have h3 : (t : ℝ) + (τ : ℝ) + (Δ : ℝ) - ((s : ℝ) + (τ : ℝ)) =
      (t : ℝ) - (s : ℝ) + (Δ : ℝ) := by ring
  have h4 : (t : ℝ) + (τ : ℝ) - ((s : ℝ) + (τ : ℝ)) =
      (t : ℝ) - (s : ℝ) := by ring
  rw [h1, h2, h3, h4]
  set u : ℝ := (t : ℝ) - (s : ℝ)
  rcases le_or_gt 0 u with hu | hu
  · rw [abs_of_nonneg hu, abs_of_nonneg (by positivity : 0 ≤ u + (Δ : ℝ))]
    ring
  · have hneg1 : -u + (Δ : ℝ) = -(u - (Δ : ℝ)) := by ring
    have hneg2 : -u - (Δ : ℝ) = -(u + (Δ : ℝ)) := by ring
    rw [abs_of_neg hu, hneg1, hneg2, abs_neg,
      abs_of_neg (by linarith [Δ.coe_nonneg] : u - (Δ : ℝ) < 0)]
    ring

private lemma fbm_fgnIncrement_map_finset_eq {h : ℝ} {μ : Measure C(ℝ≥0, ℝ)}
    (hμ : IsFractionalBrownianMotion h (fun t (γ : C(ℝ≥0, ℝ)) ↦ γ t) μ)
    (Δ τ : ℝ≥0) (I : Finset ℝ≥0) :
    μ.map (fun (γ : C(ℝ≥0, ℝ)) (i : I) ↦ fgnIncrement (fun t γ ↦ γ t) Δ (i.1 + τ) γ) =
      gaussianProjectiveFamily (fun _ : ℝ≥0 ↦ (0 : ℝ))
        (fun s t : ℝ≥0 ↦ fgnACVF h |(t : ℝ) - (s : ℝ)| (Δ : ℝ)) I := by
  have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  let Y : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ := fun t γ ↦ fgnIncrement (fun r γ ↦ γ r) Δ (t + τ) γ
  have hY_meas : ∀ t, Measurable (Y t) := fun t ↦
    (ContinuousMap.measurable_eval (t + τ + Δ)).sub (ContinuousMap.measurable_eval (t + τ))
  have hY_gp : IsGaussianProcess Y μ := by
    refine hμ.isGaussianProcess.of_isGaussianProcess fun t ↦ ?_
    classical
    let J : Finset ℝ≥0 := {t + τ + Δ, t + τ}
    refine ⟨J,
      ContinuousLinearMap.proj ⟨t + τ + Δ, Finset.mem_insert_self _ _⟩ -
        ContinuousLinearMap.proj ⟨t + τ, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩,
      fun γ ↦ ?_⟩
    simp [Y, fgnIncrement_apply, J]
  have hY_mean : ∀ t, ∫ γ, Y t γ ∂μ = 0 := fun t ↦ by
    simp only [Y, fgnIncrement_apply]
    rw [integral_sub (hμ.integrable_eval (t + τ + Δ)) (hμ.integrable_eval (t + τ)),
      hμ.integral_eval, hμ.integral_eval, sub_self]
  have hY_cov : ∀ s t, cov[Y s, Y t; μ] = fgnACVF h |(t : ℝ) - (s : ℝ)| (Δ : ℝ) := fun s t ↦ by
    have hm1 := (hμ.isGaussianProcess.hasGaussianLaw_eval (s + τ + Δ)).memLp_two
    have hm2 := (hμ.isGaussianProcess.hasGaussianLaw_eval (s + τ)).memLp_two
    have hm3 := (hμ.isGaussianProcess.hasGaussianLaw_eval (t + τ + Δ)).memLp_two
    have hm4 := (hμ.isGaussianProcess.hasGaussianLaw_eval (t + τ)).memLp_two
    change cov[(fun γ : C(ℝ≥0, ℝ) ↦ γ (s + τ + Δ)) - (fun γ ↦ γ (s + τ)),
      (fun γ ↦ γ (t + τ + Δ)) - (fun γ ↦ γ (t + τ)); μ] = _
    rw [covariance_sub_left hm1 hm2 (hm3.sub hm4),
      covariance_sub_right hm1 hm3 hm4, covariance_sub_right hm2 hm3 hm4,
      hμ.covariance_eval, hμ.covariance_eval, hμ.covariance_eval, hμ.covariance_eval,
      fbmCov_increment_cov]
  obtain ⟨hK, hlaw⟩ := map_eq_gaussianProcessLaw_of_isGaussianProcess hY_meas hY_gp hY_mean hY_cov
  have hmap_comp :
      μ.map (I.restrict ∘ fun γ t ↦ Y t γ) = (μ.map (fun γ t ↦ Y t γ)).map I.restrict :=
    (Measure.map_map (measurable_pi_iff.mpr fun (i : I) ↦ measurable_pi_apply i.1)
      (measurable_pi_iff.mpr hY_meas)).symm
  change μ.map (I.restrict ∘ fun γ t ↦ Y t γ) = _
  rw [hmap_comp, hlaw, map_restrict_gaussianProcessLaw]

/-- **Finite-dimensional stationary increments of FBMRE**: for any step `Δ : ℝ≥0`, lag shift
`τ : ℝ≥0`, and finite index set `I : Finset ℝ≥0`, the shifted increment vector
`(b_ℋ^Δ(t + τ))_{t ∈ I}` has the same joint law as `(b_ℋ^Δ(t))_{t ∈ I}`. -/
theorem isFBMRE_stationary_fgnIncrement_finset {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {H : Ω → ℝ} {X : ℝ≥0 → Ω → ℝ} {P : Measure Ω} (hX : IsFBMRE H X P)
    (Δ τ : ℝ≥0) (I : Finset ℝ≥0) :
    P.map (fun ω (i : I) ↦ fgnIncrement X Δ (i.1 + τ) ω) =
      P.map (fun ω (i : I) ↦ fgnIncrement X Δ i.1 ω) := by
  obtain ⟨κ, hκ_markov, hκ_prod, hκ_fbm⟩ := hX.exists_condKernel
  have hpath := map_pathOf_eq_bind hX hκ_prod
  have hmeas_eval (σ : ℝ≥0) :
      Measurable (fun (γ : C(ℝ≥0, ℝ)) (i : I) ↦ fgnIncrement (fun t γ ↦ γ t) Δ (i.1 + σ) γ) :=
    measurable_pi_iff.mpr fun i ↦
      (ContinuousMap.measurable_eval (i.1 + σ + Δ)).sub (ContinuousMap.measurable_eval (i.1 + σ))
  have hmap_eq (σ : ℝ≥0) :
      P.map (fun ω (i : I) ↦ fgnIncrement X Δ (i.1 + σ) ω) =
        (P.map H).bind (fun h ↦
          (κ h).map (fun γ (i : I) ↦ fgnIncrement (fun t γ ↦ γ t) Δ (i.1 + σ) γ)) := by
    have hcomp : (fun ω (i : I) ↦ fgnIncrement X Δ (i.1 + σ) ω) =
        (fun (γ : C(ℝ≥0, ℝ)) (i : I) ↦ fgnIncrement (fun t γ ↦ γ t) Δ (i.1 + σ) γ) ∘
          pathOf hX := rfl
    rw [hcomp, ← Measure.map_map (hmeas_eval σ) (measurable_pathOf hX), hpath,
      Measure.map_bind κ.aemeasurable (hmeas_eval σ).aemeasurable]
  rw [hmap_eq τ]
  have h0 : P.map (fun ω (i : I) ↦ fgnIncrement X Δ i.1 ω) =
      P.map (fun ω (i : I) ↦ fgnIncrement X Δ (i.1 + 0) ω) := by simp
  rw [h0, hmap_eq 0]
  refine Measure.bind_congr_right ?_
  filter_upwards [hκ_fbm] with h hfbm
  rw [fbm_fgnIncrement_map_finset_eq hfbm Δ τ I,
    fbm_fgnIncrement_map_finset_eq hfbm Δ 0 I]

/-- **Stationary increments of FBMRE** (Section 2, l. 215): for every step `Δ : ℝ≥0` and times
`s t : ℝ≥0`, `X (s + Δ) - X s` and `X (t + Δ) - X t` have the same distribution. -/
theorem isFBMRE_stationary_increments {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {H : Ω → ℝ} {X : ℝ≥0 → Ω → ℝ} {P : Measure Ω} (hX : IsFBMRE H X P)
    (s t Δ : ℝ≥0) :
    P.map (fun ω ↦ fgnIncrement X Δ s ω) = P.map (fun ω ↦ fgnIncrement X Δ t ω) := by
  have hfin (τ : ℝ≥0) :
      P.map (fun ω ↦ fgnIncrement X Δ τ ω) =
        (P.map (fun ω (i : ({0} : Finset ℝ≥0)) ↦ fgnIncrement X Δ (i.1 + τ) ω)).map
          (fun v ↦ v ⟨0, Finset.mem_singleton_self 0⟩) := by
    have hmeas : Measurable (fun ω (i : ({0} : Finset ℝ≥0)) ↦ fgnIncrement X Δ (i.1 + τ) ω) :=
      measurable_pi_iff.mpr fun i ↦
        (hX.measurable_process (i.1 + τ + Δ)).sub (hX.measurable_process (i.1 + τ))
    rw [Measure.map_map (measurable_pi_apply _) hmeas]
    congr 1; ext ω; simp [fgnIncrement_apply]
  rw [hfin s, hfin t, isFBMRE_stationary_fgnIncrement_finset hX Δ s {0},
    isFBMRE_stationary_fgnIncrement_finset hX Δ t {0}]

/-- **Gaussian mixture marginal law of FBMRE**: at every time `t : ℝ≥0`, the marginal distribution
of `X t` under `P` is the kernel mixture `(P.map H).bind (fun h ↦ gaussianReal 0 (t ^ (2 * h)))`.
-/
theorem isFBMRE_map_eval {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {H : Ω → ℝ} {X : ℝ≥0 → Ω → ℝ} {P : Measure Ω} (hX : IsFBMRE H X P) (t : ℝ≥0) :
    P.map (X t) = (P.map H).bind (fun h ↦ gaussianReal 0 (((t : ℝ) ^ (2 * h)).toNNReal)) := by
  obtain ⟨κ, hκ_markov, hκ_prod, hκ_fbm⟩ := hX.exists_condKernel
  have hpath := map_pathOf_eq_bind hX hκ_prod
  have hcomp : X t = (fun γ : C(ℝ≥0, ℝ) ↦ γ t) ∘ pathOf hX := rfl
  rw [hcomp, ← Measure.map_map (ContinuousMap.measurable_eval t) (measurable_pathOf hX),
    hpath, Measure.map_bind κ.aemeasurable (ContinuousMap.measurable_eval t).aemeasurable]
  refine Measure.bind_congr_right ?_
  filter_upwards [ae_hurst_mem_Ioo hX, hκ_fbm] with h hh hfbm
  exact (hfbm.hasLaw_eval hh.1.ne' t).map_eq

/-- At `t = 1`, `X 1` has the standard normal distribution `gaussianReal 0 1` regardless of the
Hurst exponent law. -/
theorem isFBMRE_hasLaw_eval_one {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {H : Ω → ℝ} {X : ℝ≥0 → Ω → ℝ} {P : Measure Ω} (hX : IsFBMRE H X P) :
    HasLaw (X 1) (gaussianReal 0 1) P where
  aemeasurable := (hX.measurable_process 1).aemeasurable
  map_eq := by
    have : IsProbabilityMeasure (P.map H) := isProbabilityMeasure_map_hurst hX
    rw [isFBMRE_map_eval hX 1]
    simp

private lemma gaussianPDFReal_zero_var_le_inv_abs {v : ℝ} (hv : 0 < v) {x : ℝ} (hx : x ≠ 0) :
    gaussianPDFReal 0 (Real.toNNReal v) x ≤ (Real.sqrt (2 * Real.pi) * |x|)⁻¹ := by
  rw [gaussianPDFReal_def]
  simp only [sub_zero, Real.coe_toNNReal _ hv.le]
  have hsq : Real.sqrt (2 * Real.pi * v) = Real.sqrt (2 * Real.pi) * Real.sqrt v :=
    Real.sqrt_mul (by positivity) v
  have hexp_ge : |x| / Real.sqrt v ≤ Real.exp (x ^ 2 / (2 * v)) := by
    have h1 : x ^ 2 / v ≤ Real.exp (x ^ 2 / v) := by
      linarith [Real.add_one_le_exp (x ^ 2 / v)]
    have h2 : Real.sqrt (x ^ 2 / v) ≤ Real.sqrt (Real.exp (x ^ 2 / v)) :=
      Real.sqrt_le_sqrt h1
    rw [Real.sqrt_div (sq_nonneg x), Real.sqrt_sq_eq_abs, ← Real.exp_half] at h2
    have hdiv : x ^ 2 / v / 2 = x ^ 2 / (2 * v) := by ring
    rwa [hdiv] at h2
  have hexp_le : Real.exp (-x ^ 2 / (2 * v)) ≤ Real.sqrt v / |x| := by
    rw [neg_div, Real.exp_neg]
    have hxpos : 0 < |x| / Real.sqrt v := div_pos (abs_pos.mpr hx) (Real.sqrt_pos.mpr hv)
    simpa [inv_div] using inv_anti₀ hxpos hexp_ge
  rw [hsq]
  calc (Real.sqrt (2 * Real.pi) * Real.sqrt v)⁻¹ * Real.exp (-x ^ 2 / (2 * v))
      ≤ (Real.sqrt (2 * Real.pi) * Real.sqrt v)⁻¹ * (Real.sqrt v / |x|) :=
        mul_le_mul_of_nonneg_left hexp_le (by positivity)
    _ = (Real.sqrt (2 * Real.pi) * |x|)⁻¹ := by
        have hpi : Real.sqrt (2 * Real.pi) ≠ 0 := by positivity
        have habs : |x| ≠ 0 := abs_ne_zero.mpr hx
        have hsv : Real.sqrt v ≠ 0 := (Real.sqrt_pos.mpr hv).ne'
        field_simp [hsv, hpi, habs]

/-- **Marginal PDF identity**: for any probability measure `μ` supported on
`(0, 1)` and `t > 0`, the Gaussian mixture law `μ.bind (fun h ↦ gaussianReal 0 (t ^ (2 * h)))`
has Lebesgue density `x ↦ fbmrePDF μ x t`. -/
theorem fbmrePDF_withDensity_eq {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : μ (Set.Ioo (0 : ℝ) 1)ᶜ = 0) {t : ℝ} (ht : 0 < t) :
    μ.bind (fun h ↦ gaussianReal 0 ((t ^ (2 * h)).toNNReal)) =
      volume.withDensity (fun x ↦ ENNReal.ofReal (fbmrePDF μ x t)) := by
  have hae_Ioo : ∀ᵐ h ∂μ, h ∈ Set.Ioo (0 : ℝ) 1 := ae_iff.mpr hμ
  have hmeas_var : Measurable (fun h : ℝ ↦ (t ^ (2 * h)).toNNReal) :=
    continuous_real_toNNReal.measurable.comp
      (measurable_const.pow (measurable_const.mul measurable_id))
  have hmeas_f :
      Measurable (Function.uncurry fun h x : ℝ ↦ gaussianPDF 0 ((t ^ (2 * h)).toNNReal) x) :=
    measurable_uncurry_gaussianPDF.comp
      (measurable_const.prodMk ((hmeas_var.comp measurable_fst).prodMk measurable_snd))
  have hae_dens :
      (fun h : ℝ ↦ gaussianReal 0 ((t ^ (2 * h)).toNNReal)) =ᵐ[μ]
        fun h : ℝ ↦ volume.withDensity (fun x ↦ gaussianPDF 0 ((t ^ (2 * h)).toNNReal) x) := by
    filter_upwards [hae_Ioo] with h _
    have hv_pos : 0 < t ^ (2 * h) := Real.rpow_pos_of_pos ht _
    have hv_ne : (t ^ (2 * h)).toNNReal ≠ 0 := (Real.toNNReal_pos.mpr hv_pos).ne'
    exact gaussianReal_of_var_ne_zero 0 hv_ne
  rw [Measure.bind_eq_withDensity_of_ae_eq μ volume hmeas_f hae_dens]
  refine withDensity_congr_ae ?_
  have hne0 : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := by rw [ae_iff]; simp
  filter_upwards [hne0] with x hx
  have hint : Integrable (fun h : ℝ ↦ gaussianPDFReal 0 ((t ^ (2 * h)).toNNReal) x) μ := by
    refine (integrable_const (Real.sqrt (2 * Real.pi) * |x|)⁻¹).mono' ?_ ?_
    · exact (measurable_uncurry_gaussianPDFReal.comp
        (measurable_const.prodMk (hmeas_var.prodMk measurable_const))).aestronglyMeasurable
    · filter_upwards [hae_Ioo] with h _
      rw [Real.norm_of_nonneg (gaussianPDFReal_nonneg _ _ _)]
      exact gaussianPDFReal_zero_var_le_inv_abs (Real.rpow_pos_of_pos ht _) hx
  rw [fbmrePDF_apply,
    ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ gaussianPDFReal_nonneg _ _ _)]
  rfl

/-- **Marginal law and PDF of FBMRE**: for every `t > 0`, `X t` is absolutely
continuous with respect to Lebesgue measure with density `x ↦ fbmrePDF (P.map H) x t`. -/
theorem isFBMRE_map_eval_eq_withDensity {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {H : Ω → ℝ} {X : ℝ≥0 → Ω → ℝ} {P : Measure Ω} (hX : IsFBMRE H X P)
    {t : ℝ≥0} (ht : 0 < (t : ℝ)) :
    P.map (X t) = volume.withDensity (fun x ↦ ENNReal.ofReal (fbmrePDF (P.map H) x t)) := by
  have : IsProbabilityMeasure (P.map H) := isProbabilityMeasure_map_hurst hX
  rw [isFBMRE_map_eval hX t, fbmrePDF_withDensity_eq (map_hurst_compl_Ioo_eq_zero hX) ht]

/-- Spatial reflection symmetry of the marginal FBMRE PDF:
`f_{B_ℋ}(-x, t) = f_{B_ℋ}(x, t)`. -/
theorem fbmrePDF_neg (μ : Measure ℝ) (x t : ℝ) :
    fbmrePDF μ (-x) t = fbmrePDF μ x t := by
  simp only [fbmrePDF_apply, gaussianPDFReal_def, sub_zero, neg_sq]

end MarginalsAndStationarity

/-! ### Moments, conditioning on `ℋ`, and MGF -/

section MomentsAndConditioning

/-- Equality between the paper's constant `c_q = 2^{q/2} Γ((q+1)/2) / √π` and the
`q`-th absolute standard normal moment `stdGaussianAbsMoment q` for `q ≥ 0`. -/
theorem gaussianAbsMomentConst_eq_stdGaussianAbsMoment {q : ℝ} (hq : 0 ≤ q) :
    gaussianAbsMomentConst q = stdGaussianAbsMoment q :=
  (stdGaussianAbsMoment_eq_gamma (by linarith : -1 < q)).symm

/-- Special value `c_2 = 1` (Section 2, l. 233). -/
theorem gaussianAbsMomentConst_two : gaussianAbsMomentConst 2 = 1 := by
  rw [gaussianAbsMomentConst_apply]
  have h1 : (2 : ℝ) / 2 = 1 := by norm_num
  have h2 : ((2 : ℝ) + 1) / 2 = 1 / 2 + 1 := by norm_num
  rw [h1, h2, Real.rpow_one, Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  field_simp [hpi]

/-- Exponential integrability of `h ↦ exp (s * h)` under any probability measure `μ` supported on
`(0, 1)`. -/
theorem integrable_exp_mul_id_of_supported_Ioo {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : μ (Set.Ioo (0 : ℝ) 1)ᶜ = 0) (s : ℝ) :
    Integrable (fun h : ℝ ↦ Real.exp (s * h)) μ := by
  refine (integrable_const (max 1 (Real.exp s))).mono' (by fun_prop) ?_
  filter_upwards [ae_iff.mpr hμ] with h hh
  rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
  rcases le_or_gt 0 s with hs | hs
  · exact (Real.exp_le_exp.mpr (by nlinarith [hh.1, hh.2])).trans (le_max_right _ _)
  · exact (Real.exp_le_one_iff.mpr (by nlinarith [hh.1])).trans (le_max_left _ _)

/-- **Moment generating function formula (`\label{MGF}`, l. 229)**: when `μ` is supported on
`(0, 1)`, `mgf id μ s = ∫ h in Set.Ioo (0 : ℝ) 1, Real.exp (s * h) ∂μ`. -/
theorem mgf_id_eq_integral {μ : Measure ℝ}
    (hμ : μ (Set.Ioo (0 : ℝ) 1)ᶜ = 0) (s : ℝ) :
    mgf id μ s = ∫ h in Set.Ioo (0 : ℝ) 1, Real.exp (s * h) ∂μ := by
  rw [mgf]
  nth_rw 1 [← Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hμ)]
  rfl

private lemma integrable_rpow_rpow_of_supported_Ioo {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : μ (Set.Ioo (0 : ℝ) 1)ᶜ = 0) {t : ℝ} (ht : 0 < t) (q : ℝ) :
    Integrable (fun h : ℝ ↦ t ^ (q * h)) μ := by
  have heq : (fun h : ℝ ↦ t ^ (q * h)) = fun h ↦ Real.exp ((q * Real.log t) * h) := by
    ext h
    rw [Real.rpow_def_of_pos ht]
    congr 1; ring
  rw [heq]
  exact integrable_exp_mul_id_of_supported_Ioo hμ (q * Real.log t)

private lemma integral_abs_rpow_gaussianReal_zero (v : ℝ≥0) {q : ℝ} (hq : 0 ≤ q) :
    ∫ x, |x| ^ q ∂gaussianReal 0 v = (v : ℝ) ^ (q / 2) * stdGaussianAbsMoment q := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp only [gaussianReal_zero_var, integral_dirac, abs_zero, NNReal.coe_zero]
    rcases hq.eq_or_lt with rfl | hq'
    · simp [stdGaussianAbsMoment_def]
    · rw [Real.zero_rpow hq'.ne', Real.zero_rpow (by linarith : q / 2 ≠ 0), zero_mul]
  · have hmap : gaussianReal 0 v = (gaussianReal 0 1).map (fun z ↦ Real.sqrt (v : ℝ) * z) := by
      rw [gaussianReal_map_const_mul, mul_zero]
      congr 1; ext; simp [Real.sq_sqrt (NNReal.coe_nonneg v)]
    rw [hmap, integral_map (by fun_prop) (by fun_prop)]
    have hcongr : (fun z : ℝ ↦ |Real.sqrt (v : ℝ) * z| ^ q) =
        fun z : ℝ ↦ (v : ℝ) ^ (q / 2) * |z| ^ q := by
      ext z
      rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _),
        Real.mul_rpow (Real.sqrt_nonneg _) (abs_nonneg z), Real.sqrt_eq_rpow,
        ← Real.rpow_mul (NNReal.coe_nonneg v)]
      congr 2; ring
    rw [hcongr, integral_const_mul, stdGaussianAbsMoment_def]

private lemma integrable_rpow_abs_eval {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {H : Ω → ℝ} {X : ℝ≥0 → Ω → ℝ} {P : Measure Ω} (hX : IsFBMRE H X P)
    {t : ℝ≥0} (ht : 0 < (t : ℝ)) {q : ℝ} (hq : 0 ≤ q) :
    Integrable (fun ω ↦ |X t ω| ^ q) P := by
  have : IsProbabilityMeasure (P.map H) := isProbabilityMeasure_map_hurst hX
  have hmeas_var : Measurable (fun h : ℝ ↦ ((t : ℝ) ^ (2 * h)).toNNReal) :=
    continuous_real_toNNReal.measurable.comp
      (measurable_const.pow (measurable_const.mul measurable_id))
  have hmeas_K : Measurable (fun h : ℝ ↦ gaussianReal 0 (((t : ℝ) ^ (2 * h)).toNNReal)) :=
    measurable_gaussianReal.comp (measurable_const.prodMk hmeas_var)
  have hint_mix :
      Integrable (fun x : ℝ ↦ |x| ^ q)
        ((P.map H).bind (fun h ↦ gaussianReal 0 (((t : ℝ) ^ (2 * h)).toNNReal))) := by
    rw [Measure.integrable_bind_iff hmeas_K (by fun_prop)]
    refine ⟨ae_of_all _ fun h ↦ integrable_abs_rpow_gaussianReal _ hq, ?_⟩
    have hcongr :
        (fun h : ℝ ↦ ∫ x, ‖|x| ^ q‖ ∂gaussianReal 0 (((t : ℝ) ^ (2 * h)).toNNReal)) =
          fun h : ℝ ↦ (t : ℝ) ^ (q * h) * stdGaussianAbsMoment q := by
      ext h
      have hnorm : (fun x : ℝ ↦ ‖|x| ^ q‖) = fun x : ℝ ↦ |x| ^ q := by
        ext x; exact Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg x) q)
      rw [hnorm, integral_abs_rpow_gaussianReal_zero _ hq,
        Real.coe_toNNReal _ (Real.rpow_nonneg ht.le _), ← Real.rpow_mul ht.le]
      congr 2; ring
    rw [hcongr]
    exact (integrable_rpow_rpow_of_supported_Ioo
      (map_hurst_compl_Ioo_eq_zero hX) ht q).mul_const _
  rw [← isFBMRE_map_eval hX t] at hint_mix
  exact (integrable_map_measure (by fun_prop) (hX.measurable_process t).aemeasurable).mp hint_mix

/-- **Conditional `q`-th absolute moment given `ℋ`** (Section 2, ll. 238–241): for `t > 0` and
`q ≥ 0`, `𝔼[|X(t)|^q | ℋ] = c_q t^{q ℋ}` `P`-almost surely. -/
theorem isFBMRE_condExp_abs_rpow {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {H : Ω → ℝ} {X : ℝ≥0 → Ω → ℝ} {P : Measure Ω} (hX : IsFBMRE H X P)
    {t : ℝ≥0} (ht : 0 < (t : ℝ)) {q : ℝ} (hq : 0 ≤ q) :
    P[fun ω ↦ |X t ω| ^ q | MeasurableSpace.comap H inferInstance] =ᵐ[P]
      fun ω ↦ gaussianAbsMomentConst q * (t : ℝ) ^ (q * H ω) := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have : IsProbabilityMeasure (P.map H) := isProbabilityMeasure_map_hurst hX
  have hmH : MeasurableSpace.comap H inferInstance ≤ mΩ := hX.measurable_hurst.comap_le
  let g : Ω → ℝ := fun ω ↦ gaussianAbsMomentConst q * (t : ℝ) ^ (q * H ω)
  have hg_meas : StronglyMeasurable[MeasurableSpace.comap H inferInstance] g := by
    have h1 : Measurable[MeasurableSpace.comap H inferInstance] g :=
      ((measurable_const.mul (measurable_const.pow (measurable_const.mul measurable_id))).comp
        (comap_measurable H))
    exact h1.stronglyMeasurable
  have hg_int : Integrable g P := by
    change Integrable ((fun h : ℝ ↦ gaussianAbsMomentConst q * (t : ℝ) ^ (q * h)) ∘ H) P
    rw [← integrable_map_measure (by fun_prop) hX.measurable_hurst.aemeasurable]
    exact (integrable_rpow_rpow_of_supported_Ioo
      (map_hurst_compl_Ioo_eq_zero hX) ht q).const_mul _
  refine (ae_eq_condExp_of_forall_setIntegral_eq hmH (integrable_rpow_abs_eval hX ht hq)
    (fun s _ _ ↦ hg_int.integrableOn) (fun s hs _ ↦ ?_)
    hg_meas.aestronglyMeasurable).symm
  obtain ⟨B, hB, rfl⟩ := hs
  obtain ⟨κ, hκ_markov, hκ_prod, hκ_fbm⟩ := hX.exists_condKernel
  have hlhs : ∫ ω in H ⁻¹' B, g ω ∂P =
      ∫ h in B, gaussianAbsMomentConst q * (t : ℝ) ^ (q * h) ∂(P.map H) := by
    have hmap_int :
        ∫ h in B, gaussianAbsMomentConst q * (t : ℝ) ^ (q * h) ∂(P.map H) =
          ∫ ω in H ⁻¹' B, gaussianAbsMomentConst q * (t : ℝ) ^ (q * H ω) ∂P :=
      setIntegral_map hB (by fun_prop) hX.measurable_hurst.aemeasurable
    exact hmap_int.symm
  have hrhs : ∫ ω in H ⁻¹' B, |X t ω| ^ q ∂P =
      ∫ h in B, gaussianAbsMomentConst q * (t : ℝ) ^ (q * h) ∂(P.map H) := by
    rw [← integral_indicator (hX.measurable_hurst hB)]
    set Φ : Ω → ℝ × C(ℝ≥0, ℝ) := fun ω ↦ (H ω, pathOf hX ω)
    have hΦ_meas : Measurable Φ := hX.measurable_hurst.prodMk (measurable_pathOf hX)
    let F : ℝ × C(ℝ≥0, ℝ) → ℝ := fun p ↦ Set.indicator B (fun _ ↦ (1 : ℝ)) p.1 * |p.2 t| ^ q
    have hF_meas : Measurable F :=
      ((measurable_const.indicator hB).comp measurable_fst).mul
        (((ContinuousMap.measurable_eval t).comp measurable_snd).norm.pow_const q)
    have hcongr_ind : Set.indicator (H ⁻¹' B) (fun ω ↦ |X t ω| ^ q) = fun ω ↦ F (Φ ω) := by
      ext ω
      by_cases hω : H ω ∈ B
      · simp [F, Φ, pathOf, hω]
      · simp [F, Φ, pathOf, hω]
    have hint_F : Integrable F ((P.map H) ⊗ₘ κ) := by
      have hmap_eq : P.map Φ = (P.map H) ⊗ₘ κ := hκ_prod
      rw [← hmap_eq, integrable_map_measure hF_meas.aestronglyMeasurable hΦ_meas.aemeasurable]
      change Integrable (fun ω ↦ F (Φ ω)) P
      rw [← hcongr_ind]
      exact (integrable_rpow_abs_eval hX ht hq).indicator (hX.measurable_hurst hB)
    have hmap_int : ∫ y, F y ∂(P.map Φ) = ∫ ω, F (Φ ω) ∂P :=
      integral_map hΦ_meas.aemeasurable hF_meas.aestronglyMeasurable
    have hmap_eq : P.map Φ = (P.map H) ⊗ₘ κ := hκ_prod
    rw [hcongr_ind, ← hmap_int, hmap_eq,
      Measure.integral_compProd hint_F, ← integral_indicator hB]
    refine integral_congr_ae ?_
    filter_upwards [ae_hurst_mem_Ioo hX, hκ_fbm] with h hh hfbm
    have hlaw_t := hfbm.hasLaw_eval hh.1.ne' t
    have hinner : ∫ γ, F (h, γ) ∂κ h =
        Set.indicator B (fun _ ↦ (1 : ℝ)) h *
          (gaussianAbsMomentConst q * (t : ℝ) ^ (q * h)) := by
      simp only [F, integral_const_mul]
      congr 1
      change ∫ γ : C(ℝ≥0, ℝ), ((fun x : ℝ ↦ |x| ^ q) ∘ fun γ : C(ℝ≥0, ℝ) ↦ γ t) γ ∂κ h = _
      rw [hlaw_t.integral_comp (f := fun x : ℝ ↦ |x| ^ q) (by fun_prop),
        integral_abs_rpow_gaussianReal_zero _ hq,
        Real.coe_toNNReal _ (Real.rpow_nonneg ht.le _),
        ← Real.rpow_mul ht.le, ← gaussianAbsMomentConst_eq_stdGaussianAbsMoment hq, mul_comm]
      congr 2; ring
    rw [hinner]
    by_cases hmem : h ∈ B <;> simp [hmem]
  rw [hlhs, hrhs]

/-- **`q`-th absolute moment of FBMRE**: for `t > 0` and `q ≥ 0`,
`𝔼[|X(t)|^q] = c_q M_ℋ(q log t) = fbmreMoment (P.map H) q t`. -/
theorem isFBMRE_integral_abs_rpow {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {H : Ω → ℝ} {X : ℝ≥0 → Ω → ℝ} {P : Measure Ω} (hX : IsFBMRE H X P)
    {t : ℝ≥0} (ht : 0 < (t : ℝ)) {q : ℝ} (hq : 0 ≤ q) :
    ∫ ω, |X t ω| ^ q ∂P = fbmreMoment (P.map H) q t := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have : IsProbabilityMeasure (P.map H) := isProbabilityMeasure_map_hurst hX
  have hmH : MeasurableSpace.comap H inferInstance ≤ mΩ := hX.measurable_hurst.comap_le
  rw [← integral_condExp hmH, integral_congr_ae (isFBMRE_condExp_abs_rpow hX ht hq)]
  have hmap_int :
      ∫ h, gaussianAbsMomentConst q * (t : ℝ) ^ (q * h) ∂(P.map H) =
        ∫ ω, gaussianAbsMomentConst q * (t : ℝ) ^ (q * H ω) ∂P :=
    integral_map hX.measurable_hurst.aemeasurable (by fun_prop)
  rw [← hmap_int, integral_const_mul, fbmreMoment_apply, mgf]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun h ↦ ?_)
  dsimp only [id_eq]
  rw [Real.rpow_def_of_pos ht]
  congr 1; ring

end MomentsAndConditioning

/-! ### Mean squared displacement and log-log convexity (`\label{for3}`, Section 5.2) -/

section MeanSquaredDisplacement

private lemma ae_eval_zero_eq_zero {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {H : Ω → ℝ} {X : ℝ≥0 → Ω → ℝ} {P : Measure Ω} (hX : IsFBMRE H X P) :
    X 0 =ᵐ[P] 0 := by
  have : IsProbabilityMeasure (P.map H) := isProbabilityMeasure_map_hurst hX
  obtain ⟨κ, _, hκ_prod, hκ_fbm⟩ := hX.exists_condKernel
  have hpath := map_pathOf_eq_bind hX hκ_prod
  have hcomp : X 0 = (fun γ : C(ℝ≥0, ℝ) ↦ γ 0) ∘ pathOf hX := rfl
  have hmap0 : P.map (X 0) = Measure.dirac 0 := by
    rw [hcomp, ← Measure.map_map (ContinuousMap.measurable_eval 0) (measurable_pathOf hX),
      hpath, Measure.map_bind κ.aemeasurable (ContinuousMap.measurable_eval 0).aemeasurable]
    have hbind : (P.map H).bind (fun h ↦ (κ h).map (fun γ : C(ℝ≥0, ℝ) ↦ γ 0)) =
        (P.map H).bind (fun _ ↦ Measure.dirac 0) := by
      refine Measure.bind_congr_right ?_
      filter_upwards [ae_hurst_mem_Ioo hX, hκ_fbm] with h hh hfbm
      have : IsProbabilityMeasure (κ h) := hfbm.isProbabilityMeasure
      rw [Measure.map_congr (hfbm.eval_zero_ae_eq_zero hh.1), Measure.map_const,
        measure_univ, one_smul]
    rw [hbind, Measure.bind_const]
    simp
  have hlaw0 : HasLaw (X 0) (Measure.dirac 0) P := ⟨(hX.measurable_process 0).aemeasurable, hmap0⟩
  exact hlaw0.ae_eq_of_dirac

private lemma integrable_eval_of_isFBMRE {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {H : Ω → ℝ} {X : ℝ≥0 → Ω → ℝ} {P : Measure Ω} (hX : IsFBMRE H X P) (t : ℝ≥0) :
    Integrable (X t) P := by
  have h1 : Integrable (fun ω ↦ |X t ω| ^ (1 : ℝ)) P := by
    rcases eq_or_ne t 0 with rfl | ht
    · exact (integrable_zero _ _ _).congr
        (by filter_upwards [ae_eval_zero_eq_zero hX] with ω hω; simp [hω])
    · exact integrable_rpow_abs_eval hX (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ht)) zero_le_one
  refine h1.mono' (hX.measurable_process t).aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
  simp [Real.norm_eq_abs]

/-- Every marginal `X t` of an FBMRE has zero expectation. -/
theorem isFBMRE_integral_eval {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {H : Ω → ℝ} {X : ℝ≥0 → Ω → ℝ} {P : Measure Ω} (hX : IsFBMRE H X P) (t : ℝ≥0) :
    ∫ ω, X t ω ∂P = 0 := by
  have : IsProbabilityMeasure (P.map H) := isProbabilityMeasure_map_hurst hX
  have h1 : Integrable id (P.map (X t)) :=
    (integrable_map_measure aestronglyMeasurable_id (hX.measurable_process t).aemeasurable).mpr
      (integrable_eval_of_isFBMRE hX t)
  have hmap_int : ∫ x, id x ∂(P.map (X t)) = ∫ ω, X t ω ∂P :=
    integral_map (hX.measurable_process t).aemeasurable aestronglyMeasurable_id
  have hmeas_K : Measurable (fun h : ℝ ↦ gaussianReal 0 (((t : ℝ) ^ (2 * h)).toNNReal)) :=
    measurable_gaussianReal.comp
      (measurable_const.prodMk
        (continuous_real_toNNReal.measurable.comp
          (measurable_const.pow (measurable_const.mul measurable_id))))
  rw [← hmap_int]
  rw [isFBMRE_map_eval hX t] at h1 ⊢
  rw [Measure.integral_bind hmeas_K.aemeasurable h1]
  simp

private lemma memLp_two_eval_of_isFBMRE {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {H : Ω → ℝ} {X : ℝ≥0 → Ω → ℝ} {P : Measure Ω} (hX : IsFBMRE H X P) (t : ℝ≥0) :
    MemLp (X t) 2 P := by
  rw [memLp_two_iff_integrable_sq (hX.measurable_process t).aestronglyMeasurable]
  rcases eq_or_ne t 0 with rfl | ht
  · exact (integrable_zero _ _ _).congr
      (by filter_upwards [ae_eval_zero_eq_zero hX] with ω hω; simp [hω])
  · have h2 := integrable_rpow_abs_eval hX (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ht))
      (by norm_num : (0 : ℝ) ≤ 2)
    simpa [Real.rpow_two, sq_abs] using h2

/-- **Mean squared displacement of FBMRE**: for `t > 0`,
`𝔼[X(t)^2] = M_ℋ(2 log t) = fbmreMSD (P.map H) t`. -/
theorem isFBMRE_integral_sq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {H : Ω → ℝ} {X : ℝ≥0 → Ω → ℝ} {P : Measure Ω} (hX : IsFBMRE H X P)
    {t : ℝ≥0} (ht : 0 < (t : ℝ)) :
    ∫ ω, (X t ω) ^ 2 ∂P = fbmreMSD (P.map H) t := by
  have hsq : (fun ω ↦ (X t ω) ^ 2) = fun ω ↦ |X t ω| ^ (2 : ℝ) := by
    ext ω; rw [Real.rpow_two, sq_abs]
  rw [hsq, isFBMRE_integral_abs_rpow hX ht (by norm_num), fbmreMoment_apply,
    gaussianAbsMomentConst_two, one_mul, fbmreMSD_apply]

/-- **Variance of FBMRE**: for `t > 0`, `Var[X(t)] = fbmreMSD (P.map H) t`. -/
theorem isFBMRE_variance_eval {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {H : Ω → ℝ} {X : ℝ≥0 → Ω → ℝ} {P : Measure Ω} (hX : IsFBMRE H X P)
    {t : ℝ≥0} (ht : 0 < (t : ℝ)) :
    Var[X t; P] = fbmreMSD (P.map H) t := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  rw [variance_eq_sub (memLp_two_eval_of_isFBMRE hX t)]
  simp only [Pi.pow_apply]
  rw [isFBMRE_integral_sq hX ht, isFBMRE_integral_eval hX t]
  ring

/-- **Log-log convexity of the mean squared displacement** (Section 5.2, l. 825): for every
probability law `μ` supported on `(0, 1)`, the map `u ↦ log(𝔼[B_ℋ(e^u)^2])` is convex on `ℝ`. -/
theorem convexOn_log_fbmreMSD_exp {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : μ (Set.Ioo (0 : ℝ) 1)ᶜ = 0) :
    ConvexOn ℝ Set.univ (fun u : ℝ ↦ Real.log (fbmreMSD μ (Real.exp u))) := by
  have hset : integrableExpSet id μ = Set.univ := by
    ext s
    simp only [integrableExpSet, Set.mem_ofPred_eq, id_eq, Set.mem_univ, iff_true]
    exact integrable_exp_mul_id_of_supported_Ioo hμ s
  have hcgf : ConvexOn ℝ Set.univ (cgf id μ) := hset ▸ convexOn_cgf id
  have hfn : (fun u : ℝ ↦ Real.log (fbmreMSD μ (Real.exp u))) = fun u : ℝ ↦ cgf id μ (2 * u) := by
    ext u
    simp [fbmreMSD_apply, cgf, Real.log_exp]
  rw [hfn]
  refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
  dsimp only
  have hlin : 2 * (a • u + b • v) = a * (2 * u) + b * (2 * v) := by
    simp only [smul_eq_mul]; ring
  rw [hlin]
  exact hcgf.2 trivial trivial ha hb hab

/-- **Linear log-log MSD for constant Hurst exponent** (Section 5.2, l. 825): for a constant
Hurst exponent (`μ = Measure.dirac H`), `u ↦ log(𝔼[B_H(e^u)^2]) = 2 * H * u` is linear. -/
theorem log_fbmreMSD_exp_dirac (H u : ℝ) :
    Real.log (fbmreMSD (Measure.dirac H) (Real.exp u)) = 2 * H * u := by
  simp [fbmreMSD_apply, mgf, Real.log_exp]
  ring

/-- **Strict log-log convexity of the mean squared displacement** (Section 5.2, l. 825): for
any non-degenerate probability law `μ` supported on `(0, 1)` (i.e., not concentrated at a single
point), `u ↦ log(𝔼[B_ℋ(e^u)^2])` is strictly convex on `ℝ`. -/
theorem strictConvexOn_log_fbmreMSD_exp {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : μ (Set.Ioo (0 : ℝ) 1)ᶜ = 0) (hnondeg : ∀ c : ℝ, μ {c}ᶜ ≠ 0) :
    StrictConvexOn ℝ Set.univ (fun u : ℝ ↦ Real.log (fbmreMSD μ (Real.exp u))) := by
  refine ⟨convex_univ, fun u _ v _ huv a b ha hb hab ↦ ?_⟩
  have hI_eq (w : ℝ) : fbmreMSD μ (Real.exp w) = ∫ h, Real.exp (2 * w * h) ∂μ := by
    simp [fbmreMSD_apply, mgf, Real.log_exp]
  have hint (w : ℝ) : Integrable (fun h : ℝ ↦ Real.exp (2 * w * h)) μ := by
    simpa [mul_assoc] using integrable_exp_mul_id_of_supported_Ioo hμ (2 * w)
  have hpos (w : ℝ) : 0 < fbmreMSD μ (Real.exp w) := by
    rw [hI_eq w]
    have hmin_pos : 0 < min (1 : ℝ) (Real.exp (2 * w)) := lt_min one_pos (Real.exp_pos _)
    have hmono : ∫ _ : ℝ, min (1 : ℝ) (Real.exp (2 * w)) ∂μ ≤
        ∫ h : ℝ, Real.exp (2 * w * h) ∂μ := by
      refine integral_mono_ae (integrable_const _) (hint w) ?_
      filter_upwards [ae_iff.mpr hμ] with h hh
      rcases le_or_gt 0 w with hw | hw
      · exact (min_le_left _ _).trans (Real.one_le_exp (by nlinarith [hh.1]))
      · exact (min_le_right _ _).trans (Real.exp_le_exp.mpr (by nlinarith [hh.2]))
    have hconst : ∫ _ : ℝ, min (1 : ℝ) (Real.exp (2 * w)) ∂μ = min 1 (Real.exp (2 * w)) := by
      simp
    linarith
  set x₀ : ℝ := Real.log (fbmreMSD μ (Real.exp u))
  set y₀ : ℝ := Real.log (fbmreMSD μ (Real.exp v))
  let lhs : ℝ → ℝ := fun h ↦ Real.exp (a * (2 * u * h - x₀) + b * (2 * v * h - y₀))
  let rhs : ℝ → ℝ := fun h ↦ a * Real.exp (2 * u * h - x₀) + b * Real.exp (2 * v * h - y₀)
  have hle : ∀ h : ℝ, lhs h ≤ rhs h := fun h ↦ by
    simpa [lhs, rhs, smul_eq_mul] using
      convexOn_exp.2 (Set.mem_univ (2 * u * h - x₀)) (Set.mem_univ (2 * v * h - y₀))
        ha.le hb.le hab
  set c : ℝ := (x₀ - y₀) / (2 * (u - v))
  have hlt_on : ∀ h ∈ ({c}ᶜ : Set ℝ), lhs h < rhs h := by
    intro h hc
    have hne_arg : 2 * u * h - x₀ ≠ 2 * v * h - y₀ := fun heq ↦ by
      have h2uv : 2 * (u - v) ≠ 0 := mul_ne_zero two_ne_zero (sub_ne_zero.mpr huv)
      have hhc : h = c := by dsimp [c]; apply eq_div_of_mul_eq h2uv; linarith
      exact (Set.mem_compl_singleton_iff.mp hc) hhc
    simpa [lhs, rhs, smul_eq_mul] using
      strictConvexOn_exp.2 (Set.mem_univ (2 * u * h - x₀)) (Set.mem_univ (2 * v * h - y₀))
        hne_arg ha hb hab
  have hlhs_eq : lhs = fun h ↦
      Real.exp (-(a * x₀ + b * y₀)) * Real.exp (2 * (a * u + b * v) * h) := by
    ext h; dsimp [lhs]; rw [← Real.exp_add]; congr 1; ring
  have hrhs_eq : rhs = fun h ↦
      (a * Real.exp (-x₀)) * Real.exp (2 * u * h) +
        (b * Real.exp (-y₀)) * Real.exp (2 * v * h) := by
    ext h; dsimp [rhs]
    rw [show 2 * u * h - x₀ = -x₀ + 2 * u * h by ring,
      show 2 * v * h - y₀ = -y₀ + 2 * v * h by ring, Real.exp_add, Real.exp_add]
    ring
  have hint_lhs : Integrable lhs μ := by rw [hlhs_eq]; exact (hint (a * u + b * v)).const_mul _
  have hint_rhs : Integrable rhs μ := by
    rw [hrhs_eq]; exact ((hint u).const_mul _).add ((hint v).const_mul _)
  have hpos_int : 0 < ∫ h, (rhs h - lhs h) ∂μ := by
    rw [integral_pos_iff_support_of_nonneg_ae
      (ae_of_all _ fun h ↦ sub_nonneg.mpr (hle h)) (hint_rhs.sub hint_lhs)]
    have hsub_supp : ({c}ᶜ : Set ℝ) ⊆ Function.support (fun h ↦ rhs h - lhs h) :=
      fun h hc ↦ ne_of_gt (sub_pos.mpr (hlt_on h hc))
    exact lt_of_lt_of_le (pos_iff_ne_zero.mpr (hnondeg c)) (measure_mono hsub_supp)
  have hint_lt : ∫ h, lhs h ∂μ < ∫ h, rhs h ∂μ := by
    rw [integral_sub hint_rhs hint_lhs] at hpos_int
    linarith
  have h_lhs_val : ∫ h, lhs h ∂μ =
      Real.exp (-(a * x₀ + b * y₀)) * fbmreMSD μ (Real.exp (a * u + b * v)) := by
    rw [hlhs_eq, integral_const_mul, hI_eq]
  have h_rhs_val : ∫ h, rhs h ∂μ = 1 := by
    rw [hrhs_eq, integral_add ((hint u).const_mul _) ((hint v).const_mul _),
      integral_const_mul, integral_const_mul, ← hI_eq u, ← hI_eq v,
      Real.exp_neg, Real.exp_neg, Real.exp_log (hpos u), Real.exp_log (hpos v)]
    have hu0 : fbmreMSD μ (Real.exp u) ≠ 0 := (hpos u).ne'
    have hv0 : fbmreMSD μ (Real.exp v) ≠ 0 := (hpos v).ne'
    field_simp [hu0, hv0]
    exact hab
  rw [h_lhs_val, h_rhs_val, Real.exp_neg] at hint_lt
  have hexp_pos : 0 < Real.exp (a * x₀ + b * y₀) := Real.exp_pos _
  have hmul_lt : fbmreMSD μ (Real.exp (a * u + b * v)) < Real.exp (a * x₀ + b * y₀) := by
    have := mul_lt_mul_of_pos_left hint_lt hexp_pos
    rwa [← mul_assoc, mul_inv_cancel₀ hexp_pos.ne', one_mul, mul_one] at this
  have hlog_lt := Real.log_lt_log (hpos (a * u + b * v)) hmul_lt
  rw [Real.log_exp] at hlog_lt
  simpa only [smul_eq_mul] using hlog_lt

end MeanSquaredDisplacement

/-! ### Increment process mean, autocovariance function, and MGF form -/

section IncrementAutocovariance

/-- Every FBMRE increment `b_ℋ^Δ(t) = X(t + Δ) - X(t)` has zero expectation. -/
theorem isFBMRE_integral_fgnIncrement {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {H : Ω → ℝ} {X : ℝ≥0 → Ω → ℝ} {P : Measure Ω} (hX : IsFBMRE H X P) (Δ t : ℝ≥0) :
    ∫ ω, fgnIncrement X Δ t ω ∂P = 0 := by
  simp only [fgnIncrement_apply]
  rw [integral_sub (integrable_eval_of_isFBMRE hX (t + Δ)) (integrable_eval_of_isFBMRE hX t),
    isFBMRE_integral_eval hX (t + Δ), isFBMRE_integral_eval hX t, sub_self]

/-- **Second-order increment correlation**: for lag `τ : ℝ≥0` and step
`Δ : ℝ≥0`, `𝔼[b_ℋ^Δ(0) b_ℋ^Δ(τ)] = C_ℋ(τ, Δ) = fbmreACVF (P.map H) τ Δ`. -/
theorem isFBMRE_integral_fgnIncrement_mul {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {H : Ω → ℝ} {X : ℝ≥0 → Ω → ℝ} {P : Measure Ω} (hX : IsFBMRE H X P) (τ Δ : ℝ≥0) :
    ∫ ω, fgnIncrement X Δ 0 ω * fgnIncrement X Δ τ ω ∂P =
      fbmreACVF (P.map H) (τ : ℝ) (Δ : ℝ) := by
  have : IsProbabilityMeasure (P.map H) := isProbabilityMeasure_map_hurst hX
  obtain ⟨κ, hκ_markov, hκ_prod, hκ_fbm⟩ := hX.exists_condKernel
  have hpath := map_pathOf_eq_bind hX hκ_prod
  let g : C(ℝ≥0, ℝ) → ℝ := fun γ ↦ (γ (0 + Δ) - γ 0) * (γ (τ + Δ) - γ τ)
  have hg_meas : Measurable g :=
    ((ContinuousMap.measurable_eval (0 + Δ)).sub (ContinuousMap.measurable_eval 0)).mul
      ((ContinuousMap.measurable_eval (τ + Δ)).sub (ContinuousMap.measurable_eval τ))
  have hm0 := (memLp_two_eval_of_isFBMRE hX (0 + Δ)).sub (memLp_two_eval_of_isFBMRE hX 0)
  have hmτ := (memLp_two_eval_of_isFBMRE hX (τ + Δ)).sub (memLp_two_eval_of_isFBMRE hX τ)
  have hint_P : Integrable (fun ω ↦ fgnIncrement X Δ 0 ω * fgnIncrement X Δ τ ω) P :=
    hm0.integrable_mul hmτ
  have hint_bind : Integrable g ((P.map H).bind κ) := by
    rw [← hpath,
      integrable_map_measure hg_meas.aestronglyMeasurable (measurable_pathOf hX).aemeasurable]
    exact hint_P
  have hmap_int : ∫ γ, g γ ∂(P.map (pathOf hX)) = ∫ ω, g (pathOf hX ω) ∂P :=
    integral_map (measurable_pathOf hX).aemeasurable hg_meas.aestronglyMeasurable
  change ∫ ω, g (pathOf hX ω) ∂P = _
  rw [← hmap_int, hpath, Measure.integral_bind κ.aemeasurable hint_bind, fbmreACVF_apply]
  refine integral_congr_ae ?_
  filter_upwards [ae_hurst_mem_Ioo hX, hκ_fbm] with h hh hfbm
  have : IsProbabilityMeasure (κ h) := hfbm.isProbabilityMeasure
  have hk1 := (hfbm.isGaussianProcess.hasGaussianLaw_eval (0 + Δ)).memLp_two
  have hk2 := (hfbm.isGaussianProcess.hasGaussianLaw_eval 0).memLp_two
  have hk3 := (hfbm.isGaussianProcess.hasGaussianLaw_eval (τ + Δ)).memLp_two
  have hk4 := (hfbm.isGaussianProcess.hasGaussianLaw_eval τ).memLp_two
  have hmean0 : ∫ γ, (γ (0 + Δ) - γ 0) ∂(κ h) = 0 := by
    rw [integral_sub (hfbm.integrable_eval (0 + Δ)) (hfbm.integrable_eval 0),
      hfbm.integral_eval, hfbm.integral_eval, sub_self]
  have hmeanτ : ∫ γ, (γ (τ + Δ) - γ τ) ∂(κ h) = 0 := by
    rw [integral_sub (hfbm.integrable_eval (τ + Δ)) (hfbm.integrable_eval τ),
      hfbm.integral_eval, hfbm.integral_eval, sub_self]
  have hcov_eq :
      cov[fun γ : C(ℝ≥0, ℝ) ↦ γ (0 + Δ) - γ 0, fun γ ↦ γ (τ + Δ) - γ τ; κ h] =
        ∫ γ, g γ ∂(κ h) := by
    rw [covariance]
    simp only [hmean0, hmeanτ, sub_zero, g]
  rw [← hcov_eq]
  change cov[(fun γ : C(ℝ≥0, ℝ) ↦ γ (0 + Δ)) - (fun γ ↦ γ 0),
    (fun γ ↦ γ (τ + Δ)) - (fun γ ↦ γ τ); κ h] = _
  rw [covariance_sub_left hk1 hk2 (hk3.sub hk4),
    covariance_sub_right hk1 hk3 hk4, covariance_sub_right hk2 hk3 hk4,
    hfbm.covariance_eval, hfbm.covariance_eval, hfbm.covariance_eval, hfbm.covariance_eval]
  have h1 : (0 : ℝ≥0) + 0 + Δ = 0 + Δ := by simp
  have h2 : (0 : ℝ≥0) + 0 = 0 := by simp
  have h3 : τ + 0 + Δ = τ + Δ := by simp
  have h4 : τ + 0 = τ := by simp
  have hcov_id := fbmCov_increment_cov h 0 τ 0 Δ
  rw [h1, h2, h3, h4, NNReal.coe_zero, sub_zero, abs_of_nonneg τ.coe_nonneg] at hcov_id
  exact hcov_id

/-- **Autocovariance function of the FBMRE increment process**: for lag
`τ : ℝ≥0` and step `Δ : ℝ≥0`, `Cov(b_ℋ^Δ(0), b_ℋ^Δ(τ)) = fbmreACVF (P.map H) τ Δ`. -/
theorem isFBMRE_covariance_fgnIncrement {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {H : Ω → ℝ} {X : ℝ≥0 → Ω → ℝ} {P : Measure Ω} (hX : IsFBMRE H X P) (τ Δ : ℝ≥0) :
    cov[fgnIncrement X Δ 0, fgnIncrement X Δ τ; P] = fbmreACVF (P.map H) (τ : ℝ) (Δ : ℝ) := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  rw [covariance]
  simp only [isFBMRE_integral_fgnIncrement hX Δ 0, isFBMRE_integral_fgnIncrement hX Δ τ, sub_zero]
  exact isFBMRE_integral_fgnIncrement_mul hX τ Δ

/-- **MGF representation of the FBMRE increment autocovariance**: for any
probability law `μ` supported on `(0, 1)` and `τ > 0`, `Δ > 0` with `τ ≠ Δ`,
`C_ℋ(τ, Δ) = (1 / 2) * (M_ℋ(2 log(τ + Δ)) + M_ℋ(2 log |τ - Δ|)) - M_ℋ(2 log τ)`. -/
theorem fbmreACVF_eq_mgf {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : μ (Set.Ioo (0 : ℝ) 1)ᶜ = 0) {τ Δ : ℝ} (hτ : 0 < τ) (hΔ : 0 < Δ) (hne : τ ≠ Δ) :
    fbmreACVF μ τ Δ =
      (1 / 2 : ℝ) * (mgf id μ (2 * Real.log (τ + Δ)) + mgf id μ (2 * Real.log |τ - Δ|)) -
        mgf id μ (2 * Real.log τ) := by
  have hint1 := integrable_exp_mul_id_of_supported_Ioo hμ (2 * Real.log (τ + Δ))
  have hint2 := integrable_exp_mul_id_of_supported_Ioo hμ (2 * Real.log |τ - Δ|)
  have hint3 := integrable_exp_mul_id_of_supported_Ioo hμ (2 * Real.log τ)
  have hint12 : Integrable (fun h : ℝ ↦
      Real.exp ((2 * Real.log (τ + Δ)) * h) + Real.exp ((2 * Real.log |τ - Δ|) * h)) μ :=
    hint1.add hint2
  have hcongr : (fun h : ℝ ↦ fgnACVF h τ Δ) =
      fun h : ℝ ↦ (1 / 2 : ℝ) *
        (Real.exp ((2 * Real.log (τ + Δ)) * h) + Real.exp ((2 * Real.log |τ - Δ|) * h) -
          2 * Real.exp ((2 * Real.log τ) * h)) := by
    ext h
    simp only [fgnACVF_apply]
    rw [Real.rpow_def_of_pos (by positivity : 0 < τ + Δ),
      Real.rpow_def_of_pos (abs_pos.mpr (sub_ne_zero.mpr hne)),
      Real.rpow_def_of_pos hτ]
    congr 2 <;> ring
  rw [fbmreACVF_apply, hcongr, integral_const_mul,
    integral_sub hint12 (hint3.const_mul 2), integral_add hint1 hint2,
    integral_const_mul, mgf, mgf, mgf]
  simp only [id_eq]
  ring

end IncrementAutocovariance

end Papers.arxiv_2206_03818
