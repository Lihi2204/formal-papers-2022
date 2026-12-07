module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michał Balcerek, Krzysztof Burnecki,
   Samudrajit Thapa, Agnieszka Wyłomańska, Aleksei Chechkin, "Fractional Brownian motion with
   random Hurst exponent: accelerating diffusion and persistence transitions", arXiv:2206.03818
   (v1), https://arxiv.org/abs/2206.03818v2, DOI: https://doi.org/10.1063/5.0101913. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2206_03818.Defs
public import Papers.arxiv_2206_03818.TwoPointAndUniform
public import Papers.arxiv_2206_03818.SourceDiscrepancies

import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Section 4 Analytical Benchmarks and Appendix B Small-`τ` Uniform ACVF Asymptotics

Formalization of:
1. **Section 4 analytical benchmark specializations** (`Chaos_text.tex`, ll. 453–784):
   * Equal-range (`H₁ = 1 / 4, H₂ = 3 / 4`), equal-mean (`∫ h dμ(h) = 1 / 2`) comparison across
     the two-point (`p = 1 / 2`), uniform, and symmetric beta (`α = 1 / 2, β = 1 / 2`) Hurst
     laws, including exact variance ordering, skewness symmetry, unit-time MSD (`fbmreMSD μ 1 = 1`),
     and exact accelerating-diffusion MSD ordering.
   * Two-point persistence transition at `H₁ = 1 / 4, H₂ = 3 / 4, p = 1 / 2, Δ = 1 / 100`
     (negative ACVF at `τ = Δ` and `τ = 1 / 10`, positive at `τ = 40` and as `τ → ∞`, with an
     explicit zero crossing `τ₀ > 1 / 100`).
   * Ordinary Brownian motion reduction at `H₁ = H₂ = 1 / 2, p = 1 / 2` (`fbmreACVF = 0` for all
     `0 < Δ ≤ τ`).
2. **Appendix B case (a) small-`τ` (`Δ ≪ τ ≪ 1`) uniform ACVF asymptotic** (ll. 910–914):
   quantitative two-term error bound and asymptotic limit for `Δ(τ) ≪ τ ≪ 1`.

Compiled-source discrepancy counterexample witnesses (Notes 2–6) live in
`Papers/arxiv_2206_03818/SourceDiscrepancies.lean` (re-exported here).

## Main declarations

* `Papers.arxiv_2206_03818.benchmark_measures_isProbability_and_support`
* `Papers.arxiv_2206_03818.benchmark_measures_equal_mean`
* `Papers.arxiv_2206_03818.benchmark_measures_variance_ordering`
* `Papers.arxiv_2206_03818.benchmark_beta_skewness_and_means`
* `Papers.arxiv_2206_03818.benchmark_msd_at_one`
* `Papers.arxiv_2206_03818.benchmark_msd_exact_and_ordering`
* `Papers.arxiv_2206_03818.benchmark_twoPoint_persistence_transition`
* `Papers.arxiv_2206_03818.benchmark_brownian_reduction`
* `Papers.arxiv_2206_03818.uniformHurstMeasure_fbmreACVF_smallTau_twoTerm_bound`
* `Papers.arxiv_2206_03818.uniformHurstMeasure_fbmreACVF_smallTau_tendsto`
* `Papers.arxiv_2206_03818.uniformHurstMeasure_fbmreACVF_smallTau_sq_tendsto`

## Source correspondence

Compiled source `Chaos_text.tex` (`arXiv:2206.03818v2`):
* Section 4 (ll. 453–784): equal-range/equal-mean benchmarks, persistence transition, and
  Brownian reduction (l. 555).
* Appendix B `\label{app_unif}` (ll. 910–914): case (a) `Δ ≪ τ ≪ 1` uniform ACVF asymptotic.

## Formalization notes

Compiled-source discrepancy witnesses for Notes 2–6 are in `SourceDiscrepancies.lean` (re-exported
by this module) and documented in `Papers/arxiv_2206_03818/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2206_03818

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology


private lemma tendsto_log_pow_mul_rpow_neg_atTop (k : ℕ) {p : ℝ} (hp : 0 < p) :
    Tendsto (fun x : ℝ ↦ (Real.log x) ^ k * x ^ (-p)) atTop (𝓝 0) := by
  have ho : (fun x : ℝ ↦ (Real.log x) ^ (k : ℝ)) =o[atTop] fun x : ℝ ↦ x ^ p :=
    isLittleO_log_rpow_rpow_atTop (k : ℝ) hp
  refine ho.tendsto_div_nhds_zero.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  rw [Real.rpow_natCast, Real.rpow_neg hx.le, div_eq_mul_inv]

private lemma tendsto_one_div_nhdsGT_zero :
    Tendsto (fun τ : ℝ ↦ 1 / τ) (𝓝[>] 0) atTop :=
  tendsto_inv_nhdsGT_zero.congr fun τ ↦ (one_div τ).symm


/-! ### Part 2: Section 4 Analytical Benchmark Specializations (`Chaos_text.tex`, ll. 453–784) -/

/-- Equal-range (`H₁ = 1 / 4, H₂ = 3 / 4`), equal-mean (`1 / 2`) two-point Hurst measure with
weight `p = 1 / 2` from Section 4 (l. 454, Figure 1). -/
@[expose]
noncomputable def benchmarkTwoPointMeasure : Measure ℝ :=
  twoPointHurstMeasure (1 / 4) (3 / 4) (1 / 2)

/-- Equal-range (`H₁ = 1 / 4, H₂ = 3 / 4`), equal-mean (`1 / 2`) uniform Hurst measure from
Section 4 (l. 454, Figure 1). -/
@[expose]
noncomputable def benchmarkUniformMeasure : Measure ℝ :=
  uniformHurstMeasure (1 / 4) (3 / 4)

/-- Equal-range (`H₁ = 1 / 4, H₂ = 3 / 4`), equal-mean (`1 / 2`) symmetric Beta Hurst measure
with shape parameters `α = 1 / 2, β = 1 / 2` from Section 4 (l. 454, Figure 1). -/
@[expose]
noncomputable def benchmarkBetaMeasure : Measure ℝ :=
  betaIntervalHurstMeasure (1 / 4) (3 / 4) (1 / 2) (1 / 2)

/-- All three Section 4 benchmark Hurst laws are probability measures supported inside `(0, 1)`. -/
theorem benchmark_measures_isProbability_and_support :
    IsProbabilityMeasure benchmarkTwoPointMeasure ∧
      IsProbabilityMeasure benchmarkUniformMeasure ∧
      IsProbabilityMeasure benchmarkBetaMeasure ∧
      benchmarkTwoPointMeasure (Set.Ioo (0 : ℝ) 1)ᶜ = 0 ∧
      benchmarkUniformMeasure (Set.Ioo (0 : ℝ) 1)ᶜ = 0 ∧
      benchmarkBetaMeasure (Set.Ioo (0 : ℝ) 1)ᶜ = 0 := by
  refine ⟨isProbabilityMeasure_twoPointHurstMeasure (by norm_num) (by norm_num),
    isProbabilityMeasure_uniformHurstMeasure (by norm_num),
    ProbabilityTheory.isProbabilityMeasure_fourParamBetaMeasure (by norm_num) (by norm_num) _ _,
    twoPointHurstMeasure_compl_Ioo_eq_zero (by norm_num) (by norm_num),
    uniformHurstMeasure_compl_Ioo_eq_zero (by norm_num) (by norm_num), ?_⟩
  have hae : ∀ᵐ h ∂benchmarkBetaMeasure, h ∈ Set.Ioo (0 : ℝ) 1 := by
    filter_upwards [ProbabilityTheory.ae_mem_Ioo_fourParamBetaMeasure
      (p := 1 / 2) (q := 1 / 2) (by norm_num : (1 / 4 : ℝ) < 3 / 4)] with h hh
    exact ⟨by linarith [hh.1], by linarith [hh.2]⟩
  exact ae_iff.mp hae

/-- **Equal-mean property (Section 4, l. 455)**: all three benchmark Hurst exponent laws
(two-point, uniform, and symmetric beta on `(1 / 4, 3 / 4)`) have the exact same mean `1 / 2`. -/
theorem benchmark_measures_equal_mean :
    (∫ h, h ∂benchmarkTwoPointMeasure) = 1 / 2 ∧
      (∫ h, h ∂benchmarkUniformMeasure) = 1 / 2 ∧
      (∫ h, h ∂benchmarkBetaMeasure) = 1 / 2 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [benchmarkTwoPointMeasure, twoPointHurstMeasure_integral (by norm_num) (by norm_num)]
    norm_num
  · rw [benchmarkUniformMeasure, uniformHurstMeasure_integral (by norm_num)]
    norm_num
  · rw [benchmarkBetaMeasure, betaIntervalHurstMeasure_apply,
      ProbabilityTheory.integral_id_fourParamBetaMeasure (by norm_num) (by norm_num)]
    norm_num

/-- **Exact variance ordering across the three equal-mean benchmark laws (Section 4, l. 455)**:
`Var(ℋ_unif) = 1 / 48 < Var(ℋ_beta) = 1 / 32 < Var(ℋ_twoPoint) = 1 / 16`. -/
theorem benchmark_measures_variance_ordering :
    variance id benchmarkUniformMeasure = 1 / 48 ∧
      variance id benchmarkBetaMeasure = 1 / 32 ∧
      variance id benchmarkTwoPointMeasure = 1 / 16 ∧
      variance id benchmarkUniformMeasure < variance id benchmarkBetaMeasure ∧
      variance id benchmarkBetaMeasure < variance id benchmarkTwoPointMeasure := by
  have hmem (μ : Measure ℝ) [IsFiniteMeasure μ]
      (hsupp : μ (Set.Ioo (0 : ℝ) 1)ᶜ = 0) : MemLp id 2 μ := by
    refine MemLp.of_bound stronglyMeasurable_id.aestronglyMeasurable 1 ?_
    filter_upwards [ae_iff.mpr hsupp] with h hh
    rw [Real.norm_eq_abs, id_eq, abs_of_pos hh.1]; exact hh.2.le
  have hv_beta : variance id benchmarkBetaMeasure = 1 / 32 := by
    rw [benchmarkBetaMeasure, betaIntervalHurstMeasure_apply,
      ProbabilityTheory.variance_id_fourParamBetaMeasure (by norm_num) (by norm_num)]
    norm_num
  have hv_unif : variance id benchmarkUniformMeasure = 1 / 48 := by
    have : IsProbabilityMeasure benchmarkUniformMeasure :=
      isProbabilityMeasure_uniformHurstMeasure (by norm_num : (1 / 4 : ℝ) < 3 / 4)
    have hm := hmem _ benchmark_measures_isProbability_and_support.2.2.2.2.1
    rw [variance_eq_integral hm.aemeasurable]
    simp only [id_eq]
    rw [benchmark_measures_equal_mean.2.1, benchmarkUniformMeasure,
      uniformHurstMeasure_integral (by norm_num)]
    have hd : ∀ h ∈ Set.uIcc (1 / 4 : ℝ) (3 / 4),
        HasDerivAt (fun u : ℝ ↦ (u - 1 / 2) ^ 3 / 3) ((h - 1 / 2) ^ 2) h := fun h _ ↦
      ((((hasDerivAt_id h).sub_const (1 / 2 : ℝ)).pow 3).div_const 3).congr_deriv (by simp)
    have hc : Continuous (fun h : ℝ ↦ (h - 1 / 2) ^ 2) := (continuous_id.sub continuous_const).pow 2
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.continuousOn.intervalIntegrable]
    norm_num
  have hv_two : variance id benchmarkTwoPointMeasure = 1 / 16 := by
    have : IsProbabilityMeasure benchmarkTwoPointMeasure :=
      isProbabilityMeasure_twoPointHurstMeasure (H₁ := 1 / 4) (H₂ := 3 / 4) (p := 1 / 2)
        (by norm_num) (by norm_num)
    have hm := hmem _ benchmark_measures_isProbability_and_support.2.2.2.1
    rw [variance_eq_integral hm.aemeasurable]
    simp only [id_eq]
    rw [benchmark_measures_equal_mean.1, benchmarkTwoPointMeasure,
      twoPointHurstMeasure_integral (by norm_num) (by norm_num)]
    norm_num
  refine ⟨hv_unif, hv_beta, hv_two, ?_, ?_⟩ <;> linarith

/-- **Beta parameter benchmarks (Section 4, l. 469, Figure 2)**: on `(1 / 4, 3 / 4)`, the three
selected pairs `(α, β) ∈ {(0.7, 0.3), (0.5, 0.5), (0.3, 0.7)}` have exact means `3 / 5`, `1 / 2`,
and `2 / 5`, with antisymmetric skewness around the symmetric case `(0.5, 0.5)`. -/
theorem benchmark_beta_skewness_and_means :
    (∫ h, h ∂betaIntervalHurstMeasure (1 / 4) (3 / 4) (7 / 10) (3 / 10)) = 3 / 5 ∧
      (∫ h, h ∂betaIntervalHurstMeasure (1 / 4) (3 / 4) (1 / 2) (1 / 2)) = 1 / 2 ∧
      (∫ h, h ∂betaIntervalHurstMeasure (1 / 4) (3 / 4) (3 / 10) (7 / 10)) = 2 / 5 ∧
      ProbabilityTheory.betaSkewness (1 / 2) (1 / 2) = 0 ∧
      ProbabilityTheory.betaSkewness (3 / 10) (7 / 10) =
        -ProbabilityTheory.betaSkewness (7 / 10) (3 / 10) := by
  refine ⟨?_, ?_, ?_, ProbabilityTheory.betaSkewness_self (1 / 2),
    ProbabilityTheory.betaSkewness_swap (7 / 10) (3 / 10)⟩ <;>
  · rw [betaIntervalHurstMeasure_apply,
      ProbabilityTheory.integral_id_fourParamBetaMeasure (by norm_num) (by norm_num)]; norm_num

/-- **Unit-time MSD normalization (Section 4, Figure 1)**: for every probability measure `μ` on
`ℝ`, `fbmreMSD μ 1 = 1`; in particular this holds for all three benchmark Hurst laws. -/
theorem benchmark_msd_at_one :
    fbmreMSD benchmarkTwoPointMeasure 1 = 1 ∧
      fbmreMSD benchmarkUniformMeasure 1 = 1 ∧
      fbmreMSD benchmarkBetaMeasure 1 = 1 := by
  have h1 : ∀ μ : Measure ℝ, IsProbabilityMeasure μ → fbmreMSD μ 1 = 1 := fun μ _ ↦ by
    rw [fbmreMSD_apply, Real.log_one, mul_zero, mgf_zero]
  exact ⟨h1 _ benchmark_measures_isProbability_and_support.1,
    h1 _ benchmark_measures_isProbability_and_support.2.1,
    h1 _ benchmark_measures_isProbability_and_support.2.2.1⟩

/-- **Exact MSD formulas and accelerating-diffusion ordering (Section 4, ll. 453–465, Figure 1)**:
for every `t > 0` with `t ≠ 1`,
`t < fbmreMSD benchmarkUniformMeasure t < fbmreMSD benchmarkTwoPointMeasure t`,
demonstrating strictly faster diffusion than ordinary Brownian motion (`H = 1 / 2`) and the
convex-ordering amplification with Hurst variance. -/
theorem benchmark_msd_exact_and_ordering {t : ℝ} (ht₀ : 0 < t) (ht₁ : t ≠ 1) :
    fbmreMSD benchmarkTwoPointMeasure t =
        (1 / 2 : ℝ) * (t ^ (1 / 2 : ℝ) + t ^ (3 / 2 : ℝ)) ∧
      fbmreMSD benchmarkUniformMeasure t =
        (t ^ (3 / 2 : ℝ) - t ^ (1 / 2 : ℝ)) / Real.log t ∧
      t < fbmreMSD benchmarkUniformMeasure t ∧
      fbmreMSD benchmarkUniformMeasure t < fbmreMSD benchmarkTwoPointMeasure t := by
  have htwo : fbmreMSD benchmarkTwoPointMeasure t =
      (1 / 2 : ℝ) * (t ^ (1 / 2 : ℝ) + t ^ (3 / 2 : ℝ)) := by
    rw [benchmarkTwoPointMeasure, twoPointHurstMeasure_fbmreMSD (by norm_num) (by norm_num) ht₀]
    norm_num; ring
  have hunif : fbmreMSD benchmarkUniformMeasure t =
      (t ^ (3 / 2 : ℝ) - t ^ (1 / 2 : ℝ)) / Real.log t := by
    rw [benchmarkUniformMeasure, uniformHurstMeasure_fbmreMSD (by norm_num) ht₀ ht₁]; norm_num
  have hu : Real.log t ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one ht₀ ht₁
  set u : ℝ := Real.log t
  set v : ℝ := u / 2
  have hv : v ≠ 0 := div_ne_zero hu two_ne_zero
  have he1 : t ^ (1 / 2 : ℝ) = Real.exp (u / 2) := by
    rw [Real.rpow_def_of_pos ht₀]; congr 1; dsimp [u]; ring
  have he3 : t ^ (3 / 2 : ℝ) = Real.exp (3 * u / 2) := by
    rw [Real.rpow_def_of_pos ht₀]; congr 1; dsimp [u]; ring
  have het : t = Real.exp u := (Real.exp_log ht₀).symm
  have e1 : Real.exp (3 * u / 2) = Real.exp u * Real.exp v := by
    rw [← Real.exp_add]; congr 1; dsimp [v]; ring
  have e2 : Real.exp (u / 2) = Real.exp u * Real.exp (-v) := by
    rw [← Real.exp_add]; congr 1; dsimp [v]; ring
  have h_pos_pair : ∀ x : ℝ, 0 < x →
      1 < (Real.exp x - Real.exp (-x)) / (2 * x) ∧
        (Real.exp x - Real.exp (-x)) / (2 * x) < (Real.exp x + Real.exp (-x)) / 2 := fun x hx ↦ by
    have hf_d : ∀ y : ℝ, HasDerivAt (fun z : ℝ ↦ Real.exp z - Real.exp (-z) - 2 * z)
        (Real.exp y + Real.exp (-y) - 2) y := fun y ↦
      (((Real.hasDerivAt_exp y).sub ((Real.hasDerivAt_exp (-y)).comp y
        (hasDerivAt_neg y))).sub ((hasDerivAt_id y).const_mul (2 : ℝ))).congr_deriv (by simp)
    obtain ⟨d₁, hd₁, hsd₁⟩ := exists_hasDerivAt_eq_slope
      (fun z : ℝ ↦ Real.exp z - Real.exp (-z) - 2 * z)
      (fun z : ℝ ↦ Real.exp z + Real.exp (-z) - 2) hx
      (fun _ _ ↦ (by fun_prop : Continuous _).continuousAt.continuousWithinAt)
      (fun y _ ↦ hf_d y)
    have hcv := strictConvexOn_exp.2 (Set.mem_univ d₁) (Set.mem_univ (-d₁))
      (fun h ↦ hd₁.1.ne' (by linarith)) (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    simp only [smul_eq_mul, show (1 / 2 : ℝ) * d₁ + (1 / 2 : ℝ) * -d₁ = 0 by ring,
      Real.exp_zero] at hcv
    rw [neg_zero, Real.exp_zero, sub_self, mul_zero, sub_zero, sub_zero, sub_zero] at hsd₁
    have h1 : 1 < (Real.exp x - Real.exp (-x)) / (2 * x) :=
      (one_lt_div (by positivity)).mpr (by
        have : 0 < (Real.exp x - Real.exp (-x) - 2 * x) / x := by linarith
        linarith [(div_pos_iff_of_pos_right hx).mp this])
    let g : ℝ → ℝ := fun z ↦ z * (Real.exp z + Real.exp (-z)) - (Real.exp z - Real.exp (-z))
    have hg_d : ∀ y : ℝ, HasDerivAt g (y * (Real.exp y - Real.exp (-y))) y := fun y ↦
      (((hasDerivAt_id y).mul ((Real.hasDerivAt_exp y).add ((Real.hasDerivAt_exp (-y)).comp y
        (hasDerivAt_neg y)))).sub ((Real.hasDerivAt_exp y).sub
          ((Real.hasDerivAt_exp (-y)).comp y (hasDerivAt_neg y)))).congr_deriv (by dsimp; ring)
    obtain ⟨d₂, hd₂, hsd₂⟩ := exists_hasDerivAt_eq_slope g
      (fun y : ℝ ↦ y * (Real.exp y - Real.exp (-y))) hx
      (fun _ _ ↦ (by fun_prop : Continuous _).continuousAt.continuousWithinAt)
      (fun y _ ↦ hg_d y)
    rw [show g 0 = 0 by norm_num [g], sub_zero, sub_zero] at hsd₂
    have hd₂_pos : 0 < d₂ * (Real.exp d₂ - Real.exp (-d₂)) :=
      mul_pos hd₂.1 (sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith [hd₂.1])))
    have hg_pos : 0 < g x := (div_pos_iff_of_pos_right hx).mp (by linarith)
    dsimp [g] at hg_pos
    exact ⟨h1, (div_lt_div_iff₀ (by positivity) two_pos).mpr (by linarith)⟩
  have h_pair : 1 < (Real.exp v - Real.exp (-v)) / (2 * v) ∧
      (Real.exp v - Real.exp (-v)) / (2 * v) < (Real.exp v + Real.exp (-v)) / 2 := by
    rcases lt_or_gt_of_ne hv with hv_neg | hv_pos
    · have hp := h_pos_pair (-v) (neg_pos.mpr hv_neg)
      rw [neg_neg, mul_neg, div_neg, ← neg_div, neg_sub, add_comm (Real.exp (-v))] at hp
      exact hp
    · exact h_pos_pair v hv_pos
  have ht_lt_unif : t < fbmreMSD benchmarkUniformMeasure t := by
    rw [hunif, he1, he3, het, show (Real.exp (3 * u / 2) - Real.exp (u / 2)) / u =
        Real.exp u * ((Real.exp v - Real.exp (-v)) / (2 * v)) by
      rw [e1, e2]; dsimp [v]; field_simp [hu]]
    nlinarith [Real.exp_pos u, h_pair.1]
  have hunif_lt_two : fbmreMSD benchmarkUniformMeasure t < fbmreMSD benchmarkTwoPointMeasure t := by
    rw [hunif, htwo, he1, he3, show (Real.exp (3 * u / 2) - Real.exp (u / 2)) / u =
          Real.exp u * ((Real.exp v - Real.exp (-v)) / (2 * v)) by
        rw [e1, e2]; dsimp [v]; field_simp [hu],
      show (1 / 2 : ℝ) * (Real.exp (u / 2) + Real.exp (3 * u / 2)) =
          Real.exp u * ((Real.exp v + Real.exp (-v)) / 2) by rw [e1, e2]; ring]
    exact mul_lt_mul_of_pos_left h_pair.2 (Real.exp_pos u)
  exact ⟨htwo, hunif, ht_lt_unif, hunif_lt_two⟩

/-- **Two-point persistence transition benchmark (Section 4, ll. 528–555, Figures 4(a) & 5)**:
at `H₁ = 1 / 4`, `H₂ = 3 / 4`, `p = 1 / 2`, and `Δ = 1 / 100`, the increment ACVF is strictly
negative at `τ = Δ` and at the small carpet-plot lag `τ = 1 / 10`, becomes strictly positive by
`τ = 40` (after crossing zero around `τ ≈ 30`) and remains positive as `τ → ∞`, with an explicit
zero crossing `τ₀ > 1 / 100`. -/
theorem benchmark_twoPoint_persistence_transition :
    fbmreACVF benchmarkTwoPointMeasure (1 / 100) (1 / 100) < 0 ∧
      fbmreACVF benchmarkTwoPointMeasure (1 / 10) (1 / 100) < 0 ∧
      0 < fbmreACVF benchmarkTwoPointMeasure 40 (1 / 100) ∧
      (∀ᶠ τ in atTop, 0 < fbmreACVF benchmarkTwoPointMeasure τ (1 / 100)) ∧
      ∃ τ₀ > (1 / 100 : ℝ), fbmreACVF benchmarkTwoPointMeasure τ₀ (1 / 100) = 0 := by
  have h32 {x : ℝ} (hx : 0 < x) : x ^ (3 / 2 : ℝ) = x * Real.sqrt x := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hx, Real.rpow_one,
      Real.sqrt_eq_rpow]
  have h_thresh : (1 - (1 / 2 : ℝ)) * ((2 : ℝ) ^ (2 * (3 / 4 : ℝ) - 1) - 1) *
      (1 / 100 : ℝ) ^ (2 * (3 / 4 - 1 / 4 : ℝ)) <
      (1 / 2 : ℝ) * (1 - (2 : ℝ) ^ (2 * (1 / 4 : ℝ) - 1)) := by
    rw [show 2 * (3 / 4 : ℝ) - 1 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow,
      show 2 * (1 / 4 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg (by norm_num),
      ← Real.sqrt_eq_rpow, show 2 * (3 / 4 - 1 / 4 : ℝ) = 1 by norm_num, Real.rpow_one]
    have hlo : 5 / 4 < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by norm_num)
    have hhi : Real.sqrt 2 < 3 / 2 := Real.sqrt_two_lt_three_halves
    have hinv : (Real.sqrt 2)⁻¹ < 4 / 5 := by
      rw [inv_lt_comm₀ (by positivity) (by norm_num)]; linarith
    linarith
  obtain ⟨h_diag, h_ev, h_cross⟩ :=
    twoPointHurstMeasure_persistence_transition_of_lt (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) h_thresh
  have h_neg_tenth : fbmreACVF benchmarkTwoPointMeasure (1 / 10) (1 / 100) < 0 := by
    rw [benchmarkTwoPointMeasure, twoPointHurstMeasure_fbmreACVF (by norm_num) (by norm_num),
      fgnACVF_apply, fgnACVF_apply]
    norm_num [show |(1 / 10 : ℝ) - 1 / 100| = 9 / 100 by norm_num]
    rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, h32 (by norm_num), h32 (by norm_num)]
    have hs11 : Real.sqrt (11 / 100) < 3317 / 10000 :=
      (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    have hs10 : 3162 / 10000 < Real.sqrt (1 / 10) := Real.lt_sqrt_of_sq_lt (by norm_num)
    linarith
  have h_pos_forty : 0 < fbmreACVF benchmarkTwoPointMeasure 40 (1 / 100) := by
    rw [benchmarkTwoPointMeasure, twoPointHurstMeasure_fbmreACVF (by norm_num) (by norm_num),
      fgnACVF_apply, fgnACVF_apply]
    norm_num [show |(40 : ℝ) - 1 / 100| = 3999 / 100 by norm_num]
    rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
      h32 (by norm_num), h32 (by norm_num), h32 (by norm_num)]
    have ha_lo : 63253458 / 10000000 < Real.sqrt (4001 / 100) :=
      Real.lt_sqrt_of_sq_lt (by norm_num)
    have hb_lo : 63237647 / 10000000 < Real.sqrt (3999 / 100) :=
      Real.lt_sqrt_of_sq_lt (by norm_num)
    have hc_hi : Real.sqrt 40 < 63245554 / 10000000 :=
      (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    linarith
  exact ⟨h_diag, h_neg_tenth, h_pos_forty, h_ev, h_cross⟩

/-- **Ordinary Brownian motion reduction (Section 4, l. 555)**: when `H₁ = H₂ = 1 / 2` and
`p = 1 / 2`, the two-point Hurst measure collapses to the Dirac mass `δ_{1/2}`, the MSD grows
linearly (`fbmreMSD = t` for `t > 0`), and the increment autocovariance vanishes identically
(`fbmreACVF = 0`) for all non-overlapping lags `0 < Δ ≤ τ`. -/
theorem benchmark_brownian_reduction :
    twoPointHurstMeasure (1 / 2) (1 / 2) (1 / 2) = Measure.dirac (1 / 2) ∧
      (∀ t : ℝ, 0 < t → fbmreMSD (twoPointHurstMeasure (1 / 2) (1 / 2) (1 / 2)) t = t) ∧
      (∀ τ Δ : ℝ, 0 < Δ → Δ ≤ τ →
        fbmreACVF (twoPointHurstMeasure (1 / 2) (1 / 2) (1 / 2)) τ Δ = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [twoPointHurstMeasure_apply]; norm_num [← add_smul, ← ENNReal.ofReal_add]
  · intro t ht; rw [twoPointHurstMeasure_fbmreMSD (by norm_num) (by norm_num) ht]; norm_num; ring
  · intro τ Δ hΔ hΔτ
    rw [twoPointHurstMeasure_fbmreACVF (by norm_num) (by norm_num), fgnACVF_apply]
    norm_num [abs_of_nonneg (sub_nonneg.mpr hΔτ)]; ring

/-! ### Part 3: Appendix B Case (a) Small-`τ` Uniform ACVF Asymptotics (`Δ ≪ τ ≪ 1`) -/

private lemma rpow_symm_cubic_bound_nb {a : ℝ} (ha₀ : 0 < a) (ha₂ : a < 2) {u : ℝ}
    (hu₀ : 0 ≤ u) (hu₁ : u ≤ 1 / 2) :
    |(1 + u) ^ a + (1 - u) ^ a - 2 - a * (a - 1) * u ^ 2| ≤ 64 * u ^ 3 := by
  rcases eq_or_lt_of_le hu₀ with rfl | hu_pos
  · norm_num
  have hd_add (c v : ℝ) (hv : -1 < v) :
      HasDerivAt (fun x ↦ (1 + x) ^ c) (c * (1 + v) ^ (c - 1)) v := by
    simpa using ((hasDerivAt_id v).const_add 1).rpow_const (p := c) (Or.inl (by dsimp; linarith))
  have hd_sub (c v : ℝ) (hv : v < 1) :
      HasDerivAt (fun x ↦ (1 - x) ^ c) (-c * (1 - v) ^ (c - 1)) v := by
    simpa [neg_mul] using
      ((hasDerivAt_id v).const_sub 1).rpow_const (p := c) (Or.inl (by dsimp; linarith))
  let h : ℝ → ℝ := fun v ↦ (1 + v) ^ a + (1 - v) ^ a - 2 - a * (a - 1) * v ^ 2
  let h' : ℝ → ℝ := fun v ↦ a * (1 + v) ^ (a - 1) - a * (1 - v) ^ (a - 1) - 2 * a * (a - 1) * v
  let h'' : ℝ → ℝ := fun v ↦ a * (a - 1) * ((1 + v) ^ (a - 2) + (1 - v) ^ (a - 2) - 2)
  let h''' : ℝ → ℝ := fun v ↦ a * (a - 1) * (a - 2) * ((1 + v) ^ (a - 3) - (1 - v) ^ (a - 3))
  have hh : ∀ v ∈ Set.Icc (0 : ℝ) u, HasDerivAt h (h' v) v := fun v hv ↦
    ((((hd_add a v (by linarith [hv.1])).add (hd_sub a v (by linarith [hv.2, hu₁]))).sub_const
      2).sub ((hasDerivAt_pow 2 v).const_mul (a * (a - 1)))).congr_deriv (by dsimp [h']; ring)
  have hh' : ∀ v ∈ Set.Icc (0 : ℝ) u, HasDerivAt h' (h'' v) v := fun v hv ↦
    ((((hd_add (a - 1) v (by linarith [hv.1])).const_mul a).sub
      ((hd_sub (a - 1) v (by linarith [hv.2, hu₁])).const_mul a)).sub
      ((hasDerivAt_id v).const_mul (2 * a * (a - 1)))).congr_deriv (by dsimp [h'']; ring_nf)
  have hh'' : ∀ v ∈ Set.Icc (0 : ℝ) u, HasDerivAt h'' (h''' v) v := fun v hv ↦
    ((((hd_add (a - 2) v (by linarith [hv.1])).add
      (hd_sub (a - 2) v (by linarith [hv.2, hu₁]))).sub_const 2).const_mul
      (a * (a - 1))).congr_deriv (by dsimp [Pi.add_apply, h''']; ring_nf)
  obtain ⟨c₁, hc₁, hmvt₁⟩ := exists_hasDerivAt_eq_slope h h' hu_pos
    (fun v hv ↦ (hh v hv).continuousAt.continuousWithinAt)
    (fun v hv ↦ hh v (Set.Ioo_subset_Icc_self hv))
  obtain ⟨c₂, hc₂, hmvt₂⟩ := exists_hasDerivAt_eq_slope h' h'' hc₁.1
    (fun v hv ↦ (hh' v ⟨hv.1, hv.2.trans hc₁.2.le⟩).continuousAt.continuousWithinAt)
    (fun v hv ↦ hh' v ⟨hv.1.le, hv.2.le.trans hc₁.2.le⟩)
  obtain ⟨c₃, hc₃, hmvt₃⟩ := exists_hasDerivAt_eq_slope h'' h''' hc₂.1
    (fun v hv ↦ (hh'' v ⟨hv.1,
      hv.2.trans (hc₂.2.le.trans hc₁.2.le)⟩).continuousAt.continuousWithinAt)
    (fun v hv ↦ hh'' v ⟨hv.1.le, hv.2.le.trans (hc₂.2.le.trans hc₁.2.le)⟩)
  rw [show h 0 = 0 by norm_num [h], sub_zero, sub_zero] at hmvt₁
  rw [show h' 0 = 0 by simp [h'], sub_zero, sub_zero] at hmvt₂
  rw [show h'' 0 = 0 by norm_num [h''], sub_zero, sub_zero] at hmvt₃
  have h_eq : h u = h''' c₃ * c₂ * c₁ * u := by
    rw [((eq_div_iff hu_pos.ne').mp hmvt₁).symm, ((eq_div_iff hc₁.1.ne').mp hmvt₂).symm,
      ((eq_div_iff hc₂.1.ne').mp hmvt₃).symm]
  have hc₃_le : c₃ ≤ 1 / 2 := hc₃.2.le.trans (hc₂.2.le.trans (hc₁.2.le.trans hu₁))
  have h_yb (y : ℝ) (hy : 1 / 2 ≤ y) : y ^ (a - 3) ≤ 8 := calc
    y ^ (a - 3) ≤ (1 / 2 : ℝ) ^ (a - 3) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hy (by linarith)
    _ ≤ (1 / 2 : ℝ) ^ (-3 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge (by positivity) (by norm_num) (by linarith)
    _ = 8 := by norm_num
  have h_diff : |(1 + c₃) ^ (a - 3) - (1 - c₃) ^ (a - 3)| ≤ 16 := by
    have hb1 := h_yb (1 + c₃) (by linarith [hc₃.1]); have hb2 := h_yb (1 - c₃) (by linarith)
    have hp1 := Real.rpow_nonneg (by linarith [hc₃.1] : 0 ≤ 1 + c₃) (a - 3)
    have hp2 := Real.rpow_nonneg (by linarith : 0 ≤ 1 - c₃) (a - 3)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have h_coef : |a * (a - 1) * (a - 2)| ≤ 4 := by
    have h2 : |a - 1| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    have h3 : |a - 2| ≤ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
    rw [abs_mul, abs_mul, abs_of_pos ha₀]
    calc a * |a - 1| * |a - 2| ≤ 2 * 1 * 2 := by gcongr
      _ = 4 := by norm_num
  have hc1_u : c₁ ≤ u := hc₁.2.le; have hc2_u : c₂ ≤ u := hc₂.2.le.trans hc1_u
  calc |h u| = |a * (a - 1) * (a - 2)| * |(1 + c₃) ^ (a - 3) - (1 - c₃) ^ (a - 3)| *
          c₂ * c₁ * u := by
        rw [h_eq]; simp only [h''', abs_mul, abs_of_pos hu_pos, abs_of_pos hc₁.1, abs_of_pos hc₂.1]
    _ ≤ 4 * 16 * u * u * u := by have := hc₁.1.le; have := hc₂.1.le; gcongr
    _ = 64 * u ^ 3 := by ring

/-- **Appendix B case (a) (`Δ ≪ τ ≪ 1`) uniform ACVF two-term quantitative bound**
(`Chaos_text.tex`, ll. 910–914): for `0 < H₁ < H₂ < 1`, `0 < τ < exp (-1)`, and
`0 < Δ ≤ τ / 2`, the uniform FBMRE increment ACVF matches the two-term formula of Appendix B up to
an explicit `O(Δ^3 τ^{2 H₁ - 3} + Δ^2 τ^{2(H₁ - 1)} / (log τ)^2)` error. -/
theorem uniformHurstMeasure_fbmreACVF_smallTau_twoTerm_bound {H₁ H₂ τ Δ : ℝ}
    (hH₁ : 0 < H₁) (hH : H₁ < H₂) (hH₂ : H₂ < 1)
    (hτ0 : 0 < τ) (hτ_exp : τ < Real.exp (-1)) (hΔ0 : 0 < Δ) (hΔτ : Δ ≤ τ / 2) :
    |fbmreACVF (uniformHurstMeasure H₁ H₂) τ Δ -
      Δ ^ 2 / (2 * (H₂ - H₁) * Real.log τ) *
        (H₂ * (2 * H₂ - 1) * τ ^ (2 * (H₂ - 1)) -
          H₁ * (2 * H₁ - 1) * τ ^ (2 * (H₁ - 1)))| ≤
      32 * Δ ^ 3 * τ ^ (2 * H₁ - 3) +
        (3 / 4 : ℝ) * Δ ^ 2 * (H₂ - H₁)⁻¹ * τ ^ (2 * (H₁ - 1)) / (Real.log τ) ^ 2 := by
  have hτ1 : τ < 1 := lt_trans hτ_exp (Real.exp_lt_one_iff.mpr (by norm_num))
  have hlog_neg : Real.log τ < 0 := Real.log_neg hτ0 hτ1
  have h_u1 : Δ / τ ≤ 1 / 2 := (div_le_iff₀ hτ0).mpr (by linarith)
  have hc_pow : Continuous (fun h : ℝ ↦ τ ^ (2 * (h - 1))) :=
    continuous_const.rpow (continuous_const.mul (continuous_id.sub continuous_const))
      fun _ ↦ Or.inl hτ0.ne'
  have hc_main : Continuous (fun h : ℝ ↦ Δ ^ 2 * h * (2 * h - 1) * τ ^ (2 * (h - 1))) := by
    fun_prop
  have hc_fgn : Continuous (fun h : ℝ ↦ fgnACVF h τ Δ) := by
    simp only [fgnACVF_def]
    exact (((continuous_const.rpow (continuous_const.mul continuous_id)
      fun _ ↦ Or.inl (by positivity)).add (continuous_const.rpow
      (continuous_const.mul continuous_id) fun _ ↦ Or.inl (abs_pos.mpr (by linarith)).ne')).sub
      ((continuous_const.rpow (continuous_const.mul continuous_id)
        fun _ ↦ Or.inl hτ0.ne').const_mul 2)).const_mul (1 / 2 : ℝ)
  have h_rem1_bd : |(H₂ - H₁)⁻¹ *
      (∫ h in H₁..H₂, (fgnACVF h τ Δ - Δ ^ 2 * h * (2 * h - 1) * τ ^ (2 * (h - 1))))| ≤
      32 * Δ ^ 3 * τ ^ (2 * H₁ - 3) := by
    rw [abs_mul, abs_of_pos (inv_pos.mpr (sub_pos.mpr hH))]
    have h_int1 : |∫ h in H₁..H₂, (fgnACVF h τ Δ - Δ ^ 2 * h * (2 * h - 1) * τ ^ (2 * (h - 1)))| ≤
        (32 * Δ ^ 3 * τ ^ (2 * H₁ - 3)) * |H₂ - H₁| := by
      rw [← Real.norm_eq_abs]
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun h hh ↦ ?_
      rw [Set.uIoc_of_le hH.le] at hh
      have h3 := rpow_symm_cubic_bound_nb (by linarith [hh.1] : 0 < 2 * h)
        (by linarith [hh.2] : 2 * h < 2) (by positivity) h_u1
      have hpow_sq : τ ^ (2 * h) * (Δ / τ) ^ 2 = Δ ^ 2 * τ ^ (2 * (h - 1)) := by
        rw [div_pow, mul_div_left_comm]; congr 1
        rw [← Real.rpow_two, ← Real.rpow_sub hτ0]; ring_nf
      have h_id : fgnACVF h τ Δ - Δ ^ 2 * h * (2 * h - 1) * τ ^ (2 * (h - 1)) =
          (1 / 2 : ℝ) * τ ^ (2 * h) * ((1 + Δ / τ) ^ (2 * h) + (1 - Δ / τ) ^ (2 * h) - 2 -
            2 * h * (2 * h - 1) * (Δ / τ) ^ 2) := by
        rw [fgnACVF_apply, abs_of_pos (by linarith),
          show τ + Δ = τ * (1 + Δ / τ) by field_simp [hτ0.ne'],
          show τ - Δ = τ * (1 - Δ / τ) by field_simp [hτ0.ne'],
          Real.mul_rpow hτ0.le (by positivity),
          Real.mul_rpow hτ0.le (sub_nonneg.mpr (h_u1.trans (by norm_num))),
          show Δ ^ 2 * h * (2 * h - 1) * τ ^ (2 * (h - 1)) =
            h * (2 * h - 1) * (τ ^ (2 * h) * (Δ / τ) ^ 2) by rw [hpow_sq]; ring]; ring
      have hpow_cub : τ ^ (2 * h) * (Δ / τ) ^ 3 = Δ ^ 3 * τ ^ (2 * h - 3) := by
        rw [div_pow, ← Real.rpow_natCast τ 3, Nat.cast_ofNat, mul_div_left_comm,
          ← Real.rpow_sub hτ0]
      have h_exp_le : τ ^ (2 * h - 3) ≤ τ ^ (2 * H₁ - 3) :=
        Real.rpow_le_rpow_of_exponent_ge hτ0 hτ1.le (by linarith [hh.1])
      rw [Real.norm_eq_abs, h_id, abs_mul, abs_mul,
        abs_of_pos (by positivity : (0 : ℝ) < 1 / 2), abs_of_pos (Real.rpow_pos_of_pos hτ0 _)]
      calc (1 / 2 : ℝ) * τ ^ (2 * h) * |(1 + Δ / τ) ^ (2 * h) + (1 - Δ / τ) ^ (2 * h) - 2 -
            2 * h * (2 * h - 1) * (Δ / τ) ^ 2|
          ≤ (1 / 2 : ℝ) * τ ^ (2 * h) * (64 * (Δ / τ) ^ 3) := by gcongr
        _ = 32 * Δ ^ 3 * τ ^ (2 * h - 3) := by
          rw [show (1 / 2 : ℝ) * τ ^ (2 * h) * (64 * (Δ / τ) ^ 3) =
            32 * (τ ^ (2 * h) * (Δ / τ) ^ 3) by ring, hpow_cub]; ring
        _ ≤ 32 * Δ ^ 3 * τ ^ (2 * H₁ - 3) := by gcongr
    calc (H₂ - H₁)⁻¹ *
          |∫ h in H₁..H₂, (fgnACVF h τ Δ - Δ ^ 2 * h * (2 * h - 1) * τ ^ (2 * (h - 1)))|
        ≤ (H₂ - H₁)⁻¹ * ((32 * Δ ^ 3 * τ ^ (2 * H₁ - 3)) * |H₂ - H₁|) := by gcongr
      _ = 32 * Δ ^ 3 * τ ^ (2 * H₁ - 3) := by
          rw [abs_of_pos (sub_pos.mpr hH)]; field_simp [(sub_pos.mpr hH).ne']
  have h_ibp : (∫ h in H₁..H₂, h * (2 * h - 1) * τ ^ (2 * (h - 1))) =
      (H₂ * (2 * H₂ - 1) * τ ^ (2 * (H₂ - 1)) - H₁ * (2 * H₁ - 1) * τ ^ (2 * (H₁ - 1))) /
        (2 * Real.log τ) -
      (2 * Real.log τ)⁻¹ * (∫ h in H₁..H₂, (4 * h - 1) * τ ^ (2 * (h - 1))) := by
    have hd_pow (h : ℝ) : HasDerivAt (fun u ↦ τ ^ (2 * (u - 1)))
        (2 * Real.log τ * τ ^ (2 * (h - 1))) h :=
      ((((hasDerivAt_id h).sub_const 1).const_mul 2).const_rpow hτ0).congr_deriv
        (by simp only [id_eq, mul_one]; ring)
    have hd_poly (h : ℝ) : HasDerivAt (fun u ↦ u * (2 * u - 1)) (4 * h - 1) h :=
      ((hasDerivAt_id h).mul (((hasDerivAt_id h).const_mul 2).sub_const 1)).congr_deriv
        (by simp only [id_eq, mul_one]; ring)
    have hd_prod : ∀ h ∈ Set.uIcc H₁ H₂,
        HasDerivAt (fun u ↦ u * (2 * u - 1) * τ ^ (2 * (u - 1)) / (2 * Real.log τ))
          ((2 * Real.log τ)⁻¹ * ((4 * h - 1) * τ ^ (2 * (h - 1))) +
            h * (2 * h - 1) * τ ^ (2 * (h - 1))) h := fun h _ ↦
      (((hd_poly h).mul (hd_pow h)).div_const (2 * Real.log τ)).congr_deriv
        (by field_simp [hlog_neg.ne])
    have hc1 : Continuous (fun h : ℝ ↦ (2 * Real.log τ)⁻¹ * ((4 * h - 1) * τ ^ (2 * (h - 1)))) :=
      by fun_prop
    have hc2 : Continuous (fun h : ℝ ↦ h * (2 * h - 1) * τ ^ (2 * (h - 1))) := by fun_prop
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd_prod
      (hc1.add hc2).continuousOn.intervalIntegrable
    rw [intervalIntegral.integral_add hc1.continuousOn.intervalIntegrable
      hc2.continuousOn.intervalIntegrable, intervalIntegral.integral_const_mul] at hftc
    linarith [sub_div (H₂ * (2 * H₂ - 1) * τ ^ (2 * (H₂ - 1)))
      (H₁ * (2 * H₁ - 1) * τ ^ (2 * (H₁ - 1))) (2 * Real.log τ)]
  have h_pow_int : (∫ h in H₁..H₂, τ ^ (2 * (h - 1))) =
      (τ ^ (2 * (H₂ - 1)) - τ ^ (2 * (H₁ - 1))) / (2 * Real.log τ) := by
    have hd : ∀ h ∈ Set.uIcc H₁ H₂,
        HasDerivAt (fun u ↦ τ ^ (2 * (u - 1)) / (2 * Real.log τ)) (τ ^ (2 * (h - 1))) h :=
      fun h _ ↦ (((((hasDerivAt_id h).sub_const 1).const_mul 2).const_rpow hτ0).div_const
        (2 * Real.log τ)).congr_deriv (by simp only [id_eq, mul_one]; field_simp [hlog_neg.ne])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc_pow.continuousOn.intervalIntegrable,
      sub_div]
  have h_rem2_bd : |(H₂ - H₁)⁻¹ *
      (∫ h in H₁..H₂, Δ ^ 2 * h * (2 * h - 1) * τ ^ (2 * (h - 1))) -
      Δ ^ 2 / (2 * (H₂ - H₁) * Real.log τ) *
        (H₂ * (2 * H₂ - 1) * τ ^ (2 * (H₂ - 1)) -
          H₁ * (2 * H₁ - 1) * τ ^ (2 * (H₁ - 1)))| ≤
      (3 / 4 : ℝ) * Δ ^ 2 * (H₂ - H₁)⁻¹ * τ ^ (2 * (H₁ - 1)) / (Real.log τ) ^ 2 := by
    have h_factor : (∫ h in H₁..H₂, Δ ^ 2 * h * (2 * h - 1) * τ ^ (2 * (h - 1))) =
        Δ ^ 2 * (∫ h in H₁..H₂, h * (2 * h - 1) * τ ^ (2 * (h - 1))) := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun h _ ↦ by ring
    have h_diff2 : (H₂ - H₁)⁻¹ *
        (∫ h in H₁..H₂, Δ ^ 2 * h * (2 * h - 1) * τ ^ (2 * (h - 1))) -
        Δ ^ 2 / (2 * (H₂ - H₁) * Real.log τ) *
          (H₂ * (2 * H₂ - 1) * τ ^ (2 * (H₂ - 1)) - H₁ * (2 * H₁ - 1) * τ ^ (2 * (H₁ - 1))) =
        -(Δ ^ 2 * (H₂ - H₁)⁻¹ * (2 * Real.log τ)⁻¹ *
          (∫ h in H₁..H₂, (4 * h - 1) * τ ^ (2 * (h - 1)))) := by
      rw [h_factor, h_ibp]; field_simp [(sub_pos.mpr hH).ne', hlog_neg.ne]; ring
    have hneglog : 0 < -Real.log τ := neg_pos.mpr hlog_neg
    have h_abs_int : |∫ h in H₁..H₂, (4 * h - 1) * τ ^ (2 * (h - 1))| ≤
        3 * (τ ^ (2 * (H₁ - 1)) / (2 * (-Real.log τ))) := by
      have hc_lin : Continuous (fun h : ℝ ↦ (4 * h - 1) * τ ^ (2 * (h - 1))) := by fun_prop
      calc |∫ h in H₁..H₂, (4 * h - 1) * τ ^ (2 * (h - 1))|
          ≤ ∫ h in H₁..H₂, |(4 * h - 1) * τ ^ (2 * (h - 1))| :=
            intervalIntegral.abs_integral_le_integral_abs hH.le
        _ ≤ ∫ h in H₁..H₂, 3 * τ ^ (2 * (h - 1)) := by
            refine intervalIntegral.integral_mono_on hH.le
              hc_lin.abs.continuousOn.intervalIntegrable
              (hc_pow.const_mul 3).continuousOn.intervalIntegrable fun h hh ↦ ?_
            rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hτ0 _)]
            have hlin : |4 * h - 1| ≤ 3 := abs_le.mpr ⟨by linarith [hh.1], by linarith [hh.2]⟩
            gcongr
        _ = 3 * (∫ h in H₁..H₂, τ ^ (2 * (h - 1))) := intervalIntegral.integral_const_mul _ _
        _ = 3 * ((τ ^ (2 * (H₁ - 1)) - τ ^ (2 * (H₂ - 1))) / (2 * (-Real.log τ))) := by
            rw [h_pow_int]; ring
        _ ≤ 3 * (τ ^ (2 * (H₁ - 1)) / (2 * (-Real.log τ))) := by
            have : 0 ≤ τ ^ (2 * (H₂ - 1)) := (Real.rpow_pos_of_pos hτ0 _).le
            gcongr; linarith
    have hneg2 : 0 < -(2 * Real.log τ) := by linarith
    rw [h_diff2, abs_neg, abs_mul, abs_mul, abs_mul, abs_of_pos (sq_pos_of_pos hΔ0),
      abs_of_pos (inv_pos.mpr (sub_pos.mpr hH)), abs_inv,
      abs_of_neg (by linarith : 2 * Real.log τ < 0)]
    calc Δ ^ 2 * (H₂ - H₁)⁻¹ * (-(2 * Real.log τ))⁻¹ *
          |∫ h in H₁..H₂, (4 * h - 1) * τ ^ (2 * (h - 1))|
        ≤ Δ ^ 2 * (H₂ - H₁)⁻¹ * (-(2 * Real.log τ))⁻¹ *
          (3 * (τ ^ (2 * (H₁ - 1)) / (2 * (-Real.log τ)))) := by gcongr
      _ = (3 / 4 : ℝ) * Δ ^ 2 * (H₂ - H₁)⁻¹ * τ ^ (2 * (H₁ - 1)) / (Real.log τ) ^ 2 := by
          field_simp [hlog_neg.ne]; ring
  let E₁ := (H₂ - H₁)⁻¹ *
    (∫ h in H₁..H₂, (fgnACVF h τ Δ - Δ ^ 2 * h * (2 * h - 1) * τ ^ (2 * (h - 1))))
  let E₂ := (H₂ - H₁)⁻¹ * (∫ h in H₁..H₂, Δ ^ 2 * h * (2 * h - 1) * τ ^ (2 * (h - 1))) -
    Δ ^ 2 / (2 * (H₂ - H₁) * Real.log τ) *
      (H₂ * (2 * H₂ - 1) * τ ^ (2 * (H₂ - 1)) - H₁ * (2 * H₁ - 1) * τ ^ (2 * (H₁ - 1)))
  calc |fbmreACVF (uniformHurstMeasure H₁ H₂) τ Δ -
        Δ ^ 2 / (2 * (H₂ - H₁) * Real.log τ) *
          (H₂ * (2 * H₂ - 1) * τ ^ (2 * (H₂ - 1)) - H₁ * (2 * H₁ - 1) * τ ^ (2 * (H₁ - 1)))|
      = |E₁ + E₂| := by
        congr 1; dsimp only [E₁, E₂]
        rw [uniformHurstMeasure_fbmreACVF_eq_integral hH, intervalIntegral.integral_sub
          hc_fgn.continuousOn.intervalIntegrable hc_main.continuousOn.intervalIntegrable]; ring
    _ ≤ |E₁| + |E₂| := abs_add_le E₁ E₂
    _ ≤ 32 * Δ ^ 3 * τ ^ (2 * H₁ - 3) +
        (3 / 4 : ℝ) * Δ ^ 2 * (H₂ - H₁)⁻¹ * τ ^ (2 * (H₁ - 1)) / (Real.log τ) ^ 2 :=
        add_le_add h_rem1_bd h_rem2_bd

/-- **Leading small-`τ` (`Δ ≪ τ ≪ 1`) ACVF asymptotic for the uniform Hurst distribution**
(Appendix B case (a), `Chaos_text.tex` ll. 910–914): when `0 < H₁ < H₂ < 1`, `H₁ ≠ 1 / 2`, and
`Δ(τ) > 0` satisfies `(Δ(τ) / τ) * log(1 / τ) → 0` as `τ → 0⁺`,
`C_ℋ(τ, Δ(τ)) ~ Δ(τ)^2 H₁ (2 H₁ - 1) τ^{2(H₁ - 1)} / (2 (H₂ - H₁) log(1 / τ))` as `τ → 0⁺`. -/
theorem uniformHurstMeasure_fbmreACVF_smallTau_tendsto {H₁ H₂ : ℝ}
    (hH₁ : 0 < H₁) (hH : H₁ < H₂) (hH₂ : H₂ < 1) (hH₁_ne : H₁ ≠ 1 / 2)
    {Δ : ℝ → ℝ} (hΔ_pos : ∀ᶠ τ in 𝓝[>] 0, 0 < Δ τ)
    (hΔ_small : Tendsto (fun τ : ℝ ↦ (Δ τ / τ) * Real.log (1 / τ)) (𝓝[>] 0) (𝓝 0)) :
    Tendsto
      (fun τ : ℝ ↦ fbmreACVF (uniformHurstMeasure H₁ H₂) τ (Δ τ) /
        ((Δ τ) ^ 2 * H₁ * (2 * H₁ - 1) * τ ^ (2 * (H₁ - 1)) /
          (2 * (H₂ - H₁) * Real.log (1 / τ))))
      (𝓝[>] 0) (𝓝 1) := by
  have h2H₁_ne : 2 * H₁ - 1 ≠ 0 := fun heq ↦ hH₁_ne (by linarith)
  let K₁ : ℝ := 64 * (H₂ - H₁) / (H₁ * |2 * H₁ - 1|)
  let K₂ : ℝ := (3 / 2 : ℝ) / (H₁ * |2 * H₁ - 1|)
  let K₃ : ℝ := |H₂ * (2 * H₂ - 1) / (H₁ * (2 * H₁ - 1))|
  have h_inv_log : Tendsto (fun τ : ℝ ↦ (Real.log (1 / τ))⁻¹) (𝓝[>] 0) (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_log_atTop.comp tendsto_one_div_nhdsGT_zero)
  have h_pow_diff : Tendsto (fun τ : ℝ ↦ τ ^ (2 * (H₂ - H₁))) (𝓝[>] 0) (𝓝 0) := by
    have hc := (continuousAt_rpow_const 0 (2 * (H₂ - H₁)) (Or.inr (by linarith))).tendsto
    simpa [Real.zero_rpow (by linarith : 2 * (H₂ - H₁) ≠ 0)] using hc.mono_left nhdsWithin_le_nhds
  have hΔ_div : Tendsto (fun τ : ℝ ↦ Δ τ / τ) (𝓝[>] 0) (𝓝 0) := by
    have hp := hΔ_small.mul h_inv_log; rw [mul_zero] at hp
    refine hp.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with τ hτ
    rw [mul_assoc, mul_inv_cancel₀ (Real.log_pos (one_lt_one_div hτ.1 hτ.2)).ne', mul_one]
  have hΔτ : ∀ᶠ τ in 𝓝[>] 0, Δ τ ≤ τ / 2 := by
    filter_upwards [hΔ_div.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
      self_mem_nhdsWithin] with τ hq (hτ0 : 0 < τ)
    linarith [(div_le_iff₀ hτ0).mp hq.le]
  have h_err : Tendsto
      (fun τ : ℝ ↦ K₁ * ((Δ τ / τ) * Real.log (1 / τ)) +
        K₂ * (Real.log (1 / τ))⁻¹ + K₃ * τ ^ (2 * (H₂ - H₁))) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((hΔ_small.const_mul K₁).add (h_inv_log.const_mul K₂)).add (h_pow_diff.const_mul K₃)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_err
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
  filter_upwards [hΔ_pos, hΔτ, Ioo_mem_nhdsGT (Real.exp_pos (-1))] with τ hΔ0 hΔ_le hτ_int
  have hτ0 : 0 < τ := hτ_int.1
  have hτ1 : τ < 1 := lt_trans hτ_int.2 (Real.exp_lt_one_iff.mpr (by norm_num))
  have hlog_inv_pos : 0 < Real.log (1 / τ) := Real.log_pos (one_lt_one_div hτ0 hτ1)
  have hlog_eq : Real.log τ = -Real.log (1 / τ) := by rw [one_div, Real.log_inv, neg_neg]
  have h_bd := uniformHurstMeasure_fbmreACVF_smallTau_twoTerm_bound
    hH₁ hH hH₂ hτ0 hτ_int.2 hΔ0 hΔ_le
  let L := (Δ τ) ^ 2 * H₁ * (2 * H₁ - 1) * τ ^ (2 * (H₁ - 1)) / (2 * (H₂ - H₁) * Real.log (1 / τ))
  let T₂ := (Δ τ) ^ 2 / (2 * (H₂ - H₁) * Real.log τ) *
    (H₂ * (2 * H₂ - 1) * τ ^ (2 * (H₂ - 1)) - H₁ * (2 * H₁ - 1) * τ ^ (2 * (H₁ - 1)))
  have h_t2_div : T₂ / L =
      1 - (H₂ * (2 * H₂ - 1) / (H₁ * (2 * H₁ - 1))) * τ ^ (2 * (H₂ - H₁)) := by
    rw [show 2 * (H₂ - H₁) = 2 * (H₂ - 1) - 2 * (H₁ - 1) by ring, Real.rpow_sub hτ0]
    have hL_ne : L ≠ 0 := by dsimp [L]; positivity [h2H₁_ne]
    apply (div_eq_iff hL_ne).mpr; dsimp only [T₂, L]; rw [hlog_eq]
    field_simp [(sub_pos.mpr hH).ne', hlog_inv_pos.ne', hH₁.ne', h2H₁_ne, hΔ0.ne',
      (Real.rpow_pos_of_pos hτ0 (2 * (H₁ - 1))).ne']; ring
  have h_abs_L : |L| =
      (Δ τ) ^ 2 * H₁ * |2 * H₁ - 1| * τ ^ (2 * (H₁ - 1)) / (2 * (H₂ - H₁) * Real.log (1 / τ)) := by
    dsimp only [L]
    rw [abs_div, abs_mul, abs_mul, abs_mul, abs_of_pos (sq_pos_of_pos hΔ0), abs_of_pos hH₁,
      abs_of_pos (Real.rpow_pos_of_pos hτ0 _),
      abs_of_pos (mul_pos (mul_pos two_pos (sub_pos.mpr hH)) hlog_inv_pos)]
  rw [Real.norm_eq_abs]; change |fbmreACVF (uniformHurstMeasure H₁ H₂) τ (Δ τ) / L - 1| ≤ _
  rw [show fbmreACVF (uniformHurstMeasure H₁ H₂) τ (Δ τ) / L - 1 =
      (fbmreACVF (uniformHurstMeasure H₁ H₂) τ (Δ τ) - T₂) / L -
        (H₂ * (2 * H₂ - 1) / (H₁ * (2 * H₁ - 1))) * τ ^ (2 * (H₂ - H₁)) by
      rw [sub_div, h_t2_div]; ring]
  calc |(fbmreACVF (uniformHurstMeasure H₁ H₂) τ (Δ τ) - T₂) / L -
        (H₂ * (2 * H₂ - 1) / (H₁ * (2 * H₁ - 1))) * τ ^ (2 * (H₂ - H₁))|
      ≤ |(fbmreACVF (uniformHurstMeasure H₁ H₂) τ (Δ τ) - T₂) / L| +
        |(H₂ * (2 * H₂ - 1) / (H₁ * (2 * H₁ - 1))) * τ ^ (2 * (H₂ - H₁))| := abs_sub _ _
    _ ≤ (32 * (Δ τ) ^ 3 * τ ^ (2 * H₁ - 3) +
          (3 / 4 : ℝ) * (Δ τ) ^ 2 * (H₂ - H₁)⁻¹ * τ ^ (2 * (H₁ - 1)) / (Real.log τ) ^ 2) / |L| +
        K₃ * τ ^ (2 * (H₂ - H₁)) := by
        rw [abs_div, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hτ0 _)]; gcongr
    _ = K₁ * ((Δ τ / τ) * Real.log (1 / τ)) +
        K₂ * (Real.log (1 / τ))⁻¹ + K₃ * τ ^ (2 * (H₂ - H₁)) := by
        rw [h_abs_L, hlog_eq, neg_sq,
          show 2 * H₁ - 3 = 2 * (H₁ - 1) - 1 by ring, Real.rpow_sub hτ0, Real.rpow_one]
        dsimp [K₁, K₂]
        field_simp [hΔ0.ne', hτ0.ne', hH₁.ne', (abs_pos.mpr h2H₁_ne).ne', (sub_pos.mpr hH).ne',
          hlog_inv_pos.ne', (Real.rpow_pos_of_pos hτ0 (2 * (H₁ - 1))).ne']; ring

/-- Concrete specialization of `uniformHurstMeasure_fbmreACVF_smallTau_tendsto` for
`Δ(τ) = c * τ ^ 2` (`c > 0`) as `τ → 0⁺`. -/
theorem uniformHurstMeasure_fbmreACVF_smallTau_sq_tendsto {H₁ H₂ c : ℝ}
    (hH₁ : 0 < H₁) (hH : H₁ < H₂) (hH₂ : H₂ < 1) (hH₁_ne : H₁ ≠ 1 / 2) (hc : 0 < c) :
    Tendsto
      (fun τ : ℝ ↦ fbmreACVF (uniformHurstMeasure H₁ H₂) τ (c * τ ^ 2) /
        ((c * τ ^ 2) ^ 2 * H₁ * (2 * H₁ - 1) * τ ^ (2 * (H₁ - 1)) /
          (2 * (H₂ - H₁) * Real.log (1 / τ))))
      (𝓝[>] 0) (𝓝 1) := by
  refine uniformHurstMeasure_fbmreACVF_smallTau_tendsto hH₁ hH hH₂ hH₁_ne
    (Eventually.mono self_mem_nhdsWithin fun _ hτ ↦ by positivity) ?_
  have ht := ((tendsto_log_pow_mul_rpow_neg_atTop 1 one_pos).comp
    tendsto_one_div_nhdsGT_zero).const_mul c
  rw [mul_zero] at ht
  refine ht.congr' (Eventually.mono self_mem_nhdsWithin fun τ (hτ : 0 < τ) ↦ ?_)
  dsimp only [Function.comp_apply]
  rw [pow_one, Real.rpow_neg (by positivity : 0 ≤ 1 / τ), Real.rpow_one, one_div, inv_inv]
  field_simp [hτ.ne']

end Papers.arxiv_2206_03818
