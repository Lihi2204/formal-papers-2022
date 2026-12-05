module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yevgeniy Kovchegov, Alex Negrón, Clarice Pertel, and Christopher Wang,
"Extensions of True Skewness for Unimodal Distributions", arXiv:2209.11139 (v1),
https://arxiv.org/abs/2209.11139. Original paper copyright (c) 2022 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2209_11139.Differentiability

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Papers.arxiv_2209_11139.Properties
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Density

/-!
# Stochastic Dominance and Single-Crossing Criteria for True Skewness

This module formalizes Section 1.1 of Kovchegov, Negrón, Pertel, and Wang (`arXiv:2209.11139v1`),
including the left/right tail probability measures centered at $\nu_p(\mu)$, the log-tail sign
characterization of $\frac{d\nu_p}{dp}$, Kovchegov's strict-stochastic-dominance criterion, the
relaxed and strict single-crossing density criteria, and the strict and relaxed
decreasing-density criteria, together with reusable CDF-continuity
and unique-median lemmas for positive densities on intervals, all under standard Lean axioms.

## Main declarations

* `pMeanNormConst`, `rightTailMeasure`, `leftTailMeasure`, `tailMeasures_isProbabilityMeasure`:
  Equation `\label{nup def 2 integral}`.
* `pMeanNumer_eq_tail_log_diff`, `deriv_pMean_pos_iff_tail_log_diff_pos`: Remark 1.9.
* `deriv_pMean_pos_of_strictStochasticDominance`: Theorem 1.7.
* `deriv_pMean_pos_of_single_crossing_relaxed`, `deriv_pMean_pos_of_single_crossing`,
  `deriv_pMean_pos_of_single_crossing_Ioo`: Lemma 1.10 and its relaxation.
* `isTrulyPositivelySkewed_of_antitoneOn_Ioo`, `isTrulyPositivelySkewed_of_antitoneOn_Ioi`:
  Proposition 1.12.
* `isTrulyPositivelySkewed_of_strictAntiOn_Ioo`, `isTrulyPositivelySkewed_of_strictAntiOn_Ioi`:
  Proposition 1.11.

## Source correspondence

`SkewnessJournalARXIV.tex`:
- Section 1.1.

## Formalization notes

See `Papers/arxiv_2209_11139/README.md` (`## Formalization Notes`) for the explicit
`(interior (pMeanDomain μ)).Nonempty` condition required on unbounded support $(L, \infty)$ in
Propositions 1.11–1.12.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2209_11139

/-! ### 1. Continuity of CDF and uniqueness of the median for positive densities -/

/-- The cumulative distribution function of any probability measure with a Lebesgue density is
continuous on $\mathbb{R}$. -/
theorem continuous_cdf_of_withDensity {μ : Measure ℝ} [IsProbabilityMeasure μ] {f : ℝ → ℝ}
    (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x)) :
    Continuous (cdf μ) := by
  rw [continuous_iff_continuousAt]
  intro x
  rw [Metric.continuousAt_iff]
  intro ε hε
  have hsingle : μ {x} = 0 := by
    rw [hμ, withDensity_apply _ (measurableSet_singleton x)]
    simp
  have hIic_eq : μ (Iic x) = μ (Iio x) := by
    rw [← Iio_union_right, measure_union (Set.disjoint_singleton_right.mpr (lt_irrefl x))
      (measurableSet_singleton x), hsingle, add_zero]
  let A : ℕ → Set ℝ := fun n ↦ Iic (x - 1 / ((n : ℝ) + 1))
  have hmonoA : Monotone A := fun m n hmn z hz ↦ by
    rw [mem_Iic] at hz ⊢
    have hle : 1 / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1)
    linarith
  have hunionA : (⋃ n, A n) = Iio x := by
    ext z
    simp only [mem_iUnion, A, mem_Iic, mem_Iio]
    constructor
    · rintro ⟨n, hn⟩
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
    · intro hz
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hz)
      exact ⟨n, by linarith⟩
  have htend_m : Tendsto (fun n ↦ μ (A n)) atTop (𝓝 (μ (Iic x))) := by
    rw [hIic_eq, ← hunionA]
    exact tendsto_measure_iUnion_atTop hmonoA
  have htend_r : Tendsto (fun n : ℕ ↦ cdf μ (x - 1 / ((n : ℝ) + 1))) atTop (𝓝 (cdf μ x)) := by
    simp_rw [cdf_eq_real, Measure.real]
    exact (ENNReal.tendsto_toReal (measure_ne_top μ (Iic x))).comp htend_m
  rw [Metric.tendsto_atTop] at htend_r
  obtain ⟨N, hN⟩ := htend_r (ε / 2) (half_pos hε)
  have hL_close := hN N le_rfl
  rw [Real.dist_eq, abs_lt] at hL_close
  have hrc := (cdf μ).right_continuous x
  rw [Metric.continuousWithinAt_iff] at hrc
  obtain ⟨δ_r, hδ_r, hR_close⟩ := hrc (ε / 2) (half_pos hε)
  set δ_l : ℝ := 1 / ((N : ℝ) + 1)
  have hδ_l : 0 < δ_l := by positivity
  refine ⟨min δ_l (δ_r / 2), lt_min hδ_l (half_pos hδ_r), fun y hy ↦ ?_⟩
  rw [Real.dist_eq] at hy ⊢
  have hy_l : x - δ_l < y := by
    have : min δ_l (δ_r / 2) ≤ δ_l := min_le_left _ _
    linarith [(abs_lt.mp hy).1]
  have hy_r : y ≤ x + δ_r / 2 := by
    have : min δ_l (δ_r / 2) ≤ δ_r / 2 := min_le_right _ _
    linarith [(abs_lt.mp hy).2]
  have h1 : cdf μ (x - δ_l) ≤ cdf μ y := monotone_cdf μ hy_l.le
  have h2 : cdf μ y ≤ cdf μ (x + δ_r / 2) := monotone_cdf μ hy_r
  have hR_app := hR_close (x := x + δ_r / 2) (mem_Ici.mpr (by linarith)) (by
    rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hδ_r)]; linarith)
  rw [Real.dist_eq, abs_lt] at hR_app
  rw [abs_lt]
  constructor <;> linarith

/-- Strict monotonicity of `cdf μ` on an open interval $(a, b)$ where the density $f$ is strictly
positive. -/
private lemma cdf_strictMono_of_pos_on_Ioo {μ : Measure ℝ} [IsProbabilityMeasure μ] {f : ℝ → ℝ}
    (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x)) (hfm : AEMeasurable f)
    {u v : ℝ} (huv : u < v) (hpos : ∀ x ∈ Ioo u v, 0 < f x) :
    cdf μ u < cdf μ v := by
  have hdisj : Disjoint (Iic u) (Ioc u v) := Iic_disjoint_Ioc le_rfl
  have hunion : Iic u ∪ Ioc u v = Iic v := Iic_union_Ioc_eq_Iic huv.le
  have hadd : cdf μ u + μ.real (Ioc u v) = cdf μ v := by
    rw [cdf_eq_real, cdf_eq_real, ← measureReal_union hdisj measurableSet_Ioc, hunion]
  suffices hpos_m : 0 < μ.real (Ioc u v) by linarith
  rw [Measure.real, ENNReal.toReal_pos_iff]
  refine ⟨pos_iff_ne_zero.mpr fun hzero ↦ ?_, measure_lt_top μ _⟩
  have hzero_oo : μ (Ioo u v) = 0 := measure_mono_null Ioo_subset_Ioc_self hzero
  rw [hμ, withDensity_apply _ measurableSet_Ioo,
    lintegral_eq_zero_iff' hfm.ennreal_ofReal.restrict] at hzero_oo
  have hae_false : ∀ᵐ x ∂(volume.restrict (Ioo u v)), False := by
    filter_upwards [hzero_oo, ae_restrict_mem measurableSet_Ioo] with x hx0 hx_mem
    have hfx : 0 < ENNReal.ofReal (f x) := ENNReal.ofReal_pos.mpr (hpos x hx_mem)
    exact hfx.ne' hx0
  rw [ae_iff, show {a : ℝ | ¬False} = univ by ext; simp, Measure.restrict_apply MeasurableSet.univ,
    univ_inter, Real.volume_Ioo, ENNReal.ofReal_eq_zero] at hae_false
  linarith

private lemma measurePreserving_sub_left_vol (c : ℝ) :
    MeasurePreserving (fun y : ℝ ↦ c - y) volume volume := by
  have h1 : MeasurePreserving (fun y : ℝ ↦ c + y) volume volume :=
    measurePreserving_add_left volume c
  have h2 : MeasurePreserving (fun y : ℝ ↦ -y) volume volume :=
    Measure.measurePreserving_neg volume
  have hcomp : ((fun y : ℝ ↦ c + y) ∘ fun y : ℝ ↦ -y) = fun y : ℝ ↦ c - y := by
    ext y; simp [sub_eq_add_neg]
  simpa only [hcomp] using h1.comp h2

private lemma integral_sub_left_eq_self_vol (g : ℝ → ℝ) (c : ℝ) :
    ∫ y : ℝ, g (c - y) = ∫ x : ℝ, g x :=
  integral_sub_left_eq_self g volume c

private lemma integral_Iic_add_Ioi_vol {g : ℝ → ℝ} (hg : Integrable g volume) (a : ℝ) :
    (∫ y in Iic a, g y) + (∫ y in Ioi a, g y) = ∫ y, g y := by
  rw [← setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
    hg.integrableOn hg.integrableOn, Iic_union_Ioi, setIntegral_univ]

/-- Unique median in $(L, R)$ for a probability measure with density strictly positive on $(L, R)$
and vanishing outside $(L, R)$. -/
theorem hasUniqueMedian_of_withDensity_pos_Ioo {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {f : ℝ → ℝ} {L R : ℝ} (hLR : L < R)
    (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x))
    (hfm : AEMeasurable f) (hf_out : ∀ x ∉ Ioo L R, f x = 0)
    (hf_pos : ∀ x ∈ Ioo L R, 0 < f x) :
    ∃ m ∈ Ioo L R, HasUniqueMedian μ m := by
  have hcdf_cont := continuous_cdf_of_withDensity hμ
  have hsupp : μ (Ioo L R)ᶜ = 0 := by
    rw [hμ, withDensity_apply _ measurableSet_Ioo.compl,
      lintegral_eq_zero_iff' hfm.ennreal_ofReal.restrict]
    filter_upwards [ae_restrict_mem measurableSet_Ioo.compl] with x hx
    simp [hf_out x hx]
  have hcdf_L : cdf μ L = 0 := by
    rw [cdf_eq_real, Measure.real]
    have hsub : Iic L ⊆ (Ioo L R)ᶜ := fun x hx hmem ↦ by linarith [hmem.1, mem_Iic.mp hx]
    have h0 : μ (Iic L) = 0 := measure_mono_null hsub hsupp
    simp [h0]
  have hcdf_R : cdf μ R = 1 := by
    rw [cdf_eq_real]
    have hsub : (Iic R)ᶜ ⊆ (Ioo L R)ᶜ := fun x hx hmem ↦ by
      rw [mem_compl_iff, mem_Iic, not_le] at hx
      linarith [hmem.2]
    have h0 : μ (Iic R)ᶜ = 0 := measure_mono_null hsub hsupp
    have hadd := measure_add_measure_compl measurableSet_Iic (μ := μ) (s := Iic R)
    rw [h0, add_zero, measure_univ] at hadd
    simp [Measure.real, hadd]
  have hmem_half : (1 / 2 : ℝ) ∈ Icc (cdf μ L) (cdf μ R) := by
    rw [hcdf_L, hcdf_R]; constructor <;> norm_num
  obtain ⟨m, hm_Icc, hm_eq⟩ := intermediate_value_Icc hLR.le hcdf_cont.continuousOn hmem_half
  have hm_gt : L < m := lt_of_le_of_ne hm_Icc.1 fun h ↦ by linarith [h ▸ hm_eq, hcdf_L]
  have hm_lt : m < R := lt_of_le_of_ne hm_Icc.2 fun h ↦ by linarith [h ▸ hm_eq, hcdf_R]
  refine ⟨m, ⟨hm_gt, hm_lt⟩, hasUniqueMedian_iff.mpr ⟨hm_eq, ?_, ?_⟩⟩
  · intro x hxm
    have hle : cdf μ x ≤ cdf μ (max x L) := monotone_cdf μ (le_max_left x L)
    have hlt : cdf μ (max x L) < cdf μ m :=
      cdf_strictMono_of_pos_on_Ioo hμ hfm (max_lt hxm hm_gt) fun z hz ↦
        hf_pos z ⟨lt_of_le_of_lt (le_max_right x L) hz.1, hz.2.trans hm_lt⟩
    linarith
  · intro x hmx
    have hlt : cdf μ m < cdf μ (min x R) :=
      cdf_strictMono_of_pos_on_Ioo hμ hfm (lt_min hmx hm_lt) fun z hz ↦
        hf_pos z ⟨hm_gt.trans hz.1, lt_of_lt_of_le hz.2 (min_le_right x R)⟩
    have hle : cdf μ (min x R) ≤ cdf μ x := monotone_cdf μ (min_le_left x R)
    linarith

/-- Unique median in $(L, \infty)$ for a probability measure with density strictly positive on
$(L, \infty)$ and vanishing on $(-\infty, L]$. -/
theorem hasUniqueMedian_of_withDensity_pos_Ioi {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {f : ℝ → ℝ} {L : ℝ}
    (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x))
    (hfm : AEMeasurable f) (hf_out : ∀ x ≤ L, f x = 0)
    (hf_pos : ∀ x > L, 0 < f x) :
    ∃ m > L, HasUniqueMedian μ m := by
  have hcdf_cont := continuous_cdf_of_withDensity hμ
  have hcdf_L : cdf μ L = 0 := by
    rw [cdf_eq_real, Measure.real]
    have h0 : μ (Iic L) = 0 := by
      rw [hμ, withDensity_apply _ measurableSet_Iic,
        lintegral_eq_zero_iff' hfm.ennreal_ofReal.restrict]
      filter_upwards [ae_restrict_mem measurableSet_Iic] with x hx
      simp [hf_out x hx]
    simp [h0]
  have htend := tendsto_cdf_atTop μ
  obtain ⟨R, hR_gt⟩ := ((htend.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))).and
    (eventually_gt_atTop L)).exists
  have hmem_half : (1 / 2 : ℝ) ∈ Icc (cdf μ L) (cdf μ R) := by
    rw [hcdf_L]; exact ⟨by norm_num, hR_gt.1.le⟩
  obtain ⟨m, hm_Icc, hm_eq⟩ := intermediate_value_Icc hR_gt.2.le hcdf_cont.continuousOn hmem_half
  have hm_gt : L < m := lt_of_le_of_ne hm_Icc.1 fun h ↦ by linarith [h ▸ hm_eq, hcdf_L]
  refine ⟨m, hm_gt, hasUniqueMedian_iff.mpr ⟨hm_eq, ?_, ?_⟩⟩
  · intro x hxm
    have hle : cdf μ x ≤ cdf μ (max x L) := monotone_cdf μ (le_max_left x L)
    have hlt : cdf μ (max x L) < cdf μ m :=
      cdf_strictMono_of_pos_on_Ioo hμ hfm (max_lt hxm hm_gt) fun z hz ↦
        hf_pos z (lt_of_le_of_lt (le_max_right x L) hz.1)
    linarith
  · intro x hmx
    have hlt : cdf μ m < cdf μ x :=
      cdf_strictMono_of_pos_on_Ioo hμ hfm hmx fun z hz ↦ hf_pos z (hm_gt.trans hz.1)
    linarith

/-- Unique median on $\mathbb{R}$ for a probability measure with everywhere strictly positive
Lebesgue density. -/
theorem hasUniqueMedian_of_withDensity_pos_univ {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {f : ℝ → ℝ} (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x))
    (hfm : AEMeasurable f) (hf_pos : ∀ x : ℝ, 0 < f x) :
    ∃ m : ℝ, HasUniqueMedian μ m := by
  have hcdf_cont := continuous_cdf_of_withDensity hμ
  obtain ⟨a, ha⟩ := (tendsto_cdf_atBot μ).eventually
    (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)) |>.exists
  obtain ⟨b, hb_gt, hab⟩ := ((tendsto_cdf_atTop μ).eventually
    (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)) |>.and (eventually_gt_atTop a)).exists
  obtain ⟨m, _, hm_eq⟩ := intermediate_value_Icc hab.le hcdf_cont.continuousOn
    ⟨(mem_Iio.mp ha).le, (mem_Ioi.mp hb_gt).le⟩
  refine ⟨m, hasUniqueMedian_iff.mpr ⟨hm_eq, ?_, ?_⟩⟩
  · intro x hxm
    have hlt := cdf_strictMono_of_pos_on_Ioo hμ hfm hxm fun z _ ↦ hf_pos z
    linarith
  · intro x hmx
    have hlt := cdf_strictMono_of_pos_on_Ioo hμ hfm hmx fun z _ ↦ hf_pos z
    linarith

/-! ### 2. Tail measures and Kovchegov's stochastic dominance criterion -/

/-- Normalizing integral $H_p := \int_0^{\infty} y^{p - 1} f(\nu_p + y)\,dy$. -/
def pMeanNormConst (μ : Measure ℝ) (f : ℝ → ℝ) (p : ℝ) : ℝ :=
  ∫ y in Ioi (0 : ℝ), y ^ (p - 1) * f (pMean μ p + y)

/-- Defining formula for `pMeanNormConst`. -/
theorem pMeanNormConst_def (μ : Measure ℝ) (f : ℝ → ℝ) (p : ℝ) :
    pMeanNormConst μ f p = ∫ y in Ioi (0 : ℝ), y ^ (p - 1) * f (pMean μ p + y) := by
  rfl

/-- Right-tail probability measure on $(0, \infty)$ centered at $\nu_p(\mu)$ with density
$y \mapsto H_p^{-1} y^{p - 1} f(\nu_p + y)\,\mathbf{1}_{(0, \infty)}(y)$. -/
def rightTailMeasure (μ : Measure ℝ) (f : ℝ → ℝ) (p : ℝ) : Measure ℝ :=
  (volume.restrict (Ioi 0)).withDensity fun y ↦
    ENNReal.ofReal ((pMeanNormConst μ f p)⁻¹ * (y ^ (p - 1) * f (pMean μ p + y)))

/-- Defining formula for `rightTailMeasure`. -/
theorem rightTailMeasure_def (μ : Measure ℝ) (f : ℝ → ℝ) (p : ℝ) :
    rightTailMeasure μ f p =
      (volume.restrict (Ioi 0)).withDensity fun y ↦
        ENNReal.ofReal ((pMeanNormConst μ f p)⁻¹ * (y ^ (p - 1) * f (pMean μ p + y))) := by
  rfl

/-- Left-tail probability measure on $(0, \infty)$ centered at $\nu_p(\mu)$ with density
$y \mapsto H_p^{-1} y^{p - 1} f(\nu_p - y)\,\mathbf{1}_{(0, \infty)}(y)$. -/
def leftTailMeasure (μ : Measure ℝ) (f : ℝ → ℝ) (p : ℝ) : Measure ℝ :=
  (volume.restrict (Ioi 0)).withDensity fun y ↦
    ENNReal.ofReal ((pMeanNormConst μ f p)⁻¹ * (y ^ (p - 1) * f (pMean μ p - y)))

/-- Defining formula for `leftTailMeasure`. -/
theorem leftTailMeasure_def (μ : Measure ℝ) (f : ℝ → ℝ) (p : ℝ) :
    leftTailMeasure μ f p =
      (volume.restrict (Ioi 0)).withDensity fun y ↦
        ENNReal.ofReal ((pMeanNormConst μ f p)⁻¹ * (y ^ (p - 1) * f (pMean μ p - y))) := by
  rfl

/-- Integral identity $H_p = \int_0^\infty y^{p - 1} f(\nu_p - y)\,dy > 0$ and probability-measure
instances for `rightTailMeasure` and `leftTailMeasure`. -/
theorem tailMeasures_isProbabilityMeasure {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {f : ℝ → ℝ} (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x))
    (hfm : AEMeasurable f) (hf_nn : 0 ≤ᵐ[volume] f)
    {p : ℝ} (hp1 : 1 < p) (hp : p ∈ pMeanDomain μ) :
    0 < pMeanNormConst μ f p ∧
      pMeanNormConst μ f p = ∫ y in Ioi (0 : ℝ), y ^ (p - 1) * f (pMean μ p - y) ∧
      IsProbabilityMeasure (rightTailMeasure μ f p) ∧
      IsProbabilityMeasure (leftTailMeasure μ f p) ∧
      IntegrableOn (fun y : ℝ ↦ y ^ (p - 1) * f (pMean μ p + y)) (Ioi 0) volume ∧
      IntegrableOn (fun y : ℝ ↦ y ^ (p - 1) * f (pMean μ p - y)) (Ioi 0) volume := by
  set ν := pMean μ p
  have hL_int_μ := integrable_posPart_sub_left_rpow hp ν
  have hR_int_μ := integrable_posPart_sub_rpow hp ν
  rw [hμ] at hL_int_μ hR_int_μ
  have hL_vol : Integrable (fun x : ℝ ↦ f x * (max (ν - x) 0) ^ (p - 1)) volume := by
    have := (TauCeti.Probability.integrable_withDensity_ofReal_iff hfm hf_nn).mp hL_int_μ
    simpa only [smul_eq_mul] using this
  have hR_vol : Integrable (fun x : ℝ ↦ f x * (max (x - ν) 0) ^ (p - 1)) volume := by
    have := (TauCeti.Probability.integrable_withDensity_ofReal_iff hfm hf_nn).mp hR_int_μ
    simpa only [smul_eq_mul] using this
  have hmp_add : MeasurePreserving (fun y : ℝ ↦ ν + y) volume volume :=
    measurePreserving_add_left volume ν
  have hmp_sub : MeasurePreserving (fun y : ℝ ↦ ν - y) volume volume :=
    measurePreserving_sub_left_vol ν
  have hR_eq : ∫ x, (max (x - ν) 0) ^ (p - 1) ∂μ =
      ∫ y in Ioi (0 : ℝ), y ^ (p - 1) * f (ν + y) := by
    rw [hμ, TauCeti.Probability.integral_withDensity_ofReal hfm hf_nn]
    simp_rw [smul_eq_mul]
    have htrans := integral_add_left_eq_self (μ := volume)
      (fun x : ℝ ↦ f x * (max (x - ν) 0) ^ (p - 1)) ν
    have hi_y : Integrable (fun y : ℝ ↦ f (ν + y) * (max ((ν + y) - ν) 0) ^ (p - 1)) volume :=
      hmp_add.integrable_comp_of_integrable hR_vol
    rw [← htrans]
    have hsplit := integral_Iic_add_Ioi_vol hi_y (0 : ℝ)
    have hzero : ∫ y in Iic (0 : ℝ), f (ν + y) * (max ((ν + y) - ν) 0) ^ (p - 1) = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ ?_
      rw [mem_Iic] at hy
      rw [add_sub_cancel_left, max_eq_right hy, Real.zero_rpow (sub_pos.mpr hp1).ne', mul_zero]
    rw [hzero, zero_add] at hsplit
    rw [← hsplit]
    refine setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_
    rw [add_sub_cancel_left, max_eq_left (mem_Ioi.mp hy).le, mul_comm]
  have hL_eq : ∫ x, (max (ν - x) 0) ^ (p - 1) ∂μ =
      ∫ y in Ioi (0 : ℝ), y ^ (p - 1) * f (ν - y) := by
    rw [hμ, TauCeti.Probability.integral_withDensity_ofReal hfm hf_nn]
    simp_rw [smul_eq_mul]
    have htrans := integral_sub_left_eq_self_vol (fun x : ℝ ↦ f x * (max (ν - x) 0) ^ (p - 1)) ν
    have hi_y : Integrable (fun y : ℝ ↦ f (ν - y) * (max (ν - (ν - y)) 0) ^ (p - 1)) volume :=
      hmp_sub.integrable_comp_of_integrable hL_vol
    rw [← htrans]
    have hsplit := integral_Iic_add_Ioi_vol hi_y (0 : ℝ)
    have hzero : ∫ y in Iic (0 : ℝ), f (ν - y) * (max (ν - (ν - y)) 0) ^ (p - 1) = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ ?_
      rw [mem_Iic] at hy
      rw [show ν - (ν - y) = y by ring, max_eq_right hy,
        Real.zero_rpow (sub_pos.mpr hp1).ne', mul_zero]
    rw [hzero, zero_add] at hsplit
    rw [← hsplit]
    refine setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_
    rw [show ν - (ν - y) = y by ring, max_eq_left (mem_Ioi.mp hy).le, mul_comm]
  have hbal := integral_posPart_sub_pMean_eq hp1 hp
  have hHp_eq : pMeanNormConst μ f p = ∫ y in Ioi (0 : ℝ), y ^ (p - 1) * f (ν - y) := by
    rw [pMeanNormConst_def, ← hR_eq, hbal, hL_eq]
  have hHp_pos : 0 < pMeanNormConst μ f p := by
    rw [pMeanNormConst_def, ← hR_eq]
    have hsum : (∫ x, (max (x - ν) 0) ^ (p - 1) ∂μ) +
        (∫ x, (max (ν - x) 0) ^ (p - 1) ∂μ) = ∫ x, |x - ν| ^ (p - 1) ∂μ := by
      rw [← integral_add (integrable_posPart_sub_rpow hp ν) (integrable_posPart_sub_left_rpow hp ν)]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      dsimp only
      rcases le_total x ν with h | h
      · rw [max_eq_right (sub_nonpos.mpr h), Real.zero_rpow (sub_pos.mpr hp1).ne', zero_add,
          max_eq_left (sub_nonneg.mpr h), abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)]
      · rw [max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h),
          Real.zero_rpow (sub_pos.mpr hp1).ne', add_zero, abs_of_nonneg (sub_nonneg.mpr h)]
    have h_abs_pos : 0 < ∫ x, |x - ν| ^ (p - 1) ∂μ := by
      have hsingle : μ {ν} = 0 := by
        rw [hμ, withDensity_apply _ (measurableSet_singleton ν)]
        simp
      rw [integral_pos_iff_support_of_nonneg (fun x ↦ Real.rpow_nonneg (abs_nonneg _) _)
        (integrable_abs_sub_rpow hp ν)]
      have hsupp : Function.support (fun x : ℝ ↦ |x - ν| ^ (p - 1)) = {ν}ᶜ := by
        ext x
        simp only [Function.mem_support, mem_compl_iff, mem_singleton_iff]
        constructor
        · intro hx hxn; subst hxn; simp [Real.zero_rpow (sub_pos.mpr hp1).ne'] at hx
        · intro hxn; exact (Real.rpow_pos_of_pos (abs_pos.mpr (sub_ne_zero.mpr hxn)) _).ne'
      rw [hsupp]
      have hadd := measure_add_measure_compl (measurableSet_singleton ν) (μ := μ)
      rw [hsingle, zero_add, measure_univ] at hadd
      rw [hadd]; exact zero_lt_one
    linarith
  have hR_int_y : IntegrableOn (fun y : ℝ ↦ y ^ (p - 1) * f (ν + y)) (Ioi 0) volume := by
    have hi : Integrable (fun y : ℝ ↦ f (ν + y) * (max ((ν + y) - ν) 0) ^ (p - 1)) volume :=
      hmp_add.integrable_comp_of_integrable hR_vol
    refine (hi.integrableOn (s := Ioi 0)).congr_fun ?_ measurableSet_Ioi
    intro y hy
    dsimp only
    rw [add_sub_cancel_left, max_eq_left (mem_Ioi.mp hy).le, mul_comm]
  have hL_int_y : IntegrableOn (fun y : ℝ ↦ y ^ (p - 1) * f (ν - y)) (Ioi 0) volume := by
    have hi : Integrable (fun y : ℝ ↦ f (ν - y) * (max (ν - (ν - y)) 0) ^ (p - 1)) volume :=
      hmp_sub.integrable_comp_of_integrable hL_vol
    refine (hi.integrableOn (s := Ioi 0)).congr_fun ?_ measurableSet_Ioi
    intro y hy
    dsimp only
    rw [show ν - (ν - y) = y by ring, max_eq_left (mem_Ioi.mp hy).le, mul_comm]
  have hR_prob : IsProbabilityMeasure (rightTailMeasure μ f p) := by
    refine ⟨?_⟩
    rw [rightTailMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have hnn : ∀ᵐ y ∂(volume.restrict (Ioi (0 : ℝ))),
        0 ≤ (pMeanNormConst μ f p)⁻¹ * (y ^ (p - 1) * f (ν + y)) := by
      have hae_f : ∀ᵐ y ∂(volume.restrict (Ioi (0 : ℝ))), 0 ≤ f (ν + y) :=
        ae_restrict_of_ae (hmp_add.quasiMeasurePreserving.ae hf_nn)
      filter_upwards [ae_restrict_mem measurableSet_Ioi, hae_f] with y hy hfy
      exact mul_nonneg (inv_nonneg.mpr hHp_pos.le) (mul_nonneg (Real.rpow_nonneg hy.le _) hfy)
    have hi_norm := hR_int_y.const_mul (pMeanNormConst μ f p)⁻¹
    have hlint := ofReal_integral_eq_lintegral_ofReal hi_norm hnn
    rw [← hlint, integral_const_mul, ← pMeanNormConst_def, inv_mul_cancel₀ hHp_pos.ne',
      ENNReal.ofReal_one]
  have hL_prob : IsProbabilityMeasure (leftTailMeasure μ f p) := by
    refine ⟨?_⟩
    rw [leftTailMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have hnn : ∀ᵐ y ∂(volume.restrict (Ioi (0 : ℝ))),
        0 ≤ (pMeanNormConst μ f p)⁻¹ * (y ^ (p - 1) * f (ν - y)) := by
      have hae_f : ∀ᵐ y ∂(volume.restrict (Ioi (0 : ℝ))), 0 ≤ f (ν - y) :=
        ae_restrict_of_ae (hmp_sub.quasiMeasurePreserving.ae hf_nn)
      filter_upwards [ae_restrict_mem measurableSet_Ioi, hae_f] with y hy hfy
      exact mul_nonneg (inv_nonneg.mpr hHp_pos.le) (mul_nonneg (Real.rpow_nonneg hy.le _) hfy)
    have hi_norm := hL_int_y.const_mul (pMeanNormConst μ f p)⁻¹
    have hlint := ofReal_integral_eq_lintegral_ofReal hi_norm hnn
    rw [← hlint, integral_const_mul, ← hHp_eq, inv_mul_cancel₀ hHp_pos.ne', ENNReal.ofReal_one]
  exact ⟨hHp_pos, hHp_eq, hR_prob, hL_prob, hR_int_y, hL_int_y⟩

/-- Integral representation of `pMeanNumer` in terms of the right and left density tails:
$\mathrm{pMeanNumer}\,\mu\,p = \int_0^\infty y^{p-1}\log y\,f(\nu_p + y)\,dy -
\int_0^\infty y^{p-1}\log y\,f(\nu_p - y)\,dy$. -/
theorem pMeanNumer_eq_tail_log_diff {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {f : ℝ → ℝ} (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x))
    (hfm : AEMeasurable f) (hf_nn : 0 ≤ᵐ[volume] f)
    {p ε : ℝ} (hp1 : 1 < p) (hε : 0 < ε) (hpε : p + ε ∈ pMeanDomain μ) :
    pMeanNumer μ p =
      (∫ y in Ioi (0 : ℝ), y ^ (p - 1) * Real.log y * f (pMean μ p + y)) -
        ∫ y in Ioi (0 : ℝ), y ^ (p - 1) * Real.log y * f (pMean μ p - y) := by
  set ν := pMean μ p
  have hlog_int := integrable_posPart_rpow_mul_log hp1 hε hpε ν
  have hmp_add : MeasurePreserving (fun y : ℝ ↦ ν + y) volume volume :=
    measurePreserving_add_left volume ν
  have hmp_sub : MeasurePreserving (fun y : ℝ ↦ ν - y) volume volume :=
    measurePreserving_sub_left_vol ν
  have h1 : ∫ x, (max (x - ν) 0) ^ (p - 1) * Real.log (max (x - ν) 0) ∂μ =
      ∫ y in Ioi (0 : ℝ), y ^ (p - 1) * Real.log y * f (ν + y) := by
    rw [hμ, TauCeti.Probability.integral_withDensity_ofReal hfm hf_nn]
    simp_rw [smul_eq_mul]
    have hlog_vol : Integrable
        (fun x : ℝ ↦ f x * ((max (x - ν) 0) ^ (p - 1) * Real.log (max (x - ν) 0))) volume := by
      have := (TauCeti.Probability.integrable_withDensity_ofReal_iff hfm hf_nn).mp (hμ ▸ hlog_int.1)
      simpa only [smul_eq_mul] using this
    have htrans := integral_add_left_eq_self (μ := volume)
      (fun x : ℝ ↦ f x * ((max (x - ν) 0) ^ (p - 1) * Real.log (max (x - ν) 0))) ν
    have hi_y : Integrable (fun y : ℝ ↦
        f (ν + y) * ((max ((ν + y) - ν) 0) ^ (p - 1) * Real.log (max ((ν + y) - ν) 0))) volume :=
      hmp_add.integrable_comp_of_integrable hlog_vol
    rw [← htrans]
    have hsplit := integral_Iic_add_Ioi_vol hi_y (0 : ℝ)
    have hzero : ∫ y in Iic (0 : ℝ),
        f (ν + y) * ((max ((ν + y) - ν) 0) ^ (p - 1) * Real.log (max ((ν + y) - ν) 0)) = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ ?_
      rw [mem_Iic] at hy
      rw [add_sub_cancel_left, max_eq_right hy, Real.log_zero, mul_zero, mul_zero]
    rw [hzero, zero_add] at hsplit
    rw [← hsplit]
    refine setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_
    rw [add_sub_cancel_left, max_eq_left (mem_Ioi.mp hy).le]
    ring
  have h2 : ∫ x, (max (ν - x) 0) ^ (p - 1) * Real.log (max (ν - x) 0) ∂μ =
      ∫ y in Ioi (0 : ℝ), y ^ (p - 1) * Real.log y * f (ν - y) := by
    rw [hμ, TauCeti.Probability.integral_withDensity_ofReal hfm hf_nn]
    simp_rw [smul_eq_mul]
    have hlog_vol : Integrable
        (fun x : ℝ ↦ f x * ((max (ν - x) 0) ^ (p - 1) * Real.log (max (ν - x) 0))) volume := by
      have := (TauCeti.Probability.integrable_withDensity_ofReal_iff hfm hf_nn).mp (hμ ▸ hlog_int.2)
      simpa only [smul_eq_mul] using this
    have htrans := integral_sub_left_eq_self_vol
      (fun x : ℝ ↦ f x * ((max (ν - x) 0) ^ (p - 1) * Real.log (max (ν - x) 0))) ν
    have hi_sub : Integrable (fun y : ℝ ↦
        f (ν - y) * ((max (ν - (ν - y)) 0) ^ (p - 1) * Real.log (max (ν - (ν - y)) 0)))
        volume :=
      hmp_sub.integrable_comp_of_integrable hlog_vol
    rw [← htrans]
    have hsplit := integral_Iic_add_Ioi_vol hi_sub (0 : ℝ)
    have hzero : ∫ y in Iic (0 : ℝ),
        f (ν - y) * ((max (ν - (ν - y)) 0) ^ (p - 1) * Real.log (max (ν - (ν - y)) 0)) = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ ?_
      rw [mem_Iic] at hy
      rw [show ν - (ν - y) = y by ring, max_eq_right hy, Real.log_zero, mul_zero, mul_zero]
    rw [hzero, zero_add] at hsplit
    rw [← hsplit]
    refine setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_
    rw [show ν - (ν - y) = y by ring, max_eq_left (mem_Ioi.mp hy).le]
    ring
  rw [pMeanNumer_def, h1, h2]

/-- Sign equivalence for $\frac{d\nu_p}{dp} > 0$ in terms of the log-weighted tail difference:
$\nu_p'(\mu) > 0 \iff \int_0^\infty y^{p-1}\log y\,f(\nu_p + y)\,dy -
\int_0^\infty y^{p-1}\log y\,f(\nu_p - y)\,dy > 0$. -/
theorem deriv_pMean_pos_iff_tail_log_diff_pos {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {f : ℝ → ℝ} (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x))
    (hfm : AEMeasurable f) (hf_nn : 0 ≤ᵐ[volume] f)
    {p ε : ℝ} (hp1 : 1 < p) (hε : 0 < ε) (hpε : p + ε ∈ pMeanDomain μ)
    (hloc : HasLocalBoundedDensity μ (pMean μ p)) :
    0 < deriv (pMean μ) p ↔
      0 < (∫ y in Ioi (0 : ℝ), y ^ (p - 1) * Real.log y * f (pMean μ p + y)) -
        ∫ y in Ioi (0 : ℝ), y ^ (p - 1) * Real.log y * f (pMean μ p - y) := by
  have hsd := hasStrictDerivAt_pMean hp1 hε hpε hloc
  rw [hsd.2.2.hasDerivAt.deriv, div_pos_iff_of_pos_right (mul_pos (sub_pos.mpr hp1) hsd.2.1),
    pMeanNumer_eq_tail_log_diff hμ hfm hf_nn hp1 hε hpε]

/-- Tonelli identity expressing $\int \log y\,dP$ in terms of the cumulative distribution function
for any probability measure $P$ supported on $(0, \infty)$ with $\int |\log y|\,dP < \infty$. -/
private lemma integral_log_eq_cdf_integrals {P : Measure ℝ} [IsProbabilityMeasure P]
    (hP0 : P (Iic 0) = 0) (hPlog : Integrable Real.log P) :
    IntegrableOn (fun t : ℝ ↦ t⁻¹ * (1 - cdf P t)) (Ioi 1) volume ∧
      IntegrableOn (fun t : ℝ ↦ t⁻¹ * cdf P t) (Ioc 0 1) volume ∧
      ∫ y, Real.log y ∂P =
        (∫ t in Ioi (1 : ℝ), t⁻¹ * (1 - cdf P t)) - ∫ t in Ioc (0 : ℝ) 1, t⁻¹ * cdf P t := by
  have hae_pos : ∀ᵐ y ∂P, 0 < y := by
    rwa [ae_iff, show {y : ℝ | ¬(0 < y)} = Iic 0 by ext y; simp]
  have hsp : ∫ y, Real.log y ∂P =
      (∫ y in Ioi (1 : ℝ), Real.log y ∂P) - ∫ y in Ioc (0 : ℝ) 1, -Real.log y ∂P := by
    have h1 : Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 := (Ioc_union_Ioi_eq_Ioi zero_le_one).symm
    have h_all : ∫ y, Real.log y ∂P = ∫ y in Ioi (0 : ℝ), Real.log y ∂P := by
      rw [← setIntegral_univ, ← setIntegral_congr_set (ae_eq_univ.mpr ?_)]
      filter_upwards [hae_pos] with y hy; exact mem_Ioi.mpr hy
    rw [h_all, h1, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      hPlog.integrableOn hPlog.integrableOn, integral_neg]
    ring
  -- Part 1: (1, ∞)
  set K₁ : ℝ × ℝ → ℝ≥0∞ := fun z ↦ if 1 < z.2 ∧ z.2 < z.1 then ENNReal.ofReal z.2⁻¹ else 0
  have hK₁_meas : Measurable K₁ := by
    refine Measurable.ite ?_ (by fun_prop) measurable_const
    exact (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_lt measurable_snd measurable_fst)
  have hton₁ := lintegral_prod K₁ (μ := P) (ν := volume.restrict (Ioi 1)) hK₁_meas.aemeasurable
  have hsym₁ := lintegral_prod_symm K₁ (μ := P) (ν := volume.restrict (Ioi 1))
    hK₁_meas.aemeasurable
  have hlhs₁_enn : ∫⁻ y in Ioi (1 : ℝ), ENNReal.ofReal (Real.log y) ∂P =
      ∫⁻ y, (∫⁻ t in Ioi (1 : ℝ), K₁ (y, t)) ∂P := by
    rw [← lintegral_indicator measurableSet_Ioi]
    refine lintegral_congr fun y ↦ ?_
    by_cases hy : 1 < y
    · rw [indicator_of_mem hy]
      have hlog_eq : Real.log y = ∫ t in Ioc 1 y, t⁻¹ := by
        rw [← intervalIntegral.integral_of_le hy.le,
          integral_inv_of_pos zero_lt_one (zero_lt_one.trans hy), div_one]
      have h_lint : ENNReal.ofReal (∫ t in Ioc 1 y, t⁻¹) =
          ∫⁻ t in Ioc 1 y, ENNReal.ofReal t⁻¹ := by
        refine ofReal_integral_eq_lintegral_ofReal ?_ ?_
        · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hy.le).mp
            (intervalIntegral.intervalIntegrable_inv (fun t ht ↦ by
              rw [uIcc_of_le hy.le, mem_Icc] at ht; linarith [ht.1]) continuousOn_id)
        · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
          exact inv_nonneg.mpr (by linarith [ht.1])
      rw [hlog_eq, h_lint, ← setLIntegral_congr (Ioo_ae_eq_Ioc : Ioo 1 y =ᵐ[volume] Ioc 1 y),
        ← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioi]
      refine lintegral_congr fun t ↦ ?_
      by_cases ht1 : 1 < t <;> by_cases hty : t < y <;> simp [K₁, ht1, hty]
    · rw [indicator_of_notMem hy]
      symm
      rw [lintegral_eq_zero_iff (by exact hK₁_meas.comp measurable_prodMk_left :
        Measurable fun t ↦ K₁ (y, t))]
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
      have hnot : ¬(1 < t ∧ t < y) := fun h ↦ hy (lt_trans h.1 h.2)
      simp [K₁, hnot]
  have hrhs₁_enn : ∫⁻ t in Ioi (1 : ℝ), ENNReal.ofReal (t⁻¹ * (1 - cdf P t)) =
      ∫⁻ t in Ioi (1 : ℝ), (∫⁻ y, K₁ (y, t) ∂P) := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    have h_1t : 1 < t := ht
    have h_eq : (fun y : ℝ ↦ K₁ (y, t)) = (Ioi t).indicator (fun _ ↦ ENNReal.ofReal t⁻¹) := by
      ext y; by_cases hy : t < y <;> simp [K₁, h_1t, hy]
    rw [h_eq, lintegral_indicator measurableSet_Ioi, setLIntegral_const,
      ← ofReal_measureReal, show P.real (Ioi t) = 1 - cdf P t by
        have hc : P.real (Iic t) + P.real (Ioi t) = 1 := by
          rw [← measureReal_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi,
            Set.Iic_union_Ioi, probReal_univ]
        rw [cdf_eq_real]; linarith,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr (by linarith))]
  have heq₁_enn : ∫⁻ t in Ioi (1 : ℝ), ENNReal.ofReal (t⁻¹ * (1 - cdf P t)) =
      ∫⁻ y in Ioi (1 : ℝ), ENNReal.ofReal (Real.log y) ∂P := by
    rw [hrhs₁_enn, hlhs₁_enn]
    exact hsym₁.symm.trans hton₁
  have hmeas₁ : AEStronglyMeasurable (fun t : ℝ ↦ t⁻¹ * (1 - cdf P t))
      (volume.restrict (Ioi 1)) :=
    (measurable_inv.mul (measurable_const.sub (monotone_cdf P).measurable)).aestronglyMeasurable
  have hnn₁ : ∀ᵐ t ∂(volume.restrict (Ioi (1 : ℝ))), 0 ≤ t⁻¹ * (1 - cdf P t) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact mul_nonneg (inv_nonneg.mpr (by linarith [mem_Ioi.mp ht]))
      (sub_nonneg.mpr (cdf_le_one P t))
  have hint₁ : IntegrableOn (fun t : ℝ ↦ t⁻¹ * (1 - cdf P t)) (Ioi 1) volume := by
    refine ⟨hmeas₁, (hasFiniteIntegral_iff_ofReal hnn₁).mpr ?_⟩
    rw [heq₁_enn]
    have hnn_log : ∀ᵐ y ∂(P.restrict (Ioi (1 : ℝ))), 0 ≤ Real.log y := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      exact Real.log_nonneg (mem_Ioi.mp hy).le
    exact (hasFiniteIntegral_iff_ofReal hnn_log).mp hPlog.integrableOn.hasFiniteIntegral
  have heq₁ : ∫ y in Ioi (1 : ℝ), Real.log y ∂P =
      ∫ t in Ioi (1 : ℝ), t⁻¹ * (1 - cdf P t) := by
    have hnn_log : ∀ᵐ y ∂(P.restrict (Ioi (1 : ℝ))), 0 ≤ Real.log y := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      exact Real.log_nonneg (mem_Ioi.mp hy).le
    rw [integral_eq_lintegral_of_nonneg_ae hnn_log hPlog.integrableOn.aestronglyMeasurable,
      integral_eq_lintegral_of_nonneg_ae hnn₁ hmeas₁, heq₁_enn]
  -- Part 2: (0, 1]
  set K₂ : ℝ × ℝ → ℝ≥0∞ := fun z ↦
    if 0 < z.1 ∧ z.1 ≤ z.2 ∧ z.2 ≤ 1 then ENNReal.ofReal z.2⁻¹ else 0
  have hK₂_meas : Measurable K₂ := by
    refine Measurable.ite ?_ (by fun_prop) measurable_const
    exact (measurableSet_lt measurable_const measurable_fst).inter
      ((measurableSet_le measurable_fst measurable_snd).inter
        (measurableSet_le measurable_snd measurable_const))
  have hton₂ := lintegral_prod K₂ (μ := P) (ν := volume.restrict (Ioc 0 1)) hK₂_meas.aemeasurable
  have hsym₂ := lintegral_prod_symm K₂ (μ := P) (ν := volume.restrict (Ioc 0 1))
    hK₂_meas.aemeasurable
  have hlhs₂_enn : ∫⁻ y in Ioc (0 : ℝ) 1, ENNReal.ofReal (-Real.log y) ∂P =
      ∫⁻ y, (∫⁻ t in Ioc (0 : ℝ) 1, K₂ (y, t)) ∂P := by
    rw [← lintegral_indicator measurableSet_Ioc]
    refine lintegral_congr fun y ↦ ?_
    by_cases hy : y ∈ Ioc (0 : ℝ) 1
    · rw [indicator_of_mem hy]
      have hlog_eq : -Real.log y = ∫ t in Ioc y 1, t⁻¹ := by
        rw [← intervalIntegral.integral_of_le hy.2, integral_inv_of_pos hy.1 zero_lt_one,
          one_div, Real.log_inv]
      have h_lint : ENNReal.ofReal (∫ t in Ioc y 1, t⁻¹) =
          ∫⁻ t in Ioc y 1, ENNReal.ofReal t⁻¹ := by
        refine ofReal_integral_eq_lintegral_ofReal ?_ ?_
        · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hy.2).mp
            (intervalIntegral.intervalIntegrable_inv (fun t ht ↦ by
              rw [uIcc_of_le hy.2, mem_Icc] at ht; linarith [hy.1, ht.1]) continuousOn_id)
        · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
          exact inv_nonneg.mpr (by linarith [hy.1, ht.1])
      rw [hlog_eq, h_lint, setLIntegral_congr (Ioc_ae_eq_Icc : Ioc y 1 =ᵐ[volume] Icc y 1),
        ← lintegral_indicator measurableSet_Icc, ← lintegral_indicator measurableSet_Ioc]
      refine lintegral_congr fun t ↦ ?_
      by_cases ht0 : 0 < t <;> by_cases ht1 : t ≤ 1 <;> by_cases hyt : y ≤ t
      · simp [K₂, ht0, ht1, hyt, hy.1]
      · simp [K₂, ht0, ht1, hyt, hy.1]
      · simp [K₂, ht0, ht1, hyt, hy.1]
      · simp [K₂, ht0, ht1, hyt, hy.1]
      · exfalso; exact ht0 (hy.1.trans_le hyt)
      · simp [K₂, ht0, ht1, hyt, hy.1]
      · exfalso; exact ht0 (hy.1.trans_le hyt)
      · simp [K₂, ht0, ht1, hyt, hy.1]
    · rw [indicator_of_notMem hy]
      symm
      rw [lintegral_eq_zero_iff (by exact hK₂_meas.comp measurable_prodMk_left :
        Measurable fun t ↦ K₂ (y, t))]
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t _
      have hnot : ¬(0 < y ∧ y ≤ t ∧ t ≤ 1) := fun h ↦ hy ⟨h.1, h.2.1.trans h.2.2⟩
      simp [K₂, hnot]
  have hrhs₂_enn : ∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal (t⁻¹ * cdf P t) =
      ∫⁻ t in Ioc (0 : ℝ) 1, (∫⁻ y, K₂ (y, t) ∂P) := by
    refine setLIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
    have h_eq : (fun y : ℝ ↦ K₂ (y, t)) = (Ioc 0 t).indicator (fun _ ↦ ENNReal.ofReal t⁻¹) := by
      ext y; by_cases hy0 : 0 < y <;> by_cases hyt : y ≤ t <;> simp [K₂, hy0, hyt, ht.2]
    have hP_Ioc : P.real (Ioc 0 t) = cdf P t := by
      rw [cdf_eq_real]
      have hu : Iic (0 : ℝ) ∪ Ioc 0 t = Iic t := Iic_union_Ioc_eq_Iic ht.1.le
      have hadd := measureReal_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc (μ := P)
        (s₁ := Iic 0) (s₂ := Ioc 0 t)
      have hP0r : P.real (Iic 0) = 0 := by rw [Measure.real, hP0, ENNReal.toReal_zero]
      rw [hu, hP0r, zero_add] at hadd
      exact hadd.symm
    rw [h_eq, lintegral_indicator measurableSet_Ioc, setLIntegral_const, ← ofReal_measureReal,
      hP_Ioc, ← ENNReal.ofReal_mul (inv_nonneg.mpr ht.1.le)]
  have heq₂_enn : ∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal (t⁻¹ * cdf P t) =
      ∫⁻ y in Ioc (0 : ℝ) 1, ENNReal.ofReal (-Real.log y) ∂P := by
    rw [hrhs₂_enn, hlhs₂_enn]
    exact hsym₂.symm.trans hton₂
  have hmeas₂ : AEStronglyMeasurable (fun t : ℝ ↦ t⁻¹ * cdf P t) (volume.restrict (Ioc 0 1)) :=
    (measurable_inv.mul (monotone_cdf P).measurable).aestronglyMeasurable
  have hnn₂ : ∀ᵐ t ∂(volume.restrict (Ioc (0 : ℝ) 1)), 0 ≤ t⁻¹ * cdf P t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact mul_nonneg (inv_nonneg.mpr ht.1.le) (cdf_nonneg P t)
  have hint₂ : IntegrableOn (fun t : ℝ ↦ t⁻¹ * cdf P t) (Ioc 0 1) volume := by
    refine ⟨hmeas₂, (hasFiniteIntegral_iff_ofReal hnn₂).mpr ?_⟩
    rw [heq₂_enn]
    have hnn_log : ∀ᵐ y ∂(P.restrict (Ioc (0 : ℝ) 1)), 0 ≤ -Real.log y := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
      exact neg_nonneg.mpr (Real.log_nonpos hy.1.le hy.2)
    exact (hasFiniteIntegral_iff_ofReal hnn_log).mp hPlog.neg.integrableOn.hasFiniteIntegral
  have heq₂ : ∫ y in Ioc (0 : ℝ) 1, -Real.log y ∂P =
      ∫ t in Ioc (0 : ℝ) 1, t⁻¹ * cdf P t := by
    have hnn_log : ∀ᵐ y ∂(P.restrict (Ioc (0 : ℝ) 1)), 0 ≤ -Real.log y := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
      exact neg_nonneg.mpr (Real.log_nonpos hy.1.le hy.2)
    rw [integral_eq_lintegral_of_nonneg_ae hnn_log hPlog.neg.integrableOn.aestronglyMeasurable,
      integral_eq_lintegral_of_nonneg_ae hnn₂ hmeas₂, heq₂_enn]
  exact ⟨hint₁, hint₂, by rw [hsp, heq₁, heq₂]⟩

/-- If `rightTailMeasure μ f p` strictly stochastically dominates `leftTailMeasure μ f p` at an
interior point $p > 1$ of $\mathcal{D}_\mu$ with locally bounded density around $\nu_p(\mu)$,
then $\frac{d}{dp}\nu_p(\mu) > 0$. -/
theorem deriv_pMean_pos_of_strictStochasticDominance {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {f : ℝ → ℝ} (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x))
    (hfm : AEMeasurable f) (hf_nn : 0 ≤ᵐ[volume] f)
    {p ε : ℝ} (hp1 : 1 < p) (hε : 0 < ε) (hpε : p + ε ∈ pMeanDomain μ)
    (hloc : HasLocalBoundedDensity μ (pMean μ p))
    (hdom : IsStrictStochasticDominance (rightTailMeasure μ f p) (leftTailMeasure μ f p)) :
    0 < deriv (pMean μ) p := by
  set ν := pMean μ p
  have hp_dom : p ∈ pMeanDomain μ := mem_pMeanDomain_of_le hp1.le (by linarith) hpε
  rw [deriv_pMean_pos_iff_tail_log_diff_pos hμ hfm hf_nn hp1 hε hpε hloc]
  obtain ⟨hHp_pos, _, hR_prob, hL_prob, _, _⟩ :=
    tailMeasures_isProbabilityMeasure hμ hfm hf_nn hp1 hp_dom
  set R := rightTailMeasure μ f p
  set L := leftTailMeasure μ f p
  have hlog_int := integrable_posPart_rpow_mul_log hp1 hε hpε ν
  have hmp_add : MeasurePreserving (fun y : ℝ ↦ ν + y) volume volume :=
    measurePreserving_add_left volume ν
  have hmp_sub : MeasurePreserving (fun y : ℝ ↦ ν - y) volume volume :=
    measurePreserving_sub_left_vol ν
  have hfm_R : AEMeasurable (fun y : ℝ ↦
      (pMeanNormConst μ f p)⁻¹ * (y ^ (p - 1) * f (ν + y))) (volume.restrict (Ioi 0)) := by
    have hf_sh : AEMeasurable (fun y : ℝ ↦ f (ν + y)) volume :=
      hfm.comp_quasiMeasurePreserving hmp_add.quasiMeasurePreserving
    exact (aemeasurable_const.mul ((by fun_prop : Measurable _).aemeasurable.mul hf_sh)).restrict
  have hfm_L : AEMeasurable (fun y : ℝ ↦
      (pMeanNormConst μ f p)⁻¹ * (y ^ (p - 1) * f (ν - y))) (volume.restrict (Ioi 0)) := by
    have hf_sh : AEMeasurable (fun y : ℝ ↦ f (ν - y)) volume :=
      hfm.comp_quasiMeasurePreserving hmp_sub.quasiMeasurePreserving
    exact (aemeasurable_const.mul ((by fun_prop : Measurable _).aemeasurable.mul hf_sh)).restrict
  have hnn_R : ∀ᵐ y ∂(volume.restrict (Ioi (0 : ℝ))),
      0 ≤ (pMeanNormConst μ f p)⁻¹ * (y ^ (p - 1) * f (ν + y)) := by
    have hae_f : ∀ᵐ y ∂(volume.restrict (Ioi (0 : ℝ))), 0 ≤ f (ν + y) :=
      ae_restrict_of_ae (hmp_add.quasiMeasurePreserving.ae hf_nn)
    filter_upwards [ae_restrict_mem measurableSet_Ioi, hae_f] with y hy hfy
    exact mul_nonneg (inv_nonneg.mpr hHp_pos.le) (mul_nonneg (Real.rpow_nonneg hy.le _) hfy)
  have hnn_L : ∀ᵐ y ∂(volume.restrict (Ioi (0 : ℝ))),
      0 ≤ (pMeanNormConst μ f p)⁻¹ * (y ^ (p - 1) * f (ν - y)) := by
    have hae_f : ∀ᵐ y ∂(volume.restrict (Ioi (0 : ℝ))), 0 ≤ f (ν - y) :=
      ae_restrict_of_ae (hmp_sub.quasiMeasurePreserving.ae hf_nn)
    filter_upwards [ae_restrict_mem measurableSet_Ioi, hae_f] with y hy hfy
    exact mul_nonneg (inv_nonneg.mpr hHp_pos.le) (mul_nonneg (Real.rpow_nonneg hy.le _) hfy)
  have hR_Iic_zero : R (Iic 0) = 0 := by
    dsimp only [R]
    rw [rightTailMeasure_def, withDensity_apply _ measurableSet_Iic,
      Measure.restrict_restrict measurableSet_Iic, show Iic (0 : ℝ) ∩ Ioi 0 = ∅ by ext x; simp,
      Measure.restrict_empty, lintegral_zero_measure]
  have hL_Iic_zero : L (Iic 0) = 0 := by
    dsimp only [L]
    rw [leftTailMeasure_def, withDensity_apply _ measurableSet_Iic,
      Measure.restrict_restrict measurableSet_Iic, show Iic (0 : ℝ) ∩ Ioi 0 = ∅ by ext x; simp,
      Measure.restrict_empty, lintegral_zero_measure]
  have hR_log_int : Integrable Real.log R := by
    have hlog_vol : Integrable
        (fun x : ℝ ↦ f x * ((max (x - ν) 0) ^ (p - 1) * Real.log (max (x - ν) 0))) volume := by
      have := (TauCeti.Probability.integrable_withDensity_ofReal_iff hfm hf_nn).mp (hμ ▸ hlog_int.1)
      simpa only [smul_eq_mul] using this
    have hi : Integrable (fun y : ℝ ↦ f (ν + y) * (y ^ (p - 1) * Real.log y))
        (volume.restrict (Ioi 0)) := by
      have hi_all := hmp_add.integrable_comp_of_integrable hlog_vol
      refine (hi_all.integrableOn (s := Ioi 0)).congr_fun ?_ measurableSet_Ioi
      intro y hy
      dsimp only [Function.comp_def]
      rw [add_sub_cancel_left, max_eq_left (mem_Ioi.mp hy).le]
    dsimp only [R]
    rw [rightTailMeasure_def, TauCeti.Probability.integrable_withDensity_ofReal_iff hfm_R hnn_R]
    exact (hi.const_mul (pMeanNormConst μ f p)⁻¹).congr (ae_of_all _ fun y ↦ by
      simp only [smul_eq_mul]; ring)
  have hL_log_int : Integrable Real.log L := by
    have hlog_vol : Integrable
        (fun x : ℝ ↦ f x * ((max (ν - x) 0) ^ (p - 1) * Real.log (max (ν - x) 0))) volume := by
      have := (TauCeti.Probability.integrable_withDensity_ofReal_iff hfm hf_nn).mp (hμ ▸ hlog_int.2)
      simpa only [smul_eq_mul] using this
    have hi : Integrable (fun y : ℝ ↦ f (ν - y) * (y ^ (p - 1) * Real.log y))
        (volume.restrict (Ioi 0)) := by
      have hi_all := hmp_sub.integrable_comp_of_integrable hlog_vol
      refine (hi_all.integrableOn (s := Ioi 0)).congr_fun ?_ measurableSet_Ioi
      intro y hy
      dsimp only [Function.comp_def]
      rw [show ν - (ν - y) = y by ring, max_eq_left (mem_Ioi.mp hy).le]
    dsimp only [L]
    rw [leftTailMeasure_def, TauCeti.Probability.integrable_withDensity_ofReal_iff hfm_L hnn_L]
    exact (hi.const_mul (pMeanNormConst μ f p)⁻¹).congr (ae_of_all _ fun y ↦ by
      simp only [smul_eq_mul]; ring)
  have hR_int_eq : ∫ y in Ioi (0 : ℝ), y ^ (p - 1) * Real.log y * f (ν + y) =
      pMeanNormConst μ f p * ∫ y, Real.log y ∂R := by
    have hd : ∫ y, Real.log y ∂R = ∫ y in Ioi (0 : ℝ),
        (pMeanNormConst μ f p)⁻¹ * (y ^ (p - 1) * Real.log y * f (ν + y)) := by
      dsimp only [R]
      rw [rightTailMeasure_def, TauCeti.Probability.integral_withDensity_ofReal hfm_R hnn_R]
      refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
      simp only [smul_eq_mul]; ring
    rw [hd, integral_const_mul, ← mul_assoc, mul_inv_cancel₀ hHp_pos.ne', one_mul]
  have hL_int_eq : ∫ y in Ioi (0 : ℝ), y ^ (p - 1) * Real.log y * f (ν - y) =
      pMeanNormConst μ f p * ∫ y, Real.log y ∂L := by
    have hd : ∫ y, Real.log y ∂L = ∫ y in Ioi (0 : ℝ),
        (pMeanNormConst μ f p)⁻¹ * (y ^ (p - 1) * Real.log y * f (ν - y)) := by
      dsimp only [L]
      rw [leftTailMeasure_def, TauCeti.Probability.integral_withDensity_ofReal hfm_L hnn_L]
      refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
      simp only [smul_eq_mul]; ring
    rw [hd, integral_const_mul, ← mul_assoc, mul_inv_cancel₀ hHp_pos.ne', one_mul]
  rw [hR_int_eq, hL_int_eq, ← mul_sub]
  refine mul_pos hHp_pos ?_
  obtain ⟨hintR₁, hintR₂, hsplitR⟩ := integral_log_eq_cdf_integrals hR_Iic_zero hR_log_int
  obtain ⟨hintL₁, hintL₂, hsplitL⟩ := integral_log_eq_cdf_integrals hL_Iic_zero hL_log_int
  have hdiff_Ioi : (∫ t in Ioi (1 : ℝ), t⁻¹ * (1 - cdf R t)) -
      ∫ t in Ioi (1 : ℝ), t⁻¹ * (1 - cdf L t) =
      ∫ t in Ioi (1 : ℝ), t⁻¹ * (cdf L t - cdf R t) := by
    rw [← integral_sub hintR₁ hintL₁]
    exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by ring
  have hdiff_Ioc : (∫ t in Ioc (0 : ℝ) 1, t⁻¹ * cdf L t) -
      ∫ t in Ioc (0 : ℝ) 1, t⁻¹ * cdf R t =
      ∫ t in Ioc (0 : ℝ) 1, t⁻¹ * (cdf L t - cdf R t) := by
    rw [← integral_sub hintL₂ hintR₂]
    exact setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ by ring
  have hint_diff_1 : IntegrableOn (fun t : ℝ ↦ t⁻¹ * (cdf L t - cdf R t)) (Ioi 1) volume :=
    (hintR₁.sub hintL₁).congr_fun (fun t _ ↦ by dsimp only [Pi.sub_apply]; ring) measurableSet_Ioi
  have hint_diff_0 : IntegrableOn (fun t : ℝ ↦ t⁻¹ * (cdf L t - cdf R t)) (Ioc 0 1) volume :=
    (hintL₂.sub hintR₂).congr_fun (fun t _ ↦ by dsimp only [Pi.sub_apply]; ring) measurableSet_Ioc
  have hint_diff_all : IntegrableOn (fun t : ℝ ↦ t⁻¹ * (cdf L t - cdf R t)) (Ioi 0) volume := by
    rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
    exact hint_diff_0.union hint_diff_1
  have hcomb : (∫ y, Real.log y ∂R) - ∫ y, Real.log y ∂L =
      ∫ t in Ioi (0 : ℝ), t⁻¹ * (cdf L t - cdf R t) := by
    rw [hsplitR, hsplitL, show ((∫ t in Ioi (1 : ℝ), t⁻¹ * (1 - cdf R t)) -
        ∫ t in Ioc (0 : ℝ) 1, t⁻¹ * cdf R t) -
        ((∫ t in Ioi (1 : ℝ), t⁻¹ * (1 - cdf L t)) -
        ∫ t in Ioc (0 : ℝ) 1, t⁻¹ * cdf L t) =
        ((∫ t in Ioi (1 : ℝ), t⁻¹ * (1 - cdf R t)) -
        ∫ t in Ioi (1 : ℝ), t⁻¹ * (1 - cdf L t)) +
        ((∫ t in Ioc (0 : ℝ) 1, t⁻¹ * cdf L t) -
        ∫ t in Ioc (0 : ℝ) 1, t⁻¹ * cdf R t) by ring,
      hdiff_Ioi, hdiff_Ioc, add_comm,
      ← setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hint_diff_0 hint_diff_1,
      Ioc_union_Ioi_eq_Ioi zero_le_one]
  rw [hcomb]
  obtain ⟨hle_cdf, x₀, hx₀_lt⟩ := isStrictStochasticDominance_iff.mp hdom
  have hx₀_pos : 0 < x₀ := by
    by_contra hle0
    push Not at hle0
    have hL0 : cdf L x₀ = 0 := by
      rw [cdf_eq_real, Measure.real, measure_mono_null (Iic_subset_Iic.mpr hle0) hL_Iic_zero,
        ENNReal.toReal_zero]
    linarith [cdf_nonneg R x₀]
  set η : ℝ := (cdf L x₀ - cdf R x₀) / 2
  have hη : 0 < η := by dsimp [η]; linarith
  have hrc := (cdf R).right_continuous x₀
  rw [Metric.continuousWithinAt_iff] at hrc
  obtain ⟨δ, hδ, hclose⟩ := hrc η hη
  have hsub : Ioc x₀ (x₀ + δ / 2) ⊆ Ioi 0 := fun t ht ↦ hx₀_pos.trans ht.1
  have hstep1 : ∫ t in Ioc x₀ (x₀ + δ / 2), (x₀ + δ / 2)⁻¹ * η ≤
      ∫ t in Ioc x₀ (x₀ + δ / 2), t⁻¹ * (cdf L t - cdf R t) := by
    refine setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne))
      (hint_diff_all.mono_set hsub) measurableSet_Ioc fun t ht ↦ ?_
    have ht_close := hclose (mem_Ici.mpr ht.1.le) (by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr ht.1)]; linarith [ht.2])
    rw [Real.dist_eq, abs_lt] at ht_close
    have hL_ge : cdf L x₀ ≤ cdf L t := monotone_cdf L ht.1.le
    have hgap : η ≤ cdf L t - cdf R t := by dsimp [η] at ht_close ⊢; linarith
    have hinv : (x₀ + δ / 2)⁻¹ ≤ t⁻¹ := inv_anti₀ (hx₀_pos.trans ht.1) ht.2
    exact mul_le_mul hinv hgap hη.le (inv_nonneg.mpr (hx₀_pos.trans ht.1).le)
  have hstep2 : ∫ t in Ioc x₀ (x₀ + δ / 2), t⁻¹ * (cdf L t - cdf R t) ≤
      ∫ t in Ioi (0 : ℝ), t⁻¹ * (cdf L t - cdf R t) := by
    refine setIntegral_mono_set hint_diff_all ?_ hsub.eventuallySubset
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact mul_nonneg (inv_nonneg.mpr (mem_Ioi.mp ht).le) (sub_nonneg.mpr (hle_cdf t))
  have hconst_pos : 0 < ∫ _ in Ioc x₀ (x₀ + δ / 2), (x₀ + δ / 2)⁻¹ * η := by
    rw [setIntegral_const, Real.volume_real_Ioc_of_le (by linarith), smul_eq_mul]
    have : 0 < x₀ + δ / 2 - x₀ := by linarith
    have : 0 < (x₀ + δ / 2)⁻¹ := inv_pos.mpr (by linarith)
    positivity
  exact lt_of_lt_of_le hconst_pos (hstep1.trans hstep2)

/-! ### 3. Single-crossing criteria (Lemma 1.10 and its relaxation) -/

/-- Relaxed single-crossing criterion: if $f(\nu_p + x) \le f(\nu_p - x)$ on $(0, c)$ and
$f(\nu_p - x) \le f(\nu_p + x)$ on $(c, \infty)$ for some $c > 0$, with strict inequality on any
nonempty open subinterval $(a, b)$ inside $(0, c)$ or $(c, \infty)$, then `rightTailMeasure μ f p`
strictly stochastically dominates `leftTailMeasure μ f p` and $\frac{d}{dp}\nu_p(\mu) > 0$. -/
theorem deriv_pMean_pos_of_single_crossing_relaxed {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {f : ℝ → ℝ} (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x))
    (hfm : AEMeasurable f) (hf_nn : 0 ≤ᵐ[volume] f)
    {p ε c : ℝ} (hp1 : 1 < p) (hε : 0 < ε) (hpε : p + ε ∈ pMeanDomain μ)
    (hloc : HasLocalBoundedDensity μ (pMean μ p))
    (hc : 0 < c)
    (h_left : ∀ x ∈ Ioo 0 c, f (pMean μ p + x) ≤ f (pMean μ p - x))
    (h_right : ∀ x ∈ Ioi c, f (pMean μ p - x) ≤ f (pMean μ p + x))
    (h_strict : ∃ a b : ℝ, a < b ∧
      ((0 ≤ a ∧ b ≤ c ∧ ∀ x ∈ Ioo a b, f (pMean μ p + x) < f (pMean μ p - x)) ∨
       (c ≤ a ∧ ∀ x ∈ Ioo a b, f (pMean μ p - x) < f (pMean μ p + x)))) :
    IsStrictStochasticDominance (rightTailMeasure μ f p) (leftTailMeasure μ f p) ∧
      0 < deriv (pMean μ) p := by
  set ν := pMean μ p
  have hp_dom : p ∈ pMeanDomain μ := mem_pMeanDomain_of_le hp1.le (by linarith) hpε
  obtain ⟨hHp_pos, hHp_eq, hR_prob, hL_prob, hR_int, hL_int⟩ :=
    tailMeasures_isProbabilityMeasure hμ hfm hf_nn hp1 hp_dom
  set R := rightTailMeasure μ f p
  set L := leftTailMeasure μ f p
  have hmp_add : MeasurePreserving (fun y : ℝ ↦ ν + y) volume volume :=
    measurePreserving_add_left volume ν
  have hmp_sub : MeasurePreserving (fun y : ℝ ↦ ν - y) volume volume :=
    measurePreserving_sub_left_vol ν
  have hcdf_R_le : ∀ t : ℝ, 0 < t →
      cdf R t = (pMeanNormConst μ f p)⁻¹ * ∫ y in Ioc 0 t, y ^ (p - 1) * f (ν + y) ∧
      1 - cdf R t = (pMeanNormConst μ f p)⁻¹ * ∫ y in Ioi t, y ^ (p - 1) * f (ν + y) := by
    intro t ht
    have hae_f : ∀ᵐ y ∂volume, 0 ≤ f (ν + y) := hmp_add.quasiMeasurePreserving.ae hf_nn
    have hnn_oc : ∀ᵐ y ∂(volume.restrict (Ioc 0 t)),
        0 ≤ (pMeanNormConst μ f p)⁻¹ * (y ^ (p - 1) * f (ν + y)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae hae_f] with y hy hfy
      exact mul_nonneg (inv_nonneg.mpr hHp_pos.le) (mul_nonneg (Real.rpow_nonneg hy.1.le _) hfy)
    have hnn_oi : ∀ᵐ y ∂(volume.restrict (Ioi t)),
        0 ≤ (pMeanNormConst μ f p)⁻¹ * (y ^ (p - 1) * f (ν + y)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi, ae_restrict_of_ae hae_f] with y hy hfy
      exact mul_nonneg (inv_nonneg.mpr hHp_pos.le)
        (mul_nonneg (Real.rpow_nonneg (ht.trans hy).le _) hfy)
    have h1 : cdf R t = (pMeanNormConst μ f p)⁻¹ * ∫ y in Ioc 0 t, y ^ (p - 1) * f (ν + y) := by
      rw [cdf_eq_real, Measure.real]
      dsimp only [R]
      rw [rightTailMeasure_def, withDensity_apply _ measurableSet_Iic,
        Measure.restrict_restrict measurableSet_Iic,
        show Iic t ∩ Ioi (0 : ℝ) = Ioc 0 t by ext y; simp [and_comm],
        ← ofReal_integral_eq_lintegral_ofReal
          ((hR_int.mono_set Ioc_subset_Ioi_self).const_mul _) hnn_oc,
        ENNReal.toReal_ofReal (integral_nonneg_of_ae hnn_oc), integral_const_mul]
    have h2 : 1 - cdf R t = (pMeanNormConst μ f p)⁻¹ * ∫ y in Ioi t, y ^ (p - 1) * f (ν + y) := by
      have hc_add : R.real (Iic t) + R.real (Ioi t) = 1 := by
        rw [← measureReal_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi,
          Iic_union_Ioi, probReal_univ]
      have h_oi : R.real (Ioi t) =
          (pMeanNormConst μ f p)⁻¹ * ∫ y in Ioi t, y ^ (p - 1) * f (ν + y) := by
        rw [Measure.real]
        dsimp only [R]
        rw [rightTailMeasure_def, withDensity_apply _ measurableSet_Ioi,
          Measure.restrict_restrict measurableSet_Ioi,
          show Ioi t ∩ Ioi (0 : ℝ) = Ioi t by
            ext y; simp only [Ioi_inter_Ioi, mem_Ioi, max_lt_iff, and_iff_left_iff_imp]
            exact fun hy ↦ ht.trans hy,
          ← ofReal_integral_eq_lintegral_ofReal
            ((hR_int.mono_set (Ioi_subset_Ioi ht.le)).const_mul _) hnn_oi,
          ENNReal.toReal_ofReal (integral_nonneg_of_ae hnn_oi), integral_const_mul]
      rw [cdf_eq_real, ← h_oi]; linarith
    exact ⟨h1, h2⟩
  have hcdf_L_le : ∀ t : ℝ, 0 < t →
      cdf L t = (pMeanNormConst μ f p)⁻¹ * ∫ y in Ioc 0 t, y ^ (p - 1) * f (ν - y) ∧
      1 - cdf L t = (pMeanNormConst μ f p)⁻¹ * ∫ y in Ioi t, y ^ (p - 1) * f (ν - y) := by
    intro t ht
    have hae_f : ∀ᵐ y ∂volume, 0 ≤ f (ν - y) := hmp_sub.quasiMeasurePreserving.ae hf_nn
    have hnn_oc : ∀ᵐ y ∂(volume.restrict (Ioc 0 t)),
        0 ≤ (pMeanNormConst μ f p)⁻¹ * (y ^ (p - 1) * f (ν - y)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae hae_f] with y hy hfy
      exact mul_nonneg (inv_nonneg.mpr hHp_pos.le) (mul_nonneg (Real.rpow_nonneg hy.1.le _) hfy)
    have hnn_oi : ∀ᵐ y ∂(volume.restrict (Ioi t)),
        0 ≤ (pMeanNormConst μ f p)⁻¹ * (y ^ (p - 1) * f (ν - y)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi, ae_restrict_of_ae hae_f] with y hy hfy
      exact mul_nonneg (inv_nonneg.mpr hHp_pos.le)
        (mul_nonneg (Real.rpow_nonneg (ht.trans hy).le _) hfy)
    have h1 : cdf L t = (pMeanNormConst μ f p)⁻¹ * ∫ y in Ioc 0 t, y ^ (p - 1) * f (ν - y) := by
      rw [cdf_eq_real, Measure.real]
      dsimp only [L]
      rw [leftTailMeasure_def, withDensity_apply _ measurableSet_Iic,
        Measure.restrict_restrict measurableSet_Iic,
        show Iic t ∩ Ioi (0 : ℝ) = Ioc 0 t by ext y; simp [and_comm],
        ← ofReal_integral_eq_lintegral_ofReal
          ((hL_int.mono_set Ioc_subset_Ioi_self).const_mul _) hnn_oc,
        ENNReal.toReal_ofReal (integral_nonneg_of_ae hnn_oc), integral_const_mul]
    have h2 : 1 - cdf L t = (pMeanNormConst μ f p)⁻¹ * ∫ y in Ioi t, y ^ (p - 1) * f (ν - y) := by
      have hc_add : L.real (Iic t) + L.real (Ioi t) = 1 := by
        rw [← measureReal_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi,
          Iic_union_Ioi, probReal_univ]
      have h_oi : L.real (Ioi t) =
          (pMeanNormConst μ f p)⁻¹ * ∫ y in Ioi t, y ^ (p - 1) * f (ν - y) := by
        rw [Measure.real]
        dsimp only [L]
        rw [leftTailMeasure_def, withDensity_apply _ measurableSet_Ioi,
          Measure.restrict_restrict measurableSet_Ioi,
          show Ioi t ∩ Ioi (0 : ℝ) = Ioi t by
            ext y; simp only [Ioi_inter_Ioi, mem_Ioi, max_lt_iff, and_iff_left_iff_imp]
            exact fun hy ↦ ht.trans hy,
          ← ofReal_integral_eq_lintegral_ofReal
            ((hL_int.mono_set (Ioi_subset_Ioi ht.le)).const_mul _) hnn_oi,
          ENNReal.toReal_ofReal (integral_nonneg_of_ae hnn_oi), integral_const_mul]
      rw [cdf_eq_real, ← h_oi]; linarith
    exact ⟨h1, h2⟩
  have hdom : IsStrictStochasticDominance R L := by
    rw [isStrictStochasticDominance_iff]
    refine ⟨fun t ↦ ?_, c, ?_⟩
    · rcases le_or_gt t 0 with ht0 | ht0
      · have hR0 : cdf R t = 0 := by
          rw [cdf_eq_real, Measure.real]
          dsimp only [R]
          rw [rightTailMeasure_def, withDensity_apply _ measurableSet_Iic,
            Measure.restrict_restrict measurableSet_Iic,
            show Iic t ∩ Ioi (0 : ℝ) = ∅ by ext y; simp only [mem_inter_iff, mem_Iic, mem_Ioi,
              mem_empty_iff_false, iff_false, not_and]; intro h1 h2; linarith,
            Measure.restrict_empty, lintegral_zero_measure, ENNReal.toReal_zero]
        rw [hR0]; exact cdf_nonneg L t
      · rcases le_or_gt t c with htc | hct
        · rw [(hcdf_R_le t ht0).1, (hcdf_L_le t ht0).1,
            ← setIntegral_congr_set (Ioo_ae_eq_Ioc : Ioo 0 t =ᵐ[volume] Ioc 0 t),
            ← setIntegral_congr_set (Ioo_ae_eq_Ioc : Ioo 0 t =ᵐ[volume] Ioc 0 t)]
          refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hHp_pos.le)
          refine setIntegral_mono_on (hR_int.mono_set Ioo_subset_Ioi_self)
            (hL_int.mono_set Ioo_subset_Ioi_self) measurableSet_Ioo fun y hy ↦ ?_
          exact mul_le_mul_of_nonneg_left (h_left y ⟨hy.1, lt_of_lt_of_le hy.2 htc⟩)
            (Real.rpow_nonneg hy.1.le _)
        · have htail_le : 1 - cdf L t ≤ 1 - cdf R t := by
            rw [(hcdf_L_le t ht0).2, (hcdf_R_le t ht0).2]
            refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hHp_pos.le)
            refine setIntegral_mono_on (hL_int.mono_set (Ioi_subset_Ioi ht0.le))
              (hR_int.mono_set (Ioi_subset_Ioi ht0.le)) measurableSet_Ioi fun y hy ↦ ?_
            exact mul_le_mul_of_nonneg_left (h_right y (hct.trans hy))
              (Real.rpow_nonneg (ht0.trans hy).le _)
          linarith
    · obtain ⟨a, b, hab, hcase⟩ := h_strict
      rcases hcase with ⟨ha0, hbc, hlt_ab⟩ | ⟨hca, hlt_ab⟩
      · rw [(hcdf_R_le c hc).1, (hcdf_L_le c hc).1,
          ← setIntegral_congr_set (Ioo_ae_eq_Ioc : Ioo 0 c =ᵐ[volume] Ioc 0 c),
          ← setIntegral_congr_set (Ioo_ae_eq_Ioc : Ioo 0 c =ᵐ[volume] Ioc 0 c)]
        suffices hdiff_pos : 0 < ∫ y in Ioo 0 c,
            (y ^ (p - 1) * f (ν - y) - y ^ (p - 1) * f (ν + y)) by
          rw [integral_sub (hL_int.mono_set Ioo_subset_Ioi_self)
            (hR_int.mono_set Ioo_subset_Ioi_self)] at hdiff_pos
          have := mul_lt_mul_of_pos_left (sub_pos.mp hdiff_pos) (inv_pos.mpr hHp_pos)
          linarith
        have hsub_ab : Ioo a b ⊆ Ioo 0 c := fun y hy ↦ ⟨lt_of_le_of_lt ha0 hy.1,
          lt_of_lt_of_le hy.2 hbc⟩
        have hint_diff : IntegrableOn (fun y : ℝ ↦
            y ^ (p - 1) * f (ν - y) - y ^ (p - 1) * f (ν + y)) (Ioo 0 c) volume :=
          (hL_int.mono_set Ioo_subset_Ioi_self).sub (hR_int.mono_set Ioo_subset_Ioi_self)
        have hab_pos : 0 < ∫ y in Ioo a b,
            (y ^ (p - 1) * f (ν - y) - y ^ (p - 1) * f (ν + y)) := by
          rw [setIntegral_pos_iff_support_of_nonneg_ae ?_ (hint_diff.mono_set hsub_ab)]
          · have hsupp_eq : Function.support
                (fun y : ℝ ↦ y ^ (p - 1) * f (ν - y) - y ^ (p - 1) * f (ν + y)) ∩ Ioo a b =
                Ioo a b := by
              ext y
              simp only [mem_inter_iff, Function.mem_support, and_iff_right_iff_imp]
              intro hy
              have hy0 : 0 < y := lt_of_le_of_lt ha0 hy.1
              exact (sub_pos.mpr (mul_lt_mul_of_pos_left (hlt_ab y hy)
                (Real.rpow_pos_of_pos hy0 _))).ne'
            rw [hsupp_eq, Real.volume_Ioo]
            exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)
          · filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
            have hy0 : 0 < y := lt_of_le_of_lt ha0 hy.1
            exact (sub_pos.mpr (mul_lt_mul_of_pos_left (hlt_ab y hy)
              (Real.rpow_pos_of_pos hy0 _))).le
        refine lt_of_lt_of_le hab_pos (setIntegral_mono_set hint_diff ?_ hsub_ab.eventuallySubset)
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
        exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left (h_left y hy) (Real.rpow_nonneg hy.1.le _))
      · suffices htail_lt : 1 - cdf L c < 1 - cdf R c by linarith
        rw [(hcdf_L_le c hc).2, (hcdf_R_le c hc).2]
        suffices hdiff_pos : 0 < ∫ y in Ioi c,
            (y ^ (p - 1) * f (ν + y) - y ^ (p - 1) * f (ν - y)) by
          rw [integral_sub (hR_int.mono_set (Ioi_subset_Ioi hc.le))
            (hL_int.mono_set (Ioi_subset_Ioi hc.le))] at hdiff_pos
          have := mul_lt_mul_of_pos_left (sub_pos.mp hdiff_pos) (inv_pos.mpr hHp_pos)
          linarith
        have hsub_ab : Ioo a b ⊆ Ioi c := fun y hy ↦ lt_of_le_of_lt hca hy.1
        have hint_diff : IntegrableOn (fun y : ℝ ↦
            y ^ (p - 1) * f (ν + y) - y ^ (p - 1) * f (ν - y)) (Ioi c) volume :=
          (hR_int.mono_set (Ioi_subset_Ioi hc.le)).sub (hL_int.mono_set (Ioi_subset_Ioi hc.le))
        have hab_pos : 0 < ∫ y in Ioo a b,
            (y ^ (p - 1) * f (ν + y) - y ^ (p - 1) * f (ν - y)) := by
          rw [setIntegral_pos_iff_support_of_nonneg_ae ?_ (hint_diff.mono_set hsub_ab)]
          · have hsupp_eq : Function.support
                (fun y : ℝ ↦ y ^ (p - 1) * f (ν + y) - y ^ (p - 1) * f (ν - y)) ∩ Ioo a b =
                Ioo a b := by
              ext y
              simp only [mem_inter_iff, Function.mem_support, and_iff_right_iff_imp]
              intro hy
              have hy0 : 0 < y := hc.trans (lt_of_le_of_lt hca hy.1)
              exact (sub_pos.mpr (mul_lt_mul_of_pos_left (hlt_ab y hy)
                (Real.rpow_pos_of_pos hy0 _))).ne'
            rw [hsupp_eq, Real.volume_Ioo]
            exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)
          · filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
            have hy0 : 0 < y := hc.trans (lt_of_le_of_lt hca hy.1)
            exact (sub_pos.mpr (mul_lt_mul_of_pos_left (hlt_ab y hy)
              (Real.rpow_pos_of_pos hy0 _))).le
        refine lt_of_lt_of_le hab_pos (setIntegral_mono_set hint_diff ?_ hsub_ab.eventuallySubset)
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
        exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left (h_right y hy)
          (Real.rpow_nonneg (hc.trans hy).le _))
  exact ⟨hdom, deriv_pMean_pos_of_strictStochasticDominance hμ hfm hf_nn hp1 hε hpε hloc hdom⟩

/-- Strict single-crossing criterion on $\mathbb{R}$ or $(L, \infty)$: if $c > 0$,
$f(\nu_p + x) < f(\nu_p - x)$ for $x \in (0, c)$, and $f(\nu_p - x) \le f(\nu_p + x)$ for $x > c$
(in particular when $f(\nu_p - x) < f(\nu_p + x)$ for $x > c$), then
$\frac{d}{dp}\nu_p(\mu) > 0$. -/
theorem deriv_pMean_pos_of_single_crossing {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {f : ℝ → ℝ} (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x))
    (hfm : AEMeasurable f) (hf_nn : 0 ≤ᵐ[volume] f)
    {p ε c : ℝ} (hp1 : 1 < p) (hε : 0 < ε) (hpε : p + ε ∈ pMeanDomain μ)
    (hloc : HasLocalBoundedDensity μ (pMean μ p))
    (hc : 0 < c)
    (h_left : ∀ x ∈ Ioo 0 c, f (pMean μ p + x) < f (pMean μ p - x))
    (h_right : ∀ x ∈ Ioi c, f (pMean μ p - x) ≤ f (pMean μ p + x)) :
    0 < deriv (pMean μ) p :=
  (deriv_pMean_pos_of_single_crossing_relaxed hμ hfm hf_nn hp1 hε hpε hloc hc
    (fun x hx ↦ (h_left x hx).le) h_right ⟨0, c, hc, Or.inl ⟨le_rfl, le_rfl, h_left⟩⟩).2

/-- Single-crossing criterion on a bounded open interval $(L, R)$: if $f$ vanishes outside $(L, R)$,
$\nu_p(\mu) - L \le R - \nu_p(\mu)$, $c > 0$, $f(\nu_p + x) < f(\nu_p - x)$ on $(0, c)$, and
$f(\nu_p - x) \le f(\nu_p + x)$ for $x \in (c, R - \nu_p(\mu))$, then
$\frac{d}{dp}\nu_p(\mu) > 0$. -/
theorem deriv_pMean_pos_of_single_crossing_Ioo {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {f : ℝ → ℝ} {L R : ℝ} (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x))
    (hfm : AEMeasurable f) (hf_nn : 0 ≤ᵐ[volume] f) (hf_out : ∀ x ∉ Ioo L R, f x = 0)
    {p ε c : ℝ} (hp1 : 1 < p) (hε : 0 < ε) (hpε : p + ε ∈ pMeanDomain μ)
    (hloc : HasLocalBoundedDensity μ (pMean μ p))
    (hmid : pMean μ p - L ≤ R - pMean μ p) (hc : 0 < c)
    (h_left : ∀ x ∈ Ioo 0 c, f (pMean μ p + x) < f (pMean μ p - x))
    (h_right : ∀ x ∈ Ioo c (R - pMean μ p), f (pMean μ p - x) ≤ f (pMean μ p + x)) :
    0 < deriv (pMean μ) p := by
  refine deriv_pMean_pos_of_single_crossing hμ hfm hf_nn hp1 hε hpε hloc hc h_left fun x hx ↦ ?_
  rcases lt_or_ge x (R - pMean μ p) with hlt | hge
  · exact h_right x ⟨hx, hlt⟩
  · have houtL : pMean μ p - x ∉ Ioo L R := fun h ↦ by linarith [h.1]
    have houtR : pMean μ p + x ∉ Ioo L R := fun h ↦ by linarith [h.2]
    rw [hf_out _ houtL, hf_out _ houtR]

/-! ### 4. Decreasing and non-increasing density criteria (Propositions 1.11 and 1.12) -/

/-- Relaxed decreasing-density criterion on a bounded open support $(L, R)$: if $f$ is strictly
positive and non-increasing on $(L, R)$, vanishes outside $(L, R)$, and satisfies $f(y_2) < f(y_1)$
for some $L < y_1 < y_2 < R$, then $\mathcal{D}_\mu = [1, \infty)$ and $\mu$ is truly positively
skewed (with boundary mode $L$). -/
theorem isTrulyPositivelySkewed_of_antitoneOn_Ioo {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {f : ℝ → ℝ} {L R : ℝ} (hLR : L < R)
    (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x))
    (hfm : AEMeasurable f) (hf_out : ∀ x ∉ Ioo L R, f x = 0)
    (hf_pos : ∀ x ∈ Ioo L R, 0 < f x) (hanti : AntitoneOn f (Ioo L R))
    (hdrop : ∃ y₁ ∈ Ioo L R, ∃ y₂ ∈ Ioo L R, y₁ < y₂ ∧ f y₂ < f y₁) :
    pMeanDomain μ = Ici 1 ∧ IsTrulyPositivelySkewed μ L := by
  have hf_nn : 0 ≤ᵐ[volume] f := ae_of_all _ fun x ↦ by
    change 0 ≤ f x
    by_cases hx : x ∈ Ioo L R
    · exact (hf_pos x hx).le
    · rw [hf_out x hx]
  have hsupp : μ (Ioo L R)ᶜ = 0 := by
    rw [hμ, withDensity_apply _ measurableSet_Ioo.compl,
      lintegral_eq_zero_iff' hfm.ennreal_ofReal.restrict]
    filter_upwards [ae_restrict_mem measurableSet_Ioo.compl] with x hx
    simp [hf_out x hx]
  have hsupp_Ioi : μ (Ioi L)ᶜ = 0 :=
    measure_mono_null (compl_subset_compl.mpr Ioo_subset_Ioi_self) hsupp
  have hdom_eq : pMeanDomain μ = Ici 1 := by
    ext p
    rw [mem_pMeanDomain_iff, mem_Ici]
    refine ⟨And.left, fun hp1 ↦ ⟨hp1, ?_⟩⟩
    set B : ℝ := max |L| |R|
    have hB_nn : 0 ≤ B := le_max_of_le_left (abs_nonneg L)
    refine (integrable_const (B ^ (p - 1))).mono' (by fun_prop) ?_
    have hae : ∀ᵐ x ∂μ, x ∈ Ioo L R := by
      rwa [ae_iff, show {x : ℝ | x ∉ Ioo L R} = (Ioo L R)ᶜ from rfl]
    filter_upwards [hae] with x hx
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg x) _)]
    have hxB : |x| ≤ B := abs_le.mpr ⟨by linarith [hx.1, neg_le_abs L, le_max_left |L| |R|],
      by linarith [hx.2, le_abs_self R, le_max_right |L| |R|]⟩
    exact Real.rpow_le_rpow (abs_nonneg x) hxB (sub_nonneg.mpr hp1)
  obtain ⟨m, _, hm⟩ := hasUniqueMedian_of_withDensity_pos_Ioo hLR hμ hfm hf_out hf_pos
  have hloc_Ioo : ∀ a ∈ Ioo L R, HasLocalBoundedDensity μ a := by
    intro a ha
    set r : ℝ := (a - L) / 2
    have hr : 0 < r := by dsimp [r]; linarith [ha.1]
    have hmid_mem : (a + L) / 2 ∈ Ioo L R := ⟨by linarith [ha.1], by linarith [ha.1, ha.2]⟩
    refine hasLocalBoundedDensity_iff.mpr ⟨r, hr, f ((a + L) / 2), (hf_pos _ hmid_mem).le,
      fun s hs hsub ↦ ?_⟩
    rw [hμ, withDensity_apply _ hs]
    calc ∫⁻ x in s, ENNReal.ofReal (f x)
        ≤ ∫⁻ _ in s, ENNReal.ofReal (f ((a + L) / 2)) := by
          refine setLIntegral_mono' hs fun x hx ↦ ENNReal.ofReal_le_ofReal ?_
          have hball := hsub hx
          rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hball
          have hx_ge : (a + L) / 2 ≤ x := by dsimp [r] at hball; linarith [hball.1]
          rcases lt_or_ge x R with hxR | hxR
          · exact hanti hmid_mem ⟨by linarith [hmid_mem.1], hxR⟩ hx_ge
          · rw [hf_out x (fun h ↦ by linarith [h.2])]; exact (hf_pos _ hmid_mem).le
      _ = ENNReal.ofReal (f ((a + L) / 2)) * volume s := by rw [setLIntegral_const, mul_comm]
  -- Show ν_p < (L + R) / 2 for every p > 1
  obtain ⟨y₁, hy₁, y₂, hy₂, hy₁y₂, hf_drop⟩ := hdrop
  have hν_lt_mid : ∀ p : ℝ, 1 < p → pMean μ p < (L + R) / 2 := by
    intro p hp1
    have hp : p ∈ pMeanDomain μ := by rw [hdom_eq]; exact hp1.le
    rw [pMean_lt_iff hp1 hp, pMeanBalance_def, hμ,
      TauCeti.Probability.integral_withDensity_ofReal hfm hf_nn,
      TauCeti.Probability.integral_withDensity_ofReal hfm hf_nn]
    set m₀ : ℝ := (L + R) / 2
    have hmp_add : MeasurePreserving (fun y : ℝ ↦ m₀ + y) volume volume :=
      measurePreserving_add_left volume m₀
    have hmp_sub : MeasurePreserving (fun y : ℝ ↦ m₀ - y) volume volume :=
      measurePreserving_sub_left_vol m₀
    have hL_int : Integrable (fun x : ℝ ↦ f x * (max (m₀ - x) 0) ^ (p - 1)) volume := by
      have := (TauCeti.Probability.integrable_withDensity_ofReal_iff hfm hf_nn).mp
        (hμ ▸ integrable_posPart_sub_left_rpow hp m₀)
      simpa only [smul_eq_mul] using this
    have hR_int : Integrable (fun x : ℝ ↦ f x * (max (x - m₀) 0) ^ (p - 1)) volume := by
      have := (TauCeti.Probability.integrable_withDensity_ofReal_iff hfm hf_nn).mp
        (hμ ▸ integrable_posPart_sub_rpow hp m₀)
      simpa only [smul_eq_mul] using this
    have hL_eq : ∫ x, f x • (max (m₀ - x) 0) ^ (p - 1) =
        ∫ y in Ioo (0 : ℝ) ((R - L) / 2), y ^ (p - 1) * f (m₀ - y) := by
      simp_rw [smul_eq_mul]
      have htrans := integral_sub_left_eq_self_vol (fun x : ℝ ↦ f x * (max (m₀ - x) 0) ^ (p - 1)) m₀
      have hi_y : Integrable
          (fun y : ℝ ↦ f (m₀ - y) * (max (m₀ - (m₀ - y)) 0) ^ (p - 1)) volume :=
        hmp_sub.integrable_comp_of_integrable hL_int
      rw [← htrans]
      have hsp1 := integral_Iic_add_Ioi_vol hi_y (0 : ℝ)
      have hz1 : ∫ y in Iic (0 : ℝ), f (m₀ - y) * (max (m₀ - (m₀ - y)) 0) ^ (p - 1) = 0 := by
        refine setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ ?_
        rw [mem_Iic] at hy
        rw [show m₀ - (m₀ - y) = y by ring, max_eq_right hy,
          Real.zero_rpow (sub_pos.mpr hp1).ne', mul_zero]
      rw [hz1, zero_add] at hsp1
      rw [← hsp1]
      have h_u : Ioi (0 : ℝ) = Ioc 0 ((R - L) / 2) ∪ Ioi ((R - L) / 2) :=
        (Ioc_union_Ioi_eq_Ioi (by linarith)).symm
      rw [h_u, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
        hi_y.integrableOn hi_y.integrableOn]
      have hz2 : ∫ y in Ioi ((R - L) / 2),
          f (m₀ - y) * (max (m₀ - (m₀ - y)) 0) ^ (p - 1) = 0 := by
        refine setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ ?_
        rw [mem_Ioi] at hy
        have hout : m₀ - y ∉ Ioo L R := fun h ↦ by dsimp [m₀] at h; linarith [h.1]
        rw [hf_out _ hout, zero_mul]
      rw [hz2, add_zero, ← setIntegral_congr_set (Ioo_ae_eq_Ioc : Ioo (0 : ℝ) _ =ᵐ[volume] Ioc 0 _)]
      refine setIntegral_congr_fun measurableSet_Ioo fun y hy ↦ ?_
      rw [show m₀ - (m₀ - y) = y by ring, max_eq_left hy.1.le, mul_comm]
    have hR_eq : ∫ x, f x • (max (x - m₀) 0) ^ (p - 1) =
        ∫ y in Ioo (0 : ℝ) ((R - L) / 2), y ^ (p - 1) * f (m₀ + y) := by
      simp_rw [smul_eq_mul]
      have htrans := integral_add_left_eq_self (μ := volume)
        (fun x : ℝ ↦ f x * (max (x - m₀) 0) ^ (p - 1)) m₀
      have hi_y : Integrable (fun y : ℝ ↦ f (m₀ + y) * (max ((m₀ + y) - m₀) 0) ^ (p - 1)) volume :=
        hmp_add.integrable_comp_of_integrable hR_int
      rw [← htrans]
      have hsp1 := integral_Iic_add_Ioi_vol hi_y (0 : ℝ)
      have hz1 : ∫ y in Iic (0 : ℝ), f (m₀ + y) * (max ((m₀ + y) - m₀) 0) ^ (p - 1) = 0 := by
        refine setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ ?_
        rw [mem_Iic] at hy
        rw [add_sub_cancel_left, max_eq_right hy, Real.zero_rpow (sub_pos.mpr hp1).ne', mul_zero]
      rw [hz1, zero_add] at hsp1
      rw [← hsp1]
      have h_u : Ioi (0 : ℝ) = Ioc 0 ((R - L) / 2) ∪ Ioi ((R - L) / 2) :=
        (Ioc_union_Ioi_eq_Ioi (by linarith)).symm
      rw [h_u, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
        hi_y.integrableOn hi_y.integrableOn]
      have hz2 : ∫ y in Ioi ((R - L) / 2), f (m₀ + y) * (max ((m₀ + y) - m₀) 0) ^ (p - 1) = 0 := by
        refine setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ ?_
        rw [mem_Ioi] at hy
        have hout : m₀ + y ∉ Ioo L R := fun h ↦ by dsimp [m₀] at h; linarith [h.2]
        rw [hf_out _ hout, zero_mul]
      rw [hz2, add_zero, ← setIntegral_congr_set (Ioo_ae_eq_Ioc : Ioo (0 : ℝ) _ =ᵐ[volume] Ioc 0 _)]
      refine setIntegral_congr_fun measurableSet_Ioo fun y hy ↦ ?_
      rw [add_sub_cancel_left, max_eq_left hy.1.le, mul_comm]
    rw [hL_eq, hR_eq]
    have hiL_oo : IntegrableOn (fun y : ℝ ↦ y ^ (p - 1) * f (m₀ - y))
        (Ioo 0 ((R - L) / 2)) volume := by
      have hi_y : Integrable
          (fun y : ℝ ↦ f (m₀ - y) * (max (m₀ - (m₀ - y)) 0) ^ (p - 1)) volume :=
        hmp_sub.integrable_comp_of_integrable hL_int
      refine hi_y.integrableOn.congr_fun (fun y hy ↦ ?_) measurableSet_Ioo
      dsimp only
      rw [show m₀ - (m₀ - y) = y by ring, max_eq_left hy.1.le, mul_comm]
    have hiR_oo : IntegrableOn (fun y : ℝ ↦ y ^ (p - 1) * f (m₀ + y))
        (Ioo 0 ((R - L) / 2)) volume := by
      have hi_y : Integrable
          (fun y : ℝ ↦ f (m₀ + y) * (max ((m₀ + y) - m₀) 0) ^ (p - 1)) volume :=
        hmp_add.integrable_comp_of_integrable hR_int
      refine hi_y.integrableOn.congr_fun (fun y hy ↦ ?_) measurableSet_Ioo
      dsimp only
      rw [add_sub_cancel_left, max_eq_left hy.1.le, mul_comm]
    rw [← integral_sub hiL_oo hiR_oo]
    set η : ℝ := min (y₁ - L) (R - y₂) / 2
    have hη_pos : 0 < η := by
      dsimp [η]; exact half_pos (lt_min (sub_pos.mpr hy₁.1) (sub_pos.mpr hy₂.2))
    have hη_lt : η < (R - L) / 2 := by
      have : min (y₁ - L) (R - y₂) ≤ y₁ - L := min_le_left _ _
      dsimp [η]; linarith [hy₁.2]
    set a_sub : ℝ := (R - L) / 2 - η
    have ha_pos : 0 < a_sub := sub_pos.mpr hη_lt
    have hab_sub : Ioo a_sub ((R - L) / 2) ⊆ Ioo 0 ((R - L) / 2) :=
      fun y hy ↦ ⟨ha_pos.trans hy.1, hy.2⟩
    have hsub_pos : 0 < ∫ y in Ioo a_sub ((R - L) / 2),
        (y ^ (p - 1) * f (m₀ - y) - y ^ (p - 1) * f (m₀ + y)) := by
      rw [setIntegral_pos_iff_support_of_nonneg_ae
        (f := fun y : ℝ ↦ y ^ (p - 1) * f (m₀ - y) - y ^ (p - 1) * f (m₀ + y))
        ?_ ((hiL_oo.sub hiR_oo).mono_set hab_sub)]
      · have hsupp_eq : Function.support
            (fun y : ℝ ↦ y ^ (p - 1) * f (m₀ - y) - y ^ (p - 1) * f (m₀ + y)) ∩
            Ioo a_sub ((R - L) / 2) = Ioo a_sub ((R - L) / 2) := by
          ext y
          simp only [mem_inter_iff, Function.mem_support, and_iff_right_iff_imp]
          intro hy
          have hy0 : 0 < y := ha_pos.trans hy.1
          have h_mL_mem : m₀ - y ∈ Ioo L R := ⟨by dsimp [m₀]; linarith [hy.2],
            by dsimp [m₀]; linarith [hy0, hLR]⟩
          have h_mR_mem : m₀ + y ∈ Ioo L R := ⟨by dsimp [m₀]; linarith [hy0, hLR],
            by dsimp [m₀]; linarith [hy.2]⟩
          have h_mL_le : m₀ - y ≤ y₁ := by
            have : η ≤ (y₁ - L) / 2 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
            dsimp [m₀, a_sub] at hy ⊢; linarith [hy.1, hy₁.1]
          have h_mR_ge : y₂ ≤ m₀ + y := by
            have : η ≤ (R - y₂) / 2 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
            dsimp [m₀, a_sub] at hy ⊢; linarith [hy.1, hy₂.2]
          have h1 : f y₁ ≤ f (m₀ - y) := hanti h_mL_mem hy₁ h_mL_le
          have h2 : f (m₀ + y) ≤ f y₂ := hanti hy₂ h_mR_mem h_mR_ge
          exact (sub_pos.mpr (mul_lt_mul_of_pos_left (by linarith)
            (Real.rpow_pos_of_pos hy0 _))).ne'
        rw [hsupp_eq, Real.volume_Ioo]
        exact ENNReal.ofReal_pos.mpr (by dsimp [a_sub]; linarith)
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
        have hy0 : 0 < y := ha_pos.trans hy.1
        have h_mL_mem : m₀ - y ∈ Ioo L R := ⟨by dsimp [m₀]; linarith [hy.2],
          by dsimp [m₀]; linarith [hy0, hLR]⟩
        have h_mR_mem : m₀ + y ∈ Ioo L R := ⟨by dsimp [m₀]; linarith [hy0, hLR],
          by dsimp [m₀]; linarith [hy.2]⟩
        exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left
          (hanti h_mL_mem h_mR_mem (by linarith)) (Real.rpow_nonneg hy0.le _))
    refine lt_of_lt_of_le hsub_pos
      (setIntegral_mono_set (hiL_oo.sub hiR_oo) ?_ hab_sub.eventuallySubset)
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
    have h_mL_mem : m₀ - y ∈ Ioo L R := ⟨by dsimp [m₀]; linarith [hy.2],
      by dsimp [m₀]; linarith [hy.1, hLR]⟩
    have h_mR_mem : m₀ + y ∈ Ioo L R := ⟨by dsimp [m₀]; linarith [hy.1, hLR],
      by dsimp [m₀]; linarith [hy.2]⟩
    exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left
      (hanti h_mL_mem h_mR_mem (by linarith [hy.1])) (Real.rpow_nonneg hy.1.le _))
  -- Apply single-crossing at c = ν_p - L < R - ν_p for every p > 1
  have hboot := strictMonoOn_pMeanDomain_of_gt_threshold hm (one_mem_pMeanDomain μ)
    (lt_pMean_of_Ioi hsupp_Ioi (one_mem_pMeanDomain μ)) fun p hp1 ⟨ε, hε, hpε⟩ _ ↦ by
      have hp_dom : p ∈ pMeanDomain μ := mem_pMeanDomain_of_le hp1.le (by linarith) hpε
      have hν_mem : pMean μ p ∈ Ioo L R := pMean_mem_Ioo hsupp hp_dom
      have hloc := hloc_Ioo (pMean μ p) hν_mem
      have hsd := hasStrictDerivAt_pMean hp1 hε hpε hloc
      refine ⟨hsd.2.2.hasDerivAt.differentiableAt, ?_⟩
      have hν_mid := hν_lt_mid p hp1
      set c : ℝ := pMean μ p - L
      have hc_pos : 0 < c := sub_pos.mpr hν_mem.1
      have hc_lt : c < R - pMean μ p := by dsimp [c]; linarith
      exact (deriv_pMean_pos_of_single_crossing_relaxed hμ hfm hf_nn hp1 hε hpε hloc hc_pos
        (fun x hx ↦ hanti ⟨by dsimp [c] at hx; linarith [hx.2], by linarith [hx.1, hν_mem.2]⟩
          ⟨by linarith [hx.1, hν_mem.1], by dsimp [c] at hx; linarith [hx.2, hν_mid]⟩
          (by linarith [hx.1]))
        (fun x hx ↦ by
          have hout : pMean μ p - x ∉ Ioo L R := fun h ↦ by
            dsimp [c] at hx; linarith [h.1, mem_Ioi.mp hx]
          rw [hf_out _ hout]
          by_cases hR : pMean μ p + x ∈ Ioo L R
          · exact (hf_pos _ hR).le
          · rw [hf_out _ hR])
        ⟨c, R - pMean μ p, hc_lt, Or.inr ⟨le_rfl, fun x hx ↦ by
          have hout : pMean μ p - x ∉ Ioo L R := fun h ↦ by dsimp [c] at hx; linarith [h.1, hx.1]
          rw [hf_out _ hout]
          exact hf_pos _ ⟨by linarith [hc_pos, hx.1, hν_mem.1], by linarith [hx.2]⟩⟩⟩).2
  refine ⟨hdom_eq, isTrulyPositivelySkewed_iff.mpr
    ⟨isTrulyPositivelySkewedOnDomain_iff.mpr ⟨?_, ?_⟩,
      fun p hp ↦ lt_pMean_of_Ioi hsupp_Ioi hp⟩⟩
  · rw [hdom_eq, interior_Ici]; exact ⟨2, by norm_num⟩
  · exact hboot.2.mono fun p hp ↦ ⟨hp, (mem_pMeanDomain_iff.mp hp).1⟩

/-- Relaxed decreasing-density criterion on a half-line $(L, \infty)$: if $f$ is strictly positive
and non-increasing on $(L, \infty)$, vanishes on $(-\infty, L]$, and $\mathcal{D}_\mu$ has nonempty
interior, then $\mu$ is truly positively skewed (with boundary mode $L$). -/
theorem isTrulyPositivelySkewed_of_antitoneOn_Ioi {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {f : ℝ → ℝ} {L : ℝ}
    (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x))
    (hfm : AEMeasurable f) (hf_out : ∀ x ≤ L, f x = 0)
    (hf_pos : ∀ x > L, 0 < f x) (hanti : AntitoneOn f (Ioi L))
    (hdom_int : (interior (pMeanDomain μ)).Nonempty) :
    IsTrulyPositivelySkewed μ L := by
  have hf_nn : 0 ≤ᵐ[volume] f := ae_of_all _ fun x ↦ by
    change 0 ≤ f x
    rcases le_or_gt x L with hx | hx
    · rw [hf_out x hx]
    · exact (hf_pos x hx).le
  have hsupp_Ioi : μ (Ioi L)ᶜ = 0 := by
    rw [hμ, withDensity_apply _ measurableSet_Ioi.compl,
      lintegral_eq_zero_iff' hfm.ennreal_ofReal.restrict]
    filter_upwards [ae_restrict_mem measurableSet_Ioi.compl] with x hx
    rw [mem_compl_iff, mem_Ioi, not_lt] at hx
    simp [hf_out x hx]
  obtain ⟨m, _, hm⟩ := hasUniqueMedian_of_withDensity_pos_Ioi hμ hfm hf_out hf_pos
  have hloc_Ioi : ∀ a > L, HasLocalBoundedDensity μ a := by
    intro a ha
    set r : ℝ := (a - L) / 2
    have hr : 0 < r := by dsimp [r]; linarith
    have hmid_gt : L < (a + L) / 2 := by linarith
    refine hasLocalBoundedDensity_iff.mpr ⟨r, hr, f ((a + L) / 2), (hf_pos _ hmid_gt).le,
      fun s hs hsub ↦ ?_⟩
    rw [hμ, withDensity_apply _ hs]
    calc ∫⁻ x in s, ENNReal.ofReal (f x)
        ≤ ∫⁻ _ in s, ENNReal.ofReal (f ((a + L) / 2)) := by
          refine setLIntegral_mono' hs fun x hx ↦ ENNReal.ofReal_le_ofReal ?_
          have hball := hsub hx
          rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hball
          have hx_ge : (a + L) / 2 ≤ x := by dsimp [r] at hball; linarith [hball.1]
          exact hanti (mem_Ioi.mpr hmid_gt) (mem_Ioi.mpr (hmid_gt.trans_le hx_ge)) hx_ge
      _ = ENNReal.ofReal (f ((a + L) / 2)) * volume s := by rw [setLIntegral_const, mul_comm]
  have hboot := strictMonoOn_pMeanDomain_of_gt_threshold hm (one_mem_pMeanDomain μ)
    (lt_pMean_of_Ioi hsupp_Ioi (one_mem_pMeanDomain μ)) fun p hp1 ⟨ε, hε, hpε⟩ hνL ↦ by
      have hloc := hloc_Ioi (pMean μ p) hνL
      have hsd := hasStrictDerivAt_pMean hp1 hε hpε hloc
      refine ⟨hsd.2.2.hasDerivAt.differentiableAt, ?_⟩
      set c : ℝ := pMean μ p - L
      have hc_pos : 0 < c := sub_pos.mpr hνL
      exact (deriv_pMean_pos_of_single_crossing_relaxed hμ hfm hf_nn hp1 hε hpε hloc hc_pos
        (fun x hx ↦ hanti (mem_Ioi.mpr (by dsimp [c] at hx; linarith [hx.2]))
          (mem_Ioi.mpr (by linarith [hx.1, hνL])) (by linarith [hx.1]))
        (fun x hx ↦ by
          rw [hf_out _ (by dsimp [c] at hx; linarith [mem_Ioi.mp hx])]
          exact (hf_pos _ (by linarith [hc_pos, mem_Ioi.mp hx, hνL])).le)
        ⟨c, c + 1, by linarith, Or.inr ⟨le_rfl, fun x hx ↦ by
          rw [hf_out _ (by dsimp [c] at hx; linarith [hx.1])]
          exact hf_pos _ (by linarith [hc_pos, hx.1, hνL])⟩⟩).2
  exact isTrulyPositivelySkewed_iff.mpr
    ⟨isTrulyPositivelySkewedOnDomain_iff.mpr
      ⟨hdom_int, hboot.2.mono fun p hp ↦ ⟨hp, (mem_pMeanDomain_iff.mp hp).1⟩⟩,
      fun p hp ↦ lt_pMean_of_Ioi hsupp_Ioi hp⟩

/-- Strict decreasing-density criterion on a bounded open support $(L, R)$: if $f$ is strictly
positive and strictly decreasing on $(L, R)$ and vanishes outside $(L, R)$, then
$\mathcal{D}_\mu = [1, \infty)$ and $\mu$ is truly positively skewed (with boundary mode $L$). -/
theorem isTrulyPositivelySkewed_of_strictAntiOn_Ioo {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {f : ℝ → ℝ} {L R : ℝ} (hLR : L < R)
    (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x))
    (hfm : AEMeasurable f) (hf_out : ∀ x ∉ Ioo L R, f x = 0)
    (hf_pos : ∀ x ∈ Ioo L R, 0 < f x) (hstrict : StrictAntiOn f (Ioo L R)) :
    pMeanDomain μ = Ici 1 ∧ IsTrulyPositivelySkewed μ L := by
  set y₁ : ℝ := L + (R - L) / 3
  set y₂ : ℝ := L + 2 * (R - L) / 3
  have hy₁ : y₁ ∈ Ioo L R := ⟨by dsimp [y₁]; linarith, by dsimp [y₁]; linarith⟩
  have hy₂ : y₂ ∈ Ioo L R := ⟨by dsimp [y₂]; linarith, by dsimp [y₂]; linarith⟩
  have hy₁₂ : y₁ < y₂ := by dsimp [y₁, y₂]; linarith
  exact isTrulyPositivelySkewed_of_antitoneOn_Ioo hLR hμ hfm hf_out hf_pos hstrict.antitoneOn
    ⟨y₁, hy₁, y₂, hy₂, hy₁₂, hstrict hy₁ hy₂ hy₁₂⟩

/-- Strict decreasing-density criterion on a half-line $(L, \infty)$: if $f$ is strictly positive
and strictly decreasing on $(L, \infty)$, vanishes on $(-\infty, L]$, and $\mathcal{D}_\mu$ has
nonempty interior, then $\mu$ is truly positively skewed (with boundary mode $L$). -/
theorem isTrulyPositivelySkewed_of_strictAntiOn_Ioi {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {f : ℝ → ℝ} {L : ℝ}
    (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x))
    (hfm : AEMeasurable f) (hf_out : ∀ x ≤ L, f x = 0)
    (hf_pos : ∀ x > L, 0 < f x) (hstrict : StrictAntiOn f (Ioi L))
    (hdom_int : (interior (pMeanDomain μ)).Nonempty) :
    IsTrulyPositivelySkewed μ L :=
  isTrulyPositivelySkewed_of_antitoneOn_Ioi hμ hfm hf_out hf_pos hstrict.antitoneOn hdom_int

end Papers.arxiv_2209_11139

end

