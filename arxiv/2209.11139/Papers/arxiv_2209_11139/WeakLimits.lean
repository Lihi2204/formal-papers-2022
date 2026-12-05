module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yevgeniy Kovchegov, Alex Negrón, Clarice Pertel, and Christopher Wang,
"Extensions of True Skewness for Unimodal Distributions", arXiv:2209.11139 (v1),
https://arxiv.org/abs/2209.11139. Original paper copyright (c) 2022 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2209_11139.Defs
import Papers.arxiv_2209_11139.Properties

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Sequences

/-!
# True Skewness under Limits in Distribution

This module proves Theorem 2.15 of Kovchegov, Negrón, Pertel, and Wang
(`arXiv:2209.11139v1`): if the cumulative distribution functions $F_n$ of probability laws $\mu_n$
converge uniformly to $F$ of $\mu$ and for every $p \in \mathcal{D}_\mu$ there exists
$\varepsilon > 0$ with $\sup_n \int |x|^{p + \varepsilon}\,d\mu_n < \infty$, then:
1. For every $p \in \mathcal{D}_\mu \cap (1, \infty)$ (and $p = 1$ when $\mu$ has a unique median),
   $\nu_p(\mu_n) \to \nu_p(\mu)$ as $n \to \infty$.
2. If each $\mu_n$ is truly non-negatively skewed, then $\mu$ is truly non-negatively skewed.
3. If there exists $C > 0$ such that $\frac{d}{dp}\nu_p(\mu_n) > C$ (or equivalently
   $\nu_p(\mu_n) - \nu_{p'}(\mu_n) \ge C (p - p')$) across $\mathcal{D}_\mu$, then $\mu$ is truly
   positively skewed on $\mathcal{D}_\mu$.

## Main declarations

* `tendsto_integral_abs_sub_rpow_of_tendstoUniformly_cdf`: Equation
  `\label{weak limits 1}`, uniform CDF convergence plus uniform $(p + \varepsilon)$-moment bound
  implies $\int |x - a_n|^p\,d\mu_n \to \int |x - a|^p\,d\mu$ whenever $a_n \to a$.
* `tendsto_pMean_of_tendstoUniformly_cdf`: pointwise convergence
  $\nu_p(\mu_n) \to \nu_p(\mu)$ for $p > 1$ with uniform $(p + \varepsilon)$-moment bound.
* `tendsto_pMean_one_of_tendstoUniformly_cdf`: convergence at $p = 1$ when $\mu$
  has a unique median.
* `isTrulyNonnegativelySkewed_of_tendstoUniformly_cdf`: Theorem 2.15 part 1.
* `isTrulyPositivelySkewedOnDomain_of_tendstoUniformly_cdf`,
  `isTrulyPositivelySkewedOnDomain_of_deriv_gt_tendstoUniformly_cdf`:
  Theorem 2.15 part 2.

## Source correspondence

`SkewnessJournalARXIV.tex`:
- Section 2.3.

## Source notes

Median uniqueness for $p = 1$ in Theorem 2.15 follows the paper's standing convention; see
`Papers/arxiv_2209_11139/README.md`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2209_11139

/-! ### 1. Moment convergence under uniform CDF convergence -/

/-- Layercake tail identity for $p > 0$:
$\int |x - a|^p\,d\mu = \int_0^\infty p t^{p - 1} \mu(\{x : t < |x - a|\})\,dt$. -/
private lemma integral_abs_sub_rpow_eq_tail_integral {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {p : ℝ} (hp : 0 < p) (a : ℝ) :
    ∫ x, |x - a| ^ p ∂μ =
      ∫ t in Ioi (0 : ℝ), p * t ^ (p - 1) * μ.real {x : ℝ | t < |x - a|} := by
  have hlc := lintegral_rpow_eq_lintegral_meas_lt_mul μ
    (ae_of_all _ fun x ↦ abs_nonneg (x - a)) (by fun_prop) hp
  have hlhs : ∫ x, |x - a| ^ p ∂μ = (∫⁻ x, ENNReal.ofReal (|x - a| ^ p) ∂μ).toReal :=
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x ↦ Real.rpow_nonneg (abs_nonneg _) _)
      (by fun_prop)
  have hofReal : (∫⁻ x, ENNReal.ofReal (|x - a| ^ p) ∂μ) =
      ENNReal.ofReal p *
        ∫⁻ t in Ioi (0 : ℝ), μ {x | t < |x - a|} * ENNReal.ofReal (t ^ (p - 1)) := hlc
  have hrhs_nn : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))),
      0 ≤ p * t ^ (p - 1) * μ.real {x : ℝ | t < |x - a|} := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := ht
    exact mul_nonneg (mul_nonneg hp.le (Real.rpow_nonneg ht0.le _)) measureReal_nonneg
  rw [hlhs, hofReal, integral_eq_lintegral_of_nonneg_ae hrhs_nn
    (by
      have hm1 : Measurable (fun t : ℝ ↦ p * t ^ (p - 1)) := by fun_prop
      have hm2 : Antitone (fun t : ℝ ↦ μ.real {x : ℝ | t < |x - a|}) := fun s t hst ↦
        measureReal_mono fun x hx ↦ lt_of_le_of_lt hst hx
      exact (hm1.mul hm2.measurable).aestronglyMeasurable)]
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hp.le]
  have hmul_eq : ENNReal.ofReal p *
      (∫⁻ t in Ioi (0 : ℝ), μ {x | t < |x - a|} * ENNReal.ofReal (t ^ (p - 1))) =
      ∫⁻ t in Ioi (0 : ℝ),
        ENNReal.ofReal (p * t ^ (p - 1) * μ.real {x | t < |x - a|}) := by
    rw [← lintegral_const_mul'' _ (by
      have hm1 : Measurable (fun t : ℝ ↦ ENNReal.ofReal (t ^ (p - 1))) := by fun_prop
      have hm2 : Antitone (fun t : ℝ ↦ μ {x : ℝ | t < |x - a|}) := fun s t hst ↦
        measure_mono fun x hx ↦ lt_of_le_of_lt hst hx
      exact (hm2.measurable.mul hm1).aemeasurable)]
    refine setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    have ht0 : 0 < t := ht
    rw [ENNReal.ofReal_mul (mul_nonneg hp.le (Real.rpow_nonneg ht0.le _)),
      ENNReal.ofReal_mul hp.le, measureReal_def,
      ENNReal.ofReal_toReal (measure_ne_top μ _)]
    ring
  rw [← hmul_eq, ENNReal.toReal_mul, ENNReal.toReal_ofReal hp.le]

/-- Tail probability bound from higher moment (Markov's inequality):
for $q > 0$ and $t > 0$, $\mu(\{x : t < |x - a|\}) \le t^{-q} \int |x - a|^q\,d\mu$. -/
private lemma measureReal_abs_sub_gt_le {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {q t : ℝ} (hq : 0 < q) (ht : 0 < t) (a : ℝ)
    (hint : Integrable (fun x : ℝ ↦ |x - a| ^ q) μ) :
    μ.real {x : ℝ | t < |x - a|} ≤ t ^ (-q) * ∫ x, |x - a| ^ q ∂μ := by
  have hpos : 0 < t ^ q := Real.rpow_pos_of_pos ht q
  have h1 : t ^ q * μ.real {x : ℝ | t < |x - a|} ≤ ∫ x, |x - a| ^ q ∂μ := by
    have hc : ∫ _ in {x : ℝ | t < |x - a|}, t ^ q ∂μ =
        μ.real {x : ℝ | t < |x - a|} * t ^ q := by
      rw [setIntegral_const, smul_eq_mul]
    rw [mul_comm, ← hc]
    have hms : MeasurableSet {x : ℝ | t < |x - a|} :=
      measurableSet_lt measurable_const (by fun_prop)
    refine (setIntegral_mono_on (integrableOn_const (by simp)) hint.integrableOn hms
      fun x hx ↦ ?_).trans
      (setIntegral_le_integral hint (ae_of_all _ fun x ↦ Real.rpow_nonneg (abs_nonneg _) _))
    exact Real.rpow_le_rpow ht.le (le_of_lt hx) hq.le
  rw [Real.rpow_neg ht.le, inv_mul_eq_div, le_div_iff₀ hpos, mul_comm]
  exact h1

/-- Two-sided CDF sandwich for $\mu(\{x : t < |x - a|\})$. -/
private lemma measureReal_abs_sub_gt_bounds (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {t δ : ℝ} (ht : 0 < t) (hδ : 0 < δ) (a : ℝ) :
    1 - cdf μ (a + t) + cdf μ (a - t - δ) ≤ μ.real {x : ℝ | t < |x - a|} ∧
      μ.real {x : ℝ | t < |x - a|} ≤ 1 - cdf μ (a + t) + cdf μ (a - t) := by
  have hset : {x : ℝ | t < |x - a|} = Iio (a - t) ∪ Ioi (a + t) := by
    ext x
    simp only [Set.mem_ofPred_eq, mem_union, mem_Iio, mem_Ioi, lt_abs]
    constructor
    · rintro (h | h)
      · exact Or.inr (by linarith)
      · exact Or.inl (by linarith)
    · rintro (h | h)
      · exact Or.inr (by linarith)
      · exact Or.inl (by linarith)
  have hdisj : Disjoint (Iio (a - t)) (Ioi (a + t)) :=
    disjoint_left.mpr fun x hx1 hx2 ↦ by simp only [mem_Iio, mem_Ioi] at hx1 hx2; linarith
  rw [hset, measureReal_union hdisj measurableSet_Ioi]
  have hupper : μ.real (Ioi (a + t)) = 1 - cdf μ (a + t) := by
    have hcompl : μ.real (Iic (a + t)) + μ.real (Ioi (a + t)) = 1 := by
      rw [← measureReal_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi,
        Set.Iic_union_Ioi, probReal_univ]
    rw [cdf_eq_real]
    linarith
  rw [hupper]
  constructor
  · have hsub : Iic (a - t - δ) ⊆ Iio (a - t) := fun x hx ↦ by
      simp only [mem_Iic, mem_Iio] at hx ⊢; linarith
    have hle : μ.real (Iic (a - t - δ)) ≤ μ.real (Iio (a - t)) := measureReal_mono hsub
    have hcdf : cdf μ (a - t - δ) = μ.real (Iic (a - t - δ)) := cdf_eq_real μ (a - t - δ)
    linarith
  · have hle : μ.real (Iio (a - t)) ≤ μ.real (Iic (a - t)) :=
      measureReal_mono Iio_subset_Iic_self
    have hcdf : cdf μ (a - t) = μ.real (Iic (a - t)) := cdf_eq_real μ (a - t)
    linarith

/-- If $F_n \to F$ uniformly, $a_n \to a$, and
$\sup_n \int |x|^{p + \varepsilon}\,d\mu_n \le M$ for some $\varepsilon > 0$ and $p > 0$ with
$\int |x|^p\,d\mu < \infty$, then $\int |x - a_n|^p\,d\mu_n \to \int |x - a|^p\,d\mu$. -/
theorem tendsto_integral_abs_sub_rpow_of_tendstoUniformly_cdf
    {μs : ℕ → Measure ℝ} {μ : Measure ℝ}
    [∀ n, IsProbabilityMeasure (μs n)] [IsProbabilityMeasure μ]
    {p ε M : ℝ} (hp : 0 < p) (hε : 0 < ε)
    (hunif : TendstoUniformly (fun n x ↦ cdf (μs n) x) (fun x ↦ cdf μ x) atTop)
    (hmom_seq : ∀ n, Integrable (fun x : ℝ ↦ |x| ^ (p + ε)) (μs n) ∧
      ∫ x, |x| ^ (p + ε) ∂(μs n) ≤ M)
    {as : ℕ → ℝ} {a : ℝ} (ha : Tendsto as atTop (𝓝 a)) :
    Tendsto (fun n ↦ ∫ x, |x - as n| ^ p ∂(μs n)) atTop (𝓝 (∫ x, |x - a| ^ p ∂μ)) := by
  have hint_seq_pe : ∀ n, Integrable (fun x : ℝ ↦ |x - as n| ^ (p + ε)) (μs n) := by
    intro n
    have hdom : Integrable (fun x : ℝ ↦
        (2 : ℝ) ^ (p + ε) * (|x| ^ (p + ε) + |as n| ^ (p + ε))) (μs n) :=
      ((hmom_seq n).1.add (integrable_const _)).const_mul _
    refine hdom.mono' (by fun_prop) (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    exact abs_sub_rpow_le (by linarith) x (as n)
  obtain ⟨A, hA_pos, hA⟩ : ∃ A > 0, ∀ n, |as n| ≤ A := by
    obtain ⟨C, hC⟩ := Metric.isBounded_range_of_tendsto as ha |>.exists_pos_norm_le
    exact ⟨C, hC.1, fun n ↦ hC.2 (as n) (mem_range_self n)⟩
  set K : ℝ := (2 : ℝ) ^ (p + ε) * (max M 0 + A ^ (p + ε))
  have hK_nonneg : 0 ≤ K := by positivity
  have hseq_bound : ∀ n, ∫ x, |x - as n| ^ (p + ε) ∂(μs n) ≤ K := by
    intro n
    calc ∫ x, |x - as n| ^ (p + ε) ∂(μs n)
        ≤ ∫ x, (2 : ℝ) ^ (p + ε) * (|x| ^ (p + ε) + |as n| ^ (p + ε)) ∂(μs n) :=
          integral_mono (hint_seq_pe n)
            (((hmom_seq n).1.add (integrable_const _)).const_mul _)
            fun x ↦ abs_sub_rpow_le (by linarith) x (as n)
      _ = (2 : ℝ) ^ (p + ε) * ((∫ x, |x| ^ (p + ε) ∂(μs n)) + |as n| ^ (p + ε)) := by
          rw [integral_const_mul, integral_add (hmom_seq n).1 (integrable_const _),
            integral_const, probReal_univ, one_smul]
      _ ≤ K := by
          refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg zero_le_two _)
          have h1 := (hmom_seq n).2
          have h2 : |as n| ^ (p + ε) ≤ A ^ (p + ε) :=
            Real.rpow_le_rpow (abs_nonneg _) (hA n) (by linarith)
          linarith [le_max_left M 0]
  simp_rw [fun n ↦ integral_abs_sub_rpow_eq_tail_integral (μ := μs n) hp (as n),
    integral_abs_sub_rpow_eq_tail_integral (μ := μ) hp a]
  set dom : ℝ → ℝ := fun t ↦
    if t ≤ 1 then p * t ^ (p - 1) else p * K * t ^ (-1 - ε)
  have hdom_int : IntegrableOn dom (Ioi 0) volume := by
    have hsplit : Ioi (0 : ℝ) = Ioc (0 : ℝ) 1 ∪ Ioi (1 : ℝ) :=
      (Ioc_union_Ioi_eq_Ioi zero_le_one).symm
    rw [hsplit, integrableOn_union]
    constructor
    · have hcongr : EqOn dom (fun t ↦ p * t ^ (p - 1)) (Ioc 0 1) := fun t ht ↦ by
        simp only [dom, ite_eq_left ht.2]
      rw [integrableOn_congr_fun hcongr measurableSet_Ioc]
      exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
        (intervalIntegral.intervalIntegrable_rpow' (by linarith))).const_mul p
    · have hcongr : EqOn dom (fun t ↦ p * K * t ^ (-1 - ε)) (Ioi 1) := fun t ht ↦ by
        simp only [dom, ite_eq_right (not_le.mpr ht)]
      rw [integrableOn_congr_fun hcongr measurableSet_Ioi]
      exact (integrableOn_Ioi_rpow_of_lt (by linarith : -1 - ε < -1) zero_lt_one).const_mul (p * K)
  refine tendsto_integral_of_dominated_convergence dom ?_ hdom_int.integrable ?_ ?_
  · intro n
    have hm1 : Measurable (fun t : ℝ ↦ p * t ^ (p - 1)) := by fun_prop
    have hm2 : Antitone (fun t : ℝ ↦ (μs n).real {x : ℝ | t < |x - as n|}) := fun s t hst ↦
      measureReal_mono fun x hx ↦ lt_of_le_of_lt hst hx
    exact (hm1.mul hm2.measurable).aestronglyMeasurable
  · intro n
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := ht
    have hnn : 0 ≤ p * t ^ (p - 1) * (μs n).real {x : ℝ | t < |x - as n|} :=
      mul_nonneg (mul_nonneg hp.le (Real.rpow_nonneg ht0.le _)) measureReal_nonneg
    rw [Real.norm_of_nonneg hnn]
    by_cases ht1 : t ≤ 1
    · simp only [dom, ite_eq_left ht1]
      have hle1 : (μs n).real {x : ℝ | t < |x - as n|} ≤ 1 := by
        calc (μs n).real {x : ℝ | t < |x - as n|}
            ≤ (μs n).real univ := measureReal_mono (subset_univ _)
          _ = 1 := probReal_univ
      exact mul_le_of_le_one_right (mul_nonneg hp.le (Real.rpow_nonneg ht0.le _)) hle1
    · simp only [dom, ite_eq_right ht1]
      push Not at ht1
      have hmarkov : (μs n).real {x : ℝ | t < |x - as n|} ≤ t ^ (-(p + ε)) * K :=
        (measureReal_abs_sub_gt_le (by linarith : 0 < p + ε) ht0 (as n) (hint_seq_pe n)).trans
          (mul_le_mul_of_nonneg_left (hseq_bound n) (Real.rpow_nonneg ht0.le _))
      calc p * t ^ (p - 1) * (μs n).real {x : ℝ | t < |x - as n|}
          ≤ p * t ^ (p - 1) * (t ^ (-(p + ε)) * K) :=
            mul_le_mul_of_nonneg_left hmarkov (mul_nonneg hp.le (Real.rpow_nonneg ht0.le _))
        _ = p * K * (t ^ (p - 1) * t ^ (-(p + ε))) := by ring
        _ = p * K * t ^ (-1 - ε) := by
            rw [← Real.rpow_add ht0, show p - 1 + -(p + ε) = -1 - ε by ring]
  · have hcountable_disc : ({x : ℝ | ¬ ContinuousAt (cdf μ) x}).Countable :=
      (monotone_cdf μ).countable_not_continuousAt
    have hbad1 : ({t : ℝ | ¬ ContinuousAt (cdf μ) (a + t)}).Countable :=
      hcountable_disc.preimage (add_right_injective a)
    have hbad2 : ({t : ℝ | ¬ ContinuousAt (cdf μ) (a - t)}).Countable :=
      hcountable_disc.preimage (fun x y hxy ↦ by linarith)
    have hae_cont : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))),
        ContinuousAt (cdf μ) (a + t) ∧ ContinuousAt (cdf μ) (a - t) := by
      refine ae_restrict_of_ae ?_
      rw [ae_iff]
      have hsub : {t : ℝ | ¬(ContinuousAt (cdf μ) (a + t) ∧ ContinuousAt (cdf μ) (a - t))} ⊆
          {t : ℝ | ¬ ContinuousAt (cdf μ) (a + t)} ∪ {t : ℝ | ¬ ContinuousAt (cdf μ) (a - t)} := by
        intro t ht
        simp only [Set.mem_ofPred_eq, mem_union, not_and_or] at ht ⊢
        exact ht
      exact measure_mono_null hsub ((hbad1.union hbad2).measure_zero volume)
    filter_upwards [ae_restrict_mem measurableSet_Ioi, hae_cont] with t ht ⟨hc_plus, hc_minus⟩
    have ht0 : 0 < t := ht
    refine Tendsto.const_mul (p * t ^ (p - 1)) ?_
    have hlim_val : μ.real {x : ℝ | t < |x - a|} = 1 - cdf μ (a + t) + cdf μ (a - t) := by
      refine le_antisymm (measureReal_abs_sub_gt_bounds μ ht0 zero_lt_one a).2 ?_
      by_contra hlt
      push Not at hlt
      set η := (1 - cdf μ (a + t) + cdf μ (a - t)) - μ.real {x : ℝ | t < |x - a|}
      have hη : 0 < η := sub_pos.mpr hlt
      rw [Metric.continuousAt_iff] at hc_minus
      obtain ⟨δ₀, hδ₀, hcont_δ⟩ := hc_minus η hη
      set δ := δ₀ / 2
      have hδ : 0 < δ := half_pos hδ₀
      have hdist : dist (a - t - δ) (a - t) < δ₀ := by
        rw [Real.dist_eq, show (a - t - δ) - (a - t) = -δ by ring, abs_neg, abs_of_pos hδ]
        exact half_lt_self hδ₀
      have hc_close := hcont_δ hdist
      rw [Real.dist_eq] at hc_close
      have hlb := (measureReal_abs_sub_gt_bounds μ ht0 hδ a).1
      linarith [(abs_lt.mp hc_close).1]
    rw [hlim_val, Metric.tendsto_atTop]
    intro η hη
    rw [Metric.continuousAt_iff] at hc_plus hc_minus
    obtain ⟨δ₁, hδ₁, hcp⟩ := hc_plus (η / 4) (by linarith)
    obtain ⟨δ₂, hδ₂, hcm⟩ := hc_minus (η / 4) (by linarith)
    set δ := min (δ₁ / 2) (δ₂ / 2)
    have hδ : 0 < δ := lt_min (half_pos hδ₁) (half_pos hδ₂)
    rw [Metric.tendstoUniformly_iff] at hunif
    have hev_u := hunif (η / 4) (by linarith)
    have hev_a := (Metric.tendsto_nhds.mp ha) (min (δ / 2) (t / 2))
      (lt_min (half_pos hδ) (half_pos ht0))
    have hev := hev_u.and hev_a
    rw [eventually_atTop] at hev
    obtain ⟨N, hN⟩ := hev
    refine ⟨N, fun n hn ↦ ?_⟩
    obtain ⟨hu_n, ha_n⟩ := hN n hn
    rw [Real.dist_eq] at ha_n ⊢
    have ha_lt_δ : |as n - a| < δ / 2 := lt_of_lt_of_le ha_n (min_le_left _ _)
    have hbds := measureReal_abs_sub_gt_bounds (μs n) ht0 (half_pos hδ) (as n)
    have h_unif_1 : |cdf (μs n) (as n + t) - cdf μ (as n + t)| < η / 4 := by
      have := hu_n (as n + t)
      rwa [Real.dist_eq, abs_sub_comm] at this
    have h_cont_1 : |cdf μ (as n + t) - cdf μ (a + t)| < η / 4 := by
      refine hcp ?_
      rw [Real.dist_eq, show (as n + t) - (a + t) = as n - a by ring]
      exact lt_of_lt_of_le ha_lt_δ (le_trans (by linarith : δ / 2 ≤ δ)
        (le_trans (min_le_left _ _) (by linarith)))
    have h_unif_2 : |cdf (μs n) (as n - t) - cdf μ (as n - t)| < η / 4 := by
      have := hu_n (as n - t)
      rwa [Real.dist_eq, abs_sub_comm] at this
    have h_cont_2 : |cdf μ (as n - t) - cdf μ (a - t)| < η / 4 := by
      refine hcm ?_
      rw [Real.dist_eq, show (as n - t) - (a - t) = as n - a by ring]
      exact lt_of_lt_of_le ha_lt_δ (le_trans (by linarith : δ / 2 ≤ δ)
        (le_trans (min_le_right _ _) (by linarith)))
    have h_unif_3 : |cdf (μs n) (as n - t - δ / 2) - cdf μ (as n - t - δ / 2)| < η / 4 := by
      have := hu_n (as n - t - δ / 2)
      rwa [Real.dist_eq, abs_sub_comm] at this
    have h_cont_3 : |cdf μ (as n - t - δ / 2) - cdf μ (a - t)| < η / 4 := by
      refine hcm ?_
      rw [Real.dist_eq, show (as n - t - δ / 2) - (a - t) = (as n - a) - δ / 2 by ring]
      have h1 : |(as n - a) - δ / 2| < δ := by
        rw [abs_lt] at ha_lt_δ ⊢
        constructor <;> linarith
      exact lt_of_lt_of_le h1 (le_trans (min_le_right _ _) (by linarith))
    rw [abs_lt] at h_unif_1 h_cont_1 h_unif_2 h_cont_2 h_unif_3 h_cont_3 ⊢
    constructor <;> linarith [hbds.1, hbds.2]

/-! ### 2. Convergence of $p$-means and preservation of true skewness -/

/-- Pointwise convergence $\nu_p(\mu_n) \to \nu_p(\mu)$ for $p > 1$ under uniform CDF convergence
and a uniform $(p + \varepsilon)$-moment bound. -/
theorem tendsto_pMean_of_tendstoUniformly_cdf
    {μs : ℕ → Measure ℝ} {μ : Measure ℝ}
    [∀ n, IsProbabilityMeasure (μs n)] [IsProbabilityMeasure μ]
    {p ε M : ℝ} (hp1 : 1 < p) (hε : 0 < ε)
    (hunif : TendstoUniformly (fun n x ↦ cdf (μs n) x) (fun x ↦ cdf μ x) atTop)
    (hmom_seq : ∀ n, Integrable (fun x : ℝ ↦ |x| ^ (p + ε)) (μs n) ∧
      ∫ x, |x| ^ (p + ε) ∂(μs n) ≤ M)
    (hmom_lim : Integrable (fun x : ℝ ↦ |x| ^ p) μ) :
    Tendsto (fun n ↦ pMean (μs n) p) atTop (𝓝 (pMean μ p)) := by
  have hp_pos : 0 < p := lt_trans zero_lt_one hp1
  set f_n : ℕ → ℝ → ℝ := fun n a ↦ ∫ x, |x - a| ^ p ∂(μs n)
  set f : ℝ → ℝ := fun a ↦ ∫ x, |x - a| ^ p ∂μ
  set ν := pMean μ p
  have hmin_lim := pMean_isUniqueMin_rpow hp1 hmom_lim
  have hmom_n_p : ∀ n, Integrable (fun x : ℝ ↦ |x| ^ p) (μs n) := by
    intro n
    have hdom : Integrable (fun x : ℝ ↦ (1 : ℝ) + |x| ^ (p + ε)) (μs n) :=
      (integrable_const 1).add (hmom_seq n).1
    refine hdom.mono' (by fun_prop) (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    rcases le_or_gt |x| 1 with hle | hgt
    · have h1 : |x| ^ p ≤ 1 := by
        rcases eq_or_lt_of_le (abs_nonneg x) with h0 | hpos
        · rw [← h0, Real.zero_rpow hp_pos.ne']; exact zero_le_one
        · exact Real.rpow_le_one hpos.le hle hp_pos.le
      linarith [Real.rpow_nonneg (abs_nonneg x) (p + ε)]
    · linarith [Real.rpow_le_rpow_of_exponent_le hgt.le (by linarith : p ≤ p + ε)]
  have hf_pt : ∀ a : ℝ, Tendsto (fun n ↦ f_n n a) atTop (𝓝 (f a)) := fun a ↦
    tendsto_integral_abs_sub_rpow_of_tendstoUniformly_cdf hp_pos hε hunif hmom_seq
      tendsto_const_nhds
  rw [Metric.tendsto_atTop]
  intro η hη
  set a_L : ℝ := ν - η / 2
  set a_R : ℝ := ν + η / 2
  have hlt_L : f ν < f a_L := hmin_lim.2 a_L (by dsimp [a_L]; linarith)
  have hlt_R : f ν < f a_R := hmin_lim.2 a_R (by dsimp [a_R]; linarith)
  set δ : ℝ := min (f a_L - f ν) (f a_R - f ν) / 2
  have hδ : 0 < δ := half_pos (lt_min (sub_pos.mpr hlt_L) (sub_pos.mpr hlt_R))
  have hev_ν : ∀ᶠ n in atTop, f_n n ν < f ν + δ :=
    (hf_pt ν).eventually (Iio_mem_nhds (by linarith))
  have hev_L : ∀ᶠ n in atTop, f a_L - δ < f_n n a_L :=
    (hf_pt a_L).eventually (Ioi_mem_nhds (by linarith))
  have hev_R : ∀ᶠ n in atTop, f a_R - δ < f_n n a_R :=
    (hf_pt a_R).eventually (Ioi_mem_nhds (by linarith))
  have hev := (hev_ν.and hev_L).and hev_R
  rw [eventually_atTop] at hev
  obtain ⟨N, hN⟩ := hev
  refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨⟨hν_n, hL_n⟩, hR_n⟩ := hN n hn
  have hfn_lt_L : f_n n ν < f_n n a_L := by
    have : 2 * δ ≤ f a_L - f ν := by
      dsimp [δ]; linarith [min_le_left (f a_L - f ν) (f a_R - f ν)]
    linarith
  have hfn_lt_R : f_n n ν < f_n n a_R := by
    have : 2 * δ ≤ f a_R - f ν := by
      dsimp [δ]; linarith [min_le_right (f a_L - f ν) (f a_R - f ν)]
    linarith
  have hconv_fn : ∀ u v α β : ℝ, 0 ≤ α → 0 ≤ β → α + β = 1 →
      f_n n (α * u + β * v) ≤ α * f_n n u + β * f_n n v := by
    intro u v α β hα hβ hαβ
    dsimp [f_n]
    have hu_int : Integrable (fun x : ℝ ↦ |x - u| ^ p) (μs n) := by
      have hdom : Integrable (fun x : ℝ ↦ (2 : ℝ) ^ p * (|x| ^ p + |u| ^ p)) (μs n) :=
        ((hmom_n_p n).add (integrable_const _)).const_mul _
      refine hdom.mono' (by fun_prop) (ae_of_all _ fun x ↦ ?_)
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
      exact abs_sub_rpow_le hp_pos.le x u
    have hv_int : Integrable (fun x : ℝ ↦ |x - v| ^ p) (μs n) := by
      have hdom : Integrable (fun x : ℝ ↦ (2 : ℝ) ^ p * (|x| ^ p + |v| ^ p)) (μs n) :=
        ((hmom_n_p n).add (integrable_const _)).const_mul _
      refine hdom.mono' (by fun_prop) (ae_of_all _ fun x ↦ ?_)
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
      exact abs_sub_rpow_le hp_pos.le x v
    have hw_int : Integrable (fun x : ℝ ↦ |x - (α * u + β * v)| ^ p) (μs n) := by
      have hdom : Integrable (fun x : ℝ ↦
          (2 : ℝ) ^ p * (|x| ^ p + |α * u + β * v| ^ p)) (μs n) :=
        ((hmom_n_p n).add (integrable_const _)).const_mul _
      refine hdom.mono' (by fun_prop) (ae_of_all _ fun x ↦ ?_)
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
      exact abs_sub_rpow_le hp_pos.le x (α * u + β * v)
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add (hu_int.const_mul α) (hv_int.const_mul β)]
    refine integral_mono hw_int ((hu_int.const_mul α).add (hv_int.const_mul β)) fun x ↦ ?_
    have htri : |x - (α * u + β * v)| ≤ α * |x - u| + β * |x - v| := by
      have hx : x - (α * u + β * v) = α * (x - u) + β * (x - v) := by
        linear_combination x * hαβ.symm
      rw [hx]
      calc |α * (x - u) + β * (x - v)|
          ≤ |α * (x - u)| + |β * (x - v)| := abs_add_le _ _
        _ = α * |x - u| + β * |x - v| := by
          rw [abs_mul, abs_mul, abs_of_nonneg hα, abs_of_nonneg hβ]
    calc |x - (α * u + β * v)| ^ p
        ≤ (α * |x - u| + β * |x - v|) ^ p :=
          Real.rpow_le_rpow (abs_nonneg _) htri hp_pos.le
      _ ≤ α * |x - u| ^ p + β * |x - v| ^ p :=
          (convexOn_rpow hp1.le).2 (abs_nonneg _) (abs_nonneg _) hα hβ hαβ
  have hmin_n := (pMean_isUniqueMin_rpow hp1 (hmom_n_p n)).1
  have hgt_L : a_L < pMean (μs n) p := by
    by_contra hle
    push Not at hle
    have hL_lt_ν : a_L < ν := by dsimp [a_L]; linarith
    have h_lt : pMean (μs n) p < ν := lt_of_le_of_lt hle hL_lt_ν
    set θ : ℝ := (ν - a_L) / (ν - pMean (μs n) p)
    have hθ0 : 0 ≤ θ := div_nonneg (by linarith) (by linarith)
    have hθ1 : θ ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    have hcomb : θ * pMean (μs n) p + (1 - θ) * ν = a_L := by
      dsimp [θ]
      field_simp [sub_ne_zero.mpr h_lt.ne']
      ring
    have hcv := hconv_fn (pMean (μs n) p) ν θ (1 - θ) hθ0 (sub_nonneg.mpr hθ1) (by ring)
    rw [hcomb] at hcv
    have hmin_le : f_n n (pMean (μs n) p) ≤ f_n n ν := hmin_n ν
    nlinarith
  have hlt_R_n : pMean (μs n) p < a_R := by
    by_contra hge
    push Not at hge
    have hν_lt_R : ν < a_R := by dsimp [a_R]; linarith
    have h_gt : ν < pMean (μs n) p := lt_of_lt_of_le hν_lt_R hge
    set θ : ℝ := (a_R - ν) / (pMean (μs n) p - ν)
    have hθ0 : 0 ≤ θ := div_nonneg (by linarith) (by linarith)
    have hθ1 : θ ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    have hcomb : (1 - θ) * ν + θ * pMean (μs n) p = a_R := by
      dsimp [θ]
      field_simp [sub_ne_zero.mpr h_gt.ne']
      ring
    have hcv := hconv_fn ν (pMean (μs n) p) (1 - θ) θ (sub_nonneg.mpr hθ1) hθ0 (by ring)
    rw [hcomb] at hcv
    have hmin_le : f_n n (pMean (μs n) p) ≤ f_n n ν := hmin_n ν
    nlinarith
  rw [Real.dist_eq, abs_lt]
  dsimp [a_L, a_R, ν] at hgt_L hlt_R_n
  constructor <;> linarith

/-- Convergence of medians $\nu_1(\mu_n) \to \nu_1(\mu)$ under uniform CDF convergence when $\mu$
has a unique median. -/
theorem tendsto_pMean_one_of_tendstoUniformly_cdf
    {μs : ℕ → Measure ℝ} {μ : Measure ℝ}
    {m : ℝ} (hm : HasUniqueMedian μ m)
    (hunif : TendstoUniformly (fun n x ↦ cdf (μs n) x) (fun x ↦ cdf μ x) atTop) :
    Tendsto (fun n ↦ pMean (μs n) 1) atTop (𝓝 (pMean μ 1)) := by
  rw [pMean_one_eq_of_hasUniqueMedian hm]
  rw [hasUniqueMedian_iff] at hm
  simp_rw [pMean_one]
  rw [Metric.tendsto_atTop]
  intro ε hε
  have h1 : cdf μ (m - ε / 2) < 1 / 2 := hm.2.1 (m - ε / 2) (by linarith)
  have h2 : 1 / 2 < cdf μ (m + ε / 2) := hm.2.2 (m + ε / 2) (by linarith)
  set δ := min (1 / 2 - cdf μ (m - ε / 2)) (cdf μ (m + ε / 2) - 1 / 2) / 2
  have hδ : 0 < δ := half_pos (lt_min (sub_pos.mpr h1) (sub_pos.mpr h2))
  rw [Metric.tendstoUniformly_iff] at hunif
  have hev := hunif δ hδ
  rw [eventually_atTop] at hev
  obtain ⟨N, hN⟩ := hev
  refine ⟨N, fun n hn ↦ ?_⟩
  have hL : cdf (μs n) (m - ε / 2) < 1 / 2 := by
    have := hN n hn (m - ε / 2)
    rw [Real.dist_eq, abs_lt] at this
    have hd : 2 * δ ≤ 1 / 2 - cdf μ (m - ε / 2) := by
      dsimp [δ]; linarith [min_le_left (1 / 2 - cdf μ (m - ε / 2)) (cdf μ (m + ε / 2) - 1 / 2)]
    linarith
  have hR : 1 / 2 ≤ cdf (μs n) (m + ε / 2) := by
    have := hN n hn (m + ε / 2)
    rw [Real.dist_eq, abs_lt] at this
    have hd : 2 * δ ≤ cdf μ (m + ε / 2) - 1 / 2 := by
      dsimp [δ]; linarith [min_le_right (1 / 2 - cdf μ (m - ε / 2)) (cdf μ (m + ε / 2) - 1 / 2)]
    linarith
  have hu1 : (0 : ℝ) < 1 / 2 := by norm_num
  have hu2 : (1 / 2 : ℝ) < 1 := by norm_num
  have hq_gt : m - ε / 2 < (μs n).quantile (1 / 2) := by
    rwa [Measure.lt_quantile_iff _ hu1 hu2]
  have hq_le : (μs n).quantile (1 / 2) ≤ m + ε / 2 := by
    rwa [Measure.quantile_le_iff _ hu1 hu2]
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- Helper: if $\sup_n \int |x|^{p + \varepsilon}\,d\mu_n \le M$ and $F_n \to F$ uniformly, then
$\int |x|^p\,d\mu < \infty$. -/
private lemma integrable_rpow_of_tendstoUniformly_cdf
    {μs : ℕ → Measure ℝ} {μ : Measure ℝ}
    [∀ n, IsProbabilityMeasure (μs n)] [IsProbabilityMeasure μ]
    {p ε M : ℝ} (hp : 0 < p) (hε : 0 < ε)
    (hunif : TendstoUniformly (fun n x ↦ cdf (μs n) x) (fun x ↦ cdf μ x) atTop)
    (hmom_seq : ∀ n, Integrable (fun x : ℝ ↦ |x| ^ (p + ε)) (μs n) ∧
      ∫ x, |x| ^ (p + ε) ∂(μs n) ≤ M) :
    Integrable (fun x : ℝ ↦ |x| ^ p) μ := by
  set C : ℝ := max M 0
  have hC : 0 ≤ C := le_max_right M 0
  have htail_bound : ∀ t > 0, μ.real {x : ℝ | t < |x|} ≤ (t / 2) ^ (-(p + ε)) * C := by
    intro t ht
    have h1 : μ.real {x : ℝ | t < |x|} ≤ 1 - cdf μ t + cdf μ (-t) := by
      simpa using (measureReal_abs_sub_gt_bounds μ ht zero_lt_one 0).2
    have hmono1 : cdf μ (t / 2) ≤ cdf μ t := monotone_cdf μ (by linarith)
    have hmono2 : cdf μ (-t) ≤ cdf μ (-(3 * t / 4)) := monotone_cdf μ (by linarith)
    have h2 : 1 - cdf μ t + cdf μ (-t) ≤ 1 - cdf μ (t / 2) + cdf μ (-(3 * t / 4)) := by linarith
    have hlim_n : Tendsto (fun n ↦ 1 - cdf (μs n) (t / 2) + cdf (μs n) (-(3 * t / 4)))
        atTop (𝓝 (1 - cdf μ (t / 2) + cdf μ (-(3 * t / 4)))) := by
      have hp1 : Tendsto (fun n ↦ cdf (μs n) (t / 2)) atTop (𝓝 (cdf μ (t / 2))) :=
        hunif.tendsto_at (t / 2)
      have hp2 : Tendsto (fun n ↦ cdf (μs n) (-(3 * t / 4))) atTop (𝓝 (cdf μ (-(3 * t / 4)))) :=
        hunif.tendsto_at (-(3 * t / 4))
      exact (tendsto_const_nhds.sub hp1).add hp2
    have hle_n : ∀ n, 1 - cdf (μs n) (t / 2) + cdf (μs n) (-(3 * t / 4)) ≤
        (t / 2) ^ (-(p + ε)) * C := by
      intro n
      have hb := (measureReal_abs_sub_gt_bounds (μs n) (half_pos ht) (by linarith : 0 < t / 4) 0).1
      have harg : (0 : ℝ) - t / 2 - t / 4 = -(3 * t / 4) := by ring
      rw [zero_add, harg] at hb
      have hsub0 : {x : ℝ | t / 2 < |x - 0|} = {x : ℝ | t / 2 < |x|} := by simp
      rw [hsub0] at hb
      have hmk := measureReal_abs_sub_gt_le (by linarith : 0 < p + ε) (half_pos ht) 0
        (by simpa using (hmom_seq n).1)
      simp only [sub_zero] at hmk
      have hmn : ∫ x, |x| ^ (p + ε) ∂(μs n) ≤ C := (hmom_seq n).2.trans (le_max_left M 0)
      exact hb.trans (hmk.trans (mul_le_mul_of_nonneg_left hmn
        (Real.rpow_nonneg (half_pos ht).le _)))
    exact (h1.trans h2).trans (le_of_tendsto' hlim_n hle_n)
  refine ⟨by fun_prop, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun x ↦ Real.rpow_nonneg (abs_nonneg _) _)]
  have hlc := lintegral_rpow_eq_lintegral_meas_lt_mul μ
    (ae_of_all _ fun x ↦ abs_nonneg x) (by fun_prop) hp
  rw [hlc]
  refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
  set dom : ℝ → ℝ := fun t ↦
    if t ≤ 1 then t ^ (p - 1) else (2 : ℝ) ^ (p + ε) * C * t ^ (-1 - ε)
  have hdom_int : IntegrableOn dom (Ioi 0) volume := by
    have hsplit : Ioi (0 : ℝ) = Ioc (0 : ℝ) 1 ∪ Ioi (1 : ℝ) :=
      (Ioc_union_Ioi_eq_Ioi zero_le_one).symm
    rw [hsplit, integrableOn_union]
    constructor
    · have hcongr : EqOn dom (fun t ↦ t ^ (p - 1)) (Ioc 0 1) := fun t ht ↦ by
        simp only [dom, ite_eq_left ht.2]
      rw [integrableOn_congr_fun hcongr measurableSet_Ioc]
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
        (intervalIntegral.intervalIntegrable_rpow' (by linarith))
    · have hcongr : EqOn dom (fun t ↦ (2 : ℝ) ^ (p + ε) * C * t ^ (-1 - ε)) (Ioi 1) :=
        fun t ht ↦ by simp only [dom, ite_eq_right (not_le.mpr ht)]
      rw [integrableOn_congr_fun hcongr measurableSet_Ioi]
      exact (integrableOn_Ioi_rpow_of_lt (by linarith : -1 - ε < -1) zero_lt_one).const_mul _
  refine lt_of_le_of_lt (lintegral_mono_ae ?_)
    ((hasFiniteIntegral_iff_ofReal ?_).mp hdom_int.integrable.hasFiniteIntegral)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := ht
    have hmeas_eq : μ {x : ℝ | t < |x|} = ENNReal.ofReal (μ.real {x : ℝ | t < |x|}) := by
      rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top μ _)]
    rw [hmeas_eq, ← ENNReal.ofReal_mul measureReal_nonneg]
    refine ENNReal.ofReal_le_ofReal ?_
    by_cases ht1 : t ≤ 1
    · simp only [dom, ite_eq_left ht1]
      have hle1 : μ.real {x : ℝ | t < |x|} ≤ 1 := by
        calc μ.real {x : ℝ | t < |x|}
            ≤ μ.real univ := measureReal_mono (subset_univ _)
          _ = 1 := probReal_univ
      exact mul_le_of_le_one_left (Real.rpow_nonneg ht0.le _) hle1
    · simp only [dom, ite_eq_right ht1]
      push Not at ht1
      have htb := htail_bound t ht0
      calc μ.real {x : ℝ | t < |x|} * t ^ (p - 1)
          ≤ ((t / 2) ^ (-(p + ε)) * C) * t ^ (p - 1) :=
            mul_le_mul_of_nonneg_right htb (Real.rpow_nonneg ht0.le _)
        _ = (2 : ℝ) ^ (p + ε) * C * (t ^ (-(p + ε)) * t ^ (p - 1)) := by
            have hdiv : (t / 2) ^ (-(p + ε)) = t ^ (-(p + ε)) * (2 : ℝ) ^ (p + ε) := by
              rw [div_eq_mul_inv, Real.mul_rpow ht0.le (by norm_num),
                Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two, neg_neg]
            rw [hdiv]; ring
        _ = (2 : ℝ) ^ (p + ε) * C * t ^ (-1 - ε) := by
            rw [← Real.rpow_add ht0, show -(p + ε) + (p - 1) = -1 - ε by ring]
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := ht
    by_cases ht1 : t ≤ 1
    · simp only [dom, ite_eq_left ht1]; exact Real.rpow_nonneg ht0.le _
    · simp only [dom, ite_eq_right ht1]; positivity

/-- Suppose $F_n \to F$ uniformly, $\mu$ has
unique median $m$, and for every $p \in \mathcal{D}_\mu$ there exist $\varepsilon > 0$ and $M$
with $\sup_n \int |x|^{p + \varepsilon}\,d\mu_n \le M$. If each $\mu_n$ is truly non-negatively
skewed, then $\mu$ is truly non-negatively skewed. -/
theorem isTrulyNonnegativelySkewed_of_tendstoUniformly_cdf
    {μs : ℕ → Measure ℝ} {μ : Measure ℝ}
    [∀ n, IsProbabilityMeasure (μs n)] [IsProbabilityMeasure μ]
    {m : ℝ} (hm : HasUniqueMedian μ m)
    (hunif : TendstoUniformly (fun n x ↦ cdf (μs n) x) (fun x ↦ cdf μ x) atTop)
    (hmom : ∀ p ∈ pMeanDomain μ, ∃ ε > 0, ∃ M : ℝ, ∀ n,
      Integrable (fun x : ℝ ↦ |x| ^ (p + ε)) (μs n) ∧ ∫ x, |x| ^ (p + ε) ∂(μs n) ≤ M)
    (hskew : ∀ n, IsTrulyNonnegativelySkewed (μs n)) :
    IsTrulyNonnegativelySkewed μ := by
  have hconv : ∀ p ∈ pMeanDomain μ, Tendsto (fun n ↦ pMean (μs n) p) atTop (𝓝 (pMean μ p)) := by
    intro p hp
    have hp1_le := (mem_pMeanDomain_iff.mp hp).1
    rcases eq_or_lt_of_le hp1_le with rfl | hp1
    · exact tendsto_pMean_one_of_tendstoUniformly_cdf hm hunif
    · obtain ⟨ε, hε, M, hM⟩ := hmom p hp
      have hlim_p : Integrable (fun x : ℝ ↦ |x| ^ p) μ :=
        integrable_rpow_of_tendstoUniformly_cdf (lt_trans zero_lt_one hp1) hε hunif hM
      exact tendsto_pMean_of_tendstoUniformly_cdf hp1 hε hunif hM hlim_p
  rw [isTrulyNonnegativelySkewed_iff]
  intro p hp q hq hpq
  obtain ⟨ε, hε, M, hM⟩ := hmom q hq
  have hp1_le := (mem_pMeanDomain_iff.mp hp).1
  have hq1_le := (mem_pMeanDomain_iff.mp hq).1
  have hq_dom_n : ∀ n, q ∈ pMeanDomain (μs n) := by
    intro n
    refine mem_pMeanDomain_of_le hq1_le (by linarith : q ≤ q + ε + 1) ?_
    rw [mem_pMeanDomain_iff]
    refine ⟨by linarith, ?_⟩
    simpa only [add_sub_cancel_right] using (hM n).1
  have hp_dom_n : ∀ n, p ∈ pMeanDomain (μs n) := fun n ↦
    mem_pMeanDomain_of_le hp1_le hpq (hq_dom_n n)
  exact le_of_tendsto_of_tendsto (hconv p hp) (hconv q hq)
    (Eventually.of_forall fun n ↦
      (isTrulyNonnegativelySkewed_iff.mp (hskew n)) (hp_dom_n n) (hq_dom_n n) hpq)

/-- Under uniform convergence $F_n \to F$, unique median $m$ of $\mu$, nonempty interior of
$\mathcal{D}_\mu$, and uniform $(p + \varepsilon)$-moment bounds for $p \in \mathcal{D}_\mu$, if
there exists $C > 0$ such that $\nu_q(\mu_n) - \nu_p(\mu_n) \ge C (q - p)$ for all $n$ and all
$p < q$ in $\mathcal{D}_\mu$, then $\mu$ is truly positively skewed on $\mathcal{D}_\mu$. -/
theorem isTrulyPositivelySkewedOnDomain_of_tendstoUniformly_cdf
    {μs : ℕ → Measure ℝ} {μ : Measure ℝ}
    [∀ n, IsProbabilityMeasure (μs n)] [IsProbabilityMeasure μ]
    {m C : ℝ} (hm : HasUniqueMedian μ m) (hint_dom : (interior (pMeanDomain μ)).Nonempty)
    (hunif : TendstoUniformly (fun n x ↦ cdf (μs n) x) (fun x ↦ cdf μ x) atTop)
    (hmom : ∀ p ∈ pMeanDomain μ, ∃ ε > 0, ∃ M : ℝ, ∀ n,
      Integrable (fun x : ℝ ↦ |x| ^ (p + ε)) (μs n) ∧ ∫ x, |x| ^ (p + ε) ∂(μs n) ≤ M)
    (hC : 0 < C)
    (hgrowth : ∀ n, ∀ p ∈ pMeanDomain μ, ∀ q ∈ pMeanDomain μ, p < q →
      C * (q - p) ≤ pMean (μs n) q - pMean (μs n) p) :
    IsTrulyPositivelySkewedOnDomain μ := by
  have hconv : ∀ p ∈ pMeanDomain μ, Tendsto (fun n ↦ pMean (μs n) p) atTop (𝓝 (pMean μ p)) := by
    intro p hp
    have hp1_le := (mem_pMeanDomain_iff.mp hp).1
    rcases eq_or_lt_of_le hp1_le with rfl | hp1
    · exact tendsto_pMean_one_of_tendstoUniformly_cdf hm hunif
    · obtain ⟨ε, hε, M, hM⟩ := hmom p hp
      have hlim_p : Integrable (fun x : ℝ ↦ |x| ^ p) μ :=
        integrable_rpow_of_tendstoUniformly_cdf (lt_trans zero_lt_one hp1) hε hunif hM
      exact tendsto_pMean_of_tendstoUniformly_cdf hp1 hε hunif hM hlim_p
  rw [isTrulyPositivelySkewedOnDomain_iff]
  refine ⟨hint_dom, fun p hp q hq hpq ↦ ?_⟩
  have hlim_diff : Tendsto (fun n ↦ pMean (μs n) q - pMean (μs n) p) atTop
      (𝓝 (pMean μ q - pMean μ p)) :=
    (hconv q hq).sub (hconv p hp)
  have hle : C * (q - p) ≤ pMean μ q - pMean μ p :=
    ge_of_tendsto' hlim_diff (fun n ↦ hgrowth n p hp q hq hpq)
  have hpos : 0 < C * (q - p) := mul_pos hC (sub_pos.mpr hpq)
  linarith

/-- Derivative-form statement of the uniform-limit skewness theorem: if each $\mu_n$ has
continuous $p$-mean on $\mathcal{D}_\mu$ (e.g., via unique median at $p = 1$) and satisfies
$\frac{d}{dp}\nu_p(\mu_n) > C > 0$ on $\mathcal{D}_\mu \cap (1, \infty)$, then $\mu$ is truly
positively skewed on $\mathcal{D}_\mu$. -/
theorem isTrulyPositivelySkewedOnDomain_of_deriv_gt_tendstoUniformly_cdf
    {μs : ℕ → Measure ℝ} {μ : Measure ℝ}
    [∀ n, IsProbabilityMeasure (μs n)] [IsProbabilityMeasure μ]
    {m C : ℝ} (hm : HasUniqueMedian μ m) (hint_dom : (interior (pMeanDomain μ)).Nonempty)
    (hunif : TendstoUniformly (fun n x ↦ cdf (μs n) x) (fun x ↦ cdf μ x) atTop)
    (hmom : ∀ p ∈ pMeanDomain μ, ∃ ε > 0, ∃ M : ℝ, ∀ n,
      Integrable (fun x : ℝ ↦ |x| ^ (p + ε)) (μs n) ∧ ∫ x, |x| ^ (p + ε) ∂(μs n) ≤ M)
    (hC : 0 < C)
    (hcont_n : ∀ n, ContinuousOn (pMean (μs n)) (pMeanDomain μ))
    (hdiff_n : ∀ n, ∀ p ∈ pMeanDomain μ, 1 < p →
      DifferentiableAt ℝ (pMean (μs n)) p ∧ C < deriv (pMean (μs n)) p) :
    IsTrulyPositivelySkewedOnDomain μ := by
  refine isTrulyPositivelySkewedOnDomain_of_tendstoUniformly_cdf hm hint_dom hunif hmom hC ?_
  intro n p hp q hq hpq
  have hp1_le := (mem_pMeanDomain_iff.mp hp).1
  have hsub : Icc p q ⊆ pMeanDomain μ := fun r hr ↦
    mem_pMeanDomain_of_le (hp1_le.trans hr.1) hr.2 hq
  set g : ℝ → ℝ := fun r ↦ pMean (μs n) r - C * r
  have hg_cont : ContinuousOn g (Icc p q) :=
    ((hcont_n n).mono hsub).sub (continuous_const.mul continuous_id).continuousOn
  have hg_mono : StrictMonoOn g (Icc p q) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc p q) hg_cont fun r hr ↦ ?_
    rw [interior_Icc, mem_Ioo] at hr
    have hr1 : 1 < r := lt_of_le_of_lt hp1_le hr.1
    have hr_dom : r ∈ pMeanDomain μ := hsub ⟨hr.1.le, hr.2.le⟩
    obtain ⟨hd, hgt⟩ := hdiff_n n r hr_dom hr1
    have hgd : HasDerivAt g (deriv (pMean (μs n)) r - C) r := by
      simpa using hd.hasDerivAt.fun_sub ((hasDerivAt_id r).const_mul C)
    rw [hgd.deriv]
    linarith
  have hlt := hg_mono ⟨le_rfl, hpq.le⟩ ⟨hpq.le, le_rfl⟩ hpq
  dsimp [g] at hlt
  linarith

end Papers.arxiv_2209_11139

end
