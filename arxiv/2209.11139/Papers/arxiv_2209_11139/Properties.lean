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

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Fundamental Properties and Asymptotics of $p$-Means

This module establishes the support bounds, affine equivariance, bounded-interval midpoint
asymptotics, and half-line divergence of Fréchet $p$-means under standard Lean axioms.

## Main declarations

* `pMean_mem_Ioo`, `lt_pMean_of_Ioi`: support bounds $\nu_p(\mu) \in (L, R)$
  and $L < \nu_p(\mu)$ for all $p \in \mathcal{D}_\mu$.
* `pMeanDomain_map_affine`, `pMean_map_affine`, `pMean_map_affine_one`, `pMean_dirac`,
  `pMean_map_affine_all`, `pMean_map_affine_of_hasUniqueMedian`: moment
  domain invariance and affine equivariance $\nu_p(c X + s) = c\,\nu_p(X) + s$, plus invariance of
  true skewness under positive affine maps and reflection.
* `tendsto_pMean_midpoint`: $\nu_p(\mu) \to (L + R) / 2$ as
  $p \to \infty$ on a bounded interval $(L, R)$.
* `tendsto_pMean_atTop_halfline`, `not_isTrulyNegativelySkewedOnDomain_of_Ioi`,
  `tendsto_pMean_atBot_halfline`, `not_isTrulyPositivelySkewedOnDomain_of_Iio`: half-line
  divergence of $\nu_p(\mu)$ as $p \to \infty$ and
  non-existence of true negative (resp. positive) skewness on $(L, \infty)$ (resp. $(-\infty, R)$).

## Source correspondence

`SkewnessJournalARXIV.tex`:
- Section 2.1.

## Source notes

Median uniqueness is treated as a standing convention for $p = 1$ under negative scaling in
Proposition 2.3; see `Papers/arxiv_2209_11139/README.md`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2209_11139

/-! ### 4. Support bounds and affine equivariance (Propositions 2.1 and 2.3) -/

/-- If a probability measure $\mu$ is supported on $(L, \infty)$ (i.e., $\mu((L, \infty)^c) = 0$),
then $L < \nu_p(\mu)$ for every $p \in \mathcal{D}_\mu$. -/
theorem lt_pMean_of_Ioi {μ : Measure ℝ} [IsProbabilityMeasure μ] {L p : ℝ}
    (hsupp : μ (Ioi L)ᶜ = 0) (hp : p ∈ pMeanDomain μ) :
    L < pMean μ p := by
  rcases eq_or_lt_of_le (mem_pMeanDomain_iff.mp hp).1 with rfl | hp1
  · rw [pMean_one]
    have hcdfL : cdf μ L = 0 := by
      rw [cdf_eq_real, Measure.real, show Iic L = (Ioi L)ᶜ by ext x; simp, hsupp,
        ENNReal.toReal_zero]
    have hlt_half : cdf μ L < 1 / 2 := by rw [hcdfL]; norm_num
    have hev : ∀ᶠ x in 𝓝[≥] L, cdf μ x < 1 / 2 :=
      ((cdf μ).right_continuous L).eventually (Iio_mem_nhds hlt_half)
    have hev_gt : ∀ᶠ x in 𝓝[>] L, cdf μ x < 1 / 2 ∧ L < x :=
      (hev.filter_mono (nhdsWithin_mono L Ioi_subset_Ici_self)).and self_mem_nhdsWithin
    obtain ⟨y, hy_lt, hy_gt⟩ := hev_gt.exists
    have hnot : ¬(μ.quantile (1 / 2) ≤ y) := by
      rw [Measure.quantile_le_iff μ (by norm_num) (by norm_num)]
      linarith
    linarith [not_le.mp hnot]
  · have hr : 0 < p - 1 := sub_pos.mpr hp1
    have hae : ∀ᵐ x ∂μ, L < x := by
      rwa [ae_iff, show {x : ℝ | ¬(L < x)} = (Ioi L)ᶜ by ext x; simp]
    rw [lt_pMean_iff hp1 hp, pMeanBalance_def]
    have hL0 : ∫ x, (max (L - x) 0) ^ (p - 1) ∂μ = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hae] with x hx
      simp only [Pi.zero_apply]
      rw [max_eq_right (by linarith), Real.zero_rpow hr.ne']
    have hRpos : 0 < ∫ x, (max (x - L) 0) ^ (p - 1) ∂μ := by
      have hae_pos : ∀ᵐ x ∂μ, 0 < (max (x - L) 0) ^ (p - 1) := by
        filter_upwards [hae] with x hx
        rw [max_eq_left (sub_nonneg.mpr hx.le)]
        exact Real.rpow_pos_of_pos (sub_pos.mpr hx) _
      rw [integral_pos_iff_support_of_nonneg (fun x ↦ Real.rpow_nonneg (le_max_right _ _) _)
        (integrable_posPart_sub_rpow hp L)]
      have hnull : μ (Function.support (fun x ↦ (max (x - L) 0) ^ (p - 1)))ᶜ = 0 := by
        refine measure_mono_null ?_ (ae_iff.mp hae_pos)
        intro x hx
        simp only [mem_compl_iff, Function.mem_support, not_not, Set.mem_ofPred_eq, not_lt] at hx ⊢
        linarith
      have hmeas : MeasurableSet (Function.support (fun x ↦ (max (x - L) 0) ^ (p - 1))) :=
        measurableSet_support (by fun_prop)
      have hadd := measure_add_measure_compl hmeas (μ := μ)
      rw [hnull, add_zero, measure_univ] at hadd
      rw [hadd]; exact zero_lt_one
    linarith

/-- If a probability measure $\mu$ is supported on $(-\infty, R)$ (i.e.,
$\mu((-\infty, R)^c) = 0$), then $\nu_p(\mu) < R$ for every $p \in \mathcal{D}_\mu$. -/
theorem pMean_lt_of_Iio {μ : Measure ℝ} [IsProbabilityMeasure μ] {R p : ℝ}
    (hsupp : μ (Iio R)ᶜ = 0) (hp : p ∈ pMeanDomain μ) :
    pMean μ p < R := by
  rcases eq_or_lt_of_le (mem_pMeanDomain_iff.mp hp).1 with rfl | hp1
  · rw [pMean_one]
    have hIio : μ (Iio R) = 1 := by
      have hadd := measure_add_measure_compl measurableSet_Iio (μ := μ) (s := Iio R)
      rwa [hsupp, add_zero, measure_univ] at hadd
    let A : ℕ → Set ℝ := fun n ↦ Iic (R - 1 / ((n : ℝ) + 1))
    have hmono : Monotone A := fun m n hmn x hx ↦ by
      rw [mem_Iic] at hx ⊢
      have hle : 1 / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1)
      linarith
    have hunion : (⋃ n, A n) = Iio R := by
      ext x
      simp only [mem_iUnion, A, mem_Iic, mem_Iio]
      constructor
      · rintro ⟨n, hn⟩
        have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        linarith
      · intro hx
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hx)
        exact ⟨n, by linarith⟩
    have htend : Tendsto (fun n ↦ μ (A n)) atTop (𝓝 (μ (Iio R))) := by
      rw [← hunion]
      exact tendsto_measure_iUnion_atTop hmono
    rw [hIio] at htend
    have hlt1 : ENNReal.ofReal (1 / 2) < (1 : ℝ≥0∞) := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_lt_ofReal_iff zero_lt_one |>.mpr (by norm_num)
    obtain ⟨n, hn⟩ := (htend.eventually (Ioi_mem_nhds hlt1)).exists
    have hcdf_ge : 1 / 2 ≤ cdf μ (R - 1 / ((n : ℝ) + 1)) := by
      rw [cdf_eq_real, Measure.real]
      exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top μ _)).mp (mem_Ioi.mp hn).le
    have hq_le : μ.quantile (1 / 2) ≤ R - 1 / ((n : ℝ) + 1) :=
      (Measure.quantile_le_iff μ (by norm_num) (by norm_num)).mpr hcdf_ge
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    linarith
  · have hr : 0 < p - 1 := sub_pos.mpr hp1
    have hae : ∀ᵐ x ∂μ, x < R := by
      rwa [ae_iff, show {x : ℝ | ¬(x < R)} = (Iio R)ᶜ by ext x; simp]
    rw [pMean_lt_iff hp1 hp, pMeanBalance_def]
    have hR0 : ∫ x, (max (x - R) 0) ^ (p - 1) ∂μ = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hae] with x hx
      simp only [Pi.zero_apply]
      rw [max_eq_right (by linarith), Real.zero_rpow hr.ne']
    have hLpos : 0 < ∫ x, (max (R - x) 0) ^ (p - 1) ∂μ := by
      have hae_pos : ∀ᵐ x ∂μ, 0 < (max (R - x) 0) ^ (p - 1) := by
        filter_upwards [hae] with x hx
        rw [max_eq_left (sub_nonneg.mpr hx.le)]
        exact Real.rpow_pos_of_pos (sub_pos.mpr hx) _
      rw [integral_pos_iff_support_of_nonneg (fun x ↦ Real.rpow_nonneg (le_max_right _ _) _)
        (integrable_posPart_sub_left_rpow hp R)]
      have hnull : μ (Function.support (fun x ↦ (max (R - x) 0) ^ (p - 1)))ᶜ = 0 := by
        refine measure_mono_null ?_ (ae_iff.mp hae_pos)
        intro x hx
        simp only [mem_compl_iff, Function.mem_support, not_not, Set.mem_ofPred_eq, not_lt] at hx ⊢
        linarith
      have hmeas : MeasurableSet (Function.support (fun x ↦ (max (R - x) 0) ^ (p - 1))) :=
        measurableSet_support (by fun_prop)
      have hadd := measure_add_measure_compl hmeas (μ := μ)
      rw [hnull, add_zero, measure_univ] at hadd
      rw [hadd]; exact zero_lt_one
    linarith

/-- If a probability measure $\mu$ is supported on $(L, R)$ (i.e., $\mu((L, R)^c) = 0$), then
$\nu_p(\mu) \in (L, R)$ for every $p \in \mathcal{D}_\mu$. -/
theorem pMean_mem_Ioo {μ : Measure ℝ} [IsProbabilityMeasure μ] {L R p : ℝ}
    (hsupp : μ (Ioo L R)ᶜ = 0) (hp : p ∈ pMeanDomain μ) :
    pMean μ p ∈ Ioo L R :=
  ⟨lt_pMean_of_Ioi (measure_mono_null (compl_subset_compl.mpr Ioo_subset_Ioi_self) hsupp) hp,
    pMean_lt_of_Iio (measure_mono_null (compl_subset_compl.mpr Ioo_subset_Iio_self) hsupp) hp⟩

/-- Moment domain invariance under non-degenerate affine maps $x \mapsto c x + s$ ($c \ne 0$). -/
theorem pMeanDomain_map_affine {μ : Measure ℝ} [IsProbabilityMeasure μ] {c s : ℝ} (hc : c ≠ 0) :
    pMeanDomain (μ.map (fun x ↦ c * x + s)) = pMeanDomain μ := by
  ext p
  simp only [mem_pMeanDomain_iff]
  refine and_congr_right fun hp1 ↦ ?_
  have hr : 0 ≤ p - 1 := sub_nonneg.mpr hp1
  have hmeas : Measurable (fun x : ℝ ↦ c * x + s) := (measurable_const_mul c).add_const s
  rw [integrable_map_measure (by fun_prop) hmeas.aemeasurable]
  constructor
  · intro h
    have hdom : Integrable (fun x : ℝ ↦
        (2 : ℝ) ^ (p - 1) * |c|⁻¹ ^ (p - 1) * (|c * x + s| ^ (p - 1) + |s| ^ (p - 1))) μ :=
      (h.add (integrable_const _)).const_mul _
    refine hdom.mono' (by fun_prop) (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    have hx : |x| = |c|⁻¹ * |(c * x + s) - s| := by
      rw [add_sub_cancel_right, abs_mul, inv_mul_cancel_left₀ (abs_ne_zero.mpr hc)]
    rw [hx, Real.mul_rpow (inv_nonneg.mpr (abs_nonneg c)) (abs_nonneg _)]
    have hle := abs_sub_rpow_le hr (c * x + s) s
    have hinv : 0 ≤ |c|⁻¹ ^ (p - 1) := Real.rpow_nonneg (inv_nonneg.mpr (abs_nonneg c)) _
    nlinarith
  · intro h
    have hdom : Integrable (fun x : ℝ ↦
        (2 : ℝ) ^ (p - 1) * (|c| ^ (p - 1) * |x| ^ (p - 1) + |s| ^ (p - 1))) μ :=
      ((h.const_mul _).add (integrable_const _)).const_mul _
    refine hdom.mono' (by fun_prop) (ae_of_all _ fun x ↦ ?_)
    simp only [Function.comp_apply]
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    have hsub : |c * x + s| = |c * x - (-s)| := by ring_nf
    rw [hsub]
    have hle := abs_sub_rpow_le hr (c * x) (-s)
    rwa [abs_neg, abs_mul, Real.mul_rpow (abs_nonneg c) (abs_nonneg x)] at hle

/-- (for $p > 1$): for any $c \ne 0$, $s \in \mathbb{R}$,
and $p \in \mathcal{D}_\mu \cap (1, \infty)$,
$\nu_p(c X + s) = c\,\nu_p(X) + s$. -/
theorem pMean_map_affine {μ : Measure ℝ} [IsProbabilityMeasure μ] {c s p : ℝ}
    (hc : c ≠ 0) (hp1 : 1 < p) (hp : p ∈ pMeanDomain μ) :
    pMean (μ.map (fun x ↦ c * x + s)) p = c * pMean μ p + s := by
  have hmeas : Measurable (fun x : ℝ ↦ c * x + s) := (measurable_const_mul c).add_const s
  have : IsProbabilityMeasure (μ.map (fun x ↦ c * x + s)) :=
    Measure.isProbabilityMeasure_map_iff hmeas.aemeasurable |>.mpr inferInstance
  have hp' : p ∈ pMeanDomain (μ.map (fun x ↦ c * x + s)) := by
    rwa [pMeanDomain_map_affine hc]
  rw [pMean_eq_iff hp1 hp', pMeanBalance_def]
  rw [integral_map hmeas.aemeasurable (by fun_prop), integral_map hmeas.aemeasurable (by fun_prop)]
  rcases lt_or_gt_of_ne hc with hc_neg | hc_pos
  · have hL : ∀ x : ℝ, (max ((c * pMean μ p + s) - (c * x + s)) 0) ^ (p - 1) =
        (-c) ^ (p - 1) * (max (x - pMean μ p) 0) ^ (p - 1) := by
      intro x
      have h1 : (c * pMean μ p + s) - (c * x + s) = (-c) * (x - pMean μ p) := by ring
      have h2 : max ((-c) * (x - pMean μ p)) 0 = (-c) * max (x - pMean μ p) 0 := by
        simpa using (mul_max_of_nonneg (x - pMean μ p) 0 (by linarith : 0 ≤ -c)).symm
      rw [h1, h2, Real.mul_rpow (by linarith) (le_max_right _ _)]
    have hR : ∀ x : ℝ, (max ((c * x + s) - (c * pMean μ p + s)) 0) ^ (p - 1) =
        (-c) ^ (p - 1) * (max (pMean μ p - x) 0) ^ (p - 1) := by
      intro x
      have h1 : (c * x + s) - (c * pMean μ p + s) = (-c) * (pMean μ p - x) := by ring
      have h2 : max ((-c) * (pMean μ p - x)) 0 = (-c) * max (pMean μ p - x) 0 := by
        simpa using (mul_max_of_nonneg (pMean μ p - x) 0 (by linarith : 0 ≤ -c)).symm
      rw [h1, h2, Real.mul_rpow (by linarith) (le_max_right _ _)]
    simp_rw [hL, hR, integral_const_mul]
    rw [integral_posPart_sub_pMean_eq hp1 hp, sub_self]
  · have hL : ∀ x : ℝ, (max ((c * pMean μ p + s) - (c * x + s)) 0) ^ (p - 1) =
        c ^ (p - 1) * (max (pMean μ p - x) 0) ^ (p - 1) := by
      intro x
      have h1 : (c * pMean μ p + s) - (c * x + s) = c * (pMean μ p - x) := by ring
      have h2 : max (c * (pMean μ p - x)) 0 = c * max (pMean μ p - x) 0 := by
        simpa using (mul_max_of_nonneg (pMean μ p - x) 0 hc_pos.le).symm
      rw [h1, h2, Real.mul_rpow hc_pos.le (le_max_right _ _)]
    have hR : ∀ x : ℝ, (max ((c * x + s) - (c * pMean μ p + s)) 0) ^ (p - 1) =
        c ^ (p - 1) * (max (x - pMean μ p) 0) ^ (p - 1) := by
      intro x
      have h1 : (c * x + s) - (c * pMean μ p + s) = c * (x - pMean μ p) := by ring
      have h2 : max (c * (x - pMean μ p)) 0 = c * max (x - pMean μ p) 0 := by
        simpa using (mul_max_of_nonneg (x - pMean μ p) 0 hc_pos.le).symm
      rw [h1, h2, Real.mul_rpow hc_pos.le (le_max_right _ _)]
    simp_rw [hL, hR, integral_const_mul]
    rw [integral_posPart_sub_pMean_eq hp1 hp, sub_self]

/-- Affine equivariance for the median ($p = 1$) when $c > 0$. -/
theorem pMean_map_affine_one {μ : Measure ℝ} [IsProbabilityMeasure μ] {c s : ℝ} (hc : 0 < c) :
    pMean (μ.map (fun x ↦ c * x + s)) 1 = c * pMean μ 1 + s := by
  rw [pMean_one, pMean_one]
  have hmeas : Measurable (fun x : ℝ ↦ c * x + s) := (measurable_const_mul c).add_const s
  have : IsProbabilityMeasure (μ.map (fun x ↦ c * x + s)) :=
    Measure.isProbabilityMeasure_map_iff hmeas.aemeasurable |>.mpr inferInstance
  have hu1 : (0 : ℝ) < 1 / 2 := by norm_num
  have hu2 : (1 / 2 : ℝ) < 1 := by norm_num
  refine eq_of_forall_ge_iff fun y ↦ ?_
  rw [Measure.quantile_le_iff _ hu1 hu2]
  have hcdf : cdf (μ.map (fun x ↦ c * x + s)) y = cdf μ ((y - s) / c) := by
    rw [cdf_eq_real, cdf_eq_real, Measure.real, Measure.real,
      Measure.map_apply hmeas measurableSet_Iic]
    congr 2; ext z
    simp only [mem_preimage, mem_Iic]
    rw [le_div_iff₀ hc, mul_comm c z]
    constructor <;> intro h <;> linarith
  rw [hcdf, ← Measure.quantile_le_iff μ hu1 hu2, le_div_iff₀ hc, mul_comm]
  constructor <;> intro h <;> linarith

/-- Positive affine maps preserve `IsTrulyPositivelySkewedOnDomain`. -/
theorem IsTrulyPositivelySkewedOnDomain.map_affine {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {c s : ℝ} (hc : 0 < c) (h : IsTrulyPositivelySkewedOnDomain μ) :
    IsTrulyPositivelySkewedOnDomain (μ.map (fun x ↦ c * x + s)) := by
  rw [isTrulyPositivelySkewedOnDomain_iff] at h ⊢
  rw [pMeanDomain_map_affine hc.ne']
  refine ⟨h.1, fun p hp q hq hpq ↦ ?_⟩
  have hp1_le := (mem_pMeanDomain_iff.mp hp).1
  have hpeq : pMean (μ.map (fun x ↦ c * x + s)) p = c * pMean μ p + s := by
    rcases eq_or_lt_of_le hp1_le with rfl | hp1
    · exact pMean_map_affine_one hc
    · exact pMean_map_affine hc.ne' hp1 hp
  have hqeq : pMean (μ.map (fun x ↦ c * x + s)) q = c * pMean μ q + s :=
    pMean_map_affine hc.ne' (lt_of_le_of_lt hp1_le hpq) hq
  rw [hpeq, hqeq]
  nlinarith [h.2 hp hq hpq]

/-- Positive affine maps preserve `IsTrulyPositivelySkewed` with transformed mode $c\nu_0 + s$. -/
theorem IsTrulyPositivelySkewed.map_affine {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {c s ν₀ : ℝ} (hc : 0 < c) (h : IsTrulyPositivelySkewed μ ν₀) :
    IsTrulyPositivelySkewed (μ.map (fun x ↦ c * x + s)) (c * ν₀ + s) := by
  rw [isTrulyPositivelySkewed_iff] at h ⊢
  refine ⟨h.1.map_affine hc, fun p hp ↦ ?_⟩
  rw [pMeanDomain_map_affine hc.ne'] at hp
  have hp1_le := (mem_pMeanDomain_iff.mp hp).1
  have hpeq : pMean (μ.map (fun x ↦ c * x + s)) p = c * pMean μ p + s := by
    rcases eq_or_lt_of_le hp1_le with rfl | hp1
    · exact pMean_map_affine_one hc
    · exact pMean_map_affine hc.ne' hp1 hp
  rw [hpeq]
  nlinarith [h.2 p hp]

/-- Reflection $x \mapsto -x$ turns true positive skewness (on an atomless measure with unique
median) into true negative skewness with reflected mode $-\nu_0$. -/
theorem IsTrulyPositivelySkewed.map_neg {μ : Measure ℝ} [IsProbabilityMeasure μ]
    [NullSingletonClass μ] {ν₀ m : ℝ} (hm : HasUniqueMedian μ m)
    (h : IsTrulyPositivelySkewed μ ν₀) :
    IsTrulyNegativelySkewed (μ.map Neg.neg) (-ν₀) := by
  have hm' := hasUniqueMedian_iff.mp hm
  obtain ⟨h_dom_skew, h_mode⟩ := isTrulyPositivelySkewed_iff.mp h
  obtain ⟨h_int, h_mono⟩ := isTrulyPositivelySkewedOnDomain_iff.mp h_dom_skew
  have hneg_eq : (Neg.neg : ℝ → ℝ) = fun x ↦ (-1 : ℝ) * x + 0 := by ext x; ring
  have hdom : pMeanDomain (μ.map Neg.neg) = pMeanDomain μ := by
    rw [hneg_eq]; exact pMeanDomain_map_affine (by norm_num)
  have : IsProbabilityMeasure (μ.map Neg.neg) :=
    Measure.isProbabilityMeasure_map_iff measurable_neg.aemeasurable |>.mpr inferInstance
  have hcdf_neg : ∀ x : ℝ, cdf (μ.map Neg.neg) x = 1 - cdf μ (-x) := by
    intro x
    rw [cdf_eq_real, cdf_eq_real, Measure.real, Measure.real,
      Measure.map_apply measurable_neg measurableSet_Iic]
    have hpre : Neg.neg ⁻¹' Iic x = Ici (-x) := by ext y; simp
    rw [hpre]
    have hunion : μ.real (Iio (-x)) + μ.real (Ici (-x)) = 1 := by
      rw [← measureReal_union (Set.Iio_disjoint_Ici le_rfl) measurableSet_Ici,
        Set.Iio_union_Ici, probReal_univ]
    have hpt : μ.real (Iic (-x)) = μ.real (Iio (-x)) := by
      rw [← Iio_union_right, measureReal_union (by simp) (measurableSet_singleton _),
        measureReal_def μ {-x}, measure_singleton, ENNReal.toReal_zero, add_zero]
    rw [measureReal_def, measureReal_def] at hunion hpt
    linarith
  have hmed_neg : HasUniqueMedian (μ.map Neg.neg) (-m) := by
    rw [hasUniqueMedian_iff]
    refine ⟨?_, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · rw [hcdf_neg, neg_neg, hm'.1]; norm_num
    · rw [hcdf_neg]; linarith [hm'.2.2 (-x) (by linarith)]
    · rw [hcdf_neg]; linarith [hm'.2.1 (-x) (by linarith)]
  have hp_neg : ∀ p ∈ pMeanDomain μ, pMean (μ.map Neg.neg) p = -pMean μ p := by
    intro p hp
    rcases eq_or_lt_of_le (mem_pMeanDomain_iff.mp hp).1 with rfl | hp1
    · rw [pMean_one_eq_of_hasUniqueMedian hmed_neg, pMean_one_eq_of_hasUniqueMedian hm]
    · have h1 := pMean_map_affine (μ := μ) (s := 0) (by norm_num : (-1 : ℝ) ≠ 0) hp1 hp
      linarith [show pMean (μ.map Neg.neg) p = pMean (μ.map (fun x ↦ (-1 : ℝ) * x + 0)) p by
        rw [← hneg_eq]]
  rw [isTrulyNegativelySkewed_iff, isTrulyNegativelySkewedOnDomain_iff]
  refine ⟨⟨?_, fun p hp q hq hpq ↦ ?_⟩, fun p hp ↦ ?_⟩
  · rw [hdom]; exact h_int
  · rw [hdom] at hp hq
    rw [hp_neg p hp, hp_neg q hq]
    linarith [h_mono hp hq hpq]
  · rw [hdom] at hp
    rw [hp_neg p hp]
    linarith [h_mode p hp]

/-! ### 5. Asymptotic behavior as $p \to \infty$ (Propositions 2.4 and 2.5) -/

/-- If $\mu$ is supported on a bounded open
interval $(L, R)$ ($L < R$) and assigns positive mass to every neighborhood of the endpoints
$L$ and $R$, then $\nu_p(\mu) \to (L + R) / 2$ as $p \to \infty$. -/
theorem tendsto_pMean_midpoint {μ : Measure ℝ} [IsProbabilityMeasure μ] {L R : ℝ}
    (hLR : L < R) (hsupp : μ (Ioo L R)ᶜ = 0)
    (hL : ∀ ε > 0, 0 < μ.real (Ioo L (L + ε)))
    (hR : ∀ ε > 0, 0 < μ.real (Ioo (R - ε) R)) :
    Tendsto (pMean μ) atTop (𝓝 ((L + R) / 2)) := by
  have hall : ∀ p ≥ 1, p ∈ pMeanDomain μ := by
    intro p hp1
    rw [mem_pMeanDomain_iff]
    refine ⟨hp1, ?_⟩
    have hM : ∃ M : ℝ, 0 ≤ M ∧ ∀ᵐ x ∂μ, |x| ≤ M := by
      refine ⟨max |L| |R|, le_trans (abs_nonneg L) (le_max_left _ _), ?_⟩
      have hae : ∀ᵐ x ∂μ, L < x ∧ x < R := by
        rwa [ae_iff, show {x : ℝ | ¬(L < x ∧ x < R)} = (Ioo L R)ᶜ by ext x; simp]
      filter_upwards [hae] with x hx
      rw [abs_le]
      constructor
      · linarith [neg_abs_le L, le_max_left |L| |R|]
      · linarith [le_abs_self R, le_max_right |L| |R|]
    obtain ⟨M, hM0, hM⟩ := hM
    refine (integrable_const (M ^ (p - 1))).mono' (by fun_prop) ?_
    filter_upwards [hM] with x hx
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg x) _)]
    exact Real.rpow_le_rpow (abs_nonneg x) hx (sub_nonneg.mpr hp1)
  have hae : ∀ᵐ x ∂μ, L < x ∧ x < R := by
    rwa [ae_iff, show {x : ℝ | ¬(L < x ∧ x < R)} = (Ioo L R)ᶜ by ext x; simp]
  rw [Metric.tendsto_atTop]
  intro ε hε
  set δ : ℝ := min (ε / 2) ((R - L) / 4)
  have hδ_pos : 0 < δ := lt_min (half_pos hε) (by linarith)
  have hδ_le_eps : δ < ε := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
  have hδ_le_len : δ ≤ (R - L) / 4 := min_le_right _ _
  set a : ℝ := (L + R) / 2 - δ
  set b : ℝ := (L + R) / 2 + δ
  have ha_sub_L : a - L = (R - L) / 2 - δ := by dsimp [a]; ring
  have hR_sub_b : R - b = (R - L) / 2 - δ := by dsimp [b]; ring
  have hratio_lt1 : ((R - L) / 2 - δ) / ((R - L) / 2) < 1 := by
    rw [div_lt_one (by linarith)]; linarith
  have hratio_pos : 0 < ((R - L) / 2 - δ) / ((R - L) / 2) :=
    div_pos (by linarith) (by linarith)
  have hpow_zero : Tendsto (fun p : ℝ ↦ (((R - L) / 2 - δ) / ((R - L) / 2)) ^ (p - 1))
      atTop (𝓝 0) := by
    have hsub : Tendsto (fun p : ℝ ↦ p - 1) atTop atTop :=
      tendsto_atTop_add_const_right atTop (-1) tendsto_id
    exact (tendsto_rpow_atTop_of_base_lt_one _ (by linarith) hratio_lt1).comp hsub
  have hposR : 0 < μ.real (Ioo (R - δ) R) := hR δ hδ_pos
  have hposL : 0 < μ.real (Ioo L (L + δ)) := hL δ hδ_pos
  have hevR : ∀ᶠ p : ℝ in atTop,
      (((R - L) / 2 - δ) / ((R - L) / 2)) ^ (p - 1) < μ.real (Ioo (R - δ) R) :=
    hpow_zero.eventually (Iio_mem_nhds hposR)
  have hevL : ∀ᶠ p : ℝ in atTop,
      (((R - L) / 2 - δ) / ((R - L) / 2)) ^ (p - 1) < μ.real (Ioo L (L + δ)) :=
    hpow_zero.eventually (Iio_mem_nhds hposL)
  rw [eventually_atTop] at hevR hevL
  obtain ⟨P₁, hP₁⟩ := hevR
  obtain ⟨P₂, hP₂⟩ := hevL
  refine ⟨max 2 (max P₁ P₂), fun p hp ↦ ?_⟩
  have hp1 : 1 < p := by linarith [le_max_left (2 : ℝ) (max P₁ P₂)]
  have hp_dom : p ∈ pMeanDomain μ := hall p hp1.le
  have hr : 0 < p - 1 := sub_pos.mpr hp1
  have hpP₁ : P₁ ≤ p := le_trans (le_max_left P₁ P₂) (le_trans (le_max_right 2 _) hp)
  have hpP₂ : P₂ ≤ p := le_trans (le_max_right P₁ P₂) (le_trans (le_max_right 2 _) hp)
  have hgt_a : a < pMean μ p := by
    rw [lt_pMean_iff hp1 hp_dom, pMeanBalance_def, sub_neg]
    have hL_ub : ∫ x, (max (a - x) 0) ^ (p - 1) ∂μ ≤ ((R - L) / 2 - δ) ^ (p - 1) := by
      calc ∫ x, (max (a - x) 0) ^ (p - 1) ∂μ
          ≤ ∫ _ : ℝ, ((R - L) / 2 - δ) ^ (p - 1) ∂μ := by
            refine integral_mono_ae (integrable_posPart_sub_left_rpow hp_dom a)
              (integrable_const _) ?_
            filter_upwards [hae] with x hx
            refine Real.rpow_le_rpow (le_max_right _ _) ?_ hr.le
            exact max_le (by linarith [hx.1]) (by linarith)
        _ = ((R - L) / 2 - δ) ^ (p - 1) := by rw [integral_const, probReal_univ, one_smul]
    have hR_lb : ((R - L) / 2) ^ (p - 1) * μ.real (Ioo (R - δ) R) ≤
        ∫ x, (max (x - a) 0) ^ (p - 1) ∂μ := by
      have h1 : ((R - L) / 2) ^ (p - 1) * μ.real (Ioo (R - δ) R) ≤
          ∫ x in Ioo (R - δ) R, (max (x - a) 0) ^ (p - 1) ∂μ := by
        have hc : ∫ _ in Ioo (R - δ) R, ((R - L) / 2) ^ (p - 1) ∂μ =
            μ.real (Ioo (R - δ) R) * ((R - L) / 2) ^ (p - 1) := by
          rw [setIntegral_const, smul_eq_mul]
        rw [mul_comm, ← hc]
        refine setIntegral_mono_on (integrableOn_const (by simp))
          (integrable_posPart_sub_rpow hp_dom a).integrableOn measurableSet_Ioo fun x hx ↦ ?_
        refine Real.rpow_le_rpow (by linarith) ?_ hr.le
        exact le_trans (by dsimp [a]; linarith [hx.1]) (le_max_left _ _)
      exact h1.trans (setIntegral_le_integral (integrable_posPart_sub_rpow hp_dom a)
        (ae_of_all _ fun x ↦ Real.rpow_nonneg (le_max_right _ _) _))
    have hstrict := hP₁ p hpP₁
    rw [Real.div_rpow (by linarith) (by linarith),
      div_lt_iff₀ (Real.rpow_pos_of_pos (by linarith) _)] at hstrict
    linarith
  have hlt_b : pMean μ p < b := by
    rw [pMean_lt_iff hp1 hp_dom, pMeanBalance_def, sub_pos]
    have hR_ub : ∫ x, (max (x - b) 0) ^ (p - 1) ∂μ ≤ ((R - L) / 2 - δ) ^ (p - 1) := by
      calc ∫ x, (max (x - b) 0) ^ (p - 1) ∂μ
          ≤ ∫ _ : ℝ, ((R - L) / 2 - δ) ^ (p - 1) ∂μ := by
            refine integral_mono_ae (integrable_posPart_sub_rpow hp_dom b) (integrable_const _) ?_
            filter_upwards [hae] with x hx
            refine Real.rpow_le_rpow (le_max_right _ _) ?_ hr.le
            exact max_le (by linarith [hx.2]) (by linarith)
        _ = ((R - L) / 2 - δ) ^ (p - 1) := by rw [integral_const, probReal_univ, one_smul]
    have hL_lb : ((R - L) / 2) ^ (p - 1) * μ.real (Ioo L (L + δ)) ≤
        ∫ x, (max (b - x) 0) ^ (p - 1) ∂μ := by
      have h1 : ((R - L) / 2) ^ (p - 1) * μ.real (Ioo L (L + δ)) ≤
          ∫ x in Ioo L (L + δ), (max (b - x) 0) ^ (p - 1) ∂μ := by
        have hc : ∫ _ in Ioo L (L + δ), ((R - L) / 2) ^ (p - 1) ∂μ =
            μ.real (Ioo L (L + δ)) * ((R - L) / 2) ^ (p - 1) := by
          rw [setIntegral_const, smul_eq_mul]
        rw [mul_comm, ← hc]
        refine setIntegral_mono_on (integrableOn_const (by simp))
          (integrable_posPart_sub_left_rpow hp_dom b).integrableOn measurableSet_Ioo fun x hx ↦ ?_
        refine Real.rpow_le_rpow (by linarith) ?_ hr.le
        exact le_trans (by dsimp [b]; linarith [hx.2]) (le_max_left _ _)
      exact h1.trans (setIntegral_le_integral (integrable_posPart_sub_left_rpow hp_dom b)
        (ae_of_all _ fun x ↦ Real.rpow_nonneg (le_max_right _ _) _))
    have hstrict := hP₂ p hpP₂
    rw [Real.div_rpow (by linarith) (by linarith),
      div_lt_iff₀ (Real.rpow_pos_of_pos (by linarith) _)] at hstrict
    linarith
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- If $\mu$ is supported on $(L, \infty)$,
has finite moments of all orders ($[1, \infty) \subseteq \mathcal{D}_\mu$), and satisfies
$\mu((x, \infty)) > 0$ for every $x > L$, then $\nu_p(\mu) \to +\infty$ as $p \to \infty$. -/
theorem tendsto_pMean_atTop_halfline {μ : Measure ℝ} [IsProbabilityMeasure μ] {L : ℝ}
    (hsupp : μ (Ioi L)ᶜ = 0)
    (hmom : ∀ p ≥ 1, p ∈ pMeanDomain μ)
    (htail : ∀ x > L, 0 < μ.real (Ioi x)) :
    Tendsto (pMean μ) atTop atTop := by
  have hae : ∀ᵐ x ∂μ, L < x := by
    rwa [ae_iff, show {x : ℝ | ¬(L < x)} = (Ioi L)ᶜ by ext x; simp]
  rw [tendsto_atTop_atTop]
  intro M
  set A : ℝ := max M (L + 1)
  have hAL : L < A := lt_of_lt_of_le (by linarith) (le_max_right M (L + 1))
  have hAM : M ≤ A := le_max_left M (L + 1)
  set D : ℝ := A - L
  have hD : 0 < D := sub_pos.mpr hAL
  have hpos : 0 < μ.real (Ioi (A + 2 * D)) := htail (A + 2 * D) (by linarith)
  have hhalf : Tendsto (fun p : ℝ ↦ ((1 / 2 : ℝ) : ℝ) ^ (p - 1)) atTop (𝓝 0) := by
    have hsub : Tendsto (fun p : ℝ ↦ p - 1) atTop atTop :=
      tendsto_atTop_add_const_right atTop (-1) tendsto_id
    exact (tendsto_rpow_atTop_of_base_lt_one (1 / 2) (by norm_num) (by norm_num)).comp hsub
  have hev : ∀ᶠ p : ℝ in atTop, (1 / 2 : ℝ) ^ (p - 1) < μ.real (Ioi (A + 2 * D)) :=
    hhalf.eventually (Iio_mem_nhds hpos)
  rw [eventually_atTop] at hev
  obtain ⟨P, hP⟩ := hev
  refine ⟨max 2 P, fun p hp ↦ ?_⟩
  have hp1 : 1 < p := by linarith [le_max_left (2 : ℝ) P]
  have hp_dom : p ∈ pMeanDomain μ := hmom p hp1.le
  have hr : 0 < p - 1 := sub_pos.mpr hp1
  have hA_lt : A < pMean μ p := by
    rw [lt_pMean_iff hp1 hp_dom, pMeanBalance_def, sub_neg]
    have hL_ub : ∫ x, (max (A - x) 0) ^ (p - 1) ∂μ ≤ D ^ (p - 1) := by
      calc ∫ x, (max (A - x) 0) ^ (p - 1) ∂μ
          ≤ ∫ _ : ℝ, D ^ (p - 1) ∂μ := by
            refine integral_mono_ae (integrable_posPart_sub_left_rpow hp_dom A)
              (integrable_const _) ?_
            filter_upwards [hae] with x hx
            refine Real.rpow_le_rpow (le_max_right _ _) ?_ hr.le
            exact max_le (by dsimp [D]; linarith) hD.le
        _ = D ^ (p - 1) := by rw [integral_const, probReal_univ, one_smul]
    have hR_lb : (2 * D) ^ (p - 1) * μ.real (Ioi (A + 2 * D)) ≤
        ∫ x, (max (x - A) 0) ^ (p - 1) ∂μ := by
      have h1 : (2 * D) ^ (p - 1) * μ.real (Ioi (A + 2 * D)) ≤
          ∫ x in Ioi (A + 2 * D), (max (x - A) 0) ^ (p - 1) ∂μ := by
        have hc : ∫ _ in Ioi (A + 2 * D), (2 * D) ^ (p - 1) ∂μ =
            μ.real (Ioi (A + 2 * D)) * (2 * D) ^ (p - 1) := by
          rw [setIntegral_const, smul_eq_mul]
        rw [mul_comm, ← hc]
        refine setIntegral_mono_on (integrableOn_const (by simp))
          (integrable_posPart_sub_rpow hp_dom A).integrableOn measurableSet_Ioi fun x hx ↦ ?_
        refine Real.rpow_le_rpow (by linarith) ?_ hr.le
        exact le_trans (by linarith [mem_Ioi.mp hx]) (le_max_left _ _)
      exact h1.trans (setIntegral_le_integral (integrable_posPart_sub_rpow hp_dom A)
        (ae_of_all _ fun x ↦ Real.rpow_nonneg (le_max_right _ _) _))
    have hstrict := hP p (le_trans (le_max_right 2 P) hp)
    have hratio : D ^ (p - 1) / (2 * D) ^ (p - 1) = (1 / 2 : ℝ) ^ (p - 1) := by
      rw [← Real.div_rpow hD.le (by linarith)]
      congr 1; field_simp [hD.ne']
    rw [← hratio, div_lt_iff₀ (Real.rpow_pos_of_pos (by linarith) _)] at hstrict
    linarith
  exact hAM.trans hA_lt.le

/-- Half-line divergence corollary: no probability measure supported on $(L, \infty)$ with all
moments finite and everywhere-positive upper tail is truly negatively skewed. -/
theorem not_isTrulyNegativelySkewedOnDomain_of_Ioi {μ : Measure ℝ} [IsProbabilityMeasure μ] {L : ℝ}
    (hsupp : μ (Ioi L)ᶜ = 0)
    (hmom : ∀ p ≥ 1, p ∈ pMeanDomain μ)
    (htail : ∀ x > L, 0 < μ.real (Ioi x)) :
    ¬ IsTrulyNegativelySkewedOnDomain μ := by
  rw [isTrulyNegativelySkewedOnDomain_iff]
  rintro ⟨_, hanti⟩
  have hlim := tendsto_pMean_atTop_halfline hsupp hmom htail
  have hev := (hlim.eventually (eventually_gt_atTop (pMean μ 2))).and (eventually_gt_atTop (2 : ℝ))
  obtain ⟨p, hgt, hp2⟩ := hev.exists
  have hlt := hanti (hmom 2 (by norm_num)) (hmom p (by linarith)) hp2
  linarith

/-- Negative half-line divergence: if $\mu$ is supported on $(-\infty, R)$, has finite moments of
all orders, and $\mu((-\infty, x)) > 0$ for all $x < R$, then $\nu_p(\mu) \to -\infty$. -/
theorem tendsto_pMean_atBot_halfline {μ : Measure ℝ} [IsProbabilityMeasure μ] {R : ℝ}
    (hsupp : μ (Iio R)ᶜ = 0) (hmom : ∀ p ≥ 1, p ∈ pMeanDomain μ)
    (htail : ∀ x < R, 0 < μ.real (Iio x)) : Tendsto (pMean μ) atTop atBot := by
  let f : ℝ → ℝ := fun x ↦ (-1 : ℝ) * x + 0
  have hf : Measurable f := (measurable_const_mul (-1)).add_const 0
  have : IsProbabilityMeasure (μ.map f) :=
    Measure.isProbabilityMeasure_map_iff hf.aemeasurable |>.mpr inferInstance
  have hsupp' : (μ.map f) (Ioi (-R))ᶜ = 0 := by
    rw [Measure.map_apply hf measurableSet_Ioi.compl,
      show f ⁻¹' (Ioi (-R))ᶜ = (Iio R)ᶜ by ext x; simp [f], hsupp]
  have hmom' : ∀ p ≥ 1, p ∈ pMeanDomain (μ.map f) := by
    rwa [pMeanDomain_map_affine (by norm_num : (-1 : ℝ) ≠ 0)]
  have htail' : ∀ y > -R, 0 < (μ.map f).real (Ioi y) := fun y hy ↦ by
    rw [Measure.real, Measure.map_apply hf measurableSet_Ioi,
      show f ⁻¹' Ioi y = Iio (-y) by ext x; simp [f]]
    exact htail (-y) (by linarith)
  refine (tendsto_neg_atTop_atBot.comp (tendsto_pMean_atTop_halfline hsupp' hmom' htail')).congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with p hp1
  dsimp only [Function.comp_apply, f]
  rw [pMean_map_affine (by norm_num) hp1 (hmom p hp1.le)]; ring

/-- No probability measure supported on $(-\infty, R)$ with finite moments of all orders and
everywhere-positive lower tail is truly positively skewed on $\mathcal{D}_\mu$. -/
theorem not_isTrulyPositivelySkewedOnDomain_of_Iio {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {R : ℝ} (hsupp : μ (Iio R)ᶜ = 0) (hmom : ∀ p ≥ 1, p ∈ pMeanDomain μ)
    (htail : ∀ x < R, 0 < μ.real (Iio x)) : ¬ IsTrulyPositivelySkewedOnDomain μ := by
  rw [isTrulyPositivelySkewedOnDomain_iff]
  rintro ⟨_, hmono⟩
  have hlim := tendsto_pMean_atBot_halfline hsupp hmom htail
  obtain ⟨p, hlt, hp2⟩ :=
    ((hlim.eventually (eventually_lt_atBot (pMean μ 2))).and (eventually_gt_atTop (2 : ℝ))).exists
  linarith [hmono (hmom 2 (by norm_num)) (hmom p (by linarith)) hp2]

/-- For any $s \in \mathbb{R}$ and $p \ge 1$, the $p$-mean of the Dirac point mass $\delta_s$ is
$s$. -/
theorem pMean_dirac (s : ℝ) {p : ℝ} (hp : 1 ≤ p) : pMean (Measure.dirac s) p = s := by
  rcases eq_or_lt_of_le hp with rfl | hp1
  · rw [pMean_one]
    refine eq_of_forall_ge_iff fun x ↦ ?_
    rw [Measure.quantile_le_iff _ (by norm_num) (by norm_num), cdf_eq_real]
    by_cases hsx : s ≤ x
    · simp only [Measure.real, Measure.dirac_apply' s measurableSet_Iic,
        indicator_of_mem (mem_Iic.mpr hsx), Pi.one_apply, ENNReal.toReal_one, hsx, iff_true]
      norm_num
    · simp only [Measure.real, Measure.dirac_apply' s measurableSet_Iic,
        indicator_of_notMem (show s ∉ Iic x from hsx), ENNReal.toReal_zero, hsx, iff_false]
      norm_num
  · have hp_dom : p ∈ pMeanDomain (Measure.dirac s) :=
      mem_pMeanDomain_iff.mpr ⟨hp, (integrable_const (|s| ^ (p - 1))).congr
        ((ae_dirac_iff (measurableSet_eq_fun measurable_const (by fun_prop))).mpr rfl)⟩
    have h0 (g : ℝ → ℝ) (hg : Measurable g) (hs : g s = 0) : ∫ x, g x ∂Measure.dirac s = 0 :=
      integral_eq_zero_of_ae ((ae_dirac_iff (measurableSet_eq_fun hg measurable_const)).mpr hs)
    rw [pMean_eq_iff hp1 hp_dom, pMeanBalance_def,
      h0 _ (by fun_prop) (by simp [Real.zero_rpow (sub_pos.mpr hp1).ne']),
      h0 _ (by fun_prop) (by simp [Real.zero_rpow (sub_pos.mpr hp1).ne']), sub_self]

/-- Unrestricted affine equivariance for $p > 1$: for all $c, s \in \mathbb{R}$ (including
$c = 0$) and every $p \in \mathcal{D}_\mu \cap (1, \infty)$, $\nu_p(c X + s) = c\,\nu_p(X) + s$. -/
theorem pMean_map_affine_all {μ : Measure ℝ} [IsProbabilityMeasure μ] (c s : ℝ) {p : ℝ}
    (hp1 : 1 < p) (hp : p ∈ pMeanDomain μ) :
    pMean (μ.map (fun x ↦ c * x + s)) p = c * pMean μ p + s := by
  rcases eq_or_ne c 0 with rfl | hc
  · rw [show (fun x : ℝ ↦ (0 : ℝ) * x + s) = fun _ ↦ s by ext x; ring, Measure.map_const,
      measure_univ, one_smul, pMean_dirac s hp1.le]; ring
  · exact pMean_map_affine hc hp1 hp


/-- Full affine equivariance across all $c, s \in \mathbb{R}$ and all $p \in \mathcal{D}_\mu$
(including $p = 1$) for an atomless probability measure with unique median $m$:
$\nu_p(c X + s) = c\,\nu_p(X) + s$. -/
theorem pMean_map_affine_of_hasUniqueMedian {μ : Measure ℝ} [IsProbabilityMeasure μ]
    [NullSingletonClass μ] {m : ℝ} (hm : HasUniqueMedian μ m) (c s : ℝ) {p : ℝ}
    (hp : p ∈ pMeanDomain μ) :
    pMean (μ.map (fun x ↦ c * x + s)) p = c * pMean μ p + s := by
  rcases eq_or_lt_of_le (mem_pMeanDomain_iff.mp hp).1 with rfl | hp1
  · rcases lt_trichotomy c 0 with hc | rfl | hc
    · have hm' := hasUniqueMedian_iff.mp hm
      have : IsProbabilityMeasure (μ.map Neg.neg) :=
        Measure.isProbabilityMeasure_map_iff measurable_neg.aemeasurable |>.mpr inferInstance
      have hcdf_neg : ∀ x : ℝ, cdf (μ.map Neg.neg) x = 1 - cdf μ (-x) := by
        intro x
        rw [cdf_eq_real, cdf_eq_real, Measure.real, Measure.real,
          Measure.map_apply measurable_neg measurableSet_Iic,
          show Neg.neg ⁻¹' Iic x = Ici (-x) by ext y; simp]
        have hunion : μ.real (Iio (-x)) + μ.real (Ici (-x)) = 1 := by
          rw [← measureReal_union (Set.Iio_disjoint_Ici le_rfl) measurableSet_Ici,
            Set.Iio_union_Ici, probReal_univ]
        have hpt : μ.real (Iic (-x)) = μ.real (Iio (-x)) := by
          rw [← Iio_union_right, measureReal_union (by simp) (measurableSet_singleton _),
            measureReal_def μ {-x}, measure_singleton, ENNReal.toReal_zero, add_zero]
        rw [measureReal_def, measureReal_def] at hunion hpt
        linarith
      have hmed_neg : HasUniqueMedian (μ.map Neg.neg) (-m) := by
        rw [hasUniqueMedian_iff]
        refine ⟨by rw [hcdf_neg, neg_neg, hm'.1]; norm_num, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
        · rw [hcdf_neg]; linarith [hm'.2.2 (-x) (by linarith)]
        · rw [hcdf_neg]; linarith [hm'.2.1 (-x) (by linarith)]
      have hcomp : (fun x : ℝ ↦ c * x + s) = (fun y : ℝ ↦ (-c) * y + s) ∘ Neg.neg := by
        ext x; simp
      rw [hcomp, ← Measure.map_map ((measurable_const_mul (-c)).add_const s) measurable_neg,
        pMean_map_affine_one (neg_pos.mpr hc), pMean_one_eq_of_hasUniqueMedian hmed_neg,
        pMean_one_eq_of_hasUniqueMedian hm]
      ring
    · rw [show (fun x : ℝ ↦ (0 : ℝ) * x + s) = fun _ ↦ s by ext x; ring, Measure.map_const,
        measure_univ, one_smul, pMean_dirac s le_rfl]; ring
    · exact pMean_map_affine_one hc
  · exact pMean_map_affine_all c s hp1 hp


end Papers.arxiv_2209_11139

end
