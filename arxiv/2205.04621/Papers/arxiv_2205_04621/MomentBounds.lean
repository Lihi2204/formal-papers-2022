module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martina Cardone, Alex Dytso, Cynthia Rush,
   "Entropic CLT for Order Statistics", arXiv:2205.04621 (v1), https://arxiv.org/abs/2205.04621.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_04621.Defs
public import Mathlib.Analysis.Asymptotics.Defs
public import TauCeti.Probability.Distributions.OrderStatistic.Basic

import PaperLib.Analysis.SpecialFunctions.GammaRatioAsymp
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import TauCeti.Probability.Distributions.Beta.Basic

/-!
# Moment Bounds for Order Statistics and Asymptotic Ratio Limit

This module formalizes the quantile-tail moment bound, the general order-statistic moment bound,
and the counterexample and sharp asymptotic repair for the limiting constant in
`arXiv:2205.04621v1` (*Entropic CLT for Order Statistics* by Martina Cardone, Alex Dytso, and
Cynthia Rush).

## Main declarations

- `Papers.«arxiv-2205.04621».abs_quantile_rpow_le_lintegral_div_min` and
  `Papers.«arxiv-2205.04621».abs_quantile_le_moment_div_min`: quantile tail bound
  `|μ.quantile u| ≤ (E[|X|^r] / min u (1 - u)) ^ (1 / r)` (`lem:Bound_on_the_quantile_function`,
  `ISIT_2021_Extended_v4.tex:1181-1186`).
- `Papers.«arxiv-2205.04621».integrable_abs_quantile_rpow_betaMeasure`,
  `Papers.«arxiv-2205.04621».integral_abs_quantile_rpow_betaMeasure_le`,
  `Papers.«arxiv-2205.04621».lintegral_abs_quantile_rpow_betaMeasure_le`,
  `Papers.«arxiv-2205.04621».integrable_abs_orderStatistic_rpow`, and
  `Papers.«arxiv-2205.04621».integral_abs_orderStatistic_rpow_le`: moment bounds for quantile-Beta
  compositions and i.i.d. order statistics (`lem:BOund_On_Moments`,
  `ISIT_2021_Extended_v4.tex:419-433`).
- `Papers.«arxiv-2205.04621».not_tendsto_momentRatioCoeff_paper_half`: refutation of the paper's
  claimed limit `(p * (1 - p)) ^ (q / r)` in `eq:limit_of_C` at `p = 1 / 2`, `q = r = 1`
  (`ISIT_2021_Extended_v4.tex:436,1226`).
- `Papers.«arxiv-2205.04621».tendsto_momentRatioCoeff_of_tendsto_ratio`,
  `Papers.«arxiv-2205.04621».tendsto_momentRatioCoeff_rational`,
  `Papers.«arxiv-2205.04621».tendsto_momentRatioCoeff_floor`,
  `Papers.«arxiv-2205.04621».momentRatioCoeff_isBigO_of_tendsto_ratio`, and
  `Papers.«arxiv-2205.04621».momentRatioCoeff_isBigO_floor`: sharp repaired limit
  `(p * (1 - p)) ^ (-(q / r))` and `O(1)` bounds.

## Source correspondence

Corresponds to `ISIT_2021_Extended_v4.tex` (`arXiv:2205.04621v1`),
Section 2.2 (`lem:BOund_On_Moments`, `eq:limit_of_C`) and Appendices E-F (`app:BOund_On_Moments`,
`lem:Bound_on_the_quantile_function`, `app:AuxLemma`).

## Source formalization notes

In `eq:limit_of_C` (`ISIT_2021_Extended_v4.tex:436,1226`), the paper states that
`C_{n, pn, q, r} → (p * (1 - p)) ^ (q / r)`, with inverted signs in all three Gamma-ratio
asymptotics at line 1226. The true limit is `(p * (1 - p)) ^ (-(q / r))`;
`not_tendsto_momentRatioCoeff_paper_half` refutes the literal claim at `p = 1 / 2, q = r = 1`
(where `C_{2m, m, 1, 1} → 4 ≠ 1 / 4`), and `tendsto_momentRatioCoeff_of_tendsto_ratio` proves the
repaired limit.
-/

public section

namespace Papers.arxiv_2205_04621

open MeasureTheory ProbabilityTheory Real Set Filter Topology Asymptotics TauCeti
  TauCeti.Probability
open scoped ENNReal NNReal

/-! ### Quantile function tail bound (`lem:Bound_on_the_quantile_function`) -/

/-- Unconditional `ENNReal` quantile tail bound: for any probability measure `μ` on `ℝ`,
`r > 0`, and `u ∈ (0, 1)`, `|μ.quantile u| ^ r ≤ (∫⁻ x, |x| ^ r ∂μ) / min u (1 - u)` in
`ℝ≥0∞`. -/
theorem abs_quantile_rpow_le_lintegral_div_min {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {r : ℝ} (hr : 0 < r) {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    ENNReal.ofReal (|μ.quantile u| ^ r) ≤
      (∫⁻ x : ℝ, ENNReal.ofReal (|x| ^ r) ∂μ) / ENNReal.ofReal (min u (1 - u)) := by
  let g : ℝ → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (|x| ^ r)
  have hg_meas : Measurable g := by fun_prop
  have hmp : ∫⁻ t in Ioo (0 : ℝ) 1, g (μ.quantile t) = ∫⁻ x : ℝ, g x ∂μ :=
    (μ.measurePreserving_quantile).lintegral_comp hg_meas
  have hmin_pos : 0 < min u (1 - u) := lt_min hu0 (sub_pos.mpr hu1)
  have hmul_le : ENNReal.ofReal (min u (1 - u)) * g (μ.quantile u) ≤ ∫⁻ x : ℝ, g x ∂μ := by
    rcases le_or_gt u (cdf μ 0) with hu_cdf | hcdf_u
    · have hq0 : μ.quantile u ≤ 0 := (μ.quantile_le_iff hu0 hu1).mpr hu_cdf
      have hmono : ∀ t ∈ Ioo (0 : ℝ) u, g (μ.quantile u) ≤ g (μ.quantile t) := by
        intro t ht
        have ht01 : t ∈ Ioo (0 : ℝ) 1 := ⟨ht.1, ht.2.trans hu1⟩
        have hu01 : u ∈ Ioo (0 : ℝ) 1 := ⟨hu0, hu1⟩
        have hqt : μ.quantile t ≤ μ.quantile u := μ.monotoneOn_quantile ht01 hu01 ht.2.le
        have habs : |μ.quantile u| ≤ |μ.quantile t| := by
          rw [abs_of_nonpos hq0, abs_of_nonpos (hqt.trans hq0)]
          linarith
        exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (abs_nonneg _) habs hr.le)
      have hvol : (volume.restrict (Ioo (0 : ℝ) u)) univ = ENNReal.ofReal u := by
        rw [Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Ioo, sub_zero]
      calc
        ENNReal.ofReal (min u (1 - u)) * g (μ.quantile u)
            ≤ ENNReal.ofReal u * g (μ.quantile u) := by
          gcongr
          exact min_le_left u (1 - u)
        _ = ∫⁻ _ in Ioo (0 : ℝ) u, g (μ.quantile u) := by
          rw [setLIntegral_const, Real.volume_Ioo, sub_zero, mul_comm]
        _ ≤ ∫⁻ t in Ioo (0 : ℝ) u, g (μ.quantile t) := by
          refine setLIntegral_mono' measurableSet_Ioo fun t ht ↦ hmono t ht
        _ ≤ ∫⁻ t in Ioo (0 : ℝ) 1, g (μ.quantile t) :=
          lintegral_mono_set (Ioo_subset_Ioo_right hu1.le)
        _ = ∫⁻ x : ℝ, g x ∂μ := hmp
    · have hq0 : 0 < μ.quantile u := (μ.lt_quantile_iff hu0 hu1).mpr hcdf_u
      have hmono : ∀ t ∈ Ioo u 1, g (μ.quantile u) ≤ g (μ.quantile t) := by
        intro t ht
        have ht01 : t ∈ Ioo (0 : ℝ) 1 := ⟨hu0.trans ht.1, ht.2⟩
        have hu01 : u ∈ Ioo (0 : ℝ) 1 := ⟨hu0, hu1⟩
        have hqt : μ.quantile u ≤ μ.quantile t := μ.monotoneOn_quantile hu01 ht01 ht.1.le
        have habs : |μ.quantile u| ≤ |μ.quantile t| := by
          rw [abs_of_pos hq0, abs_of_pos (hq0.trans_le hqt)]
          exact hqt
        exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (abs_nonneg _) habs hr.le)
      calc
        ENNReal.ofReal (min u (1 - u)) * g (μ.quantile u)
            ≤ ENNReal.ofReal (1 - u) * g (μ.quantile u) := by
          gcongr
          exact min_le_right u (1 - u)
        _ = ∫⁻ _ in Ioo u 1, g (μ.quantile u) := by
          rw [setLIntegral_const, Real.volume_Ioo, mul_comm]
        _ ≤ ∫⁻ t in Ioo u 1, g (μ.quantile t) := by
          refine setLIntegral_mono' measurableSet_Ioo fun t ht ↦ hmono t ht
        _ ≤ ∫⁻ t in Ioo (0 : ℝ) 1, g (μ.quantile t) :=
          lintegral_mono_set (Ioo_subset_Ioo_left hu0.le)
        _ = ∫⁻ x : ℝ, g x ∂μ := hmp
  rw [ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr hmin_pos).ne')
    (Or.inl ENNReal.ofReal_ne_top)]
  simpa [mul_comm] using hmul_le

/-- Pointwise quantile tail bound (`lem:Bound_on_the_quantile_function`,
`ISIT_2021_Extended_v4.tex:1181-1186`): for any probability measure `μ` with finite `r`-th
absolute moment (`r > 0`) and any `u ∈ (0, 1)`,
`|μ.quantile u| ≤ ((∫ x, |x| ^ r ∂μ) / min u (1 - u)) ^ (1 / r)`. -/
theorem abs_quantile_le_moment_div_min {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {r : ℝ} (hr : 0 < r) (hint : Integrable (fun x : ℝ ↦ |x| ^ r) μ)
    {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    |μ.quantile u| ≤ ((∫ x : ℝ, |x| ^ r ∂μ) / min u (1 - u)) ^ (1 / r) := by
  have hmin_pos : 0 < min u (1 - u) := lt_min hu0 (sub_pos.mpr hu1)
  have hint_nn : 0 ≤ ∫ x : ℝ, |x| ^ r ∂μ :=
    integral_nonneg fun x ↦ Real.rpow_nonneg (abs_nonneg x) r
  have hle_enn := abs_quantile_rpow_le_lintegral_div_min (μ := μ) hr hu0 hu1
  rw [← ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all _ fun x ↦ Real.rpow_nonneg (abs_nonneg x) r),
    ← ENNReal.ofReal_div_of_pos hmin_pos,
    ENNReal.ofReal_le_ofReal_iff (div_nonneg hint_nn hmin_pos.le)] at hle_enn
  have hrpow := Real.rpow_le_rpow (Real.rpow_nonneg (abs_nonneg _) r) hle_enn
    (one_div_pos.mpr hr).le
  rw [one_div, Real.rpow_rpow_inv (abs_nonneg _) hr.ne'] at hrpow
  rw [one_div]
  exact hrpow

/-! ### Moment bounds for Beta-quantile compositions and order statistics -/

private theorem rpow_neg_min_le_mul {u s : ℝ} (hu0 : 0 < u) (hu1 : u < 1) (hs : 0 ≤ s) :
    (min u (1 - u)) ^ (-s) ≤ u ^ (-s) * (1 - u) ^ (-s) := by
  have h1u : 0 < 1 - u := sub_pos.mpr hu1
  have hmul_pos : 0 < u * (1 - u) := mul_pos hu0 h1u
  have hmul_le_min : u * (1 - u) ≤ min u (1 - u) :=
    le_min (mul_le_of_le_one_right hu0.le (by linarith))
      (mul_le_of_le_one_left h1u.le hu1.le)
  have h1 : (min u (1 - u)) ^ (-s) ≤ (u * (1 - u)) ^ (-s) :=
    Real.rpow_le_rpow_of_nonpos hmul_pos hmul_le_min (neg_nonpos.mpr hs)
  rwa [Real.mul_rpow hu0.le h1u.le] at h1

/-- Positivity of `momentRatioCoeff n k q r` in the finite moment regime `1 ≤ k ≤ n`,
`q / r < k`, and `q / r - 1 < n - k`. -/
theorem momentRatioCoeff_pos {n k : ℕ} {q r : ℝ} (hk : 1 ≤ k) (hkn : k ≤ n)
    (hk_gt : q / r < (k : ℝ)) (hnk_gt : q / r - 1 < (n : ℝ) - (k : ℝ)) :
    0 < momentRatioCoeff n k q r := by
  rw [momentRatioCoeff_def]
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hnk_pos : (0 : ℝ) < (n : ℝ) - (k : ℝ) + 1 := by
    have : (k : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hkn
    linarith
  have hk_qr_pos : 0 < (k : ℝ) - q / r := sub_pos.mpr hk_gt
  have hnk_qr_pos : 0 < (n : ℝ) - (k : ℝ) - q / r + 1 := by linarith
  have hn_2qr_pos : 0 < (n : ℝ) - 2 * q / r + 1 := by
    rw [show 2 * q / r = 2 * (q / r) by ring]
    linarith
  exact div_pos
    (mul_pos (mul_pos (Real.Gamma_pos_of_pos hn_pos) (Real.Gamma_pos_of_pos hk_qr_pos))
      (Real.Gamma_pos_of_pos hnk_qr_pos))
    (mul_pos (mul_pos (Real.Gamma_pos_of_pos hn_2qr_pos) (Real.Gamma_pos_of_pos hk_pos))
      (Real.Gamma_pos_of_pos hnk_pos))

private theorem beta_div_beta_eq_momentRatioCoeff {n k : ℕ} {q r : ℝ}
    (hk : 1 ≤ k) (hkn : k ≤ n) (hk_gt : q / r < (k : ℝ))
    (hnk_gt : q / r - 1 < (n : ℝ) - (k : ℝ)) :
    beta ((k : ℝ) + -(q / r)) (((n + 1 - k : ℕ) : ℝ) + -(q / r)) /
        beta (k : ℝ) ((n + 1 - k : ℕ) : ℝ) =
      momentRatioCoeff n k q r := by
  have hcast : ((n + 1 - k : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) + 1 := by
    have hk_le : k ≤ n + 1 := hkn.trans (Nat.le_succ n)
    rw [Nat.cast_sub hk_le, Nat.cast_add, Nat.cast_one]
    ring
  rw [beta, beta, hcast, momentRatioCoeff_def]
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hnk_pos : (0 : ℝ) < (n : ℝ) - (k : ℝ) + 1 := by
    have : (k : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hkn
    linarith
  have hk_qr_pos : 0 < (k : ℝ) - q / r := sub_pos.mpr hk_gt
  have hnk_qr_pos : 0 < (n : ℝ) - (k : ℝ) - q / r + 1 := by linarith
  have hn_2qr_pos : 0 < (n : ℝ) - 2 * q / r + 1 := by
    rw [show 2 * q / r = 2 * (q / r) by ring]
    linarith
  have hadd1 : (k : ℝ) + -(q / r) + ((n : ℝ) - (k : ℝ) + 1 + -(q / r)) =
      (n : ℝ) - 2 * q / r + 1 := by ring
  have hadd2 : (k : ℝ) + ((n : ℝ) - (k : ℝ) + 1) = (n : ℝ) + 1 := by ring
  have hk1 : (k : ℝ) + -(q / r) = (k : ℝ) - q / r := by ring
  have hk2 : (n : ℝ) - (k : ℝ) + 1 + -(q / r) = (n : ℝ) - (k : ℝ) - q / r + 1 := by ring
  rw [hadd1, hadd2, hk1, hk2]
  have hg1 : Real.Gamma ((n : ℝ) - 2 * q / r + 1) ≠ 0 := (Real.Gamma_pos_of_pos hn_2qr_pos).ne'
  have hg2 : Real.Gamma (k : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos hk_pos).ne'
  have hg3 : Real.Gamma ((n : ℝ) - (k : ℝ) + 1) ≠ 0 := (Real.Gamma_pos_of_pos hnk_pos).ne'
  have hg4 : Real.Gamma ((n : ℝ) + 1) ≠ 0 := (Real.Gamma_pos_of_pos hn_pos).ne'
  field_simp [hg1, hg2, hg3, hg4]

/-- Integrability of `u ↦ |μ.quantile u| ^ q` under `betaMeasure k (n + 1 - k)` when
`μ` has finite `r`-th absolute moment, `q / r < k`, and `q / r - 1 < n - k`
(`lem:BOund_On_Moments`, `ISIT_2021_Extended_v4.tex:419-433`). -/
theorem integrable_abs_quantile_rpow_betaMeasure {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {q r : ℝ} (hq : 0 < q) (hr : 0 < r) (hint : Integrable (fun x : ℝ ↦ |x| ^ r) μ)
    {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    (hk_gt : q / r < (k : ℝ)) (hnk_gt : q / r - 1 < (n : ℝ) - (k : ℝ)) :
    Integrable (fun u : ℝ ↦ |μ.quantile u| ^ q)
      (betaMeasure (k : ℝ) ((n + 1 - k : ℕ) : ℝ)) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hnk_pos : (0 : ℝ) < ((n + 1 - k : ℕ) : ℝ) := by
    have : 0 < n + 1 - k := by omega
    exact Nat.cast_pos.mpr this
  have hnk_gt' : 0 < ((n + 1 - k : ℕ) : ℝ) + -(q / r) := by
    have hk_le : k ≤ n + 1 := hkn.trans (Nat.le_succ n)
    rw [Nat.cast_sub hk_le, Nat.cast_add, Nat.cast_one]
    linarith
  have hint_beta : Integrable (fun u : ℝ ↦ u ^ (-(q / r)) * (1 - u) ^ (-(q / r)))
      (betaMeasure (k : ℝ) ((n + 1 - k : ℕ) : ℝ)) :=
    (TauCeti.Probability.integrable_rpow_mul_one_sub_rpow_betaMeasure_iff hk_pos hnk_pos).mpr
      ⟨by linarith, hnk_gt'⟩
  let M : ℝ := ∫ x : ℝ, |x| ^ r ∂μ
  have hM : 0 ≤ M := integral_nonneg fun x ↦ Real.rpow_nonneg (abs_nonneg x) r
  have hint_dom : Integrable (fun u : ℝ ↦ M ^ (q / r) * (u ^ (-(q / r)) * (1 - u) ^ (-(q / r))))
      (betaMeasure (k : ℝ) ((n + 1 - k : ℕ) : ℝ)) :=
    hint_beta.const_mul (M ^ (q / r))
  refine hint_dom.mono' ?_ ?_
  · exact
      ((continuous_abs.measurable.comp μ.measurable_quantile).pow_const q).aestronglyMeasurable
  · filter_upwards [ae_mem_Ioo_betaMeasure (k : ℝ) ((n + 1 - k : ℕ) : ℝ)] with u hu
    have hq_le := abs_quantile_le_moment_div_min hr hint hu.1 hu.2
    have hmin_pos : 0 < min u (1 - u) := lt_min hu.1 (sub_pos.mpr hu.2)
    have hpow := Real.rpow_le_rpow (abs_nonneg _) hq_le hq.le
    rw [← Real.rpow_mul (div_nonneg hM hmin_pos.le), one_div_mul_eq_div,
      Real.div_rpow hM hmin_pos.le, div_eq_mul_inv,
      ← Real.rpow_neg hmin_pos.le] at hpow
    have hmin_rpow := rpow_neg_min_le_mul hu.1 hu.2 (div_pos hq hr).le
    have hnorm : ‖|μ.quantile u| ^ q‖ = |μ.quantile u| ^ q :=
      Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) q)
    rw [hnorm]
    exact hpow.trans (mul_le_mul_of_nonneg_left hmin_rpow (Real.rpow_nonneg hM _))

/-- Moment upper bound for `μ.quantile` under `betaMeasure k (n + 1 - k)`
(`lem:BOund_On_Moments`, `ISIT_2021_Extended_v4.tex:419-433`): when `q / r < k` and
`q / r - 1 < n - k`, `∫ u, |μ.quantile u| ^ q ∂betaMeasure k (n + 1 - k)` is at most
`momentRatioCoeff n k q r * (E[|X|^r])^(q/r)`. -/
theorem integral_abs_quantile_rpow_betaMeasure_le {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {q r : ℝ} (hq : 0 < q) (hr : 0 < r) (hint : Integrable (fun x : ℝ ↦ |x| ^ r) μ)
    {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    (hk_gt : q / r < (k : ℝ)) (hnk_gt : q / r - 1 < (n : ℝ) - (k : ℝ)) :
    ∫ u : ℝ, |μ.quantile u| ^ q ∂betaMeasure (k : ℝ) ((n + 1 - k : ℕ) : ℝ) ≤
      momentRatioCoeff n k q r * (∫ x : ℝ, |x| ^ r ∂μ) ^ (q / r) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hnk_pos : (0 : ℝ) < ((n + 1 - k : ℕ) : ℝ) := by
    have : 0 < n + 1 - k := by omega
    exact Nat.cast_pos.mpr this
  have hnk_gt' : 0 < ((n + 1 - k : ℕ) : ℝ) + -(q / r) := by
    have hk_le : k ≤ n + 1 := hkn.trans (Nat.le_succ n)
    rw [Nat.cast_sub hk_le, Nat.cast_add, Nat.cast_one]
    linarith
  have hint_lhs := integrable_abs_quantile_rpow_betaMeasure hq hr hint hk hkn hk_gt hnk_gt
  have hint_beta : Integrable (fun u : ℝ ↦ u ^ (-(q / r)) * (1 - u) ^ (-(q / r)))
      (betaMeasure (k : ℝ) ((n + 1 - k : ℕ) : ℝ)) :=
    (TauCeti.Probability.integrable_rpow_mul_one_sub_rpow_betaMeasure_iff hk_pos hnk_pos).mpr
      ⟨by linarith, hnk_gt'⟩
  let M : ℝ := ∫ x : ℝ, |x| ^ r ∂μ
  have hM : 0 ≤ M := integral_nonneg fun x ↦ Real.rpow_nonneg (abs_nonneg x) r
  have hint_rhs : Integrable (fun u : ℝ ↦ M ^ (q / r) * (u ^ (-(q / r)) * (1 - u) ^ (-(q / r))))
      (betaMeasure (k : ℝ) ((n + 1 - k : ℕ) : ℝ)) :=
    hint_beta.const_mul (M ^ (q / r))
  have hae : ∀ᵐ u ∂betaMeasure (k : ℝ) ((n + 1 - k : ℕ) : ℝ),
      |μ.quantile u| ^ q ≤ M ^ (q / r) * (u ^ (-(q / r)) * (1 - u) ^ (-(q / r))) := by
    filter_upwards [ae_mem_Ioo_betaMeasure (k : ℝ) ((n + 1 - k : ℕ) : ℝ)] with u hu
    have hq_le := abs_quantile_le_moment_div_min hr hint hu.1 hu.2
    have hmin_pos : 0 < min u (1 - u) := lt_min hu.1 (sub_pos.mpr hu.2)
    have hpow := Real.rpow_le_rpow (abs_nonneg _) hq_le hq.le
    rw [← Real.rpow_mul (div_nonneg hM hmin_pos.le), one_div_mul_eq_div,
      Real.div_rpow hM hmin_pos.le, div_eq_mul_inv, ← Real.rpow_neg hmin_pos.le] at hpow
    exact hpow.trans (mul_le_mul_of_nonneg_left
      (rpow_neg_min_le_mul hu.1 hu.2 (div_pos hq hr).le) (Real.rpow_nonneg hM _))
  calc
    ∫ u : ℝ, |μ.quantile u| ^ q ∂betaMeasure (k : ℝ) ((n + 1 - k : ℕ) : ℝ)
        ≤ ∫ u : ℝ, M ^ (q / r) * (u ^ (-(q / r)) * (1 - u) ^ (-(q / r)))
            ∂betaMeasure (k : ℝ) ((n + 1 - k : ℕ) : ℝ) :=
      integral_mono_ae hint_lhs hint_rhs hae
    _ = M ^ (q / r) * ∫ u : ℝ, u ^ (-(q / r)) * (1 - u) ^ (-(q / r))
          ∂betaMeasure (k : ℝ) ((n + 1 - k : ℕ) : ℝ) :=
      integral_const_mul _ _
    _ = M ^ (q / r) * (beta ((k : ℝ) + -(q / r)) (((n + 1 - k : ℕ) : ℝ) + -(q / r)) /
          beta (k : ℝ) ((n + 1 - k : ℕ) : ℝ)) := by
      rw [TauCeti.Probability.integral_rpow_mul_one_sub_rpow_betaMeasure hk_pos hnk_pos
        (by linarith) hnk_gt']
    _ = momentRatioCoeff n k q r * M ^ (q / r) := by
      rw [beta_div_beta_eq_momentRatioCoeff hk hkn hk_gt hnk_gt, mul_comm]

/-- Unconditional `EReal` moment bound for `μ.quantile` under `betaMeasure k (n + 1 - k)`
for all `1 ≤ k ≤ n` (`lem:BOund_On_Moments`, `ISIT_2021_Extended_v4.tex:419-433`), without
assuming finiteness of the `r`-th moment. -/
theorem lintegral_abs_quantile_rpow_betaMeasure_le_of_lintegral
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {q r : ℝ} (hq : 0 < q) (hr : 0 < r)
    {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    ((∫⁻ u : ℝ, ENNReal.ofReal (|μ.quantile u| ^ q)
        ∂betaMeasure (k : ℝ) ((n + 1 - k : ℕ) : ℝ) : ℝ≥0∞) : EReal) ≤
      momentRatioBound n k q r *
        (((∫⁻ x : ℝ, ENNReal.ofReal (|x| ^ r) ∂μ) ^ (q / r) : ℝ≥0∞) : EReal) := by
  let Mr : ℝ≥0∞ := ∫⁻ x : ℝ, ENNReal.ofReal (|x| ^ r) ∂μ
  have hqr : 0 < q / r := div_pos hq hr
  rcases eq_or_ne Mr 0 with hMr0 | hMr_ne0
  · have hq0 : ∀ u ∈ Ioo (0 : ℝ) 1, |μ.quantile u| ^ q = 0 := by
      intro u hu
      have h1 := abs_quantile_rpow_le_lintegral_div_min (μ := μ) hr hu.1 hu.2
      simp only [Mr] at hMr0
      rw [hMr0, ENNReal.zero_div, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at h1
      have hr0 : |μ.quantile u| = 0 := by
        by_contra hne
        have hpos : 0 < |μ.quantile u| ^ r :=
          Real.rpow_pos_of_pos (lt_of_le_of_ne (abs_nonneg _) (Ne.symm hne)) r
        linarith
      rw [hr0]
      exact Real.zero_rpow hq.ne'
    have hlhs : ∫⁻ u : ℝ, ENNReal.ofReal (|μ.quantile u| ^ q)
        ∂betaMeasure (k : ℝ) ((n + 1 - k : ℕ) : ℝ) = 0 := by
      rw [lintegral_eq_zero_iff (by fun_prop)]
      filter_upwards [ae_mem_Ioo_betaMeasure (k : ℝ) ((n + 1 - k : ℕ) : ℝ)] with u hu
      simp [hq0 u hu]
    have hpow0 : Mr ^ (q / r) = 0 := by
      rw [hMr0, ENNReal.zero_rpow_of_pos hqr]
    rw [hlhs, hpow0, ENNReal.toEReal_zero, mul_zero]
  · rcases eq_or_ne Mr ⊤ with hMr_top | hMr_lt_top
    · have hpow_top : Mr ^ (q / r) = ⊤ := by
        rw [hMr_top, ENNReal.top_rpow_of_pos hqr]
      change ((∫⁻ u : ℝ, ENNReal.ofReal (|μ.quantile u| ^ q)
          ∂betaMeasure (k : ℝ) ((n + 1 - k : ℕ) : ℝ) : ℝ≥0∞) : EReal) ≤
        momentRatioBound n k q r * ((Mr ^ (q / r) : ℝ≥0∞) : EReal)
      rw [hpow_top, EReal.coe_ennreal_top]
      by_cases hcond : q / r < (k : ℝ) ∧ q / r - 1 < (n : ℝ) - (k : ℝ)
      · rw [momentRatioBound_of_lt hcond.1 hcond.2,
          EReal.mul_top_of_pos (EReal.coe_pos.mpr (momentRatioCoeff_pos hk hkn hcond.1 hcond.2))]
        exact le_top
      · rw [momentRatioBound_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hcond),
          EReal.top_mul_top]
        exact le_top
    · have hpow_pos : 0 < Mr ^ (q / r) :=
        ENNReal.rpow_pos (pos_iff_ne_zero.mpr hMr_ne0) hMr_lt_top
      by_cases hcond : q / r < (k : ℝ) ∧ q / r - 1 < (n : ℝ) - (k : ℝ)
      · rw [momentRatioBound_of_lt hcond.1 hcond.2]
        have hint : Integrable (fun x : ℝ ↦ |x| ^ r) μ := by
          refine ⟨(by fun_prop : Measurable fun x : ℝ ↦ |x| ^ r).aestronglyMeasurable, ?_⟩
          refine lt_top_iff_ne_top.mpr ?_
          simpa only [HasFiniteIntegral, Real.eNorm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) r)]
            using hMr_lt_top
        have hint_q :=
          integrable_abs_quantile_rpow_betaMeasure hq hr hint hk hkn hcond.1 hcond.2
        have hle :=
          integral_abs_quantile_rpow_betaMeasure_le hq hr hint hk hkn hcond.1 hcond.2
        have hlhs_eq :
            ∫⁻ u : ℝ, ENNReal.ofReal (|μ.quantile u| ^ q)
                ∂betaMeasure (k : ℝ) ((n + 1 - k : ℕ) : ℝ) =
              ENNReal.ofReal (∫ u : ℝ, |μ.quantile u| ^ q
                ∂betaMeasure (k : ℝ) ((n + 1 - k : ℕ) : ℝ)) :=
          (ofReal_integral_eq_lintegral_ofReal hint_q
            (ae_of_all _ fun u ↦ Real.rpow_nonneg (abs_nonneg _) q)).symm
        have hMr_eq : Mr = ENNReal.ofReal (∫ x : ℝ, |x| ^ r ∂μ) :=
          (ofReal_integral_eq_lintegral_ofReal hint
            (ae_of_all _ fun x ↦ Real.rpow_nonneg (abs_nonneg _) r)).symm
        have hint_nn : 0 ≤ ∫ x : ℝ, |x| ^ r ∂μ :=
          integral_nonneg fun x ↦ Real.rpow_nonneg (abs_nonneg x) r
        have hint_q_nn : 0 ≤ ∫ u : ℝ, |μ.quantile u| ^ q
            ∂betaMeasure (k : ℝ) ((n + 1 - k : ℕ) : ℝ) :=
          integral_nonneg fun u ↦ Real.rpow_nonneg (abs_nonneg _) q
        change ((∫⁻ u : ℝ, ENNReal.ofReal (|μ.quantile u| ^ q)
            ∂betaMeasure (k : ℝ) ((n + 1 - k : ℕ) : ℝ) : ℝ≥0∞) : EReal) ≤
          (momentRatioCoeff n k q r : EReal) * ((Mr ^ (q / r) : ℝ≥0∞) : EReal)
        rw [hlhs_eq, hMr_eq, ENNReal.ofReal_rpow_of_nonneg hint_nn hqr.le,
          EReal.coe_ennreal_ofReal, EReal.coe_ennreal_ofReal,
          max_eq_left hint_q_nn, max_eq_left (Real.rpow_nonneg hint_nn _), ← EReal.coe_mul]
        exact EReal.coe_le_coe_iff.mpr hle
      · have hmb : momentRatioBound n k q r = ⊤ := by
          rw [momentRatioBound_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hcond)]
        rw [hmb, EReal.top_mul_of_pos (EReal.coe_ennreal_pos.mpr hpow_pos)]
        exact le_top

/-- Extended-real two-branch moment bound for `μ.quantile` under `betaMeasure k (n + 1 - k)`
for all `1 ≤ k ≤ n` (`lem:BOund_On_Moments`, `ISIT_2021_Extended_v4.tex:419-433`). -/
theorem lintegral_abs_quantile_rpow_betaMeasure_le {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {q r : ℝ} (hq : 0 < q) (hr : 0 < r) (hint : Integrable (fun x : ℝ ↦ |x| ^ r) μ)
    {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    ((∫⁻ u : ℝ, ENNReal.ofReal (|μ.quantile u| ^ q)
        ∂betaMeasure (k : ℝ) ((n + 1 - k : ℕ) : ℝ) : ℝ≥0∞) : EReal) ≤
      momentRatioBound n k q r * (((∫ x : ℝ, |x| ^ r ∂μ) ^ (q / r) : ℝ) : EReal) := by
  have hint_nn : 0 ≤ ∫ x : ℝ, |x| ^ r ∂μ :=
    integral_nonneg fun x ↦ Real.rpow_nonneg (abs_nonneg x) r
  have hMr_eq : ∫⁻ x : ℝ, ENNReal.ofReal (|x| ^ r) ∂μ = ENNReal.ofReal (∫ x : ℝ, |x| ^ r ∂μ) :=
    (ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all _ fun x ↦ Real.rpow_nonneg (abs_nonneg _) r)).symm
  have h := lintegral_abs_quantile_rpow_betaMeasure_le_of_lintegral (μ := μ) hq hr hk hkn
  rwa [hMr_eq, ENNReal.ofReal_rpow_of_nonneg hint_nn (div_pos hq hr).le,
    EReal.coe_ennreal_ofReal, max_eq_left (Real.rpow_nonneg hint_nn _)] at h

private theorem beta_params_eq {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    ((⟨k - 1, by omega⟩ : Fin n) : ℝ) + 1 = (k : ℝ) ∧
      (n : ℝ) - ((⟨k - 1, by omega⟩ : Fin n) : ℝ) = ((n + 1 - k : ℕ) : ℝ) := by
  have hk1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
    rw [Nat.cast_sub hk, Nat.cast_one]
  have hnk : ((n + 1 - k : ℕ) : ℝ) = (n : ℝ) + 1 - (k : ℝ) := by
    rw [Nat.cast_sub (hkn.trans (Nat.le_succ n))]
    push_cast
    ring
  constructor
  · simp [hk1]
  · simp [hk1, hnk]
    ring

/-- Integrability of the `q`-th absolute moment of the `k`-th order statistic (`1 ≤ k ≤ n`)
of an i.i.d. sample with parent law `μ` having finite `r`-th moment (`q / r < k` and
`q / r - 1 < n - k`; `lem:BOund_On_Moments`, `ISIT_2021_Extended_v4.tex:419-433`). -/
theorem integrable_abs_orderStatistic_rpow {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {n k : ℕ} {X : Fin n → Ω → ℝ}
    (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) μ P)
    {q r : ℝ} (hq : 0 < q) (hr : 0 < r) (hint : Integrable (fun x : ℝ ↦ |x| ^ r) μ)
    (hk : 1 ≤ k) (hkn : k ≤ n)
    (hk_gt : q / r < (k : ℝ)) (hnk_gt : q / r - 1 < (n : ℝ) - (k : ℝ)) :
    Integrable (fun ω ↦ |orderStatistic ⟨k - 1, by omega⟩ (fun i ↦ X i ω)| ^ q) P := by
  have hlaw_os :=
    hasLaw_orderStatistic_iid_map_betaMeasure_quantile hindep hlaw ⟨k - 1, by omega⟩
  obtain ⟨hp1, hp2⟩ := beta_params_eq hk hkn
  rw [hp1, hp2] at hlaw_os
  have hint_q := integrable_abs_quantile_rpow_betaMeasure hq hr hint hk hkn hk_gt hnk_gt
  have hg_meas : Measurable (fun x : ℝ ↦ |x| ^ q) := by fun_prop
  have hint_map : Integrable (fun x : ℝ ↦ |x| ^ q)
      ((betaMeasure (k : ℝ) ((n + 1 - k : ℕ) : ℝ)).map μ.quantile) :=
    (integrable_map_measure hg_meas.aestronglyMeasurable μ.measurable_quantile.aemeasurable).mpr
      hint_q
  rw [← hlaw_os.map_eq] at hint_map
  exact (integrable_map_measure hg_meas.aestronglyMeasurable hlaw_os.aemeasurable).mp hint_map

/-- Moment upper bound for the `k`-th order statistic (`1 ≤ k ≤ n`) of an i.i.d. sample with
parent law `μ` (`lem:BOund_On_Moments`, `ISIT_2021_Extended_v4.tex:419-433`). -/
theorem integral_abs_orderStatistic_rpow_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {n k : ℕ} {X : Fin n → Ω → ℝ}
    (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) μ P)
    {q r : ℝ} (hq : 0 < q) (hr : 0 < r) (hint : Integrable (fun x : ℝ ↦ |x| ^ r) μ)
    (hk : 1 ≤ k) (hkn : k ≤ n)
    (hk_gt : q / r < (k : ℝ)) (hnk_gt : q / r - 1 < (n : ℝ) - (k : ℝ)) :
    ∫ ω, |orderStatistic ⟨k - 1, by omega⟩ (fun i ↦ X i ω)| ^ q ∂P ≤
      momentRatioCoeff n k q r * (∫ x : ℝ, |x| ^ r ∂μ) ^ (q / r) := by
  have hlaw_os :=
    hasLaw_orderStatistic_iid_map_betaMeasure_quantile hindep hlaw ⟨k - 1, by omega⟩
  obtain ⟨hp1, hp2⟩ := beta_params_eq hk hkn
  rw [hp1, hp2] at hlaw_os
  have hg_meas : AEStronglyMeasurable (fun x : ℝ ↦ |x| ^ q)
      ((betaMeasure (k : ℝ) ((n + 1 - k : ℕ) : ℝ)).map μ.quantile) := by
    fun_prop
  have heq : ∫ ω, |orderStatistic ⟨k - 1, by omega⟩ (fun i ↦ X i ω)| ^ q ∂P =
      ∫ u : ℝ, |μ.quantile u| ^ q ∂betaMeasure (k : ℝ) ((n + 1 - k : ℕ) : ℝ) := by
    calc
      ∫ ω, |orderStatistic ⟨k - 1, by omega⟩ (fun i ↦ X i ω)| ^ q ∂P
          = ∫ x : ℝ, |x| ^ q ∂(P.map fun ω ↦ orderStatistic ⟨k - 1, by omega⟩ (fun i ↦ X i ω)) :=
        (integral_map hlaw_os.aemeasurable (hlaw_os.map_eq ▸ hg_meas)).symm
      _ = ∫ x : ℝ, |x| ^ q ∂((betaMeasure (k : ℝ) ((n + 1 - k : ℕ) : ℝ)).map μ.quantile) := by
        rw [hlaw_os.map_eq]
      _ = ∫ u : ℝ, |μ.quantile u| ^ q ∂betaMeasure (k : ℝ) ((n + 1 - k : ℕ) : ℝ) :=
        integral_map μ.measurable_quantile.aemeasurable hg_meas
  rw [heq]
  exact integral_abs_quantile_rpow_betaMeasure_le hq hr hint hk hkn hk_gt hnk_gt

/-- Unconditional `EReal` moment bound for the `k`-th order statistic (`1 ≤ k ≤ n`) of an i.i.d.
sample (`lem:BOund_On_Moments`, `ISIT_2021_Extended_v4.tex:419-433`). -/
theorem lintegral_abs_orderStatistic_rpow_le_of_lintegral {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {n k : ℕ} {X : Fin n → Ω → ℝ}
    (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) μ P)
    {q r : ℝ} (hq : 0 < q) (hr : 0 < r) (hk : 1 ≤ k) (hkn : k ≤ n) :
    ((∫⁻ ω, ENNReal.ofReal (|orderStatistic ⟨k - 1, by omega⟩ (fun i ↦ X i ω)| ^ q)
        ∂P : ℝ≥0∞) : EReal) ≤
      momentRatioBound n k q r *
        (((∫⁻ x : ℝ, ENNReal.ofReal (|x| ^ r) ∂μ) ^ (q / r) : ℝ≥0∞) : EReal) := by
  have hlaw_os :=
    hasLaw_orderStatistic_iid_map_betaMeasure_quantile hindep hlaw ⟨k - 1, by omega⟩
  obtain ⟨hp1, hp2⟩ := beta_params_eq hk hkn
  rw [hp1, hp2] at hlaw_os
  have hg_meas : Measurable (fun x : ℝ ↦ ENNReal.ofReal (|x| ^ q)) := by fun_prop
  have heq : ∫⁻ ω, ENNReal.ofReal (|orderStatistic ⟨k - 1, by omega⟩ (fun i ↦ X i ω)| ^ q) ∂P =
      ∫⁻ u : ℝ, ENNReal.ofReal (|μ.quantile u| ^ q)
        ∂betaMeasure (k : ℝ) ((n + 1 - k : ℕ) : ℝ) := by
    calc
      ∫⁻ ω, ENNReal.ofReal (|orderStatistic ⟨k - 1, by omega⟩ (fun i ↦ X i ω)| ^ q) ∂P
          = ∫⁻ x : ℝ, ENNReal.ofReal (|x| ^ q)
              ∂(P.map fun ω ↦ orderStatistic ⟨k - 1, by omega⟩ (fun i ↦ X i ω)) :=
        (lintegral_map' hg_meas.aemeasurable hlaw_os.aemeasurable).symm
      _ = ∫⁻ x : ℝ, ENNReal.ofReal (|x| ^ q)
            ∂((betaMeasure (k : ℝ) ((n + 1 - k : ℕ) : ℝ)).map μ.quantile) := by
        rw [hlaw_os.map_eq]
      _ = ∫⁻ u : ℝ, ENNReal.ofReal (|μ.quantile u| ^ q)
            ∂betaMeasure (k : ℝ) ((n + 1 - k : ℕ) : ℝ) :=
        lintegral_map hg_meas μ.measurable_quantile
  rw [heq]
  exact lintegral_abs_quantile_rpow_betaMeasure_le_of_lintegral hq hr hk hkn

/-- Extended-real two-branch moment bound for the `k`-th order statistic (`1 ≤ k ≤ n`) of an
i.i.d. sample with parent law `μ` having finite `r`-th moment (`lem:BOund_On_Moments`,
`ISIT_2021_Extended_v4.tex:419-433`). -/
theorem lintegral_abs_orderStatistic_rpow_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {n k : ℕ} {X : Fin n → Ω → ℝ}
    (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) μ P)
    {q r : ℝ} (hq : 0 < q) (hr : 0 < r) (hint : Integrable (fun x : ℝ ↦ |x| ^ r) μ)
    (hk : 1 ≤ k) (hkn : k ≤ n) :
    ((∫⁻ ω, ENNReal.ofReal (|orderStatistic ⟨k - 1, by omega⟩ (fun i ↦ X i ω)| ^ q)
        ∂P : ℝ≥0∞) : EReal) ≤
      momentRatioBound n k q r * (((∫ x : ℝ, |x| ^ r ∂μ) ^ (q / r) : ℝ) : EReal) := by
  have hint_nn : 0 ≤ ∫ x : ℝ, |x| ^ r ∂μ :=
    integral_nonneg fun x ↦ Real.rpow_nonneg (abs_nonneg x) r
  have hMr_eq : ∫⁻ x : ℝ, ENNReal.ofReal (|x| ^ r) ∂μ = ENNReal.ofReal (∫ x : ℝ, |x| ^ r ∂μ) :=
    (ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all _ fun x ↦ Real.rpow_nonneg (abs_nonneg _) r)).symm
  have h := lintegral_abs_orderStatistic_rpow_le_of_lintegral hindep hlaw hq hr hk hkn
  rwa [hMr_eq, ENNReal.ofReal_rpow_of_nonneg hint_nn (div_pos hq hr).le,
    EReal.coe_ennreal_ofReal, max_eq_left (Real.rpow_nonneg hint_nn _)] at h

/-! ### Counterexample and sharp asymptotic repair of `eq:limit_of_C` -/

/-- Exact limit `C_{2m, m, 1, 1} → 4` as `m → ∞`. -/
theorem tendsto_momentRatioCoeff_paper_half :
    Tendsto (fun m : ℕ ↦ momentRatioCoeff (2 * m) m 1 1) atTop (𝓝 (4 : ℝ)) := by
  have hev : ∀ᶠ m : ℕ in atTop,
      momentRatioCoeff (2 * m) m 1 1 = 4 + 2 / ((m : ℝ) - 1) := by
    refine eventually_atTop.mpr ⟨2, fun m hm ↦ ?_⟩
    have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
    have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm
      linarith
    have h2m1_pos : (0 : ℝ) < 2 * (m : ℝ) - 1 := by linarith
    have hg_2m1 : Real.Gamma (2 * (m : ℝ) - 1) ≠ 0 := (Real.Gamma_pos_of_pos h2m1_pos).ne'
    have hg_m1 : Real.Gamma ((m : ℝ) - 1) ≠ 0 := (Real.Gamma_pos_of_pos hm1_pos).ne'
    have hg_m : Real.Gamma (m : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos hm_pos).ne'
    have hG_2m1 : Real.Gamma ((2 * m : ℕ) + 1 : ℝ) =
        2 * (m : ℝ) * (2 * (m : ℝ) - 1) * Real.Gamma (2 * (m : ℝ) - 1) := by
      have h1 : ((2 * m : ℕ) : ℝ) + 1 = (2 * (m : ℝ)) + 1 := by push_cast; ring
      have h2 : 2 * (m : ℝ) = (2 * (m : ℝ) - 1) + 1 := by ring
      rw [h1, Real.Gamma_add_one (by linarith), h2, Real.Gamma_add_one h2m1_pos.ne']
      ring
    have hG_m1 : Real.Gamma ((m : ℝ) + 1) = (m : ℝ) * Real.Gamma (m : ℝ) :=
      Real.Gamma_add_one hm_pos.ne'
    have hG_m : Real.Gamma (m : ℝ) = ((m : ℝ) - 1) * Real.Gamma ((m : ℝ) - 1) := by
      conv_lhs => rw [show (m : ℝ) = ((m : ℝ) - 1) + 1 by ring]
      exact Real.Gamma_add_one hm1_pos.ne'
    rw [momentRatioCoeff_def]
    have hcast1 : ((2 * m : ℕ) : ℝ) - 2 * 1 / 1 + 1 = 2 * (m : ℝ) - 1 := by push_cast; ring
    have hcast2 : ((2 * m : ℕ) : ℝ) - (m : ℝ) - 1 / 1 + 1 = (m : ℝ) := by push_cast; ring
    have hcast3 : ((2 * m : ℕ) : ℝ) - (m : ℝ) + 1 = (m : ℝ) + 1 := by push_cast; ring
    have hcast4 : (m : ℝ) - 1 / 1 = (m : ℝ) - 1 := by ring
    rw [hcast1, hcast2, hcast3, hcast4, hG_2m1, hG_m1, hG_m]
    field_simp [hg_2m1, hg_m1, hg_m, hm_pos.ne', hm1_pos.ne']
    ring
  have hlim : Tendsto (fun m : ℕ ↦ (4 : ℝ) + 2 / ((m : ℝ) - 1)) atTop (𝓝 (4 + 0)) := by
    refine tendsto_const_nhds.add ?_
    exact tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  rw [add_zero] at hlim
  exact hlim.congr' (hev.mono fun m hm ↦ hm.symm)

/-- Counterexample refuting `eq:limit_of_C` (`ISIT_2021_Extended_v4.tex:436,1226`): at `p = 1 / 2`,
`q = 1`, `r = 1`, `momentRatioCoeff (2 * m) m 1 1` tends to `4`, not
`(1 / 2 * (1 - 1 / 2)) ^ 1`. -/
theorem not_tendsto_momentRatioCoeff_paper_half :
    ¬ Tendsto (fun m : ℕ ↦ momentRatioCoeff (2 * m) m 1 1) atTop
      (𝓝 (((1 / 2 : ℝ) * (1 - 1 / 2)) ^ ((1 : ℝ) / 1))) := by
  intro h
  have h4 := tendsto_momentRatioCoeff_paper_half
  have heq : (4 : ℝ) = ((1 / 2 : ℝ) * (1 - 1 / 2)) ^ ((1 : ℝ) / 1) :=
    tendsto_nhds_unique h4 h
  norm_num at heq

private theorem tendsto_gamma_ratio_div_rpow (a b : ℝ) :
    Tendsto (fun m : ℕ ↦ Real.Gamma ((m : ℝ) + a) / Real.Gamma ((m : ℝ) + b) / (m : ℝ) ^ (a - b))
      atTop (𝓝 1) := by
  obtain ⟨N₀, C, hC, hbound⟩ := PaperLib.Complex.exists_norm_gamma_ratio_div_cpow_sub_one_le
    (α := max |a| |b|) (β := 0) (le_max_of_le_left (abs_nonneg a)) le_rfl
  have hnorm_bound : ∀ᶠ m : ℕ in atTop,
      ‖Real.Gamma ((m : ℝ) + a) / Real.Gamma ((m : ℝ) + b) / (m : ℝ) ^ (a - b) - 1‖ ≤
        C / (m : ℝ) := by
    refine eventually_atTop.mpr ⟨max N₀ 1, fun m hm ↦ ?_⟩
    have hm0 : N₀ ≤ m := (le_max_left N₀ 1).trans hm
    have hc := hbound m hm0 (a : ℂ) (b : ℂ)
      (by simp) (by simp) (by simp) (by simp)
    have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    have hG1 : Complex.Gamma ((m : ℂ) + (a : ℂ)) = (Real.Gamma ((m : ℝ) + a) : ℂ) := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_add, Complex.Gamma_ofReal]
    have hG2 : Complex.Gamma ((m : ℂ) + (b : ℂ)) = (Real.Gamma ((m : ℝ) + b) : ℂ) := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_add, Complex.Gamma_ofReal]
    have hcp : (m : ℂ) ^ ((a : ℂ) - (b : ℂ)) = (((m : ℝ) ^ (a - b) : ℝ) : ℂ) := by
      simpa only [Complex.ofReal_natCast, Complex.ofReal_sub] using
        (Complex.ofReal_cpow hm_nn (a - b)).symm
    rw [hG1, hG2, hcp] at hc
    have hc' :
        ‖(((Real.Gamma ((m : ℝ) + a) / Real.Gamma ((m : ℝ) + b) / (m : ℝ) ^ (a - b) - 1 : ℝ)) :
            ℂ)‖ ≤ C / (m : ℝ) := by
      push_cast
      exact hc
    rwa [Complex.norm_real] at hc'
  have hC_lim : Tendsto (fun m : ℕ ↦ C / (m : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hsub_lim : Tendsto
      (fun m : ℕ ↦ Real.Gamma ((m : ℝ) + a) / Real.Gamma ((m : ℝ) + b) / (m : ℝ) ^ (a - b) - 1)
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hnorm_bound hC_lim
  simpa only [zero_add, sub_add_cancel] using hsub_lim.add_const 1

private theorem tendsto_momentRatioCoeff_of_tendsto_ratio_aux {p q r : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hq : 0 < q) (hr : 0 < r)
    {n k : ℕ → ℕ} (hn_lim : Tendsto n atTop atTop)
    (hk_lim : Tendsto (fun i : ℕ ↦ (k i : ℝ) / (n i : ℝ)) atTop (𝓝 p)) :
    Tendsto (fun i : ℕ ↦ momentRatioCoeff (n i) (k i) q r) atTop
      (𝓝 ((p * (1 - p)) ^ (-(q / r)))) := by
  let s : ℝ := q / r
  have hs : 0 < s := div_pos hq hr
  have hk_gt_ev : ∀ᶠ i in atTop, p / 2 < (k i : ℝ) / (n i : ℝ) :=
    hk_lim.eventually (Ioi_mem_nhds (by linarith))
  have hk_lt_ev : ∀ᶠ i in atTop, (k i : ℝ) / (n i : ℝ) < (1 + p) / 2 :=
    hk_lim.eventually (Iio_mem_nhds (by linarith))
  have hk_top : Tendsto k atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro B
    have hn_B : ∀ᶠ i in atTop, (2 / p) * (B : ℝ) ≤ (n i : ℝ) :=
      (tendsto_natCast_atTop_atTop.comp hn_lim).eventually (eventually_ge_atTop _)
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hk_gt_ev.and hn_B)
    refine ⟨N, fun i hi ↦ ?_⟩
    obtain ⟨h1, h2⟩ := hN i hi
    have hn_pos : (0 : ℝ) < (n i : ℝ) := by
      have hp2 : 0 < p / 2 := by positivity
      by_contra hle
      push Not at hle
      have h0 : (n i : ℝ) = 0 := le_antisymm hle (Nat.cast_nonneg _)
      rw [h0, div_zero] at h1
      linarith
    have hki : (B : ℝ) ≤ (k i : ℝ) := by
      have hmul : (p / 2) * (n i : ℝ) < (k i : ℝ) := (lt_div_iff₀ hn_pos).mp h1
      have hmul2 : (B : ℝ) ≤ (p / 2) * (n i : ℝ) := by
        calc
          (B : ℝ) = (p / 2) * ((2 / p) * (B : ℝ)) := by field_simp [hp0.ne']
          _ ≤ (p / 2) * (n i : ℝ) := mul_le_mul_of_nonneg_left h2 (by positivity)
      exact hmul2.trans hmul.le
    exact_mod_cast hki
  have hnk_top : Tendsto (fun i ↦ n i - k i) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro B
    have hn_B : ∀ᶠ i in atTop, (2 / (1 - p)) * (B : ℝ) ≤ (n i : ℝ) :=
      (tendsto_natCast_atTop_atTop.comp hn_lim).eventually (eventually_ge_atTop _)
    have hn_pos_ev : ∀ᶠ i in atTop, 1 ≤ n i := hn_lim.eventually (eventually_ge_atTop 1)
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hk_lt_ev.and (hn_B.and hn_pos_ev))
    refine ⟨N, fun i hi ↦ ?_⟩
    obtain ⟨h1, h2, h3⟩ := hN i hi
    have hn_pos : (0 : ℝ) < (n i : ℝ) := by positivity
    have hkn : k i ≤ n i := by
      have hlt1 : (k i : ℝ) / (n i : ℝ) < 1 := h1.trans (by linarith)
      have hlt2 : (k i : ℝ) < (n i : ℝ) := (div_lt_one hn_pos).mp hlt1
      exact_mod_cast hlt2.le
    have hdiff : (B : ℝ) ≤ ((n i - k i : ℕ) : ℝ) := by
      rw [Nat.cast_sub hkn]
      have hmul : (k i : ℝ) < ((1 + p) / 2) * (n i : ℝ) := (div_lt_iff₀ hn_pos).mp h1
      have h1p : 0 < 1 - p := sub_pos.mpr hp1
      have hmul2 : (B : ℝ) ≤ ((1 - p) / 2) * (n i : ℝ) := by
        calc
          (B : ℝ) = ((1 - p) / 2) * ((2 / (1 - p)) * (B : ℝ)) := by field_simp [h1p.ne']
          _ ≤ ((1 - p) / 2) * (n i : ℝ) := mul_le_mul_of_nonneg_left h2 (by positivity)
      linarith
    exact_mod_cast hdiff
  let R1 : ℕ → ℝ := fun m ↦
    Real.Gamma ((m : ℝ) + 1) / Real.Gamma ((m : ℝ) + (1 - 2 * s)) / (m : ℝ) ^ (1 - (1 - 2 * s))
  let R2 : ℕ → ℝ := fun m ↦
    Real.Gamma ((m : ℝ) + (-s)) / Real.Gamma ((m : ℝ) + 0) / (m : ℝ) ^ (-s - 0)
  let R3 : ℕ → ℝ := fun m ↦
    Real.Gamma ((m : ℝ) + (1 - s)) / Real.Gamma ((m : ℝ) + 1) / (m : ℝ) ^ ((1 - s) - 1)
  have hR1 : Tendsto (fun i ↦ R1 (n i)) atTop (𝓝 1) :=
    (tendsto_gamma_ratio_div_rpow 1 (1 - 2 * s)).comp hn_lim
  have hR2 : Tendsto (fun i ↦ R2 (k i)) atTop (𝓝 1) :=
    (tendsto_gamma_ratio_div_rpow (-s) 0).comp hk_top
  have hR3 : Tendsto (fun i ↦ R3 (n i - k i)) atTop (𝓝 1) :=
    (tendsto_gamma_ratio_div_rpow (1 - s) 1).comp hnk_top
  have hP : Tendsto (fun i ↦ (((k i : ℝ) / (n i : ℝ)) * (1 - (k i : ℝ) / (n i : ℝ))) ^ (-s))
      atTop (𝓝 ((p * (1 - p)) ^ (-s))) := by
    have hcont : ContinuousAt (fun t : ℝ ↦ t ^ (-s)) (p * (1 - p)) :=
      Real.continuousAt_rpow_const _ _ (Or.inl (mul_pos hp0 (sub_pos.mpr hp1)).ne')
    exact hcont.tendsto.comp (hk_lim.mul (tendsto_const_nhds.sub hk_lim))
  have hprod : Tendsto (fun i ↦
      R1 (n i) * R2 (k i) * R3 (n i - k i) *
        (((k i : ℝ) / (n i : ℝ)) * (1 - (k i : ℝ) / (n i : ℝ))) ^ (-s))
      atTop (𝓝 (1 * 1 * 1 * (p * (1 - p)) ^ (-s))) :=
    ((hR1.mul hR2).mul hR3).mul hP
  rw [one_mul, one_mul, one_mul] at hprod
  refine hprod.congr' ?_
  have hn_large : ∀ᶠ i in atTop, 2 * s < (n i : ℝ) :=
    (tendsto_natCast_atTop_atTop.comp hn_lim).eventually (eventually_gt_atTop (2 * s))
  have hk_large : ∀ᶠ i in atTop, s < (k i : ℝ) :=
    (tendsto_natCast_atTop_atTop.comp hk_top).eventually (eventually_gt_atTop s)
  have hnk_large : ∀ᶠ i in atTop, s < ((n i - k i : ℕ) : ℝ) :=
    (tendsto_natCast_atTop_atTop.comp hnk_top).eventually (eventually_gt_atTop s)
  filter_upwards [hk_lt_ev, hn_large, hk_large, hnk_large] with i hlt hns hks hnks
  have hk_pos : (0 : ℝ) < (k i : ℝ) := hs.trans hks
  have hnk_pos : (0 : ℝ) < ((n i - k i : ℕ) : ℝ) := hs.trans hnks
  have hn_pos : (0 : ℝ) < (n i : ℝ) := by linarith
  have hkn : k i ≤ n i := by
    have hlt1 : (k i : ℝ) / (n i : ℝ) < 1 := hlt.trans (by linarith)
    exact_mod_cast ((div_lt_one hn_pos).mp hlt1).le
  have hnk_cast : ((n i - k i : ℕ) : ℝ) = (n i : ℝ) - (k i : ℝ) := Nat.cast_sub hkn
  have hg1 : Real.Gamma ((n i : ℝ) + (1 - 2 * s)) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hg2 : Real.Gamma ((k i : ℝ) + 0) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hg3 : Real.Gamma (((n i - k i : ℕ) : ℝ) + 1) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hrp1 : (n i : ℝ) ^ (1 - (1 - 2 * s)) ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
  have hrp2 : (k i : ℝ) ^ (-s - 0) ≠ 0 := (Real.rpow_pos_of_pos hk_pos _).ne'
  have hrp3 : ((n i - k i : ℕ) : ℝ) ^ ((1 - s) - 1) ≠ 0 := (Real.rpow_pos_of_pos hnk_pos _).ne'
  have hpow_eq :
      (((k i : ℝ) / (n i : ℝ)) * (1 - (k i : ℝ) / (n i : ℝ))) ^ (-s) =
        (n i : ℝ) ^ (1 - (1 - 2 * s)) * (k i : ℝ) ^ (-s - 0) *
          ((n i - k i : ℕ) : ℝ) ^ ((1 - s) - 1) := by
    have h1 : (1 - (1 - 2 * s)) = s + s := by ring
    have h2 : (-s - 0 : ℝ) = -s := by ring
    have h3 : ((1 - s) - 1 : ℝ) = -s := by ring
    have h1mk : 1 - (k i : ℝ) / (n i : ℝ) = ((n i - k i : ℕ) : ℝ) / (n i : ℝ) := by
      rw [hnk_cast]
      field_simp [hn_pos.ne']
    rw [h1, h2, h3, h1mk, Real.mul_rpow (div_nonneg hk_pos.le hn_pos.le)
        (div_nonneg hnk_pos.le hn_pos.le),
      Real.div_rpow hk_pos.le hn_pos.le, Real.div_rpow hnk_pos.le hn_pos.le,
      Real.rpow_add hn_pos, Real.rpow_neg hn_pos.le s,
      Real.rpow_neg hk_pos.le s, Real.rpow_neg hnk_pos.le s]
    have hns_ne : (n i : ℝ) ^ s ≠ 0 := (Real.rpow_pos_of_pos hn_pos s).ne'
    have hks_ne : (k i : ℝ) ^ s ≠ 0 := (Real.rpow_pos_of_pos hk_pos s).ne'
    have hnks_ne : ((n i - k i : ℕ) : ℝ) ^ s ≠ 0 := (Real.rpow_pos_of_pos hnk_pos s).ne'
    field_simp [hns_ne, hks_ne, hnks_ne]
  rw [momentRatioCoeff_def]
  simp only [R1, R2, R3]
  rw [hpow_eq]
  have hcast_a : (n i : ℝ) + (1 - 2 * s) = (n i : ℝ) - 2 * q / r + 1 := by dsimp [s]; ring
  have hcast_b : (k i : ℝ) + -s = (k i : ℝ) - q / r := by dsimp [s]; ring
  have hcast_c : (k i : ℝ) + 0 = (k i : ℝ) := add_zero _
  have hcast_d : ((n i - k i : ℕ) : ℝ) + (1 - s) =
      (n i : ℝ) - (k i : ℝ) - q / r + 1 := by rw [hnk_cast]; dsimp [s]; ring
  have hcast_e : ((n i - k i : ℕ) : ℝ) + 1 = (n i : ℝ) - (k i : ℝ) + 1 := by
    rw [hnk_cast]
  rw [hcast_a, hcast_b, hcast_c, hcast_d, hcast_e]
  have hg1' : Real.Gamma ((n i : ℝ) - 2 * q / r + 1) ≠ 0 := hcast_a ▸ hg1
  have hg2' : Real.Gamma (k i : ℝ) ≠ 0 := hcast_c ▸ hg2
  have hg3' : Real.Gamma ((n i : ℝ) - (k i : ℝ) + 1) ≠ 0 := hcast_e ▸ hg3
  field_simp [hg1', hg2', hg3', hrp1, hrp2, hrp3]

/-- Sharp asymptotic repair of `eq:limit_of_C` (`ISIT_2021_Extended_v4.tex:436,1226`):
if `k n / n → p ∈ (0, 1)`, then `momentRatioCoeff n (k n) q r → (p * (1 - p)) ^ (-(q / r))`. -/
theorem tendsto_momentRatioCoeff_of_tendsto_ratio {p q r : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hq : 0 < q) (hr : 0 < r)
    {k : ℕ → ℕ} (hk_lim : Tendsto (fun n : ℕ ↦ (k n : ℝ) / (n : ℝ)) atTop (𝓝 p)) :
    Tendsto (fun n : ℕ ↦ momentRatioCoeff n (k n) q r) atTop
      (𝓝 ((p * (1 - p)) ^ (-(q / r)))) :=
  tendsto_momentRatioCoeff_of_tendsto_ratio_aux hp0 hp1 hq hr tendsto_id hk_lim

/-- Sharp asymptotic limit along rational sequences `n = m * b`, `k = m * a` with `0 < a < b`.
-/
theorem tendsto_momentRatioCoeff_rational {a b : ℕ} (ha : 0 < a) (hab : a < b)
    {q r : ℝ} (hq : 0 < q) (hr : 0 < r) :
    let p := (a : ℝ) / (b : ℝ)
    Tendsto (fun m : ℕ ↦ momentRatioCoeff (m * b) (m * a) q r) atTop
      (𝓝 ((p * (1 - p)) ^ (-(q / r)))) := by
  have hb_pos : 0 < b := ha.trans hab
  have hp0 : 0 < (a : ℝ) / (b : ℝ) := by positivity
  have hp1 : (a : ℝ) / (b : ℝ) < 1 := by
    rw [div_lt_one (by positivity)]
    exact_mod_cast hab
  have hn_lim : Tendsto (fun m : ℕ ↦ m * b) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro B
    refine ⟨B, fun m hm ↦ hm.trans (Nat.le_mul_of_pos_right m hb_pos)⟩
  have hk_lim : Tendsto (fun m : ℕ ↦ ((m * a : ℕ) : ℝ) / ((m * b : ℕ) : ℝ)) atTop
      (𝓝 ((a : ℝ) / (b : ℝ))) := by
    refine tendsto_const_nhds.congr' ?_
    refine eventually_atTop.mpr ⟨1, fun m hm ↦ ?_⟩
    have hm_ne : (m : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp [hm_ne]
  exact tendsto_momentRatioCoeff_of_tendsto_ratio_aux hp0 hp1 hq hr hn_lim hk_lim

/-- Sharp asymptotic limit along floor sequences `k n = ⌊(n : ℝ) * p⌋₊` for `p ∈ (0, 1)`. -/
theorem tendsto_momentRatioCoeff_floor {p q r : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hq : 0 < q) (hr : 0 < r) :
    Tendsto (fun n : ℕ ↦ momentRatioCoeff n ⌊(n : ℝ) * p⌋₊ q r) atTop
      (𝓝 ((p * (1 - p)) ^ (-(q / r)))) := by
  refine tendsto_momentRatioCoeff_of_tendsto_ratio hp0 hp1 hq hr ?_
  have h1 : ∀ᶠ n : ℕ in atTop, p - 1 / (n : ℝ) ≤ (⌊(n : ℝ) * p⌋₊ : ℝ) / (n : ℝ) := by
    refine eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hfl : (n : ℝ) * p - 1 < (⌊(n : ℝ) * p⌋₊ : ℝ) := by
      linarith [Nat.lt_floor_add_one ((n : ℝ) * p)]
    calc
      p - 1 / (n : ℝ) = ((n : ℝ) * p - 1) / (n : ℝ) := by field_simp [hn_pos.ne']
      _ ≤ (⌊(n : ℝ) * p⌋₊ : ℝ) / (n : ℝ) := div_le_div_of_nonneg_right hfl.le hn_pos.le
  have h2 : ∀ᶠ n : ℕ in atTop, (⌊(n : ℝ) * p⌋₊ : ℝ) / (n : ℝ) ≤ p := by
    refine eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hfl : (⌊(n : ℝ) * p⌋₊ : ℝ) ≤ (n : ℝ) * p := Nat.floor_le (by positivity)
    exact (div_le_iff₀ hn_pos).mpr (by linarith)
  have hlim1 : Tendsto (fun n : ℕ ↦ p - 1 / (n : ℝ)) atTop (𝓝 p) := by
    simpa only [sub_zero] using
      tendsto_const_nhds.sub
        ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim1 tendsto_const_nhds h1 h2

/-- Boundedness (`=O[atTop] 1`) of `momentRatioCoeff n (k n) q r` whenever `k n / n → p ∈ (0, 1)`.
-/
theorem momentRatioCoeff_isBigO_of_tendsto_ratio {p q r : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hq : 0 < q) (hr : 0 < r)
    {k : ℕ → ℕ} (hk_lim : Tendsto (fun n : ℕ ↦ (k n : ℝ) / (n : ℝ)) atTop (𝓝 p)) :
    (fun n : ℕ ↦ momentRatioCoeff n (k n) q r) =O[atTop] (fun _ : ℕ ↦ (1 : ℝ)) :=
  (tendsto_momentRatioCoeff_of_tendsto_ratio hp0 hp1 hq hr hk_lim).isBigO_one ℝ

/-- Boundedness (`=O[atTop] 1`) of `momentRatioCoeff n ⌊(n : ℝ) * p⌋₊ q r` for `p ∈ (0, 1)`. -/
theorem momentRatioCoeff_isBigO_floor {p q r : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hq : 0 < q) (hr : 0 < r) :
    (fun n : ℕ ↦ momentRatioCoeff n ⌊(n : ℝ) * p⌋₊ q r) =O[atTop] (fun _ : ℕ ↦ (1 : ℝ)) :=
  (tendsto_momentRatioCoeff_floor hp0 hp1 hq hr).isBigO_one ℝ

end Papers.arxiv_2205_04621
