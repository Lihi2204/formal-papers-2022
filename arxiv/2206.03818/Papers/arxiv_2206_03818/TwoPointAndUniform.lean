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

public import PaperLib.Probability.GaussianTail.MillsRatio
public import Mathlib.Probability.CDF
public import Papers.arxiv_2206_03818.Defs

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Probability.Density
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Two-Point and Uniform Hurst Exponent Distributions for FBMRE

Exact formulas and short-time, long-time, short-lag, and long-lag asymptotics for fractional
Brownian motion with random Hurst exponent (FBMRE) when `ℋ` follows a two-point law supported on
`{H₁, H₂}` or a uniform law on `[H₁, H₂]` (`0 < H₁ < H₂ < 1`), including accelerating diffusion
and the antipersistent-to-persistent ACVF sign transition when `H₁ < 1 / 2 < H₂`.

## Main declarations

* `Papers.arxiv_2206_03818.isProbabilityMeasure_twoPointHurstMeasure`,
  `twoPointHurstMeasure_mgf`, `twoPointHurstMeasure_fbmrePDF`,
  `twoPointHurstMeasure_fbmreMSD`, `twoPointHurstMeasure_fbmreACVF`: Exact probability law, MGF,
  PDF, MSD, and increment ACVF for the two-point Hurst exponent distribution.
* `Papers.arxiv_2206_03818.twoPointHurstMeasure_persistence_transition`: Analytical persistence
  transition showing `fbmreACVF (twoPointHurstMeasure H₁ H₂ p) τ Δ` changes sign from negative
  at `τ = Δ` (for small `Δ > 0`) to positive for large `τ` when `0 < H₁ < 1 / 2 < H₂ < 1`.
* `Papers.arxiv_2206_03818.stdNormalCDF_eq_cdf`, `stdNormalCDF_eq_one_sub_gaussianQ`,
  `stdNormalCDF_tail_tendsto_atTop`: Bridges from `stdNormalCDF` to `cdf (gaussianReal 0 1)` and
  `gaussianQ`, together with Mills' ratio tail asymptotics.
* `Papers.arxiv_2206_03818.isProbabilityMeasure_uniformHurstMeasure`,
  `uniformHurstMeasure_mgf`, `uniformHurstMeasure_fbmrePDF`,
  `uniformHurstMeasure_fbmrePDF_tendsto_atTop_of_lt_one`,
  `uniformHurstMeasure_fbmrePDF_tendsto_atBot_of_lt_one`,
  `uniformHurstMeasure_fbmreMSD`, `uniformHurstMeasure_fbmreACVF`: Exact probability law, MGF,
  marginal PDF via `stdNormalCDF` and two-sided large-`|x|` tails, MSD, and repaired ACVF for the
  uniform Hurst distribution.
* `Papers.arxiv_2206_03818.uniformHurstMeasure_fbmreACVF_tendsto_nhdsGT_zero`,
  `uniformHurstMeasure_fbmreACVF_twoTerm_bound`,
  `uniformHurstMeasure_fbmreACVF_tendsto_atTop`: Repaired short-lag and long-lag ACVF asymptotics
  with an explicit `O(τ^{2(H₂ - 1)} / (log τ)^2)` error bound.

## Source correspondence

Compiled source `Chaos_text.tex` (`arXiv:2206.03818v1`):
* Section 3.1 (`\label{two_pdf}`–`\label{eq20}`, ll. 267–312): two-point measure, MGF, PDF,
  origin decay, accelerating diffusion MSD, ACVF asymptotics, and persistence transition.
* Section 3.2 (`\label{unif_pdf}`–`\label{for31}`, ll. 314–360): uniform measure, MGF, PDF via
  `Φ`, origin value, large-`x` Gaussian-tail asymptotics, and accelerating diffusion MSD.
* Section 3.2 (`\label{acvf_unif}`, ll. 363–367) and Appendix B (`\label{app_unif}`, ll. 905–914):
  repaired uniform ACVF formula and short-lag and long-lag asymptotics.

## Formalization notes

In `Chaos_text.tex`, `\label{acvf_unif}` (ll. 364–366) omits a factor of `1 / 2` arising from
evaluating `M_ℋ(2 log(·))` in `\label{for4}`, making the printed RHS twice the true ACVF. The
same factor of `1 / 2` is omitted in both Appendix B asymptotic formulas (`\label{app_unif}`,
ll. 907–912), and the small-lag formula (ll. 907–908) additionally uses `log Δ` instead of
`log(1 / τ)` in the `τ`-dependent term. Here we prove the true identities and asymptotics;
counterexample witnesses are in `NumericalBenchmarksAndErrata.lean` and
`Papers/arxiv_2206_03818/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2206_03818

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal

/-! ### Private analysis and FGN asymptotic helpers -/

private lemma sqrt_two_pi_mul_rpow {t : ℝ} (ht : 0 < t) (H : ℝ) :
    Real.sqrt (2 * Real.pi * t ^ (2 * H)) = Real.sqrt (2 * Real.pi) * t ^ H := by
  have hpow : t ^ (2 * H) = (t ^ H) ^ 2 := by rw [mul_comm, Real.rpow_mul ht.le, Real.rpow_two]
  rw [Real.sqrt_mul (by positivity), hpow, Real.sqrt_sq (Real.rpow_pos_of_pos ht H).le]

private lemma tendsto_rpow_pos_nhdsGT_zero {y : ℝ} (hy : 0 < y) :
    Filter.Tendsto (fun t : ℝ ↦ t ^ y) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hc : ContinuousAt (fun t : ℝ ↦ t ^ y) 0 := continuousAt_rpow_const 0 y (Or.inr hy.le)
  rw [ContinuousAt, Real.zero_rpow hy.ne'] at hc
  exact hc.mono_left nhdsWithin_le_nhds

private lemma tendsto_rpow_mul_log_inv_nhdsGT_zero {y : ℝ} (hy : 0 < y) :
    Filter.Tendsto (fun t : ℝ ↦ t ^ y * Real.log (1 / t))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have h_div : Filter.Tendsto (fun t : ℝ ↦ Real.log t / t ^ (-(y / 2)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
    (isLittleO_log_rpow_nhdsGT_zero (by linarith)).tendsto_div_nhds_zero
  have h_prod := ((tendsto_rpow_pos_nhdsGT_zero (half_pos hy)).neg).mul h_div
  rw [neg_zero, zero_mul] at h_prod
  refine h_prod.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht0 : 0 < t)
  rw [one_div, Real.log_inv, Real.rpow_neg ht0.le, div_inv_eq_mul]
  have hmul : t ^ (y / 2) * t ^ (y / 2) = t ^ y := by rw [← Real.rpow_add ht0]; ring_nf
  rw [show -(t ^ (y / 2)) * (Real.log t * t ^ (y / 2)) =
      (t ^ (y / 2) * t ^ (y / 2)) * -Real.log t by ring, hmul]

private lemma hasDerivAt_one_add_rpow (c : ℝ) {v : ℝ} (hv : -1 < v) :
    HasDerivAt (fun x ↦ (1 + x) ^ c) (c * (1 + v) ^ (c - 1)) v := by
  simpa using ((hasDerivAt_id v).const_add 1).rpow_const (p := c) (Or.inl (by dsimp; linarith))

private lemma hasDerivAt_one_sub_rpow (c : ℝ) {v : ℝ} (hv : v < 1) :
    HasDerivAt (fun x ↦ (1 - x) ^ c) (-c * (1 - v) ^ (c - 1)) v := by
  simpa [neg_mul] using
    ((hasDerivAt_id v).const_sub 1).rpow_const (p := c) (Or.inl (by dsimp; linarith))

private lemma rpow_symm_cubic_bound {a : ℝ} (ha₀ : 0 < a) (ha₂ : a < 2) {u : ℝ}
    (hu₀ : 0 ≤ u) (hu₁ : u ≤ 1 / 2) :
    |(1 + u) ^ a + (1 - u) ^ a - 2 - a * (a - 1) * u ^ 2| ≤ 64 * u ^ 3 := by
  rcases eq_or_lt_of_le hu₀ with rfl | hu_pos
  · norm_num
  let h : ℝ → ℝ := fun v ↦ (1 + v) ^ a + (1 - v) ^ a - 2 - a * (a - 1) * v ^ 2
  let h' : ℝ → ℝ := fun v ↦ a * (1 + v) ^ (a - 1) - a * (1 - v) ^ (a - 1) - 2 * a * (a - 1) * v
  let h'' : ℝ → ℝ := fun v ↦ a * (a - 1) * ((1 + v) ^ (a - 2) + (1 - v) ^ (a - 2) - 2)
  let h''' : ℝ → ℝ := fun v ↦ a * (a - 1) * (a - 2) * ((1 + v) ^ (a - 3) - (1 - v) ^ (a - 3))
  have hh : ∀ v ∈ Set.Icc (0 : ℝ) u, HasDerivAt h (h' v) v := fun v hv ↦
    ((((hasDerivAt_one_add_rpow a (by linarith [hv.1])).add
      (hasDerivAt_one_sub_rpow a (by linarith [hv.2, hu₁]))).sub_const 2).sub
      ((hasDerivAt_pow 2 v).const_mul (a * (a - 1)))).congr_deriv (by dsimp [h']; ring)
  have hh' : ∀ v ∈ Set.Icc (0 : ℝ) u, HasDerivAt h' (h'' v) v := fun v hv ↦
    ((((hasDerivAt_one_add_rpow (a - 1) (by linarith [hv.1])).const_mul a).sub
      ((hasDerivAt_one_sub_rpow (a - 1) (by linarith [hv.2, hu₁])).const_mul a)).sub
      ((hasDerivAt_id v).const_mul (2 * a * (a - 1)))).congr_deriv (by dsimp [h'']; ring_nf)
  have hh'' : ∀ v ∈ Set.Icc (0 : ℝ) u, HasDerivAt h'' (h''' v) v := fun v hv ↦
    ((((hasDerivAt_one_add_rpow (a - 2) (v := v) (by linarith [hv.1])).add
      (hasDerivAt_one_sub_rpow (a - 2) (v := v) (by linarith [hv.2, hu₁]))).sub_const 2).const_mul
      (a * (a - 1))).congr_deriv (by dsimp [Pi.add_apply, h''']; ring_nf)
  obtain ⟨c₁, hc₁, hmvt₁⟩ := exists_hasDerivAt_eq_slope h h' hu_pos
    (fun v hv ↦ (hh v hv).continuousAt.continuousWithinAt)
    (fun v hv ↦ hh v (Set.Ioo_subset_Icc_self hv))
  obtain ⟨c₂, hc₂, hmvt₂⟩ := exists_hasDerivAt_eq_slope h' h'' hc₁.1
    (fun v hv ↦ (hh' v ⟨hv.1, hv.2.trans hc₁.2.le⟩).continuousAt.continuousWithinAt)
    (fun v hv ↦ hh' v ⟨hv.1.le, hv.2.le.trans hc₁.2.le⟩)
  obtain ⟨c₃, hc₃, hmvt₃⟩ := exists_hasDerivAt_eq_slope h'' h''' hc₂.1
    (fun v hv ↦
      (hh'' v ⟨hv.1, hv.2.trans (hc₂.2.le.trans hc₁.2.le)⟩).continuousAt.continuousWithinAt)
    (fun v hv ↦ hh'' v ⟨hv.1.le, hv.2.le.trans (hc₂.2.le.trans hc₁.2.le)⟩)
  have hh0 : h 0 = 0 := by norm_num [h]
  have hh'0 : h' 0 = 0 := by simp [h']
  have hh''0 : h'' 0 = 0 := by norm_num [h'']
  rw [hh0, sub_zero, sub_zero] at hmvt₁; rw [hh'0, sub_zero, sub_zero] at hmvt₂
  rw [hh''0, sub_zero, sub_zero] at hmvt₃
  have h_eq : h u = h''' c₃ * c₂ * c₁ * u := by
    rw [((eq_div_iff hu_pos.ne').mp hmvt₁).symm, ((eq_div_iff hc₁.1.ne').mp hmvt₂).symm,
      ((eq_div_iff hc₂.1.ne').mp hmvt₃).symm]
  have hc₃_le : c₃ ≤ 1 / 2 := hc₃.2.le.trans (hc₂.2.le.trans (hc₁.2.le.trans hu₁))
  have h_yb : ∀ y : ℝ, 1 / 2 ≤ y → y ^ (a - 3) ≤ 8 := fun y hy ↦ calc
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
    have h1 : |a| ≤ 2 := by rw [abs_of_pos ha₀]; exact ha₂.le
    have h2 : |a - 1| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    have h3 : |a - 2| ≤ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
    calc |a * (a - 1) * (a - 2)| = |a| * |a - 1| * |a - 2| := by simp only [abs_mul]
      _ ≤ 2 * 1 * 2 := by gcongr
      _ = 4 := by norm_num
  have hc1_nn : 0 ≤ c₁ := hc₁.1.le; have hc2_nn : 0 ≤ c₂ := hc₂.1.le
  have hc1_u : c₁ ≤ u := hc₁.2.le; have hc2_u : c₂ ≤ u := hc₂.2.le.trans hc1_u
  calc |h u| = |a * (a - 1) * (a - 2)| * |(1 + c₃) ^ (a - 3) - (1 - c₃) ^ (a - 3)| *
          c₂ * c₁ * u := by
        rw [h_eq]; simp only [h''', abs_mul, abs_of_pos hu_pos, abs_of_pos hc₁.1, abs_of_pos hc₂.1]
    _ ≤ 4 * 16 * u * u * u := by gcongr
    _ = 64 * u ^ 3 := by ring

private lemma rpow_symm_sq_bound {a : ℝ} (ha₀ : 0 < a) (ha₂ : a < 2) {u : ℝ}
    (hu₀ : 0 ≤ u) (hu₁ : u ≤ 1 / 2) :
    |(1 + u) ^ a + (1 - u) ^ a - 2| ≤ 34 * u ^ 2 := by
  have h3 := rpow_symm_cubic_bound ha₀ ha₂ hu₀ hu₁
  have ha1 : |a * (a - 1)| ≤ 2 := by
    have : |a| ≤ 2 := by rw [abs_of_pos ha₀]; exact ha₂.le
    have : |a - 1| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    calc |a * (a - 1)| = |a| * |a - 1| := abs_mul _ _
      _ ≤ 2 * 1 := by gcongr
      _ = 2 := by norm_num
  calc |(1 + u) ^ a + (1 - u) ^ a - 2|
      = |((1 + u) ^ a + (1 - u) ^ a - 2 - a * (a - 1) * u ^ 2) + a * (a - 1) * u ^ 2| := by ring_nf
    _ ≤ |(1 + u) ^ a + (1 - u) ^ a - 2 - a * (a - 1) * u ^ 2| + |a * (a - 1) * u ^ 2| :=
      abs_add_le _ _
    _ ≤ 64 * u ^ 3 + 2 * u ^ 2 := by gcongr; rw [abs_mul, abs_of_nonneg (sq_nonneg u)]; gcongr
    _ = (64 * u + 2) * u ^ 2 := by ring
    _ ≤ (64 * (1 / 2) + 2) * u ^ 2 := by gcongr
    _ = 34 * u ^ 2 := by norm_num

private lemma fgnACVF_zero_sub_tendsto_nhdsGT_zero {H Δ : ℝ} (hH₀ : 0 < H) (hH₁ : H < 1)
    (hΔ : 0 < Δ) :
    Filter.Tendsto (fun τ : ℝ ↦ (fgnACVF H 0 Δ - fgnACVF H τ Δ) / τ ^ (2 * H))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
  have h_err : Filter.Tendsto (fun τ : ℝ ↦ 17 * Δ ^ (2 * H - 2) * τ ^ (2 - 2 * H))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    simpa using (tendsto_const_nhds (x := 17 * Δ ^ (2 * H - 2))).mul
      (tendsto_rpow_pos_nhdsGT_zero (show 0 < 2 - 2 * H by linarith))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_err
    (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < Δ / 2 by positivity)] with τ hτ
  have hτ0 : 0 < τ := hτ.1
  have h0_eq : fgnACVF H 0 Δ = Δ ^ (2 * H) := by
    rw [fgnACVF_apply, zero_add, zero_sub, abs_neg, abs_of_pos hΔ,
      Real.zero_rpow (by linarith : (2 * H) ≠ 0)]; ring
  have h_u1 : τ / Δ ≤ 1 / 2 := by rw [div_le_iff₀ hΔ]; linarith [hτ.2]
  have h_sq := rpow_symm_sq_bound (by linarith : 0 < 2 * H) (by linarith : 2 * H < 2)
    (by positivity) h_u1
  have hτp : 0 < τ ^ (2 * H) := Real.rpow_pos_of_pos hτ0 _
  have h_id : fgnACVF H 0 Δ - fgnACVF H τ Δ - τ ^ (2 * H) =
      -(1 / 2 : ℝ) * Δ ^ (2 * H) * ((1 + τ / Δ) ^ (2 * H) + (1 - τ / Δ) ^ (2 * H) - 2) := by
    rw [h0_eq, fgnACVF_apply, abs_of_neg (by linarith [hτ.2])]
    have hp : τ + Δ = Δ * (1 + τ / Δ) := by field_simp [hΔ.ne']; ring
    have hm : -(τ - Δ) = Δ * (1 - τ / Δ) := by field_simp [hΔ.ne']; ring
    rw [hp, hm, Real.mul_rpow hΔ.le (by positivity),
      Real.mul_rpow hΔ.le (sub_nonneg.mpr (h_u1.trans (by norm_num)))]; ring
  rw [Real.norm_eq_abs, show (fgnACVF H 0 Δ - fgnACVF H τ Δ) / τ ^ (2 * H) - 1 =
      (fgnACVF H 0 Δ - fgnACVF H τ Δ - τ ^ (2 * H)) / τ ^ (2 * H) by field_simp [hτp.ne'],
    h_id, abs_div, abs_of_pos hτp, abs_mul, abs_mul, abs_neg,
    abs_of_pos (by positivity : (0 : ℝ) < 1 / 2), abs_of_pos (Real.rpow_pos_of_pos hΔ _)]
  calc ((1 / 2 : ℝ) * Δ ^ (2 * H) * |(1 + τ / Δ) ^ (2 * H) + (1 - τ / Δ) ^ (2 * H) - 2|) /
        τ ^ (2 * H)
      ≤ ((1 / 2 : ℝ) * Δ ^ (2 * H) * (34 * (τ / Δ) ^ 2)) / τ ^ (2 * H) := by gcongr
    _ = 17 * (Δ ^ (2 * H) * Δ ^ (-2 : ℝ)) * (τ ^ (2 : ℝ) * τ ^ (-(2 * H))) := by
        rw [Real.rpow_neg hΔ.le, Real.rpow_neg hτ0.le, Real.rpow_two, Real.rpow_two]
        field_simp [hΔ.ne', hτp.ne']; ring
    _ = 17 * Δ ^ (2 * H - 2) * τ ^ (2 - 2 * H) := by
        rw [← Real.rpow_add hΔ, ← Real.rpow_add hτ0]; ring_nf

private lemma fgnACVF_tendsto_atTop {H Δ : ℝ} (hH₀ : 0 < H) (hH₁ : H < 1) (hΔ : 0 < Δ) :
    Filter.Tendsto (fun τ : ℝ ↦ fgnACVF H τ Δ / τ ^ (2 * (H - 1)))
      Filter.atTop (nhds (Δ ^ 2 * H * (2 * H - 1))) := by
  have h_err : Filter.Tendsto (fun τ : ℝ ↦ 32 * Δ ^ 3 / τ) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop Filter.tendsto_id
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_err
    (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
  filter_upwards [Filter.eventually_gt_atTop (2 * Δ)] with τ hτ
  have hτ0 : 0 < τ := by linarith
  have h_u1 : Δ / τ ≤ 1 / 2 := by rw [div_le_iff₀ hτ0]; linarith
  have h3 := rpow_symm_cubic_bound (by linarith : 0 < 2 * H) (by linarith : 2 * H < 2)
    (by positivity) h_u1
  have hpow2 : τ ^ (2 * H) = τ ^ 2 * τ ^ (2 * (H - 1)) := by
    rw [← Real.rpow_two, ← Real.rpow_add hτ0]; ring_nf
  have h_eq : fgnACVF H τ Δ / τ ^ (2 * (H - 1)) - Δ ^ 2 * H * (2 * H - 1) =
      (1 / 2 : ℝ) * τ ^ 2 * ((1 + Δ / τ) ^ (2 * H) + (1 - Δ / τ) ^ (2 * H) - 2 -
        2 * H * (2 * H - 1) * (Δ / τ) ^ 2) := by
    have hp : τ + Δ = τ * (1 + Δ / τ) := by field_simp [hτ0.ne']
    have hm : τ - Δ = τ * (1 - Δ / τ) := by field_simp [hτ0.ne']
    rw [fgnACVF_apply, abs_of_pos (by linarith), hp, hm, Real.mul_rpow hτ0.le (by positivity),
      Real.mul_rpow hτ0.le (sub_nonneg.mpr (h_u1.trans (by norm_num))), hpow2]
    field_simp [(Real.rpow_pos_of_pos hτ0 (2 * (H - 1))).ne']
  rw [Real.norm_eq_abs, h_eq, abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / 2),
    abs_of_pos (sq_pos_of_pos hτ0)]
  calc (1 / 2 : ℝ) * τ ^ 2 * |(1 + Δ / τ) ^ (2 * H) + (1 - Δ / τ) ^ (2 * H) - 2 -
        2 * H * (2 * H - 1) * (Δ / τ) ^ 2|
      ≤ (1 / 2 : ℝ) * τ ^ 2 * (64 * (Δ / τ) ^ 3) := by gcongr
    _ = 32 * Δ ^ 3 / τ := by field_simp [hτ0.ne']; ring

private lemma gaussianQ_div_tail_tendsto_zero {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    Filter.Tendsto
      (fun x : ℝ ↦ gaussianQ (x / a) / (b * Real.exp (-x ^ 2 / (2 * b ^ 2)) /
        (Real.sqrt (2 * Real.pi) * x)))
      Filter.atTop (nhds 0) := by
  have hb : 0 < b := lt_trans ha hab
  have hc : 0 < (a⁻¹ ^ 2 - b⁻¹ ^ 2) / 2 := by
    have h1 : b⁻¹ < a⁻¹ := (inv_lt_inv₀ hb ha).mpr hab
    nlinarith [inv_pos.mpr ha, inv_pos.mpr hb]
  have h_dom : Filter.Tendsto
      (fun x : ℝ ↦ (Real.sqrt (2 * Real.pi) / (2 * b)) *
        ((x ^ 2) * Real.exp (-((a⁻¹ ^ 2 - b⁻¹ ^ 2) / 2) * x ^ 2)))
      Filter.atTop (nhds 0) := by
    have h_mul : Filter.Tendsto (fun y : ℝ ↦ y * Real.exp (-((a⁻¹ ^ 2 - b⁻¹ ^ 2) / 2) * y))
        Filter.atTop (nhds 0) := by
      simpa [Real.rpow_one] using
        tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 ((a⁻¹ ^ 2 - b⁻¹ ^ 2) / 2) hc
    have hsq : Filter.Tendsto (fun x : ℝ ↦ x ^ 2) Filter.atTop Filter.atTop := by
      simp
    simpa using (h_mul.comp hsq).const_mul (Real.sqrt (2 * Real.pi) / (2 * b))
  have h_nn : ∀ᶠ x : ℝ in Filter.atTop,
      0 ≤ gaussianQ (x / a) /
        (b * Real.exp (-x ^ 2 / (2 * b ^ 2)) / (Real.sqrt (2 * Real.pi) * x)) := by
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with x hx
    have hx0 : 0 < x := by linarith
    have hden : 0 < b * Real.exp (-x ^ 2 / (2 * b ^ 2)) / (Real.sqrt (2 * Real.pi) * x) := by
      positivity
    exact div_nonneg (gaussianQ_nonneg _) hden.le
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_dom h_nn ?_
  filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with x hx
  have hx0 : 0 < x := by linarith
  have hq := gaussianQ_lt_half_mul_exp_neg_sq_div_two (div_pos hx0 ha)
  have hden : 0 < b * Real.exp (-x ^ 2 / (2 * b ^ 2)) / (Real.sqrt (2 * Real.pi) * x) := by
    positivity
  have h_exp : Real.exp (-(x / a) ^ 2 / 2) / Real.exp (-x ^ 2 / (2 * b ^ 2)) =
      Real.exp (-((a⁻¹ ^ 2 - b⁻¹ ^ 2) / 2) * x ^ 2) := by
    rw [← Real.exp_sub]; congr 1; field_simp [ha.ne', hb.ne']; ring
  calc gaussianQ (x / a) / (b * Real.exp (-x ^ 2 / (2 * b ^ 2)) / (Real.sqrt (2 * Real.pi) * x))
      ≤ ((1 / 2) * Real.exp (-(x / a) ^ 2 / 2)) /
          (b * Real.exp (-x ^ 2 / (2 * b ^ 2)) / (Real.sqrt (2 * Real.pi) * x)) := by gcongr
    _ = (Real.sqrt (2 * Real.pi) / (2 * b)) * x *
          (Real.exp (-(x / a) ^ 2 / 2) / Real.exp (-x ^ 2 / (2 * b ^ 2))) := by
        field_simp [hb.ne', (Real.sqrt_pos.mpr (by positivity : 0 < 2 * Real.pi)).ne',
          Real.exp_ne_zero _]
    _ ≤ (Real.sqrt (2 * Real.pi) / (2 * b)) *
          (x ^ 2 * Real.exp (-((a⁻¹ ^ 2 - b⁻¹ ^ 2) / 2) * x ^ 2)) := by
        rw [h_exp]; have hxsq : x ≤ x ^ 2 := by nlinarith
        calc (Real.sqrt (2 * Real.pi) / (2 * b)) * x *
              Real.exp (-((a⁻¹ ^ 2 - b⁻¹ ^ 2) / 2) * x ^ 2)
            = (Real.sqrt (2 * Real.pi) / (2 * b)) *
                (x * Real.exp (-((a⁻¹ ^ 2 - b⁻¹ ^ 2) / 2) * x ^ 2)) := by ring
          _ ≤ _ := by gcongr

private lemma intervalIntegral_rpow_two_mul {H₁ H₂ a : ℝ} (ha : 0 < a) (ha1 : a ≠ 1) :
    ∫ h in H₁..H₂, a ^ (2 * h) = (a ^ (2 * H₂) - a ^ (2 * H₁)) / (2 * Real.log a) := by
  have hlog : Real.log a ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one ha ha1
  have hd : ∀ h ∈ Set.uIcc H₁ H₂,
      HasDerivAt (fun u ↦ a ^ (2 * u) / (2 * Real.log a)) (a ^ (2 * h)) h := fun h _ ↦
    ((((hasDerivAt_id h).const_mul 2).const_rpow ha).div_const (2 * Real.log a)).congr_deriv
      (by dsimp; field_simp [hlog])
  have hc : Continuous (fun h : ℝ ↦ a ^ (2 * h)) :=
    continuous_const.rpow (continuous_const.mul continuous_id) fun _ ↦ Or.inl ha.ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.continuousOn.intervalIntegrable, sub_div]

private lemma integral_fgnACVF_zero {H₁ H₂ Δ : ℝ} (hH₁ : 0 < H₁) (hH : H₁ < H₂) (hΔ : 0 < Δ) :
    ∫ h in H₁..H₂, fgnACVF h 0 Δ = ∫ h in H₁..H₂, Δ ^ (2 * h) := by
  refine intervalIntegral.integral_congr fun h hh ↦ ?_
  rw [Set.uIcc_of_le hH.le] at hh
  have hh0 : 0 < h := lt_of_lt_of_le hH₁ hh.1
  rw [fgnACVF_apply, zero_add, zero_sub, abs_neg, abs_of_pos hΔ,
    Real.zero_rpow (by linarith : (2 * h) ≠ 0), mul_zero, sub_zero]; ring

/-! ### Part 1: Two-Point Distribution of the Random Hurst Exponent -/

/-- The two-point Hurst measure `p δ_{H₁} + (1 - p) δ_{H₂}` is a probability measure whenever
`0 ≤ p ≤ 1`. -/
theorem isProbabilityMeasure_twoPointHurstMeasure {H₁ H₂ p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
    IsProbabilityMeasure (twoPointHurstMeasure H₁ H₂ p) := by
  refine ⟨?_⟩
  simp only [twoPointHurstMeasure_apply, add_apply, smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.mem_univ, Set.indicator_of_mem, Pi.one_apply,
    mul_one]
  rw [← ENNReal.ofReal_add hp₀ (sub_nonneg.mpr hp₁), add_sub_cancel, ENNReal.ofReal_one]

/-- The two-point Hurst measure assigns measure zero outside `(0, 1)` when `H₁, H₂ ∈ (0, 1)`. -/
theorem twoPointHurstMeasure_compl_Ioo_eq_zero {H₁ H₂ p : ℝ}
    (hH₁ : H₁ ∈ Set.Ioo (0 : ℝ) 1) (hH₂ : H₂ ∈ Set.Ioo (0 : ℝ) 1) :
    twoPointHurstMeasure H₁ H₂ p (Set.Ioo (0 : ℝ) 1)ᶜ = 0 := by
  simp [twoPointHurstMeasure_apply, Measure.dirac_apply', hH₁, hH₂]

/-- Integration against `twoPointHurstMeasure H₁ H₂ p` reduces to `p * f H₁ + (1 - p) * f H₂`. -/
theorem twoPointHurstMeasure_integral {H₁ H₂ p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (f : ℝ → ℝ) :
    ∫ h, f h ∂twoPointHurstMeasure H₁ H₂ p = p * f H₁ + (1 - p) * f H₂ := by
  have hint : ∀ a : ℝ, Integrable f (Measure.dirac a) := fun a ↦
    (integrable_const (f a)).congr (by rw [Filter.EventuallyEq, ae_dirac_eq]; rfl)
  rw [twoPointHurstMeasure_apply,
    integral_add_measure ((hint H₁).smul_measure ENNReal.ofReal_lt_top.ne)
      ((hint H₂).smul_measure ENNReal.ofReal_lt_top.ne),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
    smul_eq_mul, smul_eq_mul, ENNReal.toReal_ofReal hp₀,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hp₁)]

/-- Moment generating function of the two-point Hurst distribution. -/
theorem twoPointHurstMeasure_mgf (H₁ H₂ : ℝ) {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (s : ℝ) :
    mgf id (twoPointHurstMeasure H₁ H₂ p) s =
      p * Real.exp (H₁ * s) + (1 - p) * Real.exp (H₂ * s) := by
  rw [mgf, twoPointHurstMeasure_integral hp₀ hp₁]; simp only [id_eq, mul_comm s]

/-- Marginal PDF of FBMRE with a two-point Hurst exponent distribution. -/
theorem twoPointHurstMeasure_fbmrePDF {H₁ H₂ p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    (x : ℝ) {t : ℝ} (ht : 0 < t) :
    fbmrePDF (twoPointHurstMeasure H₁ H₂ p) x t =
      p / Real.sqrt (2 * Real.pi * t ^ (2 * H₁)) * Real.exp (-x ^ 2 / (2 * t ^ (2 * H₁))) +
      (1 - p) / Real.sqrt (2 * Real.pi * t ^ (2 * H₂)) *
        Real.exp (-x ^ 2 / (2 * t ^ (2 * H₂))) := by
  rw [fbmrePDF_apply, twoPointHurstMeasure_integral hp₀ hp₁]
  simp only [gaussianPDFReal_def, sub_zero, Real.coe_toNNReal _ (Real.rpow_pos_of_pos ht _).le]
  ring

/-- Probability density at the origin for FBMRE with a two-point Hurst distribution. -/
theorem twoPointHurstMeasure_fbmrePDF_zero {H₁ H₂ p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    {t : ℝ} (ht : 0 < t) :
    fbmrePDF (twoPointHurstMeasure H₁ H₂ p) 0 t =
      p / Real.sqrt (2 * Real.pi * t ^ (2 * H₁)) +
      (1 - p) / Real.sqrt (2 * Real.pi * t ^ (2 * H₂)) := by
  rw [twoPointHurstMeasure_fbmrePDF hp₀ hp₁ 0 ht]; simp

/-- Short-time (`t → 0+`) origin PDF decay for the two-point Hurst distribution (`H₂` dominates). -/
theorem twoPointHurstMeasure_fbmrePDF_zero_tendsto_nhdsGT_zero {H₁ H₂ p : ℝ}
    (hH : H₁ < H₂) (hp₀ : 0 < p) (hp₁ : p < 1) :
    Filter.Tendsto
      (fun t : ℝ ↦ fbmrePDF (twoPointHurstMeasure H₁ H₂ p) 0 t /
        ((1 - p) / Real.sqrt (2 * Real.pi) * t ^ (-H₂)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
  have h_lim : Filter.Tendsto (fun t : ℝ ↦ p / (1 - p) * t ^ (H₂ - H₁) + 1)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
    simpa using
      ((tendsto_rpow_pos_nhdsGT_zero (sub_pos.mpr hH)).const_mul (p / (1 - p))).add_const 1
  refine h_lim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht0 : 0 < t)
  rw [twoPointHurstMeasure_fbmrePDF_zero hp₀.le hp₁.le ht0, sqrt_two_pi_mul_rpow ht0 H₁,
    sqrt_two_pi_mul_rpow ht0 H₂, Real.rpow_neg ht0.le, Real.rpow_sub ht0]
  field_simp [sub_ne_zero.mpr hp₁.ne', (Real.sqrt_pos.mpr (by positivity : 0 < 2 * Real.pi)).ne',
    (Real.rpow_pos_of_pos ht0 H₁).ne', (Real.rpow_pos_of_pos ht0 H₂).ne']

/-- Long-time (`t → ∞`) origin PDF decay for the two-point Hurst distribution (`H₁` dominates). -/
theorem twoPointHurstMeasure_fbmrePDF_zero_tendsto_atTop {H₁ H₂ p : ℝ}
    (hH : H₁ < H₂) (hp₀ : 0 < p) (hp₁ : p < 1) :
    Filter.Tendsto
      (fun t : ℝ ↦ fbmrePDF (twoPointHurstMeasure H₁ H₂ p) 0 t /
        (p / Real.sqrt (2 * Real.pi) * t ^ (-H₁)))
      Filter.atTop (nhds 1) := by
  have h_lim : Filter.Tendsto (fun t : ℝ ↦ 1 + (1 - p) / p * t ^ (-(H₂ - H₁)))
      Filter.atTop (nhds 1) := by
    simpa using tendsto_const_nhds.add
      ((tendsto_rpow_neg_atTop (sub_pos.mpr hH)).const_mul ((1 - p) / p))
  refine h_lim.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with t ht0
  rw [twoPointHurstMeasure_fbmrePDF_zero hp₀.le hp₁.le ht0, sqrt_two_pi_mul_rpow ht0 H₁,
    sqrt_two_pi_mul_rpow ht0 H₂, Real.rpow_neg ht0.le, Real.rpow_neg ht0.le, Real.rpow_sub ht0]
  field_simp [hp₀.ne', (Real.sqrt_pos.mpr (by positivity : 0 < 2 * Real.pi)).ne',
    (Real.rpow_pos_of_pos ht0 H₁).ne', (Real.rpow_pos_of_pos ht0 H₂).ne']

/-- `q`-th absolute moment of FBMRE with a two-point Hurst distribution. -/
theorem twoPointHurstMeasure_fbmreMoment {H₁ H₂ p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    (q : ℝ) {t : ℝ} (ht : 0 < t) :
    fbmreMoment (twoPointHurstMeasure H₁ H₂ p) q t =
      gaussianAbsMomentConst q * (p * t ^ (q * H₁) + (1 - p) * t ^ (q * H₂)) := by
  rw [fbmreMoment_apply, twoPointHurstMeasure_mgf H₁ H₂ hp₀ hp₁,
    show H₁ * (q * Real.log t) = Real.log t * (q * H₁) by ring,
    show H₂ * (q * Real.log t) = Real.log t * (q * H₂) by ring,
    ← Real.rpow_def_of_pos ht, ← Real.rpow_def_of_pos ht]

/-- Mean squared displacement of FBMRE with a two-point Hurst distribution. -/
theorem twoPointHurstMeasure_fbmreMSD {H₁ H₂ p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    {t : ℝ} (ht : 0 < t) :
    fbmreMSD (twoPointHurstMeasure H₁ H₂ p) t = p * t ^ (2 * H₁) + (1 - p) * t ^ (2 * H₂) := by
  rw [fbmreMSD_apply, twoPointHurstMeasure_mgf H₁ H₂ hp₀ hp₁,
    show H₁ * (2 * Real.log t) = Real.log t * (2 * H₁) by ring,
    show H₂ * (2 * Real.log t) = Real.log t * (2 * H₂) by ring,
    ← Real.rpow_def_of_pos ht, ← Real.rpow_def_of_pos ht]

/-- Accelerating diffusion (short-time regime): `𝔼[B_ℋ(t)^2] ~ p t^{2H₁}` as `t → 0+`. -/
theorem twoPointHurstMeasure_fbmreMSD_tendsto_nhdsGT_zero {H₁ H₂ p : ℝ}
    (hH : H₁ < H₂) (hp₀ : 0 < p) (hp₁ : p < 1) :
    Filter.Tendsto
      (fun t : ℝ ↦ fbmreMSD (twoPointHurstMeasure H₁ H₂ p) t / (p * t ^ (2 * H₁)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
  have h_lim : Filter.Tendsto (fun t : ℝ ↦ 1 + (1 - p) / p * t ^ (2 * (H₂ - H₁)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
    simpa using tendsto_const_nhds.add
      ((tendsto_rpow_pos_nhdsGT_zero (by linarith : 0 < 2 * (H₂ - H₁))).const_mul ((1 - p) / p))
  refine h_lim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht0 : 0 < t)
  rw [twoPointHurstMeasure_fbmreMSD hp₀.le hp₁.le ht0,
    show 2 * (H₂ - H₁) = 2 * H₂ - 2 * H₁ by ring, Real.rpow_sub ht0]
  field_simp [hp₀.ne', (Real.rpow_pos_of_pos ht0 (2 * H₁)).ne']

/-- Accelerating diffusion (long-time regime): `𝔼[B_ℋ(t)^2] ~ (1 - p) t^{2H₂}` as `t → ∞`. -/
theorem twoPointHurstMeasure_fbmreMSD_tendsto_atTop {H₁ H₂ p : ℝ}
    (hH : H₁ < H₂) (hp₀ : 0 < p) (hp₁ : p < 1) :
    Filter.Tendsto
      (fun t : ℝ ↦ fbmreMSD (twoPointHurstMeasure H₁ H₂ p) t / ((1 - p) * t ^ (2 * H₂)))
      Filter.atTop (nhds 1) := by
  have h_lim : Filter.Tendsto (fun t : ℝ ↦ p / (1 - p) * t ^ (-(2 * (H₂ - H₁))) + 1)
      Filter.atTop (nhds 1) := by
    simpa using ((tendsto_rpow_neg_atTop (by linarith : 0 < 2 * (H₂ - H₁))).const_mul
      (p / (1 - p))).add_const 1
  refine h_lim.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with t ht0
  rw [twoPointHurstMeasure_fbmreMSD hp₀.le hp₁.le ht0,
    show -(2 * (H₂ - H₁)) = 2 * H₁ - 2 * H₂ by ring, Real.rpow_sub ht0]
  field_simp [sub_ne_zero.mpr hp₁.ne', (Real.rpow_pos_of_pos ht0 (2 * H₂)).ne']

/-- Exact increment autocovariance function for the two-point Hurst distribution. -/
theorem twoPointHurstMeasure_fbmreACVF {H₁ H₂ p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (τ Δ : ℝ) :
    fbmreACVF (twoPointHurstMeasure H₁ H₂ p) τ Δ =
      p * fgnACVF H₁ τ Δ + (1 - p) * fgnACVF H₂ τ Δ := by
  rw [fbmreACVF_apply, twoPointHurstMeasure_integral hp₀ hp₁]

/-- Zero-lag increment variance for the two-point Hurst distribution. -/
theorem twoPointHurstMeasure_fbmreACVF_zero {H₁ H₂ p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    (hH₁ : 0 < H₁) (hH₂ : 0 < H₂) {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    fbmreACVF (twoPointHurstMeasure H₁ H₂ p) 0 Δ =
      p * Δ ^ (2 * H₁) + (1 - p) * Δ ^ (2 * H₂) := by
  have h0 : ∀ H : ℝ, 0 < H → fgnACVF H 0 Δ = Δ ^ (2 * H) := fun H hH ↦ by
    rw [fgnACVF_apply, zero_add, zero_sub, abs_neg, abs_of_nonneg hΔ,
      Real.zero_rpow (by linarith), mul_zero, sub_zero]; ring
  rw [twoPointHurstMeasure_fbmreACVF hp₀ hp₁, h0 H₁ hH₁, h0 H₂ hH₂]

/-- Short-lag (`τ → 0+`) ACVF asymptotic for the two-point Hurst distribution. -/
theorem twoPointHurstMeasure_fbmreACVF_tendsto_nhdsGT_zero {H₁ H₂ p Δ : ℝ}
    (hH₁ : 0 < H₁) (hH : H₁ < H₂) (hH₂ : H₂ < 1) (hp₀ : 0 < p) (hp₁ : p < 1) (hΔ : 0 < Δ) :
    Filter.Tendsto
      (fun τ : ℝ ↦ (fbmreACVF (twoPointHurstMeasure H₁ H₂ p) 0 Δ -
        fbmreACVF (twoPointHurstMeasure H₁ H₂ p) τ Δ) /
        (p * Δ ^ (2 * H₁) * (τ / Δ) ^ (2 * H₁) +
          (1 - p) * Δ ^ (2 * H₂) * (τ / Δ) ^ (2 * H₂)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
  have h1 := fgnACVF_zero_sub_tendsto_nhdsGT_zero hH₁ (lt_trans hH hH₂) hΔ
  have h2 := fgnACVF_zero_sub_tendsto_nhdsGT_zero (lt_trans hH₁ hH) hH₂ hΔ
  have hr : Filter.Tendsto (fun τ : ℝ ↦ τ ^ (2 * (H₂ - H₁)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := tendsto_rpow_pos_nhdsGT_zero (by linarith)
  have h_quo := ((h1.const_mul p).add ((hr.mul h2).const_mul (1 - p))).div
    ((tendsto_const_nhds (x := p)).add (hr.const_mul (1 - p)))
    (by rw [mul_zero, add_zero]; exact hp₀.ne')
  rw [show (p * 1 + (1 - p) * (0 * 1)) / (p + (1 - p) * 0) = (1 : ℝ) by
    field_simp [hp₀.ne']] at h_quo
  refine h_quo.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with τ (ht0 : 0 < τ)
  have hpow : ∀ H : ℝ, Δ ^ (2 * H) * (τ / Δ) ^ (2 * H) = τ ^ (2 * H) := fun H ↦ by
    rw [Real.div_rpow ht0.le hΔ.le]; field_simp [(Real.rpow_pos_of_pos hΔ _).ne']
  dsimp only [Pi.div_apply]
  rw [twoPointHurstMeasure_fbmreACVF hp₀.le hp₁.le 0 Δ,
    twoPointHurstMeasure_fbmreACVF hp₀.le hp₁.le τ Δ,
    mul_assoc p, mul_assoc (1 - p), hpow H₁, hpow H₂,
    show 2 * (H₂ - H₁) = 2 * H₂ - 2 * H₁ by ring, Real.rpow_sub ht0]
  field_simp [(Real.rpow_pos_of_pos ht0 (2 * H₁)).ne', (Real.rpow_pos_of_pos ht0 (2 * H₂)).ne']
  ring

/-- Long-lag (`τ → ∞`) two-term ACVF asymptotic for the two-point Hurst distribution when
`H₂ ≠ 1 / 2`. -/
theorem twoPointHurstMeasure_fbmreACVF_sub_tendsto_atTop {H₁ H₂ p Δ : ℝ}
    (hH₁ : 0 < H₁) (hH : H₁ < H₂) (hH₂ : H₂ < 1) (hH₂_ne : H₂ ≠ 1 / 2)
    (hp₀ : 0 < p) (hp₁ : p < 1) (hΔ : 0 < Δ) :
    Filter.Tendsto
      (fun τ : ℝ ↦ (fbmreACVF (twoPointHurstMeasure H₁ H₂ p) τ Δ -
        p * Δ ^ 2 * H₁ * (2 * H₁ - 1) * τ ^ (2 * (H₁ - 1))) /
        ((1 - p) * Δ ^ 2 * H₂ * (2 * H₂ - 1) * τ ^ (2 * (H₂ - 1))))
      Filter.atTop (nhds 1) := by
  have h1 := fgnACVF_tendsto_atTop hH₁ (lt_trans hH hH₂) hΔ
  have h2 := fgnACVF_tendsto_atTop (lt_trans hH₁ hH) hH₂ hΔ
  have hr : Filter.Tendsto (fun τ : ℝ ↦ τ ^ (-(2 * (H₂ - H₁)))) Filter.atTop (nhds 0) :=
    tendsto_rpow_neg_atTop (by linarith)
  have h1p : 1 - p ≠ 0 := sub_ne_zero.mpr hp₁.ne'
  have hD : Δ ^ 2 * H₂ * (2 * H₂ - 1) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hΔ.ne') (lt_trans hH₁ hH).ne')
      (fun heq ↦ hH₂_ne (by linarith))
  have h_t1 := ((((h1.const_mul p).sub_const (p * Δ ^ 2 * H₁ * (2 * H₁ - 1))).mul hr).div_const
    ((1 - p) * (Δ ^ 2 * H₂ * (2 * H₂ - 1)))).add (h2.div_const (Δ ^ 2 * H₂ * (2 * H₂ - 1)))
  rw [show (p * (Δ ^ 2 * H₁ * (2 * H₁ - 1)) - p * Δ ^ 2 * H₁ * (2 * H₁ - 1)) * 0 /
      ((1 - p) * (Δ ^ 2 * H₂ * (2 * H₂ - 1))) +
      (Δ ^ 2 * H₂ * (2 * H₂ - 1)) / (Δ ^ 2 * H₂ * (2 * H₂ - 1)) = 1 by simp [div_self hD]] at h_t1
  refine h_t1.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with τ hτ0
  rw [twoPointHurstMeasure_fbmreACVF hp₀.le hp₁.le τ Δ,
    show -(2 * (H₂ - H₁)) = 2 * (H₁ - 1) - 2 * (H₂ - 1) by ring, Real.rpow_sub hτ0]
  field_simp [(Real.rpow_pos_of_pos hτ0 _).ne', h1p, hD]; ring

/-- Leading long-lag (`τ → ∞`) ACVF asymptotic for the two-point Hurst distribution when
`H₂ ≠ 1 / 2`. -/
theorem twoPointHurstMeasure_fbmreACVF_tendsto_atTop {H₁ H₂ p Δ : ℝ}
    (hH₁ : 0 < H₁) (hH : H₁ < H₂) (hH₂ : H₂ < 1) (hH₂_ne : H₂ ≠ 1 / 2)
    (hp₀ : 0 < p) (hp₁ : p < 1) (hΔ : 0 < Δ) :
    Filter.Tendsto
      (fun τ : ℝ ↦ fbmreACVF (twoPointHurstMeasure H₁ H₂ p) τ Δ /
        ((1 - p) * Δ ^ 2 * H₂ * (2 * H₂ - 1) * τ ^ (2 * (H₂ - 1))))
      Filter.atTop (nhds 1) := by
  have h_sub := twoPointHurstMeasure_fbmreACVF_sub_tendsto_atTop hH₁ hH hH₂ hH₂_ne hp₀ hp₁ hΔ
  have h_rem : Filter.Tendsto
      (fun τ : ℝ ↦ (p * Δ ^ 2 * H₁ * (2 * H₁ - 1)) / ((1 - p) * Δ ^ 2 * H₂ * (2 * H₂ - 1)) *
        τ ^ (-(2 * (H₂ - H₁))))
      Filter.atTop (nhds 0) := by
    simpa using (tendsto_rpow_neg_atTop (by linarith : 0 < 2 * (H₂ - H₁))).const_mul _
  have h_sum := h_sub.add h_rem
  rw [add_zero] at h_sum
  refine h_sum.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with τ hτ0
  rw [show -(2 * (H₂ - H₁)) = 2 * (H₁ - 1) - 2 * (H₂ - 1) by ring, Real.rpow_sub hτ0]
  have h1p : 1 - p ≠ 0 := sub_ne_zero.mpr hp₁.ne'
  have hD : Δ ^ 2 * H₂ * (2 * H₂ - 1) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hΔ.ne') (lt_trans hH₁ hH).ne')
      (fun heq ↦ hH₂_ne (by linarith))
  field_simp [(Real.rpow_pos_of_pos hτ0 _).ne', h1p, hD]; ring

/-- When `0 < H₁ < 1 / 2 < H₂ < 1` and `0 < p < 1`, the two-point FBMRE increment ACVF is
strictly positive for all sufficiently large lags `τ`. -/
theorem twoPointHurstMeasure_fbmreACVF_eventually_pos {H₁ H₂ p Δ : ℝ}
    (hH₁ : 0 < H₁) (hH₁_half : H₁ < 1 / 2) (hH₂_half : 1 / 2 < H₂) (hH₂ : H₂ < 1)
    (hp₀ : 0 < p) (hp₁ : p < 1) (hΔ : 0 < Δ) :
    ∀ᶠ τ in Filter.atTop, 0 < fbmreACVF (twoPointHurstMeasure H₁ H₂ p) τ Δ := by
  have h_lim := twoPointHurstMeasure_fbmreACVF_tendsto_atTop hH₁ (lt_trans hH₁_half hH₂_half)
    hH₂ hH₂_half.ne' hp₀ hp₁ hΔ
  filter_upwards [h_lim.eventually (Ioi_mem_nhds zero_lt_one), Filter.eventually_gt_atTop (0 : ℝ)]
    with τ hq hτ0
  have h_den : 0 < (1 - p) * Δ ^ 2 * H₂ * (2 * H₂ - 1) * τ ^ (2 * (H₂ - 1)) :=
    mul_pos (mul_pos (mul_pos (mul_pos (sub_pos.mpr hp₁) (sq_pos_of_pos hΔ)) (by linarith))
      (by linarith)) (Real.rpow_pos_of_pos hτ0 _)
  exact (div_pos_iff_of_pos_right h_den).mp hq

/-- Quantitative persistence transition for the two-point Hurst distribution: whenever
`0 < H₁ < 1 / 2 < H₂ < 1`, `0 < p < 1`, and `Δ > 0` satisfies the short-step threshold
`(1 - p) * (2 ^ (2 * H₂ - 1) - 1) * Δ ^ (2 * (H₂ - H₁)) < p * (1 - 2 ^ (2 * H₁ - 1))`, the ACVF
switches from negative at `τ = Δ` to positive for large `τ`, vanishing at some `τ₀ > Δ`. -/
theorem twoPointHurstMeasure_persistence_transition_of_lt {H₁ H₂ p Δ : ℝ}
    (hH₁ : 0 < H₁) (hH₁_half : H₁ < 1 / 2) (hH₂_half : 1 / 2 < H₂) (hH₂ : H₂ < 1)
    (hp₀ : 0 < p) (hp₁ : p < 1) (hΔ : 0 < Δ)
    (h_thresh : (1 - p) * ((2 : ℝ) ^ (2 * H₂ - 1) - 1) * Δ ^ (2 * (H₂ - H₁)) <
      p * (1 - (2 : ℝ) ^ (2 * H₁ - 1))) :
    fbmreACVF (twoPointHurstMeasure H₁ H₂ p) Δ Δ < 0 ∧
      (∀ᶠ τ in Filter.atTop, 0 < fbmreACVF (twoPointHurstMeasure H₁ H₂ p) τ Δ) ∧
      ∃ τ₀ > Δ, fbmreACVF (twoPointHurstMeasure H₁ H₂ p) τ₀ Δ = 0 := by
  have h_diag : ∀ H : ℝ, 0 < H → fgnACVF H Δ Δ = ((2 : ℝ) ^ (2 * H - 1) - 1) * Δ ^ (2 * H) := by
    intro H hH
    rw [fgnACVF_apply, sub_self, abs_zero, Real.zero_rpow (by linarith), add_zero,
      show Δ + Δ = 2 * Δ by ring, Real.mul_rpow (by norm_num) hΔ.le]
    have h2 : (1 / 2 : ℝ) * (2 : ℝ) ^ (2 * H) = (2 : ℝ) ^ (2 * H - 1) := by
      rw [one_div, ← Real.rpow_neg_one, ← Real.rpow_add (by norm_num)]; ring_nf
    calc (1 / 2 : ℝ) * ((2 : ℝ) ^ (2 * H) * Δ ^ (2 * H) - 2 * Δ ^ (2 * H))
        = ((1 / 2 : ℝ) * (2 : ℝ) ^ (2 * H) - 1) * Δ ^ (2 * H) := by ring
      _ = ((2 : ℝ) ^ (2 * H - 1) - 1) * Δ ^ (2 * H) := by rw [h2]
  have h_neg : fbmreACVF (twoPointHurstMeasure H₁ H₂ p) Δ Δ < 0 := by
    rw [twoPointHurstMeasure_fbmreACVF hp₀.le hp₁.le, h_diag H₁ hH₁, h_diag H₂ (by linarith)]
    have hΔ1 : 0 < Δ ^ (2 * H₁) := Real.rpow_pos_of_pos hΔ _
    have hpow : Δ ^ (2 * H₂) = Δ ^ (2 * (H₂ - H₁)) * Δ ^ (2 * H₁) := by
      rw [← Real.rpow_add hΔ]; ring_nf
    rw [hpow]; nlinarith
  have h_ev := twoPointHurstMeasure_fbmreACVF_eventually_pos hH₁ hH₁_half hH₂_half hH₂ hp₀ hp₁ hΔ
  obtain ⟨T, hT_pos, hΔT⟩ := (h_ev.and (Filter.eventually_gt_atTop Δ)).exists
  have h_cont : ContinuousOn (fun τ : ℝ ↦ fbmreACVF (twoPointHurstMeasure H₁ H₂ p) τ Δ)
      (Set.Icc Δ T) := by
    have hfgn : ∀ H : ℝ, 0 < H → ContinuousOn (fun τ : ℝ ↦ fgnACVF H τ Δ) (Set.Icc Δ T) :=
      fun H hH ↦
        (((continuous_id.add continuous_const).continuousOn.rpow_const
          (fun _ _ ↦ Or.inr (by linarith))).add
        ((continuous_id.sub continuous_const).abs.continuousOn.rpow_const
          (fun _ _ ↦ Or.inr (by linarith)))).sub
        ((continuous_id.continuousOn.rpow_const (fun _ _ ↦ Or.inr (by linarith))).const_mul 2)
        |>.const_mul (1 / 2 : ℝ)
    exact ContinuousOn.congr (f := fun τ ↦ p * fgnACVF H₁ τ Δ + (1 - p) * fgnACVF H₂ τ Δ)
      (((hfgn H₁ hH₁).const_mul p).add ((hfgn H₂ (by linarith)).const_mul (1 - p)))
      (fun τ _ ↦ twoPointHurstMeasure_fbmreACVF hp₀.le hp₁.le τ Δ)
  obtain ⟨τ₀, hτ₀_mem, hτ₀_zero⟩ := intermediate_value_Icc hΔT.le h_cont ⟨h_neg.le, hT_pos.le⟩
  refine ⟨h_neg, h_ev, τ₀, lt_of_le_of_ne hτ₀_mem.1 fun heq ↦ ?_, hτ₀_zero⟩
  dsimp only at hτ₀_zero; rw [← heq] at hτ₀_zero; linarith

/-- Existence of the persistence transition for the two-point Hurst distribution: whenever
`0 < H₁ < 1 / 2 < H₂ < 1` and `0 < p < 1`, for all sufficiently small `Δ > 0` the ACVF switches
from negative at `τ = Δ` to eventually positive as `τ → ∞`, vanishing at some `τ₀ > Δ`. -/
theorem twoPointHurstMeasure_persistence_transition {H₁ H₂ p : ℝ}
    (hH₁ : 0 < H₁) (hH₁_half : H₁ < 1 / 2) (hH₂_half : 1 / 2 < H₂) (hH₂ : H₂ < 1)
    (hp₀ : 0 < p) (hp₁ : p < 1) :
    ∃ Δ₀ > 0, ∀ Δ ∈ Set.Ioo (0 : ℝ) Δ₀,
      fbmreACVF (twoPointHurstMeasure H₁ H₂ p) Δ Δ < 0 ∧
      (∀ᶠ τ in Filter.atTop, 0 < fbmreACVF (twoPointHurstMeasure H₁ H₂ p) τ Δ) ∧
      ∃ τ₀ > Δ, fbmreACVF (twoPointHurstMeasure H₁ H₂ p) τ₀ Δ = 0 := by
  have h_exp₁ : (2 : ℝ) ^ (2 * H₁ - 1) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have h_tend : Filter.Tendsto
      (fun Δ : ℝ ↦ (1 - p) * ((2 : ℝ) ^ (2 * H₂ - 1) - 1) * Δ ^ (2 * (H₂ - H₁)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    simpa using (tendsto_rpow_pos_nhdsGT_zero (by linarith : 0 < 2 * (H₂ - H₁))).const_mul
      ((1 - p) * ((2 : ℝ) ^ (2 * H₂ - 1) - 1))
  have h_ev := h_tend.eventually
    (Iio_mem_nhds (by nlinarith : 0 < p * (1 - (2 : ℝ) ^ (2 * H₁ - 1))))
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h_ev
  obtain ⟨Δ₀, hΔ₀_pos, hΔ₀⟩ := h_ev
  exact ⟨Δ₀, hΔ₀_pos, fun Δ hΔ ↦
    twoPointHurstMeasure_persistence_transition_of_lt hH₁ hH₁_half hH₂_half hH₂ hp₀ hp₁ hΔ.1
      (hΔ₀ (by simpa [Real.dist_eq, abs_of_pos hΔ.1] using hΔ.2) hΔ.1)⟩

/-! ### Part 2: Uniform Distribution on `[H₁, H₂]` -/

/-- `stdNormalCDF x` equals `cdf (gaussianReal 0 1) x`. -/
theorem stdNormalCDF_eq_cdf (x : ℝ) : stdNormalCDF x = cdf (gaussianReal 0 1) x := by
  rw [stdNormalCDF_apply, TauCeti.Probability.integral_Iic_gaussianPDFReal 0 one_ne_zero x,
    TauCeti.Probability.cdf_gaussianReal_zero_one]; simp

/-- `stdNormalCDF x` equals `1 - gaussianQ x`. -/
theorem stdNormalCDF_eq_one_sub_gaussianQ (x : ℝ) : stdNormalCDF x = 1 - gaussianQ x := by
  rw [stdNormalCDF_eq_cdf, ProbabilityTheory.gaussianQ_eq_one_sub_cdf]; ring

/-- Standard normal tail asymptotic (Mills' ratio):
`(1 - Φ(x)) / (exp(-x^2 / 2) / (√(2π) x)) → 1` as `x → ∞`. -/
theorem stdNormalCDF_tail_tendsto_atTop :
    Filter.Tendsto
      (fun x : ℝ ↦ (1 - stdNormalCDF x) / (Real.exp (-x ^ 2 / 2) / (Real.sqrt (2 * Real.pi) * x)))
      Filter.atTop (nhds 1) := by
  refine tendsto_mul_millsRatio_atTop.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx
  rw [stdNormalCDF_eq_one_sub_gaussianQ, sub_sub_cancel,
    gaussianQ_eq_millsRatio_mul_gaussianPDFReal, TauCeti.Probability.gaussianPDFReal_zero_one]
  field_simp [hx.ne', (Real.sqrt_pos.mpr (by positivity : 0 < 2 * Real.pi)).ne']

/-- The uniform Hurst measure on `[H₁, H₂]` is a probability measure whenever `H₁ < H₂`. -/
theorem isProbabilityMeasure_uniformHurstMeasure {H₁ H₂ : ℝ} (hH : H₁ < H₂) :
    IsProbabilityMeasure (uniformHurstMeasure H₁ H₂) := by
  refine ⟨?_⟩
  rw [uniformHurstMeasure_apply, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  have h_eq : (∫⁻ h, ENNReal.ofReal (uniformHurstPDF H₁ H₂ h)) =
      ∫⁻ h in Set.Icc H₁ H₂, ENNReal.ofReal (H₂ - H₁)⁻¹ := by
    rw [← lintegral_indicator measurableSet_Icc]
    congr 1; ext h; by_cases hh : h ∈ Set.Icc H₁ H₂ <;> simp [uniformHurstPDF_apply, hh]
  rw [h_eq, setLIntegral_const, Real.volume_Icc,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr (sub_pos.mpr hH).le),
    inv_mul_cancel₀ (sub_ne_zero.mpr hH.ne'), ENNReal.ofReal_one]

/-- The uniform Hurst measure on `[H₁, H₂]` assigns measure zero outside `(0, 1)`. -/
theorem uniformHurstMeasure_compl_Ioo_eq_zero {H₁ H₂ : ℝ} (hH₁ : 0 < H₁) (hH₂ : H₂ < 1) :
    uniformHurstMeasure H₁ H₂ (Set.Ioo (0 : ℝ) 1)ᶜ = 0 := by
  have hm : Measurable (fun h ↦ ENNReal.ofReal (uniformHurstPDF H₁ H₂ h)) :=
    (measurable_const.indicator measurableSet_Icc).ennreal_ofReal
  rw [uniformHurstMeasure_apply, withDensity_apply_eq_zero hm]
  have h_empty : {h | ENNReal.ofReal (uniformHurstPDF H₁ H₂ h) ≠ 0} ∩ (Set.Ioo (0 : ℝ) 1)ᶜ = ∅ := by
    ext h; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_Ioo,
      Set.mem_empty_iff_false, iff_false, not_and]; intro hne h0
    have hh : h ∈ Set.Icc H₁ H₂ := by by_contra hnot; simp [uniformHurstPDF_apply, hnot] at hne
    exact absurd (lt_of_le_of_lt hh.2 hH₂) (h0 (lt_of_lt_of_le hH₁ hh.1))
  rw [h_empty, measure_empty]

/-- Integration against `uniformHurstMeasure H₁ H₂` equals the normalized interval integral. -/
theorem uniformHurstMeasure_integral {H₁ H₂ : ℝ} (hH : H₁ < H₂) (f : ℝ → ℝ) :
    ∫ h, f h ∂uniformHurstMeasure H₁ H₂ = (H₂ - H₁)⁻¹ * ∫ h in H₁..H₂, f h := by
  have hρ : Measurable (uniformHurstPDF H₁ H₂) := measurable_const.indicator measurableSet_Icc
  have hnn : 0 ≤ᵐ[volume] uniformHurstPDF H₁ H₂ := Filter.Eventually.of_forall fun h ↦
    Set.indicator_nonneg (fun _ _ ↦ inv_nonneg.mpr (sub_pos.mpr hH).le) h
  rw [uniformHurstMeasure_apply,
    TauCeti.Probability.integral_withDensity_ofReal hρ.aemeasurable hnn]
  have h_ind : (fun h ↦ uniformHurstPDF H₁ H₂ h • f h) =
      Set.indicator (Set.Icc H₁ H₂) (fun h ↦ (H₂ - H₁)⁻¹ * f h) := by
    ext h; by_cases hh : h ∈ Set.Icc H₁ H₂ <;> simp [uniformHurstPDF_apply, hh, smul_eq_mul]
  rw [h_ind, integral_indicator measurableSet_Icc, integral_const_mul,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hH.le]

/-- Moment generating function of the uniform Hurst distribution at `s = 0`. -/
theorem uniformHurstMeasure_mgf_zero {H₁ H₂ : ℝ} (hH : H₁ < H₂) :
    mgf id (uniformHurstMeasure H₁ H₂) 0 = 1 := by
  have hprob := isProbabilityMeasure_uniformHurstMeasure hH
  rw [mgf]
  simp only [id_eq, zero_mul, Real.exp_zero, integral_const, smul_eq_mul, mul_one]
  rw [Measure.real_def, hprob.measure_univ, ENNReal.toReal_one]

/-- Moment generating function of the uniform Hurst distribution on `[H₁, H₂]` for `s ≠ 0`. -/
theorem uniformHurstMeasure_mgf {H₁ H₂ : ℝ} (hH : H₁ < H₂) {s : ℝ} (hs : s ≠ 0) :
    mgf id (uniformHurstMeasure H₁ H₂) s =
      (Real.exp (H₂ * s) - Real.exp (H₁ * s)) / (s * (H₂ - H₁)) := by
  rw [mgf, uniformHurstMeasure_integral hH]
  simp only [id_eq]
  have hderiv : ∀ h ∈ Set.uIcc H₁ H₂,
      HasDerivAt (fun x ↦ Real.exp (s * x) / s) (Real.exp (s * h)) h := fun h _ ↦
    (((hasDerivAt_id h).const_mul s).exp.div_const s).congr_deriv
      (by simp only [id_eq, mul_one]; exact mul_div_cancel_right₀ _ hs)
  have hint : IntervalIntegrable (fun h ↦ Real.exp (s * h)) volume H₁ H₂ :=
    ((continuous_const.mul continuous_id).rexp).continuousOn.intervalIntegrable
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, mul_comm s H₂, mul_comm s H₁]
  field_simp [hs, (sub_pos.mpr hH).ne']

/-- Integral representation of the marginal PDF for FBMRE with a uniform Hurst distribution. -/
theorem uniformHurstMeasure_fbmrePDF_integral {H₁ H₂ : ℝ} (hH : H₁ < H₂) (x : ℝ) {t : ℝ}
    (ht : 0 < t) :
    fbmrePDF (uniformHurstMeasure H₁ H₂) x t =
      (1 / (H₂ - H₁)) * ∫ h in H₁..H₂,
        Real.exp (-x ^ 2 / (2 * t ^ (2 * h))) / Real.sqrt (2 * Real.pi * t ^ (2 * h)) := by
  rw [fbmrePDF_apply, uniformHurstMeasure_integral hH, one_div]
  congr 1
  refine intervalIntegral.integral_congr fun h _ ↦ ?_
  simp only [gaussianPDFReal_def, sub_zero, Real.coe_toNNReal _ (Real.rpow_pos_of_pos ht _).le]
  ring

/-- Marginal PDF of the uniform FBMRE at unit time `t = 1` equals the standard Gaussian PDF. -/
theorem uniformHurstMeasure_fbmrePDF_one {H₁ H₂ : ℝ} (hH : H₁ < H₂) (x : ℝ) :
    fbmrePDF (uniformHurstMeasure H₁ H₂) x 1 = gaussianPDFReal 0 1 x := by
  rw [fbmrePDF_apply, uniformHurstMeasure_integral hH]
  simp only [Real.one_rpow, Real.toNNReal_one, intervalIntegral.integral_const, smul_eq_mul]
  field_simp [(sub_pos.mpr hH).ne']

/-- Closed-form marginal PDF of FBMRE with a uniform Hurst distribution on `[H₁, H₂]` for
`x ≠ 0`, `t > 0`, `t ≠ 1`. -/
theorem uniformHurstMeasure_fbmrePDF {H₁ H₂ : ℝ} (hH : H₁ < H₂) {x : ℝ} (hx : x ≠ 0)
    {t : ℝ} (ht₀ : 0 < t) (ht₁ : t ≠ 1) :
    fbmrePDF (uniformHurstMeasure H₁ H₂) x t =
      (stdNormalCDF (x / t ^ H₁) - stdNormalCDF (x / t ^ H₂)) /
        (x * (H₂ - H₁) * Real.log t) := by
  rw [uniformHurstMeasure_fbmrePDF_integral hH x ht₀]
  let F : ℝ → ℝ := fun h ↦ cdf (gaussianReal 0 1) (x * t ^ (-h))
  have hderiv : ∀ h ∈ Set.uIcc H₁ H₂, HasDerivAt F
      (-(x * Real.log t) *
        (Real.exp (-x ^ 2 / (2 * t ^ (2 * h))) / Real.sqrt (2 * Real.pi * t ^ (2 * h)))) h := by
    intro h _
    have hc := (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero _).comp h
      (((hasDerivAt_id h).neg.const_rpow ht₀).const_mul x)
    refine hc.congr_deriv ?_
    dsimp only [Pi.neg_apply, id_eq]
    rw [TauCeti.Probability.gaussianPDFReal_zero_one, sqrt_two_pi_mul_rpow ht₀ h,
      Real.rpow_neg ht₀.le]
    have hsq : -((x * (t ^ h)⁻¹) ^ 2 / 2) = -(x ^ 2 / (2 * t ^ (2 * h))) := by
      rw [mul_pow, inv_pow, ← Real.rpow_two (t ^ h), ← Real.rpow_mul ht₀.le, mul_comm h 2]; ring
    rw [hsq]
    field_simp [(Real.rpow_pos_of_pos ht₀ h).ne',
      (Real.sqrt_pos.mpr (by positivity : 0 < 2 * Real.pi)).ne']
  have hcont : Continuous (fun h : ℝ ↦
      Real.exp (-x ^ 2 / (2 * t ^ (2 * h))) / Real.sqrt (2 * Real.pi * t ^ (2 * h))) := by
    have hpow : Continuous (fun h : ℝ ↦ t ^ (2 * h)) :=
      continuous_const.rpow (continuous_const.mul continuous_id) fun _ ↦ Or.inl ht₀.ne'
    exact (Continuous.rexp (continuous_const.div (hpow.const_mul 2) fun h ↦
      mul_ne_zero two_ne_zero (Real.rpow_pos_of_pos ht₀ _).ne')).div
      ((hpow.const_mul (2 * Real.pi)).sqrt) fun h ↦
      (Real.sqrt_pos.mpr (mul_pos (by positivity) (Real.rpow_pos_of_pos ht₀ _))).ne'
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((hcont.const_mul (-(x * Real.log t))).continuousOn.intervalIntegrable (a := H₁) (b := H₂))
  rw [intervalIntegral.integral_const_mul] at hftc
  have hF : ∀ H : ℝ, F H = stdNormalCDF (x / t ^ H) := fun H ↦ by
    rw [stdNormalCDF_eq_cdf]; dsimp [F]; rw [Real.rpow_neg ht₀.le, div_eq_mul_inv]
  have hlog : Real.log t ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one ht₀ ht₁
  have hint_eq : ∫ h in H₁..H₂,
      Real.exp (-x ^ 2 / (2 * t ^ (2 * h))) / Real.sqrt (2 * Real.pi * t ^ (2 * h)) =
      (stdNormalCDF (x / t ^ H₁) - stdNormalCDF (x / t ^ H₂)) / (x * Real.log t) := by
    rw [← hF H₁, ← hF H₂]; apply eq_div_of_mul_eq (mul_ne_zero hx hlog); linarith [hftc]
  rw [hint_eq]; field_simp [hx, hlog, (sub_pos.mpr hH).ne']

/-- Origin PDF for the uniform Hurst distribution for `t > 0`, `t ≠ 1`. -/
theorem uniformHurstMeasure_fbmrePDF_zero {H₁ H₂ : ℝ} (hH : H₁ < H₂) {t : ℝ}
    (ht₀ : 0 < t) (ht₁ : t ≠ 1) :
    fbmrePDF (uniformHurstMeasure H₁ H₂) 0 t =
      1 / (Real.sqrt (2 * Real.pi) * (H₂ - H₁) * Real.log t) * (1 / t ^ H₁ - 1 / t ^ H₂) := by
  rw [uniformHurstMeasure_fbmrePDF_integral hH 0 ht₀]
  have hpi : Real.sqrt (2 * Real.pi) ≠ 0 := by positivity
  have hlog : Real.log t ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one ht₀ ht₁
  have hderiv : ∀ h ∈ Set.uIcc H₁ H₂,
      HasDerivAt (fun u ↦ -(Real.sqrt (2 * Real.pi) * Real.log t)⁻¹ * t ^ (-u))
        ((Real.sqrt (2 * Real.pi))⁻¹ * t ^ (-h)) h := fun h _ ↦
    (((hasDerivAt_id h).neg.const_rpow ht₀).const_mul
      (-(Real.sqrt (2 * Real.pi) * Real.log t)⁻¹)).congr_deriv (by dsimp; field_simp [hpi, hlog])
  have hcont : Continuous (fun h : ℝ ↦ (Real.sqrt (2 * Real.pi))⁻¹ * t ^ (-h)) :=
    continuous_const.mul (continuous_const.rpow continuous_id.neg fun _ ↦ Or.inl ht₀.ne')
  have h_eq : ∫ h in H₁..H₂,
      Real.exp (-0 ^ 2 / (2 * t ^ (2 * h))) / Real.sqrt (2 * Real.pi * t ^ (2 * h)) =
      ∫ h in H₁..H₂, (Real.sqrt (2 * Real.pi))⁻¹ * t ^ (-h) := by
    refine intervalIntegral.integral_congr fun h _ ↦ ?_
    rw [zero_pow two_ne_zero, neg_zero, zero_div, Real.exp_zero, sqrt_two_pi_mul_rpow ht₀ h,
      Real.rpow_neg ht₀.le]; ring
  rw [h_eq,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.continuousOn.intervalIntegrable,
    Real.rpow_neg ht₀.le, Real.rpow_neg ht₀.le]
  field_simp [hpi, hlog, (sub_pos.mpr hH).ne']; ring

/-- Short-time (`t → 0+`) origin PDF asymptotic for the uniform Hurst distribution. -/
theorem uniformHurstMeasure_fbmrePDF_zero_tendsto_nhdsGT_zero {H₁ H₂ : ℝ} (hH : H₁ < H₂) :
    Filter.Tendsto
      (fun t : ℝ ↦ fbmrePDF (uniformHurstMeasure H₁ H₂) 0 t /
        (t ^ (-H₂) / (Real.sqrt (2 * Real.pi) * (H₂ - H₁) * Real.log (1 / t))))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
  have h_lim : Filter.Tendsto (fun t : ℝ ↦ 1 - t ^ (H₂ - H₁))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
    simpa using tendsto_const_nhds.sub (tendsto_rpow_pos_nhdsGT_zero (sub_pos.mpr hH))
  refine h_lim.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
  rw [uniformHurstMeasure_fbmrePDF_zero hH ht.1 ht.2.ne, one_div t, Real.log_inv,
    Real.rpow_neg ht.1.le, Real.rpow_sub ht.1]
  have hpi : Real.sqrt (2 * Real.pi) ≠ 0 := by positivity
  have hlog : Real.log t ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one ht.1 ht.2.ne
  field_simp [hpi, hlog, (sub_pos.mpr hH).ne', (Real.rpow_pos_of_pos ht.1 H₁).ne',
    (Real.rpow_pos_of_pos ht.1 H₂).ne']
  ring

/-- Long-time (`t → ∞`) origin PDF asymptotic for the uniform Hurst distribution. -/
theorem uniformHurstMeasure_fbmrePDF_zero_tendsto_atTop {H₁ H₂ : ℝ} (hH : H₁ < H₂) :
    Filter.Tendsto
      (fun t : ℝ ↦ fbmrePDF (uniformHurstMeasure H₁ H₂) 0 t /
        (t ^ (-H₁) / (Real.sqrt (2 * Real.pi) * (H₂ - H₁) * Real.log t)))
      Filter.atTop (nhds 1) := by
  have h_lim : Filter.Tendsto (fun t : ℝ ↦ 1 - t ^ (-(H₂ - H₁))) Filter.atTop (nhds 1) := by
    simpa using tendsto_const_nhds.sub (tendsto_rpow_neg_atTop (sub_pos.mpr hH))
  refine h_lim.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with t ht1
  have ht0 : 0 < t := lt_trans zero_lt_one ht1
  rw [uniformHurstMeasure_fbmrePDF_zero hH ht0 ht1.ne', one_div (t ^ H₁), one_div (t ^ H₂),
    ← Real.rpow_neg ht0.le, ← Real.rpow_neg ht0.le,
    show -(H₂ - H₁) = (-H₂) - (-H₁) by ring, Real.rpow_sub ht0]
  have hpi : Real.sqrt (2 * Real.pi) ≠ 0 := by positivity
  have hlog : Real.log t ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one ht0 ht1.ne'
  field_simp [hpi, hlog, (sub_pos.mpr hH).ne', (Real.rpow_pos_of_pos ht0 (-H₁)).ne']

private lemma gaussian_tail_den_eq {x t : ℝ} (hx : x ≠ 0) (ht₀ : 0 < t) (H : ℝ) :
    Real.exp (-(x / t ^ H) ^ 2 / 2) / (Real.sqrt (2 * Real.pi) * (x / t ^ H)) =
      t ^ H * Real.exp (-x ^ 2 / (2 * t ^ (2 * H))) / (Real.sqrt (2 * Real.pi) * x) := by
  have hpow : (x / t ^ H) ^ 2 / 2 = x ^ 2 / (2 * t ^ (2 * H)) := by
    rw [div_pow, ← Real.rpow_two (t ^ H), ← Real.rpow_mul ht₀.le, mul_comm H]; ring
  have hpow2 : t ^ (2 * H) = (t ^ H) ^ 2 := by
    rw [mul_comm, Real.rpow_mul ht₀.le, Real.rpow_two]
  rw [show -(x / t ^ H) ^ 2 / 2 = -((x / t ^ H) ^ 2 / 2) by ring, hpow, hpow2]
  field_simp [hx, (Real.sqrt_pos.mpr (by positivity : 0 < 2 * Real.pi)).ne',
    (Real.rpow_pos_of_pos ht₀ H).ne']

private lemma uniformHurstMeasure_fbmrePDF_div_tail_eq {H₁ H₂ H x t c : ℝ}
    (hH : H₁ < H₂) (hx : 0 < x) (ht₀ : 0 < t) (ht₁ : t ≠ 1) (hc : c ≠ 0) :
    fbmrePDF (uniformHurstMeasure H₁ H₂) x t /
      (t ^ H * Real.exp (-x ^ 2 / (2 * t ^ (2 * H))) /
        (Real.sqrt (2 * Real.pi) * (H₂ - H₁) * x ^ 2 * c)) =
      (gaussianQ (x / t ^ H₂) - gaussianQ (x / t ^ H₁)) /
        (Real.exp (-(x / t ^ H) ^ 2 / 2) / (Real.sqrt (2 * Real.pi) * (x / t ^ H))) *
      (c / Real.log t) := by
  rw [uniformHurstMeasure_fbmrePDF hH hx.ne' ht₀ ht₁, gaussian_tail_den_eq hx.ne' ht₀ H,
    stdNormalCDF_eq_one_sub_gaussianQ, stdNormalCDF_eq_one_sub_gaussianQ]
  field_simp [hx.ne', Real.log_ne_zero_of_pos_of_ne_one ht₀ ht₁, hc,
    (Real.sqrt_pos.mpr (by positivity : 0 < 2 * Real.pi)).ne',
    (Real.rpow_pos_of_pos ht₀ H).ne', (sub_pos.mpr hH).ne', Real.exp_ne_zero _]
  ring

/-- Large-`x` (`x → +∞`) PDF tail asymptotic for the uniform Hurst distribution at short times
`0 < t < 1`. -/
theorem uniformHurstMeasure_fbmrePDF_tendsto_atTop_of_lt_one {H₁ H₂ t : ℝ}
    (hH : H₁ < H₂) (ht₀ : 0 < t) (ht₁ : t < 1) :
    Filter.Tendsto
      (fun x : ℝ ↦ fbmrePDF (uniformHurstMeasure H₁ H₂) x t /
        (t ^ H₁ * Real.exp (-x ^ 2 / (2 * t ^ (2 * H₁))) /
          (Real.sqrt (2 * Real.pi) * (H₂ - H₁) * x ^ 2 * Real.log (1 / t))))
      Filter.atTop (nhds 1) := by
  have h_div : Filter.Tendsto (fun x : ℝ ↦ x / t ^ H₁) Filter.atTop Filter.atTop :=
    Filter.Tendsto.atTop_div_const (Real.rpow_pos_of_pos ht₀ H₁) Filter.tendsto_id
  have h_main := (stdNormalCDF_tail_tendsto_atTop.comp h_div).sub
    (gaussianQ_div_tail_tendsto_zero (Real.rpow_pos_of_pos ht₀ H₂)
      (Real.rpow_lt_rpow_of_exponent_gt ht₀ ht₁ hH))
  rw [sub_zero] at h_main
  refine h_main.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx
  have hlog : Real.log t ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one ht₀ ht₁.ne
  dsimp only [Function.comp_def]
  rw [uniformHurstMeasure_fbmrePDF_div_tail_eq hH hx ht₀ ht₁.ne
    (by rw [one_div, Real.log_inv]; exact neg_ne_zero.mpr hlog),
    stdNormalCDF_eq_one_sub_gaussianQ, gaussian_tail_den_eq hx.ne' ht₀ H₁,
    show (t ^ H₁) ^ 2 = t ^ (2 * H₁) by rw [← Real.rpow_two, ← Real.rpow_mul ht₀.le, mul_comm H₁],
    one_div, Real.log_inv, neg_div_self hlog]
  ring

/-- Large-`x` (`x → +∞`) PDF tail asymptotic for the uniform Hurst distribution at long times
`t > 1`. -/
theorem uniformHurstMeasure_fbmrePDF_tendsto_atTop_of_one_lt {H₁ H₂ t : ℝ}
    (hH : H₁ < H₂) (ht₁ : 1 < t) :
    Filter.Tendsto
      (fun x : ℝ ↦ fbmrePDF (uniformHurstMeasure H₁ H₂) x t /
        (t ^ H₂ * Real.exp (-x ^ 2 / (2 * t ^ (2 * H₂))) /
          (Real.sqrt (2 * Real.pi) * (H₂ - H₁) * x ^ 2 * Real.log t)))
      Filter.atTop (nhds 1) := by
  have ht₀ : 0 < t := lt_trans zero_lt_one ht₁
  have h_div : Filter.Tendsto (fun x : ℝ ↦ x / t ^ H₂) Filter.atTop Filter.atTop :=
    Filter.Tendsto.atTop_div_const (Real.rpow_pos_of_pos ht₀ H₂) Filter.tendsto_id
  have h_main := (stdNormalCDF_tail_tendsto_atTop.comp h_div).sub
    (gaussianQ_div_tail_tendsto_zero (Real.rpow_pos_of_pos ht₀ H₁)
      (Real.rpow_lt_rpow_of_exponent_lt ht₁ hH))
  rw [sub_zero] at h_main
  refine h_main.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx
  have hlog : Real.log t ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one ht₀ ht₁.ne'
  dsimp only [Function.comp_def]
  rw [uniformHurstMeasure_fbmrePDF_div_tail_eq hH hx ht₀ ht₁.ne' hlog,
    stdNormalCDF_eq_one_sub_gaussianQ, gaussian_tail_den_eq hx.ne' ht₀ H₂,
    show (t ^ H₂) ^ 2 = t ^ (2 * H₂) by rw [← Real.rpow_two, ← Real.rpow_mul ht₀.le, mul_comm H₂],
    div_self hlog]
  ring

/-- Large-`x` (`x → -∞`) PDF tail asymptotic for the uniform Hurst distribution at short times
`0 < t < 1`. -/
theorem uniformHurstMeasure_fbmrePDF_tendsto_atBot_of_lt_one {H₁ H₂ t : ℝ}
    (hH : H₁ < H₂) (ht₀ : 0 < t) (ht₁ : t < 1) :
    Filter.Tendsto
      (fun x : ℝ ↦ fbmrePDF (uniformHurstMeasure H₁ H₂) x t /
        (t ^ H₁ * Real.exp (-x ^ 2 / (2 * t ^ (2 * H₁))) /
          (Real.sqrt (2 * Real.pi) * (H₂ - H₁) * x ^ 2 * Real.log (1 / t))))
      Filter.atBot (nhds 1) := by
  refine ((uniformHurstMeasure_fbmrePDF_tendsto_atTop_of_lt_one hH ht₀ ht₁).comp
    Filter.tendsto_neg_atBot_atTop).congr fun x ↦ ?_
  simp only [Function.comp_def, fbmrePDF_apply, gaussianPDFReal_def, sub_zero, neg_sq]

/-- Large-`x` (`x → -∞`) PDF tail asymptotic for the uniform Hurst distribution at long times
`t > 1`. -/
theorem uniformHurstMeasure_fbmrePDF_tendsto_atBot_of_one_lt {H₁ H₂ t : ℝ}
    (hH : H₁ < H₂) (ht₁ : 1 < t) :
    Filter.Tendsto
      (fun x : ℝ ↦ fbmrePDF (uniformHurstMeasure H₁ H₂) x t /
        (t ^ H₂ * Real.exp (-x ^ 2 / (2 * t ^ (2 * H₂))) /
          (Real.sqrt (2 * Real.pi) * (H₂ - H₁) * x ^ 2 * Real.log t)))
      Filter.atBot (nhds 1) := by
  refine ((uniformHurstMeasure_fbmrePDF_tendsto_atTop_of_one_lt hH ht₁).comp
    Filter.tendsto_neg_atBot_atTop).congr fun x ↦ ?_
  simp only [Function.comp_def, fbmrePDF_apply, gaussianPDFReal_def, sub_zero, neg_sq]

/-- Mean squared displacement of the uniform FBMRE at unit time `t = 1`. -/
theorem uniformHurstMeasure_fbmreMSD_one {H₁ H₂ : ℝ} (hH : H₁ < H₂) :
    fbmreMSD (uniformHurstMeasure H₁ H₂) 1 = 1 := by
  rw [fbmreMSD_apply, Real.log_one, mul_zero, uniformHurstMeasure_mgf_zero hH]

/-- Mean squared displacement of FBMRE with a uniform Hurst distribution on `[H₁, H₂]` for
`t > 0`, `t ≠ 1`. -/
theorem uniformHurstMeasure_fbmreMSD {H₁ H₂ : ℝ} (hH : H₁ < H₂) {t : ℝ}
    (ht₀ : 0 < t) (ht₁ : t ≠ 1) :
    fbmreMSD (uniformHurstMeasure H₁ H₂) t =
      (t ^ (2 * H₂) - t ^ (2 * H₁)) / (2 * (H₂ - H₁) * Real.log t) := by
  have h2log : 2 * Real.log t ≠ 0 :=
    mul_ne_zero two_ne_zero (Real.log_ne_zero_of_pos_of_ne_one ht₀ ht₁)
  rw [fbmreMSD_apply, uniformHurstMeasure_mgf hH h2log,
    show H₁ * (2 * Real.log t) = Real.log t * (2 * H₁) by ring,
    show H₂ * (2 * Real.log t) = Real.log t * (2 * H₂) by ring,
    ← Real.rpow_def_of_pos ht₀, ← Real.rpow_def_of_pos ht₀]; ring

/-- Accelerating diffusion (short-time regime) for the uniform Hurst distribution. -/
theorem uniformHurstMeasure_fbmreMSD_tendsto_nhdsGT_zero {H₁ H₂ : ℝ} (hH : H₁ < H₂) :
    Filter.Tendsto
      (fun t : ℝ ↦ fbmreMSD (uniformHurstMeasure H₁ H₂) t /
        (t ^ (2 * H₁) / (2 * (H₂ - H₁) * Real.log (1 / t))))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
  have h_lim : Filter.Tendsto (fun t : ℝ ↦ 1 - t ^ (2 * (H₂ - H₁)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
    simpa using tendsto_const_nhds.sub (tendsto_rpow_pos_nhdsGT_zero (by linarith))
  refine h_lim.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
  rw [uniformHurstMeasure_fbmreMSD hH ht.1 ht.2.ne, one_div, Real.log_inv,
    show 2 * (H₂ - H₁) = 2 * H₂ - 2 * H₁ by ring, Real.rpow_sub ht.1]
  field_simp [(Real.rpow_pos_of_pos ht.1 (2 * H₁)).ne', (sub_pos.mpr hH).ne',
    (Real.log_ne_zero_of_pos_of_ne_one ht.1 ht.2.ne)]; ring

/-- Accelerating diffusion (long-time regime) for the uniform Hurst distribution. -/
theorem uniformHurstMeasure_fbmreMSD_tendsto_atTop {H₁ H₂ : ℝ} (hH : H₁ < H₂) :
    Filter.Tendsto
      (fun t : ℝ ↦ fbmreMSD (uniformHurstMeasure H₁ H₂) t /
        (t ^ (2 * H₂) / (2 * (H₂ - H₁) * Real.log t)))
      Filter.atTop (nhds 1) := by
  have h_lim : Filter.Tendsto (fun t : ℝ ↦ 1 - t ^ (-(2 * (H₂ - H₁)))) Filter.atTop (nhds 1) := by
    simpa using tendsto_const_nhds.sub (tendsto_rpow_neg_atTop (by linarith : 0 < 2 * (H₂ - H₁)))
  refine h_lim.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with t ht1
  have ht0 : 0 < t := lt_trans zero_lt_one ht1
  rw [uniformHurstMeasure_fbmreMSD hH ht0 ht1.ne',
    show -(2 * (H₂ - H₁)) = 2 * H₁ - 2 * H₂ by ring, Real.rpow_sub ht0]
  field_simp [(Real.rpow_pos_of_pos ht0 (2 * H₂)).ne', (sub_pos.mpr hH).ne',
    (Real.log_ne_zero_of_pos_of_ne_one ht0 ht1.ne')]

/-- Interval integral formula for the uniform FBMRE increment ACVF. -/
theorem uniformHurstMeasure_fbmreACVF_eq_integral {H₁ H₂ : ℝ} (hH : H₁ < H₂) (τ Δ : ℝ) :
    fbmreACVF (uniformHurstMeasure H₁ H₂) τ Δ = (H₂ - H₁)⁻¹ * ∫ h in H₁..H₂, fgnACVF h τ Δ := by
  rw [fbmreACVF_apply, uniformHurstMeasure_integral hH]

/-- Repaired exact increment ACVF for the uniform Hurst distribution on `[H₁, H₂]` (with the true
factors `1 / (4 (H₂ - H₁))` and `1 / (2 (H₂ - H₁))`). -/
theorem uniformHurstMeasure_fbmreACVF {H₁ H₂ : ℝ} (hH : H₁ < H₂) {τ Δ : ℝ}
    (hτ : 0 < τ) (hτ₁ : τ ≠ 1) (hsum₀ : 0 < τ + Δ) (hsum₁ : τ + Δ ≠ 1)
    (hdiff₀ : τ ≠ Δ) (hdiff₁ : |τ - Δ| ≠ 1) :
    fbmreACVF (uniformHurstMeasure H₁ H₂) τ Δ =
      1 / (4 * (H₂ - H₁)) *
          ((τ + Δ) ^ (2 * H₂) / Real.log (τ + Δ) + |τ - Δ| ^ (2 * H₂) / Real.log |τ - Δ|) -
        1 / (4 * (H₂ - H₁)) *
          ((τ + Δ) ^ (2 * H₁) / Real.log (τ + Δ) + |τ - Δ| ^ (2 * H₁) / Real.log |τ - Δ|) -
        1 / (2 * (H₂ - H₁)) * (τ ^ (2 * H₂) / Real.log τ - τ ^ (2 * H₁) / Real.log τ) := by
  have hint_rpow : ∀ a : ℝ, 0 < a → a ≠ 1 →
      (H₂ - H₁)⁻¹ * ∫ h in H₁..H₂, a ^ (2 * h) =
        1 / (2 * (H₂ - H₁)) * ((a ^ (2 * H₂) - a ^ (2 * H₁)) / Real.log a) := fun a ha ha1 ↦ by
    rw [intervalIntegral_rpow_two_mul ha ha1]
    field_simp [(sub_pos.mpr hH).ne', Real.log_ne_zero_of_pos_of_ne_one ha ha1]
  have hci : ∀ a : ℝ, 0 < a → IntervalIntegrable (fun h : ℝ ↦ a ^ (2 * h)) volume H₁ H₂ :=
    fun a ha ↦ (continuous_const.rpow (continuous_const.mul continuous_id)
      fun _ ↦ Or.inl ha.ne').continuousOn.intervalIntegrable
  have h1 := hci (τ + Δ) hsum₀
  have h2 := hci |τ - Δ| (abs_pos.mpr (sub_ne_zero.mpr hdiff₀))
  have h3 := hci τ hτ
  rw [uniformHurstMeasure_fbmreACVF_eq_integral hH]
  have h_split : ∫ h in H₁..H₂, fgnACVF h τ Δ =
      (1 / 2 : ℝ) * ((∫ h in H₁..H₂, (τ + Δ) ^ (2 * h)) + (∫ h in H₁..H₂, |τ - Δ| ^ (2 * h))) -
        ∫ h in H₁..H₂, τ ^ (2 * h) := by
    simp only [fgnACVF_def]
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub (h1.add h2) (h3.const_mul 2),
      intervalIntegral.integral_add h1 h2, intervalIntegral.integral_const_mul]
    ring
  rw [h_split, mul_sub, mul_left_comm (H₂ - H₁)⁻¹ (1 / 2 : ℝ), mul_add,
    hint_rpow (τ + Δ) hsum₀ hsum₁,
    hint_rpow |τ - Δ| (abs_pos.mpr (sub_ne_zero.mpr hdiff₀)) hdiff₁,
    hint_rpow τ hτ hτ₁]
  field_simp [(sub_pos.mpr hH).ne', Real.log_ne_zero_of_pos_of_ne_one hsum₀ hsum₁,
    Real.log_ne_zero_of_pos_of_ne_one (abs_pos.mpr (sub_ne_zero.mpr hdiff₀)) hdiff₁,
    Real.log_ne_zero_of_pos_of_ne_one hτ hτ₁]
  ring

/-- Zero-lag increment variance for the uniform Hurst distribution when `Δ > 0`, `Δ ≠ 1`. -/
theorem uniformHurstMeasure_fbmreACVF_zero {H₁ H₂ : ℝ} (hH₁ : 0 < H₁) (hH : H₁ < H₂)
    {Δ : ℝ} (hΔ₀ : 0 < Δ) (hΔ₁ : Δ ≠ 1) :
    fbmreACVF (uniformHurstMeasure H₁ H₂) 0 Δ =
      (Δ ^ (2 * H₂) - Δ ^ (2 * H₁)) / (2 * (H₂ - H₁) * Real.log Δ) := by
  rw [uniformHurstMeasure_fbmreACVF_eq_integral hH, integral_fgnACVF_zero hH₁ hH hΔ₀,
    intervalIntegral_rpow_two_mul hΔ₀ hΔ₁]
  field_simp [(sub_pos.mpr hH).ne', Real.log_ne_zero_of_pos_of_ne_one hΔ₀ hΔ₁]

/-- Positivity of the zero-lag increment variance for the uniform Hurst distribution for every
`Δ > 0`. -/
theorem uniformHurstMeasure_fbmreACVF_zero_pos {H₁ H₂ : ℝ} (hH₁ : 0 < H₁) (hH : H₁ < H₂)
    {Δ : ℝ} (hΔ : 0 < Δ) :
    0 < fbmreACVF (uniformHurstMeasure H₁ H₂) 0 Δ := by
  rw [uniformHurstMeasure_fbmreACVF_eq_integral hH, integral_fgnACVF_zero hH₁ hH hΔ]
  refine mul_pos (inv_pos.mpr (sub_pos.mpr hH)) ?_
  refine intervalIntegral.integral_pos hH ?_ (fun h _ ↦ (Real.rpow_pos_of_pos hΔ _).le)
    ⟨H₁, ⟨le_rfl, hH.le⟩, Real.rpow_pos_of_pos hΔ _⟩
  exact (continuous_const.rpow (continuous_const.mul continuous_id)
    fun _ ↦ Or.inl hΔ.ne').continuousOn

/-- Repaired short-lag (`τ → 0+`) ACVF asymptotic for the uniform Hurst distribution: for any
fixed `Δ > 0`, `C_ℋ(0, Δ) - C_ℋ(τ, Δ) ~ τ^{2H₁} / (2 (H₂ - H₁) log(1 / τ))` as `τ → 0+`. -/
theorem uniformHurstMeasure_fbmreACVF_tendsto_nhdsGT_zero {H₁ H₂ Δ : ℝ}
    (hH₁ : 0 < H₁) (hH : H₁ < H₂) (hH₂ : H₂ < 1) (hΔ : 0 < Δ) :
    Filter.Tendsto
      (fun τ : ℝ ↦ (fbmreACVF (uniformHurstMeasure H₁ H₂) 0 Δ -
        fbmreACVF (uniformHurstMeasure H₁ H₂) τ Δ) /
        (τ ^ (2 * H₁) / (2 * (H₂ - H₁) * Real.log (1 / τ))))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
  let M : ℝ := max (Δ ^ (2 * H₁)) (Δ ^ (2 * H₂))
  let C : ℝ := 34 * (H₂ - H₁) * M / Δ ^ 2
  have h_msd := uniformHurstMeasure_fbmreMSD_tendsto_nhdsGT_zero hH
  have h_err : Filter.Tendsto (fun τ : ℝ ↦ C * (τ ^ (2 - 2 * H₁) * Real.log (1 / τ)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    simpa using (tendsto_rpow_mul_log_inv_nhdsGT_zero (by linarith : 0 < 2 - 2 * H₁)).const_mul C
  have h_bound : Filter.Tendsto
      (fun τ : ℝ ↦ (fbmreACVF (uniformHurstMeasure H₁ H₂) 0 Δ -
        fbmreACVF (uniformHurstMeasure H₁ H₂) τ Δ - fbmreMSD (uniformHurstMeasure H₁ H₂) τ) /
        (τ ^ (2 * H₁) / (2 * (H₂ - H₁) * Real.log (1 / τ))))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simp only [sub_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_err
      (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    filter_upwards [Ioo_mem_nhdsGT (lt_min (half_pos hΔ) zero_lt_one)] with τ hτ
    have hτ0 : 0 < τ := hτ.1
    have hτΔ : τ < Δ / 2 := lt_of_lt_of_le hτ.2 (min_le_left _ _)
    have hτ1 : τ < 1 := lt_of_lt_of_le hτ.2 (min_le_right _ _)
    have h_u1 : τ / Δ ≤ 1 / 2 := by rw [div_le_iff₀ hΔ]; linarith
    have hc1 : ContinuousOn (fun h : ℝ ↦ fgnACVF h 0 Δ) (Set.Icc H₁ H₂) := by
      have h_eq : Set.EqOn (fun h : ℝ ↦ fgnACVF h 0 Δ) (fun h : ℝ ↦ Δ ^ (2 * h)) (Set.Icc H₁ H₂) :=
        fun h hh ↦ by
          dsimp only
          have hh0 : 0 < h := lt_of_lt_of_le hH₁ hh.1
          rw [fgnACVF_apply, zero_add, zero_sub, abs_neg, abs_of_pos hΔ,
            Real.zero_rpow (by linarith), mul_zero, sub_zero]; ring
      exact ((continuous_const.rpow (continuous_const.mul continuous_id)
        fun _ ↦ Or.inl hΔ.ne').continuousOn).congr h_eq
    have hc2 : ContinuousOn (fun h : ℝ ↦ fgnACVF h τ Δ) (Set.Icc H₁ H₂) := by
      have hp : Continuous (fun h : ℝ ↦ (τ + Δ) ^ (2 * h)) :=
        continuous_const.rpow (continuous_const.mul continuous_id)
          fun _ ↦ Or.inl (by positivity)
      have hm : Continuous (fun h : ℝ ↦ |τ - Δ| ^ (2 * h)) :=
        continuous_const.rpow (continuous_const.mul continuous_id)
          fun _ ↦ Or.inl (abs_pos.mpr (by linarith)).ne'
      have ht : Continuous (fun h : ℝ ↦ τ ^ (2 * h)) :=
        continuous_const.rpow (continuous_const.mul continuous_id) fun _ ↦ Or.inl hτ0.ne'
      exact (((hp.add hm).sub (ht.const_mul 2)).const_mul (1 / 2 : ℝ)).continuousOn
    have h_msd_int : fbmreMSD (uniformHurstMeasure H₁ H₂) τ =
        (H₂ - H₁)⁻¹ * ∫ h in H₁..H₂, τ ^ (2 * h) := by
      rw [fbmreMSD_apply, mgf, uniformHurstMeasure_integral hH]
      simp only [id_eq]
      congr 1; exact intervalIntegral.integral_congr fun h _ ↦ by
        rw [Real.rpow_def_of_pos hτ0]; ring_nf
    have hc12 : IntervalIntegrable (fun h : ℝ ↦ fgnACVF h 0 Δ - fgnACVF h τ Δ) volume H₁ H₂ :=
      (hc1.sub hc2).intervalIntegrable_of_Icc hH.le
    have hct : IntervalIntegrable (fun h : ℝ ↦ τ ^ (2 * h)) volume H₁ H₂ :=
      (continuous_const.rpow (continuous_const.mul continuous_id)
        fun _ ↦ Or.inl hτ0.ne').continuousOn.intervalIntegrable_of_Icc hH.le
    have h_rem_eq : fbmreACVF (uniformHurstMeasure H₁ H₂) 0 Δ -
        fbmreACVF (uniformHurstMeasure H₁ H₂) τ Δ - fbmreMSD (uniformHurstMeasure H₁ H₂) τ =
        (H₂ - H₁)⁻¹ * ∫ h in H₁..H₂, -(1 / 2 : ℝ) * Δ ^ (2 * h) *
          ((1 + τ / Δ) ^ (2 * h) + (1 - τ / Δ) ^ (2 * h) - 2) := by
      rw [uniformHurstMeasure_fbmreACVF_eq_integral hH,
        uniformHurstMeasure_fbmreACVF_eq_integral hH, h_msd_int, ← mul_sub,
        ← intervalIntegral.integral_sub (hc1.intervalIntegrable_of_Icc hH.le)
          (hc2.intervalIntegrable_of_Icc hH.le), ← mul_sub,
        ← intervalIntegral.integral_sub hc12 hct]
      congr 1
      refine intervalIntegral.integral_congr fun h hh ↦ ?_
      rw [Set.uIcc_of_le hH.le] at hh
      have hh0 : 0 < h := lt_of_lt_of_le hH₁ hh.1
      have hp : τ + Δ = Δ * (1 + τ / Δ) := by field_simp [hΔ.ne']; ring
      have hm : -(τ - Δ) = Δ * (1 - τ / Δ) := by field_simp [hΔ.ne']; ring
      rw [fgnACVF_apply, fgnACVF_apply, zero_add, zero_sub, abs_neg, abs_of_pos hΔ,
        Real.zero_rpow (by linarith), abs_of_neg (by linarith), hp, hm,
        Real.mul_rpow hΔ.le (by positivity),
        Real.mul_rpow hΔ.le (sub_nonneg.mpr (h_u1.trans (by norm_num)))]
      ring
    have h_int_bd : |∫ h in H₁..H₂, -(1 / 2 : ℝ) * Δ ^ (2 * h) *
        ((1 + τ / Δ) ^ (2 * h) + (1 - τ / Δ) ^ (2 * h) - 2)| ≤
        (17 * M * (τ / Δ) ^ 2) * |H₂ - H₁| := by
      rw [← Real.norm_eq_abs]
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun h hh ↦ ?_
      rw [Set.uIoc_of_le hH.le] at hh
      have h_sq := rpow_symm_sq_bound (by linarith [hh.1] : 0 < 2 * h)
        (by linarith [hh.2] : 2 * h < 2) (by positivity) h_u1
      have hΔbd : Δ ^ (2 * h) ≤ M := by
        rcases le_total 1 Δ with h1Δ | hΔ1
        · exact le_trans (Real.rpow_le_rpow_of_exponent_le h1Δ (by linarith [hh.2]))
            (le_max_right _ _)
        · exact le_trans (Real.rpow_le_rpow_of_exponent_ge hΔ hΔ1 (by linarith [hh.1]))
            (le_max_left _ _)
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg,
        abs_of_pos (by positivity : (0 : ℝ) < 1 / 2), abs_of_pos (Real.rpow_pos_of_pos hΔ _)]
      calc (1 / 2 : ℝ) * Δ ^ (2 * h) *
            |(1 + τ / Δ) ^ (2 * h) + (1 - τ / Δ) ^ (2 * h) - 2|
          ≤ (1 / 2 : ℝ) * M * (34 * (τ / Δ) ^ 2) := by gcongr
        _ = 17 * M * (τ / Δ) ^ 2 := by ring
    have h_num_bd : |fbmreACVF (uniformHurstMeasure H₁ H₂) 0 Δ -
        fbmreACVF (uniformHurstMeasure H₁ H₂) τ Δ - fbmreMSD (uniformHurstMeasure H₁ H₂) τ| ≤
        17 * M * (τ / Δ) ^ 2 := by
      rw [h_rem_eq, abs_mul, abs_of_pos (inv_pos.mpr (sub_pos.mpr hH))]
      calc (H₂ - H₁)⁻¹ * |∫ h in H₁..H₂, -(1 / 2 : ℝ) * Δ ^ (2 * h) *
            ((1 + τ / Δ) ^ (2 * h) + (1 - τ / Δ) ^ (2 * h) - 2)|
          ≤ (H₂ - H₁)⁻¹ * (17 * M * (τ / Δ) ^ 2 * |H₂ - H₁|) := by gcongr
        _ = 17 * M * (τ / Δ) ^ 2 := by
          rw [abs_of_pos (sub_pos.mpr hH)]; field_simp [(sub_pos.mpr hH).ne']
    have h_den_pos : 0 < τ ^ (2 * H₁) / (2 * (H₂ - H₁) * Real.log (1 / τ)) :=
      div_pos (Real.rpow_pos_of_pos hτ0 _)
        (mul_pos (mul_pos two_pos (sub_pos.mpr hH)) (Real.log_pos (one_lt_one_div hτ0 hτ1)))
    rw [Real.norm_eq_abs, abs_div, abs_of_pos h_den_pos]
    calc |fbmreACVF (uniformHurstMeasure H₁ H₂) 0 Δ -
          fbmreACVF (uniformHurstMeasure H₁ H₂) τ Δ - fbmreMSD (uniformHurstMeasure H₁ H₂) τ| /
          (τ ^ (2 * H₁) / (2 * (H₂ - H₁) * Real.log (1 / τ)))
        ≤ (17 * M * (τ / Δ) ^ 2) / (τ ^ (2 * H₁) / (2 * (H₂ - H₁) * Real.log (1 / τ))) := by gcongr
      _ = C * ((τ ^ (2 : ℝ) * τ ^ (-(2 * H₁))) * Real.log (1 / τ)) := by
          rw [Real.rpow_neg hτ0.le, Real.rpow_two]; dsimp [C]
          field_simp [(Real.rpow_pos_of_pos hτ0 (2 * H₁)).ne', hΔ.ne']; ring
      _ = C * (τ ^ (2 - 2 * H₁) * Real.log (1 / τ)) := by rw [← Real.rpow_add hτ0]; ring_nf
  have h_sum := h_msd.add h_bound
  rw [add_zero] at h_sum
  exact h_sum.congr fun τ ↦ by ring

/-- Repaired long-lag (`τ → ∞`) two-term ACVF expansion with explicit
`O(τ^{2(H₂ - 1)} / (log τ)^2)` error bound for the uniform Hurst distribution. -/
theorem uniformHurstMeasure_fbmreACVF_twoTerm_bound {H₁ H₂ Δ : ℝ}
    (hH₁ : 0 < H₁) (hH : H₁ < H₂) (hH₂ : H₂ < 1) (hΔ : 0 < Δ) :
    ∃ C > 0, ∀ᶠ τ in Filter.atTop,
      |fbmreACVF (uniformHurstMeasure H₁ H₂) τ Δ -
        Δ ^ 2 / (2 * (H₂ - H₁) * Real.log τ) *
          (H₂ * (2 * H₂ - 1) * τ ^ (2 * (H₂ - 1)) -
            H₁ * (2 * H₁ - 1) * τ ^ (2 * (H₁ - 1)))| ≤
        C * (τ ^ (2 * (H₂ - 1)) / (Real.log τ) ^ 2) := by
  let C : ℝ := 32 * Δ ^ 3 + (3 / 4 : ℝ) * Δ ^ 2 * (H₂ - H₁)⁻¹
  refine ⟨C, by positivity, ?_⟩
  have h_log_sq : ∀ᶠ τ : ℝ in Filter.atTop, (Real.log τ) ^ 2 ≤ τ := by
    have h_o : (fun τ : ℝ ↦ (Real.log τ) ^ (2 : ℝ)) =o[Filter.atTop] fun τ : ℝ ↦ τ ^ (1 : ℝ) :=
      isLittleO_log_rpow_rpow_atTop 2 zero_lt_one
    filter_upwards [h_o.tendsto_div_nhds_zero.eventually (Iio_mem_nhds zero_lt_one),
      Filter.eventually_gt_atTop (0 : ℝ)] with τ hτ hτ0
    exact (div_lt_one hτ0).mp (by simpa [Real.rpow_one] using hτ) |>.le
  filter_upwards [h_log_sq, Filter.eventually_gt_atTop (max (2 * Δ) (Real.exp 1))] with τ hτ_log hτ
  have hτ_2Δ : 2 * Δ < τ := lt_of_le_of_lt (le_max_left _ _) hτ
  have hτ1 : 1 < τ := lt_trans (Real.one_lt_exp_iff.mpr zero_lt_one)
    (lt_of_le_of_lt (le_max_right _ _) hτ)
  have hτ0 : 0 < τ := lt_trans zero_lt_one hτ1
  have hlog_pos : 0 < Real.log τ := Real.log_pos hτ1
  have h_u1 : Δ / τ ≤ 1 / 2 := by rw [div_le_iff₀ hτ0]; linarith
  have hc_pow : Continuous (fun h : ℝ ↦ τ ^ (2 * (h - 1))) :=
    continuous_const.rpow (continuous_const.mul (continuous_id.sub continuous_const))
      fun _ ↦ Or.inl hτ0.ne'
  have hc_main : Continuous (fun h : ℝ ↦ Δ ^ 2 * h * (2 * h - 1) * τ ^ (2 * (h - 1))) :=
    ((continuous_const.mul continuous_id).mul
      ((continuous_const.mul continuous_id).sub continuous_const)).mul hc_pow
  have hc_fgn : Continuous (fun h : ℝ ↦ fgnACVF h τ Δ) := by
    have hp : Continuous (fun h : ℝ ↦ (τ + Δ) ^ (2 * h)) :=
      continuous_const.rpow (continuous_const.mul continuous_id) fun _ ↦ Or.inl (by positivity)
    have hm : Continuous (fun h : ℝ ↦ |τ - Δ| ^ (2 * h)) :=
      continuous_const.rpow (continuous_const.mul continuous_id)
        fun _ ↦ Or.inl (abs_pos.mpr (by linarith)).ne'
    have ht : Continuous (fun h : ℝ ↦ τ ^ (2 * h)) :=
      continuous_const.rpow (continuous_const.mul continuous_id) fun _ ↦ Or.inl hτ0.ne'
    exact ((hp.add hm).sub (ht.const_mul 2)).const_mul (1 / 2 : ℝ)
  have h_rem1_bd : |(H₂ - H₁)⁻¹ *
      (∫ h in H₁..H₂, (fgnACVF h τ Δ - Δ ^ 2 * h * (2 * h - 1) * τ ^ (2 * (h - 1))))| ≤
      32 * Δ ^ 3 * (τ ^ (2 * (H₂ - 1)) / (Real.log τ) ^ 2) := by
    rw [abs_mul, abs_of_pos (inv_pos.mpr (sub_pos.mpr hH))]
    have h_int1 : |∫ h in H₁..H₂, (fgnACVF h τ Δ - Δ ^ 2 * h * (2 * h - 1) * τ ^ (2 * (h - 1)))| ≤
        (32 * Δ ^ 3 * (τ ^ (2 * (H₂ - 1)) / (Real.log τ) ^ 2)) * |H₂ - H₁| := by
      rw [← Real.norm_eq_abs]
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun h hh ↦ ?_
      rw [Set.uIoc_of_le hH.le] at hh
      have h3 := rpow_symm_cubic_bound (by linarith [hh.1] : 0 < 2 * h)
        (by linarith [hh.2] : 2 * h < 2) (by positivity) h_u1
      have hpow_sq : τ ^ (2 * h) * (Δ / τ) ^ 2 = Δ ^ 2 * τ ^ (2 * (h - 1)) := by
        rw [div_pow, mul_div_left_comm]; congr 1
        rw [← Real.rpow_two, ← Real.rpow_sub hτ0]; ring_nf
      have hmain_eq : Δ ^ 2 * h * (2 * h - 1) * τ ^ (2 * (h - 1)) =
          h * (2 * h - 1) * (τ ^ (2 * h) * (Δ / τ) ^ 2) := by rw [hpow_sq]; ring
      have h_id : fgnACVF h τ Δ - Δ ^ 2 * h * (2 * h - 1) * τ ^ (2 * (h - 1)) =
          (1 / 2 : ℝ) * τ ^ (2 * h) * ((1 + Δ / τ) ^ (2 * h) + (1 - Δ / τ) ^ (2 * h) - 2 -
            2 * h * (2 * h - 1) * (Δ / τ) ^ 2) := by
        have hp : τ + Δ = τ * (1 + Δ / τ) := by field_simp [hτ0.ne']
        have hm : τ - Δ = τ * (1 - Δ / τ) := by field_simp [hτ0.ne']
        rw [fgnACVF_apply, abs_of_pos (by linarith), hp, hm, Real.mul_rpow hτ0.le (by positivity),
          Real.mul_rpow hτ0.le (sub_nonneg.mpr (h_u1.trans (by norm_num))), hmain_eq]; ring
      have hpow_cub : τ ^ (2 * h) * (Δ / τ) ^ 3 = Δ ^ 3 * τ ^ (2 * h - 3) := by
        rw [div_pow, ← Real.rpow_natCast τ 3, Nat.cast_ofNat, mul_div_left_comm,
          ← Real.rpow_sub hτ0]
      have h_exp_le : τ ^ (2 * h - 3) ≤ τ ^ (2 * (H₂ - 1)) / (Real.log τ) ^ 2 := calc
        τ ^ (2 * h - 3) ≤ τ ^ (2 * H₂ - 3) :=
          Real.rpow_le_rpow_of_exponent_le hτ1.le (by linarith [hh.2])
        _ = τ ^ (2 * (H₂ - 1)) / τ := by
          rw [show 2 * H₂ - 3 = 2 * (H₂ - 1) - 1 by ring, Real.rpow_sub hτ0, Real.rpow_one]
        _ ≤ τ ^ (2 * (H₂ - 1)) / (Real.log τ) ^ 2 :=
          div_le_div_of_nonneg_left (Real.rpow_pos_of_pos hτ0 _).le (sq_pos_of_pos hlog_pos) hτ_log
      rw [Real.norm_eq_abs, h_id, abs_mul, abs_mul,
        abs_of_pos (by positivity : (0 : ℝ) < 1 / 2), abs_of_pos (Real.rpow_pos_of_pos hτ0 _)]
      calc (1 / 2 : ℝ) * τ ^ (2 * h) *
            |(1 + Δ / τ) ^ (2 * h) + (1 - Δ / τ) ^ (2 * h) - 2 -
              2 * h * (2 * h - 1) * (Δ / τ) ^ 2|
          ≤ (1 / 2 : ℝ) * τ ^ (2 * h) * (64 * (Δ / τ) ^ 3) := by gcongr
        _ = 32 * Δ ^ 3 * τ ^ (2 * h - 3) := by
          rw [show (1 / 2 : ℝ) * τ ^ (2 * h) * (64 * (Δ / τ) ^ 3) =
            32 * (τ ^ (2 * h) * (Δ / τ) ^ 3) by ring, hpow_cub]; ring
        _ ≤ 32 * Δ ^ 3 * (τ ^ (2 * (H₂ - 1)) / (Real.log τ) ^ 2) := by gcongr
    calc (H₂ - H₁)⁻¹ *
          |∫ h in H₁..H₂, (fgnACVF h τ Δ - Δ ^ 2 * h * (2 * h - 1) * τ ^ (2 * (h - 1)))|
        ≤ (H₂ - H₁)⁻¹ * ((32 * Δ ^ 3 * (τ ^ (2 * (H₂ - 1)) / (Real.log τ) ^ 2)) * |H₂ - H₁|) := by
          gcongr
      _ = 32 * Δ ^ 3 * (τ ^ (2 * (H₂ - 1)) / (Real.log τ) ^ 2) := by
          rw [abs_of_pos (sub_pos.mpr hH)]; field_simp [(sub_pos.mpr hH).ne']
  have h_ibp : (∫ h in H₁..H₂, h * (2 * h - 1) * τ ^ (2 * (h - 1))) =
      (H₂ * (2 * H₂ - 1) * τ ^ (2 * (H₂ - 1)) - H₁ * (2 * H₁ - 1) * τ ^ (2 * (H₁ - 1))) /
        (2 * Real.log τ) -
      (2 * Real.log τ)⁻¹ * (∫ h in H₁..H₂, (4 * h - 1) * τ ^ (2 * (h - 1))) := by
    have hd_pow : ∀ h : ℝ,
        HasDerivAt (fun u ↦ τ ^ (2 * (u - 1))) (2 * Real.log τ * τ ^ (2 * (h - 1))) h := fun h ↦
      ((((hasDerivAt_id h).sub_const 1).const_mul 2).const_rpow hτ0).congr_deriv
        (by simp only [id_eq, mul_one]; ring)
    have hd_poly : ∀ h : ℝ, HasDerivAt (fun u ↦ u * (2 * u - 1)) (4 * h - 1) h := fun h ↦
      ((hasDerivAt_id h).mul (((hasDerivAt_id h).const_mul 2).sub_const 1)).congr_deriv
        (by simp only [id_eq, mul_one]; ring)
    have hd_prod : ∀ h ∈ Set.uIcc H₁ H₂,
        HasDerivAt (fun u ↦ u * (2 * u - 1) * τ ^ (2 * (u - 1)) / (2 * Real.log τ))
          ((2 * Real.log τ)⁻¹ * ((4 * h - 1) * τ ^ (2 * (h - 1))) +
            h * (2 * h - 1) * τ ^ (2 * (h - 1))) h := fun h _ ↦
      (((hd_poly h).mul (hd_pow h)).div_const (2 * Real.log τ)).congr_deriv
        (by field_simp [hlog_pos.ne'])
    have hc1 : Continuous (fun h : ℝ ↦ (2 * Real.log τ)⁻¹ * ((4 * h - 1) * τ ^ (2 * (h - 1)))) :=
      continuous_const.mul (((continuous_const.mul continuous_id).sub continuous_const).mul hc_pow)
    have hc2 : Continuous (fun h : ℝ ↦ h * (2 * h - 1) * τ ^ (2 * (h - 1))) :=
      (continuous_id.mul ((continuous_const.mul continuous_id).sub continuous_const)).mul hc_pow
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd_prod
      ((hc1.add hc2).continuousOn.intervalIntegrable)
    rw [intervalIntegral.integral_add hc1.continuousOn.intervalIntegrable
      hc2.continuousOn.intervalIntegrable, intervalIntegral.integral_const_mul] at hftc
    linarith [show (H₂ * (2 * H₂ - 1) * τ ^ (2 * (H₂ - 1)) -
        H₁ * (2 * H₁ - 1) * τ ^ (2 * (H₁ - 1))) / (2 * Real.log τ) =
      H₂ * (2 * H₂ - 1) * τ ^ (2 * (H₂ - 1)) / (2 * Real.log τ) -
        H₁ * (2 * H₁ - 1) * τ ^ (2 * (H₁ - 1)) / (2 * Real.log τ) by ring]
  have h_pow_int : (∫ h in H₁..H₂, τ ^ (2 * (h - 1))) =
      (τ ^ (2 * (H₂ - 1)) - τ ^ (2 * (H₁ - 1))) / (2 * Real.log τ) := by
    have hd : ∀ h ∈ Set.uIcc H₁ H₂,
        HasDerivAt (fun u ↦ τ ^ (2 * (u - 1)) / (2 * Real.log τ)) (τ ^ (2 * (h - 1))) h :=
      fun h _ ↦ (((((hasDerivAt_id h).sub_const 1).const_mul 2).const_rpow hτ0).div_const
        (2 * Real.log τ)).congr_deriv (by simp only [id_eq, mul_one]; field_simp [hlog_pos.ne'])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc_pow.continuousOn.intervalIntegrable,
      sub_div]
  have h_rem2_bd : |(H₂ - H₁)⁻¹ *
      (∫ h in H₁..H₂, Δ ^ 2 * h * (2 * h - 1) * τ ^ (2 * (h - 1))) -
      Δ ^ 2 / (2 * (H₂ - H₁) * Real.log τ) *
        (H₂ * (2 * H₂ - 1) * τ ^ (2 * (H₂ - 1)) -
          H₁ * (2 * H₁ - 1) * τ ^ (2 * (H₁ - 1)))| ≤
      (3 / 4 : ℝ) * Δ ^ 2 * (H₂ - H₁)⁻¹ * (τ ^ (2 * (H₂ - 1)) / (Real.log τ) ^ 2) := by
    have h_factor : (∫ h in H₁..H₂, Δ ^ 2 * h * (2 * h - 1) * τ ^ (2 * (h - 1))) =
        Δ ^ 2 * (∫ h in H₁..H₂, h * (2 * h - 1) * τ ^ (2 * (h - 1))) := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun h _ ↦ by ring
    have h_diff2 : (H₂ - H₁)⁻¹ *
        (∫ h in H₁..H₂, Δ ^ 2 * h * (2 * h - 1) * τ ^ (2 * (h - 1))) -
        Δ ^ 2 / (2 * (H₂ - H₁) * Real.log τ) *
          (H₂ * (2 * H₂ - 1) * τ ^ (2 * (H₂ - 1)) -
            H₁ * (2 * H₁ - 1) * τ ^ (2 * (H₁ - 1))) =
        -(Δ ^ 2 * (H₂ - H₁)⁻¹ * (2 * Real.log τ)⁻¹ *
          (∫ h in H₁..H₂, (4 * h - 1) * τ ^ (2 * (h - 1)))) := by
      rw [h_factor, h_ibp]; field_simp [(sub_pos.mpr hH).ne', hlog_pos.ne']; ring
    have h_abs_int : |∫ h in H₁..H₂, (4 * h - 1) * τ ^ (2 * (h - 1))| ≤
        3 * (τ ^ (2 * (H₂ - 1)) / (2 * Real.log τ)) := by
      have hc_lin : Continuous (fun h : ℝ ↦ (4 * h - 1) * τ ^ (2 * (h - 1))) :=
        ((continuous_const.mul continuous_id).sub continuous_const).mul hc_pow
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
        _ = 3 * ((τ ^ (2 * (H₂ - 1)) - τ ^ (2 * (H₁ - 1))) / (2 * Real.log τ)) := by rw [h_pow_int]
        _ ≤ 3 * (τ ^ (2 * (H₂ - 1)) / (2 * Real.log τ)) := by
            have : τ ^ (2 * (H₂ - 1)) - τ ^ (2 * (H₁ - 1)) ≤ τ ^ (2 * (H₂ - 1)) := by
              linarith [Real.rpow_pos_of_pos hτ0 (2 * (H₁ - 1))]
            gcongr
    rw [h_diff2, abs_neg, abs_mul,
      abs_of_pos (by positivity : 0 < Δ ^ 2 * (H₂ - H₁)⁻¹ * (2 * Real.log τ)⁻¹)]
    calc Δ ^ 2 * (H₂ - H₁)⁻¹ * (2 * Real.log τ)⁻¹ *
          |∫ h in H₁..H₂, (4 * h - 1) * τ ^ (2 * (h - 1))|
        ≤ Δ ^ 2 * (H₂ - H₁)⁻¹ * (2 * Real.log τ)⁻¹ *
          (3 * (τ ^ (2 * (H₂ - 1)) / (2 * Real.log τ))) := by gcongr
      _ = (3 / 4 : ℝ) * Δ ^ 2 * (H₂ - H₁)⁻¹ * (τ ^ (2 * (H₂ - 1)) / (Real.log τ) ^ 2) := by
          field_simp [hlog_pos.ne']; ring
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
    _ ≤ 32 * Δ ^ 3 * (τ ^ (2 * (H₂ - 1)) / (Real.log τ) ^ 2) +
        (3 / 4 : ℝ) * Δ ^ 2 * (H₂ - H₁)⁻¹ * (τ ^ (2 * (H₂ - 1)) / (Real.log τ) ^ 2) :=
        add_le_add h_rem1_bd h_rem2_bd
    _ = C * (τ ^ (2 * (H₂ - 1)) / (Real.log τ) ^ 2) := by dsimp [C]; ring

/-- Repaired leading long-lag (`τ → ∞`) ACVF asymptotic for the uniform Hurst distribution when
`H₂ ≠ 1 / 2`: `C_ℋ(τ, Δ) ~ Δ^2 H₂ (2 H₂ - 1) τ^{2(H₂ - 1)} / (2 (H₂ - H₁) log τ)` as `τ → ∞`. -/
theorem uniformHurstMeasure_fbmreACVF_tendsto_atTop {H₁ H₂ Δ : ℝ}
    (hH₁ : 0 < H₁) (hH : H₁ < H₂) (hH₂ : H₂ < 1) (hH₂_ne : H₂ ≠ 1 / 2) (hΔ : 0 < Δ) :
    Filter.Tendsto
      (fun τ : ℝ ↦ fbmreACVF (uniformHurstMeasure H₁ H₂) τ Δ /
        (Δ ^ 2 * H₂ * (2 * H₂ - 1) * τ ^ (2 * (H₂ - 1)) / (2 * (H₂ - H₁) * Real.log τ)))
      Filter.atTop (nhds 1) := by
  obtain ⟨C, hC, h_bd⟩ := uniformHurstMeasure_fbmreACVF_twoTerm_bound hH₁ hH hH₂ hΔ
  have hH₂_pos : 0 < H₂ := lt_trans hH₁ hH
  have h2H₂_ne : 2 * H₂ - 1 ≠ 0 := fun heq ↦ hH₂_ne (by linarith)
  let K₁ : ℝ := 2 * (H₂ - H₁) * C / (Δ ^ 2 * H₂ * |2 * H₂ - 1|)
  let K₂ : ℝ := |H₁ * (2 * H₁ - 1) / (H₂ * (2 * H₂ - 1))|
  have h_err : Filter.Tendsto
      (fun τ : ℝ ↦ K₁ * (Real.log τ)⁻¹ + K₂ * τ ^ (-(2 * (H₂ - H₁))))
      Filter.atTop (nhds 0) := by
    have ht1 : Filter.Tendsto (fun τ : ℝ ↦ K₁ * (Real.log τ)⁻¹) Filter.atTop (nhds 0) := by
      simpa using (tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop).const_mul K₁
    have ht2 : Filter.Tendsto (fun τ : ℝ ↦ K₂ * τ ^ (-(2 * (H₂ - H₁)))) Filter.atTop (nhds 0) := by
      simpa using (tendsto_rpow_neg_atTop (by linarith : 0 < 2 * (H₂ - H₁))).const_mul K₂
    simpa using ht1.add ht2
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_err
    (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
  filter_upwards [h_bd, Filter.eventually_gt_atTop (Real.exp 1)] with τ hτ_bd hτ_exp
  have hτ1 : 1 < τ := lt_trans (Real.one_lt_exp_iff.mpr zero_lt_one) hτ_exp
  have hτ0 : 0 < τ := lt_trans zero_lt_one hτ1
  have hlog_pos : 0 < Real.log τ := Real.log_pos hτ1
  let L := Δ ^ 2 * H₂ * (2 * H₂ - 1) * τ ^ (2 * (H₂ - 1)) / (2 * (H₂ - H₁) * Real.log τ)
  let T₂ := Δ ^ 2 / (2 * (H₂ - H₁) * Real.log τ) *
    (H₂ * (2 * H₂ - 1) * τ ^ (2 * (H₂ - 1)) - H₁ * (2 * H₁ - 1) * τ ^ (2 * (H₁ - 1)))
  have h_t2_div : T₂ / L =
      1 - (H₁ * (2 * H₁ - 1) / (H₂ * (2 * H₂ - 1))) * τ ^ (-(2 * (H₂ - H₁))) := by
    rw [show -(2 * (H₂ - H₁)) = 2 * (H₁ - 1) - 2 * (H₂ - 1) by ring, Real.rpow_sub hτ0]
    have hD_ne : 2 * (H₂ - H₁) * Real.log τ ≠ 0 := by positivity
    have hL_ne : L ≠ 0 := by dsimp [L]; positivity [h2H₂_ne]
    apply (div_eq_iff hL_ne).mpr; dsimp only [T₂, L]
    field_simp [hD_ne, hH₂_pos.ne', h2H₂_ne, (Real.rpow_pos_of_pos hτ0 (2 * (H₂ - 1))).ne']
  have h_abs_L : |L| =
      Δ ^ 2 * H₂ * |2 * H₂ - 1| * τ ^ (2 * (H₂ - 1)) / (2 * (H₂ - H₁) * Real.log τ) := by
    dsimp only [L]
    rw [abs_div, abs_mul, abs_mul, abs_mul, abs_of_pos (sq_pos_of_pos hΔ), abs_of_pos hH₂_pos,
      abs_of_pos (Real.rpow_pos_of_pos hτ0 _),
      abs_of_pos (mul_pos (mul_pos two_pos (sub_pos.mpr hH)) hlog_pos)]
  rw [Real.norm_eq_abs]; change |fbmreACVF (uniformHurstMeasure H₁ H₂) τ Δ / L - 1| ≤ _
  rw [show fbmreACVF (uniformHurstMeasure H₁ H₂) τ Δ / L - 1 =
    (fbmreACVF (uniformHurstMeasure H₁ H₂) τ Δ - T₂) / L -
      (H₁ * (2 * H₁ - 1) / (H₂ * (2 * H₂ - 1))) * τ ^ (-(2 * (H₂ - H₁))) by
    rw [sub_div, h_t2_div]; ring]
  calc |(fbmreACVF (uniformHurstMeasure H₁ H₂) τ Δ - T₂) / L -
        (H₁ * (2 * H₁ - 1) / (H₂ * (2 * H₂ - 1))) * τ ^ (-(2 * (H₂ - H₁)))|
      ≤ |(fbmreACVF (uniformHurstMeasure H₁ H₂) τ Δ - T₂) / L| +
        |(H₁ * (2 * H₁ - 1) / (H₂ * (2 * H₂ - 1))) * τ ^ (-(2 * (H₂ - H₁)))| := abs_sub _ _
    _ ≤ (C * (τ ^ (2 * (H₂ - 1)) / (Real.log τ) ^ 2)) / |L| + K₂ * τ ^ (-(2 * (H₂ - H₁))) := by
        rw [abs_div, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hτ0 _)]; gcongr
    _ = K₁ * (Real.log τ)⁻¹ + K₂ * τ ^ (-(2 * (H₂ - H₁))) := by
        rw [h_abs_L]; dsimp [K₁]
        field_simp [hΔ.ne', hH₂_pos.ne', (abs_pos.mpr h2H₂_ne).ne', (sub_pos.mpr hH).ne',
          hlog_pos.ne', (Real.rpow_pos_of_pos hτ0 _).ne']

end Papers.arxiv_2206_03818
