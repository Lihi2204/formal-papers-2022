module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krzysztof Bisewski and Grigori Jasnovidov,
   "On the speed of convergence of Piterbarg constants", arXiv:2209.13972v2,
   https://arxiv.org/abs/2209.13972. Original paper copyright (c) 2022 Krzysztof Bisewski and
   Grigori Jasnovidov, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode for the
   disclaimer of warranties in Section 5). Modifications: mathematical statements and proofs
   translated and formalized in Lean 4; no endorsement by the original authors is implied.
   See Papers/arxiv_2209_13972/README.md for full attribution details. -/

public import PaperLib.Probability.Gaussian.Extreme.PiterbargVariancePeak
public import Papers.arxiv_2209_13972.Defs

import Papers.arxiv_2209_13972.FbmModulus
import Papers.arxiv_2209_13972.TailAndStandardized
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

/-!
# General Tail Asymptotic of the Infinite-Horizon Piterbarg Supremum (`arXiv:2209.13972v2`)

This module completes the formalization of Lemma 3.1 (lines 294–319) of Krzysztof Bisewski and
Grigori Jasnovidov, *On the speed of convergence of Piterbarg constants* (`arXiv:2209.13972v2`,
Section 3) for all Hurst-type indices `0 < α < 2` and drift margins `0 < d`:

$$\mathbb{P}\!\left(\sup_{t \in [0, \infty)} e^{Z_\alpha(t)} > x\right) \sim
  C_1 (\ln x)^{C_2} x^{-1 - d} \quad (x \to \infty)$$

with explicit Pickands–Piterbarg constants
$C_1 = \frac{\mathcal{H}_\alpha}{\alpha} (d + 1)^{1/\alpha - 1} > 0$ and $C_2 = \frac{1}{\alpha} -
1$, derived by combining the self-similarity reduction
`measureReal_piterbargSup_Ici_gt_eq_standardized` with Piterbarg's variance-peak Gaussian tail
theorem (`ProbabilityTheory.piterbarg_sup_tail_of_unique_variance_peak`), strict positivity of
Pickands' constant (`ProbabilityTheory.pickandsConst_pos`), Dudley oscillation negligibility near
the origin (`exists_fbm_unit_sup_bounds`), infinite-horizon crossing negligibility
(`exists_crossing_tail_bound_Ici`), and Mills' ratio (`tendsto_mul_millsRatio_atTop`).

## Main declarations

* `Papers.arxiv_2209_13972.piterbargSup_Ici_tail_isEquivalent`: explicit-constant asymptotic
  equivalence of Lemma 3.1 with $C_1 = \frac{\mathcal{H}_\alpha}{\alpha} (d + 1)^{1/\alpha - 1}$ and
  $C_2 = \frac{1}{\alpha} - 1$.
* `Papers.arxiv_2209_13972.lemma_tail_behaviour_pick_const`: Lemma 3.1 (lines 294–319) for all
  `0 < α < 2` and `0 < d`.
* `Papers.arxiv_2209_13972.exists_lemma_tail_behaviour_pick_const_witness`: concrete unconditional
  non-vacuity witness on `(ℝ → ℝ, gaussianProcessLaw ...)`.

## Source correspondence

* `speed_of_convergence_piterbarg_01_11_2022.tex`
  (`arXiv:2209.13972v2`):
  * Lemma 3.1 (lines 294–319):
    `piterbargSup_Ici_tail_isEquivalent`, `lemma_tail_behaviour_pick_const`,
    `exists_lemma_tail_behaviour_pick_const_witness`.
-/

public section

open Asymptotics Filter MeasureTheory ProbabilityTheory Set
open scoped Asymptotics ENNReal NNReal Real Topology

namespace Papers.arxiv_2209_13972

section GeneralTailAsymptotic

private noncomputable def peakWeight (α d t : ℝ) : ℝ :=
  2 * √(d + 1) / ((d + 1) * |t| ^ α + 1)

private noncomputable def peakScaledProcess {Ω : Type*} (B : ℝ → Ω → ℝ) (α d t : ℝ) (ω : Ω) : ℝ :=
  peakWeight α d t * B t ω

private lemma peakWeight_pos {α d : ℝ} (hd : 0 < d) (t : ℝ) : 0 < peakWeight α d t := by
  unfold peakWeight
  have hpow : 0 ≤ |t| ^ α := Real.rpow_nonneg (abs_nonneg t) α
  have hd1 : 0 < d + 1 := by linarith
  positivity

private lemma peakWeight_le {α d : ℝ} (hd : 0 < d) (t : ℝ) : peakWeight α d t ≤ 2 * √(d + 1) := by
  unfold peakWeight
  have hpow : 0 ≤ |t| ^ α := Real.rpow_nonneg (abs_nonneg t) α
  have hden : 1 ≤ (d + 1) * |t| ^ α + 1 := by nlinarith
  exact div_le_self (by positivity) hden

private lemma peakScaledProcess_eq_mul_standardized {Ω : Type*} (B : ℝ → Ω → ℝ) (α : ℝ)
    {d t : ℝ} (ht : 0 ≤ t) (ω : Ω) :
    peakScaledProcess B α d t ω = √(2 * (d + 1)) * standardizedPiterbargProcess B α d t ω := by
  unfold peakScaledProcess peakWeight
  rw [standardizedPiterbargProcess_apply, abs_of_nonneg ht, Real.sqrt_mul zero_le_two]
  have h2 : √2 * √2 = (2 : ℝ) := Real.mul_self_sqrt zero_le_two
  calc 2 * √(d + 1) / ((d + 1) * t ^ α + 1) * B t ω
      = (√2 * √2) * √(d + 1) * B t ω / ((d + 1) * t ^ α + 1) := by rw [h2]; ring
    _ = √2 * √(d + 1) * (√2 * B t ω / ((d + 1) * t ^ α + 1)) := by ring

private lemma two_mul_gamma_three_halves : 2 * Real.Gamma (1 / 2 + 1) = √Real.pi := by
  have h0 := stdGaussianAbsMoment_eq_gamma (p := 0) (by norm_num)
  rw [stdGaussianAbsMoment_zero, zero_div, Real.rpow_zero, one_mul, zero_add] at h0
  have hghalf : Real.Gamma (1 / 2) = √Real.pi := by
    have h1 := (div_eq_iff (Real.sqrt_pos.mpr Real.pi_pos).ne').mp h0.symm
    linarith
  rw [Real.Gamma_add_one (by norm_num : (1 / 2 : ℝ) ≠ 0), hghalf]
  ring

private lemma abs_rpow_sub_le_on_Icc {q a b s t : ℝ} (hq0 : 0 < q) (hq2 : q < 2) (ha : 0 < a)
    (hs : s ∈ Set.Icc a b) (ht : t ∈ Set.Icc a b) :
    |s ^ q - t ^ q| ≤ 3 * max (a ^ (q - 1)) (b ^ (q - 1)) * |s - t| := by
  let M : ℝ := max (a ^ (q - 1)) (b ^ (q - 1))
  have hM_pos : 0 < M := lt_of_lt_of_le (Real.rpow_pos_of_pos ha _) (le_max_left _ _)
  have hpow_le_M : ∀ x ∈ Set.Icc a b, x ^ (q - 1) ≤ M := fun x hx ↦ by
    have hx_pos : 0 < x := ha.trans_le hx.1
    rcases le_or_gt 1 q with h1q | hq1
    · exact (Real.rpow_le_rpow hx_pos.le hx.2 (sub_nonneg.mpr h1q)).trans (le_max_right _ _)
    · exact (Real.rpow_le_rpow_of_nonpos ha hx.1 (by linarith)).trans (le_max_left _ _)
  have hmono : ∀ x y : ℝ, x ∈ Set.Icc a b → y ∈ Set.Icc a b → x ≤ y →
      y ^ q - x ^ q ≤ 3 * M * (y - x) := fun x y hx hy hxy ↦ by
    have hx_pos : 0 < x := ha.trans_le hx.1
    have hy_pos : 0 < y := ha.trans_le hy.1
    by_cases hbig : x ≤ y - x
    · have hy2 : y ≤ 2 * (y - x) := by linarith
      calc y ^ q - x ^ q ≤ y ^ q := sub_le_self _ (Real.rpow_nonneg hx_pos.le q)
        _ = y ^ (q - 1) * y := by rw [← Real.rpow_add_one hy_pos.ne', sub_add_cancel]
        _ ≤ M * (2 * (y - x)) :=
            mul_le_mul (hpow_le_M y hy) hy2 hy_pos.le hM_pos.le
        _ ≤ 3 * M * (y - x) := by nlinarith [sub_nonneg.mpr hxy]
    · push Not at hbig
      let u : ℝ := (y - x) / x
      have hu0 : 0 ≤ u := div_nonneg (sub_nonneg.mpr hxy) hx_pos.le
      have hu1 : u ≤ 1 := (div_le_one hx_pos).mpr hbig.le
      have hy_eq : y = x * (1 + u) := by dsimp [u]; field_simp [hx_pos.ne']; ring
      have h1u : (1 + u) ^ q ≤ 1 + 3 * u := by
        have h1 : (1 + u) ^ q ≤ (1 + u) ^ (2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) hq2.le
        rw [Real.rpow_two] at h1; nlinarith [sq_nonneg u]
      calc y ^ q - x ^ q
          = x ^ q * ((1 + u) ^ q - 1) := by
              rw [hy_eq, Real.mul_rpow hx_pos.le (by linarith)]; ring
        _ ≤ x ^ q * (3 * u) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = 3 * (x ^ (q - 1) * x) * ((y - x) / x) := by
              dsimp [u]; rw [← Real.rpow_add_one hx_pos.ne', sub_add_cancel]; ring
        _ = 3 * x ^ (q - 1) * (y - x) := by field_simp [hx_pos.ne']
        _ ≤ 3 * M * (y - x) :=
              mul_le_mul_of_nonneg_right (by linarith [hpow_le_M x hx]) (sub_nonneg.mpr hxy)
  rcases le_total t s with hts | hst
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow (ha.le.trans ht.1) hts hq0.le)),
      abs_of_nonneg (sub_nonneg.mpr hts)]
    exact hmono t s ht hs hts
  · rw [abs_of_nonpos (sub_nonpos.mpr (Real.rpow_le_rpow (ha.le.trans hs.1) hst hq0.le)), neg_sub,
      abs_of_nonpos (sub_nonpos.mpr hst), neg_sub]
    exact hmono s t hs ht hst

private lemma variance_peakScaledProcess {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ → Ω → ℝ} {α d t : ℝ} (hB : IsTwoSidedFBM (α / 2) B P) (hα0 : 0 < α) (hd : 0 < d) :
    Var[peakScaledProcess B α d t; P] =
      4 * (d + 1) * |t| ^ α / ((d + 1) * |t| ^ α + 1) ^ 2 := by
  have hfn : peakScaledProcess B α d t = peakWeight α d t • B t := rfl
  have hd1 : 0 ≤ d + 1 := by linarith
  rw [hfn, variance_smul, hB.variance_eval_div_two hα0.ne' t]
  unfold peakWeight
  rw [div_pow, mul_pow, Real.sq_sqrt hd1]
  ring

private lemma one_sub_variance_peakScaledProcess {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ → Ω → ℝ} {α d t : ℝ} (hB : IsTwoSidedFBM (α / 2) B P) (hα0 : 0 < α) (hd : 0 < d) :
    1 - Var[peakScaledProcess B α d t; P] =
      ((d + 1) * |t| ^ α - 1) ^ 2 / ((d + 1) * |t| ^ α + 1) ^ 2 := by
  rw [variance_peakScaledProcess hB hα0 hd]
  have hpow : 0 ≤ |t| ^ α := Real.rpow_nonneg (abs_nonneg t) α
  have hden : ((d + 1) * |t| ^ α + 1) ^ 2 ≠ 0 := by positivity
  field_simp [hden]; ring

private lemma peakScaledProcess_std_asymp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ → Ω → ℝ} {α d : ℝ} (hB : IsTwoSidedFBM (α / 2) B P) (hα0 : 0 < α) (hd : 0 < d) :
    let t₀ : ℝ := (d + 1) ^ (-(1 / α))
    Tendsto (fun t : ℝ ↦ (1 - √(Var[peakScaledProcess B α d t; P])) / |t - t₀| ^ (2 : ℝ))
      (𝓝[≠] t₀) (𝓝 (α ^ 2 / (8 * t₀ ^ 2))) := by
  intro t₀
  have hd1 : 0 < d + 1 := by linarith
  have ht₀_pos : 0 < t₀ := Real.rpow_pos_of_pos hd1 _
  have ht₀_pow : (d + 1) * t₀ ^ α = 1 := by
    dsimp [t₀]
    rw [← Real.rpow_mul hd1.le, show -(1 / α) * α = -1 by field_simp [hα0.ne'],
      Real.rpow_neg_one, mul_inv_cancel₀ hd1.ne']
  have hderiv : HasDerivAt (fun t : ℝ ↦ (d + 1) * t ^ α) (α / t₀) t₀ := by
    have h1 :=
      (Real.hasDerivAt_rpow_const (x := t₀) (p := α) (Or.inl ht₀_pos.ne')).const_mul (d + 1)
    convert h1 using 1
    have hsub : t₀ ^ (α - 1) = t₀ ^ α / t₀ := by rw [Real.rpow_sub ht₀_pos, Real.rpow_one]
    rw [hsub]
    calc α / t₀ = ((d + 1) * t₀ ^ α) * (α / t₀) := by rw [ht₀_pow, one_mul]
      _ = (d + 1) * (α * (t₀ ^ α / t₀)) := by ring
  have hslope : Tendsto (fun t : ℝ ↦ ((d + 1) * t ^ α - 1) / (t - t₀)) (𝓝[≠] t₀) (𝓝 (α / t₀)) :=
    (hasDerivAt_iff_tendsto_slope.mp hderiv).congr fun t ↦ by rw [slope_def_field, ht₀_pow]
  have hcont_pow : ContinuousAt (fun t : ℝ ↦ (d + 1) * |t| ^ α) t₀ :=
    continuousAt_const.mul ((continuous_abs.continuousAt).rpow_const (Or.inl (abs_ne_zero.mpr
      ht₀_pos.ne')))
  have hvar_lim : Tendsto (fun t : ℝ ↦ Var[peakScaledProcess B α d t; P]) (𝓝[≠] t₀) (𝓝 1) := by
    have hc : ContinuousAt (fun t : ℝ ↦
        4 * (d + 1) * |t| ^ α / ((d + 1) * |t| ^ α + 1) ^ 2) t₀ := by
      have hden_ne : ((d + 1) * |t₀| ^ α + 1) ^ 2 ≠ 0 := by
        rw [abs_of_pos ht₀_pos, ht₀_pow]; norm_num
      exact ((continuousAt_const.mul (continuous_abs.continuousAt.rpow_const
        (Or.inl (abs_ne_zero.mpr ht₀_pos.ne')))).div
          ((hcont_pow.add continuousAt_const).pow 2) hden_ne)
    have hval : 4 * (d + 1) * |t₀| ^ α / ((d + 1) * |t₀| ^ α + 1) ^ 2 = 1 := by
      rw [abs_of_pos ht₀_pos, show 4 * (d + 1) * t₀ ^ α = 4 * ((d + 1) * t₀ ^ α) by ring, ht₀_pow]
      norm_num
    rw [← hval]
    exact (hc.tendsto.mono_left nhdsWithin_le_nhds).congr fun t ↦
      (variance_peakScaledProcess hB hα0 hd).symm
  have hden_lim : Tendsto (fun t : ℝ ↦
      (1 + √(Var[peakScaledProcess B α d t; P])) * ((d + 1) * |t| ^ α + 1) ^ 2)
      (𝓝[≠] t₀) (𝓝 8) := by
    have hsqrt_lim :
        Tendsto (fun t : ℝ ↦ √(Var[peakScaledProcess B α d t; P])) (𝓝[≠] t₀) (𝓝 1) := by
      have h := (Real.continuous_sqrt.tendsto 1).comp hvar_lim
      rwa [Real.sqrt_one] at h
    have h1 : Tendsto (fun t : ℝ ↦ 1 + √(Var[peakScaledProcess B α d t; P])) (𝓝[≠] t₀) (𝓝 2) := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num]
      exact tendsto_const_nhds.add hsqrt_lim
    have h2 : Tendsto (fun t : ℝ ↦ ((d + 1) * |t| ^ α + 1) ^ 2) (𝓝[≠] t₀) (𝓝 4) := by
      have hc : Tendsto (fun t : ℝ ↦ ((d + 1) * |t| ^ α + 1) ^ 2) (𝓝[≠] t₀)
          (𝓝 (((d + 1) * |t₀| ^ α + 1) ^ 2)) :=
        (((hcont_pow.add continuousAt_const).pow 2).tendsto).mono_left nhdsWithin_le_nhds
      rwa [abs_of_pos ht₀_pos, ht₀_pow, show (1 + 1 : ℝ) ^ 2 = 4 by norm_num] at hc
    simpa [show (2 : ℝ) * 4 = 8 by norm_num] using h1.mul h2
  have hquot := (hslope.pow 2).div hden_lim (by norm_num)
  rw [show (α / t₀) ^ 2 / 8 = α ^ 2 / (8 * t₀ ^ 2) by field_simp [ht₀_pos.ne']] at hquot
  refine hquot.congr' ?_
  have hpos_mem : Set.Ioi (0 : ℝ) ∈ 𝓝[≠] t₀ :=
    mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds ht₀_pos)
  filter_upwards [hpos_mem] with t (ht_pos : 0 < t)
  dsimp only [Pi.div_apply, Pi.pow_apply]
  have hv_nn : 0 ≤ √(Var[peakScaledProcess B α d t; P]) := Real.sqrt_nonneg _
  have h1v_pos : 0 < 1 + √(Var[peakScaledProcess B α d t; P]) := by linarith
  have hsq_v : √(Var[peakScaledProcess B α d t; P]) ^ 2 = Var[peakScaledProcess B α d t; P] :=
    Real.sq_sqrt (variance_nonneg _ _)
  have h1_sub_sqrt : 1 - √(Var[peakScaledProcess B α d t; P]) =
      (1 - Var[peakScaledProcess B α d t; P]) / (1 + √(Var[peakScaledProcess B α d t; P])) := by
    rw [eq_div_iff h1v_pos.ne']
    calc (1 - √(Var[peakScaledProcess B α d t; P])) * (1 + √(Var[peakScaledProcess B α d t; P]))
        = 1 - √(Var[peakScaledProcess B α d t; P]) ^ 2 := by ring
      _ = 1 - Var[peakScaledProcess B α d t; P] := by rw [hsq_v]
  rw [h1_sub_sqrt, one_sub_variance_peakScaledProcess hB hα0 hd, abs_of_pos ht_pos,
    Real.rpow_two, sq_abs, div_pow, div_div, div_div, div_div]
  congr 1; ring

private lemma corr_algebra {w1 w2 a1 a2 da : ℝ}
    (hw1 : w1 ≠ 0) (hw2 : w2 ≠ 0) (ha1 : a1 ≠ 0) (ha2 : a2 ≠ 0) (hda : da ≠ 0) :
    (1 - (a1 - a2) ^ 2 / da) / (2 * a1 * a2) =
      (1 - (w1 * w2 * ((1 / 2 : ℝ) * (a1 ^ 2 + a2 ^ 2 - da))) /
        ((w1 * a1) * (w2 * a2))) / da := by
  field_simp [hw1, hw2, ha1, ha2, hda]
  ring

private lemma peakScaledProcess_corr_asymp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ → Ω → ℝ} {α d : ℝ} (hB : IsTwoSidedFBM (α / 2) B P) (hα0 : 0 < α) (hα2 : α < 2)
    (hd : 0 < d) :
    let t₀ : ℝ := (d + 1) ^ (-(1 / α))
    Tendsto (fun p : ℝ × ℝ ↦
        (1 - cov[peakScaledProcess B α d p.1, peakScaledProcess B α d p.2; P] /
          (√(Var[peakScaledProcess B α d p.1; P]) * √(Var[peakScaledProcess B α d p.2; P]))) /
        |p.1 - p.2| ^ α)
      ((𝓝 (t₀, t₀)) ⊓ 𝓟 {p : ℝ × ℝ | p.1 ≠ p.2}) (𝓝 ((d + 1) / 2)) := by
  intro t₀
  have hd1 : 0 < d + 1 := by linarith
  have ht₀_pos : 0 < t₀ := Real.rpow_pos_of_pos hd1 _
  have ht₀_pow : t₀ ^ α = (d + 1)⁻¹ := by
    dsimp [t₀]
    rw [← Real.rpow_mul hd1.le, show -(1 / α) * α = -1 by field_simp [hα0.ne'], Real.rpow_neg_one]
  let L_h : ℝ := 3 * max ((t₀ / 2) ^ (α / 2 - 1)) ((2 * t₀) ^ (α / 2 - 1))
  have hrem_zero : Tendsto (fun p : ℝ × ℝ ↦
      (p.1 ^ (α / 2) - p.2 ^ (α / 2)) ^ 2 / |p.1 - p.2| ^ α)
      ((𝓝 (t₀, t₀)) ⊓ 𝓟 {p : ℝ × ℝ | p.1 ≠ p.2}) (𝓝 0) := by
    have hmaj : Tendsto (fun p : ℝ × ℝ ↦ L_h ^ 2 * |p.1 - p.2| ^ (2 - α))
        ((𝓝 (t₀, t₀)) ⊓ 𝓟 {p : ℝ × ℝ | p.1 ≠ p.2}) (𝓝 0) := by
      have habs : Tendsto (fun p : ℝ × ℝ ↦ |p.1 - p.2|) (𝓝 (t₀, t₀)) (𝓝 0) := by
        simpa [sub_self] using ((continuous_fst.sub continuous_snd).abs.tendsto (t₀, t₀))
      have habs' : Tendsto (fun p : ℝ × ℝ ↦ |p.1 - p.2|)
          ((𝓝 (t₀, t₀)) ⊓ 𝓟 {p : ℝ × ℝ | p.1 ≠ p.2}) (𝓝 0) :=
        habs.mono_left inf_le_left
      have hrpow : Tendsto (fun p : ℝ × ℝ ↦ |p.1 - p.2| ^ (2 - α))
          ((𝓝 (t₀, t₀)) ⊓ 𝓟 {p : ℝ × ℝ | p.1 ≠ p.2}) (𝓝 ((0 : ℝ) ^ (2 - α))) :=
        ((Real.continuous_rpow_const (by linarith : 0 ≤ 2 - α)).tendsto 0).comp habs'
      rw [Real.zero_rpow (by linarith : 2 - α ≠ 0)] at hrpow
      simpa using hrpow.const_mul (L_h ^ 2)
    refine squeeze_zero' ?_ ?_ hmaj
    · exact .of_forall fun p ↦ div_nonneg (sq_nonneg _) (Real.rpow_nonneg (abs_nonneg _) _)
    · have hbox : Set.Ioo (t₀ / 2) (2 * t₀) ×ˢ Set.Ioo (t₀ / 2) (2 * t₀) ∈ 𝓝 (t₀, t₀) := by
        rw [nhds_prod_eq]
        exact Filter.prod_mem_prod (Ioo_mem_nhds (by linarith) (by linarith))
          (Ioo_mem_nhds (by linarith) (by linarith))
      filter_upwards [mem_inf_of_left hbox, mem_inf_of_right (mem_principal_self _)] with
        p ⟨hp1, hp2⟩ (hp_ne : p.1 ≠ p.2)
      have hlip := abs_rpow_sub_le_on_Icc (half_pos hα0) (by linarith : α / 2 < 2)
        (half_pos ht₀_pos) ⟨hp1.1.le, hp1.2.le⟩ ⟨hp2.1.le, hp2.2.le⟩
      have hsq_lip : (p.1 ^ (α / 2) - p.2 ^ (α / 2)) ^ 2 ≤ L_h ^ 2 * |p.1 - p.2| ^ (2 : ℝ) := by
        have h1 := pow_le_pow_left₀ (abs_nonneg _) hlip 2
        rw [sq_abs, mul_pow] at h1
        rw [Real.rpow_two]
        exact h1
      have hd_pos : 0 < |p.1 - p.2| := abs_pos.mpr (sub_ne_zero.mpr hp_ne)
      calc (p.1 ^ (α / 2) - p.2 ^ (α / 2)) ^ 2 / |p.1 - p.2| ^ α
          ≤ (L_h ^ 2 * |p.1 - p.2| ^ (2 : ℝ)) / |p.1 - p.2| ^ α :=
            div_le_div_of_nonneg_right hsq_lip (by positivity)
        _ = L_h ^ 2 * (|p.1 - p.2| ^ (2 : ℝ) / |p.1 - p.2| ^ α) := mul_div_assoc _ _ _
        _ = L_h ^ 2 * |p.1 - p.2| ^ (2 - α) := by rw [← Real.rpow_sub hd_pos]
  have hden_lim : Tendsto (fun p : ℝ × ℝ ↦ 2 * p.1 ^ (α / 2) * p.2 ^ (α / 2))
      ((𝓝 (t₀, t₀)) ⊓ 𝓟 {p : ℝ × ℝ | p.1 ≠ p.2}) (𝓝 (2 * (d + 1)⁻¹)) := by
    have hc1 : ContinuousAt (fun p : ℝ × ℝ ↦ p.1 ^ (α / 2)) (t₀, t₀) :=
      continuous_fst.continuousAt.rpow_const (Or.inl ht₀_pos.ne')
    have hc2 : ContinuousAt (fun p : ℝ × ℝ ↦ p.2 ^ (α / 2)) (t₀, t₀) :=
      continuous_snd.continuousAt.rpow_const (Or.inl ht₀_pos.ne')
    have hprod : Tendsto (fun p : ℝ × ℝ ↦ 2 * p.1 ^ (α / 2) * p.2 ^ (α / 2))
        ((𝓝 (t₀, t₀)) ⊓ 𝓟 {p : ℝ × ℝ | p.1 ≠ p.2})
        (𝓝 (2 * t₀ ^ (α / 2) * t₀ ^ (α / 2))) :=
      (((continuousAt_const.mul hc1).mul hc2).tendsto).mono_left inf_le_left
    have hval : 2 * t₀ ^ (α / 2) * t₀ ^ (α / 2) = 2 * (d + 1)⁻¹ := by
      rw [mul_assoc, ← Real.rpow_add ht₀_pos, add_halves, ht₀_pow]
    rwa [hval] at hprod
  have hnum_lim : Tendsto (fun p : ℝ × ℝ ↦
      1 - (p.1 ^ (α / 2) - p.2 ^ (α / 2)) ^ 2 / |p.1 - p.2| ^ α)
      ((𝓝 (t₀, t₀)) ⊓ 𝓟 {p : ℝ × ℝ | p.1 ≠ p.2}) (𝓝 1) := by
    simpa using tendsto_const_nhds.sub hrem_zero
  have hquot := hnum_lim.div hden_lim (by positivity)
  rw [show (1 : ℝ) / (2 * (d + 1)⁻¹) = (d + 1) / 2 by field_simp [hd1.ne']] at hquot
  refine hquot.congr' ?_
  have hbox : Set.Ioo (t₀ / 2) (2 * t₀) ×ˢ Set.Ioo (t₀ / 2) (2 * t₀) ∈ 𝓝 (t₀, t₀) := by
    rw [nhds_prod_eq]
    exact Filter.prod_mem_prod (Ioo_mem_nhds (by linarith) (by linarith))
      (Ioo_mem_nhds (by linarith) (by linarith))
  filter_upwards [mem_inf_of_left hbox, mem_inf_of_right (mem_principal_self _)] with
    p ⟨hp1, hp2⟩ (hp_ne : p.1 ≠ p.2)
  dsimp only [Pi.div_apply]
  have hs_pos : 0 < p.1 := (half_pos ht₀_pos).trans hp1.1
  have ht_pos : 0 < p.2 := (half_pos ht₀_pos).trans hp2.1
  have hcov : cov[peakScaledProcess B α d p.1, peakScaledProcess B α d p.2; P] =
      peakWeight α d p.1 * peakWeight α d p.2 *
        ((1 / 2 : ℝ) * (p.1 ^ α + p.2 ^ α - |p.1 - p.2| ^ α)) := by
    unfold peakScaledProcess
    rw [covariance_const_mul_left, covariance_const_mul_right, hB.covariance_eval p.1 p.2,
      twoSidedFbmCov_div_two, abs_of_pos hs_pos, abs_of_pos ht_pos]
    ring
  have hsqrt_var : ∀ x : ℝ, 0 < x →
      √(Var[peakScaledProcess B α d x; P]) = peakWeight α d x * x ^ (α / 2) := fun x hx ↦ by
    have hfn : peakScaledProcess B α d x = peakWeight α d x • B x := rfl
    rw [hfn, variance_smul, hB.variance_eval_div_two hα0.ne' x, abs_of_pos hx,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (peakWeight_pos hd x).le,
      Real.sqrt_eq_rpow, ← Real.rpow_mul hx.le, show α * (1 / 2) = α / 2 by ring]
  rw [hcov, hsqrt_var p.1 hs_pos, hsqrt_var p.2 ht_pos]
  have hw1 : peakWeight α d p.1 ≠ 0 := (peakWeight_pos hd p.1).ne'
  have hw2 : peakWeight α d p.2 ≠ 0 := (peakWeight_pos hd p.2).ne'
  have hp1_pow : p.1 ^ α = (p.1 ^ (α / 2)) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hs_pos.le]; norm_num
  have hp2_pow : p.2 ^ α = (p.2 ^ (α / 2)) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht_pos.le]; norm_num
  have hd_ne : |p.1 - p.2| ^ α ≠ 0 := (Real.rpow_pos_of_pos (abs_pos.mpr (sub_ne_zero.mpr hp_ne))
    α).ne'
  have hs_ne : p.1 ^ (α / 2) ≠ 0 := (Real.rpow_pos_of_pos hs_pos _).ne'
  have ht_ne : p.2 ^ (α / 2) ≠ 0 := (Real.rpow_pos_of_pos ht_pos _).ne'
  rw [hp1_pow, hp2_pow]
  exact corr_algebra hw1 hw2 hs_ne ht_ne hd_ne

private lemma variance_add_le_two_mul {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {U V : Ω → ℝ} (hU : MemLp U 2 P) (hV : MemLp V 2 P)
    (hmU : ∫ ω, U ω ∂P = 0) (hmV : ∫ ω, V ω ∂P = 0) :
    Var[U + V; P] ≤ 2 * Var[U; P] + 2 * Var[V; P] := by
  have hmUV : ∫ ω, (U + V) ω ∂P = 0 := by
    change ∫ ω, (U ω + V ω) ∂P = 0
    rw [integral_add (hU.integrable one_le_two) (hV.integrable one_le_two), hmU, hmV, add_zero]
  rw [variance_eq_integral (hU.add hV).aemeasurable, hmUV,
    variance_eq_integral hU.aemeasurable, hmU,
    variance_eq_integral hV.aemeasurable, hmV]
  simp only [sub_zero, Pi.add_apply]
  have hintU2 : Integrable (fun ω ↦ U ω ^ 2) P := hU.integrable_sq
  have hintV2 : Integrable (fun ω ↦ V ω ^ 2) P := hV.integrable_sq
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add (hintU2.const_mul 2)
    (hintV2.const_mul 2)]
  exact integral_mono ((hU.add hV).integrable_sq) ((hintU2.const_mul 2).add (hintV2.const_mul 2))
    fun ω ↦ by dsimp only [Pi.add_apply]; nlinarith [sq_nonneg (U ω - V ω)]

private lemma peakScaledProcess_inc_holder {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ → Ω → ℝ} {α d a b : ℝ} (hB : IsTwoSidedFBM (α / 2) B P) (hα0 : 0 < α) (hα2 : α < 2)
    (hd : 0 < d) (ha : 0 < a) (hab : a < b) :
    ∃ G > 0, ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b,
      Var[peakScaledProcess B α d t - peakScaledProcess B α d s; P] ≤ G * |t - s| ^ α := by
  have : IsProbabilityMeasure P := hB.isProbabilityMeasure
  have hd1 : 0 < d + 1 := by linarith
  have hb_pos : 0 < b := ha.trans hab
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  let M_a : ℝ := 3 * max (a ^ (α - 1)) (b ^ (α - 1))
  let L_w : ℝ := 2 * √(d + 1) * (d + 1) * M_a
  let G : ℝ := 8 * (d + 1) + 2 * L_w ^ 2 * b ^ α * (b - a) ^ (2 - α) + 1
  refine ⟨G, by positivity, fun s hs t ht ↦ ?_⟩
  rcases eq_or_ne t s with rfl | hts
  · simp [Real.zero_rpow hα0.ne']
  · let U : Ω → ℝ := peakWeight α d t • (B t - B s)
    let V : Ω → ℝ := (peakWeight α d t - peakWeight α d s) • B s
    have hdecomp : peakScaledProcess B α d t - peakScaledProcess B α d s = U + V := by
      ext ω; dsimp [U, V, peakScaledProcess, smul_eq_mul]; ring
    have hU_lp : MemLp U 2 P :=
      ((hB.isGaussianProcess.hasGaussianLaw_eval t).memLp_two.sub
        (hB.isGaussianProcess.hasGaussianLaw_eval s).memLp_two).const_smul _
    have hV_lp : MemLp V 2 P :=
      ((hB.isGaussianProcess.hasGaussianLaw_eval s).memLp_two).const_smul _
    have hmU : ∫ ω, U ω ∂P = 0 := by
      change ∫ ω, peakWeight α d t * (B t ω - B s ω) ∂P = 0
      rw [integral_const_mul, integral_sub (hB.integrable_eval t) (hB.integrable_eval s),
        hB.integral_eval t, hB.integral_eval s, sub_self, mul_zero]
    have hmV : ∫ ω, V ω ∂P = 0 := by
      change ∫ ω, (peakWeight α d t - peakWeight α d s) * B s ω ∂P = 0
      rw [integral_const_mul, hB.integral_eval s, mul_zero]
    have hvar_sum : Var[peakScaledProcess B α d t - peakScaledProcess B α d s; P] ≤
        2 * Var[U; P] + 2 * Var[V; P] := by
      rw [hdecomp]; exact variance_add_le_two_mul hU_lp hV_lp hmU hmV
    have hvarU : Var[U; P] ≤ 4 * (d + 1) * |t - s| ^ α := by
      dsimp [U]
      rw [variance_smul, (hB.hasLaw_sub_div_two hα0.ne' t s).variance_eq,
        variance_id_gaussianReal, Real.coe_toNNReal _ (Real.rpow_nonneg (abs_nonneg _) _)]
      have hw : (peakWeight α d t) ^ 2 ≤ 4 * (d + 1) := by
        have h1 := pow_le_pow_left₀ (peakWeight_pos (α := α) hd t).le
          (peakWeight_le (α := α) hd t) 2
        rwa [mul_pow, Real.sq_sqrt (by linarith : 0 ≤ d + 1),
          show (2 : ℝ) ^ 2 = 4 by norm_num] at h1
      exact mul_le_mul_of_nonneg_right hw (Real.rpow_nonneg (abs_nonneg _) _)
    have hw_lip : |peakWeight α d t - peakWeight α d s| ≤ L_w * |t - s| := by
      have hs0 : 0 < s := ha.trans_le hs.1
      have ht0 : 0 < t := ha.trans_le ht.1
      have hden_s : 1 ≤ (d + 1) * s ^ α + 1 := by
        have : 0 ≤ s ^ α := Real.rpow_nonneg hs0.le α; nlinarith
      have hden_t : 1 ≤ (d + 1) * t ^ α + 1 := by
        have : 0 ≤ t ^ α := Real.rpow_nonneg ht0.le α; nlinarith
      have hdiff_w : peakWeight α d t - peakWeight α d s =
          2 * √(d + 1) * (d + 1) * (s ^ α - t ^ α) /
            (((d + 1) * t ^ α + 1) * ((d + 1) * s ^ α + 1)) := by
        unfold peakWeight
        rw [abs_of_pos hs0, abs_of_pos ht0]
        field_simp [(by linarith : (d + 1) * t ^ α + 1 ≠ 0),
          (by linarith : (d + 1) * s ^ α + 1 ≠ 0)]
        ring
      have hden_prod : 1 ≤ ((d + 1) * t ^ α + 1) * ((d + 1) * s ^ α + 1) :=
        one_le_mul_of_one_le_of_one_le hden_t hden_s
      rw [hdiff_w, abs_div, abs_of_pos (zero_lt_one.trans_le hden_prod)]
      refine (div_le_self (abs_nonneg _) hden_prod).trans ?_
      rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * √(d + 1) * (d + 1)), abs_sub_comm]
      dsimp only [L_w, M_a]
      rw [mul_assoc (2 * √(d + 1) * (d + 1))]
      exact mul_le_mul_of_nonneg_left (abs_rpow_sub_le_on_Icc hα0 hα2 ha ht hs) (by positivity)
    have hvarV : Var[V; P] ≤ L_w ^ 2 * b ^ α * (b - a) ^ (2 - α) * |t - s| ^ α := by
      dsimp [V]
      rw [variance_smul, hB.variance_eval_div_two hα0.ne' s, abs_of_pos (ha.trans_le hs.1)]
      have hsq_w : (peakWeight α d t - peakWeight α d s) ^ 2 ≤ L_w ^ 2 * |t - s| ^ 2 := by
        have h1 := pow_le_pow_left₀ (abs_nonneg _) hw_lip 2
        rwa [sq_abs, mul_pow] at h1
      have hs_b : s ^ α ≤ b ^ α := Real.rpow_le_rpow (ha.le.trans hs.1) hs.2 hα0.le
      have hd_pos : 0 < |t - s| := abs_pos.mpr (sub_ne_zero.mpr hts)
      have hd_le : |t - s| ≤ b - a := by
        rw [abs_le]; exact ⟨by linarith [ht.1, hs.2], by linarith [ht.2, hs.1]⟩
      have hd_split : |t - s| ^ 2 ≤ (b - a) ^ (2 - α) * |t - s| ^ α := by
        calc |t - s| ^ 2 = |t - s| ^ ((2 - α) + α) := by rw [sub_add_cancel, Real.rpow_two]
          _ = |t - s| ^ (2 - α) * |t - s| ^ α := Real.rpow_add hd_pos (2 - α) α
          _ ≤ (b - a) ^ (2 - α) * |t - s| ^ α :=
              mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hd_pos.le hd_le (by linarith))
                (by positivity)
      calc (peakWeight α d t - peakWeight α d s) ^ 2 * s ^ α
          ≤ (L_w ^ 2 * |t - s| ^ 2) * b ^ α :=
            mul_le_mul hsq_w hs_b (Real.rpow_nonneg (ha.le.trans hs.1) α) (by positivity)
        _ = (L_w ^ 2 * b ^ α) * |t - s| ^ 2 := by ring
        _ ≤ (L_w ^ 2 * b ^ α) * ((b - a) ^ (2 - α) * |t - s| ^ α) :=
            mul_le_mul_of_nonneg_left hd_split (by positivity)
        _ = L_w ^ 2 * b ^ α * (b - a) ^ (2 - α) * |t - s| ^ α := by ring
    have hpos_rpow : 0 ≤ |t - s| ^ α := Real.rpow_nonneg (abs_nonneg _) α
    dsimp [G]; nlinarith

private lemma exterior_peakScaledProcess_bound {α d : ℝ} (hα0 : 0 < α) (hα2 : α < 2) (hd : 0 < d) :
    let t₀ : ℝ := (d + 1) ^ (-(1 / α))
    ∃ a₀ S₀ C_ext : ℝ, 0 < a₀ ∧ a₀ < t₀ ∧ t₀ < S₀ ∧ 0 < C_ext ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ → Ω → ℝ},
        IsTwoSidedFBM (α / 2) B P →
        ∀ u : ℝ, √(2 * (d + 1)) ≤ u →
          P.real {ω | u < sSup ((fun t : ℝ ↦ peakScaledProcess B α d t ω) '' Set.Ici 0)} ≤
            P.real {ω | u < sSup ((fun t : ℝ ↦ peakScaledProcess B α d t ω) '' Set.Icc a₀ S₀)} +
              C_ext * Real.exp (-u ^ 2) := by
  intro t₀
  have hd1 : 0 < d + 1 := by linarith
  have ht₀_pos : 0 < t₀ := Real.rpow_pos_of_pos hd1 _
  obtain ⟨K_sup, hK_pos, _, _, hdud⟩ := exists_fbm_unit_sup_bounds hα0 hα2.le
  obtain ⟨C_cr, hCcr_pos, c_cr, hccr_pos, hcross⟩ := exists_crossing_tail_bound_Ici hα0 hα2 hd
  let a₀ : ℝ := min (t₀ / 2) ((1 / (8 * √(d + 1) * K_sup)) ^ (2 / α))
  have ha₀_pos : 0 < a₀ := lt_min (half_pos ht₀_pos) (Real.rpow_pos_of_pos (by positivity) _)
  have ha₀_lt : a₀ < t₀ := (min_le_left _ _).trans_lt (by linarith)
  have ha₀_prod : 2 * √(d + 1) * a₀ ^ (α / 2) * K_sup ≤ 1 / 4 := by
    have hpow : a₀ ^ (α / 2) ≤ (1 / (8 * √(d + 1) * K_sup)) := by
      calc a₀ ^ (α / 2) ≤ ((1 / (8 * √(d + 1) * K_sup)) ^ (2 / α)) ^ (α / 2) :=
            Real.rpow_le_rpow ha₀_pos.le (min_le_right _ _) (half_pos hα0).le
        _ = 1 / (8 * √(d + 1) * K_sup) := by
            rw [← Real.rpow_mul (by positivity), show (2 / α) * (α / 2) = 1 by field_simp [hα0.ne'],
              Real.rpow_one]
    calc 2 * √(d + 1) * a₀ ^ (α / 2) * K_sup
        ≤ 2 * √(d + 1) * (1 / (8 * √(d + 1) * K_sup)) * K_sup :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (by positivity)) hK_pos.le
      _ = 1 / 4 := by field_simp [hK_pos.ne', (Real.sqrt_pos.mpr hd1).ne']; ring
  let S₀ : ℝ := max (2 * t₀) ((2 * (d + 1) / c_cr) ^ (1 / α))
  have hS₀_gt : t₀ < S₀ := (by linarith : t₀ < 2 * t₀).trans_le (le_max_left _ _)
  have hS₀_pos : 0 < S₀ := ht₀_pos.trans hS₀_gt
  have hS₀_pow : 2 * (d + 1) ≤ c_cr * S₀ ^ α := by
    have h1 : ((2 * (d + 1) / c_cr) ^ (1 / α)) ^ α ≤ S₀ ^ α :=
      Real.rpow_le_rpow (by positivity) (le_max_right _ _) hα0.le
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hα0.ne', Real.rpow_one] at h1
    exact (div_le_iff₀' hccr_pos).mp h1
  refine ⟨a₀, S₀, 4 + C_cr, ha₀_pos, ha₀_lt, hS₀_gt, by positivity, ?_⟩
  intro Ω _ P B hB u hu
  have : IsProbabilityMeasure P := hB.isProbabilityMeasure
  have hu_ge1 : 1 ≤ u := by
    have h2 : (2 : ℝ) ≤ 2 * (d + 1) := by linarith
    have hsq1 : (1 : ℝ) ≤ √2 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt one_le_two
    exact (hsq1.trans (Real.sqrt_le_sqrt h2)).trans hu
  let L : ℝ := u ^ 2 / (2 * (d + 1))
  have hL_ge1 : 1 ≤ L := by
    dsimp [L]; rw [one_le_div (by positivity)]
    have h1 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hu 2
    rwa [Real.sq_sqrt (by positivity)] at h1
  have hL_pos : 0 < L := zero_lt_one.trans_le hL_ge1
  have hu_eq : u = √(2 * (d + 1) * L) := by
    dsimp [L]; rw [mul_div_cancel₀ _ (by positivity), Real.sqrt_sq (zero_le_one.trans hu_ge1)]
  -- Left tail on `[0, a₀]`
  let B_a : ℝ → Ω → ℝ := fun w ω ↦ a₀ ^ (-(α / 2)) * B (a₀ * w) ω
  have hBa : IsTwoSidedFBM (α / 2) B_a P := hB.isTwoSidedFBM_scale ha₀_pos
  have hleft_prob : P.real {ω | ∃ t ∈ Set.Icc 0 a₀, u < peakScaledProcess B α d t ω} ≤
      4 * Real.exp (-u ^ 2) := by
    have hae_sub : {ω | ∃ t ∈ Set.Icc 0 a₀, u < peakScaledProcess B α d t ω} ≤ᵐ[P]
        {ω | K_sup * (1 + 2 * u) ≤ ⨆ w : Set.Icc (0 : ℝ) 1, |B_a (w : ℝ) ω|} := by
      filter_upwards [hBa.ae_continuous] with ω hcont ⟨t, ht, htu⟩
      let w : Set.Icc (0 : ℝ) 1 := ⟨t / a₀, div_nonneg ht.1 ha₀_pos.le,
        (div_le_one ha₀_pos).mpr ht.2⟩
      have hBt : B t ω = a₀ ^ (α / 2) * B_a (w : ℝ) ω := by
        dsimp [B_a, w]
        rw [mul_div_cancel₀ t ha₀_pos.ne', ← mul_assoc, ← Real.rpow_add ha₀_pos, add_neg_cancel,
          Real.rpow_zero, one_mul]
      have hbdd : BddAbove (Set.range fun v : Set.Icc (0 : ℝ) 1 ↦ |B_a (v : ℝ) ω|) := by
        obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image hcont.abs.continuousOn
        exact ⟨M, by rintro _ ⟨v, rfl⟩; exact hM ⟨v.1, v.2, rfl⟩⟩
      have hw_le : |B_a (w : ℝ) ω| ≤ ⨆ v : Set.Icc (0 : ℝ) 1, |B_a (v : ℝ) ω| := le_ciSup hbdd w
      have hXt : peakScaledProcess B α d t ω ≤
          2 * √(d + 1) * a₀ ^ (α / 2) * ⨆ v : Set.Icc (0 : ℝ) 1, |B_a (v : ℝ) ω| := by
        calc peakScaledProcess B α d t ω
            ≤ peakWeight α d t * |B t ω| :=
              mul_le_mul_of_nonneg_left (le_abs_self _) (peakWeight_pos hd t).le
          _ ≤ 2 * √(d + 1) * |B t ω| :=
              mul_le_mul_of_nonneg_right (peakWeight_le hd t) (abs_nonneg _)
          _ = 2 * √(d + 1) * a₀ ^ (α / 2) * |B_a (w : ℝ) ω| := by
              rw [hBt, abs_mul, abs_of_pos (Real.rpow_pos_of_pos ha₀_pos _)]; ring
          _ ≤ 2 * √(d + 1) * a₀ ^ (α / 2) * ⨆ v : Set.Icc (0 : ℝ) 1, |B_a (v : ℝ) ω| :=
              mul_le_mul_of_nonneg_left hw_le (by positivity)
      have hsup_nn : 0 ≤ ⨆ v : Set.Icc (0 : ℝ) 1, |B_a (v : ℝ) ω| :=
        (abs_nonneg (B_a (w : ℝ) ω)).trans hw_le
      have h1 : 4 * K_sup * u < ⨆ v : Set.Icc (0 : ℝ) 1, |B_a (v : ℝ) ω| := by
        have hm := mul_le_mul_of_nonneg_right ha₀_prod hsup_nn
        have h2 : u < (2 * √(d + 1) * a₀ ^ (α / 2)) * ⨆ v : Set.Icc (0 : ℝ) 1, |B_a (v : ℝ) ω| :=
          htu.trans_le hXt
        have h3 : K_sup * u < (1 / 4) * ⨆ v : Set.Icc (0 : ℝ) 1, |B_a (v : ℝ) ω| := by
          have := mul_lt_mul_of_pos_left h2 hK_pos
          linarith
        linarith
      change K_sup * (1 + 2 * u) ≤ _
      nlinarith [hu_ge1, hK_pos]
    calc P.real {ω | ∃ t ∈ Set.Icc 0 a₀, u < peakScaledProcess B α d t ω}
        ≤ P.real {ω | K_sup * (1 + 2 * u) ≤ ⨆ w : Set.Icc (0 : ℝ) 1, |B_a (w : ℝ) ω|} :=
          ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae hae_sub)
      _ ≤ 4 * Real.exp (-(2 * u) ^ 2 / 2) := (hdud hBa).1 (2 * u) (by positivity)
      _ ≤ 4 * Real.exp (-u ^ 2) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [sq_nonneg u])) (by norm_num)
  -- Right tail on `[S₀, ∞)`
  let c_inv : ℝ := L ^ (-(1 / α))
  have hcinv_pos : 0 < c_inv := Real.rpow_pos_of_pos hL_pos _
  let B_r : ℝ → Ω → ℝ := fun τ ω ↦ c_inv ^ (-(α / 2)) * B (c_inv * τ) ω
  have hBr : IsTwoSidedFBM (α / 2) B_r P := hB.isTwoSidedFBM_scale hcinv_pos
  have hright_prob : P.real {ω | ∃ t : ℝ, S₀ ≤ t ∧ u < peakScaledProcess B α d t ω} ≤
      C_cr * Real.exp (-u ^ 2) := by
    let T_r : ℝ := L ^ (1 / α) * S₀
    have hTr_nn : 0 ≤ T_r := by positivity
    have hsub : {ω | ∃ t : ℝ, S₀ ≤ t ∧ u < peakScaledProcess B α d t ω} ⊆
        {ω | ∃ τ : ℝ, T_r ≤ τ ∧ 0 < piterbargDriftProcess B_r α d τ ω} := by
      rintro ω ⟨t, htS, htu⟩
      have ht0 : 0 < t := hS₀_pos.trans_le htS
      let τ : ℝ := L ^ (1 / α) * t
      refine ⟨τ, mul_le_mul_of_nonneg_left htS (by positivity), ?_⟩
      have hcinv_τ : c_inv * τ = t := by
        dsimp [c_inv, τ]
        rw [← mul_assoc, ← Real.rpow_add hL_pos, neg_add_cancel, Real.rpow_zero, one_mul]
      have hc_pow : c_inv ^ (-(α / 2)) = √L := by
        dsimp [c_inv]
        rw [← Real.rpow_mul hL_pos.le, show -(1 / α) * -(α / 2) = 1 / 2 by field_simp [hα0.ne'],
          ← Real.sqrt_eq_rpow]
      have hBr_τ : B_r τ ω = √L * B t ω := by dsimp [B_r]; rw [hcinv_τ, hc_pow]
      have hτ_pow : |τ| ^ α = L * t ^ α := by
        dsimp [τ]
        rw [abs_of_pos (mul_pos (Real.rpow_pos_of_pos hL_pos _) ht0),
          Real.mul_rpow (by positivity) ht0.le, ← Real.rpow_mul hL_pos.le,
          one_div_mul_cancel hα0.ne', Real.rpow_one]
      rw [peakScaledProcess_eq_mul_standardized B α ht0.le ω, hu_eq,
        Real.sqrt_mul (by positivity : 0 ≤ 2 * (d + 1))] at htu
      have hVs : √L < standardizedPiterbargProcess B α d t ω :=
        lt_of_mul_lt_mul_left htu (Real.sqrt_nonneg _)
      rw [standardizedPiterbargProcess_apply,
        lt_div_iff₀ (by have : 0 ≤ t ^ α := Real.rpow_nonneg ht0.le α; positivity)] at hVs
      have hmulL := mul_lt_mul_of_pos_left hVs (Real.sqrt_pos.mpr hL_pos)
      have hLsq : √L * (√L * ((d + 1) * t ^ α + 1)) = L + (1 + d) * (L * t ^ α) := by
        rw [← mul_assoc, Real.mul_self_sqrt hL_pos.le]; ring
      rw [piterbargDriftProcess_apply, hBr_τ, hτ_pow]
      have h1 : √L * (√2 * B t ω) = √2 * (√L * B t ω) := by ring
      linarith
    have hTr_pow : T_r ^ α = L * S₀ ^ α := by
      dsimp [T_r]
      rw [Real.mul_rpow (by positivity) hS₀_pos.le, ← Real.rpow_mul hL_pos.le,
        one_div_mul_cancel hα0.ne', Real.rpow_one]
    calc P.real {ω | ∃ t : ℝ, S₀ ≤ t ∧ u < peakScaledProcess B α d t ω}
        ≤ P.real {ω | ∃ τ : ℝ, T_r ≤ τ ∧ 0 < piterbargDriftProcess B_r α d τ ω} :=
          measureReal_mono hsub (measure_ne_top P _)
      _ ≤ C_cr * Real.exp (-c_cr * T_r ^ α) := hcross hBr T_r hTr_nn
      _ ≤ C_cr * Real.exp (-u ^ 2) := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hCcr_pos.le
          have h1 : u ^ 2 = 2 * (d + 1) * L := by
            dsimp [L]; field_simp [(by positivity : 2 * (d + 1) ≠ 0)]
          rw [hTr_pow, h1]
          nlinarith [hS₀_pow, hL_pos]
  -- Union bound over `[0, a₀] ∪ [a₀, S₀] ∪ [S₀, ∞)`
  have hae_cov : {ω | u < sSup ((fun t : ℝ ↦ peakScaledProcess B α d t ω) '' Set.Ici 0)} ≤ᵐ[P]
      {ω | u < sSup ((fun t : ℝ ↦ peakScaledProcess B α d t ω) '' Set.Icc a₀ S₀)} ∪
      ({ω | ∃ t ∈ Set.Icc 0 a₀, u < peakScaledProcess B α d t ω} ∪
       {ω | ∃ t : ℝ, S₀ ≤ t ∧ u < peakScaledProcess B α d t ω}) := by
    filter_upwards [hB.ae_continuous] with ω hcont hsup
    obtain ⟨_, ⟨t, ht0 : 0 ≤ t, rfl⟩, htu⟩ :=
      exists_lt_of_lt_csSup (Set.Nonempty.image _ ⟨0, le_rfl⟩) hsup
    by_cases hta : t ≤ a₀
    · exact Or.inr (Or.inl ⟨t, ⟨ht0, hta⟩, htu⟩)
    · by_cases htS : S₀ ≤ t
      · exact Or.inr (Or.inr ⟨t, htS, htu⟩)
      · push Not at hta htS
        have hcontX : Continuous (fun s : ℝ ↦ peakScaledProcess B α d s ω) := by
          unfold peakScaledProcess peakWeight
          exact (continuous_const.div ((continuous_const.mul (continuous_abs.rpow_const
            fun _ ↦ Or.inr hα0.le)).add continuous_const) fun s hs0 ↦ by
              dsimp only [Pi.add_apply, Pi.mul_apply] at hs0
              have hnn : 0 ≤ |s| ^ α := Real.rpow_nonneg (abs_nonneg s) α
              linarith [mul_nonneg hd1.le hnn]).mul hcont
        have hbdd : BddAbove ((fun s : ℝ ↦ peakScaledProcess B α d s ω) '' Set.Icc a₀ S₀) :=
          isCompact_Icc.bddAbove_image hcontX.continuousOn
        exact Or.inl (htu.trans_le (le_csSup hbdd ⟨t, ⟨hta.le, htS.le⟩, rfl⟩))
  calc P.real {ω | u < sSup ((fun t : ℝ ↦ peakScaledProcess B α d t ω) '' Set.Ici 0)}
      ≤ P.real ({ω | u < sSup ((fun t : ℝ ↦ peakScaledProcess B α d t ω) '' Set.Icc a₀ S₀)} ∪
          ({ω | ∃ t ∈ Set.Icc 0 a₀, u < peakScaledProcess B α d t ω} ∪
           {ω | ∃ t : ℝ, S₀ ≤ t ∧ u < peakScaledProcess B α d t ω})) :=
        ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae hae_cov)
    _ ≤ P.real {ω | u < sSup ((fun t : ℝ ↦ peakScaledProcess B α d t ω) '' Set.Icc a₀ S₀)} +
          (P.real {ω | ∃ t ∈ Set.Icc 0 a₀, u < peakScaledProcess B α d t ω} +
           P.real {ω | ∃ t : ℝ, S₀ ≤ t ∧ u < peakScaledProcess B α d t ω}) :=
        (measureReal_union_le _ _).trans (add_le_add le_rfl (measureReal_union_le _ _))
    _ ≤ P.real {ω | u < sSup ((fun t : ℝ ↦ peakScaledProcess B α d t ω) '' Set.Icc a₀ S₀)} +
          (4 * Real.exp (-u ^ 2) + C_cr * Real.exp (-u ^ 2)) :=
        add_le_add le_rfl (add_le_add hleft_prob hright_prob)
    _ = P.real {ω | u < sSup ((fun t : ℝ ↦ peakScaledProcess B α d t ω) '' Set.Icc a₀ S₀)} +
          (4 + C_cr) * Real.exp (-u ^ 2) := by ring

private lemma isEquivalent_congr {ι : Type*} {l : Filter ι} {u₁ u₂ v₁ v₂ : ι → ℝ}
    (h : u₁ ~[l] v₁) (hu : u₁ =ᶠ[l] u₂) (hv : v₁ =ᶠ[l] v₂) : u₂ ~[l] v₂ := by
  unfold IsEquivalent at h ⊢
  exact h.congr' (hu.sub hv) hv

private lemma peakScaledProcess_Ici_tail_isEquivalent {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {B : ℝ → Ω → ℝ} {α d : ℝ} (hB : IsTwoSidedFBM (α / 2) B P)
    (hα0 : 0 < α) (hα2 : α < 2) (hd : 0 < d) :
    (fun u : ℝ ↦ P.real {ω | u < sSup ((fun t : ℝ ↦ peakScaledProcess B α d t ω) '' Set.Ici 0)})
      ~[atTop]
    (fun u : ℝ ↦
      pickandsConst α * √Real.pi * ((2 : ℝ) ^ (3 / 2 - 1 / α) / α) *
        u ^ (2 / α - 1) * gaussianQ u) := by
  have : IsProbabilityMeasure P := hB.isProbabilityMeasure
  have hd1 : 0 < d + 1 := by linarith
  let t₀ : ℝ := (d + 1) ^ (-(1 / α))
  have ht₀_pos : 0 < t₀ := Real.rpow_pos_of_pos hd1 _
  have ht₀_pow : (d + 1) * t₀ ^ α = 1 := by
    dsimp [t₀]
    rw [← Real.rpow_mul hd1.le, show -(1 / α) * α = -1 by field_simp [hα0.ne'],
      Real.rpow_neg_one, mul_inv_cancel₀ hd1.ne']
  obtain ⟨a₀, S₀, C_ext, ha₀_pos, ha₀_lt, hS₀_gt, hCext_pos, hext⟩ :=
    exterior_peakScaledProcess_bound hα0 hα2 hd
  obtain ⟨G, hG_pos, hinc⟩ := peakScaledProcess_inc_holder hB hα0 hα2 hd ha₀_pos
    (ha₀_lt.trans hS₀_gt)
  have hgp : IsGaussianProcess (peakScaledProcess B α d) P :=
    hB.isGaussianProcess.smul (peakWeight α d)
  have hmean : ∀ t ∈ Set.Icc a₀ S₀, ∫ ω, peakScaledProcess B α d t ω ∂P = 0 := fun t _ ↦ by
    unfold peakScaledProcess; rw [integral_const_mul, hB.integral_eval t, mul_zero]
  have hcont : ∀ᵐ ω ∂P, ContinuousOn (peakScaledProcess B α d · ω) (Set.Icc a₀ S₀) := by
    filter_upwards [hB.ae_continuous] with ω hω
    unfold peakScaledProcess peakWeight
    exact ((continuous_const.div ((continuous_const.mul (continuous_abs.rpow_const
      fun _ ↦ Or.inr hα0.le)).add continuous_const) fun s hs0 ↦ by
        dsimp only [Pi.add_apply, Pi.mul_apply] at hs0
        have hnn : 0 ≤ |s| ^ α := Real.rpow_nonneg (abs_nonneg s) α
        linarith [mul_nonneg hd1.le hnn]).mul hω).continuousOn
  have hvar_peak : Var[peakScaledProcess B α d t₀; P] = 1 := by
    have h := one_sub_variance_peakScaledProcess (t := t₀) hB hα0 hd
    rw [abs_of_pos ht₀_pos, ht₀_pow, sub_self] at h
    norm_num at h; linarith
  have hvar_lt : ∀ t ∈ Set.Icc a₀ S₀, t ≠ t₀ → Var[peakScaledProcess B α d t; P] < 1 :=
    fun t ht hne ↦ by
      have ht_pos : 0 < t := ha₀_pos.trans_le ht.1
      have h := one_sub_variance_peakScaledProcess (t := t) hB hα0 hd
      rw [abs_of_pos ht_pos] at h
      have hpow_ne : (d + 1) * t ^ α ≠ 1 := by
        intro heq
        have hta : t ^ α = t₀ ^ α := by
          have : (d + 1) * t ^ α = (d + 1) * t₀ ^ α := heq.trans ht₀_pow.symm
          exact mul_left_cancel₀ hd1.ne' this
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact (Real.rpow_lt_rpow ht_pos.le hlt hα0).ne hta
        · exact (Real.rpow_lt_rpow ht₀_pos.le hgt hα0).ne' hta
      have hpos : 0 < ((d + 1) * t ^ α - 1) ^ 2 / ((d + 1) * t ^ α + 1) ^ 2 :=
        div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hpow_ne))
          (by have : 0 ≤ t ^ α := Real.rpow_nonneg ht_pos.le α; positivity)
      linarith
  have hpeak_eqv := piterbarg_sup_tail_of_unique_variance_peak hgp hmean hcont ha₀_lt hS₀_gt
    hα0 hα2.le hα2 (by positivity : 0 < (d + 1) / 2)
    (by positivity : 0 < α ^ 2 / (8 * t₀ ^ 2)) hG_pos hα0 hvar_peak hvar_lt
    (peakScaledProcess_std_asymp hB hα0 hd) (peakScaledProcess_corr_asymp hB hα0 hα2 hd) hinc
  let K_pre : ℝ := pickandsConst α * √Real.pi * ((2 : ℝ) ^ (3 / 2 - 1 / α) / α)
  have hKpre_pos : 0 < K_pre := by
    have hp := pickandsConst_pos hα0 hα2.le
    dsimp [K_pre]; positivity
  have hrhs_eq : (fun u : ℝ ↦
      pickandsConst α * (2 * Real.Gamma (1 / 2 + 1)) *
        (((d + 1) / 2) ^ (1 / α) / (α ^ 2 / (8 * t₀ ^ 2)) ^ (1 / (2 : ℝ))) *
        u ^ (2 / α - 2 / 2) * gaussianQ u) =
      fun u : ℝ ↦ K_pre * u ^ (2 / α - 1) * gaussianQ u := by
    ext u
    rw [two_mul_gamma_three_halves, show (2 : ℝ) / 2 = 1 by norm_num]
    congr 2; dsimp [K_pre]; congr 1
    have hA_pow : ((d + 1) / 2) ^ (1 / α) = (d + 1) ^ (1 / α) * (2 : ℝ) ^ (-(1 / α)) := by
      rw [div_eq_mul_inv, Real.mul_rpow hd1.le (by norm_num), Real.inv_rpow zero_le_two,
        Real.rpow_neg zero_le_two]
    have hB_pow : (α ^ 2 / (8 * t₀ ^ 2)) ^ (1 / (2 : ℝ)) =
        α / ((2 : ℝ) ^ (3 / 2 : ℝ) * t₀) := by
      rw [← Real.sqrt_eq_rpow, Real.sqrt_div (sq_nonneg α), Real.sqrt_sq hα0.le,
        Real.sqrt_mul (by norm_num), Real.sqrt_sq ht₀_pos.le]
      congr 2
      rw [Real.sqrt_eq_rpow, show (8 : ℝ) = (2 : ℝ) ^ (3 : ℝ) by norm_num,
        ← Real.rpow_mul zero_le_two, show (3 : ℝ) * (1 / 2) = 3 / 2 by ring]
    have ht₀_inv : t₀⁻¹ = (d + 1) ^ (1 / α) := by
      dsimp [t₀]; rw [← Real.rpow_neg hd1.le, neg_neg]
    rw [hA_pow, hB_pow]
    calc (d + 1) ^ (1 / α) * (2 : ℝ) ^ (-(1 / α)) / (α / ((2 : ℝ) ^ (3 / 2 : ℝ) * t₀))
        = (d + 1) ^ (1 / α) * t₀ * ((2 : ℝ) ^ (3 / 2 : ℝ) * (2 : ℝ) ^ (-(1 / α))) / α := by
            field_simp [hα0.ne', ht₀_pos.ne', (Real.rpow_pos_of_pos two_pos (3 / 2)).ne']
      _ = ((2 : ℝ) ^ (3 / 2 - 1 / α)) / α := by
            have hdt : (d + 1) ^ (1 / α) * t₀ = 1 := by
              rw [← ht₀_inv, inv_mul_cancel₀ ht₀_pos.ne']
            rw [hdt, one_mul, ← Real.rpow_add two_pos, sub_eq_add_neg]
  rw [hrhs_eq] at hpeak_eqv
  -- Squeeze `[0, ∞)` between `[a₀, S₀]` and `[a₀, S₀] + C_ext * exp(-u^2)`
  have hdiff_o : (fun u : ℝ ↦
      P.real {ω | u < sSup ((fun t : ℝ ↦ peakScaledProcess B α d t ω) '' Set.Ici 0)} -
        P.real {ω | u < sSup ((fun t : ℝ ↦ peakScaledProcess B α d t ω) '' Set.Icc a₀ S₀)})
      =o[atTop] (fun u : ℝ ↦ K_pre * u ^ (2 / α - 1) * gaussianQ u) := by
    rw [isLittleO_iff_tendsto']
    · have hmaj_zero : Tendsto (fun u : ℝ ↦
          (2 * √(2 * Real.pi) * C_ext / K_pre) *
            (u ^ (2 - 2 / α) * Real.exp (-(1 / 2) * u ^ 2))) atTop (𝓝 0) := by
        let m : ℕ := ⌈|2 - 2 / α|⌉₊
        have hdom : Tendsto (fun y : ℝ ↦ y ^ m * Real.exp (-y)) atTop (𝓝 0) :=
          Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero m
        have hcomp := (hdom.comp ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).const_mul_atTop'
          (by norm_num : (0 : ℝ) < 1 / 2))).const_mul ((2 : ℝ) ^ m)
        rw [mul_zero] at hcomp
        have hscaled := hcomp.const_mul (2 * √(2 * Real.pi) * C_ext / K_pre)
        rw [mul_zero] at hscaled
        refine squeeze_zero' ?_ ?_ hscaled
        · filter_upwards [eventually_gt_atTop (1 : ℝ)] with u hu
          positivity
        · filter_upwards [eventually_ge_atTop (√2 : ℝ)] with u hu
          have hu_pos : 0 < u := (Real.sqrt_pos.mpr two_pos).trans_le hu
          have hu_ge1 : 1 ≤ u := by
            have : (1 : ℝ) ≤ √2 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt one_le_two
            exact this.trans hu
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          dsimp only [Function.comp_apply]
          have hm_ge : 2 - 2 / α ≤ (2 * m : ℝ) := by
            have h1 := (le_abs_self (2 - 2 / α)).trans (Nat.le_ceil _)
            linarith [Nat.cast_nonneg (α := ℝ) m]
          have hrpow_le : u ^ (2 - 2 / α) ≤ (2 : ℝ) ^ m * ((1 / 2 : ℝ) * u ^ 2) ^ m := by
            have h1 : (2 : ℝ) ^ m * ((1 / 2 : ℝ) * u ^ 2) ^ m = u ^ ((2 * m : ℕ) : ℝ) := by
              rw [Real.rpow_natCast, mul_pow, ← mul_assoc, ← mul_pow,
                show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_pow, one_mul, ← pow_mul, mul_comm 2 m]
            rw [h1]; exact Real.rpow_le_rpow_of_exponent_le hu_ge1 (by push_cast; exact hm_ge)
          rw [show -((1 / 2 : ℝ) * u ^ 2) = -(1 / 2) * u ^ 2 by ring, ← mul_assoc]
          exact mul_le_mul_of_nonneg_right hrpow_le (Real.exp_pos _).le
      refine squeeze_zero' ?_ ?_ hmaj_zero
      · filter_upwards [eventually_ge_atTop (max 1 (√(2 * (d + 1))))] with u hu
        have hu1 : 1 ≤ u := (le_max_left _ _).trans hu
        have hae_le : {ω | u < sSup ((fun t : ℝ ↦ peakScaledProcess B α d t ω) '' Set.Icc a₀ S₀)}
            ≤ᵐ[P] {ω | u < sSup ((fun t : ℝ ↦ peakScaledProcess B α d t ω) '' Set.Ici 0)} := by
          filter_upwards [ae_bddAbove_piterbargDriftProcess_Ici hB hα0 hα2 hd] with ω hbdd hlt
          have hbdd_V : BddAbove
              ((fun t : ℝ ↦ standardizedPiterbargProcess B α d t ω) '' Set.Ici 0) := by
            obtain ⟨M, hM⟩ := hbdd
            refine ⟨1 + |M|, ?_⟩
            rintro _ ⟨t, ht : 0 ≤ t, rfl⟩
            have hZt := hM ⟨t, ht, rfl⟩
            dsimp only at hZt ⊢
            rw [piterbargDriftProcess_apply, abs_of_nonneg ht] at hZt
            have hta : 0 ≤ t ^ α := Real.rpow_nonneg ht α
            rw [standardizedPiterbargProcess_apply, div_le_iff₀ (by positivity)]
            have hM_le : M ≤ |M| := le_abs_self M
            nlinarith [mul_nonneg (abs_nonneg M) (show 0 ≤ (d + 1) * t ^ α by positivity)]
          have hbdd_X : BddAbove
              ((fun t : ℝ ↦ peakScaledProcess B α d t ω) '' Set.Ici 0) := by
            obtain ⟨M, hM⟩ := hbdd_V
            refine ⟨√(2 * (d + 1)) * M, ?_⟩
            rintro _ ⟨t, ht : 0 ≤ t, rfl⟩
            dsimp only
            rw [peakScaledProcess_eq_mul_standardized B α ht ω]
            exact mul_le_mul_of_nonneg_left (hM ⟨t, ht, rfl⟩) (Real.sqrt_nonneg _)
          exact hlt.trans_le (csSup_le_csSup hbdd_X (Set.Nonempty.image _
            ⟨t₀, ha₀_lt.le, hS₀_gt.le⟩) (image_mono fun x hx ↦ ha₀_pos.le.trans hx.1))
        have hsub_nn : 0 ≤ P.real
            {ω | u < sSup ((fun t : ℝ ↦ peakScaledProcess B α d t ω) '' Set.Ici 0)} -
            P.real {ω | u < sSup ((fun t : ℝ ↦ peakScaledProcess B α d t ω) '' Set.Icc a₀ S₀)} :=
          sub_nonneg.mpr (ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae hae_le))
        exact div_nonneg hsub_nn (mul_nonneg (mul_nonneg hKpre_pos.le
          (Real.rpow_nonneg (zero_le_one.trans hu1) _)) (gaussianQ_pos u).le)
      · filter_upwards [eventually_ge_atTop (max 1 (√(2 * (d + 1))))] with u hu
        have hu1 : 1 ≤ u := (le_max_left _ _).trans hu
        have hu_pos : 0 < u := zero_lt_one.trans_le hu1
        have hnum_le : P.real
            {ω | u < sSup ((fun t : ℝ ↦ peakScaledProcess B α d t ω) '' Set.Ici 0)} -
            P.real {ω | u < sSup ((fun t : ℝ ↦ peakScaledProcess B α d t ω) '' Set.Icc a₀ S₀)} ≤
            C_ext * Real.exp (-u ^ 2) := by
          linarith [hext hB u ((le_max_right _ _).trans hu)]
        have hQ_ge : (2 * √(2 * Real.pi) * u)⁻¹ * Real.exp (-u ^ 2 / 2) ≤ gaussianQ u := by
          rw [gaussianQ_eq_millsRatio_mul_gaussianPDFReal,
            TauCeti.Probability.gaussianPDFReal_zero_one]
          have hmr : (2 * u)⁻¹ ≤ millsRatio u := by
            have h1 : (2 * u)⁻¹ ≤ u / (u ^ 2 + 1) := by
              rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
              nlinarith [hu1]
            exact h1.trans (div_add_one_lt_millsRatio u).le
          calc (2 * √(2 * Real.pi) * u)⁻¹ * Real.exp (-u ^ 2 / 2)
              = (2 * u)⁻¹ * ((√(2 * Real.pi))⁻¹ * Real.exp (-(u ^ 2 / 2))) := by
                  rw [mul_inv, mul_inv, neg_div]; ring
            _ ≤ millsRatio u * ((√(2 * Real.pi))⁻¹ * Real.exp (-(u ^ 2 / 2))) :=
                  mul_le_mul_of_nonneg_right hmr (by positivity)
        have hden_ge : K_pre * u ^ (2 / α - 1) *
            ((2 * √(2 * Real.pi) * u)⁻¹ * Real.exp (-u ^ 2 / 2)) ≤
            K_pre * u ^ (2 / α - 1) * gaussianQ u :=
          mul_le_mul_of_nonneg_left hQ_ge (by positivity)
        have hden_low_pos : 0 < K_pre * u ^ (2 / α - 1) *
            ((2 * √(2 * Real.pi) * u)⁻¹ * Real.exp (-u ^ 2 / 2)) :=
          mul_pos (mul_pos hKpre_pos (Real.rpow_pos_of_pos hu_pos _))
            (mul_pos (inv_pos.mpr (mul_pos (mul_pos two_pos
              (Real.sqrt_pos.mpr (mul_pos two_pos Real.pi_pos))) hu_pos)) (Real.exp_pos _))
        calc (P.real {ω | u < sSup ((fun t : ℝ ↦ peakScaledProcess B α d t ω) '' Set.Ici 0)} -
              P.real {ω | u < sSup ((fun t : ℝ ↦ peakScaledProcess B α d t ω) '' Set.Icc a₀ S₀)}) /
              (K_pre * u ^ (2 / α - 1) * gaussianQ u)
            ≤ (C_ext * Real.exp (-u ^ 2)) /
                (K_pre * u ^ (2 / α - 1) *
                  ((2 * √(2 * Real.pi) * u)⁻¹ * Real.exp (-u ^ 2 / 2))) :=
              (div_le_div_of_nonneg_right hnum_le (hden_low_pos.le.trans hden_ge)).trans
                (div_le_div_of_nonneg_left (mul_pos hCext_pos (Real.exp_pos _)).le
                  hden_low_pos hden_ge)
          _ = (2 * √(2 * Real.pi) * C_ext / K_pre) *
                (u ^ (2 - 2 / α) * Real.exp (-(1 / 2) * u ^ 2)) := by
              have hexp : Real.exp (-u ^ 2) / Real.exp (-u ^ 2 / 2) =
                  Real.exp (-(1 / 2) * u ^ 2) := by
                rw [← Real.exp_sub]; congr 1; ring
              have hrpow : u / u ^ (2 / α - 1) = u ^ (2 - 2 / α) := by
                have h1 : u ^ (1 : ℝ) / u ^ (2 / α - 1) = u ^ (1 - (2 / α - 1)) :=
                  (Real.rpow_sub hu_pos 1 (2 / α - 1)).symm
                rw [Real.rpow_one] at h1
                rw [h1]; congr 1; ring
              calc (C_ext * Real.exp (-u ^ 2)) /
                    (K_pre * u ^ (2 / α - 1) *
                      ((2 * √(2 * Real.pi) * u)⁻¹ * Real.exp (-u ^ 2 / 2)))
                  = (2 * √(2 * Real.pi) * C_ext / K_pre) *
                      ((u / u ^ (2 / α - 1)) * (Real.exp (-u ^ 2) / Real.exp (-u ^ 2 / 2))) := by
                      field_simp [hKpre_pos.ne', hu_pos.ne', (Real.rpow_pos_of_pos hu_pos _).ne',
                        (Real.exp_pos _).ne', (Real.sqrt_pos.mpr (mul_pos two_pos Real.pi_pos)).ne']
                _ = (2 * √(2 * Real.pi) * C_ext / K_pre) *
                      (u ^ (2 - 2 / α) * Real.exp (-(1 / 2) * u ^ 2)) := by rw [hrpow, hexp]
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu h0
      exact absurd h0
        (mul_pos (mul_pos hKpre_pos (Real.rpow_pos_of_pos hu _)) (gaussianQ_pos u)).ne'
  refine isEquivalent_congr (hpeak_eqv.add_isLittleO hdiff_o) ?_ .rfl
  exact .of_forall fun u ↦ by dsimp only [Pi.add_apply]; ring

/-- **Explicit-constant infinite-horizon Piterbarg supremum tail asymptotic (Lemma 3.1,
lines 294–319)**: for every `0 < α < 2`, `0 < d`, and
two-sided fractional Brownian motion `IsTwoSidedFBM (α / 2) B P`, as `x → ∞`,
`P.real {ω | x < piterbargSup B α d (Set.Ici 0) ω}` is asymptotically equivalent to
`(pickandsConst α / α * (d + 1) ^ (1 / α - 1)) * (Real.log x) ^ (1 / α - 1) * x ^ (-1 - d)`. -/
theorem piterbargSup_Ici_tail_isEquivalent {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ → Ω → ℝ} {α d : ℝ} (hB : IsTwoSidedFBM (α / 2) B P)
    (hα0 : 0 < α) (hα2 : α < 2) (hd : 0 < d) :
    (fun x : ℝ ↦ P.real {ω | x < piterbargSup B α d (Set.Ici 0) ω}) ~[atTop]
      (fun x : ℝ ↦ (pickandsConst α / α * (d + 1) ^ (1 / α - 1)) *
        (Real.log x) ^ (1 / α - 1) * x ^ (-1 - d)) := by
  have hd1 : 0 < d + 1 := by linarith
  let uFn : ℝ → ℝ := fun x ↦ √(2 * (d + 1) * Real.log x)
  have hu_atTop : Tendsto uFn atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (Real.tendsto_log_atTop.const_mul_atTop (by positivity))
  have hcomp1 := (peakScaledProcess_Ici_tail_isEquivalent hB hα0 hα2 hd).comp_tendsto hu_atTop
  have hmills : (fun u : ℝ ↦ gaussianQ u) ~[atTop]
      (fun u : ℝ ↦ (√(2 * Real.pi))⁻¹ * u⁻¹ * Real.exp (-u ^ 2 / 2)) := by
    refine isEquivalent_of_tendsto_one ?_
    refine tendsto_mul_millsRatio_atTop.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
    dsimp only [Pi.div_apply]
    rw [gaussianQ_eq_millsRatio_mul_gaussianPDFReal, TauCeti.Probability.gaussianPDFReal_zero_one,
      neg_div]
    have hpi : (√(2 * Real.pi))⁻¹ ≠ 0 :=
      inv_ne_zero (Real.sqrt_pos.mpr (mul_pos two_pos Real.pi_pos)).ne'
    have hexp : Real.exp (-(u ^ 2 / 2)) ≠ 0 := (Real.exp_pos _).ne'
    rw [eq_div_iff (mul_ne_zero (mul_ne_zero hpi (inv_ne_zero hu.ne')) hexp)]
    calc u * millsRatio u * ((√(2 * Real.pi))⁻¹ * u⁻¹ * Real.exp (-(u ^ 2 / 2)))
        = millsRatio u * (u * u⁻¹) * ((√(2 * Real.pi))⁻¹ * Real.exp (-(u ^ 2 / 2))) := by ring
      _ = millsRatio u * ((√(2 * Real.pi))⁻¹ * Real.exp (-(u ^ 2 / 2))) := by
          rw [mul_inv_cancel₀ hu.ne', mul_one]
  let K_pre : ℝ := pickandsConst α * √Real.pi * ((2 : ℝ) ^ (3 / 2 - 1 / α) / α)
  have hrhs_u : (fun u : ℝ ↦ K_pre * u ^ (2 / α - 1) * gaussianQ u) ~[atTop]
      (fun u : ℝ ↦ K_pre * u ^ (2 / α - 1) *
        ((√(2 * Real.pi))⁻¹ * u⁻¹ * Real.exp (-u ^ 2 / 2))) :=
    IsEquivalent.refl.mul hmills
  have hcomb := hcomp1.trans (hrhs_u.comp_tendsto hu_atTop)
  refine isEquivalent_congr hcomb ?_ ?_
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    dsimp only [Function.comp_apply, uFn]
    rw [measureReal_piterbargSup_Ici_gt_eq_standardized hB hα0 hα2 hd hx]
    congr 1; ext ω; simp only [Set.mem_ofPred_eq]
    have himg : ((fun t : ℝ ↦ peakScaledProcess B α d t ω) '' Set.Ici 0) =
        (fun y : ℝ ↦ √(2 * (d + 1)) * y) ''
          ((fun t : ℝ ↦ standardizedPiterbargProcess B α d t ω) '' Set.Ici 0) := by
      ext z; constructor
      · rintro ⟨t, ht : 0 ≤ t, rfl⟩
        exact ⟨standardizedPiterbargProcess B α d t ω, ⟨t, ht, rfl⟩,
          (peakScaledProcess_eq_mul_standardized B α ht ω).symm⟩
      · rintro ⟨_, ⟨t, ht : 0 ≤ t, rfl⟩, rfl⟩
        exact ⟨t, ht, peakScaledProcess_eq_mul_standardized B α ht ω⟩
    have hsSup_mul : sSup ((fun y : ℝ ↦ √(2 * (d + 1)) * y) ''
        ((fun t : ℝ ↦ standardizedPiterbargProcess B α d t ω) '' Set.Ici 0)) =
        √(2 * (d + 1)) *
          sSup ((fun t : ℝ ↦ standardizedPiterbargProcess B α d t ω) '' Set.Ici 0) := by
      let S := (fun t : ℝ ↦ standardizedPiterbargProcess B α d t ω) '' Set.Ici 0
      have hc : 0 < √(2 * (d + 1)) := Real.sqrt_pos.mpr (by positivity)
      have hne : S.Nonempty := Set.Nonempty.image _ ⟨0, le_rfl⟩
      by_cases hbdd : BddAbove S
      · have hbdd' : BddAbove ((fun y : ℝ ↦ √(2 * (d + 1)) * y) '' S) := by
          obtain ⟨M, hM⟩ := hbdd
          exact ⟨√(2 * (d + 1)) * M, by
            rintro _ ⟨y, hy, rfl⟩; exact mul_le_mul_of_nonneg_left (hM hy) hc.le⟩
        refine le_antisymm (csSup_le (Set.Nonempty.image _ hne) ?_) ?_
        · rintro _ ⟨y, hy, rfl⟩; exact mul_le_mul_of_nonneg_left (le_csSup hbdd hy) hc.le
        · exact (le_div_iff₀' hc).mp
            (csSup_le hne fun y hy ↦ (le_div_iff₀' hc).mpr (le_csSup hbdd' ⟨y, hy, rfl⟩))
      · have hnbdd' : ¬ BddAbove ((fun y : ℝ ↦ √(2 * (d + 1)) * y) '' S) := fun ⟨M, hM⟩ ↦
          hbdd ⟨M / √(2 * (d + 1)), fun y hy ↦ (le_div_iff₀' hc).mpr (hM ⟨y, hy, rfl⟩)⟩
        rw [Real.sSup_of_not_bddAbove hbdd, Real.sSup_of_not_bddAbove hnbdd', mul_zero]
    rw [himg, hsSup_mul, Real.sqrt_mul (by positivity : 0 ≤ 2 * (d + 1))]
    have hc_pos : 0 < √(2 * (d + 1)) := Real.sqrt_pos.mpr (by positivity)
    exact ⟨fun h ↦ lt_of_mul_lt_mul_left h hc_pos.le, fun h ↦ mul_lt_mul_of_pos_left h hc_pos⟩
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    dsimp only [Function.comp_apply, uFn, K_pre]
    have hL : 0 < Real.log x := Real.log_pos hx
    have hx_pos : 0 < x := zero_lt_one.trans hx
    have hu_pos : 0 < √(2 * (d + 1) * Real.log x) := Real.sqrt_pos.mpr (by positivity)
    have hexp : Real.exp (-(√(2 * (d + 1) * Real.log x)) ^ 2 / 2) = x ^ (-1 - d) := by
      rw [Real.sq_sqrt (by positivity), Real.rpow_def_of_pos hx_pos]
      congr 1; ring
    have hu_rpow : (√(2 * (d + 1) * Real.log x)) ^ (2 / α - 1) * (√(2 * (d + 1) * Real.log x))⁻¹ =
        (2 : ℝ) ^ (1 / α - 1) * (d + 1) ^ (1 / α - 1) * (Real.log x) ^ (1 / α - 1) := by
      have h1 : (√(2 * (d + 1) * Real.log x)) ^ (2 / α - 1) * (√(2 * (d + 1) * Real.log x))⁻¹ =
          (√(2 * (d + 1) * Real.log x)) ^ (2 / α - 2) := by
        rw [← Real.rpow_neg_one (√(2 * (d + 1) * Real.log x)), ← Real.rpow_add hu_pos]
        congr 1; ring
      rw [h1, Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity),
        show (1 / 2 : ℝ) * (2 / α - 2) = 1 / α - 1 by ring,
        Real.mul_rpow (by positivity) hL.le, Real.mul_rpow zero_le_two hd1.le]
    have hpi : √Real.pi * (√(2 * Real.pi))⁻¹ = (2 : ℝ) ^ (-(1 / 2 : ℝ)) := by
      rw [Real.sqrt_mul zero_le_two, mul_inv, mul_comm ((√2)⁻¹) ((√Real.pi)⁻¹), ← mul_assoc,
        mul_inv_cancel₀ (Real.sqrt_pos.mpr Real.pi_pos).ne', one_mul, Real.sqrt_eq_rpow,
        ← Real.rpow_neg zero_le_two]
    have htwo :
        (2 : ℝ) ^ (3 / 2 - 1 / α) * (2 : ℝ) ^ (-(1 / 2 : ℝ)) * (2 : ℝ) ^ (1 / α - 1) = 1 := by
      rw [← Real.rpow_add two_pos, ← Real.rpow_add two_pos,
        show 3 / 2 - 1 / α + -(1 / 2) + (1 / α - 1) = (0 : ℝ) by ring, Real.rpow_zero]
    calc pickandsConst α * √Real.pi * ((2 : ℝ) ^ (3 / 2 - 1 / α) / α) *
          (√(2 * (d + 1) * Real.log x)) ^ (2 / α - 1) *
          ((√(2 * Real.pi))⁻¹ * (√(2 * (d + 1) * Real.log x))⁻¹ *
            Real.exp (-(√(2 * (d + 1) * Real.log x)) ^ 2 / 2))
        = (pickandsConst α / α) * (√Real.pi * (√(2 * Real.pi))⁻¹) *
            (2 : ℝ) ^ (3 / 2 - 1 / α) *
            ((√(2 * (d + 1) * Real.log x)) ^ (2 / α - 1) * (√(2 * (d + 1) * Real.log x))⁻¹) *
            Real.exp (-(√(2 * (d + 1) * Real.log x)) ^ 2 / 2) := by ring
      _ = (pickandsConst α / α * (d + 1) ^ (1 / α - 1)) *
            (Real.log x) ^ (1 / α - 1) * x ^ (-1 - d) := by
          rw [hpi, hu_rpow, hexp]
          calc pickandsConst α / α * (2 : ℝ) ^ (-(1 / 2 : ℝ)) * (2 : ℝ) ^ (3 / 2 - 1 / α) *
                ((2 : ℝ) ^ (1 / α - 1) * (d + 1) ^ (1 / α - 1) * (Real.log x) ^ (1 / α - 1)) *
                x ^ (-1 - d)
              = (pickandsConst α / α * (d + 1) ^ (1 / α - 1)) *
                  ((2 : ℝ) ^ (3 / 2 - 1 / α) * (2 : ℝ) ^ (-(1 / 2 : ℝ)) * (2 : ℝ) ^ (1 / α - 1)) *
                  (Real.log x) ^ (1 / α - 1) * x ^ (-1 - d) := by ring
            _ = (pickandsConst α / α * (d + 1) ^ (1 / α - 1)) *
                  (Real.log x) ^ (1 / α - 1) * x ^ (-1 - d) := by rw [htwo, mul_one]

/-- **Lemma 3.1 (lines 294–319)**: for all `d > 0` and
`α ∈ (0, 2)`, there exist `C₁ > 0` and `C₂ : ℝ` such that for any two-sided fractional Brownian
motion `IsTwoSidedFBM (α / 2) B P`,
`P.real {ω | x < piterbargSup B α d (Set.Ici 0) ω} ~ C₁ * (ln x)^{C₂} * x^{-1 - d}` as `x → ∞`. -/
theorem lemma_tail_behaviour_pick_const {α d : ℝ} (hα0 : 0 < α) (hα2 : α < 2) (hd : 0 < d) :
    ∃ C₁ > 0, ∃ C₂ : ℝ,
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ → Ω → ℝ},
        IsTwoSidedFBM (α / 2) B P →
        (fun x : ℝ ↦ P.real {ω | x < piterbargSup B α d (Set.Ici 0) ω}) ~[atTop]
          (fun x : ℝ ↦ C₁ * (Real.log x) ^ C₂ * x ^ (-1 - d)) := by
  have hp := pickandsConst_pos hα0 hα2.le
  have hd1 : 0 < d + 1 := by linarith
  exact ⟨pickandsConst α / α * (d + 1) ^ (1 / α - 1), by positivity, 1 / α - 1,
    fun hB ↦ piterbargSup_Ici_tail_isEquivalent hB hα0 hα2 hd⟩

/-- **Concrete unconditional non-vacuity witness for Lemma 3.1**: for all `0 < α < 2` and `0 < d`,
there exist a probability measure `P` on `ℝ → ℝ`, an everywhere-continuous two-sided fractional
Brownian motion `B` (`IsTwoSidedFBM (α / 2) B P`), and constants `C₁ > 0`, `C₂ : ℝ` witnessing
`P.real {ω | x < piterbargSup B α d (Set.Ici 0) ω} ~ C₁ * (ln x)^{C₂} * x^{-1 - d}` as `x → ∞`. -/
theorem exists_lemma_tail_behaviour_pick_const_witness {α d : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    (hd : 0 < d) :
    ∃ (P : Measure (ℝ → ℝ)) (B : ℝ → (ℝ → ℝ) → ℝ) (C₁ C₂ : ℝ),
      IsProbabilityMeasure P ∧ IsTwoSidedFBM (α / 2) B P ∧ (∀ ω, Continuous (B · ω)) ∧
      0 < C₁ ∧
      (fun x : ℝ ↦ P.real {ω | x < piterbargSup B α d (Set.Ici 0) ω}) ~[atTop]
        (fun x : ℝ ↦ C₁ * (Real.log x) ^ C₂ * x ^ (-1 - d)) := by
  obtain ⟨B, hB, hcont⟩ :=
    exists_continuous_isTwoSidedFBM (H := α / 2) (half_pos hα0) (by linarith)
  obtain ⟨C₁, hC₁, C₂, hasymp⟩ := lemma_tail_behaviour_pick_const hα0 hα2 hd
  exact ⟨_, B, C₁, C₂, hB.isProbabilityMeasure, hB, hcont, hC₁, hasymp hB⟩

end GeneralTailAsymptotic

end Papers.arxiv_2209_13972
