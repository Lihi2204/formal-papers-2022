module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Katsuaki Morisawa, Takiko Sasaki, Hiroyuki
   Takamura, "The combined effect in one space dimension beyond the general theory for nonlinear
   wave equations", arXiv:2205.07198, https://arxiv.org/abs/2205.07198, DOI:
   https://doi.org/10.3934/cpaa.2023040. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_07198.WaveOperators
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Nonlinearity Regularity and Duhamel Partial-Derivative Calculus

Establishes regularity, differentiability, and Hölder/Lipschitz bounds for the power
nonlinearities `|x|^p` and `signedPow p x = |x|^{p - 2} x`, proves
coordinate partial-derivative formulas for the homogeneous d'Alembert operator `freeWave` and
retarded Duhamel operators `duhamelOp`, `duhamelDt`, and `duhamelDx`, and provides uniform-limit
spatial differentiation for Picard iterates.

## Main declarations

- `Papers.arxiv_2205_07198.signedPow`: odd signed power `|x|^{p - 2} x` for `p > 1`.
- `Papers.arxiv_2205_07198.abs_rpow_sub_abs_rpow_le`: mean-value Lipschitz estimate for `|z|^p`.
- `Papers.arxiv_2205_07198.rem_regularity_lt_two`: Remark `rem:regularity` Hölder bound for
  `1 < p < 2`.
- `Papers.arxiv_2205_07198.rem_regularity_ge_two`: mean-value bound for `signedPow p` (`p ≥ 2`).
- `Papers.arxiv_2205_07198.hasDerivAt_freeWave_t`, `hasDerivAt_freeWave_x`,
  `hasDerivAt_duhamelOp_t`, `hasDerivAt_duhamelOp_x`, `hasDerivAt_duhamelDt_t`,
  `hasDerivAt_duhamelDt_x`, `hasDerivAt_duhamelDx_x`, `hasDerivAt_duhamelDx_t`: partial
  derivatives of free-wave and Duhamel operators.
- `Papers.arxiv_2205_07198.hasDerivAt_of_tendsto_uniform`: spatial differentiability of uniform
  limits via the Fundamental Theorem of Calculus.

## Source correspondence

- Remark `rem:regularity` (lines 350–361) and Section 2 integral formulas (lines 320–388) in
  `MST_arXiv3.tex` (`arXiv:2205.07198v3`).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2205_07198

open MeasureTheory Set

public section

/-- Odd signed power equal to `x^{p - 1}` for `x ≥ 0` and `-(-x)^{p - 1}` for `x < 0`
(i.e. `|x|^{p - 2} x` for `x ≠ 0` and `0` at `x = 0`), representing the derivative of
`x ↦ p⁻¹ |x|^p` for `p > 1`. -/
noncomputable def signedPow (p x : ℝ) : ℝ :=
  if 0 ≤ x then x ^ (p - 1) else -((-x) ^ (p - 1))

theorem signedPow_def (p x : ℝ) :
    signedPow p x = if 0 ≤ x then x ^ (p - 1) else -((-x) ^ (p - 1)) := by
  unfold signedPow; rfl

@[simp]
theorem signedPow_apply (p x : ℝ) :
    signedPow p x = if 0 ≤ x then x ^ (p - 1) else -((-x) ^ (p - 1)) := by
  unfold signedPow; rfl

theorem signedPow_zero {p : ℝ} (hp : 1 < p) : signedPow p 0 = 0 := by
  simp [signedPow_apply, Real.zero_rpow (by linarith : p - 1 ≠ 0)]

theorem signedPow_of_nonneg {p x : ℝ} (hx : 0 ≤ x) : signedPow p x = x ^ (p - 1) := by
  simp [signedPow_apply, hx]

theorem signedPow_of_pos {p x : ℝ} (hx : 0 < x) : signedPow p x = x ^ (p - 1) :=
  signedPow_of_nonneg (le_of_lt hx)

theorem signedPow_of_neg {p x : ℝ} (hx : x < 0) : signedPow p x = -((-x) ^ (p - 1)) := by
  simp [signedPow_apply, not_le.mpr hx]

theorem signedPow_neg {p : ℝ} (hp : 1 < p) (x : ℝ) : signedPow p (-x) = -signedPow p x := by
  rcases lt_trichotomy x 0 with hneg | rfl | hpos
  · rw [signedPow_of_neg hneg, signedPow_of_pos (by linarith), neg_neg]
  · rw [neg_zero, signedPow_zero hp, neg_zero]
  · rw [signedPow_of_pos hpos, signedPow_of_neg (by linarith), neg_neg]

theorem abs_signedPow (p x : ℝ) :
    |signedPow p x| = |x| ^ (p - 1) := by
  rcases le_or_gt 0 x with hx | hx
  · rw [signedPow_of_nonneg hx, abs_of_nonneg hx,
      abs_of_nonneg (Real.rpow_nonneg hx _)]
  · rw [signedPow_of_neg hx, abs_neg, abs_of_neg hx,
      abs_of_nonneg (Real.rpow_nonneg (by linarith) _)]

/-- Continuity of `signedPow p` on `ℝ` for `p > 1`. -/
theorem continuous_signedPow {p : ℝ} (hp : 1 < p) : Continuous (signedPow p) := by
  rw [continuous_iff_continuousAt]
  intro x
  rcases lt_trichotomy x 0 with hneg | rfl | hpos
  · have hev : signedPow p =ᶠ[nhds x] fun z ↦ -((-z) ^ (p - 1)) := by
      filter_upwards [Iio_mem_nhds hneg] with z hz
      exact signedPow_of_neg hz
    refine ContinuousAt.congr ?_ hev.symm
    exact ((continuous_neg.continuousAt.rpow_const
      (Or.inl (by linarith : -x ≠ 0))).neg)
  · rw [Metric.continuousAt_iff]
    intro δ hδ
    have hp1 : 0 < p - 1 := by linarith
    refine ⟨min 1 (δ ^ (1 / (p - 1))), lt_min zero_lt_one (Real.rpow_pos_of_pos hδ _), ?_⟩
    intro z hz
    rw [Real.dist_eq, signedPow_zero hp, sub_zero, abs_signedPow]
    rw [Real.dist_eq, sub_zero, lt_min_iff] at hz
    calc |z| ^ (p - 1)
        < (δ ^ (1 / (p - 1))) ^ (p - 1) :=
          Real.rpow_lt_rpow (abs_nonneg z) hz.2 hp1
      _ = δ := by
          rw [← Real.rpow_mul (le_of_lt hδ), one_div_mul_cancel (ne_of_gt hp1), Real.rpow_one]
  · have hev : signedPow p =ᶠ[nhds x] fun z ↦ z ^ (p - 1) := by
      filter_upwards [Ioi_mem_nhds hpos] with z hz
      exact signedPow_of_pos hz
    refine ContinuousAt.congr ?_ hev.symm
    exact continuousAt_id.rpow_const (Or.inl (ne_of_gt hpos))

/-- Derivative of `z ↦ |z|^p` on `ℝ` for `p > 1` is `p * signedPow p z`. -/
theorem hasDerivAt_abs_rpow {p : ℝ} (hp : 1 < p) (x : ℝ) :
    HasDerivAt (fun z : ℝ ↦ |z| ^ p) (p * signedPow p x) x := by
  rcases lt_trichotomy x 0 with hneg | rfl | hpos
  · have hev : (fun z : ℝ ↦ |z| ^ p) =ᶠ[nhds x] fun z ↦ (-z) ^ p := by
      filter_upwards [Iio_mem_nhds hneg] with z hz
      rw [abs_of_neg hz]
    refine HasDerivAt.congr_of_eventuallyEq ?_ hev
    have h1 : HasDerivAt (fun z : ℝ ↦ (-z) ^ p) (p * (-x) ^ (p - 1) * (-1)) x := by
      simpa using (hasDerivAt_neg x).rpow_const (Or.inl (by linarith : -x ≠ 0))
    convert h1 using 1
    rw [signedPow_of_neg hneg]
    ring
  · rw [hasDerivAt_iff_tendsto_slope_zero]
    simp only [zero_add]
    have h_eq : (fun t : ℝ ↦ t⁻¹ • (|t| ^ p - |(0 : ℝ)| ^ p)) =
        (fun t : ℝ ↦ signedPow p t) := by
      ext t
      by_cases ht : t = 0
      · simp [ht, Real.zero_rpow (by linarith : p ≠ 0), Real.zero_rpow (by linarith : p - 1 ≠ 0)]
      · simp only [abs_zero, Real.zero_rpow (by linarith : p ≠ 0), sub_zero, smul_eq_mul]
        rcases lt_or_gt_of_ne ht with hlt | hgt
        · rw [abs_of_neg hlt, signedPow_of_neg hlt]
          have hpow : (-t) ^ p = (-t) * (-t) ^ (p - 1) := by
            have : p = 1 + (p - 1) := by ring
            conv_lhs => rw [this, Real.rpow_add (by linarith), Real.rpow_one]
          rw [hpow]
          field_simp [ht]
        · rw [abs_of_pos hgt, signedPow_of_pos hgt]
          have hpow : t ^ p = t * t ^ (p - 1) := by
            have : p = 1 + (p - 1) := by ring
            conv_lhs => rw [this, Real.rpow_add hgt, Real.rpow_one]
          rw [hpow]
          field_simp [ht]
    rw [h_eq, signedPow_zero hp, mul_zero]
    have htend := ((continuous_signedPow hp).continuousAt (x := 0)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := {(0 : ℝ)}ᶜ))
    rwa [signedPow_zero hp] at htend
  · have hev : (fun z : ℝ ↦ |z| ^ p) =ᶠ[nhds x] fun z ↦ z ^ p := by
      filter_upwards [Ioi_mem_nhds hpos] with z hz
      rw [abs_of_pos hz]
    refine HasDerivAt.congr_of_eventuallyEq ?_ hev
    have h1 : HasDerivAt (fun z : ℝ ↦ z ^ p) (p * x ^ (p - 1)) x := by
      simpa using (hasDerivAt_id x).rpow_const (Or.inl (ne_of_gt hpos))
    rwa [← signedPow_of_pos hpos] at h1

/-- Derivative of `signedPow p` on `ℝ` for `p ≥ 2` is `(p - 1) * |x|^(p - 2)`. -/
theorem hasDerivAt_signedPow {p : ℝ} (hp : 2 ≤ p) (x : ℝ) :
    HasDerivAt (signedPow p) ((p - 1) * |x| ^ (p - 2)) x := by
  have hp1 : 1 < p := by linarith
  rcases lt_trichotomy x 0 with hneg | rfl | hpos
  · have hev : signedPow p =ᶠ[nhds x] fun z ↦ -((-z) ^ (p - 1)) := by
      filter_upwards [Iio_mem_nhds hneg] with z hz
      exact signedPow_of_neg hz
    refine HasDerivAt.congr_of_eventuallyEq ?_ hev
    have h1 : HasDerivAt (fun z : ℝ ↦ (-z) ^ (p - 1))
        ((p - 1) * (-x) ^ (p - 1 - 1) * (-1)) x := by
      simpa using (hasDerivAt_neg x).rpow_const (Or.inl (by linarith : -x ≠ 0))
    have hexp : p - 1 - 1 = p - 2 := by ring
    convert h1.neg using 1
    rw [abs_of_neg hneg, hexp]
    ring
  · by_cases hp2 : p = 2
    · subst hp2
      have hev : signedPow 2 = id := by
        ext z
        rcases lt_trichotomy z 0 with hlt | rfl | hgt
        · rw [signedPow_of_neg hlt]; norm_num
        · rw [signedPow_zero (by norm_num : (1 : ℝ) < 2), id_eq]
        · rw [signedPow_of_pos hgt]; norm_num
      rw [hev]
      convert hasDerivAt_id (0 : ℝ) using 1
      norm_num
    · have hp_gt : 2 < p := lt_of_le_of_ne hp (Ne.symm hp2)
      rw [hasDerivAt_iff_tendsto_slope_zero]
      simp only [zero_add]
      have h_eq : (fun t : ℝ ↦ t⁻¹ • (signedPow p t - signedPow p 0)) =
          (fun t : ℝ ↦ |t| ^ (p - 2)) := by
        ext t
        by_cases ht : t = 0
        · simp [ht, Real.zero_rpow (by linarith : p - 2 ≠ 0)]
        · simp only [signedPow_zero hp1, sub_zero, smul_eq_mul]
          rcases lt_or_gt_of_ne ht with hlt | hgt
          · rw [signedPow_of_neg hlt, abs_of_neg hlt]
            have hpow : (-t) ^ (p - 1) = (-t) * (-t) ^ (p - 2) := by
              have : p - 1 = 1 + (p - 2) := by ring
              conv_lhs => rw [this, Real.rpow_add (by linarith), Real.rpow_one]
            rw [hpow]
            field_simp [ht]
          · rw [signedPow_of_pos hgt, abs_of_pos hgt]
            have hpow : t ^ (p - 1) = t * t ^ (p - 2) := by
              have : p - 1 = 1 + (p - 2) := by ring
              conv_lhs => rw [this, Real.rpow_add hgt, Real.rpow_one]
            rw [hpow]
            field_simp [ht]
      rw [h_eq, abs_zero, Real.zero_rpow (by linarith : p - 2 ≠ 0), mul_zero]
      have hcont : Continuous (fun t : ℝ ↦ |t| ^ (p - 2)) :=
        continuous_abs.rpow_const fun _ ↦ Or.inr (by linarith)
      simpa [Real.zero_rpow (by linarith : p - 2 ≠ 0)] using
        (hcont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  · have hev : signedPow p =ᶠ[nhds x] fun z ↦ z ^ (p - 1) := by
      filter_upwards [Ioi_mem_nhds hpos] with z hz
      exact signedPow_of_pos hz
    refine HasDerivAt.congr_of_eventuallyEq ?_ hev
    have h1 : HasDerivAt (fun z : ℝ ↦ z ^ (p - 1)) ((p - 1) * x ^ (p - 1 - 1)) x := by
      simpa using (hasDerivAt_id x).rpow_const (Or.inl (ne_of_gt hpos))
    have hexp : p - 1 - 1 = p - 2 := by ring
    convert h1 using 1
    rw [abs_of_pos hpos, hexp]

private lemma abs_le_max_abs_of_mem_uIcc {a b x : ℝ} (hx : x ∈ uIcc a b) :
    |x| ≤ max |a| |b| := by
  rcases le_total a b with hab | hba
  · rw [uIcc_of_le hab] at hx
    rw [abs_le]
    exact ⟨by linarith [neg_abs_le a, le_max_left |a| |b|, hx.1],
      by linarith [le_abs_self b, le_max_right |a| |b|, hx.2]⟩
  · rw [uIcc_of_ge hba] at hx
    rw [abs_le]
    exact ⟨by linarith [neg_abs_le b, le_max_right |a| |b|, hx.1],
      by linarith [le_abs_self a, le_max_left |a| |b|, hx.2]⟩

/-- Mean-value Lipschitz estimate for `z ↦ |z|^p` (`p > 1`):
`||a|^p - |b|^p| ≤ p * (|a|^{p - 1} + |b|^{p - 1}) * |a - b|`. -/
theorem abs_rpow_sub_abs_rpow_le {p : ℝ} (hp : 1 < p) (a b : ℝ) :
    abs (|a| ^ p - |b| ^ p) ≤ p * (|a| ^ (p - 1) + |b| ^ (p - 1)) * |a - b| := by
  have hbound : ∀ x ∈ uIcc a b, ‖p * signedPow p x‖ ≤ p * (|a| ^ (p - 1) + |b| ^ (p - 1)) := by
    intro x hx
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by linarith), abs_signedPow]
    have hx_le : |x| ≤ max |a| |b| := abs_le_max_abs_of_mem_uIcc hx
    have hp1 : 0 ≤ p - 1 := by linarith
    have h1 : |x| ^ (p - 1) ≤ (max |a| |b|) ^ (p - 1) :=
      Real.rpow_le_rpow (abs_nonneg x) hx_le hp1
    have h2 : (max |a| |b|) ^ (p - 1) ≤ |a| ^ (p - 1) + |b| ^ (p - 1) := by
      rcases le_total |a| |b| with hle | hge
      · rw [max_eq_right hle]
        linarith [Real.rpow_nonneg (abs_nonneg a) (p - 1)]
      · rw [max_eq_left hge]
        linarith [Real.rpow_nonneg (abs_nonneg b) (p - 1)]
    exact mul_le_mul_of_nonneg_left (le_trans h1 h2) (by linarith)
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun z : ℝ ↦ |z| ^ p) (f' := fun z ↦ p * signedPow p z)
    (fun x _ ↦ (hasDerivAt_abs_rpow hp x).hasDerivWithinAt) hbound (convex_uIcc a b)
    (right_mem_uIcc) (left_mem_uIcc)
  simpa only [Real.norm_eq_abs] using hmvt

/-- Subadditivity of `x ↦ x^α` for `0 < α ≤ 1` and `x, y ≥ 0`: `(x + y)^α ≤ x^α + y^α`. -/
private lemma rpow_add_le_add_rpow {α x y : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hx : 0 ≤ x) (hy : 0 ≤ y) : (x + y) ^ α ≤ x ^ α + y ^ α := by
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · simp [Real.zero_rpow (ne_of_gt hα0)]
  rcases eq_or_lt_of_le hy with rfl | hy_pos
  · simp [Real.zero_rpow (ne_of_gt hα0)]
  have hs_pos : 0 < x + y := by linarith
  have h1 : x / (x + y) ≤ (x / (x + y)) ^ α :=
    Real.self_le_rpow_of_le_one (div_nonneg hx (le_of_lt hs_pos))
      ((div_le_one hs_pos).mpr (by linarith)) hα1
  have h2 : y / (x + y) ≤ (y / (x + y)) ^ α :=
    Real.self_le_rpow_of_le_one (div_nonneg hy (le_of_lt hs_pos))
      ((div_le_one hs_pos).mpr (by linarith)) hα1
  rw [Real.div_rpow hx (le_of_lt hs_pos)] at h1
  rw [Real.div_rpow hy (le_of_lt hs_pos)] at h2
  have hsum : (x + y) / (x + y) ≤ (x ^ α + y ^ α) / (x + y) ^ α := by
    calc (x + y) / (x + y) = x / (x + y) + y / (x + y) := add_div x y (x + y)
      _ ≤ x ^ α / (x + y) ^ α + y ^ α / (x + y) ^ α := add_le_add h1 h2
      _ = (x ^ α + y ^ α) / (x + y) ^ α := (add_div _ _ _).symm
  rw [div_self (ne_of_gt hs_pos), one_le_div (Real.rpow_pos_of_pos hs_pos α)] at hsum
  exact hsum

/-- **Remark `rem:regularity`** (line 355 in `arXiv:2205.07198v3`): Hölder continuity of
`a ↦ |a|^{p - 2} a` for `1 < p < 2`:
`||a|^{p - 2} a - |b|^{p - 2} b| ≤ 2 |a - b|^{p - 1}`. -/
theorem rem_regularity_lt_two {p : ℝ} (hp1 : 1 < p) (hp2 : p < 2) (a b : ℝ) :
    |signedPow p a - signedPow p b| ≤ 2 * |a - b| ^ (p - 1) := by
  have hα0 : 0 < p - 1 := by linarith
  have hα1 : p - 1 ≤ 1 := by linarith
  have hnonneg : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → |x ^ (p - 1) - y ^ (p - 1)| ≤ |x - y| ^ (p - 1) := by
    intro x y hx hy
    rcases le_total x y with hxy | hyx
    · rw [abs_of_nonpos (sub_nonpos.mpr (Real.rpow_le_rpow hx hxy (le_of_lt hα0))),
        abs_of_nonpos (sub_nonpos.mpr hxy), neg_sub, neg_sub]
      have hsub := rpow_add_le_add_rpow hα0 hα1 hx (sub_nonneg.mpr hxy)
      rw [add_sub_cancel] at hsub
      linarith
    · rw [abs_of_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow hy hyx (le_of_lt hα0))),
        abs_of_nonneg (sub_nonneg.mpr hyx)]
      have hsub := rpow_add_le_add_rpow hα0 hα1 hy (sub_nonneg.mpr hyx)
      rw [add_sub_cancel] at hsub
      linarith
  rcases lt_or_ge a 0 with ha | ha <;> rcases lt_or_ge b 0 with hb | hb
  · rw [signedPow_of_neg ha, signedPow_of_neg hb]
    have hab_eq : |(-a) - (-b)| = |a - b| := by
      have : (-a) - (-b) = -(a - b) := by ring
      rw [this, abs_neg]
    calc |-((-a) ^ (p - 1)) - -((-b) ^ (p - 1))|
        = |(-a) ^ (p - 1) - (-b) ^ (p - 1)| := by
            have : -((-a) ^ (p - 1)) - -((-b) ^ (p - 1)) =
              -((-a) ^ (p - 1) - (-b) ^ (p - 1)) := by ring
            rw [this, abs_neg]
      _ ≤ |(-a) - (-b)| ^ (p - 1) := hnonneg (-a) (-b) (by linarith) (by linarith)
      _ = |a - b| ^ (p - 1) := by rw [hab_eq]
      _ ≤ 2 * |a - b| ^ (p - 1) := by linarith [Real.rpow_nonneg (abs_nonneg (a - b)) (p - 1)]
  · rw [signedPow_of_neg ha, signedPow_of_nonneg hb]
    have hab : (-a) + b = |a - b| := by
      rw [abs_of_nonpos (by linarith)]; ring
    have hneg_abs : |-((-a) ^ (p - 1)) - b ^ (p - 1)| = (-a) ^ (p - 1) + b ^ (p - 1) := by
      have hsum_nn : 0 ≤ (-a) ^ (p - 1) + b ^ (p - 1) :=
        add_nonneg (Real.rpow_nonneg (by linarith) _) (Real.rpow_nonneg hb _)
      have : -((-a) ^ (p - 1)) - b ^ (p - 1) = -((-a) ^ (p - 1) + b ^ (p - 1)) := by ring
      rw [this, abs_neg, abs_of_nonneg hsum_nn]
    rw [hneg_abs]
    calc (-a) ^ (p - 1) + b ^ (p - 1)
        ≤ |a - b| ^ (p - 1) + |a - b| ^ (p - 1) :=
          add_le_add
            (Real.rpow_le_rpow (by linarith) (by rw [← hab]; linarith) (le_of_lt hα0))
            (Real.rpow_le_rpow hb (by rw [← hab]; linarith) (le_of_lt hα0))
      _ = 2 * |a - b| ^ (p - 1) := by ring
  · rw [signedPow_of_nonneg ha, signedPow_of_neg hb, sub_neg_eq_add]
    have hab : a + (-b) = |a - b| := by
      rw [abs_of_nonneg (by linarith)]; ring
    rw [abs_of_nonneg (add_nonneg (Real.rpow_nonneg ha _)
      (Real.rpow_nonneg (by linarith : 0 ≤ -b) _))]
    calc a ^ (p - 1) + (-b) ^ (p - 1)
        ≤ |a - b| ^ (p - 1) + |a - b| ^ (p - 1) :=
          add_le_add
            (Real.rpow_le_rpow ha (by rw [← hab]; linarith) (le_of_lt hα0))
            (Real.rpow_le_rpow (by linarith) (by rw [← hab]; linarith) (le_of_lt hα0))
      _ = 2 * |a - b| ^ (p - 1) := by ring
  · rw [signedPow_of_nonneg ha, signedPow_of_nonneg hb]
    calc |a ^ (p - 1) - b ^ (p - 1)|
        ≤ |a - b| ^ (p - 1) := hnonneg a b ha hb
      _ ≤ 2 * |a - b| ^ (p - 1) := by linarith [Real.rpow_nonneg (abs_nonneg (a - b)) (p - 1)]

/-- Mean-value Lipschitz estimate for `a ↦ |a|^{p - 2} a` when `p ≥ 2` (unnumbered Section 3
estimate at `MST_arXiv3.tex:904–916`, `arXiv:2205.07198v3`):
`||a|^{p - 2} a - |b|^{p - 2} b| ≤ (p - 1) * 2^{p - 2} * (|a|^{p - 2} + |b|^{p - 2}) * |a - b|`. -/
theorem rem_regularity_ge_two {p : ℝ} (hp : 2 ≤ p) (a b : ℝ) :
    |signedPow p a - signedPow p b| ≤
      (p - 1) * (2 : ℝ) ^ (p - 2) * (|a| ^ (p - 2) + |b| ^ (p - 2)) * |a - b| := by
  have hp2 : 0 ≤ p - 2 := by linarith
  have h2pow : 1 ≤ (2 : ℝ) ^ (p - 2) := Real.one_le_rpow (by norm_num) hp2
  have hbound : ∀ x ∈ uIcc a b,
      ‖(p - 1) * |x| ^ (p - 2)‖ ≤
        (p - 1) * (2 : ℝ) ^ (p - 2) * (|a| ^ (p - 2) + |b| ^ (p - 2)) := by
    intro x hx
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by linarith),
      abs_of_nonneg (Real.rpow_nonneg (abs_nonneg x) _)]
    have hx_le : |x| ≤ max |a| |b| := abs_le_max_abs_of_mem_uIcc hx
    have h1 : |x| ^ (p - 2) ≤ (max |a| |b|) ^ (p - 2) :=
      Real.rpow_le_rpow (abs_nonneg x) hx_le hp2
    have h2 : (max |a| |b|) ^ (p - 2) ≤ (2 : ℝ) ^ (p - 2) * (|a| ^ (p - 2) + |b| ^ (p - 2)) := by
      rcases le_total |a| |b| with hle | hge
      · rw [max_eq_right hle]
        nlinarith [Real.rpow_nonneg (abs_nonneg a) (p - 2), Real.rpow_nonneg (abs_nonneg b) (p - 2)]
      · rw [max_eq_left hge]
        nlinarith [Real.rpow_nonneg (abs_nonneg a) (p - 2), Real.rpow_nonneg (abs_nonneg b) (p - 2)]
    calc (p - 1) * |x| ^ (p - 2)
        ≤ (p - 1) * ((2 : ℝ) ^ (p - 2) * (|a| ^ (p - 2) + |b| ^ (p - 2))) :=
          mul_le_mul_of_nonneg_left (le_trans h1 h2) (by linarith)
      _ = (p - 1) * (2 : ℝ) ^ (p - 2) * (|a| ^ (p - 2) + |b| ^ (p - 2)) := by ring
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := signedPow p) (f' := fun z ↦ (p - 1) * |z| ^ (p - 2))
    (fun x _ ↦ (hasDerivAt_signedPow hp x).hasDerivWithinAt) hbound (convex_uIcc a b)
    (right_mem_uIcc) (left_mem_uIcc)
  simpa only [Real.norm_eq_abs] using hmvt

/-! ### Partial Derivatives of `freeWave` and `duhamelOp` -/

private lemma hasDerivAt_of_contDiff_two {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (z : ℝ) :
    HasDerivAt f (deriv f z) z ∧ HasDerivAt (deriv f) (deriv (deriv f) z) z := by
  have hd1 : Differentiable ℝ f := hf.differentiable two_ne_zero
  have hf1 : ContDiff ℝ 1 (deriv f) := (contDiff_succ_iff_deriv.mp hf).2.2
  exact ⟨(hd1 z).hasDerivAt, (hf1.differentiable one_ne_zero z).hasDerivAt⟩

private lemma hasDerivAt_of_contDiff_one {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) (z : ℝ) :
    HasDerivAt g (deriv g z) z :=
  (hg.differentiable one_ne_zero z).hasDerivAt

private lemma hasDerivAt_comb_t {A A' B B' : ℝ → ℝ} (s1 s2 : ℝ)
    (hA : ∀ z, HasDerivAt A (A' z) z) (hB : ∀ z, HasDerivAt B (B' z) z) (x t : ℝ) :
    HasDerivAt (fun r ↦ (1 / 2 : ℝ) * (A (x + r) + s1 * A (x - r) + B (x + r) + s2 * B (x - r)))
      ((1 / 2 : ℝ) * (A' (x + t) - s1 * A' (x - t) + B' (x + t) - s2 * B' (x - t))) t := by
  have hAp := (hA (x + t)).comp t ((hasDerivAt_id t).const_add x)
  have hAm := ((hA (x - t)).comp t ((hasDerivAt_id t).const_sub x)).const_mul s1
  have hBp := (hB (x + t)).comp t ((hasDerivAt_id t).const_add x)
  have hBm := ((hB (x - t)).comp t ((hasDerivAt_id t).const_sub x)).const_mul s2
  convert (((hAp.add hAm).add hBp).add hBm).const_mul (1 / 2 : ℝ) using 1
  · ext r; simp
  · ring

private lemma hasDerivAt_comb_x {A A' B B' : ℝ → ℝ} (s1 s2 : ℝ)
    (hA : ∀ z, HasDerivAt A (A' z) z) (hB : ∀ z, HasDerivAt B (B' z) z) (x t : ℝ) :
    HasDerivAt (fun y ↦ (1 / 2 : ℝ) * (A (y + t) + s1 * A (y - t) + B (y + t) + s2 * B (y - t)))
      ((1 / 2 : ℝ) * (A' (x + t) + s1 * A' (x - t) + B' (x + t) + s2 * B' (x - t))) x := by
  have hAp := (hA (x + t)).comp x ((hasDerivAt_id x).add_const t)
  have hAm := ((hA (x - t)).comp x ((hasDerivAt_id x).sub_const t)).const_mul s1
  have hBp := (hB (x + t)).comp x ((hasDerivAt_id x).add_const t)
  have hBm := ((hB (x - t)).comp x ((hasDerivAt_id x).sub_const t)).const_mul s2
  convert (((hAp.add hAm).add hBp).add hBm).const_mul (1 / 2 : ℝ) using 1
  · ext y; simp
  · ring

private lemma freeWave_eq_comb {f g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) (x t : ℝ) :
    freeWave f g x t =
      (1 / 2 : ℝ) * (f (x + t) + 1 * f (x - t) +
        (∫ y in (0 : ℝ)..(x + t), g y) + (-1) * (∫ y in (0 : ℝ)..(x - t), g y)) := by
  have hint : (∫ y in (x - t)..(x + t), g y) =
      (∫ y in (0 : ℝ)..(x + t), g y) - (∫ y in (0 : ℝ)..(x - t), g y) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hg.continuous.intervalIntegrable 0 (x - t))
      (hg.continuous.intervalIntegrable (x - t) (x + t)), add_sub_cancel_left]
  rw [freeWave_apply, hint]
  ring

private lemma hasDerivAt_int_g {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) (z : ℝ) :
    HasDerivAt (fun u ↦ ∫ y in (0 : ℝ)..u, g y) (g z) z :=
  intervalIntegral.integral_hasDerivAt_right
    (hg.continuous.intervalIntegrable 0 z)
    (hg.continuous.stronglyMeasurableAtFilter _ _) hg.continuous.continuousAt

theorem hasDerivAt_freeWave_t {f g : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 1 g)
    (x t : ℝ) : HasDerivAt (fun s ↦ freeWave f g x s) (freeWaveDt f g x t) t := by
  have h := hasDerivAt_comb_t 1 (-1) (fun z ↦ (hasDerivAt_of_contDiff_two hf z).1)
    (hasDerivAt_int_g hg) x t
  convert h using 1
  · ext s; exact freeWave_eq_comb hg x s
  · rw [freeWaveDt_apply]; ring

theorem hasDerivAt_freeWave_x {f g : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 1 g)
    (x t : ℝ) : HasDerivAt (fun y ↦ freeWave f g y t) (freeWaveDx f g x t) x := by
  have h := hasDerivAt_comb_x 1 (-1) (fun z ↦ (hasDerivAt_of_contDiff_two hf z).1)
    (hasDerivAt_int_g hg) x t
  convert h using 1
  · ext y; exact freeWave_eq_comb hg y t
  · rw [freeWaveDx_apply]; ring

theorem hasDerivAt_freeWaveDt_t {f g : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 1 g)
    (x t : ℝ) : HasDerivAt (fun s ↦ freeWaveDt f g x s) (freeWaveDtt f g x t) t := by
  have h := hasDerivAt_comb_t (-1) 1 (fun z ↦ (hasDerivAt_of_contDiff_two hf z).2)
    (hasDerivAt_of_contDiff_one hg) x t
  convert h using 1
  · ext s; rw [freeWaveDt_apply]; ring
  · rw [freeWaveDtt_apply]; ring

theorem hasDerivAt_freeWaveDt_x {f g : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 1 g)
    (x t : ℝ) : HasDerivAt (fun y ↦ freeWaveDt f g y t) (freeWaveDtx f g x t) x := by
  have h := hasDerivAt_comb_x (-1) 1 (fun z ↦ (hasDerivAt_of_contDiff_two hf z).2)
    (hasDerivAt_of_contDiff_one hg) x t
  convert h using 1
  · ext y; rw [freeWaveDt_apply]; ring
  · rw [freeWaveDtx_apply]; ring

theorem hasDerivAt_freeWaveDx_x {f g : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 1 g)
    (x t : ℝ) : HasDerivAt (fun y ↦ freeWaveDx f g y t) (freeWaveDtt f g x t) x := by
  have h := hasDerivAt_comb_x 1 (-1) (fun z ↦ (hasDerivAt_of_contDiff_two hf z).2)
    (hasDerivAt_of_contDiff_one hg) x t
  convert h using 1
  · ext y; rw [freeWaveDx_apply]; ring
  · rw [freeWaveDtt_apply]; ring

theorem hasDerivAt_freeWaveDx_t {f g : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 1 g)
    (x t : ℝ) : HasDerivAt (fun s ↦ freeWaveDx f g x s) (freeWaveDtx f g x t) t := by
  have h := hasDerivAt_comb_t 1 (-1) (fun z ↦ (hasDerivAt_of_contDiff_two hf z).2)
    (hasDerivAt_of_contDiff_one hg) x t
  convert h using 1
  · ext s; rw [freeWaveDx_apply]; ring
  · rw [freeWaveDtx_apply]; ring

private lemma hasDerivAt_parametric_intervalIntegral {F F' : ℝ → ℝ → ℝ} {t₀ a b : ℝ}
    (hF_cont : Continuous fun p : ℝ × ℝ ↦ F p.1 p.2)
    (hF'_cont : Continuous fun p : ℝ × ℝ ↦ F' p.1 p.2)
    (hderiv : ∀ t s, HasDerivAt (fun r ↦ F r s) (F' t s) t) :
    HasDerivAt (fun t ↦ ∫ s in a..b, F t s) (∫ s in a..b, F' t₀ s) t₀ := by
  have hK : IsCompact (Icc (t₀ - 1) (t₀ + 1) ×ˢ uIcc a b) :=
    isCompact_Icc.prod isCompact_uIcc
  have hne : (Icc (t₀ - 1) (t₀ + 1) ×ˢ uIcc a b).Nonempty :=
    ⟨(t₀, a), ⟨by linarith, by linarith⟩, left_mem_uIcc⟩
  obtain ⟨⟨tm, sm⟩, _, hmax⟩ := hK.exists_isMaxOn hne (hF'_cont.norm.continuousOn)
  set C : ℝ := ‖F' tm sm‖
  have hdom : ∀ᵐ s ∂volume.restrict (uIoc a b), ∀ t ∈ Icc (t₀ - 1) (t₀ + 1), ‖F' t s‖ ≤ C := by
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with s hs t ht
    exact hmax (a := (t, s)) ⟨ht, Ioc_subset_Icc_self (a := min a b) (b := max a b) hs⟩
  have hbound_int : IntegrableOn (fun _ : ℝ ↦ C) (uIoc a b) volume :=
    integrableOn_const (hs := measure_Ioc_lt_top.ne)
  have h1 := hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F')
    (bound := fun _ ↦ C) (μ := volume.restrict (uIoc a b)) (x₀ := t₀)
    (Icc_mem_nhds (by linarith : t₀ - 1 < t₀) (by linarith : t₀ < t₀ + 1))
    (Filter.Eventually.of_forall fun t ↦
      (hF_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    ((hF_cont.comp (continuous_const.prodMk continuous_id)).integrableOn_Ioc)
    (hF'_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    hdom hbound_int (Filter.Eventually.of_forall fun s t _ ↦ hderiv t s)
  rcases le_total a b with hab | hba
  · simp only [intervalIntegral.integral_of_le hab]
    rw [uIoc_of_le hab] at h1
    exact h1.2
  · simp only [intervalIntegral.integral_of_ge hba]
    rw [uIoc_of_ge hba] at h1
    exact h1.2.neg

private lemma hasDerivAt_tail_integral {F : ℝ → ℝ → ℝ} {t₀ : ℝ}
    (hF_cont : Continuous fun p : ℝ × ℝ ↦ F p.1 p.2) :
    HasDerivAt (fun t ↦ ∫ s in t₀..t, F t s) (F t₀ t₀) t₀ := by
  have heq : (fun t ↦ ∫ s in t₀..t, F t s) =
      fun t ↦ (∫ s in t₀..t, (F t s - F t₀ t₀)) + (t - t₀) * F t₀ t₀ := by
    ext t
    rw [intervalIntegral.integral_sub (f := fun s ↦ F t s) (g := fun _ ↦ F t₀ t₀)
      ((hF_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable t₀ t)
      intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul, sub_add_cancel]
  rw [heq]
  have hlin : HasDerivAt (fun t : ℝ ↦ (t - t₀) * F t₀ t₀) (F t₀ t₀) t₀ := by
    simpa using ((hasDerivAt_id t₀).sub_const t₀).mul_const (F t₀ t₀)
  have hrem : HasDerivAt (fun t ↦ ∫ s in t₀..t, (F t s - F t₀ t₀)) 0 t₀ := by
    rw [hasDerivAt_iff_tendsto_slope, Metric.tendsto_nhds]
    intro ε hε
    have hcont0 : ContinuousAt (fun p : ℝ × ℝ ↦ F p.1 p.2) (t₀, t₀) := hF_cont.continuousAt
    rw [Metric.continuousAt_iff] at hcont0
    obtain ⟨δ, hδ, hδ_bound⟩ := hcont0 (ε / 2) (half_pos hε)
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
    refine ⟨δ, hδ, fun t ht ht0 ↦ ?_⟩
    have ht_ne : t - t₀ ≠ 0 := sub_ne_zero.mpr ht0
    simp only [slope, vsub_eq_sub, intervalIntegral.integral_same, sub_zero, smul_eq_mul,
      Real.dist_eq, abs_mul, abs_inv]
    have hbound : ∀ s ∈ uIoc t₀ t, ‖F t s - F t₀ t₀‖ ≤ ε / 2 := by
      intro s hs
      have hs_dist : dist s t₀ < δ := by
        rw [Real.dist_eq]
        rcases le_total t₀ t with hle | hge
        · rw [uIoc_of_le hle] at hs
          calc |s - t₀| = s - t₀ := abs_of_pos (sub_pos.mpr hs.1)
            _ ≤ t - t₀ := by linarith [hs.2]
            _ ≤ |t - t₀| := le_abs_self _
            _ < δ := by simpa [Real.dist_eq] using ht
        · rw [uIoc_of_ge hge] at hs
          calc |s - t₀| = |t₀ - s| := abs_sub_comm s t₀
            _ = t₀ - s := abs_of_nonneg (sub_nonneg.mpr hs.2)
            _ ≤ t₀ - t := by linarith [hs.1]
            _ = |t - t₀| := by rw [abs_sub_comm t t₀, abs_of_nonneg (sub_nonneg.mpr hge)]
            _ < δ := by simpa [Real.dist_eq] using ht
      have hp_dist : dist (t, s) (t₀, t₀) < δ := max_lt ht hs_dist
      exact le_of_lt (by simpa [Real.dist_eq] using hδ_bound hp_dist)
    have hint := intervalIntegral.norm_integral_le_of_norm_le_const (C := ε / 2) hbound
    rw [Real.norm_eq_abs] at hint
    calc |t - t₀|⁻¹ * |∫ s in t₀..t, (F t s - F t₀ t₀)|
        ≤ |t - t₀|⁻¹ * (ε / 2 * |t - t₀|) :=
          mul_le_mul_of_nonneg_left hint (inv_nonneg.mpr (abs_nonneg _))
      _ = ε / 2 := by field_simp [abs_ne_zero.mpr ht_ne]
      _ < ε := half_lt_self hε
  convert hrem.add hlin using 1
  exact (zero_add _).symm

private lemma hasDerivAt_variable_upper_integral {F F' : ℝ → ℝ → ℝ} {t₀ : ℝ}
    (hF_cont : Continuous fun p : ℝ × ℝ ↦ F p.1 p.2)
    (hF'_cont : Continuous fun p : ℝ × ℝ ↦ F' p.1 p.2)
    (hderiv : ∀ t s, HasDerivAt (fun r ↦ F r s) (F' t s) t) :
    HasDerivAt (fun t ↦ ∫ s in (0 : ℝ)..t, F t s)
      ((∫ s in (0 : ℝ)..t₀, F' t₀ s) + F t₀ t₀) t₀ := by
  have heq : (fun t ↦ ∫ s in (0 : ℝ)..t, F t s) =
      fun t ↦ (∫ s in (0 : ℝ)..t₀, F t s) + ∫ s in t₀..t, F t s := by
    ext t
    exact (intervalIntegral.integral_add_adjacent_intervals
      ((hF_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 t₀)
      ((hF_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable t₀ t)).symm
  rw [heq]
  exact (hasDerivAt_parametric_intervalIntegral hF_cont hF'_cont hderiv).add
    (hasDerivAt_tail_integral hF_cont)

private lemma continuous_inner_duhamel {v : ℝ × ℝ → ℝ} (hv : Continuous v)
    {a b : ℝ × ℝ → ℝ} (ha : Continuous a) (hb : Continuous b) :
    Continuous fun p : ℝ × ℝ ↦ ∫ y in (a p)..(b p), v (y, p.2) := by
  have hchange : ∀ p : ℝ × ℝ, (∫ y in (a p)..(b p), v (y, p.2)) =
      (b p - a p) * ∫ τ in (0 : ℝ)..1, v (a p + τ * (b p - a p), p.2) := by
    intro p
    by_cases hdiff : b p - a p = 0
    · have hab : a p = b p := by linarith
      simp [hab]
    · have h2 := intervalIntegral.integral_comp_mul_right (fun y ↦ v (a p + y, p.2)) hdiff
        (a := 0) (b := 1)
      simp only [zero_mul, one_mul, smul_eq_mul] at h2
      have h3 := intervalIntegral.integral_comp_add_left (fun y ↦ v (y, p.2)) (a p)
        (a := 0) (b := b p - a p)
      simp only [add_zero, add_sub_cancel] at h3
      rw [← h3, h2]; field_simp [hdiff]
  simp_rw [hchange]
  refine (hb.sub ha).mul ?_
  have hcomp : Continuous fun q : (ℝ × ℝ) × ℝ ↦
      v (a q.1 + q.2 * (b q.1 - a q.1), q.1.2) :=
    hv.comp (Continuous.prodMk
      ((ha.comp continuous_fst).add
        (continuous_snd.mul ((hb.comp continuous_fst).sub (ha.comp continuous_fst))))
      (continuous_snd.comp continuous_fst))
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun p τ ↦ v (a p + τ * (b p - a p), p.2)) hcomp 0 1

private lemma hasDerivAt_inner_duhamel_x {v : ℝ × ℝ → ℝ} (hv : Continuous v) (x t s : ℝ) :
    HasDerivAt (fun y ↦ ∫ z in (y - t + s)..(y + t - s), v (z, s))
      (v (x + t - s, s) - v (x - t + s, s)) x := by
  have hvs : Continuous fun z : ℝ ↦ v (z, s) := hv.comp (continuous_id.prodMk continuous_const)
  have hplus := (intervalIntegral.integral_hasDerivAt_right
    (hvs.intervalIntegrable 0 (x + t - s))
    (hvs.stronglyMeasurableAtFilter _ _) hvs.continuousAt).comp x
    (((hasDerivAt_id x).add_const t).sub_const s)
  have hminus := (intervalIntegral.integral_hasDerivAt_right
    (hvs.intervalIntegrable 0 (x - t + s))
    (hvs.stronglyMeasurableAtFilter _ _) hvs.continuousAt).comp x
    (((hasDerivAt_id x).sub_const t).add_const s)
  have hint_eq : (fun y ↦ ∫ z in (y - t + s)..(y + t - s), v (z, s)) =
      fun y ↦ (∫ z in (0 : ℝ)..(y + t - s), v (z, s)) -
        (∫ z in (0 : ℝ)..(y - t + s), v (z, s)) := by
    ext y
    rw [← intervalIntegral.integral_add_adjacent_intervals (f := fun z ↦ v (z, s))
      (hvs.intervalIntegrable 0 (y - t + s))
      (hvs.intervalIntegrable (y - t + s) (y + t - s)), add_sub_cancel_left]
  rw [hint_eq]
  exact (hplus.sub hminus).congr_deriv (by ring)

private lemma hasDerivAt_inner_duhamel_t {v : ℝ × ℝ → ℝ} (hv : Continuous v) (x t s : ℝ) :
    HasDerivAt (fun r ↦ ∫ z in (x - r + s)..(x + r - s), v (z, s))
      (v (x + t - s, s) + v (x - t + s, s)) t := by
  have hvs : Continuous fun z : ℝ ↦ v (z, s) := hv.comp (continuous_id.prodMk continuous_const)
  have hplus := (intervalIntegral.integral_hasDerivAt_right
    (hvs.intervalIntegrable 0 (x + t - s))
    (hvs.stronglyMeasurableAtFilter _ _) hvs.continuousAt).comp t
    (((hasDerivAt_id t).const_add x).sub_const s)
  have hminus := (intervalIntegral.integral_hasDerivAt_right
    (hvs.intervalIntegrable 0 (x - t + s))
    (hvs.stronglyMeasurableAtFilter _ _) hvs.continuousAt).comp t
    (((hasDerivAt_id t).const_sub x).add_const s)
  have hint_eq : (fun r ↦ ∫ z in (x - r + s)..(x + r - s), v (z, s)) =
      fun r ↦ (∫ z in (0 : ℝ)..(x + r - s), v (z, s)) -
        (∫ z in (0 : ℝ)..(x - r + s), v (z, s)) := by
    ext r
    rw [← intervalIntegral.integral_add_adjacent_intervals (f := fun z ↦ v (z, s))
      (hvs.intervalIntegrable 0 (x - r + s))
      (hvs.intervalIntegrable (x - r + s) (x + r - s)), add_sub_cancel_left]
  rw [hint_eq]
  exact (hplus.sub hminus).congr_deriv (by ring)

theorem hasDerivAt_duhamelOp_x {v : ℝ × ℝ → ℝ} (hv : Continuous v) (x₀ t : ℝ) :
    HasDerivAt (fun x ↦ duhamelOp v x t) (duhamelDx v x₀ t) x₀ := by
  have hF_cont := continuous_inner_duhamel hv
    ((continuous_fst.sub (continuous_const (y := t))).add continuous_snd)
    ((continuous_fst.add (continuous_const (y := t))).sub continuous_snd)
  have hF'_cont : Continuous fun p : ℝ × ℝ ↦ v (p.1 + t - p.2, p.2) - v (p.1 - t + p.2, p.2) :=
    (hv.comp (((continuous_fst.add continuous_const).sub continuous_snd).prodMk continuous_snd)).sub
      (hv.comp (((continuous_fst.sub continuous_const).add continuous_snd).prodMk continuous_snd))
  have h1 := hasDerivAt_parametric_intervalIntegral hF_cont hF'_cont
    (fun x s ↦ hasDerivAt_inner_duhamel_x hv x t s) (t₀ := x₀) (a := 0) (b := t)
  convert h1.const_mul (1 / 2 : ℝ) using 1
  · ext x; exact duhamelOp_apply v x t
  · rw [duhamelDx_apply]

theorem hasDerivAt_duhamelOp_t {v : ℝ × ℝ → ℝ} (hv : Continuous v) (x t₀ : ℝ) :
    HasDerivAt (fun t ↦ duhamelOp v x t) (duhamelDt v x t₀) t₀ := by
  have hF_cont := continuous_inner_duhamel hv
    (((continuous_const (y := x)).sub continuous_fst).add continuous_snd)
    (((continuous_const (y := x)).add continuous_fst).sub continuous_snd)
  have hF'_cont : Continuous fun p : ℝ × ℝ ↦ v (x + p.1 - p.2, p.2) + v (x - p.1 + p.2, p.2) :=
    (hv.comp (((continuous_const.add continuous_fst).sub continuous_snd).prodMk continuous_snd)).add
      (hv.comp (((continuous_const.sub continuous_fst).add continuous_snd).prodMk continuous_snd))
  have h1 := hasDerivAt_variable_upper_integral hF_cont hF'_cont
    (fun t s ↦ hasDerivAt_inner_duhamel_t hv x t s) (t₀ := t₀)
  have hdiag : (∫ y in (x - t₀ + t₀)..(x + t₀ - t₀), v (y, t₀)) = 0 := by
    have h1' : x - t₀ + t₀ = x := by ring
    have h2' : x + t₀ - t₀ = x := by ring
    rw [h1', h2', intervalIntegral.integral_same]
  rw [hdiag, add_zero] at h1
  convert h1.const_mul (1 / 2 : ℝ) using 1
  · ext t; exact duhamelOp_apply v x t
  · rw [duhamelDt_apply]

private noncomputable def duhamelSigned (σ : ℝ) (v : ℝ × ℝ → ℝ) (x t : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..t, (v (x + t - s, s) + σ * v (x - t + s, s))

private lemma hasDerivAt_duhamelSigned_x {v vx : ℝ × ℝ → ℝ} (hv : Continuous v)
    (hvx : Continuous vx) (hderiv : ∀ y s, HasDerivAt (fun z ↦ v (z, s)) (vx (y, s)) y)
    (σ x₀ t : ℝ) :
    HasDerivAt (fun x ↦ duhamelSigned σ v x t) (duhamelSigned σ vx x₀ t) x₀ := by
  have hF_cont : Continuous fun p : ℝ × ℝ ↦
      v (p.1 + t - p.2, p.2) + σ * v (p.1 - t + p.2, p.2) :=
    (hv.comp (((continuous_fst.add continuous_const).sub continuous_snd).prodMk continuous_snd)).add
      (continuous_const.mul
        (hv.comp
          (((continuous_fst.sub continuous_const).add continuous_snd).prodMk continuous_snd)))
  have hF'_cont : Continuous fun p : ℝ × ℝ ↦
      vx (p.1 + t - p.2, p.2) + σ * vx (p.1 - t + p.2, p.2) :=
    (hvx.comp
      (((continuous_fst.add continuous_const).sub continuous_snd).prodMk continuous_snd)).add
      (continuous_const.mul
        (hvx.comp (((continuous_fst.sub continuous_const).add continuous_snd).prodMk
          continuous_snd)))
  have h1 := hasDerivAt_parametric_intervalIntegral hF_cont hF'_cont
    (fun x s ↦ by
      have hp0 : HasDerivAt ((fun z ↦ v (z, s)) ∘ (fun z ↦ z + t - s))
          (vx (x + t - s, s) * 1) x :=
        (hderiv (x + t - s) s).comp x (((hasDerivAt_id x).add_const t).sub_const s)
      have hp : HasDerivAt (fun z ↦ v (z + t - s, s)) (vx (x + t - s, s)) x :=
        hp0.congr_deriv (by ring)
      have hm0 : HasDerivAt ((fun z ↦ v (z, s)) ∘ (fun z ↦ z - t + s))
          (vx (x - t + s, s) * 1) x :=
        (hderiv (x - t + s) s).comp x (((hasDerivAt_id x).sub_const t).add_const s)
      have hm : HasDerivAt (fun z ↦ σ * v (z - t + s, s)) (σ * vx (x - t + s, s)) x :=
        (hm0.const_mul σ).congr_deriv (by ring)
      exact hp.add hm) (t₀ := x₀) (a := 0) (b := t)
  exact h1.const_mul (1 / 2 : ℝ)

private lemma hasDerivAt_duhamelSigned_t {v vx : ℝ × ℝ → ℝ} (hv : Continuous v)
    (hvx : Continuous vx) (hderiv : ∀ y s, HasDerivAt (fun z ↦ v (z, s)) (vx (y, s)) y)
    (σ x t₀ : ℝ) :
    HasDerivAt (fun t ↦ duhamelSigned σ v x t)
      (((1 + σ) / 2) * v (x, t₀) + duhamelSigned (-σ) vx x t₀) t₀ := by
  have hF_cont : Continuous fun p : ℝ × ℝ ↦
      v (x + p.1 - p.2, p.2) + σ * v (x - p.1 + p.2, p.2) :=
    (hv.comp (((continuous_const.add continuous_fst).sub continuous_snd).prodMk continuous_snd)).add
      (continuous_const.mul
        (hv.comp
          (((continuous_const.sub continuous_fst).add continuous_snd).prodMk continuous_snd)))
  have hF'_cont : Continuous fun p : ℝ × ℝ ↦
      vx (x + p.1 - p.2, p.2) + (-σ) * vx (x - p.1 + p.2, p.2) :=
    (hvx.comp
      (((continuous_const.add continuous_fst).sub continuous_snd).prodMk continuous_snd)).add
      (continuous_const.mul
        (hvx.comp (((continuous_const.sub continuous_fst).add continuous_snd).prodMk
          continuous_snd)))
  have h1 := hasDerivAt_variable_upper_integral hF_cont hF'_cont
    (fun t s ↦ by
      have hp_arg : HasDerivAt (fun r : ℝ ↦ x + r - s) 1 t :=
        (((hasDerivAt_id t).const_add x).sub_const s).congr_deriv (by ring)
      have hm_arg : HasDerivAt (fun r : ℝ ↦ x - r + s) (-1) t :=
        (((hasDerivAt_id t).const_sub x).add_const s).congr_deriv (by ring)
      have hp0 : HasDerivAt ((fun z ↦ v (z, s)) ∘ (fun r ↦ x + r - s))
          (vx (x + t - s, s) * 1) t :=
        (hderiv (x + t - s) s).comp t hp_arg
      have hp : HasDerivAt (fun r ↦ v (x + r - s, s)) (vx (x + t - s, s)) t :=
        hp0.congr_deriv (by ring)
      have hm0 : HasDerivAt ((fun z ↦ v (z, s)) ∘ (fun r ↦ x - r + s))
          (vx (x - t + s, s) * (-1)) t :=
        (hderiv (x - t + s) s).comp t hm_arg
      have hm : HasDerivAt (fun r ↦ σ * v (x - r + s, s)) ((-σ) * vx (x - t + s, s)) t :=
        (hm0.const_mul σ).congr_deriv (by ring)
      exact hp.add hm) (t₀ := t₀)
  refine (h1.const_mul (1 / 2 : ℝ)).congr_deriv ?_
  have h1' : x + t₀ - t₀ = x := by ring
  have h2' : x - t₀ + t₀ = x := by ring
  dsimp only [duhamelSigned, Pi.add_apply]
  rw [h1', h2']
  ring

theorem hasDerivAt_duhamelDt_x {v vx : ℝ × ℝ → ℝ} (hv : Continuous v) (hvx : Continuous vx)
    (hderiv : ∀ y s, HasDerivAt (fun z ↦ v (z, s)) (vx (y, s)) y) (x₀ t : ℝ) :
    HasDerivAt (fun x ↦ duhamelDt v x t) (duhamelDt vx x₀ t) x₀ := by
  convert hasDerivAt_duhamelSigned_x hv hvx hderiv 1 x₀ t using 1
  · ext x; simp [duhamelDt_apply, duhamelSigned]
  · simp [duhamelDt_apply, duhamelSigned]

theorem hasDerivAt_duhamelDx_x {v vx : ℝ × ℝ → ℝ} (hv : Continuous v) (hvx : Continuous vx)
    (hderiv : ∀ y s, HasDerivAt (fun z ↦ v (z, s)) (vx (y, s)) y) (x₀ t : ℝ) :
    HasDerivAt (fun x ↦ duhamelDx v x t) (duhamelDx vx x₀ t) x₀ := by
  convert hasDerivAt_duhamelSigned_x hv hvx hderiv (-1) x₀ t using 1
  · ext x; simp [duhamelDx_apply, duhamelSigned, sub_eq_add_neg]
  · simp [duhamelDx_apply, duhamelSigned, sub_eq_add_neg]

theorem hasDerivAt_duhamelDt_t {v vx : ℝ × ℝ → ℝ} (hv : Continuous v) (hvx : Continuous vx)
    (hderiv : ∀ y s, HasDerivAt (fun z ↦ v (z, s)) (vx (y, s)) y) (x t₀ : ℝ) :
    HasDerivAt (fun t ↦ duhamelDt v x t) (v (x, t₀) + duhamelDx vx x t₀) t₀ := by
  convert hasDerivAt_duhamelSigned_t hv hvx hderiv 1 x t₀ using 1
  · ext t; simp [duhamelDt_apply, duhamelSigned]
  · simp only [duhamelDx_apply, duhamelSigned, sub_eq_add_neg, neg_one_mul]; ring

theorem hasDerivAt_duhamelDx_t {v vx : ℝ × ℝ → ℝ} (hv : Continuous v) (hvx : Continuous vx)
    (hderiv : ∀ y s, HasDerivAt (fun z ↦ v (z, s)) (vx (y, s)) y) (x t₀ : ℝ) :
    HasDerivAt (fun t ↦ duhamelDx v x t) (duhamelDt vx x t₀) t₀ := by
  convert hasDerivAt_duhamelSigned_t hv hvx hderiv (-1) x t₀ using 1
  · ext t; simp [duhamelDx_apply, duhamelSigned, sub_eq_add_neg]
  · simp [duhamelDt_apply, duhamelSigned]

/-- Uniform limit of derivatives on compact intervals yields differentiability of the pointwise
limit via the Fundamental Theorem of Calculus. -/
theorem hasDerivAt_of_tendsto_uniform {F F' : ℕ → ℝ → ℝ} {f f' : ℝ → ℝ}
    (hf' : Continuous f') (hF'_cont : ∀ n, Continuous (F' n))
    (hderiv : ∀ n y, HasDerivAt (F n) (F' n y) y)
    (hlim : ∀ y, Filter.Tendsto (fun n ↦ F n y) Filter.atTop (nhds (f y)))
    (hunif : ∀ y, TendstoUniformlyOn F' f' Filter.atTop (uIcc 0 y)) (x : ℝ) :
    HasDerivAt f (f' x) x := by
  have hftc : ∀ y, f y = f 0 + ∫ z in (0 : ℝ)..y, f' z := by
    intro y
    have hint_lim : Filter.Tendsto (fun n ↦ ∫ z in (0 : ℝ)..y, F' n z) Filter.atTop
        (nhds (∫ z in (0 : ℝ)..y, f' z)) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      have hpos : 0 < ε / (|y| + 1) := div_pos hε (by positivity)
      have hu := Metric.tendstoUniformlyOn_iff.mp (hunif y) (ε / (|y| + 1)) hpos
      filter_upwards [hu] with n hn
      rw [Real.dist_eq, ← intervalIntegral.integral_sub
        ((hF'_cont n).intervalIntegrable 0 y) (hf'.intervalIntegrable 0 y)]
      have hbd : ∀ z ∈ uIoc 0 y, ‖F' n z - f' z‖ ≤ ε / (|y| + 1) := fun z hz ↦
        le_of_lt (by simpa [Real.dist_eq, abs_sub_comm] using hn z (uIoc_subset_uIcc hz))
      have hint := intervalIntegral.norm_integral_le_of_norm_le_const hbd
      rw [Real.norm_eq_abs, sub_zero] at hint
      calc |∫ z in (0 : ℝ)..y, (F' n z - f' z)|
          ≤ ε / (|y| + 1) * |y| := hint
        _ < ε / (|y| + 1) * (|y| + 1) :=
            mul_lt_mul_of_pos_left (by linarith) hpos
        _ = ε := div_mul_cancel₀ ε (by positivity)
    have hn_eq : ∀ n, ∫ z in (0 : ℝ)..y, F' n z = F n y - F n 0 := fun n ↦
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ ↦ hderiv n z)
        ((hF'_cont n).intervalIntegrable 0 y)
    have hdiff_lim : Filter.Tendsto (fun n ↦ F n y - F n 0) Filter.atTop (nhds (f y - f 0)) :=
      (hlim y).sub (hlim 0)
    have heq := tendsto_nhds_unique (hint_lim.congr hn_eq) hdiff_lim
    linarith
  have hd : HasDerivAt (fun y ↦ f 0 + ∫ z in (0 : ℝ)..y, f' z) (f' x) x := by
    simpa using (intervalIntegral.integral_hasDerivAt_right (hf'.intervalIntegrable 0 x)
      (hf'.stronglyMeasurableAtFilter _ _) hf'.continuousAt).const_add (f 0)
  exact hd.congr_of_eventuallyEq (Filter.Eventually.of_forall hftc)

end

end Papers.arxiv_2205_07198
