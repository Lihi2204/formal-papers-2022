module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shunsuke Kitamura, "Semilinear wave
   equations of derivative type with characteristic weights in one space dimension",
   arXiv:2211.12295 (v2), https://arxiv.org/abs/2211.12295v2. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2211_12295.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Elementary Characteristic Integrals and Weight Dominance Helpers

This module establishes the elementary one-dimensional characteristic integral estimates and
weight-domination inequalities used in the weighted `L^∞` kernel bounds and a priori estimates
for `duhamelDtOp`.

## Main declarations

* `Papers.arxiv_2211_12295.integral_one_add_abs_two_mul_sub_le`,
  `Papers.arxiv_2211_12295.integral_one_add_two_mul_sub_rpow_le`,
  `Papers.arxiv_2211_12295.continuousOn_one_add_two_mul_sub`: elementary characteristic
  kernel integral estimates and continuity across all exponent regimes.
* Weight and lifespan comparison helpers (`rpow_neg_mul_le_lifespanWeightE`,
  `integral_rpow_le_lifespanWeightE`, `rpow_mul_integral_rpow_le_lifespanWeightE`,
  `charNormWeight_le_of_cone`, `charNormWeight_le_of_strip`, `charNormWeight_mul_inv_add_le`).

## Source correspondence

* Shunsuke Kitamura, "Semilinear wave equations of derivative type with characteristic weights
  in one space dimension", `arXiv:2211.12295v2`, Section 3 and Section 4.

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2211_12295

open Filter Function MeasureTheory Set Topology intervalIntegral

/-! ### 1. Elementary 1D characteristic integral and logarithm-power bounds -/

section ElementaryIntegrals

/-- Elementary bound for the characteristic integral of `(1 + |2 * s - u|) ^ (-(1 + b))` on a
bounded interval `[A, B]` where `|2 * s - u| ≤ R`. -/
theorem integral_one_add_abs_two_mul_sub_le {b R u A B : ℝ}
    (hR : 0 ≤ R) (hAB : A ≤ B) (hbound : ∀ s ∈ Set.Icc A B, |2 * s - u| ≤ R) :
    ∫ s in A..B, (1 + |2 * s - u|) ^ (-(1 + b)) ≤
      R * max 1 ((1 + R) ^ (-(1 + b))) := by
  let M : ℝ := max 1 ((1 + R) ^ (-(1 + b)))
  have hM_nonneg : 0 ≤ M := le_trans zero_le_one (le_max_left 1 _)
  have hlen : B - A ≤ R := by
    rcases eq_or_lt_of_le hAB with rfl | hlt
    · simpa using hR
    · have hA : |2 * A - u| ≤ R := hbound A ⟨le_rfl, hlt.le⟩
      have hB : |2 * B - u| ≤ R := hbound B ⟨hlt.le, le_rfl⟩
      rw [abs_le] at hA hB
      linarith
  have hcont : Continuous fun s : ℝ ↦ (1 + |2 * s - u|) ^ (-(1 + b)) := by
    refine Continuous.rpow_const ?_ fun s ↦ Or.inl (by positivity)
    exact continuous_const.add ((continuous_const.mul continuous_id).sub continuous_const).abs
  have hint1 : IntervalIntegrable (fun s : ℝ ↦ (1 + |2 * s - u|) ^ (-(1 + b))) volume A B :=
    hcont.intervalIntegrable A B
  have hint2 : IntervalIntegrable (fun _ : ℝ ↦ M) volume A B := intervalIntegrable_const
  have hmono :
      ∫ s in A..B, (1 + |2 * s - u|) ^ (-(1 + b)) ≤ ∫ _ in A..B, M := by
    refine intervalIntegral.integral_mono_on hAB hint1 hint2 fun s hs ↦ ?_
    have hs_abs : |2 * s - u| ≤ R := hbound s hs
    have hge1 : 1 ≤ 1 + |2 * s - u| := by linarith [abs_nonneg (2 * s - u)]
    have hleR : 1 + |2 * s - u| ≤ 1 + R := by linarith
    rcases le_total (-(1 + b)) 0 with hexp | hexp
    · exact (Real.rpow_le_one_of_one_le_of_nonpos hge1 hexp).trans (le_max_left 1 _)
    · exact (Real.rpow_le_rpow (by positivity) hleR hexp).trans (le_max_right 1 _)
  rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
  exact hmono.trans (mul_le_mul_of_nonneg_right hlen hM_nonneg)

private lemma hasDerivAt_one_add_two_mul_sub_rpow {q u s : ℝ} (hq : q ≠ 1)
    (hs : 0 < 1 + 2 * s - u) :
    HasDerivAt (fun r : ℝ ↦ (1 + 2 * r - u) ^ (1 - q) / (2 * (1 - q)))
      ((1 + 2 * s - u) ^ (-q)) s := by
  have hlin : HasDerivAt (fun r : ℝ ↦ 1 + 2 * r - u) 2 s := by
    simpa using (((hasDerivAt_id s).const_mul 2).const_add 1).sub_const u
  have hpow := (HasDerivAt.rpow_const (p := 1 - q) hlin (Or.inl hs.ne')).div_const (2 * (1 - q))
  refine hpow.congr_deriv ?_
  have hne : 1 - q ≠ 0 := sub_ne_zero.mpr hq.symm
  have hexp : (1 - q) - 1 = -q := by ring
  rw [hexp]
  field_simp

private lemma hasDerivAt_log_one_add_two_mul_sub {u s : ℝ} (hs : 0 < 1 + 2 * s - u) :
    HasDerivAt (fun r : ℝ ↦ Real.log (1 + 2 * r - u) / 2)
      ((1 + 2 * s - u) ^ (-(1 : ℝ))) s := by
  have hlin : HasDerivAt (fun r : ℝ ↦ 1 + 2 * r - u) 2 s := by
    simpa using (((hasDerivAt_id s).const_mul 2).const_add 1).sub_const u
  have hlog := (hlin.log hs.ne').div_const 2
  refine hlog.congr_deriv ?_
  rw [Real.rpow_neg_one]
  field_simp

lemma continuousOn_one_add_two_mul_sub (u : ℝ) (s : Set ℝ) :
    ContinuousOn (fun r : ℝ ↦ 1 + 2 * r - u) s := by
  fun_prop

private lemma intervalIntegrable_one_add_two_mul_sub_rpow {q A B u : ℝ}
    (hAB : A ≤ B) (hu : 1 ≤ 1 + 2 * A - u) :
    IntervalIntegrable (fun s : ℝ ↦ (1 + 2 * s - u) ^ (-q)) volume A B := by
  have hcont : ContinuousOn (fun s : ℝ ↦ (1 + 2 * s - u) ^ (-q)) (Set.Icc A B) :=
    (continuousOn_one_add_two_mul_sub u (Set.Icc A B)).rpow_const fun s hs ↦
      Or.inl (by linarith [hs.1])
  exact hcont.intervalIntegrable_of_Icc hAB

/-- Sharp FTC bound for `∫ s in A..B, (1 + 2 * s - u) ^ (-q)` when `1 < q`, retaining the
initial-point power factor `(1 + 2 * A - u) ^ (1 - q)`. -/
theorem integral_one_add_two_mul_sub_rpow_of_one_lt_sharp {q A B u : ℝ}
    (hq : 1 < q) (hAB : A ≤ B) (hu : 1 ≤ 1 + 2 * A - u) :
    ∫ s in A..B, (1 + 2 * s - u) ^ (-q) ≤
      (2 * (q - 1))⁻¹ * (1 + 2 * A - u) ^ (1 - q) := by
  have hderiv : ∀ s ∈ Set.Ioo A B,
      HasDerivAt (fun r : ℝ ↦ (1 + 2 * r - u) ^ (1 - q) / (2 * (1 - q)))
        ((1 + 2 * s - u) ^ (-q)) s :=
    fun s hs ↦ hasDerivAt_one_add_two_mul_sub_rpow hq.ne' (by linarith [hs.1])
  have hcont : ContinuousOn (fun r : ℝ ↦ (1 + 2 * r - u) ^ (1 - q) / (2 * (1 - q)))
      (Set.Icc A B) :=
    ((continuousOn_one_add_two_mul_sub u (Set.Icc A B)).rpow_const fun s hs ↦
      Or.inl (by linarith [hs.1])).div_const _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hAB hcont hderiv
    (intervalIntegrable_one_add_two_mul_sub_rpow hAB hu)]
  have hB_nonneg : 0 ≤ (1 + 2 * B - u) ^ (1 - q) := Real.rpow_nonneg (by linarith) _
  have hden : 0 < 2 * (q - 1) := by linarith
  have h1q : 1 - q ≠ 0 := by linarith
  have heq : (1 + 2 * B - u) ^ (1 - q) / (2 * (1 - q)) -
      (1 + 2 * A - u) ^ (1 - q) / (2 * (1 - q)) =
      (2 * (q - 1))⁻¹ * ((1 + 2 * A - u) ^ (1 - q) - (1 + 2 * B - u) ^ (1 - q)) := by
    field_simp
    ring
  rw [heq]
  exact mul_le_mul_of_nonneg_left (sub_le_self _ hB_nonneg) (inv_nonneg.mpr hden.le)

/-- Sharp FTC bound for `∫ s in A..B, (1 + 2 * s - u) ^ (-1)` retaining the logarithmic ratio. -/
theorem integral_one_add_two_mul_sub_rpow_of_eq_one_sharp {A B u : ℝ}
    (hAB : A ≤ B) (hu : 1 ≤ 1 + 2 * A - u) :
    ∫ s in A..B, (1 + 2 * s - u) ^ (-(1 : ℝ)) ≤
      2⁻¹ * Real.log ((1 + 2 * B - u) / (1 + 2 * A - u)) := by
  have hderiv : ∀ s ∈ Set.Ioo A B,
      HasDerivAt (fun r : ℝ ↦ Real.log (1 + 2 * r - u) / 2)
        ((1 + 2 * s - u) ^ (-(1 : ℝ))) s :=
    fun s hs ↦ hasDerivAt_log_one_add_two_mul_sub (by linarith [hs.1])
  have hcont : ContinuousOn (fun r : ℝ ↦ Real.log (1 + 2 * r - u) / 2) (Set.Icc A B) :=
    ((continuousOn_one_add_two_mul_sub u (Set.Icc A B)).log fun s hs ↦
      by linarith [hs.1]).div_const _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hAB hcont hderiv
    (intervalIntegrable_one_add_two_mul_sub_rpow hAB hu)]
  have hA_pos : 0 < 1 + 2 * A - u := by linarith
  have hB_pos : 0 < 1 + 2 * B - u := by linarith
  have heq : Real.log (1 + 2 * B - u) / 2 - Real.log (1 + 2 * A - u) / 2 =
      2⁻¹ * (Real.log (1 + 2 * B - u) - Real.log (1 + 2 * A - u)) := by ring
  rw [heq, ← Real.log_div hB_pos.ne' hA_pos.ne']

/-- FTC bound for `∫ s in A..B, (1 + 2 * s - u) ^ (-q)` when `1 < q`. -/
theorem integral_one_add_two_mul_sub_rpow_of_one_lt {q A B u : ℝ}
    (hq : 1 < q) (hAB : A ≤ B) (hu : 1 ≤ 1 + 2 * A - u) :
    ∫ s in A..B, (1 + 2 * s - u) ^ (-q) ≤ (2 * (q - 1))⁻¹ := by
  refine (integral_one_add_two_mul_sub_rpow_of_one_lt_sharp hq hAB hu).trans ?_
  have hpow : (1 + 2 * A - u) ^ (1 - q) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hu (by linarith)
  have hden : 0 ≤ (2 * (q - 1))⁻¹ := inv_nonneg.mpr (by linarith)
  simpa using mul_le_mul_of_nonneg_left hpow hden

/-- FTC bound for `∫ s in A..B, (1 + 2 * s - u) ^ (-1)`. -/
theorem integral_one_add_two_mul_sub_rpow_of_eq_one {A B u : ℝ}
    (hAB : A ≤ B) (hu : 1 ≤ 1 + 2 * A - u) :
    ∫ s in A..B, (1 + 2 * s - u) ^ (-(1 : ℝ)) ≤ 2⁻¹ * Real.log (1 + 2 * B - u) := by
  refine (integral_one_add_two_mul_sub_rpow_of_eq_one_sharp hAB hu).trans ?_
  have hA_pos : 0 < 1 + 2 * A - u := by linarith
  have hB_pos : 0 < 1 + 2 * B - u := by linarith
  rw [Real.log_div hB_pos.ne' hA_pos.ne']
  have hlogA : 0 ≤ Real.log (1 + 2 * A - u) := Real.log_nonneg hu
  linarith

/-- FTC bound for `∫ s in A..B, (1 + 2 * s - u) ^ (-q)` when `q < 1`. -/
theorem integral_one_add_two_mul_sub_rpow_of_lt_one {q A B u : ℝ}
    (hq : q < 1) (hAB : A ≤ B) (hu : 1 ≤ 1 + 2 * A - u) :
    ∫ s in A..B, (1 + 2 * s - u) ^ (-q) ≤
      (2 * (1 - q))⁻¹ * (1 + 2 * B - u) ^ (1 - q) := by
  have hderiv : ∀ s ∈ Set.Ioo A B,
      HasDerivAt (fun r : ℝ ↦ (1 + 2 * r - u) ^ (1 - q) / (2 * (1 - q)))
        ((1 + 2 * s - u) ^ (-q)) s :=
    fun s hs ↦ hasDerivAt_one_add_two_mul_sub_rpow hq.ne (by linarith [hs.1])
  have hcont : ContinuousOn (fun r : ℝ ↦ (1 + 2 * r - u) ^ (1 - q) / (2 * (1 - q)))
      (Set.Icc A B) :=
    ((continuousOn_one_add_two_mul_sub u (Set.Icc A B)).rpow_const fun s hs ↦
      Or.inl (by linarith [hs.1])).div_const _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hAB hcont hderiv
    (intervalIntegrable_one_add_two_mul_sub_rpow hAB hu)]
  have hA_nonneg : 0 ≤ (1 + 2 * A - u) ^ (1 - q) := Real.rpow_nonneg (by linarith) _
  have hden : 0 < 2 * (1 - q) := by linarith
  have heq : (1 + 2 * B - u) ^ (1 - q) / (2 * (1 - q)) -
      (1 + 2 * A - u) ^ (1 - q) / (2 * (1 - q)) =
      (2 * (1 - q))⁻¹ * ((1 + 2 * B - u) ^ (1 - q) - (1 + 2 * A - u) ^ (1 - q)) := by
    field_simp
  rw [heq]
  exact mul_le_mul_of_nonneg_left (sub_le_self _ hA_nonneg) (inv_nonneg.mpr hden.le)

/-- Combined FTC bound for `∫ s in A..B, (1 + 2 * s - u) ^ (-q)` across `1 < q`, `q = 1`, and
`q < 1` when `A ≤ B` and `1 ≤ 1 + 2 * A - u`. -/
theorem integral_one_add_two_mul_sub_rpow_le {q A B u : ℝ}
    (hAB : A ≤ B) (hu : 1 ≤ 1 + 2 * A - u) :
    (1 < q → ∫ s in A..B, (1 + 2 * s - u) ^ (-q) ≤ (2 * (q - 1))⁻¹) ∧
      (q = 1 →
        ∫ s in A..B, (1 + 2 * s - u) ^ (-q) ≤ 2⁻¹ * Real.log (1 + 2 * B - u)) ∧
      (q < 1 →
        ∫ s in A..B, (1 + 2 * s - u) ^ (-q) ≤
          (2 * (1 - q))⁻¹ * (1 + 2 * B - u) ^ (1 - q)) := by
  refine ⟨fun hq ↦ integral_one_add_two_mul_sub_rpow_of_one_lt hq hAB hu, ?_,
    fun hq ↦ integral_one_add_two_mul_sub_rpow_of_lt_one hq hAB hu⟩
  rintro rfl
  exact integral_one_add_two_mul_sub_rpow_of_eq_one hAB hu

lemma rpow_log_le_mul_rpow {u q r : ℝ} (hu : 1 ≤ u) (hq : 0 < q) (hr : 0 < r) :
    (Real.log u) ^ q ≤ (q / r) ^ q * u ^ r := by
  set k : ℝ := q / r
  have hk : 0 < k := div_pos hq hr
  have huk_ge : 1 ≤ u ^ k⁻¹ := Real.one_le_rpow hu (inv_nonneg.mpr hk.le)
  have huk_pos : 0 < u ^ k⁻¹ := lt_of_lt_of_le zero_lt_one huk_ge
  have hlog_le : Real.log (u ^ k⁻¹) ≤ u ^ k⁻¹ :=
    (Real.log_le_sub_one_of_pos huk_pos).trans (sub_le_self _ zero_le_one)
  rw [Real.log_rpow (lt_of_lt_of_le zero_lt_one hu)] at hlog_le
  have hlog_u : Real.log u ≤ k * u ^ k⁻¹ := by
    calc
      Real.log u = k * (k⁻¹ * Real.log u) := by field_simp
      _ ≤ k * u ^ k⁻¹ := mul_le_mul_of_nonneg_left hlog_le hk.le
  have hpow : (Real.log u) ^ q ≤ (k * u ^ k⁻¹) ^ q :=
    Real.rpow_le_rpow (Real.log_nonneg hu) hlog_u hq.le
  rw [Real.mul_rpow hk.le (Real.rpow_nonneg (lt_of_lt_of_le zero_lt_one hu).le _),
    ← Real.rpow_mul (lt_of_lt_of_le zero_lt_one hu).le] at hpow
  have hexp : k⁻¹ * q = r := by
    simp only [k]
    field_simp
  rwa [hexp] at hpow

end ElementaryIntegrals

/-! ### 2. Interval splitting helpers and weight domination lemmas -/

section WeightDominance

lemma integral_eq_zero_of_eq_zero_on_Ico {A B : ℝ} {f : ℝ → ℝ}
    (hAB : A ≤ B) (hf : ∀ s ∈ Set.Ico A B, f s = 0) :
    ∫ s in A..B, f s = 0 := by
  rw [intervalIntegral.integral_of_le hAB]
  refine MeasureTheory.setIntegral_eq_zero_of_ae_eq_zero ?_
  have hneB : ∀ᵐ s ∂volume, s ≠ B := ae_iff.mpr (by simp)
  exact hneB.mono fun s hsB hs ↦ hf s ⟨hs.1.le, lt_of_le_of_ne hs.2 hsB⟩

lemma integral_mono_on_Ioc {A B : ℝ} {f g : ℝ → ℝ} (hAB : A ≤ B)
    (hf : IntervalIntegrable f volume A B) (hg : IntervalIntegrable g volume A B)
    (hle : ∀ s ∈ Set.Ioc A B, f s ≤ g s) :
    ∫ s in A..B, f s ≤ ∫ s in A..B, g s := by
  rw [intervalIntegral.integral_of_le hAB, intervalIntegral.integral_of_le hAB]
  exact MeasureTheory.setIntegral_mono_on
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hAB).mp hf)
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hAB).mp hg)
    measurableSet_Ioc hle

lemma intervalIntegrable_split_left {A B c : ℝ} {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume A B) (hAc : A ≤ c) (hcB : c ≤ B) :
    IntervalIntegrable f volume A c :=
  hf.mono_set (Set.uIcc_subset_uIcc_left (by rw [Set.uIcc_of_le (hAc.trans hcB)]; exact ⟨hAc, hcB⟩))

lemma intervalIntegrable_split_right {A B c : ℝ} {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume A B) (hAc : A ≤ c) (hcB : c ≤ B) :
    IntervalIntegrable f volume c B :=
  hf.mono_set
    (Set.uIcc_subset_uIcc_right (by rw [Set.uIcc_of_le (hAc.trans hcB)]; exact ⟨hAc, hcB⟩))

lemma rpow_neg_mul_le_lifespanWeightE {p a b R T : ℝ}
    (ha : a < 0) (hp : 1 < p) (hR : 1 ≤ R) (hT : 0 ≤ T) :
    (T + 2 * R) ^ (-a * p) ≤ lifespanWeightE p a b R T := by
  rcases le_or_gt (-p) b with hb | hb
  · rw [lifespanWeightE_of_neg_of_ge ha hb]
  · have hab : p * (1 + a) + b < 0 := by nlinarith
    rw [lifespanWeightE_of_lt_of_lt hab hb]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)

lemma rpow_sub_le_lifespanWeightE {p a b R T : ℝ}
    (hp : 1 < p) (hR : 1 ≤ R) (hT : 0 ≤ T) (hab : p * (1 + a) + b ≤ 0) :
    (T + 2 * R) ^ (-p * (1 + a) - b) ≤ lifespanWeightE p a b R T := by
  rcases eq_or_lt_of_le hab with hab0 | hab_lt
  · have hexp : -p * (1 + a) - b = 0 := by linarith
    rw [hexp, Real.rpow_zero]
    exact one_le_lifespanWeightE hp hR hT
  · rcases le_or_gt (-p) b with hb | hb
    · have ha : a < 0 := by nlinarith
      rw [lifespanWeightE_of_neg_of_ge ha hb]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    · rw [lifespanWeightE_of_lt_of_lt hab_lt hb]

lemma log_add_two_mul_le {R T x t : ℝ}
    (hR : 1 ≤ R) (hT : 0 ≤ T) (ht : 0 ≤ t) (htT : t ≤ T) (hx : 0 ≤ x) (hxR : x ≤ t + R) :
    Real.log (t + x + 2 * R) ≤ 2 * Real.log (T + 3 * R) := by
  have hle : t + x + 2 * R ≤ 2 * (T + 3 * R) := by linarith
  have hT3 : 0 < T + 3 * R := by linarith
  have hlog2 : Real.log 2 ≤ Real.log (T + 3 * R) :=
    Real.log_le_log (by norm_num) (by linarith)
  calc
    Real.log (t + x + 2 * R) ≤ Real.log (2 * (T + 3 * R)) :=
      Real.log_le_log (by linarith) hle
    _ = Real.log 2 + Real.log (T + 3 * R) := Real.log_mul (by norm_num) hT3.ne'
    _ ≤ 2 * Real.log (T + 3 * R) := by linarith

lemma log_rpow_le_lifespanWeightE {p b R T x t : ℝ}
    (hp : 1 < p) (hR : 1 ≤ R) (hT : 0 ≤ T)
    (ht : 0 ≤ t) (htT : t ≤ T) (hx : 0 ≤ x) (hxR : x ≤ t + R) :
    (Real.log (t + x + 2 * R)) ^ p ≤
      (if -p ≤ b then 2 ^ p else (p / (-p - b)) ^ p * 2 ^ (-p - b)) *
        lifespanWeightE p 0 b R T := by
  have hp0 : 0 < p := by linarith
  have hlog_nonneg : 0 ≤ Real.log (t + x + 2 * R) := Real.log_nonneg (by linarith)
  split_ifs with hb
  · rw [lifespanWeightE_of_zero hb, ← Real.mul_rpow (by norm_num)
      (Real.log_nonneg (by linarith))]
    exact Real.rpow_le_rpow hlog_nonneg (log_add_two_mul_le hR hT ht htT hx hxR) hp0.le
  · push Not at hb
    have hab : p * (1 + (0 : ℝ)) + b < 0 := by linarith
    rw [lifespanWeightE_of_lt_of_lt hab hb]
    have hr : 0 < -p - b := by linarith
    have hlog_pow := rpow_log_le_mul_rpow (u := t + x + 2 * R) (by linarith) hp0 hr
    have hu_le : t + x + 2 * R ≤ 2 * (T + 2 * R) := by linarith
    have hpow_le : (t + x + 2 * R) ^ (-p - b) ≤ (2 * (T + 2 * R)) ^ (-p - b) :=
      Real.rpow_le_rpow (by linarith) hu_le hr.le
    rw [Real.mul_rpow (by norm_num) (by linarith)] at hpow_le
    have hexp : -p * (1 + (0 : ℝ)) - b = -p - b := by ring
    rw [hexp]
    calc
      (Real.log (t + x + 2 * R)) ^ p
        ≤ (p / (-p - b)) ^ p * (t + x + 2 * R) ^ (-p - b) := hlog_pow
      _ ≤ (p / (-p - b)) ^ p * (2 ^ (-p - b) * (T + 2 * R) ^ (-p - b)) :=
          mul_le_mul_of_nonneg_left hpow_le (by positivity)
      _ = (p / (-p - b)) ^ p * 2 ^ (-p - b) * (T + 2 * R) ^ (-p - b) := by ring

lemma log_one_add_sub_le_lifespanWeightE {p a b R T x t : ℝ}
    (ha : -1 ≤ a) (hab : p * (1 + a) + b = 0)
    (hp : 1 < p) (hR : 1 ≤ R) (htT : t ≤ T) (hx : 0 ≤ x) (htx : R ≤ t - x) :
    Real.log (1 + t - x) ≤
      (if a < 0 then (-a * p)⁻¹ else 1) * lifespanWeightE p a b R T := by
  have h1tx : 1 ≤ 1 + t - x := by linarith
  have hle_T3 : 1 + t - x ≤ T + 3 * R := by linarith
  have hlog_le : Real.log (1 + t - x) ≤ Real.log (T + 3 * R) :=
    Real.log_le_log (by linarith) hle_T3
  split_ifs with ha_neg
  · have hb : -p ≤ b := by
      have h1a : 1 + a ≤ 1 := by linarith
      have hpa : p * (1 + a) ≤ p := by nlinarith
      linarith
    rw [lifespanWeightE_of_neg_of_ge ha_neg hb]
    have hap : 0 < -a * p := mul_pos (neg_pos.mpr ha_neg) (by linarith)
    have hrl := rpow_log_le_mul_rpow h1tx zero_lt_one hap
    rw [Real.rpow_one, Real.rpow_one, one_div] at hrl
    have hpow : (1 + t - x) ^ (-a * p) ≤ (T + 2 * R) ^ (-a * p) :=
      Real.rpow_le_rpow (by linarith) (by linarith) hap.le
    exact hrl.trans (mul_le_mul_of_nonneg_left hpow (inv_nonneg.mpr hap.le))
  · push Not at ha_neg
    rw [one_mul]
    rcases eq_or_lt_of_le ha_neg with rfl | ha_pos
    · have hb : -p ≤ b := by linarith
      rw [lifespanWeightE_of_zero hb]
      have hlog1 : 1 ≤ Real.log (T + 3 * R) := by
        have hexp : Real.exp 1 ≤ T + 3 * R := Real.exp_one_lt_d9.le.trans (by linarith)
        rw [← Real.log_exp 1]
        exact Real.log_le_log (Real.exp_pos 1) hexp
      calc
        Real.log (1 + t - x) ≤ Real.log (T + 3 * R) := hlog_le
        _ = (Real.log (T + 3 * R)) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (Real.log (T + 3 * R)) ^ p :=
            Real.rpow_le_rpow_of_exponent_le hlog1 hp.le
    · rw [lifespanWeightE_of_pos_of_zero ha_pos hab]
      exact hlog_le

lemma integral_rpow_le_lifespanWeightE {p a b R T x t A B u : ℝ}
    (ha : -1 ≤ a) (hp : 1 < p) (hR : 1 ≤ R) (hT : 0 ≤ T)
    (htT : t ≤ T) (hx : 0 ≤ x) (htx : R ≤ t - x)
    (hAB : A ≤ B) (huA : 1 ≤ 1 + 2 * A - u) (huB : 1 + 2 * B - u = 1 + t - x) :
    ∫ s in A..B, (1 + 2 * s - u) ^ (-(p * (1 + a) + 1 + b)) ≤
      (if 0 < p * (1 + a) + b then (2 * (p * (1 + a) + b))⁻¹
        else if p * (1 + a) + b = 0 then 2⁻¹ * (if a < 0 then (-a * p)⁻¹ else 1)
        else (2 * (-p * (1 + a) - b))⁻¹) * lifespanWeightE p a b R T := by
  have heq_exp : ∀ s : ℝ,
      (1 + 2 * s - u) ^ (-(p * (1 + a) + 1 + b)) =
        (1 + 2 * s - u) ^ (-(p * (1 + a) + b + 1)) := fun s ↦ by ring_nf
  simp_rw [heq_exp]
  have hint := integral_one_add_two_mul_sub_rpow_le (q := p * (1 + a) + b + 1) hAB huA
  rcases lt_trichotomy (p * (1 + a) + b) 0 with hab_neg | hab_zero | hab_pos
  · rw [ite_eq_right (not_lt.mpr hab_neg.le), ite_eq_right hab_neg.ne]
    have h1 : ∫ s in A..B, (1 + 2 * s - u) ^ (-(p * (1 + a) + b + 1)) ≤
        (2 * (-p * (1 + a) - b))⁻¹ * (1 + t - x) ^ (-p * (1 + a) - b) := by
      refine (hint.2.2 (by linarith)).trans_eq ?_
      rw [huB]
      congr 2 <;> ring
    have hpow : (1 + t - x) ^ (-p * (1 + a) - b) ≤ (T + 2 * R) ^ (-p * (1 + a) - b) :=
      Real.rpow_le_rpow (by linarith) (by linarith) (by linarith)
    have hE := rpow_sub_le_lifespanWeightE hp hR hT hab_neg.le
    exact h1.trans (mul_le_mul_of_nonneg_left (hpow.trans hE) (inv_nonneg.mpr (by linarith)))
  · rw [ite_eq_right (not_lt.mpr hab_zero.le), ite_eq_left hab_zero]
    have h1 : ∫ s in A..B, (1 + 2 * s - u) ^ (-(p * (1 + a) + b + 1)) ≤
        2⁻¹ * Real.log (1 + t - x) := by
      refine (hint.2.1 (by linarith)).trans_eq ?_
      rw [huB]
    have hlog := log_one_add_sub_le_lifespanWeightE ha hab_zero hp hR htT hx htx
    calc
      ∫ s in A..B, (1 + 2 * s - u) ^ (-(p * (1 + a) + b + 1))
        ≤ 2⁻¹ * Real.log (1 + t - x) := h1
      _ ≤ 2⁻¹ * ((if a < 0 then (-a * p)⁻¹ else 1) * lifespanWeightE p a b R T) :=
          mul_le_mul_of_nonneg_left hlog (by norm_num)
      _ = 2⁻¹ * (if a < 0 then (-a * p)⁻¹ else 1) * lifespanWeightE p a b R T := by ring
  · rw [ite_eq_left hab_pos]
    have h1 : ∫ s in A..B, (1 + 2 * s - u) ^ (-(p * (1 + a) + b + 1)) ≤
        (2 * (p * (1 + a) + b))⁻¹ := by
      refine (hint.1 (by linarith)).trans_eq ?_
      congr 1
      ring
    have hE := one_le_lifespanWeightE (a := a) (b := b) hp hR hT
    have hc : 0 ≤ (2 * (p * (1 + a) + b))⁻¹ := inv_nonneg.mpr (by linarith)
    calc
      ∫ s in A..B, (1 + 2 * s - u) ^ (-(p * (1 + a) + b + 1))
        ≤ (2 * (p * (1 + a) + b))⁻¹ * 1 := by simpa using h1
      _ ≤ (2 * (p * (1 + a) + b))⁻¹ * lifespanWeightE p a b R T :=
          mul_le_mul_of_nonneg_left hE hc

lemma rpow_mul_integral_rpow_le_lifespanWeightE {p a b R T A B u Z : ℝ}
    (ha : a < -1) (hp : 1 < p) (hR : 1 ≤ R) (hT : 0 ≤ T)
    (hAB : A ≤ B) (huA : 1 ≤ 1 + 2 * A - u)
    (huB : 1 + 2 * B - u ≤ Z) (hZT : Z ≤ 2 * (T + 2 * R)) :
    Z ^ (-p * (1 + a)) * ∫ s in A..B, (1 + 2 * s - u) ^ (-(1 + b)) ≤
      (if 0 < b then (2 * b)⁻¹ * 2 ^ (-p * (1 + a))
        else if b = 0 then 2⁻¹ * p⁻¹ * 2 ^ (-a * p)
        else (2 * (-b))⁻¹ * 2 ^ (-p * (1 + a) - b)) * lifespanWeightE p a b R T := by
  have hp0 : 0 < p := by linarith
  have ha0 : a < 0 := by linarith
  have h1a : 1 + a < 0 := by linarith
  have hpa_pos : 0 < -p * (1 + a) := by nlinarith
  have hZ_ge1 : 1 ≤ Z := by linarith
  have hint := integral_one_add_two_mul_sub_rpow_le (q := 1 + b) hAB huA
  rcases lt_trichotomy b 0 with hb_neg | rfl | hb_pos
  · rw [ite_eq_right (not_lt.mpr hb_neg.le), ite_eq_right hb_neg.ne]
    have h1 : ∫ s in A..B, (1 + 2 * s - u) ^ (-(1 + b)) ≤
        (2 * (-b))⁻¹ * (1 + 2 * B - u) ^ (-b) := by
      refine (hint.2.2 (by linarith)).trans_eq ?_
      congr 2 <;> ring
    have hB_le : (1 + 2 * B - u) ^ (-b) ≤ Z ^ (-b) :=
      Real.rpow_le_rpow (by linarith) huB (by linarith)
    have hcomb : Z ^ (-p * (1 + a)) * Z ^ (-b) = Z ^ (-p * (1 + a) - b) := by
      rw [← Real.rpow_add (by linarith)]
      ring_nf
    have hexp_pos : 0 < -p * (1 + a) - b := by linarith
    have hZ_le : Z ^ (-p * (1 + a) - b) ≤ (2 * (T + 2 * R)) ^ (-p * (1 + a) - b) :=
      Real.rpow_le_rpow (by linarith) hZT hexp_pos.le
    rw [Real.mul_rpow (by norm_num) (by linarith)] at hZ_le
    have hab_neg : p * (1 + a) + b < 0 := by linarith
    have hE := rpow_sub_le_lifespanWeightE hp hR hT hab_neg.le
    calc
      Z ^ (-p * (1 + a)) * ∫ s in A..B, (1 + 2 * s - u) ^ (-(1 + b))
        ≤ Z ^ (-p * (1 + a)) * ((2 * (-b))⁻¹ * Z ^ (-b)) :=
          mul_le_mul_of_nonneg_left
            (h1.trans (mul_le_mul_of_nonneg_left hB_le (inv_nonneg.mpr (by linarith))))
            (Real.rpow_nonneg (by linarith) _)
      _ = (2 * (-b))⁻¹ * (Z ^ (-p * (1 + a)) * Z ^ (-b)) := by ring
      _ = (2 * (-b))⁻¹ * Z ^ (-p * (1 + a) - b) := by rw [hcomb]
      _ ≤ (2 * (-b))⁻¹ * (2 ^ (-p * (1 + a) - b) * lifespanWeightE p a b R T) :=
          mul_le_mul_of_nonneg_left
            (hZ_le.trans (mul_le_mul_of_nonneg_left hE (by positivity)))
            (inv_nonneg.mpr (by linarith))
      _ = (2 * (-b))⁻¹ * 2 ^ (-p * (1 + a) - b) * lifespanWeightE p a b R T := by ring
  · simp only [lt_irrefl, ↓reduceIte, add_zero]
    have h1 := hint.2.1 (by ring)
    have hlog_Z : Real.log (1 + 2 * B - u) ≤ Real.log Z :=
      Real.log_le_log (by linarith) huB
    have hrl := rpow_log_le_mul_rpow hZ_ge1 zero_lt_one hp0
    rw [Real.rpow_one, Real.rpow_one, one_div] at hrl
    have hcomb : Z ^ (-p * (1 + a)) * Real.log Z ≤ p⁻¹ * Z ^ (-a * p) := by
      calc
        Z ^ (-p * (1 + a)) * Real.log Z
          ≤ Z ^ (-p * (1 + a)) * (p⁻¹ * Z ^ p) :=
            mul_le_mul_of_nonneg_left hrl (Real.rpow_nonneg (by linarith) _)
        _ = p⁻¹ * (Z ^ (-p * (1 + a)) * Z ^ p) := by ring
        _ = p⁻¹ * Z ^ (-p * (1 + a) + p) := by
            rw [← Real.rpow_add (by linarith)]
        _ = p⁻¹ * Z ^ (-a * p) := by ring_nf
    have hap : 0 < -a * p := mul_pos (neg_pos.mpr ha0) hp0
    have hZ_le : Z ^ (-a * p) ≤ (2 * (T + 2 * R)) ^ (-a * p) :=
      Real.rpow_le_rpow (by linarith) hZT hap.le
    rw [Real.mul_rpow (by norm_num) (by linarith)] at hZ_le
    have hE : (T + 2 * R) ^ (-a * p) ≤ lifespanWeightE p a 0 R T :=
      rpow_neg_mul_le_lifespanWeightE (b := 0) ha0 hp hR hT
    rw [add_zero] at h1
    calc
      Z ^ (-p * (1 + a)) * ∫ s in A..B, (1 + 2 * s - u) ^ (-(1 : ℝ))
        ≤ Z ^ (-p * (1 + a)) * (2⁻¹ * Real.log Z) :=
          mul_le_mul_of_nonneg_left
            (h1.trans (mul_le_mul_of_nonneg_left hlog_Z (by norm_num)))
            (Real.rpow_nonneg (by linarith) _)
      _ = 2⁻¹ * (Z ^ (-p * (1 + a)) * Real.log Z) := by ring
      _ ≤ 2⁻¹ * (p⁻¹ * (2 ^ (-a * p) * lifespanWeightE p a 0 R T)) :=
          mul_le_mul_of_nonneg_left
            (hcomb.trans (mul_le_mul_of_nonneg_left
              (hZ_le.trans (mul_le_mul_of_nonneg_left hE (by positivity)))
              (inv_nonneg.mpr hp0.le)))
            (by norm_num)
      _ = 2⁻¹ * p⁻¹ * 2 ^ (-a * p) * lifespanWeightE p a 0 R T := by ring
  · rw [ite_eq_left hb_pos]
    have h1 : ∫ s in A..B, (1 + 2 * s - u) ^ (-(1 + b)) ≤ (2 * b)⁻¹ := by
      refine (hint.1 (by linarith)).trans_eq ?_
      congr 1
      ring
    have hZ_le : Z ^ (-p * (1 + a)) ≤ (2 * (T + 2 * R)) ^ (-p * (1 + a)) :=
      Real.rpow_le_rpow (by linarith) hZT hpa_pos.le
    rw [Real.mul_rpow (by norm_num) (by linarith)] at hZ_le
    have hT_le : (T + 2 * R) ^ (-p * (1 + a)) ≤ (T + 2 * R) ^ (-a * p) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    have hE : (T + 2 * R) ^ (-p * (1 + a)) ≤ lifespanWeightE p a b R T :=
      hT_le.trans (rpow_neg_mul_le_lifespanWeightE (b := b) ha0 hp hR hT)
    calc
      Z ^ (-p * (1 + a)) * ∫ s in A..B, (1 + 2 * s - u) ^ (-(1 + b))
        ≤ Z ^ (-p * (1 + a)) * (2 * b)⁻¹ :=
          mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg (by linarith) _)
      _ ≤ (2 ^ (-p * (1 + a)) * lifespanWeightE p a b R T) * (2 * b)⁻¹ :=
          mul_le_mul_of_nonneg_right (hZ_le.trans (mul_le_mul_of_nonneg_left hE (by positivity)))
            (inv_nonneg.mpr (by linarith))
      _ = (2 * b)⁻¹ * 2 ^ (-p * (1 + a)) * lifespanWeightE p a b R T := by ring

lemma charNormWeight_le_of_cone {R a x t : ℝ} (hR : 1 ≤ R) (hx : 0 ≤ x)
    (htx : R ≤ t - x) :
    charNormWeight R a x t ≤
      (if a = 0 then max 1 (Real.log 2)⁻¹ else 1) *
        (if a < -1 then (1 + t + x) ^ (1 + a) else (1 + t - x) ^ (1 + a)) := by
  have h1tx : 1 ≤ 1 + t - x := by linarith
  have htxR : 2 ≤ t + x + 2 * R := by linarith
  rcases lt_or_ge a (-1) with ha1 | ha1
  · have ha_ne0 : a ≠ 0 := by linarith
    have hnot0 : ¬ (0 < a) := by linarith
    rw [ite_eq_right ha_ne0, ite_eq_left ha1, one_mul, charNormWeight_def, abs_of_nonneg hx]
    rcases eq_or_lt_of_le htx with htx_eq | hlt
    · have hnot : ¬ (R < t - x) := by linarith
      rw [ite_eq_right hnot, ite_eq_right hnot0, ite_eq_right ha_ne0]
      have h1 : (t + x + R) ^ a ≤ (1 + t + x) ^ a :=
        Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by linarith)
      exact h1.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))
    · rw [ite_eq_left hlt, ite_eq_left ha1]
  · rw [ite_eq_right (not_lt.mpr ha1)]
    rcases eq_or_ne a 0 with rfl | ha0
    · simp only [↓reduceIte, add_zero, Real.rpow_one]
      rw [charNormWeight_def, abs_of_nonneg hx]
      rcases eq_or_lt_of_le htx with htx_eq | hlt
      · have hnot : ¬ (R < t - x) := by linarith
        rw [ite_eq_right hnot, ite_eq_right (lt_irrefl 0)]
        simp only [↓reduceIte]
        have hlog : (Real.log (t + x + 2 * R))⁻¹ ≤ (Real.log 2)⁻¹ :=
          inv_anti₀ (Real.log_pos (by norm_num)) (Real.log_le_log (by norm_num) htxR)
        exact (hlog.trans (le_max_right _ _)).trans (le_mul_of_one_le_right (by positivity) h1tx)
      · rw [ite_eq_left hlt]
        split_ifs
        · exfalso; linarith
        · have hmax : (1 : ℝ) ≤ max 1 (Real.log 2)⁻¹ := le_max_left _ _
          have hnonneg : 0 ≤ 1 + t - x := by linarith
          simpa using mul_le_mul_of_nonneg_right hmax hnonneg
    · rw [ite_eq_right ha0, one_mul, charNormWeight_def, abs_of_nonneg hx]
      rcases eq_or_lt_of_le htx with htx_eq | hlt
      · have hnot : ¬ (R < t - x) := by linarith
        rcases lt_or_gt_of_ne ha0 with ha_neg | ha_pos
        · have hnot0 : ¬ (0 < a) := by linarith
          rw [ite_eq_right hnot, ite_eq_right hnot0, ite_eq_right ha0]
          have hle1 : (t + x + R) ^ a ≤ 1 :=
            Real.rpow_le_one_of_one_le_of_nonpos (by linarith) ha_neg.le
          have hge1 : 1 ≤ (1 + t - x) ^ (1 + a) := Real.one_le_rpow h1tx (by linarith)
          exact hle1.trans hge1
        · rw [ite_eq_right hnot, ite_eq_left ha_pos]
          exact Real.one_le_rpow h1tx (by linarith)
      · rw [ite_eq_left hlt, ite_eq_right (not_lt.mpr ha1)]

lemma charNormWeight_le_of_strip {R a x t : ℝ} (hR : 1 ≤ R) (ht : 0 ≤ t) (hx : 0 ≤ x)
    (htx : t - x ≤ R) :
    charNormWeight R a x t ≤ max 1 (Real.log 2)⁻¹ := by
  have hnot : ¬ (R < t - x) := not_lt.mpr htx
  have h2 : 2 ≤ t + x + 2 * R := by linarith
  have h1 : 1 ≤ t + x + R := by linarith
  rw [charNormWeight_def, abs_of_nonneg hx, ite_eq_right hnot]
  split_ifs with ha_pos ha0
  · exact le_max_left _ _
  · have hlog : (Real.log (t + x + 2 * R))⁻¹ ≤ (Real.log 2)⁻¹ :=
      inv_anti₀ (Real.log_pos (by norm_num)) (Real.log_le_log (by norm_num) h2)
    exact hlog.trans (le_max_right _ _)
  · have ha_neg : a < 0 := lt_of_le_of_ne (not_lt.mp ha_pos) ha0
    exact (Real.rpow_le_one_of_one_le_of_nonpos h1 ha_neg.le).trans (le_max_left _ _)

lemma charNormWeight_mul_inv_add_le {R a x t : ℝ} (hR : 1 ≤ R) (ht : 0 ≤ t) (hx : 0 ≤ x) :
    charNormWeight R a x t * (1 + t + x) ^ (-(1 + a)) ≤ max 1 (Real.log 2)⁻¹ := by
  have h1tx_pos : 0 < 1 + t + x := by linarith
  have h1tx_ge1 : 1 ≤ 1 + t + x := by linarith
  rcases le_or_gt (t - x) R with hstrip | hcone
  · have hw : charNormWeight R a x t ≤ max 1 (Real.log 2)⁻¹ :=
      charNormWeight_le_of_strip hR ht hx hstrip
    rcases le_total (1 + a) 0 with h1a | h1a
    · have hle_R : (t + x + R) ^ a ≤ (1 + t + x) ^ (1 + a) := by
        rcases lt_or_eq_of_le h1a with hlt | heq
        · have ha_neg : a < 0 := by linarith
          exact (Real.rpow_le_rpow_of_nonpos h1tx_pos (by linarith) ha_neg.le).trans
            (Real.rpow_le_rpow_of_exponent_le h1tx_ge1 (by linarith))
        · have ha : a = -1 := by linarith
          rw [ha, Real.rpow_neg_one]
          have hexp : 1 + (-1 : ℝ) = 0 := by ring
          rw [hexp, Real.rpow_zero]
          exact inv_le_one_of_one_le₀ (by linarith)
      have hw_le : charNormWeight R a x t ≤ max 1 (Real.log 2)⁻¹ * (1 + t + x) ^ (1 + a) := by
        have hnot : ¬ (R < t - x) := not_lt.mpr hstrip
        have hnot0 : ¬ (0 < a) := by linarith
        have ha_ne0 : a ≠ 0 := by linarith
        rw [charNormWeight_def, abs_of_nonneg hx, ite_eq_right hnot, ite_eq_right hnot0,
          ite_eq_right ha_ne0]
        exact hle_R.trans (le_mul_of_one_le_left (Real.rpow_nonneg h1tx_pos.le _)
          (le_max_left _ _))
      calc
        charNormWeight R a x t * (1 + t + x) ^ (-(1 + a))
          ≤ (max 1 (Real.log 2)⁻¹ * (1 + t + x) ^ (1 + a)) * (1 + t + x) ^ (-(1 + a)) :=
            mul_le_mul_of_nonneg_right hw_le (Real.rpow_nonneg h1tx_pos.le _)
        _ = max 1 (Real.log 2)⁻¹ * ((1 + t + x) ^ (1 + a) * (1 + t + x) ^ (-(1 + a))) := by ring
        _ = max 1 (Real.log 2)⁻¹ := by
            rw [← Real.rpow_add h1tx_pos, add_neg_cancel, Real.rpow_zero, mul_one]
    · have hinv_le1 : (1 + t + x) ^ (-(1 + a)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos h1tx_ge1 (by linarith)
      calc
        charNormWeight R a x t * (1 + t + x) ^ (-(1 + a))
          ≤ max 1 (Real.log 2)⁻¹ * 1 :=
            mul_le_mul hw hinv_le1 (Real.rpow_nonneg h1tx_pos.le _) (by positivity)
        _ = max 1 (Real.log 2)⁻¹ := mul_one _
  · have hw := charNormWeight_le_of_cone (a := a) hR hx hcone.le
    have hpow_le : (if a < -1 then (1 + t + x) ^ (1 + a) else (1 + t - x) ^ (1 + a)) ≤
        (1 + t + x) ^ (1 + a) := by
      split_ifs with ha1
      · exact le_rfl
      · exact Real.rpow_le_rpow (by linarith) (by linarith) (by linarith)
    have hca : (if a = 0 then max 1 (Real.log 2)⁻¹ else 1) ≤ max 1 (Real.log 2)⁻¹ := by
      split_ifs <;> simp
    have hw_le : charNormWeight R a x t ≤ max 1 (Real.log 2)⁻¹ * (1 + t + x) ^ (1 + a) :=
      hw.trans (mul_le_mul hca hpow_le
        (by split_ifs <;> exact Real.rpow_nonneg (by linarith) _) (by positivity))
    calc
      charNormWeight R a x t * (1 + t + x) ^ (-(1 + a))
        ≤ (max 1 (Real.log 2)⁻¹ * (1 + t + x) ^ (1 + a)) * (1 + t + x) ^ (-(1 + a)) :=
          mul_le_mul_of_nonneg_right hw_le (Real.rpow_nonneg h1tx_pos.le _)
      _ = max 1 (Real.log 2)⁻¹ * ((1 + t + x) ^ (1 + a) * (1 + t + x) ^ (-(1 + a))) := by ring
      _ = max 1 (Real.log 2)⁻¹ := by
          rw [← Real.rpow_add h1tx_pos, add_neg_cancel, Real.rpow_zero, mul_one]

end WeightDominance

end Papers.arxiv_2211_12295

end
