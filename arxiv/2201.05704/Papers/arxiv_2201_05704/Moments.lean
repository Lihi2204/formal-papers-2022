module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ethan Patrick White, "Erd\H{o}s' minimum
   overlap problem", arXiv:2201.05704 (v1), https://arxiv.org/abs/2201.05704. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Papers.arxiv_2201_05704.Defs
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Benchmark Densities, Moments, Variance, and Moser–Murdeshwar Bound

This module formalizes the concrete benchmark density witnesses, first and second moment identities,
the variance upper bound `≤ 2 / 3`, the bathtub variance lower bound `1 / (12 μ^2)`, and the
Moser–Murdeshwar bound `1 / √8 ≤ μ` for Erdős' minimum overlap problem (`arXiv:2201.05704v1`) under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2201_05704.overlapFunction_constHalfDensity`,
  `Papers.arxiv_2201_05704.overlapSupNorm_constHalfDensity`,
  `Papers.arxiv_2201_05704.minOverlapConstant_le_half`: exact tent profile and `μ ≤ 1 / 2`.
* `Papers.arxiv_2201_05704.middleHalfIndicator`, `Papers.arxiv_2201_05704.leftHalfIndicator`:
  explicit symmetric and asymmetric admissible indicator densities with closed-form overlaps.
* `Papers.arxiv_2201_05704.meanDensity`, `Papers.arxiv_2201_05704.meanOverlap`: first moments
  `E(f)` and `E(M)`, with `meanOverlap_eq_neg_two_mul_meanDensity` and `|E(M)| ≤ 1`.
* `Papers.arxiv_2201_05704.integral_sq_mul_overlapFunction`: second-moment identity
  `∫_{-2}^2 x^2 M(x) dx = 2 / 3 + E(M)^2 / 2`.
* `Papers.arxiv_2201_05704.variance_overlapFunction_le_two_thirds`: variance upper bound `2 / 3`.
* `Papers.arxiv_2201_05704.one_div_twelve_mul_sq_le_variance`: bathtub variance lower bound.
* `Papers.arxiv_2201_05704.one_div_sqrt_eight_le_minOverlapConstant`: Moser–Murdeshwar bound
  `1 / √8 ≤ μ`.

## Source correspondence

* Section 2 (`minimum_overlap_7.tex`, lines 115–119, ): variance bound `≤ 2 / 3`,
  centered box comparison `M̃`, and Moser–Murdeshwar bound `1 / √8 ≤ μ`.
* Section 3.2 (`minimum_overlap_7.tex`, lines 271–293, ): exact second-moment
  identity `∫_{-2}^2 x^2 M(x) dx = 2 / 3 + E(M)^2 / 2`.
* Section 5 (`minimum_overlap_7.tex`, lines 508–511): mean symmetry laws and `|E(M)| ≤ 2`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2201_05704

open MeasureTheory

/-! ### Concrete intended-domain admissible density witnesses -/

private lemma integral_indicator_Icc_Icc (a b c d : ℝ) (hab : a ≤ b) :
    ∫ t in a..b, Set.indicator (Set.Icc c d) (fun _ ↦ (1 : ℝ)) t =
      max 0 (min b d - max a c) := by
  rw [intervalIntegral.integral_of_le hab, MeasureTheory.integral_indicator measurableSet_Icc,
    setIntegral_const, smul_eq_mul, mul_one, Measure.real_def,
    Measure.restrict_apply measurableSet_Icc]
  have hinter : Set.Icc c d ∩ Set.Ioc a b =ᵐ[volume] Set.Ioc (max a c) (min b d) := by
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton c)] with t ht
    have hne : t ≠ c := ht
    exact ⟨fun ⟨⟨hct, htd⟩, ⟨hat, htb⟩⟩ ↦
      ⟨max_lt hat (lt_of_le_of_ne hct (Ne.symm hne)), le_min htb htd⟩,
      fun ⟨h1, h2⟩ ↦ ⟨⟨(max_lt_iff.mp h1).2.le, (le_min_iff.mp h2).2⟩,
        ⟨(max_lt_iff.mp h1).1, (le_min_iff.mp h2).1⟩⟩⟩
  rw [measure_congr hinter, Real.volume_Ioc]
  rcases le_or_gt (max a c) (min b d) with hle | hgt
  · rw [ENNReal.toReal_ofReal (sub_nonneg.mpr hle), max_eq_right (sub_nonneg.mpr hle)]
  · rw [ENNReal.ofReal_eq_zero.mpr (sub_nonpos.mpr hgt.le), ENNReal.toReal_zero,
      max_eq_left (sub_nonpos.mpr hgt.le)]

private lemma intervalIntegrable_mono_Icc {g : ℝ → ℝ} (a b c d : ℝ)
    (hg : IntervalIntegrable g volume a b) (hab : a ≤ b) (hcd : c ≤ d) (hac : a ≤ c) (hdb : d ≤ b) :
    IntervalIntegrable g volume c d :=
  hg.mono_set (by rw [Set.uIcc_of_le hcd, Set.uIcc_of_le hab]; exact Set.Icc_subset_Icc hac hdb)

/-- Explicit closed form of `overlapFunction constHalfDensity x`: a tent function equal to
`max 0 ((2 - |x|) / 4)` for all `x : ℝ`. -/
theorem overlapFunction_constHalfDensity (x : ℝ) :
    overlapFunction constHalfDensity x = max 0 ((2 - |x|) / 4) := by
  rw [overlapFunction_apply]
  have hcongr : ∫ t in (-1 : ℝ)..1,
        constHalfDensity t * complementaryDensity constHalfDensity (x + t) =
      (1 / 4 : ℝ) * ∫ t in (-1 : ℝ)..1,
        Set.indicator (Set.Icc (-1 - x) (1 - x)) (fun _ ↦ (1 : ℝ)) t := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le (by norm_num)] at ht
    by_cases hxt : x + t ∈ Set.Icc (-1 : ℝ) 1
    · have ht' : t ∈ Set.Icc (-1 - x) (1 - x) := ⟨by linarith [hxt.1], by linarith [hxt.2]⟩
      rw [complementaryDensity_of_mem _ hxt, constHalfDensity_def, Set.indicator_of_mem ht,
        Set.indicator_of_mem hxt, Set.indicator_of_mem ht']; norm_num
    · rw [complementaryDensity_of_notMem _ hxt,
        Set.indicator_of_notMem (fun h ↦ hxt ⟨by linarith [h.1], by linarith [h.2]⟩),
        mul_zero, mul_zero]
  rw [hcongr, integral_indicator_Icc_Icc _ _ _ _ (by norm_num)]
  rcases le_or_gt 0 x with hx0 | hx0
  · rw [abs_of_nonneg hx0, min_eq_right (by linarith : 1 - x ≤ 1),
      max_eq_left (by linarith : -1 - x ≤ -1)]
    rcases le_or_gt x 2 with hx2 | hx2 <;>
      [rw [max_eq_right (by linarith), max_eq_right (by linarith)];
       rw [max_eq_left (by linarith), max_eq_left (by linarith)]] <;> ring
  · rw [abs_of_neg hx0, min_eq_left (by linarith : (1 : ℝ) ≤ 1 - x),
      max_eq_right (by linarith : (-1 : ℝ) ≤ -1 - x)]
    rcases le_or_gt (-2 : ℝ) x with hx2 | hx2 <;>
      [rw [max_eq_right (by linarith), max_eq_right (by linarith)];
       rw [max_eq_left (by linarith), max_eq_left (by linarith)]] <;> ring

/-- The overlap sup-norm of `constHalfDensity` equals `1 / 2`. -/
theorem overlapSupNorm_constHalfDensity : overlapSupNorm constHalfDensity = 1 / 2 := by
  refine le_antisymm ((overlapSupNorm_le_iff isAdmissibleDensity_constHalfDensity).mpr fun x _ ↦ ?_)
    (by have h0 := overlapFunction_le_overlapSupNorm isAdmissibleDensity_constHalfDensity
          (x := 0) (by norm_num)
        rw [overlapFunction_constHalfDensity] at h0; norm_num at h0; exact h0)
  rw [overlapFunction_constHalfDensity]; exact max_le (by norm_num) (by linarith [abs_nonneg x])

/-- Elementary upper bound `minOverlapConstant ≤ 1 / 2`. -/
theorem minOverlapConstant_le_half : minOverlapConstant ≤ 1 / 2 :=
  overlapSupNorm_constHalfDensity ▸
    minOverlapConstant_le_overlapSupNorm isAdmissibleDensity_constHalfDensity

/-- Indicator density of the middle interval `[-1 / 2, 1 / 2]`. -/
noncomputable def middleHalfIndicator : ℝ → ℝ :=
  Set.indicator (Set.Icc (-1 / 2 : ℝ) (1 / 2)) (fun _ ↦ (1 : ℝ))

theorem middleHalfIndicator_def :
    middleHalfIndicator = Set.indicator (Set.Icc (-1 / 2 : ℝ) (1 / 2)) (fun _ ↦ (1 : ℝ)) := by rfl

/-- `middleHalfIndicator` is an admissible density on `[-1, 1]`. -/
theorem isAdmissibleDensity_middleHalfIndicator : IsAdmissibleDensity middleHalfIndicator := by
  rw [isAdmissibleDensity_iff]
  refine ⟨measurable_const.indicator measurableSet_Icc, fun x _ ↦ ?_, ?_⟩
  · by_cases hx : x ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)
    · rw [middleHalfIndicator_def, Set.indicator_of_mem hx]; exact ⟨by norm_num, by norm_num⟩
    · rw [middleHalfIndicator_def, Set.indicator_of_notMem hx]; exact ⟨by norm_num, by norm_num⟩
  · rw [middleHalfIndicator_def, integral_indicator_Icc_Icc _ _ _ _ (by norm_num)]; norm_num

/-- `overlapFunction middleHalfIndicator` is an even function on `ℝ`. -/
theorem overlapFunction_middleHalfIndicator_even (x : ℝ) :
    overlapFunction middleHalfIndicator (-x) = overlapFunction middleHalfIndicator x := by
  refine overlapFunction_even_of_even (fun y _ ↦ ?_) x
  by_cases hy : y ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)
  · have hny : -y ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) := ⟨by linarith [hy.2], by linarith [hy.1]⟩
    rw [middleHalfIndicator_def, Set.indicator_of_mem hny, Set.indicator_of_mem hy]
  · rw [middleHalfIndicator_def,
      Set.indicator_of_notMem (fun h ↦ hy ⟨by linarith [h.2], by linarith [h.1]⟩),
      Set.indicator_of_notMem hy]

/-- Explicit closed form of `overlapFunction middleHalfIndicator x` for `x ≥ 0`. -/
theorem overlapFunction_middleHalfIndicator_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    overlapFunction middleHalfIndicator x =
      max 0 (min (1 / 2 : ℝ) (1 - x) - max (-1 / 2 : ℝ) (1 / 2 - x)) := by
  rw [overlapFunction_apply, intervalIntegral.integral_of_le (by norm_num)]
  have heq : ∀ᵐ t ∂volume, t ∈ Set.Ioc (-1 : ℝ) 1 →
      middleHalfIndicator t * complementaryDensity middleHalfIndicator (x + t) =
        Set.indicator (Set.Icc (max (-1 / 2 : ℝ) (1 / 2 - x)) (min (1 / 2 : ℝ) (1 - x)))
          (fun _ ↦ (1 : ℝ)) t := by
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (-1 / 2 : ℝ)),
      compl_mem_ae_iff.mpr (measure_singleton (1 / 2 - x))] with t ht1 ht2 _
    have ht_ne1 : t ≠ -1 / 2 := ht1
    have ht_ne2 : t ≠ 1 / 2 - x := ht2
    let J := Set.Icc (max (-1 / 2 : ℝ) (1 / 2 - x)) (min (1 / 2 : ℝ) (1 - x))
    by_cases hmid : t ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)
    · have ht_gt : -1 / 2 < t := lt_of_le_of_ne hmid.1 (Ne.symm ht_ne1)
      have h1 : middleHalfIndicator t = 1 := by
        rw [middleHalfIndicator_def, Set.indicator_of_mem hmid]
      rw [h1, one_mul]
      by_cases hxt1 : x + t ≤ 1
      · rw [complementaryDensity_of_mem _ ⟨by linarith, hxt1⟩, middleHalfIndicator_def]
        by_cases hxt_half : x + t ≤ 1 / 2
        · have hlt : x + t < 1 / 2 := lt_of_le_of_ne hxt_half (fun h ↦ ht_ne2 (by linarith))
          have hxt_mid : x + t ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) := ⟨by linarith, hxt_half⟩
          have hnotJ : t ∉ J := fun h ↦ by linarith [(le_max_right _ _).trans h.1]
          rw [Set.indicator_of_mem hxt_mid, Set.indicator_of_notMem hnotJ, sub_self]
        · push Not at hxt_half
          have hnot_mid : x + t ∉ Set.Icc (-1 / 2 : ℝ) (1 / 2) := fun h ↦ by linarith [h.2]
          have hJ : t ∈ J := ⟨max_le hmid.1 (by linarith), le_min hmid.2 (by linarith)⟩
          rw [Set.indicator_of_notMem hnot_mid, Set.indicator_of_mem hJ, sub_zero]
      · push Not at hxt1
        have hnotJ : t ∉ J := fun h ↦ by linarith [h.2.trans (min_le_right _ _)]
        rw [complementaryDensity_of_notMem _ (fun h ↦ by linarith [h.2]),
          Set.indicator_of_notMem hnotJ]
    · have hnotJ : t ∉ J := fun h ↦ hmid ⟨(le_max_left _ _).trans h.1, h.2.trans (min_le_left _ _)⟩
      rw [middleHalfIndicator_def, Set.indicator_of_notMem hmid, zero_mul,
        Set.indicator_of_notMem hnotJ]
  rw [setIntegral_congr_ae measurableSet_Ioc heq,
    ← intervalIntegral.integral_of_le (by norm_num),
    integral_indicator_Icc_Icc _ _ _ _ (by norm_num),
    min_eq_right ((min_le_left (1 / 2 : ℝ) (1 - x)).trans (by norm_num)),
    max_eq_right ((by norm_num : (-1 : ℝ) ≤ -1 / 2).trans (le_max_left _ (1 / 2 - x)))]

/-- The overlap sup-norm of `middleHalfIndicator` equals `1 / 2`. -/
theorem overlapSupNorm_middleHalfIndicator : overlapSupNorm middleHalfIndicator = 1 / 2 := by
  apply le_antisymm
  · rw [overlapSupNorm_le_iff isAdmissibleDensity_middleHalfIndicator]
    have hnonneg : ∀ y : ℝ, 0 ≤ y → overlapFunction middleHalfIndicator y ≤ 1 / 2 := fun y hy ↦ by
      rw [overlapFunction_middleHalfIndicator_of_nonneg hy]
      exact max_le (by norm_num)
        (by linarith [min_le_right (1 / 2 : ℝ) (1 - y), le_max_right (-1 / 2 : ℝ) (1 / 2 - y)])
    intro x _
    rcases le_or_gt 0 x with hx | hx
    · exact hnonneg x hx
    · rw [← overlapFunction_middleHalfIndicator_even x]; exact hnonneg (-x) (by linarith)
  · have hhalf := overlapFunction_le_overlapSupNorm isAdmissibleDensity_middleHalfIndicator
      (x := 1 / 2) (by norm_num)
    rw [overlapFunction_middleHalfIndicator_of_nonneg (by norm_num)] at hhalf
    norm_num at hhalf; exact hhalf

/-- Indicator density of the left half-interval `[-1, 0]`. -/
noncomputable def leftHalfIndicator : ℝ → ℝ :=
  Set.indicator (Set.Icc (-1 : ℝ) 0) (fun _ ↦ (1 : ℝ))

theorem leftHalfIndicator_def :
    leftHalfIndicator = Set.indicator (Set.Icc (-1 : ℝ) 0) (fun _ ↦ (1 : ℝ)) := by rfl

/-- `leftHalfIndicator` is an admissible density on `[-1, 1]`. -/
theorem isAdmissibleDensity_leftHalfIndicator : IsAdmissibleDensity leftHalfIndicator := by
  rw [isAdmissibleDensity_iff]
  refine ⟨measurable_const.indicator measurableSet_Icc, fun x _ ↦ ?_, ?_⟩
  · by_cases hx : x ∈ Set.Icc (-1 : ℝ) 0
    · rw [leftHalfIndicator_def, Set.indicator_of_mem hx]; exact ⟨by norm_num, by norm_num⟩
    · rw [leftHalfIndicator_def, Set.indicator_of_notMem hx]; exact ⟨by norm_num, by norm_num⟩
  · rw [leftHalfIndicator_def, integral_indicator_Icc_Icc _ _ _ _ (by norm_num)]; norm_num

/-- Explicit closed form of `overlapFunction leftHalfIndicator x`: equal to `0` for `x ≤ 0` and
`max 0 (1 - |x - 1|)` for `x ≥ 0`. -/
theorem overlapFunction_leftHalfIndicator (x : ℝ) :
    overlapFunction leftHalfIndicator x = if x ≤ 0 then 0 else max 0 (1 - |x - 1|) := by
  rw [overlapFunction_apply, intervalIntegral.integral_of_le (by norm_num)]
  have heq : ∀ᵐ t ∂volume, t ∈ Set.Ioc (-1 : ℝ) 1 →
      leftHalfIndicator t * complementaryDensity leftHalfIndicator (x + t) =
        Set.indicator (Set.Icc (max (-1 : ℝ) (-x)) (min (0 : ℝ) (1 - x))) (fun _ ↦ (1 : ℝ)) t := by
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (-x))] with t ht _
    have ht_ne : t ≠ -x := ht
    let J := Set.Icc (max (-1 : ℝ) (-x)) (min (0 : ℝ) (1 - x))
    by_cases hleft : t ∈ Set.Icc (-1 : ℝ) 0
    · have h1 : leftHalfIndicator t = 1 := by rw [leftHalfIndicator_def, Set.indicator_of_mem hleft]
      rw [h1, one_mul]
      by_cases hxt_pos : 0 < x + t
      · by_cases hxt1 : x + t ≤ 1
        · have hnot_l : x + t ∉ Set.Icc (-1 : ℝ) 0 := fun h ↦ by linarith [h.2]
          have hJ : t ∈ J := ⟨max_le hleft.1 (by linarith), le_min hleft.2 (by linarith)⟩
          rw [complementaryDensity_of_mem _ ⟨by linarith, hxt1⟩, leftHalfIndicator_def,
            Set.indicator_of_notMem hnot_l, Set.indicator_of_mem hJ, sub_zero]
        · push Not at hxt1
          have hnotJ : t ∉ J := fun h ↦ by linarith [h.2.trans (min_le_right _ _)]
          rw [complementaryDensity_of_notMem _ (fun h ↦ by linarith [h.2]),
            Set.indicator_of_notMem hnotJ]
      · push Not at hxt_pos
        have hlt0 : x + t < 0 := lt_of_le_of_ne hxt_pos (fun h ↦ ht_ne (by linarith))
        have hnotJ : t ∉ J := fun h ↦ by linarith [(le_max_right _ _).trans h.1]
        by_cases hxtm1 : -1 ≤ x + t
        · have hxt_l : x + t ∈ Set.Icc (-1 : ℝ) 0 := ⟨hxtm1, hxt_pos⟩
          rw [complementaryDensity_of_mem _ ⟨hxtm1, by linarith⟩, leftHalfIndicator_def,
            Set.indicator_of_mem hxt_l, Set.indicator_of_notMem hnotJ, sub_self]
        · push Not at hxtm1
          rw [complementaryDensity_of_notMem _ (fun h ↦ by linarith [h.1]),
            Set.indicator_of_notMem hnotJ]
    · have hnotJ : t ∉ J := fun h ↦ hleft ⟨(le_max_left _ _).trans h.1, h.2.trans (min_le_left _ _)⟩
      rw [leftHalfIndicator_def, Set.indicator_of_notMem hleft, zero_mul,
        Set.indicator_of_notMem hnotJ]
  rw [setIntegral_congr_ae measurableSet_Ioc heq,
    ← intervalIntegral.integral_of_le (by norm_num),
    integral_indicator_Icc_Icc _ _ _ _ (by norm_num),
    min_eq_right ((min_le_left (0 : ℝ) (1 - x)).trans (by norm_num)),
    max_eq_right (le_max_left (-1 : ℝ) (-x))]
  split_ifs with hx0
  · rw [min_eq_left (by linarith : (0 : ℝ) ≤ 1 - x),
      max_eq_right (by linarith : (-1 : ℝ) ≤ -x), max_eq_left (by linarith)]
  · push Not at hx0
    rcases le_or_gt x 1 with hx1 | hx1
    · rw [abs_of_nonpos (by linarith), min_eq_left (by linarith : (0 : ℝ) ≤ 1 - x),
        max_eq_right (by linarith : (-1 : ℝ) ≤ -x)]
      congr 1; ring
    · rw [abs_of_pos (by linarith), min_eq_right (by linarith : 1 - x ≤ 0),
        max_eq_left (by linarith : -x ≤ -1)]
      congr 1; ring

/-- The overlap sup-norm of `leftHalfIndicator` equals `1`. -/
theorem overlapSupNorm_leftHalfIndicator : overlapSupNorm leftHalfIndicator = 1 := by
  apply le_antisymm (overlapSupNorm_le_one isAdmissibleDensity_leftHalfIndicator)
  have h1 := overlapFunction_le_overlapSupNorm isAdmissibleDensity_leftHalfIndicator
    (x := 1) (by norm_num)
  rw [overlapFunction_leftHalfIndicator] at h1; norm_num at h1; exact h1

/-! ### First and second moments, variance bound, and Moser–Murdeshwar bound -/

/-- First moment (mean) `E(f) = ∫_{-1}^1 x f(x) dx` of a density on `[-1, 1]`. -/
noncomputable def meanDensity (f : ℝ → ℝ) : ℝ :=
  ∫ x in (-1 : ℝ)..1, x * f x

theorem meanDensity_def (f : ℝ → ℝ) :
    meanDensity f = ∫ x in (-1 : ℝ)..1, x * f x := by rfl

/-- First moment (mean) `E(M) = ∫_{-2}^2 x M(x) dx` of an overlap function on `[-2, 2]`. -/
noncomputable def meanOverlap (M : ℝ → ℝ) : ℝ :=
  ∫ x in (-2 : ℝ)..2, x * M x

theorem meanOverlap_def (M : ℝ → ℝ) :
    meanOverlap M = ∫ x in (-2 : ℝ)..2, x * M x := by rfl

private lemma intervalIntegrable_pow_mul_admissible {f : ℝ → ℝ} (hf : IsAdmissibleDensity f)
    (k : ℕ) : IntervalIntegrable (fun x ↦ x ^ k * f x) volume (-1) 1 := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)]
  refine IntegrableOn.of_bound measure_Icc_lt_top
    ((measurable_id.pow_const k).mul hf.measurable).aestronglyMeasurable 1 ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
  obtain ⟨hf0, hf1⟩ := hf.mem_Icc hx
  have hx1 : |x| ^ k ≤ 1 := pow_le_one₀ (abs_nonneg x) (abs_le.mpr hx)
  rw [norm_mul, Real.norm_eq_abs, abs_pow, Real.norm_of_nonneg hf0]
  nlinarith [pow_nonneg (abs_nonneg x) k]

private lemma intervalIntegrable_pow_shift_complementary {f : ℝ → ℝ} (hf : IsAdmissibleDensity f)
    (t : ℝ) (k : ℕ) :
    IntervalIntegrable (fun x ↦ (x + t) ^ k * complementaryDensity f (x + t)) volume (-2) 2 := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)]
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (-2 : ℝ)) (b := 2)).exists_bound_of_continuousOn
    ((continuous_id.add continuous_const).pow k).continuousOn
  refine IntegrableOn.of_bound measure_Icc_lt_top
    (((measurable_id.add_const t).pow_const k).mul
      ((measurable_complementaryDensity hf.measurable).comp
        (measurable_id.add_const t))).aestronglyMeasurable C ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
  obtain ⟨h0, h1⟩ := complementaryDensity_bounds hf (x + t)
  rw [norm_mul, Real.norm_of_nonneg h0]
  exact (mul_le_of_le_one_right (norm_nonneg _) h1).trans (hC x hx)

/-- For any admissible density `f`, `meanDensity (complementaryDensity f) = -meanDensity f`. -/
theorem meanDensity_complementaryDensity {f : ℝ → ℝ} (hf : IsAdmissibleDensity f) :
    meanDensity (complementaryDensity f) = -meanDensity f := by
  rw [meanDensity_def, meanDensity_def]
  have hcongr : ∫ x in (-1 : ℝ)..1, x * complementaryDensity f x =
      ∫ x in (-1 : ℝ)..1, (x - x * f x) :=
    intervalIntegral.integral_congr fun x hx ↦ by
      rw [complementaryDensity_of_mem f (by rwa [Set.uIcc_of_le (by norm_num)] at hx)]; ring
  have hx_int : IntervalIntegrable (fun x : ℝ ↦ x) volume (-1) 1 :=
    continuous_id.intervalIntegrable _ _
  have hxf_int : IntervalIntegrable (fun x ↦ x * f x) volume (-1) 1 := by
    simpa using intervalIntegrable_pow_mul_admissible hf 1
  rw [hcongr, intervalIntegral.integral_sub hx_int hxf_int, integral_id]; norm_num

/-- First-moment difference identity `E(M) = E(g) - E(f)` for `M = overlapFunction f`. -/
theorem meanOverlap_eq_sub {f : ℝ → ℝ} (hf : IsAdmissibleDensity f) :
    meanOverlap (overlapFunction f) =
      meanDensity (complementaryDensity f) - meanDensity f := by
  rw [meanOverlap_def]
  have hswap : ∫ x in (-2 : ℝ)..2, x * overlapFunction f x =
      ∫ t in (-1 : ℝ)..1, ∫ x in (-2 : ℝ)..2, x * (f t * complementaryDensity f (x + t)) := by
    simp_rw [overlapFunction_apply, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral_intervalIntegral_swap (integrableOn_prod_overlap hf id continuous_id)
  rw [hswap]
  have hinner : ∀ t ∈ Set.uIcc (-1 : ℝ) 1,
      (∫ x in (-2 : ℝ)..2, x * (f t * complementaryDensity f (x + t))) =
        f t * meanDensity (complementaryDensity f) - t * f t := fun t ht ↦ by
    rw [Set.uIcc_of_le (by norm_num)] at ht
    have hg_s : IntervalIntegrable (fun x ↦ complementaryDensity f (x + t)) volume (-2) 2 := by
      simpa using intervalIntegrable_pow_shift_complementary hf t 0
    have hxg_s : IntervalIntegrable
        (fun x ↦ (x + t) * complementaryDensity f (x + t)) volume (-2) 2 := by
      simpa using intervalIntegrable_pow_shift_complementary hf t 1
    rw [show (fun x ↦ x * (f t * complementaryDensity f (x + t))) =
        fun x ↦ f t * ((x + t) * complementaryDensity f (x + t)) -
          (t * f t) * complementaryDensity f (x + t) by ext x; ring,
      intervalIntegral.integral_sub (hxg_s.const_mul _) (hg_s.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    have h0 := integral_shifted_complementary_window (f := f) ht (fun _ ↦ 1)
    simp only [one_mul] at h0
    rw [integral_shifted_complementary_window (f := f) ht (fun u ↦ u), h0,
      integral_complementaryDensity_eq_one hf, mul_one, ← meanDensity_def]
  rw [intervalIntegral.integral_congr hinner]
  have hxf_int : IntervalIntegrable (fun t ↦ t * f t) volume (-1) 1 := by
    simpa using intervalIntegrable_pow_mul_admissible hf 1
  rw [intervalIntegral.integral_sub (hf.intervalIntegrable.mul_const _) hxf_int,
    intervalIntegral.integral_mul_const, hf.integral_eq_one, one_mul, ← meanDensity_def]

/-- First-moment relation `E(M) = -2 * E(f)` for `M = overlapFunction f`. -/
theorem meanOverlap_eq_neg_two_mul_meanDensity {f : ℝ → ℝ} (hf : IsAdmissibleDensity f) :
    meanOverlap (overlapFunction f) = -2 * meanDensity f := by
  rw [meanOverlap_eq_sub hf, meanDensity_complementaryDensity hf]; ring

/-- Sharp bound `|E(f)| ≤ 1 / 2` on the mean of any admissible density `f`. -/
theorem abs_meanDensity_le_half {f : ℝ → ℝ} (hf : IsAdmissibleDensity f) :
    |meanDensity f| ≤ 1 / 2 := by
  rw [abs_le]
  have hxf_int : IntervalIntegrable (fun x ↦ x * f x) volume (-1) 1 := by
    simpa using intervalIntegrable_pow_mul_admissible hf 1
  have hx_int : IntervalIntegrable (fun x : ℝ ↦ x) volume (-1) 1 :=
    continuous_id.intervalIntegrable _ _
  have hxf_l := intervalIntegrable_mono_Icc (-1) 1 (-1) 0 hxf_int
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hxf_r := intervalIntegrable_mono_Icc (-1) 1 0 1 hxf_int
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [meanDensity_def, (intervalIntegral.integral_add_adjacent_intervals hxf_l hxf_r).symm]
  refine ⟨?_, ?_⟩
  · have h1 : (-1 / 2 : ℝ) ≤ ∫ x in (-1 : ℝ)..0, x * f x := by
      rw [show (-1 / 2 : ℝ) = ∫ x in (-1 : ℝ)..0, x by rw [integral_id]; norm_num]
      exact intervalIntegral.integral_mono_on (by norm_num)
        (intervalIntegrable_mono_Icc (-1) 1 (-1) 0 hx_int
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)) hxf_l fun x hx ↦ by
        nlinarith [hx.2, (hf.mem_Icc ⟨hx.1, by linarith [hx.2]⟩).2]
    have h2 : 0 ≤ ∫ x in (0 : ℝ)..1, x * f x :=
      intervalIntegral.integral_nonneg (by norm_num) fun x hx ↦
        mul_nonneg hx.1 (hf.mem_Icc ⟨by linarith [hx.1], hx.2⟩).1
    linarith
  · have h1 : ∫ x in (-1 : ℝ)..0, x * f x ≤ 0 := by
      simpa using intervalIntegral.integral_mono_on (by norm_num) hxf_l
        (intervalIntegrable_const (c := (0 : ℝ))) fun x hx ↦
          mul_nonpos_of_nonpos_of_nonneg hx.2 (hf.mem_Icc ⟨hx.1, by linarith [hx.2]⟩).1
    have h2 : ∫ x in (0 : ℝ)..1, x * f x ≤ 1 / 2 := by
      rw [show (1 / 2 : ℝ) = ∫ x in (0 : ℝ)..1, x by rw [integral_id]; norm_num]
      exact intervalIntegral.integral_mono_on (by norm_num) hxf_r
        (intervalIntegrable_mono_Icc (-1) 1 0 1 hx_int
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)) fun x hx ↦ by
        nlinarith [hx.1, (hf.mem_Icc ⟨by linarith [hx.1], hx.2⟩).2]
    linarith

/-- Sharp bound `|E(M)| ≤ 1` for the mean of `overlapFunction f`. -/
theorem abs_meanOverlap_le_one {f : ℝ → ℝ} (hf : IsAdmissibleDensity f) :
    |meanOverlap (overlapFunction f)| ≤ 1 := by
  rw [meanOverlap_eq_neg_two_mul_meanDensity hf, abs_mul]
  have h := abs_meanDensity_le_half hf; norm_num at *; linarith

/-- Coarse bound `|E(M)| ≤ 2` for the mean of `overlapFunction f`. -/
theorem abs_meanOverlap_le_two {f : ℝ → ℝ} (hf : IsAdmissibleDensity f) :
    |meanOverlap (overlapFunction f)| ≤ 2 := (abs_meanOverlap_le_one hf).trans (by norm_num)

/-- For any even overlap function `M`, `meanOverlap M = 0`. -/
theorem meanOverlap_eq_zero_of_even {M : ℝ → ℝ} (heven : ∀ x, M (-x) = M x) :
    meanOverlap M = 0 := by
  have hneg : -meanOverlap M = meanOverlap M := by
    rw [meanOverlap_def, ← intervalIntegral.integral_neg]
    have hcomp := intervalIntegral.integral_comp_neg (fun u ↦ u * M u) (a := -2) (b := 2)
    simp only [neg_neg, heven] at hcomp
    exact (intervalIntegral.integral_congr fun x _ ↦ by ring).trans hcomp
  linarith

/-- Reflecting `f` negates `meanOverlap (overlapFunction f)`. -/
theorem meanOverlap_reflectDensity (f : ℝ → ℝ) :
    meanOverlap (overlapFunction (reflectDensity f)) = -meanOverlap (overlapFunction f) := by
  simp only [meanOverlap_def, overlapFunction_reflectDensity]
  rw [show (fun x ↦ x * overlapFunction f (-x)) = fun x ↦ -((-x) * overlapFunction f (-x)) by
    ext x; ring, intervalIntegral.integral_neg]
  congr 1; simpa using intervalIntegral.integral_comp_neg
    (fun u ↦ u * overlapFunction f u) (a := -2) (b := 2)

/-- Taking `complementaryDensity f` negates `meanOverlap (overlapFunction f)`. -/
theorem meanOverlap_complementaryDensity (f : ℝ → ℝ) :
    meanOverlap (overlapFunction (complementaryDensity f)) = -meanOverlap (overlapFunction f) := by
  simp only [meanOverlap_def, overlapFunction_complementaryDensity]
  rw [show (fun x ↦ x * overlapFunction f (-x)) = fun x ↦ -((-x) * overlapFunction f (-x)) by
    ext x; ring, intervalIntegral.integral_neg]
  congr 1; simpa using intervalIntegral.integral_comp_neg
    (fun u ↦ u * overlapFunction f u) (a := -2) (b := 2)

/-- Explicit calculation `meanOverlap (overlapFunction leftHalfIndicator) = 1`, showing both
sharpness of `|E(M)| ≤ 1` and a non-even admissible witness. -/
theorem meanOverlap_leftHalfIndicator :
    meanOverlap (overlapFunction leftHalfIndicator) = 1 := by
  rw [meanOverlap_eq_neg_two_mul_meanDensity isAdmissibleDensity_leftHalfIndicator, meanDensity_def]
  have hint : IntervalIntegrable (fun x ↦ x * leftHalfIndicator x) volume (-1) 1 := by
    simpa using intervalIntegrable_pow_mul_admissible isAdmissibleDensity_leftHalfIndicator 1
  have hint_l := intervalIntegrable_mono_Icc (-1) 1 (-1) 0 hint
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hint_r := intervalIntegrable_mono_Icc (-1) 1 0 1 hint
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hleft : ∫ x in (-1 : ℝ)..0, x * leftHalfIndicator x = -1 / 2 := by
    rw [intervalIntegral.integral_congr (g := fun x ↦ x) fun x hx ↦ by
      rw [Set.uIcc_of_le (by norm_num)] at hx
      rw [leftHalfIndicator_def, Set.indicator_of_mem hx, mul_one], integral_id]; norm_num
  have hright : ∫ x in (0 : ℝ)..1, x * leftHalfIndicator x = 0 := by
    rw [intervalIntegral.integral_of_le (by norm_num)]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    change x * leftHalfIndicator x = 0
    rw [leftHalfIndicator_def, Set.indicator_of_notMem (fun h ↦ by linarith [hx.1, h.2]), mul_zero]
  rw [(intervalIntegral.integral_add_adjacent_intervals hint_l hint_r).symm, hleft, hright]
  norm_num

/-- Exact second-moment identity for the overlap function:
`∫_{-2}^2 x^2 M(x) dx = 2 / 3 + E(M)^2 / 2` for every admissible density `f`. -/
theorem integral_sq_mul_overlapFunction {f : ℝ → ℝ} (hf : IsAdmissibleDensity f) :
    ∫ x in (-2 : ℝ)..2, x ^ 2 * overlapFunction f x =
      2 / 3 + (meanOverlap (overlapFunction f)) ^ 2 / 2 := by
  have hswap : ∫ x in (-2 : ℝ)..2, x ^ 2 * overlapFunction f x =
      ∫ t in (-1 : ℝ)..1, ∫ x in (-2 : ℝ)..2, x ^ 2 * (f t * complementaryDensity f (x + t)) := by
    simp_rw [overlapFunction_apply, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral_intervalIntegral_swap
      (integrableOn_prod_overlap hf (fun x ↦ x ^ 2) (continuous_pow 2))
  rw [hswap]
  have hinner : ∀ t ∈ Set.uIcc (-1 : ℝ) 1,
      (∫ x in (-2 : ℝ)..2, x ^ 2 * (f t * complementaryDensity f (x + t))) =
        f t * (∫ u in (-1 : ℝ)..1, u ^ 2 * complementaryDensity f u) -
          (2 * meanDensity (complementaryDensity f)) * (t * f t) + t ^ 2 * f t := fun t ht ↦ by
    rw [Set.uIcc_of_le (by norm_num)] at ht
    have hg_s : IntervalIntegrable (fun x ↦ complementaryDensity f (x + t)) volume (-2) 2 := by
      simpa using intervalIntegrable_pow_shift_complementary hf t 0
    have hxg_s : IntervalIntegrable
        (fun x ↦ (x + t) * complementaryDensity f (x + t)) volume (-2) 2 := by
      simpa using intervalIntegrable_pow_shift_complementary hf t 1
    have hx2g_s := intervalIntegrable_pow_shift_complementary hf t 2
    rw [show (fun x ↦ x ^ 2 * (f t * complementaryDensity f (x + t))) =
        fun x ↦ (f t * ((x + t) ^ 2 * complementaryDensity f (x + t)) -
            (2 * t * f t) * ((x + t) * complementaryDensity f (x + t))) +
          (t ^ 2 * f t) * complementaryDensity f (x + t) by ext x; ring,
      intervalIntegral.integral_add ((hx2g_s.const_mul _).sub (hxg_s.const_mul _))
        (hg_s.const_mul _),
      intervalIntegral.integral_sub (hx2g_s.const_mul _) (hxg_s.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
    have h0 := integral_shifted_complementary_window (f := f) ht (fun _ ↦ 1)
    simp only [one_mul] at h0
    rw [integral_shifted_complementary_window (f := f) ht (fun u ↦ u ^ 2),
      integral_shifted_complementary_window (f := f) ht (fun u ↦ u), h0,
      integral_complementaryDensity_eq_one hf, mul_one, ← meanDensity_def]; ring
  rw [intervalIntegral.integral_congr hinner]
  have htf_int : IntervalIntegrable (fun t ↦ t * f t) volume (-1) 1 := by
    simpa using intervalIntegrable_pow_mul_admissible hf 1
  have ht2f_int := intervalIntegrable_pow_mul_admissible hf 2
  have ht2g_int := intervalIntegrable_pow_mul_admissible hf.complementaryDensity 2
  rw [intervalIntegral.integral_add
      ((hf.intervalIntegrable.mul_const _).sub (htf_int.const_mul _)) ht2f_int,
    intervalIntegral.integral_sub (hf.intervalIntegrable.mul_const _) (htf_int.const_mul _),
    intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul,
    hf.integral_eq_one, one_mul, ← meanDensity_def]
  have hsum_sq : (∫ u in (-1 : ℝ)..1, u ^ 2 * complementaryDensity f u) +
      (∫ t in (-1 : ℝ)..1, t ^ 2 * f t) = 2 / 3 := by
    rw [← intervalIntegral.integral_add ht2g_int ht2f_int,
      intervalIntegral.integral_congr (g := fun u ↦ u ^ 2) fun u hu ↦ by
        rw [Set.uIcc_of_le (by norm_num)] at hu; rw [complementaryDensity_of_mem f hu]; ring,
      integral_pow]; norm_num
  rw [meanDensity_complementaryDensity hf, meanOverlap_eq_neg_two_mul_meanDensity hf]; linarith

/-- Exact variance identity for `overlapFunction f`:
`∫_{-2}^2 (x - E(M))^2 M(x) dx = 2 / 3 - E(M)^2 / 2`. -/
theorem variance_overlapFunction_eq {f : ℝ → ℝ} (hf : IsAdmissibleDensity f) :
    ∫ x in (-2 : ℝ)..2, (x - meanOverlap (overlapFunction f)) ^ 2 * overlapFunction f x =
      2 / 3 - (meanOverlap (overlapFunction f)) ^ 2 / 2 := by
  set E := meanOverlap (overlapFunction f)
  have hM_int := intervalIntegrable_overlapFunction hf (-2) 2
  have hxM_int : IntervalIntegrable (fun x ↦ x * overlapFunction f x) volume (-2) 2 :=
    (continuous_id.mul (continuous_overlapFunction hf)).intervalIntegrable (-2) 2
  have hx2M_int : IntervalIntegrable (fun x ↦ x ^ 2 * overlapFunction f x) volume (-2) 2 :=
    ((continuous_pow 2).mul (continuous_overlapFunction hf)).intervalIntegrable (-2) 2
  rw [show (fun x ↦ (x - E) ^ 2 * overlapFunction f x) =
      fun x ↦ (x ^ 2 * overlapFunction f x - (2 * E) * (x * overlapFunction f x)) +
        E ^ 2 * overlapFunction f x by ext x; ring,
    intervalIntegral.integral_add (hx2M_int.sub (hxM_int.const_mul _)) (hM_int.const_mul _),
    intervalIntegral.integral_sub hx2M_int (hxM_int.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_sq_mul_overlapFunction hf, ← meanOverlap_def, integral_overlapFunction_eq_one hf]
  change (2 / 3 + E ^ 2 / 2 - 2 * E * E) + E ^ 2 * 1 = 2 / 3 - E ^ 2 / 2; ring

/-- Moser–Murdeshwar variance upper bound:
`∫_{-2}^2 (x - E(M))^2 M(x) dx ≤ 2 / 3` for every admissible density `f`. -/
theorem variance_overlapFunction_le_two_thirds {f : ℝ → ℝ} (hf : IsAdmissibleDensity f) :
    ∫ x in (-2 : ℝ)..2, (x - meanOverlap (overlapFunction f)) ^ 2 * overlapFunction f x ≤
      2 / 3 := by
  rw [variance_overlapFunction_eq hf]; linarith [sq_nonneg (meanOverlap (overlapFunction f))]

/-- Bathtub variance lower bound: for any function `M : ℝ → ℝ` integrable on `[-2, 2]` with
`0 ≤ M(x) ≤ μ` (`0 < μ`) on `[-2, 2]` and `∫_{-2}^2 M(x) dx = 1`, its variance around any
center `E : ℝ` satisfies `1 / (12 * μ ^ 2) ≤ ∫_{-2}^2 (x - E)^2 M(x) dx`. -/
theorem one_div_twelve_mul_sq_le_variance {M : ℝ → ℝ} {μ : ℝ} (hμ : 0 < μ) (E : ℝ)
    (hM_int : IntervalIntegrable M volume (-2) 2)
    (hM_bounds : ∀ x ∈ Set.Icc (-2 : ℝ) 2, 0 ≤ M x ∧ M x ≤ μ)
    (hM_mass : ∫ x in (-2 : ℝ)..2, M x = 1) :
    1 / (12 * μ ^ 2) ≤ ∫ x in (-2 : ℝ)..2, (x - E) ^ 2 * M x := by
  let r : ℝ := 1 / (2 * μ)
  have hr : 0 < r := by positivity
  let φ : ℝ → ℝ := Set.indicator (Set.Icc (E - r) (E + r)) (fun x ↦ ((x - E) ^ 2 - r ^ 2) * μ)
  have hφ_nonpos : ∀ x : ℝ, φ x ≤ 0 := fun x ↦ by
    by_cases hx : x ∈ Set.Icc (E - r) (E + r)
    · simp only [φ, Set.indicator_of_mem hx, Set.mem_Icc] at hx ⊢
      exact mul_nonpos_of_nonpos_of_nonneg (by nlinarith) hμ.le
    · simp [φ, hx]
  have hpt : ∀ x ∈ Set.Icc (-2 : ℝ) 2, φ x ≤ ((x - E) ^ 2 - r ^ 2) * M x := fun x hx ↦ by
    obtain ⟨hM0, hMμ⟩ := hM_bounds x hx
    by_cases hxr : x ∈ Set.Icc (E - r) (E + r)
    · simp only [φ, Set.indicator_of_mem hxr]
      exact mul_le_mul_of_nonpos_left hMμ (by nlinarith [hxr.1, hxr.2])
    · simp only [φ, Set.indicator_of_notMem hxr]
      have hout : r < |x - E| := by
        by_contra hle; push Not at hle; rw [abs_le] at hle; exact hxr ⟨by linarith, by linarith⟩
      exact mul_nonneg (by nlinarith [sq_abs (x - E), abs_nonneg (x - E)]) hM0
  have hφ_int_univ : Integrable φ volume :=
    (integrable_indicator_iff measurableSet_Icc).mpr
      (((continuous_id.sub continuous_const).pow 2 |>.sub continuous_const).mul
        continuous_const).integrableOn_Icc
  have hφ_iint : IntervalIntegrable φ volume (-2) 2 :=
    ⟨hφ_int_univ.integrableOn, hφ_int_univ.integrableOn⟩
  have hshift_iint : IntervalIntegrable (fun x ↦ ((x - E) ^ 2 - r ^ 2) * M x) volume (-2) 2 := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)] at hM_int ⊢
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := (-2 : ℝ)) (b := 2)).exists_bound_of_continuousOn
      ((continuous_id.sub continuous_const).pow 2 |>.sub continuous_const).continuousOn
    exact hM_int.bdd_mul
      ((continuous_id.sub continuous_const).pow 2 |>.sub continuous_const).aestronglyMeasurable
      (by filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx; exact hC x hx)
  have hr2M_iint := hM_int.const_mul (r ^ 2)
  have hmono1 := intervalIntegral.integral_mono_on (by norm_num) hφ_iint hshift_iint hpt
  have hmono2 : ∫ x, φ x ≤ ∫ x in (-2 : ℝ)..2, φ x := by
    rw [intervalIntegral.integral_of_le (by norm_num)]
    have hneg : ∫ x in Set.Ioc (-2 : ℝ) 2, -φ x ≤ ∫ x, -φ x :=
      setIntegral_le_integral hφ_int_univ.neg
        (Filter.Eventually.of_forall fun x ↦ neg_nonneg.mpr (hφ_nonpos x))
    rw [integral_neg, integral_neg] at hneg; linarith
  have hφ_eval : ∫ x, φ x = -(4 / 3) * μ * r ^ 3 := by
    rw [show φ = Set.indicator (Set.Icc (E - r) (E + r))
        (fun x ↦ ((x - E) ^ 2 - r ^ 2) * μ) from rfl,
      integral_indicator measurableSet_Icc, MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith),
      intervalIntegral.integral_comp_sub_right (fun u ↦ (u ^ 2 - r ^ 2) * μ) E,
      show E - r - E = -r by ring, show E + r - E = r by ring,
      intervalIntegral.integral_mul_const,
      intervalIntegral.integral_sub ((continuous_pow 2).intervalIntegrable _ _)
        intervalIntegrable_const,
      integral_pow, intervalIntegral.integral_const]
    simp only [smul_eq_mul]; ring
  have hexpand : ∫ x in (-2 : ℝ)..2, (x - E) ^ 2 * M x =
      (∫ x in (-2 : ℝ)..2, ((x - E) ^ 2 - r ^ 2) * M x) + ∫ x in (-2 : ℝ)..2, r ^ 2 * M x := by
    rw [← intervalIntegral.integral_add hshift_iint hr2M_iint]
    exact intervalIntegral.integral_congr fun _ _ ↦ by ring
  have hr2M_eval : ∫ x in (-2 : ℝ)..2, r ^ 2 * M x = r ^ 2 := by
    rw [intervalIntegral.integral_const_mul, hM_mass, mul_one]
  have hval : -(4 / 3) * μ * r ^ 3 + r ^ 2 = 1 / (12 * μ ^ 2) := by
    have hμ0 : μ ≠ 0 := hμ.ne'; dsimp only [r]; field_simp; ring
  linarith

/-- Moser–Murdeshwar lower bound `1 / √8 ≤ overlapSupNorm f` for every admissible density `f`. -/
theorem one_div_sqrt_eight_le_overlapSupNorm {f : ℝ → ℝ} (hf : IsAdmissibleDensity f) :
    1 / Real.sqrt 8 ≤ overlapSupNorm f := by
  set μ := overlapSupNorm f
  have hμ_pos : 0 < μ := lt_of_lt_of_le (by norm_num) (quarter_le_overlapSupNorm hf)
  have hineq : 1 / (12 * μ ^ 2) ≤ 2 / 3 :=
    (one_div_twelve_mul_sq_le_variance hμ_pos (meanOverlap (overlapFunction f))
      (intervalIntegrable_overlapFunction hf (-2) 2)
      (fun x hx ↦ ⟨overlapFunction_nonneg hf x, overlapFunction_le_overlapSupNorm hf hx⟩)
      (integral_overlapFunction_eq_one hf)).trans (variance_overlapFunction_le_two_thirds hf)
  have hsq : (1 / 8 : ℝ) ≤ μ ^ 2 := by
    rw [div_le_div_iff₀ (by positivity : 0 < 12 * μ ^ 2) (by norm_num)] at hineq; linarith
  have h18 : (1 / Real.sqrt 8) ^ 2 = 1 / 8 := by rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  nlinarith [Real.sqrt_nonneg 8, div_pos one_pos (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 8))]

/-- Moser–Murdeshwar lower bound `1 / √8 ≤ minOverlapConstant`. -/
theorem one_div_sqrt_eight_le_minOverlapConstant :
    1 / Real.sqrt 8 ≤ minOverlapConstant :=
  le_minOverlapConstant_iff.mpr fun _ hf ↦ one_div_sqrt_eight_le_overlapSupNorm hf

end Papers.arxiv_2201_05704
