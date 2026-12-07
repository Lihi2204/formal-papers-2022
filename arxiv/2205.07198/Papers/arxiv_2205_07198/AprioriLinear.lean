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

public import Papers.arxiv_2205_07198.HuygensNorms
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Linear Mixed A Priori Estimates (`prop:apriori_linear`)

Proves the linear mixed exterior-cone Duhamel estimates of Proposition `prop:apriori_linear`
(equation (5.4) and Section 6 in `MST_arXiv3.tex`), general
real-exponent product bounds (`normThree_duhamelOp_exterior_mul2_*`,
`normFour_duhamelDt_exterior_mul2_*`, `normThree_duhamelDt_exterior_mul2_*`), the `m = 0, 1, 2`
specializations, and a counterexample (`prop_apriori_linear_printed_support_counterexample`)
to the literal printed support condition `(t - |x|)_+ ≤ |x| ≤ t + R` at line 1247.

## Main declarations

- `Papers.arxiv_2205_07198.normThree_duhamelOp_exterior_mul2_four_le`,
  `normThree_duhamelOp_exterior_mul2_three_le`,
  `normFour_duhamelDt_exterior_mul2_four_le`,
  `normFour_duhamelDt_exterior_mul2_three_le`,
  `normThree_duhamelDt_exterior_mul2_four_le`,
  `normThree_duhamelDt_exterior_mul2_three_le`: general weighted exterior-cone product estimates.
- `Papers.arxiv_2205_07198.prop_apriori_linear`: Proposition `prop:apriori_linear` (eq. (5.4)).
- `Papers.arxiv_2205_07198.prop_apriori_linear_m0`,
  `prop_apriori_linear_m1`, `prop_apriori_linear_m2`: `m = 0, 1, 2` specializations.
- `Papers.arxiv_2205_07198.prop_apriori_linear_printed_support_counterexample`: counterexample to
  the literal printed `(t - |x|)_+ ≤ |x| ≤ t + R` condition.

## Source correspondence

- Section 5 (, equation (5.4), lines 1240–1267) and Section 6
  (`Proof of Proposition \ref{prop:apriori_linear}`, lines 1978–2089) in
  `MST_arXiv3.tex` (`arXiv:2205.07198v4`).

## Formalization Notes

- In `MST_arXiv3.tex:1247`, the printed support condition
  `\mathrm{supp}\,U^0 \subset \{(x,t) \in \mathbb{R} \times [0,T] : (t - |x|)_+ \le |x| \le t + R\}`
  is a typographical slip for `(t - R)_+ \le |x| \le t + R`; see `InExteriorConeOn`,
  `prop_apriori_linear_printed_support_counterexample`, and `README.md#formalization-notes`.
-/

namespace Papers.arxiv_2205_07198

open MeasureTheory Set

public section

/-! ### Private Exterior-Cone Product and Integral Helpers -/

private lemma continuous_abs_rpow {f : ℝ × ℝ → ℝ} (hf : Continuous f) {a : ℝ} (ha : 0 ≤ a) :
    Continuous (fun z ↦ |f z| ^ a) :=
  hf.abs.rpow_const fun _ ↦ Or.inr ha

private lemma continuousOn_mul3_rpow {T a b c : ℝ} {f₁ f₂ f₃ : ℝ × ℝ → ℝ}
    (hf₁ : ContinuousOn f₁ (univ ×ˢ Icc (0 : ℝ) T))
    (hf₂ : ContinuousOn f₂ (univ ×ˢ Icc (0 : ℝ) T))
    (hf₃ : ContinuousOn f₃ (univ ×ˢ Icc (0 : ℝ) T))
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    ContinuousOn (fun z ↦ |f₁ z| ^ a * |f₂ z| ^ b * |f₃ z| ^ c) (univ ×ˢ Icc (0 : ℝ) T) :=
  ((hf₁.abs.rpow_const fun _ _ ↦ Or.inr ha).mul
    (hf₂.abs.rpow_const fun _ _ ↦ Or.inr hb)).mul
    (hf₃.abs.rpow_const fun _ _ ↦ Or.inr hc)

private lemma continuousOn_duhamelDt {T : ℝ} (hT : 0 ≤ T) {v : ℝ × ℝ → ℝ}
    (hv : ContinuousOn v (univ ×ˢ Icc (0 : ℝ) T)) :
    ContinuousOn (fun r ↦ duhamelDt v r.1 r.2) (univ ×ˢ Icc (0 : ℝ) T) :=
  (continuous_duhamelDt (continuous_clampTime_comp hT hv)).continuousOn.congr
    fun q hq ↦ (duhamelDt_clampTime v q.1 hq.2).symm

private lemma exterior_mul2_inLightConeOn {R T a b₁ b₂ : ℝ} (ha : 0 < a)
    {U0 V₁ V₂ : ℝ × ℝ → ℝ} (hsupp0 : InExteriorConeOn R T U0) :
    InLightConeOn R T (fun z ↦ |U0 z| ^ a * |V₁ z| ^ b₁ * |V₂ z| ^ b₂) := by
  rw [inLightConeOn_iff]
  intro x t ht hgt
  rw [inExteriorConeOn_iff.mp hsupp0 x t ht (Or.inl hgt), abs_zero,
    Real.zero_rpow (ne_of_gt ha), zero_mul, zero_mul]

private noncomputable def extMul2FourConst (R T a b₁ b₂ : ℝ) (U0 W₁ W₂ : ℝ × ℝ → ℝ) : ℝ :=
  (normSupOn T U0) ^ a * (normFour R T W₁) ^ b₁ * (normFour R T W₂) ^ b₂ *
    ((2 : ℝ) ^ (b₁ + b₂) * (T + R) ^ (b₁ + b₂))

private noncomputable def extMul2ThreeConst (R T a b₁ b₂ : ℝ) (U0 U₁ U₂ : ℝ × ℝ → ℝ) : ℝ :=
  (normSupOn T U0) ^ a * (normThree R T U₁) ^ b₁ * (normThree R T U₂) ^ b₂ *
    ((2 : ℝ) ^ (b₁ + b₂) * (T + R) ^ (b₁ + b₂))

private lemma extMul2FourConst_nonneg {R T a b₁ b₂ : ℝ} (hTR : 0 ≤ T + R)
    (U0 W₁ W₂ : ℝ × ℝ → ℝ) : 0 ≤ extMul2FourConst R T a b₁ b₂ U0 W₁ W₂ :=
  mul_nonneg
    (mul_nonneg (mul_nonneg (Real.rpow_nonneg (normSupOn_nonneg T U0) a)
      (Real.rpow_nonneg (normFour_nonneg R T W₁) b₁))
      (Real.rpow_nonneg (normFour_nonneg R T W₂) b₂))
    (mul_nonneg (Real.rpow_nonneg zero_le_two _) (Real.rpow_nonneg hTR _))

private lemma extMul2ThreeConst_nonneg {R T a b₁ b₂ : ℝ} (hTR : 0 ≤ T + R)
    (U0 U₁ U₂ : ℝ × ℝ → ℝ) : 0 ≤ extMul2ThreeConst R T a b₁ b₂ U0 U₁ U₂ :=
  mul_nonneg
    (mul_nonneg (mul_nonneg (Real.rpow_nonneg (normSupOn_nonneg T U0) a)
      (Real.rpow_nonneg (normThree_nonneg R T U₁) b₁))
      (Real.rpow_nonneg (normThree_nonneg R T U₂) b₂))
    (mul_nonneg (Real.rpow_nonneg zero_le_two _) (Real.rpow_nonneg hTR _))

private lemma rpow2_scale_bound {x₁ x₂ M₁ M₂ TR b₁ b₂ : ℝ} (hx₁ : 0 ≤ x₁) (hx₂ : 0 ≤ x₂)
    (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) (hTR : 0 < TR)
    (h1 : x₁ ≤ M₁ * (2 * TR)) (h2 : x₂ ≤ M₂ * (2 * TR)) (hb₁ : 0 ≤ b₁) (hb₂ : 0 ≤ b₂) :
    x₁ ^ b₁ * x₂ ^ b₂ ≤ M₁ ^ b₁ * M₂ ^ b₂ * ((2 : ℝ) ^ (b₁ + b₂) * TR ^ (b₁ + b₂)) := by
  have h2TR : 0 < 2 * TR := by positivity
  have hp1 : x₁ ^ b₁ ≤ M₁ ^ b₁ * (2 * TR) ^ b₁ := by
    rw [← Real.mul_rpow hM₁ (le_of_lt h2TR)]; exact Real.rpow_le_rpow hx₁ h1 hb₁
  have hp2 : x₂ ^ b₂ ≤ M₂ ^ b₂ * (2 * TR) ^ b₂ := by
    rw [← Real.mul_rpow hM₂ (le_of_lt h2TR)]; exact Real.rpow_le_rpow hx₂ h2 hb₂
  have hpow : (2 * TR) ^ b₁ * (2 * TR) ^ b₂ = (2 : ℝ) ^ (b₁ + b₂) * TR ^ (b₁ + b₂) := by
    rw [← Real.rpow_add h2TR, Real.mul_rpow zero_le_two (le_of_lt hTR)]
  calc x₁ ^ b₁ * x₂ ^ b₂
      ≤ (M₁ ^ b₁ * (2 * TR) ^ b₁) * (M₂ ^ b₂ * (2 * TR) ^ b₂) := by gcongr
    _ = M₁ ^ b₁ * M₂ ^ b₂ * ((2 * TR) ^ b₁ * (2 * TR) ^ b₂) := by ring
    _ = M₁ ^ b₁ * M₂ ^ b₂ * ((2 : ℝ) ^ (b₁ + b₂) * TR ^ (b₁ + b₂)) := by rw [hpow]

private lemma exterior_mul2_four_pointwise {R T a b₁ b₂ : ℝ} (hRpos : 0 < R)
    (ha : 0 < a) (hb₁ : 0 ≤ b₁) (hb₂ : 0 ≤ b₂) {U0 W₁ W₂ : ℝ × ℝ → ℝ}
    (hU0 : ContinuousOn U0 (univ ×ˢ Icc (0 : ℝ) T)) (hsupp0 : InExteriorConeOn R T U0)
    (hW₁ : ContinuousOn W₁ (univ ×ˢ Icc (0 : ℝ) T)) (hsupp₁ : InLightConeOn R T W₁)
    (hW₂ : ContinuousOn W₂ (univ ×ˢ Icc (0 : ℝ) T)) (hsupp₂ : InLightConeOn R T W₂)
    {y s t : ℝ} (hs : s ∈ Ioo (0 : ℝ) t) (htT : t ≤ T) :
    |U0 (y, s)| ^ a * |W₁ (y, s)| ^ b₁ * |W₂ (y, s)| ^ b₂ ≤
      extMul2FourConst R T a b₁ b₂ U0 W₁ W₂ * exteriorConeInd R y s := by
  have hsT : s ∈ Icc (0 : ℝ) T := ⟨le_of_lt hs.1, le_trans (le_of_lt hs.2) htT⟩
  have hTRpos : 0 < T + R := by linarith [hs.1, hs.2, htT]
  by_cases hcond : |y| ≤ s + R ∧ s - |y| < R
  · rw [exteriorConeInd_eq_one_of_mem hcond.1 hcond.2, mul_one]
    have h0 : |U0 (y, s)| ^ a ≤ (normSupOn T U0) ^ a := Real.rpow_le_rpow (abs_nonneg _)
      (abs_le_normSupOn hRpos hU0 (inExteriorConeOn_to_inLightConeOn hsupp0) hsT) (le_of_lt ha)
    have hw_fac : (if R ≤ s - |y| then 1 else s + |y| + R) ≤ 2 * (T + R) := by
      split_ifs
      · linarith
      · linarith [hcond.1, hs.2, htT]
    have hsc := rpow2_scale_bound (abs_nonneg _) (abs_nonneg _)
      (normFour_nonneg R T W₁) (normFour_nonneg R T W₂) hTRpos
      (le_trans (abs_le_normFour hRpos hW₁ hsupp₁ hsT)
        (mul_le_mul_of_nonneg_left hw_fac (normFour_nonneg R T W₁)))
      (le_trans (abs_le_normFour hRpos hW₂ hsupp₂ hsT)
        (mul_le_mul_of_nonneg_left hw_fac (normFour_nonneg R T W₂))) hb₁ hb₂
    have hm := mul_le_mul h0 hsc (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) b₁)
      (Real.rpow_nonneg (abs_nonneg _) b₂)) (Real.rpow_nonneg (normSupOn_nonneg T U0) a)
    simpa only [extMul2FourConst, mul_assoc] using hm
  · rw [not_and_or, not_le, not_lt] at hcond
    have hzero : U0 (y, s) = 0 := by
      rcases hcond with hgt | hD
      · exact inExteriorConeOn_iff.mp hsupp0 y s hsT (Or.inl hgt)
      · exact eq_zero_of_inExteriorConeOn_of_lt hU0 hsupp0 hsT (lt_of_lt_of_le hs.2 htT) hD
    rw [hzero, abs_zero, Real.zero_rpow (ne_of_gt ha), zero_mul, zero_mul]
    exact mul_nonneg (extMul2FourConst_nonneg (le_of_lt hTRpos) U0 W₁ W₂)
      (exteriorConeInd_nonneg R y s)

private lemma exterior_mul2_three_pointwise {R T a b₁ b₂ : ℝ} (hRpos : 0 < R)
    (ha : 0 < a) (hb₁ : 0 ≤ b₁) (hb₂ : 0 ≤ b₂) {U0 U₁ U₂ : ℝ × ℝ → ℝ}
    (hU0 : ContinuousOn U0 (univ ×ˢ Icc (0 : ℝ) T)) (hsupp0 : InExteriorConeOn R T U0)
    (hU₁ : ContinuousOn U₁ (univ ×ˢ Icc (0 : ℝ) T)) (hsupp₁ : InLightConeOn R T U₁)
    (hU₂ : ContinuousOn U₂ (univ ×ˢ Icc (0 : ℝ) T)) (hsupp₂ : InLightConeOn R T U₂)
    {y s t : ℝ} (hs : s ∈ Ioo (0 : ℝ) t) (htT : t ≤ T) :
    |U0 (y, s)| ^ a * |U₁ (y, s)| ^ b₁ * |U₂ (y, s)| ^ b₂ ≤
      extMul2ThreeConst R T a b₁ b₂ U0 U₁ U₂ * exteriorConeInd R y s := by
  have hsT : s ∈ Icc (0 : ℝ) T := ⟨le_of_lt hs.1, le_trans (le_of_lt hs.2) htT⟩
  have hTRpos : 0 < T + R := by linarith [hs.1, hs.2, htT]
  by_cases hcond : |y| ≤ s + R ∧ s - |y| < R
  · rw [exteriorConeInd_eq_one_of_mem hcond.1 hcond.2, mul_one]
    have h0 : |U0 (y, s)| ^ a ≤ (normSupOn T U0) ^ a := Real.rpow_le_rpow (abs_nonneg _)
      (abs_le_normSupOn hRpos hU0 (inExteriorConeOn_to_inLightConeOn hsupp0) hsT) (le_of_lt ha)
    have hu_fac : s + |y| + R ≤ 2 * (T + R) := by linarith [hcond.1, hs.2, htT]
    have hsc := rpow2_scale_bound (abs_nonneg _) (abs_nonneg _)
      (normThree_nonneg R T U₁) (normThree_nonneg R T U₂) hTRpos
      (le_trans (abs_le_normThree hRpos hU₁ hsupp₁ hsT)
        (mul_le_mul_of_nonneg_left hu_fac (normThree_nonneg R T U₁)))
      (le_trans (abs_le_normThree hRpos hU₂ hsupp₂ hsT)
        (mul_le_mul_of_nonneg_left hu_fac (normThree_nonneg R T U₂))) hb₁ hb₂
    have hm := mul_le_mul h0 hsc (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) b₁)
      (Real.rpow_nonneg (abs_nonneg _) b₂)) (Real.rpow_nonneg (normSupOn_nonneg T U0) a)
    simpa only [extMul2ThreeConst, mul_assoc] using hm
  · rw [not_and_or, not_le, not_lt] at hcond
    have hzero : U0 (y, s) = 0 := by
      rcases hcond with hgt | hD
      · exact inExteriorConeOn_iff.mp hsupp0 y s hsT (Or.inl hgt)
      · exact eq_zero_of_inExteriorConeOn_of_lt hU0 hsupp0 hsT (lt_of_lt_of_le hs.2 htT) hD
    rw [hzero, abs_zero, Real.zero_rpow (ne_of_gt ha), zero_mul, zero_mul]
    exact mul_nonneg (extMul2ThreeConst_nonneg (le_of_lt hTRpos) U0 U₁ U₂)
      (exteriorConeInd_nonneg R y s)

private lemma duhamelOp_exterior_bound {R K x t : ℝ} (hRpos : 0 < R) (hK : 0 ≤ K) (ht0 : 0 ≤ t)
    {v : ℝ × ℝ → ℝ} (hv_cont : Continuous v) (hv_nonneg : ∀ z, 0 ≤ v z)
    (hpoint : ∀ y s, s ∈ Ioo (0 : ℝ) t → v (y, s) ≤ K * exteriorConeInd R y s) :
    |duhamelOp v x t| ≤ (2 * R * K) * (t + |x| + R) := by
  rw [abs_of_nonneg (duhamelOp_nonneg ht0 fun y s _ _ ↦ hv_nonneg (y, s)), duhamelOp_apply]
  have hint_inner : ∀ s ∈ Ioo (0 : ℝ) t,
      ∫ y in (x - t + s)..(x + t - s), v (y, s) ≤ K * (4 * R) := by
    intro s hs
    have hv_int : IntervalIntegrable (fun y ↦ v (y, s)) volume (x - t + s) (x + t - s) :=
      (hv_cont.comp (Continuous.prodMk continuous_id continuous_const)).intervalIntegrable _ _
    calc ∫ y in (x - t + s)..(x + t - s), v (y, s)
        ≤ ∫ y in (x - t + s)..(x + t - s), K * exteriorConeInd R y s :=
          intervalIntegral.integral_mono_on (by linarith [hs.2]) hv_int
            ((intervalIntegrable_exteriorConeInd_y R s _ _).const_mul K) fun y _ ↦
              hpoint y s hs
      _ = K * ∫ y in (x - t + s)..(x + t - s), exteriorConeInd R y s :=
          intervalIntegral.integral_const_mul K _
      _ ≤ K * (4 * R) :=
          mul_le_mul_of_nonneg_left (integral_exteriorConeInd_y_le hRpos (le_of_lt hs.2)) hK
  have hint_outer : ∫ s in (0 : ℝ)..t, ∫ y in (x - t + s)..(x + t - s), v (y, s) ≤
      t * (K * (4 * R)) := by
    have hm := intervalIntegral_mono_Ioo ht0
      ((continuous_duhamelOp_inner hv_cont x t).intervalIntegrable 0 t)
      intervalIntegrable_const hint_inner
    rwa [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hm
  have ht_le : t ≤ t + |x| + R := by linarith [abs_nonneg x]
  calc (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..t, ∫ y in (x - t + s)..(x + t - s), v (y, s)
      ≤ (1 / 2 : ℝ) * (t * (K * (4 * R))) := mul_le_mul_of_nonneg_left hint_outer (by positivity)
    _ ≤ (1 / 2 : ℝ) * ((t + |x| + R) * (K * (4 * R))) := by gcongr
    _ = (2 * R * K) * (t + |x| + R) := by ring

private lemma duhamelDt_exterior_bound {R K x t : ℝ} (hR : 1 ≤ R) (hK : 0 ≤ K) (ht0 : 0 ≤ t)
    {v : ℝ × ℝ → ℝ} (hv_cont : Continuous v) (hv_nonneg : ∀ z, 0 ≤ v z)
    (hpoint : ∀ y s, s ∈ Ioo (0 : ℝ) t → v (y, s) ≤ K * exteriorConeInd R y s) :
    |duhamelDt v x t| ≤ (R * K) * (if R ≤ t - |x| then 1 else t + |x| + R) := by
  rw [abs_of_nonneg (duhamelDt_nonneg ht0 fun y s _ ↦ hv_nonneg (y, s)), duhamelDt_apply]
  have hv_int : IntervalIntegrable (fun s ↦ v (x + t - s, s) + v (x - t + s, s)) volume 0 t :=
    ((hv_cont.comp (by fun_prop)).add (hv_cont.comp (by fun_prop))).intervalIntegrable 0 t
  have hg_int : IntervalIntegrable
      (fun s ↦ K * (exteriorConeInd R (t - s + x) s + exteriorConeInd R (t - s + (-x)) s))
      volume 0 t :=
    ((intervalIntegrable_exteriorConeInd_char R x t 0 t).add
      (intervalIntegrable_exteriorConeInd_char R (-x) t 0 t)).const_mul K
  have hint_char : ∫ s in (0 : ℝ)..t, (v (x + t - s, s) + v (x - t + s, s)) ≤
      K * ((∫ s in (0 : ℝ)..t, exteriorConeInd R (t - s + x) s) +
        (∫ s in (0 : ℝ)..t, exteriorConeInd R (t - s + (-x)) s)) := by
    calc ∫ s in (0 : ℝ)..t, (v (x + t - s, s) + v (x - t + s, s))
        ≤ ∫ s in (0 : ℝ)..t,
            K * (exteriorConeInd R (t - s + x) s + exteriorConeInd R (t - s + (-x)) s) := by
          refine intervalIntegral_mono_Ioo ht0 hv_int hg_int fun s hs ↦ ?_
          have h1 := hpoint (t - s + x) s hs
          have h2 := hpoint (x - t + s) s hs
          rw [exteriorConeInd_char_symm] at h2
          have hx_eq : x + t - s = t - s + x := by ring
          rw [hx_eq]; linarith
      _ = K * ((∫ s in (0 : ℝ)..t, exteriorConeInd R (t - s + x) s) +
            (∫ s in (0 : ℝ)..t, exteriorConeInd R (t - s + (-x)) s)) := by
          rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
            (intervalIntegrable_exteriorConeInd_char R x t 0 t)
            (intervalIntegrable_exteriorConeInd_char R (-x) t 0 t)]
  calc (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..t, (v (x + t - s, s) + v (x - t + s, s))
      ≤ (1 / 2 : ℝ) * (K * ((∫ s in (0 : ℝ)..t, exteriorConeInd R (t - s + x) s) +
          (∫ s in (0 : ℝ)..t, exteriorConeInd R (t - s + (-x)) s))) :=
        mul_le_mul_of_nonneg_left hint_char (by positivity)
    _ ≤ (1 / 2 : ℝ) * (K * (2 * R * (if R ≤ t - |x| then 1 else t + |x| + R))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (integral_exteriorConeInd_char_sum_le hR ht0) hK)
          (by positivity)
    _ = (R * K) * (if R ≤ t - |x| then 1 else t + |x| + R) := by ring

private lemma normThree_duhamelOp_of_ext {R T K : ℝ} (hR : 1 ≤ R) (hT : 0 < T) (hK : 0 ≤ K)
    {v : ℝ × ℝ → ℝ} (hv_cont : ContinuousOn v (univ ×ˢ Icc (0 : ℝ) T)) (hv_nn : ∀ z, 0 ≤ v z)
    (hsupp : InLightConeOn R T v)
    (hpoint : ∀ y s t, s ∈ Ioo (0 : ℝ) t → t ≤ T → v (y, s) ≤ K * exteriorConeInd R y s) :
    normThree R T (fun r ↦ duhamelOp v r.1 r.2) ≤ 2 * R * K := by
  let vc : ℝ × ℝ → ℝ := fun r ↦ v (r.1, clampTime T r.2)
  have hvc_cont : Continuous vc := continuous_clampTime_comp (le_of_lt hT) hv_cont
  have h1 : normThree R T (fun r ↦ duhamelOp vc r.1 r.2) ≤ 2 * R * K :=
    normThree_le_of_abs_le (by linarith) (le_of_lt hT) (by positivity)
      (duhamelOp_inLightConeOn (inLightConeOn_clampTime hsupp)) fun x t ht _ ↦
        duhamelOp_exterior_bound (by linarith) hK ht.1 hvc_cont (fun _ ↦ hv_nn _) fun y s hs ↦ by
          have hsT : s ∈ Icc (0 : ℝ) T := ⟨le_of_lt hs.1, le_trans (le_of_lt hs.2) ht.2⟩
          simpa only [vc, clampTime_of_mem_Icc hsT] using hpoint y s t hs ht.2
  rw [normThree_congr_Icc (U₂ := fun r ↦ duhamelOp vc r.1 r.2)
    (fun x t ht ↦ by dsimp only; exact (duhamelOp_clampTime v x ht).symm)]
  exact h1

private lemma normFour_duhamelDt_of_ext {R T K : ℝ} (hR : 1 ≤ R) (hT : 0 < T) (hK : 0 ≤ K)
    {v : ℝ × ℝ → ℝ} (hv_cont : ContinuousOn v (univ ×ˢ Icc (0 : ℝ) T)) (hv_nn : ∀ z, 0 ≤ v z)
    (hsupp : InLightConeOn R T v)
    (hpoint : ∀ y s t, s ∈ Ioo (0 : ℝ) t → t ≤ T → v (y, s) ≤ K * exteriorConeInd R y s) :
    normFour R T (fun r ↦ duhamelDt v r.1 r.2) ≤ R * K := by
  let vc : ℝ × ℝ → ℝ := fun r ↦ v (r.1, clampTime T r.2)
  have hvc_cont : Continuous vc := continuous_clampTime_comp (le_of_lt hT) hv_cont
  have h1 : normFour R T (fun r ↦ duhamelDt vc r.1 r.2) ≤ R * K :=
    normFour_le_of_abs_le (by linarith) (le_of_lt hT) (by positivity)
      (duhamelDt_inLightConeOn (inLightConeOn_clampTime hsupp)) fun x t ht _ ↦
        duhamelDt_exterior_bound hR hK ht.1 hvc_cont (fun _ ↦ hv_nn _) fun y s hs ↦ by
          have hsT : s ∈ Icc (0 : ℝ) T := ⟨le_of_lt hs.1, le_trans (le_of_lt hs.2) ht.2⟩
          simpa only [vc, clampTime_of_mem_Icc hsT] using hpoint y s t hs ht.2
  rw [normFour_congr_Icc (W₂ := fun r ↦ duhamelDt vc r.1 r.2)
    (fun x t ht ↦ by dsimp only; exact (duhamelDt_clampTime v x ht).symm)]
  exact h1

private lemma mul4_le_of_first {a₁ a₂ b c d : ℝ} (ha : a₁ ≤ a₂)
    (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    a₁ * b * c * d ≤ a₂ * b * c * d :=
  mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ha hb) hc) hd

/-! ### General Weighted Linear Estimates -/

/-- General weighted `normThree` estimate for `duhamelOp (|U0|^a * |W₁|^b₁ * |W₂|^b₂)`. -/
theorem normThree_duhamelOp_exterior_mul2_four_le {R T a b₁ b₂ : ℝ} (hR : 1 ≤ R) (hT : 0 < T)
    (ha : 0 < a) (hb₁ : 0 ≤ b₁) (hb₂ : 0 ≤ b₂) {U0 W₁ W₂ : ℝ × ℝ → ℝ}
    (hU0 : ContinuousOn U0 (univ ×ˢ Icc (0 : ℝ) T)) (hsupp0 : InExteriorConeOn R T U0)
    (hW₁ : ContinuousOn W₁ (univ ×ˢ Icc (0 : ℝ) T)) (hsupp₁ : InLightConeOn R T W₁)
    (hW₂ : ContinuousOn W₂ (univ ×ˢ Icc (0 : ℝ) T)) (hsupp₂ : InLightConeOn R T W₂) :
    normThree R T
        (fun r ↦ duhamelOp (fun z ↦ |U0 z| ^ a * |W₁ z| ^ b₁ * |W₂ z| ^ b₂) r.1 r.2) ≤
      (2 * R * (2 : ℝ) ^ (b₁ + b₂)) * (normSupOn T U0) ^ a *
        (normFour R T W₁) ^ b₁ * (normFour R T W₂) ^ b₂ * (T + R) ^ (b₁ + b₂) := by
  have h1 := normThree_duhamelOp_of_ext hR hT (extMul2FourConst_nonneg (by linarith) U0 W₁ W₂)
    (continuousOn_mul3_rpow hU0 hW₁ hW₂ (le_of_lt ha) hb₁ hb₂) (fun _ ↦ by positivity)
    (exterior_mul2_inLightConeOn ha hsupp0) fun y s t hs htT ↦
      exterior_mul2_four_pointwise (by linarith) ha hb₁ hb₂ hU0 hsupp0 hW₁ hsupp₁ hW₂ hsupp₂
        hs htT
  convert h1 using 1
  dsimp [extMul2FourConst]; ring

/-- General weighted `normThree` estimate for `duhamelOp (|U0|^a * |U₁|^b₁ * |U₂|^b₂)`. -/
theorem normThree_duhamelOp_exterior_mul2_three_le {R T a b₁ b₂ : ℝ} (hR : 1 ≤ R) (hT : 0 < T)
    (ha : 0 < a) (hb₁ : 0 ≤ b₁) (hb₂ : 0 ≤ b₂) {U0 U₁ U₂ : ℝ × ℝ → ℝ}
    (hU0 : ContinuousOn U0 (univ ×ˢ Icc (0 : ℝ) T)) (hsupp0 : InExteriorConeOn R T U0)
    (hU₁ : ContinuousOn U₁ (univ ×ˢ Icc (0 : ℝ) T)) (hsupp₁ : InLightConeOn R T U₁)
    (hU₂ : ContinuousOn U₂ (univ ×ˢ Icc (0 : ℝ) T)) (hsupp₂ : InLightConeOn R T U₂) :
    normThree R T
        (fun r ↦ duhamelOp (fun z ↦ |U0 z| ^ a * |U₁ z| ^ b₁ * |U₂ z| ^ b₂) r.1 r.2) ≤
      (2 * R * (2 : ℝ) ^ (b₁ + b₂)) * (normSupOn T U0) ^ a *
        (normThree R T U₁) ^ b₁ * (normThree R T U₂) ^ b₂ * (T + R) ^ (b₁ + b₂) := by
  have h1 := normThree_duhamelOp_of_ext hR hT (extMul2ThreeConst_nonneg (by linarith) U0 U₁ U₂)
    (continuousOn_mul3_rpow hU0 hU₁ hU₂ (le_of_lt ha) hb₁ hb₂) (fun _ ↦ by positivity)
    (exterior_mul2_inLightConeOn ha hsupp0) fun y s t hs htT ↦
      exterior_mul2_three_pointwise (by linarith) ha hb₁ hb₂ hU0 hsupp0 hU₁ hsupp₁ hU₂ hsupp₂
        hs htT
  convert h1 using 1
  dsimp [extMul2ThreeConst]; ring

/-- General weighted `normFour` estimate for `duhamelDt (|U0|^a * |W₁|^b₁ * |W₂|^b₂)`. -/
theorem normFour_duhamelDt_exterior_mul2_four_le {R T a b₁ b₂ : ℝ} (hR : 1 ≤ R) (hT : 0 < T)
    (ha : 0 < a) (hb₁ : 0 ≤ b₁) (hb₂ : 0 ≤ b₂) {U0 W₁ W₂ : ℝ × ℝ → ℝ}
    (hU0 : ContinuousOn U0 (univ ×ˢ Icc (0 : ℝ) T)) (hsupp0 : InExteriorConeOn R T U0)
    (hW₁ : ContinuousOn W₁ (univ ×ˢ Icc (0 : ℝ) T)) (hsupp₁ : InLightConeOn R T W₁)
    (hW₂ : ContinuousOn W₂ (univ ×ˢ Icc (0 : ℝ) T)) (hsupp₂ : InLightConeOn R T W₂) :
    normFour R T
        (fun r ↦ duhamelDt (fun z ↦ |U0 z| ^ a * |W₁ z| ^ b₁ * |W₂ z| ^ b₂) r.1 r.2) ≤
      (R * (2 : ℝ) ^ (b₁ + b₂)) * (normSupOn T U0) ^ a *
        (normFour R T W₁) ^ b₁ * (normFour R T W₂) ^ b₂ * (T + R) ^ (b₁ + b₂) := by
  have h1 := normFour_duhamelDt_of_ext hR hT (extMul2FourConst_nonneg (by linarith) U0 W₁ W₂)
    (continuousOn_mul3_rpow hU0 hW₁ hW₂ (le_of_lt ha) hb₁ hb₂) (fun _ ↦ by positivity)
    (exterior_mul2_inLightConeOn ha hsupp0) fun y s t hs htT ↦
      exterior_mul2_four_pointwise (by linarith) ha hb₁ hb₂ hU0 hsupp0 hW₁ hsupp₁ hW₂ hsupp₂
        hs htT
  convert h1 using 1
  dsimp [extMul2FourConst]; ring

/-- General weighted `normFour` estimate for `duhamelDt (|U0|^a * |U₁|^b₁ * |U₂|^b₂)`. -/
theorem normFour_duhamelDt_exterior_mul2_three_le {R T a b₁ b₂ : ℝ} (hR : 1 ≤ R) (hT : 0 < T)
    (ha : 0 < a) (hb₁ : 0 ≤ b₁) (hb₂ : 0 ≤ b₂) {U0 U₁ U₂ : ℝ × ℝ → ℝ}
    (hU0 : ContinuousOn U0 (univ ×ˢ Icc (0 : ℝ) T)) (hsupp0 : InExteriorConeOn R T U0)
    (hU₁ : ContinuousOn U₁ (univ ×ˢ Icc (0 : ℝ) T)) (hsupp₁ : InLightConeOn R T U₁)
    (hU₂ : ContinuousOn U₂ (univ ×ˢ Icc (0 : ℝ) T)) (hsupp₂ : InLightConeOn R T U₂) :
    normFour R T
        (fun r ↦ duhamelDt (fun z ↦ |U0 z| ^ a * |U₁ z| ^ b₁ * |U₂ z| ^ b₂) r.1 r.2) ≤
      (R * (2 : ℝ) ^ (b₁ + b₂)) * (normSupOn T U0) ^ a *
        (normThree R T U₁) ^ b₁ * (normThree R T U₂) ^ b₂ * (T + R) ^ (b₁ + b₂) := by
  have h1 := normFour_duhamelDt_of_ext hR hT (extMul2ThreeConst_nonneg (by linarith) U0 U₁ U₂)
    (continuousOn_mul3_rpow hU0 hU₁ hU₂ (le_of_lt ha) hb₁ hb₂) (fun _ ↦ by positivity)
    (exterior_mul2_inLightConeOn ha hsupp0) fun y s t hs htT ↦
      exterior_mul2_three_pointwise (by linarith) ha hb₁ hb₂ hU0 hsupp0 hU₁ hsupp₁ hU₂ hsupp₂
        hs htT
  convert h1 using 1
  dsimp [extMul2ThreeConst]; ring

/-- General weighted `normThree` estimate for `duhamelDt (|U0|^a * |W₁|^b₁ * |W₂|^b₂)`. -/
theorem normThree_duhamelDt_exterior_mul2_four_le {R T a b₁ b₂ : ℝ} (hR : 1 ≤ R) (hT : 0 < T)
    (ha : 0 < a) (hb₁ : 0 ≤ b₁) (hb₂ : 0 ≤ b₂) {U0 W₁ W₂ : ℝ × ℝ → ℝ}
    (hU0 : ContinuousOn U0 (univ ×ˢ Icc (0 : ℝ) T)) (hsupp0 : InExteriorConeOn R T U0)
    (hW₁ : ContinuousOn W₁ (univ ×ˢ Icc (0 : ℝ) T)) (hsupp₁ : InLightConeOn R T W₁)
    (hW₂ : ContinuousOn W₂ (univ ×ˢ Icc (0 : ℝ) T)) (hsupp₂ : InLightConeOn R T W₂) :
    normThree R T
        (fun r ↦ duhamelDt (fun z ↦ |U0 z| ^ a * |W₁ z| ^ b₁ * |W₂ z| ^ b₂) r.1 r.2) ≤
      (R * (2 : ℝ) ^ (b₁ + b₂)) * (normSupOn T U0) ^ a *
        (normFour R T W₁) ^ b₁ * (normFour R T W₂) ^ b₂ * (T + R) ^ (b₁ + b₂) :=
  le_trans
    (normThree_le_normFour hR (le_of_lt hT)
      (continuousOn_duhamelDt (le_of_lt hT)
        (continuousOn_mul3_rpow hU0 hW₁ hW₂ (le_of_lt ha) hb₁ hb₂))
      (duhamelDt_inLightConeOn (exterior_mul2_inLightConeOn ha hsupp0)))
    (normFour_duhamelDt_exterior_mul2_four_le hR hT ha hb₁ hb₂ hU0 hsupp0 hW₁ hsupp₁ hW₂ hsupp₂)

/-- General weighted `normThree` estimate for `duhamelDt (|U0|^a * |U₁|^b₁ * |U₂|^b₂)`. -/
theorem normThree_duhamelDt_exterior_mul2_three_le {R T a b₁ b₂ : ℝ} (hR : 1 ≤ R) (hT : 0 < T)
    (ha : 0 < a) (hb₁ : 0 ≤ b₁) (hb₂ : 0 ≤ b₂) {U0 U₁ U₂ : ℝ × ℝ → ℝ}
    (hU0 : ContinuousOn U0 (univ ×ˢ Icc (0 : ℝ) T)) (hsupp0 : InExteriorConeOn R T U0)
    (hU₁ : ContinuousOn U₁ (univ ×ˢ Icc (0 : ℝ) T)) (hsupp₁ : InLightConeOn R T U₁)
    (hU₂ : ContinuousOn U₂ (univ ×ˢ Icc (0 : ℝ) T)) (hsupp₂ : InLightConeOn R T U₂) :
    normThree R T
        (fun r ↦ duhamelDt (fun z ↦ |U0 z| ^ a * |U₁ z| ^ b₁ * |U₂ z| ^ b₂) r.1 r.2) ≤
      (R * (2 : ℝ) ^ (b₁ + b₂)) * (normSupOn T U0) ^ a *
        (normThree R T U₁) ^ b₁ * (normThree R T U₂) ^ b₂ * (T + R) ^ (b₁ + b₂) :=
  le_trans
    (normThree_le_normFour hR (le_of_lt hT)
      (continuousOn_duhamelDt (le_of_lt hT)
        (continuousOn_mul3_rpow hU0 hU₁ hU₂ (le_of_lt ha) hb₁ hb₂))
      (duhamelDt_inLightConeOn (exterior_mul2_inLightConeOn ha hsupp0)))
    (normFour_duhamelDt_exterior_mul2_three_le hR hT ha hb₁ hb₂ hU0 hsupp0 hU₁ hsupp₁ hU₂ hsupp₂)

/-! ### Proposition `prop_apriori_linear` and Specializations -/

/-- **Proposition `prop:apriori_linear`**: linear mixed a priori estimates for
`L(|U^0|^{p-m}|W|^m)`, `L(|U^0|^{q-m}|U|^m)`, `L'(|U^0|^{p-m}|W|^m)`, and
`L'(|U^0|^{q-m}|U|^m)` in `‖·‖₃` and `‖·‖₄`, with a positive constant `E` independent of `T`, `U`,
`W`, `U^0`, and `m`. -/
theorem prop_apriori_linear {p q R : ℝ} (hR : 1 ≤ R) :
    ∃ E : ℝ, 0 < E ∧ ∀ {T : ℝ}, 0 < T → ∀ {U W U0 : ℝ × ℝ → ℝ},
      ContinuousOn U (univ ×ˢ Icc (0 : ℝ) T) → InLightConeOn R T U →
      ContinuousOn W (univ ×ˢ Icc (0 : ℝ) T) → InLightConeOn R T W →
      ContinuousOn U0 (univ ×ˢ Icc (0 : ℝ) T) → InExteriorConeOn R T U0 →
      ∀ m : ℕ, (m : ℝ) < p → (m : ℝ) < q →
        normThree R T (fun r ↦ duhamelOp (fun z ↦ |U0 z| ^ (p - m) * |W z| ^ m) r.1 r.2) ≤
          E * (normSupOn T U0) ^ (p - m) * (normFour R T W) ^ m * (T + R) ^ m ∧
        normThree R T (fun r ↦ duhamelOp (fun z ↦ |U0 z| ^ (q - m) * |U z| ^ m) r.1 r.2) ≤
          E * (normSupOn T U0) ^ (q - m) * (normThree R T U) ^ m * (T + R) ^ m ∧
        normFour R T (fun r ↦ duhamelDt (fun z ↦ |U0 z| ^ (p - m) * |W z| ^ m) r.1 r.2) ≤
          E * (normSupOn T U0) ^ (p - m) * (normFour R T W) ^ m * (T + R) ^ m ∧
        normFour R T (fun r ↦ duhamelDt (fun z ↦ |U0 z| ^ (q - m) * |U z| ^ m) r.1 r.2) ≤
          E * (normSupOn T U0) ^ (q - m) * (normThree R T U) ^ m * (T + R) ^ m ∧
        normThree R T (fun r ↦ duhamelDt (fun z ↦ |U0 z| ^ (p - m) * |W z| ^ m) r.1 r.2) ≤
          E * (normSupOn T U0) ^ (p - m) * (normFour R T W) ^ m * (T + R) ^ m ∧
        normThree R T (fun r ↦ duhamelDt (fun z ↦ |U0 z| ^ (q - m) * |U z| ^ m) r.1 r.2) ≤
          E * (normSupOn T U0) ^ (q - m) * (normThree R T U) ^ m * (T + R) ^ m := by
  let E : ℝ := 2 * R * (2 : ℝ) ^ (max p q)
  have hE : 0 < E := mul_pos (by linarith) (Real.rpow_pos_of_pos zero_lt_two _)
  refine ⟨E, hE, fun {T} hT {U W U0} hU hsuppU hW hsuppW hU0 hsuppU0 m hmp hmq ↦ ?_⟩
  have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have h2m : 2 * R * (2 : ℝ) ^ m ≤ E := by
    rw [← Real.rpow_natCast]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le one_le_two (le_trans (le_of_lt hmp) (le_max_left p q)))
      (by linarith)
  have hRm : R * (2 : ℝ) ^ m ≤ E := by
    have : 0 ≤ R * (2 : ℝ) ^ m := by positivity
    linarith
  have hWp := pow_nonneg (normFour_nonneg R T W) m
  have hUq := pow_nonneg (normThree_nonneg R T U) m
  have hTRm : 0 ≤ (T + R) ^ m := pow_nonneg (by linarith) m
  have hU0p := Real.rpow_nonneg (normSupOn_nonneg T U0) (p - m)
  have hU0q := Real.rpow_nonneg (normSupOn_nonneg T U0) (q - m)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h1 := normThree_duhamelOp_exterior_mul2_four_le (a := p - m) (b₁ := m) (b₂ := 0)
      hR hT (sub_pos.mpr hmp) hm_nn le_rfl hU0 hsuppU0 hW hsuppW hW hsuppW
    simp only [add_zero, Real.rpow_zero, mul_one, Real.rpow_natCast] at h1
    exact le_trans h1 (mul4_le_of_first h2m hU0p hWp hTRm)
  · have h1 := normThree_duhamelOp_exterior_mul2_three_le (a := q - m) (b₁ := m) (b₂ := 0)
      hR hT (sub_pos.mpr hmq) hm_nn le_rfl hU0 hsuppU0 hU hsuppU hU hsuppU
    simp only [add_zero, Real.rpow_zero, mul_one, Real.rpow_natCast] at h1
    exact le_trans h1 (mul4_le_of_first h2m hU0q hUq hTRm)
  · have h1 := normFour_duhamelDt_exterior_mul2_four_le (a := p - m) (b₁ := m) (b₂ := 0)
      hR hT (sub_pos.mpr hmp) hm_nn le_rfl hU0 hsuppU0 hW hsuppW hW hsuppW
    simp only [add_zero, Real.rpow_zero, mul_one, Real.rpow_natCast] at h1
    exact le_trans h1 (mul4_le_of_first hRm hU0p hWp hTRm)
  · have h1 := normFour_duhamelDt_exterior_mul2_three_le (a := q - m) (b₁ := m) (b₂ := 0)
      hR hT (sub_pos.mpr hmq) hm_nn le_rfl hU0 hsuppU0 hU hsuppU hU hsuppU
    simp only [add_zero, Real.rpow_zero, mul_one, Real.rpow_natCast] at h1
    exact le_trans h1 (mul4_le_of_first hRm hU0q hUq hTRm)
  · have h1 := normThree_duhamelDt_exterior_mul2_four_le (a := p - m) (b₁ := m) (b₂ := 0)
      hR hT (sub_pos.mpr hmp) hm_nn le_rfl hU0 hsuppU0 hW hsuppW hW hsuppW
    simp only [add_zero, Real.rpow_zero, mul_one, Real.rpow_natCast] at h1
    exact le_trans h1 (mul4_le_of_first hRm hU0p hWp hTRm)
  · have h1 := normThree_duhamelDt_exterior_mul2_three_le (a := q - m) (b₁ := m) (b₂ := 0)
      hR hT (sub_pos.mpr hmq) hm_nn le_rfl hU0 hsuppU0 hU hsuppU hU hsuppU
    simp only [add_zero, Real.rpow_zero, mul_one, Real.rpow_natCast] at h1
    exact le_trans h1 (mul4_le_of_first hRm hU0q hUq hTRm)

/-- Specialization of `prop_apriori_linear` for `m = 0`, bounding `L(|U0|^p)`, `L(|U0|^q)`,
`L'(|U0|^p)`, and `L'(|U0|^q)` directly in terms of `‖U0‖_∞`. -/
theorem prop_apriori_linear_m0 {p q R T : ℝ} (hp : 0 < p) (hq : 0 < q) (hR : 1 ≤ R) (hT : 0 < T)
    {U0 : ℝ × ℝ → ℝ} (hU0 : ContinuousOn U0 (univ ×ˢ Icc (0 : ℝ) T))
    (hsuppU0 : InExteriorConeOn R T U0) :
    normThree R T (fun r ↦ duhamelOp (fun z ↦ |U0 z| ^ p) r.1 r.2) ≤
      (2 * R) * (normSupOn T U0) ^ p ∧
    normThree R T (fun r ↦ duhamelOp (fun z ↦ |U0 z| ^ q) r.1 r.2) ≤
      (2 * R) * (normSupOn T U0) ^ q ∧
    normFour R T (fun r ↦ duhamelDt (fun z ↦ |U0 z| ^ p) r.1 r.2) ≤
      R * (normSupOn T U0) ^ p ∧
    normFour R T (fun r ↦ duhamelDt (fun z ↦ |U0 z| ^ q) r.1 r.2) ≤
      R * (normSupOn T U0) ^ q ∧
    normThree R T (fun r ↦ duhamelDt (fun z ↦ |U0 z| ^ p) r.1 r.2) ≤
      R * (normSupOn T U0) ^ p ∧
    normThree R T (fun r ↦ duhamelDt (fun z ↦ |U0 z| ^ q) r.1 r.2) ≤
      R * (normSupOn T U0) ^ q := by
  have hZcont : ContinuousOn (fun _ : ℝ × ℝ ↦ (0 : ℝ)) (univ ×ˢ Icc (0 : ℝ) T) :=
    continuousOn_const
  have hZsupp : InLightConeOn R T (fun _ : ℝ × ℝ ↦ (0 : ℝ)) :=
    inLightConeOn_iff.mpr fun _ _ _ _ ↦ rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h := normThree_duhamelOp_exterior_mul2_four_le (a := p) (b₁ := 0) (b₂ := 0)
      hR hT hp le_rfl le_rfl hU0 hsuppU0 hZcont hZsupp hZcont hZsupp
    simp only [abs_zero, add_zero, Real.rpow_zero, mul_one] at h; exact h
  · have h := normThree_duhamelOp_exterior_mul2_three_le (a := q) (b₁ := 0) (b₂ := 0)
      hR hT hq le_rfl le_rfl hU0 hsuppU0 hZcont hZsupp hZcont hZsupp
    simp only [abs_zero, add_zero, Real.rpow_zero, mul_one] at h; exact h
  · have h := normFour_duhamelDt_exterior_mul2_four_le (a := p) (b₁ := 0) (b₂ := 0)
      hR hT hp le_rfl le_rfl hU0 hsuppU0 hZcont hZsupp hZcont hZsupp
    simp only [abs_zero, add_zero, Real.rpow_zero, mul_one] at h; exact h
  · have h := normFour_duhamelDt_exterior_mul2_three_le (a := q) (b₁ := 0) (b₂ := 0)
      hR hT hq le_rfl le_rfl hU0 hsuppU0 hZcont hZsupp hZcont hZsupp
    simp only [abs_zero, add_zero, Real.rpow_zero, mul_one] at h; exact h
  · have h := normThree_duhamelDt_exterior_mul2_four_le (a := p) (b₁ := 0) (b₂ := 0)
      hR hT hp le_rfl le_rfl hU0 hsuppU0 hZcont hZsupp hZcont hZsupp
    simp only [abs_zero, add_zero, Real.rpow_zero, mul_one] at h; exact h
  · have h := normThree_duhamelDt_exterior_mul2_three_le (a := q) (b₁ := 0) (b₂ := 0)
      hR hT hq le_rfl le_rfl hU0 hsuppU0 hZcont hZsupp hZcont hZsupp
    simp only [abs_zero, add_zero, Real.rpow_zero, mul_one] at h; exact h

/-- Linear `m = 1` specialization of `prop_apriori_linear` for `|U0 z| ^ (p - 1) * |W z|` and
`|U0 z| ^ (q - 1) * |U z|`. -/
theorem prop_apriori_linear_m1 {p q R T : ℝ} (hp : 1 < p) (hq : 1 < q) (hR : 1 ≤ R) (hT : 0 < T)
    {U W U0 : ℝ × ℝ → ℝ} (hU : ContinuousOn U (univ ×ˢ Icc (0 : ℝ) T))
    (hsuppU : InLightConeOn R T U) (hW : ContinuousOn W (univ ×ˢ Icc (0 : ℝ) T))
    (hsuppW : InLightConeOn R T W) (hU0 : ContinuousOn U0 (univ ×ˢ Icc (0 : ℝ) T))
    (hsuppU0 : InExteriorConeOn R T U0) :
    normThree R T (fun r ↦ duhamelOp (fun z ↦ |U0 z| ^ (p - 1) * |W z|) r.1 r.2) ≤
      (4 * R) * (normSupOn T U0) ^ (p - 1) * normFour R T W * (T + R) ∧
    normThree R T (fun r ↦ duhamelOp (fun z ↦ |U0 z| ^ (q - 1) * |U z|) r.1 r.2) ≤
      (4 * R) * (normSupOn T U0) ^ (q - 1) * normThree R T U * (T + R) ∧
    normFour R T (fun r ↦ duhamelDt (fun z ↦ |U0 z| ^ (p - 1) * |W z|) r.1 r.2) ≤
      (2 * R) * (normSupOn T U0) ^ (p - 1) * normFour R T W * (T + R) ∧
    normFour R T (fun r ↦ duhamelDt (fun z ↦ |U0 z| ^ (q - 1) * |U z|) r.1 r.2) ≤
      (2 * R) * (normSupOn T U0) ^ (q - 1) * normThree R T U * (T + R) ∧
    normThree R T (fun r ↦ duhamelDt (fun z ↦ |U0 z| ^ (p - 1) * |W z|) r.1 r.2) ≤
      (2 * R) * (normSupOn T U0) ^ (p - 1) * normFour R T W * (T + R) ∧
    normThree R T (fun r ↦ duhamelDt (fun z ↦ |U0 z| ^ (q - 1) * |U z|) r.1 r.2) ≤
      (2 * R) * (normSupOn T U0) ^ (q - 1) * normThree R T U * (T + R) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h := normThree_duhamelOp_exterior_mul2_four_le (a := p - 1) (b₁ := 1) (b₂ := 0)
      hR hT (by linarith) zero_le_one le_rfl hU0 hsuppU0 hW hsuppW hW hsuppW
    simp only [add_zero, Real.rpow_one, Real.rpow_zero, mul_one] at h; linarith
  · have h := normThree_duhamelOp_exterior_mul2_three_le (a := q - 1) (b₁ := 1) (b₂ := 0)
      hR hT (by linarith) zero_le_one le_rfl hU0 hsuppU0 hU hsuppU hU hsuppU
    simp only [add_zero, Real.rpow_one, Real.rpow_zero, mul_one] at h; linarith
  · have h := normFour_duhamelDt_exterior_mul2_four_le (a := p - 1) (b₁ := 1) (b₂ := 0)
      hR hT (by linarith) zero_le_one le_rfl hU0 hsuppU0 hW hsuppW hW hsuppW
    simp only [add_zero, Real.rpow_one, Real.rpow_zero, mul_one] at h; linarith
  · have h := normFour_duhamelDt_exterior_mul2_three_le (a := q - 1) (b₁ := 1) (b₂ := 0)
      hR hT (by linarith) zero_le_one le_rfl hU0 hsuppU0 hU hsuppU hU hsuppU
    simp only [add_zero, Real.rpow_one, Real.rpow_zero, mul_one] at h; linarith
  · have h := normThree_duhamelDt_exterior_mul2_four_le (a := p - 1) (b₁ := 1) (b₂ := 0)
      hR hT (by linarith) zero_le_one le_rfl hU0 hsuppU0 hW hsuppW hW hsuppW
    simp only [add_zero, Real.rpow_one, Real.rpow_zero, mul_one] at h; linarith
  · have h := normThree_duhamelDt_exterior_mul2_three_le (a := q - 1) (b₁ := 1) (b₂ := 0)
      hR hT (by linarith) zero_le_one le_rfl hU0 hsuppU0 hU hsuppU hU hsuppU
    simp only [add_zero, Real.rpow_one, Real.rpow_zero, mul_one] at h; linarith

/-- Bilinear `m = 2` specialization of `prop_apriori_linear` for
`|U0 z| ^ (p - 2) * |W₁ z| * |W₂ z|` and `|U0 z| ^ (q - 2) * |U₁ z| * |U₂ z|`. -/
theorem prop_apriori_linear_m2 {p q R T : ℝ} (hp : 2 < p) (hq : 2 < q) (hR : 1 ≤ R) (hT : 0 < T)
    {U₁ U₂ W₁ W₂ U0 : ℝ × ℝ → ℝ} (hU₁ : ContinuousOn U₁ (univ ×ˢ Icc (0 : ℝ) T))
    (hsuppU₁ : InLightConeOn R T U₁) (hU₂ : ContinuousOn U₂ (univ ×ˢ Icc (0 : ℝ) T))
    (hsuppU₂ : InLightConeOn R T U₂) (hW₁ : ContinuousOn W₁ (univ ×ˢ Icc (0 : ℝ) T))
    (hsuppW₁ : InLightConeOn R T W₁) (hW₂ : ContinuousOn W₂ (univ ×ˢ Icc (0 : ℝ) T))
    (hsuppW₂ : InLightConeOn R T W₂) (hU0 : ContinuousOn U0 (univ ×ˢ Icc (0 : ℝ) T))
    (hsuppU0 : InExteriorConeOn R T U0) :
    normFour R T (fun r ↦ duhamelDt (fun z ↦ |U0 z| ^ (p - 2) * |W₁ z| * |W₂ z|) r.1 r.2) ≤
      (4 * R) * (normSupOn T U0) ^ (p - 2) * normFour R T W₁ * normFour R T W₂ * (T + R) ^ 2 ∧
    normFour R T (fun r ↦ duhamelDt (fun z ↦ |U0 z| ^ (q - 2) * |U₁ z| * |U₂ z|) r.1 r.2) ≤
      (4 * R) * (normSupOn T U0) ^ (q - 2) * normThree R T U₁ * normThree R T U₂ * (T + R) ^ 2 := by
  have h11 : (1 : ℝ) + 1 = 2 := by norm_num
  refine ⟨?_, ?_⟩
  · have h := normFour_duhamelDt_exterior_mul2_four_le (a := p - 2) (b₁ := 1) (b₂ := 1)
      hR hT (by linarith) zero_le_one zero_le_one hU0 hsuppU0 hW₁ hsuppW₁ hW₂ hsuppW₂
    rw [h11] at h; simp only [Real.rpow_one, Real.rpow_two] at h; linarith
  · have h := normFour_duhamelDt_exterior_mul2_three_le (a := q - 2) (b₁ := 1) (b₂ := 1)
      hR hT (by linarith) zero_le_one zero_le_one hU0 hsuppU0 hU₁ hsuppU₁ hU₂ hsuppU₂
    rw [h11] at h; simp only [Real.rpow_one, Real.rpow_two] at h; linarith

/-! ### Counterexample to the Literal Printed Support Condition -/

/-- Counterexample showing that the literal printed support condition
`(t - |x|)_+ ≤ |x| ≤ t + R` (with `R = 1`, `p = 2`, `m = 0`) allows `‖L(|U0|^2)‖₃` to grow
linearly in `T`, violating any `T`-independent constant `E`. -/
theorem prop_apriori_linear_printed_support_counterexample (E : ℝ) :
    ∃ (T : ℝ) (U0 : ℝ × ℝ → ℝ),
      0 < T ∧ Continuous U0 ∧
      (tsupport (fun q : ℝ × Icc (0 : ℝ) T ↦ U0 (q.1, q.2)) ⊆
        {q | max ((q.2 : ℝ) - |q.1|) 0 ≤ |q.1| ∧ |q.1| ≤ (q.2 : ℝ) + 1}) ∧
      normSupOn T U0 ≤ 1 ∧
      E < normThree 1 T (fun r ↦ duhamelOp (fun z ↦ |U0 z| ^ (2 : ℝ)) r.1 r.2) := by
  let T : ℝ := max 16 (256 * (|E| + 1))
  let U0 : ℝ × ℝ → ℝ := fun z ↦ min 1 (max 0 (min (|z.1| - z.2 / 2) (z.2 + 1 - |z.1|)))
  have hT16 : 16 ≤ T := le_max_left _ _
  have hTE : 256 * (|E| + 1) ≤ T := le_max_right _ _
  have hTpos : 0 < T := by linarith
  have hU0_cont : Continuous U0 :=
    continuous_const.min (continuous_const.max
      (((continuous_abs.comp continuous_fst).sub (continuous_snd.div_const 2)).min
        ((continuous_snd.add continuous_const).sub (continuous_abs.comp continuous_fst))))
  have hU0_supp : tsupport (fun q : ℝ × Icc (0 : ℝ) T ↦ U0 (q.1, q.2)) ⊆
      {q | max ((q.2 : ℝ) - |q.1|) 0 ≤ |q.1| ∧ |q.1| ≤ (q.2 : ℝ) + 1} := by
    let K : Set (ℝ × Icc (0 : ℝ) T) :=
      {q | max ((q.2 : ℝ) - |q.1|) 0 ≤ |q.1| ∧ |q.1| ≤ (q.2 : ℝ) + 1}
    have hK : IsClosed K :=
      (isClosed_le (((continuous_subtype_val.comp continuous_snd).sub
        (continuous_abs.comp continuous_fst)).max continuous_const)
        (continuous_abs.comp continuous_fst)).inter
        (isClosed_le (continuous_abs.comp continuous_fst)
          ((continuous_subtype_val.comp continuous_snd).add continuous_const))
    refine closure_minimal ?_ hK
    rintro ⟨x, t, ht⟩ hne
    rw [Function.mem_support] at hne
    by_contra hnot
    apply hne
    simp only [mem_ofPred_eq, max_le_iff, not_and_or, not_le] at hnot
    have hmin_le : min (|x| - t / 2) (t + 1 - |x|) ≤ 0 := by
      rcases hnot with (h1 | h0) | h2
      · exact le_trans (min_le_left _ _) (by linarith)
      · exact False.elim (lt_irrefl (0 : ℝ) (lt_of_le_of_lt (abs_nonneg x) h0))
      · exact le_trans (min_le_right _ _) (by linarith)
    dsimp [U0]; rw [max_eq_left hmin_le]; norm_num
  have hU0_normSup : normSupOn T U0 ≤ 1 := by
    rw [normSupOn_apply]
    refine Real.sSup_le ?_ zero_le_one
    rintro r ⟨x, t, _, rfl⟩
    have hnn : 0 ≤ U0 (x, t) := le_min zero_le_one (le_max_left _ _)
    rw [abs_of_nonneg hnn]
    exact min_le_left _ _
  have hU0_light : InLightConeOn 1 T U0 := by
    rw [inLightConeOn_iff]
    intro x t _ hgt
    have hmin_le : min (|x| - t / 2) (t + 1 - |x|) ≤ 0 :=
      le_trans (min_le_right _ _) (by linarith)
    dsimp [U0]; rw [max_eq_left hmin_le]; norm_num
  have hsq_cont : Continuous (fun z ↦ |U0 z| ^ (2 : ℝ)) :=
    continuous_abs_rpow hU0_cont (by norm_num)
  have hsq_supp : InLightConeOn 1 T (fun z ↦ |U0 z| ^ (2 : ℝ)) := by
    rw [inLightConeOn_iff]
    intro x t ht hgt
    rw [inLightConeOn_iff.mp hU0_light x t ht hgt, abs_zero, Real.zero_rpow (by norm_num)]
  have hinner_ge : ∀ s ∈ Icc (T / 4) (T / 2),
      T / 16 ≤ ∫ y in (0 - T + s)..(0 + T - s), |U0 (y, s)| ^ (2 : ℝ) := by
    intro s hs
    have hs4 : 4 ≤ s := by linarith [hs.1]
    have hlow : 0 - T + s ≤ s / 2 + 1 := by linarith [hs.2]
    have hmid : s / 2 + 1 ≤ s := by linarith
    have hhi : s ≤ 0 + T - s := by linarith [hs.2]
    have hint :
        ∀ a b : ℝ, IntervalIntegrable (fun y ↦ |U0 (y, s)| ^ (2 : ℝ)) volume a b :=
      fun a b ↦
        (hsq_cont.comp (Continuous.prodMk continuous_id continuous_const)).intervalIntegrable
          a b
    have hsplit1 := intervalIntegral.integral_add_adjacent_intervals
      (hint (0 - T + s) (s / 2 + 1)) (hint (s / 2 + 1) (0 + T - s))
    have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
      (hint (s / 2 + 1) s) (hint s (0 + T - s))
    have hn1 : 0 ≤ ∫ y in (0 - T + s)..(s / 2 + 1), |U0 (y, s)| ^ (2 : ℝ) :=
      intervalIntegral.integral_nonneg hlow fun y _ ↦ Real.rpow_nonneg (abs_nonneg _) 2
    have hn2 : 0 ≤ ∫ y in s..(0 + T - s), |U0 (y, s)| ^ (2 : ℝ) :=
      intervalIntegral.integral_nonneg hhi fun y _ ↦ Real.rpow_nonneg (abs_nonneg _) 2
    have hmid_eq : ∫ y in (s / 2 + 1)..s, |U0 (y, s)| ^ (2 : ℝ) = s / 2 - 1 := by
      have hcongr :
          EqOn (fun y ↦ |U0 (y, s)| ^ (2 : ℝ)) (fun _ ↦ (1 : ℝ)) (Icc (s / 2 + 1) s) := by
        intro y hy
        have hy_pos : 0 ≤ y := by linarith [hy.1]
        have hmin_ge : 1 ≤ min (|y| - s / 2) (s + 1 - |y|) := by
          rw [abs_of_nonneg hy_pos]
          exact le_min (by linarith [hy.1]) (by linarith [hy.2])
        have hU1 : U0 (y, s) = 1 := by
          dsimp [U0]
          rw [max_eq_right (le_trans zero_le_one hmin_ge), min_eq_left hmin_ge]
        dsimp only; rw [hU1]; norm_num
      rw [intervalIntegral.integral_congr (by rwa [uIcc_of_le hmid]),
        intervalIntegral.integral_const, smul_eq_mul, mul_one]
      ring
    linarith [hs.1]
  have houter_ge : T ^ 2 / 64 ≤
      ∫ s in (0 : ℝ)..T, ∫ y in (0 - T + s)..(0 + T - s), |U0 (y, s)| ^ (2 : ℝ) := by
    let G : ℝ → ℝ := fun s ↦ ∫ y in (0 - T + s)..(0 + T - s), |U0 (y, s)| ^ (2 : ℝ)
    have hG_int : ∀ a b : ℝ, IntervalIntegrable G volume a b := fun a b ↦
      (continuous_duhamelOp_inner hsq_cont 0 T).intervalIntegrable a b
    have hsplit1 := intervalIntegral.integral_add_adjacent_intervals (hG_int 0 (T / 4))
      (hG_int (T / 4) T)
    have hsplit2 := intervalIntegral.integral_add_adjacent_intervals (hG_int (T / 4) (T / 2))
      (hG_int (T / 2) T)
    have hn1 : 0 ≤ ∫ s in (0 : ℝ)..(T / 4), G s :=
      intervalIntegral.integral_nonneg (by linarith) fun s hs ↦
        intervalIntegral.integral_nonneg (by linarith [hs.2]) fun y _ ↦
          Real.rpow_nonneg (abs_nonneg _) 2
    have hn2 : 0 ≤ ∫ s in (T / 2)..T, G s :=
      intervalIntegral.integral_nonneg (by linarith) fun s hs ↦
        intervalIntegral.integral_nonneg (by linarith [hs.2]) fun y _ ↦
          Real.rpow_nonneg (abs_nonneg _) 2
    have hmid_int : ∫ s in (T / 4)..(T / 2), (T / 16 : ℝ) ≤ ∫ s in (T / 4)..(T / 2), G s :=
      intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
        (hG_int (T / 4) (T / 2)) hinner_ge
    rw [intervalIntegral.integral_const, smul_eq_mul] at hmid_int
    have hlen : (T / 2 - T / 4) * (T / 16) = T ^ 2 / 64 := by ring
    linarith
  have hdu_ge : T ^ 2 / 128 ≤ duhamelOp (fun z ↦ |U0 z| ^ (2 : ℝ)) 0 T := by
    rw [duhamelOp_apply]; linarith
  have hnorm_ge : (T + 1)⁻¹ * |duhamelOp (fun z ↦ |U0 z| ^ (2 : ℝ)) 0 T| ≤
      normThree 1 T (fun r ↦ duhamelOp (fun z ↦ |U0 z| ^ (2 : ℝ)) r.1 r.2) := by
    have hbdd := bddAbove_normThree zero_lt_one (le_of_lt hTpos)
      (continuous_duhamelOp hsq_cont).continuousOn (duhamelOp_inLightConeOn hsq_supp)
    rw [normThree_apply]
    simpa only [abs_zero, add_zero] using le_csSup hbdd ⟨0, T, ⟨le_of_lt hTpos, le_rfl⟩, rfl⟩
  have hT_inv : (2 * T)⁻¹ ≤ (T + 1)⁻¹ := inv_anti₀ (by linarith) (by linarith)
  have hlow_E : E < (T + 1)⁻¹ * |duhamelOp (fun z ↦ |U0 z| ^ (2 : ℝ)) 0 T| := by
    rw [abs_of_nonneg (by linarith [sq_nonneg T])]
    have h1 : (2 * T)⁻¹ * (T ^ 2 / 128) ≤ (T + 1)⁻¹ * (T ^ 2 / 128) :=
      mul_le_mul_of_nonneg_right hT_inv (by positivity)
    have h2 : (T + 1)⁻¹ * (T ^ 2 / 128) ≤
        (T + 1)⁻¹ * duhamelOp (fun z ↦ |U0 z| ^ (2 : ℝ)) 0 T :=
      mul_le_mul_of_nonneg_left hdu_ge (inv_nonneg.mpr (by linarith))
    have h3 : (2 * T)⁻¹ * (T ^ 2 / 128) = T / 256 := by
      field_simp [ne_of_gt hTpos]; ring
    linarith [le_abs_self E]
  exact ⟨T, U0, hTpos, hU0_cont, hU0_supp, hU0_normSup, lt_of_lt_of_le hlow_E hnorm_ge⟩

end

end Papers.arxiv_2205_07198
