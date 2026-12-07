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
# Nonlinear A Priori Estimates in the Strong Huygens Regime (`prop:apriori_zero`)

Proves the trilinear and nonlinear weighted Duhamel a priori estimates in `normThree` (`‖·‖₃`)
and `normFour` (`‖·‖₄`) of Proposition `prop:apriori_zero` (equation (5.5) and Section 7 in
`MST_arXiv3.tex`), along with the bilinear (`prop_apriori_zero_pair`)
and trilinear (`prop_apriori_zero_triple`) specializations used in the fixed-point argument.

## Main declarations

- `Papers.arxiv_2205_07198.normThree_duhamelOp_four_triple_le`,
  `normThree_duhamelOp_three_triple_le`,
  `normFour_duhamelDt_four_triple_le`,
  `normFour_duhamelDt_three_triple_le`,
  `normThree_duhamelDt_four_triple_le`,
  `normThree_duhamelDt_three_triple_le`: general 3-factor weighted nonlinear Duhamel estimates.
- `Papers.arxiv_2205_07198.prop_apriori_zero`: Proposition `prop:apriori_zero` (equation (5.5)).
- `Papers.arxiv_2205_07198.prop_apriori_zero_pair`,
  `prop_apriori_zero_triple`: bilinear and trilinear contraction specializations.

## Source correspondence

- Section 5 (, equation (5.5), lines 1270–1289) and Section 7
  (`Proof of Proposition \ref{prop:apriori_zero}`, lines 2096–2237) in
  `MST_arXiv3.tex` (`arXiv:2205.07198v4`).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2205_07198

open MeasureTheory Set

public section

/-! ### Private Algebraic, Continuity, and Integral Bounds -/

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

private lemma triple_zero_of_zero {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hpos : 0 < a + b + c) :
    (0 : ℝ) ^ a * (0 : ℝ) ^ b * (0 : ℝ) ^ c = 0 := by
  rcases lt_or_eq_of_le ha with ha' | rfl
  · rw [Real.zero_rpow (ne_of_gt ha'), zero_mul, zero_mul]
  · rcases lt_or_eq_of_le hb with hb' | rfl
    · rw [Real.zero_rpow (ne_of_gt hb'), mul_zero, zero_mul]
    · rw [Real.zero_rpow (ne_of_gt (by linarith : 0 < c)), mul_zero]

private lemma triple_inLightConeOn {R T a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hpos : 0 < a + b + c) {V₁ V₂ V₃ : ℝ × ℝ → ℝ}
    (hsupp₁ : InLightConeOn R T V₁) (hsupp₂ : InLightConeOn R T V₂)
    (hsupp₃ : InLightConeOn R T V₃) :
    InLightConeOn R T (fun z ↦ |V₁ z| ^ a * |V₂ z| ^ b * |V₃ z| ^ c) := by
  rw [inLightConeOn_iff]
  intro x t ht hgt
  rw [inLightConeOn_iff.mp hsupp₁ x t ht hgt, inLightConeOn_iff.mp hsupp₂ x t ht hgt,
    inLightConeOn_iff.mp hsupp₃ x t ht hgt, abs_zero]
  exact triple_zero_of_zero ha hb hpos

private lemma prod3_rpow_scale {x₁ x₂ x₃ C₁ C₂ C₃ K a b c q : ℝ}
    (hx₁ : 0 ≤ x₁) (hx₂ : 0 ≤ x₂) (hx₃ : 0 ≤ x₃)
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃) (hK : 0 ≤ K)
    (h1 : x₁ ≤ C₁ * K) (h2 : x₂ ≤ C₂ * K) (h3 : x₃ ≤ C₃ * K)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (habc : a + b + c = q) :
    x₁ ^ a * x₂ ^ b * x₃ ^ c ≤ C₁ ^ a * C₂ ^ b * C₃ ^ c * K ^ q := by
  have hp1 : x₁ ^ a ≤ C₁ ^ a * K ^ a := by
    rw [← Real.mul_rpow hC₁ hK]; exact Real.rpow_le_rpow hx₁ h1 ha
  have hp2 : x₂ ^ b ≤ C₂ ^ b * K ^ b := by
    rw [← Real.mul_rpow hC₂ hK]; exact Real.rpow_le_rpow hx₂ h2 hb
  have hp3 : x₃ ^ c ≤ C₃ ^ c * K ^ c := by
    rw [← Real.mul_rpow hC₃ hK]; exact Real.rpow_le_rpow hx₃ h3 hc
  have hKpow : K ^ a * K ^ b * K ^ c = K ^ q := by
    rcases eq_or_lt_of_le hK with rfl | hKpos
    · rw [← habc]
      rcases lt_or_eq_of_le ha with ha' | rfl
      · simp [Real.zero_rpow (ne_of_gt ha'),
          Real.zero_rpow (ne_of_gt (by linarith : 0 < a + b + c))]
      rcases lt_or_eq_of_le hb with hb' | rfl
      · simp [Real.zero_rpow (ne_of_gt hb'),
          Real.zero_rpow (ne_of_gt (by linarith : 0 < b + c))]
      rcases lt_or_eq_of_le hc with hc' | rfl
      · simp [Real.zero_rpow (ne_of_gt hc')]
      simp
    · rw [← Real.rpow_add hKpos, ← Real.rpow_add hKpos, habc]
  calc x₁ ^ a * x₂ ^ b * x₃ ^ c
      ≤ (C₁ ^ a * K ^ a) * (C₂ ^ b * K ^ b) * (C₃ ^ c * K ^ c) := by gcongr
    _ = C₁ ^ a * C₂ ^ b * C₃ ^ c * (K ^ a * K ^ b * K ^ c) := by ring
    _ = C₁ ^ a * C₂ ^ b * C₃ ^ c * K ^ q := by rw [hKpow]

private lemma prod3_rpow_nonneg {n₁ n₂ n₃ : ℝ} (h₁ : 0 ≤ n₁) (h₂ : 0 ≤ n₂) (h₃ : 0 ≤ n₃)
    (a b c : ℝ) : 0 ≤ n₁ ^ a * n₂ ^ b * n₃ ^ c :=
  mul_nonneg (mul_nonneg (Real.rpow_nonneg h₁ a) (Real.rpow_nonneg h₂ b))
    (Real.rpow_nonneg h₃ c)

private lemma mul3_le_of_first {a₁ a₂ b c : ℝ} (ha : a₁ ≤ a₂) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    a₁ * b * c ≤ a₂ * b * c :=
  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ha hb) hc

private lemma four_triple_pointwise {p R T a b c : ℝ} (hp : 0 < p) (hRpos : 0 < R)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (habc : a + b + c = p) {W₁ W₂ W₃ : ℝ × ℝ → ℝ}
    (hW₁ : ContinuousOn W₁ (univ ×ˢ Icc (0 : ℝ) T)) (hsupp₁ : InLightConeOn R T W₁)
    (hW₂ : ContinuousOn W₂ (univ ×ˢ Icc (0 : ℝ) T)) (hsupp₂ : InLightConeOn R T W₂)
    (hW₃ : ContinuousOn W₃ (univ ×ˢ Icc (0 : ℝ) T)) (hsupp₃ : InLightConeOn R T W₃)
    {y s t : ℝ} (hs : s ∈ Icc (0 : ℝ) t) (htT : t ≤ T) :
    |W₁ (y, s)| ^ a * |W₂ (y, s)| ^ b * |W₃ (y, s)| ^ c ≤
      ((normFour R T W₁) ^ a * (normFour R T W₂) ^ b * (normFour R T W₃) ^ c) *
        (1 + (2 : ℝ) ^ p * (T + R) ^ p * exteriorConeInd R y s) := by
  have hsT : s ∈ Icc (0 : ℝ) T := ⟨hs.1, le_trans hs.2 htT⟩
  have hTRpos : 0 < T + R := by linarith [hs.1, hs.2, htT]
  let Nprod := (normFour R T W₁) ^ a * (normFour R T W₂) ^ b * (normFour R T W₃) ^ c
  have hN_nn : 0 ≤ Nprod := prod3_rpow_nonneg
    (normFour_nonneg R T W₁) (normFour_nonneg R T W₂) (normFour_nonneg R T W₃) a b c
  by_cases hy : s + R < |y|
  · rw [inLightConeOn_iff.mp hsupp₁ y s hsT hy, inLightConeOn_iff.mp hsupp₂ y s hsT hy,
      inLightConeOn_iff.mp hsupp₃ y s hsT hy, abs_zero,
      triple_zero_of_zero ha hb (by linarith)]
    exact mul_nonneg hN_nn (by positivity [exteriorConeInd_nonneg R y s])
  · push Not at hy
    by_cases hD : R ≤ s - |y|
    · have hsc := prod3_rpow_scale (abs_nonneg _) (abs_nonneg _) (abs_nonneg _)
        (normFour_nonneg R T W₁) (normFour_nonneg R T W₂) (normFour_nonneg R T W₃) zero_le_one
        (by have h := abs_le_normFour (x := y) hRpos hW₁ hsupp₁ hsT
            rwa [ite_eq_left_iff.mpr fun h' ↦ False.elim (h' hD)] at h)
        (by have h := abs_le_normFour (x := y) hRpos hW₂ hsupp₂ hsT
            rwa [ite_eq_left_iff.mpr fun h' ↦ False.elim (h' hD)] at h)
        (by have h := abs_le_normFour (x := y) hRpos hW₃ hsupp₃ hsT
            rwa [ite_eq_left_iff.mpr fun h' ↦ False.elim (h' hD)] at h) ha hb hc habc
      rw [Real.one_rpow, mul_one] at hsc
      have hfac : (1 : ℝ) ≤ 1 + (2 : ℝ) ^ p * (T + R) ^ p * exteriorConeInd R y s := by
        have : 0 ≤ (2 : ℝ) ^ p * (T + R) ^ p * exteriorConeInd R y s :=
          mul_nonneg (mul_nonneg (Real.rpow_nonneg zero_le_two p)
            (Real.rpow_nonneg (le_of_lt hTRpos) p)) (exteriorConeInd_nonneg R y s)
        linarith
      exact le_trans hsc (by simpa [Nprod] using mul_le_mul_of_nonneg_left hfac hN_nn)
    · push Not at hD
      rw [exteriorConeInd_eq_one_of_mem hy hD, mul_one]
      have hw_fac : (if R ≤ s - |y| then 1 else s + |y| + R) ≤ 2 * (T + R) := by
        split_ifs
        · linarith
        · linarith [hy, hs.2, htT]
      have hsc := prod3_rpow_scale (abs_nonneg _) (abs_nonneg _) (abs_nonneg _)
        (normFour_nonneg R T W₁) (normFour_nonneg R T W₂) (normFour_nonneg R T W₃)
        (by linarith : 0 ≤ 2 * (T + R))
        (le_trans (abs_le_normFour hRpos hW₁ hsupp₁ hsT)
          (mul_le_mul_of_nonneg_left hw_fac (normFour_nonneg R T W₁)))
        (le_trans (abs_le_normFour hRpos hW₂ hsupp₂ hsT)
          (mul_le_mul_of_nonneg_left hw_fac (normFour_nonneg R T W₂)))
        (le_trans (abs_le_normFour hRpos hW₃ hsupp₃ hsT)
          (mul_le_mul_of_nonneg_left hw_fac (normFour_nonneg R T W₃))) ha hb hc habc
      rw [Real.mul_rpow zero_le_two (le_of_lt hTRpos)] at hsc
      exact le_trans hsc (mul_le_mul_of_nonneg_left (by linarith) hN_nn)

private lemma three_triple_pointwise {q R T a b c : ℝ} (hq : 0 < q) (hRpos : 0 < R)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (habc : a + b + c = q) {U₁ U₂ U₃ : ℝ × ℝ → ℝ}
    (hU₁ : ContinuousOn U₁ (univ ×ˢ Icc (0 : ℝ) T)) (hsupp₁ : InLightConeOn R T U₁)
    (hU₂ : ContinuousOn U₂ (univ ×ˢ Icc (0 : ℝ) T)) (hsupp₂ : InLightConeOn R T U₂)
    (hU₃ : ContinuousOn U₃ (univ ×ˢ Icc (0 : ℝ) T)) (hsupp₃ : InLightConeOn R T U₃)
    {y s t : ℝ} (hs : s ∈ Icc (0 : ℝ) t) (htT : t ≤ T) :
    |U₁ (y, s)| ^ a * |U₂ (y, s)| ^ b * |U₃ (y, s)| ^ c ≤
      ((normThree R T U₁) ^ a * (normThree R T U₂) ^ b * (normThree R T U₃) ^ c) *
        ((2 : ℝ) ^ q * (T + R) ^ q) := by
  have hsT : s ∈ Icc (0 : ℝ) T := ⟨hs.1, le_trans hs.2 htT⟩
  have hTRpos : 0 < T + R := by linarith [hs.1, hs.2, htT]
  let Nprod := (normThree R T U₁) ^ a * (normThree R T U₂) ^ b * (normThree R T U₃) ^ c
  have hN_nn : 0 ≤ Nprod := prod3_rpow_nonneg
    (normThree_nonneg R T U₁) (normThree_nonneg R T U₂) (normThree_nonneg R T U₃) a b c
  by_cases hy : s + R < |y|
  · rw [inLightConeOn_iff.mp hsupp₁ y s hsT hy, inLightConeOn_iff.mp hsupp₂ y s hsT hy,
      inLightConeOn_iff.mp hsupp₃ y s hsT hy, abs_zero,
      triple_zero_of_zero ha hb (by linarith)]
    exact mul_nonneg hN_nn (by positivity)
  · push Not at hy
    have hu_fac : s + |y| + R ≤ 2 * (T + R) := by linarith [hy, hs.2, htT]
    have hsc := prod3_rpow_scale (abs_nonneg _) (abs_nonneg _) (abs_nonneg _)
      (normThree_nonneg R T U₁) (normThree_nonneg R T U₂) (normThree_nonneg R T U₃)
      (by linarith : 0 ≤ 2 * (T + R))
      (le_trans (abs_le_normThree hRpos hU₁ hsupp₁ hsT)
        (mul_le_mul_of_nonneg_left hu_fac (normThree_nonneg R T U₁)))
      (le_trans (abs_le_normThree hRpos hU₂ hsupp₂ hsT)
        (mul_le_mul_of_nonneg_left hu_fac (normThree_nonneg R T U₂)))
      (le_trans (abs_le_normThree hRpos hU₃ hsupp₃ hsT)
        (mul_le_mul_of_nonneg_left hu_fac (normThree_nonneg R T U₃))) ha hb hc habc
    rwa [Real.mul_rpow zero_le_two (le_of_lt hTRpos)] at hsc

private lemma duhamelOp_four_triple_bound {p R T Nprod x t : ℝ} (hp : 1 < p) (hR : 1 ≤ R)
    (hN : 0 ≤ Nprod) (ht : t ∈ Icc (0 : ℝ) T)
    {v : ℝ × ℝ → ℝ} (hv_cont : Continuous v) (hv_nonneg : ∀ z, 0 ≤ v z)
    (hpoint : ∀ y s, s ∈ Icc (0 : ℝ) t →
      v (y, s) ≤ Nprod * (1 + (2 : ℝ) ^ p * (T + R) ^ p * exteriorConeInd R y s)) :
    |duhamelOp v x t| ≤ (1 + 2 * R * (2 : ℝ) ^ p) * Nprod * (T + R) ^ p * (t + |x| + R) := by
  have hRpos : 0 < R := by linarith
  have h2p_nn : 0 ≤ (2 : ℝ) ^ p := Real.rpow_nonneg zero_le_two p
  have hTRp_nn : 0 ≤ (T + R) ^ p := Real.rpow_nonneg (by linarith [ht.1, ht.2]) p
  have hTR_le_p : T + R ≤ (T + R) ^ p := by
    have h1 := Real.rpow_le_rpow_of_exponent_le (by linarith [ht.1, ht.2] : 1 ≤ T + R)
      (le_of_lt hp)
    rwa [Real.rpow_one] at h1
  rw [abs_of_nonneg (duhamelOp_nonneg ht.1 fun y s _ _ ↦ hv_nonneg (y, s)), duhamelOp_apply]
  have hint_inner : ∀ s ∈ Icc (0 : ℝ) t,
      ∫ y in (x - t + s)..(x + t - s), v (y, s) ≤
        Nprod * (2 + 4 * R * (2 : ℝ) ^ p) * (T + R) ^ p := by
    intro s hs
    have hi := intervalIntegrable_exteriorConeInd_y R s (x - t + s) (x + t - s)
    calc ∫ y in (x - t + s)..(x + t - s), v (y, s)
        ≤ ∫ y in (x - t + s)..(x + t - s),
            Nprod * (1 + (2 : ℝ) ^ p * (T + R) ^ p * exteriorConeInd R y s) :=
          intervalIntegral.integral_mono_on (by linarith [hs.2])
            ((hv_cont.comp (Continuous.prodMk continuous_id continuous_const)).intervalIntegrable
              _ _)
            ((intervalIntegrable_const.add (hi.const_mul _)).const_mul Nprod) fun y _ ↦
              hpoint y s hs
      _ = Nprod * ((∫ y in (x - t + s)..(x + t - s), (1 : ℝ)) +
            (2 : ℝ) ^ p * (T + R) ^ p *
              ∫ y in (x - t + s)..(x + t - s), exteriorConeInd R y s) := by
          rw [intervalIntegral.integral_const_mul,
            intervalIntegral.integral_add intervalIntegrable_const (hi.const_mul _),
            intervalIntegral.integral_const_mul]
      _ ≤ Nprod * (2 * (T + R) ^ p + (2 : ℝ) ^ p * (T + R) ^ p * (4 * R)) := by
          simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one]
          exact mul_le_mul_of_nonneg_left (add_le_add (by linarith [hs.1, ht.2])
            (mul_le_mul_of_nonneg_left (integral_exteriorConeInd_y_le hRpos hs.2)
              (mul_nonneg h2p_nn hTRp_nn))) hN
      _ = Nprod * (2 + 4 * R * (2 : ℝ) ^ p) * (T + R) ^ p := by ring
  have hint_outer : ∫ s in (0 : ℝ)..t, ∫ y in (x - t + s)..(x + t - s), v (y, s) ≤
      t * (Nprod * (2 + 4 * R * (2 : ℝ) ^ p) * (T + R) ^ p) := by
    have hm := intervalIntegral.integral_mono_on (μ := volume) ht.1
      ((continuous_duhamelOp_inner hv_cont x t).intervalIntegrable 0 t)
      intervalIntegrable_const hint_inner
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hm; exact hm
  have hRHS_nn : 0 ≤ Nprod * (2 + 4 * R * (2 : ℝ) ^ p) * (T + R) ^ p :=
    mul_nonneg (mul_nonneg hN (add_nonneg zero_le_two
      (mul_nonneg (mul_nonneg (by norm_num) (le_of_lt hRpos)) h2p_nn))) hTRp_nn
  calc (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..t, ∫ y in (x - t + s)..(x + t - s), v (y, s)
      ≤ (1 / 2 : ℝ) * (t * (Nprod * (2 + 4 * R * (2 : ℝ) ^ p) * (T + R) ^ p)) :=
        mul_le_mul_of_nonneg_left hint_outer (by positivity)
    _ ≤ (1 / 2 : ℝ) * ((t + |x| + R) * (Nprod * (2 + 4 * R * (2 : ℝ) ^ p) * (T + R) ^ p)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (by linarith [abs_nonneg x]) hRHS_nn) (by positivity)
    _ = (1 + 2 * R * (2 : ℝ) ^ p) * Nprod * (T + R) ^ p * (t + |x| + R) := by ring

private lemma duhamelDt_four_triple_bound {p R T Nprod x t : ℝ} (hp : 1 < p) (hR : 1 ≤ R)
    (hN : 0 ≤ Nprod) (ht : t ∈ Icc (0 : ℝ) T)
    {v : ℝ × ℝ → ℝ} (hv_cont : Continuous v) (hv_nonneg : ∀ z, 0 ≤ v z)
    (hpoint : ∀ y s, s ∈ Icc (0 : ℝ) t →
      v (y, s) ≤ Nprod * (1 + (2 : ℝ) ^ p * (T + R) ^ p * exteriorConeInd R y s)) :
    |duhamelDt v x t| ≤
      (1 + R * (2 : ℝ) ^ p) * Nprod * (T + R) ^ p *
        (if R ≤ t - |x| then 1 else t + |x| + R) := by
  have hTRpos : 0 < T + R := by linarith [ht.1, ht.2]
  rw [abs_of_nonneg (duhamelDt_nonneg ht.1 fun y s _ ↦ hv_nonneg (y, s)), duhamelDt_apply]
  have hv_int : IntervalIntegrable (fun s ↦ v (x + t - s, s) + v (x - t + s, s)) volume 0 t :=
    ((hv_cont.comp (by fun_prop)).add (hv_cont.comp (by fun_prop))).intervalIntegrable 0 t
  have hi1 := intervalIntegrable_exteriorConeInd_char R x t 0 t
  have hi2 := intervalIntegrable_exteriorConeInd_char R (-x) t 0 t
  have hint_char : ∫ s in (0 : ℝ)..t, (v (x + t - s, s) + v (x - t + s, s)) ≤
      Nprod * (2 * t + (2 : ℝ) ^ p * (T + R) ^ p *
        ((∫ s in (0 : ℝ)..t, exteriorConeInd R (t - s + x) s) +
          (∫ s in (0 : ℝ)..t, exteriorConeInd R (t - s + (-x)) s))) := by
    calc ∫ s in (0 : ℝ)..t, (v (x + t - s, s) + v (x - t + s, s))
        ≤ ∫ s in (0 : ℝ)..t,
            Nprod * (2 + (2 : ℝ) ^ p * (T + R) ^ p *
              (exteriorConeInd R (t - s + x) s + exteriorConeInd R (t - s + (-x)) s)) := by
          refine intervalIntegral.integral_mono_on ht.1 hv_int
            ((intervalIntegrable_const.add ((hi1.add hi2).const_mul _)).const_mul Nprod)
            fun s hs ↦ ?_
          have h1 := hpoint (t - s + x) s hs
          have h2 := hpoint (x - t + s) s hs
          rw [exteriorConeInd_char_symm] at h2
          have hx_eq : x + t - s = t - s + x := by ring
          rw [hx_eq]; linarith
      _ = Nprod * ((∫ s in (0 : ℝ)..t, (2 : ℝ)) + (2 : ℝ) ^ p * (T + R) ^ p *
            ((∫ s in (0 : ℝ)..t, exteriorConeInd R (t - s + x) s) +
              (∫ s in (0 : ℝ)..t, exteriorConeInd R (t - s + (-x)) s))) := by
          rw [intervalIntegral.integral_const_mul,
            intervalIntegral.integral_add intervalIntegrable_const ((hi1.add hi2).const_mul _),
            intervalIntegral.integral_const_mul, intervalIntegral.integral_add hi1 hi2]
      _ = Nprod * (2 * t + (2 : ℝ) ^ p * (T + R) ^ p *
            ((∫ s in (0 : ℝ)..t, exteriorConeInd R (t - s + x) s) +
              (∫ s in (0 : ℝ)..t, exteriorConeInd R (t - s + (-x)) s))) := by
          simp only [intervalIntegral.integral_const, smul_eq_mul]; ring
  let W_fac : ℝ := if R ≤ t - |x| then 1 else t + |x| + R
  have hW_ge_one : 1 ≤ W_fac := by
    dsimp [W_fac]; split_ifs <;> linarith [ht.1, abs_nonneg x]
  have ht_le_TRp : t ≤ (T + R) ^ p := by
    have h1 := Real.rpow_le_rpow_of_exponent_le (by linarith [ht.1, ht.2] : 1 ≤ T + R)
      (le_of_lt hp)
    rw [Real.rpow_one] at h1; linarith [ht.2]
  have ht_W : t ≤ (T + R) ^ p * W_fac :=
    le_trans ht_le_TRp (by simpa only [mul_one] using
      mul_le_mul_of_nonneg_left hW_ge_one (Real.rpow_nonneg (le_of_lt hTRpos) p))
  calc (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..t, (v (x + t - s, s) + v (x - t + s, s))
      ≤ (1 / 2 : ℝ) * (Nprod * (2 * t + (2 : ℝ) ^ p * (T + R) ^ p *
          ((∫ s in (0 : ℝ)..t, exteriorConeInd R (t - s + x) s) +
            (∫ s in (0 : ℝ)..t, exteriorConeInd R (t - s + (-x)) s)))) :=
        mul_le_mul_of_nonneg_left hint_char (by positivity)
    _ ≤ (1 / 2 : ℝ) * (Nprod * (2 * ((T + R) ^ p * W_fac) +
          (2 : ℝ) ^ p * (T + R) ^ p * (2 * R * W_fac))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add (by linarith)
          (mul_le_mul_of_nonneg_left (integral_exteriorConeInd_char_sum_le hR ht.1)
            (by positivity))) hN) (by positivity)
    _ = ((1 + R * (2 : ℝ) ^ p) * Nprod * (T + R) ^ p) * W_fac := by ring

private lemma duhamelOp_three_triple_bound {q R T Nprod x t : ℝ} (hR : 1 ≤ R)
    (hN : 0 ≤ Nprod) (ht : t ∈ Icc (0 : ℝ) T)
    {v : ℝ × ℝ → ℝ} (hv_cont : Continuous v) (hv_nonneg : ∀ z, 0 ≤ v z)
    (hpoint : ∀ y s, s ∈ Icc (0 : ℝ) t → v (y, s) ≤ Nprod * ((2 : ℝ) ^ q * (T + R) ^ q)) :
    |duhamelOp v x t| ≤ (2 : ℝ) ^ q * Nprod * (T + R) ^ (q + 1) * (t + |x| + R) := by
  let M : ℝ := Nprod * ((2 : ℝ) ^ q * (T + R) ^ q)
  have hTRpos : 0 < T + R := by linarith [ht.1, ht.2]
  have hM : 0 ≤ M := mul_nonneg hN (mul_nonneg (Real.rpow_nonneg zero_le_two q)
    (Real.rpow_nonneg (le_of_lt hTRpos) q))
  rw [abs_of_nonneg (duhamelOp_nonneg ht.1 fun y s _ _ ↦ hv_nonneg (y, s)), duhamelOp_apply]
  have hint_inner : ∀ s ∈ Icc (0 : ℝ) t,
      ∫ y in (x - t + s)..(x + t - s), v (y, s) ≤ M * (2 * (T + R)) := by
    intro s hs
    have hm : ∫ y in (x - t + s)..(x + t - s), v (y, s) ≤
        ∫ _ in (x - t + s)..(x + t - s), M :=
      intervalIntegral.integral_mono_on (by linarith [hs.2])
        ((hv_cont.comp (Continuous.prodMk continuous_id continuous_const)).intervalIntegrable _ _)
        intervalIntegrable_const fun y _ ↦ hpoint y s hs
    rw [intervalIntegral.integral_const, smul_eq_mul] at hm
    calc ∫ y in (x - t + s)..(x + t - s), v (y, s)
        ≤ (x + t - s - (x - t + s)) * M := hm
      _ ≤ (2 * (T + R)) * M := mul_le_mul_of_nonneg_right (by linarith [hs.1, ht.2]) hM
      _ = M * (2 * (T + R)) := by ring
  have hint_outer : ∫ s in (0 : ℝ)..t, ∫ y in (x - t + s)..(x + t - s), v (y, s) ≤
      t * (M * (2 * (T + R))) := by
    have hm := intervalIntegral.integral_mono_on (μ := volume) ht.1
      ((continuous_duhamelOp_inner hv_cont x t).intervalIntegrable 0 t)
      intervalIntegrable_const hint_inner
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hm; exact hm
  have hTR_q1 : (T + R) ^ q * (T + R) = (T + R) ^ (q + 1) := by
    rw [Real.rpow_add hTRpos, Real.rpow_one]
  calc (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..t, ∫ y in (x - t + s)..(x + t - s), v (y, s)
      ≤ (1 / 2 : ℝ) * (t * (M * (2 * (T + R)))) :=
        mul_le_mul_of_nonneg_left hint_outer (by positivity)
    _ ≤ (1 / 2 : ℝ) * ((t + |x| + R) * (M * (2 * (T + R)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith [abs_nonneg x])
          (mul_nonneg hM (by linarith))) (by positivity)
    _ = (2 : ℝ) ^ q * Nprod * ((T + R) ^ q * (T + R)) * (t + |x| + R) := by dsimp [M]; ring
    _ = (2 : ℝ) ^ q * Nprod * (T + R) ^ (q + 1) * (t + |x| + R) := by rw [hTR_q1]

private lemma duhamelDt_three_triple_bound {q R T Nprod x t : ℝ} (hR : 1 ≤ R)
    (hN : 0 ≤ Nprod) (ht : t ∈ Icc (0 : ℝ) T)
    {v : ℝ × ℝ → ℝ} (hv_cont : Continuous v) (hv_nonneg : ∀ z, 0 ≤ v z)
    (hpoint : ∀ y s, s ∈ Icc (0 : ℝ) t → v (y, s) ≤ Nprod * ((2 : ℝ) ^ q * (T + R) ^ q)) :
    |duhamelDt v x t| ≤
      (2 : ℝ) ^ q * Nprod * (T + R) ^ (q + 1) *
        (if R ≤ t - |x| then 1 else t + |x| + R) := by
  let M : ℝ := Nprod * ((2 : ℝ) ^ q * (T + R) ^ q)
  have hTRpos : 0 < T + R := by linarith [ht.1, ht.2]
  have hM : 0 ≤ M := mul_nonneg hN (mul_nonneg (Real.rpow_nonneg zero_le_two q)
    (Real.rpow_nonneg (le_of_lt hTRpos) q))
  rw [abs_of_nonneg (duhamelDt_nonneg ht.1 fun y s _ ↦ hv_nonneg (y, s)), duhamelDt_apply]
  have hv_int : IntervalIntegrable (fun s ↦ v (x + t - s, s) + v (x - t + s, s)) volume 0 t :=
    ((hv_cont.comp (by fun_prop)).add (hv_cont.comp (by fun_prop))).intervalIntegrable 0 t
  have hint_char : ∫ s in (0 : ℝ)..t, (v (x + t - s, s) + v (x - t + s, s)) ≤ 2 * M * t := by
    have hm := intervalIntegral.integral_mono_on (μ := volume) ht.1 hv_int
      intervalIntegrable_const fun s hs ↦ add_le_add (hpoint _ s hs) (hpoint _ s hs)
    simp only [intervalIntegral.integral_const, smul_eq_mul] at hm; linarith
  let W_fac : ℝ := if R ≤ t - |x| then 1 else t + |x| + R
  have hW_ge_one : 1 ≤ W_fac := by dsimp [W_fac]; split_ifs <;> linarith [ht.1, abs_nonneg x]
  have ht_le : t ≤ (T + R) * W_fac := by nlinarith [ht.2]
  have hTR_q1 : (T + R) ^ q * (T + R) = (T + R) ^ (q + 1) := by
    rw [Real.rpow_add hTRpos, Real.rpow_one]
  calc (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..t, (v (x + t - s, s) + v (x - t + s, s))
      ≤ (1 / 2 : ℝ) * (2 * M * t) := mul_le_mul_of_nonneg_left hint_char (by positivity)
    _ ≤ (1 / 2 : ℝ) * (2 * M * ((T + R) * W_fac)) := by gcongr
    _ = (2 : ℝ) ^ q * Nprod * ((T + R) ^ q * (T + R)) * W_fac := by dsimp [M]; ring
    _ = (2 : ℝ) ^ q * Nprod * (T + R) ^ (q + 1) * W_fac := by rw [hTR_q1]

/-! ### General Weighted Nonlinear Estimates -/

/-- General 3-factor `normThree` estimate for `duhamelOp (|W₁|^a * |W₂|^b * |W₃|^c)` with
`a + b + c = p` and `1 < p`. -/
theorem normThree_duhamelOp_four_triple_le {p R T a b c : ℝ} (hp : 1 < p) (hR : 1 ≤ R) (hT : 0 < T)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (habc : a + b + c = p) {W₁ W₂ W₃ : ℝ × ℝ → ℝ}
    (hW₁ : ContinuousOn W₁ (univ ×ˢ Icc (0 : ℝ) T)) (hsupp₁ : InLightConeOn R T W₁)
    (hW₂ : ContinuousOn W₂ (univ ×ˢ Icc (0 : ℝ) T)) (hsupp₂ : InLightConeOn R T W₂)
    (hW₃ : ContinuousOn W₃ (univ ×ˢ Icc (0 : ℝ) T)) (hsupp₃ : InLightConeOn R T W₃) :
    normThree R T (fun r ↦ duhamelOp (fun z ↦ |W₁ z| ^ a * |W₂ z| ^ b * |W₃ z| ^ c) r.1 r.2) ≤
      (1 + 2 * R * (2 : ℝ) ^ p) * (normFour R T W₁) ^ a * (normFour R T W₂) ^ b *
        (normFour R T W₃) ^ c * (T + R) ^ p := by
  let v : ℝ × ℝ → ℝ := fun z ↦ |W₁ z| ^ a * |W₂ z| ^ b * |W₃ z| ^ c
  let vc : ℝ × ℝ → ℝ := fun r ↦ v (r.1, clampTime T r.2)
  have hvc_cont : Continuous vc := continuous_clampTime_comp (le_of_lt hT)
    (continuousOn_mul3_rpow hW₁ hW₂ hW₃ ha hb hc)
  have hN_nn := prod3_rpow_nonneg
    (normFour_nonneg R T W₁) (normFour_nonneg R T W₂) (normFour_nonneg R T W₃) a b c
  have h1 : normThree R T (fun r ↦ duhamelOp v r.1 r.2) ≤
      (1 + 2 * R * (2 : ℝ) ^ p) *
        ((normFour R T W₁) ^ a * (normFour R T W₂) ^ b * (normFour R T W₃) ^ c) *
        (T + R) ^ p := by
    refine normThree_le_of_abs_le (by linarith) (le_of_lt hT)
      (mul_nonneg (mul_nonneg (by positivity) hN_nn)
        (Real.rpow_nonneg (by linarith : 0 ≤ T + R) p))
      (duhamelOp_inLightConeOn
        (triple_inLightConeOn ha hb (by linarith : 0 < a + b + c) hsupp₁ hsupp₂ hsupp₃))
      fun x t ht _ ↦ ?_
    rw [← duhamelOp_clampTime v x ht]
    exact duhamelOp_four_triple_bound hp hR hN_nn ht hvc_cont
      (fun _ ↦ by positivity) fun y s hs ↦ by
        have hsT : s ∈ Icc (0 : ℝ) T := ⟨hs.1, le_trans hs.2 ht.2⟩
        simpa only [vc, clampTime_of_mem_Icc hsT] using
          four_triple_pointwise (by linarith) (by linarith) ha hb hc habc
            hW₁ hsupp₁ hW₂ hsupp₂ hW₃ hsupp₃ hs ht.2
  convert h1 using 1; ring

/-- General 3-factor `normThree` estimate for `duhamelOp (|U₁|^a * |U₂|^b * |U₃|^c)` with
`a + b + c = q` and `0 < q`. -/
theorem normThree_duhamelOp_three_triple_le {q R T a b c : ℝ} (hq : 0 < q) (hR : 1 ≤ R)
    (hT : 0 < T) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (habc : a + b + c = q)
    {U₁ U₂ U₃ : ℝ × ℝ → ℝ}
    (hU₁ : ContinuousOn U₁ (univ ×ˢ Icc (0 : ℝ) T)) (hsupp₁ : InLightConeOn R T U₁)
    (hU₂ : ContinuousOn U₂ (univ ×ˢ Icc (0 : ℝ) T)) (hsupp₂ : InLightConeOn R T U₂)
    (hU₃ : ContinuousOn U₃ (univ ×ˢ Icc (0 : ℝ) T)) (hsupp₃ : InLightConeOn R T U₃) :
    normThree R T (fun r ↦ duhamelOp (fun z ↦ |U₁ z| ^ a * |U₂ z| ^ b * |U₃ z| ^ c) r.1 r.2) ≤
      (2 : ℝ) ^ q * (normThree R T U₁) ^ a * (normThree R T U₂) ^ b *
        (normThree R T U₃) ^ c * (T + R) ^ (q + 1) := by
  let v : ℝ × ℝ → ℝ := fun z ↦ |U₁ z| ^ a * |U₂ z| ^ b * |U₃ z| ^ c
  let vc : ℝ × ℝ → ℝ := fun r ↦ v (r.1, clampTime T r.2)
  have hvc_cont : Continuous vc := continuous_clampTime_comp (le_of_lt hT)
    (continuousOn_mul3_rpow hU₁ hU₂ hU₃ ha hb hc)
  have hN_nn := prod3_rpow_nonneg
    (normThree_nonneg R T U₁) (normThree_nonneg R T U₂) (normThree_nonneg R T U₃) a b c
  have h1 : normThree R T (fun r ↦ duhamelOp v r.1 r.2) ≤
      (2 : ℝ) ^ q *
        ((normThree R T U₁) ^ a * (normThree R T U₂) ^ b * (normThree R T U₃) ^ c) *
        (T + R) ^ (q + 1) := by
    refine normThree_le_of_abs_le (by linarith) (le_of_lt hT)
      (mul_nonneg (mul_nonneg (Real.rpow_nonneg zero_le_two q) hN_nn)
        (Real.rpow_nonneg (by linarith : 0 ≤ T + R) (q + 1)))
      (duhamelOp_inLightConeOn
        (triple_inLightConeOn ha hb (by linarith : 0 < a + b + c) hsupp₁ hsupp₂ hsupp₃))
      fun x t ht _ ↦ ?_
    rw [← duhamelOp_clampTime v x ht]
    exact duhamelOp_three_triple_bound hR hN_nn ht hvc_cont
      (fun _ ↦ by positivity) fun y s hs ↦ by
        have hsT : s ∈ Icc (0 : ℝ) T := ⟨hs.1, le_trans hs.2 ht.2⟩
        simpa only [vc, clampTime_of_mem_Icc hsT] using
          three_triple_pointwise hq (by linarith) ha hb hc habc
            hU₁ hsupp₁ hU₂ hsupp₂ hU₃ hsupp₃ hs ht.2
  convert h1 using 1; ring

/-- General 3-factor `normFour` estimate for `duhamelDt (|W₁|^a * |W₂|^b * |W₃|^c)` with
`a + b + c = p` and `1 < p`. -/
theorem normFour_duhamelDt_four_triple_le {p R T a b c : ℝ} (hp : 1 < p) (hR : 1 ≤ R) (hT : 0 < T)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (habc : a + b + c = p) {W₁ W₂ W₃ : ℝ × ℝ → ℝ}
    (hW₁ : ContinuousOn W₁ (univ ×ˢ Icc (0 : ℝ) T)) (hsupp₁ : InLightConeOn R T W₁)
    (hW₂ : ContinuousOn W₂ (univ ×ˢ Icc (0 : ℝ) T)) (hsupp₂ : InLightConeOn R T W₂)
    (hW₃ : ContinuousOn W₃ (univ ×ˢ Icc (0 : ℝ) T)) (hsupp₃ : InLightConeOn R T W₃) :
    normFour R T (fun r ↦ duhamelDt (fun z ↦ |W₁ z| ^ a * |W₂ z| ^ b * |W₃ z| ^ c) r.1 r.2) ≤
      (1 + R * (2 : ℝ) ^ p) * (normFour R T W₁) ^ a * (normFour R T W₂) ^ b *
        (normFour R T W₃) ^ c * (T + R) ^ p := by
  let v : ℝ × ℝ → ℝ := fun z ↦ |W₁ z| ^ a * |W₂ z| ^ b * |W₃ z| ^ c
  let vc : ℝ × ℝ → ℝ := fun r ↦ v (r.1, clampTime T r.2)
  have hvc_cont : Continuous vc := continuous_clampTime_comp (le_of_lt hT)
    (continuousOn_mul3_rpow hW₁ hW₂ hW₃ ha hb hc)
  have hN_nn := prod3_rpow_nonneg
    (normFour_nonneg R T W₁) (normFour_nonneg R T W₂) (normFour_nonneg R T W₃) a b c
  have h1 : normFour R T (fun r ↦ duhamelDt v r.1 r.2) ≤
      (1 + R * (2 : ℝ) ^ p) *
        ((normFour R T W₁) ^ a * (normFour R T W₂) ^ b * (normFour R T W₃) ^ c) *
        (T + R) ^ p := by
    refine normFour_le_of_abs_le (by linarith) (le_of_lt hT)
      (mul_nonneg (mul_nonneg (by positivity) hN_nn)
        (Real.rpow_nonneg (by linarith : 0 ≤ T + R) p))
      (duhamelDt_inLightConeOn
        (triple_inLightConeOn ha hb (by linarith : 0 < a + b + c) hsupp₁ hsupp₂ hsupp₃))
      fun x t ht _ ↦ ?_
    rw [← duhamelDt_clampTime v x ht]
    exact duhamelDt_four_triple_bound hp hR hN_nn ht hvc_cont
      (fun _ ↦ by positivity) fun y s hs ↦ by
        have hsT : s ∈ Icc (0 : ℝ) T := ⟨hs.1, le_trans hs.2 ht.2⟩
        simpa only [vc, clampTime_of_mem_Icc hsT] using
          four_triple_pointwise (by linarith) (by linarith) ha hb hc habc
            hW₁ hsupp₁ hW₂ hsupp₂ hW₃ hsupp₃ hs ht.2
  convert h1 using 1; ring

/-- General 3-factor `normFour` estimate for `duhamelDt (|U₁|^a * |U₂|^b * |U₃|^c)` with
`a + b + c = q` and `0 < q`. -/
theorem normFour_duhamelDt_three_triple_le {q R T a b c : ℝ} (hq : 0 < q) (hR : 1 ≤ R)
    (hT : 0 < T) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (habc : a + b + c = q)
    {U₁ U₂ U₃ : ℝ × ℝ → ℝ}
    (hU₁ : ContinuousOn U₁ (univ ×ˢ Icc (0 : ℝ) T)) (hsupp₁ : InLightConeOn R T U₁)
    (hU₂ : ContinuousOn U₂ (univ ×ˢ Icc (0 : ℝ) T)) (hsupp₂ : InLightConeOn R T U₂)
    (hU₃ : ContinuousOn U₃ (univ ×ˢ Icc (0 : ℝ) T)) (hsupp₃ : InLightConeOn R T U₃) :
    normFour R T (fun r ↦ duhamelDt (fun z ↦ |U₁ z| ^ a * |U₂ z| ^ b * |U₃ z| ^ c) r.1 r.2) ≤
      (2 : ℝ) ^ q * (normThree R T U₁) ^ a * (normThree R T U₂) ^ b *
        (normThree R T U₃) ^ c * (T + R) ^ (q + 1) := by
  let v : ℝ × ℝ → ℝ := fun z ↦ |U₁ z| ^ a * |U₂ z| ^ b * |U₃ z| ^ c
  let vc : ℝ × ℝ → ℝ := fun r ↦ v (r.1, clampTime T r.2)
  have hvc_cont : Continuous vc := continuous_clampTime_comp (le_of_lt hT)
    (continuousOn_mul3_rpow hU₁ hU₂ hU₃ ha hb hc)
  have hN_nn := prod3_rpow_nonneg
    (normThree_nonneg R T U₁) (normThree_nonneg R T U₂) (normThree_nonneg R T U₃) a b c
  have h1 : normFour R T (fun r ↦ duhamelDt v r.1 r.2) ≤
      (2 : ℝ) ^ q *
        ((normThree R T U₁) ^ a * (normThree R T U₂) ^ b * (normThree R T U₃) ^ c) *
        (T + R) ^ (q + 1) := by
    refine normFour_le_of_abs_le (by linarith) (le_of_lt hT)
      (mul_nonneg (mul_nonneg (Real.rpow_nonneg zero_le_two q) hN_nn)
        (Real.rpow_nonneg (by linarith : 0 ≤ T + R) (q + 1)))
      (duhamelDt_inLightConeOn
        (triple_inLightConeOn ha hb (by linarith : 0 < a + b + c) hsupp₁ hsupp₂ hsupp₃))
      fun x t ht _ ↦ ?_
    rw [← duhamelDt_clampTime v x ht]
    exact duhamelDt_three_triple_bound hR hN_nn ht hvc_cont
      (fun _ ↦ by positivity) fun y s hs ↦ by
        have hsT : s ∈ Icc (0 : ℝ) T := ⟨hs.1, le_trans hs.2 ht.2⟩
        simpa only [vc, clampTime_of_mem_Icc hsT] using
          three_triple_pointwise hq (by linarith) ha hb hc habc
            hU₁ hsupp₁ hU₂ hsupp₂ hU₃ hsupp₃ hs ht.2
  convert h1 using 1; ring

/-- General 3-factor `normThree` estimate for `duhamelDt (|W₁|^a * |W₂|^b * |W₃|^c)` with
`a + b + c = p` and `1 < p`. -/
theorem normThree_duhamelDt_four_triple_le {p R T a b c : ℝ} (hp : 1 < p) (hR : 1 ≤ R) (hT : 0 < T)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (habc : a + b + c = p) {W₁ W₂ W₃ : ℝ × ℝ → ℝ}
    (hW₁ : ContinuousOn W₁ (univ ×ˢ Icc (0 : ℝ) T)) (hsupp₁ : InLightConeOn R T W₁)
    (hW₂ : ContinuousOn W₂ (univ ×ˢ Icc (0 : ℝ) T)) (hsupp₂ : InLightConeOn R T W₂)
    (hW₃ : ContinuousOn W₃ (univ ×ˢ Icc (0 : ℝ) T)) (hsupp₃ : InLightConeOn R T W₃) :
    normThree R T (fun r ↦ duhamelDt (fun z ↦ |W₁ z| ^ a * |W₂ z| ^ b * |W₃ z| ^ c) r.1 r.2) ≤
      (1 + R * (2 : ℝ) ^ p) * (normFour R T W₁) ^ a * (normFour R T W₂) ^ b *
        (normFour R T W₃) ^ c * (T + R) ^ p :=
  le_trans
    (normThree_le_normFour hR (le_of_lt hT)
      (continuousOn_duhamelDt (le_of_lt hT) (continuousOn_mul3_rpow hW₁ hW₂ hW₃ ha hb hc))
      (duhamelDt_inLightConeOn
        (triple_inLightConeOn ha hb (by linarith : 0 < a + b + c) hsupp₁ hsupp₂ hsupp₃)))
    (normFour_duhamelDt_four_triple_le hp hR hT ha hb hc habc
      hW₁ hsupp₁ hW₂ hsupp₂ hW₃ hsupp₃)

/-- General 3-factor `normThree` estimate for `duhamelDt (|U₁|^a * |U₂|^b * |U₃|^c)` with
`a + b + c = q` and `0 < q`. -/
theorem normThree_duhamelDt_three_triple_le {q R T a b c : ℝ} (hq : 0 < q) (hR : 1 ≤ R)
    (hT : 0 < T) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (habc : a + b + c = q)
    {U₁ U₂ U₃ : ℝ × ℝ → ℝ}
    (hU₁ : ContinuousOn U₁ (univ ×ˢ Icc (0 : ℝ) T)) (hsupp₁ : InLightConeOn R T U₁)
    (hU₂ : ContinuousOn U₂ (univ ×ˢ Icc (0 : ℝ) T)) (hsupp₂ : InLightConeOn R T U₂)
    (hU₃ : ContinuousOn U₃ (univ ×ˢ Icc (0 : ℝ) T)) (hsupp₃ : InLightConeOn R T U₃) :
    normThree R T (fun r ↦ duhamelDt (fun z ↦ |U₁ z| ^ a * |U₂ z| ^ b * |U₃ z| ^ c) r.1 r.2) ≤
      (2 : ℝ) ^ q * (normThree R T U₁) ^ a * (normThree R T U₂) ^ b *
        (normThree R T U₃) ^ c * (T + R) ^ (q + 1) :=
  le_trans
    (normThree_le_normFour hR (le_of_lt hT)
      (continuousOn_duhamelDt (le_of_lt hT) (continuousOn_mul3_rpow hU₁ hU₂ hU₃ ha hb hc))
      (duhamelDt_inLightConeOn
        (triple_inLightConeOn ha hb (by linarith : 0 < a + b + c) hsupp₁ hsupp₂ hsupp₃)))
    (normFour_duhamelDt_three_triple_le hq hR hT ha hb hc habc
      hU₁ hsupp₁ hU₂ hsupp₂ hU₃ hsupp₃)

/-! ### Proposition `prop_apriori_zero` and Specializations -/

/-- **Proposition `prop:apriori_zero`**: nonlinear a priori estimates for `L(|W|^p)`, `L(|U|^q)`,
`L'(|W|^p)`, and `L'(|U|^q)` in `‖·‖₃` and `‖·‖₄`, with a positive constant `C` independent of
`T`, `U`, and `W`. -/
theorem prop_apriori_zero {p q R : ℝ} (hp : 1 < p) (hq : 1 < q) (hR : 1 ≤ R) :
    ∃ C : ℝ, 0 < C ∧ ∀ {T : ℝ}, 0 < T → ∀ {U W : ℝ × ℝ → ℝ},
      ContinuousOn U (univ ×ˢ Icc (0 : ℝ) T) → InLightConeOn R T U →
      ContinuousOn W (univ ×ˢ Icc (0 : ℝ) T) → InLightConeOn R T W →
      normThree R T (fun r ↦ duhamelOp (fun z ↦ |W z| ^ p) r.1 r.2) ≤
        C * (normFour R T W) ^ p * (T + R) ^ p ∧
      normThree R T (fun r ↦ duhamelOp (fun z ↦ |U z| ^ q) r.1 r.2) ≤
        C * (normThree R T U) ^ q * (T + R) ^ (q + 1) ∧
      normFour R T (fun r ↦ duhamelDt (fun z ↦ |W z| ^ p) r.1 r.2) ≤
        C * (normFour R T W) ^ p * (T + R) ^ p ∧
      normFour R T (fun r ↦ duhamelDt (fun z ↦ |U z| ^ q) r.1 r.2) ≤
        C * (normThree R T U) ^ q * (T + R) ^ (q + 1) ∧
      normThree R T (fun r ↦ duhamelDt (fun z ↦ |W z| ^ p) r.1 r.2) ≤
        C * (normFour R T W) ^ p * (T + R) ^ p ∧
      normThree R T (fun r ↦ duhamelDt (fun z ↦ |U z| ^ q) r.1 r.2) ≤
        C * (normThree R T U) ^ q * (T + R) ^ (q + 1) := by
  let C : ℝ := max (1 + 2 * R * (2 : ℝ) ^ p) ((2 : ℝ) ^ q)
  have h1C : 1 + 2 * R * (2 : ℝ) ^ p ≤ C := le_max_left _ _
  have h2C : 1 + R * (2 : ℝ) ^ p ≤ C := by
    have : 0 ≤ R * (2 : ℝ) ^ p := by positivity
    linarith
  have hqC : (2 : ℝ) ^ q ≤ C := le_max_right _ _
  have hq_pos : 0 < q := by linarith
  refine ⟨C, lt_of_lt_of_le (by positivity) h1C, fun {T} hT {U W} hU hsuppU hW hsuppW ↦ ?_⟩
  have hWnn := Real.rpow_nonneg (normFour_nonneg R T W) p
  have hUnn := Real.rpow_nonneg (normThree_nonneg R T U) q
  have hTRp := Real.rpow_nonneg (by linarith : 0 ≤ T + R) p
  have hTRq := Real.rpow_nonneg (by linarith : 0 ≤ T + R) (q + 1)
  exact ⟨
    le_trans (by simpa only [Real.rpow_zero, mul_one] using
      (normThree_duhamelOp_four_triple_le (a := p) (b := 0) (c := 0)
        hp hR hT (by linarith) le_rfl le_rfl (by ring) hW hsuppW hW hsuppW hW hsuppW))
      (mul3_le_of_first h1C hWnn hTRp),
    le_trans (by simpa only [Real.rpow_zero, mul_one] using
      (normThree_duhamelOp_three_triple_le (a := q) (b := 0) (c := 0)
        hq_pos hR hT (by linarith) le_rfl le_rfl (by ring) hU hsuppU hU hsuppU hU hsuppU))
      (mul3_le_of_first hqC hUnn hTRq),
    le_trans (by simpa only [Real.rpow_zero, mul_one] using
      (normFour_duhamelDt_four_triple_le (a := p) (b := 0) (c := 0)
        hp hR hT (by linarith) le_rfl le_rfl (by ring) hW hsuppW hW hsuppW hW hsuppW))
      (mul3_le_of_first h2C hWnn hTRp),
    le_trans (by simpa only [Real.rpow_zero, mul_one] using
      (normFour_duhamelDt_three_triple_le (a := q) (b := 0) (c := 0)
        hq_pos hR hT (by linarith) le_rfl le_rfl (by ring) hU hsuppU hU hsuppU hU hsuppU))
      (mul3_le_of_first hqC hUnn hTRq),
    le_trans (by simpa only [Real.rpow_zero, mul_one] using
      (normThree_duhamelDt_four_triple_le (a := p) (b := 0) (c := 0)
        hp hR hT (by linarith) le_rfl le_rfl (by ring) hW hsuppW hW hsuppW hW hsuppW))
      (mul3_le_of_first h2C hWnn hTRp),
    le_trans (by simpa only [Real.rpow_zero, mul_one] using
      (normThree_duhamelDt_three_triple_le (a := q) (b := 0) (c := 0)
        hq_pos hR hT (by linarith) le_rfl le_rfl (by ring) hU hsuppU hU hsuppU hU hsuppU))
      (mul3_le_of_first hqC hUnn hTRq)⟩

/-- Bilinear weighted specialization of `prop_apriori_zero` for `|W₁ z| ^ (p - 1) * |W₂ z|` and
`|U₁ z| ^ (q - 1) * |U₂ z|`. -/
theorem prop_apriori_zero_pair {p q R T : ℝ} (hp : 1 < p) (hq : 1 < q) (hR : 1 ≤ R) (hT : 0 < T)
    {U₁ U₂ W₁ W₂ : ℝ × ℝ → ℝ} (hU₁ : ContinuousOn U₁ (univ ×ˢ Icc (0 : ℝ) T))
    (hsuppU₁ : InLightConeOn R T U₁) (hU₂ : ContinuousOn U₂ (univ ×ˢ Icc (0 : ℝ) T))
    (hsuppU₂ : InLightConeOn R T U₂) (hW₁ : ContinuousOn W₁ (univ ×ˢ Icc (0 : ℝ) T))
    (hsuppW₁ : InLightConeOn R T W₁) (hW₂ : ContinuousOn W₂ (univ ×ˢ Icc (0 : ℝ) T))
    (hsuppW₂ : InLightConeOn R T W₂) :
    normThree R T (fun r ↦ duhamelOp (fun z ↦ |W₁ z| ^ (p - 1) * |W₂ z|) r.1 r.2) ≤
      (1 + 2 * R * (2 : ℝ) ^ p) * (normFour R T W₁) ^ (p - 1) * normFour R T W₂ * (T + R) ^ p ∧
    normThree R T (fun r ↦ duhamelOp (fun z ↦ |U₁ z| ^ (q - 1) * |U₂ z|) r.1 r.2) ≤
      (2 : ℝ) ^ q * (normThree R T U₁) ^ (q - 1) * normThree R T U₂ * (T + R) ^ (q + 1) ∧
    normFour R T (fun r ↦ duhamelDt (fun z ↦ |W₁ z| ^ (p - 1) * |W₂ z|) r.1 r.2) ≤
      (1 + R * (2 : ℝ) ^ p) * (normFour R T W₁) ^ (p - 1) * normFour R T W₂ * (T + R) ^ p ∧
    normFour R T (fun r ↦ duhamelDt (fun z ↦ |U₁ z| ^ (q - 1) * |U₂ z|) r.1 r.2) ≤
      (2 : ℝ) ^ q * (normThree R T U₁) ^ (q - 1) * normThree R T U₂ * (T + R) ^ (q + 1) ∧
    normThree R T (fun r ↦ duhamelDt (fun z ↦ |W₁ z| ^ (p - 1) * |W₂ z|) r.1 r.2) ≤
      (1 + R * (2 : ℝ) ^ p) * (normFour R T W₁) ^ (p - 1) * normFour R T W₂ * (T + R) ^ p ∧
    normThree R T (fun r ↦ duhamelDt (fun z ↦ |U₁ z| ^ (q - 1) * |U₂ z|) r.1 r.2) ≤
      (2 : ℝ) ^ q * (normThree R T U₁) ^ (q - 1) * normThree R T U₂ * (T + R) ^ (q + 1) :=
  ⟨by simpa only [Real.rpow_one, Real.rpow_zero, mul_one] using
      (normThree_duhamelOp_four_triple_le (a := p - 1) (b := 1) (c := 0)
        hp hR hT (by linarith) zero_le_one le_rfl (by ring) hW₁ hsuppW₁ hW₂ hsuppW₂ hW₂ hsuppW₂),
   by simpa only [Real.rpow_one, Real.rpow_zero, mul_one] using
      (normThree_duhamelOp_three_triple_le (a := q - 1) (b := 1) (c := 0)
        (by linarith) hR hT (by linarith) zero_le_one le_rfl (by ring)
        hU₁ hsuppU₁ hU₂ hsuppU₂ hU₂ hsuppU₂),
   by simpa only [Real.rpow_one, Real.rpow_zero, mul_one] using
      (normFour_duhamelDt_four_triple_le (a := p - 1) (b := 1) (c := 0)
        hp hR hT (by linarith) zero_le_one le_rfl (by ring) hW₁ hsuppW₁ hW₂ hsuppW₂ hW₂ hsuppW₂),
   by simpa only [Real.rpow_one, Real.rpow_zero, mul_one] using
      (normFour_duhamelDt_three_triple_le (a := q - 1) (b := 1) (c := 0)
        (by linarith) hR hT (by linarith) zero_le_one le_rfl (by ring)
        hU₁ hsuppU₁ hU₂ hsuppU₂ hU₂ hsuppU₂),
   by simpa only [Real.rpow_one, Real.rpow_zero, mul_one] using
      (normThree_duhamelDt_four_triple_le (a := p - 1) (b := 1) (c := 0)
        hp hR hT (by linarith) zero_le_one le_rfl (by ring) hW₁ hsuppW₁ hW₂ hsuppW₂ hW₂ hsuppW₂),
   by simpa only [Real.rpow_one, Real.rpow_zero, mul_one] using
      (normThree_duhamelDt_three_triple_le (a := q - 1) (b := 1) (c := 0)
        (by linarith) hR hT (by linarith) zero_le_one le_rfl (by ring)
        hU₁ hsuppU₁ hU₂ hsuppU₂ hU₂ hsuppU₂)⟩

/-- Trilinear weighted specialization of `prop_apriori_zero` for
`|W₁ z| ^ (p - 2) * |W₂ z| * |W₃ z|` and `|U₁ z| ^ (q - 2) * |U₂ z| * |U₃ z|` when `2 ≤ p`,
`2 ≤ q`. -/
theorem prop_apriori_zero_triple {p q R T : ℝ} (hp : 2 ≤ p) (hq : 2 ≤ q) (hR : 1 ≤ R) (hT : 0 < T)
    {U₁ U₂ U₃ W₁ W₂ W₃ : ℝ × ℝ → ℝ} (hU₁ : ContinuousOn U₁ (univ ×ˢ Icc (0 : ℝ) T))
    (hsuppU₁ : InLightConeOn R T U₁) (hU₂ : ContinuousOn U₂ (univ ×ˢ Icc (0 : ℝ) T))
    (hsuppU₂ : InLightConeOn R T U₂) (hU₃ : ContinuousOn U₃ (univ ×ˢ Icc (0 : ℝ) T))
    (hsuppU₃ : InLightConeOn R T U₃) (hW₁ : ContinuousOn W₁ (univ ×ˢ Icc (0 : ℝ) T))
    (hsuppW₁ : InLightConeOn R T W₁) (hW₂ : ContinuousOn W₂ (univ ×ˢ Icc (0 : ℝ) T))
    (hsuppW₂ : InLightConeOn R T W₂) (hW₃ : ContinuousOn W₃ (univ ×ˢ Icc (0 : ℝ) T))
    (hsuppW₃ : InLightConeOn R T W₃) :
    normFour R T (fun r ↦ duhamelDt (fun z ↦ |W₁ z| ^ (p - 2) * |W₂ z| * |W₃ z|) r.1 r.2) ≤
      (1 + R * (2 : ℝ) ^ p) * (normFour R T W₁) ^ (p - 2) *
        normFour R T W₂ * normFour R T W₃ * (T + R) ^ p ∧
    normFour R T (fun r ↦ duhamelDt (fun z ↦ |U₁ z| ^ (q - 2) * |U₂ z| * |U₃ z|) r.1 r.2) ≤
      (2 : ℝ) ^ q * (normThree R T U₁) ^ (q - 2) *
        normThree R T U₂ * normThree R T U₃ * (T + R) ^ (q + 1) :=
  ⟨by simpa only [Real.rpow_one] using
      (normFour_duhamelDt_four_triple_le (p := p) (a := p - 2) (b := 1) (c := 1)
        (by linarith) hR hT (by linarith) zero_le_one zero_le_one (by ring)
        hW₁ hsuppW₁ hW₂ hsuppW₂ hW₃ hsuppW₃),
   by simpa only [Real.rpow_one] using
      (normFour_duhamelDt_three_triple_le (q := q) (a := q - 2) (b := 1) (c := 1)
        (by linarith) hR hT (by linarith) zero_le_one zero_le_one (by ring)
        hU₁ hsuppU₁ hU₂ hsuppU₂ hU₃ hsuppU₃)⟩

end

end Papers.arxiv_2205_07198
