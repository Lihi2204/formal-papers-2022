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

public import Papers.arxiv_2211_12295.BackwardKernelBounds

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2211_12295.Apriori
import Papers.arxiv_2211_12295.BackwardStripBounds
import Papers.arxiv_2211_12295.Calculus

/-!
# Nonlinear and Mixed A Priori Estimates for `duhamelDtOp`

This module proves Lemmas 3.1 and 3.2 of Kitamura (`arXiv:2211.12295`):
* `weightedNorm_duhamelDtOp_rpow_le` and `paperNorm_duhamelDtOp_rpow_le` (**Lemma 3.1**):
  `‖L'_{a,b}(|U|^p)‖ ≤ C E_{a,b}(T) ‖U‖^p` with a constant `C` independent of `T` and `ε`.
* `weightedNorm_duhamelDtOp_mixed_le` and `weightedNorm_duhamelDtOp_freeWave_mixed_le`
  (**Lemma 3.2**): `‖L'_{a,b}(|U⁰|^{p-j} |U|^j)‖ ≤ C M₀^{p-j} (D_a(T) ‖U‖)^j` for `j ∈ {0, 1}`
  when `U⁰` is supported in the strip `(t - R)_+ ≤ |x| ≤ t + R`.

## Main declarations

* `Papers.arxiv_2211_12295.weightedNorm_duhamelDtOp_rpow_le`
* `Papers.arxiv_2211_12295.paperWeight_equiv_charNormWeight_of_one_lt`
* `Papers.arxiv_2211_12295.paperNorm_duhamelDtOp_rpow_le`
* `Papers.arxiv_2211_12295.stripIndicator`
* `Papers.arxiv_2211_12295.weightedNorm_duhamelDtOp_strip_indicator_le`
* `Papers.arxiv_2211_12295.weightedNorm_duhamelDtOp_mixed_le`
* `Papers.arxiv_2211_12295.weightedNorm_duhamelDtOp_freeWave_mixed_le`

## Source correspondence

* Shunsuke Kitamura, "Semilinear wave equations of derivative type with characteristic weights
  in one space dimension", `arXiv:2211.12295v2`, Section 3 (Lemmas 3.1 and 3.2).
-/

noncomputable section

open MeasureTheory

namespace Papers.arxiv_2211_12295

public section

/-! ### 1. Lemma 3.1: Nonlinear weighted a priori estimate -/

private lemma intervalIntegrable_Iplus_aux {R a b p x t : ℝ} (hp : 0 < p) (hR : 1 ≤ R)
    (ht : 0 ≤ t) :
    IntervalIntegrable (fun s : ℝ ↦
      (if |x + t - s| ≤ s + R then (charNormWeight R a (x + t - s) s) ^ (-p) else 0) *
        charKernel a b (x + t - s) s) volume 0 t := by
  have h1 : Measurable fun s : ℝ ↦ (1 + s + |x + t - s|) ^ (1 + a) :=
    ((continuous_const.add continuous_id).add
      (continuous_const.sub continuous_id).abs).measurable.pow_const _
  have h2 : Measurable fun s : ℝ ↦ (1 + s - |x + t - s|) ^ (1 + a) :=
    ((continuous_const.add continuous_id).sub
      (continuous_const.sub continuous_id).abs).measurable.pow_const _
  have h3 : Measurable fun s : ℝ ↦ (Real.log (s + |x + t - s| + 2 * R))⁻¹ :=
    (((continuous_id.add (continuous_const.sub continuous_id).abs).add
      continuous_const).measurable.log).inv
  have h4 : Measurable fun s : ℝ ↦ (s + |x + t - s| + R) ^ a :=
    ((continuous_id.add (continuous_const.sub continuous_id).abs).add
      continuous_const).measurable.pow_const _
  have hset : MeasurableSet {s : ℝ | R < s - |x + t - s|} :=
    measurableSet_lt measurable_const
      (continuous_id.sub (continuous_const.sub continuous_id).abs).measurable
  have hmeas_w : Measurable fun s : ℝ ↦ charNormWeight R a (x + t - s) s := by
    change Measurable fun s : ℝ ↦
      if R < s - |x + t - s| then
        if a < -1 then (1 + s + |x + t - s|) ^ (1 + a)
        else (1 + s - |x + t - s|) ^ (1 + a)
      else
        if 0 < a then 1
        else if a = 0 then (Real.log (s + |x + t - s| + 2 * R))⁻¹
        else (s + |x + t - s| + R) ^ a
    refine Measurable.ite hset ?_ ?_
    · split_ifs
      · exact h1
      · exact h2
    · split_ifs
      · exact measurable_const
      · exact h3
      · exact h4
  have hmeas_cond : MeasurableSet {s : ℝ | |x + t - s| ≤ s + R} :=
    measurableSet_le (continuous_const.sub continuous_id).abs.measurable
      (continuous_id.add continuous_const).measurable
  have hcont_k : Continuous fun s : ℝ ↦ charKernel a b (x + t - s) s :=
    (contDiff_charKernel a b (n := 0)).continuous.comp
      ((continuous_const.sub continuous_id).prodMk continuous_id)
  have hmeas : Measurable fun s : ℝ ↦
      (if |x + t - s| ≤ s + R then (charNormWeight R a (x + t - s) s) ^ (-p) else 0) *
        charKernel a b (x + t - s) s :=
    (Measurable.ite hmeas_cond (hmeas_w.pow_const (-p)) measurable_const).mul
      hcont_k.measurable
  rcases charNormWeight_bounds_on_cone (R := R) (a := a) (T := t) hR ht with
    ⟨c, _, hc, _, hbounds⟩
  rcases (isCompact_Icc (a := (0 : ℝ)) (b := t)).exists_bound_of_continuousOn
    hcont_k.continuousOn with ⟨MK, hMK⟩
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le (μ := volume) ht]
  refine MeasureTheory.IntegrableOn.of_bound (by simp) hmeas.aestronglyMeasurable (c ^ (-p) * MK) ?_
  refine (MeasureTheory.ae_restrict_iff' measurableSet_Icc).mpr (ae_of_all volume fun s hs ↦ ?_)
  have hK_nonneg : 0 ≤ charKernel a b (x + t - s) s := charKernel_nonneg a b _ s
  have hK_le : charKernel a b (x + t - s) s ≤ MK := by
    simpa [Real.norm_eq_abs, abs_of_nonneg hK_nonneg] using hMK s hs
  have hw_nonneg : 0 ≤
      (if |x + t - s| ≤ s + R then (charNormWeight R a (x + t - s) s) ^ (-p) else 0) := by
    split_ifs
    · exact Real.rpow_nonneg (charNormWeight_pos hR a _ hs.1).le _
    · exact le_rfl
  have hw_le :
      (if |x + t - s| ≤ s + R then (charNormWeight R a (x + t - s) s) ^ (-p) else 0) ≤
        c ^ (-p) := by
    split_ifs with hcone
    · exact Real.rpow_le_rpow_of_nonpos hc (hbounds (x + t - s, s) ⟨hs, hcone⟩).1 (by linarith)
    · exact Real.rpow_nonneg hc.le _
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hw_nonneg hK_nonneg)]
  exact mul_le_mul hw_le hK_le hK_nonneg (Real.rpow_nonneg hc.le _)

private lemma intervalIntegrable_Iminus_aux {R a b p x t : ℝ} (hp : 0 < p) (hR : 1 ≤ R)
    (ht : 0 ≤ t) :
    IntervalIntegrable (fun s : ℝ ↦
      (if |x - t + s| ≤ s + R then (charNormWeight R a (x - t + s) s) ^ (-p) else 0) *
        charKernel a b (x - t + s) s) volume 0 t := by
  have heq : (fun s : ℝ ↦
      (if |x - t + s| ≤ s + R then (charNormWeight R a (x - t + s) s) ^ (-p) else 0) *
        charKernel a b (x - t + s) s) =
      fun s : ℝ ↦
        (if |-x + t - s| ≤ s + R then (charNormWeight R a (-x + t - s) s) ^ (-p) else 0) *
          charKernel a b (-x + t - s) s := by
    ext s
    have h1 : -x + t - s = -(x - t + s) := by ring
    rw [h1, abs_neg, charNormWeight_neg_left, charKernel_neg_left]
  rw [heq]
  exact intervalIntegrable_Iplus_aux hp hR ht

private lemma charNormWeight_mul_duhamelDtOp_rpow_le {p a b R T x t : ℝ}
    (hp : 1 < p) (hR : 1 ≤ R) (ht : t ∈ Set.Icc 0 T)
    {U : ℝ → ℝ → ℝ}
    (hU_cont : ContinuousOn (Function.uncurry U) (Set.univ ×ˢ Set.Icc 0 T))
    (hU_supp : ∀ y : ℝ, ∀ s ∈ Set.Icc 0 T, s + R < |y| → U y s = 0)
    (hbdd : BddAbove { r : ℝ | ∃ y : ℝ, ∃ s ∈ Set.Icc 0 T, r = |charNormWeight R a y s * U y s| }) :
    |charNormWeight R a x t * duhamelDtOp a b (fun y s ↦ |U y s| ^ p) x t| ≤
      2⁻¹ * (charNormWeight R a x t * (Iplus R a b p x t + Iminus R a b p x t)) *
        (weightedNorm R a T U) ^ p := by
  have hp0 : 0 < p := by linarith
  have hw_pos : 0 < charNormWeight R a x t := charNormWeight_pos hR a x ht.1
  have hnorm_nn : 0 ≤ weightedNorm R a T U := weightedNorm_nonneg R a T U
  have hU_nonneg : ∀ y ∈ Set.Icc (x - t) (x + t), ∀ s ∈ Set.Icc 0 t, 0 ≤ |U y s| ^ p :=
    fun _ _ _ _ ↦ Real.rpow_nonneg (abs_nonneg _) p
  have hdu_nonneg : 0 ≤ duhamelDtOp a b (fun y s ↦ |U y s| ^ p) x t :=
    duhamelDtOp_nonneg ht.1 hU_nonneg
  rw [abs_mul, abs_of_pos hw_pos, abs_of_nonneg hdu_nonneg, duhamelDtOp_def, Iplus_def, Iminus_def]
  have hUp_cont : ContinuousOn (Function.uncurry fun y s ↦ |U y s| ^ p)
      (Set.univ ×ˢ Set.Icc 0 T) :=
    (continuous_abs.rpow_const (fun _ ↦ Or.inr hp0.le)).continuousOn.comp
      hU_cont (fun _ _ ↦ Set.mem_univ _)
  have hk_cont : Continuous (Function.uncurry (charKernel a b)) :=
    (contDiff_charKernel a b (n := 0)).continuous
  have hprod_cont : ContinuousOn (fun q : ℝ × ℝ ↦ |U q.1 q.2| ^ p * charKernel a b q.1 q.2)
      (Set.univ ×ˢ Set.Icc 0 T) :=
    hUp_cont.mul hk_cont.continuousOn
  have hmaps_p : Set.MapsTo (fun s ↦ (x + t - s, s)) (Set.Icc 0 t) (Set.univ ×ˢ Set.Icc 0 T) :=
    fun _ hs ↦ ⟨Set.mem_univ _, ⟨hs.1, hs.2.trans ht.2⟩⟩
  have hmaps_m : Set.MapsTo (fun s ↦ (x - t + s, s)) (Set.Icc 0 t) (Set.univ ×ˢ Set.Icc 0 T) :=
    fun _ hs ↦ ⟨Set.mem_univ _, ⟨hs.1, hs.2.trans ht.2⟩⟩
  have hint_lhs_p : IntervalIntegrable
      (fun s ↦ |U (x + t - s) s| ^ p * charKernel a b (x + t - s) s) volume 0 t :=
    (hprod_cont.comp ((continuous_const.sub continuous_id).prodMk continuous_id).continuousOn
      hmaps_p).intervalIntegrable_of_Icc ht.1
  have hint_lhs_m : IntervalIntegrable
      (fun s ↦ |U (x - t + s) s| ^ p * charKernel a b (x - t + s) s) volume 0 t :=
    (hprod_cont.comp ((continuous_const.add continuous_id).prodMk continuous_id).continuousOn
      hmaps_m).intervalIntegrable_of_Icc ht.1
  have hint_Ip := (intervalIntegrable_Iplus_aux (R := R) (a := a) (b := b) (p := p)
    (x := x) (t := t) hp0 hR ht.1).mul_const ((weightedNorm R a T U) ^ p)
  have hint_Im := (intervalIntegrable_Iminus_aux (R := R) (a := a) (b := b) (p := p)
    (x := x) (t := t) hp0 hR ht.1).mul_const ((weightedNorm R a T U) ^ p)
  have hpt : ∀ y s, s ∈ Set.Icc 0 t →
      |U y s| ^ p * charKernel a b y s ≤
        ((if |y| ≤ s + R then (charNormWeight R a y s) ^ (-p) else 0) * charKernel a b y s) *
          (weightedNorm R a T U) ^ p := by
    intro y s hs
    have hsT : s ∈ Set.Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
    have hK_nn : 0 ≤ charKernel a b y s := charKernel_nonneg a b y s
    by_cases hy : |y| ≤ s + R
    · rw [ite_eq_left hy]
      have hU_le := abs_le_inv_charNormWeight_mul_weightedNorm hR hbdd y hsT
      have hw_s_nn : 0 ≤ (charNormWeight R a y s)⁻¹ :=
        inv_nonneg.mpr (charNormWeight_pos hR a y hs.1).le
      have hUp_le : |U y s| ^ p ≤ (charNormWeight R a y s) ^ (-p) * (weightedNorm R a T U) ^ p := by
        calc
          |U y s| ^ p ≤ ((charNormWeight R a y s)⁻¹ * weightedNorm R a T U) ^ p :=
            Real.rpow_le_rpow (abs_nonneg _) hU_le hp0.le
          _ = ((charNormWeight R a y s)⁻¹) ^ p * (weightedNorm R a T U) ^ p :=
            Real.mul_rpow hw_s_nn hnorm_nn
          _ = (charNormWeight R a y s) ^ (-p) * (weightedNorm R a T U) ^ p := by
            rw [Real.inv_rpow (charNormWeight_pos hR a y hs.1).le,
              Real.rpow_neg (charNormWeight_pos hR a y hs.1).le]
      calc
        |U y s| ^ p * charKernel a b y s
          ≤ ((charNormWeight R a y s) ^ (-p) * (weightedNorm R a T U) ^ p) * charKernel a b y s :=
            mul_le_mul_of_nonneg_right hUp_le hK_nn
        _ = ((charNormWeight R a y s) ^ (-p) * charKernel a b y s) *
              (weightedNorm R a T U) ^ p := by ring
    · rw [ite_eq_right hy, zero_mul, zero_mul]
      have hU0 : U y s = 0 := hU_supp y s hsT (lt_of_not_ge hy)
      rw [hU0, abs_zero, Real.zero_rpow hp0.ne', zero_mul]
  have hp_int :
      ∫ s in (0 : ℝ)..t, |U (x + t - s) s| ^ p * charKernel a b (x + t - s) s ≤
        (∫ s in (0 : ℝ)..t,
          (if |x + t - s| ≤ s + R then (charNormWeight R a (x + t - s) s) ^ (-p) else 0) *
            charKernel a b (x + t - s) s) *
          (weightedNorm R a T U) ^ p := by
    rw [← intervalIntegral.integral_mul_const]
    exact intervalIntegral.integral_mono_on ht.1 hint_lhs_p hint_Ip fun s hs ↦
      hpt (x + t - s) s hs
  have hm_int :
      ∫ s in (0 : ℝ)..t, |U (x - t + s) s| ^ p * charKernel a b (x - t + s) s ≤
        (∫ s in (0 : ℝ)..t,
          (if |x - t + s| ≤ s + R then (charNormWeight R a (x - t + s) s) ^ (-p) else 0) *
            charKernel a b (x - t + s) s) *
          (weightedNorm R a T U) ^ p := by
    rw [← intervalIntegral.integral_mul_const]
    exact intervalIntegral.integral_mono_on ht.1 hint_lhs_m hint_Im fun s hs ↦
      hpt (x - t + s) s hs
  calc
    charNormWeight R a x t *
        (2⁻¹ * (∫ s in (0 : ℝ)..t, |U (x + t - s) s| ^ p * charKernel a b (x + t - s) s) +
          2⁻¹ * (∫ s in (0 : ℝ)..t, |U (x - t + s) s| ^ p * charKernel a b (x - t + s) s))
      ≤ charNormWeight R a x t *
          (2⁻¹ * ((∫ s in (0 : ℝ)..t,
              (if |x + t - s| ≤ s + R then (charNormWeight R a (x + t - s) s) ^ (-p) else 0) *
                charKernel a b (x + t - s) s) *
              (weightedNorm R a T U) ^ p) +
            2⁻¹ * ((∫ s in (0 : ℝ)..t,
              (if |x - t + s| ≤ s + R then (charNormWeight R a (x - t + s) s) ^ (-p) else 0) *
                charKernel a b (x - t + s) s) *
              (weightedNorm R a T U) ^ p)) :=
        mul_le_mul_of_nonneg_left
          (add_le_add (mul_le_mul_of_nonneg_left hp_int (by norm_num))
            (mul_le_mul_of_nonneg_left hm_int (by norm_num)))
          hw_pos.le
    _ = 2⁻¹ * (charNormWeight R a x t *
          ((∫ s in (0 : ℝ)..t,
              (if |x + t - s| ≤ s + R then (charNormWeight R a (x + t - s) s) ^ (-p) else 0) *
                charKernel a b (x + t - s) s) +
            (∫ s in (0 : ℝ)..t,
              (if |x - t + s| ≤ s + R then (charNormWeight R a (x - t + s) s) ^ (-p) else 0) *
                charKernel a b (x - t + s) s))) *
          (weightedNorm R a T U) ^ p := by ring

/-- **Lemma 3.1** (`lem:apriori1` in `arXiv:2211.12295`): nonlinear weighted `L^∞` estimate
`‖L'_{a,b}(|U|^p)‖ ≤ C E_{a,b}(T) ‖U‖^p` with a constant `C > 0` independent of `T` and `ε`. -/
theorem weightedNorm_duhamelDtOp_rpow_le {p a b R : ℝ} (hp : 1 < p) (hR : 1 ≤ R) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {T : ℝ}, 0 ≤ T →
        ∀ {U : ℝ → ℝ → ℝ},
          ContinuousOn (Function.uncurry U) (Set.univ ×ˢ Set.Icc 0 T) →
          (∀ x : ℝ, ∀ t ∈ Set.Icc 0 T, t + R < |x| → U x t = 0) →
          weightedNorm R a T (duhamelDtOp a b (fun y s ↦ |U y s| ^ p)) ≤
            C * lifespanWeightE p a b R T * (weightedNorm R a T U) ^ p := by
  obtain ⟨CK, hCK, hkernel⟩ := charNormWeight_mul_Iplus_add_Iminus_le (a := a) (b := b) hp hR
  refine ⟨2⁻¹ * CK, by positivity, fun {T} hT {U} hU_cont hU_supp ↦ ?_⟩
  have hbdd := bddAbove_weightedNorm_set (a := a) hR hT hU_cont hU_supp
  have hE_nn : 0 ≤ lifespanWeightE p a b R T := (lifespanWeightE_pos hp hR hT).le
  have hnorm_p_nn : 0 ≤ (weightedNorm R a T U) ^ p :=
    Real.rpow_nonneg (weightedNorm_nonneg R a T U) p
  refine weightedNorm_le (mul_nonneg (mul_nonneg (by positivity) hE_nn) hnorm_p_nn) fun x t ht ↦ ?_
  by_cases hx : t + R < |x|
  · have hzero : duhamelDtOp a b (fun y s ↦ |U y s| ^ p) x t = 0 := by
      refine duhamelDtOp_eq_zero_of_cone_support ht.1 hx fun y s hs hy ↦ ?_
      rw [hU_supp y s ⟨hs.1, hs.2.trans ht.2⟩ hy, abs_zero, Real.zero_rpow (by linarith)]
    rw [hzero, mul_zero, abs_zero]
    exact mul_nonneg (mul_nonneg (by positivity) hE_nn) hnorm_p_nn
  · push Not at hx
    have h1 := charNormWeight_mul_duhamelDtOp_rpow_le (a := a) (b := b) (x := x) hp hR ht
      hU_cont hU_supp hbdd
    have h2 := hkernel (x := x) (t := t) hT ht.1 ht.2 hx
    calc
      |charNormWeight R a x t * duhamelDtOp a b (fun y s ↦ |U y s| ^ p) x t|
        ≤ 2⁻¹ * (charNormWeight R a x t * (Iplus R a b p x t + Iminus R a b p x t)) *
            (weightedNorm R a T U) ^ p := h1
      _ ≤ 2⁻¹ * (CK * lifespanWeightE p a b R T) * (weightedNorm R a T U) ^ p :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (by norm_num)) hnorm_p_nn
      _ = 2⁻¹ * CK * lifespanWeightE p a b R T * (weightedNorm R a T U) ^ p := by ring

/-- Equivalence between `paperWeight` and `charNormWeight` for `1 < R` and `0 ≤ t`, valid for all
parameters `a ∈ ℝ` (including `a = 0`, where `R > 1` avoids the `log 1 = 0` singularity at
`(0, 0)`). -/
theorem paperWeight_equiv_charNormWeight_of_one_lt {R : ℝ} (hR : 1 < R) (a x : ℝ) {t : ℝ}
    (ht : 0 ≤ t) :
    charNormWeight R a x t ≤ paperWeight R a x t ∧
      paperWeight R a x t ≤ (1 + Real.log 2 / Real.log R) * charNormWeight R a x t := by
  have hlogR_pos : 0 < Real.log R := Real.log_pos hR
  have hc_pos : 0 < 1 + Real.log 2 / Real.log R := by positivity
  rcases eq_or_ne a 0 with rfl | ha0
  · rw [charNormWeight_def]
    change (if R < t - |x| then
          if (0 : ℝ) < -1 then (1 + t + |x|) ^ (1 + (0 : ℝ))
          else (1 + t - |x|) ^ (1 + (0 : ℝ))
        else if (0 : ℝ) < 0 then 1
        else if (0 : ℝ) = 0 then (Real.log (t + |x| + 2 * R))⁻¹
        else (t + |x| + R) ^ (0 : ℝ)) ≤
        (if R < t - |x| then
          if (0 : ℝ) < -1 then (1 + t + |x|) ^ (1 + (0 : ℝ))
          else (1 + t - |x|) ^ (1 + (0 : ℝ))
        else if (0 : ℝ) < 0 then 1
        else if (0 : ℝ) = 0 then (Real.log (t + |x| + R))⁻¹
        else (t + |x| + R) ^ (0 : ℝ)) ∧
      (if R < t - |x| then
          if (0 : ℝ) < -1 then (1 + t + |x|) ^ (1 + (0 : ℝ))
          else (1 + t - |x|) ^ (1 + (0 : ℝ))
        else if (0 : ℝ) < 0 then 1
        else if (0 : ℝ) = 0 then (Real.log (t + |x| + R))⁻¹
        else (t + |x| + R) ^ (0 : ℝ)) ≤
        (1 + Real.log 2 / Real.log R) *
          (if R < t - |x| then
            if (0 : ℝ) < -1 then (1 + t + |x|) ^ (1 + (0 : ℝ))
            else (1 + t - |x|) ^ (1 + (0 : ℝ))
          else if (0 : ℝ) < 0 then 1
          else if (0 : ℝ) = 0 then (Real.log (t + |x| + 2 * R))⁻¹
          else (t + |x| + R) ^ (0 : ℝ))
    simp only [show ¬ ((0 : ℝ) < -1) by norm_num, lt_irrefl, ↓reduceIte, add_zero, Real.rpow_one]
    split_ifs with hcone
    · exact ⟨le_rfl, le_mul_of_one_le_left (by linarith)
        (by linarith [div_pos (Real.log_pos (by norm_num : (1 : ℝ) < 2)) hlogR_pos])⟩
    · have hu_ge_R : R ≤ t + |x| + R := by linarith [abs_nonneg x]
      have hu_gt1 : 1 < t + |x| + R := lt_of_lt_of_le hR hu_ge_R
      have hlog_u_pos : 0 < Real.log (t + |x| + R) := Real.log_pos hu_gt1
      have hlog_2R_pos : 0 < Real.log (t + |x| + 2 * R) :=
        Real.log_pos (by linarith [abs_nonneg x])
      have hle1 : Real.log (t + |x| + R) ≤ Real.log (t + |x| + 2 * R) :=
        Real.log_le_log (by linarith) (by linarith)
      have hle2 : Real.log (t + |x| + 2 * R) ≤
          (1 + Real.log 2 / Real.log R) * Real.log (t + |x| + R) := by
        have h2u : t + |x| + 2 * R ≤ 2 * (t + |x| + R) := by linarith [abs_nonneg x]
        have hl1 : Real.log (t + |x| + 2 * R) ≤ Real.log (2 * (t + |x| + R)) :=
          Real.log_le_log (by linarith [abs_nonneg x]) h2u
        rw [Real.log_mul (by norm_num) (by linarith)] at hl1
        have hl2 : Real.log R ≤ Real.log (t + |x| + R) := Real.log_le_log (by linarith) hu_ge_R
        have hdiv : Real.log 2 = (Real.log 2 / Real.log R) * Real.log R :=
          (div_mul_cancel₀ _ hlogR_pos.ne').symm
        nlinarith [div_nonneg (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)) hlogR_pos.le]
      refine ⟨inv_anti₀ hlog_u_pos hle1, ?_⟩
      calc
        (Real.log (t + |x| + R))⁻¹
          = (1 + Real.log 2 / Real.log R) *
              ((1 + Real.log 2 / Real.log R) * Real.log (t + |x| + R))⁻¹ := by
            rw [mul_inv]
            field_simp
        _ ≤ (1 + Real.log 2 / Real.log R) * (Real.log (t + |x| + 2 * R))⁻¹ :=
            mul_le_mul_of_nonneg_left (inv_anti₀ hlog_2R_pos hle2) hc_pos.le
  · rw [paperWeight_eq_charNormWeight_of_ne_zero ha0]
    exact ⟨le_rfl, le_mul_of_one_le_left (charNormWeight_pos hR.le a x ht).le
      (by linarith [div_pos (Real.log_pos (by norm_num : (1 : ℝ) < 2)) hlogR_pos])⟩

/-- **Lemma 3.1** on `paperNorm` for `1 < R` and all `a ∈ ℝ`. -/
theorem paperNorm_duhamelDtOp_rpow_le {p a b R : ℝ} (hp : 1 < p) (hR : 1 < R) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {T : ℝ}, 0 ≤ T →
        ∀ {U : ℝ → ℝ → ℝ},
          ContinuousOn (Function.uncurry U) (Set.univ ×ˢ Set.Icc 0 T) →
          (∀ x : ℝ, ∀ t ∈ Set.Icc 0 T, t + R < |x| → U x t = 0) →
          paperNorm R a T (duhamelDtOp a b (fun y s ↦ |U y s| ^ p)) ≤
            C * lifespanWeightE p a b R T * (paperNorm R a T U) ^ p := by
  obtain ⟨Cw, hCw, hmain⟩ := weightedNorm_duhamelDtOp_rpow_le (a := a) (b := b) hp hR.le
  let K : ℝ := 1 + Real.log 2 / Real.log R
  have hK : 0 < K := by
    have : 0 < Real.log R := Real.log_pos hR
    positivity
  refine ⟨K * Cw, mul_pos hK hCw, fun {T} hT {U} hU_cont hU_supp ↦ ?_⟩
  have hbdd_w := bddAbove_weightedNorm_set (a := a) hR.le hT hU_cont hU_supp
  have hbdd_p : BddAbove
      { r : ℝ | ∃ x : ℝ, ∃ t ∈ Set.Icc 0 T, r = |paperWeight R a x t * U x t| } := by
    obtain ⟨Mw, hMw⟩ := hbdd_w
    refine ⟨K * max Mw 0, ?_⟩
    rintro r ⟨x, t, ht, rfl⟩
    have hw_nn : 0 ≤ charNormWeight R a x t := (charNormWeight_pos hR.le a x ht.1).le
    have hp_nn : 0 ≤ paperWeight R a x t := (paperWeight_pos_of_one_lt hR a x ht.1).le
    have hpeq := (paperWeight_equiv_charNormWeight_of_one_lt hR a x ht.1).2
    have hwm : |charNormWeight R a x t * U x t| ≤ max Mw 0 :=
      (hMw ⟨x, t, ht, rfl⟩).trans (le_max_left _ _)
    rw [abs_mul, abs_of_nonneg hp_nn]
    rw [abs_mul, abs_of_nonneg hw_nn] at hwm
    calc
      paperWeight R a x t * |U x t|
        ≤ (K * charNormWeight R a x t) * |U x t| :=
          mul_le_mul_of_nonneg_right hpeq (abs_nonneg _)
      _ = K * (charNormWeight R a x t * |U x t|) := by ring
      _ ≤ K * max Mw 0 := mul_le_mul_of_nonneg_left hwm hK.le
  have hw_le_p : weightedNorm R a T U ≤ paperNorm R a T U := by
    refine weightedNorm_le (Real.sSup_nonneg ?_) fun x t ht ↦ ?_
    · rintro r ⟨_, _, _, rfl⟩; exact abs_nonneg _
    · have hw_nn : 0 ≤ charNormWeight R a x t := (charNormWeight_pos hR.le a x ht.1).le
      have hp_nn : 0 ≤ paperWeight R a x t := (paperWeight_pos_of_one_lt hR a x ht.1).le
      have hpeq := (paperWeight_equiv_charNormWeight_of_one_lt hR a x ht.1).1
      have hmem : |paperWeight R a x t * U x t| ≤ paperNorm R a T U :=
        le_csSup hbdd_p ⟨x, t, ht, rfl⟩
      rw [abs_mul, abs_of_nonneg hw_nn]
      rw [abs_mul, abs_of_nonneg hp_nn] at hmem
      exact (mul_le_mul_of_nonneg_right hpeq (abs_nonneg _)).trans hmem
  have hUp_cont : ContinuousOn (Function.uncurry fun z r ↦ |U z r| ^ p)
      (Set.univ ×ˢ Set.Icc 0 T) :=
    (continuous_abs.rpow_const (fun _ ↦ Or.inr (by linarith))).continuousOn.comp
      hU_cont (fun _ _ ↦ Set.mem_univ _)
  have hdu_supp : ∀ y : ℝ, ∀ s ∈ Set.Icc 0 T, s + R < |y| →
      duhamelDtOp a b (fun z r ↦ |U z r| ^ p) y s = 0 := by
    intro y s hs hy
    refine duhamelDtOp_eq_zero_of_cone_support hs.1 hy fun z r hr hz ↦ ?_
    rw [hU_supp z r ⟨hr.1, hr.2.trans hs.2⟩ hz, abs_zero, Real.zero_rpow (by linarith)]
  have hbdd_du := bddAbove_weightedNorm_set (a := a) hR.le hT
    (continuousOn_duhamelDtOp hT hUp_cont) hdu_supp
  have hp_le_Kw :
      paperNorm R a T (duhamelDtOp a b (fun y s ↦ |U y s| ^ p)) ≤
        K * weightedNorm R a T (duhamelDtOp a b (fun y s ↦ |U y s| ^ p)) := by
    refine Real.sSup_le ?_ (mul_nonneg hK.le (weightedNorm_nonneg R a T _))
    rintro r ⟨x, t, ht, rfl⟩
    have hw_nn : 0 ≤ charNormWeight R a x t := (charNormWeight_pos hR.le a x ht.1).le
    have hp_nn : 0 ≤ paperWeight R a x t := (paperWeight_pos_of_one_lt hR a x ht.1).le
    have hpeq := (paperWeight_equiv_charNormWeight_of_one_lt hR a x ht.1).2
    have hwm := abs_mul_charNormWeight_le_weightedNorm hbdd_du x ht
    rw [abs_mul, abs_of_nonneg hp_nn]
    rw [abs_mul, abs_of_nonneg hw_nn] at hwm
    calc
      paperWeight R a x t * |duhamelDtOp a b (fun y s ↦ |U y s| ^ p) x t|
        ≤ (K * charNormWeight R a x t) * |duhamelDtOp a b (fun y s ↦ |U y s| ^ p) x t| :=
          mul_le_mul_of_nonneg_right hpeq (abs_nonneg _)
      _ = K * (charNormWeight R a x t * |duhamelDtOp a b (fun y s ↦ |U y s| ^ p) x t|) := by ring
      _ ≤ K * weightedNorm R a T (duhamelDtOp a b (fun y s ↦ |U y s| ^ p)) :=
          mul_le_mul_of_nonneg_left hwm hK.le
  have hE_nn : 0 ≤ lifespanWeightE p a b R T := (lifespanWeightE_pos hp hR.le hT).le
  have hrpow_le : (weightedNorm R a T U) ^ p ≤ (paperNorm R a T U) ^ p :=
    Real.rpow_le_rpow (weightedNorm_nonneg R a T U) hw_le_p (by linarith)
  calc
    paperNorm R a T (duhamelDtOp a b (fun y s ↦ |U y s| ^ p))
      ≤ K * weightedNorm R a T (duhamelDtOp a b (fun y s ↦ |U y s| ^ p)) := hp_le_Kw
    _ ≤ K * (Cw * lifespanWeightE p a b R T * (weightedNorm R a T U) ^ p) :=
        mul_le_mul_of_nonneg_left (hmain hT hU_cont hU_supp) hK.le
    _ ≤ K * (Cw * lifespanWeightE p a b R T * (paperNorm R a T U) ^ p) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hrpow_le (mul_nonneg hCw.le hE_nn)) hK.le
    _ = K * Cw * lifespanWeightE p a b R T * (paperNorm R a T U) ^ p := by ring

/-! ### 2. Lemma 3.2: Strip indicator and mixed linear-nonlinear a priori estimates -/

/-- Characteristic indicator of the space-time strip `(s - R)_+ ≤ |y| ≤ s + R`. -/
def stripIndicator (R y s : ℝ) : ℝ :=
  if max 0 (s - R) ≤ |y| ∧ |y| ≤ s + R then 1 else 0

@[simp] theorem stripIndicator_def (R y s : ℝ) :
    stripIndicator R y s = if max 0 (s - R) ≤ |y| ∧ |y| ≤ s + R then 1 else 0 := by
  rw [stripIndicator]

private lemma measurable_stripIndicator (R : ℝ) :
    Measurable (Function.uncurry (stripIndicator R)) := by
  have hset : MeasurableSet {q : ℝ × ℝ | max 0 (q.2 - R) ≤ |q.1| ∧ |q.1| ≤ q.2 + R} :=
    (measurableSet_le (measurable_const.max (measurable_snd.sub measurable_const))
      (measurable_norm.comp measurable_fst)).inter
      (measurableSet_le (measurable_norm.comp measurable_fst) (measurable_snd.add measurable_const))
  exact Measurable.ite hset measurable_const measurable_const

private lemma intervalIntegrable_stripIndicator_rays {R a b x t : ℝ} (ht : 0 ≤ t) :
    IntervalIntegrable
        (fun s : ℝ ↦ stripIndicator R (x + t - s) s * charKernel a b (x + t - s) s) volume 0 t ∧
      IntervalIntegrable
        (fun s : ℝ ↦ stripIndicator R (x - t + s) s * charKernel a b (x - t + s) s) volume 0 t := by
  have hcont_k : Continuous (Function.uncurry (charKernel a b)) :=
    (contDiff_charKernel a b (n := 0)).continuous
  have hcont_kp : Continuous fun s : ℝ ↦ charKernel a b (x + t - s) s :=
    hcont_k.comp ((continuous_const.sub continuous_id).prodMk continuous_id)
  have hcont_km : Continuous fun s : ℝ ↦ charKernel a b (x - t + s) s :=
    hcont_k.comp ((continuous_const.add continuous_id).prodMk continuous_id)
  obtain ⟨MKp, hMKp⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hcont_kp.continuousOn (s := Set.Icc 0 t))
  obtain ⟨MKm, hMKm⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hcont_km.continuousOn (s := Set.Icc 0 t))
  have hm_p : Measurable fun s : ℝ ↦
      stripIndicator R (x + t - s) s * charKernel a b (x + t - s) s :=
    ((measurable_stripIndicator R).comp
      ((continuous_const.sub continuous_id).prodMk continuous_id).measurable).mul
      hcont_kp.measurable
  have hm_m : Measurable fun s : ℝ ↦
      stripIndicator R (x - t + s) s * charKernel a b (x - t + s) s :=
    ((measurable_stripIndicator R).comp
      ((continuous_const.add continuous_id).prodMk continuous_id).measurable).mul
      hcont_km.measurable
  refine ⟨?_, ?_⟩
  · rw [intervalIntegrable_iff_integrableOn_Icc_of_le (μ := volume) ht]
    refine MeasureTheory.IntegrableOn.of_bound (by simp) hm_p.aestronglyMeasurable (max MKp 0) ?_
    refine (MeasureTheory.ae_restrict_iff' measurableSet_Icc).mpr
      (ae_of_all volume fun s hs ↦ ?_)
    have hK_nn : 0 ≤ charKernel a b (x + t - s) s := charKernel_nonneg a b _ s
    have hK_le : charKernel a b (x + t - s) s ≤ max MKp 0 := by
      have h1 : charKernel a b (x + t - s) s ≤ MKp := by
        simpa [Real.norm_eq_abs, abs_of_nonneg hK_nn] using hMKp s hs
      exact h1.trans (le_max_left _ _)
    have hs_nn : 0 ≤ stripIndicator R (x + t - s) s := by
      unfold stripIndicator; split_ifs <;> norm_num
    have hs_le : stripIndicator R (x + t - s) s ≤ 1 := by
      unfold stripIndicator; split_ifs <;> norm_num
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hs_nn hK_nn)]
    simpa using mul_le_mul hs_le hK_le hK_nn zero_le_one
  · rw [intervalIntegrable_iff_integrableOn_Icc_of_le (μ := volume) ht]
    refine MeasureTheory.IntegrableOn.of_bound (by simp) hm_m.aestronglyMeasurable (max MKm 0) ?_
    refine (MeasureTheory.ae_restrict_iff' measurableSet_Icc).mpr
      (ae_of_all volume fun s hs ↦ ?_)
    have hK_nn : 0 ≤ charKernel a b (x - t + s) s := charKernel_nonneg a b _ s
    have hK_le : charKernel a b (x - t + s) s ≤ max MKm 0 := by
      have h1 : charKernel a b (x - t + s) s ≤ MKm := by
        simpa [Real.norm_eq_abs, abs_of_nonneg hK_nn] using hMKm s hs
      exact h1.trans (le_max_left _ _)
    have hs_nn : 0 ≤ stripIndicator R (x - t + s) s := by
      unfold stripIndicator; split_ifs <;> norm_num
    have hs_le : stripIndicator R (x - t + s) s ≤ 1 := by
      unfold stripIndicator; split_ifs <;> norm_num
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hs_nn hK_nn)]
    simpa using mul_le_mul hs_le hK_le hK_nn zero_le_one

private lemma charNormWeight_mul_Iplus_strip_le {a b R x t : ℝ}
    (hR : 1 ≤ R) (hx : 0 ≤ x) (ht : 0 ≤ t) :
    charNormWeight R a x t *
        ∫ s in (0 : ℝ)..t, stripIndicator R (x + t - s) s * charKernel a b (x + t - s) s ≤
      max 1 (Real.log 2)⁻¹ *
        (2 ^ |1 + a| * 3 ^ |1 + b| * R * max 1 ((1 + R) ^ (-(1 + b)))) := by
  let Kab : ℝ := 2 ^ |1 + a| * 3 ^ |1 + b|
  let Kb : ℝ := max 1 ((1 + R) ^ (-(1 + b)))
  have hKab : 0 < Kab := by positivity
  have hKb : 0 < Kb := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hw_nn : 0 ≤ charNormWeight R a x t := (charNormWeight_pos hR a x ht).le
  have hint_full := (intervalIntegrable_stripIndicator_rays (R := R) (a := a) (b := b)
    (x := x) (t := t) ht).1
  set A₁ : ℝ := min t (max 0 ((x + t - R) / 2))
  set A₂ : ℝ := min t (max 0 ((x + t + R) / 2))
  have hA₁0 : 0 ≤ A₁ := le_min ht (le_max_left _ _)
  have hA₁₂ : A₁ ≤ A₂ := min_le_min le_rfl (max_le_max_left 0 (by linarith))
  have hA₂t : A₂ ≤ t := min_le_left _ _
  have hlen : A₂ - A₁ ≤ R := by
    have hmax_le : max 0 ((x + t + R) / 2) ≤ max 0 ((x + t - R) / 2) + R := by
      refine max_le ?_ ?_
      · linarith [le_max_left (0 : ℝ) ((x + t - R) / 2)]
      · linarith [le_max_right (0 : ℝ) ((x + t - R) / 2)]
    have hmin_le : min t (max 0 ((x + t + R) / 2)) ≤ min t (max 0 ((x + t - R) / 2)) + R := by
      rcases le_total t (max 0 ((x + t - R) / 2)) with htm | htm
      · rw [min_eq_left htm]
        linarith [min_le_left t (max 0 ((x + t + R) / 2)), hR]
      · rw [min_eq_right htm]
        linarith [min_le_right t (max 0 ((x + t + R) / 2)), hmax_le]
    dsimp [A₁, A₂]
    linarith
  have hint_0_A₁ := intervalIntegrable_split_left hint_full hA₁0 (hA₁₂.trans hA₂t)
  have hint_A₁_t := intervalIntegrable_split_right hint_full hA₁0 (hA₁₂.trans hA₂t)
  have hint_A₁_A₂ := intervalIntegrable_split_left hint_A₁_t hA₁₂ hA₂t
  have hint_A₂_t := intervalIntegrable_split_right hint_A₁_t hA₁₂ hA₂t
  rw [← intervalIntegral.integral_add_adjacent_intervals hint_0_A₁ hint_A₁_t,
    ← intervalIntegral.integral_add_adjacent_intervals hint_A₁_A₂ hint_A₂_t]
  have hz1 : ∫ s in (0 : ℝ)..A₁,
      stripIndicator R (x + t - s) s * charKernel a b (x + t - s) s = 0 := by
    refine integral_eq_zero_of_eq_zero_on_Ico hA₁0 fun s hs ↦ ?_
    rw [Set.mem_Ico] at hs
    have hs_lt : s < (x + t - R) / 2 := by
      have h1 : s < max 0 ((x + t - R) / 2) := lt_of_lt_of_le hs.2 (min_le_right _ _)
      rcases lt_max_iff.mp h1 with hlt | hlt
      · linarith [hs.1]
      · exact hlt
    have hnot : ¬ (max 0 (s - R) ≤ |x + t - s| ∧ |x + t - s| ≤ s + R) := by
      intro h
      have habs : |x + t - s| = x + t - s := abs_of_nonneg (by linarith [hs.1, hs_lt])
      linarith [h.2]
    rw [stripIndicator, ite_eq_right hnot, zero_mul]
  have hz2 : ∫ s in A₂..t,
      stripIndicator R (x + t - s) s * charKernel a b (x + t - s) s = 0 := by
    rw [intervalIntegral.integral_of_le hA₂t]
    refine setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ ?_
    rw [Set.mem_Ioc] at hs
    have hs_gt : (x + t + R) / 2 < s := by
      have hmax_lt : max 0 ((x + t + R) / 2) < s := by
        by_contra hle; push Not at hle
        have hle_min : s ≤ A₂ := le_min hs.2 hle
        linarith [hs.1]
      exact lt_of_le_of_lt (le_max_right _ _) hmax_lt
    have hnot : ¬ (max 0 (s - R) ≤ |x + t - s| ∧ |x + t - s| ≤ s + R) := by
      intro h
      have habs : |x + t - s| = x + t - s := abs_of_nonneg (by linarith [hs.2])
      linarith [h.1, le_max_right (0 : ℝ) (s - R)]
    rw [stripIndicator, ite_eq_right hnot, zero_mul]
  rw [hz1, zero_add, hz2, add_zero]
  have hmid :
      ∫ s in A₁..A₂, stripIndicator R (x + t - s) s * charKernel a b (x + t - s) s ≤
        R * (Kab * (1 + t + x) ^ (-(1 + a)) * Kb) := by
    rcases eq_or_lt_of_le hA₁₂ with hA_eq | hA_lt
    · rw [hA_eq, intervalIntegral.integral_same]
      positivity
    · have hA₁_lt_t : A₁ < t := lt_of_lt_of_le hA_lt hA₂t
      have hmax_le_t : max 0 ((x + t - R) / 2) ≤ t := by
        by_contra hgt; push Not at hgt
        have h1 : A₁ = t := min_eq_left hgt.le
        linarith
      have hA₁_eq : A₁ = max 0 ((x + t - R) / 2) := min_eq_right hmax_le_t
      refine (intervalIntegral.integral_mono_on hA₁₂ hint_A₁_A₂
        (intervalIntegrable_const (c := Kab * (1 + t + x) ^ (-(1 + a)) * Kb))
        fun s hs ↦ ?_).trans ?_
      · have hs0 : 0 ≤ s := hA₁0.trans hs.1
        have hst : s ≤ t := hs.2.trans hA₂t
        have hK_nn : 0 ≤ charKernel a b (x + t - s) s := charKernel_nonneg a b _ s
        have hind_le : stripIndicator R (x + t - s) s ≤ 1 := by
          unfold stripIndicator; split_ifs <;> norm_num
        have hs_lo : (x + t - R) / 2 ≤ s := by
          have h1 : A₁ ≤ s := hs.1
          rw [hA₁_eq] at h1
          exact (le_max_right _ _).trans h1
        have hs_hi : s ≤ (x + t + R) / 2 :=
          (hs.2.trans (min_le_right _ _)).trans
            (max_le (by linarith : (0 : ℝ) ≤ (x + t + R) / 2) le_rfl)
        have habs_y : |x + t - s| = x + t - s := abs_of_nonneg (by linarith)
        have hsum_y : s + |x + t - s| = t + x := by rw [habs_y]; ring
        have hdiff_y : |s - (|x + t - s|)| ≤ R := by
          rw [habs_y, abs_le]
          exact ⟨by linarith, by linarith⟩
        have hK := charKernel_upper a b (x + t - s) s hs0
        rw [add_assoc 1 s _, hsum_y, ← add_assoc] at hK
        have hb_le : (1 + |s - (|x + t - s|)|) ^ (-(1 + b)) ≤ Kb := by
          rcases le_or_gt 0 (1 + b) with hb1 | hb1
          · exact (Real.rpow_le_one_of_one_le_of_nonpos
              (by linarith [abs_nonneg (s - |x + t - s|)])
              (by linarith)).trans (le_max_left _ _)
          · exact (Real.rpow_le_rpow (by linarith [abs_nonneg (s - |x + t - s|)])
              (by linarith) (by linarith)).trans (le_max_right _ _)
        calc
          stripIndicator R (x + t - s) s * charKernel a b (x + t - s) s
            ≤ 1 * charKernel a b (x + t - s) s := mul_le_mul_of_nonneg_right hind_le hK_nn
          _ ≤ Kab * ((1 + t + x) ^ (-(1 + a)) * (1 + |s - (|x + t - s|)|) ^ (-(1 + b))) := by
              simpa [Kab] using hK
          _ ≤ Kab * ((1 + t + x) ^ (-(1 + a)) * Kb) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hb_le (Real.rpow_nonneg (by linarith) _)) hKab.le
          _ = Kab * (1 + t + x) ^ (-(1 + a)) * Kb := by ring
      · rw [intervalIntegral.integral_const, smul_eq_mul]
        exact mul_le_mul_of_nonneg_right hlen
          (mul_nonneg (mul_nonneg hKab.le (Real.rpow_nonneg (by linarith) _)) hKb.le)
  have hdom := charNormWeight_mul_inv_add_le (a := a) hR ht hx
  calc
    charNormWeight R a x t *
        ∫ s in A₁..A₂, stripIndicator R (x + t - s) s * charKernel a b (x + t - s) s
      ≤ charNormWeight R a x t * (R * (Kab * (1 + t + x) ^ (-(1 + a)) * Kb)) :=
        mul_le_mul_of_nonneg_left hmid hw_nn
    _ = (charNormWeight R a x t * (1 + t + x) ^ (-(1 + a))) * (Kab * R * Kb) := by ring
    _ ≤ max 1 (Real.log 2)⁻¹ * (Kab * R * Kb) :=
        mul_le_mul_of_nonneg_right hdom (by positivity)

private lemma charNormWeight_mul_Iminus_strip_le {a b R x t : ℝ}
    (hR : 1 ≤ R) (hx : 0 ≤ x) (ht : 0 ≤ t) (hxR : x ≤ t + R) :
    charNormWeight R a x t *
        ∫ s in (0 : ℝ)..t, stripIndicator R (x - t + s) s * charKernel a b (x - t + s) s ≤
      max 1 (Real.log 2)⁻¹ *
        (2 ^ |1 + a| * 3 ^ |1 + b| * R * max 1 ((1 + R) ^ (-(1 + b)))) *
          max 1 ((1 + R) ^ (-(1 + a))) +
        2 ^ |1 + a| * 3 ^ |1 + b| * max 1 ((1 + R) ^ (-(1 + b))) *
          (if 0 < a then (2 * a)⁻¹
           else if a = 0 then 2⁻¹
           else if -1 < a then (2 * (-a))⁻¹
           else 2⁻¹) := by
  let Kab : ℝ := 2 ^ |1 + a| * 3 ^ |1 + b|
  let Ka : ℝ := max 1 ((1 + R) ^ (-(1 + a)))
  let Kb : ℝ := max 1 ((1 + R) ^ (-(1 + b)))
  have hKab : 0 < Kab := by positivity
  have hKa : 0 < Ka := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hKb : 0 < Kb := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hw_nn : 0 ≤ charNormWeight R a x t := (charNormWeight_pos hR a x ht).le
  have hint_full := (intervalIntegrable_stripIndicator_rays (R := R) (a := a) (b := b)
    (x := x) (t := t) ht).2
  have hc_piece2_nn : 0 ≤ Kab * Kb *
      (if 0 < a then (2 * a)⁻¹
       else if a = 0 then 2⁻¹
       else if -1 < a then (2 * (-a))⁻¹
       else 2⁻¹) := by
    refine mul_nonneg (mul_nonneg hKab.le hKb.le) ?_
    split_ifs with ha_pos ha0 ha_gt1
    · exact inv_nonneg.mpr (by linarith)
    · norm_num
    · exact inv_nonneg.mpr (by linarith)
    · norm_num
  rcases le_or_gt (t - x) R with hstrip | hcone
  · -- Case 1: t - x ≤ R (strip regime)
    set A : ℝ := max 0 (t - x)
    have hA0 : 0 ≤ A := le_max_left _ _
    have hAt : A ≤ t := max_le ht (by linarith)
    have hint_0_A := intervalIntegrable_split_left hint_full hA0 hAt
    have hint_A_t := intervalIntegrable_split_right hint_full hA0 hAt
    rw [← intervalIntegral.integral_add_adjacent_intervals hint_0_A hint_A_t, mul_add]
    have hleft :
        charNormWeight R a x t *
            ∫ s in (0 : ℝ)..A, stripIndicator R (x - t + s) s * charKernel a b (x - t + s) s ≤
          max 1 (Real.log 2)⁻¹ * (Kab * R * Kb) * Ka := by
      set B : ℝ := min A (max 0 ((t - x - R) / 2))
      have hB0 : 0 ≤ B := le_min hA0 (le_max_left _ _)
      have hBA : B ≤ A := min_le_left _ _
      have hint_0_B := intervalIntegrable_split_left hint_0_A hB0 hBA
      have hint_B_A := intervalIntegrable_split_right hint_0_A hB0 hBA
      rw [← intervalIntegral.integral_add_adjacent_intervals hint_0_B hint_B_A]
      have hz : ∫ s in (0 : ℝ)..B,
          stripIndicator R (x - t + s) s * charKernel a b (x - t + s) s = 0 := by
        refine integral_eq_zero_of_eq_zero_on_Ico hB0 fun s hs ↦ ?_
        rw [Set.mem_Ico] at hs
        have hs_lt : s < (t - x - R) / 2 := by
          have h1 : s < max 0 ((t - x - R) / 2) := lt_of_lt_of_le hs.2 (min_le_right _ _)
          rcases lt_max_iff.mp h1 with hlt | hlt
          · linarith [hs.1]
          · exact hlt
        have hnot : ¬ (max 0 (s - R) ≤ |x - t + s| ∧ |x - t + s| ≤ s + R) := by
          intro h
          have habs : |x - t + s| = t - x - s := by
            rw [abs_of_nonpos (by linarith [hs.2, hBA, le_max_right (0 : ℝ) (t - x)])]; ring
          linarith [h.2]
        rw [stripIndicator, ite_eq_right hnot, zero_mul]
      rw [hz, zero_add]
      have hAB_len : A - B ≤ R := by
        dsimp [B, A]
        rcases le_total (t - x) 0 with htx0 | htx0
        · rw [max_eq_left htx0, min_eq_left (le_max_left _ _)]
          linarith
        · rw [max_eq_right htx0]
          have hle : max 0 ((t - x - R) / 2) ≤ t - x :=
            max_le htx0 (by linarith)
          rw [min_eq_right hle]
          linarith [le_max_left (0 : ℝ) ((t - x - R) / 2)]
      have hBA_int :
          ∫ s in B..A, stripIndicator R (x - t + s) s * charKernel a b (x - t + s) s ≤
            R * (Kab * Ka * Kb) := by
        rcases lt_or_ge (t - x) 0 with htx_neg | htx_nn
        · have hA_eq : A = 0 := max_eq_left htx_neg.le
          have hB_eq : B = 0 := by
            dsimp [B]
            rw [hA_eq, min_eq_left (le_max_left _ _)]
          rw [hA_eq, hB_eq, intervalIntegral.integral_same]
          positivity
        · refine (intervalIntegral.integral_mono_on hBA hint_B_A
            (intervalIntegrable_const (c := Kab * Ka * Kb)) fun s hs ↦ ?_).trans ?_
          · have hs0 : 0 ≤ s := hB0.trans hs.1
            have hsA : s ≤ A := hs.2
            have hy_np : x - t + s ≤ 0 := by
              have hA_eq : A = t - x := max_eq_right htx_nn
              linarith
            have habs_y : |x - t + s| = t - x - s := by rw [abs_of_nonpos hy_np]; ring
            have hsum_y : s + |x - t + s| = t - x := by rw [habs_y]; ring
            have hs_lo : (t - x - R) / 2 ≤ s := by
              have h1 : B ≤ s := hs.1
              have hB_eq : B = max 0 ((t - x - R) / 2) := by
                dsimp [B, A]
                rw [max_eq_right htx_nn]
                exact min_eq_right (max_le htx_nn (by linarith))
              rw [hB_eq] at h1
              exact (le_max_right _ _).trans h1
            have hdiff_y : |s - (|x - t + s|)| ≤ R := by
              rw [habs_y, abs_le]
              exact ⟨by linarith, by linarith⟩
            have ha_le : (1 + t - x) ^ (-(1 + a)) ≤ Ka := by
              rcases le_or_gt 0 (1 + a) with ha1 | ha1
              · exact (Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)).trans
                  (le_max_left _ _)
              · exact (Real.rpow_le_rpow (by linarith) (by linarith) (by linarith)).trans
                  (le_max_right _ _)
            have hb_le : (1 + |s - (|x - t + s|)|) ^ (-(1 + b)) ≤ Kb := by
              rcases le_or_gt 0 (1 + b) with hb1 | hb1
              · exact (Real.rpow_le_one_of_one_le_of_nonpos
                  (by linarith [abs_nonneg (s - |x - t + s|)])
                  (by linarith)).trans (le_max_left _ _)
              · exact (Real.rpow_le_rpow (by linarith [abs_nonneg (s - |x - t + s|)])
                  (by linarith) (by linarith)).trans (le_max_right _ _)
            have hK_nn : 0 ≤ charKernel a b (x - t + s) s := charKernel_nonneg a b _ s
            have hind_le : stripIndicator R (x - t + s) s ≤ 1 := by
              unfold stripIndicator; split_ifs <;> norm_num
            have hK := charKernel_upper a b (x - t + s) s hs0
            rw [add_assoc 1 s _, hsum_y, ← add_sub_assoc] at hK
            calc
              stripIndicator R (x - t + s) s * charKernel a b (x - t + s) s
                ≤ 1 * charKernel a b (x - t + s) s := mul_le_mul_of_nonneg_right hind_le hK_nn
              _ ≤ Kab * ((1 + t - x) ^ (-(1 + a)) * (1 + |s - (|x - t + s|)|) ^ (-(1 + b))) := by
                  simpa [Kab] using hK
              _ ≤ Kab * (Ka * Kb) :=
                  mul_le_mul_of_nonneg_left
                    (mul_le_mul ha_le hb_le
                      (Real.rpow_nonneg (by linarith [abs_nonneg (s - |x - t + s|)]) _) hKa.le)
                    hKab.le
              _ = Kab * Ka * Kb := by ring
          · rw [intervalIntegral.integral_const, smul_eq_mul]
            exact mul_le_mul_of_nonneg_right hAB_len (by positivity)
      have hw_strip := charNormWeight_le_of_strip (a := a) hR ht hx hstrip
      calc
        charNormWeight R a x t *
            ∫ s in B..A, stripIndicator R (x - t + s) s * charKernel a b (x - t + s) s
          ≤ max 1 (Real.log 2)⁻¹ * (R * (Kab * Ka * Kb)) :=
            mul_le_mul hw_strip hBA_int
              (intervalIntegral.integral_nonneg hBA fun s _ ↦
                mul_nonneg (by unfold stripIndicator; split_ifs <;> norm_num)
                  (charKernel_nonneg a b _ s))
              (by positivity)
        _ = max 1 (Real.log 2)⁻¹ * (Kab * R * Kb) * Ka := by ring
    have hright :
        charNormWeight R a x t *
            ∫ s in A..t, stripIndicator R (x - t + s) s * charKernel a b (x - t + s) s ≤
          Kab * Kb *
            (if 0 < a then (2 * a)⁻¹
             else if a = 0 then 2⁻¹
             else if -1 < a then (2 * (-a))⁻¹
             else 2⁻¹) := by
      have huA : 1 ≤ 1 + 2 * A - (t - x) := by linarith [le_max_right (0 : ℝ) (t - x)]
      have huB : 1 + 2 * t - (t - x) = 1 + t + x := by ring
      have hint_rhs : IntervalIntegrable
          (fun s : ℝ ↦ Kab * Kb * (1 + 2 * s - (t - x)) ^ (-(1 + a))) volume A t :=
        ((continuousOn_one_add_two_mul_sub (t - x) (Set.Icc A t)).rpow_const
          (fun s hs ↦ Or.inl (by rw [Set.mem_Icc] at hs; linarith [hs.1]))).const_mul
          (Kab * Kb) |>.intervalIntegrable_of_Icc hAt
      have hmono :
          ∫ s in A..t, stripIndicator R (x - t + s) s * charKernel a b (x - t + s) s ≤
            Kab * Kb * ∫ s in A..t, (1 + 2 * s - (t - x)) ^ (-(1 + a)) := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_mono_on hAt hint_A_t hint_rhs fun s hs ↦ ?_
        have hs0 : 0 ≤ s := hA0.trans hs.1
        have hy_nn : 0 ≤ x - t + s := by linarith [hs.1, le_max_right (0 : ℝ) (t - x)]
        have habs_y : |x - t + s| = x - t + s := abs_of_nonneg hy_nn
        have hsum_y : s + |x - t + s| = 2 * s - (t - x) := by rw [habs_y]; ring
        have hdiff_y : |s - (|x - t + s|)| ≤ R := by
          rw [habs_y, show s - (x - t + s) = t - x by ring, abs_le]
          exact ⟨by linarith, hstrip⟩
        have hb_le : (1 + |s - (|x - t + s|)|) ^ (-(1 + b)) ≤ Kb := by
          rcases le_or_gt 0 (1 + b) with hb1 | hb1
          · exact (Real.rpow_le_one_of_one_le_of_nonpos (by linarith [abs_nonneg (s - |x - t + s|)])
              (by linarith)).trans (le_max_left _ _)
          · exact (Real.rpow_le_rpow (by linarith [abs_nonneg (s - |x - t + s|)])
              (by linarith) (by linarith)).trans (le_max_right _ _)
        have hK_nn : 0 ≤ charKernel a b (x - t + s) s := charKernel_nonneg a b _ s
        have hind_le : stripIndicator R (x - t + s) s ≤ 1 := by
          unfold stripIndicator; split_ifs <;> norm_num
        have hK := charKernel_upper a b (x - t + s) s hs0
        rw [add_assoc 1 s _, hsum_y, ← add_sub_assoc] at hK
        calc
          stripIndicator R (x - t + s) s * charKernel a b (x - t + s) s
            ≤ 1 * charKernel a b (x - t + s) s := mul_le_mul_of_nonneg_right hind_le hK_nn
          _ ≤ Kab * ((1 + 2 * s - (t - x)) ^ (-(1 + a)) *
                (1 + |s - (|x - t + s|)|) ^ (-(1 + b))) := by
              simpa [Kab] using hK
          _ ≤ Kab * ((1 + 2 * s - (t - x)) ^ (-(1 + a)) * Kb) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hb_le (Real.rpow_nonneg (by linarith [hs.1]) _)) hKab.le
          _ = Kab * Kb * (1 + 2 * s - (t - x)) ^ (-(1 + a)) := by ring
      have hnot_cone : ¬ (R < t - x) := not_lt.mpr hstrip
      rcases lt_trichotomy a 0 with ha_neg | rfl | ha_pos
      · have hnot0 : ¬ (0 < a) := not_lt.mpr ha_neg.le
        have hne0 : a ≠ 0 := ha_neg.ne
        rw [ite_eq_right hnot0, ite_eq_right hne0]
        have hw_eq : charNormWeight R a x t = (t + x + R) ^ a := by
          rw [charNormWeight_def, abs_of_nonneg hx, ite_eq_right hnot_cone,
            ite_eq_right hnot0, ite_eq_right hne0]
        have hw_le : (t + x + R) ^ a ≤ (1 + t + x) ^ a :=
          Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) ha_neg.le
        rcases lt_or_ge (-1) a with ha_gt1 | ha_le1
        · rw [ite_eq_left ha_gt1]
          have hint_a := integral_one_add_two_mul_sub_rpow_of_lt_one (q := 1 + a)
            (by linarith) hAt huA
          rw [huB] at hint_a
          have hexp1 : 1 - (1 + a) = -a := by ring
          rw [hexp1] at hint_a
          have hpow_cancel : (1 + t + x) ^ a * (1 + t + x) ^ (-a) = 1 := by
            rw [← Real.rpow_add (by linarith), add_neg_cancel, Real.rpow_zero]
          calc
            charNormWeight R a x t *
                ∫ s in A..t, stripIndicator R (x - t + s) s * charKernel a b (x - t + s) s
              ≤ (1 + t + x) ^ a *
                  (Kab * Kb * ((2 * (-a))⁻¹ * (1 + t + x) ^ (-a))) :=
                mul_le_mul (hw_eq.le.trans hw_le)
                  (hmono.trans (mul_le_mul_of_nonneg_left hint_a (by positivity)))
                  (intervalIntegral.integral_nonneg hAt fun s _ ↦
                    mul_nonneg (by unfold stripIndicator; split_ifs <;> norm_num)
                      (charKernel_nonneg a b _ s))
                  (Real.rpow_nonneg (by linarith) _)
            _ = Kab * Kb * (2 * (-a))⁻¹ * ((1 + t + x) ^ a * (1 + t + x) ^ (-a)) := by ring
            _ = Kab * Kb * (2 * (-a))⁻¹ := by rw [hpow_cancel, mul_one]
        · rw [ite_eq_right (not_lt.mpr ha_le1)]
          have hint_le : ∫ s in A..t, (1 + 2 * s - (t - x)) ^ (-(1 + a)) ≤
              2⁻¹ * (1 + t + x) ^ (-a) := by
            have hconst : ∫ s in A..t, (1 + 2 * s - (t - x)) ^ (-(1 + a)) ≤
                (t - A) * (1 + t + x) ^ (-(1 + a)) := by
              have hint_rpow : IntervalIntegrable
                  (fun s : ℝ ↦ (1 + 2 * s - (t - x)) ^ (-(1 + a))) volume A t :=
                ((continuousOn_one_add_two_mul_sub (t - x) (Set.Icc A t)).rpow_const
                  fun s hs ↦ Or.inl (by
                    rw [Set.mem_Icc] at hs; linarith [hs.1])).intervalIntegrable_of_Icc hAt
              refine (intervalIntegral.integral_mono_on hAt hint_rpow
                (intervalIntegrable_const (c := (1 + t + x) ^ (-(1 + a))))
                fun s hs ↦ ?_).trans ?_
              · exact Real.rpow_le_rpow (by linarith [hs.1]) (by linarith [hs.2]) (by linarith)
              · rw [intervalIntegral.integral_const, smul_eq_mul]
            have hlen_le : t - A ≤ 2⁻¹ * (1 + t + x) := by
              have h1 : t - A ≤ x := by linarith [le_max_right (0 : ℝ) (t - x)]
              linarith
            have hpow_eq : 2⁻¹ * (1 + t + x) * (1 + t + x) ^ (-(1 + a)) =
                2⁻¹ * (1 + t + x) ^ (-a) := by
              have h1 : (1 + t + x) * (1 + t + x) ^ (-(1 + a)) = (1 + t + x) ^ (-a) := by
                conv_lhs => lhs; rw [← Real.rpow_one (1 + t + x)]
                rw [← Real.rpow_add (by linarith)]
                congr 1
                ring
              calc
                2⁻¹ * (1 + t + x) * (1 + t + x) ^ (-(1 + a))
                  = 2⁻¹ * ((1 + t + x) * (1 + t + x) ^ (-(1 + a))) := by ring
                _ = 2⁻¹ * (1 + t + x) ^ (-a) := by rw [h1]
            calc
              ∫ s in A..t, (1 + 2 * s - (t - x)) ^ (-(1 + a))
                ≤ (t - A) * (1 + t + x) ^ (-(1 + a)) := hconst
              _ ≤ (2⁻¹ * (1 + t + x)) * (1 + t + x) ^ (-(1 + a)) :=
                  mul_le_mul_of_nonneg_right hlen_le (Real.rpow_nonneg (by linarith) _)
              _ = 2⁻¹ * (1 + t + x) ^ (-a) := hpow_eq
          have hpow_cancel : (1 + t + x) ^ a * (1 + t + x) ^ (-a) = 1 := by
            rw [← Real.rpow_add (by linarith), add_neg_cancel, Real.rpow_zero]
          calc
            charNormWeight R a x t *
                ∫ s in A..t, stripIndicator R (x - t + s) s * charKernel a b (x - t + s) s
              ≤ (1 + t + x) ^ a * (Kab * Kb * (2⁻¹ * (1 + t + x) ^ (-a))) :=
                mul_le_mul (hw_eq.le.trans hw_le)
                  (hmono.trans (mul_le_mul_of_nonneg_left hint_le (by positivity)))
                  (intervalIntegral.integral_nonneg hAt fun s _ ↦
                    mul_nonneg (by unfold stripIndicator; split_ifs <;> norm_num)
                      (charKernel_nonneg a b _ s))
                  (Real.rpow_nonneg (by linarith) _)
            _ = Kab * Kb * 2⁻¹ * ((1 + t + x) ^ a * (1 + t + x) ^ (-a)) := by ring
            _ = Kab * Kb * 2⁻¹ := by rw [hpow_cancel, mul_one]
      · simp only [lt_irrefl, ↓reduceIte, add_zero] at hmono ⊢
        have hw_eq : charNormWeight R 0 x t = (Real.log (t + x + 2 * R))⁻¹ := by
          rw [charNormWeight_def, abs_of_nonneg hx, ite_eq_right hnot_cone]
          simp
        have hint_1 := integral_one_add_two_mul_sub_rpow_of_eq_one hAt huA
        rw [huB] at hint_1
        have hlog_pos : 0 < Real.log (t + x + 2 * R) := Real.log_pos (by linarith)
        have hlog_le : Real.log (1 + t + x) ≤ Real.log (t + x + 2 * R) :=
          Real.log_le_log (by linarith) (by linarith)
        calc
          charNormWeight R 0 x t *
              ∫ s in A..t, stripIndicator R (x - t + s) s * charKernel 0 b (x - t + s) s
            ≤ (Real.log (t + x + 2 * R))⁻¹ * (Kab * Kb * (2⁻¹ * Real.log (1 + t + x))) := by
              rw [hw_eq]
              exact mul_le_mul_of_nonneg_left
                (hmono.trans (mul_le_mul_of_nonneg_left hint_1 (by positivity)))
                (inv_nonneg.mpr hlog_pos.le)
          _ = Kab * Kb * 2⁻¹ * ((Real.log (t + x + 2 * R))⁻¹ * Real.log (1 + t + x)) := by ring
          _ ≤ Kab * Kb * 2⁻¹ * ((Real.log (t + x + 2 * R))⁻¹ * Real.log (t + x + 2 * R)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hlog_le (inv_nonneg.mpr hlog_pos.le))
                (by positivity)
          _ = Kab * Kb * 2⁻¹ := by rw [inv_mul_cancel₀ hlog_pos.ne', mul_one]
      · rw [ite_eq_left ha_pos]
        have hw_eq : charNormWeight R a x t = 1 := by
          rw [charNormWeight_def, abs_of_nonneg hx, ite_eq_right hnot_cone, ite_eq_left ha_pos]
        have hint_a := integral_one_add_two_mul_sub_rpow_of_one_lt (q := 1 + a)
          (by linarith) hAt huA
        have hexp : 1 + a - 1 = a := by ring
        rw [hexp] at hint_a
        calc
          charNormWeight R a x t *
              ∫ s in A..t, stripIndicator R (x - t + s) s * charKernel a b (x - t + s) s
            ≤ 1 * (Kab * Kb * (2 * a)⁻¹) := by
              rw [hw_eq]
              exact mul_le_mul_of_nonneg_left
                (hmono.trans (mul_le_mul_of_nonneg_left hint_a (by positivity))) zero_le_one
          _ = Kab * Kb * (2 * a)⁻¹ := one_mul _
    exact add_le_add hleft hright
  · -- Case 2: R < t - x (cone regime)
    set c₁ : ℝ := (t - x - R) / 2
    set c₂ : ℝ := (t - x + R) / 2
    have hc₁0 : 0 ≤ c₁ := by dsimp [c₁]; linarith
    have hc₁₂ : c₁ ≤ c₂ := by dsimp [c₁, c₂]; linarith
    have hc₂t : c₂ ≤ t := by dsimp [c₂]; linarith
    have hint_0_c₁ := intervalIntegrable_split_left hint_full hc₁0 (hc₁₂.trans hc₂t)
    have hint_c₁_t := intervalIntegrable_split_right hint_full hc₁0 (hc₁₂.trans hc₂t)
    have hint_c₁_c₂ := intervalIntegrable_split_left hint_c₁_t hc₁₂ hc₂t
    have hint_c₂_t := intervalIntegrable_split_right hint_c₁_t hc₁₂ hc₂t
    rw [← intervalIntegral.integral_add_adjacent_intervals hint_0_c₁ hint_c₁_t,
      ← intervalIntegral.integral_add_adjacent_intervals hint_c₁_c₂ hint_c₂_t]
    have hz1 : ∫ s in (0 : ℝ)..c₁,
        stripIndicator R (x - t + s) s * charKernel a b (x - t + s) s = 0 := by
      refine integral_eq_zero_of_eq_zero_on_Ico hc₁0 fun s hs ↦ ?_
      rw [Set.mem_Ico] at hs
      have hc₁_eq : c₁ = (t - x - R) / 2 := rfl
      have hnot : ¬ (max 0 (s - R) ≤ |x - t + s| ∧ |x - t + s| ≤ s + R) := by
        intro h
        have habs : |x - t + s| = t - x - s := by
          rw [abs_of_nonpos (by linarith [hs.2, hc₁_eq])]; ring
        linarith [h.2]
      rw [stripIndicator, ite_eq_right hnot, zero_mul]
    have hz2 : ∫ s in c₂..t,
        stripIndicator R (x - t + s) s * charKernel a b (x - t + s) s = 0 := by
      rw [intervalIntegral.integral_of_le hc₂t]
      refine setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ ?_
      rw [Set.mem_Ioc] at hs
      have hc₂_eq : c₂ = (t - x + R) / 2 := rfl
      have hnot : ¬ (max 0 (s - R) ≤ |x - t + s| ∧ |x - t + s| ≤ s + R) := by
        intro h
        have habs_lt : |x - t + s| < s - R :=
          abs_lt.mpr ⟨by linarith [hs.1, hc₂_eq], by linarith [hcone]⟩
        linarith [h.1, le_max_right (0 : ℝ) (s - R)]
      rw [stripIndicator, ite_eq_right hnot, zero_mul]
    rw [hz1, zero_add, hz2, add_zero]
    have hmid :
        ∫ s in c₁..c₂, stripIndicator R (x - t + s) s * charKernel a b (x - t + s) s ≤
          R * (Kab * (1 + t - x) ^ (-(1 + a)) * Kb) := by
      refine (intervalIntegral.integral_mono_on hc₁₂ hint_c₁_c₂
        (intervalIntegrable_const (c := Kab * (1 + t - x) ^ (-(1 + a)) * Kb))
        fun s hs ↦ ?_).trans ?_
      · have hs0 : 0 ≤ s := hc₁0.trans hs.1
        have hc₁_eq : c₁ = (t - x - R) / 2 := rfl
        have hc₂_eq : c₂ = (t - x + R) / 2 := rfl
        have hy_np : x - t + s ≤ 0 := by linarith [hs.2, hc₂_eq]
        have habs_y : |x - t + s| = t - x - s := by rw [abs_of_nonpos hy_np]; ring
        have hsum_y : s + |x - t + s| = t - x := by rw [habs_y]; ring
        have hdiff_y : |s - (|x - t + s|)| ≤ R := by
          rw [habs_y, abs_le]
          exact ⟨by linarith [hs.1, hc₁_eq], by linarith [hs.2, hc₂_eq]⟩
        have hb_le : (1 + |s - (|x - t + s|)|) ^ (-(1 + b)) ≤ Kb := by
          rcases le_or_gt 0 (1 + b) with hb1 | hb1
          · exact (Real.rpow_le_one_of_one_le_of_nonpos (by linarith [abs_nonneg (s - |x - t + s|)])
              (by linarith)).trans (le_max_left _ _)
          · exact (Real.rpow_le_rpow (by linarith [abs_nonneg (s - |x - t + s|)])
              (by linarith) (by linarith)).trans (le_max_right _ _)
        have hK_nn : 0 ≤ charKernel a b (x - t + s) s := charKernel_nonneg a b _ s
        have hind_le : stripIndicator R (x - t + s) s ≤ 1 := by
          unfold stripIndicator; split_ifs <;> norm_num
        have hK := charKernel_upper a b (x - t + s) s hs0
        rw [add_assoc 1 s _, hsum_y, ← add_sub_assoc] at hK
        calc
          stripIndicator R (x - t + s) s * charKernel a b (x - t + s) s
            ≤ 1 * charKernel a b (x - t + s) s := mul_le_mul_of_nonneg_right hind_le hK_nn
          _ ≤ Kab * ((1 + t - x) ^ (-(1 + a)) * (1 + |s - (|x - t + s|)|) ^ (-(1 + b))) := by
              simpa [Kab] using hK
          _ ≤ Kab * ((1 + t - x) ^ (-(1 + a)) * Kb) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hb_le (Real.rpow_nonneg (by linarith) _)) hKab.le
          _ = Kab * (1 + t - x) ^ (-(1 + a)) * Kb := by ring
      · rw [intervalIntegral.integral_const, smul_eq_mul]
        have hlen : c₂ - c₁ = R := by dsimp [c₁, c₂]; ring
        rw [hlen]
    have hw_cone := charNormWeight_le_of_cone (a := a) hR hx hcone.le
    have hpow_le : (if a < -1 then (1 + t + x) ^ (1 + a) else (1 + t - x) ^ (1 + a)) ≤
        (1 + t - x) ^ (1 + a) := by
      split_ifs with ha1
      · exact Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by linarith)
      · exact le_rfl
    have hca_le : (if a = 0 then max 1 (Real.log 2)⁻¹ else 1) ≤ max 1 (Real.log 2)⁻¹ := by
      split_ifs <;> simp
    have hw_le : charNormWeight R a x t ≤ max 1 (Real.log 2)⁻¹ * (1 + t - x) ^ (1 + a) :=
      hw_cone.trans (mul_le_mul hca_le hpow_le
        (by split_ifs <;> exact Real.rpow_nonneg (by linarith) _) (by positivity))
    have hpow_cancel : (1 + t - x) ^ (1 + a) * (1 + t - x) ^ (-(1 + a)) = 1 := by
      rw [← Real.rpow_add (by linarith), add_neg_cancel, Real.rpow_zero]
    have hKa_ge1 : 1 ≤ Ka := le_max_left _ _
    calc
      charNormWeight R a x t *
          ∫ s in c₁..c₂, stripIndicator R (x - t + s) s * charKernel a b (x - t + s) s
        ≤ (max 1 (Real.log 2)⁻¹ * (1 + t - x) ^ (1 + a)) *
            (R * (Kab * (1 + t - x) ^ (-(1 + a)) * Kb)) :=
          mul_le_mul hw_le hmid
            (intervalIntegral.integral_nonneg hc₁₂ fun s _ ↦
              mul_nonneg (by unfold stripIndicator; split_ifs <;> norm_num)
                (charKernel_nonneg a b _ s))
            (by linarith)
      _ = max 1 (Real.log 2)⁻¹ * (Kab * R * Kb) *
            ((1 + t - x) ^ (1 + a) * (1 + t - x) ^ (-(1 + a))) := by ring
      _ = max 1 (Real.log 2)⁻¹ * (Kab * R * Kb) * 1 := by rw [hpow_cancel]
      _ ≤ max 1 (Real.log 2)⁻¹ * (Kab * R * Kb) * Ka :=
          mul_le_mul_of_nonneg_left hKa_ge1 (by positivity)
      _ ≤ max 1 (Real.log 2)⁻¹ * (Kab * R * Kb) * Ka +
            Kab * Kb *
              (if 0 < a then (2 * a)⁻¹
               else if a = 0 then 2⁻¹
               else if -1 < a then (2 * (-a))⁻¹
               else 2⁻¹) :=
          le_add_of_nonneg_right hc_piece2_nn

/-- Pointwise weighted bound `w(x, t) * L'_{a,b}(\chi_{\text{strip}})(x, t) ≤ C₀` independent
of `x` and `t ≥ 0`. -/
theorem charNormWeight_mul_duhamelDtOp_strip_indicator_le {a b R : ℝ} (hR : 1 ≤ R) :
    ∃ C₀ : ℝ, 0 < C₀ ∧
      ∀ {x t : ℝ}, 0 ≤ t →
        charNormWeight R a x t * duhamelDtOp a b (stripIndicator R) x t ≤ C₀ := by
  let Kab : ℝ := 2 ^ |1 + a| * 3 ^ |1 + b|
  let Ka : ℝ := max 1 ((1 + R) ^ (-(1 + a)))
  let Kb : ℝ := max 1 ((1 + R) ^ (-(1 + b)))
  let Cp : ℝ := max 1 (Real.log 2)⁻¹ * (Kab * R * Kb)
  let Cm : ℝ := Cp * Ka + Kab * Kb *
      (if 0 < a then (2 * a)⁻¹
       else if a = 0 then 2⁻¹
       else if -1 < a then (2 * (-a))⁻¹
       else 2⁻¹)
  have hKab : 0 < Kab := by positivity
  have hKa : 0 < Ka := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hKb : 0 < Kb := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hCp_pos : 0 < Cp := by positivity
  have htail_nn : 0 ≤ Kab * Kb *
      (if 0 < a then (2 * a)⁻¹
       else if a = 0 then 2⁻¹
       else if -1 < a then (2 * (-a))⁻¹
       else 2⁻¹) := by
    refine mul_nonneg (mul_nonneg hKab.le hKb.le) ?_
    split_ifs with ha_pos ha0 ha_gt1
    · exact inv_nonneg.mpr (by linarith)
    · norm_num
    · exact inv_nonneg.mpr (by linarith)
    · norm_num
  have hCm_pos : 0 < Cm := by
    have : 0 < Cp * Ka := mul_pos hCp_pos hKa
    dsimp [Cm]
    linarith
  refine ⟨2⁻¹ * (Cp + Cm), by linarith, fun {x t} ht ↦ ?_⟩
  by_cases hx_cone : t + R < |x|
  · have hzero : duhamelDtOp a b (stripIndicator R) x t = 0 := by
      refine duhamelDtOp_eq_zero_of_cone_support ht hx_cone fun y s _ hy ↦ ?_
      have hnot : ¬ (max 0 (s - R) ≤ |y| ∧ |y| ≤ s + R) := fun h ↦ by linarith [h.2]
      rw [stripIndicator, ite_eq_right hnot]
    rw [hzero, mul_zero]
    linarith
  · push Not at hx_cone
    have hsymm : ∀ z : ℝ, 0 ≤ z → z ≤ t + R →
        charNormWeight R a z t * duhamelDtOp a b (stripIndicator R) z t ≤ 2⁻¹ * (Cp + Cm) := by
      intro z hz hzR
      have h1 := charNormWeight_mul_Iplus_strip_le (a := a) (b := b) hR hz ht
      have h2 := charNormWeight_mul_Iminus_strip_le (a := a) (b := b) hR hz ht hzR
      have hlin : charNormWeight R a z t * duhamelDtOp a b (stripIndicator R) z t =
          2⁻¹ * (charNormWeight R a z t *
              ∫ s in (0 : ℝ)..t,
                stripIndicator R (z + t - s) s * charKernel a b (z + t - s) s) +
            2⁻¹ * (charNormWeight R a z t *
              ∫ s in (0 : ℝ)..t,
                stripIndicator R (z - t + s) s * charKernel a b (z - t + s) s) := by
        rw [duhamelDtOp_def]
        ring
      rw [hlin]
      calc
        2⁻¹ * (charNormWeight R a z t *
              ∫ s in (0 : ℝ)..t,
                stripIndicator R (z + t - s) s * charKernel a b (z + t - s) s) +
            2⁻¹ * (charNormWeight R a z t *
              ∫ s in (0 : ℝ)..t,
                stripIndicator R (z - t + s) s * charKernel a b (z - t + s) s)
          ≤ 2⁻¹ * Cp + 2⁻¹ * Cm :=
            add_le_add (mul_le_mul_of_nonneg_left h1 (by norm_num))
              (mul_le_mul_of_nonneg_left h2 (by norm_num))
        _ = 2⁻¹ * (Cp + Cm) := by ring
    rcases le_total 0 x with hx | hx
    · exact hsymm x hx ((le_abs_self x).trans hx_cone)
    · have hneg_x : 0 ≤ -x := neg_nonneg.mpr hx
      have hneg_xR : -x ≤ t + R := by rwa [abs_of_nonpos hx] at hx_cone
      have hdu_neg : duhamelDtOp a b (stripIndicator R) (-x) t =
          duhamelDtOp a b (stripIndicator R) x t := by
        simp only [duhamelDtOp_def]
        have hp : (∫ s in (0 : ℝ)..t,
            stripIndicator R (-x + t - s) s * charKernel a b (-x + t - s) s) =
            ∫ s in (0 : ℝ)..t,
              stripIndicator R (x - t + s) s * charKernel a b (x - t + s) s := by
          refine intervalIntegral.integral_congr fun s _ ↦ ?_
          have heq : -x + t - s = -(x - t + s) := by ring
          rw [heq, charKernel_neg_left]
          simp only [stripIndicator, abs_neg]
        have hm : (∫ s in (0 : ℝ)..t,
            stripIndicator R (-x - t + s) s * charKernel a b (-x - t + s) s) =
            ∫ s in (0 : ℝ)..t,
              stripIndicator R (x + t - s) s * charKernel a b (x + t - s) s := by
          refine intervalIntegral.integral_congr fun s _ ↦ ?_
          have heq : -x - t + s = -(x + t - s) := by ring
          rw [heq, charKernel_neg_left]
          simp only [stripIndicator, abs_neg]
        rw [hp, hm, add_comm]
      have h1 := hsymm (-x) hneg_x hneg_xR
      rwa [charNormWeight_neg_left, hdu_neg] at h1

/-- Uniform weighted `L^∞` bound on `L'_{a,b}(\chi_{\text{strip}})` independent of `T ≥ 0`. -/
theorem weightedNorm_duhamelDtOp_strip_indicator_le {a b R : ℝ} (hR : 1 ≤ R) :
    ∃ C₀ : ℝ, 0 < C₀ ∧
      ∀ {T : ℝ}, 0 ≤ T →
        weightedNorm R a T (duhamelDtOp a b (stripIndicator R)) ≤ C₀ := by
  obtain ⟨C₀, hC₀, hpt⟩ := charNormWeight_mul_duhamelDtOp_strip_indicator_le (a := a) (b := b) hR
  refine ⟨C₀, hC₀, fun {T} _ ↦ ?_⟩
  refine weightedNorm_le hC₀.le fun x t ht ↦ ?_
  have hw_nn : 0 ≤ charNormWeight R a x t := (charNormWeight_pos hR a x ht.1).le
  have hdu_nn : 0 ≤ duhamelDtOp a b (stripIndicator R) x t :=
    duhamelDtOp_nonneg ht.1 fun _ _ _ _ ↦ by unfold stripIndicator; split_ifs <;> norm_num
  rw [abs_of_nonneg (mul_nonneg hw_nn hdu_nn)]
  exact hpt ht.1

private lemma inv_charNormWeight_le_of_strip {a R T y s : ℝ}
    (hR : 1 ≤ R) (hT : 0 ≤ T) (hs : s ∈ Set.Icc 0 T) (hstrip : s - |y| ≤ R)
    (hyR : |y| ≤ s + R) :
    (charNormWeight R a y s)⁻¹ ≤
      max 1 (max (1 + Real.log 2) (2 ^ (-a))) * lifespanWeightD a R T := by
  have hnot : ¬ (R < s - |y|) := not_lt.mpr hstrip
  rcases lt_trichotomy a 0 with ha_neg | rfl | ha_pos
  · have hnot0 : ¬ (0 < a) := not_lt.mpr ha_neg.le
    have hne0 : a ≠ 0 := ha_neg.ne
    rw [charNormWeight_def, ite_eq_right hnot, ite_eq_right hnot0, ite_eq_right hne0,
      lifespanWeightD_of_neg ha_neg, ← Real.rpow_neg (by linarith [abs_nonneg y])]
    have h1 : (s + |y| + R) ^ (-a) ≤ (2 * (T + 2 * R)) ^ (-a) :=
      Real.rpow_le_rpow (by linarith [abs_nonneg y]) (by linarith [hs.2]) (by linarith)
    rw [Real.mul_rpow (by norm_num) (by linarith)] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right
      ((le_max_right _ _).trans (le_max_right _ _)) (Real.rpow_nonneg (by linarith) _))
  · rw [charNormWeight_def, ite_eq_right hnot]
    simp only [lt_irrefl, ↓reduceIte, inv_inv, lifespanWeightD_of_zero]
    have hD1 : 1 ≤ Real.log (T + 3 * R) := by
      simpa [lifespanWeightD_of_zero] using one_le_lifespanWeightD (a := 0) hR hT
    have hlog_pos : 0 < Real.log (T + 3 * R) := lt_of_lt_of_le zero_lt_one hD1
    have h1 : Real.log (s + |y| + 2 * R) ≤ Real.log (2 * (T + 3 * R)) :=
      Real.log_le_log (by linarith [abs_nonneg y]) (by linarith [hs.2])
    rw [Real.log_mul (by norm_num) (by linarith)] at h1
    calc
      Real.log (s + |y| + 2 * R)
        ≤ Real.log 2 + Real.log (T + 3 * R) := h1
      _ ≤ Real.log 2 * Real.log (T + 3 * R) + 1 * Real.log (T + 3 * R) :=
          add_le_add
            (le_mul_of_one_le_right (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)) hD1)
            (one_mul _).symm.le
      _ = (1 + Real.log 2) * Real.log (T + 3 * R) := by ring
      _ ≤ max 1 (max (1 + Real.log 2) (2 ^ (-(0 : ℝ)))) * Real.log (T + 3 * R) :=
          mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) hlog_pos.le
  · rw [charNormWeight_def, ite_eq_right hnot, ite_eq_left ha_pos, lifespanWeightD_of_pos ha_pos,
      inv_one, mul_one]
    exact le_max_left _ _

/-- **Lemma 3.2** (`lem:apriori2` in `arXiv:2211.12295`): mixed linear-nonlinear weighted `L^∞`
estimate `‖L'_{a,b}(|U⁰|^{p-j} |U|^j)‖ ≤ C M₀^{p-j} (D_a(T) ‖U‖)^j` for `j ∈ {0, 1}` when
`U⁰` is supported in the strip `(t - R)_+ ≤ |x| ≤ t + R` and bounded by `M₀`. -/
theorem weightedNorm_duhamelDtOp_mixed_le {p a b R : ℝ} (hp : 1 < p) (hR : 1 ≤ R) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {T M0 : ℝ}, 0 ≤ T → 0 ≤ M0 →
        ∀ {U0 U : ℝ → ℝ → ℝ},
          ContinuousOn (Function.uncurry U0) (Set.univ ×ˢ Set.Icc 0 T) →
          (∀ x : ℝ, ∀ t ∈ Set.Icc 0 T, ¬ (max 0 (t - R) ≤ |x| ∧ |x| ≤ t + R) → U0 x t = 0) →
          (∀ x : ℝ, ∀ t ∈ Set.Icc 0 T, |U0 x t| ≤ M0) →
          ContinuousOn (Function.uncurry U) (Set.univ ×ˢ Set.Icc 0 T) →
          (∀ x : ℝ, ∀ t ∈ Set.Icc 0 T, t + R < |x| → U x t = 0) →
          ∀ j : ℕ, j ≤ 1 →
            weightedNorm R a T
                (duhamelDtOp a b (fun y s ↦ |U0 y s| ^ (p - (j : ℝ)) * |U y s| ^ (j : ℝ))) ≤
              C * M0 ^ (p - (j : ℝ)) * (lifespanWeightD a R T * weightedNorm R a T U) ^ j := by
  obtain ⟨C₀, hC₀, hpt_strip⟩ :=
    charNormWeight_mul_duhamelDtOp_strip_indicator_le (a := a) (b := b) hR
  let CD : ℝ := max 1 (max (1 + Real.log 2) (2 ^ (-a)))
  have hCD : 1 ≤ CD := le_max_left _ _
  refine ⟨C₀ * CD, by positivity,
    fun {T M0} hT hM0 {U0 U} hU0_cont hU0_supp hU0_le hU_cont hU_supp j hj ↦ ?_⟩
  have hbdd_U := bddAbove_weightedNorm_set (a := a) hR hT hU_cont hU_supp
  have hpj_pos : 0 < p - (j : ℝ) := by
    have hj_le : (j : ℝ) ≤ 1 := by exact_mod_cast hj
    linarith
  have hD_nn : 0 ≤ lifespanWeightD a R T := (lifespanWeightD_pos (a := a) hR hT).le
  have hU_nn : 0 ≤ weightedNorm R a T U := weightedNorm_nonneg R a T U
  let B : ℝ := M0 ^ (p - (j : ℝ)) * (CD * lifespanWeightD a R T * weightedNorm R a T U) ^ j
  have hB_nn : 0 ≤ B := by positivity
  have hpt_source : ∀ y : ℝ, ∀ s ∈ Set.Icc 0 T,
      |U0 y s| ^ (p - (j : ℝ)) * |U y s| ^ (j : ℝ) ≤ B * stripIndicator R y s := by
    intro y s hs
    by_cases hmem : max 0 (s - R) ≤ |y| ∧ |y| ≤ s + R
    · have hind : stripIndicator R y s = 1 := by simp [stripIndicator, hmem]
      rw [hind, mul_one]
      have h1 : |U0 y s| ^ (p - (j : ℝ)) ≤ M0 ^ (p - (j : ℝ)) :=
        Real.rpow_le_rpow (abs_nonneg _) (hU0_le y s hs) hpj_pos.le
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hj with rfl | rfl
      · simp only [Nat.cast_zero, sub_zero, Real.rpow_zero, pow_zero, mul_one, B] at h1 ⊢
        exact h1
      · simp only [Nat.cast_one, Real.rpow_one, pow_one, B] at h1 ⊢
        have hstrip_y : s - |y| ≤ R := by linarith [hmem.1, le_max_right (0 : ℝ) (s - R)]
        have hU_le := abs_le_inv_charNormWeight_mul_weightedNorm hR hbdd_U y hs
        have hinv := inv_charNormWeight_le_of_strip (a := a) hR hT hs hstrip_y hmem.2
        have h2 : |U y s| ≤ CD * lifespanWeightD a R T * weightedNorm R a T U :=
          hU_le.trans (mul_le_mul_of_nonneg_right hinv hU_nn)
        exact mul_le_mul h1 h2 (abs_nonneg _) (Real.rpow_nonneg hM0 _)
    · rw [stripIndicator, ite_eq_right hmem, mul_zero, hU0_supp y s hs hmem, abs_zero,
        Real.zero_rpow hpj_pos.ne', zero_mul]
  have hv_cont : ContinuousOn
      (Function.uncurry fun y s ↦ |U0 y s| ^ (p - (j : ℝ)) * |U y s| ^ (j : ℝ))
      (Set.univ ×ˢ Set.Icc 0 T) := by
    have h1 : ContinuousOn (Function.uncurry fun y s ↦ |U0 y s| ^ (p - (j : ℝ)))
        (Set.univ ×ˢ Set.Icc 0 T) :=
      (continuous_abs.rpow_const (fun _ ↦ Or.inr hpj_pos.le)).continuousOn.comp
        hU0_cont (fun _ _ ↦ Set.mem_univ _)
    have h2 : ContinuousOn (Function.uncurry fun y s ↦ |U y s| ^ (j : ℝ))
        (Set.univ ×ˢ Set.Icc 0 T) :=
      (continuous_abs.rpow_const (fun _ ↦ Or.inr (Nat.cast_nonneg j))).continuousOn.comp
        hU_cont (fun _ _ ↦ Set.mem_univ _)
    exact h1.mul h2
  have hk_cont : Continuous (Function.uncurry (charKernel a b)) :=
    (contDiff_charKernel a b (n := 0)).continuous
  have hprod_cont : ContinuousOn
      (fun q : ℝ × ℝ ↦ (|U0 q.1 q.2| ^ (p - (j : ℝ)) * |U q.1 q.2| ^ (j : ℝ)) *
        charKernel a b q.1 q.2)
      (Set.univ ×ˢ Set.Icc 0 T) :=
    hv_cont.mul hk_cont.continuousOn
  have hrhs_nn : 0 ≤ C₀ * CD * M0 ^ (p - (j : ℝ)) *
      (lifespanWeightD a R T * weightedNorm R a T U) ^ j := by positivity
  refine weightedNorm_le hrhs_nn fun x t ht ↦ ?_
  have hw_nn : 0 ≤ charNormWeight R a x t := (charNormWeight_pos hR a x ht.1).le
  have hdu_nn : 0 ≤ duhamelDtOp a b
      (fun y s ↦ |U0 y s| ^ (p - (j : ℝ)) * |U y s| ^ (j : ℝ)) x t :=
    duhamelDtOp_nonneg ht.1 fun _ _ _ _ ↦ by positivity
  rw [abs_of_nonneg (mul_nonneg hw_nn hdu_nn)]
  have hmaps_p : Set.MapsTo (fun s ↦ (x + t - s, s)) (Set.Icc 0 t) (Set.univ ×ˢ Set.Icc 0 T) :=
    fun _ hs ↦ ⟨Set.mem_univ _, ⟨hs.1, hs.2.trans ht.2⟩⟩
  have hmaps_m : Set.MapsTo (fun s ↦ (x - t + s, s)) (Set.Icc 0 t) (Set.univ ×ˢ Set.Icc 0 T) :=
    fun _ hs ↦ ⟨Set.mem_univ _, ⟨hs.1, hs.2.trans ht.2⟩⟩
  have hint_lhs_p : IntervalIntegrable
      (fun s ↦ (|U0 (x + t - s) s| ^ (p - (j : ℝ)) * |U (x + t - s) s| ^ (j : ℝ)) *
        charKernel a b (x + t - s) s) volume 0 t :=
    (hprod_cont.comp ((continuous_const.sub continuous_id).prodMk continuous_id).continuousOn
      hmaps_p).intervalIntegrable_of_Icc ht.1
  have hint_lhs_m : IntervalIntegrable
      (fun s ↦ (|U0 (x - t + s) s| ^ (p - (j : ℝ)) * |U (x - t + s) s| ^ (j : ℝ)) *
        charKernel a b (x - t + s) s) volume 0 t :=
    (hprod_cont.comp ((continuous_const.add continuous_id).prodMk continuous_id).continuousOn
      hmaps_m).intervalIntegrable_of_Icc ht.1
  have hint_rhs_p : IntervalIntegrable
      (fun s ↦ (B * stripIndicator R (x + t - s) s) * charKernel a b (x + t - s) s) volume 0 t :=
    ((intervalIntegrable_stripIndicator_rays (R := R) (a := a) (b := b)
      (x := x) (t := t) ht.1).1.const_mul B).congr (fun s _ ↦ by ring)
  have hint_rhs_m : IntervalIntegrable
      (fun s ↦ (B * stripIndicator R (x - t + s) s) * charKernel a b (x - t + s) s) volume 0 t :=
    ((intervalIntegrable_stripIndicator_rays (R := R) (a := a) (b := b)
      (x := x) (t := t) ht.1).2.const_mul B).congr (fun s _ ↦ by ring)
  have hdu_le : duhamelDtOp a b
      (fun y s ↦ |U0 y s| ^ (p - (j : ℝ)) * |U y s| ^ (j : ℝ)) x t ≤
      B * duhamelDtOp a b (stripIndicator R) x t := by
    rw [duhamelDtOp_def, duhamelDtOp_def, ← duhamelDtOp_def, ← duhamelDtOp_smul]
    simp only [duhamelDtOp_def, Pi.smul_apply, smul_eq_mul]
    refine add_le_add
      (mul_le_mul_of_nonneg_left
        (intervalIntegral.integral_mono_on ht.1 hint_lhs_p hint_rhs_p fun s hs ↦
          mul_le_mul_of_nonneg_right (hpt_source _ s ⟨hs.1, hs.2.trans ht.2⟩)
            (charKernel_nonneg a b _ s))
        (by norm_num))
      (mul_le_mul_of_nonneg_left
        (intervalIntegral.integral_mono_on ht.1 hint_lhs_m hint_rhs_m fun s hs ↦
          mul_le_mul_of_nonneg_right (hpt_source _ s ⟨hs.1, hs.2.trans ht.2⟩)
            (charKernel_nonneg a b _ s))
        (by norm_num))
  have hCD_pow : CD ^ j ≤ CD := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hj with rfl | rfl
    · simpa using hCD
    · simp
  have hB_eq : B = CD ^ j * (M0 ^ (p - (j : ℝ)) *
      (lifespanWeightD a R T * weightedNorm R a T U) ^ j) := by
    dsimp [B]
    rw [mul_pow]
    ring
  calc
    charNormWeight R a x t *
        duhamelDtOp a b (fun y s ↦ |U0 y s| ^ (p - (j : ℝ)) * |U y s| ^ (j : ℝ)) x t
      ≤ charNormWeight R a x t * (B * duhamelDtOp a b (stripIndicator R) x t) :=
        mul_le_mul_of_nonneg_left hdu_le hw_nn
    _ = B * (charNormWeight R a x t * duhamelDtOp a b (stripIndicator R) x t) := by ring
    _ ≤ B * C₀ := mul_le_mul_of_nonneg_left (hpt_strip ht.1) hB_nn
    _ = C₀ * CD ^ j * M0 ^ (p - (j : ℝ)) *
          (lifespanWeightD a R T * weightedNorm R a T U) ^ j := by
        rw [hB_eq]; ring
    _ ≤ C₀ * CD * M0 ^ (p - (j : ℝ)) *
          (lifespanWeightD a R T * weightedNorm R a T U) ^ j := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hCD_pow hC₀.le)
          (Real.rpow_nonneg hM0 _)

/-- Specialization of **Lemma 3.2** (`lem:apriori2` in `arXiv:2211.12295`) to the free-wave time
derivative `U⁰ = freeWaveDt f g` for compactly supported initial data `(f, g)` with
`tsupport f, tsupport g ⊆ [-R, R]`. -/
theorem weightedNorm_duhamelDtOp_freeWave_mixed_le {p a b R : ℝ} (hp : 1 < p) (hR : 1 ≤ R) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {T Mf Mg : ℝ}, 0 ≤ T → 0 ≤ Mf → 0 ≤ Mg →
        ∀ {f g : ℝ → ℝ},
          ContDiff ℝ 1 f → Continuous g →
          tsupport f ⊆ Set.Icc (-R) R → tsupport g ⊆ Set.Icc (-R) R →
          (∀ z : ℝ, |deriv f z| ≤ Mf) → (∀ z : ℝ, |g z| ≤ Mg) →
          ∀ {U : ℝ → ℝ → ℝ},
            ContinuousOn (Function.uncurry U) (Set.univ ×ˢ Set.Icc 0 T) →
            (∀ x : ℝ, ∀ t ∈ Set.Icc 0 T, t + R < |x| → U x t = 0) →
            ∀ j : ℕ, j ≤ 1 →
              weightedNorm R a T
                  (duhamelDtOp a b
                    (fun y s ↦
                      |freeWaveDt f g y s| ^ (p - (j : ℝ)) * |U y s| ^ (j : ℝ))) ≤
                C * (Mf + Mg) ^ (p - (j : ℝ)) *
                  (lifespanWeightD a R T * weightedNorm R a T U) ^ j := by
  obtain ⟨C, hC, hmixed⟩ := weightedNorm_duhamelDtOp_mixed_le (a := a) (b := b) hp hR
  refine ⟨C, hC, fun {T Mf Mg} hT hMf hMg {f g} hf hg hf_supp hg_supp
    hMf_le hMg_le {U} hU_cont hU_supp j hj ↦ ?_⟩
  have hU0_cont : ContinuousOn (Function.uncurry (freeWaveDt f g)) (Set.univ ×ˢ Set.Icc 0 T) := by
    have hf1 : Continuous (deriv f) := hf.continuous_deriv_one
    have hcont : Continuous (Function.uncurry (freeWaveDt f g)) := by
      change Continuous fun q : ℝ × ℝ ↦
        2⁻¹ * (deriv f (q.1 + q.2) - deriv f (q.1 - q.2) + g (q.1 + q.2) + g (q.1 - q.2))
      exact continuous_const.mul
        ((((hf1.comp (continuous_fst.add continuous_snd)).sub
          (hf1.comp (continuous_fst.sub continuous_snd))).add
          (hg.comp (continuous_fst.add continuous_snd))).add
          (hg.comp (continuous_fst.sub continuous_snd)))
    exact hcont.continuousOn
  have hU0_supp : ∀ x : ℝ, ∀ t ∈ Set.Icc 0 T,
      ¬ (max 0 (t - R) ≤ |x| ∧ |x| ≤ t + R) → freeWaveDt f g x t = 0 :=
    fun x t ht hx ↦ freeWaveDt_eq_zero_of_notMem_strip hf_supp hg_supp ht.1 hx
  have hU0_le : ∀ x : ℝ, ∀ t ∈ Set.Icc 0 T, |freeWaveDt f g x t| ≤ Mf + Mg := by
    intro x t _
    rw [freeWaveDt_def, abs_mul, abs_of_nonneg (by norm_num)]
    have h1 := abs_add_le (deriv f (x + t) - deriv f (x - t) + g (x + t)) (g (x - t))
    have h2 := abs_add_le (deriv f (x + t) - deriv f (x - t)) (g (x + t))
    have h3 := abs_sub (deriv f (x + t)) (deriv f (x - t))
    linarith [hMf_le (x + t), hMf_le (x - t), hMg_le (x + t), hMg_le (x - t)]
  exact hmixed hT (add_nonneg hMf hMg) hU0_cont hU0_supp hU0_le hU_cont hU_supp j hj

/-- Mixed linear-nonlinear weighted `L^∞` estimate for `|U⁰| |U|^{p-1}` when `U⁰` is
supported in the strip `(t - R)_+ ≤ |x| ≤ t + R` and bounded by `M₀` (`1 < p`). -/
theorem weightedNorm_duhamelDtOp_strip_mul_rpow_le {p a b R : ℝ} (hp : 1 < p) (hR : 1 ≤ R) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {T M0 : ℝ}, 0 ≤ T → 0 ≤ M0 →
        ∀ {U0 U : ℝ → ℝ → ℝ},
          ContinuousOn (Function.uncurry U0) (Set.univ ×ˢ Set.Icc 0 T) →
          (∀ x : ℝ, ∀ t ∈ Set.Icc 0 T, ¬ (max 0 (t - R) ≤ |x| ∧ |x| ≤ t + R) → U0 x t = 0) →
          (∀ x : ℝ, ∀ t ∈ Set.Icc 0 T, |U0 x t| ≤ M0) →
          ContinuousOn (Function.uncurry U) (Set.univ ×ˢ Set.Icc 0 T) →
          (∀ x : ℝ, ∀ t ∈ Set.Icc 0 T, t + R < |x| → U x t = 0) →
          weightedNorm R a T (duhamelDtOp a b (fun y s ↦ |U0 y s| * |U y s| ^ (p - 1))) ≤
            C * M0 * (lifespanWeightD a R T * weightedNorm R a T U) ^ (p - 1) := by
  obtain ⟨C₀, hC₀, hpt_strip⟩ :=
    charNormWeight_mul_duhamelDtOp_strip_indicator_le (a := a) (b := b) hR
  let CD : ℝ := max 1 (max (1 + Real.log 2) (2 ^ (-a)))
  refine ⟨C₀ * CD ^ (p - 1), by positivity,
    fun {T M0} hT hM0 {U0 U} hc0 hs0 hb0 hc hs ↦ ?_⟩
  have hbdd := bddAbove_weightedNorm_set (a := a) hR hT hc hs
  have hD_nn := (lifespanWeightD_pos (a := a) hR hT).le; have hU_nn := weightedNorm_nonneg R a T U
  let B : ℝ := M0 * (CD * lifespanWeightD a R T * weightedNorm R a T U) ^ (p - 1)
  have hpt y s (hst : s ∈ Set.Icc 0 T) :
      |U0 y s| * |U y s| ^ (p - 1) ≤ B * stripIndicator R y s := by
    by_cases hm : max 0 (s - R) ≤ |y| ∧ |y| ≤ s + R
    · rw [stripIndicator_def, ite_eq_left hm, mul_one]
      refine mul_le_mul (hb0 y s hst) (Real.rpow_le_rpow (abs_nonneg _) ?_ (by linarith))
        (by positivity) hM0
      exact (abs_le_inv_charNormWeight_mul_weightedNorm hR hbdd y hst).trans
        (mul_le_mul_of_nonneg_right (inv_charNormWeight_le_of_strip hR hT hst
          (by linarith [hm.1, le_max_right (0 : ℝ) (s - R)]) hm.2) hU_nn)
    · rw [stripIndicator_def, ite_eq_right hm, mul_zero, hs0 y s hst hm, abs_zero, zero_mul]
  have hpc := (hc0.abs.mul (hc.abs.rpow_const (p := p - 1) fun _ _ ↦ Or.inr (by linarith))).mul
    ((contDiff_charKernel a b (n := 0)).continuous.continuousOn.mono (Set.subset_univ _))
  refine weightedNorm_le (by positivity) fun x t ht ↦ ?_
  have hw_nn := (charNormWeight_pos hR a x ht.1).le
  rw [abs_of_nonneg (mul_nonneg hw_nn (duhamelDtOp_nonneg ht.1 fun _ _ _ _ ↦ by positivity))]
  have hmono (g : ℝ → ℝ) (hg : Continuous g) (hr : IntervalIntegrable
      (fun s ↦ stripIndicator R (g s) s * charKernel a b (g s) s) volume 0 t) :
      ∫ s in (0 : ℝ)..t, (|U0 (g s) s| * |U (g s) s| ^ (p - 1)) * charKernel a b (g s) s ≤
        B * ∫ s in (0 : ℝ)..t, stripIndicator R (g s) s * charKernel a b (g s) s := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on ht.1
      ((hpc.comp (hg.prodMk continuous_id).continuousOn fun _ (h : _ ∈ Set.Icc 0 t) ↦
        ⟨Set.mem_univ _, h.1, h.2.trans ht.2⟩).intervalIntegrable_of_Icc ht.1)
      (hr.const_mul B) fun s h ↦ (mul_le_mul_of_nonneg_right (hpt _ s ⟨h.1, h.2.trans ht.2⟩)
        (charKernel_nonneg a b _ s)).trans_eq (mul_assoc _ _ _)
  have hr := intervalIntegrable_stripIndicator_rays (R := R) (a := a) (b := b) (x := x) ht.1
  have hdu : duhamelDtOp a b (fun y s ↦ |U0 y s| * |U y s| ^ (p - 1)) x t ≤
      B * duhamelDtOp a b (stripIndicator R) x t := by
    simp only [duhamelDtOp_def]
    exact (add_le_add (mul_le_mul_of_nonneg_left (hmono _ (by fun_prop) hr.1) (by norm_num))
      (mul_le_mul_of_nonneg_left (hmono _ (by fun_prop) hr.2) (by norm_num))).trans_eq (by ring)
  refine ((mul_le_mul_of_nonneg_left hdu hw_nn).trans_eq (by ring)).trans
    ((mul_le_mul_of_nonneg_left (a := B) (hpt_strip ht.1) (by positivity)).trans_eq ?_)
  dsimp [B]; rw [mul_assoc CD, Real.mul_rpow (by positivity) (mul_nonneg hD_nn hU_nn)]; ring

end

end Papers.arxiv_2211_12295

end
