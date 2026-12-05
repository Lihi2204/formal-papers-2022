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

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import Papers.arxiv_2211_12295.Defs
public import Papers.arxiv_2211_12295.Calculus
public import Papers.arxiv_2211_12295.AprioriEstimates

/-!
# Bilinear Weighted Estimates and Uniform Convergence for Picard Iteration (`arXiv:2211.12295v2`)

This module proves the bilinear weighted `L^∞` estimate for `|U|^{p-1}|W|` under `L'_{a,b}`,
scalar power-difference bounds for `|u + v|^p - |w + v|^p` (`1 < p`), and continuity of `L'_{a,b}`
under uniform convergence on `ℝ × [0, T]`.

## Main results

* `Papers.arxiv_2211_12295.weightedNorm_duhamelDtOp_rpow_mul_le`
* `Papers.arxiv_2211_12295.abs_add_rpow_le`
* `Papers.arxiv_2211_12295.abs_rpow_sub_rpow_le`
* `Papers.arxiv_2211_12295.abs_add_rpow_sub_rpow_le`
* `Papers.arxiv_2211_12295.tendsto_duhamelDtOp_of_tendstoUniformlyOn`

## Source correspondence

* Shunsuke Kitamura, "Semilinear wave equations of derivative type with characteristic weights
  in one space dimension", `arXiv:2211.12295v2`, Section 3 (eqs. `(3.1)`–`(3.12)`).

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2211_12295

open Filter Function MeasureTheory Set Topology intervalIntegral

/-! ### 1. Bilinear weighted estimate and scalar difference bounds -/

section BilinearEstimates

private lemma intervalIntegrable_Iplus_rpow {R a b p x t : ℝ} (hp : 0 < p) (hR : 1 ≤ R)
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

private lemma intervalIntegrable_Iminus_rpow {R a b p x t : ℝ} (hp : 0 < p) (hR : 1 ≤ R)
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
  exact intervalIntegrable_Iplus_rpow hp hR ht

/-- Weighted `L^∞` estimate for bilinear products `|U|^{p-1} |W|` under `L'_{a,b}`:
`‖L'_{a,b}(|U|^{p-1} |W|)‖ ≤ C E_{a,b}(T) ‖U‖^{p-1} ‖W‖`. -/
theorem weightedNorm_duhamelDtOp_rpow_mul_le {p a b R : ℝ} (hp : 1 < p) (hR : 1 ≤ R) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {T : ℝ}, 0 ≤ T →
        ∀ {U W : ℝ → ℝ → ℝ},
          ContinuousOn (Function.uncurry U) (Set.univ ×ˢ Set.Icc 0 T) →
          (∀ x : ℝ, ∀ t ∈ Set.Icc 0 T, t + R < |x| → U x t = 0) →
          ContinuousOn (Function.uncurry W) (Set.univ ×ˢ Set.Icc 0 T) →
          (∀ x : ℝ, ∀ t ∈ Set.Icc 0 T, t + R < |x| → W x t = 0) →
          weightedNorm R a T (duhamelDtOp a b (fun y s ↦ |U y s| ^ (p - 1) * |W y s|)) ≤
            C * lifespanWeightE p a b R T *
              (weightedNorm R a T U) ^ (p - 1) * weightedNorm R a T W := by
  obtain ⟨Ck, hCk, hk⟩ := charNormWeight_mul_Iplus_add_Iminus_le (a := a) (b := b) hp hR
  refine ⟨2⁻¹ * Ck, by positivity, fun {T} hT {U W} hU_cont hU_supp hW_cont hW_supp ↦ ?_⟩
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := by linarith
  have hbdd_U := bddAbove_weightedNorm_set (a := a) hR hT hU_cont hU_supp
  have hbdd_W := bddAbove_weightedNorm_set (a := a) hR hT hW_cont hW_supp
  have hU_nn : 0 ≤ weightedNorm R a T U := weightedNorm_nonneg R a T U
  have hW_nn : 0 ≤ weightedNorm R a T W := weightedNorm_nonneg R a T W
  have hE_nn : 0 ≤ lifespanWeightE p a b R T := (lifespanWeightE_pos hp hR hT).le
  refine weightedNorm_le (by positivity) fun x t ht ↦ ?_
  have hw_pos : 0 < charNormWeight R a x t := charNormWeight_pos hR a x ht.1
  have hdu_nn : 0 ≤ duhamelDtOp a b (fun y s ↦ |U y s| ^ (p - 1) * |W y s|) x t :=
    duhamelDtOp_nonneg ht.1 fun _ _ _ _ ↦ by positivity
  rw [abs_mul, abs_of_pos hw_pos, abs_of_nonneg hdu_nn, duhamelDtOp_def]
  have hUp_cont : ContinuousOn (Function.uncurry fun y s ↦ |U y s| ^ (p - 1) * |W y s|)
      (Set.univ ×ˢ Set.Icc 0 T) :=
    ((continuous_abs.rpow_const (fun _ ↦ Or.inr hp1.le)).continuousOn.comp
      hU_cont (fun _ _ ↦ Set.mem_univ _)).mul
      (continuous_abs.continuousOn.comp hW_cont (fun _ _ ↦ Set.mem_univ _))
  have hk_cont : Continuous (Function.uncurry (charKernel a b)) :=
    (contDiff_charKernel a b (n := 0)).continuous
  have hprod_cont : ContinuousOn
      (fun q : ℝ × ℝ ↦ (|U q.1 q.2| ^ (p - 1) * |W q.1 q.2|) * charKernel a b q.1 q.2)
      (Set.univ ×ˢ Set.Icc 0 T) :=
    hUp_cont.mul hk_cont.continuousOn
  have hmaps_p : Set.MapsTo (fun s ↦ (x + t - s, s)) (Set.Icc 0 t) (Set.univ ×ˢ Set.Icc 0 T) :=
    fun _ hs ↦ ⟨Set.mem_univ _, ⟨hs.1, hs.2.trans ht.2⟩⟩
  have hmaps_m : Set.MapsTo (fun s ↦ (x - t + s, s)) (Set.Icc 0 t) (Set.univ ×ˢ Set.Icc 0 T) :=
    fun _ hs ↦ ⟨Set.mem_univ _, ⟨hs.1, hs.2.trans ht.2⟩⟩
  have hint_lhs_p : IntervalIntegrable
      (fun s ↦ (|U (x + t - s) s| ^ (p - 1) * |W (x + t - s) s|) *
        charKernel a b (x + t - s) s) volume 0 t :=
    (hprod_cont.comp ((continuous_const.sub continuous_id).prodMk continuous_id).continuousOn
      hmaps_p).intervalIntegrable_of_Icc ht.1
  have hint_lhs_m : IntervalIntegrable
      (fun s ↦ (|U (x - t + s) s| ^ (p - 1) * |W (x - t + s) s|) *
        charKernel a b (x - t + s) s) volume 0 t :=
    (hprod_cont.comp ((continuous_const.add continuous_id).prodMk continuous_id).continuousOn
      hmaps_m).intervalIntegrable_of_Icc ht.1
  set M : ℝ := (weightedNorm R a T U) ^ (p - 1) * weightedNorm R a T W
  have hM_nn : 0 ≤ M := by positivity
  have hint_Ip := (intervalIntegrable_Iplus_rpow (R := R) (a := a) (b := b) (p := p)
    (x := x) (t := t) hp0 hR ht.1).mul_const M
  have hint_Im := (intervalIntegrable_Iminus_rpow (R := R) (a := a) (b := b) (p := p)
    (x := x) (t := t) hp0 hR ht.1).mul_const M
  have hpt : ∀ y s, s ∈ Set.Icc 0 t →
      (|U y s| ^ (p - 1) * |W y s|) * charKernel a b y s ≤
        ((if |y| ≤ s + R then (charNormWeight R a y s) ^ (-p) else 0) *
          charKernel a b y s) * M := by
    intro y s hs
    have hsT : s ∈ Set.Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
    have hK_nn : 0 ≤ charKernel a b y s := charKernel_nonneg a b y s
    by_cases hy : |y| ≤ s + R
    · rw [ite_eq_left hy]
      have hU_le := abs_le_inv_charNormWeight_mul_weightedNorm hR hbdd_U y hsT
      have hW_le := abs_le_inv_charNormWeight_mul_weightedNorm hR hbdd_W y hsT
      have hw_s_pos : 0 < charNormWeight R a y s := charNormWeight_pos hR a y hs.1
      have hw_s_nn : 0 ≤ (charNormWeight R a y s)⁻¹ := inv_nonneg.mpr hw_s_pos.le
      have hUp_le : |U y s| ^ (p - 1) ≤
          (charNormWeight R a y s) ^ (-(p - 1)) * (weightedNorm R a T U) ^ (p - 1) := by
        calc
          |U y s| ^ (p - 1) ≤ ((charNormWeight R a y s)⁻¹ * weightedNorm R a T U) ^ (p - 1) :=
            Real.rpow_le_rpow (abs_nonneg _) hU_le hp1.le
          _ = (charNormWeight R a y s)⁻¹ ^ (p - 1) * (weightedNorm R a T U) ^ (p - 1) :=
            Real.mul_rpow hw_s_nn hU_nn
          _ = (charNormWeight R a y s) ^ (-(p - 1)) * (weightedNorm R a T U) ^ (p - 1) := by
            rw [Real.inv_rpow hw_s_pos.le, Real.rpow_neg hw_s_pos.le]
      have hprod_le : |U y s| ^ (p - 1) * |W y s| ≤ (charNormWeight R a y s) ^ (-p) * M := by
        calc
          |U y s| ^ (p - 1) * |W y s|
            ≤ ((charNormWeight R a y s) ^ (-(p - 1)) * (weightedNorm R a T U) ^ (p - 1)) *
                ((charNormWeight R a y s)⁻¹ * weightedNorm R a T W) :=
              mul_le_mul hUp_le hW_le (abs_nonneg _) (by positivity)
          _ = ((charNormWeight R a y s) ^ (-(p - 1)) *
                (charNormWeight R a y s) ^ (-1 : ℝ)) * M := by
              rw [Real.rpow_neg_one]; dsimp [M]; ring
          _ = (charNormWeight R a y s) ^ (-p) * M := by
              rw [← Real.rpow_add hw_s_pos]
              have hexp : -(p - 1) + (-1 : ℝ) = -p := by ring
              rw [hexp]
      calc
        (|U y s| ^ (p - 1) * |W y s|) * charKernel a b y s
          ≤ ((charNormWeight R a y s) ^ (-p) * M) * charKernel a b y s :=
            mul_le_mul_of_nonneg_right hprod_le hK_nn
        _ = ((charNormWeight R a y s) ^ (-p) * charKernel a b y s) * M := by ring
    · rw [ite_eq_right hy, zero_mul, zero_mul]
      have hW0 : W y s = 0 := hW_supp y s hsT (lt_of_not_ge hy)
      rw [hW0, abs_zero, mul_zero, zero_mul]
  have hp_int :
      ∫ s in (0 : ℝ)..t, (|U (x + t - s) s| ^ (p - 1) * |W (x + t - s) s|) *
        charKernel a b (x + t - s) s ≤
        (∫ s in (0 : ℝ)..t,
          (if |x + t - s| ≤ s + R then (charNormWeight R a (x + t - s) s) ^ (-p) else 0) *
            charKernel a b (x + t - s) s) * M := by
    rw [← intervalIntegral.integral_mul_const]
    exact intervalIntegral.integral_mono_on ht.1 hint_lhs_p hint_Ip fun s hs ↦ hpt _ s hs
  have hm_int :
      ∫ s in (0 : ℝ)..t, (|U (x - t + s) s| ^ (p - 1) * |W (x - t + s) s|) *
        charKernel a b (x - t + s) s ≤
        (∫ s in (0 : ℝ)..t,
          (if |x - t + s| ≤ s + R then (charNormWeight R a (x - t + s) s) ^ (-p) else 0) *
            charKernel a b (x - t + s) s) * M := by
    rw [← intervalIntegral.integral_mul_const]
    exact intervalIntegral.integral_mono_on ht.1 hint_lhs_m hint_Im fun s hs ↦ hpt _ s hs
  by_cases hxR : |x| ≤ t + R
  · have hsum :
        (2⁻¹ * ∫ s in (0 : ℝ)..t,
            (|U (x + t - s) s| ^ (p - 1) * |W (x + t - s) s|) * charKernel a b (x + t - s) s) +
          2⁻¹ * ∫ s in (0 : ℝ)..t,
            (|U (x - t + s) s| ^ (p - 1) * |W (x - t + s) s|) * charKernel a b (x - t + s) s ≤
          2⁻¹ * ((∫ s in (0 : ℝ)..t,
              (if |x + t - s| ≤ s + R then (charNormWeight R a (x + t - s) s) ^ (-p) else 0) *
                charKernel a b (x + t - s) s) +
            ∫ s in (0 : ℝ)..t,
              (if |x - t + s| ≤ s + R then (charNormWeight R a (x - t + s) s) ^ (-p) else 0) *
                charKernel a b (x - t + s) s) * M := by
      have h1 := add_le_add (mul_le_mul_of_nonneg_left hp_int (by norm_num : (0 : ℝ) ≤ 2⁻¹))
        (mul_le_mul_of_nonneg_left hm_int (by norm_num : (0 : ℝ) ≤ 2⁻¹))
      linarith
    calc
      charNormWeight R a x t *
          ((2⁻¹ * ∫ s in (0 : ℝ)..t,
              (|U (x + t - s) s| ^ (p - 1) * |W (x + t - s) s|) * charKernel a b (x + t - s) s) +
            2⁻¹ * ∫ s in (0 : ℝ)..t,
              (|U (x - t + s) s| ^ (p - 1) * |W (x - t + s) s|) * charKernel a b (x - t + s) s)
        ≤ charNormWeight R a x t *
            (2⁻¹ * ((∫ s in (0 : ℝ)..t,
                (if |x + t - s| ≤ s + R then (charNormWeight R a (x + t - s) s) ^ (-p) else 0) *
                  charKernel a b (x + t - s) s) +
              ∫ s in (0 : ℝ)..t,
                (if |x - t + s| ≤ s + R then (charNormWeight R a (x - t + s) s) ^ (-p) else 0) *
                  charKernel a b (x - t + s) s) * M) :=
          mul_le_mul_of_nonneg_left hsum hw_pos.le
      _ = 2⁻¹ * (charNormWeight R a x t *
            ((∫ s in (0 : ℝ)..t,
                (if |x + t - s| ≤ s + R then (charNormWeight R a (x + t - s) s) ^ (-p) else 0) *
                  charKernel a b (x + t - s) s) +
              ∫ s in (0 : ℝ)..t,
                (if |x - t + s| ≤ s + R then (charNormWeight R a (x - t + s) s) ^ (-p) else 0) *
                  charKernel a b (x - t + s) s)) * M := by ring
      _ ≤ 2⁻¹ * (Ck * lifespanWeightE p a b R T) * M :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hk hT ht.1 ht.2 hxR) (by norm_num)) hM_nn
      _ = 2⁻¹ * Ck * lifespanWeightE p a b R T *
            (weightedNorm R a T U) ^ (p - 1) * weightedNorm R a T W := by
          dsimp [M]; ring
  · push Not at hxR
    have hW_ray : ∀ y : ℝ, ∀ s ∈ Set.Icc 0 t, s + R < |y| →
        |U y s| ^ (p - 1) * |W y s| = 0 := by
      intro y s hs hy
      rw [hW_supp y s ⟨hs.1, hs.2.trans ht.2⟩ hy, abs_zero, mul_zero]
    have hdu0 :
        (2⁻¹ * ∫ s in (0 : ℝ)..t,
            (|U (x + t - s) s| ^ (p - 1) * |W (x + t - s) s|) * charKernel a b (x + t - s) s) +
          2⁻¹ * ∫ s in (0 : ℝ)..t,
            (|U (x - t + s) s| ^ (p - 1) * |W (x - t + s) s|) *
              charKernel a b (x - t + s) s = 0 := by
      rw [← duhamelDtOp_def a b (fun y s ↦ |U y s| ^ (p - 1) * |W y s|) x t]
      exact duhamelDtOp_eq_zero_of_cone_support ht.1 hxR hW_ray
    rw [hdu0, mul_zero]
    positivity

/-- Triangle inequality for `|u + v|^p` (`0 ≤ p`): `|u + v|^p ≤ 2^p * (|u|^p + |v|^p)`. -/
theorem abs_add_rpow_le {p : ℝ} (hp : 0 ≤ p) (u v : ℝ) :
    |u + v| ^ p ≤ 2 ^ p * (|u| ^ p + |v| ^ p) := by
  have h1 : |u + v| ≤ 2 * max |u| |v| := by
    calc
      |u + v| ≤ |u| + |v| := abs_add_le u v
      _ ≤ max |u| |v| + max |u| |v| := add_le_add (le_max_left _ _) (le_max_right _ _)
      _ = 2 * max |u| |v| := by ring
  have h2 : |u + v| ^ p ≤ (2 * max |u| |v|) ^ p := Real.rpow_le_rpow (abs_nonneg _) h1 hp
  rw [Real.mul_rpow (by norm_num) (le_max_of_le_left (abs_nonneg _))] at h2
  have hmax : (max |u| |v|) ^ p ≤ |u| ^ p + |v| ^ p := by
    rcases le_total |u| |v| with h | h
    · rw [max_eq_right h]
      linarith [Real.rpow_nonneg (abs_nonneg u) p]
    · rw [max_eq_left h]
      linarith [Real.rpow_nonneg (abs_nonneg v) p]
  exact h2.trans (mul_le_mul_of_nonneg_left hmax (Real.rpow_nonneg (by norm_num) p))

private lemma hasDerivAt_abs_rpow_of_one_lt {p : ℝ} (hp : 1 < p) (z : ℝ) :
    HasDerivAt (fun x : ℝ ↦ |x| ^ p) (p * |z| ^ (p - 2) * z) z := by
  have hp1 : 0 < p - 1 := by linarith
  rcases lt_trichotomy z 0 with hz | rfl | hz
  · have hev : (fun x : ℝ ↦ |x| ^ p) =ᶠ[𝓝 z] fun x : ℝ ↦ (-x) ^ p := by
      filter_upwards [Iio_mem_nhds hz] with x hx
      rw [abs_of_neg hx]
    have hd : HasDerivAt (fun x : ℝ ↦ (-x) ^ p) (p * (-z) ^ (p - 1) * (-1)) z :=
      ((hasDerivAt_id' z).neg.rpow_const (Or.inl (by dsimp; linarith))).congr_deriv (by dsimp; ring)
    refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_
    rw [abs_of_neg hz]
    have hpow : (-z) ^ (p - 1) = (-z) ^ (p - 2) * (-z) := by
      have : p - 1 = (p - 2) + 1 := by ring
      rw [this, Real.rpow_add (by linarith), Real.rpow_one]
    rw [hpow]
    ring
  · simp only [mul_zero]
    rw [hasDerivAt_iff_tendsto]
    have h0 : |(0 : ℝ)| ^ p = 0 := by simp [Real.zero_rpow (by linarith : p ≠ 0)]
    simp only [h0, mul_zero, sub_zero, smul_eq_mul]
    have hlim : Tendsto (fun x : ℝ ↦ |x| ^ (p - 1)) (𝓝 0) (𝓝 0) := by
      have hcont : Continuous (fun x : ℝ ↦ |x| ^ (p - 1)) :=
        continuous_abs.rpow_const (fun _ ↦ Or.inr hp1.le)
      simpa [Real.zero_rpow hp1.ne'] using hcont.tendsto 0
    refine squeeze_zero_norm' (a := fun x : ℝ ↦ |x| ^ (p - 1)) ?_ hlim
    filter_upwards with x
    by_cases hx0 : x = 0
    · subst hx0; simp [Real.zero_rpow hp1.ne']
    · simp only [Real.norm_eq_abs, abs_of_nonneg (a := |x| ^ p) (Real.rpow_nonneg (abs_nonneg _) _)]
      have hpow : |x| ^ p = |x| * |x| ^ (p - 1) := by
        have : p = 1 + (p - 1) := by ring
        conv_lhs => rw [this, Real.rpow_add (abs_pos.mpr hx0), Real.rpow_one]
      rw [hpow]
      have habs_ne : |x| ≠ 0 := abs_ne_zero.mpr hx0
      rw [abs_of_nonneg (by positivity)]
      calc
        |x|⁻¹ * (|x| * |x| ^ (p - 1)) = |x| ^ (p - 1) := by field_simp
        _ ≤ |x| ^ (p - 1) := le_rfl
  · have hev : (fun x : ℝ ↦ |x| ^ p) =ᶠ[𝓝 z] fun x : ℝ ↦ x ^ p := by
      filter_upwards [Ioi_mem_nhds hz] with x hx
      rw [abs_of_pos hx]
    have hd : HasDerivAt (fun x : ℝ ↦ x ^ p) (p * z ^ (p - 1)) z :=
      ((hasDerivAt_id' z).rpow_const (Or.inl hz.ne')).congr_deriv (by ring)
    refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_
    rw [abs_of_pos hz]
    have hpow : z ^ (p - 1) = z ^ (p - 2) * z := by
      have : p - 1 = (p - 2) + 1 := by ring
      rw [this, Real.rpow_add hz, Real.rpow_one]
    rw [hpow]
    ring

/-- Mean-value difference bound for `|z|^p` (`1 < p`):
`|(|z₁|^p) - (|z₂|^p)| ≤ p * (|z₁|^(p - 1) + |z₂|^(p - 1)) * |z₁ - z₂|`. -/
theorem abs_rpow_sub_rpow_le {p : ℝ} (hp : 1 < p) (z₁ z₂ : ℝ) :
    |(|z₁| ^ p) - (|z₂| ^ p)| ≤ p * (|z₁| ^ (p - 1) + |z₂| ^ (p - 1)) * |z₁ - z₂| := by
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := by linarith
  let B : ℝ := p * (|z₁| ^ (p - 1) + |z₂| ^ (p - 1))
  have hB : 0 ≤ B := by positivity
  have hbound : ∀ x ∈ segment ℝ z₂ z₁, ‖p * |x| ^ (p - 2) * x‖ ≤ B := by
    intro x hx
    rw [segment_eq_image] at hx
    rcases hx with ⟨t, ⟨ht0, ht1⟩, rfl⟩
    dsimp only
    set y : ℝ := (1 - t) • z₂ + t • z₁
    have hx_le : |y| ≤ max |z₁| |z₂| := by
      have h1 : |y| ≤ |(1 - t) • z₂| + |t • z₁| := abs_add_le _ _
      rw [smul_eq_mul, smul_eq_mul, abs_mul, abs_mul,
        abs_of_nonneg (sub_nonneg.mpr ht1), abs_of_nonneg ht0] at h1
      calc
        |y| ≤ (1 - t) * |z₂| + t * |z₁| := h1
        _ ≤ (1 - t) * max |z₁| |z₂| + t * max |z₁| |z₂| :=
            add_le_add
              (mul_le_mul_of_nonneg_left (le_max_right _ _) (sub_nonneg.mpr ht1))
              (mul_le_mul_of_nonneg_left (le_max_left _ _) ht0)
        _ = max |z₁| |z₂| := by ring
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hp0,
      abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), mul_assoc]
    have hpow_eq : |y| ^ (p - 2) * |y| = |y| ^ (p - 1) := by
      by_cases hx0 : y = 0
      · rw [hx0]; simp [Real.zero_rpow hp1.ne']
      · conv_lhs => rhs; rw [← Real.rpow_one |y|]
        rw [← Real.rpow_add (abs_pos.mpr hx0)]
        congr 1; ring
    rw [hpow_eq]
    have hpow_le : |y| ^ (p - 1) ≤ |z₁| ^ (p - 1) + |z₂| ^ (p - 1) := by
      calc
        |y| ^ (p - 1) ≤ (max |z₁| |z₂|) ^ (p - 1) :=
          Real.rpow_le_rpow (abs_nonneg _) hx_le hp1.le
        _ ≤ |z₁| ^ (p - 1) + |z₂| ^ (p - 1) := by
          rcases le_total |z₁| |z₂| with h | h
          · rw [max_eq_right h]; linarith [Real.rpow_nonneg (abs_nonneg z₁) (p - 1)]
          · rw [max_eq_left h]; linarith [Real.rpow_nonneg (abs_nonneg z₂) (p - 1)]
    exact mul_le_mul_of_nonneg_left hpow_le hp0.le
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x _ ↦ (hasDerivAt_abs_rpow_of_one_lt hp x).hasDerivWithinAt)
    hbound (convex_segment z₂ z₁) (left_mem_segment ℝ z₂ z₁) (right_mem_segment ℝ z₂ z₁)
  simpa [Real.norm_eq_abs, B] using hmvt

/-- Shifted mean-value difference bound (`1 < p`):
`|(|u + v|^p) - (|w + v|^p)| ≤`
`p * 2^(p - 1) * (2 * |v|^(p - 1) + |u|^(p - 1) + |w|^(p - 1)) * |u - w|`. -/
theorem abs_add_rpow_sub_rpow_le {p : ℝ} (hp : 1 < p) (u w v : ℝ) :
    |(|u + v| ^ p) - (|w + v| ^ p)| ≤
      p * 2 ^ (p - 1) * (2 * |v| ^ (p - 1) + |u| ^ (p - 1) + |w| ^ (p - 1)) * |u - w| := by
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := by linarith
  have h1 := abs_rpow_sub_rpow_le hp (u + v) (w + v)
  have hdiff : |(u + v) - (w + v)| = |u - w| := by ring_nf
  have huv : |u + v| ^ (p - 1) ≤ 2 ^ (p - 1) * (|u| ^ (p - 1) + |v| ^ (p - 1)) :=
    abs_add_rpow_le hp1.le u v
  have hwv : |w + v| ^ (p - 1) ≤ 2 ^ (p - 1) * (|w| ^ (p - 1) + |v| ^ (p - 1)) :=
    abs_add_rpow_le hp1.le w v
  rw [hdiff] at h1
  calc
    |(|u + v| ^ p) - (|w + v| ^ p)|
      ≤ p * (|u + v| ^ (p - 1) + |w + v| ^ (p - 1)) * |u - w| := h1
    _ ≤ p * (2 ^ (p - 1) * (|u| ^ (p - 1) + |v| ^ (p - 1)) +
          2 ^ (p - 1) * (|w| ^ (p - 1) + |v| ^ (p - 1))) * |u - w| :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (add_le_add huv hwv) hp0.le) (abs_nonneg _)
    _ = p * 2 ^ (p - 1) * (2 * |v| ^ (p - 1) + |u| ^ (p - 1) + |w| ^ (p - 1)) * |u - w| := by
        ring

end BilinearEstimates

/-! ### 2. Continuity of `duhamelDtOp` under uniform convergence -/

section UniformConvergence

/-- Pointwise convergence of `duhamelDtOp a b (v_n) x t` to `duhamelDtOp a b v x t` when `v_n`
converges uniformly to `v` on `ℝ × [0, T]`. -/
theorem tendsto_duhamelDtOp_of_tendstoUniformlyOn {a b T : ℝ}
    {vn : ℕ → ℝ → ℝ → ℝ} {v : ℝ → ℝ → ℝ}
    (hvn_cont : ∀ n : ℕ, ContinuousOn (Function.uncurry (vn n)) (Set.univ ×ˢ Set.Icc 0 T))
    (hv_cont : ContinuousOn (Function.uncurry v) (Set.univ ×ˢ Set.Icc 0 T))
    (hunif : TendstoUniformlyOn (fun n (q : ℝ × ℝ) ↦ vn n q.1 q.2)
      (Function.uncurry v) atTop (Set.univ ×ˢ Set.Icc 0 T))
    (x : ℝ) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    Tendsto (fun n ↦ duhamelDtOp a b (vn n) x t) atTop (𝓝 (duhamelDtOp a b v x t)) := by
  have hk_cont : Continuous (Function.uncurry (charKernel a b)) :=
    (contDiff_charKernel a b (n := 0)).continuous
  let K : Set (ℝ × ℝ) := Set.Icc (- (|x| + t)) (|x| + t) ×ˢ Set.Icc 0 t
  have hK_comp : IsCompact K := isCompact_Icc.prod isCompact_Icc
  obtain ⟨MK0, hMK0⟩ := hK_comp.exists_bound_of_continuousOn hk_cont.continuousOn
  let MK : ℝ := max MK0 1
  have hMK : 0 < MK := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  rw [Metric.tendsto_atTop]
  intro eps heps
  let delta : ℝ := eps / ((t + 1) * MK)
  have hdelta : 0 < delta := div_pos heps (mul_pos (by linarith [ht.1]) hMK)
  rcases Filter.eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp hunif delta hdelta) with
    ⟨N, hN⟩
  refine ⟨N, fun n hn ↦ ?_⟩
  have hray_bound : ∀ g : ℝ → ℝ, ContinuousOn g (Set.Icc 0 t) →
      (∀ s ∈ Set.Icc 0 t, (g s, s) ∈ K) →
      |(∫ s in (0 : ℝ)..t, vn n (g s) s * charKernel a b (g s) s) -
        ∫ s in (0 : ℝ)..t, v (g s) s * charKernel a b (g s) s| ≤ t * (delta * MK) := by
    intro g hg hgK
    have hmaps : Set.MapsTo (fun s ↦ (g s, s)) (Set.Icc 0 t) (Set.univ ×ˢ Set.Icc 0 T) :=
      fun _ hs ↦ ⟨Set.mem_univ _, ⟨hs.1, hs.2.trans ht.2⟩⟩
    have hi1 : IntervalIntegrable (fun s ↦ vn n (g s) s * charKernel a b (g s) s) volume 0 t :=
      (((hvn_cont n).mul hk_cont.continuousOn).comp (hg.prodMk continuousOn_id)
        hmaps).intervalIntegrable_of_Icc ht.1
    have hi2 : IntervalIntegrable (fun s ↦ v (g s) s * charKernel a b (g s) s) volume 0 t :=
      ((hv_cont.mul hk_cont.continuousOn).comp (hg.prodMk continuousOn_id)
        hmaps).intervalIntegrable_of_Icc ht.1
    rw [← intervalIntegral.integral_sub hi1 hi2]
    refine (intervalIntegral.abs_integral_le_integral_abs ht.1).trans ?_
    refine (intervalIntegral.integral_mono_on ht.1 (hi1.sub hi2).abs
      (intervalIntegrable_const (c := delta * MK)) fun s hs ↦ ?_).trans ?_
    · rw [← sub_mul, abs_mul, abs_of_nonneg (charKernel_nonneg a b _ s)]
      have hdiff : |vn n (g s) s - v (g s) s| ≤ delta := by
        have hd := hN n hn (g s, s) (hmaps hs)
        rw [Real.dist_eq, abs_sub_comm] at hd
        exact hd.le
      have hK_le : charKernel a b (g s) s ≤ MK := by
        have h1 := hMK0 (g s, s) (hgK s hs)
        simp only [Function.uncurry] at h1
        rw [Real.norm_eq_abs, abs_of_nonneg (charKernel_nonneg a b _ s)] at h1
        exact h1.trans (le_max_left _ _)
      exact mul_le_mul hdiff hK_le (charKernel_nonneg a b _ s) hdelta.le
    · rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  have hp_K : ∀ s ∈ Set.Icc 0 t, (x + t - s, s) ∈ K := by
    intro s hs
    refine ⟨abs_le.mp ?_, hs⟩
    calc
      |x + t - s| ≤ |x| + |t - s| := by
        have : x + t - s = x + (t - s) := by ring
        rw [this]; exact abs_add_le _ _
      _ = |x| + (t - s) := by rw [abs_of_nonneg (sub_nonneg.mpr hs.2)]
      _ ≤ |x| + t := by linarith [hs.1]
  have hm_K : ∀ s ∈ Set.Icc 0 t, (x - t + s, s) ∈ K := by
    intro s hs
    refine ⟨abs_le.mp ?_, hs⟩
    calc
      |x - t + s| ≤ |x| + |s - t| := by
        have : x - t + s = x + (s - t) := by ring
        rw [this]; exact abs_add_le _ _
      _ = |x| + (t - s) := by rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hs.2)]
      _ ≤ |x| + t := by linarith [hs.1]
  have hp_b := hray_bound (fun s ↦ x + t - s) (continuousOn_const.sub continuousOn_id) hp_K
  have hm_b := hray_bound (fun s ↦ x - t + s) (continuousOn_const.add continuousOn_id) hm_K
  rw [Real.dist_eq, duhamelDtOp_def, duhamelDtOp_def]
  have hrearr (A B C D : ℝ) :
      (2⁻¹ * A + 2⁻¹ * B) - (2⁻¹ * C + 2⁻¹ * D) =
        2⁻¹ * (A - C) + 2⁻¹ * (B - D) := by ring
  rw [hrearr]
  calc
    |2⁻¹ * ((∫ s in (0 : ℝ)..t, _) - ∫ s in (0 : ℝ)..t, _) +
        2⁻¹ * ((∫ s in (0 : ℝ)..t, _) - ∫ s in (0 : ℝ)..t, _)|
      ≤ 2⁻¹ * |(∫ s in (0 : ℝ)..t, _) - ∫ s in (0 : ℝ)..t, _| +
          2⁻¹ * |(∫ s in (0 : ℝ)..t, _) - ∫ s in (0 : ℝ)..t, _| := by
        have h1 := abs_add_le
          (2⁻¹ * ((∫ s in (0 : ℝ)..t, vn n (x + t - s) s * charKernel a b (x + t - s) s) -
            ∫ s in (0 : ℝ)..t, v (x + t - s) s * charKernel a b (x + t - s) s))
          (2⁻¹ * ((∫ s in (0 : ℝ)..t, vn n (x - t + s) s * charKernel a b (x - t + s) s) -
            ∫ s in (0 : ℝ)..t, v (x - t + s) s * charKernel a b (x - t + s) s))
        rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹)] at h1
        exact h1
    _ ≤ 2⁻¹ * (t * (delta * MK)) + 2⁻¹ * (t * (delta * MK)) :=
        add_le_add (mul_le_mul_of_nonneg_left hp_b (by norm_num))
          (mul_le_mul_of_nonneg_left hm_b (by norm_num))
    _ = t * (delta * MK) := by ring
    _ < (t + 1) * (delta * MK) :=
        mul_lt_mul_of_pos_right (by linarith) (mul_pos hdelta hMK)
    _ = eps := by
        dsimp [delta]
        have ht1 : t + 1 ≠ 0 := by linarith [ht.1]
        have hMK0' : MK ≠ 0 := hMK.ne'
        field_simp [ht1, hMK0']

end UniformConvergence

end Papers.arxiv_2211_12295

end
