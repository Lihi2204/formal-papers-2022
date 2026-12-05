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

public import Papers.arxiv_2211_12295.KernelBounds

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2211_12295.Apriori

/-!
# Strip-Region Characteristic Integral Bounds for `I_-`

This module provides the strip-region weighted `L^∞` bounds for the backward characteristic
integral `I_-` from Section 4 of Kitamura (`arXiv:2211.12295`).

## Main declarations

* `Papers.arxiv_2211_12295.Iminus_strip_left_integral_le`: strip integral bound on `[A, B]`
  with `B ≤ t - x`.
* `Papers.arxiv_2211_12295.strip_weight_mul_Iminus_left_le`,
  `Papers.arxiv_2211_12295.strip_weight_mul_Iminus_right_le`: weighted bounds on
  `[0, max 0 (t - x)]` and `[max 0 (t - x), t]` in the strip regime `t - x ≤ R`.
* `Papers.arxiv_2211_12295.cone_weight_mul_strip_rpow_le`: cone-to-strip weight comparison
  used on `[(t - x - R) / 2, (t - x + R) / 2]` when `R < t - x`.

## Source correspondence

* Shunsuke Kitamura, "Semilinear wave equations of derivative type with characteristic weights
  in one space dimension", `arXiv:2211.12295v2`, Section 4 (estimates for `I_-`).
-/

noncomputable section

open MeasureTheory

namespace Papers.arxiv_2211_12295

public section

private lemma measurable_charNormWeight_strip (R a : ℝ) :
    Measurable fun q : ℝ × ℝ ↦ charNormWeight R a q.1 q.2 := by
  have h1 : Measurable fun q : ℝ × ℝ ↦ (1 + q.2 + |q.1|) ^ (1 + a) :=
    ((continuous_const.add continuous_snd).add continuous_fst.abs).measurable.pow_const _
  have h2 : Measurable fun q : ℝ × ℝ ↦ (1 + q.2 - |q.1|) ^ (1 + a) :=
    ((continuous_const.add continuous_snd).sub continuous_fst.abs).measurable.pow_const _
  have h3 : Measurable fun q : ℝ × ℝ ↦ (Real.log (q.2 + |q.1| + 2 * R))⁻¹ :=
    (((continuous_snd.add continuous_fst.abs).add continuous_const).measurable.log).inv
  have h4 : Measurable fun q : ℝ × ℝ ↦ (q.2 + |q.1| + R) ^ a :=
    ((continuous_snd.add continuous_fst.abs).add continuous_const).measurable.pow_const _
  have hset : MeasurableSet {q : ℝ × ℝ | R < q.2 - |q.1|} :=
    measurableSet_lt measurable_const (continuous_snd.sub continuous_fst.abs).measurable
  change Measurable fun q : ℝ × ℝ ↦
      if R < q.2 - |q.1| then
        if a < -1 then (1 + q.2 + |q.1|) ^ (1 + a)
        else (1 + q.2 - |q.1|) ^ (1 + a)
      else
        if 0 < a then 1
        else if a = 0 then (Real.log (q.2 + |q.1| + 2 * R))⁻¹
        else (q.2 + |q.1| + R) ^ a
  refine Measurable.ite hset ?_ ?_
  · split_ifs
    · exact h1
    · exact h2
  · split_ifs
    · exact measurable_const
    · exact h3
    · exact h4

private lemma intervalIntegrable_of_measurable_of_bdd_strip {A B : ℝ} {f : ℝ → ℝ}
    (hAB : A ≤ B) (hf : Measurable f) (hbdd : ∃ M : ℝ, ∀ s ∈ Set.Icc A B, |f s| ≤ M) :
    IntervalIntegrable f volume A B := by
  rcases hbdd with ⟨M, hM⟩
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le (μ := volume) hAB]
  refine MeasureTheory.IntegrableOn.of_bound (by simp) hf.aestronglyMeasurable M ?_
  exact (MeasureTheory.ae_restrict_iff' measurableSet_Icc).mpr
    (ae_of_all volume fun s hs ↦ by simpa [Real.norm_eq_abs] using hM s hs)

/-- Interval integrability of the `I_-` integrand on `[0, t]`. -/
lemma intervalIntegrable_Iminus {R a b p x t : ℝ}
    (hp : 0 < p) (hR : 1 ≤ R) (ht : 0 ≤ t) :
    IntervalIntegrable (fun s : ℝ ↦
      (if |x - t + s| ≤ s + R then (charNormWeight R a (x - t + s) s) ^ (-p) else 0) *
        charKernel a b (x - t + s) s) volume 0 t := by
  have hmeas_w : Measurable fun s : ℝ ↦ charNormWeight R a (x - t + s) s :=
    (measurable_charNormWeight_strip R a).comp
      ((continuous_const.add continuous_id).prodMk continuous_id).measurable
  have hmeas_cond : MeasurableSet {s : ℝ | |x - t + s| ≤ s + R} :=
    measurableSet_le
      (continuous_const.add continuous_id).abs.measurable
      (continuous_id.add continuous_const).measurable
  have hcont_k : Continuous fun s : ℝ ↦ charKernel a b (x - t + s) s :=
    (contDiff_charKernel a b (n := 0)).continuous.comp
      ((continuous_const.add continuous_id).prodMk continuous_id)
  have hmeas : Measurable fun s : ℝ ↦
      (if |x - t + s| ≤ s + R then (charNormWeight R a (x - t + s) s) ^ (-p) else 0) *
        charKernel a b (x - t + s) s :=
    (Measurable.ite hmeas_cond (hmeas_w.pow_const (-p)) measurable_const).mul
      hcont_k.measurable
  rcases charNormWeight_bounds_on_cone (R := R) (a := a) (T := t) hR ht with
    ⟨c, _, hc, _, hbounds⟩
  rcases isCompact_Icc.exists_bound_of_continuousOn hcont_k.continuousOn with ⟨MK, hMK⟩
  refine intervalIntegrable_of_measurable_of_bdd_strip ht hmeas ⟨c ^ (-p) * MK, fun s hs ↦ ?_⟩
  have hK_nonneg : 0 ≤ charKernel a b (x - t + s) s := charKernel_nonneg a b _ s
  have hK_le : charKernel a b (x - t + s) s ≤ MK := by
    simpa [Real.norm_eq_abs, abs_of_nonneg hK_nonneg] using hMK s hs
  have hw_nonneg : 0 ≤
      (if |x - t + s| ≤ s + R then (charNormWeight R a (x - t + s) s) ^ (-p) else 0) := by
    split_ifs
    · exact Real.rpow_nonneg (charNormWeight_pos hR a _ hs.1).le _
    · exact le_rfl
  have hw_le :
      (if |x - t + s| ≤ s + R then (charNormWeight R a (x - t + s) s) ^ (-p) else 0) ≤
        c ^ (-p) := by
    split_ifs with hcone
    · exact Real.rpow_le_rpow_of_nonpos hc (hbounds (x - t + s, s) ⟨hs, hcone⟩).1 (by linarith)
    · exact Real.rpow_nonneg hc.le _
  rw [abs_of_nonneg (mul_nonneg hw_nonneg hK_nonneg)]
  exact mul_le_mul hw_le hK_le hK_nonneg (Real.rpow_nonneg hc.le _)

private lemma charNormWeight_rpow_neg_of_strip {R a p y s : ℝ}
    (hR : 1 ≤ R) (hs : 0 ≤ s) (hstrip : s - |y| ≤ R) :
    (charNormWeight R a y s) ^ (-p) =
      if 0 < a then 1
      else if a = 0 then (Real.log (s + |y| + 2 * R)) ^ p
      else (s + |y| + R) ^ (-a * p) := by
  have hnot : ¬ (R < s - |y|) := not_lt.mpr hstrip
  rw [charNormWeight_def]; simp only [ite_eq_right hnot]
  split_ifs with ha_pos ha0
  · exact Real.one_rpow _
  · have hlog_pos : 0 < Real.log (s + |y| + 2 * R) :=
      Real.log_pos (by linarith [abs_nonneg y])
    rw [← Real.rpow_neg_one, ← Real.rpow_mul hlog_pos.le]
    ring_nf
  · rw [← Real.rpow_mul (by linarith [abs_nonneg y])]
    ring_nf

/-- Cone-to-strip weight comparison bound for `z ∈ [max R (t - x), t + x]`. -/
lemma cone_weight_mul_strip_rpow_le {p a b R T x t z : ℝ}
    (hp : 1 < p) (hR : 1 ≤ R) (hT : 0 ≤ T)
    (ht : 0 ≤ t) (htT : t ≤ T) (hx : 0 ≤ x) (hxR : x ≤ t + R)
    (htxR : R ≤ t - x) (htxz : t - x ≤ z) (hz_le : z ≤ t + x) :
    charNormWeight R a x t * (1 + z) ^ (-(1 + a)) *
        (if 0 < a then 1
         else if a = 0 then (Real.log (z + 2 * R)) ^ p
         else (z + R) ^ (-a * p)) ≤
      max (max 1 (Real.log 2)⁻¹)
        (max (max 1 (Real.log 2)⁻¹ *
            (if -p ≤ b then 2 ^ p else (p / (-p - b)) ^ p * 2 ^ (-p - b)))
          (max 1 (Real.log 2)⁻¹ * 2 ^ (-a * p))) *
        lifespanWeightE p a b R T := by
  have hp0 : 0 < p := by linarith
  have hw_le : charNormWeight R a x t * (1 + z) ^ (-(1 + a)) ≤ max 1 (Real.log 2)⁻¹ := by
    have h1 := charNormWeight_le_of_cone (a := a) hR hx htxR
    have hca : (if a = 0 then max 1 (Real.log 2)⁻¹ else 1) ≤ max 1 (Real.log 2)⁻¹ := by
      split_ifs <;> simp
    have hpow_le : (if a < -1 then (1 + t + x) ^ (1 + a) else (1 + t - x) ^ (1 + a)) ≤
        (1 + z) ^ (1 + a) := by
      split_ifs with ha1
      · exact Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by linarith)
      · exact Real.rpow_le_rpow (by linarith) (by linarith) (by linarith)
    have hprod := mul_le_mul hca hpow_le
      (by split_ifs <;> exact Real.rpow_nonneg (by linarith) _) (by positivity)
    calc
      charNormWeight R a x t * (1 + z) ^ (-(1 + a))
        ≤ (max 1 (Real.log 2)⁻¹ * (1 + z) ^ (1 + a)) * (1 + z) ^ (-(1 + a)) :=
          mul_le_mul_of_nonneg_right (h1.trans hprod) (Real.rpow_nonneg (by linarith) _)
      _ = max 1 (Real.log 2)⁻¹ * ((1 + z) ^ (1 + a) * (1 + z) ^ (-(1 + a))) := by ring
      _ = max 1 (Real.log 2)⁻¹ := by
          rw [← Real.rpow_add (by linarith), add_neg_cancel, Real.rpow_zero, mul_one]
  rcases lt_trichotomy a 0 with ha_neg | rfl | ha_pos
  · have hnot0 : ¬ (0 < a) := not_lt.mpr ha_neg.le
    rw [ite_eq_right hnot0, ite_eq_right ha_neg.ne]
    have hap : 0 < -a * p := mul_pos (neg_pos.mpr ha_neg) hp0
    have hzR_le : (z + R) ^ (-a * p) ≤ (2 * (T + 2 * R)) ^ (-a * p) :=
      Real.rpow_le_rpow (by linarith) (by linarith) hap.le
    rw [Real.mul_rpow (by norm_num) (by linarith)] at hzR_le
    have hE_a := rpow_neg_mul_le_lifespanWeightE (b := b) ha_neg hp hR hT
    calc
      charNormWeight R a x t * (1 + z) ^ (-(1 + a)) * (z + R) ^ (-a * p)
        ≤ max 1 (Real.log 2)⁻¹ * (2 ^ (-a * p) * lifespanWeightE p a b R T) :=
          mul_le_mul hw_le (hzR_le.trans (mul_le_mul_of_nonneg_left hE_a (by positivity)))
            (Real.rpow_nonneg (by linarith) _) (by positivity)
      _ = max 1 (Real.log 2)⁻¹ * 2 ^ (-a * p) * lifespanWeightE p a b R T := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
          ((le_max_right _ _).trans (le_max_right _ _)) (lifespanWeightE_pos hp hR hT).le
  · simp only [lt_irrefl, ↓reduceIte, add_zero] at hw_le ⊢
    have hw_le0 : charNormWeight R 0 x t * (1 + z) ^ (-1 : ℝ) ≤ max 1 (Real.log 2)⁻¹ := by
      simpa using hw_le
    have hlog_z : Real.log (z + 2 * R) ≤ Real.log (t + x + 2 * R) :=
      Real.log_le_log (by linarith) (by linarith)
    have hlog_pow : (Real.log (z + 2 * R)) ^ p ≤ (Real.log (t + x + 2 * R)) ^ p :=
      Real.rpow_le_rpow (Real.log_nonneg (by linarith)) hlog_z hp0.le
    have hE0 := log_rpow_le_lifespanWeightE (b := b) hp hR hT ht htT hx hxR
    calc
      charNormWeight R 0 x t * (1 + z) ^ (-(1 : ℝ)) * (Real.log (z + 2 * R)) ^ p
        ≤ max 1 (Real.log 2)⁻¹ *
            ((if -p ≤ b then 2 ^ p else (p / (-p - b)) ^ p * 2 ^ (-p - b)) *
              lifespanWeightE p 0 b R T) :=
          mul_le_mul hw_le0 (hlog_pow.trans hE0)
            (Real.rpow_nonneg (Real.log_nonneg (by linarith)) _) (by positivity)
      _ = max 1 (Real.log 2)⁻¹ *
            (if -p ≤ b then 2 ^ p else (p / (-p - b)) ^ p * 2 ^ (-p - b)) *
            lifespanWeightE p 0 b R T := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
          ((le_max_left _ _).trans (le_max_right _ _)) (lifespanWeightE_pos hp hR hT).le
  · rw [ite_eq_left ha_pos, mul_one]
    calc
      charNormWeight R a x t * (1 + z) ^ (-(1 + a))
        ≤ max 1 (Real.log 2)⁻¹ * 1 := by simpa using hw_le
      _ ≤ max 1 (Real.log 2)⁻¹ * lifespanWeightE p a b R T :=
          mul_le_mul_of_nonneg_left (one_le_lifespanWeightE hp hR hT) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (lifespanWeightE_pos hp hR hT).le

private lemma continuous_abs_two_mul_sub_rpow (u q : ℝ) :
    Continuous fun s : ℝ ↦ (1 + |2 * s - u|) ^ q := by
  refine Continuous.rpow_const ?_ fun s ↦ Or.inl ?_
  · exact continuous_const.add ((continuous_const.mul continuous_id).sub continuous_const).abs
  · linarith [abs_nonneg (2 * s - u)]

/-- Strip-region integral estimate for `I_-` on subintervals `[A, B] ⊆ [0, t - x]`. -/
lemma Iminus_strip_left_integral_le {p a b R x t A B : ℝ}
    (hR : 1 ≤ R) (htx0 : 0 ≤ t - x)
    (hA0 : 0 ≤ A) (hAB : A ≤ B) (hBtx : B ≤ t - x)
    (hc1A : (t - x - R) / 2 ≤ A) (hBc2 : B ≤ (t - x + R) / 2)
    (hint : IntervalIntegrable (fun s : ℝ ↦
      (if |x - t + s| ≤ s + R then (charNormWeight R a (x - t + s) s) ^ (-p) else 0) *
        charKernel a b (x - t + s) s) volume A B) :
    (∫ s in A..B,
      (if |x - t + s| ≤ s + R then (charNormWeight R a (x - t + s) s) ^ (-p) else 0) *
        charKernel a b (x - t + s) s) ≤
      (if 0 < a then 1
       else if a = 0 then (Real.log (t - x + 2 * R)) ^ p
       else (t - x + R) ^ (-a * p)) *
        (2 ^ |1 + a| * 3 ^ |1 + b|) * (1 + t - x) ^ (-(1 + a)) *
        (R * max 1 ((1 + R) ^ (-(1 + b)))) := by
  let W : ℝ :=
    if 0 < a then 1
    else if a = 0 then (Real.log (t - x + 2 * R)) ^ p
    else (t - x + R) ^ (-a * p)
  let Kab : ℝ := 2 ^ |1 + a| * 3 ^ |1 + b|
  let M : ℝ := W * Kab * (1 + t - x) ^ (-(1 + a))
  have hW_nonneg : 0 ≤ W := by
    dsimp [W]
    split_ifs with ha_pos ha0
    · exact zero_le_one
    · exact Real.rpow_nonneg (Real.log_nonneg (by linarith)) _
    · exact Real.rpow_nonneg (by linarith) _
  have hM_nonneg : 0 ≤ M := by
    dsimp [M]
    exact mul_nonneg (mul_nonneg hW_nonneg (by positivity)) (Real.rpow_nonneg (by linarith) _)
  have hint_rhs : IntervalIntegrable
      (fun s : ℝ ↦ M * (1 + |2 * s - (t - x)|) ^ (-(1 + b))) volume A B :=
    ((continuous_abs_two_mul_sub_rpow (t - x) (-(1 + b))).const_mul M).intervalIntegrable A B
  have hmono :
      ∫ s in A..B,
        (if |x - t + s| ≤ s + R then (charNormWeight R a (x - t + s) s) ^ (-p) else 0) *
          charKernel a b (x - t + s) s ≤
        ∫ s in A..B, M * (1 + |2 * s - (t - x)|) ^ (-(1 + b)) := by
    refine integral_mono_on_Ioc hAB hint hint_rhs fun s hs ↦ ?_
    rcases hs with ⟨hsA, hsB⟩
    have hs0 : 0 ≤ s := hA0.trans hsA.le
    have hy_nonpos : x - t + s ≤ 0 := by linarith
    have habs_y : |x - t + s| = t - x - s := by
      rw [abs_of_nonpos hy_nonpos]
      ring
    have hsum_y : s + |x - t + s| = t - x := by rw [habs_y]; ring
    have hdiff_y : s - |x - t + s| = 2 * s - (t - x) := by rw [habs_y]; ring
    have hstrip_y : s - |x - t + s| ≤ R := by rw [hdiff_y]; linarith [hsB, hBc2]
    have hw_s : (charNormWeight R a (x - t + s) s) ^ (-p) = W := by
      rw [charNormWeight_rpow_neg_of_strip hR hs0 hstrip_y, hsum_y]
    have hw_if :
        (if |x - t + s| ≤ s + R then (charNormWeight R a (x - t + s) s) ^ (-p) else 0) ≤ W := by
      split_ifs
      · exact hw_s.le
      · exact hW_nonneg
    have hK := charKernel_upper a b (x - t + s) s hs0
    rw [add_assoc 1 s _, hsum_y, hdiff_y,
      show (2 : ℝ) ^ |1 + a| * (3 : ℝ) ^ |1 + b| = Kab from rfl, ← add_sub_assoc] at hK
    calc
      (if |x - t + s| ≤ s + R then (charNormWeight R a (x - t + s) s) ^ (-p) else 0) *
          charKernel a b (x - t + s) s
        ≤ W * (Kab * ((1 + t - x) ^ (-(1 + a)) *
            (1 + |2 * s - (t - x)|) ^ (-(1 + b)))) :=
          mul_le_mul hw_if hK (charKernel_nonneg a b _ s) hW_nonneg
      _ = M * (1 + |2 * s - (t - x)|) ^ (-(1 + b)) := by dsimp [M]; ring
  rw [intervalIntegral.integral_const_mul] at hmono
  have hint_b : ∫ s in A..B, (1 + |2 * s - (t - x)|) ^ (-(1 + b)) ≤
      R * max 1 ((1 + R) ^ (-(1 + b))) := by
    refine integral_one_add_abs_two_mul_sub_le (by linarith) hAB fun s hs ↦ ?_
    rw [Set.mem_Icc] at hs
    rw [abs_le]
    constructor <;> linarith [hs.1, hs.2, hc1A, hBc2]
  calc
    ∫ s in A..B,
        (if |x - t + s| ≤ s + R then (charNormWeight R a (x - t + s) s) ^ (-p) else 0) *
          charKernel a b (x - t + s) s
      ≤ M * ∫ s in A..B, (1 + |2 * s - (t - x)|) ^ (-(1 + b)) := hmono
    _ ≤ M * (R * max 1 ((1 + R) ^ (-(1 + b)))) :=
        mul_le_mul_of_nonneg_left hint_b hM_nonneg

/-- Weighted `I_-` estimate on `[0, max 0 (t - x)]` in the strip regime `t - x ≤ R`. -/
lemma strip_weight_mul_Iminus_left_le {p a b R T x t : ℝ}
    (hp : 1 < p) (hR : 1 ≤ R) (hT : 0 ≤ T)
    (ht : 0 ≤ t) (htT : t ≤ T) (hx : 0 ≤ x) (hxR : x ≤ t + R)
    (htxR : t - x ≤ R) :
    charNormWeight R a x t *
        ∫ s in (0 : ℝ)..(max 0 (t - x)),
          (if |x - t + s| ≤ s + R then (charNormWeight R a (x - t + s) s) ^ (-p) else 0) *
            charKernel a b (x - t + s) s ≤
      (2 ^ |1 + a| * 3 ^ |1 + b|) * (R * max 1 ((1 + R) ^ (-(1 + b)))) *
        (max 1 (Real.log 2)⁻¹ *
          max 1 (max (if -p ≤ b then 2 ^ p else (p / (-p - b)) ^ p * 2 ^ (-p - b))
            (2 ^ (-a * p)))) *
        lifespanWeightE p a b R T := by
  have hp0 : 0 < p := by linarith
  have hw_nonneg : 0 ≤ charNormWeight R a x t := (charNormWeight_pos hR a x ht).le
  have hE : 1 ≤ lifespanWeightE p a b R T := one_le_lifespanWeightE hp hR hT
  have hE_nonneg : 0 ≤ lifespanWeightE p a b R T := (lifespanWeightE_pos hp hR hT).le
  rcases le_or_gt (t - x) 0 with htx0 | htx0
  · rw [max_eq_left htx0, intervalIntegral.integral_same, mul_zero]
    exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (by positivity)) (by positivity))
      hE_nonneg
  · rw [max_eq_right htx0.le]
    have hint_full := intervalIntegrable_Iminus (R := R) (a := a) (b := b) (p := p) (x := x)
      (t := t) hp0 hR ht
    have hint1 := intervalIntegrable_split_left hint_full htx0.le (by linarith)
    have hleft := Iminus_strip_left_integral_le (p := p) (b := b) hR htx0.le le_rfl htx0.le le_rfl
      (by linarith) (by linarith) hint1
    have hw_inv : charNormWeight R a x t * (1 + t - x) ^ (-(1 + a)) ≤
        max 1 (Real.log 2)⁻¹ := by
      rcases le_or_gt (-1) a with ha1 | ha1
      · have hle1 : (1 + t - x) ^ (-(1 + a)) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
        have hw_s := charNormWeight_le_of_strip (a := a) hR ht hx htxR
        calc
          charNormWeight R a x t * (1 + t - x) ^ (-(1 + a))
            ≤ max 1 (Real.log 2)⁻¹ * 1 :=
              mul_le_mul hw_s hle1 (Real.rpow_nonneg (by linarith) _) (by positivity)
          _ = max 1 (Real.log 2)⁻¹ := mul_one _
      · have hpow : (1 + t - x) ^ (-(1 + a)) ≤ (1 + t + x) ^ (-(1 + a)) :=
          Real.rpow_le_rpow (by linarith) (by linarith) (by linarith)
        exact (mul_le_mul_of_nonneg_left hpow hw_nonneg).trans
          (charNormWeight_mul_inv_add_le hR ht hx)
    have hstrip_nonneg :
        0 ≤ (if 0 < a then 1
             else if a = 0 then (Real.log (t - x + 2 * R)) ^ p
             else (t - x + R) ^ (-a * p)) := by
      split_ifs
      · exact zero_le_one
      · exact Real.rpow_nonneg (Real.log_nonneg (by linarith)) _
      · exact Real.rpow_nonneg (by linarith) _
    have hstrip_E :
        (if 0 < a then 1
         else if a = 0 then (Real.log (t - x + 2 * R)) ^ p
         else (t - x + R) ^ (-a * p)) ≤
          max 1 (max (if -p ≤ b then 2 ^ p else (p / (-p - b)) ^ p * 2 ^ (-p - b))
            (2 ^ (-a * p))) * lifespanWeightE p a b R T := by
      rcases lt_trichotomy a 0 with ha_neg | rfl | ha_pos
      · have hnot0 : ¬ (0 < a) := not_lt.mpr ha_neg.le
        rw [ite_eq_right hnot0, ite_eq_right ha_neg.ne]
        have hap : 0 < -a * p := mul_pos (neg_pos.mpr ha_neg) hp0
        have hpow_T : (t - x + R) ^ (-a * p) ≤ (2 * (T + 2 * R)) ^ (-a * p) :=
          Real.rpow_le_rpow (by linarith) (by linarith) hap.le
        rw [Real.mul_rpow (by norm_num) (by linarith)] at hpow_T
        have hEa := rpow_neg_mul_le_lifespanWeightE (b := b) ha_neg hp hR hT
        exact (hpow_T.trans (mul_le_mul_of_nonneg_left hEa (by positivity))).trans
          (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) hE_nonneg)
      · simp only [lt_irrefl, ↓reduceIte]
        have hlog_le : Real.log (t - x + 2 * R) ≤ Real.log (t + x + 2 * R) :=
          Real.log_le_log (by linarith) (by linarith)
        have hpow_le : (Real.log (t - x + 2 * R)) ^ p ≤ (Real.log (t + x + 2 * R)) ^ p :=
          Real.rpow_le_rpow (Real.log_nonneg (by linarith)) hlog_le hp0.le
        have hE0 := log_rpow_le_lifespanWeightE (b := b) hp hR hT ht htT hx hxR
        exact (hpow_le.trans hE0).trans
          (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) hE_nonneg)
      · rw [ite_eq_left ha_pos]
        exact (one_mul (1 : ℝ)).symm.le.trans
          (mul_le_mul (le_max_left _ _) hE zero_le_one (by positivity))
    calc
      charNormWeight R a x t *
          ∫ s in (0 : ℝ)..(t - x),
            (if |x - t + s| ≤ s + R then (charNormWeight R a (x - t + s) s) ^ (-p) else 0) *
              charKernel a b (x - t + s) s
        ≤ charNormWeight R a x t *
            ((if 0 < a then 1
              else if a = 0 then (Real.log (t - x + 2 * R)) ^ p
              else (t - x + R) ^ (-a * p)) *
              (2 ^ |1 + a| * 3 ^ |1 + b|) * (1 + t - x) ^ (-(1 + a)) *
              (R * max 1 ((1 + R) ^ (-(1 + b))))) :=
          mul_le_mul_of_nonneg_left hleft hw_nonneg
      _ = (2 ^ |1 + a| * 3 ^ |1 + b|) * (R * max 1 ((1 + R) ^ (-(1 + b)))) *
            ((charNormWeight R a x t * (1 + t - x) ^ (-(1 + a))) *
              (if 0 < a then 1
               else if a = 0 then (Real.log (t - x + 2 * R)) ^ p
               else (t - x + R) ^ (-a * p))) := by ring
      _ ≤ (2 ^ |1 + a| * 3 ^ |1 + b|) * (R * max 1 ((1 + R) ^ (-(1 + b)))) *
            (max 1 (Real.log 2)⁻¹ *
              (max 1 (max (if -p ≤ b then 2 ^ p else (p / (-p - b)) ^ p * 2 ^ (-p - b))
                (2 ^ (-a * p))) * lifespanWeightE p a b R T)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hw_inv hstrip_E hstrip_nonneg (by positivity))
            (by positivity)
      _ = _ := by ring

/-- Weighted `I_-` estimate on `[max 0 (t - x), t]` in the strip regime `t - x ≤ R`. -/
lemma strip_weight_mul_Iminus_right_le {p a b R T x t : ℝ}
    (hp : 1 < p) (hR : 1 ≤ R) (hT : 0 ≤ T)
    (ht : 0 ≤ t) (htT : t ≤ T) (hx : 0 ≤ x) (hxR : x ≤ t + R)
    (htxR : t - x ≤ R) :
    charNormWeight R a x t *
        ∫ s in (max 0 (t - x))..t,
          (if |x - t + s| ≤ s + R then (charNormWeight R a (x - t + s) s) ^ (-p) else 0) *
            charKernel a b (x - t + s) s ≤
      (2 ^ |1 + a| * 3 ^ |1 + b|) * max 1 ((1 + R) ^ (-(1 + b))) *
        (if 0 < a then (2 * a)⁻¹
         else if a = 0 then
           2⁻¹ * (if -p ≤ b then 2 ^ p else (p / (-p - b)) ^ p * 2 ^ (-p - b))
         else (if -1 < a then (2 * (-a))⁻¹ else 1) * 2 ^ (-a * p)) *
        lifespanWeightE p a b R T := by
  have hp0 : 0 < p := by linarith
  have hw_nonneg : 0 ≤ charNormWeight R a x t := (charNormWeight_pos hR a x ht).le
  have hE : 1 ≤ lifespanWeightE p a b R T := one_le_lifespanWeightE hp hR hT
  have hE_nonneg : 0 ≤ lifespanWeightE p a b R T := (lifespanWeightE_pos hp hR hT).le
  set A : ℝ := max 0 (t - x)
  have hA0 : 0 ≤ A := le_max_left _ _
  have hAt : A ≤ t := max_le ht (by linarith)
  have hAt_tx : t - x ≤ A := le_max_right _ _
  have huA : 1 ≤ 1 + 2 * A - (t - x) := by linarith
  have huB : 1 + 2 * t - (t - x) = 1 + t + x := by ring
  let Kab : ℝ := 2 ^ |1 + a| * 3 ^ |1 + b|
  let Kb : ℝ := max 1 ((1 + R) ^ (-(1 + b)))
  have hKab : 0 < Kab := by positivity
  have hKb : 0 < Kb := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hint_full := intervalIntegrable_Iminus (R := R) (a := a) (b := b) (p := p) (x := x)
    (t := t) hp0 hR ht
  have hint2 := intervalIntegrable_split_right hint_full hA0 hAt
  let W : ℝ :=
    if 0 < a then 1
    else if a = 0 then (Real.log (t + x + 2 * R)) ^ p
    else (t + x + R) ^ (-a * p)
  have hW_nonneg : 0 ≤ W := by
    dsimp [W]
    split_ifs with ha_pos ha0
    · exact zero_le_one
    · exact Real.rpow_nonneg (Real.log_nonneg (by linarith)) _
    · exact Real.rpow_nonneg (by linarith) _
  have hint_rhs : IntervalIntegrable
      (fun s : ℝ ↦ Kab * Kb * W * (1 + 2 * s - (t - x)) ^ (-(1 + a))) volume A t := by
    refine ((continuousOn_one_add_two_mul_sub (t - x) (Set.Icc A t)).rpow_const
      (fun s hs ↦ Or.inl (by rw [Set.mem_Icc] at hs; linarith [hs.1]))).const_mul
      (Kab * Kb * W) |>.intervalIntegrable_of_Icc hAt
  have hmono :
      ∫ s in A..t,
        (if |x - t + s| ≤ s + R then (charNormWeight R a (x - t + s) s) ^ (-p) else 0) *
          charKernel a b (x - t + s) s ≤
        Kab * Kb * W * ∫ s in A..t, (1 + 2 * s - (t - x)) ^ (-(1 + a)) := by
    rw [← intervalIntegral.integral_const_mul]
    refine integral_mono_on_Ioc hAt hint2 hint_rhs fun s hs ↦ ?_
    rcases hs with ⟨hsA, hst⟩
    have hs0 : 0 ≤ s := hA0.trans hsA.le
    have hy_nonneg : 0 ≤ x - t + s := by linarith
    have habs_y : |x - t + s| = x - t + s := abs_of_nonneg hy_nonneg
    have hsum_y : s + |x - t + s| = 2 * s - (t - x) := by rw [habs_y]; ring
    have hdiff_y : s - |x - t + s| = t - x := by rw [habs_y]; ring
    have hstrip_y : s - |x - t + s| ≤ R := by rw [hdiff_y]; exact htxR
    have hw_s : (charNormWeight R a (x - t + s) s) ^ (-p) ≤ W := by
      rw [charNormWeight_rpow_neg_of_strip hR hs0 hstrip_y, hsum_y]
      dsimp [W]
      split_ifs with ha_pos ha0
      · exact le_rfl
      · have hlog : Real.log (2 * s - (t - x) + 2 * R) ≤ Real.log (t + x + 2 * R) :=
          Real.log_le_log (by linarith) (by linarith)
        exact Real.rpow_le_rpow (Real.log_nonneg (by linarith)) hlog hp0.le
      · have ha_neg : a < 0 := lt_of_le_of_ne (not_lt.mp ha_pos) ha0
        have hap : 0 < -a * p := mul_pos (neg_pos.mpr ha_neg) hp0
        exact Real.rpow_le_rpow (by linarith) (by linarith) hap.le
    have hw_if :
        (if |x - t + s| ≤ s + R then (charNormWeight R a (x - t + s) s) ^ (-p) else 0) ≤ W := by
      split_ifs
      · exact hw_s
      · exact hW_nonneg
    have hK := charKernel_upper a b (x - t + s) s hs0
    rw [add_assoc 1 s _, hsum_y, hdiff_y,
      show (2 : ℝ) ^ |1 + a| * (3 : ℝ) ^ |1 + b| = Kab from rfl, ← add_sub_assoc] at hK
    have hb_le : (1 + |t - x|) ^ (-(1 + b)) ≤ Kb := by
      dsimp [Kb]
      rcases le_total (-(1 + b)) 0 with hexp | hexp
      · exact (Real.rpow_le_one_of_one_le_of_nonpos (by linarith [abs_nonneg (t - x)]) hexp).trans
          (le_max_left _ _)
      · have habs_le : |t - x| ≤ R := abs_le.mpr ⟨by linarith, by linarith⟩
        exact (Real.rpow_le_rpow (by linarith [abs_nonneg (t - x)]) (by linarith) hexp).trans
          (le_max_right _ _)
    calc
      (if |x - t + s| ≤ s + R then (charNormWeight R a (x - t + s) s) ^ (-p) else 0) *
          charKernel a b (x - t + s) s
        ≤ W * (Kab * ((1 + 2 * s - (t - x)) ^ (-(1 + a)) *
            (1 + |t - x|) ^ (-(1 + b)))) :=
          mul_le_mul hw_if hK (charKernel_nonneg a b _ s) hW_nonneg
      _ ≤ W * (Kab * ((1 + 2 * s - (t - x)) ^ (-(1 + a)) * Kb)) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hKab.le) hW_nonneg
          exact mul_le_mul_of_nonneg_left hb_le (Real.rpow_nonneg (by linarith) _)
      _ = Kab * Kb * W * (1 + 2 * s - (t - x)) ^ (-(1 + a)) := by ring
  have hnot_cone : ¬ (R < t - x) := not_lt.mpr htxR
  rcases lt_trichotomy a 0 with ha_neg | rfl | ha_pos
  · have hnot0 : ¬ (0 < a) := not_lt.mpr ha_neg.le
    rw [ite_eq_right hnot0, ite_eq_right ha_neg.ne]
    have hw_eq : charNormWeight R a x t = (t + x + R) ^ a := by
      rw [charNormWeight_def]
      simp only [abs_of_nonneg hx, ite_eq_right hnot_cone, ite_eq_right hnot0,
        ite_eq_right ha_neg.ne]
    have hW_eq : W = (t + x + R) ^ (-a * p) := by
      dsimp [W]; rw [ite_eq_right hnot0, ite_eq_right ha_neg.ne]
    have hap : 0 < -a * p := mul_pos (neg_pos.mpr ha_neg) hp0
    have hW_T : (t + x + R) ^ (-a * p) ≤ 2 ^ (-a * p) * lifespanWeightE p a b R T := by
      have h1 : (t + x + R) ^ (-a * p) ≤ (2 * (T + 2 * R)) ^ (-a * p) :=
        Real.rpow_le_rpow (by linarith) (by linarith) hap.le
      rw [Real.mul_rpow (by norm_num) (by linarith)] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left
        (rpow_neg_mul_le_lifespanWeightE (b := b) ha_neg hp hR hT) (by positivity))
    have hcore : (t + x + R) ^ a * ∫ s in A..t, (1 + 2 * s - (t - x)) ^ (-(1 + a)) ≤
        if -1 < a then (2 * (-a))⁻¹ else 1 := by
      rcases lt_trichotomy (-1) a with ha1 | ha1 | ha1
      · rw [ite_eq_left ha1]
        have hint_a := integral_one_add_two_mul_sub_rpow_of_lt_one (q := 1 + a)
          (by linarith) hAt huA
        rw [huB] at hint_a
        have hexp : 1 - (1 + a) = -a := by ring
        rw [hexp] at hint_a
        have hpow : (t + x + R) ^ a * (1 + t + x) ^ (-a) ≤ 1 := by
          have h1 : (1 + t + x) ^ (-a) ≤ (t + x + R) ^ (-a) :=
            Real.rpow_le_rpow (by linarith) (by linarith) (by linarith)
          calc
            (t + x + R) ^ a * (1 + t + x) ^ (-a)
              ≤ (t + x + R) ^ a * (t + x + R) ^ (-a) :=
                mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg (by linarith) _)
            _ = 1 := by rw [← Real.rpow_add (by linarith), add_neg_cancel, Real.rpow_zero]
        calc
          (t + x + R) ^ a * ∫ s in A..t, (1 + 2 * s - (t - x)) ^ (-(1 + a))
            ≤ (t + x + R) ^ a * ((2 * (-a))⁻¹ * (1 + t + x) ^ (-a)) :=
              mul_le_mul_of_nonneg_left hint_a (Real.rpow_nonneg (by linarith) _)
          _ = (2 * (-a))⁻¹ * ((t + x + R) ^ a * (1 + t + x) ^ (-a)) := by ring
          _ ≤ (2 * (-a))⁻¹ * 1 :=
              mul_le_mul_of_nonneg_left hpow (inv_nonneg.mpr (by linarith))
          _ = (2 * (-a))⁻¹ := mul_one _
      · rw [ite_eq_right (not_lt.mpr ha1.ge), ← ha1]
        have hexp : -(1 + (-1 : ℝ)) = 0 := by ring
        simp_rw [hexp, Real.rpow_zero, intervalIntegral.integral_const, smul_eq_mul, mul_one]
        have htA : t - A ≤ t + x + R := by linarith
        calc
          (t + x + R) ^ (-1 : ℝ) * (t - A)
            ≤ (t + x + R) ^ (-1 : ℝ) * (t + x + R) :=
              mul_le_mul_of_nonneg_left htA (Real.rpow_nonneg (by linarith) _)
          _ = 1 := by
              rw [Real.rpow_neg_one, inv_mul_cancel₀ (by linarith)]
      · rw [ite_eq_right (not_lt.mpr ha1.le)]
        have hint_lhs_a : IntervalIntegrable
            (fun s : ℝ ↦ (1 + 2 * s - (t - x)) ^ (-(1 + a))) volume A t :=
          ((continuousOn_one_add_two_mul_sub (t - x) (Set.Icc A t)).rpow_const
            (fun s hs ↦ Or.inl
              (by rw [Set.mem_Icc] at hs; linarith [hs.1]))).intervalIntegrable_of_Icc hAt
        have hint_rhs_a : IntervalIntegrable
            (fun _ : ℝ ↦ (1 + t + x) ^ (-(1 + a))) volume A t :=
          intervalIntegrable_const
        have hle_a : ∫ s in A..t, (1 + 2 * s - (t - x)) ^ (-(1 + a)) ≤
            (t - A) * (1 + t + x) ^ (-(1 + a)) := by
          refine (integral_mono_on_Ioc hAt hint_lhs_a hint_rhs_a fun s hs ↦ ?_).trans_eq ?_
          · exact Real.rpow_le_rpow (by linarith [hs.1]) (by linarith [hs.2]) (by linarith)
          · simp [smul_eq_mul]
        have htA_le : t - A ≤ 1 + t + x := by linarith
        have hpow : (t + x + R) ^ a * (1 + t + x) ^ (-a) ≤ 1 := by
          have h1 : (1 + t + x) ^ (-a) ≤ (t + x + R) ^ (-a) :=
            Real.rpow_le_rpow (by linarith) (by linarith) (by linarith)
          calc
            (t + x + R) ^ a * (1 + t + x) ^ (-a)
              ≤ (t + x + R) ^ a * (t + x + R) ^ (-a) :=
                mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg (by linarith) _)
            _ = 1 := by rw [← Real.rpow_add (by linarith), add_neg_cancel, Real.rpow_zero]
        calc
          (t + x + R) ^ a * ∫ s in A..t, (1 + 2 * s - (t - x)) ^ (-(1 + a))
            ≤ (t + x + R) ^ a * ((1 + t + x) ^ (1 : ℝ) * (1 + t + x) ^ (-(1 + a))) := by
              refine mul_le_mul_of_nonneg_left (hle_a.trans ?_) (Real.rpow_nonneg (by linarith) _)
              rw [Real.rpow_one]
              exact mul_le_mul_of_nonneg_right htA_le (Real.rpow_nonneg (by linarith) _)
          _ = (t + x + R) ^ a * (1 + t + x) ^ (-a) := by
              rw [← Real.rpow_add (by linarith)]
              congr 2
              ring
          _ ≤ 1 := hpow
    calc
      charNormWeight R a x t *
          ∫ s in A..t,
            (if |x - t + s| ≤ s + R then (charNormWeight R a (x - t + s) s) ^ (-p) else 0) *
              charKernel a b (x - t + s) s
        ≤ (t + x + R) ^ a * (Kab * Kb * (t + x + R) ^ (-a * p) *
            ∫ s in A..t, (1 + 2 * s - (t - x)) ^ (-(1 + a))) := by
          rw [hw_eq, ← hW_eq]
          exact mul_le_mul_of_nonneg_left hmono (Real.rpow_nonneg (by linarith) _)
      _ = Kab * Kb * (((t + x + R) ^ a *
            ∫ s in A..t, (1 + 2 * s - (t - x)) ^ (-(1 + a))) *
            (t + x + R) ^ (-a * p)) := by ring
      _ ≤ Kab * Kb * ((if -1 < a then (2 * (-a))⁻¹ else 1) *
            (2 ^ (-a * p) * lifespanWeightE p a b R T)) := by
          refine mul_le_mul_of_nonneg_left ?_ (mul_pos hKab hKb).le
          exact mul_le_mul hcore hW_T (Real.rpow_nonneg (by linarith) _)
            (by split_ifs with ha1
                · exact inv_nonneg.mpr (by linarith)
                · exact zero_le_one)
      _ = Kab * Kb * ((if -1 < a then (2 * (-a))⁻¹ else 1) * 2 ^ (-a * p)) *
            lifespanWeightE p a b R T := by ring
  · simp only [lt_irrefl, ↓reduceIte, add_zero]
    have hw_eq : charNormWeight R 0 x t = (Real.log (t + x + 2 * R))⁻¹ := by
      rw [charNormWeight_def]
      simp only [abs_of_nonneg hx, ite_eq_right hnot_cone, lt_irrefl, ↓reduceIte]
    have hW_eq : W = (Real.log (t + x + 2 * R)) ^ p := by
      dsimp [W]; simp only [lt_irrefl, ↓reduceIte]
    have hlog_pos : 0 < Real.log (t + x + 2 * R) := Real.log_pos (by linarith)
    have hint_1 := integral_one_add_two_mul_sub_rpow_of_eq_one hAt huA
    rw [huB] at hint_1
    have hlog_le : Real.log (1 + t + x) ≤ Real.log (t + x + 2 * R) :=
      Real.log_le_log (by linarith) (by linarith)
    have hE0 := log_rpow_le_lifespanWeightE (b := b) hp hR hT ht htT hx hxR
    have hexp0 : -(1 + (0 : ℝ)) = -1 := by ring
    simp_rw [hexp0] at hmono
    calc
      charNormWeight R 0 x t *
          ∫ s in A..t,
            (if |x - t + s| ≤ s + R then (charNormWeight R 0 (x - t + s) s) ^ (-p) else 0) *
              charKernel 0 b (x - t + s) s
        ≤ (Real.log (t + x + 2 * R))⁻¹ * (Kab * Kb * (Real.log (t + x + 2 * R)) ^ p *
            ∫ s in A..t, (1 + 2 * s - (t - x)) ^ (-1 : ℝ)) := by
          rw [hw_eq, ← hW_eq]
          exact mul_le_mul_of_nonneg_left hmono (inv_nonneg.mpr hlog_pos.le)
      _ ≤ (Real.log (t + x + 2 * R))⁻¹ * (Kab * Kb * (Real.log (t + x + 2 * R)) ^ p *
            (2⁻¹ * Real.log (t + x + 2 * R))) := by
          refine mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left ?_
              (mul_nonneg (mul_pos hKab hKb).le (Real.rpow_nonneg hlog_pos.le _)))
            (inv_nonneg.mpr hlog_pos.le)
          exact hint_1.trans (mul_le_mul_of_nonneg_left hlog_le (by norm_num))
      _ = Kab * Kb * 2⁻¹ *
            (((Real.log (t + x + 2 * R))⁻¹ * Real.log (t + x + 2 * R)) *
              (Real.log (t + x + 2 * R)) ^ p) := by ring
      _ = Kab * Kb * 2⁻¹ * (Real.log (t + x + 2 * R)) ^ p := by
          rw [inv_mul_cancel₀ hlog_pos.ne', one_mul]
      _ ≤ Kab * Kb * 2⁻¹ *
            ((if -p ≤ b then 2 ^ p else (p / (-p - b)) ^ p * 2 ^ (-p - b)) *
              lifespanWeightE p 0 b R T) :=
          mul_le_mul_of_nonneg_left hE0 (mul_nonneg (mul_pos hKab hKb).le (by norm_num))
      _ = 2 ^ |(1 : ℝ)| * 3 ^ |1 + b| * max 1 ((1 + R) ^ (-(1 + b))) *
            (2⁻¹ *
              (if -p ≤ b then 2 ^ p else (p / (-p - b)) ^ p * 2 ^ (-p - b))) *
            lifespanWeightE p 0 b R T := by
          dsimp [Kab, Kb]
          ring
  · rw [ite_eq_left ha_pos]
    have hw_eq : charNormWeight R a x t = 1 := by
      rw [charNormWeight_def]
      simp only [abs_of_nonneg hx, ite_eq_right hnot_cone, ite_eq_left ha_pos]
    have hW_eq : W = 1 := by dsimp [W]; rw [ite_eq_left ha_pos]
    have hint_a := integral_one_add_two_mul_sub_rpow_of_one_lt (q := 1 + a)
      (by linarith) hAt huA
    have hexp : 1 + a - 1 = a := by ring
    rw [hexp] at hint_a
    calc
      charNormWeight R a x t *
          ∫ s in A..t,
            (if |x - t + s| ≤ s + R then (charNormWeight R a (x - t + s) s) ^ (-p) else 0) *
              charKernel a b (x - t + s) s
        ≤ 1 * (Kab * Kb * W * ∫ s in A..t, (1 + 2 * s - (t - x)) ^ (-(1 + a))) := by
          rw [hw_eq]
          exact mul_le_mul_of_nonneg_left hmono zero_le_one
      _ = Kab * Kb * 1 * ∫ s in A..t, (1 + 2 * s - (t - x)) ^ (-(1 + a)) := by
          rw [hW_eq, one_mul]
      _ ≤ Kab * Kb * (2 * a)⁻¹ * 1 := by
          simpa [mul_assoc] using mul_le_mul_of_nonneg_left hint_a (mul_pos hKab hKb).le
      _ ≤ Kab * Kb * (2 * a)⁻¹ * lifespanWeightE p a b R T :=
          mul_le_mul_of_nonneg_left hE (by positivity)

end

end Papers.arxiv_2211_12295

end
