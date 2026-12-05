module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nilay Duruk Mutlubas, Igor Leite Freire,
   "The Cauchy problem and continuation of periodic solutions for a generalized Camassa-Holm
   equation", arXiv:2202.07110, https://arxiv.org/abs/2202.07110, DOI:
   https://doi.org/10.1080/00036811.2022.2057304. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.TorusSobolev.PeriodicMollifier

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Uniform $L^2([0, 1])$ Periodic Convolution and Friedrichs Commutator Bounds

This module proves uniform-in-`ε` (valid for all `0 < ε`, with no small-`ε` restriction)
$L^2([0, 1])$ bounds for truncated periodic kernel convolutions, the periodic Friedrichs
mollifier `realPeriodicMollify`, and its commutator with $C^1$ coefficients.
-/

public section

noncomputable section

namespace Papers.arxiv_2202_07110

open Filter MeasureTheory Metric Set Topology
open UnitAddTorus
open scoped ContDiff Interval Real

private lemma intervalIntegral_mul_sq_le {a b : ℝ} {u v : ℝ → ℝ}
    (hu : IntervalIntegrable (fun z ↦ u z ^ 2) volume a b)
    (hv : IntervalIntegrable (fun z ↦ v z ^ 2) volume a b)
    (huv : IntervalIntegrable (fun z ↦ u z * v z) volume a b) (hab : a ≤ b) :
    (∫ z in a..b, u z * v z) ^ 2 ≤
      (∫ z in a..b, u z ^ 2) * ∫ z in a..b, v z ^ 2 := by
  set U2 := ∫ z in a..b, u z ^ 2
  set V2 := ∫ z in a..b, v z ^ 2
  set UV := ∫ z in a..b, u z * v z
  have hU2_nn : 0 ≤ U2 := intervalIntegral.integral_nonneg hab fun _ _ ↦ sq_nonneg _
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * U2 - 2 * t * UV + V2 := fun t ↦ by
    have heq : (fun z ↦ (t * u z - v z) ^ 2) =
        fun z ↦ t ^ 2 * u z ^ 2 - 2 * t * (u z * v z) + v z ^ 2 := funext fun z ↦ by ring
    have hi : IntervalIntegrable (fun z ↦ (t * u z - v z) ^ 2) volume a b := by
      rw [heq]
      exact ((hu.const_mul (t ^ 2)).sub (huv.const_mul (2 * t))).add hv
    have hnn : 0 ≤ ∫ z in a..b, (t * u z - v z) ^ 2 :=
      intervalIntegral.integral_nonneg hab fun _ _ ↦ sq_nonneg _
    have hid : ∫ z in a..b, (t * u z - v z) ^ 2 = t ^ 2 * U2 - 2 * t * UV + V2 := by
      rw [heq, intervalIntegral.integral_add ((hu.const_mul _).sub (huv.const_mul _)) hv,
        intervalIntegral.integral_sub (hu.const_mul _) (huv.const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    linarith
  rcases eq_or_lt_of_le hU2_nn with h0 | hpos
  · have hUV : UV = 0 := by
      by_contra hne
      have hbad := hquad ((V2 + 1) / (2 * UV))
      rw [← h0, mul_zero, zero_sub] at hbad
      have hmul : 2 * ((V2 + 1) / (2 * UV)) * UV = V2 + 1 := by field_simp [hne]
      nlinarith
    rw [hUV, ← h0]; simp
  · have hbad := hquad (UV / U2)
    have hmul : (UV / U2) ^ 2 * U2 - 2 * (UV / U2) * UV + V2 = V2 - UV ^ 2 / U2 := by
      field_simp [hpos.ne']; ring
    rw [hmul] at hbad
    have h2 : (V2 - UV ^ 2 / U2) * U2 = U2 * V2 - UV ^ 2 := by field_simp [hpos.ne']
    nlinarith [mul_le_mul_of_nonneg_right hbad hpos.le, h2]

private lemma intervalIntegrable_sub_left {f : ℝ → ℝ} (hf : LocallyIntegrable f volume)
    (a b x : ℝ) : IntervalIntegrable (fun z ↦ f (x - z)) volume a b := by
  have hloc : IntervalIntegrable f volume (x - a) (x - b) :=
    intervalIntegrable_iff.mpr
      ((hf.integrableOn_isCompact isCompact_uIcc).mono_set Set.uIoc_subset_uIcc)
  simpa only [sub_sub_cancel] using hloc.comp_sub_left x

private lemma locallyIntegrable_abs {f : ℝ → ℝ} (hf : LocallyIntegrable f volume) :
    LocallyIntegrable (fun x ↦ |f x|) volume := fun x ↦ by
  obtain ⟨s, hs, hi⟩ := hf x
  exact ⟨s, hs, by simpa only [IntegrableOn, Real.norm_eq_abs] using hi.norm⟩

private lemma locallyIntegrable_continuous_mul {a f : ℝ → ℝ} (ha : Continuous a)
    (hf : LocallyIntegrable f volume) : LocallyIntegrable (fun x ↦ a x * f x) volume := fun x ↦ by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := x - 1) (b := x + 1)).bddAbove_image ha.abs.continuousOn
  have hi : IntegrableOn f (Icc (x - 1) (x + 1)) volume :=
    hf.integrableOn_isCompact isCompact_Icc
  refine ⟨Icc (x - 1) (x + 1), Icc_mem_nhds (by linarith) (by linarith), ?_⟩
  refine (hi.norm.const_mul (max M 0)).mono'
    (ha.aestronglyMeasurable.mul hi.aestronglyMeasurable)
    (ae_restrict_of_forall_mem measurableSet_Icc fun y hy ↦ ?_)
  calc ‖a y * f y‖
      = |a y| * |f y| := by rw [Real.norm_eq_abs, abs_mul]
    _ ≤ max M 0 * ‖f y‖ := by
        rw [Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right
          ((hM ⟨y, hy, rfl⟩).trans (le_max_left _ _)) (abs_nonneg _)

/-- Uniform $L^2([0, 1])$ bound for periodic kernel convolution, valid for all `0 < ε`. -/
theorem intervalIntegral_sq_periodicKernelConv_le {K f : ℝ → ℝ} (hK : Continuous K)
    (hper : Function.Periodic f 1) (hf : LocallyIntegrable f volume)
    (hf2 : LocallyIntegrable (fun x ↦ f x ^ 2) volume) {ε : ℝ} (hε : 0 < ε) :
    ∫ x in (0 : ℝ)..1, periodicKernelConv K ε f x ^ 2 ≤
      (∫ z in (-ε)..ε, |K z|) ^ 2 * ∫ x in (0 : ℝ)..1, f x ^ 2 := by
  have hle : -ε ≤ ε := by linarith
  have hf_abs : LocallyIntegrable (fun x ↦ |f x|) volume := locallyIntegrable_abs hf
  have hpt : ∀ x : ℝ, periodicKernelConv K ε f x ^ 2 ≤
      (∫ z in (-ε)..ε, |K z|) *
        periodicKernelConv (fun z ↦ |K z|) ε (fun y ↦ f y ^ 2) x := fun x ↦ by
    rw [periodicKernelConv_apply, periodicKernelConv_apply]
    have habs_int :
        |∫ z in (-ε)..ε, K z * f (x - z)| ≤ ∫ z in (-ε)..ε, |K z * f (x - z)| :=
      intervalIntegral.abs_integral_le_integral_abs hle
    have hsq1 : (∫ z in (-ε)..ε, K z * f (x - z)) ^ 2 ≤
        (∫ z in (-ε)..ε, |K z * f (x - z)|) ^ 2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) habs_int 2
    have hu_eq : (fun z ↦ Real.sqrt |K z| ^ 2) = fun z ↦ |K z| :=
      funext fun z ↦ Real.sq_sqrt (abs_nonneg _)
    have hv_eq : (fun z ↦ (Real.sqrt |K z| * |f (x - z)|) ^ 2) =
        fun z ↦ |K z| * f (x - z) ^ 2 :=
      funext fun z ↦ by rw [mul_pow, Real.sq_sqrt (abs_nonneg _), sq_abs]
    have huv_eq : (fun z ↦ Real.sqrt |K z| * (Real.sqrt |K z| * |f (x - z)|)) =
        fun z ↦ |K z| * |f (x - z)| :=
      funext fun z ↦ by rw [← mul_assoc, Real.mul_self_sqrt (abs_nonneg _)]
    have hcs := intervalIntegral_mul_sq_le
      (u := fun z ↦ Real.sqrt |K z|) (v := fun z ↦ Real.sqrt |K z| * |f (x - z)|)
      (by rw [hu_eq]; exact hK.abs.intervalIntegrable (-ε) ε)
      (by
        rw [hv_eq]
        exact (intervalIntegrable_sub_left hf2 (-ε) ε x).continuousOn_mul hK.abs.continuousOn)
      (by
        rw [huv_eq]
        exact (intervalIntegrable_sub_left hf_abs (-ε) ε x).continuousOn_mul hK.abs.continuousOn)
      hle
    have heq_uv : ∫ z in (-ε)..ε, |K z * f (x - z)| =
        ∫ z in (-ε)..ε, Real.sqrt |K z| * (Real.sqrt |K z| * |f (x - z)|) :=
      intervalIntegral.integral_congr fun z _ ↦ by
        rw [← mul_assoc, Real.mul_self_sqrt (abs_nonneg _), abs_mul]
    have heq_u2 : ∫ z in (-ε)..ε, Real.sqrt |K z| ^ 2 = ∫ z in (-ε)..ε, |K z| := by
      rw [hu_eq]
    have heq_v2 : ∫ z in (-ε)..ε, (Real.sqrt |K z| * |f (x - z)|) ^ 2 =
        ∫ z in (-ε)..ε, |K z| * f (x - z) ^ 2 := by
      rw [hv_eq]
    rw [heq_uv] at hsq1
    rw [heq_u2, heq_v2] at hcs
    exact hsq1.trans hcs
  have hprod1 := integrable_periodicKernelConv_prod hK hf (locallyIntegrable_const 1) hε
  have hprod2 := integrable_periodicKernelConv_prod hK.abs hf2 (locallyIntegrable_const 1) hε
  have hae1 : AEStronglyMeasurable (periodicKernelConv K ε f) (volume.restrict (Ioc 0 1)) := by
    have hleft := hprod1.integral_prod_left.aestronglyMeasurable
    refine hleft.congr (ae_restrict_of_forall_mem measurableSet_Ioc fun x _ ↦ ?_)
    simp only [periodicKernelConv_apply, intervalIntegral.integral_of_le hle]
    exact setIntegral_congr_fun measurableSet_Ioc fun z _ ↦ mul_one _
  have hint_rhs : IntervalIntegrable
      (fun x ↦ (∫ z in (-ε)..ε, |K z|) *
        periodicKernelConv (fun z ↦ |K z|) ε (fun y ↦ f y ^ 2) x) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    have hleft := hprod2.integral_prod_left.const_mul (∫ z in (-ε)..ε, |K z|)
    refine hleft.congr (ae_restrict_of_forall_mem measurableSet_Ioc fun x _ ↦ ?_)
    dsimp only; simp only [periodicKernelConv_apply, intervalIntegral.integral_of_le hle]
    exact congrArg ((∫ z in Ioc (-ε) ε, |K z|) * ·)
      (setIntegral_congr_fun measurableSet_Ioc fun z _ ↦ mul_one _)
  have hint_lhs : IntervalIntegrable (fun x ↦ periodicKernelConv K ε f x ^ 2) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    refine ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1 hint_rhs).mono'
      (hae1.pow 2) (ae_restrict_of_forall_mem measurableSet_Ioc fun x _ ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hpt x
  calc ∫ x in (0 : ℝ)..1, periodicKernelConv K ε f x ^ 2
      ≤ ∫ x in (0 : ℝ)..1, (∫ z in (-ε)..ε, |K z|) *
          periodicKernelConv (fun z ↦ |K z|) ε (fun y ↦ f y ^ 2) x :=
        intervalIntegral.integral_mono_on zero_le_one hint_lhs hint_rhs fun x _ ↦ hpt x
    _ = (∫ z in (-ε)..ε, |K z|) *
          ∫ x in (0 : ℝ)..1, periodicKernelConv (fun z ↦ |K z|) ε (fun y ↦ f y ^ 2) x * 1 := by
        simp_rw [mul_one, intervalIntegral.integral_const_mul]
    _ = (∫ z in (-ε)..ε, |K z|) *
          ∫ z in (-ε)..ε, |K z| * ∫ x in (0 : ℝ)..1, f (x - z) ^ 2 * 1 := by
        rw [intervalIntegral_periodicKernelConv_mul hK.abs hf2 (locallyIntegrable_const 1) hε]
    _ = (∫ z in (-ε)..ε, |K z|) ^ 2 * ∫ x in (0 : ℝ)..1, f x ^ 2 := by
        have hper2 : Function.Periodic (fun y ↦ f y ^ 2) 1 := fun y ↦ by
          dsimp only; rw [hper y]
        have hshift : ∀ z : ℝ, ∫ x in (0 : ℝ)..1, f (x - z) ^ 2 * 1 =
            ∫ x in (0 : ℝ)..1, f x ^ 2 := fun z ↦ by
          simp_rw [mul_one]
          have hsub := intervalIntegral.integral_comp_sub_right
            (f := fun y ↦ f y ^ 2) z (a := 0) (b := 1)
          simp only [zero_sub] at hsub; rw [hsub]
          simpa only [neg_add_eq_sub, zero_add] using hper2.intervalIntegral_add_eq (-z) 0
        simp_rw [hshift, intervalIntegral.integral_mul_const]
        ring

/-- Uniform $L^2([0, 1])$ contraction of `realPeriodicMollify` valid for all `ε : ℝ`. -/
theorem intervalIntegral_sq_realPeriodicMollify_le {f : ℝ → ℝ} (hper : Function.Periodic f 1)
    (hf : LocallyIntegrable f volume) (hf2 : LocallyIntegrable (fun x ↦ f x ^ 2) volume)
    (ε : ℝ) :
    ∫ x in (0 : ℝ)..1, realPeriodicMollify ε f x ^ 2 ≤ ∫ x in (0 : ℝ)..1, f x ^ 2 := by
  by_cases hε : 0 < ε
  · have hm : realPeriodicMollify ε f = periodicKernelConv (periodicMollifyKernel ε) ε f := by
      ext x; simp only [realPeriodicMollify_apply, hε, ↓reduceIte, periodicKernelConv_apply]
    have hk : ∫ z in (-ε)..ε, |periodicMollifyKernel ε z| = 1 := by
      have heq : ∫ z in (-ε)..ε, |periodicMollifyKernel ε z| =
          ∫ z in (-ε)..ε, periodicMollifyKernel ε z :=
        intervalIntegral.integral_congr fun z _ ↦ abs_of_nonneg (periodicMollifyKernel_nonneg ε z)
      rw [heq, intervalIntegral_periodicMollifyKernel hε]
    rw [hm]
    simpa only [hk, one_pow, one_mul] using
      intervalIntegral_sq_periodicKernelConv_le
        (contDiff_periodicMollifyKernel ε).continuous hper hf hf2 hε
  · have h0 : ∀ x, realPeriodicMollify ε f x = 0 := fun x ↦ by
      simp only [realPeriodicMollify_apply, hε, ↓reduceIte]
    simp_rw [h0]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      intervalIntegral.integral_zero]
    exact intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _

/-- Uniform $L^2([0, 1])$ Friedrichs commutator bound valid for all `ε : ℝ`. -/
theorem exists_const_commutator_L2_le :
    ∃ C > 0, ∀ {a f : ℝ → ℝ} {L : ℝ}, ContDiff ℝ 1 a → 0 ≤ L → (∀ y, |deriv a y| ≤ L) →
      Function.Periodic f 1 → LocallyIntegrable f volume →
      LocallyIntegrable (fun x ↦ f x ^ 2) volume → ∀ ε : ℝ,
      ∫ x in (0 : ℝ)..1,
        (realPeriodicMollifyDeriv ε (fun y ↦ a y * f y) x -
          a x * realPeriodicMollifyDeriv ε f x) ^ 2 ≤
        (C * L) ^ 2 * ∫ x in (0 : ℝ)..1, f x ^ 2 := by
  obtain ⟨C, hC0, hC⟩ := exists_const_integral_abs_mul_deriv_periodicMollifyKernel
  refine ⟨C, hC0, fun {a f L} ha hL0 hL hper hf hf2 ε ↦ ?_⟩
  by_cases hε : 0 < ε
  · have hle : -ε ≤ ε := by linarith
    have hf_abs : LocallyIntegrable (fun x ↦ |f x|) volume := locallyIntegrable_abs hf
    have haf : LocallyIntegrable (fun y ↦ a y * f y) volume :=
      locallyIntegrable_continuous_mul ha.continuous hf
    have hadiff : Differentiable ℝ a := ha.differentiable one_ne_zero
    have hcont_k : Continuous (deriv (periodicMollifyKernel ε)) :=
      ((contDiff_periodicMollifyKernel ε).of_le
        (mod_cast (le_top : (1 : ℕ∞) ≤ ⊤))).continuous_deriv le_rfl
    let K₁ : ℝ → ℝ := fun z ↦ L * |z * deriv (periodicMollifyKernel ε) z|
    have hK₁_cont : Continuous K₁ :=
      continuous_const.mul ((continuous_id.mul hcont_k).abs)
    have hpt : ∀ x : ℝ,
        (realPeriodicMollifyDeriv ε (fun y ↦ a y * f y) x -
          a x * realPeriodicMollifyDeriv ε f x) ^ 2 ≤
          periodicKernelConv K₁ ε (fun y ↦ |f y|) x ^ 2 := fun x ↦ by
      have hi1 : IntervalIntegrable
          (fun z ↦ deriv (periodicMollifyKernel ε) z * (a (x - z) * f (x - z)))
          volume (-ε) ε := by
        simpa only [mul_comm (a _)] using
          (intervalIntegrable_sub_left haf (-ε) ε x).continuousOn_mul hcont_k.continuousOn
      have hi2 : IntervalIntegrable
          (fun z ↦ a x * (deriv (periodicMollifyKernel ε) z * f (x - z))) volume (-ε) ε :=
        ((intervalIntegrable_sub_left hf (-ε) ε x).continuousOn_mul
          hcont_k.continuousOn).const_mul (a x)
      have hdiff :
          realPeriodicMollifyDeriv ε (fun y ↦ a y * f y) x - a x * realPeriodicMollifyDeriv ε f x =
            ∫ z in (-ε)..ε,
              deriv (periodicMollifyKernel ε) z * (a (x - z) - a x) * f (x - z) := by
        simp only [realPeriodicMollifyDeriv_apply, hε, ↓reduceIte]
        rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub hi1 hi2]
        refine intervalIntegral.integral_congr fun z _ ↦ ?_; ring
      have habs :
          |realPeriodicMollifyDeriv ε (fun y ↦ a y * f y) x -
            a x * realPeriodicMollifyDeriv ε f x| ≤
            periodicKernelConv K₁ ε (fun y ↦ |f y|) x := by
        rw [hdiff, periodicKernelConv_apply]
        have habs1 :
            |∫ z in (-ε)..ε,
                deriv (periodicMollifyKernel ε) z * (a (x - z) - a x) * f (x - z)| ≤
              ∫ z in (-ε)..ε,
                |deriv (periodicMollifyKernel ε) z * (a (x - z) - a x) * f (x - z)| :=
          intervalIntegral.abs_integral_le_integral_abs hle
        have hmono1 : IntervalIntegrable
            (fun z ↦ |deriv (periodicMollifyKernel ε) z * (a (x - z) - a x) * f (x - z)|)
            volume (-ε) ε := by
          have hsub_c :
              Continuous (fun z ↦ deriv (periodicMollifyKernel ε) z * (a (x - z) - a x)) :=
            hcont_k.mul ((ha.continuous.comp (continuous_const.sub continuous_id)).sub
              continuous_const)
          exact ((intervalIntegrable_sub_left hf (-ε) ε x).continuousOn_mul
            hsub_c.continuousOn).abs
        have hmono2 : IntervalIntegrable (fun z ↦ K₁ z * |f (x - z)|) volume (-ε) ε :=
          (intervalIntegrable_sub_left hf_abs (-ε) ε x).continuousOn_mul hK₁_cont.continuousOn
        refine habs1.trans (intervalIntegral.integral_mono_on hle hmono1 hmono2 fun z _ ↦ ?_)
        have hmvt : |a (x - z) - a x| ≤ L * |z| := by
          have hmv := convex_univ.norm_image_sub_le_of_norm_deriv_le
            (fun y _ ↦ hadiff y) (fun y _ ↦ by simpa only [Real.norm_eq_abs] using hL y)
            (mem_univ x) (mem_univ (x - z))
          simpa only [Real.norm_eq_abs, show x - z - x = -z by ring, abs_neg] using hmv
        calc |deriv (periodicMollifyKernel ε) z * (a (x - z) - a x) * f (x - z)|
            = |deriv (periodicMollifyKernel ε) z| * |a (x - z) - a x| * |f (x - z)| := by
              rw [abs_mul, abs_mul]
          _ ≤ |deriv (periodicMollifyKernel ε) z| * (L * |z|) * |f (x - z)| := by gcongr
          _ = K₁ z * |f (x - z)| := by dsimp only [K₁]; rw [abs_mul]; ring
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) habs 2
    have hK₁_int : ∫ z in (-ε)..ε, |K₁ z| ≤ C * L := by
      have hpos : ∀ z, |K₁ z| = L * |z * deriv (periodicMollifyKernel ε) z| := fun z ↦ by
        dsimp only [K₁]
        rw [abs_mul, abs_of_nonneg hL0, abs_abs]
      simp_rw [hpos, intervalIntegral.integral_const_mul]
      exact (mul_le_mul_of_nonneg_left (hC hε) hL0).trans_eq (mul_comm _ _)
    have hper_abs : Function.Periodic (fun y ↦ |f y|) 1 := fun y ↦ by dsimp only; rw [hper y]
    have hf2_abs : LocallyIntegrable (fun x ↦ |f x| ^ 2) volume :=
      hf2.congr (Eventually.of_forall fun x ↦ (sq_abs (f x)).symm)
    have hconv := intervalIntegral_sq_periodicKernelConv_le hK₁_cont hper_abs hf_abs hf2_abs hε
    have hint_l : IntervalIntegrable
        (fun x ↦ (realPeriodicMollifyDeriv ε (fun y ↦ a y * f y) x -
          a x * realPeriodicMollifyDeriv ε f x) ^ 2) volume 0 1 := by
      have hc1 : Continuous fun x ↦ realPeriodicMollifyDeriv ε (fun y ↦ a y * f y) x :=
        continuous_realPeriodicMollifyDeriv ε haf
      have hc2 : Continuous fun x ↦ a x * realPeriodicMollifyDeriv ε f x :=
        ha.continuous.mul (continuous_realPeriodicMollifyDeriv ε hf)
      exact ((hc1.sub hc2).pow 2).intervalIntegrable 0 1
    have hint_r : IntervalIntegrable
        (fun x ↦ periodicKernelConv K₁ ε (fun y ↦ |f y|) x ^ 2) volume 0 1 := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
      have hleft := (integrable_periodicKernelConv_prod hK₁_cont.abs hf2_abs
        (locallyIntegrable_const 1) hε).integral_prod_left.const_mul (∫ z in (-ε)..ε, |K₁ z|)
      have hpt2 : ∀ x, periodicKernelConv K₁ ε (fun y ↦ |f y|) x ^ 2 ≤
          (∫ z in (-ε)..ε, |K₁ z|) *
            periodicKernelConv (fun z ↦ |K₁ z|) ε (fun y ↦ |f y| ^ 2) x := fun x ↦ by
        rw [periodicKernelConv_apply, periodicKernelConv_apply]
        have hu_eq : (fun z ↦ Real.sqrt |K₁ z| ^ 2) = fun z ↦ |K₁ z| :=
          funext fun z ↦ Real.sq_sqrt (abs_nonneg _)
        have hv_eq : (fun z ↦ (Real.sqrt |K₁ z| * |f (x - z)|) ^ 2) =
            fun z ↦ |K₁ z| * |f (x - z)| ^ 2 :=
          funext fun z ↦ by rw [mul_pow, Real.sq_sqrt (abs_nonneg _)]
        have huv_eq : (fun z ↦ Real.sqrt |K₁ z| * (Real.sqrt |K₁ z| * |f (x - z)|)) =
            fun z ↦ |K₁ z| * |f (x - z)| :=
          funext fun z ↦ by rw [← mul_assoc, Real.mul_self_sqrt (abs_nonneg _)]
        have hcs := intervalIntegral_mul_sq_le
          (u := fun z ↦ Real.sqrt |K₁ z|) (v := fun z ↦ Real.sqrt |K₁ z| * |f (x - z)|)
          (by rw [hu_eq]; exact hK₁_cont.abs.intervalIntegrable (-ε) ε)
          (by
            rw [hv_eq]
            exact (intervalIntegrable_sub_left hf2_abs (-ε) ε x).continuousOn_mul
              hK₁_cont.abs.continuousOn)
          (by
            rw [huv_eq]
            exact (intervalIntegrable_sub_left hf_abs (-ε) ε x).continuousOn_mul
              hK₁_cont.abs.continuousOn)
          hle
        have h1 : (∫ z in (-ε)..ε, K₁ z * |f (x - z)|) ^ 2 ≤
            (∫ z in (-ε)..ε, Real.sqrt |K₁ z| * (Real.sqrt |K₁ z| * |f (x - z)|)) ^ 2 := by
          have hint_abs_prod : IntervalIntegrable
              (fun z ↦ K₁ z * |f (x - z)|) volume (-ε) ε :=
            (intervalIntegrable_sub_left hf_abs (-ε) ε x).continuousOn_mul hK₁_cont.continuousOn
          have hint_rhs_prod : IntervalIntegrable
              (fun z ↦ Real.sqrt |K₁ z| * (Real.sqrt |K₁ z| * |f (x - z)|)) volume (-ε) ε := by
            rw [huv_eq]
            exact (intervalIntegrable_sub_left hf_abs (-ε) ε x).continuousOn_mul
              hK₁_cont.abs.continuousOn
          refine pow_le_pow_left₀ (intervalIntegral.integral_nonneg hle fun z _ ↦ by
              dsimp only [K₁]; positivity) ?_ 2
          refine intervalIntegral.integral_mono_on hle hint_abs_prod hint_rhs_prod fun z _ ↦ ?_
          rw [← mul_assoc, Real.mul_self_sqrt (abs_nonneg _)]
          exact mul_le_mul_of_nonneg_right (le_abs_self _) (abs_nonneg _)
        have h2 : ∫ z in (-ε)..ε, Real.sqrt |K₁ z| ^ 2 = ∫ z in (-ε)..ε, |K₁ z| := by
          rw [hu_eq]
        have h3 : ∫ z in (-ε)..ε, (Real.sqrt |K₁ z| * |f (x - z)|) ^ 2 =
            ∫ z in (-ε)..ε, |K₁ z| * |f (x - z)| ^ 2 := by
          rw [hv_eq]
        rw [h2, h3] at hcs
        exact h1.trans hcs
      have hae : AEStronglyMeasurable
          (fun x ↦ periodicKernelConv K₁ ε (fun y ↦ |f y|) x ^ 2)
          (volume.restrict (Ioc 0 1)) := by
        have hl := (integrable_periodicKernelConv_prod hK₁_cont hf_abs
          (locallyIntegrable_const 1) hε).integral_prod_left.aestronglyMeasurable
        exact (hl.congr (ae_restrict_of_forall_mem measurableSet_Ioc fun x _ ↦ by
          simp only [periodicKernelConv_apply, intervalIntegral.integral_of_le hle]
          exact setIntegral_congr_fun measurableSet_Ioc fun z _ ↦ mul_one _)).pow 2
      have hleft' : Integrable
          (fun x ↦ (∫ z in (-ε)..ε, |K₁ z|) *
            periodicKernelConv (fun z ↦ |K₁ z|) ε (fun y ↦ |f y| ^ 2) x)
          (volume.restrict (Ioc 0 1)) := by
        refine hleft.congr (ae_restrict_of_forall_mem measurableSet_Ioc fun x _ ↦ ?_)
        dsimp only
        refine congrArg ((∫ z in (-ε)..ε, |K₁ z|) * ·) ?_
        rw [periodicKernelConv_apply, intervalIntegral.integral_of_le hle]
        exact setIntegral_congr_fun measurableSet_Ioc fun z _ ↦ mul_one _
      refine hleft'.mono' hae (ae_restrict_of_forall_mem measurableSet_Ioc fun x _ ↦ ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpt2 x
    have hnn_int : 0 ≤ ∫ z in (-ε)..ε, |K₁ z| :=
      intervalIntegral.integral_nonneg hle fun _ _ ↦ abs_nonneg _
    have hnn_f2 : 0 ≤ ∫ x in (0 : ℝ)..1, f x ^ 2 :=
      intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _
    have hsq_k1 : (∫ z in (-ε)..ε, |K₁ z|) ^ 2 ≤ (C * L) ^ 2 :=
      pow_le_pow_left₀ hnn_int hK₁_int 2
    have heq_f2 : ∫ x in (0 : ℝ)..1, |f x| ^ 2 = ∫ x in (0 : ℝ)..1, f x ^ 2 :=
      intervalIntegral.integral_congr fun x _ ↦ sq_abs (f x)
    rw [heq_f2] at hconv
    calc ∫ x in (0 : ℝ)..1,
          (realPeriodicMollifyDeriv ε (fun y ↦ a y * f y) x -
            a x * realPeriodicMollifyDeriv ε f x) ^ 2
        ≤ ∫ x in (0 : ℝ)..1, periodicKernelConv K₁ ε (fun y ↦ |f y|) x ^ 2 :=
          intervalIntegral.integral_mono_on zero_le_one hint_l hint_r fun x _ ↦ hpt x
      _ ≤ (∫ z in (-ε)..ε, |K₁ z|) ^ 2 * ∫ x in (0 : ℝ)..1, f x ^ 2 := hconv
      _ ≤ (C * L) ^ 2 * ∫ x in (0 : ℝ)..1, f x ^ 2 :=
          mul_le_mul_of_nonneg_right hsq_k1 hnn_f2
  · have h0 : ∀ g x, realPeriodicMollifyDeriv ε g x = 0 := fun g x ↦ by
      simp only [realPeriodicMollifyDeriv_apply, hε, ↓reduceIte]
    simp_rw [h0]
    simp only [mul_zero, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      intervalIntegral.integral_zero]
    exact mul_nonneg (sq_nonneg _)
      (intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _)

end Papers.arxiv_2202_07110
