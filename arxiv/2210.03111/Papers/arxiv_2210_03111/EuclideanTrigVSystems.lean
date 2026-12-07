module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maali Alkadhem, Misha Feigin,
   "Commutativity equations and their trigonometric solutions", arXiv:2210.03111,
   https://arxiv.org/abs/2210.03111, DOI: https://doi.org/10.1098/rspa.2024.0168. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.UnitaryGroup
public import Papers.arxiv_2210_03111.PrepotentialDefs
public import Papers.arxiv_2210_03111.VSystemDefs

import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompContinuousLinearEquiv
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Cotangent

/-!
# Trigonometric Prepotential Calculus, Orthogonal Invariance, and Cotangent Bivector Identity

This module formalizes under standard Lean axioms the first part of Section 2 of Maali Alkadhem
and Misha Feigin, *Commutativity equations and their trigonometric solutions*
(`arXiv:2210.03111v1`): holomorphic derivatives of `trigKernel` ($f'''(z) = \cot z$), third
partial derivatives of `coordTrigPrepotential`, $O(N, \mathbb{C})$ orthogonal invariance of the
commutativity equations, equivalence with the cotangent bivector identity, and analytic
continuation to `TrigRegDomain`.

## Source correspondence
- `\eqref{trig.solution. general form 2}`, `\eqref{FF=FF.1}` (`main.tex:297-320`)
- Proposition `\label{FF under orthogonal transformation}` (`main.tex:325-377`)
- Lemma `\label{main 1.FF}` (`\eqref{identity 1 for FF}`, `main.tex:382-389`)
-/

public section
namespace Papers.arxiv_2210_03111
open Filter MeasureTheory Set
open scoped BigOperators Matrix Real Topology
noncomputable section
section TrigKernelCalculus
private lemma one_sub_mul_mem_slitPlane {z : ℂ} (hz : 1 - z ∈ Complex.slitPlane)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : 1 - (t : ℂ) * z ∈ Complex.slitPlane := by
  have h := StarConvex.add_smul_mem Complex.starConvex_one_slitPlane
    (show 1 + (-z) ∈ Complex.slitPlane by simpa [sub_eq_add_neg] using hz) ht0 ht1
  simpa [sub_eq_add_neg, Complex.real_smul] using h
private lemma exists_ball_slitPlane_bound {z₀ : ℂ} (hz₀ : 1 - z₀ ∈ Complex.slitPlane) :
    ∃ r > 0, ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ Metric.ball z₀ r, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      1 - (t : ℂ) * z ∈ Complex.slitPlane ∧ ‖(1 - (t : ℂ) * z)⁻¹‖ ≤ C := by
  have hopen : IsOpen {p : ℂ × ℝ | 1 - (p.2 : ℂ) * p.1 ∈ Complex.slitPlane} :=
    Complex.isOpen_slitPlane.preimage
      (continuous_const.sub ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_fst))
  obtain ⟨u, v, hu_open, _, hzu, hIccv, huv⟩ := generalized_tube_lemma isCompact_singleton
    isCompact_Icc hopen (by rintro ⟨_, t⟩ ⟨rfl, ht⟩; exact one_sub_mul_mem_slitPlane hz₀ ht.1 ht.2)
  obtain ⟨r, hr_pos, hball⟩ := Metric.isOpen_iff.mp hu_open z₀ (hzu rfl)
  have hcb_sub : Metric.closedBall z₀ (r / 2) ×ˢ Set.Icc (0 : ℝ) 1 ⊆
      {p : ℂ × ℝ | 1 - (p.2 : ℂ) * p.1 ∈ Complex.slitPlane} := fun ⟨z, t⟩ ⟨hz, ht⟩ ↦
    huv ⟨hball (Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hz).trans_lt
      (half_lt_self hr_pos))), hIccv ht⟩
  obtain ⟨C, hC⟩ := ((isCompact_closedBall z₀ (r / 2)).prod isCompact_Icc
    ).exists_bound_of_continuousOn (ContinuousOn.norm (ContinuousOn.inv₀ (continuous_const.sub
      ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_fst)).continuousOn
      fun _ hp ↦ Complex.slitPlane_ne_zero (hcb_sub hp)))
  refine ⟨r / 2, half_pos hr_pos, max C 0, le_max_right _ _, fun z hz t ht ↦ ?_⟩
  have hmem : (z, t) ∈ Metric.closedBall z₀ (r / 2) ×ˢ Set.Icc (0 : ℝ) 1 :=
    ⟨Metric.ball_subset_closedBall hz, ht⟩
  have hb := hC (z, t) hmem; rw [Real.norm_of_nonneg (norm_nonneg _)] at hb
  exact ⟨hcb_sub hmem, hb.trans (le_max_left _ _)⟩

private lemma neg_log_one_sub_eq_mul_integral {w : ℂ} (hw : 1 - w ∈ Complex.slitPlane) :
    -Complex.log (1 - w) = w * ∫ s : ℝ in (0 : ℝ)..1, (1 - (s : ℂ) * w)⁻¹ := by
  have h := Complex.log_inv_eq_integral hw
  rw [Complex.log_inv _ (Complex.slitPlane_arg_ne_pi hw)] at h
  simpa [Complex.real_smul] using h

private lemma intervalIntegrable_log_mul_neg_log_div {z : ℂ} (hz : 1 - z ∈ Complex.slitPlane) :
    IntervalIntegrable
      (fun t : ℝ ↦ ((-Real.log t : ℝ) : ℂ) * (-Complex.log (1 - (t : ℂ) * z)) / (t : ℂ))
      volume 0 1 := by
  obtain ⟨r, hr, C, _, hbound⟩ := exists_ball_slitPlane_bound hz
  have hcont : ContinuousOn
      (fun t : ℝ ↦ ((-Real.log t : ℝ) : ℂ) * (-Complex.log (1 - (t : ℂ) * z)) / (t : ℂ))
      (Set.Ioc (0 : ℝ) 1) :=
    ContinuousOn.div (ContinuousOn.mul
      (Complex.continuous_ofReal.comp_continuousOn
        (ContinuousOn.neg (Real.continuousOn_log.mono fun t ht ↦ ht.1.ne')))
      (ContinuousOn.neg fun t ht ↦ (ContinuousAt.comp (g := Complex.log)
        (f := fun s : ℝ ↦ 1 - (s : ℂ) * z)
        (Complex.hasDerivAt_log (one_sub_mul_mem_slitPlane hz ht.1.le ht.2)).continuousAt
        (by fun_prop)).continuousWithinAt))
      Complex.continuous_ofReal.continuousOn (fun t ht ↦ Complex.ofReal_ne_zero.mpr ht.1.ne')
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  refine ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
    ((intervalIntegral.intervalIntegrable_log' (a := 0) (b := 1)).neg.const_mul (‖z‖ * C))).mono'
    (hcont.aestronglyMeasurable measurableSet_Ioc) ?_
  rw [ae_restrict_iff' measurableSet_Ioc]; filter_upwards with t ht
  have hlog := neg_log_one_sub_eq_mul_integral (one_sub_mul_mem_slitPlane hz ht.1.le ht.2)
  have hnl : 0 ≤ -Real.log t := neg_nonneg.mpr (Real.log_nonpos ht.1.le ht.2)
  rw [mul_div_assoc, hlog, mul_assoc, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr ht.1.ne'),
    norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hnl, mul_comm (-Real.log t)]
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (norm_nonneg z)) hnl
  have hnorm_le : ‖∫ s : ℝ in (0 : ℝ)..1, (1 - (s : ℂ) * ((t : ℂ) * z))⁻¹‖ ≤
      C * |1 - (0 : ℝ)| := intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ by
    rw [Set.uIoc_of_le zero_le_one] at hs
    simpa [Complex.ofReal_mul, mul_assoc] using (hbound z (Metric.mem_ball_self hr) (s * t)
      ⟨mul_nonneg hs.1.le ht.1.le, by nlinarith [hs.1, hs.2, ht.1, ht.2]⟩).2
  simpa using hnorm_le
private lemma intervalIntegrable_neg_log_div {z : ℂ} (hz : 1 - z ∈ Complex.slitPlane) :
    IntervalIntegrable (fun t : ℝ ↦ (-Complex.log (1 - (t : ℂ) * z)) / (t : ℂ)) volume 0 1 := by
  obtain ⟨r, hr, C, _, hbound⟩ := exists_ball_slitPlane_bound hz
  have hcont : ContinuousOn (fun t : ℝ ↦ (-Complex.log (1 - (t : ℂ) * z)) / (t : ℂ))
      (Set.Ioc (0 : ℝ) 1) :=
    ContinuousOn.div
      (ContinuousOn.neg fun t ht ↦ (ContinuousAt.comp (g := Complex.log)
        (f := fun s : ℝ ↦ 1 - (s : ℂ) * z)
        (Complex.hasDerivAt_log (one_sub_mul_mem_slitPlane hz ht.1.le ht.2)).continuousAt
        (by fun_prop)).continuousWithinAt)
      Complex.continuous_ofReal.continuousOn (fun t ht ↦ Complex.ofReal_ne_zero.mpr ht.1.ne')
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  refine ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
    (intervalIntegrable_const (c := ‖z‖ * C))).mono'
    (hcont.aestronglyMeasurable measurableSet_Ioc) ?_
  rw [ae_restrict_iff' measurableSet_Ioc]; filter_upwards with t ht
  have hlog := neg_log_one_sub_eq_mul_integral (one_sub_mul_mem_slitPlane hz ht.1.le ht.2)
  rw [hlog, mul_assoc, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr ht.1.ne'), norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg z)
  have hnorm_le : ‖∫ s : ℝ in (0 : ℝ)..1, (1 - (s : ℂ) * ((t : ℂ) * z))⁻¹‖ ≤
      C * |1 - (0 : ℝ)| := intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ by
    rw [Set.uIoc_of_le zero_le_one] at hs
    simpa [Complex.ofReal_mul, mul_assoc] using (hbound z (Metric.mem_ball_self hr) (s * t)
      ⟨mul_nonneg hs.1.le ht.1.le, by nlinarith [hs.1, hs.2, ht.1, ht.2]⟩).2
  simpa using hnorm_le

private lemma hasDerivAt_polylog_two_ne_zero {z₀ : ℂ}
    (hz₀ : 1 - z₀ ∈ Complex.slitPlane) (hz0 : z₀ ≠ 0) :
    HasDerivAt (TauCeti.Polylog.polylog 2) (-Complex.log (1 - z₀) / z₀) z₀ := by
  obtain ⟨r, hr, C, _, hbound⟩ := exists_ball_slitPlane_bound hz₀
  have hpoly2 : TauCeti.Polylog.polylog 2 = fun z ↦
      ∫ t : ℝ in (0 : ℝ)..1, (-Complex.log (1 - (t : ℂ) * z)) / (t : ℂ) := by
    ext z; simpa using TauCeti.Polylog.polylog_nat_add_two 0 z
  rw [hpoly2]
  let F : ℂ → ℝ → ℂ := fun z t ↦ (-Complex.log (1 - (t : ℂ) * z)) / (t : ℂ)
  let F' : ℂ → ℝ → ℂ := fun z t ↦ (1 - (t : ℂ) * z)⁻¹
  have hmeas_F : ∀ᶠ z in 𝓝 z₀,
      AEStronglyMeasurable (F z) (volume.restrict (Set.uIoc 0 1)) := by
    filter_upwards [Metric.ball_mem_nhds z₀ hr] with z hz; rw [Set.uIoc_of_le zero_le_one]
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      (intervalIntegrable_neg_log_div
        (by simpa using (hbound z hz 1 ⟨zero_le_one, le_rfl⟩).1))).1
  have hcont_sub : Continuous (fun t : ℝ ↦ 1 - (t : ℂ) * z₀) :=
    continuous_const.sub (Complex.continuous_ofReal.mul continuous_const)
  have hcont_F' : ContinuousOn (F' z₀) (Set.Icc 0 1) :=
    ContinuousOn.inv₀ hcont_sub.continuousOn fun t ht ↦
      Complex.slitPlane_ne_zero (one_sub_mul_mem_slitPlane hz₀ ht.1 ht.2)
  have hmeas_F' : AEStronglyMeasurable (F' z₀) (volume.restrict (Set.uIoc 0 1)) := by
    rw [Set.uIoc_of_le zero_le_one]
    exact (hcont_F'.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have hd := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := F') (bound := fun _ ↦ C)
    (Metric.ball_mem_nhds z₀ hr) hmeas_F (intervalIntegrable_neg_log_div hz₀) hmeas_F' ?_
    (intervalIntegrable_const (c := C)) ?_).2
  · refine hd.congr_deriv ?_
    have hlog := Complex.log_inv_eq_integral hz₀
    rw [Complex.log_inv _ (Complex.slitPlane_arg_ne_pi hz₀)] at hlog
    have hlog' : z₀ * ∫ t : ℝ in (0 : ℝ)..1, F' z₀ t = -Complex.log (1 - z₀) := by
      simpa [F', Complex.real_smul] using hlog.symm
    exact eq_div_of_mul_eq hz0 (by rw [mul_comm, hlog'])
  · refine Filter.Eventually.of_forall fun t ht z hz ↦ ?_
    rw [Set.uIoc_of_le zero_le_one] at ht
    exact (hbound z hz t ⟨ht.1.le, ht.2⟩).2
  · refine Filter.Eventually.of_forall fun t ht z hz ↦ ?_
    rw [Set.uIoc_of_le zero_le_one] at ht
    have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.1.ne'
    have hlin : HasDerivAt (fun w : ℂ ↦ 1 - (t : ℂ) * w) (-(t : ℂ)) z := by
      simpa using ((hasDerivAt_id z).const_mul (t : ℂ)).const_sub (1 : ℂ)
    refine (((Complex.hasDerivAt_log (hbound z hz t ⟨ht.1.le, ht.2⟩).1).comp z hlin
      ).neg.div_const (t : ℂ)).congr_deriv ?_
    dsimp only [F']; field_simp [ht0]

private lemma hasDerivAt_polylog_three_integral {z₀ : ℂ} (hz₀ : 1 - z₀ ∈ Complex.slitPlane) :
    HasDerivAt (TauCeti.Polylog.polylog 3)
      (∫ t : ℝ in (0 : ℝ)..1, ((-Real.log t : ℝ) : ℂ) * (1 - (t : ℂ) * z₀)⁻¹) z₀ := by
  obtain ⟨r, hr, C, _, hbound⟩ := exists_ball_slitPlane_bound hz₀
  have hpoly3 : TauCeti.Polylog.polylog 3 = fun z ↦ ∫ t : ℝ in (0 : ℝ)..1,
      ((-Real.log t : ℝ) : ℂ) * (-Complex.log (1 - (t : ℂ) * z)) / (t : ℂ) := by
    ext z; simpa using TauCeti.Polylog.polylog_nat_add_two 1 z
  rw [hpoly3]
  let F : ℂ → ℝ → ℂ := fun z t ↦
    ((-Real.log t : ℝ) : ℂ) * (-Complex.log (1 - (t : ℂ) * z)) / (t : ℂ)
  let F' : ℂ → ℝ → ℂ := fun z t ↦ ((-Real.log t : ℝ) : ℂ) * (1 - (t : ℂ) * z)⁻¹
  have hmeas_F : ∀ᶠ z in 𝓝 z₀,
      AEStronglyMeasurable (F z) (volume.restrict (Set.uIoc 0 1)) := by
    filter_upwards [Metric.ball_mem_nhds z₀ hr] with z hz; rw [Set.uIoc_of_le zero_le_one]
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      (intervalIntegrable_log_mul_neg_log_div
        (by simpa using (hbound z hz 1 ⟨zero_le_one, le_rfl⟩).1))).1
  have hcont_sub : Continuous (fun t : ℝ ↦ 1 - (t : ℂ) * z₀) :=
    continuous_const.sub (Complex.continuous_ofReal.mul continuous_const)
  have hmeas_F' : AEStronglyMeasurable (F' z₀) (volume.restrict (Set.uIoc 0 1)) := by
    rw [Set.uIoc_of_le zero_le_one]
    have hc : ContinuousOn (F' z₀) (Set.Ioc 0 1) :=
      (Complex.continuous_ofReal.comp_continuousOn (ContinuousOn.neg
        (Real.continuousOn_log.mono fun t (ht : t ∈ Set.Ioc (0 : ℝ) 1) ↦ ht.1.ne'))).mul
        (ContinuousOn.inv₀ hcont_sub.continuousOn fun t ht ↦
          Complex.slitPlane_ne_zero (one_sub_mul_mem_slitPlane hz₀ ht.1.le ht.2))
    exact hc.aestronglyMeasurable measurableSet_Ioc
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := F') (bound := fun t ↦ C * (-Real.log t))
    (Metric.ball_mem_nhds z₀ hr) hmeas_F (intervalIntegrable_log_mul_neg_log_div hz₀) hmeas_F' ?_
    ((intervalIntegral.intervalIntegrable_log' (a := 0) (b := 1)).neg.const_mul C)
    ?_).2
  · refine Filter.Eventually.of_forall fun t ht z hz ↦ ?_
    rw [Set.uIoc_of_le zero_le_one] at ht
    have hnl : 0 ≤ -Real.log t := neg_nonneg.mpr (Real.log_nonpos ht.1.le ht.2)
    dsimp only [F']; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hnl, mul_comm]
    exact mul_le_mul_of_nonneg_right (hbound z hz t ⟨ht.1.le, ht.2⟩).2 hnl
  · refine Filter.Eventually.of_forall fun t ht z hz ↦ ?_
    rw [Set.uIoc_of_le zero_le_one] at ht
    have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.1.ne'
    have hlin : HasDerivAt (fun w : ℂ ↦ 1 - (t : ℂ) * w) (-(t : ℂ)) z := by
      simpa using ((hasDerivAt_id z).const_mul (t : ℂ)).const_sub (1 : ℂ)
    refine ((((Complex.hasDerivAt_log (hbound z hz t ⟨ht.1.le, ht.2⟩).1).comp z hlin
      ).neg.const_mul ((-Real.log t : ℝ) : ℂ)).div_const (t : ℂ)).congr_deriv ?_
    dsimp only [F']; field_simp [ht0]

private lemma differentiableOn_polylog_three :
    DifferentiableOn ℂ (TauCeti.Polylog.polylog 3) {z : ℂ | 1 - z ∈ Complex.slitPlane} :=
  fun _ hz ↦ (hasDerivAt_polylog_three_integral hz).differentiableAt.differentiableWithinAt

private lemma mul_deriv_polylog_three {z : ℂ} (hz : 1 - z ∈ Complex.slitPlane) :
    z * deriv (TauCeti.Polylog.polylog 3) z = TauCeti.Polylog.polylog 2 z := by
  obtain ⟨r, hr, C, hC0, hbound⟩ := exists_ball_slitPlane_bound hz
  let H : ℝ → ℂ := fun t ↦ ((-Real.log t : ℝ) : ℂ) * (-Complex.log (1 - (t : ℂ) * z))
  let g₁ : ℝ → ℂ := fun t ↦ (-Complex.log (1 - (t : ℂ) * z)) / (t : ℂ)
  let g₂ : ℝ → ℂ := fun t ↦ ((-Real.log t : ℝ) : ℂ) * (1 - (t : ℂ) * z)⁻¹
  have hg₁_int : IntervalIntegrable g₁ volume 0 1 := intervalIntegrable_neg_log_div hz
  have hg₂_int : IntervalIntegrable g₂ volume 0 1 := by
    have hcont_sub : Continuous (fun t : ℝ ↦ 1 - (t : ℂ) * z) :=
      continuous_const.sub (Complex.continuous_ofReal.mul continuous_const)
    have hc : ContinuousOn g₂ (Set.Ioc 0 1) :=
      (Complex.continuous_ofReal.comp_continuousOn (ContinuousOn.neg
        (Real.continuousOn_log.mono fun t (ht : t ∈ Set.Ioc (0 : ℝ) 1) ↦ ht.1.ne'))).mul
        (ContinuousOn.inv₀ hcont_sub.continuousOn fun t ht ↦
          Complex.slitPlane_ne_zero (one_sub_mul_mem_slitPlane hz ht.1.le ht.2))
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    refine ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      ((intervalIntegral.intervalIntegrable_log' (a := 0) (b := 1)).neg.const_mul C)).mono'
      (hc.aestronglyMeasurable measurableSet_Ioc) ?_
    rw [ae_restrict_iff' measurableSet_Ioc]; filter_upwards with t ht
    have hnl : 0 ≤ -Real.log t := neg_nonneg.mpr (Real.log_nonpos ht.1.le ht.2)
    dsimp only [g₂]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hnl, mul_comm]
    exact mul_le_mul_of_nonneg_right (hbound z (Metric.mem_ball_self hr) t ⟨ht.1.le, ht.2⟩).2 hnl
  have hderiv : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt H (-g₁ t + z * g₂ t) t := by
    intro t ht
    have h1 : HasDerivAt (fun s : ℝ ↦ ((-Real.log s : ℝ) : ℂ)) (-(t : ℂ)⁻¹) t := by
      simpa [Function.comp_def] using
        Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (Real.hasDerivAt_log ht.1.ne').neg
    have hlin_C : HasDerivAt (fun w : ℂ ↦ 1 - w * z) (-z) (t : ℂ) := by
      simpa using ((hasDerivAt_id (t : ℂ)).mul_const z).const_sub (1 : ℂ)
    have hlog_C : HasDerivAt (fun w : ℂ ↦ -Complex.log (1 - w * z))
        (z * (1 - (t : ℂ) * z)⁻¹) (t : ℂ) := by
      refine ((Complex.hasDerivAt_log
        (one_sub_mul_mem_slitPlane hz ht.1.le ht.2.le)).comp (t : ℂ) hlin_C).neg.congr_deriv ?_
      ring
    have h2 : HasDerivAt (fun s : ℝ ↦ -Complex.log (1 - (s : ℂ) * z))
        (z * (1 - (t : ℂ) * z)⁻¹) t := by
      simpa [Function.comp_def] using
        (hlog_C.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t Complex.ofRealCLM.hasDerivAt
    refine (h1.mul h2).congr_deriv ?_
    dsimp only [g₁, g₂]; ring
  have h0_lim : Tendsto H (𝓝[>] 0) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hlim_ml : Tendsto (fun t : ℝ ↦ |t * Real.log t| * (‖z‖ * C)) (𝓝[>] 0) (𝓝 0) := by
      have hc0 : Tendsto (fun t : ℝ ↦ t * Real.log t) (𝓝 0) (𝓝 0) := by
        simpa using (Real.continuous_mul_log.continuousAt (x := 0)).tendsto
      simpa using (tendsto_nhdsWithin_of_tendsto_nhds hc0.abs).mul_const (‖z‖ * C)
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim_ml
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    have hlog := neg_log_one_sub_eq_mul_integral (one_sub_mul_mem_slitPlane hz ht.1.le ht.2.le)
    have hnorm_le_raw : ‖∫ s : ℝ in (0 : ℝ)..1, (1 - (s : ℂ) * ((t : ℂ) * z))⁻¹‖ ≤
        C * |1 - (0 : ℝ)| := intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ by
      rw [Set.uIoc_of_le zero_le_one] at hs
      simpa [Complex.ofReal_mul, mul_assoc] using (hbound z (Metric.mem_ball_self hr) (s * t)
        ⟨mul_nonneg hs.1.le ht.1.le, by nlinarith [hs.1, hs.2, ht.1, ht.2]⟩).2
    have hnorm_le : ‖∫ s : ℝ in (0 : ℝ)..1, (1 - (s : ℂ) * ((t : ℂ) * z))⁻¹‖ ≤ C := by
      simpa using hnorm_le_raw
    dsimp only [H]
    rw [hlog, norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_neg]
    calc |Real.log t| * (|t| * ‖z‖ * ‖∫ s : ℝ in (0 : ℝ)..1, (1 - (s : ℂ) * ((t : ℂ) * z))⁻¹‖)
        = (|t| * |Real.log t|) *
            (‖z‖ * ‖∫ s : ℝ in (0 : ℝ)..1, (1 - (s : ℂ) * ((t : ℂ) * z))⁻¹‖) := by ring
      _ ≤ (|t| * |Real.log t|) * (‖z‖ * C) := by gcongr
      _ = |t * Real.log t| * (‖z‖ * C) := by rw [abs_mul]
  have h1_lim : Tendsto H (𝓝[<] 1) (𝓝 0) := by
    have hc1 : ContinuousAt H 1 :=
      (Complex.continuous_ofReal.continuousAt.comp
        (Real.continuousAt_log one_ne_zero).neg).mul
        ((Complex.hasDerivAt_log (by simpa using hz)).continuousAt.comp
          (by fun_prop : Continuous (fun s : ℝ ↦ 1 - (s : ℂ) * z)).continuousAt).neg
    have hH1 : H 1 = 0 := by simp [H]
    exact hH1 ▸ tendsto_nhdsWithin_of_tendsto_nhds hc1.tendsto
  have hg₁_neg : IntervalIntegrable (fun t ↦ -g₁ t) volume 0 1 := hg₁_int.neg
  have hint_tot : IntervalIntegrable (fun t ↦ -g₁ t + z * g₂ t) volume 0 1 :=
    hg₁_neg.add (hg₂_int.const_mul z)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto zero_lt_one
    hderiv hint_tot h0_lim h1_lim
  rw [intervalIntegral.integral_add hg₁_neg (hg₂_int.const_mul z),
    intervalIntegral.integral_neg, intervalIntegral.integral_const_mul, sub_zero] at hftc
  have hp2 : TauCeti.Polylog.polylog 2 z = ∫ t : ℝ in (0 : ℝ)..1, g₁ t := by
    simpa [g₁] using TauCeti.Polylog.polylog_nat_add_two 0 z
  rw [(hasDerivAt_polylog_three_integral hz).deriv, hp2]
  exact eq_of_sub_eq_zero (by linear_combination hftc)

private lemma isOpen_trigKernelSlit :
    IsOpen {u : ℂ | 1 - Complex.exp (-2 * Complex.I * u) ∈ Complex.slitPlane} :=
  Complex.isOpen_slitPlane.preimage
    (continuous_const.sub (Complex.continuous_exp.comp (continuous_const.mul continuous_id)))

/-- First complex derivative of `trigKernel` away from the principal trilogarithm branch cuts. -/
theorem hasDerivAt_trigKernel {z : ℂ}
    (hz : 1 - Complex.exp (-2 * Complex.I * z) ∈ Complex.slitPlane) :
    HasDerivAt trigKernel ((1 / 2 : ℂ) * Complex.I * z ^ 2 - (1 / 2 : ℂ) * Complex.I *
      TauCeti.Polylog.polylog 2 (Complex.exp (-2 * Complex.I * z))) z := by
  rw [funext trigKernel_def]; set w := Complex.exp (-2 * Complex.I * z)
  have hw0 : w ≠ 0 := Complex.exp_ne_zero _
  have hU_open : IsOpen {u : ℂ | 1 - u ∈ Complex.slitPlane} :=
    Complex.isOpen_slitPlane.preimage (continuous_const.sub continuous_id)
  have hpoly3 : HasDerivAt (TauCeti.Polylog.polylog 3) (TauCeti.Polylog.polylog 2 w / w) w :=
    (differentiableOn_polylog_three.differentiableAt (hU_open.mem_nhds hz)).hasDerivAt.congr_deriv
      (eq_div_of_mul_eq hw0 (by rw [mul_comm, mul_deriv_polylog_three hz]))
  have hexp : HasDerivAt (fun u ↦ Complex.exp (-2 * Complex.I * u)) ((-2 * Complex.I) * w) z := by
    simpa [w, mul_comm] using ((hasDerivAt_id z).const_mul (-2 * Complex.I)).cexp
  have hpoly : HasDerivAt (fun u ↦ TauCeti.Polylog.polylog 3 (Complex.exp (-2 * Complex.I * u)))
      ((TauCeti.Polylog.polylog 2 w / w) * ((-2 * Complex.I) * w)) z := hpoly3.comp z hexp
  have hpow : HasDerivAt (fun u : ℂ ↦ (1 / 6 : ℂ) * Complex.I * u ^ 3)
      ((1 / 6 : ℂ) * Complex.I * ((3 : ℂ) * z ^ 2)) z := by
    simpa using (hasDerivAt_pow 3 z).const_mul ((1 / 6 : ℂ) * Complex.I)
  refine (hpow.add (hpoly.const_mul (1 / 4 : ℂ))).congr_deriv ?_
  field_simp [hw0]; ring

/-- Smoothness (`ContDiffAt ℂ ⊤`) of `trigKernel` away from the principal branch cuts. -/
theorem contDiffAt_trigKernel {z : ℂ}
    (hz : 1 - Complex.exp (-2 * Complex.I * z) ∈ Complex.slitPlane) :
    ContDiffAt ℂ ⊤ trigKernel z :=
  (DifferentiableOn.contDiffOn
    (fun _ hu ↦ (hasDerivAt_trigKernel hu).differentiableAt.differentiableWithinAt)
    isOpen_trigKernelSlit).contDiffAt (isOpen_trigKernelSlit.mem_nhds hz)

/-- Second complex derivative of `trigKernel`: $f''(z) = i z + \log(1 - e^{-2iz})$. -/
theorem hasDerivAt_deriv_trigKernel {z : ℂ}
    (hz : 1 - Complex.exp (-2 * Complex.I * z) ∈ Complex.slitPlane) :
    HasDerivAt (deriv trigKernel)
      (Complex.I * z + Complex.log (1 - Complex.exp (-2 * Complex.I * z))) z := by
  let g : ℂ → ℂ := fun u ↦ (1 / 2 : ℂ) * Complex.I * u ^ 2 -
    (1 / 2 : ℂ) * Complex.I * TauCeti.Polylog.polylog 2 (Complex.exp (-2 * Complex.I * u))
  have hev : deriv trigKernel =ᶠ[𝓝 z] g := by
    filter_upwards [isOpen_trigKernelSlit.mem_nhds hz] with u hu
    exact (hasDerivAt_trigKernel hu).deriv
  set w := Complex.exp (-2 * Complex.I * z)
  have hexp : HasDerivAt (fun u ↦ Complex.exp (-2 * Complex.I * u)) ((-2 * Complex.I) * w) z := by
    simpa [w, mul_comm] using ((hasDerivAt_id z).const_mul (-2 * Complex.I)).cexp
  have hpoly2 : HasDerivAt (fun u ↦ TauCeti.Polylog.polylog 2 (Complex.exp (-2 * Complex.I * u)))
      ((-Complex.log (1 - w) / w) * ((-2 * Complex.I) * w)) z :=
    (hasDerivAt_polylog_two_ne_zero hz (Complex.exp_ne_zero _)).comp z hexp
  have hpow : HasDerivAt (fun u : ℂ ↦ (1 / 2 : ℂ) * Complex.I * u ^ 2)
      ((1 / 2 : ℂ) * Complex.I * ((2 : ℂ) * z ^ 1)) z := by
    simpa using (hasDerivAt_pow 2 z).const_mul ((1 / 2 : ℂ) * Complex.I)
  refine ((hpow.sub (hpoly2.const_mul ((1 / 2 : ℂ) * Complex.I))).congr_deriv ?_
    ).congr_of_eventuallyEq hev
  have hw0 : w ≠ 0 := Complex.exp_ne_zero _
  field_simp [hw0]; linear_combination -Complex.log (1 - w) * Complex.I_sq

/-- Third complex derivative of `trigKernel`: $f'''(z) = \cot z$. -/
theorem hasDerivAt_iteratedDeriv_two_trigKernel {z : ℂ}
    (hz : 1 - Complex.exp (-2 * Complex.I * z) ∈ Complex.slitPlane) :
    HasDerivAt (iteratedDeriv 2 trigKernel) (Complex.cot z) z := by
  let h : ℂ → ℂ := fun u ↦ Complex.I * u + Complex.log (1 - Complex.exp (-2 * Complex.I * u))
  have hev : iteratedDeriv 2 trigKernel =ᶠ[𝓝 z] h := by
    rw [iteratedDeriv_eq_iterate]; filter_upwards [isOpen_trigKernelSlit.mem_nhds hz] with u hu
    simpa [Function.iterate_succ_apply', h, neg_mul] using (hasDerivAt_deriv_trigKernel hu).deriv
  set w := Complex.exp (-2 * Complex.I * z)
  have hexp : HasDerivAt (fun u : ℂ ↦ 1 - Complex.exp (-2 * Complex.I * u))
      (-((-2 * Complex.I) * w)) z := by
    simpa [w, mul_comm] using
      (((hasDerivAt_id z).const_mul (-2 * Complex.I)).cexp).const_sub (1 : ℂ)
  have hlog : HasDerivAt (fun u : ℂ ↦ Complex.log (1 - Complex.exp (-2 * Complex.I * u)))
      ((1 - w)⁻¹ * (-((-2 * Complex.I) * w))) z := by exact (Complex.hasDerivAt_log hz).comp z hexp
  have hlin1 : HasDerivAt (fun u : ℂ ↦ Complex.I * u) Complex.I z := by
    simpa using (hasDerivAt_id z).const_mul Complex.I
  refine ((hlin1.add hlog).congr_deriv ?_).congr_of_eventuallyEq hev
  have hw1 : 1 - w ≠ 0 := Complex.slitPlane_ne_zero hz
  have hcot : Complex.cot z = (w + 1) / (-Complex.I * (1 - w)) := by
    have hc := Complex.cot_eq_exp_ratio (-z)
    have hzw : Complex.exp (2 * Complex.I * -z) = w := by dsimp [w]; ring_nf
    rw [Complex.cot_neg, hzw] at hc; rw [neg_eq_iff_eq_neg.mp hc]
    field_simp [hw1, Complex.I_ne_zero]
  rw [hcot]; field_simp [hw1, Complex.I_ne_zero]; linear_combination (1 + w) * Complex.I_sq

/-- Value of the third iterated complex derivative `iteratedDeriv 3 trigKernel z = cot z`. -/
theorem iteratedDeriv_three_trigKernel {z : ℂ}
    (hz : 1 - Complex.exp (-2 * Complex.I * z) ∈ Complex.slitPlane) :
    iteratedDeriv 3 trigKernel z = Complex.cot z := by
  rw [show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ]
  exact (hasDerivAt_iteratedDeriv_two_trigKernel hz).deriv

/-- Openness of `TrigAnalyticDomain (stdComplexBilin N) A` in $\mathbb{C}^N$. -/
theorem isOpen_trigAnalyticDomain {N : ℕ} (A : Finset (Fin N → ℂ)) :
    IsOpen (TrigAnalyticDomain (stdComplexBilin N) A) := by
  have heq : TrigAnalyticDomain (stdComplexBilin N) A = ⋂ α ∈ A, {x : Fin N → ℂ |
      1 - Complex.exp (-2 * Complex.I * stdComplexBilin N α x) ∈ Complex.slitPlane} := by
    ext x; simp [mem_trigAnalyticDomain]
  rw [heq]; exact A.finite_toSet.isOpen_biInter fun α _ ↦ isOpen_trigKernelSlit.preimage
    (LinearMap.continuous_of_finiteDimensional (stdComplexBilin N α))

/-- Inclusion `TrigAnalyticDomain B A ⊆ TrigRegDomain B A`. -/
theorem trigAnalyticDomain_subset_trigRegDomain {V : Type*} [AddCommGroup V] [Module ℂ V]
    (B : LinearMap.BilinForm ℂ V) (A : Finset V) :
    TrigAnalyticDomain B A ⊆ TrigRegDomain B A := fun x hx ↦ by
  rw [mem_trigAnalyticDomain] at hx; refine mem_trigRegDomain.mpr fun α hα hsin ↦ ?_
  rcases Complex.sin_eq_zero_iff.mp hsin with ⟨k, hk⟩
  have hexp : Complex.exp (-2 * Complex.I * B α x) = 1 := by
    rw [hk, show -2 * Complex.I * ((k : ℂ) * Real.pi) =
      ((-k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring]
    exact Complex.exp_int_mul_two_pi_mul_I (-k)
  exact Complex.slitPlane_ne_zero (hx α hα) (by rw [hexp, sub_self])

/-- Simultaneous non-vanishing of finitely many nonzero linear forms over an infinite field. -/
theorem exists_forall_apply_ne_zero {K M : Type*} [Field K] [Infinite K]
    [AddCommGroup M] [Module K M] (S : Finset (M →ₗ[K] K)) (hS : ∀ f ∈ S, f ≠ 0) :
    ∃ x : M, ∀ f ∈ S, f x ≠ 0 := by
  classical
  induction S using Finset.induction with
  | empty => exact ⟨0, by simp⟩
  | insert f₀ S hf₀ ih =>
    obtain ⟨w, hw⟩ := ih (fun f hf ↦ hS f (Finset.mem_insert_of_mem hf))
    obtain ⟨v, hv⟩ : ∃ v : M, f₀ v ≠ 0 := by
      by_contra! hall; exact hS f₀ (Finset.mem_insert_self f₀ S) (LinearMap.ext hall)
    obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset
      (insert (-f₀ w / f₀ v) (S.image fun f ↦ -f w / f v))
    refine ⟨w + t • v, fun f hf ↦ ?_⟩; rw [map_add, map_smul, smul_eq_mul]
    rcases Finset.mem_insert.mp hf with rfl | hfS
    · exact fun h0 ↦ ht (Finset.mem_insert.mpr (Or.inl
        (eq_div_of_mul_eq hv (eq_neg_of_add_eq_zero_right h0))))
    · intro h0
      have hfv : f v ≠ 0 := fun hfv0 ↦ hw f hfS (by rw [hfv0, mul_zero, add_zero] at h0; exact h0)
      exact ht (Finset.mem_insert.mpr (Or.inr (Finset.mem_image.mpr
        ⟨f, hfS, (eq_div_of_mul_eq hfv (eq_neg_of_add_eq_zero_right h0)).symm⟩)))

/-- Existence of a direction $u \in \mathbb{C}^N$ with $\mathrm{Re}\,(\alpha, u) \neq 0$ for all
$\alpha \in \mathcal{A}$ when $0 \notin \mathcal{A}$. -/
theorem exists_forall_re_stdComplexBilin_ne_zero {N : ℕ}
    {A : Finset (Fin N → ℂ)} (hA : ∀ α ∈ A, α ≠ 0) :
    ∃ u : Fin N → ℂ, ∀ α ∈ A, (stdComplexBilin N α u).re ≠ 0 := by
  classical
  let toReLin : (Fin N → ℂ) → ((Fin N → ℂ) →ₗ[ℝ] ℝ) := fun α ↦
    Complex.reLm.comp ((stdComplexBilin N α).restrictScalars ℝ)
  have hne : ∀ f ∈ A.image toReLin, f ≠ 0 := by
    intro f hf; rcases Finset.mem_image.mp hf with ⟨α, hα, rfl⟩
    obtain ⟨i, hi⟩ : ∃ i : Fin N, α i ≠ 0 := Function.ne_iff.mp (hA α hα)
    intro hf0; have hval := LinearMap.congr_fun hf0 (Pi.single i (star (α i)))
    dsimp only [toReLin, LinearMap.comp_apply, LinearMap.restrictScalars_apply,
      Complex.reLm_coe, LinearMap.zero_apply] at hval
    rw [stdComplexBilin_apply, Finset.sum_eq_single i
      (fun j _ hj ↦ by simp [Pi.single_eq_of_ne hj]) (by simp), Pi.single_eq_same,
      RCLike.star_def, Complex.mul_conj, Complex.ofReal_re] at hval
    exact (Complex.normSq_pos.mpr hi).ne' hval
  obtain ⟨u, hu⟩ := exists_forall_apply_ne_zero (A.image toReLin) hne
  exact ⟨u, fun α hα ↦ hu (toReLin α) (Finset.mem_image_of_mem toReLin hα)⟩

/-- Existence of a positive half-system $(\mathcal{A}_+, c_+)$ whenever $0 \notin \mathcal{A}$. -/
theorem exists_positiveHalfSystem {N : ℕ} {A : Finset (Fin N → ℂ)}
    (hA : ∀ α ∈ A, α ≠ 0) (c : (Fin N → ℂ) → ℂ) :
    ∃ (Apos : Finset (Fin N → ℂ)) (cpos : (Fin N → ℂ) → ℂ),
      IsPositiveHalfSystem (stdComplexBilin N) A c Apos cpos := by
  obtain ⟨u, hu⟩ := exists_forall_re_stdComplexBilin_ne_zero hA
  refine ⟨by classical exact A.image (orientSign (stdComplexBilin N) u),
    fun γ ↦ by classical exact ∑ α ∈ A with orientSign (stdComplexBilin N) u α = γ, c α, ?_⟩
  rw [isPositiveHalfSystem_iff]; exact ⟨u, hu, by convert rfl, fun _ _ ↦ by convert rfl⟩

/-- Nonemptiness of `TrigAnalyticDomain (stdComplexBilin N) A` whenever $0 \notin \mathcal{A}$. -/
theorem trigAnalyticDomain_nonempty {N : ℕ} {A : Finset (Fin N → ℂ)}
    (hA : ∀ α ∈ A, α ≠ 0) : (TrigAnalyticDomain (stdComplexBilin N) A).Nonempty := by
  obtain ⟨u, hu⟩ := exists_forall_re_stdComplexBilin_ne_zero hA
  let bad : Set ℝ := ⋃ α ∈ A,
    Set.range (fun k : ℤ ↦ -(k : ℝ) * Real.pi / (2 * (stdComplexBilin N α u).re))
  have hbad_cnt : bad.Countable := A.finite_toSet.countable.biUnion fun _ _ ↦ Set.countable_range _
  obtain ⟨t, ht⟩ := Set.nonempty_compl.mpr
    (fun heq : bad = Set.univ ↦ Cardinal.not_countable_real (heq ▸ hbad_cnt))
  refine ⟨(t : ℂ) • u, mem_trigAnalyticDomain.mpr fun α hα ↦ ?_⟩
  rw [Complex.mem_slitPlane_iff]; right; intro him
  have hexp_im : (Complex.exp (-2 * Complex.I * stdComplexBilin N α ((t : ℂ) • u))).im = 0 := by
    linarith [show (1 - Complex.exp (-2 * Complex.I * stdComplexBilin N α ((t : ℂ) • u))).im =
      -(Complex.exp (-2 * Complex.I * stdComplexBilin N α ((t : ℂ) • u))).im by simp]
  rw [Complex.exp_im, mul_eq_zero] at hexp_im
  rcases Real.sin_eq_zero_iff.mp (hexp_im.resolve_left (Real.exp_ne_zero _)) with ⟨k, hk⟩
  have him_val : (-2 * Complex.I * stdComplexBilin N α ((t : ℂ) • u)).im =
      -2 * t * (stdComplexBilin N α u).re := by rw [map_smul, smul_eq_mul]; simp; ring
  rw [him_val] at hk; exact ht (Set.mem_biUnion hα
    ⟨k, (eq_div_of_mul_eq (mul_ne_zero two_ne_zero (hu α hα)) (by linarith)).symm⟩)

/-- Smoothness (`ContDiffAt ℂ 3`) of `coordTrigPrepotential A c` on `TrigAnalyticDomain`. -/
theorem contDiffAt_coordTrigPrepotential {N : ℕ} (A : Finset (Fin N → ℂ))
    (c : (Fin N → ℂ) → ℂ) {x : Fin N → ℂ} (hx : x ∈ TrigAnalyticDomain (stdComplexBilin N) A) :
    ContDiffAt ℂ 3 (coordTrigPrepotential A c) x := by
  rw [funext (coordTrigPrepotential_apply A c)]; refine ContDiffAt.sum fun α hα ↦ ?_
  let L : (Fin N → ℂ) →L[ℂ] ℂ := LinearMap.toContinuousLinearMap (stdComplexBilin N α)
  exact contDiffAt_const.mul
    (((contDiffAt_trigKernel (mem_trigAnalyticDomain.mp hx α hα)).of_le (by simp)).comp x
      L.contDiff.contDiffAt)

/-- Explicit formula for the third-order partial derivatives of `coordTrigPrepotential`:
$F_{ijk}(x) = \sum_{\alpha \in \mathcal{A}} c_\alpha \alpha^i \alpha^j \alpha^k \cot(\alpha, x)$. -/
theorem thirdPartial_coordTrigPrepotential {N : ℕ} (A : Finset (Fin N → ℂ))
    (c : (Fin N → ℂ) → ℂ) {x : Fin N → ℂ}
    (hx : x ∈ TrigAnalyticDomain (stdComplexBilin N) A) (i j k : Fin N) :
    thirdPartial (coordTrigPrepotential A c) x i j k =
      ∑ α ∈ A, c α * α i * α j * α k * Complex.cot (stdComplexBilin N α x) := by
  classical
  let f : (Fin N → ℂ) → (Fin N → ℂ) → ℂ := fun α y ↦ c α * trigKernel (stdComplexBilin N α y)
  have hf_C3 (α : Fin N → ℂ) (hα : α ∈ A) : ContDiffAt ℂ (3 : ℕ) (f α) x := by
    let L : (Fin N → ℂ) →L[ℂ] ℂ := LinearMap.toContinuousLinearMap (stdComplexBilin N α)
    exact contDiffAt_const.mul
      (((contDiffAt_trigKernel (mem_trigAnalyticDomain.mp hx α hα)).of_le (by simp)).comp x
        L.contDiff.contDiffAt)
  have hsum_fderiv : ∀ S : Finset (Fin N → ℂ), (∀ α ∈ S, ContDiffAt ℂ (3 : ℕ) (f α) x) →
      iteratedFDeriv ℂ 3 (fun y ↦ ∑ α ∈ S, f α y) x = ∑ α ∈ S, iteratedFDeriv ℂ 3 (f α) x := by
    intro S; induction S using Finset.induction with
    | empty => intro _; simp [iteratedFDeriv_const_of_ne (by decide : (3 : ℕ) ≠ 0)]
    | insert β S hβ ih =>
      intro hS
      have hfn : (fun y ↦ ∑ α ∈ insert β S, f α y) = f β + fun y ↦ ∑ α ∈ S, f α y := by
        ext y; simp [Finset.sum_insert hβ]
      rw [hfn, iteratedFDeriv_add_apply (hS β (Finset.mem_insert_self β S))
        (ContDiffAt.sum fun α hα ↦ hS α (Finset.mem_insert_of_mem hα)),
        ih (fun α hα ↦ hS α (Finset.mem_insert_of_mem hα)), Finset.sum_insert hβ]
  rw [thirdPartial_def, funext (coordTrigPrepotential_apply A c), hsum_fderiv A hf_C3, sum_apply]
  refine Finset.sum_congr rfl fun α hα ↦ ?_
  let L : (Fin N → ℂ) →L[ℂ] ℂ := LinearMap.toContinuousLinearMap (stdComplexBilin N α)
  let g : ℂ → ℂ := fun z ↦ c α * trigKernel z
  have hxL : 1 - Complex.exp (-2 * Complex.I * L x) ∈ Complex.slitPlane :=
    mem_trigAnalyticDomain.mp hx α hα
  have hg_smooth : ContDiffOn ℂ (3 : ℕ) g
      {z : ℂ | 1 - Complex.exp (-2 * Complex.I * z) ∈ Complex.slitPlane} :=
    contDiffOn_const.mul (DifferentiableOn.contDiffOn
      (fun _ hu ↦ (hasDerivAt_trigKernel hu).differentiableAt.differentiableWithinAt)
      isOpen_trigKernelSlit)
  have hL_open := isOpen_trigKernelSlit.preimage L.continuous
  have hcomp := L.iteratedFDerivWithin_comp_right hg_smooth isOpen_trigKernelSlit.uniqueDiffOn
    hL_open.uniqueDiffOn (x := x) hxL le_rfl
  rw [iteratedFDerivWithin_of_isOpen 3 hL_open hxL,
    iteratedFDerivWithin_of_isOpen 3 isOpen_trigKernelSlit hxL] at hcomp
  change iteratedFDeriv ℂ 3 (g ∘ L) x ![stdBasisVec i, stdBasisVec j, stdBasisVec k] = _
  rw [hcomp, ContinuousMultilinearMap.compContinuousLinearMap_apply,
    iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod, Fin.prod_univ_three]
  have hLb (m : Fin N) : L (stdBasisVec m) = α m := by
    simp [L, stdComplexBilin_apply, stdBasisVec_apply]
  have h0 : (![stdBasisVec i, stdBasisVec j, stdBasisVec k] : Fin 3 → _) 0 = stdBasisVec i := rfl
  have h1 : (![stdBasisVec i, stdBasisVec j, stdBasisVec k] : Fin 3 → _) 1 = stdBasisVec j := rfl
  have h2 : (![stdBasisVec i, stdBasisVec j, stdBasisVec k] : Fin 3 → _) 2 = stdBasisVec k := rfl
  have hg_d3 : iteratedDeriv 3 g (L x) = c α * Complex.cot (stdComplexBilin N α x) := by
    dsimp only [g]; rw [iteratedDeriv_const_mul_field, iteratedDeriv_three_trigKernel hxL]; rfl
  rw [h0, h1, h2, hLb, hLb, hLb, hg_d3, smul_eq_mul]; ring
end TrigKernelCalculus

section OrthogonalInvariance
private def orthogonalCLE {N : ℕ} (C : Matrix (Fin N) (Fin N) ℂ)
    (hC : C ∈ Matrix.orthogonalGroup (Fin N) ℂ) : (Fin N → ℂ) ≃L[ℂ] (Fin N → ℂ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := Cᵀ.mulVec, map_add' := Matrix.mulVec_add Cᵀ, map_smul' := Matrix.mulVec_smul Cᵀ
      invFun := C.mulVec
      left_inv := fun y ↦ by
        rw [Matrix.mulVec_mulVec, (Matrix.mem_orthogonalGroup_iff _ _).mp hC, Matrix.one_mulVec]
      right_inv := fun x ↦ by
        rw [Matrix.mulVec_mulVec, (Matrix.mem_orthogonalGroup_iff' _ _).mp hC,
          Matrix.one_mulVec] }

private lemma thirdPartial_comp_orthogonal {N : ℕ} (F : (Fin N → ℂ) → ℂ)
    {C : Matrix (Fin N) (Fin N) ℂ} (hC : C ∈ Matrix.orthogonalGroup (Fin N) ℂ)
    (y : Fin N → ℂ) (i j k : Fin N) :
    thirdPartial (fun z ↦ F (Cᵀ.mulVec z)) y i j k = ∑ a : Fin N, ∑ b : Fin N, ∑ d : Fin N,
      C i a * C j b * C k d * thirdPartial F (Cᵀ.mulVec y) a b d := by
  let e := orthogonalCLE C hC
  have hcomp : (fun z ↦ F (Cᵀ.mulVec z)) = F ∘ e := rfl
  rw [thirdPartial_def, hcomp, e.iteratedFDeriv_comp_right F y 3,
    ContinuousMultilinearMap.compContinuousLinearMap_apply]
  have he_vec (r : Fin N) : e (stdBasisVec r) = ∑ a : Fin N, C r a • stdBasisVec a := by
    ext a; change (Cᵀ.mulVec (stdBasisVec r)) a = _
    simp [Matrix.mulVec, dotProduct, stdBasisVec_apply]
  let M := (iteratedFDeriv ℂ 3 F (Cᵀ.mulVec y)).toMultilinearMap
  have h0 : (fun s : Fin 3 ↦ (e : (Fin N → ℂ) →L[ℂ] (Fin N → ℂ))
      (![stdBasisVec i, stdBasisVec j, stdBasisVec k] s)) =
      Function.update (Function.update (Function.update (0 : Fin 3 → Fin N → ℂ)
        2 (∑ d, C k d • stdBasisVec d)) 1 (∑ b, C j b • stdBasisVec b))
        0 (∑ a, C i a • stdBasisVec a) := by ext s; fin_cases s <;> simp [he_vec]
  have hM : iteratedFDeriv ℂ 3 F (e y)
      (fun s ↦ (e : (Fin N → ℂ) →L[ℂ] (Fin N → ℂ))
        (![stdBasisVec i, stdBasisVec j, stdBasisVec k] s)) =
      M (Function.update (Function.update (Function.update (0 : Fin 3 → Fin N → ℂ)
        2 (∑ d, C k d • stdBasisVec d)) 1 (∑ b, C j b • stdBasisVec b))
        0 (∑ a, C i a • stdBasisVec a)) := by rw [← h0]; rfl
  rw [hM, M.map_update_sum]; refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [M.map_update_smul, Function.update_comm (by decide : (1 : Fin 3) ≠ 0),
    M.map_update_sum, Finset.smul_sum]; refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [M.map_update_smul, Function.update_comm (by decide : (2 : Fin 3) ≠ 0),
    Function.update_comm (by decide : (2 : Fin 3) ≠ 1),
    M.map_update_sum, Finset.smul_sum, Finset.smul_sum]; refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [M.map_update_smul]
  have htuple : Function.update (Function.update (Function.update (0 : Fin 3 → Fin N → ℂ)
      0 (stdBasisVec a)) 1 (stdBasisVec b)) 2 (stdBasisVec d) =
      ![stdBasisVec a, stdBasisVec b, stdBasisVec d] := by ext s; fin_cases s <;> rfl
  rw [htuple]
  simp only [M, ContinuousMultilinearMap.coe_coe, smul_eq_mul, thirdPartial_def, RingHom.id_apply]
  ring

private lemma thirdDerivMatrix_comp_orthogonal {N : ℕ} (F : (Fin N → ℂ) → ℂ)
    {C : Matrix (Fin N) (Fin N) ℂ} (hC : C ∈ Matrix.orthogonalGroup (Fin N) ℂ)
    (y : Fin N → ℂ) (r : Fin N) : thirdDerivMatrix (fun z ↦ F (Cᵀ.mulVec z)) y r =
      ∑ a : Fin N, C r a • (C * thirdDerivMatrix F (Cᵀ.mulVec y) a * Cᵀ) := by
  ext p q; rw [thirdDerivMatrix_apply, thirdPartial_comp_orthogonal F hC y r p q, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply, thirdDerivMatrix_apply,
    smul_eq_mul]
  simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun d _ ↦ by ring

/-- Invariance of the pointwise commutativity equations $F_i F_j = F_j F_i$ under an orthogonal
change of coordinates $\widetilde{x} = C x$, $C \in O(N, \mathbb{C})$. -/
theorem satisfiesCommutativityAt_of_orthogonal {N : ℕ} {F : (Fin N → ℂ) → ℂ}
    {C : Matrix (Fin N) (Fin N) ℂ} (hC : C ∈ Matrix.orthogonalGroup (Fin N) ℂ)
    {x : Fin N → ℂ} (hF : SatisfiesCommutativityAt F x) :
    SatisfiesCommutativityAt (fun y ↦ F (Cᵀ.mulVec y)) (C.mulVec x) := by
  rw [satisfiesCommutativityAt_iff] at hF ⊢
  have hCtC : Cᵀ * C = 1 := (Matrix.mem_orthogonalGroup_iff' _ _).mp hC
  have hx_inv : Cᵀ.mulVec (C.mulVec x) = x := by
    rw [Matrix.mulVec_mulVec, hCtC, Matrix.one_mulVec]
  let e := orthogonalCLE C hC
  have hC3 : ContDiffAt ℂ 3 (fun y ↦ F (Cᵀ.mulVec y)) (C.mulVec x) := by
    have heq : (fun y ↦ F (Cᵀ.mulVec y)) = F ∘ e := rfl
    have hex : e (C.mulVec x) = x := hx_inv
    rw [heq]; exact (hex ▸ hF.1).comp (C.mulVec x) e.contDiff.contDiffAt
  refine ⟨hC3, fun i j ↦ ?_⟩
  rw [thirdDerivMatrix_comp_orthogonal F hC (C.mulVec x) i,
    thirdDerivMatrix_comp_orthogonal F hC (C.mulVec x) j, hx_inv]
  have hterm (a b : Fin N) : (C * thirdDerivMatrix F x a * Cᵀ) * (C * thirdDerivMatrix F x b * Cᵀ) =
      C * (thirdDerivMatrix F x a * thirdDerivMatrix F x b) * Cᵀ := by
    calc (C * thirdDerivMatrix F x a * Cᵀ) * (C * thirdDerivMatrix F x b * Cᵀ)
        = C * thirdDerivMatrix F x a * (Cᵀ * C) * thirdDerivMatrix F x b * Cᵀ := by
          simp only [Matrix.mul_assoc]
      _ = C * (thirdDerivMatrix F x a * thirdDerivMatrix F x b) * Cᵀ := by
          rw [hCtC, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  simp_rw [Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm, hterm]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ by
    rw [mul_comm (C i a) (C j b), hF.2 a b]

/-- Equivalence of pointwise commutativity equations before and after $\widetilde{x} = C x$. -/
theorem satisfiesCommutativityAt_orthogonal_iff {N : ℕ} {F : (Fin N → ℂ) → ℂ}
    {C : Matrix (Fin N) (Fin N) ℂ} (hC : C ∈ Matrix.orthogonalGroup (Fin N) ℂ) (x : Fin N → ℂ) :
    SatisfiesCommutativityAt (fun y ↦ F (Cᵀ.mulVec y)) (C.mulVec x) ↔
      SatisfiesCommutativityAt F x := by
  refine ⟨fun h ↦ ?_, satisfiesCommutativityAt_of_orthogonal hC⟩
  have hCt : Cᵀ ∈ Matrix.orthogonalGroup (Fin N) ℂ :=
    (Matrix.mem_orthogonalGroup_iff _ _).mpr ((Matrix.mem_orthogonalGroup_iff' _ _).mp hC)
  have hback := satisfiesCommutativityAt_of_orthogonal hCt h
  have hfn : (fun z ↦ F (Cᵀ.mulVec ((Cᵀ)ᵀ.mulVec z))) = F := by
    ext z; rw [Matrix.transpose_transpose, Matrix.mulVec_mulVec,
      (Matrix.mem_orthogonalGroup_iff' _ _).mp hC, Matrix.one_mulVec]
  have hpt : Cᵀ.mulVec (C.mulVec x) = x := by
    rw [Matrix.mulVec_mulVec, (Matrix.mem_orthogonalGroup_iff' _ _).mp hC, Matrix.one_mulVec]
  rwa [hfn, hpt] at hback

/-- Domain version of $O(N, \mathbb{C})$ invariance of the commutativity equations. -/
theorem satisfiesCommutativityOn_of_orthogonal {N : ℕ} {F : (Fin N → ℂ) → ℂ}
    {U : Set (Fin N → ℂ)} {C : Matrix (Fin N) (Fin N) ℂ}
    (hC : C ∈ Matrix.orthogonalGroup (Fin N) ℂ) (hF : SatisfiesCommutativityOn F U) :
    SatisfiesCommutativityOn (fun y ↦ F (Cᵀ.mulVec y)) (Cᵀ.mulVec ⁻¹' U) := by
  rw [satisfiesCommutativityOn_iff] at hF ⊢; intro y hy
  have hy_eq : C.mulVec (Cᵀ.mulVec y) = y := by
    rw [Matrix.mulVec_mulVec, (Matrix.mem_orthogonalGroup_iff _ _).mp hC, Matrix.one_mulVec]
  rw [← hy_eq]; exact satisfiesCommutativityAt_of_orthogonal hC (hF (Cᵀ.mulVec y) hy)
end OrthogonalInvariance

section CotangentBivector
/-- The cotangent bivector sum $\sum_{\alpha, \beta \in \mathcal{A}} c_\alpha c_\beta
(\alpha, \beta) \cot(\alpha, x) \cot(\beta, x) B_{\alpha,\beta}(a, b) (\alpha \wedge \beta)$. -/
def cotangentBivectorSum {N : ℕ} (A : Finset (Fin N → ℂ)) (c : (Fin N → ℂ) → ℂ)
    (x a b : Fin N → ℂ) : ⋀[ℂ]^2 (Fin N → ℂ) :=
  ∑ α ∈ A, ∑ β ∈ A,
    (c α * c β * stdComplexBilin N α β * Complex.cot (stdComplexBilin N α x) *
      Complex.cot (stdComplexBilin N β x) * wedgeForm (stdComplexBilin N) α β a b) • wedge2 α β

@[simp]
theorem cotangentBivectorSum_apply {N : ℕ} (A : Finset (Fin N → ℂ)) (c : (Fin N → ℂ) → ℂ)
    (x a b : Fin N → ℂ) : cotangentBivectorSum A c x a b = ∑ α ∈ A, ∑ β ∈ A,
      (c α * c β * stdComplexBilin N α β * Complex.cot (stdComplexBilin N α x) *
        Complex.cot (stdComplexBilin N β x) *
        wedgeForm (stdComplexBilin N) α β a b) • wedge2 α β := by rfl

theorem cotangentBivectorSum_def {N : ℕ} (A : Finset (Fin N → ℂ)) (c : (Fin N → ℂ) → ℂ) :
    cotangentBivectorSum A c = fun x a b ↦ ∑ α ∈ A, ∑ β ∈ A,
      (c α * c β * stdComplexBilin N α β * Complex.cot (stdComplexBilin N α x) *
        Complex.cot (stdComplexBilin N β x) *
        wedgeForm (stdComplexBilin N) α β a b) • wedge2 α β := by rfl

/-- A bivector in $\bigwedge^2_{\mathbb{C}} \mathbb{C}^N$ vanishes if all of its coordinate
evaluations `wedgeEvalLinear (stdComplexBilin N) (stdBasisVec p) (stdBasisVec q)` vanish. -/
theorem eq_zero_of_forall_wedgeEvalLinear_stdBasisVec {N : ℕ} {ω : ⋀[ℂ]^2 (Fin N → ℂ)}
    (h : ∀ p q : Fin N,
      wedgeEvalLinear (stdComplexBilin N) (stdBasisVec p) (stdBasisVec q) ω = 0) : ω = 0 := by
  let b := Pi.basisFun ℂ (Fin N); refine (b.exteriorPower 2).ext_elem fun s ↦ ?_
  let p := (Set.powersetCard.ofFinEmbEquiv.symm s) 0
  let q := (Set.powersetCard.ofFinEmbEquiv.symm s) 1
  have hfun : exteriorPower.ιMultiDual ℂ 2 b s =
      wedgeEvalLinear (stdComplexBilin N) (stdBasisVec p) (stdBasisVec q) := by
    refine exteriorPower.linearMap_ext (AlternatingMap.ext fun v ↦ ?_)
    have hv : v = ![v 0, v 1] := by ext r; fin_cases r <;> rfl
    simp only [b, LinearMap.compAlternatingMap_apply, exteriorPower.ιMultiDual_apply_ιMulti,
      Matrix.det_fin_two, Matrix.of_apply, Module.Basis.coord_apply, Pi.basisFun_repr]
    conv_rhs => rw [hv, ← wedge2_def, wedgeEvalLinear_wedge2]
    simp [wedgeForm_apply, stdComplexBilin_apply, stdBasisVec_apply, p, q]
  rw [exteriorPower.basis_repr_apply, hfun, h p q, map_zero, Finsupp.zero_apply]

private lemma wedgeEvalLinear_cotangentBivectorSum_stdBasisVec {N : ℕ}
    (A : Finset (Fin N → ℂ)) (c : (Fin N → ℂ) → ℂ) {x : Fin N → ℂ}
    (hx : x ∈ TrigAnalyticDomain (stdComplexBilin N) A) (i j p q : Fin N) :
    wedgeEvalLinear (stdComplexBilin N) (stdBasisVec p) (stdBasisVec q)
      (cotangentBivectorSum A c x (stdBasisVec i) (stdBasisVec j)) =
      2 * ((thirdDerivMatrix (coordTrigPrepotential A c) x i *
            thirdDerivMatrix (coordTrigPrepotential A c) x j) p q -
          (thirdDerivMatrix (coordTrigPrepotential A c) x j *
            thirdDerivMatrix (coordTrigPrepotential A c) x i) p q) := by
  let F := coordTrigPrepotential A c
  let K : (Fin N → ℂ) → (Fin N → ℂ) → ℂ := fun α β ↦ c α * c β * stdComplexBilin N α β *
    Complex.cot (stdComplexBilin N α x) * Complex.cot (stdComplexBilin N β x)
  have hK_symm (α β : Fin N → ℂ) : K β α = K α β := by
    dsimp only [K]; rw [(stdComplexBilin_isSymm N).eq β α]; ring
  have hentry (r s u v : Fin N) : (thirdDerivMatrix F x r * thirdDerivMatrix F x s) u v =
      ∑ α ∈ A, ∑ β ∈ A, K α β * (α r * β s * α u * β v) := by
    rw [Matrix.mul_apply]
    have hstep (m : Fin N) : thirdDerivMatrix F x r u m * thirdDerivMatrix F x s m v =
        ∑ α ∈ A, ∑ β ∈ A, (c α * c β * (α m * β m) * Complex.cot (stdComplexBilin N α x) *
          Complex.cot (stdComplexBilin N β x)) * (α r * β s * α u * β v) := by
      rw [thirdDerivMatrix_apply, thirdDerivMatrix_apply,
        thirdPartial_coordTrigPrepotential A c hx r u m,
        thirdPartial_coordTrigPrepotential A c hx s m v, Finset.sum_mul]
      exact Finset.sum_congr rfl fun α _ ↦ by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun β _ ↦ by ring
    simp_rw [hstep]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun β _ ↦ ?_
    dsimp only [K]; rw [stdComplexBilin_apply α β]; simp_rw [Finset.mul_sum, Finset.sum_mul]
  have hdiff : (thirdDerivMatrix F x i * thirdDerivMatrix F x j) p q -
      (thirdDerivMatrix F x j * thirdDerivMatrix F x i) p q =
      ∑ α ∈ A, ∑ β ∈ A, K α β * (α i * β j - α j * β i) * (α p * β q) := by
    rw [hentry i j p q, hentry j i p q, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun α _ ↦ by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun β _ ↦ by ring
  have hswap : ∑ α ∈ A, ∑ β ∈ A, K α β * (α i * β j - α j * β i) * (α p * β q) =
      ∑ α ∈ A, ∑ β ∈ A, K α β * (α i * β j - α j * β i) * (-(α q * β p)) := by
    conv_lhs => rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ by rw [hK_symm β α]; ring
  have hwf (α β : Fin N → ℂ) (r s : Fin N) :
      wedgeForm (stdComplexBilin N) α β (stdBasisVec r) (stdBasisVec s) =
        α r * β s - α s * β r := by simp [wedgeForm_apply, stdComplexBilin_apply, stdBasisVec_apply]
  rw [cotangentBivectorSum_apply, map_sum]
  simp_rw [map_sum, map_smul, wedgeEvalLinear_wedge2, smul_eq_mul, hwf]
  have htwo : 2 * ((thirdDerivMatrix F x i * thirdDerivMatrix F x j) p q -
        (thirdDerivMatrix F x j * thirdDerivMatrix F x i) p q) =
      (∑ α ∈ A, ∑ β ∈ A, K α β * (α i * β j - α j * β i) * (α p * β q)) +
        ∑ α ∈ A, ∑ β ∈ A, K α β * (α i * β j - α j * β i) * (-(α q * β p)) := by
    rw [hdiff, ← hswap]; ring
  rw [htwo, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun α _ ↦ by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun β _ ↦ by dsimp only [K]; ring

/-- At every point $x$ of `TrigAnalyticDomain`, the commutativity equations $F_i F_j = F_j F_i$
for `coordTrigPrepotential A c` are equivalent to vanishing of `cotangentBivectorSum A c x a b`. -/
theorem satisfiesCommutativityAt_coordTrigPrepotential_iff {N : ℕ}
    (A : Finset (Fin N → ℂ)) (c : (Fin N → ℂ) → ℂ) {x : Fin N → ℂ}
    (hx : x ∈ TrigAnalyticDomain (stdComplexBilin N) A) :
    SatisfiesCommutativityAt (coordTrigPrepotential A c) x ↔
      ∀ a b : Fin N → ℂ, cotangentBivectorSum A c x a b = 0 := by
  constructor
  · intro hcomm a b; rw [satisfiesCommutativityAt_iff] at hcomm
    have hbasis (i j : Fin N) : cotangentBivectorSum A c x (stdBasisVec i) (stdBasisVec j) = 0 :=
      eq_zero_of_forall_wedgeEvalLinear_stdBasisVec fun p q ↦ by
        rw [wedgeEvalLinear_cotangentBivectorSum_stdBasisVec A c hx i j p q, hcomm.2 i j,
          sub_self, mul_zero]
    have hlin : cotangentBivectorSum A c x a b = ∑ i : Fin N, ∑ j : Fin N,
        (a i * b j) • cotangentBivectorSum A c x (stdBasisVec i) (stdBasisVec j) := by
      have hwf (α β : Fin N → ℂ) : wedgeForm (stdComplexBilin N) α β a b = ∑ i : Fin N,
          ∑ j : Fin N, a i * b j *
            wedgeForm (stdComplexBilin N) α β (stdBasisVec i) (stdBasisVec j) := by
        have ha : a = ∑ i : Fin N, a i • stdBasisVec i := by ext k; simp [stdBasisVec_apply]
        have hb : b = ∑ j : Fin N, b j • stdBasisVec j := by ext k; simp [stdBasisVec_apply]
        conv_lhs => rw [ha, hb]
        simp_rw [wedgeForm_apply, map_sum, map_smul, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
        conv_lhs => rhs; rw [Finset.sum_comm]
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by
          rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by ring
      simp_rw [cotangentBivectorSum_apply, hwf, Finset.mul_sum, Finset.sum_smul, Finset.smul_sum]
      calc _ = ∑ α ∈ A, ∑ i : Fin N, ∑ β ∈ A, ∑ j : Fin N, _ :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ i : Fin N, ∑ α ∈ A, ∑ j : Fin N, ∑ β ∈ A, _ := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = _ := Finset.sum_congr rfl fun i _ ↦ by
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦
              Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
            rw [smul_smul]; congr 1; ring
    rw [hlin]; exact Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ by
      rw [hbasis i j, smul_zero]
  · intro hcot; rw [satisfiesCommutativityAt_iff]
    refine ⟨contDiffAt_coordTrigPrepotential A c hx, fun i j ↦ ?_⟩; ext p q
    have h0 := wedgeEvalLinear_cotangentBivectorSum_stdBasisVec A c hx i j p q
    rw [hcot (stdBasisVec i) (stdBasisVec j), map_zero] at h0
    exact sub_eq_zero.mp ((mul_eq_zero.mp h0.symm).resolve_left two_ne_zero)

/-- Analytic continuation of the cotangent bivector identity from any nonempty open subset
$U \subseteq \mathrm{TrigRegDomain}$ to all of `TrigRegDomain (stdComplexBilin N) A`. -/
theorem cotangentBivectorSum_eq_zero_on_trigRegDomain_of_isOpen {N : ℕ}
    {A : Finset (Fin N → ℂ)} {c : (Fin N → ℂ) → ℂ} {U : Set (Fin N → ℂ)}
    (hU_open : IsOpen U) (hU_sub : U ⊆ TrigRegDomain (stdComplexBilin N) A) (hU_ne : U.Nonempty)
    (hzero : ∀ x ∈ U, ∀ a b : Fin N → ℂ, cotangentBivectorSum A c x a b = 0) :
    ∀ x ∈ TrigRegDomain (stdComplexBilin N) A, ∀ a b : Fin N → ℂ,
      cotangentBivectorSum A c x a b = 0 := by
  obtain ⟨x₀, hx₀U⟩ := hU_ne
  have hx₀_reg : x₀ ∈ TrigRegDomain (stdComplexBilin N) A := hU_sub hx₀U
  intro x₁ hx₁_reg a b; refine eq_zero_of_forall_wedgeEvalLinear_stdBasisVec fun p q ↦ ?_
  let ℓ := wedgeEvalLinear (stdComplexBilin N) (stdBasisVec p) (stdBasisVec q)
  let γ : ℂ → (Fin N → ℂ) := fun z ↦ x₀ + z • (x₁ - x₀)
  let u₀ : (Fin N → ℂ) → ℂ := fun α ↦ stdComplexBilin N α x₀
  let d : (Fin N → ℂ) → ℂ := fun α ↦ stdComplexBilin N α (x₁ - x₀)
  let Ω : Set ℂ := {z : ℂ | ∀ α ∈ A, Complex.sin (stdComplexBilin N α (γ z)) ≠ 0}
  have hγ_cont : Continuous γ := continuous_const.add (continuous_id.smul continuous_const)
  have hγ_lin (α : Fin N → ℂ) (z : ℂ) : stdComplexBilin N α (γ z) = u₀ α + z * d α := by
    simp [γ, u₀, d, map_add, map_smul, smul_eq_mul]
  have hΩ_open : IsOpen Ω := by
    have heq : Ω = ⋂ α ∈ A, {z : ℂ | Complex.sin (u₀ α + z * d α) ≠ 0} := by
      ext z; simp [Ω, hγ_lin]
    rw [heq]; exact A.finite_toSet.isOpen_biInter fun α _ ↦ isOpen_compl_singleton.preimage
      (Complex.continuous_sin.comp (continuous_const.add (continuous_id.mul continuous_const)))
  have hΩ_compl_cnt : Ωᶜ.Countable := by
    have heq : Ωᶜ = ⋃ α ∈ A, {z : ℂ | Complex.sin (u₀ α + z * d α) = 0} := by
      ext z; simp [Ω, hγ_lin]
    rw [heq]; refine A.finite_toSet.countable.biUnion fun α hα ↦ ?_
    by_cases hd : d α = 0
    · exact Set.countable_empty.mono fun z hz ↦
        (mem_trigRegDomain.mp hx₀_reg α hα (by simpa [u₀, hd] using hz)).elim
    · refine (Set.countable_range (fun k : ℤ ↦ ((k : ℂ) * Real.pi - u₀ α) / d α)).mono
        fun z hz ↦ ?_
      rcases Complex.sin_eq_zero_iff.mp hz with ⟨k, hk⟩
      exact ⟨k, (eq_div_of_mul_eq hd (by linear_combination hk)).symm⟩
  have hΩ_preconn : IsPreconnected Ω := by
    have hrank : 1 < Module.rank ℝ ℂ := by rw [Complex.rank_real_complex]; norm_num
    simpa [compl_compl] using (hΩ_compl_cnt.isConnected_compl_of_one_lt_rank hrank).isPreconnected
  have h0Ω : (0 : ℂ) ∈ Ω := fun α hα ↦ by simpa [γ] using mem_trigRegDomain.mp hx₀_reg α hα
  have h1Ω : (1 : ℂ) ∈ Ω := fun α hα ↦ by simpa [γ] using mem_trigRegDomain.mp hx₁_reg α hα
  let g : ℂ → ℂ := fun z ↦ ℓ (cotangentBivectorSum A c (γ z) a b)
  have hg_diff : DifferentiableOn ℂ g Ω := by
    have hcot_diff (α : Fin N → ℂ) (hα : α ∈ A) :
        DifferentiableOn ℂ (fun z ↦ Complex.cot (stdComplexBilin N α (γ z))) Ω := fun z hz ↦ by
      have hlin_d : DifferentiableAt ℂ (fun w ↦ stdComplexBilin N α (γ w)) z := by
        simp_rw [hγ_lin]
        exact (differentiableAt_const _).add (differentiableAt_id.mul (differentiableAt_const _))
      have hcot_eq : (fun w ↦ Complex.cot (stdComplexBilin N α (γ w))) = fun w ↦
          Complex.cos (stdComplexBilin N α (γ w)) / Complex.sin (stdComplexBilin N α (γ w)) :=
        funext fun w ↦ Complex.cot_eq_cos_div_sin (stdComplexBilin N α (γ w))
      rw [hcot_eq]; exact ((Complex.differentiable_cos.differentiableAt.comp z hlin_d).div
        (Complex.differentiable_sin.differentiableAt.comp z hlin_d)
        (hz α hα)).differentiableWithinAt
    have hg_eq : g = fun z ↦ ∑ α ∈ A, ∑ β ∈ A,
        (c α * c β * stdComplexBilin N α β * wedgeForm (stdComplexBilin N) α β a b *
          ℓ (wedge2 α β)) * (Complex.cot (stdComplexBilin N α (γ z)) *
            Complex.cot (stdComplexBilin N β (γ z))) := by
      ext z; simp only [g, cotangentBivectorSum_apply, map_sum, map_smul, smul_eq_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hg_eq]; exact DifferentiableOn.fun_sum fun α hα ↦ DifferentiableOn.fun_sum fun β hβ ↦
      ((hcot_diff α hα).mul (hcot_diff β hβ)).const_mul _
  have hev : g =ᶠ[𝓝 (0 : ℂ)] 0 := by
    filter_upwards [hγ_cont.continuousAt (hU_open.mem_nhds (by simpa [γ]))] with z hz
    dsimp only [g, Pi.zero_apply]; rw [hzero (γ z) hz a b, map_zero]
  simpa [g, γ, ℓ] using (hg_diff.analyticOnNhd hΩ_open
    ).eqOn_zero_of_preconnected_of_eventuallyEq_zero hΩ_preconn h0Ω hev h1Ω

/-- If $0 \notin \mathcal{A}$ and `coordTrigPrepotential A c` satisfies the commutativity
equations on `TrigAnalyticDomain`, then `cotangentBivectorSum` vanishes on `TrigRegDomain`. -/
theorem cotangentBivectorSum_eq_zero_on_trigRegDomain_of_satisfiesCommutativityOn {N : ℕ}
    {A : Finset (Fin N → ℂ)} (h0 : ∀ α ∈ A, α ≠ 0) {c : (Fin N → ℂ) → ℂ}
    (hcomm : SatisfiesCommutativityOn (coordTrigPrepotential A c)
      (TrigAnalyticDomain (stdComplexBilin N) A)) :
    ∀ x ∈ TrigRegDomain (stdComplexBilin N) A, ∀ a b : Fin N → ℂ,
      cotangentBivectorSum A c x a b = 0 :=
  cotangentBivectorSum_eq_zero_on_trigRegDomain_of_isOpen (isOpen_trigAnalyticDomain A)
    (trigAnalyticDomain_subset_trigRegDomain (stdComplexBilin N) A)
    (trigAnalyticDomain_nonempty h0)
    (fun _ hx ↦ (satisfiesCommutativityAt_coordTrigPrepotential_iff A c hx).mp
      (satisfiesCommutativityOn_iff _ _ |>.mp hcomm _ hx))

end CotangentBivector
end
end Papers.arxiv_2210_03111
