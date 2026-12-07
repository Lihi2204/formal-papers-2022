module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Felix Bartel, "Error Guarantees for Least
   Squares Approximation with Noisy Samples in Domain Adaptation", arXiv:2204.04436,
   https://arxiv.org/abs/2204.04436. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.FunctionalSpaces.DifferenceBesov.Basic
public import Papers.arxiv_2204_04436.BoundedVariationSmoothness
public import Papers.arxiv_2204_04436.SplineAndBesovUnitInterval
public import Papers.arxiv_2204_04436.WeightedLeastSquaresDefs

import Mathlib.Analysis.BoundedVariation
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Counterexamples to Source Paper Statement Discrepancies (Part 2)

This module formalizes explicit, standard-Lean-axiom counterexamples refuting the literal
statement discrepancies in Remark 3.3 and Remark 4.4 of Felix Bartel, *Error Guarantees for Least
Squares Approximation with Noisy Samples in Domain Adaptation* (`arXiv:2204.04436v3`). Additional
counterexamples appear in `ErrataCounterexamples.lean` and `ErrataCounterexamples3.lean`.

## Main declarations

* `Papers.arxiv_2204_04436.erratum_line559_remark33_L2LInf`: `Bool` counterexample showing
  `bestL2LInfError` can strictly exceed `√(N(V_m)) * bestL2Error` when `f ∉ V_m` (Remark 3.3).
* `Papers.arxiv_2204_04436.erratum_lines793_798_besov_diff`: counterexamples to lines 793 and 798
  of Remark `\ref{crazyfunctionspaces}` (`Δ_h^2 f ∈ BV` vs `Δ_h^2 f' ∉ L₁`, and `step ∈ X⁰ \ X¹`).

## Source correspondence

* `paper_expand.tex`: lines 559, 793, and 798.

## Formalization Notes

Every theorem in this module constructs an explicit object satisfying all standing and local
hypotheses of the corresponding claim in `arXiv:2204.04436v3` and proves the strict negation of
the flawed statement.
-/

public section

namespace Papers.arxiv_2204_04436

open MeasureTheory Set Filter Topology Real
open scoped ENNReal InnerProductSpace

local instance instFactOneLeOneENNRealErr2 : Fact ((1 : ℝ≥0∞) ≤ 1) := ⟨le_rfl⟩
local instance instFactOneLeTwoENNRealErr2 : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩

/-! ### Line 559: Remark 3.3 `L_∞` vs `L_2` Projection Error Bound -/

/-- Counterexample to Remark 3.3 (line 559, `arXiv:2204.04436v3`): on `Bool` with
`μ = (1/100) δ_{false} + (99/100) δ_{true}`, `V_1 = span {1}`, and `f = 1_{false}`,
`bestL2LInfError = 99/100 > √(N(V_1)) * bestL2Error = √(99/10000)`. -/
theorem erratum_line559_remark33_L2LInf :
    let μ : Measure Bool :=
      (1 / 100 : ℝ≥0∞) • Measure.dirac false + (99 / 100 : ℝ≥0∞) • Measure.dirac true
    let η : Fin 1 → Bool → ℂ := fun _ _ ↦ 1
    let f : Bool → ℂ := fun b ↦ if b then 0 else 1
    IsProbabilityMeasure μ ∧
      (∀ k : Fin 1, ∀ x : Bool, ‖η k x‖ ≤ 1) ∧
      ∃ (hηmem : ∀ k : Fin 1, MemLp (η k) 2 μ) (hfmem : MemLp f 2 μ),
        let ηLp : Fin 1 → Lp ℂ 2 μ := fun k ↦ (hηmem k).toLp (η k)
        let fLp : Lp ℂ 2 μ := hfmem.toLp f
        Orthonormal ℂ ηLp ∧
          (∀ k, (ηLp k : Bool → ℂ) =ᵐ[μ] η k) ∧
          ((fLp : Bool → ℂ) =ᵐ[μ] f) ∧
          Real.sqrt (christoffelSup η) * bestL2Error ηLp fLp <
            bestL2LInfError η ηLp f fLp := by
  intro μ η f
  have hμ_univ : μ Set.univ = 1 := by
    simp only [μ, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
    rw [show (1 / 100 : ℝ≥0∞) = ENNReal.ofReal (1 / 100) by
        rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat],
      show (99 / 100 : ℝ≥0∞) = ENNReal.ofReal (99 / 100) by
        rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_ofNat, ENNReal.ofReal_ofNat],
      ← ENNReal.ofReal_add (by norm_num) (by norm_num),
      show (1 / 100 : ℝ) + 99 / 100 = 1 by norm_num, ENNReal.ofReal_one]
  have hprob : IsProbabilityMeasure μ := ⟨hμ_univ⟩
  have hμ_pt (b : Bool) : μ {b} = if b then (99 / 100 : ℝ≥0∞) else (1 / 100 : ℝ≥0∞) := by
    cases b <;> simp [μ]
  have hμ_real (b : Bool) : μ.real {b} = if b then (99 / 100 : ℝ) else (1 / 100 : ℝ) := by
    rw [measureReal_def, hμ_pt b]
    cases b <;> norm_num
  have hηmem : ∀ k : Fin 1, MemLp (η k) 2 μ := fun _ ↦
    MemLp.of_bound (Measurable.of_discrete).aestronglyMeasurable 1
      (.of_forall fun _ ↦ by simp [η])
  have hfmem : MemLp f 2 μ :=
    MemLp.of_bound (Measurable.of_discrete).aestronglyMeasurable 1
      (.of_forall fun b ↦ by cases b <;> simp [f])
  let ηLp : Fin 1 → Lp ℂ 2 μ := fun k ↦ (hηmem k).toLp (η k)
  let fLp : Lp ℂ 2 μ := hfmem.toLp f
  have hη_ae : ∀ k, (ηLp k : Bool → ℂ) =ᵐ[μ] η k := fun k ↦ (hηmem k).coeFn_toLp
  have hf_ae : (fLp : Bool → ℂ) =ᵐ[μ] f := hfmem.coeFn_toLp
  have horth : Orthonormal ℂ ηLp := by
    rw [orthonormal_iff_ite]
    intro k l
    rw [Subsingleton.elim k l]
    simp only [↓reduceIte, L2.inner_def]
    have hae : (fun b : Bool ↦ inner ℂ ((ηLp l : Bool → ℂ) b) ((ηLp l : Bool → ℂ) b)) =ᵐ[μ]
        fun _ ↦ (1 : ℂ) := by
      filter_upwards [hη_ae l] with b hb; simp [hb, η]
    rw [integral_congr_ae hae, integral_const, Complex.real_smul, measureReal_def, hμ_univ]
    norm_num
  have hcoeff : bestL2Coeffs ηLp fLp 0 = (1 / 100 : ℂ) := by
    rw [bestL2Coeffs_apply, L2.inner_def]
    have hae : (fun b : Bool ↦ inner ℂ ((ηLp 0 : Bool → ℂ) b) ((fLp : Bool → ℂ) b)) =ᵐ[μ]
        fun b ↦ f b := by
      filter_upwards [hη_ae 0, hf_ae] with b hηb hfb; simp [hηb, hfb, η]
    rw [integral_congr_ae hae, integral_fintype Integrable.of_finite, Fintype.sum_bool]
    simp [hμ_real, f, Complex.real_smul]
  have hchr : christoffelSup η = 1 := by
    rw [christoffelSup_def]
    have hfn : christoffel η = fun _ : Bool ↦ (1 : ℝ) := by ext b; simp [christoffel_apply, η]
    rw [hfn, ciSup_const]
  have hb2 : bestL2Error ηLp fLp = Real.sqrt (99 / 10000) := by
    have hsq : bestL2Error ηLp fLp ^ 2 = 99 / 10000 := by
      rw [bestL2Error_apply, bestL2Approx_eq_sum_coeffs, Fin.sum_univ_one, hcoeff,
        InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def]
      have hae : (fun b : Bool ↦
          inner ℂ (((fLp - (1 / 100 : ℂ) • ηLp 0 : Lp ℂ 2 μ) : Bool → ℂ) b)
            (((fLp - (1 / 100 : ℂ) • ηLp 0 : Lp ℂ 2 μ) : Bool → ℂ) b)) =ᵐ[μ]
          fun b ↦ (((if b then (1 / 10000 : ℝ) else (9801 / 10000 : ℝ)) : ℝ) : ℂ) := by
        filter_upwards [Lp.coeFn_sub fLp ((1 / 100 : ℂ) • ηLp 0),
          Lp.coeFn_smul (1 / 100 : ℂ) (ηLp 0), hf_ae, hη_ae 0] with b hsub hsm hfb hηb
        rw [hsub, Pi.sub_apply, hsm, Pi.smul_apply, smul_eq_mul, hfb, hηb]
        cases b <;> simp [f, η] <;> norm_num
      rw [integral_congr_ae hae, integral_fintype Integrable.of_finite, Fintype.sum_bool]
      simp [hμ_real, Complex.real_smul]; norm_num
    rw [← hsq, Real.sqrt_sq (bestL2Error_nonneg _ _)]
  have hinf : bestL2LInfError η ηLp f fLp = 99 / 100 := by
    have hm : AEStronglyMeasurable (fun x ↦ f x - evalSpan η (bestL2Coeffs ηLp fLp) x) μ :=
      (Measurable.of_discrete).aestronglyMeasurable
    rw [bestL2LInfError_eq_eLpNormEssSup _ _ _ _ hm]
    have hfn : (fun x : Bool ↦ f x - evalSpan η (bestL2Coeffs ηLp fLp) x) =
        fun b ↦ if b then (-1 / 100 : ℂ) else (99 / 100 : ℂ) := by
      ext b; simp only [evalSpan_apply, Fin.sum_univ_one, hcoeff]
      cases b <;> simp [f, η] <;> norm_num
    have h99 : ‖(99 / 100 : ℂ)‖ₑ = ENNReal.ofReal (99 / 100) := by
      rw [← ofReal_norm, show (99 / 100 : ℂ) = ((99 / 100 : ℝ) : ℂ) by norm_num,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by norm_num)]
    have h1 : ‖(-1 / 100 : ℂ)‖ₑ = ENNReal.ofReal (1 / 100) := by
      rw [← ofReal_norm, show (-1 / 100 : ℂ) = ((-1 / 100 : ℝ) : ℂ) by norm_num,
        Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by norm_num)]; norm_num
    have hess : eLpNormEssSup (fun x ↦ f x - evalSpan η (bestL2Coeffs ηLp fLp) x) μ =
        ENNReal.ofReal (99 / 100) := by
      rw [hfn, eLpNormEssSup_eq_essSup_eNorm]
      refine le_antisymm ?_ ?_
      · refine essSup_le_of_ae_le _ (.of_forall fun b ↦ ?_)
        cases b
        · simp [h99]
        · dsimp only; simp only [ite_true]; rw [h1]; exact ENNReal.ofReal_le_ofReal (by norm_num)
      · have hle : ∀ᵐ b : Bool ∂μ,
            ‖if b then (-1 / 100 : ℂ) else (99 / 100 : ℂ)‖ₑ ≤
              essSup (fun b : Bool ↦ ‖if b then (-1 / 100 : ℂ) else (99 / 100 : ℂ)‖ₑ) μ :=
          ENNReal.ae_le_essSup _
        by_contra! hlt
        have hnull : μ {false} = 0 := by
          refine measure_mono_null (fun b hb ↦ ?_) hle
          simp only [Set.mem_singleton_iff] at hb; subst hb
          rw [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le]
          change essSup _ μ < ‖(if false then (-1 / 100 : ℂ) else (99 / 100 : ℂ))‖ₑ
          rwa [show (if false then (-1 / 100 : ℂ) else (99 / 100 : ℂ)) = 99 / 100 from rfl, h99]
        rw [hμ_pt false] at hnull; norm_num at hnull
    rw [hess, ENNReal.toReal_ofReal (by norm_num)]
  refine ⟨hprob, fun _ _ ↦ by simp [η], hηmem, hfmem, horth, hη_ae, hf_ae, ?_⟩
  rw [hchr, Real.sqrt_one, one_mul, hb2, hinf, Real.sqrt_lt' (by norm_num)]
  norm_num

/-! ### Lines 793 and 798: Remark `\ref{crazyfunctionspaces}` Besov Difference Errata -/

private lemma boundedVariationOn_sub {f g : ℝ → ℝ} {s : Set ℝ}
    (hf : BoundedVariationOn f s) (hg : BoundedVariationOn g s) :
    BoundedVariationOn (f - g) s := by
  have hle : eVariationOn (f - g) s ≤ eVariationOn f s + eVariationOn g s := by
    refine iSup_le ?_
    rintro ⟨n, u, u_mono, u_mem⟩
    calc ∑ i ∈ Finset.range n, edist ((f - g) (u (i + 1))) ((f - g) (u i))
        ≤ ∑ i ∈ Finset.range n,
            (edist (f (u (i + 1))) (f (u i)) + edist (g (u (i + 1))) (g (u i))) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [eDist_eq_eNorm_sub, eDist_eq_eNorm_sub, eDist_eq_eNorm_sub,
            show (f - g) (u (i + 1)) - (f - g) (u i) =
              (f (u (i + 1)) - f (u i)) - (g (u (i + 1)) - g (u i)) by simp; ring]
          exact eNorm_sub_le
      _ = (∑ i ∈ Finset.range n, edist (f (u (i + 1))) (f (u i))) +
            (∑ i ∈ Finset.range n, edist (g (u (i + 1))) (g (u i))) := Finset.sum_add_distrib
      _ ≤ eVariationOn f s + eVariationOn g s :=
          add_le_add (eVariationOn.sum_le u_mono u_mem) (eVariationOn.sum_le u_mono u_mem)
  exact ne_top_of_lt (hle.trans_lt (ENNReal.add_lt_top.mpr ⟨hf.lt_top, hg.lt_top⟩))

private lemma boundedVariationOn_sqrt_projIcc_shift (c : ℝ) :
    BoundedVariationOn (fun x : ℝ ↦ 2 * Real.sqrt (Set.projIcc (0 : ℝ) 1 zero_le_one (x + c)))
      Set.univ := by
  refine MonotoneOn.boundedVariationOn (C := 2) (fun x _ y _ hxy ↦ ?_) fun x _ ↦ ?_
  · gcongr
    exact Subtype.coe_le_coe.mpr
      (Set.monotone_projIcc (a := (0 : ℝ)) (b := 1) (h := zero_le_one) (by linarith))
  · have h1 : (Set.projIcc (0 : ℝ) 1 zero_le_one (x + c) : ℝ) ≤ 1 :=
      (Set.projIcc 0 1 zero_le_one (x + c)).2.2
    rw [abs_of_nonneg (by positivity)]
    linarith [Real.sqrt_le_one.mpr h1]

private lemma eLpNorm_fwdDiff_sqrt_projIcc_le (h : ℝ) :
    eLpNorm (MeasureTheory.fwdDiff h
      (fun x : ℝ ↦ 2 * Real.sqrt (Set.projIcc (0 : ℝ) 1 zero_le_one x))) 1 volume ≤
      ENNReal.ofReal (2 * |h|) := by
  let f : ℝ → ℝ := fun x ↦ 2 * Real.sqrt (Set.projIcc (0 : ℝ) 1 zero_le_one x)
  have hf_mono : Monotone f := fun _ _ hxy ↦ by
    dsimp only [f]; gcongr
    exact Subtype.coe_le_coe.mpr
      (Set.monotone_projIcc (a := (0 : ℝ)) (b := 1) (h := zero_le_one) hxy)
  have hf_cont : Continuous f :=
    continuous_const.mul
      (Real.continuous_sqrt.comp (continuous_subtype_val.comp continuous_projIcc))
  have hpos_case : ∀ t : ℝ, 0 < t →
      eLpNorm (MeasureTheory.fwdDiff t f) 1 volume ≤ ENNReal.ofReal (2 * t) := by
    intro t ht
    have hfd_cont : Continuous (MeasureTheory.fwdDiff t f) := by
      rw [MeasureTheory.fwdDiff_def]
      exact (hf_cont.comp (continuous_id.add continuous_const)).sub hf_cont
    have hfd_nn : ∀ x, 0 ≤ MeasureTheory.fwdDiff t f x := fun x ↦ by
      rw [MeasureTheory.fwdDiff_apply]; exact sub_nonneg.mpr (hf_mono (by linarith))
    have hfd_zero : ∀ x ∉ Set.Ioc (-t) 1, MeasureTheory.fwdDiff t f x = 0 := by
      intro x hx
      rw [MeasureTheory.fwdDiff_apply]
      rcases lt_or_ge 1 x with h1x | hx1
      · have hxt : 1 ≤ x + t := by linarith
        simp [f, congrArg Subtype.val (Set.projIcc_of_right_le zero_le_one h1x.le),
          congrArg Subtype.val (Set.projIcc_of_right_le zero_le_one hxt)]
      · have hle : x ≤ -t := by by_contra! hgt; exact hx ⟨hgt, hx1⟩
        have hx0 : x ≤ 0 := by linarith
        have hxt0 : x + t ≤ 0 := by linarith
        simp [f, congrArg Subtype.val (Set.projIcc_of_le_left zero_le_one hx0),
          congrArg Subtype.val (Set.projIcc_of_le_left zero_le_one hxt0)]
    have hfd_int : Integrable (MeasureTheory.fwdDiff t f) volume :=
      (hfd_cont.continuousOn.integrableOn_Icc.mono_set
        Set.Ioc_subset_Icc_self).integrable_of_forall_notMem_eq_zero hfd_zero
    have hint_val : ∫ x in (-t)..1, MeasureTheory.fwdDiff t f x = 2 * t := by
      have hf_shift : IntervalIntegrable (fun x ↦ f (x + t)) volume (-t) 1 :=
        (hf_cont.comp (continuous_id.add continuous_const)).intervalIntegrable (-t) 1
      simp_rw [MeasureTheory.fwdDiff_apply]
      rw [intervalIntegral.integral_sub hf_shift (hf_cont.intervalIntegrable (-t) 1),
        intervalIntegral.integral_comp_add_right f t]
      have hs1 := intervalIntegral.integral_add_adjacent_intervals
        (hf_cont.intervalIntegrable (μ := volume) 0 1)
        (hf_cont.intervalIntegrable (μ := volume) 1 (1 + t))
      have hs2 := intervalIntegral.integral_add_adjacent_intervals
        (hf_cont.intervalIntegrable (μ := volume) (-t) 0)
        (hf_cont.intervalIntegrable (μ := volume) 0 1)
      have hz : ∫ x in (-t)..0, f x = 0 := by
        have heq : ∫ x in (-t)..0, f x = ∫ _ in (-t)..0, (0 : ℝ) :=
          intervalIntegral.integral_congr fun x hx ↦ by
            rw [Set.uIcc_of_le (by linarith)] at hx
            simp [f, congrArg Subtype.val (Set.projIcc_of_le_left zero_le_one hx.2)]
        rw [heq, intervalIntegral.integral_zero]
      have ho : ∫ x in (1 : ℝ)..(1 + t), f x = 2 * t := by
        have heq : ∫ x in (1 : ℝ)..(1 + t), f x = ∫ _ in (1 : ℝ)..(1 + t), (2 : ℝ) :=
          intervalIntegral.integral_congr fun x hx ↦ by
            rw [Set.uIcc_of_le (by linarith)] at hx
            simp [f, congrArg Subtype.val (Set.projIcc_of_right_le zero_le_one hx.1)]
        rw [heq, intervalIntegral.integral_const, smul_eq_mul]; ring
      rw [neg_add_cancel]
      linarith
    have hint_all : ∫ x, ‖MeasureTheory.fwdDiff t f x‖ ∂volume = 2 * t := by
      have hae : (fun x ↦ ‖MeasureTheory.fwdDiff t f x‖) = MeasureTheory.fwdDiff t f := by
        ext x; rw [Real.norm_eq_abs, abs_of_nonneg (hfd_nn x)]
      rw [hae, ← setIntegral_eq_integral_of_forall_compl_eq_zero hfd_zero,
        ← intervalIntegral.integral_of_le (by linarith : -t ≤ 1), hint_val]
    rw [eLpNorm_one_eq_lintegral_eNorm hfd_cont.aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_eNorm hfd_int, hint_all]
  rcases lt_trichotomy h 0 with hneg | rfl | hpos
  · have hcomp : MeasureTheory.fwdDiff h f =
        -(MeasureTheory.fwdDiff (-h) f ∘ fun x ↦ x + h) := by
      ext x; simp [MeasureTheory.fwdDiff_apply, show x + h + -h = x by ring]
    have hsm : StronglyMeasurable (MeasureTheory.fwdDiff (-h) f) := by
      rw [MeasureTheory.fwdDiff_def]
      exact (hf_cont.comp (continuous_id.add continuous_const)).stronglyMeasurable.sub
        hf_cont.stronglyMeasurable
    rw [hcomp, eLpNorm_neg, eLpNorm_comp_measurePreserving hsm.aestronglyMeasurable
      (measurePreserving_add_right volume h), abs_of_neg hneg]
    exact hpos_case (-h) (neg_pos.mpr hneg)
  · have hzero : MeasureTheory.fwdDiff (0 : ℝ) f = 0 := by ext x; simp [MeasureTheory.fwdDiff_apply]
    rw [hzero]; simp
  · rw [abs_of_pos hpos]; exact hpos_case h hpos

private lemma fwdDiff_step_eLpNorm_le (h : ℝ) :
    let step : ℝ → ℝ := fun x ↦ if x ≤ 1 / 2 then 0 else 1
    eLpNorm (MeasureTheory.fwdDiff h (bvUnitExt step)) 1 volume ≤ ENNReal.ofReal |h| := by
  intro step
  have hstep_eq : bvUnitExt step = step := by
    ext x; rw [bvUnitExt_apply]
    by_cases hx : x ≤ 1 / 2
    · have hpx : (Set.projIcc (0 : ℝ) 1 zero_le_one x : ℝ) ≤ 1 / 2 := by
        rcases le_or_gt x 0 with hx0 | hx0
        · rw [congrArg Subtype.val (Set.projIcc_of_le_left zero_le_one hx0)]; norm_num
        · rw [congrArg Subtype.val
            (Set.projIcc_of_mem zero_le_one ⟨hx0.le, hx.trans (by norm_num)⟩)]; exact hx
      dsimp only [step]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hpx h, ite_eq_left_iff.mpr fun h ↦ absurd hx h]
    · push Not at hx
      have hpx : 1 / 2 < (Set.projIcc (0 : ℝ) 1 zero_le_one x : ℝ) := by
        rcases le_or_gt x 1 with hx1 | hx1
        · rw [congrArg Subtype.val
            (Set.projIcc_of_mem zero_le_one ⟨(by linarith : 0 ≤ x), hx1⟩)]; exact hx
        · rw [congrArg Subtype.val (Set.projIcc_of_right_le zero_le_one hx1.le)]; norm_num
      dsimp only [step]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hpx),
        ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hx)]
  rw [hstep_eq]
  have hpos_case : ∀ t : ℝ, 0 < t →
      eLpNorm (MeasureTheory.fwdDiff t step) 1 volume ≤ ENNReal.ofReal t := by
    intro t ht
    have hfd_ind : MeasureTheory.fwdDiff t step =
        Set.indicator (Set.Ioc (1 / 2 - t) (1 / 2)) (fun _ ↦ (1 : ℝ)) := by
      ext x
      rw [MeasureTheory.fwdDiff_apply, Set.indicator_apply]
      dsimp only [step]
      rcases le_or_gt (x + t) (1 / 2) with h1 | h1 <;> rcases le_or_gt x (1 / 2) with h2 | h2
      · have hnot : x ∉ Set.Ioc (1 / 2 - t) (1 / 2) := fun hm ↦ by linarith [hm.1]
        rw [ite_eq_left_iff.mpr fun h ↦ absurd h1 h, ite_eq_left_iff.mpr fun h ↦ absurd h2 h,
          ite_eq_right_iff.mpr fun hm ↦ absurd hm hnot]
        norm_num
      · linarith
      · have hmem : x ∈ Set.Ioc (1 / 2 - t) (1 / 2) := ⟨by linarith, h2⟩
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr h1),
          ite_eq_left_iff.mpr fun h ↦ absurd h2 h, ite_eq_left_iff.mpr fun hm ↦ absurd hmem hm]
        norm_num
      · have hnot : x ∉ Set.Ioc (1 / 2 - t) (1 / 2) := fun hm ↦ absurd hm.2 (not_le.mpr h2)
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr h1),
          ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr h2),
          ite_eq_right_iff.mpr fun hm ↦ absurd hm hnot]
        norm_num
    have hm_ind : Measurable (Set.indicator (Set.Ioc (1 / 2 - t) (1 / 2)) (fun _ ↦ (1 : ℝ))) :=
      measurable_const.indicator measurableSet_Ioc
    rw [hfd_ind, eLpNorm_one_eq_lintegral_eNorm hm_ind.aestronglyMeasurable]
    have hnorm_ind : (fun x ↦ ‖Set.indicator (Set.Ioc (1 / 2 - t) (1 / 2)) (fun _ ↦ (1 : ℝ)) x‖ₑ) =
        Set.indicator (Set.Ioc (1 / 2 - t) (1 / 2)) (fun _ ↦ (1 : ℝ≥0∞)) := by
      ext x; rw [Set.indicator_apply, Set.indicator_apply]; split_ifs <;> simp
    rw [hnorm_ind, lintegral_indicator measurableSet_Ioc, setLIntegral_one, Real.volume_Ioc,
      show (1 / 2 : ℝ) - (1 / 2 - t) = t by ring]
  rcases lt_trichotomy h 0 with hneg | rfl | hpos
  · have hcomp : MeasureTheory.fwdDiff h step =
        -(MeasureTheory.fwdDiff (-h) step ∘ fun x ↦ x + h) := by
      ext x; simp [MeasureTheory.fwdDiff_apply, show x + h + -h = x by ring]
    have hsm : StronglyMeasurable (MeasureTheory.fwdDiff (-h) step) := by
      rw [MeasureTheory.fwdDiff_def]
      have hm_step : Measurable step :=
        Measurable.ite measurableSet_Iic measurable_const measurable_const
      exact ((hm_step.comp (measurable_id.add_const (-h))).sub hm_step).stronglyMeasurable
    rw [hcomp, eLpNorm_neg, eLpNorm_comp_measurePreserving hsm.aestronglyMeasurable
      (measurePreserving_add_right volume h), abs_of_neg hneg]
    exact hpos_case (-h) (neg_pos.mpr hneg)
  · have hzero : MeasureTheory.fwdDiff (0 : ℝ) step = 0 := by
      ext x; simp [MeasureTheory.fwdDiff_apply]
    rw [hzero]; simp
  · rw [abs_of_pos hpos]; exact hpos_case h hpos

/-- Counterexamples to Remark `\ref{crazyfunctionspaces}` (lines 793 and 798,
`arXiv:2204.04436v3`):
1. `f(x) = 2 √(proj_{[0,1]} x)` lies in `BV(ℝ)` with `Δ_h^2 f ∈ BV(ℝ)` and
   `‖Δ_h^2 f‖_{L₁} / |h| ≤ 4`, and `f' = g ∈ L₁(0, 1)`, yet
   `sup_{h>0} ‖Δ_h^2 g‖_{L₁(0,1)} / |h| = ∞`.
2. `step = 1_{(1/2, ∞)}` lies in `X⁰` with `‖Δ_h^2 (bvUnitExt step)‖_{L₁} ≤ 2 |h|`, yet
   `step ∉ X¹` (discontinuous at `1 / 2`). -/
theorem erratum_lines793_798_besov_diff :
    let f : ℝ → ℝ := fun x ↦ 2 * Real.sqrt (Set.projIcc (0 : ℝ) 1 zero_le_one x)
    let g : ℝ → ℝ := fun x ↦ if x ≤ 0 then 0 else x ^ (-1 / 2 : ℝ)
    let step : ℝ → ℝ := fun x ↦ if x ≤ 1 / 2 then 0 else 1
    (BoundedVariationOn f Set.univ ∧
      (∀ h : ℝ, BoundedVariationOn (MeasureTheory.fwdDiff h (MeasureTheory.fwdDiff h f))
        Set.univ) ∧
      (∀ h : ℝ, h ≠ 0 →
        (eLpNorm (MeasureTheory.fwdDiff h (MeasureTheory.fwdDiff h f)) 1 volume).toReal / |h| ≤
          4) ∧
      IntegrableOn g (Set.Ioo (0 : ℝ) 1) volume ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, f t = f 0 + ∫ x in (0 : ℝ)..t, g x) ∧
      (∀ C : ℝ, ∃ h : ℝ, 0 < h ∧ C <
        (eLpNorm (MeasureTheory.fwdDiff h (MeasureTheory.fwdDiff h g)) 1
          (volume.restrict (Set.Ioo (0 : ℝ) 1))).toReal / |h|)) ∧
    (MemXS 0 step ∧
      (∀ h : ℝ,
        (eLpNorm (MeasureTheory.fwdDiff h (MeasureTheory.fwdDiff h (bvUnitExt step))) 1
          volume).toReal ≤ 2 * |h|) ∧
      ¬ ContinuousOn step (Set.Icc (0 : ℝ) 1) ∧
      ¬ MemXS 1 step) := by
  intro f g step
  have hf_bv : BoundedVariationOn f Set.univ := by
    simpa [f] using boundedVariationOn_sqrt_projIcc_shift 0
  have hf_fd_bv : ∀ h : ℝ,
      BoundedVariationOn (MeasureTheory.fwdDiff h (MeasureTheory.fwdDiff h f)) Set.univ := by
    intro h
    have heq : MeasureTheory.fwdDiff h (MeasureTheory.fwdDiff h f) =
        ((fun x ↦ f (x + 2 * h)) - fun x ↦ f (x + h)) - ((fun x ↦ f (x + h)) - f) := by
      ext x
      simp only [Pi.sub_apply, MeasureTheory.fwdDiff_apply,
        show x + h + h = x + 2 * h by ring]
    rw [heq]
    exact boundedVariationOn_sub
      (boundedVariationOn_sub (boundedVariationOn_sqrt_projIcc_shift (2 * h))
        (boundedVariationOn_sqrt_projIcc_shift h))
      (boundedVariationOn_sub (boundedVariationOn_sqrt_projIcc_shift h) hf_bv)
  have hf_fd_l1 : ∀ h : ℝ, h ≠ 0 →
      (eLpNorm (MeasureTheory.fwdDiff h (MeasureTheory.fwdDiff h f)) 1 volume).toReal / |h| ≤
        4 := by
    intro h hh
    have hf_cont : Continuous f :=
      continuous_const.mul
        (Real.continuous_sqrt.comp (continuous_subtype_val.comp continuous_projIcc))
    have hfd_sm : StronglyMeasurable (MeasureTheory.fwdDiff h f) := by
      rw [MeasureTheory.fwdDiff_def]
      exact (hf_cont.comp (continuous_id.add continuous_const)).stronglyMeasurable.sub
        hf_cont.stronglyMeasurable
    have heq : MeasureTheory.fwdDiff h (MeasureTheory.fwdDiff h f) =
        (MeasureTheory.fwdDiff h f ∘ fun x ↦ x + h) - MeasureTheory.fwdDiff h f := by
      ext x; simp [MeasureTheory.fwdDiff_apply]
    have hbound : eLpNorm (MeasureTheory.fwdDiff h (MeasureTheory.fwdDiff h f)) 1 volume ≤
        ENNReal.ofReal (4 * |h|) := by
      rw [heq]
      calc eLpNorm ((MeasureTheory.fwdDiff h f ∘ fun x ↦ x + h) -
            MeasureTheory.fwdDiff h f) 1 volume
          ≤ eLpNorm (MeasureTheory.fwdDiff h f ∘ fun x ↦ x + h) 1 volume +
              eLpNorm (MeasureTheory.fwdDiff h f) 1 volume := eLpNorm_sub_le le_rfl
        _ = 2 * eLpNorm (MeasureTheory.fwdDiff h f) 1 volume := by
            rw [eLpNorm_comp_measurePreserving hfd_sm.aestronglyMeasurable
              (measurePreserving_add_right volume h), two_mul]
        _ ≤ 2 * ENNReal.ofReal (2 * |h|) :=
            mul_le_mul_of_nonneg_left (eLpNorm_fwdDiff_sqrt_projIcc_le h) zero_le
        _ = ENNReal.ofReal (4 * |h|) := by
            rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]; ring_nf
    have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound
    rw [ENNReal.toReal_ofReal (by positivity)] at htr
    exact (div_le_iff₀ (abs_pos.mpr hh)).mpr htr
  have hg_int_on : IntegrableOn g (Set.Ioo (0 : ℝ) 1) volume := by
    have hrpow : IntervalIntegrable (fun x : ℝ ↦ x ^ (-1 / 2 : ℝ)) volume 0 1 :=
      intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -1 / 2)
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one] at hrpow
    exact hrpow.congr_fun (fun x hx ↦ by simp [g, not_le.mpr hx.1]) measurableSet_Ioo
  have hf_prim : ∀ t ∈ Set.Icc (0 : ℝ) 1, f t = f 0 + ∫ x in (0 : ℝ)..t, g x := by
    intro t ht
    have h0 : f 0 = 0 := by simp [f]
    have ht_eq : f t = 2 * Real.sqrt t := by simp [f, Set.projIcc_of_mem zero_le_one ht]
    have hcongr : (∫ x in (0 : ℝ)..t, g x) = ∫ x in (0 : ℝ)..t, x ^ (-1 / 2 : ℝ) := by
      rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1]
      exact setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ by simp [g, not_le.mpr hx.1]
    have hrpow_int : ∫ x in (0 : ℝ)..t, x ^ (-1 / 2 : ℝ) =
        (t ^ ((-1 / 2 : ℝ) + 1) - (0 : ℝ) ^ ((-1 / 2 : ℝ) + 1)) / ((-1 / 2 : ℝ) + 1) :=
      integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -1 / 2))
    rw [hcongr, hrpow_int, show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num, Real.zero_rpow (by norm_num),
      sub_zero, ← Real.sqrt_eq_rpow, h0, zero_add, ht_eq]
    ring
  have hg_blowup : ∀ C : ℝ, ∃ h : ℝ, 0 < h ∧ C <
      (eLpNorm (MeasureTheory.fwdDiff h (MeasureTheory.fwdDiff h g)) 1
        (volume.restrict (Set.Ioo (0 : ℝ) 1))).toReal / |h| := by
    intro C
    let M : ℝ := 9 * (max C 0 + 1)
    let h : ℝ := min (1 / 4) (M⁻¹ ^ 2)
    have hM_pos : 0 < M := by positivity
    have hh_pos : 0 < h := lt_min (by norm_num) (by positivity)
    have hh_le_quarter : h ≤ 1 / 4 := min_le_left _ _
    have hsqrt_le : Real.sqrt h ≤ M⁻¹ := by
      have h1 := Real.sqrt_le_sqrt (min_le_right (1 / 4) (M⁻¹ ^ 2))
      rwa [Real.sqrt_sq (inv_nonneg.mpr hM_pos.le)] at h1
    have hM_le_inv_sqrt : M ≤ (Real.sqrt h)⁻¹ := by
      rw [← inv_inv M]; exact inv_anti₀ (Real.sqrt_pos.mpr hh_pos) hsqrt_le
    have hg_shift_int : ∀ c : ℝ, 0 < c →
        IntegrableOn (fun x ↦ g (x + c)) (Set.Ioo (0 : ℝ) 1) volume := fun c hc ↦ by
      have hcont : ContinuousOn (fun x : ℝ ↦ (x + c) ^ (-1 / 2 : ℝ)) (Set.Icc 0 1) :=
        ContinuousOn.rpow_const (continuous_id.add continuous_const).continuousOn
          fun x hx ↦ Or.inl (by linarith [hx.1])
      exact (hcont.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self).congr_fun
        (fun x hx ↦ by simp [g, not_le.mpr (by linarith [hx.1] : 0 < x + c)]) measurableSet_Ioo
    have hfd_int : IntegrableOn (MeasureTheory.fwdDiff h (MeasureTheory.fwdDiff h g))
        (Set.Ioo (0 : ℝ) 1) volume := by
      have heq : MeasureTheory.fwdDiff h (MeasureTheory.fwdDiff h g) =
          fun x ↦ g (x + 2 * h) - 2 * g (x + h) + g x := by
        ext x; simp only [MeasureTheory.fwdDiff_apply]
        rw [show x + h + h = x + 2 * h by ring]; ring
      rw [heq]
      exact ((hg_shift_int (2 * h) (by positivity)).sub
        ((hg_shift_int h hh_pos).const_mul 2)).add hg_int_on
    have hfd_ne_top :
        eLpNorm (MeasureTheory.fwdDiff h (MeasureTheory.fwdDiff h g)) 1
          (volume.restrict (Set.Ioo (0 : ℝ) 1)) ≠ ⊤ :=
      (MemLp.eLpNorm_lt_top (memLp_one_iff_integrable.mpr hfd_int)).ne
    have hlow : ∀ x ∈ Set.Ioo (0 : ℝ) (h / 9),
        ‖(Real.sqrt h)⁻¹‖ ≤ ‖MeasureTheory.fwdDiff h (MeasureTheory.fwdDiff h g) x‖ := by
      intro x hx
      have hx1 : 0 < x := hx.1
      have hval : MeasureTheory.fwdDiff h (MeasureTheory.fwdDiff h g) x =
          (x + 2 * h) ^ (-1 / 2 : ℝ) - 2 * (x + h) ^ (-1 / 2 : ℝ) + x ^ (-1 / 2 : ℝ) := by
        simp only [MeasureTheory.fwdDiff_apply, g, not_le.mpr (by linarith : 0 < x + h + h),
          not_le.mpr (by linarith : 0 < x + h), not_le.mpr hx1, ↓reduceIte]
        rw [show x + h + h = x + 2 * h by ring]; ring
      have h1 : 0 ≤ (x + 2 * h) ^ (-1 / 2 : ℝ) := by positivity
      have h2 : (x + h) ^ (-1 / 2 : ℝ) ≤ (Real.sqrt h)⁻¹ := by
        have hsqrt_h : (Real.sqrt h)⁻¹ = h ^ (-1 / 2 : ℝ) := by
          rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg hh_pos.le,
            ← Real.sqrt_eq_rpow]
        rw [hsqrt_h]
        exact Real.rpow_le_rpow_of_nonpos hh_pos (by linarith : h ≤ x + h) (by norm_num)
      have h3 : 3 * (Real.sqrt h)⁻¹ ≤ x ^ (-1 / 2 : ℝ) := by
        have hx_inv : x ^ (-1 / 2 : ℝ) = (Real.sqrt x)⁻¹ := by
          rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg hx1.le,
            ← Real.sqrt_eq_rpow]
        have hsqrt9 : Real.sqrt x ≤ Real.sqrt h / 3 := by
          have h9 : Real.sqrt (h / 9) = Real.sqrt h / 3 := by
            rw [Real.sqrt_div hh_pos.le, show Real.sqrt 9 = 3 by
              rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
          exact (Real.sqrt_le_sqrt hx.2.le).trans_eq h9
        have hinv := inv_anti₀ (Real.sqrt_pos.mpr hx1) hsqrt9
        rw [inv_div, div_eq_mul_inv] at hinv
        linarith
      have hge : (Real.sqrt h)⁻¹ ≤ MeasureTheory.fwdDiff h (MeasureTheory.fwdDiff h g) x := by
        linarith
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity),
        Real.norm_eq_abs, abs_of_nonneg (by linarith [Real.sqrt_pos.mpr hh_pos])]
      exact hge
    have hconst_le :
        ENNReal.ofReal ((Real.sqrt h)⁻¹ * (h / 9)) ≤
          eLpNorm (MeasureTheory.fwdDiff h (MeasureTheory.fwdDiff h g)) 1
            (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
      have hvol : volume.restrict (Set.Ioo (0 : ℝ) (h / 9)) ≠ 0 := by
        simp [Measure.restrict_eq_zero, Real.volume_Ioo, ENNReal.ofReal_eq_zero,
          not_le.mpr (by positivity : 0 < h / 9)]
      have hconst_eq :
          eLpNorm (fun _ : ℝ ↦ (Real.sqrt h)⁻¹) 1 (volume.restrict (Set.Ioo (0 : ℝ) (h / 9))) =
            ENNReal.ofReal ((Real.sqrt h)⁻¹ * (h / 9)) := by
        rw [MeasureTheory.eLpNorm_const _ one_ne_zero hvol, Measure.restrict_apply_univ,
          Real.volume_Ioo, sub_zero, ENNReal.toReal_one, div_one, ENNReal.rpow_one,
          Real.eNorm_eq_ofReal_abs, abs_of_nonneg (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
      have hmono_ae := eLpNorm_mono_ae (f := fun _ : ℝ ↦ (Real.sqrt h)⁻¹)
        (g := MeasureTheory.fwdDiff h (MeasureTheory.fwdDiff h g)) (p := 1)
        (μ := volume.restrict (Set.Ioo (0 : ℝ) (h / 9)))
        aestronglyMeasurable_const ((ae_restrict_iff' measurableSet_Ioo).mpr (.of_forall hlow))
      have hsub : Set.Ioo (0 : ℝ) (h / 9) ⊆ Set.Ioo (0 : ℝ) 1 :=
        fun _ hx ↦ ⟨hx.1, hx.2.trans_le (by linarith)⟩
      have hmono_meas := eLpNorm_mono_measure (MeasureTheory.fwdDiff h (MeasureTheory.fwdDiff h g))
        (p := 1) (Measure.restrict_mono hsub (le_rfl : volume ≤ volume))
      exact hconst_eq.symm.trans_le (hmono_ae.trans hmono_meas)
    have htr := ENNReal.toReal_mono hfd_ne_top hconst_le
    rw [ENNReal.toReal_ofReal (by positivity)] at htr
    refine ⟨h, hh_pos, ?_⟩
    rw [abs_of_pos hh_pos, lt_div_iff₀ hh_pos]
    have hC : C < M / 9 := by dsimp only [M]; linarith [le_max_left C 0]
    nlinarith
  have hstep_xs0 : MemXS 0 step := by
    rw [memXS_iff]
    refine ⟨step, (memXSDeriv_zero_iff step step).mpr ⟨fun _ _ ↦ rfl, ?_⟩⟩
    refine MonotoneOn.boundedVariationOn (C := 1) (fun x _ y _ hxy ↦ ?_) fun x _ ↦ ?_
    · dsimp only [step]; split_ifs <;> linarith
    · dsimp only [step]; rw [abs_of_nonneg (by split_ifs <;> norm_num)]; split_ifs <;> norm_num
  have hstep_fd2 : ∀ h : ℝ,
      (eLpNorm (MeasureTheory.fwdDiff h (MeasureTheory.fwdDiff h (bvUnitExt step))) 1
        volume).toReal ≤ 2 * |h| := by
    intro h
    have hm_step : Measurable (bvUnitExt step) := by
      rw [bvUnitExt_def]
      exact (Measurable.ite measurableSet_Iic measurable_const measurable_const).comp
        (continuous_subtype_val.comp continuous_projIcc).measurable
    have hfd1_sm : StronglyMeasurable (MeasureTheory.fwdDiff h (bvUnitExt step)) := by
      rw [MeasureTheory.fwdDiff_def]
      exact ((hm_step.comp (measurable_id.add_const h)).sub hm_step).stronglyMeasurable
    have heq : MeasureTheory.fwdDiff h (MeasureTheory.fwdDiff h (bvUnitExt step)) =
        (MeasureTheory.fwdDiff h (bvUnitExt step) ∘ fun x ↦ x + h) -
          MeasureTheory.fwdDiff h (bvUnitExt step) := by
      ext x; simp [MeasureTheory.fwdDiff_apply]
    have hbd : eLpNorm (MeasureTheory.fwdDiff h (MeasureTheory.fwdDiff h (bvUnitExt step))) 1
        volume ≤ ENNReal.ofReal (2 * |h|) := by
      rw [heq]
      calc eLpNorm ((MeasureTheory.fwdDiff h (bvUnitExt step) ∘ fun x ↦ x + h) -
            MeasureTheory.fwdDiff h (bvUnitExt step)) 1 volume
          ≤ eLpNorm (MeasureTheory.fwdDiff h (bvUnitExt step) ∘ fun x ↦ x + h) 1 volume +
              eLpNorm (MeasureTheory.fwdDiff h (bvUnitExt step)) 1 volume := eLpNorm_sub_le le_rfl
        _ = 2 * eLpNorm (MeasureTheory.fwdDiff h (bvUnitExt step)) 1 volume := by
            rw [eLpNorm_comp_measurePreserving hfd1_sm.aestronglyMeasurable
              (measurePreserving_add_right volume h), two_mul]
        _ ≤ 2 * ENNReal.ofReal |h| :=
            mul_le_mul_of_nonneg_left (fwdDiff_step_eLpNorm_le h) zero_le
        _ = ENNReal.ofReal (2 * |h|) := by
            rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
    have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hbd
    rwa [ENNReal.toReal_ofReal (by positivity)] at htr
  have hstep_not_cont : ¬ ContinuousOn step (Set.Icc (0 : ℝ) 1) := by
    intro hcont
    have hcw := (hcont (1 / 2) ⟨by norm_num, by norm_num⟩).tendsto
    let s : ℕ → ℝ := fun n ↦ 1 / 2 + 1 / ((n : ℝ) + 4)
    have hs_mem : ∀ n : ℕ, s n ∈ Set.Icc (0 : ℝ) 1 := fun n ↦ by
      have hn : (4 : ℝ) ≤ (n : ℝ) + 4 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have hpos : 0 < (1 : ℝ) / ((n : ℝ) + 4) := by positivity
      have hle : (1 : ℝ) / ((n : ℝ) + 4) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hn
      exact ⟨by dsimp only [s]; linarith, by dsimp only [s]; linarith⟩
    have hs_tend : Tendsto s atTop (𝓝[Set.Icc (0 : ℝ) 1] (1 / 2)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, .of_forall hs_mem⟩
      have hdiv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 4)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa [s] using (tendsto_const_nhds (x := (1 / 2 : ℝ))).add hdiv
    have hlim1 : Tendsto (fun n : ℕ ↦ step (s n)) atTop (𝓝 (step (1 / 2))) := hcw.comp hs_tend
    have hval1 : (fun n : ℕ ↦ step (s n)) = fun _ ↦ (1 : ℝ) := by
      ext n
      have hgt : 1 / 2 < s n := by
        dsimp only [s]; linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 4) by positivity]
      exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hgt)
    have hval0 : step (1 / 2) = 0 := ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h
    rw [hval1, hval0] at hlim1
    have h10 := tendsto_nhds_unique hlim1 tendsto_const_nhds
    norm_num at h10
  have hstep_not_xs1 : ¬ MemXS 1 step := by
    intro hxs; rw [memXS_iff] at hxs; rcases hxs with ⟨g1, hg1⟩
    exact hstep_not_cont hg1.continuousOn
  exact ⟨⟨hf_bv, hf_fd_bv, hf_fd_l1, hg_int_on, hf_prim, hg_blowup⟩,
    hstep_xs0, hstep_fd2, hstep_not_cont, hstep_not_xs1⟩

end Papers.arxiv_2204_04436
