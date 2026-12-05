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

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2204_04436.WeightedLeastSquaresNoise
public import Papers.arxiv_2204_04436.ErrataBoolCounterexample

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Probability.Independence.Integration

/-!
# Counterexample Theorems to Unweighted `L_∞` Terms in Theorems 1.1, 3.2, and 3.4

This module proves the three counterexample disproof theorems built on the joint two-point `Bool`
example in `Papers.arxiv_2204_04436.ErrataBoolCounterexample`, demonstrating under all standing
and local hypotheses that omitting the `1 / √ϱ` weight in the `L_∞` discretization error terms of
Theorems 1.1, 3.2, and 3.4 fails.

## Main declarations

* `Papers.arxiv_2204_04436.erratum_line465_theorem32_L2wo`: refutation of the literal unweighted
  Theorem 3.2.
* `Papers.arxiv_2204_04436.erratum_line156_theorem11_L2w`: refutation of the literal unweighted
  Theorem 1.1.
* `Papers.arxiv_2204_04436.erratum_lines608_619_theorem34_Linfw`: refutation of the literal
  unweighted Theorem 3.4 for every best `L_∞` approximation.

## Source correspondence

* `paper_expand.tex`: lines 156, 465, and 608–619.
-/

public section

namespace Papers.arxiv_2204_04436

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ComplexOrder ENNReal InnerProductSpace Matrix Topology

section Helpers

private lemma boolErrata_X_indep :
    iIndepFun (fun (i : Fin 26000) (ω : Fin 26000 → Bool) ↦ ω i) boolErrataSampleMeasure := by
  have _ : IsProbabilityMeasure
      (boolErrataMeasure.withDensity fun x ↦ ENNReal.ofReal (boolErrataDensity x)) :=
    boolErrataNu_isProb
  rw [boolErrataSampleMeasure_def]
  exact ProbabilityTheory.iIndepFun_pi (X := fun (_ : Fin 26000) (b : Bool) ↦ b)
    fun _ ↦ aemeasurable_id

private lemma boolErrata_X_law (i : Fin 26000) :
    Measure.map (fun ω : Fin 26000 → Bool ↦ ω i) boolErrataSampleMeasure =
      boolErrataMeasure.withDensity fun x ↦ ENNReal.ofReal (boolErrataDensity x) := by
  have _ : IsProbabilityMeasure
      (boolErrataMeasure.withDensity fun x ↦ ENNReal.ofReal (boolErrataDensity x)) :=
    boolErrataNu_isProb
  rw [boolErrataSampleMeasure_def]
  exact (MeasureTheory.measurePreserving_eval _ i).map_eq

private lemma boolErrata_hle :
    10 * (200 : ℝ) * (Real.log (1 : ℕ) + 13) ≤ (26000 : ℕ) := by
  simp only [Nat.cast_one, Real.log_one, zero_add]
  norm_num

private lemma boolErrata_fLp_norm_sq : ‖boolErrataTargetLp‖ ^ 2 = (1 / 10 : ℝ) := by
  have _ : IsProbabilityMeasure boolErrataMeasure := boolErrataMeasure_isProb
  have hin : ((‖boolErrataTargetLp‖ ^ 2 : ℝ) : ℂ) = ((1 / 10 : ℝ) : ℂ) := by
    have hnorm : ((‖boolErrataTargetLp‖ ^ 2 : ℝ) : ℂ) =
        inner ℂ boolErrataTargetLp boolErrataTargetLp := by
      rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]; norm_cast
    rw [hnorm, L2.inner_def]
    have hae : (fun b : Bool ↦
        inner ℂ ((boolErrataTargetLp : Bool → ℂ) b) ((boolErrataTargetLp : Bool → ℂ) b)) =ᵐ[
          boolErrataMeasure] fun b ↦ ((‖boolErrataTarget b‖ ^ 2 : ℝ) : ℂ) := by
      filter_upwards [boolErrataTargetLp_coeFn] with b hb
      rw [hb, inner_self_eq_norm_sq_to_K]; norm_cast
    rw [integral_congr_ae hae, integral_fintype (Integrable.of_finite), Fintype.sum_bool]
    simp only [boolErrataMeasure_pt, boolErrataTarget_false, boolErrataTarget_true,
      ↓reduceIte, Bool.false_eq_true, norm_one, one_pow, norm_zero, zero_pow two_ne_zero,
      Complex.real_smul]
    norm_num
  exact Complex.ofReal_injective hin

private lemma boolErrata_bestL2Error_le :
    bestL2Error boolErrataBasisLp boolErrataTargetLp ≤ 1 / 3 := by
  have hle := bestL2Error_le_norm_sub boolErrata_orthonormal boolErrataTargetLp
    (Submodule.zero_mem _)
  rw [sub_zero] at hle
  have hnorm_lt : ‖boolErrataTargetLp‖ < 1 / 3 := by
    have hsq : ‖boolErrataTargetLp‖ ^ 2 < (1 / 3 : ℝ) ^ 2 := by
      rw [boolErrata_fLp_norm_sq]; norm_num
    exact lt_of_pow_lt_pow_left₀ 2 (by norm_num) hsq
  exact hle.trans hnorm_lt.le

private lemma boolErrata_bestL2LInfError_le :
    bestL2LInfError boolErrataBasis boolErrataBasisLp boolErrataTarget boolErrataTargetLp ≤
      3 / 2 := by
  have _ : IsProbabilityMeasure boolErrataMeasure := boolErrataMeasure_isProb
  rw [bestL2LInfError_def]
  refine boolErrata_eLpNorm_top_le (C := 3 / 2) (by norm_num) fun b ↦ ?_
  rw [evalSpan_apply, Fin.sum_univ_one]
  set c0 : ℂ := bestL2Coeffs boolErrataBasisLp boolErrataTargetLp 0
  have hc0_le : ‖c0‖ ≤ 1 / 3 := by
    have hcs := norm_inner_le_norm (𝕜 := ℂ) (boolErrataBasisLp 0) boolErrataTargetLp
    have h1 : ‖boolErrataBasisLp 0‖ = 1 := boolErrata_orthonormal.norm_eq_one 0
    have hnorm_le : ‖boolErrataTargetLp‖ ≤ 1 / 3 := by
      have hsq : ‖boolErrataTargetLp‖ ^ 2 ≤ (1 / 3 : ℝ) ^ 2 := by
        rw [boolErrata_fLp_norm_sq]; norm_num
      exact le_of_pow_le_pow_left₀ two_ne_zero (by norm_num) hsq
    dsimp only [c0]; rw [bestL2Coeffs_apply]
    rw [h1, one_mul] at hcs
    exact hcs.trans hnorm_le
  cases b
  · rw [boolErrataTarget_false, boolErrataBasis_false]
    calc ‖(1 : ℂ) - c0 * ((1 / 750 : ℝ) : ℂ)‖
        ≤ ‖(1 : ℂ)‖ + ‖c0 * ((1 / 750 : ℝ) : ℂ)‖ := norm_sub_le _ _
      _ = 1 + ‖c0‖ * (1 / 750 : ℝ) := by
          rw [norm_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
      _ ≤ 1 + (1 / 3 : ℝ) * (1 / 750 : ℝ) := by gcongr
      _ ≤ 3 / 2 := by norm_num
  · rw [boolErrataTarget_true, zero_sub, norm_neg, norm_mul]
    have hb_le : ‖boolErrataBasis 0 true‖ ≤ 2 := by
      rw [boolErrataBasis_true, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      exact Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    calc ‖c0‖ * ‖boolErrataBasis 0 true‖
        ≤ (1 / 3 : ℝ) * 2 := mul_le_mul hc0_le hb_le (norm_nonneg _) (by norm_num)
      _ ≤ 3 / 2 := by norm_num

private lemma boolErrata_rhs_L2_sq_le :
    (bestL2Error boolErrataBasisLp boolErrataTargetLp +
      Real.sqrt (13 / (26000 : ℝ)) *
        bestL2LInfError boolErrataBasis boolErrataBasisLp boolErrataTarget boolErrataTargetLp) ^ 2 ≤
      9 / 64 := by
  have hsqrt_le : Real.sqrt (13 / (26000 : ℝ)) ≤ 1 / 40 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have h1 : bestL2Error boolErrataBasisLp boolErrataTargetLp +
      Real.sqrt (13 / (26000 : ℝ)) *
        bestL2LInfError boolErrataBasis boolErrataBasisLp boolErrataTarget boolErrataTargetLp ≤
      3 / 8 := by
    have hmul : Real.sqrt (13 / (26000 : ℝ)) *
        bestL2LInfError boolErrataBasis boolErrataBasisLp boolErrataTarget boolErrataTargetLp ≤
        (1 / 40) * (3 / 2) :=
      mul_le_mul hsqrt_le boolErrata_bestL2LInfError_le
        (bestL2LInfError_nonneg _ _ _ _) (by norm_num)
    linarith [boolErrata_bestL2Error_le]
  have hnn : 0 ≤ bestL2Error boolErrataBasisLp boolErrataTargetLp +
      Real.sqrt (13 / (26000 : ℝ)) *
        bestL2LInfError boolErrataBasis boolErrataBasisLp boolErrataTarget boolErrataTargetLp :=
    add_nonneg (bestL2Error_nonneg _ _)
      (mul_nonneg (Real.sqrt_nonneg _) (bestL2LInfError_nonneg _ _ _ _))
  calc (bestL2Error boolErrataBasisLp boolErrataTargetLp +
        Real.sqrt (13 / (26000 : ℝ)) *
          bestL2LInfError boolErrataBasis boolErrataBasisLp boolErrataTarget boolErrataTargetLp) ^ 2
      ≤ (3 / 8 : ℝ) ^ 2 := sq_le_sq' (by linarith) h1
    _ = 9 / 64 := by norm_num

private lemma boolErrata_true_err_gt (ω : Fin 26000 → Bool) (hω : ∃ i, ω i = false) :
    (57 / 10 : ℝ) < ‖boolErrataTarget true - weightedLSApprox boolErrataBasis (fun i ↦ ω i)
      (fun i ↦ (boolErrataDensity (ω i))⁻¹) (fun i ↦ boolErrataTarget (ω i)) true‖ := by
  set g0 : ℂ := weightedLSHat boolErrataBasis (fun i ↦ ω i)
    (fun i ↦ (boolErrataDensity (ω i))⁻¹) (fun i ↦ boolErrataTarget (ω i)) 0
  have heq : boolErrataTarget true - weightedLSApprox boolErrataBasis (fun i ↦ ω i)
      (fun i ↦ (boolErrataDensity (ω i))⁻¹) (fun i ↦ boolErrataTarget (ω i)) true =
      -(g0 * boolErrataBasis 0 true) := by
    rw [boolErrataTarget_true, weightedLSApprox_apply, Fin.sum_univ_one, zero_sub]
  have hg0 : (57 / 10 : ℝ) < ‖g0‖ :=
    (boolErrata_gHat_gt (le_refl 26000) ω hω).trans_le (Complex.re_le_norm g0)
  have hb0 : (1 : ℝ) < ‖boolErrataBasis 0 true‖ := by
    have hgt := boolErrataBasis_true_gt_one
    rw [boolErrataBasis_true, Complex.ofReal_re] at hgt
    rw [boolErrataBasis_true, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact hgt
  rw [heq, norm_neg, norm_mul]
  calc (57 / 10 : ℝ) = (57 / 10) * 1 := (mul_one _).symm
    _ < ‖g0‖ * 1 := mul_lt_mul_of_pos_right hg0 zero_lt_one
    _ ≤ ‖g0‖ * ‖boolErrataBasis 0 true‖ := mul_le_mul_of_nonneg_left hb0.le (norm_nonneg _)

private lemma boolErrata_approxLp_norm_sq_gt (ω : Fin 26000 → Bool) (hω : ∃ i, ω i = false) :
    (29 : ℝ) < ‖boolErrataTargetLp - weightedLSApproxLp boolErrataBasis boolErrataBasisLp
      (fun i ↦ ω i) (fun i ↦ (boolErrataDensity (ω i))⁻¹)
      (fun i ↦ boolErrataTarget (ω i))‖ ^ 2 := by
  have _ : IsProbabilityMeasure boolErrataMeasure := boolErrataMeasure_isProb
  let approxLp := weightedLSApproxLp boolErrataBasis boolErrataBasisLp
    (fun i ↦ ω i) (fun i ↦ (boolErrataDensity (ω i))⁻¹) (fun i ↦ boolErrataTarget (ω i))
  let approx := weightedLSApprox boolErrataBasis
    (fun i ↦ ω i) (fun i ↦ (boolErrataDensity (ω i))⁻¹) (fun i ↦ boolErrataTarget (ω i))
  let d : Lp ℂ 2 boolErrataMeasure := boolErrataTargetLp - approxLp
  have hae_d : (fun b : Bool ↦ inner ℂ ((d : Bool → ℂ) b) ((d : Bool → ℂ) b)) =ᵐ[
      boolErrataMeasure] fun b ↦ ((‖boolErrataTarget b - approx b‖ ^ 2 : ℝ) : ℂ) := by
    filter_upwards [Lp.coeFn_sub boolErrataTargetLp approxLp, boolErrataTargetLp_coeFn,
      weightedLSApproxLp_coeFn_ae boolErrataBasis boolErrataBasisLp boolErrataBasisLp_coeFn
        (fun i ↦ ω i) (fun i ↦ (boolErrataDensity (ω i))⁻¹)
        (fun i ↦ boolErrataTarget (ω i))] with b hsub hf hw
    rw [hsub, Pi.sub_apply, hf, hw, inner_self_eq_norm_sq_to_K]; norm_cast
  have hin : ((‖d‖ ^ 2 : ℝ) : ℂ) =
      ∫ b, inner ℂ ((d : Bool → ℂ) b) ((d : Bool → ℂ) b) ∂boolErrataMeasure := by
    have hnorm : ((‖d‖ ^ 2 : ℝ) : ℂ) = inner ℂ d d := by
      rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]; norm_cast
    rw [hnorm, L2.inner_def]
  rw [integral_congr_ae hae_d, integral_fintype (Integrable.of_finite), Fintype.sum_bool] at hin
  simp only [boolErrataMeasure_pt, ↓reduceIte, Bool.false_eq_true, Complex.real_smul,
    ← Complex.ofReal_mul, ← Complex.ofReal_add] at hin
  have hre : ‖d‖ ^ 2 = (9 / 10 : ℝ) * ‖boolErrataTarget true - approx true‖ ^ 2 +
      (1 / 10 : ℝ) * ‖boolErrataTarget false - approx false‖ ^ 2 :=
    Complex.ofReal_injective hin
  have htrue_gt := boolErrata_true_err_gt ω hω
  have hsq_gt : (57 / 10 : ℝ) ^ 2 < ‖boolErrataTarget true - approx true‖ ^ 2 :=
    sq_lt_sq' (by linarith) htrue_gt
  have hge : (9 / 10 : ℝ) * ‖boolErrataTarget true - approx true‖ ^ 2 ≤ ‖d‖ ^ 2 := by
    rw [hre]
    exact le_add_of_nonneg_right (mul_nonneg (by norm_num) (sq_nonneg _))
  calc (29 : ℝ) < (9 / 10 : ℝ) * (57 / 10 : ℝ) ^ 2 := by norm_num
    _ < (9 / 10 : ℝ) * ‖boolErrataTarget true - approx true‖ ^ 2 :=
        mul_lt_mul_of_pos_left hsq_gt (by norm_num)
    _ ≤ ‖d‖ ^ 2 := hge

private lemma boolErrata_bad_prob_lt {S : Set (Fin 26000 → Bool)}
    (hS : ∀ ω, (∃ i, ω i = false) → ω ∉ S) :
    boolErrataSampleMeasure.real S < 1 - 3 * Real.exp (-13) := by
  have _ : IsProbabilityMeasure boolErrataSampleMeasure := boolErrataSample_isProb
  let E : Set (Fin 26000 → Bool) := {ω | ∃ i, ω i = false}
  have hE_meas : MeasurableSet E := by
    rw [show E = ⋃ i : Fin 26000, (fun ω : Fin 26000 → Bool ↦ ω i) ⁻¹' {false} by
      ext ω; simp [E]]
    exact MeasurableSet.iUnion fun i ↦ (measurable_pi_apply i) (MeasurableSet.singleton false)
  have hsub : S ⊆ Eᶜ := fun ω hωS hωE ↦ hS ω hωE hωS
  calc boolErrataSampleMeasure.real S
      ≤ boolErrataSampleMeasure.real Eᶜ := measureReal_mono hsub
    _ = 1 - boolErrataSampleMeasure.real E := by
        rw [measureReal_compl hE_meas, probReal_univ]
    _ < 1 - 3 * Real.exp (-13) := sub_lt_sub_left boolErrata_prob_badEvent 1

private lemma boolErrata_bestLInf_bounds {c_inf : Fin 1 → ℂ}
    (hc_inf : IsBestLInfApprox boolErrataBasis boolErrataMeasure boolErrataTarget c_inf) :
    bestLInfError boolErrataBasis boolErrataMeasure boolErrataTarget ≤ 1 ∧
      ‖boolErrataTargetLp - ∑ k : Fin 1, c_inf k • boolErrataBasisLp k‖ ≤ 1 := by
  have _ : IsProbabilityMeasure boolErrataMeasure := boolErrataMeasure_isProb
  have hf_mem : MemLp boolErrataTarget ∞ boolErrataMeasure :=
    MemLp.of_bound (Measurable.of_discrete).aestronglyMeasurable 1
      (.of_forall fun b ↦ by cases b <;> simp)
  have hη_mem : ∀ k, MemLp (boolErrataBasis k) ∞ boolErrataMeasure := fun k ↦
    MemLp.of_bound (Measurable.of_discrete).aestronglyMeasurable 2
      (.of_forall fun b ↦ by
        cases b <;> simp only [boolErrataBasis_apply, ↓reduceIte, Complex.norm_real,
          Bool.false_eq_true]
        · norm_num
        · rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
          exact Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩)
  have h0_le : (eLpNorm (fun x ↦ boolErrataTarget x - evalSpan boolErrataBasis 0 x) ∞
      boolErrataMeasure).toReal ≤ 1 := by
    refine boolErrata_eLpNorm_top_le zero_le_one fun b ↦ ?_
    rw [evalSpan_apply, Fin.sum_univ_one, Pi.zero_apply, zero_mul, sub_zero]
    cases b <;> simp
  have hbest_le : bestLInfError boolErrataBasis boolErrataMeasure boolErrataTarget ≤ 1 := by
    rw [bestLInfError_def]
    exact (ciInf_le ⟨0, Set.forall_mem_range.mpr fun _ ↦ ENNReal.toReal_nonneg⟩ 0).trans h0_le
  have hc_eLp : (eLpNorm (fun x ↦ boolErrataTarget x - evalSpan boolErrataBasis c_inf x) ∞
      boolErrataMeasure).toReal ≤ 1 := by
    rw [← hc_inf.bestLInfError_eq hf_mem hη_mem]
    exact hbest_le
  have hc_pt : ∀ b : Bool, ‖boolErrataTarget b - evalSpan boolErrataBasis c_inf b‖ ≤ 1 :=
    fun b ↦ (boolErrata_norm_le_eLpNorm_top
      (fun x ↦ boolErrataTarget x - evalSpan boolErrataBasis c_inf x) b).trans hc_eLp
  let diffLp : Lp ℂ 2 boolErrataMeasure :=
    boolErrataTargetLp - ∑ k : Fin 1, c_inf k • boolErrataBasisLp k
  have hae_d : (fun b : Bool ↦ inner ℂ ((diffLp : Bool → ℂ) b) ((diffLp : Bool → ℂ) b)) =ᵐ[
      boolErrataMeasure] fun b ↦
        ((‖boolErrataTarget b - evalSpan boolErrataBasis c_inf b‖ ^ 2 : ℝ) : ℂ) := by
    filter_upwards [Lp.coeFn_sub boolErrataTargetLp (∑ k : Fin 1, c_inf k • boolErrataBasisLp k),
      boolErrataTargetLp_coeFn,
      sum_smul_lp_coeFn_ae boolErrataBasis boolErrataBasisLp boolErrataBasisLp_coeFn c_inf]
      with b hsub hf hw
    rw [hsub, Pi.sub_apply, hf, hw, inner_self_eq_norm_sq_to_K]; norm_cast
  have hin : ((‖diffLp‖ ^ 2 : ℝ) : ℂ) =
      ∫ b, inner ℂ ((diffLp : Bool → ℂ) b) ((diffLp : Bool → ℂ) b) ∂boolErrataMeasure := by
    have hnorm : ((‖diffLp‖ ^ 2 : ℝ) : ℂ) = inner ℂ diffLp diffLp := by
      rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]; norm_cast
    rw [hnorm, L2.inner_def]
  rw [integral_congr_ae hae_d, integral_fintype (Integrable.of_finite), Fintype.sum_bool] at hin
  simp only [boolErrataMeasure_pt, ↓reduceIte, Bool.false_eq_true, Complex.real_smul,
    ← Complex.ofReal_mul, ← Complex.ofReal_add] at hin
  have hre : ‖diffLp‖ ^ 2 =
      (9 / 10 : ℝ) * ‖boolErrataTarget true - evalSpan boolErrataBasis c_inf true‖ ^ 2 +
        (1 / 10 : ℝ) * ‖boolErrataTarget false - evalSpan boolErrataBasis c_inf false‖ ^ 2 :=
    Complex.ofReal_injective hin
  have hsq_le : ‖diffLp‖ ^ 2 ≤ (1 : ℝ) ^ 2 := by
    rw [hre]
    have ht : ‖boolErrataTarget true - evalSpan boolErrataBasis c_inf true‖ ^ 2 ≤ 1 := by
      simpa using sq_le_sq' (by linarith [norm_nonneg (boolErrataTarget true -
        evalSpan boolErrataBasis c_inf true)]) (hc_pt true)
    have hf' : ‖boolErrataTarget false - evalSpan boolErrataBasis c_inf false‖ ^ 2 ≤ 1 := by
      simpa using sq_le_sq' (by linarith [norm_nonneg (boolErrataTarget false -
        evalSpan boolErrataBasis c_inf false)]) (hc_pt false)
    nlinarith
  exact ⟨hbest_le, le_of_pow_le_pow_left₀ two_ne_zero zero_le_one hsq_le⟩

private lemma boolErrata_l2_prob_lt {c : ℝ} (hc : c ≤ 14) :
    boolErrataSampleMeasure.real {ω : Fin 26000 → Bool |
      ‖boolErrataTargetLp - weightedLSApproxLp boolErrataBasis boolErrataBasisLp
          (fun i ↦ ω i) (fun i ↦ (boolErrataDensity (ω i))⁻¹)
          (fun i ↦ boolErrataTarget (ω i))‖ ^ 2 ≤
        c * (bestL2Error boolErrataBasisLp boolErrataTargetLp +
          Real.sqrt (13 / (26000 : ℝ)) *
            bestL2LInfError boolErrataBasis boolErrataBasisLp boolErrataTarget
              boolErrataTargetLp) ^ 2} < 1 - 3 * Real.exp (-13) := by
  refine boolErrata_bad_prob_lt fun ω hω hmem ↦ ?_
  simp only [Set.mem_ofPred_eq] at hmem
  have hrhs_lt : c * (bestL2Error boolErrataBasisLp boolErrataTargetLp +
      Real.sqrt (13 / (26000 : ℝ)) * bestL2LInfError boolErrataBasis boolErrataBasisLp
        boolErrataTarget boolErrataTargetLp) ^ 2 < 2 := by
    calc c * (bestL2Error boolErrataBasisLp boolErrataTargetLp +
          Real.sqrt (13 / (26000 : ℝ)) * bestL2LInfError boolErrataBasis boolErrataBasisLp
            boolErrataTarget boolErrataTargetLp) ^ 2
        ≤ 14 * (9 / 64 : ℝ) := mul_le_mul hc boolErrata_rhs_L2_sq_le (sq_nonneg _) (by norm_num)
      _ < 2 := by norm_num
  have hlhs_gt := boolErrata_approxLp_norm_sq_gt ω hω
  exact not_le_of_gt (hrhs_lt.trans (by linarith)) hmem

private lemma boolErrata_linf_prob_lt {c_inf : Fin 1 → ℂ}
    (hc_inf : IsBestLInfApprox boolErrataBasis boolErrataMeasure boolErrataTarget c_inf) :
    boolErrataSampleMeasure.real {ω : Fin 26000 → Bool |
      (eLpNorm (fun x ↦ boolErrataTarget x - weightedLSApprox boolErrataBasis (fun i ↦ ω i)
          (fun i ↦ (boolErrataDensity (ω i))⁻¹) (fun i ↦ boolErrataTarget (ω i)) x) ∞
          boolErrataMeasure).toReal ≤
        (1 + Real.sqrt (5 * christoffelSup boolErrataBasis)) *
          (bestLInfError boolErrataBasis boolErrataMeasure boolErrataTarget +
            Real.sqrt (13 / (26000 : ℝ)) *
              ‖boolErrataTargetLp - ∑ k : Fin 1, c_inf k • boolErrataBasisLp k‖)} <
      1 - 3 * Real.exp (-13) := by
  obtain ⟨hbest_le, hl2_le⟩ := boolErrata_bestLInf_bounds hc_inf
  refine boolErrata_bad_prob_lt fun ω hω hmem ↦ ?_
  simp only [Set.mem_ofPred_eq] at hmem
  have hfactor_lt : 1 + Real.sqrt (5 * christoffelSup boolErrataBasis) < 7 / 2 := by
    have hsq : Real.sqrt (5 * christoffelSup boolErrataBasis) < 5 / 2 :=
      Real.sqrt_lt' (by norm_num) |>.mpr (by linarith [boolErrata_christoffelSup_lt])
    linarith
  have hterm_le : bestLInfError boolErrataBasis boolErrataMeasure boolErrataTarget +
      Real.sqrt (13 / (26000 : ℝ)) *
        ‖boolErrataTargetLp - ∑ k : Fin 1, c_inf k • boolErrataBasisLp k‖ ≤ 41 / 40 := by
    have hsqrt_le : Real.sqrt (13 / (26000 : ℝ)) ≤ 1 / 40 :=
      Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    have hmul := mul_le_mul hsqrt_le hl2_le (norm_nonneg _) (by norm_num)
    linarith
  have hrhs_lt : (1 + Real.sqrt (5 * christoffelSup boolErrataBasis)) *
      (bestLInfError boolErrataBasis boolErrataMeasure boolErrataTarget +
        Real.sqrt (13 / (26000 : ℝ)) *
          ‖boolErrataTargetLp - ∑ k : Fin 1, c_inf k • boolErrataBasisLp k‖) < 4 := by
    have h1pos : 0 ≤ 1 + Real.sqrt (5 * christoffelSup boolErrataBasis) := by positivity
    calc (1 + Real.sqrt (5 * christoffelSup boolErrataBasis)) *
          (bestLInfError boolErrataBasis boolErrataMeasure boolErrataTarget +
            Real.sqrt (13 / (26000 : ℝ)) *
              ‖boolErrataTargetLp - ∑ k : Fin 1, c_inf k • boolErrataBasisLp k‖)
        ≤ (1 + Real.sqrt (5 * christoffelSup boolErrataBasis)) * (41 / 40 : ℝ) :=
          mul_le_mul_of_nonneg_left hterm_le h1pos
      _ < (7 / 2 : ℝ) * (41 / 40 : ℝ) := mul_lt_mul_of_pos_right hfactor_lt (by norm_num)
      _ < 4 := by norm_num
  have hlhs_gt : (57 / 10 : ℝ) < (eLpNorm (fun x ↦ boolErrataTarget x -
      weightedLSApprox boolErrataBasis (fun i ↦ ω i)
        (fun i ↦ (boolErrataDensity (ω i))⁻¹) (fun i ↦ boolErrataTarget (ω i)) x) ∞
      boolErrataMeasure).toReal :=
    (boolErrata_true_err_gt ω hω).trans_le
      (boolErrata_norm_le_eLpNorm_top (fun x ↦ boolErrataTarget x -
        weightedLSApprox boolErrataBasis (fun i ↦ ω i)
          (fun i ↦ (boolErrataDensity (ω i))⁻¹) (fun i ↦ boolErrataTarget (ω i)) x) true)
  exact not_le_of_gt (hrhs_lt.trans (by linarith)) hmem

private lemma boolErrata_zeroNoise_ok :
    have _ : IsProbabilityMeasure boolErrataSampleMeasure := boolErrataSample_isProb
    IndepFun (fun ω (i : Fin 26000) ↦ ω i) (fun _ (_ : Fin 26000) ↦ (0 : ℂ))
      boolErrataSampleMeasure ∧
    iIndepFun (fun (_ : Fin 26000) (_ : Fin 26000 → Bool) ↦ (0 : ℂ)) boolErrataSampleMeasure ∧
    (∀ _ : Fin 26000,
      AEMeasurable (fun _ : Fin 26000 → Bool ↦ (0 : ℂ)) boolErrataSampleMeasure) ∧
    (∀ _ : Fin 26000, ∫ _ : Fin 26000 → Bool, (0 : ℂ) ∂boolErrataSampleMeasure = 0) ∧
    (∀ _ : Fin 26000,
      ∫ _ : Fin 26000 → Bool, ‖(0 : ℂ)‖ ^ 2 ∂boolErrataSampleMeasure ≤ (0 : ℝ) ^ 2) ∧
    (∀ _ : Fin 26000, ∀ᵐ _ ∂boolErrataSampleMeasure, ‖(0 : ℂ)‖ ≤ 0) := by
  have _ : IsProbabilityMeasure boolErrataSampleMeasure := boolErrataSample_isProb
  exact ⟨ProbabilityTheory.indepFun_const_right _ (fun _ ↦ (0 : ℂ)), iIndepFun_const_zero,
    fun _ ↦ aemeasurable_const, fun _ ↦ integral_zero _ _, fun _ ↦ by simp,
    fun _ ↦ .of_forall fun _ ↦ by simp⟩

end Helpers

/-- Counterexample showing that the literal unweighted `L_∞` term `e(f, V_m, L₂)_{L_∞}` in
Theorem 3.2 (, line 465) fails on the joint two-point `Bool` distribution even when
all standing and local hypotheses hold (`m = 1`, `n = 26000`, `t = 13`, `R = 200`). -/
theorem erratum_line465_theorem32_L2wo :
    IsProbabilityMeasure boolErrataMeasure ∧
      IsProbabilityMeasure
        (boolErrataMeasure.withDensity fun x ↦ ENNReal.ofReal (boolErrataDensity x)) ∧
      IsProbabilityMeasure boolErrataSampleMeasure ∧
      iIndepFun (fun (i : Fin 26000) (ω : Fin 26000 → Bool) ↦ ω i) boolErrataSampleMeasure ∧
      (∀ i : Fin 26000, AEMeasurable (fun ω : Fin 26000 → Bool ↦ ω i) boolErrataSampleMeasure) ∧
      (∀ i : Fin 26000,
        Measure.map (fun ω : Fin 26000 → Bool ↦ ω i) boolErrataSampleMeasure =
          boolErrataMeasure.withDensity fun x ↦ ENNReal.ofReal (boolErrataDensity x)) ∧
      Orthonormal ℂ boolErrataBasisLp ∧
      (∀ k, (boolErrataBasisLp k : Bool → ℂ) =ᵐ[boolErrataMeasure] boolErrataBasis k) ∧
      (boolErrataTargetLp : Bool → ℂ) =ᵐ[boolErrataMeasure] boolErrataTarget ∧
      (0 : ℝ) ≤ 13 ∧
      (∀ x, christoffel boolErrataBasis x / boolErrataDensity x ≤ 200) ∧
      10 * (200 : ℝ) * (Real.log (1 : ℕ) + 13) ≤ (26000 : ℕ) ∧
      ¬ (1 - 2 * Real.exp (-13) ≤ boolErrataSampleMeasure.real {ω : Fin 26000 → Bool |
        ‖boolErrataTargetLp - weightedLSApproxLp boolErrataBasis boolErrataBasisLp
            (fun i ↦ ω i) (fun i ↦ (boolErrataDensity (ω i))⁻¹)
            (fun i ↦ boolErrataTarget (ω i))‖ ^ 2 ≤
          8 * (bestL2Error boolErrataBasisLp boolErrataTargetLp +
            Real.sqrt (13 / (26000 : ℝ)) *
              bestL2LInfError boolErrataBasis boolErrataBasisLp boolErrataTarget
                boolErrataTargetLp) ^ 2}) := by
  refine ⟨boolErrataMeasure_isProb, boolErrataNu_isProb, boolErrataSample_isProb,
    boolErrata_X_indep, fun i ↦ (measurable_pi_apply i).aemeasurable, boolErrata_X_law,
    boolErrata_orthonormal, boolErrataBasisLp_coeFn, boolErrataTargetLp_coeFn, by norm_num,
    boolErrata_leverage_le, boolErrata_hle, fun hle ↦ ?_⟩
  have hlt := boolErrata_l2_prob_lt (c := 8) (by norm_num)
  linarith [Real.exp_pos (-13)]

/-- Counterexample showing that the literal unweighted `L_∞` term `e(f, V_m, L₂)_{L_∞}` in
Theorem 1.1 (, line 156) fails on the joint two-point `Bool` distribution even when
all standing and local hypotheses hold (`m = 1`, `n = 26000`, `t = 13`, `R = 200`, `B = σ = 0`).
-/
theorem erratum_line156_theorem11_L2w :
    let X : Fin 26000 → (Fin 26000 → Bool) → Bool := fun i ω ↦ ω i
    let eps : Fin 26000 → (Fin 26000 → Bool) → ℂ := fun _ _ ↦ 0
    IsProbabilityMeasure boolErrataMeasure ∧
      IsProbabilityMeasure
        (boolErrataMeasure.withDensity fun x ↦ ENNReal.ofReal (boolErrataDensity x)) ∧
      IsProbabilityMeasure boolErrataSampleMeasure ∧
      iIndepFun X boolErrataSampleMeasure ∧
      (∀ i, AEMeasurable (X i) boolErrataSampleMeasure) ∧
      (∀ i, Measure.map (X i) boolErrataSampleMeasure =
        boolErrataMeasure.withDensity fun x ↦ ENNReal.ofReal (boolErrataDensity x)) ∧
      IndepFun (fun ω i ↦ X i ω) (fun ω i ↦ eps i ω) boolErrataSampleMeasure ∧
      iIndepFun eps boolErrataSampleMeasure ∧
      (∀ i, AEMeasurable (eps i) boolErrataSampleMeasure) ∧
      (∀ i, ∫ ω, eps i ω ∂boolErrataSampleMeasure = 0) ∧
      ((0 : ℝ) ≤ 0 ∧ ∀ i, ∫ ω, ‖eps i ω‖ ^ 2 ∂boolErrataSampleMeasure ≤ (0 : ℝ) ^ 2) ∧
      (∀ i, ∀ᵐ ω ∂boolErrataSampleMeasure, ‖eps i ω‖ ≤ 0) ∧
      Orthonormal ℂ boolErrataBasisLp ∧
      (∀ k, (boolErrataBasisLp k : Bool → ℂ) =ᵐ[boolErrataMeasure] boolErrataBasis k) ∧
      (boolErrataTargetLp : Bool → ℂ) =ᵐ[boolErrataMeasure] boolErrataTarget ∧
      ((0 : ℝ) ≤ 13 ∧ ∀ x, christoffel boolErrataBasis x / boolErrataDensity x ≤ 200) ∧
      10 * (200 : ℝ) * (Real.log (1 : ℕ) + 13) ≤ (26000 : ℕ) ∧
      ¬ (1 - 3 * Real.exp (-13) ≤ boolErrataSampleMeasure.real {ω |
        ‖boolErrataTargetLp - weightedLSApproxLp boolErrataBasis boolErrataBasisLp
            (fun i ↦ X i ω) (fun i ↦ (boolErrataDensity (X i ω))⁻¹)
            (fun i ↦ boolErrataTarget (X i ω) + eps i ω)‖ ^ 2 ≤
          14 * (bestL2Error boolErrataBasisLp boolErrataTargetLp +
            Real.sqrt (13 / (26000 : ℝ)) *
              bestL2LInfError boolErrataBasis boolErrataBasisLp boolErrataTarget
                boolErrataTargetLp) ^ 2 +
            (eLpNorm (fun x ↦ 4 / boolErrataDensity x) ∞ boolErrataMeasure).toReal *
              (((1 : ℝ) / (26000 : ℝ)) * (14 * 0 * Real.sqrt (13 * 0 ^ 2) + 0 ^ 2) +
                128 * 0 ^ 2 * 13 / (26000 : ℝ))}) := by
  intro X eps
  obtain ⟨hXe, he, hm, hi, hv, hb⟩ := boolErrata_zeroNoise_ok
  refine ⟨boolErrataMeasure_isProb, boolErrataNu_isProb, boolErrataSample_isProb,
    boolErrata_X_indep, fun i ↦ (measurable_pi_apply i).aemeasurable, boolErrata_X_law,
    hXe, he, hm, hi, ⟨le_rfl, hv⟩, hb, boolErrata_orthonormal, boolErrataBasisLp_coeFn,
    boolErrataTargetLp_coeFn, ⟨by norm_num, boolErrata_leverage_le⟩, boolErrata_hle,
    fun hle ↦ ?_⟩
  have hlt := boolErrata_l2_prob_lt (c := 14) le_rfl
  have heq : {ω : Fin 26000 → Bool |
      ‖boolErrataTargetLp - weightedLSApproxLp boolErrataBasis boolErrataBasisLp
          (fun i ↦ X i ω) (fun i ↦ (boolErrataDensity (X i ω))⁻¹)
          (fun i ↦ boolErrataTarget (X i ω) + eps i ω)‖ ^ 2 ≤
        14 * (bestL2Error boolErrataBasisLp boolErrataTargetLp +
          Real.sqrt (13 / (26000 : ℝ)) *
            bestL2LInfError boolErrataBasis boolErrataBasisLp boolErrataTarget
              boolErrataTargetLp) ^ 2 +
          (eLpNorm (fun x ↦ 4 / boolErrataDensity x) ∞ boolErrataMeasure).toReal *
            (((1 : ℝ) / (26000 : ℝ)) * (14 * 0 * Real.sqrt (13 * 0 ^ 2) + 0 ^ 2) +
              128 * 0 ^ 2 * 13 / (26000 : ℝ))} =
      {ω : Fin 26000 → Bool |
        ‖boolErrataTargetLp - weightedLSApproxLp boolErrataBasis boolErrataBasisLp
            (fun i ↦ ω i) (fun i ↦ (boolErrataDensity (ω i))⁻¹)
            (fun i ↦ boolErrataTarget (ω i))‖ ^ 2 ≤
          14 * (bestL2Error boolErrataBasisLp boolErrataTargetLp +
            Real.sqrt (13 / (26000 : ℝ)) *
              bestL2LInfError boolErrataBasis boolErrataBasisLp boolErrataTarget
                boolErrataTargetLp) ^ 2} := by
    ext ω
    simp only [Set.mem_ofPred_eq, X, eps, add_zero, zero_pow two_ne_zero, mul_zero, zero_mul,
      zero_div]
  rw [heq] at hle
  exact not_lt_of_ge hle hlt

/-- Counterexample showing that the literal unweighted `L_∞` inequality in Theorem 3.4
(, lines 608–619) fails for every best `L_∞` approximation `c_inf` on the joint
two-point `Bool` distribution even when all standing and local hypotheses hold. -/
theorem erratum_lines608_619_theorem34_Linfw :
    let μ := boolErrataMeasure
    let ϱ := boolErrataDensity
    let X : Fin 26000 → (Fin 26000 → Bool) → Bool := fun i ω ↦ ω i
    let eps : Fin 26000 → (Fin 26000 → Bool) → ℂ := fun _ _ ↦ 0
    IsProbabilityMeasure μ ∧
      IsProbabilityMeasure (μ.withDensity fun x ↦ ENNReal.ofReal (ϱ x)) ∧
      IsProbabilityMeasure boolErrataSampleMeasure ∧
      iIndepFun X boolErrataSampleMeasure ∧
      (∀ i, AEMeasurable (X i) boolErrataSampleMeasure) ∧
      (∀ i, Measure.map (X i) boolErrataSampleMeasure =
        μ.withDensity fun x ↦ ENNReal.ofReal (ϱ x)) ∧
      IndepFun (fun ω i ↦ X i ω) (fun ω i ↦ eps i ω) boolErrataSampleMeasure ∧
      iIndepFun eps boolErrataSampleMeasure ∧
      (∀ i, AEMeasurable (eps i) boolErrataSampleMeasure) ∧
      (∀ i, ∫ ω, eps i ω ∂boolErrataSampleMeasure = 0) ∧
      (0 : ℝ) ≤ 0 ∧
      (∀ i, ∫ ω, ‖eps i ω‖ ^ 2 ∂boolErrataSampleMeasure ≤ (0 : ℝ) ^ 2) ∧
      (∀ i, ∀ᵐ ω ∂boolErrataSampleMeasure, ‖eps i ω‖ ≤ 0) ∧
      Orthonormal ℂ boolErrataBasisLp ∧
      (∀ k, (boolErrataBasisLp k : Bool → ℂ) =ᵐ[μ] boolErrataBasis k) ∧
      (boolErrataTargetLp : Bool → ℂ) =ᵐ[μ] boolErrataTarget ∧
      (0 : ℝ) ≤ 13 ∧
      (∀ x, christoffel boolErrataBasis x / ϱ x ≤ 200) ∧
      10 * (200 : ℝ) * (Real.log (1 : ℕ) + 13) ≤ (26000 : ℕ) ∧
      IsBestLInfApprox boolErrataBasis μ boolErrataTarget boolErrataBestLInfCoeffs ∧
      ∀ c_inf : Fin 1 → ℂ, IsBestLInfApprox boolErrataBasis μ boolErrataTarget c_inf →
        ¬ (1 - 3 * Real.exp (-13) ≤ boolErrataSampleMeasure.real {ω |
          (eLpNorm (fun x ↦ boolErrataTarget x - weightedLSApprox boolErrataBasis (fun i ↦ X i ω)
              (fun i ↦ (ϱ (X i ω))⁻¹) (fun i ↦ boolErrataTarget (X i ω) + eps i ω) x) ∞
              μ).toReal ≤
            (1 + Real.sqrt (5 * christoffelSup boolErrataBasis)) *
              (bestLInfError boolErrataBasis μ boolErrataTarget +
                Real.sqrt (13 / (26000 : ℝ)) *
                  ‖boolErrataTargetLp - ∑ k : Fin 1, c_inf k • boolErrataBasisLp k‖) +
              Real.sqrt ((eLpNorm (fun x ↦ 2 / ϱ x) ∞ μ).toReal *
                christoffelSup boolErrataBasis) *
                Real.sqrt (((1 : ℝ) / (26000 : ℝ)) * (14 * 0 * Real.sqrt (13 * 0 ^ 2) + 0 ^ 2) +
                  128 * 0 ^ 2 * 13 / (26000 : ℝ))}) := by
  intro μ ϱ X eps
  obtain ⟨hXe, he, hm, hi, hv, hb⟩ := boolErrata_zeroNoise_ok
  refine ⟨boolErrataMeasure_isProb, boolErrataNu_isProb, boolErrataSample_isProb,
    boolErrata_X_indep, fun i ↦ (measurable_pi_apply i).aemeasurable, boolErrata_X_law,
    hXe, he, hm, hi, le_rfl, hv, hb, boolErrata_orthonormal, boolErrataBasisLp_coeFn,
    boolErrataTargetLp_coeFn, by norm_num, boolErrata_leverage_le, boolErrata_hle,
    boolErrata_isBestLInfApprox, fun c_inf hc_inf hle ↦ ?_⟩
  have hlt := boolErrata_linf_prob_lt hc_inf
  have heq : {ω : Fin 26000 → Bool |
      (eLpNorm (fun x ↦ boolErrataTarget x - weightedLSApprox boolErrataBasis (fun i ↦ X i ω)
          (fun i ↦ (ϱ (X i ω))⁻¹) (fun i ↦ boolErrataTarget (X i ω) + eps i ω) x) ∞
          μ).toReal ≤
        (1 + Real.sqrt (5 * christoffelSup boolErrataBasis)) *
          (bestLInfError boolErrataBasis μ boolErrataTarget +
            Real.sqrt (13 / (26000 : ℝ)) *
              ‖boolErrataTargetLp - ∑ k : Fin 1, c_inf k • boolErrataBasisLp k‖) +
          Real.sqrt ((eLpNorm (fun x ↦ 2 / ϱ x) ∞ μ).toReal *
            christoffelSup boolErrataBasis) *
            Real.sqrt (((1 : ℝ) / (26000 : ℝ)) * (14 * 0 * Real.sqrt (13 * 0 ^ 2) + 0 ^ 2) +
              128 * 0 ^ 2 * 13 / (26000 : ℝ))} =
      {ω : Fin 26000 → Bool |
        (eLpNorm (fun x ↦ boolErrataTarget x - weightedLSApprox boolErrataBasis (fun i ↦ ω i)
            (fun i ↦ (boolErrataDensity (ω i))⁻¹) (fun i ↦ boolErrataTarget (ω i)) x) ∞
            boolErrataMeasure).toReal ≤
          (1 + Real.sqrt (5 * christoffelSup boolErrataBasis)) *
            (bestLInfError boolErrataBasis boolErrataMeasure boolErrataTarget +
              Real.sqrt (13 / (26000 : ℝ)) *
                ‖boolErrataTargetLp - ∑ k : Fin 1, c_inf k • boolErrataBasisLp k‖)} := by
    ext ω
    simp only [Set.mem_ofPred_eq, μ, ϱ, X, eps, add_zero, zero_pow two_ne_zero, mul_zero,
      zero_mul, zero_div, Real.sqrt_zero]
  rw [heq] at hle
  exact not_lt_of_ge hle hlt

end Papers.arxiv_2204_04436
