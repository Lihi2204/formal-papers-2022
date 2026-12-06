module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomohiro Nishiyama, "Lower Bounds for the
   Total Variation Distance Given Means and Variances of Distributions", arXiv:2212.05820 (v2),
   https://arxiv.org/abs/2212.05820. Original paper copyright (c) 2022 Tomohiro Nishiyama,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (Section 5 of CC BY 4.0, see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2212_05820.Preliminaries

import PaperLib.Probability.StatisticalMechanics.DobrushinRetraction
import Mathlib.MeasureTheory.Group.MeasurableEquiv
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
# Multivariate Covariance-Trace Lower Bound and Sharpness Witnesses

This module formalizes Section 2.2 Proposition 1 (`prop_1`, `prop_1_1`, lines 132–154) of
Tomohiro Nishiyama, *"Lower Bounds for the Total Variation Distance Given Means and Variances
of Distributions"* (`arXiv:2212.05820v2`), together with non-vacuity and moment-integrability
sharpness witnesses:

1. `coord_abs_moment_sq_le`: the coordinatewise Cauchy–Schwarz inequality after centering both
   measures around `(m_P + m_Q) / 2` (repairing Eqs. (4)–(5), lines 144–152).
2. `proposition_1`: the multivariate total-variation lower bound
   `‖m_P - m_Q‖² / (2 (tr(Σ_P) + tr(Σ_Q)) + ‖m_P - m_Q‖²) ≤ probTvDist P Q` on
   `EuclideanSpace ℝ (Fin d)` (Eq. (3), lines 135–138).
3. `prop1_proof_display_counterexample`: genuine-carrier counterexample refuting the squared
   diagonal display `(Σ_P)_{kk}² + (Σ_Q)_{kk}²` appearing in Eqs. (4)–(5).
4. `exists_nontrivial_mv_probTvDist_covMatrix_witness` and
   `exists_heavyTail_not_memLp_probTvDist_lt`: non-diagonal multivariate witness on
   `EuclideanSpace ℝ (Fin 2)` and sharpness counterexample showing `MemLp id 2` is essential
   under Mathlib's totalized `∫` and `variance`.

## Formalization notes

See `Papers/arxiv_2212_05820/README.md` (`## Formalization Notes`) for the squared diagonal
covariance entries in Eqs. (4)–(5) of Proposition 1's proof.
-/

public section

noncomputable section

namespace Papers.arxiv_2212_05820

open MeasureTheory Filter Finset Set Real ProbabilityTheory
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology

/-! ### Multivariate Lower Bound on `EuclideanSpace ℝ (Fin d)` (Proposition 1) -/

/-- **Coordinatewise Cauchy–Schwarz inequality (repair of Eqs. (4)–(5), lines 144–152)**:
for `(P, Q) ∈ mvMomentPairSet mP covP mQ covQ` on `EuclideanSpace ℝ (Fin d)` and any coordinate
`k : Fin d`, `(mP k - mQ k)² ≤ 2 * probTvDist P Q * (covP k k + covQ k k + (mP k - mQ k)² / 2)`. -/
theorem coord_abs_moment_sq_le {d : ℕ} {mP mQ : EuclideanSpace ℝ (Fin d)}
    {covP covQ : Matrix (Fin d) (Fin d) ℝ} {P Q : Measure (EuclideanSpace ℝ (Fin d))}
    (hmem : (P, Q) ∈ mvMomentPairSet mP covP mQ covQ) (k : Fin d) :
    (mP k - mQ k) ^ 2 ≤
      2 * probTvDist P Q * (covP k k + covQ k k + (mP k - mQ k) ^ 2 / 2) := by
  rw [mem_mvMomentPairSet_iff] at hmem
  rcases hmem with ⟨hP_prob, hQ_prob, hP, hQ, hmP_eq, hmQ_eq, hcovP_eq, hcovQ_eq⟩
  let m := (1 / 2 : ℝ) • (mP + mQ)
  let e : EuclideanSpace ℝ (Fin d) ≃ᵐ EuclideanSpace ℝ (Fin d) :=
    MeasurableEquiv.addRight (-m)
  let P' := P.map e
  let Q' := Q.map e
  have : IsProbabilityMeasure P' := inferInstance
  have : IsProbabilityMeasure Q' := inferInstance
  have he_eq : (e : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) = fun x ↦ x - m := by
    ext x i; simp [e, sub_eq_add_neg]
  have hP'_lp : MemLp id 2 P' := by
    have hcomp :
        (id ∘ e : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) = id - fun _ ↦ m := by
      ext x; simp [he_eq]
    rw [memLp_map_measure_iff aestronglyMeasurable_id e.measurable.aemeasurable, hcomp]
    convert hP.sub (memLp_const m)
  have hQ'_lp : MemLp id 2 Q' := by
    have hcomp :
        (id ∘ e : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) = id - fun _ ↦ m := by
      ext x; simp [he_eq]
    rw [memLp_map_measure_iff aestronglyMeasurable_id e.measurable.aemeasurable, hcomp]
    convert hQ.sub (memLp_const m)
  have htv_eq : probTvDist P' Q' = probTvDist P Q :=
    probTvDist_map_eq_of_measurableEquiv e P Q
  have hcoordP : MemLp (fun z : EuclideanSpace ℝ (Fin d) ↦ z k) 2 P := by
    simpa only [id_eq, EuclideanSpace.coe_proj] using
      hP.continuousLinearMap_comp (𝕜 := ℝ) (EuclideanSpace.proj k)
  have hcoordQ : MemLp (fun z : EuclideanSpace ℝ (Fin d) ↦ z k) 2 Q := by
    simpa only [id_eq, EuclideanSpace.coe_proj] using
      hQ.continuousLinearMap_comp (𝕜 := ℝ) (EuclideanSpace.proj k)
  have hcoordP' : MemLp (fun z : EuclideanSpace ℝ (Fin d) ↦ z k) 2 P' := by
    simpa only [id_eq, EuclideanSpace.coe_proj] using
      hP'_lp.continuousLinearMap_comp (𝕜 := ℝ) (EuclideanSpace.proj k)
  have hcoordQ' : MemLp (fun z : EuclideanSpace ℝ (Fin d) ↦ z k) 2 Q' := by
    simpa only [id_eq, EuclideanSpace.coe_proj] using
      hQ'_lp.continuousLinearMap_comp (𝕜 := ℝ) (EuclideanSpace.proj k)
  have hmP_k : mP k = ∫ x, x k ∂P := by
    rw [← hmP_eq]
    exact eval_integral_piLp (q := 2) (fun j ↦
      (hP.continuousLinearMap_comp (𝕜 := ℝ) (EuclideanSpace.proj j)).integrable one_le_two) k
  have hmQ_k : mQ k = ∫ y, y k ∂Q := by
    rw [← hmQ_eq]
    exact eval_integral_piLp (q := 2) (fun j ↦
      (hQ.continuousLinearMap_comp (𝕜 := ℝ) (EuclideanSpace.proj j)).integrable one_le_two) k
  let a_k := mP k - mQ k
  have hmP'_k : ∫ x, x k ∂P' = a_k / 2 := by
    rw [integral_map (f := fun x : EuclideanSpace ℝ (Fin d) ↦ x k) e.measurable.aemeasurable
      (by fun_prop)]
    have hfun : (fun x : EuclideanSpace ℝ (Fin d) ↦ e x k) = fun x ↦ x k - m k := by
      ext x; simp [he_eq]
    rw [hfun, integral_sub (hcoordP.integrable one_le_two) (integrable_const _),
      integral_const, probReal_univ, one_smul]
    simp only [m, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, ← hmP_k]
    dsimp [a_k]; ring
  have hmQ'_k : ∫ y, y k ∂Q' = -(a_k / 2) := by
    rw [integral_map (f := fun y : EuclideanSpace ℝ (Fin d) ↦ y k) e.measurable.aemeasurable
      (by fun_prop)]
    have hfun : (fun y : EuclideanSpace ℝ (Fin d) ↦ e y k) = fun y ↦ y k - m k := by
      ext y; simp [he_eq]
    rw [hfun, integral_sub (hcoordQ.integrable one_le_two) (integrable_const _),
      integral_const, probReal_univ, one_smul]
    simp only [m, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, ← hmQ_k]
    dsimp [a_k]; ring
  have hvarP' : Var[fun z : EuclideanSpace ℝ (Fin d) ↦ z k; P'] = covP k k := by
    rw [← hcovP_eq, TauCeti.covMatrix_apply, covariance_self hcoordP.aemeasurable,
      variance_eq_integral hcoordP'.aemeasurable,
      integral_map (f := fun z : EuclideanSpace ℝ (Fin d) ↦ (z k - ∫ w, w k ∂P') ^ 2)
        e.measurable.aemeasurable (by fun_prop)]
    have hfun : (fun x : EuclideanSpace ℝ (Fin d) ↦ (e x k - ∫ z, z k ∂P') ^ 2) =
        fun x ↦ (x k - ∫ z, z k ∂P) ^ 2 := by
      ext x
      rw [hmP'_k, ← hmP_k]
      simp only [he_eq, PiLp.sub_apply, m, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, a_k]
      ring_nf
    rw [hfun, variance_eq_integral hcoordP.aemeasurable]
  have hvarQ' : Var[fun z : EuclideanSpace ℝ (Fin d) ↦ z k; Q'] = covQ k k := by
    rw [← hcovQ_eq, TauCeti.covMatrix_apply, covariance_self hcoordQ.aemeasurable,
      variance_eq_integral hcoordQ'.aemeasurable,
      integral_map (f := fun z : EuclideanSpace ℝ (Fin d) ↦ (z k - ∫ w, w k ∂Q') ^ 2)
        e.measurable.aemeasurable (by fun_prop)]
    have hfun : (fun y : EuclideanSpace ℝ (Fin d) ↦ (e y k - ∫ z, z k ∂Q') ^ 2) =
        fun y ↦ (y k - ∫ z, z k ∂Q) ^ 2 := by
      ext y
      rw [hmQ'_k, ← hmQ_k]
      simp only [he_eq, PiLp.sub_apply, m, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, a_k]
      ring_nf
    rw [hfun, variance_eq_integral hcoordQ.aemeasurable]
  have hsqP' : ∫ z, (z k) ^ 2 ∂P' = covP k k + a_k ^ 2 / 4 := by
    have hv := variance_eq_sub hcoordP'
    rw [hvarP', hmP'_k] at hv
    simp only [Pi.pow_apply] at hv
    linarith
  have hsqQ' : ∫ z, (z k) ^ 2 ∂Q' = covQ k k + a_k ^ 2 / 4 := by
    have hv := variance_eq_sub hcoordQ'
    rw [hvarQ', hmQ'_k] at hv
    simp only [Pi.pow_apply] at hv
    linarith
  let μ := P' + Q'
  have : IsFiniteMeasure μ := inferInstance
  have hP'_ac : P' ≪ μ := Measure.absolutelyContinuous_of_le (Measure.le_add_right le_rfl)
  have hQ'_ac : Q' ≪ μ := Measure.absolutelyContinuous_of_le (Measure.le_add_left le_rfl)
  let p := fun x ↦ (P'.rnDeriv μ x).toReal
  let q := fun x ↦ (Q'.rnDeriv μ x).toReal
  have hp_meas : Measurable p := (P'.measurable_rnDeriv μ).ennreal_toReal
  have hq_meas : Measurable q := (Q'.measurable_rnDeriv μ).ennreal_toReal
  have htv_rn := probTvDist_eq_half_integral_abs_sub_rnDeriv_of_ac hP'_ac hQ'_ac
  rw [htv_eq] at htv_rn
  have hA_eq : ∫ x, |p x - q x| ∂μ = 2 * probTvDist P Q := by
    dsimp [p, q] at *
    linarith
  have hp_xk_int : Integrable (fun x ↦ p x * x k) μ :=
    (integrable_toReal_rnDeriv_mul_iff hP'_ac).mpr (hcoordP'.integrable one_le_two)
  have hq_xk_int : Integrable (fun x ↦ q x * x k) μ :=
    (integrable_toReal_rnDeriv_mul_iff hQ'_ac).mpr (hcoordQ'.integrable one_le_two)
  have hp_sq_int : Integrable (fun x ↦ p x * x k ^ 2) μ :=
    (integrable_toReal_rnDeriv_mul_iff hP'_ac).mpr hcoordP'.integrable_sq
  have hq_sq_int : Integrable (fun x ↦ q x * x k ^ 2) μ :=
    (integrable_toReal_rnDeriv_mul_iff hQ'_ac).mpr hcoordQ'.integrable_sq
  have hp_abs_int : Integrable (fun x ↦ p x * |x k|) μ :=
    (integrable_toReal_rnDeriv_mul_iff hP'_ac).mpr (hcoordP'.integrable one_le_two).abs
  have hq_abs_int : Integrable (fun x ↦ q x * |x k|) μ :=
    (integrable_toReal_rnDeriv_mul_iff hQ'_ac).mpr (hcoordQ'.integrable one_le_two).abs
  have ha_rn : ∫ x, (p x - q x) * x k ∂μ = a_k := by
    have hfun : (fun x ↦ (p x - q x) * x k) = fun x ↦ p x * x k - q x * x k := by ext x; ring
    rw [hfun, integral_sub hp_xk_int hq_xk_int,
      integral_toReal_rnDeriv_mul hP'_ac,
      integral_toReal_rnDeriv_mul hQ'_ac, hmP'_k, hmQ'_k]
    ring
  have hB_meas : AEStronglyMeasurable (fun x ↦ |p x - q x| * |x k|) μ :=
    ((continuous_abs.measurable.comp (hp_meas.sub hq_meas)).mul
      (continuous_abs.measurable.comp
        (EuclideanSpace.proj k).continuous.measurable)).aestronglyMeasurable
  have hB_int : Integrable (fun x ↦ |p x - q x| * |x k|) μ := by
    refine (hp_abs_int.add hq_abs_int).mono' hB_meas (.of_forall fun x ↦ ?_)
    have htr := abs_sub (p x) (q x)
    rw [abs_of_nonneg ENNReal.toReal_nonneg, abs_of_nonneg ENNReal.toReal_nonneg] at htr
    rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)), Pi.add_apply, ← add_mul]
    exact mul_le_mul_of_nonneg_right htr (abs_nonneg _)
  have hC_meas : AEStronglyMeasurable (fun x ↦ |p x - q x| * x k ^ 2) μ :=
    ((continuous_abs.measurable.comp (hp_meas.sub hq_meas)).mul
      ((EuclideanSpace.proj k).continuous.measurable.pow_const 2)).aestronglyMeasurable
  have hC_int : Integrable (fun x ↦ |p x - q x| * x k ^ 2) μ := by
    refine (hp_sq_int.add hq_sq_int).mono' hC_meas (.of_forall fun x ↦ ?_)
    have htr := abs_sub (p x) (q x)
    rw [abs_of_nonneg ENNReal.toReal_nonneg, abs_of_nonneg ENNReal.toReal_nonneg] at htr
    rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (sq_nonneg _)), Pi.add_apply, ← add_mul]
    exact mul_le_mul_of_nonneg_right htr (sq_nonneg _)
  have hA_int : Integrable (fun x ↦ |p x - q x|) μ :=
    (Measure.integrable_toReal_rnDeriv.sub Measure.integrable_toReal_rnDeriv).abs
  let A := ∫ x, |p x - q x| ∂μ
  let B := ∫ x, |p x - q x| * |x k| ∂μ
  let C := ∫ x, |p x - q x| * x k ^ 2 ∂μ
  have hB_ge : |a_k| ≤ B := by
    rw [← ha_rn]
    calc |∫ x, (p x - q x) * x k ∂μ|
        ≤ ∫ x, |(p x - q x) * x k| ∂μ := abs_integral_le_integral_abs
      _ = B := integral_congr_ae (.of_forall fun x ↦ abs_mul _ _)
  have hC_le : C ≤ covP k k + covQ k k + a_k ^ 2 / 2 := by
    have hsum_int : ∫ x, (p x + q x) * x k ^ 2 ∂μ = covP k k + covQ k k + a_k ^ 2 / 2 := by
      have hfun : (fun x ↦ (p x + q x) * x k ^ 2) = fun x ↦ p x * x k ^ 2 + q x * x k ^ 2 := by
        ext x; ring
      rw [hfun, integral_add hp_sq_int hq_sq_int,
        integral_toReal_rnDeriv_mul hP'_ac,
        integral_toReal_rnDeriv_mul hQ'_ac, hsqP', hsqQ']
      ring
    have hpq_sq_int : Integrable (fun x ↦ (p x + q x) * x k ^ 2) μ :=
      (hp_sq_int.add hq_sq_int).congr (.of_forall fun x ↦ by simp [Pi.add_apply]; ring)
    rw [← hsum_int]
    refine integral_mono hC_int hpq_sq_int fun x ↦ ?_
    have htr := abs_sub (p x) (q x)
    rw [abs_of_nonneg ENNReal.toReal_nonneg, abs_of_nonneg ENNReal.toReal_nonneg] at htr
    exact mul_le_mul_of_nonneg_right htr (sq_nonneg _)
  have hCS : B ^ 2 ≤ A * C := by
    by_cases hA0 : A = 0
    · have hae : (fun x ↦ |p x - q x|) =ᵐ[μ] 0 :=
        (integral_eq_zero_iff_of_nonneg (fun _ ↦ abs_nonneg _) hA_int).mp hA0
      have hB0 : B = 0 := by
        dsimp [B]
        have hae0 : (fun x ↦ |p x - q x| * |x k|) =ᵐ[μ] fun _ ↦ (0 : ℝ) :=
          hae.mono fun x hx ↦ by dsimp at hx ⊢; rw [hx, zero_mul]
        rw [integral_congr_ae hae0, integral_zero]
      rw [hB0, hA0]
      norm_num
    · have hA_pos : 0 < A := lt_of_le_of_ne (integral_nonneg fun _ ↦ abs_nonneg _) (Ne.symm hA0)
      let t := B / A
      have hq_nn : 0 ≤ ∫ x, (|p x - q x| * x k ^ 2 - 2 * t * (|p x - q x| * |x k|) +
          t ^ 2 * |p x - q x|) ∂μ := by
        refine integral_nonneg fun x ↦ ?_
        have : |p x - q x| * x k ^ 2 - 2 * t * (|p x - q x| * |x k|) + t ^ 2 * |p x - q x| =
            |p x - q x| * (|x k| - t) ^ 2 := by
          have hsq : |x k| ^ 2 = x k ^ 2 := sq_abs _
          rw [← hsq]
          ring
        rw [this]
        exact mul_nonneg (abs_nonneg _) (sq_nonneg _)
      rw [integral_add (f := fun x ↦ |p x - q x| * x k ^ 2 - 2 * t * (|p x - q x| * |x k|))
          (g := fun x ↦ t ^ 2 * |p x - q x|) (hC_int.sub (hB_int.const_mul _))
          (hA_int.const_mul _),
        integral_sub (f := fun x ↦ |p x - q x| * x k ^ 2)
          (g := fun x ↦ 2 * t * (|p x - q x| * |x k|)) hC_int (hB_int.const_mul _),
        integral_const_mul, integral_const_mul] at hq_nn
      have hid : A * (C - 2 * t * B + t ^ 2 * A) = A * C - B ^ 2 := by
        dsimp [t]; field_simp [hA_pos.ne']; ring
      have hmul := mul_nonneg hA_pos.le hq_nn
      linarith
  calc a_k ^ 2
      = |a_k| ^ 2 := (sq_abs _).symm
    _ ≤ B ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hB_ge 2
    _ ≤ A * C := hCS
    _ = 2 * probTvDist P Q * C := by
        have hA_val : A = 2 * probTvDist P Q := hA_eq
        rw [hA_val]
    _ ≤ 2 * probTvDist P Q * (covP k k + covQ k k + a_k ^ 2 / 2) :=
        mul_le_mul_of_nonneg_left hC_le (mul_nonneg two_pos.le (probTvDist_nonneg P Q))

/-- **Proposition 1 (`prop_1`, `prop_1_1`, Eq. (3), lines 132–154 of `arXiv:2212.05820v2`)**:
for any `(P, Q) ∈ mvMomentPairSet mP covP mQ covQ` on `EuclideanSpace ℝ (Fin d)`,
`probTvDist P Q ≥ (∑ k, (mP k - mQ k)^2) / (2 * (Matrix.trace covP + Matrix.trace covQ) +`
`∑ k, (mP k - mQ k)^2)`. -/
theorem proposition_1 {d : ℕ} {mP mQ : EuclideanSpace ℝ (Fin d)}
    {covP covQ : Matrix (Fin d) (Fin d) ℝ} {P Q : Measure (EuclideanSpace ℝ (Fin d))}
    (hmem : (P, Q) ∈ mvMomentPairSet mP covP mQ covQ) :
    (∑ k : Fin d, (mP k - mQ k) ^ 2) /
        (2 * (Matrix.trace covP + Matrix.trace covQ) + ∑ k : Fin d, (mP k - mQ k) ^ 2) ≤
      probTvDist P Q := by
  let S : ℝ := ∑ k : Fin d, (mP k - mQ k) ^ 2
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rcases eq_or_lt_of_le hS_nn with hS0 | hS_pos
  · have hsum0 : (∑ k : Fin d, (mP k - mQ k) ^ 2) = 0 := hS0.symm
    rw [hsum0, zero_div]
    exact probTvDist_nonneg P Q
  · have hsum : S ≤ probTvDist P Q * (2 * (Matrix.trace covP + Matrix.trace covQ) + S) := by
      calc S = ∑ k : Fin d, (mP k - mQ k) ^ 2 := rfl
        _ ≤ ∑ k : Fin d, 2 * probTvDist P Q * (covP k k + covQ k k + (mP k - mQ k) ^ 2 / 2) :=
            Finset.sum_le_sum fun k _ ↦ coord_abs_moment_sq_le hmem k
        _ = probTvDist P Q * (2 * (Matrix.trace covP + Matrix.trace covQ) + S) := by
            simp only [Matrix.trace, Matrix.diag_apply, Finset.sum_add_distrib, ← Finset.mul_sum,
              ← Finset.sum_div]
            dsimp [S]
            ring
    rw [mem_mvMomentPairSet_iff] at hmem
    rcases hmem with ⟨hPp, hQp, hPlp, hQlp, _, _, hcovP, hcovQ⟩
    have htrP : 0 ≤ Matrix.trace covP := by
      rw [← hcovP]; exact (TauCeti.posSemidef_covMatrix P hPlp).trace_nonneg
    have htrQ : 0 ≤ Matrix.trace covQ := by
      rw [← hcovQ]; exact (TauCeti.posSemidef_covMatrix Q hQlp).trace_nonneg
    have hden_pos : 0 < 2 * (Matrix.trace covP + Matrix.trace covQ) + S := by linarith
    exact (div_le_iff₀ hden_pos).mpr hsum

/-- Counterexample to the intermediate display in Section 2.2 (`TVDistance_v2.tex`, Proof of
Proposition 1, Eqs. `(4)`–`(5)`, lines 146–152), where diagonal covariance entries appear
squared as `(Σ_P)_{kk}^2 + (Σ_Q)_{kk}^2` instead of linearly as `(Σ_P)_{kk} + (Σ_Q)_{kk}`:
in dimension `d = 1` with `P = (3/4) δ_{1/2} + (1/4) δ_{-1/2}` and
`Q = (1/4) δ_{1/2} + (3/4) δ_{-1/2}`, `2 * TV(P, Q) * ((Σ_P)_{00}^2 + (Σ_Q)_{00}^2 + a_0^2 / 2)`
equals `25 / 128 < 1 / 4 = a_0^2`. -/
theorem prop1_proof_display_counterexample :
    ∃ (mP mQ : EuclideanSpace ℝ (Fin 1)) (covP covQ : Matrix (Fin 1) (Fin 1) ℝ)
      (P Q : Measure (EuclideanSpace ℝ (Fin 1))),
      (P, Q) ∈ mvMomentPairSet mP covP mQ covQ ∧
      2 * probTvDist P Q * (covP 0 0 ^ 2 + covQ 0 0 ^ 2 + (mP 0 - mQ 0) ^ 2 / 2) <
        (mP 0 - mQ 0) ^ 2 := by
  let u1 : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1 / 2]
  let u2 : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![-1 / 2]
  have hu1_ne : u1 ≠ u2 := by
    intro h
    have h0 := congr_fun (congr_arg WithLp.ofLp h) 0
    simp [u1, u2] at h0
    linarith
  let P : Measure (EuclideanSpace ℝ (Fin 1)) :=
    ENNReal.ofReal (3 / 4 : ℝ) • Measure.dirac u1 + ENNReal.ofReal (1 / 4 : ℝ) • Measure.dirac u2
  let Q : Measure (EuclideanSpace ℝ (Fin 1)) :=
    ENNReal.ofReal (1 / 4 : ℝ) • Measure.dirac u1 + ENNReal.ofReal (3 / 4 : ℝ) • Measure.dirac u2
  have hP_prob : IsProbabilityMeasure P := ⟨by
    simp only [P, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num⟩
  have hQ_prob : IsProbabilityMeasure Q := ⟨by
    simp only [Q, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num⟩
  have hP_lp : MemLp id 2 P :=
    (((memLp_const (p := 2) u1).ae_eq (ae_eq_dirac id).symm).smul_measure (by simp)).add_measure
      (((memLp_const (p := 2) u2).ae_eq (ae_eq_dirac id).symm).smul_measure (by simp))
  have hQ_lp : MemLp id 2 Q :=
    (((memLp_const (p := 2) u1).ae_eq (ae_eq_dirac id).symm).smul_measure (by simp)).add_measure
      (((memLp_const (p := 2) u2).ae_eq (ae_eq_dirac id).symm).smul_measure (by simp))
  have hP_int {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      (f : EuclideanSpace ℝ (Fin 1) → E) :
      ∫ v, f v ∂P = (3 / 4 : ℝ) • f u1 + (1 / 4 : ℝ) • f u2 := by
    have hf1 : Integrable f (ENNReal.ofReal (3 / 4 : ℝ) • Measure.dirac u1) :=
      ((integrable_const (f u1)).congr (ae_eq_dirac f).symm).smul_measure (by simp)
    have hf2 : Integrable f (ENNReal.ofReal (1 / 4 : ℝ) • Measure.dirac u2) :=
      ((integrable_const (f u2)).congr (ae_eq_dirac f).symm).smul_measure (by simp)
    rw [integral_add_measure hf1 hf2, integral_smul_measure, integral_smul_measure,
      integral_dirac, integral_dirac, ENNReal.toReal_ofReal (by norm_num),
      ENNReal.toReal_ofReal (by norm_num)]
  have hQ_int {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      (f : EuclideanSpace ℝ (Fin 1) → E) :
      ∫ v, f v ∂Q = (1 / 4 : ℝ) • f u1 + (3 / 4 : ℝ) • f u2 := by
    have hf1 : Integrable f (ENNReal.ofReal (1 / 4 : ℝ) • Measure.dirac u1) :=
      ((integrable_const (f u1)).congr (ae_eq_dirac f).symm).smul_measure (by simp)
    have hf2 : Integrable f (ENNReal.ofReal (3 / 4 : ℝ) • Measure.dirac u2) :=
      ((integrable_const (f u2)).congr (ae_eq_dirac f).symm).smul_measure (by simp)
    rw [integral_add_measure hf1 hf2, integral_smul_measure, integral_smul_measure,
      integral_dirac, integral_dirac, ENNReal.toReal_ofReal (by norm_num),
      ENNReal.toReal_ofReal (by norm_num)]
  let mP : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1 / 4]
  let mQ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![-1 / 4]
  have hmP : ∫ v, v ∂P = mP := by
    rw [hP_int]; ext i; fin_cases i; simp [u1, u2, mP]; norm_num
  have hmQ : ∫ v, v ∂Q = mQ := by
    rw [hQ_int]; ext i; fin_cases i; simp [u1, u2, mQ]; norm_num
  have hmP0 : ∫ v : EuclideanSpace ℝ (Fin 1), v 0 ∂P = (1 / 4 : ℝ) := by
    rw [hP_int]; simp [u1, u2]; norm_num
  have hmQ0 : ∫ v : EuclideanSpace ℝ (Fin 1), v 0 ∂Q = -(1 / 4 : ℝ) := by
    rw [hQ_int]; simp [u1, u2]; norm_num
  let cov : Matrix (Fin 1) (Fin 1) ℝ := fun _ _ ↦ 3 / 16
  have hcovP : TauCeti.covMatrix P = cov := by
    ext i j; fin_cases i; fin_cases j
    rw [TauCeti.covMatrix_apply, covariance, hP_int]
    simp [u1, u2, hmP0, cov]; norm_num
  have hcovQ : TauCeti.covMatrix Q = cov := by
    ext i j; fin_cases i; fin_cases j
    rw [TauCeti.covMatrix_apply, covariance, hQ_int]
    simp [u1, u2, hmQ0, cov]; norm_num
  have htv : probTvDist P Q = 1 / 2 := by
    rw [probTvDist_eq_iSup_abs_measureReal_sub]
    refine le_antisymm ?_ ?_
    · refine ciSup_le fun F ↦ ?_
      by_cases hF : MeasurableSet F
      · rw [ciSup_pos hF]
        simp only [Measure.real, P, Q, add_apply, smul_apply, smul_eq_mul,
          Measure.dirac_apply' _ hF]
        by_cases hu1 : u1 ∈ F <;> by_cases hu2 : u2 ∈ F <;>
          simp [hu1, hu2, ENNReal.toReal_add] <;>
          norm_num
      · rw [ciSup_neg hF, Real.sSup_empty]; norm_num
    · have hbdd1 : BddAbove (Set.range fun F : Set (EuclideanSpace ℝ (Fin 1)) ↦
          ⨆ (_ : MeasurableSet F), |P.real F - Q.real F|) :=
        ⟨2, by
          rintro _ ⟨F, rfl⟩
          dsimp only
          by_cases hF : MeasurableSet F
          · rw [ciSup_pos hF]
            exact (abs_sub _ _).trans (by
              rw [abs_of_nonneg measureReal_nonneg, abs_of_nonneg measureReal_nonneg]
              linarith [measureReal_le_one (μ := P) (s := F),
                measureReal_le_one (μ := Q) (s := F)])
          · rw [ciSup_neg hF, Real.sSup_empty]; norm_num⟩
      have hle : |P.real {u1} - Q.real {u1}| ≤
          ⨆ (F : Set (EuclideanSpace ℝ (Fin 1))) (_ : MeasurableSet F),
            |P.real F - Q.real F| :=
        le_ciSup_of_le hbdd1 {u1} (by rw [ciSup_pos (measurableSet_singleton u1)])
      have hval : |P.real {u1} - Q.real {u1}| = 1 / 2 := by
        simp [Measure.real, P, Q, hu1_ne]
        norm_num
      linarith
  refine ⟨mP, mQ, cov, cov, P, Q,
    mem_mvMomentPairSet_iff.mpr ⟨hP_prob, hQ_prob, hP_lp, hQ_lp, hmP, hmQ, hcovP, hcovQ⟩, ?_⟩
  rw [htv]
  simp [mP, mQ, cov]
  norm_num

/-! ### Non-Vacuity and `L²`-Integrability Sharpness Witnesses -/

/-- Nontrivial multivariate witness on `EuclideanSpace ℝ (Fin 2)` with non-diagonal covariance
matrix (`covMatrix P 0 1 ≠ 0`). -/
theorem exists_nontrivial_mv_probTvDist_covMatrix_witness :
    ∃ P Q : Measure (EuclideanSpace ℝ (Fin 2)),
      ∃ _ : IsProbabilityMeasure P, ∃ _ : IsProbabilityMeasure Q,
      MemLp id 2 P ∧ MemLp id 2 Q ∧
      TauCeti.covMatrix P 0 1 ≠ 0 ∧
      (TauCeti.covMatrix P).trace = 2 ∧ (TauCeti.covMatrix Q).trace = 0 ∧
      probTvDist P Q = 1 := by
  let u1 : EuclideanSpace ℝ (Fin 2) := !₂[1, 1]
  let u2 : EuclideanSpace ℝ (Fin 2) := !₂[-1, -1]
  let z0 : EuclideanSpace ℝ (Fin 2) := !₂[0, 0]
  have hu1_ne : u1 ≠ z0 := by
    intro h
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    norm_num [u1, z0] at this
  have hu2_ne : u2 ≠ z0 := by
    intro h
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    norm_num [u2, z0] at this
  let P : Measure (EuclideanSpace ℝ (Fin 2)) :=
    (1 / 2 : ℝ≥0∞) • Measure.dirac u1 + (1 / 2 : ℝ≥0∞) • Measure.dirac u2
  let Q : Measure (EuclideanSpace ℝ (Fin 2)) := Measure.dirac z0
  have : IsProbabilityMeasure P := ⟨by
    simp only [P, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
    exact ENNReal.add_halves 1⟩
  have : IsProbabilityMeasure Q := inferInstance
  have hP_lp : MemLp id 2 P := by
    refine MemLp.add_measure ?_ ?_
    · exact ((memLp_const u1).ae_eq (ae_eq_dirac id).symm).smul_measure (by norm_num)
    · exact ((memLp_const u2).ae_eq (ae_eq_dirac id).symm).smul_measure (by norm_num)
  have hQ_lp : MemLp id 2 Q :=
    (memLp_const z0).ae_eq (ae_eq_dirac id).symm
  have hP_int (f : EuclideanSpace ℝ (Fin 2) → ℝ) :
      ∫ v, f v ∂P = (1 / 2 : ℝ) * f u1 + (1 / 2 : ℝ) * f u2 := by
    have hf1 : Integrable f ((1 / 2 : ℝ≥0∞) • Measure.dirac u1) :=
      ((integrable_const (f u1)).congr (ae_eq_dirac f).symm).smul_measure (by norm_num)
    have hf2 : Integrable f ((1 / 2 : ℝ≥0∞) • Measure.dirac u2) :=
      ((integrable_const (f u2)).congr (ae_eq_dirac f).symm).smul_measure (by norm_num)
    rw [integral_add_measure hf1 hf2, integral_smul_measure, integral_smul_measure,
      integral_dirac, integral_dirac, smul_eq_mul, smul_eq_mul]
    simp [ENNReal.toReal_inv]
  have hcovP (i j : Fin 2) : TauCeti.covMatrix P i j = 1 := by
    rw [TauCeti.covMatrix_apply, covariance]
    simp only [hP_int]
    have hi1 : u1 i = 1 := by fin_cases i <;> rfl
    have hi2 : u2 i = -1 := by fin_cases i <;> rfl
    have hj1 : u1 j = 1 := by fin_cases j <;> rfl
    have hj2 : u2 j = -1 := by fin_cases j <;> rfl
    simp only [hi1, hi2, hj1, hj2]
    norm_num
  have htrP : (TauCeti.covMatrix P).trace = 2 := by
    rw [Matrix.trace, Fin.sum_univ_two]
    dsimp [Matrix.diag_apply]
    rw [hcovP, hcovP]
    norm_num
  have hcovQ (i j : Fin 2) : TauCeti.covMatrix Q i j = 0 := by
    rw [TauCeti.covMatrix_apply, covariance]
    simp [Q]
  have htrQ : (TauCeti.covMatrix Q).trace = 0 := by
    rw [Matrix.trace, Fin.sum_univ_two]
    dsimp [Matrix.diag_apply]
    rw [hcovQ, hcovQ, add_zero]
  have htv : probTvDist P Q = 1 := by
    rw [probTvDist_comm, probTvDist_dirac_left]
    have hPz : P {z0} = 0 := by
      simp [P, hu1_ne, hu2_ne]
    simp [measureReal_def, hPz]
  exact ⟨P, Q, inferInstance, inferInstance, hP_lp, hQ_lp,
    by rw [hcovP 0 1]; norm_num, htrP, htrQ, htv⟩

/-- Sharpness counterexample demonstrating that `MemLp id 2 P` cannot be omitted under Mathlib's
totalized `∫` and `Var`: the heavy-tailed probability measure
`P = (1/2)δ_1 + ∑' n, 2^(-(n+2)) δ_{2^(n+2)}`
satisfies `¬ Integrable id P`, `¬ MemLp id 2 P`, totalized mean `0`, totalized variance `0`,
while `Q = δ_1` has mean `1`, variance `0`, and `probTvDist P Q = 1 / 2 < 1`. -/
theorem exists_heavyTail_not_memLp_probTvDist_lt :
    ∃ P Q : Measure ℝ, ∃ _ : IsProbabilityMeasure P, ∃ _ : IsProbabilityMeasure Q,
      ¬ Integrable (id : ℝ → ℝ) P ∧ ¬ MemLp id 2 P ∧
      ∫ x, x ∂P = 0 ∧ Var[id; P] = 0 ∧
      ∫ y, y ∂Q = 1 ∧ Var[id; Q] = 0 ∧
      probTvDist P Q = 1 / 2 ∧
      probTvDist P Q <
        (∫ x, x ∂P - ∫ y, y ∂Q) ^ 2 /
          ((√Var[id; P] + √Var[id; Q]) ^ 2 + (∫ x, x ∂P - ∫ y, y ∂Q) ^ 2) := by
  let w : ℕ → ℝ := fun n ↦ (1 / 2 : ℝ) ^ (n + 2)
  let pts : ℕ → ℝ := fun n ↦ (2 : ℝ) ^ (n + 2)
  let tail : Measure ℝ := Measure.sum fun n : ℕ ↦ ENNReal.ofReal (w n) • Measure.dirac (pts n)
  let P : Measure ℝ := ENNReal.ofReal (1 / 2 : ℝ) • Measure.dirac (1 : ℝ) + tail
  let Q : Measure ℝ := Measure.dirac (1 : ℝ)
  have hw_nn (n : ℕ) : 0 ≤ w n := by positivity
  have hw_summ : Summable w := by
    have hshift : (fun n : ℕ ↦ w n) = fun n ↦ (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ n := by
      ext n; dsimp [w]; ring
    change Summable (fun n : ℕ ↦ w n)
    rw [hshift]
    exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hw_tsum : ∑' n : ℕ, w n = 1 / 2 := by
    have hgeom := tsum_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
    have hshift : (fun n : ℕ ↦ w n) = fun n ↦ (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ n := by
      ext n; dsimp [w]; ring
    rw [hshift, tsum_mul_left, hgeom]
    norm_num
  have htail_univ : tail Set.univ = ENNReal.ofReal (1 / 2) := by
    dsimp [tail]
    rw [Measure.sum_apply _ MeasurableSet.univ]
    simp only [smul_apply, smul_eq_mul, measure_univ, mul_one]
    rw [← ENNReal.ofReal_tsum_of_nonneg hw_nn hw_summ, hw_tsum]
  have hP_prob : IsProbabilityMeasure P := ⟨by
    simp only [P, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one, htail_univ]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num⟩
  have hQ_prob : IsProbabilityMeasure Q := inferInstance
  have hnot_int : ¬ Integrable (id : ℝ → ℝ) P := by
    intro hint
    have htail_int : Integrable (id : ℝ → ℝ) tail := (integrable_add_measure.mp hint).2
    have hsumm := htail_int.summable_of_dirac
    have hconst :
        (fun n : ℕ ↦ (ENNReal.ofReal (w n)).toReal * ‖pts n‖) = fun _ ↦ (1 : ℝ) := by
      ext n
      rw [ENNReal.toReal_ofReal (hw_nn n), Real.norm_of_nonneg (by positivity)]
      dsimp [w, pts]
      rw [← mul_pow]
      norm_num
    change Summable (fun n : ℕ ↦ (ENNReal.ofReal (w n)).toReal * ‖pts n‖) at hsumm
    rw [hconst] at hsumm
    have hfin : Finite ℕ := Finite.of_summable_const one_pos hsumm
    exact not_finite ℕ
  have hnot_lp : ¬ MemLp id 2 P := fun hlp ↦ hnot_int (hlp.integrable one_le_two)
  have hmP : ∫ x, x ∂P = 0 := integral_undef hnot_int
  have hvarP : Var[id; P] = 0 := variance_of_not_memLp aestronglyMeasurable_id hnot_lp
  have hmQ : ∫ y, y ∂Q = 1 := by simp [Q]
  have hvarQ : Var[id; Q] = 0 := by simp [Q]
  have hP_one : P {1} = ENNReal.ofReal (1 / 2) := by
    have htail_one : tail {1} = 0 := by
      dsimp [tail]
      rw [Measure.sum_apply _ (measurableSet_singleton 1)]
      refine tsum_eq_zero_iff.mpr fun n ↦ ?_
      have hne : pts n ≠ 1 := by
        have h4 : (4 : ℝ) ≤ pts n := by
          dsimp [pts]
          have h2 : (2 : ℝ) ^ 2 ≤ (2 : ℝ) ^ (n + 2) :=
            pow_le_pow_right₀ (by norm_num) (Nat.le_add_left 2 n)
          linarith
        linarith
      rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ (measurableSet_singleton 1),
        Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hne), mul_zero]
    simp [P, htail_one]
  have htv : probTvDist P Q = 1 / 2 := by
    rw [probTvDist_comm, probTvDist_dirac_left]
    rw [measureReal_def, hP_one, ENNReal.toReal_ofReal (by norm_num)]
    norm_num
  have hlt : probTvDist P Q <
      (∫ x, x ∂P - ∫ y, y ∂Q) ^ 2 /
        ((√Var[id; P] + √Var[id; Q]) ^ 2 + (∫ x, x ∂P - ∫ y, y ∂Q) ^ 2) := by
    rw [htv, hmP, hmQ, hvarP, hvarQ]
    norm_num
  exact ⟨P, Q, hP_prob, hQ_prob, hnot_int, hnot_lp, hmP, hvarP, hmQ, hvarQ, htv, hlt⟩

end Papers.arxiv_2212_05820
