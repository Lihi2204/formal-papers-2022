/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kasturi Das, Srinivasan Krishnaswamy,
   Somanath Majhi, "H$_2$ Optimal Model Order Reduction over a Finite Time Interval",
   arXiv:2201.00662 (v1), https://arxiv.org/abs/2201.00662. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2201_00662.TangentialOptimality

import PaperLib.Analysis.ODE.RouthHurwitz
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Concrete Realization Witnesses and Appendix Overparametrization Counterexample

This module provides concrete state-space realization witnesses and a compiling counterexample for
Das, Krishnaswamy, and Majhi (`arXiv:2201.00662v1`):

1. **Non-Hurwitz finite-horizon realization witness (Section 2)**:
   `unstableWitnessSys` (`A = 1, B = 1, C = 1` on `Fin 1`), proving that `A` is not Hurwitz stable
   while `h2TauNormSq unstableWitnessSys 1 = (Real.exp 2 - 1) / 2` is finite and positive.
2. **Joint intended-domain MIMO witness (Theorem 1 and Remark 2)**:
   genuinely coupled, non-diagonal MIMO realizations `mimoFullWitness` (`3 × 3` upper-triangular
   state matrix, `2` inputs, `2` outputs) and `mimoRedWitness` (`2 × 2` upper-triangular state
   matrix, `2` inputs, `2` outputs), proving Hurwitz stability of both state matrices and
   simultaneously instantiating `hasFDerivAt_costJ_joint_of_isHurwitzStable` and
   `gradCost_commutator_gauge_of_isHurwitzStable` with strictly positive `H_{2,1}` error norm.
3. **Counterexample to compiled Appendix eq. `\ref{OverParametrizationError}` and Theorem 2
   instantiation**:
   Hurwitz-stable realizations `errataFullSys` (`n = 1`) and `errataRedSys` (`r = 2`, distinct
   eigenvalues `-1` and `-2`) demonstrating that `\ref{OverParametrizationError}` has the opposite
   sign from the true commutator gauge relation (`gradCost_commutator_gauge_of_isHurwitzStable`),
   with explicit nonvanishing discrepancy `((1 - exp (-4)) / 4 - (1 - exp (-3)) / 3)`, together
   with `errataTheorem2_witness` instantiating all four Appendix Theorem 2 identities and the
   stationarity-interpolation equivalence.

## Main declarations

- `Papers.arxiv_2201_00662.unstableWitnessSys`,
  `Papers.arxiv_2201_00662.not_isHurwitzStable_unstableWitnessSys`,
  `Papers.arxiv_2201_00662.h2TauNormSq_unstableWitnessSys`,
  `Papers.arxiv_2201_00662.h2TauNorm_unstableWitnessSys_pos`.
- `Papers.arxiv_2201_00662.mimoFullWitness`,
  `Papers.arxiv_2201_00662.mimoRedWitness`,
  `Papers.arxiv_2201_00662.isHurwitzStable_mimoFullWitness`,
  `Papers.arxiv_2201_00662.isHurwitzStable_mimoRedWitness`,
  `Papers.arxiv_2201_00662.mimoWitness_joint_theorems`.
- `Papers.arxiv_2201_00662.errataFullSys`,
  `Papers.arxiv_2201_00662.errataRedSys`,
  `Papers.arxiv_2201_00662.errataLam`,
  `Papers.arxiv_2201_00662.errataRightEig`,
  `Papers.arxiv_2201_00662.errataLeftEig`,
  `Papers.arxiv_2201_00662.isHurwitzStable_errataFullSys`,
  `Papers.arxiv_2201_00662.isHurwitzStable_errataRedSys`,
  `Papers.arxiv_2201_00662.errataEigen_spec`,
  `Papers.arxiv_2201_00662.overParametrizationError_counterexample`,
  `Papers.arxiv_2201_00662.errataTheorem2_witness`.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped Matrix Matrix.Norms.Operator

namespace Papers.arxiv_2201_00662

/-! ### Private Integral and Diagonal Matrix Exponential Helpers -/

section Helpers

private def entryMatCLM (a b : Type*) [Fintype a] [Fintype b] (i : a) (j : b) :
    Matrix a b ℝ →L[ℝ] ℝ :=
  (Matrix.entryLinearMap ℝ ℝ i j).toContinuousLinearMap

private lemma integral_exp_mul_real {c : ℝ} (hc : c ≠ 0) (a b : ℝ) :
    (∫ t in a..b, Real.exp (c * t)) = (Real.exp (c * b) - Real.exp (c * a)) / c := by
  have hderiv : ∀ t : ℝ,
      HasDerivAt (fun s : ℝ ↦ Real.exp (c * s) / c) (Real.exp (c * t)) t := fun t ↦ by
    have hlin : HasDerivAt (fun s : ℝ ↦ c * s) c t := by
      simpa using (hasDerivAt_id t).const_mul c
    have hdiv := ((Real.hasDerivAt_exp (c * t)).comp t hlin).div_const c
    rwa [mul_div_cancel_right₀ _ hc] at hdiv
  rw [intervalIntegral.integral_deriv_eq_sub' _ (funext fun t ↦ (hderiv t).deriv)
    (fun t _ ↦ (hderiv t).differentiableAt) (by fun_prop)]
  ring

private lemma exp_smul_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι] (t : ℝ) (d : ι → ℝ) :
    NormedSpace.exp (t • Matrix.diagonal d) = Matrix.diagonal fun i ↦ Real.exp (t * d i) := by
  have hsmul : t • Matrix.diagonal d = Matrix.diagonal (t • d) := by
    ext i j
    by_cases hij : i = j <;> simp [hij]
  rw [hsmul, Matrix.exp_diagonal, Pi.exp_def]
  simp_rw [Pi.smul_apply, smul_eq_mul, ← Real.exp_eq_exp_ℝ]

private lemma intervalIntegral_pos_of_continuous_nonneg_pos_at_zero {g : ℝ → ℝ}
    (hg_cont : Continuous g) (hg_nn : ∀ t, 0 ≤ g t) (hg0 : 0 < g 0) :
    0 < ∫ t in (0 : ℝ)..1, g t := by
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    Metric.continuousAt_iff.mp hg_cont.continuousAt (g 0 / 2) (half_pos hg0)
  set c : ℝ := min (δ / 2) 1
  have hc_pos : 0 < c := lt_min (half_pos hδ_pos) zero_lt_one
  have hc_le : c ≤ 1 := min_le_right _ _
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hg_cont.intervalIntegrable (μ := volume) 0 c)
    (hg_cont.intervalIntegrable (μ := volume) c 1)
  have h_tail : 0 ≤ ∫ t in c..1, g t :=
    intervalIntegral.integral_nonneg hc_le fun t _ ↦ hg_nn t
  have h_head : c * (g 0 / 2) ≤ ∫ t in (0 : ℝ)..c, g t := by
    have hconst : (∫ _ in (0 : ℝ)..c, g 0 / 2) = c * (g 0 / 2) := by
      simp [smul_eq_mul, mul_div_assoc]
    rw [← hconst]
    refine intervalIntegral.integral_mono_on hc_pos.le
      (continuous_const.intervalIntegrable 0 c) (hg_cont.intervalIntegrable 0 c) fun t ht ↦ ?_
    have hdist : dist t 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
      exact lt_of_le_of_lt (ht.2.trans (min_le_left _ _)) (half_lt_self hδ_pos)
    have habs := Real.dist_eq (g t) (g 0) ▸ hδ hdist
    linarith [(abs_lt.mp habs).1]
  have hprod_pos : 0 < c * (g 0 / 2) := mul_pos hc_pos (half_pos hg0)
  linarith

end Helpers

/-! ### 1. Non-Hurwitz Finite-Horizon Realization Witness -/

section UnstableWitness

/-- Scalar unstable LTI realization `(A, B, C) = (1, 1, 1)` on `Fin 1`. -/
def unstableWitnessSys : LtiRealization (Fin 1) (Fin 1) (Fin 1) := ⟨1, 1, 1⟩

/-- Definitional expansion of `unstableWitnessSys`. -/
theorem unstableWitnessSys_def : unstableWitnessSys = ⟨1, 1, 1⟩ := rfl

@[simp, grind =]
theorem unstableWitnessSys_A : unstableWitnessSys.A = 1 := rfl

@[simp, grind =]
theorem unstableWitnessSys_B : unstableWitnessSys.B = 1 := rfl

@[simp, grind =]
theorem unstableWitnessSys_C : unstableWitnessSys.C = 1 := rfl

/-- The state matrix of `unstableWitnessSys` is not Hurwitz stable (`z = 1` is an eigenvalue). -/
theorem not_isHurwitzStable_unstableWitnessSys : ¬ unstableWitnessSys.A.IsHurwitzStable := by
  intro h
  have hv : (fun _ : Fin 1 ↦ (1 : ℂ)) ≠ 0 := fun h0 ↦ one_ne_zero (congrFun h0 0)
  have hmv :
      (unstableWitnessSys.A.map (algebraMap ℝ ℂ)) *ᵥ (fun _ : Fin 1 ↦ (1 : ℂ)) =
        (1 : ℂ) • (fun _ : Fin 1 ↦ (1 : ℂ)) := by
    rw [unstableWitnessSys_A]
    ext i
    fin_cases i
    simp [Matrix.mulVec, dotProduct]
  have hre := (Matrix.isHurwitzStable_iff_forall_eigenvector unstableWitnessSys.A).mp h
    (1 : ℂ) (fun _ : Fin 1 ↦ (1 : ℂ)) hv hmv
  norm_num at hre

/-- Exact squared `H_{2,1}` norm of the unstable realization `unstableWitnessSys`. -/
theorem h2TauNormSq_unstableWitnessSys :
    h2TauNormSq unstableWitnessSys 1 = (Real.exp 2 - 1) / 2 := by
  rw [h2TauNormSq_def, fnH2TauNormSq_def]
  have himp : ∀ t : ℝ,
      Matrix.matrixFrobNorm (impulseResponse unstableWitnessSys t) ^ 2 = Real.exp (2 * t) := by
    intro t
    rw [impulseResponse_def, unstableWitnessSys_A, unstableWitnessSys_B, unstableWitnessSys_C,
      Matrix.one_mul, Matrix.mul_one, ← Matrix.diagonal_one, exp_smul_diagonal]
    have hsq := Matrix.matrixFrobNorm_sq_eq_re_trace_conjTranspose_mul
      (Matrix.diagonal fun _ : Fin 1 ↦ Real.exp (t * 1))
    rw [hsq]
    simp [Matrix.conjTranspose_eq_transpose_of_trivial, ← Real.exp_add, two_mul]
  simp_rw [himp]
  rw [integral_exp_mul_real (by norm_num : (2 : ℝ) ≠ 0) 0 1]
  norm_num

/-- Even though `unstableWitnessSys` is unstable, its `H_{2,1}` norm is finite and positive. -/
theorem h2TauNorm_unstableWitnessSys_pos : 0 < h2TauNorm unstableWitnessSys 1 := by
  rw [h2TauNorm_def, fnH2TauNorm_def, ← h2TauNormSq_def, h2TauNormSq_unstableWitnessSys]
  refine Real.sqrt_pos.mpr ?_
  have hexp : (1 : ℝ) < Real.exp 2 :=
    Real.exp_zero ▸ Real.exp_lt_exp.mpr (by norm_num : (0 : ℝ) < 2)
  linarith

end UnstableWitness

/-! ### 2. Joint Intended-Domain Non-Vacuity MIMO Witness -/

section MimoWitness

/-- Coupled, non-diagonal 3-state, 2-input, 2-output Hurwitz-stable MIMO full realization. -/
def mimoFullWitness : LtiRealization (Fin 3) (Fin 2) (Fin 2) where
  A := Matrix.of ![![-1, 1, 0], ![0, -2, 1], ![0, 0, -3]]
  B := Matrix.of ![![1, 0], ![1, 1], ![0, 1]]
  C := Matrix.of ![![1, 1, 0], ![0, 1, 1]]

/-- Definitional expansion of `mimoFullWitness`. -/
theorem mimoFullWitness_def :
    mimoFullWitness =
      ⟨Matrix.of ![![-1, 1, 0], ![0, -2, 1], ![0, 0, -3]],
       Matrix.of ![![1, 0], ![1, 1], ![0, 1]],
       Matrix.of ![![1, 1, 0], ![0, 1, 1]]⟩ := rfl

@[simp, grind =]
theorem mimoFullWitness_A :
    mimoFullWitness.A = Matrix.of ![![-1, 1, 0], ![0, -2, 1], ![0, 0, -3]] := rfl

@[simp, grind =]
theorem mimoFullWitness_B :
    mimoFullWitness.B = Matrix.of ![![1, 0], ![1, 1], ![0, 1]] := rfl

@[simp, grind =]
theorem mimoFullWitness_C :
    mimoFullWitness.C = Matrix.of ![![1, 1, 0], ![0, 1, 1]] := rfl

/-- Coupled, non-diagonal 2-state, 2-input, 2-output Hurwitz-stable MIMO reduced realization. -/
def mimoRedWitness : LtiRealization (Fin 2) (Fin 2) (Fin 2) where
  A := Matrix.of ![![-1, 1], ![0, -2]]
  B := Matrix.of ![![1, 1], ![0, 1]]
  C := Matrix.of ![![1, 0], ![1, 1]]

/-- Definitional expansion of `mimoRedWitness`. -/
theorem mimoRedWitness_def :
    mimoRedWitness =
      ⟨Matrix.of ![![-1, 1], ![0, -2]],
       Matrix.of ![![1, 1], ![0, 1]],
       Matrix.of ![![1, 0], ![1, 1]]⟩ := rfl

@[simp, grind =]
theorem mimoRedWitness_A :
    mimoRedWitness.A = Matrix.of ![![-1, 1], ![0, -2]] := rfl

@[simp, grind =]
theorem mimoRedWitness_B :
    mimoRedWitness.B = Matrix.of ![![1, 1], ![0, 1]] := rfl

@[simp, grind =]
theorem mimoRedWitness_C :
    mimoRedWitness.C = Matrix.of ![![1, 0], ![1, 1]] := rfl

/-- Hurwitz stability of `mimoFullWitness.A` via upper-triangular eigenvector back-substitution. -/
theorem isHurwitzStable_mimoFullWitness : mimoFullWitness.A.IsHurwitzStable := by
  rw [Matrix.isHurwitzStable_iff_forall_eigenvector]
  intro z v hv hmv
  rw [mimoFullWitness_A] at hmv
  have h0 : (-1 : ℂ) * v 0 + v 1 = z * v 0 := by
    have hc := congrFun hmv 0
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using hc
  have h1 : (-2 : ℂ) * v 1 + v 2 = z * v 1 := by
    have hc := congrFun hmv 1
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using hc
  have h2 : (-3 : ℂ) * v 2 = z * v 2 := by
    have hc := congrFun hmv 2
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using hc
  by_cases hv2 : v 2 ≠ 0
  · have hz : z = -3 := (mul_right_cancel₀ hv2 h2).symm
    rw [hz]; norm_num
  · rw [not_not] at hv2
    rw [hv2, add_zero] at h1
    by_cases hv1 : v 1 ≠ 0
    · have hz : z = -2 := (mul_right_cancel₀ hv1 h1).symm
      rw [hz]; norm_num
    · rw [not_not] at hv1
      rw [hv1, add_zero] at h0
      by_cases hv0 : v 0 ≠ 0
      · have hz : z = -1 := (mul_right_cancel₀ hv0 h0).symm
        rw [hz]; norm_num
      · rw [not_not] at hv0
        exact False.elim (hv (funext fun i ↦ by fin_cases i <;> assumption))

/-- Hurwitz stability of `mimoRedWitness.A` via upper-triangular eigenvector back-substitution. -/
theorem isHurwitzStable_mimoRedWitness : mimoRedWitness.A.IsHurwitzStable := by
  rw [Matrix.isHurwitzStable_iff_forall_eigenvector]
  intro z v hv hmv
  rw [mimoRedWitness_A] at hmv
  have h0 : (-1 : ℂ) * v 0 + v 1 = z * v 0 := by
    have hc := congrFun hmv 0
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hc
  have h1 : (-2 : ℂ) * v 1 = z * v 1 := by
    have hc := congrFun hmv 1
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hc
  by_cases hv1 : v 1 ≠ 0
  · have hz : z = -2 := (mul_right_cancel₀ hv1 h1).symm
    rw [hz]; norm_num
  · rw [not_not] at hv1
    rw [hv1, add_zero] at h0
    by_cases hv0 : v 0 ≠ 0
    · have hz : z = -1 := (mul_right_cancel₀ hv0 h0).symm
      rw [hz]; norm_num
    · rw [not_not] at hv0
      exact False.elim (hv (funext fun i ↦ by fin_cases i <;> assumption))

/-- Simultaneous instantiation of the joint Fréchet derivative theorem (`hasFDerivAt_costJ_joint`)
and commutator gauge identity (`gradCost_commutator_gauge`) on the coupled non-diagonal MIMO
witness `(mimoFullWitness, mimoRedWitness)` over `[0, 1]`, with strictly positive error norm. -/
theorem mimoWitness_joint_theorems :
    HasFDerivAt
        (fun θ : Matrix (Fin 2) (Fin 2) ℝ × Matrix (Fin 2) (Fin 2) ℝ ×
            Matrix (Fin 2) (Fin 2) ℝ ↦
          costJ mimoFullWitness 1 θ.1 θ.2.1 θ.2.2)
        ((frobeniusInnerCLM
            (gradCostA mimoFullWitness mimoRedWitness 1
              (lyapunovGramian mimoRedWitness.A mimoRedWitness.B)
              (sylvesterCrossGramian mimoFullWitness.A mimoRedWitness.A
                mimoFullWitness.B mimoRedWitness.B))).comp
            (ContinuousLinearMap.fst ℝ (Matrix (Fin 2) (Fin 2) ℝ)
              (Matrix (Fin 2) (Fin 2) ℝ × Matrix (Fin 2) (Fin 2) ℝ)) +
          ((frobeniusInnerCLM (gradCostB mimoFullWitness mimoRedWitness 1)).comp
              ((ContinuousLinearMap.fst ℝ (Matrix (Fin 2) (Fin 2) ℝ)
                  (Matrix (Fin 2) (Fin 2) ℝ)).comp
                (ContinuousLinearMap.snd ℝ (Matrix (Fin 2) (Fin 2) ℝ)
                  (Matrix (Fin 2) (Fin 2) ℝ × Matrix (Fin 2) (Fin 2) ℝ))) +
            (frobeniusInnerCLM (gradCostC mimoFullWitness mimoRedWitness 1)).comp
              ((ContinuousLinearMap.snd ℝ (Matrix (Fin 2) (Fin 2) ℝ)
                  (Matrix (Fin 2) (Fin 2) ℝ)).comp
                (ContinuousLinearMap.snd ℝ (Matrix (Fin 2) (Fin 2) ℝ)
                  (Matrix (Fin 2) (Fin 2) ℝ × Matrix (Fin 2) (Fin 2) ℝ)))))
        (mimoRedWitness.A, mimoRedWitness.B, mimoRedWitness.C) ∧
      (mimoRedWitness.A *
          (gradCostA mimoFullWitness mimoRedWitness 1
            (lyapunovGramian mimoRedWitness.A mimoRedWitness.B)
            (sylvesterCrossGramian mimoFullWitness.A mimoRedWitness.A
              mimoFullWitness.B mimoRedWitness.B))ᵀ -
        (gradCostA mimoFullWitness mimoRedWitness 1
          (lyapunovGramian mimoRedWitness.A mimoRedWitness.B)
          (sylvesterCrossGramian mimoFullWitness.A mimoRedWitness.A
            mimoFullWitness.B mimoRedWitness.B))ᵀ * mimoRedWitness.A +
        mimoRedWitness.B * (gradCostB mimoFullWitness mimoRedWitness 1)ᵀ -
        (gradCostC mimoFullWitness mimoRedWitness 1)ᵀ * mimoRedWitness.C = 0) ∧
      0 < h2TauNorm (mimoFullWitness.errorRealization mimoRedWitness) 1 ∧
      mimoRedWitness.A ≠ Matrix.diagonal fun i : Fin 2 ↦ mimoRedWitness.A i i := by
  refine ⟨hasFDerivAt_costJ_joint_of_isHurwitzStable isHurwitzStable_mimoFullWitness 1
      isHurwitzStable_mimoRedWitness mimoRedWitness.B mimoRedWitness.C,
    gradCost_commutator_gauge_of_isHurwitzStable isHurwitzStable_mimoFullWitness
      isHurwitzStable_mimoRedWitness 1,
    ?_, ?_⟩
  · rw [h2TauNorm_def, fnH2TauNorm_def, ← h2TauNormSq_def, h2TauNormSq_def, fnH2TauNormSq_def]
    refine Real.sqrt_pos.mpr ?_
    set err := mimoFullWitness.errorRealization mimoRedWitness
    have hexp_cont : Continuous fun t : ℝ ↦ NormedSpace.exp (t • err.A) := by
      let : NormedAlgebra ℚ (Matrix (Fin 3 ⊕ Fin 2) (Fin 3 ⊕ Fin 2) ℝ) :=
        .restrictScalars ℚ ℝ _
      exact NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const)
    have himp_cont : Continuous (impulseResponse err) := by
      have heq : impulseResponse err = fun t ↦ err.C * NormedSpace.exp (t • err.A) * err.B :=
        funext (impulseResponse_def err)
      rw [heq]
      exact (continuous_const.matrix_mul hexp_cont).matrix_mul continuous_const
    have hg_cont : Continuous fun t : ℝ ↦ Matrix.matrixFrobNorm (impulseResponse err t) ^ 2 :=
      (Matrix.continuous_matrixFrobNorm.comp himp_cont).pow 2
    have hg0 : 0 < Matrix.matrixFrobNorm (impulseResponse err 0) ^ 2 := by
      have hfrob : Matrix.matrixFrobNorm (impulseResponse err 0) ^ 2 =
          ((impulseResponse err 0)ᵀ * impulseResponse err 0).trace := by
        simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
          Matrix.matrixFrobNorm_sq_eq_re_trace_conjTranspose_mul (impulseResponse err 0)
      rw [hfrob]
      have herr0 : impulseResponse err 0 =
          mimoFullWitness.C * mimoFullWitness.B - mimoRedWitness.C * mimoRedWitness.B := by
        rw [impulseResponse_errorRealization, impulseResponse_def, impulseResponse_def]
        simp
      rw [herr0]
      simp [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
    exact intervalIntegral_pos_of_continuous_nonneg_pos_at_zero hg_cont (fun _ ↦ sq_nonneg _) hg0
  · intro hdiag
    have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 1) hdiag
    simp at h01

end MimoWitness

/-! ### 3. Counterexample to Appendix Eq. `\ref{OverParametrizationError}` -/

section AppendixCounterexample

/-- Hurwitz-stable 1-state full-order realization for the Appendix counterexample. -/
def errataFullSys : LtiRealization (Fin 1) (Fin 1) (Fin 1) := ⟨-1, 1, 1⟩

/-- Definitional expansion of `errataFullSys`. -/
theorem errataFullSys_def : errataFullSys = ⟨-1, 1, 1⟩ := rfl

@[simp, grind =]
theorem errataFullSys_A : errataFullSys.A = -1 := rfl

@[simp, grind =]
theorem errataFullSys_B : errataFullSys.B = 1 := rfl

@[simp, grind =]
theorem errataFullSys_C : errataFullSys.C = 1 := rfl

/-- Hurwitz-stable 2-state reduced-order realization with distinct eigenvalues `-1` and `-2`. -/
def errataRedSys : LtiRealization (Fin 2) (Fin 1) (Fin 1) where
  A := Matrix.diagonal ![-1, -2]
  B := Matrix.of ![![1], ![1]]
  C := Matrix.of ![![1, 1]]

/-- Definitional expansion of `errataRedSys`. -/
theorem errataRedSys_def :
    errataRedSys =
      ⟨Matrix.diagonal ![-1, -2], Matrix.of ![![1], ![1]], Matrix.of ![![1, 1]]⟩ := rfl

@[simp, grind =]
theorem errataRedSys_A : errataRedSys.A = Matrix.diagonal ![-1, -2] := rfl

@[simp, grind =]
theorem errataRedSys_B : errataRedSys.B = Matrix.of ![![1], ![1]] := rfl

@[simp, grind =]
theorem errataRedSys_C : errataRedSys.C = Matrix.of ![![1, 1]] := rfl

/-- Distinct eigenvalues `λ₀ = -1`, `λ₁ = -2` of `errataRedSys.A`. -/
def errataLam : Fin 2 → ℂ := ![(-1 : ℂ), (-2 : ℂ)]

/-- Definitional expansion of `errataLam`. -/
theorem errataLam_def : errataLam = ![(-1 : ℂ), (-2 : ℂ)] := rfl

@[simp, grind =]
theorem errataLam_zero : errataLam 0 = -1 := rfl

@[simp, grind =]
theorem errataLam_one : errataLam 1 = -2 := rfl

/-- Right eigenvectors `v₀ = e₀`, `v₁ = e₁` of `errataRedSys.A`. -/
def errataRightEig : Fin 2 → Fin 2 → ℂ := fun i ↦ Pi.single i 1

/-- Definitional expansion of `errataRightEig`. -/
theorem errataRightEig_def :
    errataRightEig = fun i : Fin 2 ↦ Pi.single (M := fun _ ↦ ℂ) i 1 := rfl

@[simp, grind =]
theorem errataRightEig_apply (i j : Fin 2) :
    errataRightEig i j = Pi.single (M := fun _ ↦ ℂ) i 1 j := rfl

/-- Left eigenvectors `w₀ = e₀`, `w₁ = e₁` of `errataRedSys.A`. -/
def errataLeftEig : Fin 2 → Fin 2 → ℂ := fun i ↦ Pi.single i 1

/-- Definitional expansion of `errataLeftEig`. -/
theorem errataLeftEig_def :
    errataLeftEig = fun i : Fin 2 ↦ Pi.single (M := fun _ ↦ ℂ) i 1 := rfl

@[simp, grind =]
theorem errataLeftEig_apply (i j : Fin 2) :
    errataLeftEig i j = Pi.single (M := fun _ ↦ ℂ) i 1 j := rfl

/-- Hurwitz stability of `errataFullSys.A`. -/
theorem isHurwitzStable_errataFullSys : errataFullSys.A.IsHurwitzStable := by
  rw [errataFullSys_A]
  exact Matrix.isHurwitzStable_neg_one

/-- Hurwitz stability of `errataRedSys.A`. -/
theorem isHurwitzStable_errataRedSys : errataRedSys.A.IsHurwitzStable := by
  rw [errataRedSys_A, Matrix.isHurwitzStable_diagonal_iff]
  intro i
  fin_cases i <;> norm_num

/-- Spectral and biorthogonality specification of `(errataLam, errataRightEig, errataLeftEig)`. -/
theorem errataEigen_spec :
    errataLam 0 ≠ errataLam 1 ∧
      (∀ i : Fin 2, (ofRealMat errataRedSys.A) *ᵥ errataRightEig i =
        errataLam i • errataRightEig i) ∧
      (∀ i : Fin 2, Matrix.vecMul (star (errataLeftEig i)) (ofRealMat errataRedSys.A) =
        errataLam i • star (errataLeftEig i)) ∧
      (Matrix.of fun i j ↦ errataLeftEig i j)ᴴ *
        (Matrix.of fun i j ↦ errataRightEig j i) = 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · norm_num
  · intro i
    ext j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · intro i
    ext j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two]

private lemma errataRedSys_C_mul :
    errataRedSys.Cᵀ * errataRedSys.C = Matrix.of (fun _ _ : Fin 2 ↦ (1 : ℝ)) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]

private lemma errataRedSys_B_mul :
    errataRedSys.B * errataRedSys.Bᵀ = Matrix.of (fun _ _ : Fin 2 ↦ (1 : ℝ)) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]

private lemma diag_mul_ones2_mul_diag (d : Fin 2 → ℝ) (i j : Fin 2) :
    (Matrix.diagonal d * Matrix.of (fun _ _ : Fin 2 ↦ (1 : ℝ)) * Matrix.diagonal d) i j =
      d i * d j := by
  simp [Matrix.mul_apply, Matrix.diagonal_apply]

private lemma observabilityGramianTau_errataRedSys_entry (i j : Fin 2) :
    observabilityGramianTau errataRedSys 1 i j =
      ∫ t in (0 : ℝ)..1, Real.exp ((![-1, -2] i + ![-1, -2] j) * t) := by
  rw [observabilityGramianTau_def, Matrix.continuousControllabilityGramian_apply]
  simp only [Matrix.transpose_transpose]
  rw [errataRedSys_C_mul, errataRedSys_A, Matrix.diagonal_transpose]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  simp_rw [exp_smul_diagonal]
  rw [diag_mul_ones2_mul_diag, ← Real.exp_add]
  ring_nf

private lemma crossObservabilityGramianTau_errata_01 :
    crossObservabilityGramianTau errataFullSys errataRedSys 1 0 1 =
      -(1 - Real.exp (-3)) / 3 := by
  rw [crossObservabilityGramianTau_def, Matrix.neg_apply]
  let _ : ENormedAddMonoid (Matrix (Fin 1) (Fin 2) ℝ) := NormedAddGroup.toENormedAddMonoid
  have hcont : Continuous fun t : ℝ ↦
      NormedSpace.exp (t • errataFullSys.Aᵀ) * (errataFullSys.Cᵀ * errataRedSys.C) *
        NormedSpace.exp (t • errataRedSys.A) := by
    let : NormedAlgebra ℚ (Matrix (Fin 1) (Fin 1) ℝ) := .restrictScalars ℚ ℝ _
    let : NormedAlgebra ℚ (Matrix (Fin 2) (Fin 2) ℝ) := .restrictScalars ℚ ℝ _
    exact ((NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const)).matrix_mul
      continuous_const).matrix_mul
      (NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const))
  have hcomm := (entryMatCLM (Fin 1) (Fin 2) 0 1).intervalIntegral_comp_comm
    (hcont.intervalIntegrable (μ := volume) 0 1)
  have h1 : (∫ t in (0 : ℝ)..1,
      NormedSpace.exp (t • errataFullSys.Aᵀ) * (errataFullSys.Cᵀ * errataRedSys.C) *
        NormedSpace.exp (t • errataRedSys.A)) 0 1 =
      ∫ t in (0 : ℝ)..1, entryMatCLM (Fin 1) (Fin 2) 0 1
        (NormedSpace.exp (t • errataFullSys.Aᵀ) * (errataFullSys.Cᵀ * errataRedSys.C) *
          NormedSpace.exp (t • errataRedSys.A)) :=
    hcomm.symm
  rw [h1]
  have heq : (fun t : ℝ ↦ entryMatCLM (Fin 1) (Fin 2) 0 1
      (NormedSpace.exp (t • errataFullSys.Aᵀ) * (errataFullSys.Cᵀ * errataRedSys.C) *
        NormedSpace.exp (t • errataRedSys.A))) = fun t : ℝ ↦ Real.exp ((-3) * t) := by
    funext t
    change (NormedSpace.exp (t • errataFullSys.Aᵀ) * (errataFullSys.Cᵀ * errataRedSys.C) *
      NormedSpace.exp (t • errataRedSys.A)) 0 1 = _
    have hneg1 : (-1 : Matrix (Fin 1) (Fin 1) ℝ) =
        Matrix.diagonal fun _ : Fin 1 ↦ (-1 : ℝ) := by
      ext i j; fin_cases i; fin_cases j; simp
    rw [errataFullSys_A, errataFullSys_C, errataRedSys_A, errataRedSys_C, Matrix.transpose_neg,
      Matrix.transpose_one, hneg1, Matrix.one_mul]
    simp_rw [exp_smul_diagonal]
    simp [Matrix.mul_apply, Matrix.diagonal_apply, ← Real.exp_add]
    ring_nf
  rw [heq, integral_exp_mul_real (by norm_num : (-3 : ℝ) ≠ 0) 0 1]
  simp only [mul_one, mul_zero, Real.exp_zero]
  ring

private lemma gradCostB_errata_10 :
    gradCostB errataFullSys errataRedSys 1 1 0 = (1 - Real.exp (-4)) / 2 := by
  have hQ10 : observabilityGramianTau errataRedSys 1 1 0 = (1 - Real.exp (-3)) / 3 := by
    rw [observabilityGramianTau_errataRedSys_entry 1 0]
    have hcongr : (fun t : ℝ ↦ Real.exp ((![(-1 : ℝ), -2] 1 + ![-1, -2] 0) * t)) =
        fun t : ℝ ↦ Real.exp ((-3 : ℝ) * t) := funext fun t ↦ by norm_num
    rw [hcongr, integral_exp_mul_real (by norm_num : (-3 : ℝ) ≠ 0) 0 1]
    simp only [mul_one, mul_zero, Real.exp_zero]
    ring
  have hQ11 : observabilityGramianTau errataRedSys 1 1 1 = (1 - Real.exp (-4)) / 4 := by
    rw [observabilityGramianTau_errataRedSys_entry 1 1]
    have hcongr : (fun t : ℝ ↦ Real.exp ((![(-1 : ℝ), -2] 1 + ![-1, -2] 1) * t)) =
        fun t : ℝ ↦ Real.exp ((-4 : ℝ) * t) := funext fun t ↦ by norm_num
    rw [hcongr, integral_exp_mul_real (by norm_num : (-4 : ℝ) ≠ 0) 0 1]
    simp only [mul_one, mul_zero, Real.exp_zero]
    ring
  rw [gradCostB_def]
  simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, Matrix.mul_apply,
    Matrix.transpose_apply, Fin.sum_univ_two, Fin.sum_univ_one]
  rw [errataRedSys_B, errataFullSys_B]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.one_apply_eq,
    mul_one, hQ10, hQ11, crossObservabilityGramianTau_errata_01]
  ring

private lemma controllabilityGramianTau_errataRedSys_entry (i j : Fin 2) :
    controllabilityGramianTau errataRedSys 1 i j =
      ∫ t in (0 : ℝ)..1, Real.exp ((![-1, -2] i + ![-1, -2] j) * t) := by
  rw [controllabilityGramianTau_def, Matrix.continuousControllabilityGramian_apply,
    errataRedSys_B_mul, errataRedSys_A, Matrix.diagonal_transpose]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  simp_rw [exp_smul_diagonal]
  rw [diag_mul_ones2_mul_diag, ← Real.exp_add]
  ring_nf

private lemma crossControllabilityGramianTau_errata_00 :
    crossControllabilityGramianTau errataFullSys errataRedSys 1 0 0 =
      (1 - Real.exp (-2)) / 2 := by
  rw [crossControllabilityGramianTau_def]
  let _ : ENormedAddMonoid (Matrix (Fin 1) (Fin 2) ℝ) := NormedAddGroup.toENormedAddMonoid
  have hcont : Continuous fun t : ℝ ↦
      NormedSpace.exp (t • errataFullSys.A) * (errataFullSys.B * errataRedSys.Bᵀ) *
        NormedSpace.exp (t • errataRedSys.Aᵀ) := by
    let : NormedAlgebra ℚ (Matrix (Fin 1) (Fin 1) ℝ) := .restrictScalars ℚ ℝ _
    let : NormedAlgebra ℚ (Matrix (Fin 2) (Fin 2) ℝ) := .restrictScalars ℚ ℝ _
    exact ((NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const)).matrix_mul
      continuous_const).matrix_mul
      (NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const))
  have hcomm := (entryMatCLM (Fin 1) (Fin 2) 0 0).intervalIntegral_comp_comm
    (hcont.intervalIntegrable (μ := volume) 0 1)
  have h1 : (∫ t in (0 : ℝ)..1,
      NormedSpace.exp (t • errataFullSys.A) * (errataFullSys.B * errataRedSys.Bᵀ) *
        NormedSpace.exp (t • errataRedSys.Aᵀ)) 0 0 =
      ∫ t in (0 : ℝ)..1, entryMatCLM (Fin 1) (Fin 2) 0 0
        (NormedSpace.exp (t • errataFullSys.A) * (errataFullSys.B * errataRedSys.Bᵀ) *
          NormedSpace.exp (t • errataRedSys.Aᵀ)) :=
    hcomm.symm
  rw [h1]
  have heq : (fun t : ℝ ↦ entryMatCLM (Fin 1) (Fin 2) 0 0
      (NormedSpace.exp (t • errataFullSys.A) * (errataFullSys.B * errataRedSys.Bᵀ) *
        NormedSpace.exp (t • errataRedSys.Aᵀ))) = fun t : ℝ ↦ Real.exp ((-2) * t) := by
    funext t
    change (NormedSpace.exp (t • errataFullSys.A) * (errataFullSys.B * errataRedSys.Bᵀ) *
      NormedSpace.exp (t • errataRedSys.Aᵀ)) 0 0 = _
    have hneg1 : (-1 : Matrix (Fin 1) (Fin 1) ℝ) =
        Matrix.diagonal fun _ : Fin 1 ↦ (-1 : ℝ) := by
      ext i j; fin_cases i; fin_cases j; simp
    rw [errataFullSys_A, errataFullSys_B, errataRedSys_A, errataRedSys_B,
      Matrix.diagonal_transpose, hneg1, Matrix.one_mul]
    simp_rw [exp_smul_diagonal]
    simp [Matrix.mul_apply, Matrix.diagonal_apply, ← Real.exp_add]
    ring_nf
  rw [heq, integral_exp_mul_real (by norm_num : (-2 : ℝ) ≠ 0) 0 1]
  simp only [mul_one, mul_zero, Real.exp_zero]
  ring

private lemma gradCostC_errata_00 :
    gradCostC errataFullSys errataRedSys 1 0 0 = 2 * ((1 - Real.exp (-3)) / 3) := by
  have hP00 : controllabilityGramianTau errataRedSys 1 0 0 = (1 - Real.exp (-2)) / 2 := by
    rw [controllabilityGramianTau_errataRedSys_entry 0 0]
    have hcongr : (fun t : ℝ ↦ Real.exp ((![(-1 : ℝ), -2] 0 + ![-1, -2] 0) * t)) =
        fun t : ℝ ↦ Real.exp ((-2 : ℝ) * t) := funext fun t ↦ by norm_num
    rw [hcongr, integral_exp_mul_real (by norm_num : (-2 : ℝ) ≠ 0) 0 1]
    simp only [mul_one, mul_zero, Real.exp_zero]
    ring
  have hP10 : controllabilityGramianTau errataRedSys 1 1 0 = (1 - Real.exp (-3)) / 3 := by
    rw [controllabilityGramianTau_errataRedSys_entry 1 0]
    have hcongr : (fun t : ℝ ↦ Real.exp ((![(-1 : ℝ), -2] 1 + ![-1, -2] 0) * t)) =
        fun t : ℝ ↦ Real.exp ((-3 : ℝ) * t) := funext fun t ↦ by norm_num
    rw [hcongr, integral_exp_mul_real (by norm_num : (-3 : ℝ) ≠ 0) 0 1]
    simp only [mul_one, mul_zero, Real.exp_zero]
    ring
  rw [gradCostC_def]
  simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, Matrix.mul_apply,
    Fin.sum_univ_two, Fin.sum_univ_one]
  rw [errataRedSys_C, errataFullSys_C]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.one_apply_eq,
    one_mul, hP00, hP10, crossControllabilityGramianTau_errata_00]
  ring

/-- Counterexample refuting eq. `\ref{OverParametrizationError}` of Appendix Theorem 2 in
`arXiv:2201.00662v1`: by `gradCost_commutator_gauge_of_isHurwitzStable`, the left-hand side equals
the negative of the right-hand side, while for `(errataFullSys, errataRedSys)` at `τ = 1`,
`i = 0`, `j = 1`, the right-hand side equals `(1 - exp (-4)) / 4 - (1 - exp (-3)) / 3 ≠ 0`. -/
theorem overParametrizationError_counterexample :
    let GA := gradCostA errataFullSys errataRedSys 1
      (lyapunovGramian errataRedSys.A errataRedSys.B)
      (sylvesterCrossGramian errataFullSys.A errataRedSys.A errataFullSys.B errataRedSys.B)
    let GB := gradCostB errataFullSys errataRedSys 1
    let GC := gradCostC errataFullSys errataRedSys 1
    let b₀ := Matrix.vecMul (star (errataLeftEig 0)) (ofRealMat errataRedSys.B)
    let c₁ := (ofRealMat errataRedSys.C) *ᵥ errataRightEig 1
    (1 / 2 : ℂ) *
        ((Matrix.vecMul (star (errataLeftEig 0)) (ofRealMat GAᵀ)) ⬝ᵥ errataRightEig 1) ≠
      (1 / (2 * (errataLam 0 - errataLam 1))) *
        ((b₀ ⬝ᵥ ((ofRealMat GBᵀ) *ᵥ errataRightEig 1)) -
          ((Matrix.vecMul (star (errataLeftEig 0)) (ofRealMat GCᵀ)) ⬝ᵥ c₁)) := by
  dsimp only
  set GA := gradCostA errataFullSys errataRedSys 1
    (lyapunovGramian errataRedSys.A errataRedSys.B)
    (sylvesterCrossGramian errataFullSys.A errataRedSys.A errataFullSys.B errataRedSys.B)
  set GB := gradCostB errataFullSys errataRedSys 1
  set GC := gradCostC errataFullSys errataRedSys 1
  have hGB : GB 1 0 = (1 - Real.exp (-4)) / 2 := gradCostB_errata_10
  have hGC : GC 0 0 = 2 * ((1 - Real.exp (-3)) / 3) := gradCostC_errata_00
  have hgauge := gradCost_commutator_gauge_of_isHurwitzStable
    isHurwitzStable_errataFullSys isHurwitzStable_errataRedSys 1
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 1) hgauge
  have hGA01 : GAᵀ 0 1 = -(GB 1 0 - GC 0 0) := by
    change (errataRedSys.A * GAᵀ - GAᵀ * errataRedSys.A +
      errataRedSys.B * GBᵀ - GCᵀ * errataRedSys.C) 0 1 = 0 at h01
    rw [errataRedSys_A, errataRedSys_B, errataRedSys_C] at h01
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.diagonal_apply,
      Matrix.transpose_apply, Matrix.of_apply, Fin.sum_univ_two, Fin.sum_univ_one] at h01
    norm_num at h01
    change GA 1 0 = -(GB 1 0 - GC 0 0)
    linarith
  set rhsReal : ℝ := (1 - Real.exp (-4)) / 4 - (1 - Real.exp (-3)) / 3
  have hlhs :
      (1 / 2 : ℂ) * ((Matrix.vecMul (star (errataLeftEig 0)) (ofRealMat GAᵀ)) ⬝ᵥ
        errataRightEig 1) = (-rhsReal : ℂ) := by
    have hdot : (Matrix.vecMul (star (errataLeftEig 0)) (ofRealMat GAᵀ)) ⬝ᵥ
        errataRightEig 1 = (GAᵀ 0 1 : ℂ) := by
      simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two]
    rw [hdot, hGA01, hGB, hGC]
    push_cast [rhsReal]
    ring
  have hrhs :
      (1 / (2 * (errataLam 0 - errataLam 1))) *
        (((Matrix.vecMul (star (errataLeftEig 0)) (ofRealMat errataRedSys.B)) ⬝ᵥ
            ((ofRealMat GBᵀ) *ᵥ errataRightEig 1)) -
          ((Matrix.vecMul (star (errataLeftEig 0)) (ofRealMat GCᵀ)) ⬝ᵥ
            ((ofRealMat errataRedSys.C) *ᵥ errataRightEig 1))) = (rhsReal : ℂ) := by
    have hlam : errataLam 0 - errataLam 1 = 1 := by norm_num
    have hb : (Matrix.vecMul (star (errataLeftEig 0)) (ofRealMat errataRedSys.B)) ⬝ᵥ
        ((ofRealMat GBᵀ) *ᵥ errataRightEig 1) = (GB 1 0 : ℂ) := by
      simp [Matrix.vecMul, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hc : (Matrix.vecMul (star (errataLeftEig 0)) (ofRealMat GCᵀ)) ⬝ᵥ
        ((ofRealMat errataRedSys.C) *ᵥ errataRightEig 1) = (GC 0 0 : ℂ) := by
      simp [Matrix.vecMul, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [hlam, hb, hc, hGB, hGC]
    push_cast [rhsReal]
    ring
  rw [hlhs, hrhs]
  intro heq
  have hreal : -rhsReal = rhsReal := Complex.ofReal_injective (by simpa using heq)
  have hexp1 : (2 : ℝ) < Real.exp 1 := by
    linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
  have hexp_inv : (Real.exp 1)⁻¹ < 1 / 2 := by
    rw [inv_eq_one_div]
    exact one_div_lt_one_div_of_lt (by norm_num) hexp1
  have hexp_neg3 : Real.exp (-3) < 1 / 8 := by
    have h3 : Real.exp (-3) = (Real.exp 1)⁻¹ ^ 3 := by
      rw [← Real.exp_neg, ← Real.exp_nat_mul]
      norm_num
    rw [h3]
    calc (Real.exp 1)⁻¹ ^ 3
        < (1 / 2 : ℝ) ^ 3 :=
          pow_lt_pow_left₀ hexp_inv (inv_nonneg.mpr (Real.exp_pos 1).le) (by norm_num)
      _ = 1 / 8 := by norm_num
  have hexp_neg4 : 0 < Real.exp (-4) := Real.exp_pos (-4)
  have hr_neg : rhsReal < 0 := by
    dsimp [rhsReal]
    linarith
  linarith

/-- Joint instantiation of all four Appendix Theorem 2 identities and the
stationarity-interpolation equivalence on the Hurwitz-stable realizations
`(errataFullSys, errataRedSys)`. -/
theorem errataTheorem2_witness :
    let Pr := lyapunovGramian errataRedSys.A errataRedSys.B
    let X := sylvesterCrossGramian errataFullSys.A errataRedSys.A
      errataFullSys.B errataRedSys.B
    let GA := gradCostA errataFullSys errataRedSys 1 Pr X
    let GB := gradCostB errataFullSys errataRedSys 1
    let GC := gradCostC errataFullSys errataRedSys 1
    (∀ i : Fin 2,
      (1 / 2 : ℂ) • ((ofRealMat GB)ᵀ *ᵥ errataRightEig i) =
        ((timeLimitedTransferFun errataRedSys 1 (-star (errataLam i)))ᴴ -
          (timeLimitedTransferFun errataFullSys 1 (-star (errataLam i)))ᴴ) *ᵥ
          ((ofRealMat errataRedSys.C) *ᵥ errataRightEig i)) ∧
    (∀ i : Fin 2,
      (1 / 2 : ℂ) • Matrix.vecMul (star (errataLeftEig i)) (ofRealMat GCᵀ) =
        Matrix.vecMul (Matrix.vecMul (star (errataLeftEig i)) (ofRealMat errataRedSys.B))
          ((timeLimitedTransferFun errataRedSys 1 (-star (errataLam i)))ᴴ -
            (timeLimitedTransferFun errataFullSys 1 (-star (errataLam i)))ᴴ)) ∧
    (∀ i : Fin 2,
      (1 / 2 : ℂ) *
          ((Matrix.vecMul (star (errataLeftEig i)) (ofRealMat GAᵀ)) ⬝ᵥ errataRightEig i) =
        (Matrix.vecMul (star (errataLeftEig i)) (ofRealMat errataRedSys.B)) ⬝ᵥ
          (((deriv (timeLimitedTransferFun errataFullSys 1) (-star (errataLam i)))ᴴ -
            (deriv (timeLimitedTransferFun errataRedSys 1) (-star (errataLam i)))ᴴ) *ᵥ
            ((ofRealMat errataRedSys.C) *ᵥ errataRightEig i))) ∧
    (∀ {i j : Fin 2}, i ≠ j →
      (1 / 2 : ℂ) *
          ((Matrix.vecMul (star (errataLeftEig i)) (ofRealMat GAᵀ)) ⬝ᵥ errataRightEig j) =
        -(1 / (2 * (errataLam i - errataLam j))) *
          (((Matrix.vecMul (star (errataLeftEig i)) (ofRealMat errataRedSys.B)) ⬝ᵥ
              ((ofRealMat GBᵀ) *ᵥ errataRightEig j)) -
            ((Matrix.vecMul (star (errataLeftEig i)) (ofRealMat GCᵀ)) ⬝ᵥ
              ((ofRealMat errataRedSys.C) *ᵥ errataRightEig j)))) ∧
    ((GA = 0 ∧ GB = 0 ∧ GC = 0) ↔
      ((∀ i : Fin 2,
          (timeLimitedTransferFun errataFullSys 1 (-star (errataLam i)))ᴴ *ᵥ
              (ofRealMat errataRedSys.C *ᵥ errataRightEig i) =
            (timeLimitedTransferFun errataRedSys 1 (-star (errataLam i)))ᴴ *ᵥ
              (ofRealMat errataRedSys.C *ᵥ errataRightEig i)) ∧
        (∀ i : Fin 2,
          Matrix.vecMul (Matrix.vecMul (star (errataLeftEig i)) (ofRealMat errataRedSys.B))
              (timeLimitedTransferFun errataFullSys 1 (-star (errataLam i)))ᴴ =
            Matrix.vecMul (Matrix.vecMul (star (errataLeftEig i)) (ofRealMat errataRedSys.B))
              (timeLimitedTransferFun errataRedSys 1 (-star (errataLam i)))ᴴ) ∧
        (∀ i : Fin 2,
          (Matrix.vecMul (star (errataLeftEig i)) (ofRealMat errataRedSys.B)) ⬝ᵥ
              ((deriv (timeLimitedTransferFun errataFullSys 1) (-star (errataLam i)))ᴴ *ᵥ
                (ofRealMat errataRedSys.C *ᵥ errataRightEig i)) =
            (Matrix.vecMul (star (errataLeftEig i)) (ofRealMat errataRedSys.B)) ⬝ᵥ
              ((deriv (timeLimitedTransferFun errataRedSys 1) (-star (errataLam i)))ᴴ *ᵥ
                (ofRealMat errataRedSys.C *ᵥ errataRightEig i))))) := by
  have hRightNe : ∀ i : Fin 2, errataRightEig i ≠ 0 := fun i h0 ↦ by
    have hi := congrFun h0 i
    rw [errataRightEig_apply, Pi.single_eq_same, Pi.zero_apply] at hi
    exact one_ne_zero hi
  have hLeftNe : ∀ i : Fin 2, errataLeftEig i ≠ 0 := fun i h0 ↦ by
    have hi := congrFun h0 i
    rw [errataLeftEig_apply, Pi.single_eq_same, Pi.zero_apply] at hi
    exact one_ne_zero hi
  have hvw :
      (Matrix.of fun i j ↦ errataLeftEig j i)ᴴ *
        (Matrix.of fun i j ↦ errataRightEig j i) = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hpair : Pairwise fun i j : Fin 2 ↦ errataLam i ≠ errataLam j := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  refine ⟨fun i ↦ rightTangentialError_of_isHurwitzStable isHurwitzStable_errataFullSys
      isHurwitzStable_errataRedSys 1 (hRightNe i) (errataEigen_spec.2.1 i),
    fun i ↦ leftTangentialError_of_isHurwitzStable isHurwitzStable_errataFullSys
      isHurwitzStable_errataRedSys 1 (hLeftNe i) (errataEigen_spec.2.2.1 i),
    fun i ↦ biTangentialError_of_isHurwitzStable isHurwitzStable_errataFullSys
      isHurwitzStable_errataRedSys 1 (hLeftNe i) (hRightNe i)
      (errataEigen_spec.2.2.1 i) (errataEigen_spec.2.1 i),
    fun hij ↦ overParametrizationError_of_isHurwitzStable isHurwitzStable_errataFullSys
      isHurwitzStable_errataRedSys 1 (errataEigen_spec.2.2.1 _) (errataEigen_spec.2.1 _)
      (hpair hij),
    gradCost_eq_zero_iff_tangentialInterpolation_of_isHurwitzStable isHurwitzStable_errataFullSys
      isHurwitzStable_errataRedSys 1 errataRightEig errataLeftEig errataLam
      errataEigen_spec.2.1 errataEigen_spec.2.2.1 hvw hpair⟩

end AppendixCounterexample

end Papers.arxiv_2201_00662
