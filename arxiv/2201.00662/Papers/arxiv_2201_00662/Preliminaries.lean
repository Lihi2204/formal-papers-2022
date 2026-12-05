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

public import Papers.arxiv_2201_00662.Defs

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Matrix.Exponential.Block
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Time-Limited Gramians, Differential Lyapunov Equations, and Output Bounds

This module establishes the foundational properties of finite-time LTI realizations `(A, B, C)`
over `[0, τ]`:

1. **State-space ODE verification**: `stateTrajectory` satisfies `x(0) = 0` and
   `\dot{x}(t) = A x(t) + B u(t)` for continuous inputs `u`, and `outputTrajectory` is the
   convolution with `impulseResponse`.
2. **Time-limited Gramians and differential Lyapunov equations**: symmetry, positive
   semidefiniteness for `0 ≤ τ`, and the differential Lyapunov identities
   `A P_τ + P_τ Aᵀ + B Bᵀ - exp(τ A) B Bᵀ exp(τ Aᵀ) = 0` and
   `Aᵀ Q_τ + Q_τ A + Cᵀ C - exp(τ Aᵀ) Cᵀ C exp(τ A) = 0`.
3. **Norm-Gramian trace identities and cross-Gramian pairing**:
   `‖G‖_{H_{2,τ}}^2 = Tr(C P_τ Cᵀ) = Tr(Bᵀ Q_τ B)` and the general cross-Gramian trace pairing
   for two realizations sharing input and output dimensions.
4. **Finite-horizon output bound**: for any continuous input `u` with `‖u‖_{L_2^τ} ≤ 1`,
   `‖y - y_r‖_{L_∞^τ} ≤ ‖G - G_r‖_{H_{2,τ}}`.

## Main declarations

- `Papers.arxiv_2201_00662.hasDerivAt_stateTrajectory`,
  `Papers.arxiv_2201_00662.outputTrajectory_eq_integral`,
  `Papers.arxiv_2201_00662.outputTrajectory_errorRealization`.
- `Papers.arxiv_2201_00662.isSymm_controllabilityGramianTau`,
  `Papers.arxiv_2201_00662.isSymm_observabilityGramianTau`,
  `Papers.arxiv_2201_00662.posSemidef_controllabilityGramianTau`,
  `Papers.arxiv_2201_00662.posSemidef_observabilityGramianTau`,
  `Papers.arxiv_2201_00662.lyapunov_eq_controllabilityGramianTau`,
  `Papers.arxiv_2201_00662.lyapunov_eq_observabilityGramianTau`.
- `Papers.arxiv_2201_00662.integral_trace_impulseResponse_transpose_mul_eq_controllability`,
  `Papers.arxiv_2201_00662.integral_trace_impulseResponse_transpose_mul_eq_observability`,
  `Papers.arxiv_2201_00662.h2TauNormSq_eq_trace_controllability`,
  `Papers.arxiv_2201_00662.h2TauNormSq_eq_trace_observability`,
  `Papers.arxiv_2201_00662.h2TauNorm_sq_eq_trace_controllability`,
  `Papers.arxiv_2201_00662.h2TauNorm_sq_eq_trace_observability`.
- `Papers.arxiv_2201_00662.lInftyTauNorm_outputTrajectory_le_h2TauNorm`,
  `Papers.arxiv_2201_00662.lInftyTauNorm_outputTrajectory_sub_le`.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped Matrix Matrix.Norms.Operator

namespace Papers.arxiv_2201_00662

/-! ### 1. Continuous Linear Maps and ODE Trajectories -/

section Trajectories

private def traceCLM (m : Type*) [Fintype m] : Matrix m m ℝ →L[ℝ] ℝ :=
  (Matrix.traceLinearMap m ℝ ℝ).toContinuousLinearMap

private def mulLeftRightCLM {a b c d : Type*} [Fintype b] [Fintype c]
    (L : Matrix a b ℝ) (R : Matrix c d ℝ) : Matrix b c ℝ →L[ℝ] Matrix a d ℝ where
  toFun M := L * M * R
  map_add' M N := by rw [Matrix.mul_add, Matrix.add_mul]
  map_smul' r M := by rw [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]
  cont := (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const

private def mulVecCLM {a b : Type*} [Fintype b] (M : Matrix a b ℝ) :
    (b → ℝ) →L[ℝ] (a → ℝ) where
  toFun v := M *ᵥ v
  map_add' := Matrix.mulVec_add M
  map_smul' := Matrix.mulVec_smul M
  cont := continuous_const.matrix_mulVec continuous_id

private def mulVecBilinearCLM (n : Type*) [Fintype n] :
    Matrix n n ℝ →L[ℝ] ((n → ℝ) →L[ℝ] (n → ℝ)) where
  toFun M := mulVecCLM M
  map_add' M N := by ext v i; simp [mulVecCLM, Matrix.add_mulVec]
  map_smul' c M := by ext v i; simp [mulVecCLM, Matrix.smul_mulVec]
  cont := continuous_clm_apply.mpr fun v ↦ by
    simpa [mulVecCLM] using (continuous_id.matrix_mulVec continuous_const)

private lemma continuous_exp_smul_mat {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) : Continuous fun t : ℝ ↦ NormedSpace.exp (t • A) := by
  let : NormedAlgebra ℚ (Matrix n n ℝ) := .restrictScalars ℚ ℝ _
  exact NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const)

private lemma exp_sub_smul_eq {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (t s : ℝ) :
    NormedSpace.exp ((t - s) • A) = NormedSpace.exp (t • A) * NormedSpace.exp ((-s) • A) := by
  rw [sub_eq_add_neg, add_smul]
  exact Matrix.exp_add_of_commute _ _ (((Commute.refl A).smul_left t).smul_right (-s))

private lemma stateTrajectory_ofLp_eq {n m p : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    (sys : LtiRealization n m p) {u : ℝ → EuclideanSpace ℝ m} (hu : Continuous u) (t : ℝ) :
    (stateTrajectory sys u t).ofLp =
      NormedSpace.exp (t • sys.A) *ᵥ
        ∫ s in (0 : ℝ)..t, NormedSpace.exp ((-s) • sys.A) *ᵥ (sys.B *ᵥ (u s).ofLp) := by
  rw [stateTrajectory_def]
  have hu_ofLp : Continuous fun s ↦ (u s).ofLp :=
    (EuclideanSpace.equiv m ℝ).continuous.comp hu
  have hexp_neg : Continuous fun s : ℝ ↦ NormedSpace.exp ((-s) • sys.A) :=
    (continuous_exp_smul_mat (-sys.A)).congr fun s ↦ by rw [smul_neg, neg_smul]
  have hint : IntervalIntegrable
      (fun s ↦ NormedSpace.exp ((-s) • sys.A) *ᵥ (sys.B *ᵥ (u s).ofLp)) volume 0 t :=
    (hexp_neg.matrix_mulVec (continuous_const.matrix_mulVec hu_ofLp)).intervalIntegrable 0 t
  have hcomm := (mulVecCLM (NormedSpace.exp (t • sys.A))).intervalIntegral_comp_comm hint
  change _ = mulVecCLM (NormedSpace.exp (t • sys.A)) _
  rw [← hcomm]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  change _ = NormedSpace.exp (t • sys.A) *ᵥ
    (NormedSpace.exp ((-s) • sys.A) *ᵥ (sys.B *ᵥ (u s).ofLp))
  rw [exp_sub_smul_eq, ← Matrix.mulVec_mulVec]

/-- For a continuous input `u`, `stateTrajectory sys u` solves `\dot{x}(t) = A x(t) + B u(t)`. -/
theorem hasDerivAt_stateTrajectory {n m p : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    (sys : LtiRealization n m p) {u : ℝ → EuclideanSpace ℝ m} (hu : Continuous u) (t : ℝ) :
    HasDerivAt (stateTrajectory sys u)
      ((EuclideanSpace.equiv n ℝ).symm
        (sys.A *ᵥ (stateTrajectory sys u t).ofLp + sys.B *ᵥ (u t).ofLp)) t := by
  let g : ℝ → n → ℝ :=
    fun r ↦ ∫ s in (0 : ℝ)..r, NormedSpace.exp ((-s) • sys.A) *ᵥ (sys.B *ᵥ (u s).ofLp)
  have hu_ofLp : Continuous fun s ↦ (u s).ofLp :=
    (EuclideanSpace.equiv m ℝ).continuous.comp hu
  have hexp_neg : Continuous fun s : ℝ ↦ NormedSpace.exp ((-s) • sys.A) :=
    (continuous_exp_smul_mat (-sys.A)).congr fun s ↦ by rw [smul_neg, neg_smul]
  have hg_cont : Continuous fun s ↦ NormedSpace.exp ((-s) • sys.A) *ᵥ (sys.B *ᵥ (u s).ofLp) :=
    hexp_neg.matrix_mulVec (continuous_const.matrix_mulVec hu_ofLp)
  have hg_deriv : HasDerivAt g (NormedSpace.exp ((-t) • sys.A) *ᵥ (sys.B *ᵥ (u t).ofLp)) t :=
    intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable 0 t)
      hg_cont.aestronglyMeasurable.stronglyMeasurableAtFilter hg_cont.continuousAt
  have hM_deriv : HasDerivAt (fun r : ℝ ↦ NormedSpace.exp (r • sys.A))
      (sys.A * NormedSpace.exp (t • sys.A)) t := by
    let : NormedAlgebra ℚ (Matrix n n ℝ) := .restrictScalars ℚ ℝ _
    exact hasDerivAt_exp_smul_const' sys.A t
  have hprod : HasDerivAt (fun r : ℝ ↦ mulVecBilinearCLM n (NormedSpace.exp (r • sys.A)) (g r))
      (mulVecBilinearCLM n (sys.A * NormedSpace.exp (t • sys.A)) (g t) +
        mulVecBilinearCLM n (NormedSpace.exp (t • sys.A))
          (NormedSpace.exp ((-t) • sys.A) *ᵥ (sys.B *ᵥ (u t).ofLp))) t :=
    ((mulVecBilinearCLM n).hasFDerivAt.comp_hasDerivAt t hM_deriv).clm_apply hg_deriv
  have heq : (fun r ↦ (stateTrajectory sys u r).ofLp) =
      fun r ↦ mulVecBilinearCLM n (NormedSpace.exp (r • sys.A)) (g r) := by
    funext r
    exact stateTrajectory_ofLp_eq sys hu r
  have hg_eq : NormedSpace.exp (t • sys.A) *ᵥ g t = (stateTrajectory sys u t).ofLp :=
    (stateTrajectory_ofLp_eq sys hu t).symm
  have hderiv_val : mulVecBilinearCLM n (sys.A * NormedSpace.exp (t • sys.A)) (g t) +
      mulVecBilinearCLM n (NormedSpace.exp (t • sys.A))
        (NormedSpace.exp ((-t) • sys.A) *ᵥ (sys.B *ᵥ (u t).ofLp)) =
      sys.A *ᵥ (stateTrajectory sys u t).ofLp + sys.B *ᵥ (u t).ofLp := by
    change (sys.A * NormedSpace.exp (t • sys.A)) *ᵥ g t +
      NormedSpace.exp (t • sys.A) *ᵥ (NormedSpace.exp ((-t) • sys.A) *ᵥ (sys.B *ᵥ (u t).ofLp)) = _
    have h1 : (sys.A * NormedSpace.exp (t • sys.A)) *ᵥ g t =
        sys.A *ᵥ (stateTrajectory sys u t).ofLp := by
      rw [← Matrix.mulVec_mulVec, hg_eq]
    have h2 : NormedSpace.exp (t • sys.A) *ᵥ
        (NormedSpace.exp ((-t) • sys.A) *ᵥ (sys.B *ᵥ (u t).ofLp)) = sys.B *ᵥ (u t).ofLp := by
      rw [Matrix.mulVec_mulVec, ← exp_sub_smul_eq, sub_self, zero_smul, NormedSpace.exp_zero,
        Matrix.one_mulVec]
    rw [h1, h2]
  rw [hderiv_val] at hprod
  have hofLp : HasDerivAt (fun r ↦ (stateTrajectory sys u r).ofLp)
      (sys.A *ᵥ (stateTrajectory sys u t).ofLp + sys.B *ᵥ (u t).ofLp) t :=
    hprod.congr_of_eventuallyEq (Filter.Eventually.of_forall fun r ↦ congrFun heq r)
  let eSymm : (n → ℝ) →L[ℝ] EuclideanSpace ℝ n :=
    (EuclideanSpace.equiv n ℝ).symm.toContinuousLinearEquiv.toContinuousLinearMap
  exact eSymm.hasFDerivAt.comp_hasDerivAt t hofLp

/-- Convolution formula `y(t) = ∫ s in 0..t, impulseResponse sys (t - s) *ᵥ u(s)` for the forced
output trajectory. -/
theorem outputTrajectory_eq_integral {n m p : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [Fintype p]
    (sys : LtiRealization n m p) {u : ℝ → EuclideanSpace ℝ m} (hu : Continuous u) (t : ℝ) :
    (outputTrajectory sys u t).ofLp =
      ∫ s in (0 : ℝ)..t, impulseResponse sys (t - s) *ᵥ (u s).ofLp := by
  rw [outputTrajectory_def, stateTrajectory_def]
  have hu_ofLp : Continuous fun s ↦ (u s).ofLp :=
    (EuclideanSpace.equiv m ℝ).continuous.comp hu
  have hint : IntervalIntegrable
      (fun s ↦ NormedSpace.exp ((t - s) • sys.A) *ᵥ (sys.B *ᵥ (u s).ofLp)) volume 0 t :=
    (((continuous_exp_smul_mat sys.A).comp (continuous_sub_left t)).matrix_mulVec
      (continuous_const.matrix_mulVec hu_ofLp)).intervalIntegrable 0 t
  change (mulVecCLM sys.C)
    (∫ s in (0 : ℝ)..t, NormedSpace.exp ((t - s) • sys.A) *ᵥ (sys.B *ᵥ (u s).ofLp)) = _
  rw [← (mulVecCLM sys.C).intervalIntegral_comp_comm hint]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  change sys.C *ᵥ (NormedSpace.exp ((t - s) • sys.A) *ᵥ (sys.B *ᵥ (u s).ofLp)) =
    impulseResponse sys (t - s) *ᵥ (u s).ofLp
  rw [impulseResponse_def, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]

private def inlProjCLM (n r : Type*) : ((n ⊕ r) → ℝ) →L[ℝ] (n → ℝ) where
  toFun v := v ∘ Sum.inl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := continuous_pi fun i ↦ continuous_apply (Sum.inl i)

private def inrProjCLM (n r : Type*) : ((n ⊕ r) → ℝ) →L[ℝ] (r → ℝ) where
  toFun v := v ∘ Sum.inr
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := continuous_pi fun j ↦ continuous_apply (Sum.inr j)

/-- The output trajectory of `full.errorRealization red` equals `y(t) - y_r(t)`. -/
theorem outputTrajectory_errorRealization {n r m p : Type*}
    [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r] [Fintype m]
    (full : LtiRealization n m p) (red : LtiRealization r m p)
    {u : ℝ → EuclideanSpace ℝ m} (hu : Continuous u) (t : ℝ) :
    outputTrajectory (full.errorRealization red) u t =
      outputTrajectory full u t - outputTrajectory red u t := by
  have hu_ofLp : Continuous fun s ↦ (u s).ofLp :=
    (EuclideanSpace.equiv m ℝ).continuous.comp hu
  have hint_e : IntervalIntegrable
      (fun s ↦ NormedSpace.exp ((t - s) • (full.errorRealization red).A) *ᵥ
        ((full.errorRealization red).B *ᵥ (u s).ofLp)) volume 0 t :=
    (((continuous_exp_smul_mat (full.errorRealization red).A).comp
      (continuous_sub_left t)).matrix_mulVec
      (continuous_const.matrix_mulVec hu_ofLp)).intervalIntegrable 0 t
  have hexp_s : ∀ s : ℝ, NormedSpace.exp ((t - s) • (full.errorRealization red).A) =
      Matrix.fromBlocks (NormedSpace.exp ((t - s) • full.A)) 0 0
        (NormedSpace.exp ((t - s) • red.A)) := fun s ↦ by
    rw [LtiRealization.errorRealization_A]
    simp only [Matrix.fromBlocks_smul, smul_zero, Matrix.exp_fromBlocks_diagonal]
  have hstate_inl : inlProjCLM n r (stateTrajectory (full.errorRealization red) u t).ofLp =
      (stateTrajectory full u t).ofLp := by
    rw [stateTrajectory_def, stateTrajectory_def]
    change inlProjCLM n r (∫ s in (0 : ℝ)..t, _) = _
    rw [← (inlProjCLM n r).intervalIntegral_comp_comm hint_e]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    ext i
    change (NormedSpace.exp ((t - s) • (full.errorRealization red).A) *ᵥ
      ((full.errorRealization red).B *ᵥ (u s).ofLp)) (Sum.inl i) = _
    rw [hexp_s s, LtiRealization.errorRealization_B]
    simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  have hstate_inr : inrProjCLM n r (stateTrajectory (full.errorRealization red) u t).ofLp =
      (stateTrajectory red u t).ofLp := by
    rw [stateTrajectory_def, stateTrajectory_def]
    change inrProjCLM n r (∫ s in (0 : ℝ)..t, _) = _
    rw [← (inrProjCLM n r).intervalIntegral_comp_comm hint_e]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    ext j
    change (NormedSpace.exp ((t - s) • (full.errorRealization red).A) *ᵥ
      ((full.errorRealization red).B *ᵥ (u s).ofLp)) (Sum.inr j) = _
    rw [hexp_s s, LtiRealization.errorRealization_B]
    simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  ext k
  change ((full.errorRealization red).C *ᵥ
    (stateTrajectory (full.errorRealization red) u t).ofLp) k =
    (full.C *ᵥ (stateTrajectory full u t).ofLp) k - (red.C *ᵥ (stateTrajectory red u t).ofLp) k
  rw [LtiRealization.errorRealization_C]
  have hinl_k : ∀ i : n, (stateTrajectory (full.errorRealization red) u t).ofLp (Sum.inl i) =
      (stateTrajectory full u t).ofLp i := fun i ↦ congrFun hstate_inl i
  have hinr_k : ∀ j : r, (stateTrajectory (full.errorRealization red) u t).ofLp (Sum.inr j) =
      (stateTrajectory red u t).ofLp j := fun j ↦ congrFun hstate_inr j
  simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, hinl_k, hinr_k, sub_eq_add_neg]

end Trajectories

/-! ### 2. Time-Limited Gramians and Differential Lyapunov Equations -/

section Gramians

/-- The time-limited controllability Gramian `P_τ` is symmetric. -/
theorem isSymm_controllabilityGramianTau {n m p : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    (sys : LtiRealization n m p) (τ : ℝ) : (controllabilityGramianTau sys τ).IsSymm := by
  rw [controllabilityGramianTau_def]
  exact Matrix.isSymm_continuousControllabilityGramian sys.A sys.B τ

/-- The time-limited observability Gramian `Q_τ` is symmetric. -/
theorem isSymm_observabilityGramianTau {n m p : Type*} [Fintype n] [DecidableEq n] [Fintype p]
    (sys : LtiRealization n m p) (τ : ℝ) : (observabilityGramianTau sys τ).IsSymm := by
  rw [observabilityGramianTau_def]
  exact Matrix.isSymm_continuousControllabilityGramian sys.Aᵀ sys.Cᵀ τ

/-- For `0 ≤ τ`, the time-limited controllability Gramian `P_τ` is positive semidefinite. -/
theorem posSemidef_controllabilityGramianTau {n m p : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] (sys : LtiRealization n m p) {τ : ℝ} (hτ : 0 ≤ τ) :
    (controllabilityGramianTau sys τ).PosSemidef := by
  rw [controllabilityGramianTau_def]
  exact Matrix.posSemidef_continuousControllabilityGramian sys.A sys.B hτ

/-- For `0 ≤ τ`, the time-limited observability Gramian `Q_τ` is positive semidefinite. -/
theorem posSemidef_observabilityGramianTau {n m p : Type*} [Fintype n] [DecidableEq n]
    [Fintype p] (sys : LtiRealization n m p) {τ : ℝ} (hτ : 0 ≤ τ) :
    (observabilityGramianTau sys τ).PosSemidef := by
  rw [observabilityGramianTau_def]
  exact Matrix.posSemidef_continuousControllabilityGramian sys.Aᵀ sys.Cᵀ hτ

/-- Differential Lyapunov equation for the time-limited controllability Gramian:
`A P_τ + P_τ Aᵀ + B Bᵀ - exp (τ A) B Bᵀ exp (τ Aᵀ) = 0`. -/
theorem lyapunov_eq_controllabilityGramianTau {n m p : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] (sys : LtiRealization n m p) (τ : ℝ) :
    sys.A * controllabilityGramianTau sys τ + controllabilityGramianTau sys τ * sys.Aᵀ +
      sys.B * sys.Bᵀ -
      NormedSpace.exp (τ • sys.A) * (sys.B * sys.Bᵀ) * NormedSpace.exp (τ • sys.Aᵀ) = 0 := by
  rw [controllabilityGramianTau_def,
    Matrix.mul_continuousControllabilityGramian_add_mul_transpose sys.A sys.B τ]
  abel

/-- Differential Lyapunov equation for the time-limited observability Gramian:
`Aᵀ Q_τ + Q_τ A + Cᵀ C - exp (τ Aᵀ) Cᵀ C exp (τ A) = 0`. -/
theorem lyapunov_eq_observabilityGramianTau {n m p : Type*} [Fintype n] [DecidableEq n]
    [Fintype p] (sys : LtiRealization n m p) (τ : ℝ) :
    sys.Aᵀ * observabilityGramianTau sys τ + observabilityGramianTau sys τ * sys.A +
      sys.Cᵀ * sys.C -
      NormedSpace.exp (τ • sys.Aᵀ) * (sys.Cᵀ * sys.C) * NormedSpace.exp (τ • sys.A) = 0 := by
  rw [observabilityGramianTau_def]
  have h := Matrix.mul_continuousControllabilityGramian_add_mul_transpose sys.Aᵀ sys.Cᵀ τ
  simp only [Matrix.transpose_transpose] at h
  rw [h]
  abel_nf

end Gramians

/-! ### 3. Norm-Gramian Trace Identities and Cross-Gramian Pairing -/

section TraceIdentities

private def entryMatCLM (a b : Type*) (i : a) (j : b) : Matrix a b ℝ →L[ℝ] ℝ where
  toFun M := M i j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := continuous_apply_apply i j

private lemma continuous_exp_mul_exp {a b : Type*} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (M₁ : Matrix a a ℝ) (K : Matrix a b ℝ) (M₂ : Matrix b b ℝ) :
    Continuous fun u : ℝ ↦ NormedSpace.exp (u • M₁) * K * NormedSpace.exp (u • M₂) :=
  ((continuous_exp_smul_mat M₁).matrix_mul continuous_const).matrix_mul
    (continuous_exp_smul_mat M₂)

/-- Cross-Gramian controllability trace pairing between two realizations sharing `m` inputs and
`p` outputs: `∫ t in 0..τ, Tr(h₁(t)ᵀ h₂(t)) = Tr(C₁ X_τ C₂ᵀ)`. -/
theorem integral_trace_impulseResponse_transpose_mul_eq_controllability
    {n₁ n₂ m p : Type*} [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]
    [Fintype m] [Fintype p]
    (sys₁ : LtiRealization n₁ m p) (sys₂ : LtiRealization n₂ m p) (τ : ℝ) :
    (∫ t in (0 : ℝ)..τ, ((impulseResponse sys₁ t)ᵀ * impulseResponse sys₂ t).trace) =
      (sys₁.C * crossControllabilityGramianTau sys₁ sys₂ τ * sys₂.Cᵀ).trace := by
  let _ : ENormedAddMonoid (Matrix n₁ n₂ ℝ) := NormedAddGroup.toENormedAddMonoid
  let f : ℝ → Matrix n₁ n₂ ℝ := fun t ↦
    NormedSpace.exp (t • sys₁.A) * (sys₁.B * sys₂.Bᵀ) * NormedSpace.exp (t • sys₂.Aᵀ)
  have hf : IntervalIntegrable f volume 0 τ :=
    (continuous_exp_mul_exp sys₁.A (sys₁.B * sys₂.Bᵀ) sys₂.Aᵀ).intervalIntegrable 0 τ
  let L : Matrix n₁ n₂ ℝ →L[ℝ] ℝ := (traceCLM p).comp (mulLeftRightCLM sys₁.C sys₂.Cᵀ)
  have hcomm := L.intervalIntegral_comp_comm hf
  rw [crossControllabilityGramianTau_def]
  have h1 : (sys₁.C * (∫ t in (0 : ℝ)..τ, f t) * sys₂.Cᵀ).trace =
      ∫ t in (0 : ℝ)..τ, L (f t) := hcomm.symm
  rw [h1]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  change ((impulseResponse sys₁ t)ᵀ * impulseResponse sys₂ t).trace =
    (sys₁.C * (NormedSpace.exp (t • sys₁.A) * (sys₁.B * sys₂.Bᵀ) *
      NormedSpace.exp (t • sys₂.Aᵀ)) * sys₂.Cᵀ).trace
  rw [← Matrix.trace_transpose, impulseResponse_def, impulseResponse_def]
  simp only [Matrix.transpose_mul, ← Matrix.exp_transpose, Matrix.transpose_smul,
    Matrix.transpose_transpose, ← Matrix.mul_assoc]
  rw [Matrix.trace_mul_comm _ sys₁.B]
  simp only [← Matrix.mul_assoc]
  rw [Matrix.trace_mul_comm _ (NormedSpace.exp (t • sys₁.A))]
  simp only [← Matrix.mul_assoc]
  rw [Matrix.trace_mul_comm _ sys₁.C]
  simp only [← Matrix.mul_assoc]

/-- Cross-Gramian observability trace pairing between two realizations sharing `m` inputs and
`p` outputs: `∫ t in 0..τ, Tr(h₁(t)ᵀ h₂(t)) = -Tr(B₁ᵀ Y_τ B₂)`. -/
theorem integral_trace_impulseResponse_transpose_mul_eq_observability
    {n₁ n₂ m p : Type*} [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]
    [Fintype m] [Fintype p]
    (sys₁ : LtiRealization n₁ m p) (sys₂ : LtiRealization n₂ m p) (τ : ℝ) :
    (∫ t in (0 : ℝ)..τ, ((impulseResponse sys₁ t)ᵀ * impulseResponse sys₂ t).trace) =
      -(sys₁.Bᵀ * crossObservabilityGramianTau sys₁ sys₂ τ * sys₂.B).trace := by
  let _ : ENormedAddMonoid (Matrix n₁ n₂ ℝ) := NormedAddGroup.toENormedAddMonoid
  let f : ℝ → Matrix n₁ n₂ ℝ := fun t ↦
    NormedSpace.exp (t • sys₁.Aᵀ) * (sys₁.Cᵀ * sys₂.C) * NormedSpace.exp (t • sys₂.A)
  have hf : IntervalIntegrable f volume 0 τ :=
    (continuous_exp_mul_exp sys₁.Aᵀ (sys₁.Cᵀ * sys₂.C) sys₂.A).intervalIntegrable 0 τ
  let L : Matrix n₁ n₂ ℝ →L[ℝ] ℝ := (traceCLM m).comp (mulLeftRightCLM sys₁.Bᵀ sys₂.B)
  have hcomm := L.intervalIntegral_comp_comm hf
  rw [crossObservabilityGramianTau_def, Matrix.mul_neg, Matrix.neg_mul, Matrix.trace_neg, neg_neg]
  have h1 : (sys₁.Bᵀ * (∫ t in (0 : ℝ)..τ, f t) * sys₂.B).trace =
      ∫ t in (0 : ℝ)..τ, L (f t) := hcomm.symm
  rw [h1]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  change ((impulseResponse sys₁ t)ᵀ * impulseResponse sys₂ t).trace =
    (sys₁.Bᵀ * (NormedSpace.exp (t • sys₁.Aᵀ) * (sys₁.Cᵀ * sys₂.C) *
      NormedSpace.exp (t • sys₂.A)) * sys₂.B).trace
  rw [impulseResponse_def, impulseResponse_def, Matrix.transpose_mul, Matrix.transpose_mul,
    ← Matrix.exp_transpose, Matrix.transpose_smul]
  simp only [Matrix.mul_assoc]

/-- Squared time-limited `H_{2,τ}` norm expressed via the controllability Gramian `P_τ`:
`h2TauNormSq sys τ = Tr(C P_τ Cᵀ)`. -/
theorem h2TauNormSq_eq_trace_controllability {n m p : Type*} [Fintype n] [DecidableEq n]
    [Fintype p] [Fintype m] (sys : LtiRealization n m p) (τ : ℝ) :
    h2TauNormSq sys τ = (sys.C * controllabilityGramianTau sys τ * sys.Cᵀ).trace := by
  rw [h2TauNormSq_def, fnH2TauNormSq_def]
  have hf : (fun t ↦ Matrix.matrixFrobNorm (impulseResponse sys t) ^ 2) =
      fun t ↦ ((impulseResponse sys t)ᵀ * impulseResponse sys t).trace := by
    funext t
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.matrixFrobNorm_sq_eq_re_trace_conjTranspose_mul (impulseResponse sys t)
  have hgram : crossControllabilityGramianTau sys sys τ = controllabilityGramianTau sys τ := by
    ext i j
    rw [controllabilityGramianTau_def, Matrix.continuousControllabilityGramian_apply,
      crossControllabilityGramianTau_def]
    let _ : ENormedAddMonoid (Matrix n n ℝ) := NormedAddGroup.toENormedAddMonoid
    have hf_int : IntervalIntegrable
        (fun t : ℝ ↦ NormedSpace.exp (t • sys.A) * (sys.B * sys.Bᵀ) * NormedSpace.exp (t • sys.Aᵀ))
        volume 0 τ :=
      (continuous_exp_mul_exp sys.A (sys.B * sys.Bᵀ) sys.Aᵀ).intervalIntegrable 0 τ
    exact ((entryMatCLM n n i j).intervalIntegral_comp_comm hf_int).symm
  rw [hf, integral_trace_impulseResponse_transpose_mul_eq_controllability sys sys τ, hgram]

/-- Squared time-limited `H_{2,τ}` norm expressed via the observability Gramian `Q_τ`:
`h2TauNormSq sys τ = Tr(Bᵀ Q_τ B)`. -/
theorem h2TauNormSq_eq_trace_observability {n m p : Type*} [Fintype n] [DecidableEq n]
    [Fintype p] [Fintype m] (sys : LtiRealization n m p) (τ : ℝ) :
    h2TauNormSq sys τ = (sys.Bᵀ * observabilityGramianTau sys τ * sys.B).trace := by
  rw [h2TauNormSq_def, fnH2TauNormSq_def]
  have hf : (fun t ↦ Matrix.matrixFrobNorm (impulseResponse sys t) ^ 2) =
      fun t ↦ ((impulseResponse sys t)ᵀ * impulseResponse sys t).trace := by
    funext t
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.matrixFrobNorm_sq_eq_re_trace_conjTranspose_mul (impulseResponse sys t)
  have hgram : crossObservabilityGramianTau sys sys τ = -observabilityGramianTau sys τ := by
    ext i j
    simp only [Matrix.neg_apply, observabilityGramianTau_def,
      Matrix.continuousControllabilityGramian_apply, crossObservabilityGramianTau_def,
      Matrix.transpose_transpose]
    let _ : ENormedAddMonoid (Matrix n n ℝ) := NormedAddGroup.toENormedAddMonoid
    have hf_int : IntervalIntegrable
        (fun t : ℝ ↦ NormedSpace.exp (t • sys.Aᵀ) * (sys.Cᵀ * sys.C) * NormedSpace.exp (t • sys.A))
        volume 0 τ :=
      (continuous_exp_mul_exp sys.Aᵀ (sys.Cᵀ * sys.C) sys.A).intervalIntegrable 0 τ
    exact congrArg Neg.neg ((entryMatCLM n n i j).intervalIntegral_comp_comm hf_int).symm
  rw [hf, integral_trace_impulseResponse_transpose_mul_eq_observability sys sys τ, hgram,
    Matrix.mul_neg, Matrix.neg_mul, Matrix.trace_neg, neg_neg]

/-- Nonnegativity of `h2TauNormSq sys τ` for `0 ≤ τ`. -/
theorem h2TauNormSq_nonneg {n m p : Type*} [Fintype n] [DecidableEq n] [Fintype p] [Fintype m]
    (sys : LtiRealization n m p) {τ : ℝ} (hτ : 0 ≤ τ) : 0 ≤ h2TauNormSq sys τ := by
  rw [h2TauNormSq_def, fnH2TauNormSq_def]
  exact intervalIntegral.integral_nonneg hτ fun _ _ ↦ sq_nonneg _

/-- For `0 ≤ τ`, `‖G‖_{H_{2,τ}}^2 = Tr(C P_τ Cᵀ)`. -/
theorem h2TauNorm_sq_eq_trace_controllability {n m p : Type*} [Fintype n] [DecidableEq n]
    [Fintype p] [Fintype m] (sys : LtiRealization n m p) {τ : ℝ} (hτ : 0 ≤ τ) :
    h2TauNorm sys τ ^ 2 = (sys.C * controllabilityGramianTau sys τ * sys.Cᵀ).trace := by
  rw [h2TauNorm_def, fnH2TauNorm_def, ← h2TauNormSq_def,
    Real.sq_sqrt (h2TauNormSq_nonneg sys hτ), h2TauNormSq_eq_trace_controllability]

/-- For `0 ≤ τ`, `‖G‖_{H_{2,τ}}^2 = Tr(Bᵀ Q_τ B)`. -/
theorem h2TauNorm_sq_eq_trace_observability {n m p : Type*} [Fintype n] [DecidableEq n]
    [Fintype p] [Fintype m] (sys : LtiRealization n m p) {τ : ℝ} (hτ : 0 ≤ τ) :
    h2TauNorm sys τ ^ 2 = (sys.Bᵀ * observabilityGramianTau sys τ * sys.B).trace := by
  rw [h2TauNorm_def, fnH2TauNorm_def, ← h2TauNormSq_def,
    Real.sq_sqrt (h2TauNormSq_nonneg sys hτ), h2TauNormSq_eq_trace_observability]

end TraceIdentities

/-! ### 4. Finite-Horizon Output Error Bound -/

section OutputBound

private lemma intervalIntegral_mul_sq_le {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    {t : ℝ} (ht : 0 ≤ t) :
    (∫ s in (0 : ℝ)..t, f s * g s) ^ 2 ≤
      (∫ s in (0 : ℝ)..t, f s ^ 2) * ∫ s in (0 : ℝ)..t, g s ^ 2 := by
  let A : ℝ := ∫ s in (0 : ℝ)..t, f s ^ 2
  let B : ℝ := ∫ s in (0 : ℝ)..t, f s * g s
  let C : ℝ := ∫ s in (0 : ℝ)..t, g s ^ 2
  change B ^ 2 ≤ A * C
  have hA : 0 ≤ A := intervalIntegral.integral_nonneg ht fun _ _ ↦ sq_nonneg _
  have hC : 0 ≤ C := intervalIntegral.integral_nonneg ht fun _ _ ↦ sq_nonneg _
  have hquad : ∀ lam : ℝ, 0 ≤ A - 2 * lam * B + lam ^ 2 * C := fun lam ↦ by
    have hnn : 0 ≤ ∫ s in (0 : ℝ)..t, (f s - lam * g s) ^ 2 :=
      intervalIntegral.integral_nonneg ht fun _ _ ↦ sq_nonneg _
    have hexp : (fun s ↦ (f s - lam * g s) ^ 2) =
        fun s ↦ f s ^ 2 + (-(2 * lam) * (f s * g s) + lam ^ 2 * g s ^ 2) := by
      funext s; ring
    have hf2 : IntervalIntegrable (fun s ↦ f s ^ 2) volume 0 t := (hf.pow 2).intervalIntegrable 0 t
    have hfg : IntervalIntegrable (fun s ↦ f s * g s) volume 0 t :=
      (hf.mul hg).intervalIntegrable 0 t
    have hg2 : IntervalIntegrable (fun s ↦ g s ^ 2) volume 0 t := (hg.pow 2).intervalIntegrable 0 t
    rw [hexp, intervalIntegral.integral_add hf2
      ((hfg.const_mul (-(2 * lam))).add (hg2.const_mul (lam ^ 2))),
      intervalIntegral.integral_add (hfg.const_mul (-(2 * lam))) (hg2.const_mul (lam ^ 2)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hnn
    linarith
  rcases eq_or_lt_of_le hC with hC0 | hCpos
  · rw [← hC0, mul_zero]
    by_contra hB0
    have hBne : B ≠ 0 := fun h ↦ hB0 (by simp [h])
    have hq := hquad ((A + 1) / (2 * B))
    rw [← hC0, mul_zero, add_zero] at hq
    have hsimp : A - 2 * ((A + 1) / (2 * B)) * B = -1 := by
      field_simp [hBne]
      ring
    linarith
  · have hq := hquad (B / C)
    have hsimp : (A - 2 * (B / C) * B + (B / C) ^ 2 * C) * C = A * C - B ^ 2 := by
      field_simp [hCpos.ne']
      ring
    nlinarith

/-- Pointwise Euclidean output bound on `[0, τ]` for any continuous input `u` with
`l2TauNorm u τ ≤ 1`: `‖y(t)‖ ≤ ‖G‖_{H_{2,τ}}`. -/
theorem norm_outputTrajectory_le_h2TauNorm {n m p : Type*} [Fintype n] [DecidableEq n]
    [Fintype p] [Fintype m] (sys : LtiRealization n m p) {τ : ℝ} (hτ : 0 ≤ τ)
    {u : ℝ → EuclideanSpace ℝ m} (hu_cont : Continuous u) (hu_norm : l2TauNorm u τ ≤ 1)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) τ) :
    ‖outputTrajectory sys u t‖ ≤ h2TauNorm sys τ := by
  have ht0 : 0 ≤ t := ht.1
  have htτ : t ≤ τ := ht.2
  let k : ℝ → EuclideanSpace ℝ p :=
    fun s ↦ (EuclideanSpace.equiv p ℝ).symm (impulseResponse sys (t - s) *ᵥ (u s).ofLp)
  have hk_cont : Continuous k := by
    have hu' := (EuclideanSpace.equiv m ℝ).continuous.comp hu_cont
    have himp : Continuous fun s ↦ impulseResponse sys (t - s) := by
      simp_rw [impulseResponse_def]
      exact (continuous_const.matrix_mul ((continuous_exp_smul_mat sys.A).comp
        (continuous_sub_left t))).matrix_mul continuous_const
    exact (EuclideanSpace.equiv p ℝ).symm.continuous.comp (himp.matrix_mulVec hu')
  have hy_eq : outputTrajectory sys u t = ∫ s in (0 : ℝ)..t, k s := by
    have hint_k : IntervalIntegrable k volume 0 t := hk_cont.intervalIntegrable 0 t
    let eCLM : EuclideanSpace ℝ p →L[ℝ] (p → ℝ) :=
      (EuclideanSpace.equiv p ℝ).toContinuousLinearEquiv.toContinuousLinearMap
    have hcomm := eCLM.intervalIntegral_comp_comm hint_k
    apply (EuclideanSpace.equiv p ℝ).injective
    change (outputTrajectory sys u t).ofLp = eCLM (∫ s in (0 : ℝ)..t, k s)
    rw [outputTrajectory_eq_integral sys hu_cont t, ← hcomm]
    rfl
  have hnorm_le : ‖outputTrajectory sys u t‖ ≤ ∫ s in (0 : ℝ)..t, ‖k s‖ := by
    rw [hy_eq]
    exact intervalIntegral.norm_integral_le_integral_norm ht0
  have hk_bound : ∀ s : ℝ, ‖k s‖ ≤ Matrix.matrixFrobNorm (impulseResponse sys (t - s)) * ‖u s‖ := by
    intro s
    classical
    open scoped Matrix.Norms.L2Operator in
    have hmulVec : ‖k s‖ ≤ ‖impulseResponse sys (t - s)‖ * ‖u s‖ := by
      simpa [k, Matrix.toEuclideanCLM] using
        Matrix.l2_opNorm_mulVec (impulseResponse sys (t - s)) (u s)
    open scoped Matrix.Norms.L2Operator in
    exact hmulVec.trans (mul_le_mul_of_nonneg_right
      (Matrix.l2_opNorm_le_matrixFrobNorm (impulseResponse sys (t - s))) (norm_nonneg _))
  have hf_cont : Continuous fun s ↦ Matrix.matrixFrobNorm (impulseResponse sys (t - s)) := by
    refine Matrix.continuous_matrixFrobNorm.comp ?_
    simp_rw [impulseResponse_def]
    exact (continuous_const.matrix_mul ((continuous_exp_smul_mat sys.A).comp
      (continuous_sub_left t))).matrix_mul continuous_const
  have hg_cont : Continuous fun s ↦ ‖u s‖ := hu_cont.norm
  have hint_prod : IntervalIntegrable
      (fun s ↦ Matrix.matrixFrobNorm (impulseResponse sys (t - s)) * ‖u s‖) volume 0 t :=
    (hf_cont.mul hg_cont).intervalIntegrable 0 t
  have hint_norm : IntervalIntegrable (fun s ↦ ‖k s‖) volume 0 t :=
    hk_cont.norm.intervalIntegrable 0 t
  have hint_mono : (∫ s in (0 : ℝ)..t, ‖k s‖) ≤
      ∫ s in (0 : ℝ)..t, Matrix.matrixFrobNorm (impulseResponse sys (t - s)) * ‖u s‖ :=
    intervalIntegral.integral_mono_on ht0 hint_norm hint_prod fun s _ ↦ hk_bound s
  have hcs := intervalIntegral_mul_sq_le hf_cont hg_cont ht0
  have himp_shift : (∫ s in (0 : ℝ)..t, Matrix.matrixFrobNorm (impulseResponse sys (t - s)) ^ 2) =
      ∫ v in (0 : ℝ)..t, Matrix.matrixFrobNorm (impulseResponse sys v) ^ 2 := by
    have hsub := intervalIntegral.integral_comp_sub_left (a := 0) (b := t)
      (fun v ↦ Matrix.matrixFrobNorm (impulseResponse sys v) ^ 2) t
    rw [sub_self, sub_zero] at hsub
    exact hsub
  have himp_le : (∫ v in (0 : ℝ)..t, Matrix.matrixFrobNorm (impulseResponse sys v) ^ 2) ≤
      h2TauNormSq sys τ := by
    rw [h2TauNormSq_def, fnH2TauNormSq_def]
    have hcont_imp : Continuous (impulseResponse sys) := by
      have heq : impulseResponse sys = fun v ↦ sys.C * NormedSpace.exp (v • sys.A) * sys.B :=
        funext (impulseResponse_def sys)
      rw [heq]
      exact
        (continuous_const.matrix_mul (continuous_exp_smul_mat sys.A)).matrix_mul continuous_const
    have hcont_v : Continuous fun v ↦ Matrix.matrixFrobNorm (impulseResponse sys v) ^ 2 :=
      (Matrix.continuous_matrixFrobNorm.comp hcont_imp).pow 2
    exact intervalIntegral.integral_mono_interval (le_refl 0) ht0 htτ
      (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _) (hcont_v.intervalIntegrable 0 τ)
  have hu_le : (∫ s in (0 : ℝ)..t, ‖u s‖ ^ 2) ≤ 1 := by
    have h1 : (∫ s in (0 : ℝ)..t, ‖u s‖ ^ 2) ≤ ∫ s in (0 : ℝ)..τ, ‖u s‖ ^ 2 :=
      intervalIntegral.integral_mono_interval (le_refl 0) ht0 htτ
        (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _) ((hg_cont.pow 2).intervalIntegrable 0 τ)
    have h2 : (∫ s in (0 : ℝ)..τ, ‖u s‖ ^ 2) ≤ 1 := by
      rw [l2TauNorm_def] at hu_norm
      have hnonneg : 0 ≤ ∫ s in (0 : ℝ)..τ, ‖u s‖ ^ 2 :=
        intervalIntegral.integral_nonneg hτ fun _ _ ↦ sq_nonneg _
      calc ∫ s in (0 : ℝ)..τ, ‖u s‖ ^ 2
          = Real.sqrt (∫ s in (0 : ℝ)..τ, ‖u s‖ ^ 2) ^ 2 := (Real.sq_sqrt hnonneg).symm
        _ ≤ 1 ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hu_norm 2
        _ = 1 := one_pow 2
    exact h1.trans h2
  have hsq_le :
      (∫ s in (0 : ℝ)..t, Matrix.matrixFrobNorm (impulseResponse sys (t - s)) * ‖u s‖) ^ 2 ≤
        h2TauNormSq sys τ := by
    rw [himp_shift] at hcs
    calc (∫ s in (0 : ℝ)..t, Matrix.matrixFrobNorm (impulseResponse sys (t - s)) * ‖u s‖) ^ 2
        ≤ (∫ v in (0 : ℝ)..t, Matrix.matrixFrobNorm (impulseResponse sys v) ^ 2) *
            ∫ s in (0 : ℝ)..t, ‖u s‖ ^ 2 := hcs
      _ ≤ h2TauNormSq sys τ * 1 :=
          mul_le_mul himp_le hu_le (intervalIntegral.integral_nonneg ht0 fun _ _ ↦ sq_nonneg _)
            (h2TauNormSq_nonneg sys hτ)
      _ = h2TauNormSq sys τ := mul_one _
  have hsqrt_le := Real.sqrt_le_sqrt hsq_le
  rw [Real.sqrt_sq (intervalIntegral.integral_nonneg ht0 fun _ _ ↦
    mul_nonneg (Matrix.matrixFrobNorm_nonneg _) (norm_nonneg _)),
    h2TauNormSq_def, ← fnH2TauNorm_def, ← h2TauNorm_def] at hsqrt_le
  exact hnorm_le.trans (hint_mono.trans hsqrt_le)

/-- `L_∞^τ` output bound `‖y‖_{L_∞^τ} ≤ ‖G‖_{H_{2,τ}}` for continuous inputs `u` with
`‖u‖_{L_2^τ} ≤ 1`. -/
theorem lInftyTauNorm_outputTrajectory_le_h2TauNorm {n m p : Type*} [Fintype n] [DecidableEq n]
    [Fintype p] [Fintype m] (sys : LtiRealization n m p) {τ : ℝ} (hτ : 0 ≤ τ)
    {u : ℝ → EuclideanSpace ℝ m} (hu_cont : Continuous u) (hu_norm : l2TauNorm u τ ≤ 1) :
    lInftyTauNorm (outputTrajectory sys u) τ ≤ h2TauNorm sys τ := by
  rw [lInftyTauNorm_def]
  refine csSup_le ?_ ?_
  · exact ⟨‖outputTrajectory sys u 0‖, 0, ⟨le_refl 0, hτ⟩, rfl⟩
  · rintro _ ⟨t, ht, rfl⟩
    exact norm_outputTrajectory_le_h2TauNorm sys hτ hu_cont hu_norm ht

/-- Output error bound `‖y - y_r‖_{L_∞^τ} ≤ ‖G - G_r‖_{H_{2,τ}}` for all continuous inputs `u`
satisfying `‖u‖_{L_2^τ} ≤ 1`. -/
theorem lInftyTauNorm_outputTrajectory_sub_le {n r m p : Type*}
    [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r] [Fintype p] [Fintype m]
    (full : LtiRealization n m p) (red : LtiRealization r m p) {τ : ℝ} (hτ : 0 ≤ τ)
    {u : ℝ → EuclideanSpace ℝ m} (hu_cont : Continuous u) (hu_norm : l2TauNorm u τ ≤ 1) :
    lInftyTauNorm (fun t ↦ outputTrajectory full u t - outputTrajectory red u t) τ ≤
      h2TauNorm (full.errorRealization red) τ := by
  have heq : (fun t ↦ outputTrajectory full u t - outputTrajectory red u t) =
      outputTrajectory (full.errorRealization red) u :=
    funext fun t ↦ (outputTrajectory_errorRealization full red hu_cont t).symm
  rw [heq]
  exact lInftyTauNorm_outputTrajectory_le_h2TauNorm (full.errorRealization red) hτ hu_cont hu_norm

end OutputBound

end Papers.arxiv_2201_00662
