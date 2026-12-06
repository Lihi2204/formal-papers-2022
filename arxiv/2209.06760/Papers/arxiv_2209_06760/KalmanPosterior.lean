module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Mohammad Pirani, Mehdi Hosseinzadeh,
Joshua A. Taylor, and Bruno Sinopoli, "Optimal Active Fault Detection in Inverter-Based Grids",
arXiv:2209.06760 (v1), https://arxiv.org/abs/2209.06760. Original paper copyright (c) 2022 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_06760.KalmanMoments
public import PaperLib.Optimization.Control.Riccati.InfiniteHorizon
public import TauCeti.Probability.Distributions.Gaussian.Density

import PaperLib.Optimization.Control.DiscreteLyapunov.Detectable
import Mathlib.Probability.HasLawExists

/-!
# Steady-State Kalman Predictor DARE and Multiple-Model Kalman Filter Posterior

Steady-state Kalman predictor gain, innovation covariance, discrete algebraic Riccati equation
(DARE) existence and uniqueness via Kalman–LQR duality, steady-state Kalman predictor state
recursions and DARE stationarity bridges, sequential Gaussian innovation likelihood factorization,
and multiple-model Kalman filter (MMKF) Bayesian posterior probability recursions for Section III
of `arXiv:2209.06760v1` (`Body.tex` lines 227–248, Eq. (13) and Eq. (14)). Horizon state and
output moment identities (Eq. (11), Eqs. (18)–(21)) live in `Papers.arxiv_2209_06760.KalmanMoments`.

## Main declarations

- `Papers.arxiv_2209_06760.steadyFilterGain`, `Papers.arxiv_2209_06760.steadyPredictorGain`,
  `Papers.arxiv_2209_06760.steadyInnovCov`,
  `Papers.arxiv_2209_06760.riccatiStep_transpose_eq_kalmanCovarianceStep`,
  `Papers.arxiv_2209_06760.IsKalmanPredictorDARE`,
  `Papers.arxiv_2209_06760.isKalmanPredictorDARE_iff_kalmanCovarianceStep`,
  `Papers.arxiv_2209_06760.existsUnique_isKalmanPredictorDARE`,
  `Papers.arxiv_2209_06760.existsUnique_isKalmanPredictorDARE_of_posDef_covW`: steady-state Kalman
  gains, innovation covariance, and existence/uniqueness of stabilizing DARE solutions.
- `Papers.arxiv_2209_06760.steadyPredictorState`,
  `Papers.arxiv_2209_06760.steadyFilteredState`,
  `Papers.arxiv_2209_06760.predictedCov_eq_of_kalmanCovarianceStep`,
  `Papers.arxiv_2209_06760.predictedCov_eq_of_isKalmanPredictorDARE`,
  `Papers.arxiv_2209_06760.seqInnovCov_eq_steadyInnovCov`,
  `Papers.arxiv_2209_06760.seqKalmanGain_eq_steadyFilterGain`,
  `Papers.arxiv_2209_06760.predictedState_eq_steadyPredictorState`: steady-state predictor state
  recursion and DARE stationarity bridge collapsing time-varying Kalman recursions to steady state.
- `Papers.arxiv_2209_06760.modeStepLikelihood`, `Papers.arxiv_2209_06760.mmkfBayesStep`,
  `Papers.arxiv_2209_06760.mmkfBayesStep_modeStepLikelihood_eq_beta_exp`,
  `Papers.arxiv_2209_06760.mmkfPosterior`, `Papers.arxiv_2209_06760.kalmanLikelihoodSeq`,
  `Papers.arxiv_2209_06760.prod_kalmanLikelihoodSeq_eq_exp_stateSpaceInnovLogLikelihood`,
  `Papers.arxiv_2209_06760.mmkfPosterior_eq_exp_stateSpaceInnovLogLikelihood`,
  `Papers.arxiv_2209_06760.kalmanLikelihoodSeq_eq_modeStepLikelihood`,
  `Papers.arxiv_2209_06760.mmkfPosterior_eq_steadyState`,
  `Papers.arxiv_2209_06760.mmkfPosterior_eq_steadyState_of_isKalmanPredictorDARE`,
  `Papers.arxiv_2209_06760.exists_coupled_fin_two_mmkf_realization`,
  `Papers.arxiv_2209_06760.not_posDef_stackedOutputCov_of_zero_covV_fin_two`,
  `Papers.arxiv_2209_06760.not_exists_isKalmanPredictorDARE_of_undetectable_fin_two`: single-step
  Gaussian innovation likelihoods, simplex preservation and closed-form product formula for
  `mmkfPosterior`, horizon innovation log-likelihood equivalence, stationary DARE reduction, and
  `Fin 2` non-vacuity and sharpness witnesses.

## Source correspondence

- Eq. (13) (`Body.tex` lines 228–237): `steadyFilterGain`, `steadyPredictorGain`,
  `steadyInnovCov`, `riccatiStep_transpose_eq_kalmanCovarianceStep`, `IsKalmanPredictorDARE`,
  `isKalmanPredictorDARE_iff_kalmanCovarianceStep`, `existsUnique_isKalmanPredictorDARE`,
  `existsUnique_isKalmanPredictorDARE_of_posDef_covW`, `steadyPredictorState`,
  `predictedCov_eq_of_kalmanCovarianceStep`, `predictedState_eq_steadyPredictorState`.
- Eq. (14) (`Body.tex` lines 240–248): `modeStepLikelihood`,
  `modeStepLikelihood_pos`, `modeStepLikelihood_eq_exp`, `mmkfBayesStep`,
  `mmkfBayesStep_modeStepLikelihood_eq_beta_exp`, `mmkfPosterior`,
  `mmkfPosterior_nonneg_and_sum_eq_one`, `mmkfPosterior_eq_prod_div_sum`, `kalmanLikelihoodSeq`,
  `prod_kalmanLikelihoodSeq_eq_exp_stateSpaceInnovLogLikelihood`,
  `mmkfPosterior_eq_exp_stateSpaceInnovLogLikelihood`,
  `kalmanLikelihoodSeq_eq_modeStepLikelihood`, `mmkfPosterior_eq_steadyState`,
  `mmkfPosterior_eq_steadyState_of_isKalmanPredictorDARE`.
-/

public section

open Matrix MeasureTheory ProbabilityTheory TauCeti.Probability WithLp
open scoped Matrix RealInnerProductSpace

namespace Papers.arxiv_2209_06760

/-! ### Steady-State Kalman Filter Gains and DARE Theory -/

section SteadyStateKalmanAndDARE

/-- Steady-state Kalman filter gain $H_i(P) = P C_i^\top (C_i P C_i^\top + \Sigma_v)^{-1}$. -/
noncomputable def steadyFilterGain {nx nu nz : Type*} [Fintype nx] [Fintype nz] [DecidableEq nz]
    (M : DiscreteStateSpace nx nu nz) (P : Matrix nx nx ℝ) : Matrix nx nz ℝ :=
  kalmanFilterGain M.C M.covV P

/-- Definitional unfolding of `steadyFilterGain`. -/
lemma steadyFilterGain_def {nx nu nz : Type*} [Fintype nx] [Fintype nz] [DecidableEq nz]
    (M : DiscreteStateSpace nx nu nz) (P : Matrix nx nx ℝ) :
    steadyFilterGain M P = kalmanFilterGain M.C M.covV P := by rfl

@[simp, grind =] lemma steadyFilterGain_apply {nx nu nz : Type*} [Fintype nx] [Fintype nz]
    [DecidableEq nz] (M : DiscreteStateSpace nx nu nz) (P : Matrix nx nx ℝ) (i : nx) (j : nz) :
    steadyFilterGain M P i j = kalmanFilterGain M.C M.covV P i j := by rfl

/-- Steady-state one-step-ahead Kalman predictor gain $K_{p,i}(P) = A_i H_i(P)$. -/
noncomputable def steadyPredictorGain {nx nu nz : Type*} [Fintype nx] [Fintype nz]
    [DecidableEq nz] (M : DiscreteStateSpace nx nu nz) (P : Matrix nx nx ℝ) :
    Matrix nx nz ℝ :=
  M.A * steadyFilterGain M P

/-- Definitional unfolding of `steadyPredictorGain`. -/
lemma steadyPredictorGain_def {nx nu nz : Type*} [Fintype nx] [Fintype nz] [DecidableEq nz]
    (M : DiscreteStateSpace nx nu nz) (P : Matrix nx nx ℝ) :
    steadyPredictorGain M P = M.A * steadyFilterGain M P := by rfl

@[simp, grind =] lemma steadyPredictorGain_apply {nx nu nz : Type*} [Fintype nx] [Fintype nz]
    [DecidableEq nz] (M : DiscreteStateSpace nx nu nz) (P : Matrix nx nx ℝ) (i : nx) (j : nz) :
    steadyPredictorGain M P i j = (M.A * steadyFilterGain M P) i j := by rfl

/-- Steady-state innovation covariance $\Sigma_{y|i}(P) = C_i P C_i^\top + \Sigma_v$. -/
def steadyInnovCov {nx nu nz : Type*} [Fintype nx] (M : DiscreteStateSpace nx nu nz)
    (P : Matrix nx nx ℝ) : Matrix nz nz ℝ := kalmanInnovCov M.C M.covV P

/-- Definitional unfolding of `steadyInnovCov`. -/
lemma steadyInnovCov_def {nx nu nz : Type*} [Fintype nx] (M : DiscreteStateSpace nx nu nz)
    (P : Matrix nx nx ℝ) : steadyInnovCov M P = kalmanInnovCov M.C M.covV P := by rfl

@[simp, grind =] lemma steadyInnovCov_apply {nx nu nz : Type*} [Fintype nx]
    (M : DiscreteStateSpace nx nu nz) (P : Matrix nx nx ℝ) (i j : nz) :
    steadyInnovCov M P i j = kalmanInnovCov M.C M.covV P i j := by rfl

/-- **Kalman–LQR Riccati duality identity**: the dual LQR Riccati operator
`Matrix.riccatiStep M.Aᵀ M.Cᵀ M.covW M.covV P` coincides identically with the forward Kalman
predictor covariance step `ProbabilityTheory.kalmanCovarianceStep`. -/
theorem riccatiStep_transpose_eq_kalmanCovarianceStep {nx nu nz : Type*} [Fintype nx]
    [Fintype nz] [DecidableEq nz] (M : DiscreteStateSpace nx nu nz) (P : Matrix nx nx ℝ) :
    riccatiStep M.Aᵀ M.Cᵀ M.covW M.covV P = kalmanCovarianceStep M.A M.C M.covW M.covV P := by
  rw [riccatiStep_def, lqrControlHessian_def, kalmanCovarianceStep_def]
  simp only [transpose_transpose]; rw [add_comm M.covV (M.C * P * M.Cᵀ)]
  simp only [Matrix.mul_assoc]; abel

/-- Stabilizing discrete algebraic Riccati equation (DARE) predicate for the steady-state one-step
predicted error covariance $P$ of mode `M`, defined via Kalman–LQR duality as
`Matrix.IsStabilizingDARE M.Aᵀ M.Cᵀ M.covW M.covV P`. -/
def IsKalmanPredictorDARE {nx nu nz : Type*} [Fintype nx] [DecidableEq nx] [Fintype nz]
    [DecidableEq nz] (M : DiscreteStateSpace nx nu nz) (P : Matrix nx nx ℝ) : Prop :=
  IsStabilizingDARE M.Aᵀ M.Cᵀ M.covW M.covV P

/-- Definitional unfolding of `IsKalmanPredictorDARE`. -/
lemma isKalmanPredictorDARE_def {nx nu nz : Type*} [Fintype nx] [DecidableEq nx] [Fintype nz]
    [DecidableEq nz] (M : DiscreteStateSpace nx nu nz) (P : Matrix nx nx ℝ) :
    IsKalmanPredictorDARE M P = IsStabilizingDARE M.Aᵀ M.Cᵀ M.covW M.covV P := by rfl

@[simp, grind =]
lemma isKalmanPredictorDARE_iff {nx nu nz : Type*} [Fintype nx] [DecidableEq nx] [Fintype nz]
    [DecidableEq nz] {M : DiscreteStateSpace nx nu nz} {P : Matrix nx nx ℝ} :
    IsKalmanPredictorDARE M P ↔ IsStabilizingDARE M.Aᵀ M.Cᵀ M.covW M.covV P := by exact Iff.rfl

/-- Under symmetry of $\Sigma_v$, `IsKalmanPredictorDARE M P` is equivalent to $P \succeq 0$,
the forward predictor Riccati equation `kalmanCovarianceStep M.A M.C M.covW M.covV P = P`, and
Schur stability of the predictor error transition matrix $A_i - A_i H_i(P) C_i$. -/
theorem isKalmanPredictorDARE_iff_kalmanCovarianceStep {nx nu nz : Type*} [Fintype nx]
    [DecidableEq nx] [Fintype nz] [DecidableEq nz] {M : DiscreteStateSpace nx nu nz}
    {P : Matrix nx nx ℝ} (hV : M.covV.IsSymm) :
    IsKalmanPredictorDARE M P ↔
      P.PosSemidef ∧ kalmanCovarianceStep M.A M.C M.covW M.covV P = P ∧
        (M.A - steadyPredictorGain M P * M.C).IsSchurStable := by
  rw [isKalmanPredictorDARE_iff, isStabilizingDARE_iff,
    riccatiStep_transpose_eq_kalmanCovarianceStep M P]
  refine and_congr_right fun hP ↦ and_congr_right fun _ ↦ ?_
  have hP_symm : P.IsSymm := hP.isHermitian.isSymm
  have hgain_tr : (lqrGain M.Aᵀ M.Cᵀ M.covV P)ᵀ = steadyPredictorGain M P := by
    have hS_symm : (lqrControlHessian M.Cᵀ M.covV P).IsSymm :=
      isSymm_lqrControlHessian M.Cᵀ hV hP_symm
    have hS_eq : lqrControlHessian M.Cᵀ M.covV P = M.C * P * M.Cᵀ + M.covV := by
      rw [lqrControlHessian_def, transpose_transpose, add_comm]
    rw [lqrGain_def, transpose_mul, transpose_mul, transpose_mul, transpose_transpose,
      transpose_transpose, hP_symm.eq, hS_symm.inv.eq, hS_eq, steadyPredictorGain_def,
      steadyFilterGain_def, kalmanFilterGain_def]
    simp only [Matrix.mul_assoc]
  have hcl_tr : (M.Aᵀ - M.Cᵀ * lqrGain M.Aᵀ M.Cᵀ M.covV P)ᵀ =
      M.A - steadyPredictorGain M P * M.C := by
    rw [transpose_sub, transpose_transpose, transpose_mul, transpose_transpose, hgain_tr]
  conv_lhs => rw [← isSchurStable_transpose_iff, hcl_tr]

/-- **Existence and uniqueness of the stabilizing Kalman predictor DARE solution**: if $\Sigma_v$
is positive definite, $(A_i, C_i)$ is detectable (`IsStabilizable M.Aᵀ M.Cᵀ`), and
$\Sigma_w = G G^\top$ with $(A_i^\top, G^\top)$ detectable, then there exists a unique matrix $P$
satisfying `IsKalmanPredictorDARE M P`. -/
theorem existsUnique_isKalmanPredictorDARE {nx nu nz nw : Type*} [Fintype nx] [DecidableEq nx]
    [Fintype nz] [DecidableEq nz] [Fintype nw] {M : DiscreteStateSpace nx nu nz}
    {G : Matrix nx nw ℝ} (hV : M.covV.PosDef) (hstab : IsStabilizable M.Aᵀ M.Cᵀ)
    (hW : M.covW = G * Gᵀ) (hdet : IsDetectable M.Aᵀ Gᵀ) :
    ∃! P : Matrix nx nx ℝ, IsKalmanPredictorDARE M P := by
  have hW' : M.covW = (Gᵀ)ᵀ * Gᵀ := by rwa [transpose_transpose]
  simpa only [isKalmanPredictorDARE_iff, hW'] using existsUnique_isStabilizingDARE hV hstab hdet

/-- Specialization of `existsUnique_isKalmanPredictorDARE` when $\Sigma_v \succ 0$, $(A_i, C_i)$ is
detectable, and $\Sigma_w \succ 0$ (since $\Sigma_w \succ 0$ factors via its invertible symmetric
square root, making $(A_i^\top, \Sigma_w^{1/2})$ observable and hence detectable). -/
theorem existsUnique_isKalmanPredictorDARE_of_posDef_covW {nx nu nz : Type*} [Fintype nx]
    [DecidableEq nx] [Fintype nz] [DecidableEq nz] {M : DiscreteStateSpace nx nu nz}
    (hV : M.covV.PosDef) (hdetC : IsDetectable M.A M.C) (hW : M.covW.PosDef) :
    ∃! P : Matrix nx nx ℝ, IsKalmanPredictorDARE M P := by
  obtain ⟨G, hGG⟩ := hW.exists_generalLinearGroup_mul_transpose_eq
  have hstab : IsStabilizable M.Aᵀ M.Cᵀ := isDetectable_iff_isStabilizable_transpose.mp hdetC
  have hobsG : IsObservable M.Aᵀ (G : Matrix nx nx ℝ)ᵀ := by
    rw [isObservable_iff_forall_eq_zero]
    intro x hx
    have h0 := hx 0
    rw [pow_zero, Matrix.mul_one] at h0
    have hTdet : (G : Matrix nx nx ℝ)ᵀ.det ≠ 0 := by
      rw [det_transpose]
      exact (Matrix.isUnit_iff_isUnit_det _).mp G.isUnit |>.ne_zero
    exact Matrix.mulVec_injective_of_isUnit
      ((Matrix.isUnit_iff_isUnit_det _).mpr (Ne.isUnit hTdet)) (by simpa using h0)
  exact existsUnique_isKalmanPredictorDARE hV hstab hGG.symm hobsG.isDetectable

end SteadyStateKalmanAndDARE

/-! ### Steady-State Kalman Predictor State Recursion and DARE Stationarity Bridge -/

section SteadyStatePredictorRecursion

/-- Steady-state one-step-ahead Kalman predictor state recursion $\hat{x}_{k+1|k,i}(P)$ evolving
from $\hat{x}_{1|0,i} = A_i \bar{x}_{0|i} + B_i u_0$ via
$\hat{x}_{k+2|k+1,i} = A_i \hat{x}_{k+1|k,i} + B_i u_{k+1} +
K_{p,i}(P)(z_k - C_i \hat{x}_{k+1|k,i})$, matching `ProbabilityTheory.predictedState` at DARE
stationarity. -/
noncomputable def steadyPredictorState {nx nu nz : Type*} [Fintype nx] [Fintype nu] [Fintype nz]
    [DecidableEq nz] (M : DiscreteStateSpace nx nu nz) (P : Matrix nx nx ℝ) (u : ℕ → nu → ℝ)
    (z : ℕ → nz → ℝ) : ℕ → nx → ℝ
  | 0 => M.A *ᵥ M.mean0 + M.B *ᵥ u 0
  | k + 1 => M.A *ᵥ steadyPredictorState M P u z k + M.B *ᵥ u (k + 1) +
      steadyPredictorGain M P *ᵥ (z k - M.C *ᵥ steadyPredictorState M P u z k)

/-- Definitional recursor form of `steadyPredictorState`. -/
lemma steadyPredictorState_def {nx nu nz : Type*} [Fintype nx] [Fintype nu] [Fintype nz]
    [DecidableEq nz] (M : DiscreteStateSpace nx nu nz) (P : Matrix nx nx ℝ) (u : ℕ → nu → ℝ)
    (z : ℕ → nz → ℝ) :
    steadyPredictorState M P u z =
      Nat.rec (M.A *ᵥ M.mean0 + M.B *ᵥ u 0) fun k xk ↦
        M.A *ᵥ xk + M.B *ᵥ u (k + 1) + steadyPredictorGain M P *ᵥ (z k - M.C *ᵥ xk) := by
  have _ := M
  funext k; induction k with | zero => rfl | succ k ih => simp [steadyPredictorState, ih]

@[simp, grind =]
lemma steadyPredictorState_zero {nx nu nz : Type*} [Fintype nx] [Fintype nu] [Fintype nz]
    [DecidableEq nz] (M : DiscreteStateSpace nx nu nz) (P : Matrix nx nx ℝ) (u : ℕ → nu → ℝ)
    (z : ℕ → nz → ℝ) :
    steadyPredictorState M P u z 0 = M.A *ᵥ M.mean0 + M.B *ᵥ u 0 := by rfl

@[simp, grind =]
lemma steadyPredictorState_succ {nx nu nz : Type*} [Fintype nx] [Fintype nu] [Fintype nz]
    [DecidableEq nz] (M : DiscreteStateSpace nx nu nz) (P : Matrix nx nx ℝ) (u : ℕ → nu → ℝ)
    (z : ℕ → nz → ℝ) (k : ℕ) :
    steadyPredictorState M P u z (k + 1) =
      M.A *ᵥ steadyPredictorState M P u z k + M.B *ᵥ u (k + 1) +
        steadyPredictorGain M P *ᵥ (z k - M.C *ᵥ steadyPredictorState M P u z k) := by rfl

/-- Steady-state filtered state recursion $\hat{x}_{k|k,i}(P)$ initialized at `M.mean0` and
updated via the constant Kalman filter gain `steadyFilterGain M P`. -/
noncomputable def steadyFilteredState {nx nu nz : Type*} [Fintype nx] [Fintype nu] [Fintype nz]
    [DecidableEq nz] (M : DiscreteStateSpace nx nu nz) (P : Matrix nx nx ℝ) (u : ℕ → nu → ℝ)
    (z : ℕ → nz → ℝ) : ℕ → nx → ℝ
  | 0 => M.mean0
  | k + 1 =>
      steadyPredictorState M P u z k +
        steadyFilterGain M P *ᵥ (z k - M.C *ᵥ steadyPredictorState M P u z k)

/-- Definitional recursor form of `steadyFilteredState`. -/
lemma steadyFilteredState_def {nx nu nz : Type*} [Fintype nx] [Fintype nu] [Fintype nz]
    [DecidableEq nz] (M : DiscreteStateSpace nx nu nz) (P : Matrix nx nx ℝ) (u : ℕ → nu → ℝ)
    (z : ℕ → nz → ℝ) :
    steadyFilteredState M P u z =
      Nat.rec M.mean0 fun k _ ↦
        steadyPredictorState M P u z k +
          steadyFilterGain M P *ᵥ (z k - M.C *ᵥ steadyPredictorState M P u z k) := by
  have _ := M
  funext k; cases k <;> simp [steadyFilteredState]

@[simp, grind =]
lemma steadyFilteredState_zero {nx nu nz : Type*} [Fintype nx] [Fintype nu] [Fintype nz]
    [DecidableEq nz] (M : DiscreteStateSpace nx nu nz) (P : Matrix nx nx ℝ) (u : ℕ → nu → ℝ)
    (z : ℕ → nz → ℝ) :
    steadyFilteredState M P u z 0 = M.mean0 := by rfl

@[simp, grind =]
lemma steadyFilteredState_succ {nx nu nz : Type*} [Fintype nx] [Fintype nu] [Fintype nz]
    [DecidableEq nz] (M : DiscreteStateSpace nx nu nz) (P : Matrix nx nx ℝ) (u : ℕ → nu → ℝ)
    (z : ℕ → nz → ℝ) (k : ℕ) :
    steadyFilteredState M P u z (k + 1) =
      steadyPredictorState M P u z k +
        steadyFilterGain M P *ᵥ (z k - M.C *ᵥ steadyPredictorState M P u z k) := by rfl

/-- Time-update relation $\hat{x}_{k+1|k,i}(P) = A_i \hat{x}_{k|k,i}(P) + B_i u_k$ linking
`steadyPredictorState` and `steadyFilteredState`. -/
theorem steadyPredictorState_eq_timeUpdate {nx nu nz : Type*} [Fintype nx] [Fintype nu]
    [Fintype nz] [DecidableEq nz] (M : DiscreteStateSpace nx nu nz) (P : Matrix nx nx ℝ)
    (u : ℕ → nu → ℝ) (z : ℕ → nz → ℝ) (k : ℕ) :
    steadyPredictorState M P u z k = M.A *ᵥ steadyFilteredState M P u z k + M.B *ᵥ u k := by
  cases k with
  | zero => simp [steadyPredictorState_zero M, steadyFilteredState_zero M]
  | succ k =>
    rw [steadyPredictorState_succ M, steadyFilteredState_succ M, mulVec_add,
      steadyPredictorGain_def, mulVec_mulVec]
    abel

/-- When `M.cov0` equals the steady-state filtered covariance `kalmanMeasUpdateCov M.C M.covV P`
for a DARE fixed point `P`, `M` is covariance well-posed provided `P ⪰ 0`, `M.covW ⪰ 0`, and
`M.covV ≻ 0`. -/
theorem isWellPosed_of_kalmanMeasUpdateCov {nx nu nz : Type*} [Fintype nx] [DecidableEq nx]
    [Fintype nz] [DecidableEq nz] {M : DiscreteStateSpace nx nu nz} {P : Matrix nx nx ℝ}
    (hP : P.PosSemidef) (hW : M.covW.PosSemidef) (hV : M.covV.PosDef)
    (hcov0 : M.cov0 = kalmanMeasUpdateCov M.C M.covV P) :
    M.IsWellPosed :=
  ⟨hcov0 ▸ posSemidef_kalmanMeasUpdateCov M.C hP hV, hW, hV⟩

/-- **DARE predicted-covariance stationarity**: if `M.cov0` is initialized at the steady-state
filtered covariance `kalmanMeasUpdateCov M.C M.covV P` and `P` solves the forward Riccati
fixed-point equation `kalmanCovarianceStep M.A M.C M.covW M.covV P = P`, then the time-varying
predicted error covariance `predictedCov` equals `P` at every step `k : ℕ`. -/
theorem predictedCov_eq_of_kalmanCovarianceStep {nx nu nz : Type*} [Fintype nx]
    [DecidableEq nx] [Fintype nz] [DecidableEq nz] {M : DiscreteStateSpace nx nu nz}
    {P : Matrix nx nx ℝ} (hcov0 : M.cov0 = kalmanMeasUpdateCov M.C M.covV P)
    (hdare : kalmanCovarianceStep M.A M.C M.covW M.covV P = P) (k : ℕ) :
    predictedCov M.cov0 (fun _ ↦ M.A) (fun _ ↦ 1) (fun _ ↦ M.covW)
      (fun _ ↦ M.C) (fun _ ↦ M.covV) k = P := by
  have h1W : (1 : Matrix nx nx ℝ) * M.covW * (1 : Matrix nx nx ℝ)ᵀ = M.covW := by
    rw [transpose_one, Matrix.one_mul, Matrix.mul_one]
  induction k with
  | zero =>
    rw [predictedCov_apply, filteredCov_zero, hcov0,
      ← kalmanCovarianceStep_eq_timeUpdate_measUpdate,
      h1W, hdare]
  | succ k ih =>
    rw [predictedCov_succ_eq_kalmanCovarianceStep, ih, h1W, hdare]

/-- Specialization of `predictedCov_eq_of_kalmanCovarianceStep` for `IsKalmanPredictorDARE M P`. -/
theorem predictedCov_eq_of_isKalmanPredictorDARE {nx nu nz : Type*} [Fintype nx]
    [DecidableEq nx] [Fintype nz] [DecidableEq nz] {M : DiscreteStateSpace nx nu nz}
    {P : Matrix nx nx ℝ} (hV : M.covV.IsSymm)
    (hcov0 : M.cov0 = kalmanMeasUpdateCov M.C M.covV P)
    (hdare : IsKalmanPredictorDARE M P) (k : ℕ) :
    predictedCov M.cov0 (fun _ ↦ M.A) (fun _ ↦ 1) (fun _ ↦ M.covW)
      (fun _ ↦ M.C) (fun _ ↦ M.covV) k = P :=
  predictedCov_eq_of_kalmanCovarianceStep hcov0
    ((isKalmanPredictorDARE_iff_kalmanCovarianceStep hV).mp hdare).2.1 k

/-- Under DARE stationarity, `filteredCov` remains equal to `kalmanMeasUpdateCov M.C M.covV P`
at every step `k : ℕ`. -/
theorem filteredCov_eq_of_kalmanCovarianceStep {nx nu nz : Type*} [Fintype nx]
    [DecidableEq nx] [Fintype nz] [DecidableEq nz] {M : DiscreteStateSpace nx nu nz}
    {P : Matrix nx nx ℝ} (hcov0 : M.cov0 = kalmanMeasUpdateCov M.C M.covV P)
    (hdare : kalmanCovarianceStep M.A M.C M.covW M.covV P = P) (k : ℕ) :
    filteredCov M.cov0 (fun _ ↦ M.A) (fun _ ↦ 1) (fun _ ↦ M.covW)
      (fun _ ↦ M.C) (fun _ ↦ M.covV) k = kalmanMeasUpdateCov M.C M.covV P := by
  cases k with
  | zero => rw [filteredCov_zero, hcov0]
  | succ k => rw [filteredCov_succ, predictedCov_eq_of_kalmanCovarianceStep hcov0 hdare k]

/-- Under DARE stationarity, the sequential innovation covariance `seqInnovCov` equals
`steadyInnovCov M P` at every step `k : ℕ`. -/
theorem seqInnovCov_eq_steadyInnovCov {nx nu nz : Type*} [Fintype nx]
    [DecidableEq nx] [Fintype nz] [DecidableEq nz] {M : DiscreteStateSpace nx nu nz}
    {P : Matrix nx nx ℝ} (hcov0 : M.cov0 = kalmanMeasUpdateCov M.C M.covV P)
    (hdare : kalmanCovarianceStep M.A M.C M.covW M.covV P = P) (k : ℕ) :
    seqInnovCov M.cov0 (fun _ ↦ M.A) (fun _ ↦ 1) (fun _ ↦ M.covW)
      (fun _ ↦ M.C) (fun _ ↦ M.covV) k = steadyInnovCov M P := by
  ext i j
  rw [seqInnovCov_apply, predictedCov_eq_of_kalmanCovarianceStep hcov0 hdare k,
    steadyInnovCov_apply]

/-- Under DARE stationarity, the sequential Kalman filter gain `seqKalmanGain` equals
`steadyFilterGain M P` at every step `k : ℕ`. -/
theorem seqKalmanGain_eq_steadyFilterGain {nx nu nz : Type*} [Fintype nx]
    [DecidableEq nx] [Fintype nz] [DecidableEq nz] {M : DiscreteStateSpace nx nu nz}
    {P : Matrix nx nx ℝ} (hcov0 : M.cov0 = kalmanMeasUpdateCov M.C M.covV P)
    (hdare : kalmanCovarianceStep M.A M.C M.covW M.covV P = P) (k : ℕ) :
    seqKalmanGain M.cov0 (fun _ ↦ M.A) (fun _ ↦ 1) (fun _ ↦ M.covW)
      (fun _ ↦ M.C) (fun _ ↦ M.covV) k = steadyFilterGain M P := by
  ext i j
  rw [seqKalmanGain_apply, predictedCov_eq_of_kalmanCovarianceStep hcov0 hdare k,
    steadyFilterGain_apply]

/-- Under DARE stationarity, the time-varying `filteredState` and `predictedState` sequences
coincide with `steadyFilteredState M P u z` and `steadyPredictorState M P u z` for all `k`. -/
theorem filteredState_and_predictedState_eq_steady {nx nu nz : Type*} [Fintype nx]
    [DecidableEq nx] [Fintype nu] [Fintype nz] [DecidableEq nz]
    {M : DiscreteStateSpace nx nu nz} {P : Matrix nx nx ℝ}
    (hcov0 : M.cov0 = kalmanMeasUpdateCov M.C M.covV P)
    (hdare : kalmanCovarianceStep M.A M.C M.covW M.covV P = P)
    (u : ℕ → nu → ℝ) (z : ℕ → nz → ℝ) (k : ℕ) :
    filteredState M.mean0 M.cov0 (fun _ ↦ M.A) (fun _ ↦ M.B) u (fun _ ↦ 1)
        (fun _ ↦ M.covW) (fun _ ↦ M.C) (fun _ ↦ M.covV) z k =
        steadyFilteredState M P u z k ∧
      predictedState M.mean0 M.cov0 (fun _ ↦ M.A) (fun _ ↦ M.B) u (fun _ ↦ 1)
        (fun _ ↦ M.covW) (fun _ ↦ M.C) (fun _ ↦ M.covV) z k =
        steadyPredictorState M P u z k := by
  induction k with
  | zero =>
    refine ⟨rfl, ?_⟩
    rw [predictedState_apply, filteredState_zero, steadyPredictorState_zero]
  | succ k ih =>
    have hfilt : filteredState M.mean0 M.cov0 (fun _ ↦ M.A) (fun _ ↦ M.B) u (fun _ ↦ 1)
        (fun _ ↦ M.covW) (fun _ ↦ M.C) (fun _ ↦ M.covV) z (k + 1) =
        steadyFilteredState M P u z (k + 1) := by
      rw [filteredState_succ, seqInnovation_apply, ih.2,
        seqKalmanGain_eq_steadyFilterGain hcov0 hdare k, steadyFilteredState_succ]
    refine ⟨hfilt, ?_⟩
    rw [predictedState_apply, hfilt, steadyPredictorState_eq_timeUpdate]

/-- Under DARE stationarity, `predictedState` coincides with `steadyPredictorState M P u z` at
every step `k : ℕ`. -/
theorem predictedState_eq_steadyPredictorState {nx nu nz : Type*} [Fintype nx]
    [DecidableEq nx] [Fintype nu] [Fintype nz] [DecidableEq nz]
    {M : DiscreteStateSpace nx nu nz} {P : Matrix nx nx ℝ}
    (hcov0 : M.cov0 = kalmanMeasUpdateCov M.C M.covV P)
    (hdare : kalmanCovarianceStep M.A M.C M.covW M.covV P = P)
    (u : ℕ → nu → ℝ) (z : ℕ → nz → ℝ) (k : ℕ) :
    predictedState M.mean0 M.cov0 (fun _ ↦ M.A) (fun _ ↦ M.B) u (fun _ ↦ 1)
      (fun _ ↦ M.covW) (fun _ ↦ M.C) (fun _ ↦ M.covV) z k =
      steadyPredictorState M P u z k :=
  (filteredState_and_predictedState_eq_steady hcov0 hdare u z k).2

/-- **Measurement-epoch shift bridge**: any sequence `xHat : ℕ → nx → ℝ` satisfying the direct
one-step predictor recursion $\hat{x}_{0|i} = \bar{x}_{0|i}$ and
$\hat{x}_{k+1|i} = A_i \hat{x}_{k|i} + B_i u_k + K_{p,i}(P)(y_k - C_i \hat{x}_{k|i})$
(`Body.tex` line 229 with predictor gain `steadyPredictorGain M P`) agrees for all $k \ge 0$ with
`steadyPredictorState` initialized after assimilating $y_0$ along the shifted observation sequence
`fun t ↦ y (t + 1)`. -/
theorem directPredictorRecursion_succ_eq_steadyPredictorState {nx nu nz : Type*} [Fintype nx]
    [Fintype nu] [Fintype nz] [DecidableEq nz] (M : DiscreteStateSpace nx nu nz)
    (P : Matrix nx nx ℝ) (u : ℕ → nu → ℝ) (y : ℕ → nz → ℝ) (xHat : ℕ → nx → ℝ)
    (hx0 : xHat 0 = M.mean0)
    (hx_succ : ∀ k, xHat (k + 1) = M.A *ᵥ xHat k + M.B *ᵥ u k +
      steadyPredictorGain M P *ᵥ (y k - M.C *ᵥ xHat k)) (k : ℕ) :
    xHat (k + 1) = steadyPredictorState
      { M with mean0 := M.mean0 + steadyFilterGain M P *ᵥ (y 0 - M.C *ᵥ M.mean0) }
      P u (fun t ↦ y (t + 1)) k := by
  let M' : DiscreteStateSpace nx nu nz :=
    { M with mean0 := M.mean0 + steadyFilterGain M P *ᵥ (y 0 - M.C *ᵥ M.mean0) }
  induction k with
  | zero =>
    rw [hx_succ 0, hx0, steadyPredictorState_zero]
    dsimp only [M']
    rw [mulVec_add, steadyPredictorGain_def, mulVec_mulVec]
    abel
  | succ k ih =>
    rw [hx_succ (k + 1), ih, steadyPredictorState_succ]
    rfl

end SteadyStatePredictorRecursion

/-! ### Multiple-Model Kalman Filter (MMKF) Posterior and Innovation Factorization -/

section MMKFPosterior

/-- Single-step Gaussian innovation likelihood density $f_{y_k \mid Y_{k-1}, i}(y_k)$ under mode
`M` at predicted covariance `P`, predicted state `xPred`, and observation `y`, defined as
`TauCeti.Probability.multivariateGaussianPDFReal` centered at $C_i \hat{x}_{k|k-1,i}$ with
innovation covariance $\Sigma_{y|i}(P) = C_i P C_i^\top + \Sigma_v$. -/
noncomputable def modeStepLikelihood {nx nu nz : Type*} [Fintype nx] [Fintype nz] [DecidableEq nz]
    (M : DiscreteStateSpace nx nu nz) (P : Matrix nx nx ℝ) (xPred : nx → ℝ) (y : nz → ℝ) : ℝ :=
  multivariateGaussianPDFReal (toLp 2 (M.C *ᵥ xPred)) (steadyInnovCov M P) (toLp 2 y)

/-- Definitional unfolding of `modeStepLikelihood`. -/
lemma modeStepLikelihood_def {nx nu nz : Type*} [Fintype nx] [Fintype nz] [DecidableEq nz]
    (M : DiscreteStateSpace nx nu nz) (P : Matrix nx nx ℝ) (xPred : nx → ℝ) (y : nz → ℝ) :
    modeStepLikelihood M P xPred y =
      multivariateGaussianPDFReal (toLp 2 (M.C *ᵥ xPred)) (steadyInnovCov M P) (toLp 2 y) := by rfl

@[simp, grind =]
lemma modeStepLikelihood_apply {nx nu nz : Type*} [Fintype nx] [Fintype nz] [DecidableEq nz]
    (M : DiscreteStateSpace nx nu nz) (P : Matrix nx nx ℝ) (xPred : nx → ℝ) (y : nz → ℝ) :
    modeStepLikelihood M P xPred y =
      multivariateGaussianPDFReal (toLp 2 (M.C *ᵥ xPred)) (steadyInnovCov M P) (toLp 2 y) := by rfl

/-- Strict positivity of `modeStepLikelihood M P xPred y` whenever $P \succeq 0$ and
$\Sigma_v \succ 0$. -/
theorem modeStepLikelihood_pos {nx nu nz : Type*} [Fintype nx] [Fintype nz] [DecidableEq nz]
    {M : DiscreteStateSpace nx nu nz} {P : Matrix nx nx ℝ}
    (hP : P.PosSemidef) (hV : M.covV.PosDef) (xPred : nx → ℝ) (y : nz → ℝ) :
    0 < modeStepLikelihood M P xPred y := by
  have hS : (steadyInnovCov M P).PosDef := by
    rw [steadyInnovCov_def]; exact posDef_kalmanInnovCov M.C hP hV
  rw [modeStepLikelihood_def]
  exact multivariateGaussianPDFReal_pos hS.det_pos _ _

/-- Explicit Gaussian density formula for `modeStepLikelihood`:
$(2\pi)^{-n_z/2} (\det \Sigma_{y|i})^{-1/2} \exp\!\left(-\frac{1}{2} \eta^\top \Sigma_{y|i}^{-1}
\eta\right)$ with $\eta = y - C_i \hat{x}_{k|k-1,i}$. -/
theorem modeStepLikelihood_eq_exp {nx nu nz : Type*} [Fintype nx] [Fintype nz] [DecidableEq nz]
    (M : DiscreteStateSpace nx nu nz) (P : Matrix nx nx ℝ) (xPred : nx → ℝ) (y : nz → ℝ) :
    modeStepLikelihood M P xPred y =
      (2 * Real.pi) ^ (-(Fintype.card nz : ℝ) / 2) * (steadyInnovCov M P).det ^ (-(1 : ℝ) / 2) *
        Real.exp (-(1 / 2 : ℝ) *
          ((y - M.C *ᵥ xPred) ⬝ᵥ ((steadyInnovCov M P)⁻¹ *ᵥ (y - M.C *ᵥ xPred)))) := by
  rw [modeStepLikelihood_def, congrFun (multivariateGaussianPDFReal_def _ _) (toLp 2 y)]
  congr 2
  have hinner : ⟪toLp 2 y - toLp 2 (M.C *ᵥ xPred),
      (steadyInnovCov M P)⁻¹.toEuclideanLin (toLp 2 y - toLp 2 (M.C *ᵥ xPred))⟫ =
      (y - M.C *ᵥ xPred) ⬝ᵥ ((steadyInnovCov M P)⁻¹ *ᵥ (y - M.C *ᵥ xPred)) := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
      PiLp.sub_apply, dotProduct, mulVec]
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  rw [hinner]; ring

/-- Single-step Bayesian posterior mode probability update:
$p_{k+1}(i) = \frac{f_k(i)\, p_k(i)}{\sum_{j \in \Theta} f_k(j)\, p_k(j)}$. -/
noncomputable def mmkfBayesStep {Θ : Type*} [Fintype Θ] (p : Θ → ℝ) (lik : Θ → ℝ) (i : Θ) : ℝ :=
  lik i * p i / ∑ j : Θ, lik j * p j

/-- Definitional unfolding of `mmkfBayesStep`. -/
lemma mmkfBayesStep_def {Θ : Type*} [Fintype Θ] (p : Θ → ℝ) (lik : Θ → ℝ) :
    mmkfBayesStep p lik = fun i ↦ lik i * p i / ∑ j : Θ, lik j * p j := by rfl

@[simp, grind =] lemma mmkfBayesStep_apply {Θ : Type*} [Fintype Θ] (p : Θ → ℝ) (lik : Θ → ℝ)
    (i : Θ) : mmkfBayesStep p lik i = lik i * p i / ∑ j : Θ, lik j * p j := by rfl

/-- Explicit Gaussian residual density update formula for `mmkfBayesStep` (Eq. (14),
`Body.tex` lines 241–247), supporting heterogeneous mode state dimensions `nx : Θ → Type*`: the
normalization constant $(2\pi)^{-n_z / 2}$ cancels between numerator and denominator, yielding
$p_{k+1}(i) = \frac{\beta_i e^{-\alpha_i} p_k(i)}{\sum_j \beta_j e^{-\alpha_j} p_k(j)}$
with $\beta_j = (\det \Sigma_{y|j})^{-1/2}$ and
$\alpha_j = \frac{1}{2} (y - C_j \hat{x}_{k|k-1,j})^\top \Sigma_{y|j}^{-1}
(y - C_j \hat{x}_{k|k-1,j})$. -/
theorem mmkfBayesStep_modeStepLikelihood_eq_beta_exp {Θ : Type*} {nx : Θ → Type*}
    {nu nz : Type*} [∀ j, Fintype (nx j)] [Fintype nz] [DecidableEq nz] [Fintype Θ]
    (modes : ∀ j, DiscreteStateSpace (nx j) nu nz) (P : ∀ j, Matrix (nx j) (nx j) ℝ)
    (hP : ∀ j, (P j).PosSemidef) (hV : ∀ j, (modes j).covV.PosDef)
    (p : Θ → ℝ) (xPred : ∀ j, nx j → ℝ) (y : nz → ℝ) (i : Θ) :
    let S := fun j ↦ steadyInnovCov (modes j) (P j)
    let β := fun j ↦ (Real.sqrt (S j).det)⁻¹
    let α := fun j ↦ (1 / 2 : ℝ) * ((y - (modes j).C *ᵥ xPred j) ⬝ᵥ
      ((S j)⁻¹ *ᵥ (y - (modes j).C *ᵥ xPred j)))
    mmkfBayesStep p (fun j ↦ modeStepLikelihood (modes j) (P j) (xPred j) y) i =
      β i * Real.exp (-α i) * p i / ∑ j : Θ, β j * Real.exp (-α j) * p j := by
  intro S β α
  let c : ℝ := (2 * Real.pi) ^ (-(Fintype.card nz : ℝ) / 2)
  have hc : c ≠ 0 := (Real.rpow_pos_of_pos (by positivity) _).ne'
  have hdet : ∀ j : Θ, (S j).det ^ (-(1 : ℝ) / 2) = β j := fun j ↦ by
    have hS : (S j).PosDef := posDef_kalmanInnovCov (modes j).C (hP j) (hV j)
    rw [show (-(1 : ℝ) / 2) = -(1 / 2 : ℝ) by ring, Real.rpow_neg hS.det_pos.le,
      ← Real.sqrt_eq_rpow]
  have hterm : ∀ j : Θ,
      modeStepLikelihood (modes j) (P j) (xPred j) y * p j =
        c * (β j * Real.exp (-α j) * p j) := fun j ↦ by
    rw [modeStepLikelihood_eq_exp, hdet j, neg_mul]
    dsimp only [c, α, S]
    ring
  rw [mmkfBayesStep_apply, hterm i]
  simp_rw [hterm, ← Finset.mul_sum]
  exact mul_div_mul_left _ _ hc

/-- Multi-step Bayesian posterior mode probability recursion over a sequence of step likelihoods
`likSeq : ℕ → Θ → ℝ` starting from prior `p₀`. -/
noncomputable def mmkfPosterior {Θ : Type*} [Fintype Θ] (p₀ : Θ → ℝ) (likSeq : ℕ → Θ → ℝ) :
    ℕ → Θ → ℝ
  | 0 => p₀
  | k + 1 => mmkfBayesStep (mmkfPosterior p₀ likSeq k) (likSeq k)

/-- Structural recursion characterization of `mmkfPosterior`. -/
lemma mmkfPosterior_def {Θ : Type*} [Fintype Θ] (p₀ : Θ → ℝ) (likSeq : ℕ → Θ → ℝ) :
    mmkfPosterior p₀ likSeq = Nat.rec p₀ (fun k pk ↦ mmkfBayesStep pk (likSeq k)) := by
  funext k; induction k with | zero => rfl | succ k ih => simp [mmkfPosterior, ih]

@[simp, grind =] lemma mmkfPosterior_zero {Θ : Type*} [Fintype Θ] (p₀ : Θ → ℝ)
    (likSeq : ℕ → Θ → ℝ) : mmkfPosterior p₀ likSeq 0 = p₀ := by rfl

@[simp, grind =] lemma mmkfPosterior_succ {Θ : Type*} [Fintype Θ] (p₀ : Θ → ℝ)
    (likSeq : ℕ → Θ → ℝ) (k : ℕ) :
    mmkfPosterior p₀ likSeq (k + 1) = mmkfBayesStep (mmkfPosterior p₀ likSeq k) (likSeq k) := by rfl

private lemma mmkfBayesStep_denom_pos {Θ : Type*} [Fintype Θ] {p lik : Θ → ℝ}
    (hp_nn : ∀ i, 0 ≤ p i) (hp_sum : ∑ i : Θ, p i = 1) (hlik : ∀ i, 0 < lik i) :
    0 < ∑ j : Θ, lik j * p j := by
  have hex : ∃ i : Θ, 0 < p i := by
    by_contra! hall
    have h0 : ∑ i : Θ, p i = 0 := Finset.sum_eq_zero fun i _ ↦ le_antisymm (hall i) (hp_nn i)
    linarith
  obtain ⟨i₀, hi₀⟩ := hex
  exact Finset.sum_pos' (fun j _ ↦ mul_nonneg (hlik j).le (hp_nn j))
    ⟨i₀, Finset.mem_univ i₀, mul_pos (hlik i₀) hi₀⟩

/-- `mmkfBayesStep` preserves nonnegativity when prior weights are nonnegative and likelihoods are
strictly positive. -/
theorem mmkfBayesStep_nonneg {Θ : Type*} [Fintype Θ] {p lik : Θ → ℝ}
    (hp_nn : ∀ i, 0 ≤ p i) (hlik : ∀ i, 0 < lik i) (i : Θ) :
    0 ≤ mmkfBayesStep p lik i :=
  div_nonneg (mul_nonneg (hlik i).le (hp_nn i))
    (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hlik j).le (hp_nn j))

/-- `mmkfBayesStep` preserves strict positivity whenever `p` is a probability vector with `0 < p i`
and all step likelihoods are strictly positive. -/
theorem mmkfBayesStep_pos {Θ : Type*} [Fintype Θ] {p lik : Θ → ℝ}
    (hp_nn : ∀ j, 0 ≤ p j) (hp_sum : ∑ j : Θ, p j = 1) (hlik : ∀ j, 0 < lik j)
    {i : Θ} (hpi : 0 < p i) :
    0 < mmkfBayesStep p lik i :=
  div_pos (mul_pos (hlik i) hpi) (mmkfBayesStep_denom_pos hp_nn hp_sum hlik)

/-- `mmkfBayesStep` sums to `1` whenever `p` lies in the probability simplex and all step
likelihoods are strictly positive. -/
theorem sum_mmkfBayesStep_eq_one {Θ : Type*} [Fintype Θ] {p lik : Θ → ℝ}
    (hp_nn : ∀ i, 0 ≤ p i) (hp_sum : ∑ i : Θ, p i = 1) (hlik : ∀ i, 0 < lik i) :
    ∑ i : Θ, mmkfBayesStep p lik i = 1 := by
  simp only [mmkfBayesStep_apply, ← Finset.sum_div]
  exact div_self (mmkfBayesStep_denom_pos hp_nn hp_sum hlik).ne'

/-- At every step `k`, `mmkfPosterior p₀ likSeq k` remains in the probability simplex (`0 ≤ p_k(i)`
and `∑ i, p_k(i) = 1`) whenever `p₀` is in the probability simplex and step likelihoods are strictly
positive. -/
theorem mmkfPosterior_nonneg_and_sum_eq_one {Θ : Type*} [Fintype Θ] {p₀ : Θ → ℝ}
    {likSeq : ℕ → Θ → ℝ} (hp₀_nn : ∀ i, 0 ≤ p₀ i) (hp₀_sum : ∑ i : Θ, p₀ i = 1)
    (hlik : ∀ k i, 0 < likSeq k i) (k : ℕ) :
    (∀ i, 0 ≤ mmkfPosterior p₀ likSeq k i) ∧ ∑ i : Θ, mmkfPosterior p₀ likSeq k i = 1 := by
  induction k with
  | zero => exact ⟨hp₀_nn, hp₀_sum⟩
  | succ k ih =>
    exact ⟨mmkfBayesStep_nonneg ih.1 (hlik k), sum_mmkfBayesStep_eq_one ih.1 ih.2 (hlik k)⟩

/-- **Closed-form unnormalized product formula for `mmkfPosterior`**: after `K` steps,
$p_K(i) = \frac{p_0(i) \prod_{k=0}^{K-1} f_k(i)}{\sum_{j \in \Theta} p_0(j) \prod_{k=0}^{K-1}
f_k(j)}$, with strictly positive denominator. -/
theorem mmkfPosterior_eq_prod_div_sum {Θ : Type*} [Fintype Θ] {p₀ : Θ → ℝ}
    {likSeq : ℕ → Θ → ℝ} (hp₀_nn : ∀ i, 0 ≤ p₀ i) (hp₀_sum : ∑ i : Θ, p₀ i = 1)
    (hlik : ∀ k i, 0 < likSeq k i) (K : ℕ) (i : Θ) :
    (0 < ∑ j : Θ, p₀ j * ∏ k ∈ Finset.range K, likSeq k j) ∧
      mmkfPosterior p₀ likSeq K i =
        (p₀ i * ∏ k ∈ Finset.range K, likSeq k i) /
          ∑ j : Θ, p₀ j * ∏ k ∈ Finset.range K, likSeq k j := by
  induction K generalizing i with
  | zero =>
    refine ⟨?_, ?_⟩
    · simp only [Finset.range_zero, Finset.prod_empty, mul_one, hp₀_sum, zero_lt_one]
    · simp only [Finset.range_zero, Finset.prod_empty, mul_one, hp₀_sum, div_one,
        mmkfPosterior_zero]
  | succ K ih =>
    have hdenK : 0 < ∑ j : Θ, p₀ j * ∏ k ∈ Finset.range K, likSeq k j := (ih i).1
    have hprod_pos : ∀ j : Θ, 0 < ∏ k ∈ Finset.range (K + 1), likSeq k j :=
      fun j ↦ Finset.prod_pos fun k _ ↦ hlik k j
    have hden_succ : 0 < ∑ j : Θ, p₀ j * ∏ k ∈ Finset.range (K + 1), likSeq k j := by
      have hex : ∃ j : Θ, 0 < p₀ j := by
        by_contra! hall
        have h0 : ∑ j : Θ, p₀ j = 0 := Finset.sum_eq_zero fun j _ ↦ le_antisymm (hall j) (hp₀_nn j)
        linarith
      obtain ⟨j₀, hj₀⟩ := hex
      exact Finset.sum_pos' (fun j _ ↦ mul_nonneg (hp₀_nn j) (hprod_pos j).le)
        ⟨j₀, Finset.mem_univ j₀, mul_pos hj₀ (hprod_pos j₀)⟩
    refine ⟨hden_succ, ?_⟩
    rw [mmkfPosterior_succ, mmkfBayesStep_apply, (ih i).2]
    have hsum_eq : (∑ j : Θ, likSeq K j * mmkfPosterior p₀ likSeq K j) =
        (∑ j : Θ, p₀ j * ∏ k ∈ Finset.range (K + 1), likSeq k j) /
          ∑ j : Θ, p₀ j * ∏ k ∈ Finset.range K, likSeq k j := by
      have hterm : ∀ j : Θ, likSeq K j * mmkfPosterior p₀ likSeq K j =
          (p₀ j * ∏ k ∈ Finset.range (K + 1), likSeq k j) /
            ∑ m : Θ, p₀ m * ∏ k ∈ Finset.range K, likSeq k m := fun j ↦ by
        rw [(ih j).2, Finset.prod_range_succ, mul_div_assoc']; congr 1; ring
      simp_rw [hterm, ← Finset.sum_div]
    rw [hsum_eq, mul_div_assoc', div_div_div_cancel_right₀ hdenK.ne', Finset.prod_range_succ]
    congr 1; ring

/-- Strict positivity of `mmkfPosterior p₀ likSeq K i` whenever `0 < p₀ i`. -/
theorem mmkfPosterior_pos {Θ : Type*} [Fintype Θ] {p₀ : Θ → ℝ} {likSeq : ℕ → Θ → ℝ}
    (hp₀_nn : ∀ j, 0 ≤ p₀ j) (hp₀_sum : ∑ j : Θ, p₀ j = 1) (hlik : ∀ k j, 0 < likSeq k j)
    {i : Θ} (hp₀i : 0 < p₀ i) (K : ℕ) :
    0 < mmkfPosterior p₀ likSeq K i := by
  obtain ⟨hden, heq⟩ := mmkfPosterior_eq_prod_div_sum hp₀_nn hp₀_sum hlik K i
  rw [heq]
  exact div_pos (mul_pos hp₀i (Finset.prod_pos fun k _ ↦ hlik k i)) hden

/-- Time-varying Kalman filter step likelihood sequence along measurements `z : ℕ → nz → ℝ`. -/
noncomputable def kalmanLikelihoodSeq {nx nu nz : Type*} [Fintype nx] [DecidableEq nx]
    [Fintype nu] [Fintype nz] [DecidableEq nz] (M : DiscreteStateSpace nx nu nz)
    (u : ℕ → nu → ℝ) (z : ℕ → nz → ℝ) (k : ℕ) : ℝ :=
  modeStepLikelihood M
    (predictedCov M.cov0 (fun _ ↦ M.A) (fun _ ↦ 1) (fun _ ↦ M.covW) (fun _ ↦ M.C) (fun _ ↦ M.covV)
      k)
    (predictedState M.mean0 M.cov0 (fun _ ↦ M.A) (fun _ ↦ M.B) u (fun _ ↦ 1) (fun _ ↦ M.covW)
      (fun _ ↦ M.C) (fun _ ↦ M.covV) z k) (z k)

/-- Definitional unfolding of `kalmanLikelihoodSeq`. -/
lemma kalmanLikelihoodSeq_def {nx nu nz : Type*} [Fintype nx] [DecidableEq nx]
    [Fintype nu] [Fintype nz] [DecidableEq nz] (M : DiscreteStateSpace nx nu nz)
    (u : ℕ → nu → ℝ) (z : ℕ → nz → ℝ) :
    kalmanLikelihoodSeq M u z = fun k ↦ modeStepLikelihood M
      (predictedCov M.cov0 (fun _ ↦ M.A) (fun _ ↦ 1) (fun _ ↦ M.covW) (fun _ ↦ M.C)
        (fun _ ↦ M.covV) k)
      (predictedState M.mean0 M.cov0 (fun _ ↦ M.A) (fun _ ↦ M.B) u (fun _ ↦ 1) (fun _ ↦ M.covW)
        (fun _ ↦ M.C) (fun _ ↦ M.covV) z k) (z k) := by rfl

@[simp, grind =]
lemma kalmanLikelihoodSeq_apply {nx nu nz : Type*} [Fintype nx] [DecidableEq nx]
    [Fintype nu] [Fintype nz] [DecidableEq nz] (M : DiscreteStateSpace nx nu nz)
    (u : ℕ → nu → ℝ) (z : ℕ → nz → ℝ) (k : ℕ) :
    kalmanLikelihoodSeq M u z k = modeStepLikelihood M
      (predictedCov M.cov0 (fun _ ↦ M.A) (fun _ ↦ 1) (fun _ ↦ M.covW) (fun _ ↦ M.C)
        (fun _ ↦ M.covV) k)
      (predictedState M.mean0 M.cov0 (fun _ ↦ M.A) (fun _ ↦ M.B) u (fun _ ↦ 1) (fun _ ↦ M.covW)
        (fun _ ↦ M.C) (fun _ ↦ M.covV) z k) (z k) := by rfl

/-- Under DARE stationarity, `kalmanLikelihoodSeq M u z k` reduces to the constant-covariance
steady-state step likelihood `modeStepLikelihood M P (steadyPredictorState M P u z k) (z k)`. -/
theorem kalmanLikelihoodSeq_eq_modeStepLikelihood {nx nu nz : Type*} [Fintype nx]
    [DecidableEq nx] [Fintype nu] [Fintype nz] [DecidableEq nz]
    {M : DiscreteStateSpace nx nu nz} {P : Matrix nx nx ℝ}
    (hcov0 : M.cov0 = kalmanMeasUpdateCov M.C M.covV P)
    (hdare : kalmanCovarianceStep M.A M.C M.covW M.covV P = P)
    (u : ℕ → nu → ℝ) (z : ℕ → nz → ℝ) (k : ℕ) :
    kalmanLikelihoodSeq M u z k =
      modeStepLikelihood M P (steadyPredictorState M P u z k) (z k) := by
  rw [kalmanLikelihoodSeq_apply, predictedCov_eq_of_kalmanCovarianceStep hcov0 hdare k,
    predictedState_eq_steadyPredictorState hcov0 hdare u z k]

/-- Strict positivity of every `kalmanLikelihoodSeq M u z k` when `M.IsWellPosed`. -/
theorem kalmanLikelihoodSeq_pos {nx nu nz : Type*} [Fintype nx] [DecidableEq nx]
    [Fintype nu] [Fintype nz] [DecidableEq nz] {M : DiscreteStateSpace nx nu nz}
    (hM : M.IsWellPosed) (u : ℕ → nu → ℝ) (z : ℕ → nz → ℝ) (k : ℕ) :
    0 < kalmanLikelihoodSeq M u z k :=
  modeStepLikelihood_pos
    (posSemidef_predictedCov (fun _ ↦ M.A) (fun _ ↦ 1) (fun _ ↦ M.C) hM.isWellPosedStateSpaceCov k)
    hM.2.2 _ _

/-- **Sequential innovation density factorization**: the product of one-step Gaussian likelihoods
`kalmanLikelihoodSeq M u z k` over $0 \le k < K$ equals `Real.exp` of the exact joint Gaussian
innovation log-likelihood `stateSpaceInnovLogLikelihood` of $(z_0, \dots, z_{K-1})$. -/
theorem prod_kalmanLikelihoodSeq_eq_exp_stateSpaceInnovLogLikelihood {nx nu nz : Type*}
    [Fintype nx] [DecidableEq nx] [Fintype nu] [Fintype nz] [DecidableEq nz]
    {M : DiscreteStateSpace nx nu nz} (hM : M.IsWellPosed) (u : ℕ → nu → ℝ) (z : ℕ → nz → ℝ)
    (K : ℕ) :
    (∏ k ∈ Finset.range K, kalmanLikelihoodSeq M u z k) =
      Real.exp (stateSpaceInnovLogLikelihood M.mean0 M.cov0 (fun _ ↦ M.A) (fun _ ↦ M.B) u
        (fun _ ↦ 1) (fun _ ↦ M.covW) (fun _ ↦ M.C) (fun _ ↦ M.covV) z K) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.prod_range_succ, stateSpaceInnovLogLikelihood_succ, Real.exp_add, ← ih]
    congr 1
    have hS : (seqInnovCov M.cov0 (fun _ ↦ M.A) (fun _ ↦ 1) (fun _ ↦ M.covW) (fun _ ↦ M.C)
        (fun _ ↦ M.covV) K).PosDef :=
      posDef_seqInnovCov (fun _ ↦ M.A) (fun _ ↦ 1) (fun _ ↦ M.C) hM.isWellPosedStateSpaceCov K
    rw [kalmanLikelihoodSeq_apply, modeStepLikelihood_eq_exp, gaussianInnovLogLikelihoodStep_def]
    set S := seqInnovCov M.cov0 (fun _ ↦ M.A) (fun _ ↦ 1) (fun _ ↦ M.covW) (fun _ ↦ M.C)
      (fun _ ↦ M.covV) K
    set e := seqInnovation M.mean0 M.cov0 (fun _ ↦ M.A) (fun _ ↦ M.B) u (fun _ ↦ 1)
      (fun _ ↦ M.covW) (fun _ ↦ M.C) (fun _ ↦ M.covV) z K
    have hpi_pos : 0 < 2 * Real.pi := by positivity
    have hdet_pos : 0 < S.det := hS.det_pos
    have hpow : (2 * Real.pi) ^ (-(Fintype.card nz : ℝ) / 2) =
        Real.exp (-(1 / 2 : ℝ) * ((Fintype.card nz : ℝ) * Real.log (2 * Real.pi))) := by
      rw [Real.rpow_def_of_pos hpi_pos]; congr 1; ring
    have hdet_pow : S.det ^ (-(1 : ℝ) / 2) = Real.exp (-(1 / 2 : ℝ) * Real.log S.det) := by
      rw [Real.rpow_def_of_pos hdet_pos]; congr 1; ring
    change (2 * Real.pi) ^ (-(Fintype.card nz : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2) *
        Real.exp (-(1 / 2 : ℝ) * (e ⬝ᵥ (S⁻¹ *ᵥ e))) =
      Real.exp (-(1 / 2 : ℝ) *
        ((Fintype.card nz : ℝ) * Real.log (2 * Real.pi) + Real.log S.det + (e ⬝ᵥ (S⁻¹ *ᵥ e))))
    rw [hpow, hdet_pow, ← Real.exp_add, ← Real.exp_add]
    congr 1; ring

/-- **MMKF sequential-to-horizon Bayes equivalence**: in any multi-mode family
`modes : ∀ j, DiscreteStateSpace (nx j) nu nz` of well-posed modes (possibly with heterogeneous
mode state dimensions), the sequential MMKF posterior after `K` steps equals the joint horizon
innovation log-likelihood Bayes posterior
$\frac{p_0(i) \exp(\mathcal{L}_K(i))}{\sum_j p_0(j) \exp(\mathcal{L}_K(j))}$. -/
theorem mmkfPosterior_eq_exp_stateSpaceInnovLogLikelihood {Θ : Type*} {nx : Θ → Type*}
    {nu nz : Type*} [∀ j, Fintype (nx j)] [∀ j, DecidableEq (nx j)] [Fintype nu] [Fintype nz]
    [DecidableEq nz] [Fintype Θ] {modes : ∀ j, DiscreteStateSpace (nx j) nu nz}
    (hmodes : ∀ i, (modes i).IsWellPosed) {p₀ : Θ → ℝ} (hp₀_nn : ∀ i, 0 ≤ p₀ i)
    (hp₀_sum : ∑ i : Θ, p₀ i = 1) (u : ℕ → nu → ℝ) (z : ℕ → nz → ℝ) (K : ℕ) (i : Θ) :
    mmkfPosterior p₀ (fun k j ↦ kalmanLikelihoodSeq (modes j) u z k) K i =
      (p₀ i * Real.exp (stateSpaceInnovLogLikelihood (modes i).mean0 (modes i).cov0
        (fun _ ↦ (modes i).A) (fun _ ↦ (modes i).B) u (fun _ ↦ 1) (fun _ ↦ (modes i).covW)
        (fun _ ↦ (modes i).C) (fun _ ↦ (modes i).covV) z K)) /
      ∑ j : Θ, p₀ j * Real.exp (stateSpaceInnovLogLikelihood (modes j).mean0 (modes j).cov0
        (fun _ ↦ (modes j).A) (fun _ ↦ (modes j).B) u (fun _ ↦ 1) (fun _ ↦ (modes j).covW)
        (fun _ ↦ (modes j).C) (fun _ ↦ (modes j).covV) z K) := by
  have hlik : ∀ k j, 0 < kalmanLikelihoodSeq (modes j) u z k :=
    fun k j ↦ kalmanLikelihoodSeq_pos (hmodes j) u z k
  rw [(mmkfPosterior_eq_prod_div_sum hp₀_nn hp₀_sum hlik K i).2]
  simp_rw [fun j ↦ prod_kalmanLikelihoodSeq_eq_exp_stateSpaceInnovLogLikelihood (hmodes j) u z K]

/-- **DARE-stationary MMKF posterior equivalence**: when each mode `modes j` (with possibly
heterogeneous state dimension `nx j`) is initialized at the steady-state filtered covariance
`kalmanMeasUpdateCov (modes j).C (modes j).covV (P j)` for a Riccati fixed point `P j`, the
time-varying `kalmanLikelihoodSeq` MMKF posterior coincides identically with the constant-covariance
`steadyPredictorState` MMKF posterior. -/
theorem mmkfPosterior_eq_steadyState {Θ : Type*} {nx : Θ → Type*} {nu nz : Type*}
    [∀ j, Fintype (nx j)] [∀ j, DecidableEq (nx j)] [Fintype nu] [Fintype nz] [DecidableEq nz]
    [Fintype Θ] {modes : ∀ j, DiscreteStateSpace (nx j) nu nz}
    {P : ∀ j, Matrix (nx j) (nx j) ℝ}
    (hcov0 : ∀ j, (modes j).cov0 = kalmanMeasUpdateCov (modes j).C (modes j).covV (P j))
    (hdare : ∀ j,
      kalmanCovarianceStep (modes j).A (modes j).C (modes j).covW (modes j).covV (P j) = P j)
    (p₀ : Θ → ℝ) (u : ℕ → nu → ℝ) (z : ℕ → nz → ℝ) (K : ℕ) (i : Θ) :
    mmkfPosterior p₀ (fun k j ↦ kalmanLikelihoodSeq (modes j) u z k) K i =
      mmkfPosterior p₀
        (fun k j ↦ modeStepLikelihood (modes j) (P j)
          (steadyPredictorState (modes j) (P j) u z k) (z k)) K i := by
  congr 1; funext k j
  exact kalmanLikelihoodSeq_eq_modeStepLikelihood (hcov0 j) (hdare j) u z k

/-- Specialization of `mmkfPosterior_eq_steadyState` taking `IsKalmanPredictorDARE (modes j) (P j)`
and symmetry of `(modes j).covV` directly. -/
theorem mmkfPosterior_eq_steadyState_of_isKalmanPredictorDARE {Θ : Type*} {nx : Θ → Type*}
    {nu nz : Type*} [∀ j, Fintype (nx j)] [∀ j, DecidableEq (nx j)] [Fintype nu] [Fintype nz]
    [DecidableEq nz] [Fintype Θ] {modes : ∀ j, DiscreteStateSpace (nx j) nu nz}
    {P : ∀ j, Matrix (nx j) (nx j) ℝ} (hV : ∀ j, (modes j).covV.IsSymm)
    (hcov0 : ∀ j, (modes j).cov0 = kalmanMeasUpdateCov (modes j).C (modes j).covV (P j))
    (hdare : ∀ j, IsKalmanPredictorDARE (modes j) (P j))
    (p₀ : Θ → ℝ) (u : ℕ → nu → ℝ) (z : ℕ → nz → ℝ) (K : ℕ) (i : Θ) :
    mmkfPosterior p₀ (fun k j ↦ kalmanLikelihoodSeq (modes j) u z k) K i =
      mmkfPosterior p₀
        (fun k j ↦ modeStepLikelihood (modes j) (P j)
          (steadyPredictorState (modes j) (P j) u z k) (z k)) K i :=
  mmkfPosterior_eq_steadyState hcov0
    (fun j ↦ ((isKalmanPredictorDARE_iff_kalmanCovarianceStep (hV j)).mp (hdare j)).2.1)
    p₀ u z K i

end MMKFPosterior

/-! ### Non-Vacuity and Hypothesis-Sharpness Witnesses on `Fin 2` -/

/-- Non-vacuity witness on `Fin 2`: there exist two distinct coupled, non-diagonal, Schur-stable,
observable 2-state modes `(M₀, M₁)` on a `[Nontrivial]` probability space admitting a Gaussian
state-space realization, unique stabilizing Kalman predictor DARE solutions, strictly positive
stacked output covariances, and strictly positive normalized MMKF posteriors. -/
theorem exists_coupled_fin_two_mmkf_realization :
    ∃ (modes : Fin 2 → DiscreteStateSpace (Fin 2) (Fin 2) (Fin 2))
      (P_dare : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ)
      (u : ℕ → Fin 2 → ℝ) (p₀ : Fin 2 → ℝ)
      (Ω : Type) (_ : MeasurableSpace Ω) (_ : Nontrivial Ω)
      (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (x₀ : Ω → Fin 2 → ℝ) (w v : ℕ → Ω → Fin 2 → ℝ),
      modes 0 ≠ modes 1 ∧
      (∀ i, (modes i).A 0 1 ≠ 0 ∧ (modes i).C 0 1 ≠ 0 ∧ (modes i).covW 0 1 ≠ 0) ∧
      (∀ i, (modes i).IsWellPosed ∧ (modes i).A.IsSchurStable ∧
        IsObservable (modes i).A (modes i).C) ∧
      (∀ i, IsKalmanPredictorDARE (modes i) (P_dare i) ∧
        ∀ Q, IsKalmanPredictorDARE (modes i) Q → Q = P_dare i) ∧
      (∀ i N, (stackedOutputCov (modes i) N).PosDef) ∧
      IsGaussianRealization (modes 0).mean0 (modes 0).cov0
        (fun _ ↦ (modes 0).covW) (fun _ ↦ (modes 0).covV) P x₀ w v ∧
      (∀ K i, 0 < mmkfPosterior p₀
        (fun k j ↦ kalmanLikelihoodSeq (modes j) u (fun t ↦ ![1, 0] + fun _ ↦ (t : ℝ)) k) K i) ∧
      (∀ K, ∑ i : Fin 2, mmkfPosterior p₀
        (fun k j ↦ kalmanLikelihoodSeq (modes j) u (fun t ↦ ![1, 0] + fun _ ↦ (t : ℝ)) k) K i =
        1) := by
  obtain ⟨_, _, _, _, _, _, _, R_f, u, hCov, _, _, _, _, _, _, _, _,
    _, _, hR_f_01, _, _, _, _, _, _⟩ := exists_isGaussianRealization_fin_two
  have hcov_pos : (R_f 0).PosDef := (isWellPosedStateSpaceCov_iff _ _ _).mp hCov |>.2.2 0
  let μFam : Unit ⊕ ℕ ⊕ ℕ → Measure (EuclideanSpace ℝ (Fin 2))
    | Sum.inl () => multivariateGaussian (toLp 2 (![1, -1] : Fin 2 → ℝ)) (R_f 0)
    | Sum.inr (Sum.inl _) => multivariateGaussian 0 (R_f 0)
    | Sum.inr (Sum.inr _) => multivariateGaussian 0 (R_f 0)
  have hμProb : ∀ idx, IsProbabilityMeasure (μFam idx) := by
    rintro (⟨⟨⟩⟩ | _ | _) <;> dsimp only [μFam] <;> infer_instance
  obtain ⟨Ω, mΩ, P, X, _, hX_law, hX_ind, hP⟩ :=
    exists_hasLaw_indepFun (fun _ : Unit ⊕ ℕ ⊕ ℕ ↦ EuclideanSpace ℝ (Fin 2)) μFam
  let x₀ : Ω → Fin 2 → ℝ := fun ω ↦ (X (Sum.inl ()) ω).ofLp
  let w : ℕ → Ω → Fin 2 → ℝ := fun k ω ↦ (X (Sum.inr (Sum.inl k)) ω).ofLp
  let v : ℕ → Ω → Fin 2 → ℝ := fun k ω ↦ (X (Sum.inr (Sum.inr k)) ω).ofLp
  let A₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0
  let A₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 2 else 0
  let C_mat : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = 0 ∨ j = 1 then 1 else 0
  let modes : Fin 2 → DiscreteStateSpace (Fin 2) (Fin 2) (Fin 2) := fun m ↦
    { A := if m = 0 then A₀ else A₁, B := 1, C := C_mat, mean0 := ![1, -1],
      cov0 := R_f 0, covW := R_f 0, covV := R_f 0 }
  have hmodes_ne : modes 0 ≠ modes 1 := fun h ↦ by
    have hA := congrFun (congrFun (congrArg DiscreteStateSpace.A h) 0) 1
    simp [modes, A₀, A₁] at hA
  have hwp : ∀ i, (modes i).IsWellPosed :=
    fun _ ↦ ⟨hcov_pos.posSemidef, hcov_pos.posSemidef, hcov_pos⟩
  have hschur : ∀ i, (modes i).A.IsSchurStable := fun m ↦
    IsNilpotent.isSchurStable ⟨2, by
      ext a b; fin_cases m <;> fin_cases a <;> fin_cases b <;>
        simp [modes, A₀, A₁, sq, Matrix.mul_apply]⟩
  have hobs : ∀ i, IsObservable (modes i).A (modes i).C := fun m ↦ by
    rw [isObservable_iff_forall_eq_zero]; intro x hx
    have h1 : x 1 = 0 := by
      simpa [modes, C_mat, mulVec, dotProduct, Fin.sum_univ_two] using congrFun (hx 0) 1
    have h0 : x 0 = 0 := by
      have h01 : x 0 + x 1 = 0 := by
        simpa [modes, C_mat, mulVec, dotProduct, Fin.sum_univ_two] using congrFun (hx 0) 0
      linarith
    ext a; fin_cases a <;> [exact h0; exact h1]
  choose P_dare hP_dare hP_uniq using fun i ↦
    existsUnique_isKalmanPredictorDARE_of_posDef_covW hcov_pos (hobs i).isDetectable hcov_pos
  have hGauss : IsGaussianRealization (modes 0).mean0 (modes 0).cov0
      (fun _ ↦ (modes 0).covW) (fun _ ↦ (modes 0).covV) P x₀ w v := by
    rw [isGaussianRealization_iff]
    refine ⟨by simpa [x₀, μFam, modes] using hX_law (Sum.inl ()),
      fun k ↦ by simpa [w, μFam, modes] using hX_law (Sum.inr (Sum.inl k)),
      fun k ↦ by simpa [v, μFam, modes] using hX_law (Sum.inr (Sum.inr k)), ?_⟩
    let g : (idx : Unit ⊕ ℕ ⊕ ℕ) → EuclideanSpace ℝ (Fin 2) →
        ShockSpace (Fin 2) (Fin 2) (Fin 2) idx
      | Sum.inl _ => fun y ↦ y.ofLp
      | Sum.inr (Sum.inl _) => fun y ↦ y.ofLp
      | Sum.inr (Sum.inr _) => fun y ↦ y.ofLp
    have hg_meas : ∀ idx, Measurable (g idx) := by
      rintro (_ | _ | _) <;> exact (PiLp.continuous_ofLp 2 _).measurable
    rw [show shockFamily x₀ w v = fun idx ω ↦ g idx (X idx ω) by
      ext idx ω; rcases idx with ⟨⟨⟩⟩ | k | k <;> simp [g, x₀, w, v]]
    exact hX_ind.comp g hg_meas
  have hSO := (isSecondOrderRealization_iff (modes 0).mean0 (modes 0).cov0
    (fun _ ↦ (modes 0).covW) (fun _ ↦ (modes 0).covV) P x₀ w v).mp
    (hGauss.isSecondOrderRealization (hwp 0).isWellPosedStateSpaceCov)
  have hNontriv : Nontrivial Ω := by
    by_contra h; rw [not_nontrivial_iff_subsingleton] at h
    obtain ⟨ω₀⟩ := P.nonempty_of_neZero
    have hv0 : v 0 = fun _ ↦ v 0 ω₀ := funext fun ω ↦ congrArg (v 0) (Subsingleton.elim ω ω₀)
    have h01 := congrFun (congrFun (hSO.2.2.2.2.2.2.2.2.1 0) 0) 1
    rw [hv0, vecCov_const] at h01
    exact (hR_f_01 0) (by simpa [modes] using h01.symm)
  let p₀ : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  have hp₀_pos : ∀ i, 0 < p₀ i := fun i ↦ by fin_cases i <;> norm_num [p₀]
  have hp₀_nn : ∀ i, 0 ≤ p₀ i := fun i ↦ (hp₀_pos i).le
  have hp₀_sum : ∑ i : Fin 2, p₀ i = 1 := by simp [p₀, Fin.sum_univ_two]; norm_num
  let zTest : ℕ → Fin 2 → ℝ := fun t ↦ ![1, 0] + fun _ ↦ (t : ℝ)
  have hlik_pos : ∀ k j, 0 < kalmanLikelihoodSeq (modes j) u zTest k :=
    fun k j ↦ kalmanLikelihoodSeq_pos (hwp j) u zTest k
  exact ⟨modes, P_dare, u, p₀, Ω, mΩ, hNontriv, P, hP, x₀, w, v, hmodes_ne,
    fun i ↦ by fin_cases i <;> exact ⟨by simp [modes, A₀, A₁], by simp [modes, C_mat], hR_f_01 0⟩,
    fun i ↦ ⟨hwp i, hschur i, hobs i⟩,
    fun i ↦ ⟨hP_dare i, fun Q hQ ↦ hP_uniq i Q hQ⟩,
    fun i N ↦ posDef_stackedOutputCov (hwp i) N, hGauss,
    fun K i ↦ mmkfPosterior_pos hp₀_nn hp₀_sum hlik_pos (hp₀_pos i) K,
    fun K ↦ (mmkfPosterior_nonneg_and_sum_eq_one hp₀_nn hp₀_sum hlik_pos K).2⟩

/-- Hypothesis-sharpness witness on `Fin 2`: when $\Sigma_v = 0$, $\Sigma_0 = 0$, $\Sigma_w = 0$,
the stacked output covariance `stackedOutputCov M N` is singular (not positive definite). -/
theorem not_posDef_stackedOutputCov_of_zero_covV_fin_two (N : ℕ) :
    let M : DiscreteStateSpace (Fin 2) (Fin 2) (Fin 2) :=
      { A := 1, B := 0, C := 1, mean0 := 0, cov0 := 0, covW := 0, covV := 0 }
    ¬ (stackedOutputCov M N).PosDef := by
  intro M hpos
  have hzero : stackedOutputCov M N = 0 := by
    ext p q; by_cases hpq : p.1.val = q.1.val
    · simp [stackedOutputCov_apply, hpq, outputCrossCov_of_eq, stateCrossCov_def, M]
    · simp [stackedOutputCov_apply, outputCrossCov_of_ne M hpq, stateCrossCov_def, M]
  rw [hzero] at hpos
  have h0 := hpos.dotProduct_mulVec_pos (x := fun _ ↦ (1 : ℝ))
    (fun h ↦ one_ne_zero (congrFun h (0, 0)))
  simp at h0

/-- Hypothesis-sharpness witness on `Fin 2`: an undetectable unstable mode ($A = 2 I_2$, $C = 0$,
$\Sigma_w = I_2$, $\Sigma_v = I_2$) admits no stabilizing Kalman predictor DARE solution. -/
theorem not_exists_isKalmanPredictorDARE_of_undetectable_fin_two :
    let M : DiscreteStateSpace (Fin 2) (Fin 2) (Fin 2) :=
      { A := (2 : ℝ) • 1, B := 0, C := 0, mean0 := 0, cov0 := 1, covW := 1, covV := 1 }
    M.IsWellPosed ∧ ¬ ∃ P : Matrix (Fin 2) (Fin 2) ℝ, IsKalmanPredictorDARE M P := by
  intro M; refine ⟨⟨PosDef.one.posSemidef, PosDef.one.posSemidef, PosDef.one⟩, ?_⟩
  rintro ⟨P, hP⟩
  rw [isKalmanPredictorDARE_iff_kalmanCovarianceStep PosDef.one.isHermitian.isSymm] at hP
  have hstab := hP.2.2
  rw [show M.A - steadyPredictorGain M P * M.C = (2 : ℝ) • 1 by simp [M], isSchurStable_iff]
    at hstab
  have hcont : Continuous fun Q : Matrix (Fin 2) (Fin 2) ℝ ↦ Q 0 0 :=
    (continuous_apply 0).comp (continuous_apply 0)
  have h00 : Filter.Tendsto (fun k : ℕ ↦ (2 : ℝ) ^ k) Filter.atTop (nhds 0) := by
    have hcomp := (hcont.tendsto (0 : Matrix (Fin 2) (Fin 2) ℝ)).comp hstab
    rwa [show ((fun Q : Matrix (Fin 2) (Fin 2) ℝ ↦ Q 0 0) ∘
        fun k : ℕ ↦ ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) ^ k) =
      fun k : ℕ ↦ (2 : ℝ) ^ k by ext k; simp [Function.comp_apply, smul_pow],
      Matrix.zero_apply] at hcomp
  linarith [ge_of_tendsto' h00 fun k : ℕ ↦ one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)]

attribute [nolint defsWithUnderscore]
  steadyFilterGain steadyPredictorGain steadyInnovCov IsKalmanPredictorDARE
  steadyPredictorState steadyFilteredState modeStepLikelihood mmkfBayesStep
  mmkfPosterior kalmanLikelihoodSeq

end Papers.arxiv_2209_06760
