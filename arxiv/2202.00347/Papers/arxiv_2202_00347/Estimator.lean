module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liang Zhang, "Finite-time enclosing control
   for multiple moving targets: a continuous estimator approach", arXiv:2202.00347,
   https://arxiv.org/abs/2202.00347. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.HomogeneousStability
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2202_00347.Preliminaries
public import Papers.arxiv_2202_00347.SystemModel

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import PaperLib.Optimization.Control.FixedTimeControl.PowerInequalities

/-!
# Continuous Finite-Time Distributed LAP Estimator

Formalizes Section IV (`contineous_main.tex:337–448`) of Liang Zhang, *"Finite-time enclosing
control for multiple moving targets: a continuous estimator approach"* (`arXiv:2202.00347`):
1. **Observation & dynamics** (eqs. 9–10): `observedTargetPart`, `sum_observedTargetPart`,
   `hasDerivAt_observedTargetPart`, `norm_observedTargetPart_vel_le`, `discontinuousEstimatorRhs`,
   `estimatorPhiRhs`, `IsContinuousEstimatorTraj`, `estimatorStateDeriv`.
2. **Conservation & Lyapunov**: `hasDerivAt_sum_estimatorPhi`, `sum_estimatorPhi_eq_init`,
   `average_estimator_eq_lap`, `estimatorLyapunov`, `norm_sub_le_sqrt_estimatorLyapunov`,
   `estimatorLyapunov_hasDerivAt`, `estimatorLyapunov_deriv_le`.
3. **Theorem 3, tuning, counterexamples & witness**:
   `estimatorSublevelBound`, `estimatorAccuracyBound`, `estimatorLyapunov_finiteTime_sublevel`,
   `continuousEstimator_bounded_of_general_init`, `continuousEstimator_finiteTime_bound`,
   `continuousEstimator_finiteTime_convergent`, `continuousEstimator_tunable_accuracy`,
   `paperOptimisticThreshold`, `paper_tuning_alpha_log_criterion`,
   `theorem3_nonzero_phi_sum_counterexample`, `theorem3_optimistic_threshold_counterexample`,
   `paper_remark2_second_criterion_counterexample`, `continuousEstimator_nonvacuous_witness`.

## Source note
In `contineous_main.tex:395–415`, the printed algebra omits `(2 / n^4)^p` in dissipation and
`√2 * n` in velocity perturbation, and prints `= n β` instead of `≤ n β` on line 401. Exact
constants `c₁ = n k_e (2 / n^4)^p`, `c₂ = 2 √2 n^2 β` preserve Theorem 3 and tunable accuracy
via `estimatorSublevelBound`; the printed threshold formula is `paperOptimisticThreshold`.
-/

public section

namespace Papers.arxiv_2202_00347

open Filter Set Topology
open scoped InnerProductSpace

/-! ### 1. Local Target Observation and Estimator Vector Fields -/

/-- Local observed target contribution `p̃_i = (n/m) ∑_{j∈N_i^T} |N_j^F|⁻¹ p_j^t` (eqs. 9–10). -/
noncomputable def observedTargetPart {n m : ℕ} (obs : Fin n → Fin m → Prop) [DecidableRel obs]
    (pL : Fin m → Vec2) (i : Fin n) : Vec2 :=
  ((n : ℝ) / m) • ∑ j ∈ observedLeaders obs i, ((observingFollowers obs j).card : ℝ)⁻¹ • pL j

theorem observedTargetPart_def {n m : ℕ} (obs : Fin n → Fin m → Prop) [DecidableRel obs]
    (pL : Fin m → Vec2) : observedTargetPart obs pL = fun i ↦ ((n : ℝ) / m) •
      ∑ j ∈ observedLeaders obs i, ((observingFollowers obs j).card : ℝ)⁻¹ • pL j := by rfl

@[simp] theorem observedTargetPart_apply {n m : ℕ} (obs : Fin n → Fin m → Prop) [DecidableRel obs]
    (pL : Fin m → Vec2) (i : Fin n) : observedTargetPart obs pL i = ((n : ℝ) / m) •
      ∑ j ∈ observedLeaders obs i, ((observingFollowers obs j).card : ℝ)⁻¹ • pL j := by rfl

/-- Sum of local target observations equals `n` times the LAP under `LeastObservation`. -/
theorem sum_observedTargetPart {n m : ℕ} {obs : Fin n → Fin m → Prop}
    [DecidableRel obs] (hobs : LeastObservation obs) (pL : Fin m → Vec2) :
    ∑ i : Fin n, observedTargetPart obs pL i = (n : ℝ) • leaderAveragePos pL := by
  simp_rw [observedTargetPart_apply]; rw [← Finset.smul_sum]
  have hinner : (∑ i : Fin n, ∑ j ∈ observedLeaders obs i,
      ((observingFollowers obs j).card : ℝ)⁻¹ • pL j) = ∑ j : Fin m, pL j := by
    simp_rw [observedLeaders_def, Finset.sum_filter]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hne : ((observingFollowers obs j).card : ℝ) ≠ 0 := by
      exact_mod_cast (Finset.card_pos.mpr (hobs j)).ne'
    rw [← Finset.sum_filter, ← observingFollowers_def, Finset.sum_const,
      ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_inv_cancel₀ hne, one_smul]
  rw [hinner, leaderAveragePos_def, smul_smul, div_eq_mul_inv]

/-- Time derivative of `observedTargetPart obs (pL s) i` along a leader trajectory. -/
theorem hasDerivAt_observedTargetPart {n m : ℕ} (obs : Fin n → Fin m → Prop) [DecidableRel obs]
    {pL vL : ℝ → Fin m → Vec2} (hp : IsLeaderTrajectory m pL vL) (i : Fin n)
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun s ↦ observedTargetPart obs (pL s) i) (observedTargetPart obs (vL t) i) t := by
  simp_rw [observedTargetPart_apply]
  exact ((HasDerivAt.fun_sum fun j _ ↦ (hp j t ht).const_smul
    ((observingFollowers obs j).card : ℝ)⁻¹).const_smul ((n : ℝ) / m)).congr_deriv (by simp)

/-- Uniform bound `‖observedTargetPart obs (vL t) i‖ ≤ n * β`. -/
theorem norm_observedTargetPart_vel_le {n m : ℕ} [NeZero m] {obs : Fin n → Fin m → Prop}
    [DecidableRel obs] (hobs : LeastObservation obs) {vL : ℝ → Fin m → Vec2} {β : ℝ}
    (hv : BoundedLeaderVelocity m vL β) (i : Fin n) {t : ℝ} (ht : 0 ≤ t) :
    ‖observedTargetPart obs (vL t) i‖ ≤ (n : ℝ) * β := by
  rw [observedTargetPart_apply, norm_smul, Real.norm_of_nonneg (by positivity)]
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  have hsum : ‖∑ j ∈ observedLeaders obs i, ((observingFollowers obs j).card : ℝ)⁻¹ • vL t j‖ ≤
      (m : ℝ) * β := (norm_sum_le _ _).trans <| (Finset.sum_le_sum (g := fun _ ↦ β) fun j _ ↦ by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    have hge : (1 : ℝ) ≤ (observingFollowers obs j).card := by
      exact_mod_cast Finset.card_pos.mpr (hobs j)
    simpa using mul_le_mul (inv_le_one_of_one_le₀ hge) (hv.2 j t ht) (norm_nonneg _) zero_le_one
  ).trans <| by
    have hle : ((observedLeaders obs i).card : ℝ) ≤ m := by
      exact_mod_cast (Finset.card_le_univ (observedLeaders obs i)).trans_eq (Fintype.card_fin m)
    rw [Finset.sum_const, nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right hle hv.1.le
  exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq (by field_simp [hm_pos.ne'])

/-- Discontinuous reference estimator vector field (eq. 9). -/
noncomputable def discontinuousEstimatorRhs {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (k_sgn : ℝ) (r : Fin n → Vec2) (i : Fin n) : Vec2 :=
  k_sgn • ∑ j : Fin n, adjWeight G i j • (‖r j - r i‖⁻¹ • (r j - r i))

theorem discontinuousEstimatorRhs_def {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (k_sgn : ℝ) (r : Fin n → Vec2) : discontinuousEstimatorRhs G k_sgn r = fun i ↦
      k_sgn • ∑ j : Fin n, adjWeight G i j • (‖r j - r i‖⁻¹ • (r j - r i)) := by rfl

@[simp] theorem discontinuousEstimatorRhs_apply {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (k_sgn : ℝ) (r : Fin n → Vec2) (i : Fin n) :
    discontinuousEstimatorRhs G k_sgn r i =
      k_sgn • ∑ j : Fin n, adjWeight G i j • (‖r j - r i‖⁻¹ • (r j - r i)) := by rfl

/-- Continuous signed-power estimator field `k_e • ∑ j, a_{ij} (r_j - r_i)^{1/α₁}` (eq. 10). -/
noncomputable def estimatorPhiRhs {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (k_e α₁ : ℝ) (r : Fin n → Vec2) (i : Fin n) : Vec2 :=
  k_e • ∑ j : Fin n, adjWeight G i j • vecSignedPow (1 / α₁) (r j - r i)

theorem estimatorPhiRhs_def {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (k_e α₁ : ℝ) (r : Fin n → Vec2) : estimatorPhiRhs G k_e α₁ r = fun i ↦
      k_e • ∑ j : Fin n, adjWeight G i j • vecSignedPow (1 / α₁) (r j - r i) := by rfl

@[simp] theorem estimatorPhiRhs_apply {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (k_e α₁ : ℝ) (r : Fin n → Vec2) (i : Fin n) : estimatorPhiRhs G k_e α₁ r i =
      k_e • ∑ j : Fin n, adjWeight G i j • vecSignedPow (1 / α₁) (r j - r i) := by rfl

/-- Continuous distributed estimator trajectory `(Φ, r)` satisfying eq. (10) for `t ≥ 0`. -/
def IsContinuousEstimatorTraj {n m : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (obs : Fin n → Fin m → Prop) [DecidableRel obs] (pL : ℝ → Fin m → Vec2)
    (k_e α₁ : ℝ) (Φ r : ℝ → Fin n → Vec2) : Prop :=
  (∀ i : Fin n, ∀ t ≥ 0, r t i = Φ t i + observedTargetPart obs (pL t) i) ∧
    (∀ i : Fin n, ∀ t ≥ 0, HasDerivAt (fun s ↦ Φ s i) (estimatorPhiRhs G k_e α₁ (r t) i) t)

theorem isContinuousEstimatorTraj_def {n m : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (obs : Fin n → Fin m → Prop) [DecidableRel obs] (pL : ℝ → Fin m → Vec2)
    (k_e α₁ : ℝ) (Φ r : ℝ → Fin n → Vec2) : IsContinuousEstimatorTraj G obs pL k_e α₁ Φ r =
      ((∀ i : Fin n, ∀ t ≥ 0, r t i = Φ t i + observedTargetPart obs (pL t) i) ∧
        (∀ i : Fin n, ∀ t ≥ 0,
          HasDerivAt (fun s ↦ Φ s i) (estimatorPhiRhs G k_e α₁ (r t) i) t)) := by rfl

@[simp, grind =] theorem isContinuousEstimatorTraj_iff {n m : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] {obs : Fin n → Fin m → Prop} [DecidableRel obs]
    {pL : ℝ → Fin m → Vec2} {k_e α₁ : ℝ} {Φ r : ℝ → Fin n → Vec2} :
    IsContinuousEstimatorTraj G obs pL k_e α₁ Φ r ↔
      (∀ i : Fin n, ∀ t ≥ 0, r t i = Φ t i + observedTargetPart obs (pL t) i) ∧
        (∀ i : Fin n, ∀ t ≥ 0,
          HasDerivAt (fun s ↦ Φ s i) (estimatorPhiRhs G k_e α₁ (r t) i) t) := by rfl

/-- Right-hand side `ṙ_i(t) = Φ̇_i(t) + p̃̇_i(t)` of the estimator state `r_i(t)`. -/
noncomputable def estimatorStateDeriv {n m : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (obs : Fin n → Fin m → Prop) [DecidableRel obs] (vL : ℝ → Fin m → Vec2)
    (k_e α₁ : ℝ) (r : ℝ → Fin n → Vec2) (t : ℝ) (i : Fin n) : Vec2 :=
  estimatorPhiRhs G k_e α₁ (r t) i + observedTargetPart obs (vL t) i

theorem estimatorStateDeriv_def {n m : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (obs : Fin n → Fin m → Prop) [DecidableRel obs] (vL : ℝ → Fin m → Vec2)
    (k_e α₁ : ℝ) (r : ℝ → Fin n → Vec2) (t : ℝ) : estimatorStateDeriv G obs vL k_e α₁ r t =
      fun i ↦ estimatorPhiRhs G k_e α₁ (r t) i + observedTargetPart obs (vL t) i := by rfl

@[simp] theorem estimatorStateDeriv_apply {n m : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (obs : Fin n → Fin m → Prop) [DecidableRel obs] (vL : ℝ → Fin m → Vec2)
    (k_e α₁ : ℝ) (r : ℝ → Fin n → Vec2) (t : ℝ) (i : Fin n) :
    estimatorStateDeriv G obs vL k_e α₁ r t i =
      estimatorPhiRhs G k_e α₁ (r t) i + observedTargetPart obs (vL t) i := by rfl

/-- Right-hand derivative of `r s i` along `Ici 0` for any `t ≥ 0`. -/
theorem IsContinuousEstimatorTraj.hasDerivWithinAt_r {n m : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] {obs : Fin n → Fin m → Prop} [DecidableRel obs]
    {pL vL : ℝ → Fin m → Vec2} {k_e α₁ : ℝ} {Φ r : ℝ → Fin n → Vec2}
    (htraj : IsContinuousEstimatorTraj G obs pL k_e α₁ Φ r) (hp : IsLeaderTrajectory m pL vL)
    (i : Fin n) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s ↦ r s i) (estimatorStateDeriv G obs vL k_e α₁ r t i) (Ici 0) t :=
  (((isContinuousEstimatorTraj_iff.mp htraj).2 i t ht).add
    (hasDerivAt_observedTargetPart obs hp i ht)).hasDerivWithinAt.congr
      (fun s hs ↦ (isContinuousEstimatorTraj_iff.mp htraj).1 i s hs)
      ((isContinuousEstimatorTraj_iff.mp htraj).1 i t ht)

/-- Continuity of each estimator component `s ↦ r s i` on `[0, ∞)`. -/
theorem IsContinuousEstimatorTraj.continuousOn_r {n m : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] {obs : Fin n → Fin m → Prop} [DecidableRel obs]
    {pL vL : ℝ → Fin m → Vec2} {k_e α₁ : ℝ} {Φ r : ℝ → Fin n → Vec2}
    (htraj : IsContinuousEstimatorTraj G obs pL k_e α₁ Φ r) (hp : IsLeaderTrajectory m pL vL)
    (i : Fin n) : ContinuousOn (fun s ↦ r s i) (Ici 0) := fun _ ht ↦
  (htraj.hasDerivWithinAt_r hp i ht).continuousWithinAt

/-- Two-sided derivative of `r s i` for all `t > 0`. -/
theorem IsContinuousEstimatorTraj.hasDerivAt_r {n m : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] {obs : Fin n → Fin m → Prop} [DecidableRel obs]
    {pL vL : ℝ → Fin m → Vec2} {k_e α₁ : ℝ} {Φ r : ℝ → Fin n → Vec2}
    (htraj : IsContinuousEstimatorTraj G obs pL k_e α₁ Φ r) (hp : IsLeaderTrajectory m pL vL)
    (i : Fin n) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s ↦ r s i) (estimatorStateDeriv G obs vL k_e α₁ r t i) t :=
  (((isContinuousEstimatorTraj_iff.mp htraj).2 i t ht.le).add
    (hasDerivAt_observedTargetPart obs hp i ht.le)).congr_of_eventuallyEq
      (Eventually.mono (Ioi_mem_nhds ht) fun s hs ↦
        (isContinuousEstimatorTraj_iff.mp htraj).1 i s hs.le)

/-! ### 2. Estimator Sum Conservation and Lyapunov Inequality -/

/-- Total internal estimator drift vanishes identically: `∑ i, estimatorPhiRhs G k_e α₁ r i = 0`. -/
theorem sum_estimatorPhiRhs_eq_zero {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (k_e α₁ : ℝ) (r : Fin n → Vec2) : ∑ i : Fin n, estimatorPhiRhs G k_e α₁ r i = 0 := by
  simp_rw [estimatorPhiRhs_apply, ← Finset.smul_sum]
  rw [show (∑ i : Fin n, ∑ j : Fin n, adjWeight G i j • vecSignedPow (1 / α₁) (r j - r i)) =
      -∑ i : Fin n, ∑ j : Fin n, adjWeight G i j • vecSignedPow (1 / α₁) (r i - r j) by
    simp_rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      rw [← neg_sub (r i) (r j), vecSignedPow_neg, smul_neg]]
  rw [sum_sum_vecSignedPow_eq_zero (adjWeight G) (adjWeight_symm G) r (1 / α₁), neg_zero,
    smul_zero]

/-- Derivative of the estimator state sum `∑ i, Φ s i` vanishes for all `t ≥ 0`. -/
theorem hasDerivAt_sum_estimatorPhi {n m : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {obs : Fin n → Fin m → Prop} [DecidableRel obs] {pL : ℝ → Fin m → Vec2}
    {k_e α₁ : ℝ} {Φ r : ℝ → Fin n → Vec2}
    (htraj : IsContinuousEstimatorTraj G obs pL k_e α₁ Φ r) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun s ↦ ∑ i : Fin n, Φ s i) 0 t :=
  (HasDerivAt.fun_sum fun i _ ↦ (isContinuousEstimatorTraj_iff.mp htraj).2 i t ht).congr_deriv
    (sum_estimatorPhiRhs_eq_zero G k_e α₁ (r t))

/-- Conservation of the estimator auxiliary sum: `∑ i, Φ t i = ∑ i, Φ 0 i` for `t ≥ 0`. -/
theorem sum_estimatorPhi_eq_init {n m : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {obs : Fin n → Fin m → Prop} [DecidableRel obs] {pL : ℝ → Fin m → Vec2}
    {k_e α₁ : ℝ} {Φ r : ℝ → Fin n → Vec2}
    (htraj : IsContinuousEstimatorTraj G obs pL k_e α₁ Φ r) {t : ℝ} (ht : 0 ≤ t) :
    ∑ i : Fin n, Φ t i = ∑ i : Fin n, Φ 0 i :=
  Convex.is_const_of_fderivWithin_eq_zero (convex_Ici (0 : ℝ)) (f := fun s ↦ ∑ i : Fin n, Φ s i)
    (fun s hs ↦ (hasDerivAt_sum_estimatorPhi htraj hs).differentiableAt.differentiableWithinAt)
    (fun s hs ↦ ((hasDerivAt_sum_estimatorPhi htraj hs).hasDerivWithinAt.hasFDerivWithinAt
      |>.congr_fderiv (by simp)).fderivWithin (uniqueDiffOn_Ici 0 s hs)) ht (le_rfl : (0 : ℝ) ≤ 0)

/-- Average of the distributed estimates equals the true LAP plus `n⁻¹ • ∑ i, Φ 0 i`. -/
theorem average_estimator_eq_lap {n m : ℕ} [NeZero n]
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {obs : Fin n → Fin m → Prop}
    [DecidableRel obs] (hobs : LeastObservation obs) {pL : ℝ → Fin m → Vec2} {k_e α₁ : ℝ}
    {Φ r : ℝ → Fin n → Vec2} (htraj : IsContinuousEstimatorTraj G obs pL k_e α₁ Φ r)
    {t : ℝ} (ht : 0 ≤ t) :
    (n : ℝ)⁻¹ • ∑ i : Fin n, r t i =
      leaderAveragePos (pL t) + (n : ℝ)⁻¹ • ∑ i : Fin n, Φ 0 i := by
  have hsum_r : ∑ i : Fin n, r t i =
      ∑ i : Fin n, Φ t i + ∑ i : Fin n, observedTargetPart obs (pL t) i := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ (isContinuousEstimatorTraj_iff.mp htraj).1 i t ht
  rw [hsum_r, sum_estimatorPhi_eq_init htraj ht, sum_observedTargetPart hobs, smul_add,
    smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne n)), one_smul, add_comm]

/-- Specialization of `average_estimator_eq_lap` under zero-sum initialization `∑ i, Φ 0 i = 0`. -/
theorem average_estimator_eq_lap_of_sum_zero {n m : ℕ} [NeZero n]
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {obs : Fin n → Fin m → Prop}
    [DecidableRel obs] (hobs : LeastObservation obs) {pL : ℝ → Fin m → Vec2} {k_e α₁ : ℝ}
    {Φ r : ℝ → Fin n → Vec2} (htraj : IsContinuousEstimatorTraj G obs pL k_e α₁ Φ r)
    (hinit : ∑ i : Fin n, Φ 0 i = 0) {t : ℝ} (ht : 0 ≤ t) :
    (n : ℝ)⁻¹ • ∑ i : Fin n, r t i = leaderAveragePos (pL t) := by
  rw [average_estimator_eq_lap hobs htraj ht, hinit, smul_zero, add_zero]

/-- Pairwise disagreement Lyapunov candidate `V₁(r) = (1 / 2) * ∑ i, ∑ j, ‖r i - r j‖ ^ 2`. -/
noncomputable def estimatorLyapunov {n : ℕ} (r : Fin n → Vec2) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, ‖r i - r j‖ ^ 2

theorem estimatorLyapunov_def {n : ℕ} : (estimatorLyapunov : (Fin n → Vec2) → ℝ) =
    fun r ↦ (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, ‖r i - r j‖ ^ 2 := by rfl

@[simp] theorem estimatorLyapunov_apply {n : ℕ} (r : Fin n → Vec2) :
    estimatorLyapunov r = (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, ‖r i - r j‖ ^ 2 := by rfl

theorem estimatorLyapunov_nonneg {n : ℕ} (r : Fin n → Vec2) : 0 ≤ estimatorLyapunov r := by
  rw [estimatorLyapunov_apply]; positivity

/-- Pairwise estimator norm bound `‖r i - r j‖ ≤ √(V₁(r))`. -/
theorem norm_sub_le_sqrt_estimatorLyapunov {n : ℕ} (r : Fin n → Vec2) (i j : Fin n) :
    ‖r i - r j‖ ≤ Real.sqrt (estimatorLyapunov r) := by
  by_cases hij : i = j
  · subst hij; simp [Real.sqrt_nonneg]
  have hsub : 2 * ‖r i - r j‖ ^ 2 ≤ ∑ a : Fin n, ∑ b : Fin n, ‖r a - r b‖ ^ 2 := by
    have hi : ‖r i - r j‖ ^ 2 ≤ ∑ b : Fin n, ‖r i - r b‖ ^ 2 :=
      Finset.single_le_sum (f := fun b : Fin n ↦ ‖r i - r b‖ ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)
    have hj : ‖r i - r j‖ ^ 2 ≤ ∑ b : Fin n, ‖r j - r b‖ ^ 2 := by
      simpa [norm_sub_rev] using
        Finset.single_le_sum (f := fun b : Fin n ↦ ‖r j - r b‖ ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
    rw [two_mul]; refine (add_le_add hi hj).trans ?_
    rw [← Finset.sum_pair (f := fun a : Fin n ↦ ∑ b : Fin n, ‖r a - r b‖ ^ 2) hij]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun _ _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hsq : ‖r i - r j‖ ^ 2 ≤ estimatorLyapunov r := by rw [estimatorLyapunov_apply]; linarith
  simpa [Real.sqrt_sq (norm_nonneg _)] using Real.sqrt_le_sqrt hsq

private lemma hasDerivWithinAt_estimatorLyapunov_aux {n m : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] {obs : Fin n → Fin m → Prop} [DecidableRel obs]
    {pL vL : ℝ → Fin m → Vec2} {k_e α₁ : ℝ} {Φ r : ℝ → Fin n → Vec2}
    (htraj : IsContinuousEstimatorTraj G obs pL k_e α₁ Φ r)
    (hp : IsLeaderTrajectory m pL vL) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s ↦ estimatorLyapunov (r s))
      (∑ i : Fin n, ∑ j : Fin n, ⟪r t i - r t j, estimatorStateDeriv G obs vL k_e α₁ r t i -
        estimatorStateDeriv G obs vL k_e α₁ r t j⟫_ℝ) (Ici 0) t := by
  simp_rw [estimatorLyapunov_apply]
  have hterm : ∀ i j : Fin n, HasDerivWithinAt (fun s ↦ ‖r s i - r s j‖ ^ 2)
      (2 * ⟪r t i - r t j, estimatorStateDeriv G obs vL k_e α₁ r t i -
        estimatorStateDeriv G obs vL k_e α₁ r t j⟫_ℝ) (Ici 0) t := fun i j ↦ by
    have hd := (htraj.hasDerivWithinAt_r hp i ht).fun_sub (htraj.hasDerivWithinAt_r hp j ht)
    rw [show (fun s ↦ ‖r s i - r s j‖ ^ 2) = fun s ↦ ⟪r s i - r s j, r s i - r s j⟫_ℝ from
      funext fun s ↦ (real_inner_self_eq_norm_sq _).symm]
    exact (hd.inner ℝ hd).congr_deriv (by rw [real_inner_comm (r t i - r t j), two_mul])
  refine ((HasDerivWithinAt.fun_sum fun i _ ↦ HasDerivWithinAt.fun_sum fun j _ ↦
    hterm i j).const_mul (1 / 2 : ℝ)).congr_deriv ?_
  simp [Finset.mul_sum]

/-- Continuity of `s ↦ estimatorLyapunov (r s)` on `[0, ∞)`. -/
theorem estimatorLyapunov_continuousOn {n m : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {obs : Fin n → Fin m → Prop} [DecidableRel obs] {pL vL : ℝ → Fin m → Vec2}
    {k_e α₁ : ℝ} {Φ r : ℝ → Fin n → Vec2}
    (htraj : IsContinuousEstimatorTraj G obs pL k_e α₁ Φ r) (hp : IsLeaderTrajectory m pL vL) :
    ContinuousOn (fun s ↦ estimatorLyapunov (r s)) (Ici 0) := fun _ ht ↦
  (hasDerivWithinAt_estimatorLyapunov_aux htraj hp ht).continuousWithinAt

/-- Derivative of `estimatorLyapunov (r s)` along a continuous estimator trajectory for `t > 0`. -/
theorem estimatorLyapunov_hasDerivAt {n m : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {obs : Fin n → Fin m → Prop} [DecidableRel obs] {pL vL : ℝ → Fin m → Vec2}
    {k_e α₁ : ℝ} {Φ r : ℝ → Fin n → Vec2}
    (htraj : IsContinuousEstimatorTraj G obs pL k_e α₁ Φ r) (hp : IsLeaderTrajectory m pL vL)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s ↦ estimatorLyapunov (r s))
      (∑ i : Fin n, ∑ j : Fin n, ⟪r t i - r t j, estimatorStateDeriv G obs vL k_e α₁ r t i -
        estimatorStateDeriv G obs vL k_e α₁ r t j⟫_ℝ) t :=
  (hasDerivWithinAt_estimatorLyapunov_aux htraj hp ht.le).hasDerivAt (Ici_mem_nhds ht)

private lemma estimatorPhi_inner_identity {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (k_e α₁ : ℝ) (x : Fin n → Vec2) :
    ∑ i : Fin n, ∑ j : Fin n,
      ⟪x i - x j, estimatorPhiRhs G k_e α₁ x i - estimatorPhiRhs G k_e α₁ x j⟫_ℝ =
      -((n : ℝ) * k_e) * ∑ i : Fin n, ∑ s : Fin n,
        adjWeight G i s * ⟪x i - x s, vecSignedPow (1 / α₁) (x i - x s)⟫_ℝ := by
  let Φ' : Fin n → Vec2 := estimatorPhiRhs G k_e α₁ x
  have hsplit : (∑ i : Fin n, ∑ j : Fin n, ⟪x i - x j, Φ' i - Φ' j⟫_ℝ) =
      2 * ∑ i : Fin n, ∑ j : Fin n, ⟪x i - x j, Φ' i⟫_ℝ := by
    simp_rw [inner_sub_right, Finset.sum_sub_distrib]
    rw [show (∑ i : Fin n, ∑ j : Fin n, ⟪x i - x j, Φ' j⟫_ℝ) =
        -∑ i : Fin n, ∑ j : Fin n, ⟪x i - x j, Φ' i⟫_ℝ by
      rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by
          rw [← inner_neg_left, neg_sub]]; ring
  have hcenter : (∑ i : Fin n, ∑ j : Fin n, ⟪x i - x j, Φ' i⟫_ℝ) =
      (n : ℝ) * ∑ i : Fin n, ⟪x i, Φ' i⟫_ℝ := by
    simp_rw [inner_sub_left, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← sum_inner, ← inner_sum]
    dsimp only [Φ']; rw [sum_estimatorPhiRhs_eq_zero G k_e α₁ x, inner_zero_right, sub_zero]
  have hterm : ∀ i : Fin n, ⟪x i, Φ' i⟫_ℝ =
      -k_e * ∑ s : Fin n, adjWeight G i s * ⟪x i, vecSignedPow (1 / α₁) (x i - x s)⟫_ℝ := by
    intro i; dsimp only [Φ']
    rw [estimatorPhiRhs_apply, inner_smul_right, inner_sum, neg_mul, ← mul_neg]; congr 1
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [inner_smul_right, ← neg_sub (x i) (x s), vecSignedPow_neg, inner_neg_right, mul_neg]
  have hsingle : (∑ i : Fin n, ⟪x i, Φ' i⟫_ℝ) = -(k_e / 2) * ∑ i : Fin n, ∑ s : Fin n,
      adjWeight G i s * ⟪x i - x s, vecSignedPow (1 / α₁) (x i - x s)⟫_ℝ := by
    simp_rw [hterm, ← Finset.mul_sum]
    rw [sum_sum_vecSignedPow_inner (adjWeight G) (adjWeight_symm G) x x (1 / α₁)]; ring
  rw [hsplit, hcenter, hsingle]; ring

private lemma vec_signedPow_lower_bound {α₁ : ℝ} (hα : 1 < α₁) (u : Vec2) :
    (‖u‖ ^ 2) ^ ((α₁ + 1) / (2 * α₁)) ≤ ⟪u, vecSignedPow (1 / α₁) u⟫_ℝ := by
  let p : ℝ := (α₁ + 1) / (2 * α₁)
  have hα_pos : 0 < α₁ := lt_trans zero_lt_one hα
  have hp₀ : 0 < p := div_pos (by linarith) (by linarith)
  have hp₁ : p < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  rw [inner_vecSignedPow_eq_sum_abs_rpow (by linarith [div_pos zero_lt_one hα_pos])]
  have hexp : 1 + 1 / α₁ = 2 * p := by dsimp only [p]; field_simp [hα_pos.ne']
  have hfrac := summationFraction_lower (fun k : Fin 2 ↦ |u k| ^ 2) hp₀ hp₁
  rw [show (∑ k : Fin 2, |(|u k| ^ 2)|) = ‖u‖ ^ 2 by
    rw [norm_sq_vec2, Fin.sum_univ_two]; simp [sq_abs]] at hfrac
  refine hfrac.trans_eq (Finset.sum_congr rfl fun k _ ↦ ?_)
  rw [abs_of_nonneg (sq_nonneg |u k|), ← Real.rpow_natCast |u k| 2,
    ← Real.rpow_mul (abs_nonneg _), Nat.cast_ofNat, hexp]

private lemma estimatorPhi_deriv_le {n : ℕ} [NeZero n] {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] (hG : UndirectedConnectedTopology G) {k_e α₁ : ℝ} (hk : 0 < k_e)
    (hα : 1 < α₁) (x : Fin n → Vec2) :
    let p : ℝ := (α₁ + 1) / (2 * α₁)
    (∑ i : Fin n, ∑ j : Fin n,
      ⟪x i - x j, estimatorPhiRhs G k_e α₁ x i - estimatorPhiRhs G k_e α₁ x j⟫_ℝ) ≤
      -((n : ℝ) * k_e * (2 / (n : ℝ) ^ 4) ^ p) * (estimatorLyapunov x) ^ p := by
  intro p
  have hp₀ : 0 < p := div_pos (by linarith) (by linarith)
  have hp₁ : p < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  rw [estimatorPhi_inner_identity G k_e α₁ x]
  have h1 : (∑ i : Fin n, ∑ s : Fin n, adjWeight G i s * (‖x i - x s‖ ^ 2) ^ p) ≤
      ∑ i : Fin n, ∑ s : Fin n,
        adjWeight G i s * ⟪x i - x s, vecSignedPow (1 / α₁) (x i - x s)⟫_ℝ :=
    Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun s _ ↦
      mul_le_mul_of_nonneg_left (vec_signedPow_lower_bound hα (x i - x s)) (adjWeight_nonneg G i s)
  have hfrac := PaperLib.Real.sum_abs_rpow_le (Finset.univ : Finset (Fin n × Fin n))
    (fun e : Fin n × Fin n ↦ adjWeight G e.1 e.2 * ‖x e.1 - x e.2‖ ^ 2) hp₀
  rw [max_eq_right (Real.rpow_le_one_of_one_le_of_nonpos
    (by exact_mod_cast Finset.card_pos.mpr (Finset.univ_nonempty : (Finset.univ :
      Finset (Fin n × Fin n)).Nonempty)) (by linarith)), one_mul] at hfrac
  simp_rw [abs_of_nonneg (mul_nonneg (adjWeight_nonneg G _ _) (sq_nonneg _)),
    Fintype.sum_prod_type] at hfrac
  rw [show (∑ i : Fin n, ∑ s : Fin n, (adjWeight G i s * ‖x i - x s‖ ^ 2) ^ p) =
      ∑ i : Fin n, ∑ s : Fin n, adjWeight G i s * (‖x i - x s‖ ^ 2) ^ p from
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun s _ ↦ by
      by_cases hadj : G.Adj i s <;> simp [hadj, Real.zero_rpow hp₀.ne']] at hfrac
  have hconn := (undirectedConnectedTopology_iff.mp hG).sum_sq_le_card_mul_sum_adj_sq x
  simp only [Fintype.card_fin] at hconn
  rw [show (∑ i : Fin n, ∑ s : Fin n, if G.Adj i s then ‖x i - x s‖ ^ 2 else 0) =
      ∑ i : Fin n, ∑ s : Fin n, adjWeight G i s * ‖x i - x s‖ ^ 2 from
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun s _ ↦ by
      by_cases h : G.Adj i s <;> simp [h],
    show (∑ i : Fin n, ∑ j : Fin n, ‖x i - x j‖ ^ 2) = 2 * estimatorLyapunov x by
      rw [estimatorLyapunov_apply]; ring] at hconn
  have hrpow := Real.rpow_le_rpow (mul_nonneg (by positivity) (estimatorLyapunov_nonneg x))
    (show (2 / (n : ℝ) ^ 4) * estimatorLyapunov x ≤
        ∑ i : Fin n, ∑ s : Fin n, adjWeight G i s * ‖x i - x s‖ ^ 2 by
      rw [div_mul_eq_mul_div, div_le_iff₀ (pow_pos hn_pos 4)]; linarith) hp₀.le
  rw [Real.mul_rpow (by positivity) (estimatorLyapunov_nonneg x)] at hrpow
  exact (mul_le_mul_of_nonpos_left ((hrpow.trans hfrac).trans h1)
    (neg_nonpos.mpr (mul_nonneg hn_pos.le hk.le))).trans_eq (by ring)

private lemma estimatorVel_deriv_le {n m : ℕ} [NeZero m] {obs : Fin n → Fin m → Prop}
    [DecidableRel obs] (hobs : LeastObservation obs) {vL : ℝ → Fin m → Vec2} {β : ℝ}
    (hv : BoundedLeaderVelocity m vL β) (x : Fin n → Vec2) {t : ℝ} (ht : 0 ≤ t) :
    (∑ i : Fin n, ∑ j : Fin n,
      ⟪x i - x j, observedTargetPart obs (vL t) i - observedTargetPart obs (vL t) j⟫_ℝ) ≤
      (2 * Real.sqrt 2 * (n : ℝ) ^ 2 * β) * (estimatorLyapunov x) ^ (1 / 2 : ℝ) := by
  have hβ : 0 ≤ β := hv.1.le
  have hsum1 : (∑ i : Fin n, ∑ j : Fin n,
      ⟪x i - x j, observedTargetPart obs (vL t) i - observedTargetPart obs (vL t) j⟫_ℝ) ≤
      2 * (n : ℝ) * β * ∑ i : Fin n, ∑ j : Fin n, ‖x i - x j‖ := by
    simp_rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
    have hsub : ‖observedTargetPart obs (vL t) i - observedTargetPart obs (vL t) j‖ ≤
        2 * (n : ℝ) * β := (norm_sub_le _ _).trans <| (add_le_add
      (norm_observedTargetPart_vel_le hobs hv i ht)
      (norm_observedTargetPart_vel_le hobs hv j ht)).trans_eq (by ring)
    exact (real_inner_le_norm _ _).trans
      ((mul_le_mul_of_nonneg_left hsub (norm_nonneg _)).trans_eq (by ring))
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n × Fin n))
    (fun _ ↦ (1 : ℝ)) (fun e : Fin n × Fin n ↦ ‖x e.1 - x e.2‖)
  simp_rw [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_mul, ← sq, Fintype.sum_prod_type] at hcs
  rw [show (∑ i : Fin n, ∑ j : Fin n, ‖x i - x j‖ ^ 2) = 2 * estimatorLyapunov x by
    rw [estimatorLyapunov_apply]; ring] at hcs
  have hs := Real.sqrt_le_sqrt hcs
  rw [Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _),
    show (n : ℝ) ^ 2 * (2 * estimatorLyapunov x) = 2 * (n : ℝ) ^ 2 * estimatorLyapunov x by ring,
    Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num), Real.sqrt_sq (Nat.cast_nonneg n),
    Real.sqrt_eq_rpow (estimatorLyapunov x)] at hs
  exact hsum1.trans ((mul_le_mul_of_nonneg_left hs (by positivity)).trans_eq (by ring))

/-- Rigorous Lyapunov differential inequality `V̇₁ ≤ -c₁ * V₁ ^ p + c₂ * V₁ ^ (1/2)` with
`p = (α₁ + 1) / (2 * α₁)`, `c₁ = n * k_e * (2 / n^4)^p`, and `c₂ = 2 * √2 * n^2 * β`. -/
theorem estimatorLyapunov_deriv_le {n m : ℕ} [NeZero n] [NeZero m]
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (hG : UndirectedConnectedTopology G)
    {obs : Fin n → Fin m → Prop} [DecidableRel obs] (hobs : LeastObservation obs)
    {vL : ℝ → Fin m → Vec2} {β : ℝ} (hv : BoundedLeaderVelocity m vL β)
    {k_e α₁ : ℝ} (hk : 0 < k_e) (hα : 1 < α₁) (r : ℝ → Fin n → Vec2) {t : ℝ} (ht : 0 ≤ t) :
    let p : ℝ := (α₁ + 1) / (2 * α₁)
    let c₁ : ℝ := (n : ℝ) * k_e * (2 / (n : ℝ) ^ 4) ^ p
    let c₂ : ℝ := 2 * Real.sqrt 2 * (n : ℝ) ^ 2 * β
    (∑ i : Fin n, ∑ j : Fin n, ⟪r t i - r t j, estimatorStateDeriv G obs vL k_e α₁ r t i -
      estimatorStateDeriv G obs vL k_e α₁ r t j⟫_ℝ) ≤
      -c₁ * (estimatorLyapunov (r t)) ^ p + c₂ * (estimatorLyapunov (r t)) ^ (1 / 2 : ℝ) := by
  have hsplit : (∑ i : Fin n, ∑ j : Fin n, ⟪r t i - r t j,
      estimatorStateDeriv G obs vL k_e α₁ r t i - estimatorStateDeriv G obs vL k_e α₁ r t j⟫_ℝ) =
      (∑ i : Fin n, ∑ j : Fin n, ⟪r t i - r t j,
        estimatorPhiRhs G k_e α₁ (r t) i - estimatorPhiRhs G k_e α₁ (r t) j⟫_ℝ) +
      (∑ i : Fin n, ∑ j : Fin n, ⟪r t i - r t j,
        observedTargetPart obs (vL t) i - observedTargetPart obs (vL t) j⟫_ℝ) := by
    simp_rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      simp_rw [estimatorStateDeriv_apply]; rw [← inner_add_right]; congr 1; abel
  rw [hsplit]
  exact add_le_add (estimatorPhi_deriv_le hG hk hα (r t)) (estimatorVel_deriv_le hobs hv (r t) ht)

/-! ### 3. Theorem 3, Parameter-Tuning Bounds, and Non-Vacuity Witness -/

/-- Rigorous Lyapunov sublevel bound
`((η + 2 √2 n^2 β) / (n k_e (2 / n^4)^((α₁ + 1) / (2 α₁))))^(2 α₁)`. -/
noncomputable def estimatorSublevelBound (n : ℕ) (β k_e α₁ η : ℝ) : ℝ :=
  ((η + 2 * Real.sqrt 2 * (n : ℝ) ^ 2 * β) /
    ((n : ℝ) * k_e * (2 / (n : ℝ) ^ 4) ^ ((α₁ + 1) / (2 * α₁)))) ^ (2 * α₁)

theorem estimatorSublevelBound_def : estimatorSublevelBound = fun (n : ℕ) (β k_e α₁ η : ℝ) ↦
    ((η + 2 * Real.sqrt 2 * (n : ℝ) ^ 2 * β) /
      ((n : ℝ) * k_e * (2 / (n : ℝ) ^ 4) ^ ((α₁ + 1) / (2 * α₁)))) ^ (2 * α₁) := by rfl

@[simp] theorem estimatorSublevelBound_apply (n : ℕ) (β k_e α₁ η : ℝ) :
    estimatorSublevelBound n β k_e α₁ η = ((η + 2 * Real.sqrt 2 * (n : ℝ) ^ 2 * β) /
      ((n : ℝ) * k_e * (2 / (n : ℝ) ^ 4) ^ ((α₁ + 1) / (2 * α₁)))) ^ (2 * α₁) := by rfl

theorem estimatorSublevelBound_pos {n : ℕ} [NeZero n] {β k_e α₁ η : ℝ}
    (hβ : 0 ≤ β) (hk : 0 < k_e) (hη : 0 < η) : 0 < estimatorSublevelBound n β k_e α₁ η := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  rw [estimatorSublevelBound_apply]
  exact Real.rpow_pos_of_pos (div_pos (by positivity)
    (mul_pos (mul_pos hn_pos hk) (Real.rpow_pos_of_pos (by positivity) _))) _

/-- Rigorous estimator error bound `√(estimatorSublevelBound n β k_e α₁ η)`. -/
noncomputable def estimatorAccuracyBound (n : ℕ) (β k_e α₁ η : ℝ) : ℝ :=
  Real.sqrt (estimatorSublevelBound n β k_e α₁ η)

theorem estimatorAccuracyBound_def : estimatorAccuracyBound = fun (n : ℕ) (β k_e α₁ η : ℝ) ↦
    Real.sqrt (estimatorSublevelBound n β k_e α₁ η) := by rfl

@[simp] theorem estimatorAccuracyBound_apply (n : ℕ) (β k_e α₁ η : ℝ) :
    estimatorAccuracyBound n β k_e α₁ η = Real.sqrt (estimatorSublevelBound n β k_e α₁ η) := by rfl

theorem estimatorAccuracyBound_pos {n : ℕ} [NeZero n] {β k_e α₁ η : ℝ}
    (hβ : 0 ≤ β) (hk : 0 < k_e) (hη : 0 < η) : 0 < estimatorAccuracyBound n β k_e α₁ η := by
  rw [estimatorAccuracyBound_apply]; exact Real.sqrt_pos.mpr (estimatorSublevelBound_pos hβ hk hη)

/-- Finite-time sublevel entrance: for any `η > 0`, `estimatorLyapunov (r t)` enters and remains
inside `[0, estimatorSublevelBound n β k_e α₁ η]` for all
`t ≥ 2 * √(max (V₁(r 0) - f*) 0) / η`. -/
theorem estimatorLyapunov_finiteTime_sublevel {n m : ℕ} [NeZero n] [NeZero m]
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (hG : UndirectedConnectedTopology G)
    {obs : Fin n → Fin m → Prop} [DecidableRel obs] (hobs : LeastObservation obs)
    {pL vL : ℝ → Fin m → Vec2} {β : ℝ} (hv : BoundedLeaderVelocity m vL β)
    (hp : IsLeaderTrajectory m pL vL) {k_e α₁ η : ℝ} (hk : 0 < k_e) (hα : 1 < α₁)
    (hη : 0 < η) {Φ r : ℝ → Fin n → Vec2}
    (htraj : IsContinuousEstimatorTraj G obs pL k_e α₁ Φ r) :
    let fstar : ℝ := estimatorSublevelBound n β k_e α₁ η
    ∀ t ≥ 2 * Real.sqrt (max (estimatorLyapunov (r 0) - fstar) 0) / η,
      estimatorLyapunov (r t) ≤ fstar := by
  intro fstar t ht
  have hα_pos : 0 < α₁ := lt_trans zero_lt_one hα
  have hf_pos : 0 < fstar := estimatorSublevelBound_pos hv.1.le hk hη
  let v : ℝ → ℝ := fun s ↦ max (estimatorLyapunov (r s) - fstar) 0
  let v' : ℝ → ℝ := fun s ↦ ∑ i : Fin n, ∑ j : Fin n, ⟪r s i - r s j,
    estimatorStateDeriv G obs vL k_e α₁ r s i - estimatorStateDeriv G obs vL k_e α₁ r s j⟫_ℝ
  have hv_cont : ContinuousOn v (Ici 0) :=
    ((estimatorLyapunov_continuousOn htraj hp).sub continuousOn_const).sup continuousOn_const
  have hv_deriv : ∀ s > 0, 0 < v s → HasDerivAt v (v' s) s ∧ v' s ≤ -η * v s ^ (1 / 2 : ℝ) := by
    intro s hs hvs
    have hlt : fstar < estimatorLyapunov (r s) := by
      by_contra hle; linarith [max_eq_right (sub_nonpos.mpr (not_lt.mp hle))]
    have hder_V := estimatorLyapunov_hasDerivAt htraj hp hs
    have hev : ∀ᶠ u in 𝓝 s, 0 < estimatorLyapunov (r u) - fstar :=
      (hder_V.sub_const fstar).continuousAt.eventually (Ioi_mem_nhds (sub_pos.mpr hlt))
    refine ⟨(hder_V.sub_const fstar).congr_of_eventuallyEq
      (hev.mono fun _ hu ↦ max_eq_left hu.le), ?_⟩
    have hle_deriv := estimatorLyapunov_deriv_le hG hobs hv hk hα r hs.le; dsimp only at hle_deriv
    let p := (α₁ + 1) / (2 * α₁); let c₁ := (n : ℝ) * k_e * (2 / (n : ℝ) ^ 4) ^ p
    let c₂ := 2 * Real.sqrt 2 * (n : ℝ) ^ 2 * β; let V := estimatorLyapunov (r s)
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
    have hc₁_pos : 0 < c₁ := mul_pos (mul_pos hn_pos hk) (Real.rpow_pos_of_pos (by positivity) p)
    have hV_pos : 0 < V := hf_pos.trans hlt
    have hVp : V ^ p = V ^ (1 / (2 * α₁)) * V ^ (1 / 2 : ℝ) := by
      rw [show p = 1 / (2 * α₁) + 1 / 2 by dsimp only [p]; field_simp [hα_pos.ne']; ring,
        Real.rpow_add hV_pos]
    have hf_rpow : fstar ^ (1 / (2 * α₁)) = (η + c₂) / c₁ := by
      dsimp only [fstar, c₁, c₂, p]
      rw [estimatorSublevelBound_apply, ← Real.rpow_mul (div_nonneg (by have := hv.1; positivity)
        hc₁_pos.le), show 2 * α₁ * (1 / (2 * α₁)) = 1 by field_simp [hα_pos.ne'], Real.rpow_one]
    have hcoeff : -c₁ * V ^ (1 / (2 * α₁)) + c₂ ≤ -η := by
      have hm := mul_le_mul_of_nonneg_left
        (hf_rpow ▸ Real.rpow_le_rpow hf_pos.le hlt.le (by positivity)) hc₁_pos.le
      rw [mul_div_cancel₀ _ hc₁_pos.ne'] at hm; linarith
    have hvs_le : v s ^ (1 / 2 : ℝ) ≤ V ^ (1 / 2 : ℝ) := by
      rw [show v s = V - fstar from max_eq_left (sub_pos.mpr hlt).le]
      exact Real.rpow_le_rpow (sub_pos.mpr hlt).le (by linarith) (by norm_num)
    calc v' s ≤ -c₁ * V ^ p + c₂ * V ^ (1 / 2 : ℝ) := hle_deriv
      _ = (-c₁ * V ^ (1 / (2 * α₁)) + c₂) * V ^ (1 / 2 : ℝ) := by rw [hVp]; ring
      _ ≤ -η * V ^ (1 / 2 : ℝ) := mul_le_mul_of_nonneg_right hcoeff (Real.rpow_nonneg hV_pos.le _)
      _ ≤ -η * v s ^ (1 / 2 : ℝ) := mul_le_mul_of_nonpos_left hvs_le (neg_nonpos.mpr hη.le)
  have hv_t : v t = 0 := (ODE.finiteTime_lyapunov_decay hη (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1) hv_cont (fun _ _ ↦ le_max_right _ 0) hv_deriv).1 t <| by
      rwa [show v 0 ^ (1 - (1 / 2 : ℝ)) / (η * (1 - (1 / 2 : ℝ))) =
          2 * Real.sqrt (max (estimatorLyapunov (r 0) - fstar) 0) / η by
        dsimp only [v]; rw [show (1 - (1 / 2 : ℝ)) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
        field_simp [hη.ne']]
  linarith [le_max_left (estimatorLyapunov (r t) - fstar) 0, hv_t]

/-- Estimator convergence bound for arbitrary initialization `Φ 0` (without `∑ Φ 0 = 0`). -/
theorem continuousEstimator_bounded_of_general_init {n m : ℕ} [NeZero n] [NeZero m]
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (hG : UndirectedConnectedTopology G)
    {obs : Fin n → Fin m → Prop} [DecidableRel obs] (hobs : LeastObservation obs)
    {pL vL : ℝ → Fin m → Vec2} {β : ℝ} (hv : BoundedLeaderVelocity m vL β)
    (hp : IsLeaderTrajectory m pL vL) {k_e α₁ η : ℝ} (hk : 0 < k_e) (hα : 1 < α₁)
    (hη : 0 < η) {Φ r : ℝ → Fin n → Vec2}
    (htraj : IsContinuousEstimatorTraj G obs pL k_e α₁ Φ r) :
    let T₁ : ℝ := 2 * Real.sqrt (max (estimatorLyapunov (r 0) -
      estimatorSublevelBound n β k_e α₁ η) 0) / η
    ∀ t ≥ T₁, ∀ i : Fin n, ‖r t i - leaderAveragePos (pL t)‖ ≤
      estimatorAccuracyBound n β k_e α₁ η + ‖(n : ℝ)⁻¹ • ∑ j : Fin n, Φ 0 j‖ := by
  intro T₁ t ht i
  have ht0 : 0 ≤ t := (show 0 ≤ T₁ by dsimp only [T₁]; positivity).trans ht
  have hsub := estimatorLyapunov_finiteTime_sublevel hG hobs hv hp hk hα hη htraj t ht
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have havg : r t i - leaderAveragePos (pL t) =
      (r t i - (n : ℝ)⁻¹ • ∑ j : Fin n, r t j) + (n : ℝ)⁻¹ • ∑ j : Fin n, Φ 0 j := by
    rw [average_estimator_eq_lap hobs htraj ht0]; abel
  have hpair_le : ‖r t i - (n : ℝ)⁻¹ • ∑ j : Fin n, r t j‖ ≤
      estimatorAccuracyBound n β k_e α₁ η := by
    rw [show r t i - ((n : ℝ)⁻¹ • ∑ j : Fin n, r t j) = (n : ℝ)⁻¹ • ∑ j : Fin n, (r t i - r t j) by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        ← Nat.cast_smul_eq_nsmul ℝ, smul_sub, smul_smul, inv_mul_cancel₀ hn_pos.ne', one_smul],
      norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn_pos.le), estimatorAccuracyBound_apply]
    refine (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans <|
      Finset.sum_le_sum (g := fun _ ↦ Real.sqrt (estimatorLyapunov (r t))) fun j _ ↦
        norm_sub_le_sqrt_estimatorLyapunov (r t) i j) (inv_nonneg.mpr hn_pos.le)).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
      inv_mul_cancel₀ hn_pos.ne', one_mul]
    exact Real.sqrt_le_sqrt hsub
  exact havg ▸ (norm_add_le _ _).trans (add_le_add hpair_le le_rfl)

/-- Explicit form of **Theorem 3** for `α₁ = p₁ / q₁`. -/
theorem continuousEstimator_finiteTime_bound {n m : ℕ} [NeZero n] [NeZero m]
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (hG : UndirectedConnectedTopology G)
    {obs : Fin n → Fin m → Prop} [DecidableRel obs] (hobs : LeastObservation obs)
    {pL vL : ℝ → Fin m → Vec2} {β : ℝ} (hv : BoundedLeaderVelocity m vL β)
    (hp : IsLeaderTrajectory m pL vL) {p₁ q₁ : ℕ} (_hp₁ : Odd p₁) (_hq₁ : Odd q₁)
    (hq₁_pos : 0 < q₁) (hqp : q₁ < p₁) {k_e η : ℝ} (hk : 0 < k_e) (hη : 0 < η)
    {Φ r : ℝ → Fin n → Vec2}
    (htraj : IsContinuousEstimatorTraj G obs pL k_e ((p₁ : ℝ) / q₁) Φ r)
    (hinit : ∑ i : Fin n, Φ 0 i = 0) :
    let α₁ : ℝ := (p₁ : ℝ) / q₁
    let T₁ : ℝ := 2 * Real.sqrt (max (estimatorLyapunov (r 0) -
      estimatorSublevelBound n β k_e α₁ η) 0) / η
    let ε : ℝ := estimatorAccuracyBound n β k_e α₁ η
    0 ≤ T₁ ∧ 0 < ε ∧ ∀ t ≥ T₁, ∀ i : Fin n, ‖r t i - leaderAveragePos (pL t)‖ ≤ ε := by
  intro α₁ T₁ ε
  have hα₁ : 1 < α₁ := by
    dsimp only [α₁]; rw [one_lt_div (Nat.cast_pos.mpr hq₁_pos)]; exact_mod_cast hqp
  refine ⟨by dsimp only [T₁]; positivity, estimatorAccuracyBound_pos hv.1.le hk hη, fun t ht i ↦ ?_⟩
  have hgen := continuousEstimator_bounded_of_general_init hG hobs hv hp hk hα₁ hη htraj t ht i
  rwa [hinit, smul_zero, norm_zero, add_zero] at hgen

/-- **Theorem 3**: under Assumptions 1–3, the continuous
estimator (10) with `α₁ = p₁ / q₁` (`p₁ > q₁ > 0` odd) and zero-sum initialization achieves
`‖r_i(t) - p̄^t(t)‖₂ ≤ ε` for all `t ≥ T₁`. -/
theorem continuousEstimator_finiteTime_convergent {n m : ℕ} [NeZero n] [NeZero m]
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (hG : UndirectedConnectedTopology G)
    {obs : Fin n → Fin m → Prop} [DecidableRel obs] (hobs : LeastObservation obs)
    {pL vL : ℝ → Fin m → Vec2} {β : ℝ} (hv : BoundedLeaderVelocity m vL β)
    (hp : IsLeaderTrajectory m pL vL) {p₁ q₁ : ℕ} (hp₁ : Odd p₁) (hq₁ : Odd q₁)
    (hq₁_pos : 0 < q₁) (hqp : q₁ < p₁) {k_e : ℝ} (hk : 0 < k_e)
    {Φ r : ℝ → Fin n → Vec2}
    (htraj : IsContinuousEstimatorTraj G obs pL k_e ((p₁ : ℝ) / q₁) Φ r)
    (hinit : ∑ i : Fin n, Φ 0 i = 0) :
    ∃ T₁ ≥ 0, ∃ ε > 0, ∀ t ≥ T₁, ∀ i : Fin n, ‖r t i - leaderAveragePos (pL t)‖ ≤ ε := by
  obtain ⟨hT₁, hε, hbound⟩ := continuousEstimator_finiteTime_bound hG hobs hv hp hp₁ hq₁ hq₁_pos
    hqp hk zero_lt_one htraj hinit
  exact ⟨_, hT₁, _, hε, hbound⟩

/-- Parameter adjustability: any desired accuracy `ε_d > 0` is achieved by choosing `k_e`
sufficiently large. -/
theorem continuousEstimator_tunable_accuracy {n : ℕ} [NeZero n] {β α₁ η ε_d : ℝ}
    (hβ : 0 ≤ β) (hα : 0 < α₁) (hη : 0 < η) (hε : 0 < ε_d) :
    ∃ K_e > 0, ∀ k_e ≥ K_e, estimatorAccuracyBound n β k_e α₁ η ≤ ε_d := by
  let dp := (2 / (n : ℝ) ^ 4) ^ ((α₁ + 1) / (2 * α₁))
  let num := η + 2 * Real.sqrt 2 * (n : ℝ) ^ 2 * β
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hdp_pos : 0 < dp := Real.rpow_pos_of_pos (by positivity) _
  have hεp : 0 < ε_d ^ (1 / α₁) := Real.rpow_pos_of_pos hε _
  refine ⟨num / ((n : ℝ) * dp * ε_d ^ (1 / α₁)), by positivity, fun k_e hk_ge ↦ ?_⟩
  have hk_pos : 0 < k_e := lt_of_lt_of_le (by positivity) hk_ge
  have hdiv_le : num / ((n : ℝ) * k_e * dp) ≤ ε_d ^ (1 / α₁) := by
    have hm := mul_le_mul_of_nonneg_right hk_ge (by positivity : 0 ≤ (n : ℝ) * dp * ε_d ^ (1 / α₁))
    rw [div_mul_cancel₀ _ (by positivity)] at hm; rw [div_le_iff₀ (by positivity)]; linarith
  rw [estimatorAccuracyBound_apply, estimatorSublevelBound_apply]
  change Real.sqrt ((num / ((n : ℝ) * k_e * dp)) ^ (2 * α₁)) ≤ ε_d
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity), show 2 * α₁ * (1 / 2 : ℝ) = α₁ by ring]
  exact (Real.rpow_le_rpow (by positivity) hdiv_le hα.le).trans_eq
    (by rw [← Real.rpow_mul hε.le, one_div_mul_cancel hα.ne', Real.rpow_one])

/-- Paper's optimistic threshold formula `((η + 2 n β) / (n k_e)) ^ α₁`. -/
noncomputable def paperOptimisticThreshold (n : ℕ) (β k_e α₁ η : ℝ) : ℝ :=
  ((η + 2 * (n : ℝ) * β) / ((n : ℝ) * k_e)) ^ α₁

theorem paperOptimisticThreshold_def : paperOptimisticThreshold = fun (n : ℕ) (β k_e α₁ η : ℝ) ↦
    ((η + 2 * (n : ℝ) * β) / ((n : ℝ) * k_e)) ^ α₁ := by rfl

@[simp] theorem paperOptimisticThreshold_apply (n : ℕ) (β k_e α₁ η : ℝ) :
    paperOptimisticThreshold n β k_e α₁ η =
      ((η + 2 * (n : ℝ) * β) / ((n : ℝ) * k_e)) ^ α₁ := by rfl

/-- Logarithmic tuning criterion on `α₁` for `paperOptimisticThreshold < ε_d`
(`contineous_main.tex:444`). -/
theorem paper_tuning_alpha_log_criterion {n : ℕ} [NeZero n] {β k_e α₁ η ε_d : ℝ}
    (hβ : 0 ≤ β) (hη : 0 < η) (hk : 0 < k_e)
    (h_gain : η + 2 * (n : ℝ) * β < (n : ℝ) * k_e) (hε₀ : 0 < ε_d)
    (hα₁ : Real.log ε_d / (Real.log (η + 2 * (n : ℝ) * β) - Real.log ((n : ℝ) * k_e)) < α₁) :
    paperOptimisticThreshold n β k_e α₁ η < ε_d := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  let A := η + 2 * (n : ℝ) * β; let B := (n : ℝ) * k_e
  have hA_pos : 0 < A := by positivity
  have hB_pos : 0 < B := mul_pos hn_pos hk
  have hlog_neg : Real.log A - Real.log B < 0 := sub_neg.mpr (Real.log_lt_log hA_pos h_gain)
  have hmul : α₁ * (Real.log A - Real.log B) < Real.log ε_d := by
    have hlt := mul_lt_mul_of_neg_right hα₁ hlog_neg; rwa [div_mul_cancel₀ _ hlog_neg.ne] at hlt
  rwa [paperOptimisticThreshold_apply, ← Real.log_lt_log_iff
    (Real.rpow_pos_of_pos (div_pos hA_pos hB_pos) α₁) hε₀,
    Real.log_rpow (div_pos hA_pos hB_pos), Real.log_div hA_pos.ne' hB_pos.ne']

/-- **Case-1 counterexample to Theorem 3 without zero-sum initialization**
(`contineous_main.tex:364, 428`): when `∑ i, Φ 0 i ≠ 0`, `n⁻¹ ∑ r_i(t)` differs from
`leaderAveragePos (pL t)` by a constant offset, so `‖r_i(t) - p̄^t(t)‖ = 1` persists for all
`t ≥ 0` and cannot be made smaller by tuning `k_e` or `α₁`. -/
theorem theorem3_nonzero_phi_sum_counterexample :
    let G : SimpleGraph (Fin 2) := ⊤
    let obs : Fin 2 → Fin 1 → Prop := fun _ _ ↦ True
    let e₀ : Vec2 := mkVec2 1 0
    let pL : ℝ → Fin 1 → Vec2 := fun t _ ↦ t • e₀
    let vL : ℝ → Fin 1 → Vec2 := fun _ _ ↦ e₀
    let Φ : ℝ → Fin 2 → Vec2 := fun _ _ ↦ e₀
    let r : ℝ → Fin 2 → Vec2 := fun t _ ↦ e₀ + t • e₀
    UndirectedConnectedTopology G ∧ LeastObservation obs ∧
      BoundedLeaderVelocity 1 vL 1 ∧ IsLeaderTrajectory 1 pL vL ∧
      (∀ k_e : ℝ, ∀ p₁ q₁ : ℕ, 0 < k_e → Odd p₁ → Odd q₁ → 0 < q₁ → q₁ < p₁ →
        IsContinuousEstimatorTraj G obs pL k_e ((p₁ : ℝ) / q₁) Φ r) ∧
      ∑ i : Fin 2, Φ 0 i ≠ 0 ∧
      ∀ t : ℝ, ∀ i : Fin 2, ‖r t i - leaderAveragePos (pL t)‖ = 1 := by
  intro G obs e₀ pL vL Φ r
  have hG : UndirectedConnectedTopology G := by
    rw [undirectedConnectedTopology_iff]
    exact ⟨fun u v ↦ if h : u = v then ⟨h ▸ .nil⟩ else ⟨.cons h .nil⟩⟩
  have hobs : LeastObservation obs := fun _ ↦ ⟨0, (mem_observingFollowers obs 0 _).mpr trivial⟩
  have he₀_norm : ‖e₀‖ = 1 := by rw [norm_vec2_eq_sqrt]; simp [e₀]
  have hv : BoundedLeaderVelocity 1 vL 1 := ⟨zero_lt_one, fun _ _ _ ↦ by simp [vL, he₀_norm]⟩
  have hp : IsLeaderTrajectory 1 pL vL :=
    fun _ t _ ↦ by simpa [pL, vL] using (hasDerivAt_id t).smul_const e₀
  have hpart : ∀ (i : Fin 2) (t : ℝ), observedTargetPart obs (pL t) i = t • e₀ := fun i t ↦ by
    have hL : observedLeaders obs i = Finset.univ :=
      Finset.eq_univ_of_forall fun j ↦ (mem_observedLeaders obs i j).mpr trivial
    have hF : observingFollowers obs 0 = Finset.univ :=
      Finset.eq_univ_of_forall fun a ↦ (mem_observingFollowers obs a 0).mpr trivial
    rw [observedTargetPart_apply, hL, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, hF, Finset.card_univ, Fintype.card_fin]
    dsimp only [pL]; rw [smul_smul]; norm_num
  have htraj : ∀ k_e : ℝ, ∀ p₁ q₁ : ℕ, 0 < k_e → Odd p₁ → Odd q₁ → 0 < q₁ → q₁ < p₁ →
      IsContinuousEstimatorTraj G obs pL k_e ((p₁ : ℝ) / q₁) Φ r := by
    intro k_e p₁ q₁ _ _ _ _ _
    refine ⟨fun i t _ ↦ by simp only [r, hpart i t, Φ], fun i t _ ↦ ?_⟩
    have hrhs : estimatorPhiRhs G k_e ((p₁ : ℝ) / q₁) (r t) i = 0 := by
      rw [estimatorPhiRhs_apply]
      have hsum : ∑ j : Fin 2, adjWeight G i j •
          vecSignedPow (1 / ((p₁ : ℝ) / q₁)) (r t j - r t i) = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by simp [r, sub_self, vecSignedPow_zero]
      rw [hsum, smul_zero]
    rw [hrhs]; exact hasDerivAt_const t e₀
  refine ⟨hG, hobs, hv, hp, htraj, fun hsum ↦ ?_, fun t i ↦ ?_⟩
  · have h0 := congrArg (fun v : Vec2 ↦ v 0) hsum
    simp [Φ, e₀] at h0
  · have hlap : leaderAveragePos (pL t) = t • e₀ := by
      rw [leaderAveragePos_def, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
      simp [pL]
    rw [hlap]; simp only [r, add_sub_cancel_right, he₀_norm]

/-- **Case-1 counterexample to Theorem 3's optimistic differential inequality and threshold**
(`contineous_main.tex:407, 414, 421, 434`): on $P_4$ with $m = 2$, $k_e = 2$, $\alpha_1 = 3$,
$\beta = 1$, and zero-sum initialization $\sum_{i=0}^3 \Phi_i(0) = 0$, the stationary estimate
$\mathbf{r}_i(t) \equiv [(3/2, 0), (1/2, 0), (-1/2, 0), (-3/2, 0)]$ satisfies
`IsContinuousEstimatorTraj` and `estimatorLyapunov (r t) = 20` ($\dot{V}_1 = 0$), strictly
violating line 407 (`-n k_e V_1^{2/3} + 2 n β V_1^{1/2} < 0 = \dot{V}_1`) and exceeding
`paperOptimisticThreshold 4 1 2 3 η < 3/2 = ‖r t 0 - p̄^t(t)‖` for all `η ∈ (0, 1]`. -/
theorem theorem3_optimistic_threshold_counterexample :
    let G : SimpleGraph (Fin 4) :=
      { Adj := fun i j ↦ (i.val + 1 = j.val) ∨ (j.val + 1 = i.val)
        symm := ⟨fun _ _ h ↦ h.symm⟩
        loopless := ⟨fun _ h ↦ by omega⟩ }
    let obs : Fin 4 → Fin 2 → Prop := fun i j ↦ (i = 0 ∧ j = 0) ∨ (i = 3 ∧ j = 1)
    let e₀ : Vec2 := mkVec2 1 0
    let pL : ℝ → Fin 2 → Vec2 := fun t j ↦ if j = 0 then t • e₀ else (-t) • e₀
    let vL : ℝ → Fin 2 → Vec2 := fun _ j ↦ if j = 0 then e₀ else -e₀
    let r : ℝ → Fin 4 → Vec2 :=
      fun _ i ↦ ![(3 / 2 : ℝ) • e₀, (1 / 2 : ℝ) • e₀, -(1 / 2 : ℝ) • e₀, -(3 / 2 : ℝ) • e₀] i
    let Φ : ℝ → Fin 4 → Vec2 := fun t i ↦ r t i - observedTargetPart obs (pL t) i
    UndirectedConnectedTopology G ∧ LeastObservation obs ∧
      BoundedLeaderVelocity 2 vL 1 ∧ IsLeaderTrajectory 2 pL vL ∧
      (∀ [DecidableRel G.Adj],
        IsContinuousEstimatorTraj G obs pL 2 ((3 : ℕ) / (1 : ℕ)) Φ r) ∧
      ∑ i : Fin 4, Φ 0 i = 0 ∧
      estimatorLyapunov (r 0) = 20 ∧
      -(4 : ℝ) * 2 * (estimatorLyapunov (r 0)) ^ (((3 : ℝ) + 1) / (2 * (3 : ℝ))) +
          2 * 4 * 1 * (estimatorLyapunov (r 0)) ^ (1 / 2 : ℝ) < 0 ∧
      ∀ η : ℝ, 0 < η → η ≤ 1 → ∀ t ≥ 0,
        paperOptimisticThreshold 4 1 2 3 η < ‖r t 0 - leaderAveragePos (pL t)‖ := by
  intro G obs e₀ pL vL r Φ
  have hG : UndirectedConnectedTopology G := by
    rw [undirectedConnectedTopology_iff]
    have h01 : G.Adj 0 1 := by dsimp [G]; decide
    have h12 : G.Adj 1 2 := by dsimp [G]; decide
    have h23 : G.Adj 2 3 := by dsimp [G]; decide
    have hreach0 : ∀ v : Fin 4, G.Reachable 0 v := fun v ↦ by
      fin_cases v
      · exact .refl 0
      · exact ⟨.cons h01 .nil⟩
      · exact ⟨.cons h01 (.cons h12 .nil)⟩
      · exact ⟨.cons h01 (.cons h12 (.cons h23 .nil))⟩
    exact ⟨fun u v ↦ (hreach0 u).symm.trans (hreach0 v)⟩
  have hobs : LeastObservation obs := fun j ↦ by
    fin_cases j
    · exact ⟨0, (mem_observingFollowers obs 0 0).mpr (by simp [obs])⟩
    · exact ⟨3, (mem_observingFollowers obs 3 1).mpr (by simp [obs])⟩
  have he₀_norm : ‖e₀‖ = 1 := by rw [norm_vec2_eq_sqrt]; simp [e₀]
  have hv : BoundedLeaderVelocity 2 vL 1 := ⟨zero_lt_one, fun j _ _ ↦ by
    fin_cases j <;> simp [vL, he₀_norm]⟩
  have hp : IsLeaderTrajectory 2 pL vL := fun j t _ ↦ by
    fin_cases j
    · simpa [pL, vL] using (hasDerivAt_id t).smul_const e₀
    · simpa [pL, vL, neg_smul] using ((hasDerivAt_id t).neg.smul_const e₀)
  have hpart : ∀ (i : Fin 4) (t : ℝ), observedTargetPart obs (pL t) i =
      ![(2 * t) • e₀, 0, 0, -(2 * t) • e₀] i := by
    intro i t
    have hF0 : observingFollowers obs 0 = {0} := by ext a; fin_cases a <;> decide
    have hF1 : observingFollowers obs 1 = {3} := by ext a; fin_cases a <;> decide
    fin_cases i
    · have hL : observedLeaders obs 0 = {0} := by ext j; fin_cases j <;> decide
      change observedTargetPart obs (pL t) 0 = (2 * t) • e₀
      rw [observedTargetPart_apply, hL, Finset.sum_singleton, hF0, Finset.card_singleton]
      dsimp only [pL]
      simp only [↓reduceIte, Nat.cast_one, inv_one, smul_smul]
      norm_num
    · have hL : observedLeaders obs 1 = ∅ := by ext j; fin_cases j <;> decide
      change observedTargetPart obs (pL t) 1 = 0
      simp [observedTargetPart_apply, hL]
    · have hL : observedLeaders obs 2 = ∅ := by ext j; fin_cases j <;> decide
      change observedTargetPart obs (pL t) 2 = 0
      simp [observedTargetPart_apply, hL]
    · have hL : observedLeaders obs 3 = {1} := by ext j; fin_cases j <;> decide
      change observedTargetPart obs (pL t) 3 = -(2 * t) • e₀
      rw [observedTargetPart_apply, hL, Finset.sum_singleton, hF1, Finset.card_singleton]
      dsimp only [pL]
      simp only [Fin.isValue, one_ne_zero, ↓reduceIte, Nat.cast_one, inv_one, one_smul]
      rw [show ((4 : ℕ) : ℝ) / ((2 : ℕ) : ℝ) = 2 by norm_num]
      module
  have hvec_sp : ∀ c : ℝ, vecSignedPow (1 / ((3 : ℕ) / (1 : ℕ))) (c • e₀) =
      ODE.signedPow (1 / 3 : ℝ) c • e₀ := fun c ↦ by ext k; fin_cases k <;> simp [e₀]
  have htraj : ∀ [DecidableRel G.Adj],
      IsContinuousEstimatorTraj G obs pL 2 ((3 : ℕ) / (1 : ℕ)) Φ r := by
    intro _
    refine ⟨fun i t _ ↦ by simp [Φ], fun i t _ ↦ ?_⟩
    have hsp1 : ODE.signedPow (1 / 3 : ℝ) 1 = 1 := by simp
    have hsp_neg1 : ODE.signedPow (1 / 3 : ℝ) (-1) = -1 := by simp
    have hna00 : ¬ G.Adj 0 0 := by dsimp [G]; decide
    have ha01 : G.Adj 0 1 := by dsimp [G]; decide
    have hna02 : ¬ G.Adj 0 2 := by dsimp [G]; decide
    have hna03 : ¬ G.Adj 0 3 := by dsimp [G]; decide
    have ha10 : G.Adj 1 0 := by dsimp [G]; decide
    have hna11 : ¬ G.Adj 1 1 := by dsimp [G]; decide
    have ha12 : G.Adj 1 2 := by dsimp [G]; decide
    have hna13 : ¬ G.Adj 1 3 := by dsimp [G]; decide
    have hna20 : ¬ G.Adj 2 0 := by dsimp [G]; decide
    have ha21 : G.Adj 2 1 := by dsimp [G]; decide
    have hna22 : ¬ G.Adj 2 2 := by dsimp [G]; decide
    have ha23 : G.Adj 2 3 := by dsimp [G]; decide
    have hna30 : ¬ G.Adj 3 0 := by dsimp [G]; decide
    have hna31 : ¬ G.Adj 3 1 := by dsimp [G]; decide
    have ha32 : G.Adj 3 2 := by dsimp [G]; decide
    have hna33 : ¬ G.Adj 3 3 := by dsimp [G]; decide
    fin_cases i
    · change HasDerivAt (fun s ↦ Φ s 0)
        (estimatorPhiRhs G 2 ((3 : ℕ) / (1 : ℕ)) (r t) 0) t
      have hΦ0_eq : (fun s ↦ Φ s 0) = fun s ↦ (3 / 2 - 2 * s) • e₀ := funext fun s ↦ by
        simp only [Φ, hpart 0 s]; dsimp [r]; module
      rw [hΦ0_eq, estimatorPhiRhs_apply, Fin.sum_univ_four,
        adjWeight_of_not_adj hna00, adjWeight_of_adj ha01,
        adjWeight_of_not_adj hna02, adjWeight_of_not_adj hna03]
      simp only [zero_smul, one_smul, zero_add, add_zero]
      rw [show r t 1 - r t 0 = (-1 : ℝ) • e₀ by dsimp [r]; module, hvec_sp, hsp_neg1, smul_smul]
      exact (((hasDerivAt_id t).const_mul 2).const_sub (3 / 2 : ℝ)).smul_const e₀ |>.congr_deriv
        (by norm_num [neg_smul])
    · change HasDerivAt (fun s ↦ Φ s 1)
        (estimatorPhiRhs G 2 ((3 : ℕ) / (1 : ℕ)) (r t) 1) t
      have hΦ1_eq : (fun s ↦ Φ s 1) = fun _ ↦ (1 / 2 : ℝ) • e₀ := funext fun s ↦ by
        dsimp [Φ]; rw [hpart 1 s]; simp [r]
      rw [hΦ1_eq, estimatorPhiRhs_apply, Fin.sum_univ_four,
        adjWeight_of_adj ha10, adjWeight_of_not_adj hna11,
        adjWeight_of_adj ha12, adjWeight_of_not_adj hna13]
      simp only [zero_smul, one_smul, add_zero]
      rw [show r t 0 - r t 1 = (1 : ℝ) • e₀ by dsimp [r]; module,
        show r t 2 - r t 1 = (-1 : ℝ) • e₀ by dsimp [r]; module,
        hvec_sp, hvec_sp, hsp1, hsp_neg1,
        show (2 : ℝ) • ((1 : ℝ) • e₀ + (-1 : ℝ) • e₀) = 0 by module]
      exact hasDerivAt_const t ((1 / 2 : ℝ) • e₀)
    · change HasDerivAt (fun s ↦ Φ s 2)
        (estimatorPhiRhs G 2 ((3 : ℕ) / (1 : ℕ)) (r t) 2) t
      have hΦ2_eq : (fun s ↦ Φ s 2) = fun _ ↦ -(1 / 2 : ℝ) • e₀ := funext fun s ↦ by
        dsimp [Φ]; rw [hpart 2 s]; simp [r, neg_smul]
      rw [hΦ2_eq, estimatorPhiRhs_apply, Fin.sum_univ_four,
        adjWeight_of_not_adj hna20, adjWeight_of_adj ha21,
        adjWeight_of_not_adj hna22, adjWeight_of_adj ha23]
      simp only [zero_smul, one_smul, zero_add, add_zero]
      rw [show r t 1 - r t 2 = (1 : ℝ) • e₀ by dsimp [r]; module,
        show r t 3 - r t 2 = (-1 : ℝ) • e₀ by dsimp [r]; module,
        hvec_sp, hvec_sp, hsp1, hsp_neg1,
        show (2 : ℝ) • ((1 : ℝ) • e₀ + (-1 : ℝ) • e₀) = 0 by module]
      exact hasDerivAt_const t (-(1 / 2 : ℝ) • e₀)
    · change HasDerivAt (fun s ↦ Φ s 3)
        (estimatorPhiRhs G 2 ((3 : ℕ) / (1 : ℕ)) (r t) 3) t
      have hΦ3_eq : (fun s ↦ Φ s 3) = fun s ↦ (2 * s - 3 / 2) • e₀ := funext fun s ↦ by
        simp only [Φ, hpart 3 s]; dsimp [r]; module
      rw [hΦ3_eq, estimatorPhiRhs_apply, Fin.sum_univ_four,
        adjWeight_of_not_adj hna30, adjWeight_of_not_adj hna31,
        adjWeight_of_adj ha32, adjWeight_of_not_adj hna33]
      simp only [zero_smul, one_smul, zero_add, add_zero]
      rw [show r t 2 - r t 3 = (1 : ℝ) • e₀ by dsimp [r]; module, hvec_sp, hsp1, one_smul]
      exact (((hasDerivAt_id t).const_mul 2).sub_const (3 / 2 : ℝ)).smul_const e₀ |>.congr_deriv
        (by norm_num)
  have hΦ0_sum : ∑ i : Fin 4, Φ 0 i = 0 := by
    simp only [Φ, hpart _ 0, mul_zero, zero_smul, Fin.sum_univ_four]
    dsimp [r]; module
  have hV_eq : estimatorLyapunov (r 0) = 20 := by
    rw [estimatorLyapunov_apply]
    have hcoeff : ∀ i j : Fin 4, ‖r 0 i - r 0 j‖ ^ 2 =
        (![3 / 2, 1 / 2, -(1 / 2), -(3 / 2)] i -
          ![3 / 2, 1 / 2, -(1 / 2), -(3 / 2)] j : ℝ) ^ 2 := by
      intro i j
      have hr_eq : ∀ k : Fin 4, r 0 k =
          (![3 / 2, 1 / 2, -(1 / 2), -(3 / 2)] k : ℝ) • e₀ := fun k ↦ by
        fin_cases k <;> simp [r]
      rw [hr_eq i, hr_eq j, ← sub_smul, norm_smul, he₀_norm, mul_one, Real.norm_eq_abs, sq_abs]
    simp_rw [hcoeff, Fin.sum_univ_four]
    norm_num
  refine ⟨hG, hobs, hv, hp, htraj, hΦ0_sum, hV_eq, ?_, fun η hη₀ hη₁ t _ ↦ ?_⟩
  · rw [hV_eq, show ((3 : ℝ) + 1) / (2 * (3 : ℝ)) = 2 / 3 by norm_num]
    have hpow := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 20)
      (by norm_num : (1 / 2 : ℝ) < 2 / 3)
    linarith
  · have hlap : leaderAveragePos (pL t) = 0 := by
      rw [leaderAveragePos_def, Fin.sum_univ_two]
      simp [pL]
    rw [hlap, sub_zero]
    have hnorm0 : ‖r t 0‖ = 3 / 2 := by
      dsimp [r]; rw [norm_smul, he₀_norm, Real.norm_of_nonneg (by norm_num)]; norm_num
    rw [hnorm0, paperOptimisticThreshold_apply]
    have hpow : ((η + 2 * (4 : ℝ) * 1) / ((4 : ℝ) * 2)) ^ (3 : ℝ) ≤ (9 / 8 : ℝ) ^ (3 : ℝ) :=
      Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
    have h98 : (9 / 8 : ℝ) ^ (3 : ℝ) = (9 / 8 : ℝ) ^ (3 : ℕ) := by norm_cast
    rw [h98] at hpow
    linarith

/-- **Case-1 counterexample to Remark (2)'s second inequality** (`contineous_main.tex:446`):
1. Whenever `η > 0`, `η + 2 n β < n k_e`, and `0 < V₁₀ - T₁d n (k_e - 2 β) / 2`, choosing `α₁`
   above the printed lower bound in `contineous_main.tex:446` makes
   `paperOptimisticThreshold n β k_e α₁ η` **smaller** than `V₁₀ - T₁d n (k_e - 2 β) / 2`, which
   forces `T₁d < 2 * (V₁₀ - paperOptimisticThreshold n β k_e α₁ η) / η` (reversing the desired
   settling-time bound `T₁ ≤ T₁d`).
2. For the concrete values `n = 2, β = 1, k_e = 4, η = 1, V₁₀ = 10`, the inequality holds at
   `T₁d = 1, α₁ = 3` while `1 < T₁`; `T₁d = 6` makes the logarithm argument negative (`-2 < 0`);
   and `η = n (k_e - 2 β) = 4` makes the denominator vanish (`0`). -/
theorem paper_remark2_second_criterion_counterexample :
    (∀ (n : ℕ) [NeZero n] {β k_e α₁ η V₁₀ T₁d : ℝ},
      0 ≤ β → 0 < η → 0 < k_e → 0 < T₁d →
      η + 2 * (n : ℝ) * β < (n : ℝ) * k_e →
      0 < V₁₀ - T₁d * (n : ℝ) * (k_e - 2 * β) / 2 →
      Real.log (V₁₀ - T₁d * (n : ℝ) * (k_e - 2 * β) / 2) /
        (Real.log (η + 2 * (n : ℝ) * β) - Real.log ((n : ℝ) * k_e)) < α₁ →
      T₁d < 2 * (V₁₀ - paperOptimisticThreshold n β k_e α₁ η) / η) ∧
    (Real.log ((10 : ℝ) - 1 * 2 * (4 - 2 * 1) / 2) /
        (Real.log (1 + 2 * (2 : ℝ) * 1) - Real.log ((2 : ℝ) * 4)) < 3 ∧
      (1 : ℝ) < 2 * (10 - paperOptimisticThreshold 2 1 4 3 1) / 1) ∧
    ((10 : ℝ) - 6 * 2 * (4 - 2 * 1) / 2 < 0) ∧
    (Real.log (4 + 2 * (2 : ℝ) * 1) - Real.log ((2 : ℝ) * 4) = 0) := by
  refine ⟨?_, ?_, by norm_num, by norm_num⟩
  · intro n _ β k_e α₁ η V₁₀ T₁d hβ hη hk hT₁d hgain harg hα₁
    have hthresh := paper_tuning_alpha_log_criterion hβ hη hk hgain harg hα₁
    have hη_lt : η < (n : ℝ) * (k_e - 2 * β) := by linarith
    have hmul : T₁d * η < T₁d * ((n : ℝ) * (k_e - 2 * β)) := mul_lt_mul_of_pos_left hη_lt hT₁d
    have hlt_sub : T₁d * η / 2 < V₁₀ - paperOptimisticThreshold n β k_e α₁ η := by linarith
    exact (lt_div_iff₀ hη).mpr (by linarith)
  · have harg_gt : (1 : ℝ) < 10 - 1 * 2 * (4 - 2 * 1) / 2 := by norm_num
    have hden_neg : Real.log (1 + 2 * (2 : ℝ) * 1) - Real.log ((2 : ℝ) * 4) < 0 :=
      sub_neg.mpr (Real.log_lt_log (by norm_num) (by norm_num))
    have hquot_neg : Real.log ((10 : ℝ) - 1 * 2 * (4 - 2 * 1) / 2) /
        (Real.log (1 + 2 * (2 : ℝ) * 1) - Real.log ((2 : ℝ) * 4)) < 0 :=
      div_neg_of_pos_of_neg (Real.log_pos harg_gt) hden_neg
    refine ⟨by linarith, ?_⟩
    rw [paperOptimisticThreshold_apply,
      show ((1 : ℝ) + 2 * ((2 : ℕ) : ℝ) * 1) / (((2 : ℕ) : ℝ) * 4) = (5 / 8 : ℝ) by norm_num,
      show (5 / 8 : ℝ) ^ (3 : ℝ) = (5 / 8 : ℝ) ^ (3 : ℕ) by norm_cast]
    norm_num

private lemma hasDerivAt_max_one_sub_rpow_three_halves (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ max (1 - s) 0 ^ (3 / 2 : ℝ))
      (-(3 / 2 : ℝ) * max (1 - t) 0 ^ (1 / 2 : ℝ)) t := by
  rcases lt_trichotomy t 1 with hlt | rfl | hgt
  · have h1 : HasDerivAt (fun s : ℝ ↦ (1 - s) ^ (3 / 2 : ℝ))
        (-(1 : ℝ) * (3 / 2 : ℝ) * (1 - t) ^ ((3 / 2 : ℝ) - 1)) t := by
      simpa using ((hasDerivAt_id t).const_sub 1).rpow_const (p := (3 / 2 : ℝ))
        (Or.inl (sub_pos.mpr hlt).ne')
    refine (h1.congr_of_eventuallyEq (Eventually.mono (Iio_mem_nhds hlt) fun s hs ↦ by
      dsimp only; rw [max_eq_left (sub_pos.mpr hs).le])).congr_deriv ?_
    rw [max_eq_left (sub_pos.mpr hlt).le, show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num]; ring
  · rw [sub_self, max_self, Real.zero_rpow (by norm_num), mul_zero, hasDerivAt_iff_tendsto_slope]
    have h0 : Tendsto (fun s : ℝ ↦ |s - 1| ^ (1 / 2 : ℝ)) (𝓝[≠] 1) (𝓝 0) := by
      have hs : Tendsto (fun s : ℝ ↦ Real.sqrt |s - 1|) (𝓝 1) (𝓝 (Real.sqrt |(1 : ℝ) - 1|)) :=
        ((continuous_id.sub continuous_const).abs.sqrt).continuousAt
      simp only [sub_self, abs_zero, Real.sqrt_zero] at hs
      simpa [Real.sqrt_eq_rpow] using hs.mono_left nhdsWithin_le_nhds
    refine tendsto_zero_iff_norm_tendsto_zero.mpr <|
      tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0
        (eventually_nhdsWithin_of_forall fun _ _ ↦ norm_nonneg _)
        (eventually_nhdsWithin_of_forall fun s hs ↦ ?_)
    have hsne : s - 1 ≠ 0 := sub_ne_zero.mpr hs
    rw [slope_def_field, sub_self, max_self, Real.zero_rpow (by norm_num), sub_zero,
      Real.norm_eq_abs, abs_div, abs_of_nonneg (Real.rpow_nonneg (le_max_right _ 0) _)]
    refine (div_le_div_of_nonneg_right (Real.rpow_le_rpow (le_max_right _ 0)
      (max_le (by rw [abs_sub_comm]; exact le_abs_self _) (abs_nonneg _)) (by norm_num))
      (abs_nonneg _)).trans_eq ?_
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add (abs_pos.mpr hsne),
      Real.rpow_one, mul_div_cancel_left₀ _ (abs_ne_zero.mpr hsne)]
  · refine ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq (Eventually.mono
      (Ioi_mem_nhds hgt) fun s hs ↦ by
        rw [max_eq_right (sub_nonpos.mpr hs.le), Real.zero_rpow (by norm_num)])).congr_deriv
      (by rw [max_eq_right (sub_nonpos.mpr hgt.le), Real.zero_rpow (by norm_num), mul_zero])

/-- Non-vacuity witness: explicit 2-follower, 1-leader constant-velocity continuous estimator
with non-zero initial disagreement (`r 0 0 ≠ r 0 1`) satisfying every hypothesis of
`continuousEstimator_finiteTime_convergent` (`k_e = 3/4`, `α₁ = 3/1`, `β = 1`). -/
theorem continuousEstimator_nonvacuous_witness :
    ∃ (G : SimpleGraph (Fin 2)) (_ : DecidableRel G.Adj)
      (obs : Fin 2 → Fin 1 → Prop) (_ : DecidableRel obs)
      (pL vL : ℝ → Fin 1 → Vec2) (Φ r : ℝ → Fin 2 → Vec2) (β k_e : ℝ) (p₁ q₁ : ℕ),
      UndirectedConnectedTopology G ∧ LeastObservation obs ∧
        BoundedLeaderVelocity 1 vL β ∧ IsLeaderTrajectory 1 pL vL ∧
        Odd p₁ ∧ Odd q₁ ∧ 0 < q₁ ∧ q₁ < p₁ ∧ 0 < k_e ∧
        IsContinuousEstimatorTraj G obs pL k_e ((p₁ : ℝ) / q₁) Φ r ∧
        ∑ i : Fin 2, Φ 0 i = 0 ∧ r 0 0 ≠ r 0 1 := by
  let G : SimpleGraph (Fin 2) := ⊤; let obs : Fin 2 → Fin 1 → Prop := fun _ _ ↦ True
  let e₀ : Vec2 := mkVec2 1 0; let xfn : ℝ → ℝ := fun s ↦ (1 / 2 : ℝ) * max (1 - s) 0 ^ (3 / 2 : ℝ)
  let pL : ℝ → Fin 1 → Vec2 := fun t _ ↦ t • e₀; let vL : ℝ → Fin 1 → Vec2 := fun _ _ ↦ e₀
  let Φ : ℝ → Fin 2 → Vec2 := fun t i ↦ (if i = 0 then xfn t else -xfn t) • e₀
  let r : ℝ → Fin 2 → Vec2 := fun t i ↦ Φ t i + t • e₀
  refine ⟨G, inferInstance, obs, inferInstance, pL, vL, Φ, r, 1, 3 / 4, 3, 1, ?_⟩
  have hG : UndirectedConnectedTopology G := by
    rw [undirectedConnectedTopology_iff]
    exact ⟨fun u v ↦ if h : u = v then ⟨h ▸ .nil⟩ else ⟨.cons h .nil⟩⟩
  have hobs : LeastObservation obs := fun _ ↦ ⟨0, (mem_observingFollowers obs 0 _).mpr trivial⟩
  have he₀_norm : ‖e₀‖ = 1 := by rw [norm_vec2_eq_sqrt]; simp [e₀]
  have hv : BoundedLeaderVelocity 1 vL 1 := ⟨zero_lt_one, fun _ _ _ ↦ by simp [vL, he₀_norm]⟩
  have hp : IsLeaderTrajectory 1 pL vL :=
    fun _ t _ ↦ by simpa [pL, vL] using (hasDerivAt_id t).smul_const e₀
  have hpart : ∀ (i : Fin 2) (t : ℝ), observedTargetPart obs (pL t) i = t • e₀ := fun i t ↦ by
    have hL : observedLeaders obs i = Finset.univ :=
      Finset.eq_univ_of_forall fun j ↦ (mem_observedLeaders obs i j).mpr trivial
    have hF : observingFollowers obs 0 = Finset.univ :=
      Finset.eq_univ_of_forall fun a ↦ (mem_observingFollowers obs a 0).mpr trivial
    rw [observedTargetPart_apply, hL, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, hF, Finset.card_univ, Fintype.card_fin]
    dsimp only [pL]; rw [smul_smul]; norm_num
  have htraj : IsContinuousEstimatorTraj G obs pL (3 / 4) ((3 : ℕ) / (1 : ℕ)) Φ r := by
    refine ⟨fun i t _ ↦ by simp only [r, hpart i t], fun i t _ ↦ ?_⟩
    have hder := (hasDerivAt_max_one_sub_rpow_three_halves t).const_mul (1 / 2 : ℝ)
    have hpow13 : (max (1 - t) 0 ^ (3 / 2 : ℝ)) ^ (1 / 3 : ℝ) = max (1 - t) 0 ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_mul (le_max_right _ 0)]; norm_num
    have h2x : 2 * xfn t = max (1 - t) 0 ^ (3 / 2 : ℝ) := by dsimp only [xfn]; ring
    have hvec_sp : ∀ c : ℝ, vecSignedPow (1 / ((3 : ℕ) / (1 : ℕ))) (c • e₀) =
        ODE.signedPow (1 / 3 : ℝ) c • e₀ := fun c ↦ by ext k; fin_cases k <;> simp [e₀]
    have hx_nn : 0 ≤ max (1 - t) 0 ^ (3 / 2 : ℝ) := Real.rpow_nonneg (le_max_right _ 0) _
    fin_cases i
    · change HasDerivAt (fun s ↦ Φ s 0) (estimatorPhiRhs G (3 / 4) ((3 : ℕ) / (1 : ℕ)) (r t) 0) t
      rw [show (fun s ↦ Φ s 0) = fun s ↦ xfn s • e₀ from funext fun s ↦ by simp [Φ],
        estimatorPhiRhs_apply, Fin.sum_univ_two, adjWeight_of_not_adj (by decide : ¬ G.Adj 0 0),
        zero_smul, zero_add, adjWeight_of_adj (by decide : G.Adj 0 1), one_smul,
        show r t 1 - r t 0 = (-(2 * xfn t)) • e₀ by
          simp only [r, Φ, Fin.isValue, one_ne_zero, ↓reduceIte]; module,
        hvec_sp, ODE.signedPow_neg, h2x, ODE.signedPow_of_nonneg (by norm_num) hx_nn, hpow13,
        smul_smul]
      exact (hder.smul_const e₀).congr_deriv (congrArg (· • e₀) (by ring))
    · change HasDerivAt (fun s ↦ Φ s 1) (estimatorPhiRhs G (3 / 4) ((3 : ℕ) / (1 : ℕ)) (r t) 1) t
      rw [show (fun s ↦ Φ s 1) = fun s ↦ (-xfn s) • e₀ from funext fun s ↦ by simp [Φ],
        estimatorPhiRhs_apply, Fin.sum_univ_two, adjWeight_of_not_adj (by decide : ¬ G.Adj 1 1),
        zero_smul, add_zero, adjWeight_of_adj (by decide : G.Adj 1 0), one_smul,
        show r t 0 - r t 1 = (2 * xfn t) • e₀ by
          simp only [r, Φ, Fin.isValue, one_ne_zero, ↓reduceIte]; module,
        hvec_sp, h2x, ODE.signedPow_of_nonneg (by norm_num) hx_nn, hpow13, smul_smul]
      exact (hder.neg.smul_const e₀).congr_deriv (congrArg (· • e₀) (by ring))
  refine ⟨hG, hobs, hv, hp, ⟨1, by decide⟩, ⟨0, by decide⟩, Nat.zero_lt_one, by decide,
    by norm_num, htraj, by simp [Φ, Fin.sum_univ_two], fun heq ↦ ?_⟩
  have h0 := congrArg (fun v : Vec2 ↦ v 0) heq; simp [r, Φ, xfn, e₀] at h0; norm_num at h0

end Papers.arxiv_2202_00347
