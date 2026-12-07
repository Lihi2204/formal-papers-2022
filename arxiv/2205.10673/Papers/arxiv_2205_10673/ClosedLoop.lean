module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A M Ishtiaque Mahbub, Viet-Anh Le, Andreas
   A. Malikopoulos, "A Safety-Prioritized Receding Horizon Control Framework for Platoon
   Formation in a Mixed Traffic Environment", arXiv:2205.10673 (v2),
   https://arxiv.org/abs/2205.10673. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_10673.RecedingHorizon

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Online RLS-RHC Closed-Loop Safety, Heterogeneous Platoon Equilibrium, and Multi-Vehicle Benchmark

This module formalizes, under standard Lean axioms, the coupled online recursive least-squares
(RLS) and receding-horizon control (RHC) closed-loop feedback architecture of `arXiv:2205.10673v2`
for safe platoon formation in mixed traffic, together with heterogeneous equilibrium fixed-point
invariance and multi-vehicle benchmark non-vacuity.

## Main declarations

* **Online vehicle-indexed RLS estimator and zero-delay causal observability**:
  `onlineRlsParam`, `onlineRlsCov`, `onlineRlsCov_posDef`, `onlineRlsParam_unique_minimizer`,
  `onlineRls_congr_of_informationSet_prefix`, `onlineRlsParam_sub_cthRvParamVec`, and
  `onlineRlsParam_eq_cthRvParamVec_of_init_eq`.
* **Data-driven RHC closed-loop feedback, multi-step safety, and continuous-time lift**:
  `rhcPred_congr_gammaHat`, `rhcFeasibleSet_congr_gammaHat`, `rhcCost_congr_gammaHat`,
  `rhcOptimalControlSeq_congr_gammaHat`, `rhcOptimalFirstInput_congr_gammaHat`,
  `dataDrivenRhcInput`, `dataDrivenRhcInput_congr_of_informationSet_prefix`,
  `closedLoop_step_ego_and_pv_safety`, `closedLoop_trajectory_ego_and_pv_safety`,
  `closedLoop_step_multiVehicle_safety_of_cthRv`, and `closedLoop_ego_continuous_lift`.
* **Heterogeneous platoon equilibrium fixed point and infinite-horizon recursive feasibility**:
  `platoonEquilibriumPos`, `headway_platoonEquilibriumPos_one`,
  `headway_platoonEquilibriumPos_of_two_le`, `platoonEquilibrium_rmse_and_formation`,
  `ovm_platoonEquilibrium_compatibility`, `linearPredict_cthRvParamVec_equilibrium`,
  `rhcPred_zero_at_platoonEquilibrium`, `rhcCost_zero_at_platoonEquilibrium`,
  `zero_mem_rhcFullFeasibleSet_platoonEquilibrium_hdvSet`,
  `zero_mem_rhcFullFeasibleSet_platoonEquilibrium_platoonSet`,
  `rhcOptimalControlSeq_eq_zero_at_platoonEquilibrium`,
  `rhcOptimalFirstInput_eq_zero_at_platoonEquilibrium`, and
  `platoonEquilibrium_closedLoop_invariant_hdvSet`.
* **Five-vehicle, twenty-step receding-horizon benchmark non-vacuity**:
  `exists_fiveVehicle_table2_rhc_benchmark`.

## Source correspondence

* `main.tex`, and `\label{assum:4}`: online RLS estimation and causal
  observability (`main.tex:556-578`).
* `main.tex`,
  `main.tex:447-454`, and `main.tex:510-518`: data-driven receding-horizon closed-loop execution
  and worst-case preceding-vehicle collision avoidance.
* `main.tex`, and `\label{eq:ocp_lin}`:
  heterogeneous platoon equilibrium compatibility and zero-cost RHC fixed point.
* `main.tex`, and
  `\label{tab:sim-params}` (`main.tex:619, 630-637`): five-vehicle (`N = 5`), twenty-step
  (`H = 20`) closed-loop RHC benchmark.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2205_10673

open scoped Matrix

/-! ### 1. Online Recursive Least-Squares Estimator and Zero-Delay Observability -/

/-- Online RLS parameter estimate `\hat{\boldsymbol{\gamma}}_i(k) \in \mathbb{R}^3` for vehicle
`i` at discrete time step `k` driven by CTH-RV regressors `\boldsymbol{\phi}_i(m - 1)` and measured
speeds `v_i(m)` across `1, \dots, k`. -/
noncomputable def onlineRlsParam (ξ lc : ℝ) (γ₀ : ℕ → Fin 3 → ℝ)
    (P₀ : ℕ → Matrix (Fin 3) (Fin 3) ℝ) (p v : ℕ → ℕ → ℝ) (i k : ℕ) : Fin 3 → ℝ :=
  rlsParamSeq ξ (γ₀ i) (P₀ i) (fun m ↦ cthRvRegressor lc p v i (m - 1)) (fun m ↦ v i m) k

theorem onlineRlsParam_def (ξ lc : ℝ) (γ₀ : ℕ → Fin 3 → ℝ)
    (P₀ : ℕ → Matrix (Fin 3) (Fin 3) ℝ) (p v : ℕ → ℕ → ℝ) (i k : ℕ) :
    onlineRlsParam ξ lc γ₀ P₀ p v i k =
      rlsParamSeq ξ (γ₀ i) (P₀ i)
        (fun m ↦ cthRvRegressor lc p v i (m - 1)) (fun m ↦ v i m) k := by
  rfl

/-- Online RLS covariance matrix `\boldsymbol{P}_i(k) \in \mathbb{R}^{3 \times 3}` for vehicle `i`
at discrete time step `k`. -/
noncomputable def onlineRlsCov (ξ lc : ℝ) (γ₀ : ℕ → Fin 3 → ℝ)
    (P₀ : ℕ → Matrix (Fin 3) (Fin 3) ℝ) (p v : ℕ → ℕ → ℝ) (i k : ℕ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  rlsCovSeq ξ (γ₀ i) (P₀ i) (fun m ↦ cthRvRegressor lc p v i (m - 1)) (fun m ↦ v i m) k

theorem onlineRlsCov_def (ξ lc : ℝ) (γ₀ : ℕ → Fin 3 → ℝ)
    (P₀ : ℕ → Matrix (Fin 3) (Fin 3) ℝ) (p v : ℕ → ℕ → ℝ) (i k : ℕ) :
    onlineRlsCov ξ lc γ₀ P₀ p v i k =
      rlsCovSeq ξ (γ₀ i) (P₀ i)
        (fun m ↦ cthRvRegressor lc p v i (m - 1)) (fun m ↦ v i m) k := by
  rfl

@[simp, grind =]
theorem onlineRlsParam_zero (ξ lc : ℝ) (γ₀ : ℕ → Fin 3 → ℝ)
    (P₀ : ℕ → Matrix (Fin 3) (Fin 3) ℝ) (p v : ℕ → ℕ → ℝ) (i : ℕ) :
    onlineRlsParam ξ lc γ₀ P₀ p v i 0 = γ₀ i := by
  rw [onlineRlsParam_def, rlsParamSeq_zero]

@[simp, grind =]
theorem onlineRlsCov_zero (ξ lc : ℝ) (γ₀ : ℕ → Fin 3 → ℝ)
    (P₀ : ℕ → Matrix (Fin 3) (Fin 3) ℝ) (p v : ℕ → ℕ → ℝ) (i : ℕ) :
    onlineRlsCov ξ lc γ₀ P₀ p v i 0 = P₀ i := by
  rw [onlineRlsCov_def, rlsCovSeq_zero]

/-- Memoryless one-step update for `onlineRlsParam` consuming only the current regressor
`\boldsymbol{\phi}_i(k)` and next speed `v_i(k + 1)`. -/
@[simp, grind =]
theorem onlineRlsParam_succ (ξ lc : ℝ) (γ₀ : ℕ → Fin 3 → ℝ)
    (P₀ : ℕ → Matrix (Fin 3) (Fin 3) ℝ) (p v : ℕ → ℕ → ℝ) (i k : ℕ) :
    onlineRlsParam ξ lc γ₀ P₀ p v i (k + 1) =
      rlsNextParam ξ (onlineRlsParam ξ lc γ₀ P₀ p v i k) (onlineRlsCov ξ lc γ₀ P₀ p v i k)
        (cthRvRegressor lc p v i k) (v i (k + 1)) := by
  rw [onlineRlsParam_def, rlsParamSeq_succ, Nat.add_sub_cancel, ← onlineRlsParam_def,
    ← onlineRlsCov_def]

/-- Memoryless one-step covariance update for `onlineRlsCov` at step `k + 1`. -/
@[simp, grind =]
theorem onlineRlsCov_succ (ξ lc : ℝ) (γ₀ : ℕ → Fin 3 → ℝ)
    (P₀ : ℕ → Matrix (Fin 3) (Fin 3) ℝ) (p v : ℕ → ℕ → ℝ) (i k : ℕ) :
    onlineRlsCov ξ lc γ₀ P₀ p v i (k + 1) =
      rlsNextCov ξ (onlineRlsCov ξ lc γ₀ P₀ p v i k) (cthRvRegressor lc p v i k) := by
  rw [onlineRlsCov_def, rlsCovSeq_succ, Nat.add_sub_cancel, ← onlineRlsCov_def]

/-- Positive definiteness of `onlineRlsCov` across all steps `k : \mathbb{N}` when `0 < \xi` and
`(P₀ i).PosDef`. -/
theorem onlineRlsCov_posDef {ξ : ℝ} (hξ : 0 < ξ) (lc : ℝ) (γ₀ : ℕ → Fin 3 → ℝ)
    {P₀ : ℕ → Matrix (Fin 3) (Fin 3) ℝ} (p v : ℕ → ℕ → ℝ) {i : ℕ} (hP₀ : (P₀ i).PosDef)
    (k : ℕ) :
    (onlineRlsCov ξ lc γ₀ P₀ p v i k).PosDef := by
  rw [onlineRlsCov_def]
  exact rlsCovSeq_posDef hξ (γ₀ i) hP₀ _ _ k

/-- At every step `k : \mathbb{N}`, the memoryless online recursion `onlineRlsParam` computes the
unique global minimizer of the prior-regularized exponentially weighted batch least-squares cost on
`\mathbb{R}^3` (`0 < \xi`, `(P₀ i).PosDef`). -/
theorem onlineRlsParam_unique_minimizer {ξ : ℝ} (hξ : 0 < ξ) (lc : ℝ) (γ₀ : ℕ → Fin 3 → ℝ)
    {P₀ : ℕ → Matrix (Fin 3) (Fin 3) ℝ} (p v : ℕ → ℕ → ℝ) {i : ℕ} (hP₀ : (P₀ i).PosDef)
    (k : ℕ) :
    IsMinOn (regularizedWeightedLsCost k ξ (γ₀ i) (P₀ i)
        (fun m ↦ cthRvRegressor lc p v i (m - 1)) (fun m ↦ v i m))
      Set.univ (onlineRlsParam ξ lc γ₀ P₀ p v i k) ∧
    ∀ γ : Fin 3 → ℝ,
      IsMinOn (regularizedWeightedLsCost k ξ (γ₀ i) (P₀ i)
        (fun m ↦ cthRvRegressor lc p v i (m - 1)) (fun m ↦ v i m)) Set.univ γ →
      γ = onlineRlsParam ξ lc γ₀ P₀ p v i k := by
  rw [onlineRlsParam_def]
  exact rlsParamSeq_unique_minimizer k hξ (γ₀ i) hP₀ _ _

/-- Causal zero-delay observability of `onlineRlsParam` and `onlineRlsCov` from the state
information prefix `m \mapsto informationSet N p v m` over `0 \le m \le k`. -/
theorem onlineRls_congr_of_informationSet_prefix {N i k : ℕ} {p₁ v₁ p₂ v₂ : ℕ → ℕ → ℝ}
    (ξ lc : ℝ) (γ₀ : ℕ → Fin 3 → ℝ) (P₀ : ℕ → Matrix (Fin 3) (Fin 3) ℝ)
    (hi : i ∈ vehicleSet N)
    (hI : ∀ m ≤ k, informationSet N p₁ v₁ m = informationSet N p₂ v₂ m) :
    onlineRlsParam ξ lc γ₀ P₀ p₁ v₁ i k = onlineRlsParam ξ lc γ₀ P₀ p₂ v₂ i k ∧
      onlineRlsCov ξ lc γ₀ P₀ p₁ v₁ i k = onlineRlsCov ξ lc γ₀ P₀ p₂ v₂ i k := by
  induction k with
  | zero => simp
  | succ m ih =>
    obtain ⟨hparam, hcov⟩ := ih fun j hj ↦ hI j (Nat.le_succ_of_le hj)
    have hreg := cthRvRegressor_congr_of_informationSet_eq lc (hI m (Nat.le_succ m)) hi
    have hvel := ((observables_congr_of_informationSet_eq (hI (m + 1) le_rfl)).1 i hi).2
    simp only [onlineRlsParam_succ, onlineRlsCov_succ, hparam, hcov, hreg, hvel, and_self]

/-- Exact noiseless CTH-RV parameter estimation error propagation for `onlineRlsParam`. -/
theorem onlineRlsParam_sub_cthRvParamVec {k : ℕ} {ξ : ℝ} (hξ : 0 < ξ) (τ lc : ℝ)
    (η ν ρCth : ℕ → ℝ) (γ₀ : ℕ → Fin 3 → ℝ) {P₀ : ℕ → Matrix (Fin 3) (Fin 3) ℝ}
    (p v : ℕ → ℕ → ℝ) {i : ℕ} (hP₀ : (P₀ i).PosDef)
    (hdyn : ∀ m < k, v i (m + 1) = cthRvVehicleNextSpeed τ lc η ν ρCth p v i m) :
    onlineRlsParam ξ lc γ₀ P₀ p v i k - cthRvParamVec τ (η i) (ν i) (ρCth i) =
      (ξ ^ k) • (onlineRlsCov ξ lc γ₀ P₀ p v i k *ᵥ
        ((P₀ i)⁻¹ *ᵥ (γ₀ i - cthRvParamVec τ (η i) (ν i) (ρCth i)))) := by
  rw [onlineRlsParam_def, onlineRlsCov_def]
  exact cthRvRlsParamError hξ τ lc η ν ρCth p v i (γ₀ i) hP₀ hdyn

/-- Exact fixed-point invariance of `onlineRlsParam` along noiseless CTH-RV trajectories when
initialized at `cthRvParamVec \tau (\eta i) (\nu i) (\rho_{\mathrm{Cth}} i)`. -/
theorem onlineRlsParam_eq_cthRvParamVec_of_init_eq {k : ℕ} {ξ : ℝ} (hξ : 0 < ξ) (τ lc : ℝ)
    (η ν ρCth : ℕ → ℝ) {γ₀ : ℕ → Fin 3 → ℝ} {P₀ : ℕ → Matrix (Fin 3) (Fin 3) ℝ}
    (p v : ℕ → ℕ → ℝ) {i : ℕ} (hP₀ : (P₀ i).PosDef)
    (hinit : γ₀ i = cthRvParamVec τ (η i) (ν i) (ρCth i))
    (hdyn : ∀ m < k, v i (m + 1) = cthRvVehicleNextSpeed τ lc η ν ρCth p v i m) :
    onlineRlsParam ξ lc γ₀ P₀ p v i k = cthRvParamVec τ (η i) (ν i) (ρCth i) := by
  have herr := onlineRlsParam_sub_cthRvParamVec hξ τ lc η ν ρCth γ₀ p v hP₀ hdyn
  rw [hinit, sub_self, Matrix.mulVec_zero, Matrix.mulVec_zero, smul_zero] at herr
  exact sub_eq_zero.mp herr

/-! ### 2. Data-Driven Closed-Loop RHC Policy, Multi-Step Safety, and Continuous-Time Lift -/

private lemma rhcPredPosVel_congr_gammaHat {H N : ℕ} (τ lc vMin uMin : ℝ)
    (pInit vInit : ℕ → ℝ) {γHat₁ γHat₂ : ℕ → Fin 3 → ℝ} (U₁ : Fin H → ℝ)
    (hγ : ∀ j ∈ hdvSet N, γHat₁ j = γHat₂ j) :
    ∀ n : ℕ, ∀ i ∈ vehicleSet N,
      rhcPredPos τ lc vMin uMin pInit vInit γHat₁ U₁ i n =
          rhcPredPos τ lc vMin uMin pInit vInit γHat₂ U₁ i n ∧
        rhcPredVel τ lc vMin uMin pInit vInit γHat₁ U₁ i n =
          rhcPredVel τ lc vMin uMin pInit vInit γHat₂ U₁ i n
  | 0, _, _ => by simp
  | _ + 1, 0, _ => by simp
  | _ + 1, 1, _ => by simp
  | n + 1, m + 2, hi => by
    have hm2 : m + 2 ≤ N := mem_vehicleSet.mp hi
    obtain ⟨hp_c, hv_c⟩ := rhcPredPosVel_congr_gammaHat τ lc vMin uMin pInit vInit U₁ hγ n
      (m + 2) hi
    obtain ⟨hp_p, hv_p⟩ := rhcPredPosVel_congr_gammaHat τ lc vMin uMin pInit vInit U₁ hγ n
      (m + 1) (mem_vehicleSet.mpr (by omega))
    have hγm := hγ (m + 2) (mem_hdvSet.mpr ⟨by omega, hm2⟩)
    have hv_n : rhcPredVel τ lc vMin uMin pInit vInit γHat₁ U₁ (m + 2) (n + 1) =
        rhcPredVel τ lc vMin uMin pInit vInit γHat₂ U₁ (m + 2) (n + 1) := by
      simp only [rhcPredVel_hdv_succ, hγm, hp_c, hv_c, hp_p, hv_p]
    exact ⟨by rw [rhcPredPos_hdv_succ, rhcPredPos_hdv_succ, hp_c, hv_c, hv_n], hv_n⟩

/-- Congruence of `rhcPredPos`, `rhcPredVel`, and `rhcPredAccel` across `vehicleSet N` when two
parameter families `\hat{\gamma}_1, \hat{\gamma}_2` agree on `hdvSet N`. -/
theorem rhcPred_congr_gammaHat {H N : ℕ} (τ lc vMin uMin : ℝ) (pInit vInit : ℕ → ℝ)
    {γHat₁ γHat₂ : ℕ → Fin 3 → ℝ} (U₁ : Fin H → ℝ) (hγ : ∀ j ∈ hdvSet N, γHat₁ j = γHat₂ j)
    (n : ℕ) {i : ℕ} (hi : i ∈ vehicleSet N) :
    rhcPredPos τ lc vMin uMin pInit vInit γHat₁ U₁ i n =
        rhcPredPos τ lc vMin uMin pInit vInit γHat₂ U₁ i n ∧
      rhcPredVel τ lc vMin uMin pInit vInit γHat₁ U₁ i n =
        rhcPredVel τ lc vMin uMin pInit vInit γHat₂ U₁ i n ∧
      rhcPredAccel τ lc vMin uMin pInit vInit γHat₁ U₁ i n =
        rhcPredAccel τ lc vMin uMin pInit vInit γHat₂ U₁ i n := by
  obtain ⟨hp, hv⟩ := rhcPredPosVel_congr_gammaHat τ lc vMin uMin pInit vInit U₁ hγ n i hi
  refine ⟨hp, hv, ?_⟩
  match i with
  | 0 => simp
  | 1 => simp
  | m + 2 =>
    rw [rhcPredAccel_hdv, rhcPredAccel_hdv,
      (rhcPredPosVel_congr_gammaHat τ lc vMin uMin pInit vInit U₁ hγ (n + 1) (m + 2) hi).2, hv]

/-- Congruence of `rhcFeasibleSet` when `\hat{\gamma}_1, \hat{\gamma}_2` agree on `hdvSet N`
(`1 \le N`, `S \subseteq vehicleSet N`). -/
theorem rhcFeasibleSet_congr_gammaHat {H N : ℕ} (hN : 1 ≤ N)
    (τ lc s₀ vMin vMax uMin uMax : ℝ) (ρ : ℕ → ℝ) {S : Finset ℕ} (hS : S ⊆ vehicleSet N)
    (pInit vInit : ℕ → ℝ) {γHat₁ γHat₂ : ℕ → Fin 3 → ℝ}
    (hγ : ∀ j ∈ hdvSet N, γHat₁ j = γHat₂ j) :
    rhcFeasibleSet (H := H) N τ lc s₀ vMin vMax uMin uMax ρ S pInit vInit γHat₁ =
      rhcFeasibleSet (H := H) N τ lc s₀ vMin vMax uMin uMax ρ S pInit vInit γHat₂ := by
  ext U₁; simp only [mem_rhcFeasibleSet_iff]
  refine and_congr Iff.rfl (and_congr (forall₂_congr fun n _ ↦ forall₂_congr fun i hi ↦ ?_)
    (forall₂_congr fun n _ ↦ ?_))
  · rw [(rhcPred_congr_gammaHat τ lc vMin uMin pInit vInit U₁ hγ n
      (platoonSet_subset_vehicleSet hN hi)).2.1]
  · simp only [isRearEndSafeAt_iff]; refine forall₂_congr fun i hi ↦ ?_
    have hiV := hS hi
    have hip : i - 1 ∈ vehicleSet N := mem_vehicleSet.mpr (by have := mem_vehicleSet.mp hiV; omega)
    have hc := rhcPred_congr_gammaHat τ lc vMin uMin pInit vInit U₁ hγ n hiV
    have hp := rhcPred_congr_gammaHat τ lc vMin uMin pInit vInit U₁ hγ n hip
    simp only [vehicleSafeGap_apply, headway_apply, hc.1, hc.2.1, hp.1]

/-- Congruence of `rhcCost` when `\hat{\gamma}_1, \hat{\gamma}_2` agree on `hdvSet N`. -/
theorem rhcCost_congr_gammaHat {H N : ℕ} (ωe ωu τ lc s₀ vMin uMin : ℝ) (ρ pInit vInit : ℕ → ℝ)
    {γHat₁ γHat₂ : ℕ → Fin 3 → ℝ} (hγ : ∀ j ∈ hdvSet N, γHat₁ j = γHat₂ j) (U₁ : Fin H → ℝ) :
    rhcCost N ωe ωu τ lc s₀ vMin uMin ρ pInit vInit γHat₁ U₁ =
      rhcCost N ωe ωu τ lc s₀ vMin uMin ρ pInit vInit γHat₂ U₁ := by
  rw [rhcCost_def, rhcCost_def]; congr 1
  rw [rhcTrackingCost_def, rhcTrackingCost_def]; congr 1
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have hgap : rhcLeaderFollowerGap N τ lc vMin uMin pInit vInit γHat₁ U₁ n =
      rhcLeaderFollowerGap N τ lc vMin uMin pInit vInit γHat₂ U₁ n := by
    rw [rhcLeaderFollowerGap_def, rhcLeaderFollowerGap_def]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hiN := (mem_hdvSet.mp hi).2
    have hc := rhcPred_congr_gammaHat τ lc vMin uMin pInit vInit U₁ hγ n (mem_vehicleSet.mpr hiN)
    have hp := rhcPred_congr_gammaHat τ lc vMin uMin pInit vInit U₁ hγ n
      (mem_vehicleSet.mpr (by omega : i - 1 ≤ N))
    simp only [headway_apply, hc.1, hp.1]
  have href : rhcReferenceGap N τ lc s₀ vMin uMin ρ pInit vInit γHat₁ U₁ n =
      rhcReferenceGap N τ lc s₀ vMin uMin ρ pInit vInit γHat₂ U₁ n := by
    rw [rhcReferenceGap_def, rhcReferenceGap_def]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hc := rhcPred_congr_gammaHat τ lc vMin uMin pInit vInit U₁ hγ n
      (hdvSet_subset_vehicleSet N hi)
    simp only [vehicleSafeGap_apply, hc.2.1]
  rw [rhcTrackingResidual_def, rhcTrackingResidual_def, hgap, href]

/-- Congruence of `rhcOptimalControlSeq` when `\hat{\gamma}_1, \hat{\gamma}_2` agree on `hdvSet N`
(`1 \le N`, `S \subseteq vehicleSet N`). -/
theorem rhcOptimalControlSeq_congr_gammaHat {H N : ℕ} (hN : 1 ≤ N)
    (ωe ωu τ lc s₀ vMin vMax uMin uMax : ℝ) (ρ : ℕ → ℝ) {S : Finset ℕ} (hS : S ⊆ vehicleSet N)
    (pInit vInit : ℕ → ℝ) {γHat₁ γHat₂ : ℕ → Fin 3 → ℝ}
    (hγ : ∀ j ∈ hdvSet N, γHat₁ j = γHat₂ j) :
    rhcOptimalControlSeq (H := H) N ωe ωu τ lc s₀ vMin vMax uMin uMax ρ S pInit vInit γHat₁ =
      rhcOptimalControlSeq (H := H) N ωe ωu τ lc s₀ vMin vMax uMin uMax ρ S pInit vInit γHat₂ := by
  have hK := rhcFeasibleSet_congr_gammaHat (H := H) hN τ lc s₀ vMin vMax uMin uMax ρ hS
    pInit vInit hγ
  have hJ : rhcCost (H := H) N ωe ωu τ lc s₀ vMin uMin ρ pInit vInit γHat₁ =
      rhcCost (H := H) N ωe ωu τ lc s₀ vMin uMin ρ pInit vInit γHat₂ :=
    funext (rhcCost_congr_gammaHat ωe ωu τ lc s₀ vMin uMin ρ pInit vInit hγ)
  by_cases hcond : (rhcFeasibleSet (H := H) N τ lc s₀ vMin vMax uMin uMax ρ S
      pInit vInit γHat₁).Nonempty ∧ 0 ≤ ωe ∧ 0 < ωu
  · obtain ⟨hne₁, hωe, hωu⟩ := hcond
    obtain ⟨hmem₂, hmin₂, _⟩ := rhcOptimalControlSeq_spec hωe hωu (hK ▸ hne₁)
    exact rhcOptimalControlSeq_eq_of_isMinOn hωe hωu (hK.symm ▸ hmem₂) (hJ ▸ hK ▸ hmin₂)
  · have hcond₂ : ¬ ((rhcFeasibleSet (H := H) N τ lc s₀ vMin vMax uMin uMax ρ S
        pInit vInit γHat₂).Nonempty ∧ 0 ≤ ωe ∧ 0 < ωu) := hK ▸ hcond
    rw [rhcOptimalControlSeq_def, rhcOptimalControlSeq_def]; split_ifs; rfl

/-- Congruence of `rhcOptimalFirstInput` when `\hat{\gamma}_1, \hat{\gamma}_2` agree on `hdvSet N`
(`1 \le N`, `S \subseteq vehicleSet N`). -/
theorem rhcOptimalFirstInput_congr_gammaHat {N : ℕ} (H : ℕ) (hN : 1 ≤ N)
    (ωe ωu τ lc s₀ vMin vMax uMin uMax : ℝ) (ρ : ℕ → ℝ) {S : Finset ℕ} (hS : S ⊆ vehicleSet N)
    (pInit vInit : ℕ → ℝ) {γHat₁ γHat₂ : ℕ → Fin 3 → ℝ}
    (hγ : ∀ j ∈ hdvSet N, γHat₁ j = γHat₂ j) :
    rhcOptimalFirstInput H N ωe ωu τ lc s₀ vMin vMax uMin uMax ρ S pInit vInit γHat₁ =
      rhcOptimalFirstInput H N ωe ωu τ lc s₀ vMin vMax uMin uMax ρ S pInit vInit γHat₂ := by
  rw [rhcOptimalFirstInput_def, rhcOptimalFirstInput_def,
    rhcOptimalControlSeq_congr_gammaHat hN ωe ωu τ lc s₀ vMin vMax uMin uMax ρ hS pInit vInit hγ]

/-- Online data-driven receding-horizon ego control feedback law coupling `onlineRlsParam` with
`rhcOptimalFirstInput` at discrete time step `k`. -/
noncomputable def dataDrivenRhcInput (H N : ℕ) (ξ ωe ωu τ lc s₀ vMin vMax uMin uMax : ℝ)
    (ρ : ℕ → ℝ) (S : Finset ℕ) (γ₀ : ℕ → Fin 3 → ℝ) (P₀ : ℕ → Matrix (Fin 3) (Fin 3) ℝ)
    (p v : ℕ → ℕ → ℝ) (k : ℕ) : ℝ :=
  rhcOptimalFirstInput H N ωe ωu τ lc s₀ vMin vMax uMin uMax ρ S
    (fun j ↦ p j k) (fun j ↦ v j k) (fun j ↦ onlineRlsParam ξ lc γ₀ P₀ p v j k)

theorem dataDrivenRhcInput_def (H N : ℕ) (ξ ωe ωu τ lc s₀ vMin vMax uMin uMax : ℝ)
    (ρ : ℕ → ℝ) (S : Finset ℕ) (γ₀ : ℕ → Fin 3 → ℝ) (P₀ : ℕ → Matrix (Fin 3) (Fin 3) ℝ)
    (p v : ℕ → ℕ → ℝ) (k : ℕ) :
    dataDrivenRhcInput H N ξ ωe ωu τ lc s₀ vMin vMax uMin uMax ρ S γ₀ P₀ p v k =
      rhcOptimalFirstInput H N ωe ωu τ lc s₀ vMin vMax uMin uMax ρ S
        (fun j ↦ p j k) (fun j ↦ v j k) (fun j ↦ onlineRlsParam ξ lc γ₀ P₀ p v j k) := by
  rfl

/-- Causal zero-delay observability of `dataDrivenRhcInput` from the state information history
`m \mapsto informationSet N p v m` over `0 \le m \le k` (`1 \le N`, `S \subseteq vehicleSet N`). -/
theorem dataDrivenRhcInput_congr_of_informationSet_prefix {N k : ℕ} (H : ℕ) (hN : 1 ≤ N)
    {p₁ v₁ p₂ v₂ : ℕ → ℕ → ℝ} (ξ ωe ωu τ lc s₀ vMin vMax uMin uMax : ℝ) (ρ : ℕ → ℝ)
    {S : Finset ℕ} (hS : S ⊆ vehicleSet N) (γ₀ : ℕ → Fin 3 → ℝ)
    (P₀ : ℕ → Matrix (Fin 3) (Fin 3) ℝ)
    (hI : ∀ m ≤ k, informationSet N p₁ v₁ m = informationSet N p₂ v₂ m) :
    dataDrivenRhcInput H N ξ ωe ωu τ lc s₀ vMin vMax uMin uMax ρ S γ₀ P₀ p₁ v₁ k =
      dataDrivenRhcInput H N ξ ωe ωu τ lc s₀ vMin vMax uMin uMax ρ S γ₀ P₀ p₂ v₂ k := by
  rw [dataDrivenRhcInput_def, dataDrivenRhcInput_def,
    rhcOptimalFirstInput_congr_of_informationSet_eq H hN ωe ωu τ lc s₀ vMin vMax uMin uMax ρ hS
      _ (hI k le_rfl)]
  exact rhcOptimalFirstInput_congr_gammaHat H hN ωe ωu τ lc s₀ vMin vMax uMin uMax ρ hS
    (fun j ↦ p₂ j k) (fun j ↦ v₂ j k) fun j hj ↦
      (onlineRls_congr_of_informationSet_prefix ξ lc γ₀ P₀ (hdvSet_subset_vehicleSet N hj) hI).1

/-- One-step closed-loop ego admissibility and robust collision avoidance with preceding vehicle
`0` under any admissible preceding-vehicle ZOH acceleration `u₀ \ge u_{\min}` preserving
`v_0(k + 1) \ge v_{\min}`. -/
theorem closedLoop_step_ego_and_pv_safety {H N k : ℕ} {ωe ωu τ lc s₀ vMin vMax uMin uMax u₀ : ℝ}
    {ρ : ℕ → ℝ} {S : Finset ℕ} {p v : ℕ → ℕ → ℝ} {γHat : ℕ → Fin 3 → ℝ}
    (hH : 0 < H) (hτ : 0 < τ) (hωe : 0 ≤ ωe) (hωu : 0 < ωu) (h1S : 1 ∈ S)
    (hne : (rhcFeasibleSet (H := H) N τ lc s₀ vMin vMax uMin uMax ρ S
      (fun j ↦ p j k) (fun j ↦ v j k) γHat).Nonempty)
    (hp1 : p 1 (k + 1) = zohNextPos τ (p 1 k) (v 1 k)
      (rhcOptimalFirstInput H N ωe ωu τ lc s₀ vMin vMax uMin uMax ρ S
        (fun j ↦ p j k) (fun j ↦ v j k) γHat))
    (hv1 : v 1 (k + 1) = zohNextVel τ (v 1 k)
      (rhcOptimalFirstInput H N ωe ωu τ lc s₀ vMin vMax uMin uMax ρ S
        (fun j ↦ p j k) (fun j ↦ v j k) γHat))
    (hu₀ : uMin ≤ u₀)
    (hp0 : p 0 (k + 1) = zohNextPos τ (p 0 k) (v 0 k) u₀)
    (hv0 : v 0 (k + 1) = zohNextVel τ (v 0 k) u₀)
    (hv0_min : vMin ≤ v 0 (k + 1)) :
    rhcOptimalFirstInput H N ωe ωu τ lc s₀ vMin vMax uMin uMax ρ S
        (fun j ↦ p j k) (fun j ↦ v j k) γHat ∈ Set.Icc uMin uMax ∧
      v 1 (k + 1) ∈ Set.Icc vMin vMax ∧
      vehicleSafeGap ρ s₀ v 1 (k + 1) ≤ headway lc p 1 (k + 1) := by
  set UStar := rhcOptimalControlSeq (H := H) N ωe ωu τ lc s₀ vMin vMax uMin uMax ρ S
    (fun j ↦ p j k) (fun j ↦ v j k) γHat
  obtain ⟨_, hv_feas, hsafe_feas⟩ :=
    mem_rhcFeasibleSet_iff.mp (rhcOptimalControlSeq_spec hωe hωu hne).1
  have h1H : 1 ∈ Finset.Icc 1 H := Finset.mem_Icc.mpr ⟨le_rfl, hH⟩
  have hvel_eq : rhcPredVel τ lc vMin uMin (fun j ↦ p j k) (fun j ↦ v j k) γHat UStar 1 1 =
      v 1 (k + 1) := by
    rw [rhcPredVel_cav, zohRolloutVel_succ, zohRolloutVel_zero, ← rhcOptimalFirstInput_def, hv1]
  have hpos_eq : rhcPredPos τ lc vMin uMin (fun j ↦ p j k) (fun j ↦ v j k) γHat UStar 1 1 =
      p 1 (k + 1) := by
    rw [rhcPredPos_cav, zohRolloutPos_succ, zohRolloutPos_zero, zohRolloutVel_zero,
      ← rhcOptimalFirstInput_def, hp1]
  refine ⟨rhcOptimalFirstInput_mem_Icc hH hωe hωu hne,
    hvel_eq ▸ hv_feas 1 h1H 1 (mem_platoonSet.mpr (Or.inl rfl)), ?_⟩
  have hpred_safe := hsafe_feas 1 h1H 1 h1S
  rw [vehicleSafeGap_apply, headway_apply, Nat.sub_self, rhcPredPos_pv, hpos_eq,
    hvel_eq] at hpred_safe
  have hpv_le := (pvPred_le_of_admissible_zoh (pInit₀ := p 0 k) (vInit₀ := v 0 k)
    (p₀ := fun m ↦ p 0 (k + m)) (v₀ := fun m ↦ v 0 (k + m)) (u₀ := fun _ ↦ u₀) (n := 1) hτ
    (by simp) (by simp) fun m hm ↦ by
      obtain rfl : m = 0 := by omega
      simpa only [Nat.add_zero] using ⟨hp0, hv0, hu₀, hv0_min⟩).2
  simp only [vehicleSafeGap_apply, headway_apply, Nat.sub_self]
  linarith

/-- Multi-step closed-loop trajectory bounds and robust preceding-vehicle collision avoidance
across `0 \le k \le K` under `dataDrivenRhcInput`. -/
theorem closedLoop_trajectory_ego_and_pv_safety {H N K : ℕ}
    {ξ ωe ωu τ lc s₀ vMin vMax uMin uMax : ℝ} {ρ u₀ : ℕ → ℝ} {S : Finset ℕ}
    {γ₀ : ℕ → Fin 3 → ℝ} {P₀ : ℕ → Matrix (Fin 3) (Fin 3) ℝ} {p v : ℕ → ℕ → ℝ}
    (hH : 0 < H) (hτ : 0 < τ) (hωe : 0 ≤ ωe) (hωu : 0 < ωu) (h1S : 1 ∈ S)
    (hv1_init : v 1 0 ∈ Set.Icc vMin vMax)
    (hsafe_init : vehicleSafeGap ρ s₀ v 1 0 ≤ headway lc p 1 0)
    (hfeas : ∀ k < K, (rhcFeasibleSet (H := H) N τ lc s₀ vMin vMax uMin uMax ρ S
      (fun j ↦ p j k) (fun j ↦ v j k) (fun j ↦ onlineRlsParam ξ lc γ₀ P₀ p v j k)).Nonempty)
    (hcav : ∀ k < K,
      p 1 (k + 1) = zohNextPos τ (p 1 k) (v 1 k)
        (dataDrivenRhcInput H N ξ ωe ωu τ lc s₀ vMin vMax uMin uMax ρ S γ₀ P₀ p v k) ∧
      v 1 (k + 1) = zohNextVel τ (v 1 k)
        (dataDrivenRhcInput H N ξ ωe ωu τ lc s₀ vMin vMax uMin uMax ρ S γ₀ P₀ p v k))
    (hpv : ∀ k < K,
      p 0 (k + 1) = zohNextPos τ (p 0 k) (v 0 k) (u₀ k) ∧
        v 0 (k + 1) = zohNextVel τ (v 0 k) (u₀ k) ∧
        uMin ≤ u₀ k ∧ vMin ≤ v 0 (k + 1)) :
    (∀ k < K, dataDrivenRhcInput H N ξ ωe ωu τ lc s₀ vMin vMax uMin uMax ρ S γ₀ P₀ p v k ∈
        Set.Icc uMin uMax) ∧
      (∀ k ≤ K, v 1 k ∈ Set.Icc vMin vMax) ∧
      (∀ k ≤ K, vehicleSafeGap ρ s₀ v 1 k ≤ headway lc p 1 k) := by
  have hstep : ∀ k < K,
      dataDrivenRhcInput H N ξ ωe ωu τ lc s₀ vMin vMax uMin uMax ρ S γ₀ P₀ p v k ∈
          Set.Icc uMin uMax ∧
        v 1 (k + 1) ∈ Set.Icc vMin vMax ∧
        vehicleSafeGap ρ s₀ v 1 (k + 1) ≤ headway lc p 1 (k + 1) := fun k hk ↦ by
    rw [dataDrivenRhcInput_def]
    exact closedLoop_step_ego_and_pv_safety hH hτ hωe hωu h1S (hfeas k hk)
      (by rw [← dataDrivenRhcInput_def]; exact (hcav k hk).1)
      (by rw [← dataDrivenRhcInput_def]; exact (hcav k hk).2)
      (hpv k hk).2.2.1 (hpv k hk).1 (hpv k hk).2.1 (hpv k hk).2.2.2
  refine ⟨fun k hk ↦ (hstep k hk).1, fun k hk ↦ ?_, fun k hk ↦ ?_⟩
  · cases k with
    | zero => exact hv1_init
    | succ m => exact (hstep m (Nat.lt_of_succ_le hk)).2.1
  · cases k with
    | zero => exact hsafe_init
    | succ m => exact (hstep m (Nat.lt_of_succ_le hk)).2.2

/-- One-step multi-vehicle closed-loop speed admissibility across `platoonSet N` and rear-end
collision avoidance across `S \subseteq platoonSet N` when following HDVs evolve under matched
CTH-RV car-following dynamics and trapezoidal position updates. -/
theorem closedLoop_step_multiVehicle_safety_of_cthRv {H N k : ℕ}
    {ωe ωu τ lc s₀ vMin vMax uMin uMax : ℝ} {ρ η ν ρCth : ℕ → ℝ} {S : Finset ℕ}
    {p v : ℕ → ℕ → ℝ} {γHat : ℕ → Fin 3 → ℝ}
    (hH : 0 < H) (hτ : 0 < τ) (hωe : 0 ≤ ωe) (hωu : 0 < ωu) (hS : S ⊆ platoonSet N)
    (hne : (rhcFeasibleSet (H := H) N τ lc s₀ vMin vMax uMin uMax ρ S
      (fun j ↦ p j k) (fun j ↦ v j k) γHat).Nonempty)
    (hγ : ∀ i ∈ hdvSet N, γHat i = cthRvParamVec τ (η i) (ν i) (ρCth i))
    (hp1 : p 1 (k + 1) = zohNextPos τ (p 1 k) (v 1 k)
      (rhcOptimalFirstInput H N ωe ωu τ lc s₀ vMin vMax uMin uMax ρ S
        (fun j ↦ p j k) (fun j ↦ v j k) γHat))
    (hv1 : v 1 (k + 1) = zohNextVel τ (v 1 k)
      (rhcOptimalFirstInput H N ωe ωu τ lc s₀ vMin vMax uMin uMax ρ S
        (fun j ↦ p j k) (fun j ↦ v j k) γHat))
    (hpv : 1 ∈ S → ∃ u₀ : ℝ, p 0 (k + 1) = zohNextPos τ (p 0 k) (v 0 k) u₀ ∧
      v 0 (k + 1) = zohNextVel τ (v 0 k) u₀ ∧ uMin ≤ u₀ ∧ vMin ≤ v 0 (k + 1))
    (hhdv : ∀ i ∈ hdvSet N,
      v i (k + 1) = cthRvVehicleNextSpeed τ lc η ν ρCth p v i k ∧
        p i (k + 1) = p i k + (τ / 2) * (v i k + v i (k + 1))) :
    (∀ i ∈ platoonSet N, v i (k + 1) ∈ Set.Icc vMin vMax) ∧
      IsRearEndSafeAt lc s₀ ρ p v S (k + 1) := by
  set UStar := rhcOptimalControlSeq (H := H) N ωe ωu τ lc s₀ vMin vMax uMin uMax ρ S
    (fun j ↦ p j k) (fun j ↦ v j k) γHat
  have hmatch := rhcPred_eq_actual_of_cthRv (N := N) τ lc vMin uMin
    (fun j ↦ p j k) (fun j ↦ v j k) γHat UStar η ν ρCth p v k 1
    (fun _ _ ↦ ⟨rfl, rfl⟩) hγ
    (fun m hm ↦ by
      obtain rfl : m = 0 := by omega
      simp only [Nat.add_zero]
      rw [← rhcOptimalFirstInput_def]
      exact ⟨hp1, hv1⟩)
    (fun m hm i hi ↦ by
      obtain rfl : m = 0 := by omega
      simpa only [Nat.add_zero] using hhdv i hi)
  obtain ⟨_, hv_feas, hsafe_feas⟩ :=
    mem_rhcFeasibleSet_iff.mp (rhcOptimalControlSeq_spec hωe hωu hne).1
  have h1H : 1 ∈ Finset.Icc 1 H := Finset.mem_Icc.mpr ⟨le_rfl, hH⟩
  refine ⟨fun i hi ↦ (hmatch i hi).2 ▸ hv_feas 1 h1H i hi, fun i hiS ↦ ?_⟩
  rcases mem_platoonSet.mp (hS hiS) with rfl | ⟨hi2, hiN⟩
  · obtain ⟨u₀, hp0, hv0, hu₀, hv0_min⟩ := hpv hiS
    exact (closedLoop_step_ego_and_pv_safety hH hτ hωe hωu hiS hne hp1 hv1 hu₀ hp0 hv0
      hv0_min).2.2
  · have hc := hmatch i (hS hiS)
    have hp := hmatch (i - 1) (mem_platoonSet.mpr (by omega))
    have hs := hsafe_feas 1 h1H i hiS
    rw [vehicleSafeGap_apply, headway_apply, hc.1, hc.2, hp.1] at hs
    simpa only [vehicleSafeGap_apply, headway_apply] using hs

private lemma zohRollout_eq_discrete_seq {K : ℕ} (τ : ℝ) (uSeq : Fin K → ℝ) (p v : ℕ → ℕ → ℝ)
    (hdyn : ∀ k : Fin K, p 1 (k.1 + 1) = zohNextPos τ (p 1 k.1) (v 1 k.1) (uSeq k) ∧
      v 1 (k.1 + 1) = zohNextVel τ (v 1 k.1) (uSeq k)) :
    ∀ k ≤ K, zohRolloutPos τ (p 1 0) (v 1 0) uSeq k = p 1 k ∧
      zohRolloutVel τ (v 1 0) uSeq k = v 1 k
  | 0, _ => ⟨zohRolloutPos_zero .., zohRolloutVel_zero ..⟩
  | k + 1, hk => by
    have hk_lt : k < K := Nat.lt_of_succ_le hk
    obtain ⟨hp, hv⟩ := zohRollout_eq_discrete_seq τ uSeq p v hdyn k hk_lt.le
    obtain ⟨hp_s, hv_s⟩ := hdyn ⟨k, hk_lt⟩
    rw [zohRolloutPos_succ, zohRolloutVel_succ, hp, hv, zohControlAt_of_lt uSeq hk_lt, hp_s, hv_s]
    exact ⟨rfl, rfl⟩

/-- Continuous-time zero-order-hold ego trajectory lift on `[t₀, t₀ + K \tau]` interpolating any
admissible `K`-step discrete closed-loop ego sequence `(p_1(k), v_1(k))` and preserving state and
control box bounds across the entire continuous horizon. -/
theorem closedLoop_ego_continuous_lift {K : ℕ} {τ t₀ vMin vMax uMin uMax : ℝ}
    {uSeq : Fin K → ℝ} {p v : ℕ → ℕ → ℝ} (hK : 0 < K) (hτ : 0 < τ)
    (hu : ∀ k : Fin K, uSeq k ∈ Set.Icc uMin uMax)
    (hdyn : ∀ k : Fin K, p 1 (k.1 + 1) = zohNextPos τ (p 1 k.1) (v 1 k.1) (uSeq k) ∧
      v 1 (k.1 + 1) = zohNextVel τ (v 1 k.1) (uSeq k))
    (hv : ∀ k ≤ K, v 1 k ∈ Set.Icc vMin vMax) :
    IsVehicleTrajectoryOn (zohContPos τ t₀ (p 1 0) (v 1 0) uSeq)
        (zohContVel τ t₀ (v 1 0) uSeq) (zohContControl τ t₀ uSeq) t₀ (t₀ + (K : ℝ) * τ) ∧
      (∀ k ≤ K, zohContPos τ t₀ (p 1 0) (v 1 0) uSeq (t₀ + (k : ℝ) * τ) = p 1 k ∧
        zohContVel τ t₀ (v 1 0) uSeq (t₀ + (k : ℝ) * τ) = v 1 k) ∧
      (∀ k : Fin K, zohContControl τ t₀ uSeq (t₀ + (k.1 : ℝ) * τ) = uSeq k) ∧
      (∀ t ∈ Set.Icc t₀ (t₀ + (K : ℝ) * τ),
        zohContVel τ t₀ (v 1 0) uSeq t ∈ Set.Icc vMin vMax ∧
          zohContControl τ t₀ uSeq t ∈ Set.Icc uMin uMax) := by
  have hroll := zohRollout_eq_discrete_seq τ uSeq p v hdyn
  obtain ⟨htraj, hsample⟩ := isVehicleTrajectoryOn_zohCont hτ t₀ (p 1 0) (v 1 0) uSeq
  refine ⟨htraj, fun k hk ↦ ⟨(hsample k hk).1.trans (hroll k hk).1,
      (hsample k hk).2.trans (hroll k hk).2⟩,
    fun k ↦ zohContControl_sample hτ t₀ uSeq k, fun t ht ↦ ?_⟩
  exact ⟨zohContVel_mem_Icc hτ t₀ (v 1 0) uSeq (fun k hk ↦ (hroll k hk).2.symm ▸ hv k hk) ht,
    zohContControl_mem_Icc hK τ t₀ uSeq hu t⟩

/-! ### 3. Heterogeneous Platoon Equilibrium Fixed Point and Recursive Feasibility -/

/-- Heterogeneous platoon equilibrium longitudinal position profile placing vehicle `0` at `p₀₀`,
ego CAV `1` at `p₁₀`, and each follower `i \ge 2` at exact cumulative spacing
`l_c + s(\rho_i, s_0, v_{\mathrm{eq}})` behind its predecessor. -/
noncomputable def platoonEquilibriumPos (p₀₀ p₁₀ lc s₀ vEq : ℝ) (ρ : ℕ → ℝ) : ℕ → ℝ
  | 0 => p₀₀
  | 1 => p₁₀
  | m + 2 => p₁₀ - ∑ j ∈ Finset.Icc 2 (m + 2), (lc + safeGap (ρ j) s₀ vEq)

theorem platoonEquilibriumPos_def (p₀₀ p₁₀ lc s₀ vEq : ℝ) (ρ : ℕ → ℝ) (i : ℕ) :
    platoonEquilibriumPos p₀₀ p₁₀ lc s₀ vEq ρ i = match i with
      | 0 => p₀₀
      | 1 => p₁₀
      | m + 2 => p₁₀ - ∑ j ∈ Finset.Icc 2 (m + 2), (lc + safeGap (ρ j) s₀ vEq) := by
  cases i with
  | zero => rfl
  | succ k => cases k <;> rfl

@[simp, grind =]
theorem platoonEquilibriumPos_zero (p₀₀ p₁₀ lc s₀ vEq : ℝ) (ρ : ℕ → ℝ) :
    platoonEquilibriumPos p₀₀ p₁₀ lc s₀ vEq ρ 0 = p₀₀ := by rfl

@[simp, grind =]
theorem platoonEquilibriumPos_one (p₀₀ p₁₀ lc s₀ vEq : ℝ) (ρ : ℕ → ℝ) :
    platoonEquilibriumPos p₀₀ p₁₀ lc s₀ vEq ρ 1 = p₁₀ := by rfl

@[simp, grind =]
theorem platoonEquilibriumPos_add_two (p₀₀ p₁₀ lc s₀ vEq : ℝ) (ρ : ℕ → ℝ) (m : ℕ) :
    platoonEquilibriumPos p₀₀ p₁₀ lc s₀ vEq ρ (m + 2) =
      p₁₀ - ∑ j ∈ Finset.Icc 2 (m + 2), (lc + safeGap (ρ j) s₀ vEq) := by rfl

/-- Headway `p_{00} - p_{10} - l_c` of ego CAV `1` behind preceding vehicle `0` under
`platoonEquilibriumPos`. -/
theorem headway_platoonEquilibriumPos_one {T : Type*} (p₀₀ p₁₀ lc s₀ vEq : ℝ) (ρ : ℕ → ℝ)
    (t : T) :
    headway lc (fun j (_ : T) ↦ platoonEquilibriumPos p₀₀ p₁₀ lc s₀ vEq ρ j) 1 t =
      p₀₀ - p₁₀ - lc := by
  simp [headway_apply]

/-- Exact equilibrium headway identity `\Delta p_i = s(\rho_i, s_0, v_{\mathrm{eq}})` for every
follower `i \ge 2` under `platoonEquilibriumPos`. -/
theorem headway_platoonEquilibriumPos_of_two_le {T : Type*} (p₀₀ p₁₀ lc s₀ vEq : ℝ) (ρ : ℕ → ℝ)
    {i : ℕ} (hi : 2 ≤ i) (t : T) :
    headway lc (fun j (_ : T) ↦ platoonEquilibriumPos p₀₀ p₁₀ lc s₀ vEq ρ j) i t =
      safeGap (ρ i) s₀ vEq := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hi
  cases m with
  | zero => simp [headway_apply]
  | succ k =>
    have h1 : 2 + (k + 1) - 1 = k + 2 := by omega
    have h2 : 2 + (k + 1) = (k + 1) + 2 := by omega
    have hIcc : Finset.Icc 2 ((k + 1) + 2) = insert ((k + 1) + 2) (Finset.Icc 2 (k + 2)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnotmem : (k + 1) + 2 ∉ Finset.Icc 2 (k + 2) := by simp only [Finset.mem_Icc]; omega
    rw [headway_apply, h1, h2, platoonEquilibriumPos_add_two, platoonEquilibriumPos_add_two,
      hIcc, Finset.sum_insert hnotmem]
    ring

/-- Along the constant-speed heterogeneous equilibrium profile
`p_j(t) = p_{\mathrm{eq}, j} + v_{\mathrm{eq}} t`, both RMSE platoon metrics vanish identically,
exact and RMSE platoon formation hold at every `t_p`, while distinct `\rho_i \ne \rho_j` at
`v_{\mathrm{eq}} \ne 0` enforce strictly distinct equilibrium headways. -/
theorem platoonEquilibrium_rmse_and_formation {N : ℕ} (hN : 1 ≤ N)
    (p₀₀ p₁₀ lc s₀ vEq tp : ℝ) (ρ : ℕ → ℝ) :
    let p : ℕ → ℝ → ℝ := fun j t ↦ platoonEquilibriumPos p₀₀ p₁₀ lc s₀ vEq ρ j + vEq * t
    let v : ℕ → ℝ → ℝ := fun _ _ ↦ vEq
    (∀ t : ℝ, platoonSpacingRmse N lc s₀ ρ p v t = 0 ∧ platoonSpeedRmse N v t = 0) ∧
      IsPlatoonFormedAt N lc s₀ ρ p v tp ∧
      (∀ {εp εv : ℝ}, 0 ≤ εp → 0 ≤ εv → IsRmsePlatoonFormedFrom N lc s₀ εp εv tp ρ p v) ∧
      (∀ {i j : ℕ}, 2 ≤ i → 2 ≤ j → ρ i ≠ ρ j → vEq ≠ 0 → ∀ t : ℝ,
        headway lc p i t ≠ headway lc p j t) := by
  intro p v
  have hhead (i : ℕ) (hi : 2 ≤ i) (t : ℝ) : headway lc p i t = safeGap (ρ i) s₀ vEq := by
    have hshift : headway lc p i t =
        headway lc (fun j (_ : ℝ) ↦ platoonEquilibriumPos p₀₀ p₁₀ lc s₀ vEq ρ j) i t := by
      simp only [p, headway_apply]; ring
    rw [hshift, headway_platoonEquilibriumPos_of_two_le p₀₀ p₁₀ lc s₀ vEq ρ hi t]
  have hrmse (t : ℝ) : platoonSpacingRmse N lc s₀ ρ p v t = 0 ∧ platoonSpeedRmse N v t = 0 :=
    ⟨platoonSpacingRmse_eq_zero_iff.mpr fun i hi ↦ by
        rw [hhead i (mem_hdvSet.mp hi).1 t, vehicleSafeGap_def],
      (platoonSpeedRmse_eq_zero_iff hN).mpr fun _ _ ↦ rfl⟩
  have hcont : ∀ i ∈ platoonSet N, ContinuousAt (p i) tp ∧ ContinuousAt (v i) tp := fun i _ ↦
    ⟨(continuous_const.add (continuous_const.mul continuous_id)).continuousAt,
      continuous_const.continuousAt⟩
  refine ⟨hrmse, (isPlatoonFormedAt_iff_rmse_eq_zero hN hcont).mpr (hrmse tp),
    fun hεp hεv t _ ↦ ⟨(hrmse t).1 ▸ hεp, (hrmse t).2 ▸ hεv⟩,
    fun {i j} hi hj hρ hvEq t heq ↦ ?_⟩
  rw [hhead i hi t, hhead j hj t, safeGap_apply, safeGap_apply] at heq
  rcases mul_eq_zero.mp (by linarith : (ρ i - ρ j) * vEq = 0) with hsub | hv0
  · exact hρ (sub_eq_zero.mp hsub)
  · exact hvEq hv0

/-- OVM equilibrium compatibility with heterogeneous platoon spacing: for `0 \le \rho_i`,
`0 < s_0`, and `0 \le v_{\mathrm{eq}}`, `s_i = \mathrm{safeGap}(\rho_i, s_0, v_{\mathrm{eq}})`
satisfies `0 < \tanh(s_i)` and choosing `v_{d, i} = 2 v_{\mathrm{eq}} / \tanh(s_i)` yields exact
OVM equilibrium speed `v_{\mathrm{eq}}` and zero OVM acceleration. -/
theorem ovm_platoonEquilibrium_compatibility {ρi s₀ vEq : ℝ} (hρ : 0 ≤ ρi) (hs₀ : 0 < s₀)
    (hvEq : 0 ≤ vEq) (α β : ℝ) :
    let si := safeGap ρi s₀ vEq
    let vdi := 2 * vEq / Real.tanh si
    0 < Real.tanh si ∧
      ovmEquilibriumSpeed vdi 0 si = vEq ∧
      ovmControlLaw α β vdi 0 si vEq 0 = 0 := by
  intro si vdi
  have hsi : 0 < si := by dsimp only [si]; rw [safeGap_apply]; positivity
  have htanh : 0 < Real.tanh si := by
    have hpos := (ovmEquilibriumSpeed_pos_and_lt two_pos le_rfl hsi).1
    rw [ovmEquilibriumSpeed_def, Real.tanh_zero, zero_add] at hpos
    linarith
  have heq : ovmEquilibriumSpeed vdi 0 si = vEq := by
    dsimp only [vdi]
    rw [ovmEquilibriumSpeed_def, Real.tanh_zero, zero_add]
    field_simp [htanh.ne']
  exact ⟨htanh, heq, by rw [ovmControlLaw_def, heq, sub_self, mul_zero, mul_zero, add_zero]⟩

/-- For `v_{\mathrm{eq}} \ne 0`, CTH-RV parameter vector
`cthRvParamVec \tau \eta_i \nu_i (\rho_i + s_0 / v_{\mathrm{eq}})` maps the equilibrium regressor
`[v_{\mathrm{eq}}, \mathrm{safeGap}(\rho_i, s_0, v_{\mathrm{eq}}), v_{\mathrm{eq}}]^T` to exact
speed `v_{\mathrm{eq}}`. -/
theorem linearPredict_cthRvParamVec_equilibrium (τ ηi νi ρi s₀ : ℝ) {vEq : ℝ} (hvEq : vEq ≠ 0) :
    linearPredict (cthRvParamVec τ ηi νi (ρi + s₀ / vEq))
      ![vEq, safeGap ρi s₀ vEq, vEq] = vEq := by
  rw [linearPredict_apply, ← cthRvNextSpeed_eq_dotProduct, cthRvNextSpeed_apply, safeGap_apply]
  field_simp [hvEq]
  ring

/-- Exact zero-input horizon rollout at `platoonEquilibriumPos`: when every HDV parameter vector
`\hat{\gamma}_i` preserves equilibrium speed `v_{\mathrm{eq}}` at safe gap `s_i`, predicted speed
remains `v_{\mathrm{eq}}`, predicted position advances at constant speed `v_{\mathrm{eq}}`, and
predicted discrete acceleration vanishes across `platoonSet N` for all `n : \mathbb{N}`. -/
theorem rhcPred_zero_at_platoonEquilibrium {H N : ℕ} (τ lc vMin uMin p₀₀ p₁₀ s₀ vEq : ℝ)
    (ρ : ℕ → ℝ) {vInit : ℕ → ℝ} {γHat : ℕ → Fin 3 → ℝ}
    (hvInit : ∀ i ∈ platoonSet N, vInit i = vEq)
    (hγ : ∀ i ∈ hdvSet N, linearPredict (γHat i) ![vEq, safeGap (ρ i) s₀ vEq, vEq] = vEq) :
    let pEq := platoonEquilibriumPos p₀₀ p₁₀ lc s₀ vEq ρ
    ∀ n : ℕ, ∀ i ∈ platoonSet N,
      rhcPredVel τ lc vMin uMin pEq vInit γHat (0 : Fin H → ℝ) i n = vEq ∧
        rhcPredPos τ lc vMin uMin pEq vInit γHat (0 : Fin H → ℝ) i n =
          pEq i + (n : ℝ) * τ * vEq ∧
        rhcPredAccel τ lc vMin uMin pEq vInit γHat (0 : Fin H → ℝ) i n = 0 := by
  intro pEq
  have hctrl0 (n : ℕ) : zohControlAt (0 : Fin H → ℝ) n = 0 := by
    by_cases hn : n < H
    · rw [zohControlAt_of_lt _ hn, Pi.zero_apply]
    · exact zohControlAt_of_ge _ (Nat.not_lt.mp hn)
  have hpv_eq : ∀ n : ℕ, ∀ i ∈ platoonSet N,
      rhcPredVel τ lc vMin uMin pEq vInit γHat (0 : Fin H → ℝ) i n = vEq ∧
        rhcPredPos τ lc vMin uMin pEq vInit γHat (0 : Fin H → ℝ) i n =
          pEq i + (n : ℝ) * τ * vEq := by
    intro n
    induction n with
    | zero =>
      intro i hi
      simp only [rhcPredVel_zero, rhcPredPos_zero, hvInit i hi, Nat.cast_zero, zero_mul, add_zero,
        and_self]
    | succ m ih =>
      intro i hi
      rcases mem_platoonSet.mp hi with rfl | ⟨hi2, hiN⟩
      · obtain ⟨hv1, hp1⟩ := ih 1 (mem_platoonSet.mpr (Or.inl rfl))
        have hv1_s : rhcPredVel τ lc vMin uMin pEq vInit γHat (0 : Fin H → ℝ) 1 (m + 1) = vEq := by
          rw [rhcPredVel_cav, zohRolloutVel_succ, ← rhcPredVel_cav τ lc vMin uMin pEq vInit γHat,
            hv1, hctrl0 m, zohNextVel_apply, zero_mul, add_zero]
        refine ⟨hv1_s, ?_⟩
        rw [rhcPredPos_cav, zohRolloutPos_succ, ← rhcPredPos_cav τ lc vMin uMin pEq vInit γHat,
          ← rhcPredVel_cav τ lc vMin uMin pEq vInit γHat, hp1, hv1, hctrl0 m, zohNextPos_apply]
        push_cast; ring
      · have hi_hdv : i ∈ hdvSet N := mem_hdvSet.mpr ⟨hi2, hiN⟩
        obtain ⟨hv_c, hp_c⟩ := ih i hi
        obtain ⟨hv_p, hp_p⟩ := ih (i - 1) (mem_platoonSet.mpr (by omega))
        have hgap : (pEq (i - 1) + (m : ℝ) * τ * vEq) - (pEq i + (m : ℝ) * τ * vEq) - lc =
            safeGap (ρ i) s₀ vEq := by
          have h0 := headway_platoonEquilibriumPos_of_two_le p₀₀ p₁₀ lc s₀ vEq ρ hi2 ()
          simp only [headway_apply] at h0
          dsimp only [pEq]; linarith
        have hv_s : rhcPredVel τ lc vMin uMin pEq vInit γHat (0 : Fin H → ℝ) i (m + 1) = vEq := by
          rw [rhcPredVel_succ_of_two_le _ _ _ _ _ _ _ _ hi2, hv_c, hp_p, hp_c, hv_p, hgap,
            hγ i hi_hdv]
        refine ⟨hv_s, ?_⟩
        rw [rhcPredPos_succ_of_two_le _ _ _ _ _ _ _ _ hi2, hp_c, hv_c, hv_s]
        push_cast; ring
  intro n i hi
  obtain ⟨hv, hp⟩ := hpv_eq n i hi
  refine ⟨hv, hp, ?_⟩
  rcases mem_platoonSet.mp hi with rfl | ⟨hi2, _⟩
  · rw [rhcPredAccel_cav, hctrl0 n]
  · rw [rhcPredAccel_of_two_le _ _ _ _ _ _ _ _ hi2, (hpv_eq (n + 1) i hi).1, hv, sub_self,
      zero_div]

/-- Exact vanishing of the receding-horizon tracking residual and total cost `rhcCost` under zero
control `0 : Fin H \to \mathbb{R}` at `platoonEquilibriumPos`. -/
theorem rhcCost_zero_at_platoonEquilibrium {H N : ℕ}
    (ωe ωu τ lc s₀ vMin uMin p₀₀ p₁₀ vEq : ℝ) (ρ : ℕ → ℝ) {vInit : ℕ → ℝ}
    {γHat : ℕ → Fin 3 → ℝ} (hvInit : ∀ i ∈ platoonSet N, vInit i = vEq)
    (hγ : ∀ i ∈ hdvSet N, linearPredict (γHat i) ![vEq, safeGap (ρ i) s₀ vEq, vEq] = vEq) :
    let pEq := platoonEquilibriumPos p₀₀ p₁₀ lc s₀ vEq ρ
    (∀ n : ℕ, rhcTrackingResidual N τ lc s₀ vMin uMin ρ pEq vInit γHat (0 : Fin H → ℝ) n = 0) ∧
      rhcCost N ωe ωu τ lc s₀ vMin uMin ρ pEq vInit γHat (0 : Fin H → ℝ) = 0 := by
  intro pEq
  have hroll := rhcPred_zero_at_platoonEquilibrium (H := H) τ lc vMin uMin p₀₀ p₁₀ s₀ vEq ρ
    hvInit hγ
  have hres (n : ℕ) :
      rhcTrackingResidual N τ lc s₀ vMin uMin ρ pEq vInit γHat (0 : Fin H → ℝ) n = 0 := by
    rw [rhcTrackingResidual_def, rhcLeaderFollowerGap_def, rhcReferenceGap_def,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    obtain ⟨hi2, _⟩ := mem_hdvSet.mp hi
    have hc := hroll n i (hdvSet_subset_platoonSet N hi)
    have hp := hroll n (i - 1) (mem_platoonSet.mpr (by omega))
    have h0 := headway_platoonEquilibriumPos_of_two_le p₀₀ p₁₀ lc s₀ vEq ρ hi2 ()
    rw [headway_apply] at h0
    dsimp only [pEq]
    rw [headway_apply, vehicleSafeGap_def, hc.1, hc.2.1, hp.2.1]
    linarith
  refine ⟨hres, ?_⟩
  rw [rhcCost_def, rhcControlCost_zero, add_zero, rhcTrackingCost_def,
    Finset.sum_eq_zero fun n _ ↦ by rw [hres n, sq, zero_mul], mul_zero]

/-- Unconditional infinite-horizon feasibility of zero control `0 : Fin H \to \mathbb{R}` in
`rhcFullFeasibleSet` at `platoonEquilibriumPos` when `S = hdvSet N`, `v_{\mathrm{eq}} \in
[v_{\min}, v_{\max}]`, and `0 \in [u_{\min}, u_{\max}]`. -/
theorem zero_mem_rhcFullFeasibleSet_platoonEquilibrium_hdvSet {H N : ℕ}
    (τ lc s₀ vMin vMax uMin uMax p₀₀ p₁₀ vEq : ℝ) (ρ : ℕ → ℝ) {vInit : ℕ → ℝ}
    {γHat : ℕ → Fin 3 → ℝ} (hvEq : vEq ∈ Set.Icc vMin vMax) (hu0 : (0 : ℝ) ∈ Set.Icc uMin uMax)
    (hvInit : ∀ i ∈ platoonSet N, vInit i = vEq)
    (hγ : ∀ i ∈ hdvSet N, linearPredict (γHat i) ![vEq, safeGap (ρ i) s₀ vEq, vEq] = vEq) :
    (0 : Fin H → ℝ) ∈ rhcFullFeasibleSet N τ lc s₀ vMin vMax uMin uMax ρ (hdvSet N)
      (platoonEquilibriumPos p₀₀ p₁₀ lc s₀ vEq ρ) vInit γHat := by
  have hroll := rhcPred_zero_at_platoonEquilibrium (H := H) τ lc vMin uMin p₀₀ p₁₀ s₀ vEq ρ
    hvInit hγ
  rw [mem_rhcFullFeasibleSet_iff, mem_rhcFeasibleSet_iff]
  refine ⟨⟨fun _ ↦ hu0, fun n _ i hi ↦ by rw [(hroll n i hi).1]; exact hvEq, fun n _ i hi ↦ ?_⟩,
    fun m _ i hi ↦ by rw [(hroll m i hi).2.2]; exact hu0⟩
  obtain ⟨hi2, _⟩ := mem_hdvSet.mp hi
  have hc := hroll n i (hdvSet_subset_platoonSet N hi)
  have hp := hroll n (i - 1) (mem_platoonSet.mpr (by omega))
  have h0 := headway_platoonEquilibriumPos_of_two_le p₀₀ p₁₀ lc s₀ vEq ρ hi2 ()
  rw [headway_apply] at h0
  rw [vehicleSafeGap_def, headway_apply, hc.1, hc.2.1, hp.2.1]
  linarith

/-- Full-platoon feasibility of zero control `0 : Fin H \to \mathbb{R}` in `rhcFullFeasibleSet`
for `S = platoonSet N` whenever PV-`0`'s worst-case braking rollout clears ego CAV `1`'s constant
speed trajectory across `1, \dots, H`. -/
theorem zero_mem_rhcFullFeasibleSet_platoonEquilibrium_platoonSet {H N : ℕ}
    (τ lc s₀ vMin vMax uMin uMax p₀₀ p₁₀ vEq : ℝ) (ρ : ℕ → ℝ) {vInit : ℕ → ℝ}
    {γHat : ℕ → Fin 3 → ℝ} (hvEq : vEq ∈ Set.Icc vMin vMax) (hu0 : (0 : ℝ) ∈ Set.Icc uMin uMax)
    (hvInit : ∀ i ∈ platoonSet N, vInit i = vEq)
    (hγ : ∀ i ∈ hdvSet N, linearPredict (γHat i) ![vEq, safeGap (ρ i) s₀ vEq, vEq] = vEq)
    (hpv : ∀ n ∈ Finset.Icc 1 H,
      p₁₀ + (n : ℝ) * τ * vEq + lc + safeGap (ρ 1) s₀ vEq ≤
        pvPredPos τ vMin uMin p₀₀ (vInit 0) n) :
    (0 : Fin H → ℝ) ∈ rhcFullFeasibleSet N τ lc s₀ vMin vMax uMin uMax ρ (platoonSet N)
      (platoonEquilibriumPos p₀₀ p₁₀ lc s₀ vEq ρ) vInit γHat := by
  obtain ⟨hhdv_feas, hhdv_acc⟩ := mem_rhcFullFeasibleSet_iff.mp
    (zero_mem_rhcFullFeasibleSet_platoonEquilibrium_hdvSet (H := H) τ lc s₀ vMin vMax
      uMin uMax p₀₀ p₁₀ vEq ρ hvEq hu0 hvInit hγ)
  obtain ⟨hu_box, hv_box, hhdv_safe⟩ := mem_rhcFeasibleSet_iff.mp hhdv_feas
  have hroll := rhcPred_zero_at_platoonEquilibrium (H := H) τ lc vMin uMin p₀₀ p₁₀ s₀ vEq ρ
    hvInit hγ
  rw [mem_rhcFullFeasibleSet_iff, mem_rhcFeasibleSet_iff]
  refine ⟨⟨hu_box, hv_box, fun n hn i hi ↦ ?_⟩, hhdv_acc⟩
  rcases mem_platoonSet.mp hi with rfl | ⟨hi2, hiN⟩
  · have hc := hroll n 1 (mem_platoonSet.mpr (Or.inl rfl))
    rw [vehicleSafeGap_def, headway_apply, Nat.sub_self, rhcPredPos_pv,
      platoonEquilibriumPos_zero, hc.1, hc.2.1, platoonEquilibriumPos_one]
    linarith [hpv n hn]
  · exact hhdv_safe n hn i (mem_hdvSet.mpr ⟨hi2, hiN⟩)

/-- Unique zero-control fixed-point optimality of `rhcOptimalControlSeq` at
`platoonEquilibriumPos` whenever `0 \le \omega_e`, `0 < \omega_u`, and `0 \in rhcFeasibleSet`. -/
theorem rhcOptimalControlSeq_eq_zero_at_platoonEquilibrium {H N : ℕ}
    {ωe ωu τ lc s₀ vMin vMax uMin uMax p₀₀ p₁₀ vEq : ℝ} {ρ : ℕ → ℝ} {S : Finset ℕ}
    {vInit : ℕ → ℝ} {γHat : ℕ → Fin 3 → ℝ} (hωe : 0 ≤ ωe) (hωu : 0 < ωu)
    (hvInit : ∀ i ∈ platoonSet N, vInit i = vEq)
    (hγ : ∀ i ∈ hdvSet N, linearPredict (γHat i) ![vEq, safeGap (ρ i) s₀ vEq, vEq] = vEq)
    (h0 : (0 : Fin H → ℝ) ∈ rhcFeasibleSet N τ lc s₀ vMin vMax uMin uMax ρ S
      (platoonEquilibriumPos p₀₀ p₁₀ lc s₀ vEq ρ) vInit γHat) :
    rhcOptimalControlSeq (H := H) N ωe ωu τ lc s₀ vMin vMax uMin uMax ρ S
      (platoonEquilibriumPos p₀₀ p₁₀ lc s₀ vEq ρ) vInit γHat = 0 := by
  have hcost0 := (rhcCost_zero_at_platoonEquilibrium (H := H) ωe ωu τ lc s₀ vMin uMin p₀₀ p₁₀
    vEq ρ hvInit hγ).2
  refine rhcOptimalControlSeq_eq_of_isMinOn hωe hωu h0 fun U _ ↦ ?_
  rw [hcost0]
  exact rhcCost_nonneg N hωe hωu.le τ lc s₀ vMin uMin ρ _ vInit γHat U

/-- Exact zero first-step feedback `rhcOptimalFirstInput = 0` at `platoonEquilibriumPos` whenever
`0 \le \omega_e`, `0 < \omega_u`, and `0 \in rhcFeasibleSet`. -/
theorem rhcOptimalFirstInput_eq_zero_at_platoonEquilibrium {H N : ℕ}
    {ωe ωu τ lc s₀ vMin vMax uMin uMax p₀₀ p₁₀ vEq : ℝ} {ρ : ℕ → ℝ} {S : Finset ℕ}
    {vInit : ℕ → ℝ} {γHat : ℕ → Fin 3 → ℝ} (hωe : 0 ≤ ωe) (hωu : 0 < ωu)
    (hvInit : ∀ i ∈ platoonSet N, vInit i = vEq)
    (hγ : ∀ i ∈ hdvSet N, linearPredict (γHat i) ![vEq, safeGap (ρ i) s₀ vEq, vEq] = vEq)
    (h0 : (0 : Fin H → ℝ) ∈ rhcFeasibleSet N τ lc s₀ vMin vMax uMin uMax ρ S
      (platoonEquilibriumPos p₀₀ p₁₀ lc s₀ vEq ρ) vInit γHat) :
    rhcOptimalFirstInput H N ωe ωu τ lc s₀ vMin vMax uMin uMax ρ S
      (platoonEquilibriumPos p₀₀ p₁₀ lc s₀ vEq ρ) vInit γHat = 0 := by
  rw [rhcOptimalFirstInput_def,
    rhcOptimalControlSeq_eq_zero_at_platoonEquilibrium hωe hωu hvInit hγ h0]
  by_cases hH : 0 < H
  · rw [zohControlAt_of_lt _ hH, Pi.zero_apply]
  · exact zohControlAt_of_ge _ (Nat.not_lt.mp hH)

/-- Infinite-horizon closed-loop recursive feasibility and exact zero-control invariance of the
heterogeneous platoon equilibrium across all discrete steps `k : \mathbb{N}` when `S = hdvSet N`
and following HDVs evolve with matched CTH-RV parameters. -/
theorem platoonEquilibrium_closedLoop_invariant_hdvSet {H N : ℕ}
    {ξ ωe ωu τ lc s₀ vMin vMax uMin uMax p₀₀ p₁₀ vEq : ℝ} {ρ η ν : ℕ → ℝ}
    {γ₀ : ℕ → Fin 3 → ℝ} {P₀ : ℕ → Matrix (Fin 3) (Fin 3) ℝ}
    (hξ : 0 < ξ) (hωe : 0 ≤ ωe) (hωu : 0 < ωu) (hvEq_ne : vEq ≠ 0)
    (hvEq : vEq ∈ Set.Icc vMin vMax) (hu0 : (0 : ℝ) ∈ Set.Icc uMin uMax)
    (hP₀ : ∀ i ∈ hdvSet N, (P₀ i).PosDef)
    (hγ₀ : ∀ i ∈ hdvSet N, γ₀ i = cthRvParamVec τ (η i) (ν i) (ρ i + s₀ / vEq)) :
    let p : ℕ → ℕ → ℝ := fun j k ↦
      platoonEquilibriumPos p₀₀ p₁₀ lc s₀ vEq ρ j + (k : ℝ) * τ * vEq
    let v : ℕ → ℕ → ℝ := fun _ _ ↦ vEq
    ∀ k : ℕ,
      (0 : Fin H → ℝ) ∈ rhcFullFeasibleSet N τ lc s₀ vMin vMax uMin uMax ρ (hdvSet N)
        (fun j ↦ p j k) (fun j ↦ v j k) (fun j ↦ onlineRlsParam ξ lc γ₀ P₀ p v j k) ∧
      dataDrivenRhcInput H N ξ ωe ωu τ lc s₀ vMin vMax uMin uMax ρ (hdvSet N) γ₀ P₀ p v k = 0 ∧
      p 1 (k + 1) = zohNextPos τ (p 1 k) (v 1 k)
        (dataDrivenRhcInput H N ξ ωe ωu τ lc s₀ vMin vMax uMin uMax ρ (hdvSet N) γ₀ P₀ p v k) ∧
      v 1 (k + 1) = zohNextVel τ (v 1 k)
        (dataDrivenRhcInput H N ξ ωe ωu τ lc s₀ vMin vMax uMin uMax ρ (hdvSet N) γ₀ P₀ p v k) ∧
      (∀ i ∈ hdvSet N,
        v i (k + 1) = cthRvVehicleNextSpeed τ lc η ν (fun j ↦ ρ j + s₀ / vEq) p v i k ∧
          p i (k + 1) = p i k + (τ / 2) * (v i k + v i (k + 1))) := by
  intro p v
  have hhdv_step : ∀ m : ℕ, ∀ i ∈ hdvSet N,
      v i (m + 1) = cthRvVehicleNextSpeed τ lc η ν (fun j ↦ ρ j + s₀ / vEq) p v i m ∧
        p i (m + 1) = p i m + (τ / 2) * (v i m + v i (m + 1)) := fun m i hi ↦ by
    obtain ⟨hi2, _⟩ := mem_hdvSet.mp hi
    have hhead : headway lc p i m = safeGap (ρ i) s₀ vEq := by
      have h0 := headway_platoonEquilibriumPos_of_two_le p₀₀ p₁₀ lc s₀ vEq ρ hi2 m
      have hshift : headway lc p i m =
          headway lc (fun j (_ : ℕ) ↦ platoonEquilibriumPos p₀₀ p₁₀ lc s₀ vEq ρ j) i m := by
        simp only [p, headway_apply]; ring
      rw [hshift, h0]
    refine ⟨?_, by dsimp only [p, v]; push_cast; ring⟩
    rw [cthRvVehicleNextSpeed_eq_dotProduct, cthRvRegressor_def, hhead]
    simpa only [v, linearPredict_apply] using
      (linearPredict_cthRvParamVec_equilibrium τ (η i) (ν i) (ρ i) s₀ hvEq_ne).symm
  intro k
  have hp_shift : (fun j ↦ p j k) =
      platoonEquilibriumPos (p₀₀ + (k : ℝ) * τ * vEq) (p₁₀ + (k : ℝ) * τ * vEq) lc s₀ vEq ρ := by
    ext j; cases j with
    | zero => simp [p]
    | succ j' => cases j' with
      | zero => simp [p]
      | succ m => dsimp only [p, platoonEquilibriumPos]; ring
  have hγ_eq : ∀ i ∈ hdvSet N,
      linearPredict (onlineRlsParam ξ lc γ₀ P₀ p v i k) ![vEq, safeGap (ρ i) s₀ vEq, vEq] =
        vEq := fun i hi ↦ by
    rw [onlineRlsParam_eq_cthRvParamVec_of_init_eq hξ τ lc η ν (fun j ↦ ρ j + s₀ / vEq) p v
      (hP₀ i hi) (hγ₀ i hi) fun m _ ↦ (hhdv_step m i hi).1]
    exact linearPredict_cthRvParamVec_equilibrium τ (η i) (ν i) (ρ i) s₀ hvEq_ne
  have hfull : (0 : Fin H → ℝ) ∈ rhcFullFeasibleSet N τ lc s₀ vMin vMax uMin uMax ρ (hdvSet N)
      (fun j ↦ p j k) (fun j ↦ v j k) (fun j ↦ onlineRlsParam ξ lc γ₀ P₀ p v j k) := by
    rw [hp_shift]
    exact zero_mem_rhcFullFeasibleSet_platoonEquilibrium_hdvSet τ lc s₀ vMin vMax uMin uMax
      (p₀₀ + (k : ℝ) * τ * vEq) (p₁₀ + (k : ℝ) * τ * vEq) vEq ρ hvEq hu0 (fun _ _ ↦ rfl) hγ_eq
  have hu_zero :
      dataDrivenRhcInput H N ξ ωe ωu τ lc s₀ vMin vMax uMin uMax ρ (hdvSet N) γ₀ P₀ p v k = 0 := by
    have hfeas0 := (mem_rhcFullFeasibleSet_iff.mp hfull).1
    rw [hp_shift] at hfeas0
    rw [dataDrivenRhcInput_def, hp_shift]
    exact rhcOptimalFirstInput_eq_zero_at_platoonEquilibrium hωe hωu (fun _ _ ↦ rfl) hγ_eq hfeas0
  refine ⟨hfull, hu_zero, ?_, ?_, fun i hi ↦ hhdv_step k i hi⟩
  · rw [hu_zero, zohNextPos_apply]; dsimp only [p, v]; push_cast; ring
  · rw [hu_zero, zohNextVel_apply]; dsimp only [v]; ring

/-! ### 4. Concrete Five-Vehicle, Twenty-Step Benchmark Non-Vacuity -/

private lemma pvPred_table2_closedForm :
    ∀ n ≤ 20,
      pvPredVel (1 / 10) 0 (-5) 30 n = 30 - (n : ℝ) / 2 ∧
        pvPredPos (1 / 10) 0 (-5) 265 30 n = 265 + 3 * (n : ℝ) - (n : ℝ) ^ 2 / 40
  | 0, _ => by simp
  | n + 1, hn => by
    obtain ⟨hv, hp⟩ := pvPred_table2_closedForm n (Nat.le_of_succ_le hn)
    have hn_le : (n : ℝ) ≤ 19 := by exact_mod_cast (by omega : n ≤ 19)
    have hctrl : pvWorstCaseControl (1 / 10) 0 (-5) (30 - (n : ℝ) / 2) = -5 := by
      rw [pvWorstCaseControl_apply]
      exact max_eq_left (by linarith)
    refine ⟨?_, ?_⟩
    · rw [pvPredVel_succ, hv, hctrl, zohNextVel_apply]; push_cast; ring
    · rw [pvPredPos_succ, hp, hv, hctrl, zohNextPos_apply]; push_cast; ring

/-- Concrete five-vehicle (`N = 5`), twenty-step (`H = 20`) receding-horizon benchmark witness at
the simulation step size `\tau = 1 / 10`, speed/control bounds `[0, 35]` and `[-5, 3]`, standstill
gap `s_0 = 3`, vehicle length `l_c = 5`, unit weights `\omega_e = \omega_u = 1`, forgetting factor
`\xi = 1`, and `simInitParamVec` / `simInitCovMatrix`: constructs pairwise-distinct heterogeneous
safe time headways `\rho_2, \dots, \rho_5` within `\pm 30\%` of `3 / 2` and initial states on which
`rhcFullFeasibleSet` is nonempty, the unique optimal control sequence `U^*` is nonzero with
strictly lower cost than `0`, and one-step closed-loop execution preserves ego admissibility and
collision safety against any admissible preceding-vehicle acceleration `u_0 \in [-5, 3]`. -/
theorem exists_fiveVehicle_table2_rhc_benchmark :
    ∃ (ρ pInit vInit : ℕ → ℝ),
      (hdvSet 5).card = 4 ∧
      (platoonSet 5).card = 5 ∧
      ρ 1 = 3 / 2 ∧
      Set.InjOn ρ (platoonSet 5) ∧
      (∀ i ∈ hdvSet 5, ρ i ∈ Set.Icc (21 / 20) (39 / 20)) ∧
      (∀ i ∈ vehicleSet 5, vInit i = 30 ∧ vInit i ∈ Set.Icc 0 35) ∧
      (∀ (p v : ℕ → ℕ → ℝ) (i k : ℕ),
        (onlineRlsCov 1 5 (fun _ ↦ simInitParamVec) (fun _ ↦ simInitCovMatrix) p v i k).PosDef) ∧
      (rhcFullFeasibleSet (H := 20) 5 (1 / 10) 5 3 0 35 (-5) 3 ρ (platoonSet 5)
        pInit vInit (fun _ ↦ simInitParamVec)).Nonempty ∧
      let UStar := rhcOptimalControlSeq (H := 20) 5 1 1 (1 / 10) 5 3 0 35 (-5) 3 ρ (platoonSet 5)
        pInit vInit (fun _ ↦ simInitParamVec)
      let u₁ := rhcOptimalFirstInput 20 5 1 1 (1 / 10) 5 3 0 35 (-5) 3 ρ (platoonSet 5)
        pInit vInit (fun _ ↦ simInitParamVec)
      UStar ∈ rhcFeasibleSet (H := 20) 5 (1 / 10) 5 3 0 35 (-5) 3 ρ (platoonSet 5)
        pInit vInit (fun _ ↦ simInitParamVec) ∧
      UStar ≠ 0 ∧
      rhcCost 5 1 1 (1 / 10) 5 3 0 (-5) ρ pInit vInit (fun _ ↦ simInitParamVec) UStar <
        rhcCost (H := 20) 5 1 1 (1 / 10) 5 3 0 (-5) ρ pInit vInit (fun _ ↦ simInitParamVec) 0 ∧
      ∀ u₀ ∈ Set.Icc (-5 : ℝ) 3, 0 ≤ zohNextVel (1 / 10) (vInit 0) u₀ →
        u₁ ∈ Set.Icc (-5 : ℝ) 3 ∧
          zohNextVel (1 / 10) (vInit 1) u₁ ∈ Set.Icc (0 : ℝ) 35 ∧
          safeGap (ρ 1) 3 (zohNextVel (1 / 10) (vInit 1) u₁) ≤
            zohNextPos (1 / 10) (pInit 0) (vInit 0) u₀ -
              zohNextPos (1 / 10) (pInit 1) (vInit 1) u₁ - 5 := by
  let ρ : ℕ → ℝ := fun
    | 1 => 3 / 2 | 2 => 6 / 5 | 3 => 5 / 4 | 4 => 13 / 10 | 5 => 27 / 20 | _ => 3 / 2
  let ρNom : ℕ → ℝ := fun _ ↦ 7 / 5
  let pInit : ℕ → ℝ := platoonEquilibriumPos 265 200 5 3 30 ρNom
  let vInit : ℕ → ℝ := fun _ ↦ 30
  let γHat : ℕ → Fin 3 → ℝ := fun _ ↦ simInitParamVec
  have hsim_eq : linearPredict simInitParamVec ![30, safeGap (7 / 5) 3 30, 30] = 30 := by
    simp only [simInitParamVec_def, linearPredict_apply, safeGap_apply, dotProduct,
      Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have hroll0 := rhcPred_zero_at_platoonEquilibrium (H := 20) (N := 5) (1 / 10) 5 0 (-5) 265 200
    3 30 ρNom (vInit := vInit) (γHat := γHat) (fun _ _ ↦ rfl) (fun _ _ ↦ hsim_eq)
  have h0_nom : (0 : Fin 20 → ℝ) ∈ rhcFullFeasibleSet 5 (1 / 10) 5 3 0 35 (-5) 3 ρNom
      (platoonSet 5) pInit vInit γHat := by
    refine zero_mem_rhcFullFeasibleSet_platoonEquilibrium_platoonSet (1 / 10) 5 3 0 35 (-5) 3
      265 200 30 ρNom ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (fun _ _ ↦ rfl)
      (fun _ _ ↦ hsim_eq) fun n hn ↦ ?_
    obtain ⟨_, hn20⟩ := Finset.mem_Icc.mp hn
    rw [(pvPred_table2_closedForm n hn20).2]
    have hn_le : (n : ℝ) ≤ 20 := by exact_mod_cast hn20
    have hsq : (n : ℝ) ^ 2 ≤ 400 := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
    simp only [ρNom, safeGap_apply]; linarith
  obtain ⟨h0_nom_feas, h0_nom_acc⟩ := mem_rhcFullFeasibleSet_iff.mp h0_nom
  obtain ⟨h0_nom_u, h0_nom_v, h0_nom_safe⟩ := mem_rhcFeasibleSet_iff.mp h0_nom_feas
  have hρ_le : ∀ i ∈ hdvSet 5, safeGap (ρ i) 3 30 ≤ safeGap (ρNom i) 3 30 := fun i hi ↦ by
    obtain ⟨_, _⟩ := mem_hdvSet.mp hi
    rcases (by omega : i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5) with
      rfl | rfl | rfl | rfl <;> norm_num [ρ, ρNom, safeGap_apply]
  have h0_full : (0 : Fin 20 → ℝ) ∈ rhcFullFeasibleSet 5 (1 / 10) 5 3 0 35 (-5) 3 ρ
      (platoonSet 5) pInit vInit γHat := by
    rw [mem_rhcFullFeasibleSet_iff, mem_rhcFeasibleSet_iff]
    refine ⟨⟨h0_nom_u, h0_nom_v, fun n hn i hi ↦ ?_⟩, h0_nom_acc⟩
    rcases mem_platoonSet.mp hi with rfl | hi_hdv
    · obtain ⟨_, hn20⟩ := Finset.mem_Icc.mp hn
      have hc := hroll0 n 1 (mem_platoonSet.mpr (Or.inl rfl))
      rw [vehicleSafeGap_def, headway_apply, Nat.sub_self, rhcPredPos_pv, hc.1, hc.2.1]
      dsimp only [pInit, vInit]
      rw [platoonEquilibriumPos_zero, platoonEquilibriumPos_one,
        (pvPred_table2_closedForm n hn20).2]
      have hn_le : (n : ℝ) ≤ 20 := by exact_mod_cast hn20
      have hsq : (n : ℝ) ^ 2 ≤ 400 := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
      simp only [ρ, safeGap_apply]
      linarith
    · have hs := h0_nom_safe n hn i hi
      have hv30 := (hroll0 n i hi).1
      rw [vehicleSafeGap_def, hv30] at hs ⊢
      exact (hρ_le i (mem_hdvSet.mpr hi_hdv)).trans hs
  have h0_feas := (mem_rhcFullFeasibleSet_iff.mp h0_full).1
  obtain ⟨_, h0_v_box, h0_safe⟩ := mem_rhcFeasibleSet_iff.mp h0_feas
  let mLast : Fin 20 := ⟨19, by omega⟩
  let UTest : Fin 20 → ℝ := Pi.single mLast (-1)
  have hupd : Function.update UTest mLast 0 = 0 := by
    ext j; dsimp only [UTest]; by_cases hj : j = mLast <;> simp [hj]
  have hUTest_feas : UTest ∈ rhcFeasibleSet 5 (1 / 10) 5 3 0 35 (-5) 3 ρ (platoonSet 5)
      pInit vInit γHat := by
    have hpre : ∀ n ≤ 19, ∀ j : ℕ,
        rhcPredPos (1 / 10) 5 0 (-5) pInit vInit γHat UTest j n =
            rhcPredPos (1 / 10) 5 0 (-5) pInit vInit γHat 0 j n ∧
          rhcPredVel (1 / 10) 5 0 (-5) pInit vInit γHat UTest j n =
            rhcPredVel (1 / 10) 5 0 (-5) pInit vInit γHat 0 j n := fun n hn j ↦
      rhcPred_congr_of_prefix (1 / 10) 5 0 (-5) pInit vInit γHat (U₁ := UTest) (U₂ := 0) (n := n)
        (fun m hm ↦ Pi.single_eq_of_ne (fun h ↦ (by omega : m.1 ≠ 19) (congr_arg Fin.val h)) (-1))
        j
    have hcav20_vel : rhcPredVel (1 / 10) 5 0 (-5) pInit vInit γHat UTest 1 20 = 299 / 10 := by
      rw [rhcPredVel_cav, zohRolloutVel_succ,
        ← rhcPredVel_cav (1 / 10) 5 0 (-5) pInit vInit γHat UTest 19,
        (hpre 19 le_rfl 1).2, (hroll0 19 1 (mem_platoonSet.mpr (Or.inl rfl))).1,
        zohControlAt_of_lt UTest (by omega : 19 < 20)]
      change zohNextVel (1 / 10) 30 (UTest mLast) = 299 / 10
      dsimp only [UTest]; rw [Pi.single_eq_same, zohNextVel_apply]; norm_num
    have hcav20_pos :
        rhcPredPos (1 / 10) 5 0 (-5) pInit vInit γHat UTest 1 20 = 51999 / 200 := by
      have hterm := rhcPredPos_cav_terminal_update_zero (by omega : 0 < 20) (1 / 10) 5 0 (-5)
        pInit vInit γHat UTest
      change rhcPredPos (1 / 10) 5 0 (-5) pInit vInit γHat UTest 1 20 =
        rhcPredPos (1 / 10) 5 0 (-5) pInit vInit γHat (Function.update UTest mLast 0) 1 20 +
          ((1 / 10 : ℝ) ^ 2 / 2) * UTest mLast at hterm
      rw [hterm, hupd, (hroll0 20 1 (mem_platoonSet.mpr (Or.inl rfl))).2.1]
      dsimp only [UTest, pInit]; rw [Pi.single_eq_same, platoonEquilibriumPos_one]; norm_num
    rw [mem_rhcFeasibleSet_iff]
    refine ⟨fun m ↦ by by_cases hm : m = mLast <;> norm_num [UTest, hm],
      fun n hn i hi ↦ ?_, fun n hn i hi ↦ ?_⟩
    · obtain ⟨_, hn20⟩ := Finset.mem_Icc.mp hn
      rcases lt_or_eq_of_le hn20 with hlt | rfl
      · rw [(hpre n (by omega) i).2]; exact h0_v_box n hn i hi
      · rcases mem_platoonSet.mp hi with rfl | ⟨hi2, _⟩
        · rw [hcav20_vel]; norm_num
        · have hhdv20 := (rhcPred_hdv_terminal_update_zero (by omega : 0 < 20) (1 / 10) 5 0 (-5)
            pInit vInit γHat UTest hi2).2
          change _ = rhcPredVel (1 / 10) 5 0 (-5) pInit vInit γHat
            (Function.update UTest mLast 0) i 20 at hhdv20
          rw [hhdv20, hupd]; exact h0_v_box 20 hn i hi
    · obtain ⟨_, hn20⟩ := Finset.mem_Icc.mp hn
      rcases lt_or_eq_of_le hn20 with hlt | rfl
      · have hs := h0_safe n hn i hi
        simp only [vehicleSafeGap_apply, headway_apply, (hpre n (by omega) i).1,
          (hpre n (by omega) i).2, (hpre n (by omega) (i - 1)).1]
        simpa only [vehicleSafeGap_apply, headway_apply] using hs
      · rcases mem_platoonSet.mp hi with rfl | ⟨hi2, hi5⟩
        · rw [vehicleSafeGap_apply, headway_apply, Nat.sub_self, rhcPredPos_pv, hcav20_pos,
            hcav20_vel]
          dsimp only [pInit, vInit]
          rw [platoonEquilibriumPos_zero, (pvPred_table2_closedForm 20 le_rfl).2]
          norm_num [ρ]
        · have hc := rhcPred_hdv_terminal_update_zero (by omega : 0 < 20) (1 / 10) 5 0 (-5)
            pInit vInit γHat UTest hi2
          change rhcPredPos _ _ _ _ _ _ _ _ _ _ = rhcPredPos _ _ _ _ _ _ _
              (Function.update UTest mLast 0) i 20 ∧
            rhcPredVel _ _ _ _ _ _ _ _ _ _ = rhcPredVel _ _ _ _ _ _ _
              (Function.update UTest mLast 0) i 20 at hc
          rw [hupd] at hc
          rcases eq_or_lt_of_le hi2 with rfl | hi3
          · rw [vehicleSafeGap_apply, headway_apply, show (2 : ℕ) - 1 = 1 by rfl, hcav20_pos,
              hc.1, hc.2, (hroll0 20 2 (mem_platoonSet.mpr (Or.inr ⟨le_rfl, by omega⟩))).1,
              (hroll0 20 2 (mem_platoonSet.mpr (Or.inr ⟨le_rfl, by omega⟩))).2.1]
            simp only [ρ, ρNom, platoonEquilibriumPos_add_two, safeGap_apply]
            norm_num
          · have hp := rhcPred_hdv_terminal_update_zero (by omega : 0 < 20) (1 / 10) 5 0 (-5)
              pInit vInit γHat UTest (by omega : 2 ≤ i - 1)
            change rhcPredPos _ _ _ _ _ _ _ _ _ _ = rhcPredPos _ _ _ _ _ _ _
                (Function.update UTest mLast 0) (i - 1) 20 ∧ _ at hp
            rw [hupd] at hp
            have hs := h0_safe 20 hn i hi
            simp only [vehicleSafeGap_apply, headway_apply, hc.1, hc.2, hp.1]
            simpa only [vehicleSafeGap_apply, headway_apply] using hs
  have hres20_pos : 0 < rhcTrackingResidual (H := 20) 5 (1 / 10) 5 3 0 (-5) ρ pInit vInit γHat
      0 20 := by
    have hgap : rhcLeaderFollowerGap (H := 20) 5 (1 / 10) 5 0 (-5) pInit vInit γHat 0 20 =
        rhcReferenceGap (H := 20) 5 (1 / 10) 5 3 0 (-5) ρNom pInit vInit γHat 0 20 := by
      have h0res := (rhcCost_zero_at_platoonEquilibrium (H := 20) (N := 5) 1 1 (1 / 10) 5 3 0
        (-5) 265 200 30 ρNom (vInit := vInit) (γHat := γHat) (fun _ _ ↦ rfl)
        (fun _ _ ↦ hsim_eq)).1 20
      rw [rhcTrackingResidual_def] at h0res; linarith
    rw [rhcTrackingResidual_def, hgap, rhcReferenceGap_def, rhcReferenceGap_def]
    have hhdv5 : hdvSet 5 = ({2, 3, 4, 5} : Finset ℕ) := by decide
    have hvel30 : ∀ i ∈ hdvSet 5,
        rhcPredVel (1 / 10) 5 0 (-5) pInit vInit γHat (0 : Fin 20 → ℝ) i 20 = 30 :=
      fun i hi ↦ (hroll0 20 i (hdvSet_subset_platoonSet 5 hi)).1
    have hsum_nom : ∑ i ∈ hdvSet 5,
        vehicleSafeGap ρNom 3
          (rhcPredVel (1 / 10) 5 0 (-5) pInit vInit γHat (0 : Fin 20 → ℝ)) i 20 =
        ∑ i ∈ hdvSet 5, (ρNom i * 30 + 3) :=
      Finset.sum_congr rfl fun i hi ↦ by rw [vehicleSafeGap_apply, hvel30 i hi]
    have hsum_het : ∑ i ∈ hdvSet 5,
        vehicleSafeGap ρ 3
          (rhcPredVel (1 / 10) 5 0 (-5) pInit vInit γHat (0 : Fin 20 → ℝ)) i 20 =
        ∑ i ∈ hdvSet 5, (ρ i * 30 + 3) :=
      Finset.sum_congr rfl fun i hi ↦ by rw [vehicleSafeGap_apply, hvel30 i hi]
    rw [hsum_nom, hsum_het, hhdv5]
    norm_num [ρ, ρNom]
  have hnot_min0 : ¬ IsMinOn (rhcCost 5 1 1 (1 / 10) 5 3 0 (-5) ρ pInit vInit γHat)
      (rhcFeasibleSet 5 (1 / 10) 5 3 0 35 (-5) 3 ρ (platoonSet 5) pInit vInit γHat)
      (0 : Fin 20 → ℝ) := by
    intro hmin0
    have hvi := (isMinOn_rhcCost_iff_variational_inequality (by norm_num) (by norm_num)
      (1 / 10) 5 3 0 (-5) ρ pInit vInit γHat
      (convex_rhcFeasibleSet 5 (1 / 10) 5 3 0 35 (-5) 3 ρ (platoonSet 5) pInit vInit γHat)
      h0_feas).mp hmin0 UTest hUTest_feas
    rw [rhcGradient_def, Matrix.mulVec_zero, zero_add, sub_zero] at hvi
    have hdot : rhcLinearTerm 5 1 (1 / 10) 5 3 0 (-5) ρ pInit vInit γHat ⬝ᵥ UTest =
        -(rhcLinearTerm 5 1 (1 / 10) 5 3 0 (-5) ρ pInit vInit γHat mLast) := by
      dsimp only [UTest]; rw [dotProduct_single, mul_neg_one]
    have hlast := rhcLinearTerm_last (by omega : 0 < 20) (by omega : 2 ≤ 5) 1 (1 / 10) 5 3 0
      (-5) ρ pInit vInit γHat
    change rhcLinearTerm 5 1 (1 / 10) 5 3 0 (-5) ρ pInit vInit γHat mLast = _ at hlast
    have hc : (1 : ℝ) * ((1 / 10) ^ 2 / 2) = 1 / 200 := by norm_num
    rw [hdot, hlast, hc] at hvi
    linarith
  refine ⟨ρ, pInit, vInit, by decide, by decide, rfl, ?_, ?_, ?_, ?_, ⟨0, h0_full⟩, ?_⟩
  · intro i hi j hj hij
    obtain ⟨_, _⟩ := (mem_platoonSet_iff_Icc (by omega)).mp hi
    obtain ⟨_, _⟩ := (mem_platoonSet_iff_Icc (by omega)).mp hj
    rcases (by omega : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5) with rfl | rfl | rfl | rfl | rfl <;>
      rcases (by omega : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5) with
        rfl | rfl | rfl | rfl | rfl <;> first | rfl | (exfalso; norm_num [ρ] at hij)
  · intro i hi
    obtain ⟨_, _⟩ := mem_hdvSet.mp hi
    rcases (by omega : i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5) with rfl | rfl | rfl | rfl <;>
      norm_num [ρ, Set.mem_Icc]
  · intro i _; exact ⟨rfl, by norm_num [vInit]⟩
  · intro p v i k
    exact onlineRlsCov_posDef one_pos 5 _ p v simInitCovMatrix_posDef k
  · dsimp only
    obtain ⟨hUStar_mem, hUStar_min, _⟩ := rhcOptimalControlSeq_spec
      (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (0 : ℝ) < 1) ⟨0, h0_feas⟩
    have hUStar_ne : rhcOptimalControlSeq (H := 20) 5 1 1 (1 / 10) 5 3 0 35 (-5) 3 ρ
        (platoonSet 5) pInit vInit γHat ≠ 0 := fun h0eq ↦ hnot_min0 (h0eq ▸ hUStar_min)
    have hlt_cost : rhcCost 5 1 1 (1 / 10) 5 3 0 (-5) ρ pInit vInit γHat
        (rhcOptimalControlSeq (H := 20) 5 1 1 (1 / 10) 5 3 0 35 (-5) 3 ρ (platoonSet 5)
          pInit vInit γHat) <
        rhcCost (H := 20) 5 1 1 (1 / 10) 5 3 0 (-5) ρ pInit vInit γHat 0 :=
      lt_of_le_of_ne (hUStar_min h0_feas) fun heq ↦ hnot_min0 fun U hU ↦
        heq.symm.trans_le (hUStar_min hU)
    refine ⟨hUStar_mem, hUStar_ne, hlt_cost, fun u₀ hu₀ hv0_next ↦ ?_⟩
    let u₁ := rhcOptimalFirstInput 20 5 1 1 (1 / 10) 5 3 0 35 (-5) 3 ρ (platoonSet 5)
      pInit vInit γHat
    let pStep : ℕ → ℕ → ℝ := fun j k ↦
      if k = 0 then pInit j
      else if j = 0 then zohNextPos (1 / 10) (pInit 0) (vInit 0) u₀
      else if j = 1 then zohNextPos (1 / 10) (pInit 1) (vInit 1) u₁
      else pInit j
    let vStep : ℕ → ℕ → ℝ := fun j k ↦
      if k = 0 then vInit j
      else if j = 0 then zohNextVel (1 / 10) (vInit 0) u₀
      else if j = 1 then zohNextVel (1 / 10) (vInit 1) u₁
      else vInit j
    have hsafe := closedLoop_step_ego_and_pv_safety (p := pStep) (v := vStep) (k := 0)
      (by omega : 0 < 20) (by norm_num : (0 : ℝ) < 1 / 10) (by norm_num : (0 : ℝ) ≤ 1)
      (by norm_num : (0 : ℝ) < 1) (mem_platoonSet.mpr (Or.inl rfl)) ⟨0, h0_feas⟩
      rfl rfl hu₀.1 rfl rfl hv0_next
    simpa only [pStep, vStep, vehicleSafeGap_def, headway_apply, Nat.sub_self, Nat.zero_add,
      ↓reduceIte, one_ne_zero] using hsafe

end Papers.arxiv_2205_10673
