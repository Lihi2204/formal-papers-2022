module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mouhamed Naby Ndiaye, El Houcine Bergou,
   Mounir Ghogho, Hajar El Hammouti, "Age-of-Updates Optimization for UAV-assisted Networks",
   arXiv:2209.05370, https://arxiv.org/abs/2209.05370. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_05370.ProblemFormulation
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Convex.Function

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv

/-!
# Convex Reformulation and Section IV Counterexamples

Formalization under standard Lean axioms of Section IV of Ndiaye, Bergou, Ghogho, and El Hammouti,
"Age-of-Updates Optimization for UAV-assisted Networks" (`arXiv:2209.05370`), covering objective
linearization and McCormick envelopes, the repaired exponential-logarithmic rate reformulation
with auxiliary slack variables (Lemma 2, Eqs. `(18)`–`(19)`), 1D and 2D convexity results, and
explicit counterexamples for non-convexity and reformulation discrepancies in Section IV.

## Main declarations

- `Papers.arxiv_2209_05370.linearizedAoUObjective`,
  `Papers.arxiv_2209_05370.IsMcCormickSlack`,
  `Papers.arxiv_2209_05370.mccormick_sInf_le_optimalExpectedAoU`: slack-variable linearization
  and McCormick envelope analysis.
- `Papers.arxiv_2209_05370.deviceRate_iff_exp_le`,
  `Papers.arxiv_2209_05370.deviceRateConstraint_iff_exp_le`,
  `Papers.arxiv_2209_05370.deviceRateConstraint_iff_exists_slack`,
  `Papers.arxiv_2209_05370.uavRateConstraint_iff_exp_le`,
  `Papers.arxiv_2209_05370.uavRateConstraint_iff_exists_slack`,
  `Papers.arxiv_2209_05370.convexOn_exp_div`,
  `Papers.arxiv_2209_05370.convexOn_rateReformulation`,
  `Papers.arxiv_2209_05370.strictConvexOn_inv_sq`,
  `Papers.arxiv_2209_05370.convexOn_inv_sq_sub`: repaired rate-constraint equivalences and
  true 1D/2D convexity results from Section IV / Lemma 2.
- `Papers.arxiv_2209_05370.inv_sq_dist_not_convexOn`,
  `Papers.arxiv_2209_05370.rate_eq_constraint_nonconvex`,
  `Papers.arxiv_2209_05370.collision_avoidance_nonconvex`,
  `Papers.arxiv_2209_05370.energy_constraint_nonconvex`,
  `Papers.arxiv_2209_05370.base_e_vs_base_2_rate_counterexample`: counterexamples showing the
  non-convexity and reformulation discrepancies in Section IV.

## Source correspondence

- Objective linearization (Section IV, slack `t_k = a_{i,u}[k-1] b_u[k]`):
  `linearizedAoUObjective`, `linearizedAoUObjective_eq`, `IsMcCormickSlack`,
  `uncoupled_slack_strictly_smaller_example`.
- Lemma 2 (`\label{prop1}`, equations `(18)`–`(19)`):
  `deviceRate_iff_exp_le`, `deviceRateConstraint_iff_exists_slack`,
  `uavRateConstraint_iff_exists_slack`, `convexOn_exp_div`, `convexOn_rateReformulation`,
  `strictConvexOn_inv_sq`.

## Formalization Notes

In `arXiv:2209.05370` (Section IV and Lemma 2), several discrepancies arise:
1. Replacing `a_{i,u}[k-1] * b_u[k]` by a slack `t_k ∈ [0, 1]` without coupling constraints
   allows strictly smaller (and even negative) objective values
   (`uncoupled_slack_strictly_smaller_example`).
2. Equation `(18)` uses base `e` instead of base `2` (missing `ln 2` in the exponent) and prints
   `P / σ⁻²` (`P * σ²`) instead of `P / σ²`, breaking equivalence with `(13)`
   (`base_e_vs_base_2_rate_counterexample`, `printed_noise_typo_too_weak_counterexample`,
   `printed_noise_typo_too_strong_counterexample`).
3. While `d ↦ 1 / d^2` is strictly convex on `(0, ∞)` (`strictConvexOn_inv_sq`), the 3D position
   map `w ↦ ‖q - w‖₂⁻²` in `(19)` is not convex (`inv_sq_dist_not_convexOn`), and equality
   constraint `(19)` does not define a convex set (`rate_eq_constraint_nonconvex`).
4. Both the collision-avoidance constraint `(16)` and the bilinear energy constraint `(15)` in
   `(b, w)` fail convexity (`collision_avoidance_nonconvex`, `feasible_set_not_convex_collision`,
   `energy_constraint_nonconvex`, `energyBudgetConstraint_not_convex`).
-/

@[expose] public section

namespace Papers.arxiv_2209_05370

private theorem sampleNetwork_eq :
    sampleNetwork =
      { K := 10, τ := 1, q := fun i => if i = 0 then !₂[10, 20, 0] else !₂[80, 70, 0],
        qBS := !₂[50, 50, 0], ricianFactor := 3,
        losDeviceUav := fun i u _ => if i.val = u.val then 1 else Complex.I,
        losUavBs := fun u _ => if u = 0 then 1 else -1, β₀ := 1 / 1000, σSq := 1 / 1000000,
        pDevice := fun _ _ => 1 / 10, pUav := fun _ _ => 1, bwDeviceUav := fun _ _ _ => 1,
        bwUavBs := fun _ _ => 2, pFly := fun _ => 100, pHover := fun _ => 80, speed := 15,
        rBarI := 1, rBarU := 1, eMax := fun _ => 500, dMin := 15, xMin := fun _ => 0,
        xMax := fun _ => 100, yMin := fun _ => 0, yMax := fun _ => 100, zMin := fun _ => 10,
        zMax := fun _ => 100 } := rfl

private theorem feasibleSample_stationary_isFeasible (w₀ w₁ : EuclideanSpace ℝ (Fin 3))
    (hdist : ∀ i u : Fin 2,
      deviceUavDist feasibleSampleNetwork (fun v _ => if v = 0 then w₀ else w₁) i u 1 ^ 2 ≤ 8025)
    (hbs : ∀ u : Fin 2,
      uavBsDist feasibleSampleNetwork (fun v _ => if v = 0 then w₀ else w₁) u 1 ^ 2 ≤ 2250)
    (hcoll : (15 : ℝ) ^ 2 ≤ dist w₀ w₁ ^ 2)
    (hbox₀ : (0 ≤ w₀ 0 ∧ w₀ 0 ≤ 100) ∧ (0 ≤ w₀ 1 ∧ w₀ 1 ≤ 100) ∧ (10 ≤ w₀ 2 ∧ w₀ 2 ≤ 100))
    (hbox₁ : (0 ≤ w₁ 0 ∧ w₁ 0 ≤ 100) ∧ (0 ≤ w₁ 1 ∧ w₁ 1 ≤ 100) ∧ (10 ≤ w₁ 2 ∧ w₁ 2 ≤ 100)) :
    IsFeasibleSchedule feasibleSampleNetwork
      (fun i u k => deviceUavChannel feasibleSampleNetwork 0 i u k)
      (fun u k => uavBsChannel feasibleSampleNetwork 0 u k)
      ⟨fun _ _ _ => 1 / 3, fun _ _ => 1 / 2, fun v _ => if v = 0 then w₀ else w₁⟩ := by
  let w : Fin 2 → ℕ → EuclideanSpace ℝ (Fin 3) := fun v _ => if v = 0 then w₀ else w₁
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i u k _
    have hchan : ‖deviceUavChannel feasibleSampleNetwork 0 i u k‖ ^ 2 = 3 / 4 := by
      rw [deviceUavChannel_normSq_of_nlos_zero feasibleSampleNetwork_isWellPosed rfl i u k]
      norm_num [feasibleSampleNetwork, sampleNetwork_eq]
    have hdist_pos : 0 < deviceUavDist feasibleSampleNetwork w i u k :=
      deviceUavDist_pos_of_min_altitude feasibleSampleNetwork_isWellPosed (by
        fin_cases u
        · simpa [w, feasibleSampleNetwork, sampleNetwork_eq] using hbox₀.2.2.1
        · simpa [w, feasibleSampleNetwork, sampleNetwork_eq] using hbox₁.2.2.1)
    have hsnr_ge : (7 : ℝ) ≤ deviceUavSnr feasibleSampleNetwork w
        (deviceUavChannel feasibleSampleNetwork 0 i u k) i u k := by
      rw [deviceUavSnr_eq_div_sq, hchan,
        show feasibleSampleNetwork.pDevice i k * (3 / 4 : ℝ) * feasibleSampleNetwork.β₀ = 3 / 40000
          by norm_num [feasibleSampleNetwork, sampleNetwork_eq],
        show feasibleSampleNetwork.σSq = 1 / 10000000000 by norm_num [feasibleSampleNetwork],
        le_div_iff₀ (mul_pos (by norm_num) (sq_pos_of_pos hdist_pos))]
      nlinarith [show deviceUavDist feasibleSampleNetwork w i u k ^ 2 ≤ 8025 by
        simpa [deviceUavDist_def, w] using hdist i u]
    have hlog_ge : (3 : ℝ) ≤ Real.logb 2 (1 + deviceUavSnr feasibleSampleNetwork w
        (deviceUavChannel feasibleSampleNetwork 0 i u k) i u k) := by
      rw [Real.le_logb_iff_rpow_le one_lt_two (by linarith)]; norm_num; linarith
    rw [show feasibleSampleNetwork.rBarI = 1 by norm_num [feasibleSampleNetwork, sampleNetwork_eq],
      deviceUavRate_def,
      show feasibleSampleNetwork.bwDeviceUav i u k = 1 by
        norm_num [feasibleSampleNetwork, sampleNetwork_eq], one_mul]
    change 1 ≤ (1 / 3 : ℝ) * Real.logb 2 _; linarith
  · intro u k _
    have hchan : ‖uavBsChannel feasibleSampleNetwork 0 u k‖ ^ 2 = 3 / 4 := by
      rw [uavBsChannel_normSq_of_nlos_zero feasibleSampleNetwork_isWellPosed rfl u k]
      norm_num [feasibleSampleNetwork, sampleNetwork_eq]
    have hdist_pos : 0 < uavBsDist feasibleSampleNetwork w u k := by
      apply uavBsDist_pos_of_altitude_lt
      fin_cases u
      · simpa [w, feasibleSampleNetwork, sampleNetwork_eq] using
          lt_of_lt_of_le (by norm_num : (0 : ℝ) < 10) hbox₀.2.2.1
      · simpa [w, feasibleSampleNetwork, sampleNetwork_eq] using
          lt_of_lt_of_le (by norm_num : (0 : ℝ) < 10) hbox₁.2.2.1
    have hsnr_ge : (1 : ℝ) ≤ uavBsSnr feasibleSampleNetwork w
        (uavBsChannel feasibleSampleNetwork 0 u k) u k := by
      rw [uavBsSnr_eq_div_sq, hchan,
        show feasibleSampleNetwork.pUav u k * (3 / 4 : ℝ) * feasibleSampleNetwork.β₀ = 3 / 4000
          by norm_num [feasibleSampleNetwork, sampleNetwork_eq],
        show feasibleSampleNetwork.σSq = 1 / 10000000000 by norm_num [feasibleSampleNetwork],
        le_div_iff₀ (mul_pos (by norm_num) (sq_pos_of_pos hdist_pos))]
      nlinarith [show uavBsDist feasibleSampleNetwork w u k ^ 2 ≤ 2250 by
        simpa [uavBsDist_def, w] using hbs u]
    have hlog_ge : (1 : ℝ) ≤ Real.logb 2 (1 + uavBsSnr feasibleSampleNetwork w
        (uavBsChannel feasibleSampleNetwork 0 u k) u k) := by
      rw [Real.le_logb_iff_rpow_le one_lt_two (by linarith)]; norm_num; linarith
    rw [show feasibleSampleNetwork.rBarU = 1 by norm_num [feasibleSampleNetwork, sampleNetwork_eq],
      uavBsRate_def, show feasibleSampleNetwork.bwUavBs u k = 2 by
        norm_num [feasibleSampleNetwork, sampleNetwork_eq]]
    change 1 ≤ (1 / 2 : ℝ) * (2 * Real.logb 2 _); linarith
  · intro u k _; dsimp only; rw [uavEnergy_def, flightTime_def, dist_self, mul_zero]
    norm_num [feasibleSampleNetwork, sampleNetwork_eq]
  · intro u v huv k _
    rw [show feasibleSampleNetwork.dMin = 15 by norm_num [feasibleSampleNetwork, sampleNetwork_eq]]
    refine le_of_sq_le_sq ?_ dist_nonneg
    fin_cases u <;> fin_cases v
    · exact absurd rfl huv
    · simpa [w] using hcoll
    · simpa [w, dist_comm] using hcoll
    · exact absurd rfl huv
  · refine ⟨fun _ _ _ => by simp; norm_num, fun _ _ _ _ => by norm_num, fun _ _ _ => by norm_num⟩
  · intro u k _
    fin_cases u
    · simpa [w, feasibleSampleNetwork, sampleNetwork_eq] using hbox₀
    · simpa [w, feasibleSampleNetwork, sampleNetwork_eq] using hbox₁

section ObjectiveReformulation

/-- Linearized AoU objective obtained by replacing each bilinear product `a_{i,u}[k-1] * b_u[k]`
with an auxiliary variable `t_{i,u}[k]`. -/
noncomputable def linearizedAoUObjective {I U : Type*} [Fintype I] [Fintype U]
    (net : UavNetwork I U) (T : I → U → ℕ → ℝ) (sched : Schedule I U)
    (t : I → U → ℕ → ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 net.K, ∑ u : U, ∑ i : I,
    (T i u (k - 1) * sched.a i u (k - 1) + (1 - sched.b u k) - T i u (k - 1) * t i u k)

/-- Unfolding lemma for `linearizedAoUObjective`. -/
theorem linearizedAoUObjective_def {I U : Type*} [Fintype I] [Fintype U]
    (net : UavNetwork I U) (T : I → U → ℕ → ℝ) (sched : Schedule I U) (t : I → U → ℕ → ℝ) :
    linearizedAoUObjective net T sched t = ∑ k ∈ Finset.Icc 1 net.K, ∑ u : U, ∑ i : I,
      (T i u (k - 1) * sched.a i u (k - 1) + (1 - sched.b u k) - T i u (k - 1) * t i u k) := rfl

/-- Exact equality between `linearizedAoUObjective` and `expectedAoUObjective` whenever the
auxiliary variable `t` equals `a_{i,u}[k-1] * b_u[k]` across the active horizon. -/
theorem linearizedAoUObjective_eq {I U : Type*} [Fintype I] [Fintype U]
    (net : UavNetwork I U) (T : I → U → ℕ → ℝ) (sched : Schedule I U) (t : I → U → ℕ → ℝ)
    (ht : ∀ i u, ∀ k ∈ Finset.Icc 1 net.K, t i u k = sched.a i u (k - 1) * sched.b u k) :
    linearizedAoUObjective net T sched t = expectedAoUObjective net T sched := by
  rw [linearizedAoUObjective_def, expectedAoUObjective_def]
  exact Finset.sum_congr rfl fun k hk => Finset.sum_congr rfl fun u _ =>
    Finset.sum_congr rfl fun i _ => by rw [ht i u k hk]; ring

/-- McCormick envelope constraints on `t_{i,u}[k]` relaxing `t_{i,u}[k] = a_{i,u}[k-1] * b_u[k]`
over `[0, 1] × [0, 1]`. -/
def IsMcCormickSlack {I U : Type*} (net : UavNetwork I U) (sched : Schedule I U)
    (t : I → U → ℕ → ℝ) : Prop :=
  ∀ i u, ∀ k ∈ Finset.Icc 1 net.K,
    0 ≤ t i u k ∧ t i u k ≤ sched.a i u (k - 1) ∧ t i u k ≤ sched.b u k ∧
      sched.a i u (k - 1) + sched.b u k - 1 ≤ t i u k

/-- Unfolding lemma for `IsMcCormickSlack`. -/
theorem isMcCormickSlack_def {I U : Type*} (net : UavNetwork I U) (sched : Schedule I U)
    (t : I → U → ℕ → ℝ) :
    IsMcCormickSlack net sched t ↔ ∀ i u, ∀ k ∈ Finset.Icc 1 net.K,
      0 ≤ t i u k ∧ t i u k ≤ sched.a i u (k - 1) ∧ t i u k ≤ sched.b u k ∧
        sched.a i u (k - 1) + sched.b u k - 1 ≤ t i u k := Iff.rfl

/-- Under `AssocProbConstraint`, the exact product `t i u k := a i u (k - 1) * b u k` satisfies all
four McCormick inequalities. -/
theorem isMcCormickSlack_prod {I U : Type*} [Fintype U] {net : UavNetwork I U}
    {sched : Schedule I U} (hassoc : AssocProbConstraint net sched) :
    IsMcCormickSlack net sched (fun i u k => sched.a i u (k - 1) * sched.b u k) := by
  intro i u k hk
  have hk_le : k ≤ net.K := (Finset.mem_Icc.mp hk).2
  obtain ⟨ha0, ha1⟩ := hassoc.2.1 i u (k - 1) ((Nat.sub_le k 1).trans hk_le)
  obtain ⟨hb0, hb1⟩ := hassoc.2.2 u k hk_le
  refine ⟨mul_nonneg ha0 hb0, mul_le_of_le_one_right ha0 hb1, mul_le_of_le_one_left hb0 ha1, ?_⟩
  nlinarith [mul_nonneg (sub_nonneg.mpr ha1) (sub_nonneg.mpr hb1)]

/-- Under McCormick slack bounds (`t ≤ a`), `linearizedAoUObjective` remains nonnegative whenever
`0 ≤ T` and `b ≤ 1`. -/
theorem linearizedAoUObjective_nonneg_of_mccormick {I U : Type*} [Fintype I] [Fintype U]
    {net : UavNetwork I U} {T : I → U → ℕ → ℝ} {sched : Schedule I U} {t : I → U → ℕ → ℝ}
    (hT : ∀ i u, ∀ k ∈ Finset.Icc 1 net.K, 0 ≤ T i u (k - 1))
    (hb : ∀ u, ∀ k ≤ net.K, sched.b u k ≤ 1) (hmc : IsMcCormickSlack net sched t) :
    0 ≤ linearizedAoUObjective net T sched t := by
  rw [linearizedAoUObjective_def]
  refine Finset.sum_nonneg fun k hk => Finset.sum_nonneg fun u _ =>
    Finset.sum_nonneg fun i _ => ?_
  have hTa := mul_nonneg (hT i u k hk) (sub_nonneg.mpr (hmc i u k hk).2.1)
  have hb1 := sub_nonneg.mpr (hb u k (Finset.mem_Icc.mp hk).2)
  linarith

/-- Whenever `a_{i,u}[k-1] * b_u[k] ≤ t_{i,u}[k]` and `0 ≤ T`, the linearized objective is at
most `expectedAoUObjective`. -/
theorem linearizedAoUObjective_le_of_mul_le {I U : Type*} [Fintype I] [Fintype U]
    {net : UavNetwork I U} {T : I → U → ℕ → ℝ} {sched : Schedule I U} {t : I → U → ℕ → ℝ}
    (hT : ∀ i u, ∀ k ∈ Finset.Icc 1 net.K, 0 ≤ T i u (k - 1))
    (hle : ∀ i u, ∀ k ∈ Finset.Icc 1 net.K, sched.a i u (k - 1) * sched.b u k ≤ t i u k) :
    linearizedAoUObjective net T sched t ≤ expectedAoUObjective net T sched := by
  rw [linearizedAoUObjective_def, expectedAoUObjective_def]
  exact Finset.sum_le_sum fun k hk => Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun i _ =>
    by linarith [mul_le_mul_of_nonneg_left (hle i u k hk) (hT i u k hk)]

/-- Under `AssocProbConstraint`, `min (a_{i,u}[k-1]) (b_u[k])` satisfies `IsMcCormickSlack` and
yields a pointwise lower bound on `expectedAoUObjective` when `0 ≤ T`. -/
theorem linearizedAoUObjective_min_le_expected {I U : Type*} [Fintype I] [Fintype U]
    {net : UavNetwork I U} {T : I → U → ℕ → ℝ} {sched : Schedule I U}
    (hT : ∀ i u, ∀ k ∈ Finset.Icc 1 net.K, 0 ≤ T i u (k - 1))
    (hassoc : AssocProbConstraint net sched) :
    IsMcCormickSlack net sched (fun i u k => min (sched.a i u (k - 1)) (sched.b u k)) ∧
      linearizedAoUObjective net T sched (fun i u k => min (sched.a i u (k - 1)) (sched.b u k)) ≤
        expectedAoUObjective net T sched := by
  refine ⟨fun i u k hk => ?_, linearizedAoUObjective_le_of_mul_le hT fun i u k hk => ?_⟩
  · have hk_le : k ≤ net.K := (Finset.mem_Icc.mp hk).2
    obtain ⟨ha0, ha1⟩ := hassoc.2.1 i u (k - 1) ((Nat.sub_le k 1).trans hk_le)
    obtain ⟨hb0, hb1⟩ := hassoc.2.2 u k hk_le
    exact ⟨le_min ha0 hb0, min_le_left _ _, min_le_right _ _, le_min (by linarith) (by linarith)⟩
  · have hk_le : k ≤ net.K := (Finset.mem_Icc.mp hk).2
    obtain ⟨ha0, ha1⟩ := hassoc.2.1 i u (k - 1) ((Nat.sub_le k 1).trans hk_le)
    obtain ⟨hb0, hb1⟩ := hassoc.2.2 u k hk_le
    exact le_min (mul_le_of_le_one_right ha0 hb1) (mul_le_of_le_one_left hb0 ha1)

/-- The infimum of `linearizedAoUObjective` over feasible schedules paired with McCormick slacks
is a lower bound for `optimalExpectedAoU` whenever `0 ≤ T`. -/
theorem mccormick_sInf_le_optimalExpectedAoU {I U : Type*} [Fintype I] [Fintype U]
    (net : UavNetwork I U) (ΔD : I → U → ℕ → ℂ) (ΔU : U → ℕ → ℂ)
    {T : I → U → ℕ → ℝ} (hT : ∀ i u k, 0 ≤ T i u k) :
    sInf {v : ℝ | ∃ sched t, IsFeasibleSchedule net ΔD ΔU sched ∧
        IsMcCormickSlack net sched t ∧ v = linearizedAoUObjective net T sched t} ≤
      optimalExpectedAoU net ΔD ΔU T := by
  have hbdd : BddBelow {v : ℝ | ∃ sched t, IsFeasibleSchedule net ΔD ΔU sched ∧
      IsMcCormickSlack net sched t ∧ v = linearizedAoUObjective net T sched t} :=
    ⟨0, fun _ ⟨_, _, hfeas, hmc, hEq⟩ => hEq ▸ linearizedAoUObjective_nonneg_of_mccormick
      (fun i u k _ => hT i u (k - 1)) (fun u k hk => (hfeas.assocProb.2.2 u k hk).2) hmc⟩
  by_cases hne : (expectedAoUObjective net T ''
      {sched | IsFeasibleSchedule net ΔD ΔU sched}).Nonempty
  · rw [optimalExpectedAoU_def]
    refine le_csInf hne fun _ ⟨sched, hfeas, hEq⟩ => hEq ▸ csInf_le hbdd
      ⟨sched, (fun i u k => sched.a i u (k - 1) * sched.b u k), hfeas,
        isMcCormickSlack_prod hfeas.assocProb,
        (linearizedAoUObjective_eq net T sched _ (fun _ _ _ _ => rfl)).symm⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    have hmc_empty : {v : ℝ | ∃ sched t, IsFeasibleSchedule net ΔD ΔU sched ∧
        IsMcCormickSlack net sched t ∧ v = linearizedAoUObjective net T sched t} = ∅ := by
      ext v; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      intro sched _ hfeas _ _
      have hmem : expectedAoUObjective net T sched ∈ (∅ : Set ℝ) :=
        hne ▸ Set.mem_image_of_mem _ hfeas
      exact hmem
    rw [optimalExpectedAoU_def, hne, hmc_empty, Real.sInf_empty]

/-- Omitting the coupling equality `t = a * b` and requiring only `t ∈ [0, 1]` yields a strictly
smaller (and here negative) objective value on `feasibleSampleSchedule` with unit age weights. -/
theorem uncoupled_slack_strictly_smaller_example :
    let T : Fin 2 → Fin 2 → ℕ → ℝ := fun _ _ _ => 1
    let t : Fin 2 → Fin 2 → ℕ → ℝ := fun _ _ _ => 1
    (∀ i u k, 0 ≤ t i u k ∧ t i u k ≤ 1) ∧
      linearizedAoUObjective feasibleSampleNetwork T feasibleSampleSchedule t < 0 ∧
      linearizedAoUObjective feasibleSampleNetwork T feasibleSampleSchedule t <
        expectedAoUObjective feasibleSampleNetwork T feasibleSampleSchedule := by
  dsimp
  refine ⟨fun _ _ _ => ⟨zero_le_one, le_rfl⟩, ?_, ?_⟩ <;>
    · simp [linearizedAoUObjective, expectedAoUObjective, feasibleSampleNetwork, sampleNetwork_eq,
        feasibleSampleSchedule]; norm_num

/-- Even with all four McCormick inequalities enforced, the relaxation is not exact on
`feasibleSampleSchedule`: taking `t = min a b = 1/3` gives strictly smaller objective (`20 < 80/3`),
while taking `t = 0` gives strictly larger objective (`100/3 > 80/3`). -/
theorem mccormick_not_exact_examples :
    let T : Fin 2 → Fin 2 → ℕ → ℝ := fun _ _ _ => 1
    let tLo : Fin 2 → Fin 2 → ℕ → ℝ := fun _ _ _ => 0
    let tHi : Fin 2 → Fin 2 → ℕ → ℝ := fun _ _ _ => 1 / 3
    IsMcCormickSlack feasibleSampleNetwork feasibleSampleSchedule tHi ∧
      linearizedAoUObjective feasibleSampleNetwork T feasibleSampleSchedule tHi <
        expectedAoUObjective feasibleSampleNetwork T feasibleSampleSchedule ∧
      IsMcCormickSlack feasibleSampleNetwork feasibleSampleSchedule tLo ∧
      expectedAoUObjective feasibleSampleNetwork T feasibleSampleSchedule <
        linearizedAoUObjective feasibleSampleNetwork T feasibleSampleSchedule tLo := by
  dsimp
  refine ⟨fun _ _ _ _ => by simp [feasibleSampleSchedule]; norm_num, ?_,
    fun _ _ _ _ => by simp [feasibleSampleSchedule]; norm_num, ?_⟩
  · simp [linearizedAoUObjective, expectedAoUObjective, feasibleSampleNetwork, sampleNetwork_eq,
      feasibleSampleSchedule]; norm_num
  · simp [linearizedAoUObjective, expectedAoUObjective, feasibleSampleNetwork, sampleNetwork_eq,
      feasibleSampleSchedule]

end ObjectiveReformulation

section RateReformulation

/-- Exact exponential reformulation of the base-2 Shannon rate constraint when `0 < a`, `0 < Λ`,
`0 < C`, and `0 < d`, restoring the missing factor `Real.log 2` in the exponent. -/
theorem deviceRate_iff_exp_le {a Λ R C d : ℝ}
    (ha : 0 < a) (hΛ : 0 < Λ) (hC : 0 < C) (hd : 0 < d) :
    R ≤ a * (Λ * Real.logb 2 (1 + C / d ^ 2)) ↔
      (Real.exp (R * Real.log 2 / (a * Λ)) - 1) / C - (d ^ 2)⁻¹ ≤ 0 := by
  have haΛ : 0 < a * Λ := mul_pos ha hΛ
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hpos_arg : 0 < 1 + C / d ^ 2 := add_pos one_pos (div_pos hC (sq_pos_of_pos hd))
  rw [← mul_assoc, ← div_le_iff₀' haΛ, Real.logb, le_div_iff₀ hlog2, div_mul_eq_mul_div]
  have hexp : R * Real.log 2 / (a * Λ) ≤ Real.log (1 + C / d ^ 2) ↔
      Real.exp (R * Real.log 2 / (a * Λ)) ≤ 1 + C / d ^ 2 := by
    rw [← Real.exp_le_exp, Real.exp_log hpos_arg]
  rw [hexp, sub_nonpos, div_le_iff₀ hC, sub_le_iff_le_add', inv_mul_eq_div]

/-- Exact exponential reformulation of `DeviceRateConstraint` in terms of `deviceUavRate` on a
well-posed network when association probabilities, channel realizations, and distances are nonzero.
-/
theorem deviceRateConstraint_iff_exp_le {I U : Type*} {net : UavNetwork I U}
    (hnet : net.IsWellPosed) (ΔD : I → U → ℕ → ℂ) (sched : Schedule I U)
    (ha : ∀ i u, ∀ k ∈ Finset.Icc 1 net.K, 0 < sched.a i u k)
    (hΔ : ∀ i u, ∀ k ∈ Finset.Icc 1 net.K, ΔD i u k ≠ 0)
    (hd : ∀ i u, ∀ k ∈ Finset.Icc 1 net.K, 0 < deviceUavDist net sched.w i u k) :
    DeviceRateConstraint net ΔD sched ↔
      ∀ i u, ∀ k ∈ Finset.Icc 1 net.K,
        (Real.exp (net.rBarI * Real.log 2 / (sched.a i u k * net.bwDeviceUav i u k)) - 1) /
          (net.pDevice i k * ‖ΔD i u k‖ ^ 2 * net.β₀ / net.σSq) -
          (deviceUavDist net sched.w i u k ^ 2)⁻¹ ≤ 0 := by
  refine forall₂_congr fun i u => forall₂_congr fun k hk => ?_
  have hC : 0 < net.pDevice i k * ‖ΔD i u k‖ ^ 2 * net.β₀ / net.σSq := div_pos (mul_pos
    (mul_pos (hnet.pDevice_pos i k) (sq_pos_of_pos (norm_pos_iff.mpr (hΔ i u k hk))))
    hnet.β₀_pos) hnet.σSq_pos
  rw [deviceUavRate_def, deviceUavSnr_eq_div_sq, ← div_div]
  exact deviceRate_iff_exp_le (ha i u k hk) (hnet.bwDeviceUav_pos i u k) hC (hd i u k hk)

/-- Two-equation slack-variable reformulation of `DeviceRateConstraint` on a well-posed network
with ground IoT devices (`q i 2 = 0`), decoupling the exponential rate inequality from the
inverse squared distance equality via an auxiliary slack `t₁`. -/
theorem deviceRateConstraint_iff_exists_slack {I U : Type*} {net : UavNetwork I U}
    (hnet : net.IsWellPosed) (ΔD : I → U → ℕ → ℂ) (sched : Schedule I U)
    (ha : ∀ i u, ∀ k ∈ Finset.Icc 1 net.K, 0 < sched.a i u k)
    (hΔ : ∀ i u, ∀ k ∈ Finset.Icc 1 net.K, ΔD i u k ≠ 0)
    (hd : ∀ i u, ∀ k ∈ Finset.Icc 1 net.K, 0 < deviceUavDist net sched.w i u k) :
    DeviceRateConstraint net ΔD sched ↔
      ∃ t₁ : I → U → ℕ → ℝ, ∀ i u, ∀ k ∈ Finset.Icc 1 net.K,
        (Real.exp (net.rBarI * Real.log 2 / (sched.a i u k * net.bwDeviceUav i u k)) - 1) /
          (net.pDevice i k * ‖ΔD i u k‖ ^ 2 * net.β₀ / net.σSq) - t₁ i u k ≤ 0 ∧
        ((sched.w u k 0 - net.q i 0) ^ 2 + (sched.w u k 1 - net.q i 1) ^ 2 +
          (sched.w u k 2) ^ 2)⁻¹ - t₁ i u k = 0 := by
  rw [deviceRateConstraint_iff_exp_le hnet ΔD sched ha hΔ hd]
  constructor
  · intro h
    refine ⟨fun i u k => ((sched.w u k 0 - net.q i 0) ^ 2 + (sched.w u k 1 - net.q i 1) ^ 2 +
      (sched.w u k 2) ^ 2)⁻¹, fun i u k hk => ⟨?_, sub_self _⟩⟩
    have hdist := deviceUavDist_sq_eq_of_ground net sched.w (hnet.ground_iot i) u k
    simpa only [← hdist] using h i u k hk
  · rintro ⟨t₁, ht₁⟩ i u k hk
    obtain ⟨hle, heq⟩ := ht₁ i u k hk
    have hdist := deviceUavDist_sq_eq_of_ground net sched.w (hnet.ground_iot i) u k
    have ht_eq : t₁ i u k = (deviceUavDist net sched.w i u k ^ 2)⁻¹ := by
      rw [hdist]; linarith
    simpa only [ht_eq] using hle

/-- Exact exponential reformulation of `UavRateConstraint` in terms of `uavBsRate` on a well-posed
network when UAV association probabilities, channel realizations, and BS distances are nonzero. -/
theorem uavRateConstraint_iff_exp_le {I U : Type*} {net : UavNetwork I U}
    (hnet : net.IsWellPosed) (ΔU : U → ℕ → ℂ) (sched : Schedule I U)
    (hb : ∀ u, ∀ k ∈ Finset.Icc 1 net.K, 0 < sched.b u k)
    (hΔ : ∀ u, ∀ k ∈ Finset.Icc 1 net.K, ΔU u k ≠ 0)
    (hd : ∀ u, ∀ k ∈ Finset.Icc 1 net.K, 0 < uavBsDist net sched.w u k) :
    UavRateConstraint net ΔU sched ↔
      ∀ u, ∀ k ∈ Finset.Icc 1 net.K,
        (Real.exp (net.rBarU * Real.log 2 / (sched.b u k * net.bwUavBs u k)) - 1) /
          (net.pUav u k * ‖ΔU u k‖ ^ 2 * net.β₀ / net.σSq) -
          (uavBsDist net sched.w u k ^ 2)⁻¹ ≤ 0 := by
  refine forall_congr' fun u => forall₂_congr fun k hk => ?_
  have hC : 0 < net.pUav u k * ‖ΔU u k‖ ^ 2 * net.β₀ / net.σSq := div_pos (mul_pos
    (mul_pos (hnet.pUav_pos u k) (sq_pos_of_pos (norm_pos_iff.mpr (hΔ u k hk))))
    hnet.β₀_pos) hnet.σSq_pos
  rw [uavBsRate_def, uavBsSnr_eq_div_sq, ← div_div]
  exact deviceRate_iff_exp_le (hb u k hk) (hnet.bwUavBs_pos u k) hC (hd u k hk)

/-- Two-equation slack-variable reformulation of `UavRateConstraint` on a well-posed network,
decoupling the exponential rate inequality from the inverse squared UAV-to-BS distance equality
via an auxiliary slack `t₂`. -/
theorem uavRateConstraint_iff_exists_slack {I U : Type*} {net : UavNetwork I U}
    (hnet : net.IsWellPosed) (ΔU : U → ℕ → ℂ) (sched : Schedule I U)
    (hb : ∀ u, ∀ k ∈ Finset.Icc 1 net.K, 0 < sched.b u k)
    (hΔ : ∀ u, ∀ k ∈ Finset.Icc 1 net.K, ΔU u k ≠ 0)
    (hd : ∀ u, ∀ k ∈ Finset.Icc 1 net.K, 0 < uavBsDist net sched.w u k) :
    UavRateConstraint net ΔU sched ↔
      ∃ t₂ : U → ℕ → ℝ, ∀ u, ∀ k ∈ Finset.Icc 1 net.K,
        (Real.exp (net.rBarU * Real.log 2 / (sched.b u k * net.bwUavBs u k)) - 1) /
          (net.pUav u k * ‖ΔU u k‖ ^ 2 * net.β₀ / net.σSq) - t₂ u k ≤ 0 ∧
        ((sched.w u k 0 - net.qBS 0) ^ 2 + (sched.w u k 1 - net.qBS 1) ^ 2 +
          (sched.w u k 2 - net.qBS 2) ^ 2)⁻¹ - t₂ u k = 0 := by
  rw [uavRateConstraint_iff_exp_le hnet ΔU sched hb hΔ hd]
  constructor
  · intro h
    refine ⟨fun u k => ((sched.w u k 0 - net.qBS 0) ^ 2 + (sched.w u k 1 - net.qBS 1) ^ 2 +
      (sched.w u k 2 - net.qBS 2) ^ 2)⁻¹, fun u k hk => ⟨?_, sub_self _⟩⟩
    have hdist := uavBsDist_sq_eq_coords net sched.w u k
    simpa only [← hdist] using h u k hk
  · rintro ⟨t₂, ht₂⟩ u k hk
    obtain ⟨hle, heq⟩ := ht₂ u k hk
    have hdist := uavBsDist_sq_eq_coords net sched.w u k
    have ht_eq : t₂ u k = (uavBsDist net sched.w u k ^ 2)⁻¹ := by
      rw [hdist]; linarith
    simpa only [ht_eq] using hle

/-- For any `0 ≤ c`, the scalar function `x ↦ Real.exp (c / x)` is convex on `(0, ∞)`. -/
theorem convexOn_exp_div {c : ℝ} (hc : 0 ≤ c) :
    ConvexOn ℝ (Set.Ioi 0) (fun x : ℝ => Real.exp (c / x)) := by
  refine ⟨convex_Ioi 0, fun x hx y hy a b ha hb hab => ?_⟩
  have hle : (a • x + b • y)⁻¹ ≤ a * x⁻¹ + b * y⁻¹ := by
    simpa [zpow_neg_one, smul_eq_mul] using
      (strictConvexOn_zpow (m := -1) (by decide) (by decide)).convexOn.2 hx hy ha hb hab
  have hmul : c * (a • x + b • y)⁻¹ ≤ a * (c / x) + b * (c / y) := by
    calc c * (a • x + b • y)⁻¹ ≤ c * (a * x⁻¹ + b * y⁻¹) := mul_le_mul_of_nonneg_left hle hc
      _ = a * (c / x) + b * (c / y) := by simp only [div_eq_mul_inv]; ring
  calc Real.exp (c / (a • x + b • y)) = Real.exp (c * (a • x + b • y)⁻¹) := by rw [div_eq_mul_inv]
    _ ≤ Real.exp (a * (c / x) + b * (c / y)) := Real.exp_le_exp.mpr hmul
    _ ≤ a • Real.exp (c / x) + b • Real.exp (c / y) := by
      simpa [smul_eq_mul] using convexOn_exp.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab

/-- For `0 ≤ c` and `0 < K`, the 2D function `(a, t₁) ↦ (exp (c / a) - 1) / K - t₁` is jointly
convex on `(0, ∞) × ℝ`. -/
theorem convexOn_rateReformulation {c K : ℝ} (hc : 0 ≤ c) (hK : 0 < K) :
    ConvexOn ℝ (Set.Ioi 0 ×ˢ Set.univ)
      (fun p : ℝ × ℝ => (Real.exp (c / p.1) - 1) / K - p.2) := by
  refine ⟨(convex_Ioi (0 : ℝ)).prod convex_univ, fun p hp q hq a b ha hb hab => ?_⟩
  have hexp := (convexOn_exp_div hc).2 hp.1 hq.1 ha hb hab
  simp only [Prod.smul_fst, Prod.fst_add, Prod.smul_snd, Prod.snd_add, smul_eq_mul] at hexp ⊢
  have h1 : (Real.exp (c / (a * p.1 + b * q.1)) - 1) / K ≤
      a * ((Real.exp (c / p.1) - 1) / K) + b * ((Real.exp (c / q.1) - 1) / K) := by
    have hmul := mul_le_mul_of_nonneg_left (show Real.exp (c / (a * p.1 + b * q.1)) - 1 ≤
        a * (Real.exp (c / p.1) - 1) + b * (Real.exp (c / q.1) - 1) by linarith)
      (inv_nonneg.mpr hK.le)
    calc (Real.exp (c / (a * p.1 + b * q.1)) - 1) / K
          = K⁻¹ * (Real.exp (c / (a * p.1 + b * q.1)) - 1) := by rw [div_eq_inv_mul]
      _ ≤ K⁻¹ * (a * (Real.exp (c / p.1) - 1) + b * (Real.exp (c / q.1) - 1)) := hmul
      _ = a * ((Real.exp (c / p.1) - 1) / K) + b * ((Real.exp (c / q.1) - 1) / K) := by
        simp only [div_eq_inv_mul]; ring
  linarith

/-- The 1D inverse-square function `d ↦ 1 / d ^ 2` is strictly convex on `(0, ∞)`. -/
theorem strictConvexOn_inv_sq : StrictConvexOn ℝ (Set.Ioi 0) (fun d : ℝ => 1 / d ^ 2) := by
  refine (strictConvexOn_zpow (m := -2) (by decide) (by decide)).congr fun d _ => ?_
  dsimp only; simp [zpow_neg, one_div]

private theorem convexOn_inv_sq : ConvexOn ℝ (Set.Ioi 0) (fun d : ℝ => 1 / d ^ 2) :=
  strictConvexOn_inv_sq.convexOn

/-- The 2D function `(d, t₁) ↦ 1 / d ^ 2 - t₁` is convex on `(0, ∞) × ℝ`. -/
theorem convexOn_inv_sq_sub :
    ConvexOn ℝ (Set.Ioi 0 ×ˢ Set.univ) (fun p : ℝ × ℝ => 1 / p.1 ^ 2 - p.2) := by
  refine ⟨(convex_Ioi (0 : ℝ)).prod convex_univ, fun p hp q hq a b ha hb hab => ?_⟩
  have hsq := convexOn_inv_sq.2 hp.1 hq.1 ha hb hab
  simp only [Prod.smul_fst, Prod.fst_add, Prod.smul_snd, Prod.snd_add, smul_eq_mul] at hsq ⊢
  linarith

end RateReformulation

section ErrataCounterexamples

private theorem dist_sq_three_coords (q w : EuclideanSpace ℝ (Fin 3)) :
    dist q w ^ 2 = (q 0 - w 0) ^ 2 + (q 1 - w 1) ^ 2 + (q 2 - w 2) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_three]
  simp only [Real.dist_eq, sq_abs]

private theorem midpoint_three (w₁ w₂ : EuclideanSpace ℝ (Fin 3)) :
    ∀ c : Fin 3, ((1 / 2 : ℝ) • w₁ + (1 / 2 : ℝ) • w₂) c =
      (1 / 2 : ℝ) * w₁ c + (1 / 2 : ℝ) * w₂ c := fun _ => rfl

private theorem unit_offset_dists (q : EuclideanSpace ℝ (Fin 3)) :
    let w₁ : EuclideanSpace ℝ (Fin 3) := !₂[q 0 - 1, q 1, q 2 + 1]
    let w₂ : EuclideanSpace ℝ (Fin 3) := !₂[q 0 + 1, q 1, q 2 + 1]
    dist q w₁ ^ 2 = 2 ∧ dist q w₂ ^ 2 = 2 ∧
      dist q ((1 / 2 : ℝ) • w₁ + (1 / 2 : ℝ) • w₂) ^ 2 = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [dist_sq_three_coords]; simp; ring
  · rw [dist_sq_three_coords]; simp; ring
  · rw [dist_sq_three_coords]
    simp only [midpoint_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring

private theorem dist_eq_of_sq {p q : EuclideanSpace ℝ (Fin 3)} {r : ℝ} (hr : 0 ≤ r)
    (hsq : dist p q ^ 2 = r ^ 2) : dist p q = r := by
  have hnn : 0 ≤ dist p q := dist_nonneg
  nlinarith [sq_nonneg (dist p q - r)]

private theorem dist_0_10_eq :
    dist (!₂[0, 0, 10] : EuclideanSpace ℝ (Fin 3)) !₂[10, 0, 10] = 10 :=
  dist_eq_of_sq (by norm_num) (by rw [dist_sq_three_coords]; norm_num)

private theorem dist_mid_0_10_eq :
    dist ((1 / 2 : ℝ) • (!₂[0, 0, 10] : EuclideanSpace ℝ (Fin 3)) + (1 / 2 : ℝ) • !₂[0, 0, 10])
      ((1 / 2 : ℝ) • (!₂[10, 0, 10] : EuclideanSpace ℝ (Fin 3)) + (1 / 2 : ℝ) • !₂[0, 0, 10]) =
      5 := by
  refine dist_eq_of_sq (by norm_num) ?_
  rw [dist_sq_three_coords]
  simp only [midpoint_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring

/-- For any ground point `q` and any domain `S` containing `w₁ = (q₀ - 1, q₁, q₂ + 1)` and
`w₂ = (q₀ + 1, q₁, q₂ + 1)`, the 3D inverse squared distance `w ↦ (dist q w ^ 2)⁻¹` fails
convexity on `S`. -/
theorem inv_sq_dist_not_convexOn (q : EuclideanSpace ℝ (Fin 3))
    {S : Set (EuclideanSpace ℝ (Fin 3))}
    (hw₁ : !₂[q 0 - 1, q 1, q 2 + 1] ∈ S) (hw₂ : !₂[q 0 + 1, q 1, q 2 + 1] ∈ S) :
    ¬ ConvexOn ℝ S (fun w : EuclideanSpace ℝ (Fin 3) => (dist q w ^ 2)⁻¹) := by
  intro hconv
  let w₁ : EuclideanSpace ℝ (Fin 3) := !₂[q 0 - 1, q 1, q 2 + 1]
  let w₂ : EuclideanSpace ℝ (Fin 3) := !₂[q 0 + 1, q 1, q 2 + 1]
  obtain ⟨hd₁, hd₂, hd₀⟩ := unit_offset_dists q
  have hineq := hconv.2 hw₁ hw₂ (by norm_num) (by norm_num) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  dsimp only at hineq
  change (dist q ((1 / 2 : ℝ) • w₁ + (1 / 2 : ℝ) • w₂) ^ 2)⁻¹ ≤
      (1 / 2 : ℝ) • (dist q w₁ ^ 2)⁻¹ + (1 / 2 : ℝ) • (dist q w₂ ^ 2)⁻¹ at hineq
  rw [hd₀, hd₁, hd₂] at hineq; simp only [smul_eq_mul] at hineq; norm_num at hineq

/-- Even restricted to the strictly convex open half-space `{w | q 2 < w 2}` (on which `w ≠ q`
everywhere), `w ↦ (dist q w ^ 2)⁻¹` is not convex. -/
theorem inv_sq_dist_not_convexOn_halfspace (q : EuclideanSpace ℝ (Fin 3)) :
    ¬ ConvexOn ℝ {w : EuclideanSpace ℝ (Fin 3) | q 2 < w 2}
      (fun w : EuclideanSpace ℝ (Fin 3) => (dist q w ^ 2)⁻¹) :=
  inv_sq_dist_not_convexOn q (by simp) (by simp)

/-- The two-variable function `(w, t₁) ↦ (dist q w ^ 2)⁻¹ - t₁` fails convexity on `S × ℝ`
whenever `S` contains `(q₀ - 1, q₁, q₂ + 1)` and `(q₀ + 1, q₁, q₂ + 1)`. -/
theorem inv_sq_dist_sub_not_convexOn (q : EuclideanSpace ℝ (Fin 3))
    {S : Set (EuclideanSpace ℝ (Fin 3))}
    (hw₁ : !₂[q 0 - 1, q 1, q 2 + 1] ∈ S) (hw₂ : !₂[q 0 + 1, q 1, q 2 + 1] ∈ S) :
    ¬ ConvexOn ℝ (S ×ˢ (Set.univ : Set ℝ))
      (fun p : EuclideanSpace ℝ (Fin 3) × ℝ => (dist q p.1 ^ 2)⁻¹ - p.2) := by
  intro hconv
  let w₁ : EuclideanSpace ℝ (Fin 3) := !₂[q 0 - 1, q 1, q 2 + 1]
  let w₂ : EuclideanSpace ℝ (Fin 3) := !₂[q 0 + 1, q 1, q 2 + 1]
  obtain ⟨hd₁, hd₂, hd₀⟩ := unit_offset_dists q
  have hineq := hconv.2 (Set.mk_mem_prod hw₁ (Set.mem_univ (0 : ℝ)))
    (Set.mk_mem_prod hw₂ (Set.mem_univ (0 : ℝ)))
    (by norm_num) (by norm_num) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  dsimp only at hineq
  simp only [Prod.smul_fst, Prod.fst_add, Prod.smul_snd, Prod.snd_add, smul_eq_mul,
    mul_zero, add_zero, sub_zero] at hineq
  change (dist q ((1 / 2 : ℝ) • w₁ + (1 / 2 : ℝ) • w₂) ^ 2)⁻¹ ≤
      (1 / 2 : ℝ) * (dist q w₁ ^ 2)⁻¹ + (1 / 2 : ℝ) * (dist q w₂ ^ 2)⁻¹ at hineq
  rw [hd₀, hd₁, hd₂] at hineq; norm_num at hineq

/-- The equality constraint set `{(w, t₁) | w ≠ q ∧ (dist q w ^ 2)⁻¹ - t₁ = 0}` is not convex. -/
theorem rate_eq_constraint_nonconvex (q : EuclideanSpace ℝ (Fin 3)) :
    ¬ Convex ℝ {p : EuclideanSpace ℝ (Fin 3) × ℝ | p.1 ≠ q ∧ (dist q p.1 ^ 2)⁻¹ - p.2 = 0} := by
  intro hconv
  let w₁ : EuclideanSpace ℝ (Fin 3) := !₂[q 0 - 1, q 1, q 2 + 1]
  let w₂ : EuclideanSpace ℝ (Fin 3) := !₂[q 0 + 1, q 1, q 2 + 1]
  obtain ⟨hd₁, hd₂, hd₀⟩ := unit_offset_dists q
  have hw₁_ne : w₁ ≠ q := fun h => by have := congrArg (fun x => x 2) h; simp [w₁] at this
  have hw₂_ne : w₂ ≠ q := fun h => by have := congrArg (fun x => x 2) h; simp [w₂] at this
  have hmem₁ : (w₁, (1 / 2 : ℝ)) ∈
      {p : EuclideanSpace ℝ (Fin 3) × ℝ | p.1 ≠ q ∧ (dist q p.1 ^ 2)⁻¹ - p.2 = 0} :=
    ⟨hw₁_ne, by rw [hd₁]; norm_num⟩
  have hmem₂ : (w₂, (1 / 2 : ℝ)) ∈
      {p : EuclideanSpace ℝ (Fin 3) × ℝ | p.1 ≠ q ∧ (dist q p.1 ^ 2)⁻¹ - p.2 = 0} :=
    ⟨hw₂_ne, by rw [hd₂]; norm_num⟩
  have heq := (hconv hmem₁ hmem₂ (by norm_num) (by norm_num)
    (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)).2
  simp only [Prod.smul_fst, Prod.fst_add, Prod.smul_snd, Prod.snd_add, smul_eq_mul] at heq
  change (dist q ((1 / 2 : ℝ) • w₁ + (1 / 2 : ℝ) • w₂) ^ 2)⁻¹ -
      ((1 / 2 : ℝ) * (1 / 2) + (1 / 2) * (1 / 2)) = 0 at heq
  rw [hd₀] at heq; norm_num at heq

/-- For any positive minimum separation `dMin > 0`, the collision-avoidance set
`{w | dMin ≤ dist (w 0) (w 1)}` is not convex. -/
theorem collision_avoidance_nonconvex {dMin : ℝ} (hd : 0 < dMin) :
    ¬ Convex ℝ {w : Fin 2 → EuclideanSpace ℝ (Fin 3) | dMin ≤ dist (w 0) (w 1)} := by
  intro hconv
  let p₁ : EuclideanSpace ℝ (Fin 3) := !₂[0, 0, 10]
  let p₂ : EuclideanSpace ℝ (Fin 3) := !₂[dMin, 0, 10]
  let w₁ : Fin 2 → EuclideanSpace ℝ (Fin 3) := fun u => if u = 0 then p₁ else p₂
  let w₂ : Fin 2 → EuclideanSpace ℝ (Fin 3) := fun u => if u = 0 then p₂ else p₁
  have hdist_eq : dist p₁ p₂ = dMin := by
    have hsq : dist p₁ p₂ ^ 2 = dMin ^ 2 := by rw [dist_sq_three_coords]; simp [p₁, p₂]
    have hnn : 0 ≤ dist p₁ p₂ := dist_nonneg
    nlinarith [sq_nonneg (dist p₁ p₂ - dMin)]
  have hmem₁ : w₁ ∈ {w : Fin 2 → EuclideanSpace ℝ (Fin 3) | dMin ≤ dist (w 0) (w 1)} := by
    simp [w₁, hdist_eq]
  have hmem₂ : w₂ ∈ {w : Fin 2 → EuclideanSpace ℝ (Fin 3) | dMin ≤ dist (w 0) (w 1)} := by
    simp [w₂, dist_comm p₂ p₁, hdist_eq]
  have hmid := hconv hmem₁ hmem₂ (by norm_num) (by norm_num)
    (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  have heq_pos : ((1 / 2 : ℝ) • w₁ + (1 / 2 : ℝ) • w₂) 0 =
      ((1 / 2 : ℝ) • w₁ + (1 / 2 : ℝ) • w₂) 1 := by
    ext c; simp only [Pi.add_apply, Pi.smul_apply, w₁, w₂]; fin_cases c <;> simp <;> ring
  change dMin ≤ dist (((1 / 2 : ℝ) • w₁ + (1 / 2 : ℝ) • w₂) 0)
      (((1 / 2 : ℝ) • w₁ + (1 / 2 : ℝ) • w₂) 1) at hmid
  rw [heq_pos, dist_self] at hmid; linarith

/-- On `feasibleSampleNetwork`, the feasible set of Problem P itself is non-convex: swapping the
trajectories of the two UAVs gives a second feasible schedule `s₂`, whose midpoint collides at
distance `0 < dMin`. -/
theorem feasible_set_not_convex_collision :
    let ΔD := fun i u k => deviceUavChannel feasibleSampleNetwork 0 i u k
    let ΔU := fun u k => uavBsChannel feasibleSampleNetwork 0 u k
    let s₁ := feasibleSampleSchedule
    let s₂ : Schedule (Fin 2) (Fin 2) :=
      { a := fun _ _ _ => 1 / 3, b := fun _ _ => 1 / 2,
        w := fun u _ => if u = 0 then !₂[80, 70, 25] else !₂[15, 25, 20] }
    let sMid : Schedule (Fin 2) (Fin 2) :=
      { a := fun i u k => (1 / 2 : ℝ) * s₁.a i u k + (1 / 2 : ℝ) * s₂.a i u k,
        b := fun u k => (1 / 2 : ℝ) * s₁.b u k + (1 / 2 : ℝ) * s₂.b u k,
        w := fun u k => (1 / 2 : ℝ) • s₁.w u k + (1 / 2 : ℝ) • s₂.w u k }
    IsFeasibleSchedule feasibleSampleNetwork ΔD ΔU s₁ ∧
      IsFeasibleSchedule feasibleSampleNetwork ΔD ΔU s₂ ∧
      ¬ IsFeasibleSchedule feasibleSampleNetwork ΔD ΔU sMid := by
  dsimp
  refine ⟨feasibleSampleSchedule_isFeasible, ?_, ?_⟩
  · refine feasibleSample_stationary_isFeasible !₂[80, 70, 25] !₂[15, 25, 20] ?_ ?_ ?_ ?_ ?_
    · intro i u; rw [deviceUavDist_sq_eq_coords]
      fin_cases i <;> fin_cases u <;> simp [feasibleSampleNetwork, sampleNetwork_eq] <;> norm_num
    · intro u; rw [uavBsDist_sq_eq_coords]
      fin_cases u <;> simp [feasibleSampleNetwork, sampleNetwork_eq] <;> norm_num
    · rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_three]; simp [Real.dist_eq]; norm_num
    · simp; norm_num
    · simp; norm_num
  · intro hmid
    have hcoll := hmid.collisionAvoidance 0 1 (by decide) 1
      (by simp [feasibleSampleNetwork, sampleNetwork_eq])
    have hweq : ((1 / 2 : ℝ) • feasibleSampleSchedule.w 0 1 +
          (1 / 2 : ℝ) • (!₂[80, 70, 25] : EuclideanSpace ℝ (Fin 3))) =
        ((1 / 2 : ℝ) • feasibleSampleSchedule.w 1 1 +
          (1 / 2 : ℝ) • (!₂[15, 25, 20] : EuclideanSpace ℝ (Fin 3))) := by
      ext c; fin_cases c <;> simp [feasibleSampleSchedule] <;> ring
    dsimp at hcoll; rw [hweq, dist_self] at hcoll
    norm_num [feasibleSampleNetwork, sampleNetwork_eq] at hcoll

/-- The bilinear energy-constraint set `{(b, w₀, w₁) | 0 ≤ b ≤ 1 ∧ b * (2 * dist w₀ w₁) ≤ 1}`
is not convex. -/
theorem energy_constraint_nonconvex :
    ¬ Convex ℝ {p : ℝ × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) |
      0 ≤ p.1 ∧ p.1 ≤ 1 ∧ p.1 * (2 * dist p.2.1 p.2.2) ≤ 1} := by
  intro hconv
  let w₀ : EuclideanSpace ℝ (Fin 3) := !₂[0, 0, 10]
  let w₁ : EuclideanSpace ℝ (Fin 3) := !₂[10, 0, 10]
  have hmem₁ : (0, w₀, w₁) ∈ {p : ℝ × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) |
      0 ≤ p.1 ∧ p.1 ≤ 1 ∧ p.1 * (2 * dist p.2.1 p.2.2) ≤ 1} := by norm_num
  have hmem₂ : (1, w₀, w₀) ∈ {p : ℝ × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) |
      0 ≤ p.1 ∧ p.1 ≤ 1 ∧ p.1 * (2 * dist p.2.1 p.2.2) ≤ 1} := by norm_num [dist_self]
  have he := (hconv hmem₁ hmem₂ (by norm_num) (by norm_num)
    (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)).2.2
  simp only [Prod.smul_fst, Prod.fst_add, Prod.smul_snd, Prod.snd_add, smul_eq_mul, mul_zero,
    mul_one, zero_add] at he
  change (1 / 2 : ℝ) * (2 * dist ((1 / 2 : ℝ) • w₀ + (1 / 2 : ℝ) • w₀)
    ((1 / 2 : ℝ) • w₁ + (1 / 2 : ℝ) • w₀)) ≤ 1 at he
  rw [dist_mid_0_10_eq] at he; norm_num at he

/-- Well-posed network where `pFly ≠ pHover + pUav` (`30 ≠ 1 + 1`), used to exhibit non-convexity
of `EnergyBudgetConstraint` even when every schedule satisfies `flightTime ≤ τ` and the 3D flight
box bounds. -/
noncomputable def energyCounterexampleNetwork : UavNetwork (Fin 2) (Fin 2) :=
  { sampleNetwork with
    τ := 1, speed := 10, pFly := fun _ => 30, pHover := fun _ => 1,
    pUav := fun _ _ => 1, eMax := fun _ => 3 }

/-- Proof that `energyCounterexampleNetwork` is well-posed. -/
theorem energyCounterexampleNetwork_isWellPosed : energyCounterexampleNetwork.IsWellPosed :=
  let h := sampleNetwork_isWellPosed
  ⟨h.K_pos, by norm_num [energyCounterexampleNetwork], h.ricianFactor_nonneg, h.ground_iot,
    h.losDeviceUav_unit, h.losUavBs_unit, h.β₀_pos, h.σSq_pos, h.pDevice_pos,
    fun _ _ => by norm_num [energyCounterexampleNetwork], h.bwDeviceUav_pos, h.bwUavBs_pos,
    fun _ => by norm_num [energyCounterexampleNetwork],
    fun _ => by norm_num [energyCounterexampleNetwork], by norm_num [energyCounterexampleNetwork],
    h.rBarI_nonneg, h.rBarU_nonneg, fun _ => by norm_num [energyCounterexampleNetwork],
    h.dMin_nonneg, h.x_bounds, h.y_bounds, h.zMin_pos, h.z_bounds⟩

/-- On the well-posed `energyCounterexampleNetwork`, two schedules satisfying `AssocProbConstraint`,
`BoxBoundsConstraint`, `flightTime ≤ τ`, and `EnergyBudgetConstraint` have a midpoint violating
`EnergyBudgetConstraint` (`8 > 3`). -/
theorem energyBudgetConstraint_not_convex :
    let s₁ : Schedule (Fin 2) (Fin 2) :=
      { a := fun _ _ _ => 0, b := fun _ _ => 0,
        w := fun _ k => if k = 1 then !₂[0, 0, 10] else !₂[10, 0, 10] }
    let s₂ : Schedule (Fin 2) (Fin 2) :=
      { a := fun _ _ _ => 0, b := fun _ _ => 1, w := fun _ _ => !₂[0, 0, 10] }
    let sMid : Schedule (Fin 2) (Fin 2) :=
      { a := fun i u k => (1 / 2 : ℝ) * s₁.a i u k + (1 / 2 : ℝ) * s₂.a i u k,
        b := fun u k => (1 / 2 : ℝ) * s₁.b u k + (1 / 2 : ℝ) * s₂.b u k,
        w := fun u k => (1 / 2 : ℝ) • s₁.w u k + (1 / 2 : ℝ) • s₂.w u k }
    EnergyBudgetConstraint energyCounterexampleNetwork s₁ ∧
      EnergyBudgetConstraint energyCounterexampleNetwork s₂ ∧
      AssocProbConstraint energyCounterexampleNetwork s₁ ∧
      AssocProbConstraint energyCounterexampleNetwork s₂ ∧
      BoxBoundsConstraint energyCounterexampleNetwork s₁ ∧
      BoxBoundsConstraint energyCounterexampleNetwork s₂ ∧
      (∀ u k, flightTime energyCounterexampleNetwork s₁.w u k ≤ energyCounterexampleNetwork.τ) ∧
      (∀ u k, flightTime energyCounterexampleNetwork s₂.w u k ≤ energyCounterexampleNetwork.τ) ∧
      ¬ EnergyBudgetConstraint energyCounterexampleNetwork sMid := by
  dsimp
  refine ⟨fun u k _ => by simp [energyCounterexampleNetwork, sampleNetwork_eq], ?_, ?_, ?_, ?_,
    fun u k _ => by simp [energyCounterexampleNetwork, sampleNetwork_eq]; norm_num, ?_, ?_, ?_⟩
  · intro u k _; rw [uavEnergy_def, flightTime_def, dist_self, mul_zero]
    norm_num [energyCounterexampleNetwork, sampleNetwork_eq]
  · refine ⟨fun _ _ _ => by simp, fun _ _ _ _ => by norm_num, fun _ _ _ => by norm_num⟩
  · refine ⟨fun _ _ _ => by simp, fun _ _ _ _ => by norm_num, fun _ _ _ => by norm_num⟩
  · intro u k _; dsimp only
    split_ifs <;> simp [energyCounterexampleNetwork, sampleNetwork_eq] <;> norm_num
  · intro u k; rw [flightTime_def]
    split_ifs <;> simp [dist_self, dist_0_10_eq, dist_comm, energyCounterexampleNetwork]
  · intro u k; rw [flightTime_def, dist_self, mul_zero]; norm_num [energyCounterexampleNetwork]
  · intro hmid
    have he := hmid 0 1 (by simp [energyCounterexampleNetwork, sampleNetwork_eq])
    dsimp at he; rw [uavEnergy_def, flightTime_def] at he
    split_ifs at he <;> first | omega |
      (rw [dist_mid_0_10_eq] at he; norm_num [energyCounterexampleNetwork] at he)

/-- Base-`e` vs base-`2` counterexample: even with the noise-power typo corrected (`C = 1`),
parameters `a = 1`, `Λ = 1`, `R = 1`, `C = 1`, `d = 1` satisfy the base-2 rate constraint while
violating the base-`e` inequality `(exp (R / (a * Λ)) - 1) / C - (d ^ 2)⁻¹ ≤ 0`. -/
theorem base_e_vs_base_2_rate_counterexample :
    let a : ℝ := 1; let Λ : ℝ := 1; let R : ℝ := 1; let C : ℝ := 1; let d : ℝ := 1
    R ≤ a * (Λ * Real.logb 2 (1 + C / d ^ 2)) ∧
      ¬ ((Real.exp (R / (a * Λ)) - 1) / C - (d ^ 2)⁻¹ ≤ 0) := by
  dsimp
  refine ⟨by rw [show Real.logb 2 (1 + (1 : ℝ) / 1 ^ 2) = 1 by norm_num]; norm_num,
    fun hle => by norm_num at hle; linarith [Real.exp_one_gt_two]⟩

private noncomputable def rateMismatchNetwork : UavNetwork (Fin 1) (Fin 1) where
  K := 1; τ := 1; q := fun _ => !₂[0, 0, 0]; qBS := !₂[0, 0, 1]; ricianFactor := 1
  losDeviceUav := fun _ _ _ => 1; losUavBs := fun _ _ => 1; β₀ := 1; σSq := 1
  pDevice := fun _ _ => 2; pUav := fun _ _ => 2; bwDeviceUav := fun _ _ _ => 1
  bwUavBs := fun _ _ => 1; pFly := fun _ => 1; pHover := fun _ => 1; speed := 1
  rBarI := 1; rBarU := 1; eMax := fun _ => 10; dMin := 0
  xMin := fun _ => -10; xMax := fun _ => 10; yMin := fun _ => -10; yMax := fun _ => 10
  zMin := fun _ => 1; zMax := fun _ => 10

/-- Concrete well-posed `UavNetwork` instantiation showing that `DeviceRateConstraint` holds while
the base-`e` reformulation inequality (without `ln 2`) fails. -/
theorem base_e_vs_base_2_uavNetwork_counterexample :
    ∃ (net : UavNetwork (Fin 1) (Fin 1)) (sched : Schedule (Fin 1) (Fin 1)),
      let ΔD := fun i u k => deviceUavChannel net 0 i u k
      net.IsWellPosed ∧ DeviceRateConstraint net ΔD sched ∧
        ¬ ((Real.exp (net.rBarI / (sched.a 0 0 1 * net.bwDeviceUav 0 0 1)) - 1) /
            (net.pDevice 0 1 * ‖ΔD 0 0 1‖ ^ 2 * net.β₀ / net.σSq) -
            (deviceUavDist net sched.w 0 0 1 ^ 2)⁻¹ ≤ 0) := by
  let sched : Schedule (Fin 1) (Fin 1) :=
    { a := fun _ _ _ => 1, b := fun _ _ => 1, w := fun _ _ => !₂[0, 0, 1] }
  have hchan : ‖deviceUavChannel rateMismatchNetwork 0 0 0 1‖ ^ 2 = (1 / 2 : ℝ) := by
    rw [deviceUavChannel_def, ricianChannel_normSq_of_nlos_zero
      (by norm_num [rateMismatchNetwork]) (by simp [rateMismatchNetwork]) rfl]
    norm_num [rateMismatchNetwork]
  have hdist : deviceUavDist rateMismatchNetwork sched.w 0 0 1 ^ 2 = 1 := by
    rw [deviceUavDist_sq_eq_coords]; simp [rateMismatchNetwork, sched]
  refine ⟨rateMismatchNetwork, sched, ?_, ?_, ?_⟩
  · constructor <;> intros <;> simp [rateMismatchNetwork]
  · intro i u k hk
    rcases Fin.eq_zero i with rfl; rcases Fin.eq_zero u with rfl
    have hk1 : k = 1 := by simp [rateMismatchNetwork] at hk; omega
    subst hk1; dsimp only
    rw [deviceUavRate_def, deviceUavSnr_eq_div_sq, hchan, hdist]
    norm_num [rateMismatchNetwork, sched]
  · intro hle; dsimp only at hle; rw [hchan, hdist] at hle
    norm_num [rateMismatchNetwork, sched] at hle; linarith [Real.exp_one_gt_two]

/-- Counterexample showing the literal denominator `P / σ⁻² * |Δ|² * β₀` (`= P * σ² * |Δ|² * β₀`)
can accept an infeasible rate (`R > a * Λ * log₂(1 + P |Δ|² β₀ / (σ² d²))`) when `σ² = 100`. -/
theorem printed_noise_typo_too_weak_counterexample :
    let P : ℝ := 1; let σSq : ℝ := 100; let ΔnormSq : ℝ := 1; let β₀ : ℝ := 1
    let d : ℝ := 1; let a : ℝ := 1; let Λ : ℝ := 1; let R : ℝ := 1
    ¬ (R ≤ a * (Λ * Real.logb 2 (1 + (P * ΔnormSq * β₀ / σSq) / d ^ 2))) ∧
      (Real.exp (R / (a * Λ)) - 1) / (P / σSq⁻¹ * ΔnormSq * β₀) - (d ^ 2)⁻¹ ≤ 0 := by
  dsimp
  refine ⟨fun hle => ?_, by norm_num; linarith [Real.exp_one_lt_three]⟩
  rw [one_mul, one_mul, Real.le_logb_iff_rpow_le one_lt_two (by norm_num)] at hle
  norm_num at hle

/-- Counterexample showing the literal denominator `P / σ⁻² * |Δ|² * β₀` (`= P * σ² * |Δ|² * β₀`)
can reject a feasible rate (`R ≤ a * Λ * log₂(1 + P |Δ|² β₀ / (σ² d²))`) when `σ² = 1 / 100`. -/
theorem printed_noise_typo_too_strong_counterexample :
    let P : ℝ := 1; let σSq : ℝ := 1 / 100; let ΔnormSq : ℝ := 1; let β₀ : ℝ := 1
    let d : ℝ := 10; let a : ℝ := 1; let Λ : ℝ := 1; let R : ℝ := 1
    R ≤ a * (Λ * Real.logb 2 (1 + (P * ΔnormSq * β₀ / σSq) / d ^ 2)) ∧
      ¬ ((Real.exp (R / (a * Λ)) - 1) / (P / σSq⁻¹ * ΔnormSq * β₀) - (d ^ 2)⁻¹ ≤ 0) := by
  dsimp
  refine ⟨by norm_num, fun hle => by norm_num at hle; linarith [Real.exp_one_gt_two]⟩

end ErrataCounterexamples

end Papers.arxiv_2209_05370
