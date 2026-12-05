module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Claudia Bongiovanni, Nikolas Geroliminis,
   Mor Kaspi, "A ride time-oriented scheduling algorithm for dial-a-ride problems",
   arXiv:2211.07347v2, https://arxiv.org/abs/2211.07347v2. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_07347.ProcedureWitnesses
public import Papers.arxiv_2211_07347.BatteryManagement

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Counterexamples to Source-Text Discrepancies (`README.md#formalization-notes`)

Machine-checked counterexamples on non-degenerate route parameters (`n ≥ 1`, `pickup < dropoff`,
positive arc travel times) witnessing every mathematical and pseudocode discrepancy cataloged in
`README.md#formalization-notes` for `template.tex`
(arXiv:2211.07347, Sections 2–4).

## Main declarations

All declarations live in `namespace Papers.«arxiv-2211.07347»`:

- **Section 2 (`\label{problem_def}`)**:
  - `erratum_eq3d_earliestStart_serviceIndex`: `\label{eq:3d}` (line 163) uses `s_i` instead of
    `s_{i-1}`.
  - `erratum_eq3e_latestStart_maxVsMin`: `\label{eq:3e}` (line 166) uses `\max` instead of `\min`.
  - `erratum_eq3i_includes_pickupWait`: `\label{eq:3i}` (line 193) sums from `j = P_i` instead of
    `P_i + 1`.
  - `erratum_eq3l_nonUnitLoad`: `\label{eq:3l}` (line 201) requires unit request loads
    `l_{P_r} = 1`.
  - `erratum_eq2dd_serviceSign`: line 211 writes `+ \sum d_j` instead of `- \sum d_j`.
- **Section 3 (`\label{route_eval}`, `\label{recourse_heur}`)**:
  - `erratum_alg1_literalTWCap_violates_upper`: `\label{alg:algorithm1}` (line 259) single-node cap
    `\Theta_j - W_j` violates `\label{eq:3dd}` at intermediate nodes `r \in (j, i]`.
  - `erratum_alg1_literalActiveSet_blocks_pickup`: `\label{alg:algorithm1}` (line 259) filter
    `k \le j \land n + k \ge j` includes `P_r = j` and blocks feasible pickup waiting.
  - `erratum_algRec_activeDetection_misses_pickup`: `\label{alg:algorithm_rec}` (line 308 & line
    325 prose) detecting tight nodes via the active-request ride-time slack term omits the tight
    pickup `P_r` itself and yields zero recourse progress, whereas `tightRidePickups` recovers
    feasibility.
  - `erratum_algRec_literalZeroRange_blocks_recovery`: `\label{alg:algorithm_rec}` (line 310 & line
    315) zeroing only `{j_{l+1}, ..., i}` leaves intermediate waits in `(j_l, j_{l+1})` intact and
    blocks recovery at `j_l`, whereas `zeroAfter j_l` restores positive step capacity.
- **Section 4 (`\label{battery}`)**:
  - `erratum_alg2_missingAlpha`: `\label{alg:algorithm2}` (line 382) omits `\alpha_i` in
    `B_i = B_i + E_i`.
  - `erratum_alg2_chargingCap_exceeds_travel`: `\label{alg:algorithm2}` (line 382) bound
    `LT_{i+1} - ET_i` omits arc travel time `t_{i,i+1}`.
  - `erratum_alg2_omits_terminalCheck`: `\label{alg:algorithm2}` (lines 379–383) checks `B_i < 0`
    only and omits the terminal battery floor `B_M \ge r Q` (`\label{eq:batt7}`).
-/

@[expose] public section

namespace Papers.arxiv_2211_07347

/-! ### Section 2 (`\label{problem_def}`) errata counterexamples -/

section Section2Errata

/-- On a 2-node, 1-request route with `service = ![0, 5]`, `travel = ![1]`, `arr = ![0, 0]`,
`dep = ![0, 10]`, and `maxRide = ![100]`, the schedule `T = ![0, 1]` is `(LP1)`-feasible, yet
`T 1 = 1 < 6 = max (arr 1) (arr 0 + travel 0 + service 1)` when successor service time `service 1`
is used instead of predecessor service time `service 0`, whereas `Scheduling.earliestStart` equals
`1 ≤ T 1`. -/
theorem erratum_eq3d_earliestStart_serviceIndex :
    let arr : Fin 2 → ℝ := ![0, 0]
    let dep : Fin 2 → ℝ := ![0, 10]
    let service : Fin 2 → ℝ := ![0, 5]
    let travel : Fin 1 → ℝ := ![1]
    let pickup : Fin 1 → Fin 2 := ![0]
    let dropoff : Fin 1 → Fin 2 := ![1]
    let maxRide : Fin 1 → ℝ := ![100]
    let T : Fin 2 → ℝ := ![0, 1]
    let literalET1 : ℝ := max (arr 1) (arr 0 + travel 0 + service 1)
    IsLP1Feasible arr dep service travel pickup dropoff maxRide T ∧
      T 1 < literalET1 ∧
      Scheduling.earliestStart arr (routeStep travel service) 1 ≤ T 1 := by
  intro arr dep service travel pickup dropoff maxRide T literalET1
  have hstep0 : routeStep travel service 0 = 1 := by
    rw [routeStep_def]; dsimp only [travel, service]; norm_num
  refine ⟨?_, ?_, ?_⟩
  · rw [isLP1Feasible_iff]
    refine ⟨?_, fun r ↦ by fin_cases r; dsimp only [T, pickup, dropoff, service, maxRide]; norm_num⟩
    rw [Scheduling.isRouteTimeFeasible_iff]
    refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
    · match i with
      | 0 => rw [hstep0]; dsimp only [T]; norm_num
    · match i with
      | 0 => dsimp only [T, arr, dep]; norm_num
      | 1 => dsimp only [T, arr, dep]; norm_num
  · dsimp only [literalET1, T, arr, travel, service]; norm_num
  · have h1 : Scheduling.earliestStart arr (routeStep travel service) 1 = 1 := by
      change Scheduling.earliestStart arr (routeStep travel service) (0 : Fin 1).succ = 1
      rw [Scheduling.earliestStart_succ, Fin.castSucc_zero, Scheduling.earliestStart_zero, hstep0]
      dsimp only [arr]; norm_num
    rw [h1]; dsimp only [T]; norm_num

/-- On a 2-node, 1-request route with `arr = ![0, 0]`, `dep = ![10, 5]`, `travel = ![2]`, and
`service = ![1, 0]`, taking `max (dep 0) (dep 1 - travel 0 - service 0)` gives `10`, whereas
`Scheduling.latestStart` equals `2` and no `(LP1)`-feasible schedule can satisfy `T 0 = 10`. -/
theorem erratum_eq3e_latestStart_maxVsMin :
    let arr : Fin 2 → ℝ := ![0, 0]
    let dep : Fin 2 → ℝ := ![10, 5]
    let service : Fin 2 → ℝ := ![1, 0]
    let travel : Fin 1 → ℝ := ![2]
    let pickup : Fin 1 → Fin 2 := ![0]
    let dropoff : Fin 1 → Fin 2 := ![1]
    let maxRide : Fin 1 → ℝ := ![100]
    let literalLT0 : ℝ := max (dep 0) (dep 1 - travel 0 - service 0)
    Scheduling.latestStart dep (routeStep travel service) 0 = 2 ∧
      Scheduling.latestStart dep (routeStep travel service) 0 < literalLT0 ∧
      ∀ T : Fin 2 → ℝ,
        IsLP1Feasible arr dep service travel pickup dropoff maxRide T → T 0 ≠ literalLT0 := by
  intro arr dep service travel pickup dropoff maxRide literalLT0
  have hstep0 : routeStep travel service 0 = 3 := by
    rw [routeStep_def]; dsimp only [travel, service]; norm_num
  have hlt0 : Scheduling.latestStart dep (routeStep travel service) 0 = 2 := by
    change Scheduling.latestStart dep (routeStep travel service) (0 : Fin 1).castSucc = 2
    rw [Scheduling.latestStart_castSucc,
      show (0 : Fin 1).succ = Fin.last 1 from rfl,
      Scheduling.latestStart_last, hstep0]
    dsimp only [dep]; norm_num
  refine ⟨hlt0, ?_, ?_⟩
  · rw [hlt0]; dsimp only [literalLT0, dep, travel, service]; norm_num
  · intro T hfeas hT0
    rw [isLP1Feasible_iff] at hfeas
    have hle := Scheduling.le_latestStart_of_feasible hfeas.1 0
    rw [hlt0, hT0] at hle
    dsimp only [literalLT0, dep, travel, service] at hle
    norm_num at hle

/-- On a 2-node, 1-request route (`pickup = 0`, `dropoff = 1`) with `travel = ![2]`,
`service = ![1, 0]`, and waiting vector `w = ![3, 0]`, waiting at the pickup node shifts pickup and
dropoff equally so `excessRideTime` equals `0`, whereas summing `w` over the closed interval
`Finset.Icc (pickup 0) (dropoff 0)` gives `3 ≠ 0`. -/
theorem erratum_eq3i_includes_pickupWait :
    let service : Fin 2 → ℝ := ![1, 0]
    let travel : Fin 1 → ℝ := ![2]
    let pickup : Fin 1 → Fin 2 := ![0]
    let dropoff : Fin 1 → Fin 2 := ![1]
    let directTravel : Fin 1 → ℝ := ![2]
    let w : Fin 2 → ℝ := ![3, 0]
    let T := Scheduling.scheduleOfWait 0 (routeStep travel service) w
    let literalWaitSum : ℝ :=
      ∑ j ∈ Finset.Icc (pickup 0) (dropoff 0), w j
    excessRideTime service pickup dropoff directTravel T 0 = 0 ∧
      literalWaitSum = 3 ∧
      excessRideTime service pickup dropoff directTravel T 0 ≠ literalWaitSum := by
  intro service travel pickup dropoff directTravel w T literalWaitSum
  have hT0 : T 0 = 3 := by
    dsimp only [T]
    rw [Scheduling.scheduleOfWait_def, Scheduling.cumStep_zero, Scheduling.cumWait_zero]
    dsimp only [w]; norm_num
  have hT1 : T 1 = 6 := by
    dsimp only [T]
    rw [Scheduling.scheduleOfWait_def]
    change 0 + Scheduling.cumStep (routeStep travel service) (0 : Fin 1).succ +
      Scheduling.cumWait w (0 : Fin 1).succ = 6
    rw [Scheduling.cumStep_succ, Fin.castSucc_zero, Scheduling.cumStep_zero,
      Scheduling.cumWait_succ, Fin.castSucc_zero, Scheduling.cumWait_zero, routeStep_def]
    dsimp only [travel, service, w]; norm_num
  have hex : excessRideTime service pickup dropoff directTravel T 0 = 0 := by
    rw [excessRideTime_def]
    dsimp only [pickup, dropoff, service, directTravel]
    change T 1 - T 0 - 1 - 2 = 0
    rw [hT0, hT1]; norm_num
  have hlit : literalWaitSum = 3 := by
    dsimp only [literalWaitSum]
    have hset : Finset.Icc (pickup 0) (dropoff 0) = Finset.univ := by
      ext x; fin_cases x <;> simp [pickup, dropoff]
    rw [hset, Fin.sum_univ_two]
    dsimp only [w]; norm_num
  exact ⟨hex, hlit, by rw [hex, hlit]; norm_num⟩

/-- For a single request (`pickup = 0`, `dropoff = 2`) carrying non-unit load `reqLoad 0 = 2` with
waiting vector `w = ![0, 1, 0]`, the unweighted excess waiting sum equals `1`, whereas
`∑ i, onboardLoad pickup dropoff reqLoad i * w i = 2 ≠ 1`. -/
theorem erratum_eq3l_nonUnitLoad :
    let pickup : Fin 1 → Fin 3 := ![0]
    let dropoff : Fin 1 → Fin 3 := ![2]
    let reqLoad : Fin 1 → ℝ := ![2]
    let w : Fin 3 → ℝ := ![0, 1, 0]
    let unweightedSum : ℝ :=
      ∑ r : Fin 1, ∑ j ∈ Finset.Ioc (pickup r) (dropoff r), w j
    let loadWeightedSum : ℝ :=
      ∑ i : Fin 3, onboardLoad pickup dropoff reqLoad i * w i
    unweightedSum = 1 ∧ loadWeightedSum = 2 ∧ unweightedSum ≠ loadWeightedSum := by
  intro pickup dropoff reqLoad w unweightedSum loadWeightedSum
  have hunw : unweightedSum = 1 := by
    dsimp only [unweightedSum]
    rw [Fin.sum_univ_one]
    have hset : Finset.Ioc (pickup 0) (dropoff 0) = ({1, 2} : Finset (Fin 3)) := by
      ext x; fin_cases x <;> simp [pickup, dropoff]
    rw [hset, Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2)]
    dsimp only [w]; norm_num
  have hload : loadWeightedSum = 2 := by
    dsimp only [loadWeightedSum]
    rw [Fin.sum_univ_three]
    have hL1 : onboardLoad pickup dropoff reqLoad 1 = 2 := by
      rw [onboardLoad_def]
      have hact : activeRequestsAt pickup dropoff 1 = ({0} : Finset (Fin 1)) := by
        ext r; fin_cases r; simp [mem_activeRequestsAt_iff, pickup, dropoff]
      rw [hact, Finset.sum_singleton]
      dsimp only [reqLoad]; norm_num
    dsimp only [w]
    rw [hL1]; norm_num
  exact ⟨hunw, hload, by rw [hunw, hload]; norm_num⟩

/-- On a 2-node, 1-request route with `arr = ![0, 5]`, `dep = ![0, 10]`, `service = ![2, 0]`, and
`travel = ![1]`, the waiting vector `w = ![0, 2]` is `(LP2)`-feasible with `cumWait w 1 = 2`,
whereas adding `+ service 0` instead of subtracting `- service 0` in the cumulative-wait lower
bound yields `6 > 2`. -/
theorem erratum_eq2dd_serviceSign :
    let arr : Fin 2 → ℝ := ![0, 5]
    let dep : Fin 2 → ℝ := ![0, 10]
    let service : Fin 2 → ℝ := ![2, 0]
    let travel : Fin 1 → ℝ := ![1]
    let pickup : Fin 1 → Fin 2 := ![0]
    let dropoff : Fin 1 → Fin 2 := ![1]
    let maxRide : Fin 1 → ℝ := ![100]
    let w : Fin 2 → ℝ := ![0, 2]
    let et1 := Scheduling.earliestStart arr (routeStep travel service) 1
    let literalRHS : ℝ := et1 - travel 0 + service 0 - arr 0
    IsLP2Feasible arr dep service travel pickup dropoff maxRide w ∧
      Scheduling.cumWait w 1 < literalRHS := by
  intro arr dep service travel pickup dropoff maxRide w et1 literalRHS
  have hstep0 : routeStep travel service 0 = 3 := by
    rw [routeStep_def]; dsimp only [travel, service]; norm_num
  have het1 : et1 = 5 := by
    dsimp only [et1]
    change Scheduling.earliestStart arr (routeStep travel service) (0 : Fin 1).succ = 5
    rw [Scheduling.earliestStart_succ, Fin.castSucc_zero, Scheduling.earliestStart_zero, hstep0]
    dsimp only [arr]; norm_num
  have hcw1 : Scheduling.cumWait w 1 = 2 := by
    change Scheduling.cumWait w (0 : Fin 1).succ = 2
    rw [Scheduling.cumWait_succ, Fin.castSucc_zero, Scheduling.cumWait_zero]
    dsimp only [w]; norm_num
  refine ⟨?_, ?_⟩
  · rw [isLP2Feasible_iff]
    refine ⟨?_, fun r ↦ ?_⟩
    · rw [Scheduling.isPrefixWaitFeasible_iff]
      refine ⟨fun i ↦ by
        match i with | 0 => dsimp only [w]; norm_num | 1 => dsimp only [w]; norm_num, fun i ↦ ?_⟩
      match i with
      | 0 =>
        rw [Scheduling.minCumWait_zero, Scheduling.cumWait_zero, Scheduling.maxCumWait_def,
          Scheduling.cumStep_zero]
        change 0 ≤ w 0 ∧
          w 0 ≤ Scheduling.latestStart dep (routeStep travel service) (0 : Fin 1).castSucc -
            0 - arr 0
        rw [Scheduling.latestStart_castSucc, show (0 : Fin 1).succ = Fin.last 1 from rfl,
          Scheduling.latestStart_last, hstep0]
        dsimp only [w, arr, dep]; norm_num
      | 1 =>
        rw [Scheduling.minCumWait_def, Scheduling.maxCumWait_def, hcw1]
        change et1 - Scheduling.cumStep (routeStep travel service) (0 : Fin 1).succ - arr 0 ≤ 2 ∧
          2 ≤ Scheduling.latestStart dep (routeStep travel service) (Fin.last 1) -
            Scheduling.cumStep (routeStep travel service) (0 : Fin 1).succ - arr 0
        rw [het1, Scheduling.latestStart_last, Scheduling.cumStep_succ, Fin.castSucc_zero,
          Scheduling.cumStep_zero, hstep0]
        dsimp only [arr, dep]; norm_num
    · fin_cases r
      change Scheduling.cumWait w 1 - Scheduling.cumWait w 0 ≤
        rideTimeWaitCap travel service pickup dropoff maxRide 0
      rw [hcw1, Scheduling.cumWait_zero, rideTimeWaitCap_def]
      change 2 - w 0 ≤
        maxRide 0 -
          (Scheduling.cumStep (routeStep travel service) (0 : Fin 1).succ -
            Scheduling.cumStep (routeStep travel service) 0 - service 0)
      rw [Scheduling.cumStep_succ, Fin.castSucc_zero, Scheduling.cumStep_zero, hstep0]
      dsimp only [w, maxRide, service]; norm_num
  · rw [hcw1]; dsimp only [literalRHS]; rw [het1]; dsimp only [travel, service, arr]; norm_num

end Section2Errata

/-! ### Section 3 (`\label{route_eval}`, `\label{recourse_heur}`) errata counterexamples -/

section Section3Errata

/-- On a 3-node route with `Δ = ![0, 0, 5]`, `Θ = ![4, 4, 5]`, and current waiting vector
`w = ![0, 3, 0]`, capping the increment at node `j = 0` during stage `i = 2` against only the
single-node slack `Θ 0 - cumWait w 0` yields `δ = 2` and `w' = ![2, 3, 0]`, violating
`cumWait w' 1 ≤ Θ 1` (`5 > 4`), whereas the suffix-minimum cap `nodeTimeWindowCap Θ w 2 0 = 1`
preserves upper time-window bounds at all nodes. -/
theorem erratum_alg1_literalTWCap_violates_upper :
    let Δ : Fin 3 → ℝ := ![0, 0, 5]
    let Θ : Fin 3 → ℝ := ![4, 4, 5]
    let w : Fin 3 → ℝ := ![0, 3, 0]
    let δLit : ℝ := min (Δ 2 - Scheduling.cumWait w 2) (Θ 0 - Scheduling.cumWait w 0)
    let wLit : Fin 3 → ℝ := Function.update w 0 (w 0 + δLit)
    let δRep : ℝ := min (Δ 2 - Scheduling.cumWait w 2) (nodeTimeWindowCap Θ w 2 0)
    let wRep : Fin 3 → ℝ := Function.update w 0 (w 0 + δRep)
    Θ 1 < Scheduling.cumWait wLit 1 ∧
      (∀ r : Fin 3, Scheduling.cumWait wRep r ≤ Θ r) := by
  intro Δ Θ w δLit wLit δRep wRep
  have hcw0 : Scheduling.cumWait w 0 = 0 := by
    rw [Scheduling.cumWait_zero]; dsimp only [w]; norm_num
  have hcw1 : Scheduling.cumWait w 1 = 3 := by
    change Scheduling.cumWait w (0 : Fin 2).succ = 3
    rw [Scheduling.cumWait_succ, Fin.castSucc_zero, Scheduling.cumWait_zero]
    dsimp only [w]; norm_num
  have hcw2 : Scheduling.cumWait w 2 = 3 := by
    change Scheduling.cumWait w (1 : Fin 2).succ = 3
    rw [Scheduling.cumWait_succ]; change Scheduling.cumWait w 1 + w 2 = 3
    rw [hcw1]; dsimp only [w]; norm_num
  have hδLit : δLit = 2 := by
    dsimp only [δLit]; rw [hcw2, hcw0]; dsimp only [Δ, Θ]; norm_num
  have hcapRep : nodeTimeWindowCap Θ w 2 0 = 1 := by
    refine le_antisymm ?_ ?_
    · have hle := nodeTimeWindowCap_le_of_mem Θ w (by decide : (0 : Fin 3) ≤ 1)
        (by decide : (1 : Fin 3) ≤ 2)
      rw [hcw1] at hle; norm_num [Θ] at hle; exact hle
    · rw [nodeTimeWindowCap_of_le Θ w (by decide : (0 : Fin 3) ≤ 2)]
      refine (Finset.le_inf'_iff _ _).mpr fun r _ ↦ ?_
      match r with
      | 0 => rw [hcw0]; dsimp only [Θ]; norm_num
      | 1 => rw [hcw1]; dsimp only [Θ]; norm_num
      | 2 => rw [hcw2]; dsimp only [Θ]; norm_num
  have hδRep : δRep = 1 := by
    dsimp only [δRep]; rw [hcw2, hcapRep]; dsimp only [Δ]; norm_num
  refine ⟨?_, ?_⟩
  · dsimp only [wLit]
    rw [Scheduling.cumWait_update_add, hcw1, hδLit]
    dsimp only [Θ]; norm_num
  · intro r
    dsimp only [wRep]
    rw [Scheduling.cumWait_update_add, hδRep]
    match r with
    | 0 => rw [hcw0]; dsimp only [Θ]; norm_num
    | 1 => rw [hcw1]; dsimp only [Θ]; norm_num
    | 2 => rw [hcw2]; dsimp only [Θ]; norm_num

/-- On a 3-node, 1-request route with unit travel times `travel = ![1, 1]`, `pickup = ![0]`,
`dropoff = ![2]`, `maxRide = ![2]` (zero excess ride-time cap), `arr = ![0, 1, 7]`, and
`dep = ![5, 6, 7]`, waiting `wFeas = ![5, 0, 0]` at pickup node `0` is `(LP2)`-feasible, yet an
inclusive active-request filter `pickup r ≤ j ∧ j ≤ dropoff r` includes request `0` at `j = 0` and
blocks waiting (`rideTimeSlack = 0`), whereas `nodeStepCap` with strict `pickup r < j` allows the
full feasible increment `5`. -/
theorem erratum_alg1_literalActiveSet_blocks_pickup :
    let arr : Fin 3 → ℝ := ![0, 1, 7]
    let dep : Fin 3 → ℝ := ![5, 6, 7]
    let service : Fin 3 → ℝ := ![0, 0, 0]
    let travel : Fin 2 → ℝ := ![1, 1]
    let pickup : Fin 1 → Fin 3 := ![0]
    let dropoff : Fin 1 → Fin 3 := ![2]
    let maxRide : Fin 1 → ℝ := ![2]
    let step := routeStep travel service
    let Δ := Scheduling.minCumWait arr step
    let Θ := Scheduling.maxCumWait arr dep step
    let cap := rideTimeWaitCap travel service pickup dropoff maxRide
    let literalActive0 :=
      Finset.univ.filter (fun r : Fin 1 ↦ pickup r ≤ (0 : Fin 3) ∧ (0 : Fin 3) ≤ dropoff r)
    let wFeas : Fin 3 → ℝ := ![5, 0, 0]
    (0 : Fin 1) ∈ literalActive0 ∧
      rideTimeSlack pickup dropoff cap 0 0 = 0 ∧
      nodeStepCap Δ Θ pickup dropoff cap 0 2 0 = 5 ∧
      IsLP2Feasible arr dep service travel pickup dropoff maxRide wFeas := by
  intro arr dep service travel pickup dropoff maxRide step Δ Θ cap literalActive0 wFeas
  have hΔ_mono : Monotone (![0, 0, 5] : Fin 3 → ℝ) := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | norm_num
  have hΘ_mono : Monotone (![5, 5, 5] : Fin 3 → ℝ) := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | norm_num
  have harr_eq : arr = fun k : Fin 3 ↦ (k.1 : ℝ) + (![0, 0, 5] : Fin 3 → ℝ) k := by
    ext k; fin_cases k <;> norm_num [arr]
  have hdep_eq : dep = fun k : Fin 3 ↦ (k.1 : ℝ) + (![5, 5, 5] : Fin 3 → ℝ) k := by
    ext k; fin_cases k <;> norm_num [dep]
  have htrav : travel = fun _ : Fin 2 ↦ (1 : ℝ) := by ext i; fin_cases i <;> rfl
  have hserv : service = fun _ : Fin 3 ↦ (0 : ℝ) := by ext i; fin_cases i <;> rfl
  have hΔ : Δ = ![0, 0, 5] := by
    ext i; dsimp only [Δ, step]; rw [htrav, hserv, harr_eq]
    exact minCumWait_unitTravel hΔ_mono rfl i
  have hΘ : Θ = ![5, 5, 5] := by
    ext i; dsimp only [Θ, step]; rw [htrav, hserv, harr_eq, hdep_eq]
    exact maxCumWait_unitTravel (Δ₀ := ![0, 0, 5]) hΘ_mono rfl i
  have hcap : cap = ![0] := by
    ext r; dsimp only [cap]; rw [htrav, hserv]
    have hmax : maxRide = fun q ↦ ((dropoff q).1 : ℝ) - ((pickup q).1 : ℝ) +
        (![0] : Fin 1 → ℝ) q := by
      ext x; fin_cases x; norm_num [maxRide, pickup, dropoff]
    rw [hmax]; exact rideTimeWaitCap_unitTravel pickup dropoff (![0] : Fin 1 → ℝ) r
  have hcw0 : ∀ i : Fin 3, Scheduling.cumWait (0 : Fin 3 → ℝ) i = 0 := fun i ↦ by
    simp [Scheduling.cumWait_def]
  have htw0 : nodeTimeWindowCap Θ 0 2 0 = 5 := by
    rw [hΘ]
    refine le_antisymm ?_ ?_
    · have hle := nodeTimeWindowCap_le_of_mem (![5, 5, 5] : Fin 3 → ℝ) 0
        (by decide : (0 : Fin 3) ≤ 0) (by decide : (0 : Fin 3) ≤ 2)
      rw [hcw0 0] at hle; norm_num at hle; exact hle
    · rw [nodeTimeWindowCap_of_le (![5, 5, 5] : Fin 3 → ℝ) 0 (by decide : (0 : Fin 3) ≤ 2)]
      refine (Finset.le_inf'_iff _ _).mpr fun r _ ↦ ?_
      rw [hcw0 r]; fin_cases r <;> norm_num
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp only [literalActive0]; simp [pickup, dropoff]
  · rw [rideTimeSlack_apply, hcap, hcw0, hcw0]; norm_num
  · rw [nodeStepCap_def]
    have hnotAct : ¬ (activeRequestsAt pickup dropoff 0).Nonempty := by
      rintro ⟨r, hr⟩
      rw [mem_activeRequestsAt_iff] at hr
      fin_cases r
      exact absurd hr.1 (by simp [pickup])
    simp only [hnotAct, ↓reduceDIte]
    rw [htw0, hΔ, hcw0 2]; norm_num
  · rw [isLP2Feasible_iff]
    change Scheduling.IsPrefixWaitFeasible Δ Θ wFeas ∧
      ∀ r : Fin 1, Scheduling.cumWait wFeas (dropoff r) -
        Scheduling.cumWait wFeas (pickup r) ≤ cap r
    have hcwF : ∀ i : Fin 3, Scheduling.cumWait wFeas i = 5 := by
      intro i; rw [Scheduling.cumWait_def, Finset.sum_filter, Fin.sum_univ_three]
      fin_cases i <;> norm_num [wFeas]
    rw [Scheduling.isPrefixWaitFeasible_iff]
    refine ⟨⟨fun i ↦ by fin_cases i <;> norm_num [wFeas], fun i ↦ ?_⟩, fun r ↦ ?_⟩
    · rw [hΔ, hΘ, hcwF i]; fin_cases i <;> norm_num
    · rw [hcwF, hcwF, hcap]; fin_cases r; norm_num

/-- On a 4-node, 3-request route (`travel = ![1, 1, 1]`, `pickup = ![0, 1, 2]`,
`dropoff = ![1, 3, 3]`, `reqLoad = ![5, 2, 1]`, `cap = ![100, 2, 10]`, `Δ = ![0, 0, 2, 4]`,
`Θ = ![0, 2, 2, 4]`) after `alg1Schedule` places `w = ![0, 0, 2, 0]` at low-load node `2` and fails
at `failIdx = 3`, detecting tight nodes via the active-request slack term
`∃ r ∈ activeRequestsAt pickup dropoff j, rideTimeSlack pickup dropoff cap w r ≤ 0` misses the
tight pickup `1 = pickup 1` and yields `nodeStepCap ≤ 0` at every selected node `j`, whereas
`tightRidePickups` selects `{1}` and `recourseStep` recovers positive capacity leading to the
`(LP2)`-feasible vector `wFeas = ![0, 2, 0, 2]`. -/
theorem erratum_algRec_activeDetection_misses_pickup :
    let arr : Fin 4 → ℝ := ![0, 1, 4, 7]
    let dep : Fin 4 → ℝ := ![0, 3, 4, 7]
    let service : Fin 4 → ℝ := ![0, 0, 0, 0]
    let travel : Fin 3 → ℝ := ![1, 1, 1]
    let pickup : Fin 3 → Fin 4 := ![0, 1, 2]
    let dropoff : Fin 3 → Fin 4 := ![1, 3, 3]
    let maxRide : Fin 3 → ℝ := ![101, 4, 11]
    let step := routeStep travel service
    let Δ := Scheduling.minCumWait arr step
    let Θ := Scheduling.maxCumWait arr dep step
    let cap := rideTimeWaitCap travel service pickup dropoff maxRide
    let w : Fin 4 → ℝ := ![0, 0, 2, 0]
    let literalActiveTight : Finset (Fin 4) :=
      Finset.univ.filter fun j ↦
        ∃ r ∈ activeRequestsAt pickup dropoff j, rideTimeSlack pickup dropoff cap w r ≤ 0
    let wFeas : Fin 4 → ℝ := ![0, 2, 0, 2]
    (1 : Fin 4) ∉ literalActiveTight ∧
      (∀ j ∈ literalActiveTight,
        nodeStepCap Δ Θ pickup dropoff cap (zeroAfter j w) 3 j ≤ 0) ∧
      tightRidePickups pickup dropoff cap w 3 = {1} ∧
      0 < nodeStepCap Δ Θ pickup dropoff cap (zeroAfter 1 w) 3 1 ∧
      IsLP2Feasible arr dep service travel pickup dropoff maxRide wFeas := by
  intro arr dep service travel pickup dropoff maxRide step Δ Θ cap w literalActiveTight wFeas
  have hΔ_mono : Monotone (![0, 0, 2, 4] : Fin 4 → ℝ) := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | norm_num
  have hΘ_mono : Monotone (![0, 2, 2, 4] : Fin 4 → ℝ) := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | norm_num
  have harr_eq : arr = fun k : Fin 4 ↦ (k.1 : ℝ) + (![0, 0, 2, 4] : Fin 4 → ℝ) k := by
    ext k; fin_cases k <;> norm_num [arr]
  have hdep_eq : dep = fun k : Fin 4 ↦ (k.1 : ℝ) + (![0, 2, 2, 4] : Fin 4 → ℝ) k := by
    ext k; fin_cases k <;> norm_num [dep]
  have htrav : travel = fun _ : Fin 3 ↦ (1 : ℝ) := by ext i; fin_cases i <;> rfl
  have hserv : service = fun _ : Fin 4 ↦ (0 : ℝ) := by ext i; fin_cases i <;> rfl
  have hΔ : Δ = ![0, 0, 2, 4] := by
    ext i; dsimp only [Δ, step]; rw [htrav, hserv, harr_eq]
    exact minCumWait_unitTravel hΔ_mono rfl i
  have hΘ : Θ = ![0, 2, 2, 4] := by
    ext i; dsimp only [Θ, step]; rw [htrav, hserv, harr_eq, hdep_eq]
    exact maxCumWait_unitTravel (Δ₀ := ![0, 0, 2, 4]) hΘ_mono rfl i
  have hcap : cap = ![100, 2, 10] := by
    ext r; dsimp only [cap]; rw [htrav, hserv]
    have hmax : maxRide = fun q ↦ ((dropoff q).1 : ℝ) - ((pickup q).1 : ℝ) +
        (![100, 2, 10] : Fin 3 → ℝ) q := by
      ext x; fin_cases x <;> norm_num [maxRide, pickup, dropoff]
    rw [hmax]; exact rideTimeWaitCap_unitTravel pickup dropoff (![100, 2, 10] : Fin 3 → ℝ) r
  have hcw : ∀ i : Fin 4, Scheduling.cumWait w i = if 2 ≤ i then 2 else 0 := by
    intro i; rw [Scheduling.cumWait_def, Finset.sum_filter, Fin.sum_univ_four]
    fin_cases i <;> norm_num [w]
  have hslack : ∀ r : Fin 3, rideTimeSlack pickup dropoff cap w r = ![100, 0, 10] r := by
    intro r; rw [rideTimeSlack_apply, hcap, hcw, hcw]
    fin_cases r <;> norm_num [pickup, dropoff]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [literalActiveTight]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_activeRequestsAt_iff, hslack]
    rintro ⟨r, ⟨hp, hd⟩, hs⟩
    fin_cases r
    · norm_num at hs
    · exact absurd hp (by simp [pickup])
    · exact absurd hp (by simp [pickup])
  · intro j hj
    dsimp only [literalActiveTight] at hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_activeRequestsAt_iff, hslack] at hj
    rcases hj with ⟨r, ⟨hp, hd⟩, hs⟩
    have hr1 : r = 1 := by
      fin_cases r
      · norm_num at hs
      · rfl
      · norm_num at hs
    subst hr1
    have hj_cases : j = 2 ∨ j = 3 := by
      fin_cases j <;> simp [pickup, dropoff] at hp hd ⊢
    rcases hj_cases with rfl | rfl
    · have hz2 : zeroAfter 2 w = w := by ext k; fin_cases k <;> simp [w]
      rw [hz2, hΘ]
      have hle := le_trans
        (nodeStepCap_le_tw Δ (![0, 2, 2, 4] : Fin 4 → ℝ) pickup dropoff cap w 3 2)
        (nodeTimeWindowCap_le_of_mem (![0, 2, 2, 4] : Fin 4 → ℝ) w le_rfl
          (by decide : (2 : Fin 4) ≤ 3))
      rw [hcw 2] at hle; norm_num at hle; exact hle
    · have hz3 : zeroAfter 3 w = w := by ext k; fin_cases k <;> simp [w]
      rw [hz3]
      have hact1 : (1 : Fin 3) ∈ activeRequestsAt pickup dropoff 3 := by
        rw [mem_activeRequestsAt_iff]; simp [pickup, dropoff]
      have hle := nodeStepCap_le_ride Δ Θ pickup dropoff cap w 3 3 hact1
      rw [hslack 1] at hle; norm_num at hle; exact hle
  · ext j
    simp only [mem_tightRidePickups_iff, Finset.mem_singleton, hslack]
    constructor
    · rintro ⟨_, r, rfl, hs⟩
      fin_cases r
      · norm_num at hs
      · simp [pickup]
      · norm_num at hs
    · rintro rfl
      exact ⟨by decide, 1, by decide, by norm_num⟩
  · have hz1 : zeroAfter 1 w = 0 := by ext k; fin_cases k <;> simp [w]
    have hcw0 : ∀ i : Fin 4, Scheduling.cumWait (0 : Fin 4 → ℝ) i = 0 := fun i ↦ by
      simp [Scheduling.cumWait_def]
    rw [hz1, nodeStepCap_def]; dsimp only
    have htw : 2 ≤ nodeTimeWindowCap Θ 0 3 1 :=
      (le_nodeTimeWindowCap_iff Θ 0 (by decide : (1 : Fin 4) ≤ 3) 2).mpr fun r h1 _ ↦ by
        rw [hΘ, hcw0]; fin_cases r <;> first | exact absurd h1 (by decide) | norm_num
    have hsh : 2 ≤ Δ 3 - Scheduling.cumWait (0 : Fin 4 → ℝ) 3 := by rw [hΔ, hcw0]; norm_num
    split_ifs with hA
    · have hge : 2 ≤ min (min (Δ 3 - Scheduling.cumWait (0 : Fin 4 → ℝ) 3)
          (nodeTimeWindowCap Θ 0 3 1))
          ((activeRequestsAt pickup dropoff 1).inf' hA (rideTimeSlack pickup dropoff cap 0)) := by
        refine le_min (le_min hsh htw) ((Finset.le_inf'_iff hA _).mpr fun r _ ↦ ?_)
        rw [rideTimeSlack_apply, hcap, hcw0, hcw0]
        fin_cases r <;> norm_num
      linarith
    · have hge : 2 ≤ min (Δ 3 - Scheduling.cumWait (0 : Fin 4 → ℝ) 3)
          (nodeTimeWindowCap Θ 0 3 1) :=
        le_min hsh htw
      linarith
  · rw [isLP2Feasible_iff]
    change Scheduling.IsPrefixWaitFeasible Δ Θ wFeas ∧
      ∀ r : Fin 3, Scheduling.cumWait wFeas (dropoff r) -
        Scheduling.cumWait wFeas (pickup r) ≤ cap r
    have hcwF : ∀ i : Fin 4, Scheduling.cumWait wFeas i = ![0, 2, 2, 4] i := by
      intro i; rw [Scheduling.cumWait_def, Finset.sum_filter, Fin.sum_univ_four]
      fin_cases i <;> norm_num [wFeas]
    rw [Scheduling.isPrefixWaitFeasible_iff]
    refine ⟨⟨fun i ↦ by fin_cases i <;> norm_num [wFeas], fun i ↦ ?_⟩, fun r ↦ ?_⟩
    · rw [hΔ, hΘ, hcwF i]; fin_cases i <;> norm_num
    · rw [hcwF, hcwF, hcap]; fin_cases r <;> norm_num [pickup, dropoff]

/-- On a 6-node, 2-request route (`travel = ![1, 1, 1, 1, 1]`, `pickup = ![1, 3]`,
`dropoff = ![5, 4]`, `cap = ![4, 2]`, `Δ = ![0, 0, 2, 2, 4, 6]`, `Θ = ![0, 2, 2, 2, 4, 6]`) with
waiting vector `w = ![0, 0, 2, 0, 2, 0]` at `failIdx = 5`, the tight pickups in increasing order
are `j_1 = 1 < j_2 = 3`. Resetting only `{j_2, ..., 5}` (`k ≥ 3`, matching the literal subscript
`j_{l+1}`) leaves `w 2 = 2` intact and forces `nodeStepCap ≤ 0` at `j_1 = 1`, whereas
`zeroAfter 1 w` resets all `k > 1`, yields positive step capacity `2 > 0` at `j_1 = 1`, and leads
to the `(LP2)`-feasible vector `wFeas = ![0, 2, 0, 0, 2, 2]`. -/
theorem erratum_algRec_literalZeroRange_blocks_recovery :
    let arr : Fin 6 → ℝ := ![0, 1, 4, 5, 8, 11]
    let dep : Fin 6 → ℝ := ![0, 3, 4, 5, 8, 11]
    let service : Fin 6 → ℝ := ![0, 0, 0, 0, 0, 0]
    let travel : Fin 5 → ℝ := ![1, 1, 1, 1, 1]
    let pickup : Fin 2 → Fin 6 := ![1, 3]
    let dropoff : Fin 2 → Fin 6 := ![5, 4]
    let maxRide : Fin 2 → ℝ := ![8, 3]
    let step := routeStep travel service
    let Δ := Scheduling.minCumWait arr step
    let Θ := Scheduling.maxCumWait arr dep step
    let cap := rideTimeWaitCap travel service pickup dropoff maxRide
    let w : Fin 6 → ℝ := ![0, 0, 2, 0, 2, 0]
    let wLitFromNextTight : Fin 6 → ℝ := fun k ↦ if k < 3 then w k else 0
    let wFeas : Fin 6 → ℝ := ![0, 2, 0, 0, 2, 2]
    tightRidePickups pickup dropoff cap w 5 = {1, 3} ∧
      nodeStepCap Δ Θ pickup dropoff cap wLitFromNextTight 5 1 ≤ 0 ∧
      nodeStepCap Δ Θ pickup dropoff cap (zeroAfter 1 w) 5 1 = 2 ∧
      recourseStep Δ Θ pickup dropoff cap w 5 = some (2, ![0, 2, 0, 0, 0, 0]) ∧
      IsLP2Feasible arr dep service travel pickup dropoff maxRide wFeas := by
  intro arr dep service travel pickup dropoff maxRide step Δ Θ cap w wLitFromNextTight wFeas
  have hΔ_mono : Monotone (![0, 0, 2, 2, 4, 6] : Fin 6 → ℝ) := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | norm_num
  have hΘ_mono : Monotone (![0, 2, 2, 2, 4, 6] : Fin 6 → ℝ) := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | norm_num
  have harr_eq : arr = fun k : Fin 6 ↦ (k.1 : ℝ) + (![0, 0, 2, 2, 4, 6] : Fin 6 → ℝ) k := by
    ext k; fin_cases k <;> norm_num [arr]
  have hdep_eq : dep = fun k : Fin 6 ↦ (k.1 : ℝ) + (![0, 2, 2, 2, 4, 6] : Fin 6 → ℝ) k := by
    ext k; fin_cases k <;> norm_num [dep]
  have htrav : travel = fun _ : Fin 5 ↦ (1 : ℝ) := by ext i; fin_cases i <;> rfl
  have hserv : service = fun _ : Fin 6 ↦ (0 : ℝ) := by ext i; fin_cases i <;> rfl
  have hΔ : Δ = ![0, 0, 2, 2, 4, 6] := by
    ext i; dsimp only [Δ, step]; rw [htrav, hserv, harr_eq]
    exact minCumWait_unitTravel hΔ_mono rfl i
  have hΘ : Θ = ![0, 2, 2, 2, 4, 6] := by
    ext i; dsimp only [Θ, step]; rw [htrav, hserv, harr_eq, hdep_eq]
    exact maxCumWait_unitTravel (Δ₀ := ![0, 0, 2, 2, 4, 6]) hΘ_mono rfl i
  have hcap : cap = ![4, 2] := by
    ext r; dsimp only [cap]; rw [htrav, hserv]
    have hmax : maxRide = fun q ↦ ((dropoff q).1 : ℝ) - ((pickup q).1 : ℝ) +
        (![4, 2] : Fin 2 → ℝ) q := by
      ext x; fin_cases x <;> norm_num [maxRide, pickup, dropoff]
    rw [hmax]; exact rideTimeWaitCap_unitTravel pickup dropoff (![4, 2] : Fin 2 → ℝ) r
  have hcw : ∀ i : Fin 6, Scheduling.cumWait w i = ![0, 0, 2, 2, 4, 4] i := by
    intro i; rw [Scheduling.cumWait_def, Finset.sum_filter, Fin.sum_univ_six]
    fin_cases i <;> norm_num [w]
  have hslack : ∀ r : Fin 2, rideTimeSlack pickup dropoff cap w r = 0 := by
    intro r; rw [rideTimeSlack_apply, hcap, hcw, hcw]
    fin_cases r <;> norm_num [pickup, dropoff]
  have htight : tightRidePickups pickup dropoff cap w 5 = {1, 3} := by
    ext j
    simp only [mem_tightRidePickups_iff, hslack, le_refl, and_true, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨_, r, rfl⟩; fin_cases r <;> simp [pickup]
    · rintro (rfl | rfl)
      · exact ⟨by decide, 0, by decide⟩
      · exact ⟨by decide, 1, by decide⟩
  have hcap_z1 : nodeStepCap Δ Θ pickup dropoff cap (zeroAfter 1 w) 5 1 = 2 := by
    have hz1 : zeroAfter 1 w = 0 := by ext k; fin_cases k <;> simp [w]
    have hcw0 : ∀ i : Fin 6, Scheduling.cumWait (0 : Fin 6 → ℝ) i = 0 := fun i ↦ by
      simp [Scheduling.cumWait_def]
    rw [hz1]
    refine le_antisymm ?_ ?_
    · rw [hΘ]
      have hle := le_trans
        (nodeStepCap_le_tw Δ (![0, 2, 2, 2, 4, 6] : Fin 6 → ℝ) pickup dropoff cap 0 5 1)
        (nodeTimeWindowCap_le_of_mem (![0, 2, 2, 2, 4, 6] : Fin 6 → ℝ) 0 le_rfl
          (by decide : (1 : Fin 6) ≤ 5))
      rw [hcw0 1] at hle; norm_num at hle; exact hle
    · rw [nodeStepCap_def]; dsimp only
      have htw : 2 ≤ nodeTimeWindowCap Θ 0 5 1 :=
        (le_nodeTimeWindowCap_iff Θ 0 (by decide : (1 : Fin 6) ≤ 5) 2).mpr fun r h1 _ ↦ by
          rw [hΘ, hcw0]; fin_cases r <;> first | exact absurd h1 (by decide) | norm_num
      have hsh : 2 ≤ Δ 5 - Scheduling.cumWait (0 : Fin 6 → ℝ) 5 := by rw [hΔ, hcw0]; norm_num
      have hnotAct : ¬ (activeRequestsAt pickup dropoff 1).Nonempty := by
        rintro ⟨r, hr⟩; rw [mem_activeRequestsAt_iff] at hr
        fin_cases r <;> exact absurd hr.1 (by simp [pickup])
      simp only [hnotAct, ↓reduceDIte]
      exact le_min hsh htw
  refine ⟨htight, ?_, hcap_z1, ?_, ?_⟩
  · have hwLit : wLitFromNextTight = ![0, 0, 2, 0, 0, 0] := by
      ext k; fin_cases k <;> simp [wLitFromNextTight, w]
    have hcwLit2 : Scheduling.cumWait (![0, 0, 2, 0, 0, 0] : Fin 6 → ℝ) 2 = 2 := by
      rw [Scheduling.cumWait_def, Finset.sum_filter, Fin.sum_univ_six]; norm_num
    rw [hwLit, hΘ]
    have hle := le_trans
      (nodeStepCap_le_tw Δ (![0, 2, 2, 2, 4, 6] : Fin 6 → ℝ) pickup dropoff cap
        ![0, 0, 2, 0, 0, 0] 5 1)
      (nodeTimeWindowCap_le_of_mem (![0, 2, 2, 2, 4, 6] : Fin 6 → ℝ) ![0, 0, 2, 0, 0, 0]
        (by decide : (1 : Fin 6) ≤ 2) (by decide : (2 : Fin 6) ≤ 5))
    rw [hcwLit2] at hle; norm_num at hle; exact hle
  · rw [recourseStep_def, htight]
    have hsort : ({1, 3} : Finset (Fin 6)).sort (· ≤ ·) = [1, 3] := by
      have htf : ([1, 3] : List (Fin 6)).toFinset = {1, 3} := by decide
      rw [← htf]
      exact (List.toFinset_sort (· ≤ ·) (by decide)).mpr (by decide)
    rw [hsort, recourseTryCandidates_cons]
    simp only [show (1 : Fin 6) < 5 by decide, ↓reduceDIte, hcap_z1,
      show (0 : ℝ) < 2 by norm_num, ↓reduceIte, Option.some.injEq, Prod.mk.injEq]
    refine ⟨rfl, ?_⟩
    ext k; fin_cases k <;> simp [zeroAfter_def, w]
  · rw [isLP2Feasible_iff]
    change Scheduling.IsPrefixWaitFeasible Δ Θ wFeas ∧
      ∀ r : Fin 2, Scheduling.cumWait wFeas (dropoff r) -
        Scheduling.cumWait wFeas (pickup r) ≤ cap r
    have hcwF : ∀ i : Fin 6, Scheduling.cumWait wFeas i = ![0, 2, 2, 2, 4, 6] i := by
      intro i; rw [Scheduling.cumWait_def, Finset.sum_filter, Fin.sum_univ_six]
      fin_cases i <;> norm_num [wFeas]
    rw [Scheduling.isPrefixWaitFeasible_iff]
    refine ⟨⟨fun i ↦ by fin_cases i <;> norm_num [wFeas], fun i ↦ ?_⟩, fun r ↦ ?_⟩
    · rw [hΔ, hΘ, hcwF i]; fin_cases i <;> norm_num
    · rw [hcwF, hcwF, hcap]; fin_cases r <;> norm_num [pickup, dropoff]

end Section3Errata

/-! ### Section 4 (`\label{battery}`) errata counterexamples -/

section Section4Errata

/-- On a 2-node route with charging station `0`, `initBattery = 4`, `batteryCap = 6`,
`chargeRate = ![1 / 2]`, `discharge = ![1]`, `travel = ![1]`, and schedule `T = ![0, 5]` with
charging duration `E = ![4]` and battery inventory `B = ![4, 5]`, `IsBatteryFeasible` holds
(`B 0 + chargeRate 0 * E 0 = 6 ≤ 6`), whereas updating battery level by `B 0 + E 0 = 8` without
multiplying by `chargeRate 0` exceeds `batteryCap = 6` and disagrees with
`B 1 + discharge 0 = 6`. -/
theorem erratum_alg2_missingAlpha :
    let stations : Finset (Fin 1) := {0}
    let initBattery : ℝ := 4
    let batteryCap : ℝ := 6
    let minEndRatio : ℝ := 0
    let travel : Fin 1 → ℝ := ![1]
    let discharge : Fin 1 → ℝ := ![1]
    let chargeRate : Fin 1 → ℝ := ![1 / 2]
    let T : Fin 2 → ℝ := ![0, 5]
    let B : Fin 2 → ℝ := ![4, 5]
    let E : Fin 1 → ℝ := ![4]
    IsBatteryFeasible stations initBattery batteryCap minEndRatio travel discharge chargeRate
        T B E ∧
      batteryCap < B 0 + E 0 ∧
      B 0 + E 0 ≠ B 1 + discharge 0 := by
  intro stations initBattery batteryCap minEndRatio travel discharge chargeRate T B E
  refine ⟨?_, ?_, ?_⟩
  · rw [isBatteryFeasible_iff]
    refine ⟨rfl, fun i hi ↦ ?_, fun s hs ↦ ?_, fun s hs ↦ ?_, ?_, fun s hs ↦ ?_, fun i ↦ ?_,
      fun s hs ↦ ?_⟩
    · match i with
      | 0 => exact absurd (Finset.mem_singleton_self 0) hi
    · match s with
      | 0 => dsimp only [B, chargeRate, E, discharge]; norm_num
    · match s with
      | 0 => dsimp only [B, chargeRate, E, batteryCap]; norm_num
    · dsimp only [minEndRatio, batteryCap, B]; norm_num
    · match s with
      | 0 => dsimp only [E, T, travel]; norm_num
    · match i with
      | 0 => dsimp only [B]; norm_num
      | 1 => dsimp only [B]; norm_num
    · match s with
      | 0 => dsimp only [E]; norm_num
  · dsimp only [batteryCap, B, E]; norm_num
  · dsimp only [B, E, discharge]; norm_num

/-- On a 2-node, 1-request route with `arr = ![0, 0]`, `dep = ![0, 5]`, `travel = ![3]`,
`service = ![0, 0]`, and charging station `0`, `latestStart 1 - earliestStart 0 = 5`, yet every
`IsEADARPFeasible` solution must satisfy `E 0 ≤ 2 < 5` because arc travel time `travel 0 = 3` is
subtracted from `T 1 - T 0`. -/
theorem erratum_alg2_chargingCap_exceeds_travel :
    let arr : Fin 2 → ℝ := ![0, 0]
    let dep : Fin 2 → ℝ := ![0, 5]
    let service : Fin 2 → ℝ := ![0, 0]
    let travel : Fin 1 → ℝ := ![3]
    let pickup : Fin 1 → Fin 2 := ![0]
    let dropoff : Fin 1 → Fin 2 := ![1]
    let maxRide : Fin 1 → ℝ := ![100]
    let stations : Finset (Fin 1) := {0}
    let step := routeStep travel service
    let literalBound : ℝ :=
      Scheduling.latestStart dep step 1 - Scheduling.earliestStart arr step 0
    literalBound = 5 ∧
      ∀ (initBattery batteryCap minEndRatio : ℝ) (discharge chargeRate : Fin 1 → ℝ)
        (T B : Fin 2 → ℝ) (E : Fin 1 → ℝ),
        IsEADARPFeasible arr dep service travel pickup dropoff maxRide
          stations initBattery batteryCap minEndRatio discharge chargeRate T B E →
        E 0 ≤ 2 ∧ E 0 < literalBound := by
  intro arr dep service travel pickup dropoff maxRide stations step literalBound
  have hlit : literalBound = 5 := by
    dsimp only [literalBound]
    rw [show (1 : Fin 2) = Fin.last 1 from rfl, Scheduling.latestStart_last,
      Scheduling.earliestStart_zero]
    dsimp only [arr, dep]; norm_num
  refine ⟨hlit, fun initBattery batteryCap minEndRatio discharge chargeRate T B E hfeas ↦ ?_⟩
  rw [isEADARPFeasible_iff, isLP1Feasible_iff, Scheduling.isRouteTimeFeasible_iff,
    isBatteryFeasible_iff] at hfeas
  have hT0 : (0 : ℝ) ≤ T 0 := by simpa [arr] using (hfeas.1.1.2 0).1
  have hT1 : T 1 ≤ 5 := by simpa [dep] using (hfeas.1.1.2 1).2
  have hE0 : E 0 = T 1 - 3 - T 0 := by
    simpa [travel] using hfeas.2.2.2.2.2.2.1 0 (Finset.mem_singleton_self 0)
  refine ⟨by linarith, by rw [hlit]; linarith⟩

/-- On a 2-node route with no charging stations, `initBattery = 5`, `discharge = ![2]`,
`batteryCap = 10`, and `minEndRatio = 1 / 2`, the battery trajectory `B = ![5, 3]` is nonnegative
at every node, yet `B (Fin.last 1) = 3 < 5 = minEndRatio * batteryCap`, so `IsBatteryFeasible`
fails when the terminal battery floor is omitted. -/
theorem erratum_alg2_omits_terminalCheck :
    let stations : Finset (Fin 1) := ∅
    let initBattery : ℝ := 5
    let batteryCap : ℝ := 10
    let minEndRatio : ℝ := 1 / 2
    let travel : Fin 1 → ℝ := ![1]
    let discharge : Fin 1 → ℝ := ![2]
    let chargeRate : Fin 1 → ℝ := ![1]
    let T : Fin 2 → ℝ := ![0, 1]
    let E : Fin 1 → ℝ := ![0]
    let B := batteryTrajectory stations initBattery discharge chargeRate E
    (∀ i : Fin 2, 0 ≤ B i) ∧
      B (Fin.last 1) < minEndRatio * batteryCap ∧
      ¬ IsBatteryFeasible stations initBattery batteryCap minEndRatio travel discharge chargeRate
          T B E := by
  intro stations initBattery batteryCap minEndRatio travel discharge chargeRate T E B
  have hB0 : B 0 = 5 := by
    dsimp only [B]; rw [batteryTrajectory_zero]
  have hB1 : B 1 = 3 := by
    dsimp only [B]
    change batteryTrajectory stations initBattery discharge chargeRate E (0 : Fin 1).succ = 3
    rw [batteryTrajectory_def, cumRecharge_empty, cumDischarge_succ, Fin.castSucc_zero,
      cumDischarge_zero]
    dsimp only [initBattery, discharge]; norm_num
  refine ⟨?_, ?_, ?_⟩
  · intro i
    match i with
    | 0 => rw [hB0]; norm_num
    | 1 => rw [hB1]; norm_num
  · change B 1 < minEndRatio * batteryCap
    rw [hB1]; dsimp only [minEndRatio, batteryCap]; norm_num
  · intro hfeas
    rw [isBatteryFeasible_iff] at hfeas
    have hterm := hfeas.2.2.2.2.1
    change minEndRatio * batteryCap ≤ B 1 at hterm
    rw [hB1] at hterm
    dsimp only [minEndRatio, batteryCap] at hterm
    norm_num at hterm

end Section4Errata

end Papers.arxiv_2211_07347
