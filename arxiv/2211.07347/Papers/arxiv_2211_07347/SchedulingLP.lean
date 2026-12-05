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

public import PaperLib.Optimization.Scheduling.RouteTiming

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases

/-!
# Excess Ride-Time Scheduling LP Formulations for Dial-a-Ride Routes

Formalization of the fixed-sequence dial-a-ride scheduling linear programs `(LP1)` and `(LP2)`
from Section 2 (`\label{problem_def}`) of Claudia Bongiovanni, Nikolas Geroliminis, and Mor Kaspi,
*A ride time-oriented scheduling algorithm for dial-a-ride problems* (arXiv:2211.07347), built on
the reusable fixed-sequence route timing and prefix-wait optimization framework in
`PaperLib.Optimization.Scheduling.RouteTiming`.

## Main declarations

All declarations live in `namespace Papers.«arxiv-2211.07347»`:

- **Step durations & excess ride times**: `routeStep`, `routeStep_nonneg`, `excessRideTime`,
  `totalExcessRideTime`, `weightedExcessRideTime`.
- **LP1 formulation & tightening**: `IsLP1Feasible`, `isLP1Feasible_iff_tightened`.
- **Onboard loads & double-sum exchange**: `activeRequestsAt`, `onboardLoad`,
  `onboardLoad_nonneg`, `onboardCount`, `onboardCount_nonneg`, `nodeLoadAt`,
  `onboardLoad_eq_sum_nodeLoad`, `sum_weightedExcessWait_eq`, `sum_unitExcessWait_eq`.
- **LP2 formulation & wait-cap bounds**: `rideTimeWaitCap`, `rideTimeWaitCap_eq_sub_sums`,
  `IsLP2Feasible`.
- **LP1/LP2 equivalence & greedy optimality**: `isLP1Feasible_scheduleOfWait_iff`,
  `isLP2Feasible_waitOfSchedule_iff`, `weightedExcessRideTime_scheduleOfWait`,
  `totalExcessRideTime_scheduleOfWait`, `lp1_optimal_iff_lp2_optimal`,
  `lp1_unit_optimal_iff_lp2_optimal`, `minCumWait_last_le_sum_of_isLP2Feasible`,
  `greedyPrefixWait_lp2_optimal_of_rideTime_nonbinding`,
  `greedyPrefixWait_lp1_optimal_of_rideTime_nonbinding`,
  `greedyPrefixWait_unit_lp2_optimal_of_rideTime_nonbinding`,
  `greedyPrefixWait_unit_lp1_optimal_of_rideTime_nonbinding`.
- **Non-vacuity & sharpness witnesses**: `darpLP_feasible_optimal_witness_fin6`,
  `darpLP_rideTime_infeasible_witness_fin4`.

## Source correspondence

Corresponds to Section 2 (`\label{problem_def}`, lines 130–238) of
`template.tex` (arXiv:2211.07347):

- `\label{eq:1b}`, `\label{eq:2b}`, `\label{eq:3b}`, `\label{eq:3c}`: `excessRideTime`,
  `totalExcessRideTime`, `routeStep`, `IsLP1Feasible`.
- `\label{eq:3d}`, `\label{eq:3e}`, `\label{eq:3f}`: `isLP1Feasible_iff_tightened` via
  `Scheduling.earliestStart` and `Scheduling.latestStart`.
- `\label{eq:1d}`, `\label{eq:3i}`, `\label{eq:3l}`: `activeRequestsAt`, `onboardLoad`,
  `onboardCount`, `nodeLoadAt`, `onboardLoad_eq_sum_nodeLoad`, `sum_weightedExcessWait_eq`,
  `sum_unitExcessWait_eq`, `weightedExcessRideTime_scheduleOfWait`,
  `totalExcessRideTime_scheduleOfWait`.
- `\label{eq:1c}`, `\label{eq:2dd}`, `\label{eq:3dd}`, `\label{eq:3ee}`: `rideTimeWaitCap`,
  `rideTimeWaitCap_eq_sub_sums`, `IsLP2Feasible`, `isLP1Feasible_scheduleOfWait_iff`,
  `isLP2Feasible_waitOfSchedule_iff`, `lp1_optimal_iff_lp2_optimal`,
  `lp1_unit_optimal_iff_lp2_optimal`, `minCumWait_last_le_sum_of_isLP2Feasible`.
-/

@[expose] public section

namespace Papers.arxiv_2211_07347

/-! ### Step durations, excess ride times, and LP1 feasibility -/

section ProblemDef

/-- Total deterministic step duration between consecutive route nodes `i` and `i + 1`, equal to
the arc travel time `travel i` plus the node service duration `service i.castSucc`. -/
def routeStep {m : ℕ} (travel : Fin m → ℝ) (service : Fin (m + 1) → ℝ) (i : Fin m) : ℝ :=
  travel i + service i.castSucc

lemma routeStep_def {m : ℕ} (travel : Fin m → ℝ) (service : Fin (m + 1) → ℝ) (i : Fin m) :
    routeStep travel service i = travel i + service i.castSucc := rfl

@[simp, grind =]
lemma routeStep_apply {m : ℕ} (travel : Fin m → ℝ) (service : Fin (m + 1) → ℝ) (i : Fin m) :
    routeStep travel service i = travel i + service i.castSucc := rfl

/-- Step durations `routeStep travel service` are everywhere nonnegative when travel times and
service durations are nonnegative. -/
theorem routeStep_nonneg {m : ℕ} {travel : Fin m → ℝ} {service : Fin (m + 1) → ℝ}
    (htravel : ∀ i, 0 ≤ travel i) (hservice : ∀ i, 0 ≤ service i) (i : Fin m) :
    0 ≤ routeStep travel service i := by
  rw [routeStep_apply]
  exact add_nonneg (htravel i) (hservice i.castSucc)

/-- Excess ride time of request `r` under schedule `T`: actual ride time
`T (dropoff r) - T (pickup r) - service (pickup r)` minus direct travel time `directTravel r`. -/
def excessRideTime {m n : ℕ} (service : Fin (m + 1) → ℝ)
    (pickup dropoff : Fin n → Fin (m + 1)) (directTravel : Fin n → ℝ)
    (T : Fin (m + 1) → ℝ) (r : Fin n) : ℝ :=
  T (dropoff r) - T (pickup r) - service (pickup r) - directTravel r

lemma excessRideTime_def {m n : ℕ} (service : Fin (m + 1) → ℝ)
    (pickup dropoff : Fin n → Fin (m + 1)) (directTravel : Fin n → ℝ)
    (T : Fin (m + 1) → ℝ) (r : Fin n) :
    excessRideTime service pickup dropoff directTravel T r =
      T (dropoff r) - T (pickup r) - service (pickup r) - directTravel r := rfl

@[simp, grind =]
lemma excessRideTime_apply {m n : ℕ} (service : Fin (m + 1) → ℝ)
    (pickup dropoff : Fin n → Fin (m + 1)) (directTravel : Fin n → ℝ)
    (T : Fin (m + 1) → ℝ) (r : Fin n) :
    excessRideTime service pickup dropoff directTravel T r =
      T (dropoff r) - T (pickup r) - service (pickup r) - directTravel r := rfl

/-- Total excess ride time summed across all requests `r : Fin n`. -/
def totalExcessRideTime {m n : ℕ} (service : Fin (m + 1) → ℝ)
    (pickup dropoff : Fin n → Fin (m + 1)) (directTravel : Fin n → ℝ)
    (T : Fin (m + 1) → ℝ) : ℝ :=
  ∑ r : Fin n, excessRideTime service pickup dropoff directTravel T r

lemma totalExcessRideTime_def {m n : ℕ} (service : Fin (m + 1) → ℝ)
    (pickup dropoff : Fin n → Fin (m + 1)) (directTravel : Fin n → ℝ)
    (T : Fin (m + 1) → ℝ) :
    totalExcessRideTime service pickup dropoff directTravel T =
      ∑ r : Fin n, excessRideTime service pickup dropoff directTravel T r := rfl

@[simp, grind =]
lemma totalExcessRideTime_apply {m n : ℕ} (service : Fin (m + 1) → ℝ)
    (pickup dropoff : Fin n → Fin (m + 1)) (directTravel : Fin n → ℝ)
    (T : Fin (m + 1) → ℝ) :
    totalExcessRideTime service pickup dropoff directTravel T =
      ∑ r : Fin n, excessRideTime service pickup dropoff directTravel T r := rfl

/-- Load-weighted excess ride time summed across all requests `r : Fin n`. -/
def weightedExcessRideTime {m n : ℕ} (service : Fin (m + 1) → ℝ)
    (pickup dropoff : Fin n → Fin (m + 1)) (directTravel reqLoad : Fin n → ℝ)
    (T : Fin (m + 1) → ℝ) : ℝ :=
  ∑ r : Fin n, reqLoad r * excessRideTime service pickup dropoff directTravel T r

lemma weightedExcessRideTime_def {m n : ℕ} (service : Fin (m + 1) → ℝ)
    (pickup dropoff : Fin n → Fin (m + 1)) (directTravel reqLoad : Fin n → ℝ)
    (T : Fin (m + 1) → ℝ) :
    weightedExcessRideTime service pickup dropoff directTravel reqLoad T =
      ∑ r : Fin n, reqLoad r * excessRideTime service pickup dropoff directTravel T r := rfl

@[simp, grind =]
lemma weightedExcessRideTime_apply {m n : ℕ} (service : Fin (m + 1) → ℝ)
    (pickup dropoff : Fin n → Fin (m + 1)) (directTravel reqLoad : Fin n → ℝ)
    (T : Fin (m + 1) → ℝ) :
    weightedExcessRideTime service pickup dropoff directTravel reqLoad T =
      ∑ r : Fin n, reqLoad r * excessRideTime service pickup dropoff directTravel T r := rfl

lemma totalExcessRideTime_eq_weightedExcessRideTime {m n : ℕ} (service : Fin (m + 1) → ℝ)
    (pickup dropoff : Fin n → Fin (m + 1)) (directTravel : Fin n → ℝ)
    (T : Fin (m + 1) → ℝ) :
    totalExcessRideTime service pickup dropoff directTravel T =
      weightedExcessRideTime service pickup dropoff directTravel (fun _ ↦ 1) T := by
  simp [totalExcessRideTime_apply, weightedExcessRideTime_apply]

/-- Feasibility predicate for the start-time scheduling linear program `(LP1)`: consecutive
precedence and time-window feasibility along `routeStep travel service`, together with maximum
ride-time bounds for every request. -/
def IsLP1Feasible {m n : ℕ} (arr dep service : Fin (m + 1) → ℝ) (travel : Fin m → ℝ)
    (pickup dropoff : Fin n → Fin (m + 1)) (maxRide : Fin n → ℝ)
    (T : Fin (m + 1) → ℝ) : Prop :=
  Scheduling.IsRouteTimeFeasible arr dep (routeStep travel service) T ∧
    ∀ r : Fin n, T (dropoff r) - T (pickup r) - service (pickup r) ≤ maxRide r

lemma isLP1Feasible_def {m n : ℕ} (arr dep service : Fin (m + 1) → ℝ) (travel : Fin m → ℝ)
    (pickup dropoff : Fin n → Fin (m + 1)) (maxRide : Fin n → ℝ)
    (T : Fin (m + 1) → ℝ) :
    IsLP1Feasible arr dep service travel pickup dropoff maxRide T =
      (Scheduling.IsRouteTimeFeasible arr dep (routeStep travel service) T ∧
        ∀ r : Fin n, T (dropoff r) - T (pickup r) - service (pickup r) ≤ maxRide r) := rfl

@[simp, grind =]
lemma isLP1Feasible_iff {m n : ℕ} (arr dep service : Fin (m + 1) → ℝ) (travel : Fin m → ℝ)
    (pickup dropoff : Fin n → Fin (m + 1)) (maxRide : Fin n → ℝ)
    (T : Fin (m + 1) → ℝ) :
    IsLP1Feasible arr dep service travel pickup dropoff maxRide T ↔
      Scheduling.IsRouteTimeFeasible arr dep (routeStep travel service) T ∧
        ∀ r : Fin n, T (dropoff r) - T (pickup r) - service (pickup r) ≤ maxRide r := Iff.rfl

/-- Tightened-window characterization of `(LP1)` feasibility replacing `[arr i, dep i]` by
`[Scheduling.earliestStart arr (routeStep travel service) i,
Scheduling.latestStart dep (routeStep travel service) i]`. -/
theorem isLP1Feasible_iff_tightened {m n : ℕ} (arr dep service : Fin (m + 1) → ℝ)
    (travel : Fin m → ℝ) (pickup dropoff : Fin n → Fin (m + 1))
    (maxRide : Fin n → ℝ) (T : Fin (m + 1) → ℝ) :
    IsLP1Feasible arr dep service travel pickup dropoff maxRide T ↔
      (∀ i : Fin m, T i.castSucc + routeStep travel service i ≤ T i.succ) ∧
        (∀ i, Scheduling.earliestStart arr (routeStep travel service) i ≤ T i ∧
          T i ≤ Scheduling.latestStart dep (routeStep travel service) i) ∧
        (∀ r : Fin n, T (dropoff r) - T (pickup r) - service (pickup r) ≤ maxRide r) := by
  rw [isLP1Feasible_iff, Scheduling.isRouteTimeFeasible_iff_tightened, and_assoc]

end ProblemDef

/-! ### Active requests, onboard loads, and double-sum exchange -/

section OnboardLoads

/-- Finset of requests active while the vehicle arrives at or waits at route node `k`:
those `r` with `pickup r < k` and `k ≤ dropoff r`. -/
def activeRequestsAt {m n : ℕ} (pickup dropoff : Fin n → Fin (m + 1))
    (k : Fin (m + 1)) : Finset (Fin n) :=
  Finset.univ.filter fun r ↦ pickup r < k ∧ k ≤ dropoff r

lemma activeRequestsAt_def {m n : ℕ} (pickup dropoff : Fin n → Fin (m + 1))
    (k : Fin (m + 1)) :
    activeRequestsAt pickup dropoff k =
      Finset.univ.filter fun r ↦ pickup r < k ∧ k ≤ dropoff r := rfl

@[simp, grind =]
lemma mem_activeRequestsAt_iff {m n : ℕ} (pickup dropoff : Fin n → Fin (m + 1))
    (k : Fin (m + 1)) (r : Fin n) :
    r ∈ activeRequestsAt pickup dropoff k ↔ pickup r < k ∧ k ≤ dropoff r := by
  simp [activeRequestsAt]

/-- Total onboard load carried by the vehicle upon arrival at node `k`. -/
def onboardLoad {m n : ℕ} (pickup dropoff : Fin n → Fin (m + 1))
    (reqLoad : Fin n → ℝ) (k : Fin (m + 1)) : ℝ :=
  ∑ r ∈ activeRequestsAt pickup dropoff k, reqLoad r

lemma onboardLoad_def {m n : ℕ} (pickup dropoff : Fin n → Fin (m + 1))
    (reqLoad : Fin n → ℝ) (k : Fin (m + 1)) :
    onboardLoad pickup dropoff reqLoad k =
      ∑ r ∈ activeRequestsAt pickup dropoff k, reqLoad r := rfl

@[simp, grind =]
lemma onboardLoad_apply {m n : ℕ} (pickup dropoff : Fin n → Fin (m + 1))
    (reqLoad : Fin n → ℝ) (k : Fin (m + 1)) :
    onboardLoad pickup dropoff reqLoad k =
      ∑ r ∈ activeRequestsAt pickup dropoff k, reqLoad r := rfl

/-- Onboard load is nonnegative when every request has nonnegative load. -/
theorem onboardLoad_nonneg {m n : ℕ} (pickup dropoff : Fin n → Fin (m + 1))
    {reqLoad : Fin n → ℝ} (hload : ∀ r, 0 ≤ reqLoad r) (k : Fin (m + 1)) :
    0 ≤ onboardLoad pickup dropoff reqLoad k := by
  rw [onboardLoad_apply]
  exact Finset.sum_nonneg fun r _ ↦ hload r

/-- Number of onboard requests (unit-load onboard count) upon arrival at node `k`. -/
def onboardCount {m n : ℕ} (pickup dropoff : Fin n → Fin (m + 1))
    (k : Fin (m + 1)) : ℝ :=
  onboardLoad pickup dropoff (fun _ ↦ 1) k

lemma onboardCount_def {m n : ℕ} (pickup dropoff : Fin n → Fin (m + 1))
    (k : Fin (m + 1)) :
    onboardCount pickup dropoff k = onboardLoad pickup dropoff (fun _ ↦ 1) k := rfl

@[simp, grind =]
lemma onboardCount_apply {m n : ℕ} (pickup dropoff : Fin n → Fin (m + 1))
    (k : Fin (m + 1)) :
    onboardCount pickup dropoff k = onboardLoad pickup dropoff (fun _ ↦ 1) k := rfl

/-- Unit-load onboard count is nonnegative at every route node. -/
theorem onboardCount_nonneg {m n : ℕ} (pickup dropoff : Fin n → Fin (m + 1))
    (k : Fin (m + 1)) : 0 ≤ onboardCount pickup dropoff k := by
  rw [onboardCount_apply]
  exact onboardLoad_nonneg pickup dropoff (fun _ ↦ zero_le_one) k

/-- Net load change at route node `j`: total load picked up at `j` minus total load dropped off
at `j`. -/
def nodeLoadAt {m n : ℕ} (pickup dropoff : Fin n → Fin (m + 1))
    (reqLoad : Fin n → ℝ) (j : Fin (m + 1)) : ℝ :=
  (∑ r : Fin n with pickup r = j, reqLoad r) - ∑ r : Fin n with dropoff r = j, reqLoad r

lemma nodeLoadAt_def {m n : ℕ} (pickup dropoff : Fin n → Fin (m + 1))
    (reqLoad : Fin n → ℝ) (j : Fin (m + 1)) :
    nodeLoadAt pickup dropoff reqLoad j =
      (∑ r : Fin n with pickup r = j, reqLoad r) -
        ∑ r : Fin n with dropoff r = j, reqLoad r := rfl

@[simp, grind =]
lemma nodeLoadAt_apply {m n : ℕ} (pickup dropoff : Fin n → Fin (m + 1))
    (reqLoad : Fin n → ℝ) (j : Fin (m + 1)) :
    nodeLoadAt pickup dropoff reqLoad j =
      (∑ r : Fin n with pickup r = j, reqLoad r) -
        ∑ r : Fin n with dropoff r = j, reqLoad r := rfl

private lemma sum_lt_fiberwise {m n : ℕ} (f : Fin n → Fin (m + 1))
    (g : Fin n → ℝ) (k : Fin (m + 1)) :
    ∑ j : Fin (m + 1) with j < k, ∑ r : Fin n with f r = j, g r =
      ∑ r : Fin n with f r < k, g r := by
  calc
    ∑ j : Fin (m + 1) with j < k, ∑ r : Fin n with f r = j, g r
      = ∑ j : Fin (m + 1), ∑ r : Fin n,
          if j < k then (if f r = j then g r else 0) else 0 := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.sum_filter]
        split_ifs <;> simp
    _ = ∑ r : Fin n, ∑ j : Fin (m + 1),
          if j < k then (if f r = j then g r else 0) else 0 := Finset.sum_comm
    _ = ∑ r : Fin n with f r < k, g r := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [Finset.sum_eq_single (f r)]
        · simp
        · intro j _ hjne
          simp [hjne.symm]
        · intro hmem
          exact absurd (Finset.mem_univ (f r)) hmem

/-- Under pickup-before-dropoff precedence (`∀ r, pickup r < dropoff r`), the onboard load at
node `k` equals the cumulative sum of net node load changes strictly prior to `k`. -/
theorem onboardLoad_eq_sum_nodeLoad {m n : ℕ} (pickup dropoff : Fin n → Fin (m + 1))
    (reqLoad : Fin n → ℝ) (hprec : ∀ r, pickup r < dropoff r) (k : Fin (m + 1)) :
    onboardLoad pickup dropoff reqLoad k =
      ∑ j : Fin (m + 1) with j < k, nodeLoadAt pickup dropoff reqLoad j := by
  have hsub : (Finset.univ.filter fun r : Fin n ↦ pickup r < k) =
      activeRequestsAt pickup dropoff k ∪
        (Finset.univ.filter fun r : Fin n ↦ dropoff r < k) := by
    ext r
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      mem_activeRequestsAt_iff]
    constructor
    · intro hpk
      rcases le_or_gt k (dropoff r) with hkd | hdk
      · exact Or.inl ⟨hpk, hkd⟩
      · exact Or.inr hdk
    · rintro (⟨hpk, _⟩ | hdk)
      · exact hpk
      · exact lt_trans (hprec r) hdk
  have hdisj : Disjoint (activeRequestsAt pickup dropoff k)
      (Finset.univ.filter fun r : Fin n ↦ dropoff r < k) := by
    rw [Finset.disjoint_left]
    intro r hr1 hr2
    rw [mem_activeRequestsAt_iff] at hr1
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr2
    exact not_lt_of_ge hr1.2 hr2
  simp_rw [nodeLoadAt_apply]
  rw [Finset.sum_sub_distrib, sum_lt_fiberwise pickup reqLoad k,
    sum_lt_fiberwise dropoff reqLoad k, hsub, Finset.sum_union hdisj,
    onboardLoad_apply, add_sub_cancel_right]

/-- Double-sum exchange relating load-weighted per-request wait sums to onboard-load-weighted
per-node waiting times. -/
theorem sum_weightedExcessWait_eq {m n : ℕ} (pickup dropoff : Fin n → Fin (m + 1))
    (reqLoad : Fin n → ℝ) (w : Fin (m + 1) → ℝ) :
    ∑ r : Fin n, reqLoad r *
        (∑ j : Fin (m + 1) with pickup r < j ∧ j ≤ dropoff r, w j) =
      ∑ j : Fin (m + 1), onboardLoad pickup dropoff reqLoad j * w j := by
  calc
    ∑ r : Fin n, reqLoad r *
        (∑ j : Fin (m + 1) with pickup r < j ∧ j ≤ dropoff r, w j)
      = ∑ r : Fin n, ∑ j : Fin (m + 1),
          if pickup r < j ∧ j ≤ dropoff r then reqLoad r * w j else 0 := by
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [Finset.sum_filter, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        split_ifs <;> ring
    _ = ∑ j : Fin (m + 1), ∑ r : Fin n,
          if pickup r < j ∧ j ≤ dropoff r then reqLoad r * w j else 0 := Finset.sum_comm
    _ = ∑ j : Fin (m + 1), onboardLoad pickup dropoff reqLoad j * w j := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [onboardLoad_apply, activeRequestsAt_def, Finset.sum_filter, Finset.sum_mul]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        split_ifs <;> ring

/-- Unit-load double-sum exchange relating unweighted per-request wait sums to
onboard-count-weighted per-node waiting times. -/
theorem sum_unitExcessWait_eq {m n : ℕ} (pickup dropoff : Fin n → Fin (m + 1))
    (w : Fin (m + 1) → ℝ) :
    ∑ r : Fin n, ∑ j : Fin (m + 1) with pickup r < j ∧ j ≤ dropoff r, w j =
      ∑ j : Fin (m + 1), onboardCount pickup dropoff j * w j := by
  have h := sum_weightedExcessWait_eq pickup dropoff (fun _ ↦ 1) w
  simpa [onboardCount_apply] using h

end OnboardLoads

/-! ### Ride-time waiting capacities and LP2 formulation -/

section LP2Formulation

/-- Maximum cumulative waiting time permitted during request `r`'s ride: maximum ride time
`maxRide r` minus deterministic in-vehicle travel and intermediate service duration. -/
def rideTimeWaitCap {m n : ℕ} (travel : Fin m → ℝ) (service : Fin (m + 1) → ℝ)
    (pickup dropoff : Fin n → Fin (m + 1)) (maxRide : Fin n → ℝ) (r : Fin n) : ℝ :=
  maxRide r -
    (Scheduling.cumStep (routeStep travel service) (dropoff r) -
      Scheduling.cumStep (routeStep travel service) (pickup r) - service (pickup r))

lemma rideTimeWaitCap_def {m n : ℕ} (travel : Fin m → ℝ) (service : Fin (m + 1) → ℝ)
    (pickup dropoff : Fin n → Fin (m + 1)) (maxRide : Fin n → ℝ) (r : Fin n) :
    rideTimeWaitCap travel service pickup dropoff maxRide r =
      maxRide r -
        (Scheduling.cumStep (routeStep travel service) (dropoff r) -
          Scheduling.cumStep (routeStep travel service) (pickup r) - service (pickup r)) := rfl

@[simp, grind =]
lemma rideTimeWaitCap_apply {m n : ℕ} (travel : Fin m → ℝ) (service : Fin (m + 1) → ℝ)
    (pickup dropoff : Fin n → Fin (m + 1)) (maxRide : Fin n → ℝ) (r : Fin n) :
    rideTimeWaitCap travel service pickup dropoff maxRide r =
      maxRide r -
        (Scheduling.cumStep (routeStep travel service) (dropoff r) -
          Scheduling.cumStep (routeStep travel service) (pickup r) - service (pickup r)) := rfl

private lemma sum_service_castSucc_eq {m : ℕ} (service : Fin (m + 1) → ℝ)
    {a b : Fin (m + 1)} (hab : a < b) :
    ∑ j : Fin m with a.1 ≤ j.1 ∧ j.1 < b.1, service j.castSucc =
      service a + ∑ j : Fin (m + 1) with a < j ∧ j < b, service j := by
  let j₀ : Fin m := ⟨a.1, Nat.lt_of_lt_of_le hab (Fin.is_le b)⟩
  have hj₀_cast : j₀.castSucc = a := Fin.ext rfl
  have hsplit : (Finset.univ.filter fun j : Fin m ↦ a.1 ≤ j.1 ∧ j.1 < b.1) =
      insert j₀ (Finset.univ.filter fun j : Fin m ↦ a.1 < j.1 ∧ j.1 < b.1) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Fin.ext_iff, j₀]
    have hab' : a.1 < b.1 := hab
    omega
  have hj₀_not : j₀ ∉ (Finset.univ.filter fun j : Fin m ↦ a.1 < j.1 ∧ j.1 < b.1) := by
    simp [j₀]
  have htail : ∑ j : Fin m with a.1 < j.1 ∧ j.1 < b.1, service j.castSucc =
      ∑ j : Fin (m + 1) with a < j ∧ j < b, service j := by
    rw [Finset.sum_filter, Finset.sum_filter, Fin.sum_univ_castSucc]
    have hlast : ¬ (a < Fin.last m ∧ Fin.last m < b) :=
      fun h ↦ absurd h.2 (not_lt_of_ge (Fin.le_last b))
    simp only [hlast, ↓reduceIte, add_zero]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change (if a.1 < j.1 ∧ j.1 < b.1 then service j.castSucc else 0) =
      if a < j.castSucc ∧ j.castSucc < b then service j.castSucc else 0
    simp only [Fin.lt_def, Fin.val_castSucc]
  rw [hsplit, Finset.sum_insert hj₀_not, hj₀_cast, htail]

/-- Explicit sum expansion of `rideTimeWaitCap` when `pickup r < dropoff r`: `maxRide r` minus
in-vehicle travel times from `pickup r` to `dropoff r` and intermediate service durations strictly
between `pickup r` and `dropoff r`. -/
theorem rideTimeWaitCap_eq_sub_sums {m n : ℕ} (travel : Fin m → ℝ)
    (service : Fin (m + 1) → ℝ) (pickup dropoff : Fin n → Fin (m + 1))
    (maxRide : Fin n → ℝ) {r : Fin n} (h : pickup r < dropoff r) :
    rideTimeWaitCap travel service pickup dropoff maxRide r =
      maxRide r -
        (∑ j : Fin m with (pickup r).1 ≤ j.1 ∧ j.1 < (dropoff r).1, travel j) -
        ∑ j : Fin (m + 1) with pickup r < j ∧ j < dropoff r, service j := by
  rw [rideTimeWaitCap_apply, Scheduling.cumStep_sub_eq_sum _ (le_of_lt h)]
  have hsplit : ∑ j : Fin m with (pickup r).1 ≤ j.1 ∧ j.1 < (dropoff r).1,
        routeStep travel service j =
      (∑ j : Fin m with (pickup r).1 ≤ j.1 ∧ j.1 < (dropoff r).1, travel j) +
        ∑ j : Fin m with (pickup r).1 ≤ j.1 ∧ j.1 < (dropoff r).1, service j.castSucc := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ routeStep_apply travel service j
  rw [hsplit, sum_service_castSucc_eq service h]
  ring

/-- Feasibility predicate for the waiting-time linear program `(LP2)`: prefix waiting-time
feasibility between `Scheduling.minCumWait` and `Scheduling.maxCumWait`, together with the
in-vehicle cumulative waiting-time upper bounds `rideTimeWaitCap`. -/
def IsLP2Feasible {m n : ℕ} (arr dep service : Fin (m + 1) → ℝ) (travel : Fin m → ℝ)
    (pickup dropoff : Fin n → Fin (m + 1)) (maxRide : Fin n → ℝ)
    (w : Fin (m + 1) → ℝ) : Prop :=
  Scheduling.IsPrefixWaitFeasible
      (Scheduling.minCumWait arr (routeStep travel service))
      (Scheduling.maxCumWait arr dep (routeStep travel service)) w ∧
    ∀ r : Fin n, Scheduling.cumWait w (dropoff r) - Scheduling.cumWait w (pickup r) ≤
      rideTimeWaitCap travel service pickup dropoff maxRide r

lemma isLP2Feasible_def {m n : ℕ} (arr dep service : Fin (m + 1) → ℝ) (travel : Fin m → ℝ)
    (pickup dropoff : Fin n → Fin (m + 1)) (maxRide : Fin n → ℝ)
    (w : Fin (m + 1) → ℝ) :
    IsLP2Feasible arr dep service travel pickup dropoff maxRide w =
      (Scheduling.IsPrefixWaitFeasible
          (Scheduling.minCumWait arr (routeStep travel service))
          (Scheduling.maxCumWait arr dep (routeStep travel service)) w ∧
        ∀ r : Fin n, Scheduling.cumWait w (dropoff r) - Scheduling.cumWait w (pickup r) ≤
          rideTimeWaitCap travel service pickup dropoff maxRide r) := rfl

@[simp, grind =]
lemma isLP2Feasible_iff {m n : ℕ} (arr dep service : Fin (m + 1) → ℝ) (travel : Fin m → ℝ)
    (pickup dropoff : Fin n → Fin (m + 1)) (maxRide : Fin n → ℝ)
    (w : Fin (m + 1) → ℝ) :
    IsLP2Feasible arr dep service travel pickup dropoff maxRide w ↔
      Scheduling.IsPrefixWaitFeasible
          (Scheduling.minCumWait arr (routeStep travel service))
          (Scheduling.maxCumWait arr dep (routeStep travel service)) w ∧
        ∀ r : Fin n, Scheduling.cumWait w (dropoff r) - Scheduling.cumWait w (pickup r) ≤
          rideTimeWaitCap travel service pickup dropoff maxRide r := Iff.rfl

end LP2Formulation

/-! ### Equivalence of LP1 and LP2 and greedy optimality -/

section EquivalenceAndOptimality

/-- A reconstructed schedule `Scheduling.scheduleOfWait (arr 0) (routeStep travel service) w`
is feasible for `(LP1)` if and only if `w` is feasible for `(LP2)`. -/
theorem isLP1Feasible_scheduleOfWait_iff {m n : ℕ} (arr dep service : Fin (m + 1) → ℝ)
    (travel : Fin m → ℝ) (pickup dropoff : Fin n → Fin (m + 1))
    (maxRide : Fin n → ℝ) (w : Fin (m + 1) → ℝ) :
    IsLP1Feasible arr dep service travel pickup dropoff maxRide
        (Scheduling.scheduleOfWait (arr 0) (routeStep travel service) w) ↔
      IsLP2Feasible arr dep service travel pickup dropoff maxRide w := by
  rw [isLP1Feasible_iff, isLP2Feasible_iff, Scheduling.isRouteTimeFeasible_scheduleOfWait_iff]
  refine and_congr_right fun _ ↦ forall_congr' fun r ↦ ?_
  rw [Scheduling.scheduleOfWait_sub, rideTimeWaitCap_apply]
  constructor <;> intro h <;> linarith

/-- The waiting times `Scheduling.waitOfSchedule (arr 0) (routeStep travel service) T` extracted
from a schedule `T` are feasible for `(LP2)` if and only if `T` is feasible for `(LP1)`. -/
theorem isLP2Feasible_waitOfSchedule_iff {m n : ℕ} (arr dep service : Fin (m + 1) → ℝ)
    (travel : Fin m → ℝ) (pickup dropoff : Fin n → Fin (m + 1))
    (maxRide : Fin n → ℝ) (T : Fin (m + 1) → ℝ) :
    IsLP2Feasible arr dep service travel pickup dropoff maxRide
        (Scheduling.waitOfSchedule (arr 0) (routeStep travel service) T) ↔
      IsLP1Feasible arr dep service travel pickup dropoff maxRide T := by
  rw [← isLP1Feasible_scheduleOfWait_iff, Scheduling.scheduleOfWait_waitOfSchedule]

/-- Decomposition of load-weighted excess ride time along a reconstructed schedule into a
deterministic route-constant term plus the onboard-load-weighted linear waiting cost of `(LP2)`. -/
theorem weightedExcessRideTime_scheduleOfWait {m n : ℕ} (t₀ : ℝ)
    (service : Fin (m + 1) → ℝ) (travel : Fin m → ℝ)
    (pickup dropoff : Fin n → Fin (m + 1)) (directTravel reqLoad : Fin n → ℝ)
    (w : Fin (m + 1) → ℝ) (hprec : ∀ r, pickup r < dropoff r) :
    weightedExcessRideTime service pickup dropoff directTravel reqLoad
        (Scheduling.scheduleOfWait t₀ (routeStep travel service) w) =
      (∑ r : Fin n, reqLoad r *
        (Scheduling.cumStep (routeStep travel service) (dropoff r) -
          Scheduling.cumStep (routeStep travel service) (pickup r) -
          service (pickup r) - directTravel r)) +
        ∑ j : Fin (m + 1), onboardLoad pickup dropoff reqLoad j * w j := by
  rw [weightedExcessRideTime_apply, ← sum_weightedExcessWait_eq, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [excessRideTime_apply, Scheduling.scheduleOfWait_sub,
    Scheduling.cumWait_sub_eq_sum w (le_of_lt (hprec r))]
  ring

/-- Decomposition of total excess ride time along a reconstructed schedule into a deterministic
route-constant term plus the onboard-count-weighted linear waiting cost. -/
theorem totalExcessRideTime_scheduleOfWait {m n : ℕ} (t₀ : ℝ)
    (service : Fin (m + 1) → ℝ) (travel : Fin m → ℝ)
    (pickup dropoff : Fin n → Fin (m + 1)) (directTravel : Fin n → ℝ)
    (w : Fin (m + 1) → ℝ) (hprec : ∀ r, pickup r < dropoff r) :
    totalExcessRideTime service pickup dropoff directTravel
        (Scheduling.scheduleOfWait t₀ (routeStep travel service) w) =
      (∑ r : Fin n,
        (Scheduling.cumStep (routeStep travel service) (dropoff r) -
          Scheduling.cumStep (routeStep travel service) (pickup r) -
          service (pickup r) - directTravel r)) +
        ∑ j : Fin (m + 1), onboardCount pickup dropoff j * w j := by
  rw [totalExcessRideTime_eq_weightedExcessRideTime,
    weightedExcessRideTime_scheduleOfWait t₀ service travel pickup dropoff directTravel _ w hprec]
  simp [onboardCount_apply]

/-- Equivalence of global optimality between `(LP1)` (for `scheduleOfWait`) and `(LP2)` under
load-weighted excess ride time. -/
theorem lp1_optimal_iff_lp2_optimal {m n : ℕ} (arr dep service : Fin (m + 1) → ℝ)
    (travel : Fin m → ℝ) (pickup dropoff : Fin n → Fin (m + 1))
    (directTravel reqLoad maxRide : Fin n → ℝ) (w : Fin (m + 1) → ℝ)
    (hprec : ∀ r, pickup r < dropoff r) :
    (IsLP1Feasible arr dep service travel pickup dropoff maxRide
        (Scheduling.scheduleOfWait (arr 0) (routeStep travel service) w) ∧
      ∀ T, IsLP1Feasible arr dep service travel pickup dropoff maxRide T →
        weightedExcessRideTime service pickup dropoff directTravel reqLoad
            (Scheduling.scheduleOfWait (arr 0) (routeStep travel service) w) ≤
          weightedExcessRideTime service pickup dropoff directTravel reqLoad T) ↔
      (IsLP2Feasible arr dep service travel pickup dropoff maxRide w ∧
        ∀ w', IsLP2Feasible arr dep service travel pickup dropoff maxRide w' →
          ∑ j : Fin (m + 1), onboardLoad pickup dropoff reqLoad j * w j ≤
            ∑ j : Fin (m + 1), onboardLoad pickup dropoff reqLoad j * w' j) := by
  rw [isLP1Feasible_scheduleOfWait_iff]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · intro hopt w' hw'
    have hT := hopt (Scheduling.scheduleOfWait (arr 0) (routeStep travel service) w')
      ((isLP1Feasible_scheduleOfWait_iff arr dep service travel pickup dropoff maxRide w').mpr hw')
    rw [weightedExcessRideTime_scheduleOfWait _ _ _ _ _ _ _ w hprec,
      weightedExcessRideTime_scheduleOfWait _ _ _ _ _ _ _ w' hprec] at hT
    linarith
  · intro hopt T hT
    have hw' :=
      (isLP2Feasible_waitOfSchedule_iff arr dep service travel pickup dropoff maxRide T).mpr hT
    have hle := hopt (Scheduling.waitOfSchedule (arr 0) (routeStep travel service) T) hw'
    have hT_eq : T = Scheduling.scheduleOfWait (arr 0) (routeStep travel service)
        (Scheduling.waitOfSchedule (arr 0) (routeStep travel service) T) :=
      (Scheduling.scheduleOfWait_waitOfSchedule (arr 0) (routeStep travel service) T).symm
    rw [hT_eq, weightedExcessRideTime_scheduleOfWait _ _ _ _ _ _ _ w hprec,
      weightedExcessRideTime_scheduleOfWait _ _ _ _ _ _ _ _ hprec]
    linarith

/-- Equivalence of global optimality between `(LP1)` (for `scheduleOfWait`) and `(LP2)` under
unit-load total excess ride time. -/
theorem lp1_unit_optimal_iff_lp2_optimal {m n : ℕ} (arr dep service : Fin (m + 1) → ℝ)
    (travel : Fin m → ℝ) (pickup dropoff : Fin n → Fin (m + 1))
    (directTravel maxRide : Fin n → ℝ) (w : Fin (m + 1) → ℝ)
    (hprec : ∀ r, pickup r < dropoff r) :
    (IsLP1Feasible arr dep service travel pickup dropoff maxRide
        (Scheduling.scheduleOfWait (arr 0) (routeStep travel service) w) ∧
      ∀ T, IsLP1Feasible arr dep service travel pickup dropoff maxRide T →
        totalExcessRideTime service pickup dropoff directTravel
            (Scheduling.scheduleOfWait (arr 0) (routeStep travel service) w) ≤
          totalExcessRideTime service pickup dropoff directTravel T) ↔
      (IsLP2Feasible arr dep service travel pickup dropoff maxRide w ∧
        ∀ w', IsLP2Feasible arr dep service travel pickup dropoff maxRide w' →
          ∑ j : Fin (m + 1), onboardCount pickup dropoff j * w j ≤
            ∑ j : Fin (m + 1), onboardCount pickup dropoff j * w' j) := by
  simpa [totalExcessRideTime_eq_weightedExcessRideTime, onboardCount_apply] using
    lp1_optimal_iff_lp2_optimal arr dep service travel pickup dropoff directTravel
      (fun _ ↦ 1) maxRide w hprec

/-- Any `(LP2)`-feasible waiting-time vector distributes total waiting time at least equal to the
terminal minimum cumulative wait `Scheduling.minCumWait`. -/
theorem minCumWait_last_le_sum_of_isLP2Feasible {m n : ℕ} {arr dep service : Fin (m + 1) → ℝ}
    {travel : Fin m → ℝ} {pickup dropoff : Fin n → Fin (m + 1)}
    {maxRide : Fin n → ℝ} {w : Fin (m + 1) → ℝ}
    (hw : IsLP2Feasible arr dep service travel pickup dropoff maxRide w) :
    Scheduling.minCumWait arr (routeStep travel service) (Fin.last m) ≤ ∑ i, w i :=
  Scheduling.minCumWait_last_le_sum ((isLP2Feasible_iff ..).mp hw).1

/-- When tightened waiting windows are nonempty and `Scheduling.greedyPrefixWait` satisfies the
ride-time waiting capacities, it solves `(LP2)` globally in at most `2 * (m + 1)` inner steps. -/
theorem greedyPrefixWait_lp2_optimal_of_rideTime_nonbinding {m n : ℕ}
    {arr dep service : Fin (m + 1) → ℝ} {travel : Fin m → ℝ}
    {pickup dropoff : Fin n → Fin (m + 1)} {reqLoad maxRide : Fin n → ℝ}
    (hwin : ∀ i,
      Scheduling.minCumWait arr (routeStep travel service) i ≤
        Scheduling.maxCumWait arr dep (routeStep travel service) i)
    (hload : ∀ r, 0 ≤ reqLoad r)
    (hride : ∀ r : Fin n,
      let step := routeStep travel service
      let wOpt := Scheduling.greedyPrefixWait (onboardLoad pickup dropoff reqLoad)
        (Scheduling.minCumWait arr step) (Scheduling.maxCumWait arr dep step)
      Scheduling.cumWait wOpt (dropoff r) - Scheduling.cumWait wOpt (pickup r) ≤
        rideTimeWaitCap travel service pickup dropoff maxRide r) :
    let step := routeStep travel service
    let Δ := Scheduling.minCumWait arr step
    let Θ := Scheduling.maxCumWait arr dep step
    let c := onboardLoad pickup dropoff reqLoad
    let wOpt := Scheduling.greedyPrefixWait c Δ Θ
    IsLP2Feasible arr dep service travel pickup dropoff maxRide wOpt ∧
      (∀ w, IsLP2Feasible arr dep service travel pickup dropoff maxRide w →
        ∑ j : Fin (m + 1), c j * wOpt j ≤ ∑ j : Fin (m + 1), c j * w j) ∧
      Scheduling.greedyPrefixWaitSteps c Δ Θ ≤ 2 * (m + 1) := by
  intro step Δ Θ c wOpt
  have hΔ_mono : Monotone Δ := Scheduling.minCumWait_mono arr step
  have hΔ0 : 0 ≤ Δ 0 := Scheduling.minCumWait_nonneg arr step 0
  have hc : ∀ j, 0 ≤ c j := onboardLoad_nonneg pickup dropoff hload
  have hpref : Scheduling.IsPrefixWaitFeasible Δ Θ wOpt :=
    Scheduling.isPrefixWaitFeasible_greedyPrefixWait hΔ_mono hΔ0 hwin
  refine ⟨(isLP2Feasible_iff ..).mpr ⟨hpref, hride⟩, ?_,
    Scheduling.greedyPrefixWaitSteps_le c Δ Θ⟩
  intro w hw
  exact Scheduling.greedyPrefixWait_optimal hΔ_mono hΔ0 hwin hc ((isLP2Feasible_iff ..).mp hw).1

/-- When tightened waiting windows are nonempty, pickups precede dropoffs, and
`Scheduling.greedyPrefixWait` satisfies the ride-time waiting capacities, its reconstructed schedule
solves `(LP1)` globally in at most `2 * (m + 1)` inner steps. -/
theorem greedyPrefixWait_lp1_optimal_of_rideTime_nonbinding {m n : ℕ}
    {arr dep service : Fin (m + 1) → ℝ} {travel : Fin m → ℝ}
    {pickup dropoff : Fin n → Fin (m + 1)} {directTravel reqLoad maxRide : Fin n → ℝ}
    (hprec : ∀ r, pickup r < dropoff r)
    (hwin : ∀ i,
      Scheduling.minCumWait arr (routeStep travel service) i ≤
        Scheduling.maxCumWait arr dep (routeStep travel service) i)
    (hload : ∀ r, 0 ≤ reqLoad r)
    (hride : ∀ r : Fin n,
      let step := routeStep travel service
      let wOpt := Scheduling.greedyPrefixWait (onboardLoad pickup dropoff reqLoad)
        (Scheduling.minCumWait arr step) (Scheduling.maxCumWait arr dep step)
      Scheduling.cumWait wOpt (dropoff r) - Scheduling.cumWait wOpt (pickup r) ≤
        rideTimeWaitCap travel service pickup dropoff maxRide r) :
    let step := routeStep travel service
    let Δ := Scheduling.minCumWait arr step
    let Θ := Scheduling.maxCumWait arr dep step
    let c := onboardLoad pickup dropoff reqLoad
    let wOpt := Scheduling.greedyPrefixWait c Δ Θ
    let TOpt := Scheduling.scheduleOfWait (arr 0) step wOpt
    IsLP1Feasible arr dep service travel pickup dropoff maxRide TOpt ∧
      (∀ T, IsLP1Feasible arr dep service travel pickup dropoff maxRide T →
        weightedExcessRideTime service pickup dropoff directTravel reqLoad TOpt ≤
          weightedExcessRideTime service pickup dropoff directTravel reqLoad T) ∧
      Scheduling.greedyPrefixWaitSteps c Δ Θ ≤ 2 * (m + 1) := by
  intro step Δ Θ c wOpt TOpt
  obtain ⟨hfeas2, hopt2, hsteps⟩ :=
    greedyPrefixWait_lp2_optimal_of_rideTime_nonbinding hwin hload hride
  obtain ⟨hfeas1, hopt1⟩ :=
    (lp1_optimal_iff_lp2_optimal arr dep service travel pickup dropoff directTravel reqLoad
      maxRide wOpt hprec).mpr ⟨hfeas2, hopt2⟩
  exact ⟨hfeas1, hopt1, hsteps⟩

/-- Unit-load specialization of `greedyPrefixWait_lp2_optimal_of_rideTime_nonbinding`: when
tightened waiting windows are nonempty and `Scheduling.greedyPrefixWait` satisfies the ride-time
capacities for `onboardCount`, it solves the unit-load `(LP2)` objective globally in at most
`2 * (m + 1)` inner steps. -/
theorem greedyPrefixWait_unit_lp2_optimal_of_rideTime_nonbinding {m n : ℕ}
    {arr dep service : Fin (m + 1) → ℝ} {travel : Fin m → ℝ}
    {pickup dropoff : Fin n → Fin (m + 1)} {maxRide : Fin n → ℝ}
    (hwin : ∀ i,
      Scheduling.minCumWait arr (routeStep travel service) i ≤
        Scheduling.maxCumWait arr dep (routeStep travel service) i)
    (hride : ∀ r : Fin n,
      let step := routeStep travel service
      let wOpt := Scheduling.greedyPrefixWait (onboardCount pickup dropoff)
        (Scheduling.minCumWait arr step) (Scheduling.maxCumWait arr dep step)
      Scheduling.cumWait wOpt (dropoff r) - Scheduling.cumWait wOpt (pickup r) ≤
        rideTimeWaitCap travel service pickup dropoff maxRide r) :
    let step := routeStep travel service
    let Δ := Scheduling.minCumWait arr step
    let Θ := Scheduling.maxCumWait arr dep step
    let c := onboardCount pickup dropoff
    let wOpt := Scheduling.greedyPrefixWait c Δ Θ
    IsLP2Feasible arr dep service travel pickup dropoff maxRide wOpt ∧
      (∀ w, IsLP2Feasible arr dep service travel pickup dropoff maxRide w →
        ∑ j : Fin (m + 1), c j * wOpt j ≤ ∑ j : Fin (m + 1), c j * w j) ∧
      Scheduling.greedyPrefixWaitSteps c Δ Θ ≤ 2 * (m + 1) := by
  have hc_eq : onboardCount pickup dropoff = onboardLoad pickup dropoff (fun _ ↦ 1) :=
    funext (onboardCount_apply pickup dropoff)
  have h1 := greedyPrefixWait_lp2_optimal_of_rideTime_nonbinding (reqLoad := fun _ ↦ 1) hwin
    (fun _ ↦ zero_le_one) (fun r ↦ hc_eq ▸ hride r)
  simpa only [← hc_eq] using h1

/-- Unit-load specialization of `greedyPrefixWait_lp1_optimal_of_rideTime_nonbinding` minimizing
`totalExcessRideTime` in at most `2 * (m + 1)` inner steps when ride-time caps are non-binding. -/
theorem greedyPrefixWait_unit_lp1_optimal_of_rideTime_nonbinding {m n : ℕ}
    {arr dep service : Fin (m + 1) → ℝ} {travel : Fin m → ℝ}
    {pickup dropoff : Fin n → Fin (m + 1)} {directTravel maxRide : Fin n → ℝ}
    (hprec : ∀ r, pickup r < dropoff r)
    (hwin : ∀ i,
      Scheduling.minCumWait arr (routeStep travel service) i ≤
        Scheduling.maxCumWait arr dep (routeStep travel service) i)
    (hride : ∀ r : Fin n,
      let step := routeStep travel service
      let wOpt := Scheduling.greedyPrefixWait (onboardCount pickup dropoff)
        (Scheduling.minCumWait arr step) (Scheduling.maxCumWait arr dep step)
      Scheduling.cumWait wOpt (dropoff r) - Scheduling.cumWait wOpt (pickup r) ≤
        rideTimeWaitCap travel service pickup dropoff maxRide r) :
    let step := routeStep travel service
    let Δ := Scheduling.minCumWait arr step
    let Θ := Scheduling.maxCumWait arr dep step
    let c := onboardCount pickup dropoff
    let wOpt := Scheduling.greedyPrefixWait c Δ Θ
    let TOpt := Scheduling.scheduleOfWait (arr 0) step wOpt
    IsLP1Feasible arr dep service travel pickup dropoff maxRide TOpt ∧
      (∀ T, IsLP1Feasible arr dep service travel pickup dropoff maxRide T →
        totalExcessRideTime service pickup dropoff directTravel TOpt ≤
          totalExcessRideTime service pickup dropoff directTravel T) ∧
      Scheduling.greedyPrefixWaitSteps c Δ Θ ≤ 2 * (m + 1) := by
  have hc_eq : onboardCount pickup dropoff = onboardLoad pickup dropoff (fun _ ↦ 1) :=
    funext (onboardCount_apply pickup dropoff)
  have h1 := greedyPrefixWait_lp1_optimal_of_rideTime_nonbinding (directTravel := directTravel)
    hprec hwin (fun _ ↦ zero_le_one) (fun r ↦ hc_eq ▸ hride r)
  simpa only [← hc_eq, ← totalExcessRideTime_eq_weightedExcessRideTime] using h1

end EquivalenceAndOptimality

/-! ### Concrete non-vacuity and sharpness witnesses -/

section ConcreteWitnesses

private lemma cumWait_fin6_eval (w : Fin 6 → ℝ) :
    Scheduling.cumWait w 0 = w 0 ∧
    Scheduling.cumWait w 1 = w 0 + w 1 ∧
    Scheduling.cumWait w 2 = w 0 + w 1 + w 2 ∧
    Scheduling.cumWait w 3 = w 0 + w 1 + w 2 + w 3 ∧
    Scheduling.cumWait w 4 = w 0 + w 1 + w 2 + w 3 + w 4 ∧
    Scheduling.cumWait w 5 = w 0 + w 1 + w 2 + w 3 + w 4 + w 5 := by
  have h0 : Scheduling.cumWait w 0 = w 0 := Scheduling.cumWait_zero w
  have h1 : Scheduling.cumWait w 1 = w 0 + w 1 := by
    change Scheduling.cumWait w (0 : Fin 5).succ = w 0 + w 1
    rw [Scheduling.cumWait_succ, show (0 : Fin 5).castSucc = 0 from rfl, h0]; rfl
  have h2 : Scheduling.cumWait w 2 = w 0 + w 1 + w 2 := by
    change Scheduling.cumWait w (1 : Fin 5).succ = w 0 + w 1 + w 2
    rw [Scheduling.cumWait_succ, show (1 : Fin 5).castSucc = 1 from rfl, h1]; rfl
  have h3 : Scheduling.cumWait w 3 = w 0 + w 1 + w 2 + w 3 := by
    change Scheduling.cumWait w (2 : Fin 5).succ = w 0 + w 1 + w 2 + w 3
    rw [Scheduling.cumWait_succ, show (2 : Fin 5).castSucc = 2 from rfl, h2]; rfl
  have h4 : Scheduling.cumWait w 4 = w 0 + w 1 + w 2 + w 3 + w 4 := by
    change Scheduling.cumWait w (3 : Fin 5).succ = w 0 + w 1 + w 2 + w 3 + w 4
    rw [Scheduling.cumWait_succ, show (3 : Fin 5).castSucc = 3 from rfl, h3]; rfl
  have h5 : Scheduling.cumWait w 5 = w 0 + w 1 + w 2 + w 3 + w 4 + w 5 := by
    change Scheduling.cumWait w (4 : Fin 5).succ = w 0 + w 1 + w 2 + w 3 + w 4 + w 5
    rw [Scheduling.cumWait_succ, show (4 : Fin 5).castSucc = 4 from rfl, h4]; rfl
  exact ⟨h0, h1, h2, h3, h4, h5⟩

private lemma isPrefixWaitFeasible_fin6 {Δ Θ w : Fin 6 → ℝ}
    (hw : ∀ i, 0 ≤ w i)
    (h0 : Δ 0 ≤ w 0 ∧ w 0 ≤ Θ 0)
    (h1 : Δ 1 ≤ w 0 + w 1 ∧ w 0 + w 1 ≤ Θ 1)
    (h2 : Δ 2 ≤ w 0 + w 1 + w 2 ∧ w 0 + w 1 + w 2 ≤ Θ 2)
    (h3 : Δ 3 ≤ w 0 + w 1 + w 2 + w 3 ∧ w 0 + w 1 + w 2 + w 3 ≤ Θ 3)
    (h4 : Δ 4 ≤ w 0 + w 1 + w 2 + w 3 + w 4 ∧ w 0 + w 1 + w 2 + w 3 + w 4 ≤ Θ 4)
    (h5 : Δ 5 ≤ w 0 + w 1 + w 2 + w 3 + w 4 + w 5 ∧
      w 0 + w 1 + w 2 + w 3 + w 4 + w 5 ≤ Θ 5) :
    Scheduling.IsPrefixWaitFeasible Δ Θ w := by
  obtain ⟨cw0, cw1, cw2, cw3, cw4, cw5⟩ := cumWait_fin6_eval w
  refine (Scheduling.isPrefixWaitFeasible_iff Δ Θ w).mpr ⟨hw, fun i ↦ ?_⟩
  fin_cases i
  · simpa [cw0] using h0
  · simpa [cw1] using h1
  · simpa [cw2] using h2
  · simpa [cw3] using h3
  · simpa [cw4] using h4
  · simpa [cw5] using h5

private lemma cumWait_sub_fin6_pair (w : Fin 6 → ℝ) (a c b : Fin 6) (hab : a ≤ b)
    (hset : (Finset.univ.filter fun j : Fin 6 ↦ a < j ∧ j ≤ b) = {c, b}) (hne : c ≠ b) :
    Scheduling.cumWait w b - Scheduling.cumWait w a = w c + w b := by
  rw [Scheduling.cumWait_sub_eq_sum w hab, hset, Finset.sum_pair hne]

/-- Concrete 6-node (`Fin 6`), 2-request (`Fin 2`) DARP witness (depot `0`, pickups `1, 2`,
dropoffs `3, 4`, end depot `5`) with strictly positive travel times, nonnegative service durations,
strictly tightened `latestStart`, positive `minCumWait`, positive `rideTimeWaitCap`, proving
`IsLP1Feasible` and `IsLP2Feasible` are nonempty, `greedyPrefixWait` solves `(LP1)` and `(LP2)`
strictly better than a suboptimal feasible schedule, and `minCumWait_last_le_sum_of_isLP2Feasible`
is tight. -/
theorem darpLP_feasible_optimal_witness_fin6 :
    let travel : Fin 5 → ℝ := ![2, 3, 2, 3, 2]
    let service : Fin 6 → ℝ := ![0, 1, 1, 1, 1, 0]
    let arr : Fin 6 → ℝ := ![0, 1, 8, 10, 17, 21]
    let dep : Fin 6 → ℝ := ![2, 3, 10, 12, 17, 22]
    let pickup : Fin 2 → Fin 6 := ![1, 2]
    let dropoff : Fin 2 → Fin 6 := ![3, 4]
    let directTravel : Fin 2 → ℝ := ![4, 4]
    let reqLoad : Fin 2 → ℝ := ![2, 1]
    let maxRide : Fin 2 → ℝ := ![8, 9]
    let step := routeStep travel service
    let c := onboardLoad pickup dropoff reqLoad
    let Δ := Scheduling.minCumWait arr step
    let Θ := Scheduling.maxCumWait arr dep step
    let wOpt := Scheduling.greedyPrefixWait c Δ Θ
    let TOpt := Scheduling.scheduleOfWait (arr 0) step wOpt
    let wSub : Fin 6 → ℝ := ![1, 0, 1, 1, 1, 1]
    let TSub := Scheduling.scheduleOfWait (arr 0) step wSub
    (∀ i, 0 < travel i) ∧
    (∀ i, 0 ≤ service i) ∧
    (∀ r, pickup r < dropoff r) ∧
    (∃ i, Scheduling.latestStart dep step i < dep i) ∧
    0 < Δ (Fin.last 5) ∧
    (∀ r, 0 < rideTimeWaitCap travel service pickup dropoff maxRide r) ∧
    IsLP1Feasible arr dep service travel pickup dropoff maxRide TOpt ∧
    IsLP2Feasible arr dep service travel pickup dropoff maxRide wOpt ∧
    IsLP1Feasible arr dep service travel pickup dropoff maxRide TSub ∧
    IsLP2Feasible arr dep service travel pickup dropoff maxRide wSub ∧
    (∀ T, IsLP1Feasible arr dep service travel pickup dropoff maxRide T →
      weightedExcessRideTime service pickup dropoff directTravel reqLoad TOpt ≤
        weightedExcessRideTime service pickup dropoff directTravel reqLoad T) ∧
    (∀ w, IsLP2Feasible arr dep service travel pickup dropoff maxRide w →
      ∑ j : Fin 6, c j * wOpt j ≤ ∑ j : Fin 6, c j * w j) ∧
    ∑ j : Fin 6, c j * wOpt j < ∑ j : Fin 6, c j * wSub j ∧
    weightedExcessRideTime service pickup dropoff directTravel reqLoad TOpt <
      weightedExcessRideTime service pickup dropoff directTravel reqLoad TSub ∧
    ∑ i : Fin 6, wOpt i = Δ (Fin.last 5) := by
  intro travel service arr dep pickup dropoff directTravel reqLoad maxRide
    step c Δ Θ wOpt TOpt wSub TSub
  have hstep : ∀ i : Fin 5, step i = (![2, 4, 3, 4, 3] : Fin 5 → ℝ) i := fun i ↦ by
    fin_cases i <;> simp [step, routeStep_apply, travel, service] <;> norm_num
  have hes0 : Scheduling.earliestStart arr step 0 = 0 := by simp [arr]
  have hes1 : Scheduling.earliestStart arr step 1 = 2 := by
    change Scheduling.earliestStart arr step (0 : Fin 5).succ = 2
    rw [Scheduling.earliestStart_succ, show (0 : Fin 5).castSucc = 0 from rfl, hes0, hstep 0]
    norm_num [arr]
  have hes2 : Scheduling.earliestStart arr step 2 = 8 := by
    change Scheduling.earliestStart arr step (1 : Fin 5).succ = 8
    rw [Scheduling.earliestStart_succ, show (1 : Fin 5).castSucc = 1 from rfl, hes1, hstep 1]
    norm_num [arr]
  have hes3 : Scheduling.earliestStart arr step 3 = 11 := by
    change Scheduling.earliestStart arr step (2 : Fin 5).succ = 11
    rw [Scheduling.earliestStart_succ, show (2 : Fin 5).castSucc = 2 from rfl, hes2, hstep 2]
    norm_num [arr]
  have hes4 : Scheduling.earliestStart arr step 4 = 17 := by
    change Scheduling.earliestStart arr step (3 : Fin 5).succ = 17
    rw [Scheduling.earliestStart_succ, show (3 : Fin 5).castSucc = 3 from rfl, hes3, hstep 3]
    norm_num [arr]
  have hes5 : Scheduling.earliestStart arr step 5 = 21 := by
    change Scheduling.earliestStart arr step (4 : Fin 5).succ = 21
    rw [Scheduling.earliestStart_succ, show (4 : Fin 5).castSucc = 4 from rfl, hes4, hstep 4]
    norm_num [arr]
  have hls5 : Scheduling.latestStart dep step 5 = 22 := by
    rw [show (5 : Fin 6) = Fin.last 5 from rfl, Scheduling.latestStart_last]; norm_num [dep]
  have hls4 : Scheduling.latestStart dep step 4 = 17 := by
    change Scheduling.latestStart dep step (4 : Fin 5).castSucc = 17
    rw [Scheduling.latestStart_castSucc, show (4 : Fin 5).succ = 5 from rfl, hls5, hstep 4]
    norm_num [dep]
  have hls3 : Scheduling.latestStart dep step 3 = 12 := by
    change Scheduling.latestStart dep step (3 : Fin 5).castSucc = 12
    rw [Scheduling.latestStart_castSucc, show (3 : Fin 5).succ = 4 from rfl, hls4, hstep 3]
    norm_num [dep]
  have hls2 : Scheduling.latestStart dep step 2 = 9 := by
    change Scheduling.latestStart dep step (2 : Fin 5).castSucc = 9
    rw [Scheduling.latestStart_castSucc, show (2 : Fin 5).succ = 3 from rfl, hls3, hstep 2]
    norm_num [dep]
  have hls1 : Scheduling.latestStart dep step 1 = 3 := by
    change Scheduling.latestStart dep step (1 : Fin 5).castSucc = 3
    rw [Scheduling.latestStart_castSucc, show (1 : Fin 5).succ = 2 from rfl, hls2, hstep 1]
    norm_num [dep]
  have hls0 : Scheduling.latestStart dep step 0 = 1 := by
    change Scheduling.latestStart dep step (0 : Fin 5).castSucc = 1
    rw [Scheduling.latestStart_castSucc, show (0 : Fin 5).castSucc = 0 from rfl,
      show (0 : Fin 5).succ = 1 from rfl, hls1, hstep 0]
    norm_num [dep]
  have hcs0 : Scheduling.cumStep step 0 = 0 := Scheduling.cumStep_zero step
  have hcs1 : Scheduling.cumStep step 1 = 2 := by
    change Scheduling.cumStep step (0 : Fin 5).succ = 2
    rw [Scheduling.cumStep_succ, show (0 : Fin 5).castSucc = 0 from rfl, hcs0, hstep 0]
    norm_num
  have hcs2 : Scheduling.cumStep step 2 = 6 := by
    change Scheduling.cumStep step (1 : Fin 5).succ = 6
    rw [Scheduling.cumStep_succ, show (1 : Fin 5).castSucc = 1 from rfl, hcs1, hstep 1]
    norm_num
  have hcs3 : Scheduling.cumStep step 3 = 9 := by
    change Scheduling.cumStep step (2 : Fin 5).succ = 9
    rw [Scheduling.cumStep_succ, show (2 : Fin 5).castSucc = 2 from rfl, hcs2, hstep 2]
    norm_num
  have hcs4 : Scheduling.cumStep step 4 = 13 := by
    change Scheduling.cumStep step (3 : Fin 5).succ = 13
    rw [Scheduling.cumStep_succ, show (3 : Fin 5).castSucc = 3 from rfl, hcs3, hstep 3]
    norm_num
  have hcs5 : Scheduling.cumStep step 5 = 16 := by
    change Scheduling.cumStep step (4 : Fin 5).succ = 16
    rw [Scheduling.cumStep_succ, show (4 : Fin 5).castSucc = 4 from rfl, hcs4, hstep 4]
    norm_num
  have hmin0 : Δ 0 = 0 := Scheduling.minCumWait_zero arr step
  have hmin1 : Δ 1 = 0 := by
    dsimp only [Δ]; rw [Scheduling.minCumWait_apply, hes1, hcs1]; norm_num [arr]
  have hmin2 : Δ 2 = 2 := by
    dsimp only [Δ]; rw [Scheduling.minCumWait_apply, hes2, hcs2]; norm_num [arr]
  have hmin3 : Δ 3 = 2 := by
    dsimp only [Δ]; rw [Scheduling.minCumWait_apply, hes3, hcs3]; norm_num [arr]
  have hmin4 : Δ 4 = 4 := by
    dsimp only [Δ]; rw [Scheduling.minCumWait_apply, hes4, hcs4]; norm_num [arr]
  have hmin5 : Δ 5 = 5 := by
    dsimp only [Δ]; rw [Scheduling.minCumWait_apply, hes5, hcs5]; norm_num [arr]
  have hmax0 : Θ 0 = 1 := by
    dsimp only [Θ]; rw [Scheduling.maxCumWait_apply, hls0, hcs0]; norm_num [arr]
  have hmax1 : Θ 1 = 1 := by
    dsimp only [Θ]; rw [Scheduling.maxCumWait_apply, hls1, hcs1]; norm_num [arr]
  have hmax2 : Θ 2 = 3 := by
    dsimp only [Θ]; rw [Scheduling.maxCumWait_apply, hls2, hcs2]; norm_num [arr]
  have hmax3 : Θ 3 = 3 := by
    dsimp only [Θ]; rw [Scheduling.maxCumWait_apply, hls3, hcs3]; norm_num [arr]
  have hmax4 : Θ 4 = 4 := by
    dsimp only [Θ]; rw [Scheduling.maxCumWait_apply, hls4, hcs4]; norm_num [arr]
  have hmax5 : Θ 5 = 6 := by
    dsimp only [Θ]; rw [Scheduling.maxCumWait_apply, hls5, hcs5]; norm_num [arr]
  have hwin : ∀ i : Fin 6, Δ i ≤ Θ i := by
    intro i; fin_cases i
    · change Δ 0 ≤ Θ 0; linarith
    · change Δ 1 ≤ Θ 1; linarith
    · change Δ 2 ≤ Θ 2; linarith
    · change Δ 3 ≤ Θ 3; linarith
    · change Δ 4 ≤ Θ 4; linarith
    · change Δ 5 ≤ Θ 5; linarith
  have hcap0 : rideTimeWaitCap travel service pickup dropoff maxRide 0 = 2 := by
    rw [rideTimeWaitCap_apply]
    change maxRide 0 - (Scheduling.cumStep step 3 - Scheduling.cumStep step 1 - service 1) = 2
    rw [hcs3, hcs1]; norm_num [maxRide, service]
  have hcap1 : rideTimeWaitCap travel service pickup dropoff maxRide 1 = 3 := by
    rw [rideTimeWaitCap_apply]
    change maxRide 1 - (Scheduling.cumStep step 4 - Scheduling.cumStep step 2 - service 2) = 3
    rw [hcs4, hcs2]; norm_num [maxRide, service]
  have hc_val : ∀ j : Fin 6, c j = (![0, 0, 2, 3, 1, 0] : Fin 6 → ℝ) j := by
    intro j
    dsimp only [c]
    rw [onboardLoad_apply, activeRequestsAt_def, Finset.sum_filter, Fin.sum_univ_two]
    fin_cases j <;> simp [pickup, dropoff, reqLoad]
    norm_num
  have hc_nonneg : ∀ j : Fin 6, 0 ≤ c j := fun j ↦ by
    rw [hc_val j]; fin_cases j <;> norm_num
  have hload : ∀ r : Fin 2, 0 ≤ reqLoad r := fun r ↦ by fin_cases r <;> norm_num [reqLoad]
  have hprec : ∀ r : Fin 2, pickup r < dropoff r := fun r ↦ by
    fin_cases r <;> simp [pickup, dropoff]
  have hprefOpt : Scheduling.IsPrefixWaitFeasible Δ Θ wOpt :=
    Scheduling.isPrefixWaitFeasible_greedyPrefixWait (Scheduling.minCumWait_mono arr step)
      (Scheduling.minCumWait_nonneg arr step 0) hwin
  have hw0_pref : Scheduling.IsPrefixWaitFeasible Δ Θ ![1, 0, 1, 0, 2, 1] :=
    isPrefixWaitFeasible_fin6 (fun i ↦ by fin_cases i <;> norm_num)
      (by rw [hmin0, hmax0]; norm_num) (by rw [hmin1, hmax1]; norm_num)
      (by rw [hmin2, hmax2]; norm_num) (by rw [hmin3, hmax3]; norm_num)
      (by rw [hmin4, hmax4]; norm_num) (by rw [hmin5, hmax5]; norm_num)
  have hupOpt : ∑ j : Fin 6, c j * wOpt j ≤ 4 := by
    have hopt := Scheduling.greedyPrefixWait_optimal (Scheduling.minCumWait_mono arr step)
      (Scheduling.minCumWait_nonneg arr step 0) hwin hc_nonneg hw0_pref
    have hval : ∑ j : Fin 6, c j * (![1, 0, 1, 0, 2, 1] : Fin 6 → ℝ) j = 4 := by
      rw [Fin.sum_univ_six]
      simp_rw [hc_val]
      norm_num
    linarith
  have hloOpt : ∀ w, Scheduling.IsPrefixWaitFeasible Δ Θ w → 4 ≤ ∑ j : Fin 6, c j * w j := by
    intro w hw
    let p : Fin 6 → ℝ := ![0, 0, 2, 2, 1, 0]
    have hp : ∀ j : Fin 6, p j ≤ c j := fun j ↦ by
      rw [hc_val j]; fin_cases j <;> norm_num [p]
    have hdual := Scheduling.dualBound_le_sum_mul hp hw
    rw [Fin.sum_univ_six] at hdual
    have hd0 : Scheduling.dualPotentialNext p 0 = 0 := Scheduling.dualPotentialNext_castSucc p 0
    have hd1 : Scheduling.dualPotentialNext p 1 = 2 := Scheduling.dualPotentialNext_castSucc p 1
    have hd2 : Scheduling.dualPotentialNext p 2 = 2 := Scheduling.dualPotentialNext_castSucc p 2
    have hd3 : Scheduling.dualPotentialNext p 3 = 1 := Scheduling.dualPotentialNext_castSucc p 3
    have hd4 : Scheduling.dualPotentialNext p 4 = 0 := Scheduling.dualPotentialNext_castSucc p 4
    have hd5 : Scheduling.dualPotentialNext p 5 = 0 := Scheduling.dualPotentialNext_last p
    rw [hd0, hd1, hd2, hd3, hd4, hd5, hmax1, hmin3, hmin4] at hdual
    norm_num [p] at hdual
    linarith
  have hcostOpt : ∑ j : Fin 6, c j * wOpt j = 4 := le_antisymm hupOpt (hloOpt wOpt hprefOpt)
  have hwOpt2 : wOpt 2 = 1 ∧ wOpt 3 = 0 ∧ wOpt 4 = 2 := by
    obtain ⟨_, cw1, cw2, _, cw4, _⟩ := cumWait_fin6_eval wOpt
    have hcw : 2 * wOpt 2 + 3 * wOpt 3 + wOpt 4 = 4 := by
      rw [Fin.sum_univ_six] at hcostOpt
      simp_rw [hc_val] at hcostOpt
      norm_num at hcostOpt
      linarith
    have hcum1 : wOpt 0 + wOpt 1 ≤ 1 := by
      have h := (hprefOpt.2 1).2; rw [cw1, hmax1] at h; exact h
    have hcum2 : 2 ≤ wOpt 0 + wOpt 1 + wOpt 2 := by
      have h := (hprefOpt.2 2).1; rw [cw2, hmin2] at h; exact h
    have hcum4 : 4 ≤ wOpt 0 + wOpt 1 + wOpt 2 + wOpt 3 + wOpt 4 := by
      have h := (hprefOpt.2 4).1; rw [cw4, hmin4] at h; exact h
    have hw3_nn : 0 ≤ wOpt 3 := hprefOpt.1 3
    exact ⟨by linarith, by linarith, by linarith⟩
  have hset13 : (Finset.univ.filter fun j : Fin 6 ↦ (1 : Fin 6) < j ∧ j ≤ 3) = {2, 3} := by
    ext j; fin_cases j <;> simp
  have hset24 : (Finset.univ.filter fun j : Fin 6 ↦ (2 : Fin 6) < j ∧ j ≤ 4) = {3, 4} := by
    ext j; fin_cases j <;> simp
  have hrideOpt : ∀ r : Fin 2,
      Scheduling.cumWait wOpt (dropoff r) - Scheduling.cumWait wOpt (pickup r) ≤
        rideTimeWaitCap travel service pickup dropoff maxRide r := by
    intro r
    fin_cases r
    · change Scheduling.cumWait wOpt 3 - Scheduling.cumWait wOpt 1 ≤
        rideTimeWaitCap travel service pickup dropoff maxRide 0
      rw [cumWait_sub_fin6_pair wOpt 1 2 3 (by decide) hset13 (by decide), hcap0]
      linarith [hwOpt2.1, hwOpt2.2.1]
    · change Scheduling.cumWait wOpt 4 - Scheduling.cumWait wOpt 2 ≤
        rideTimeWaitCap travel service pickup dropoff maxRide 1
      rw [cumWait_sub_fin6_pair wOpt 2 3 4 (by decide) hset24 (by decide), hcap1]
      linarith [hwOpt2.2.1, hwOpt2.2.2]
  obtain ⟨hLP2Opt, hOpt2, _⟩ :=
    greedyPrefixWait_lp2_optimal_of_rideTime_nonbinding hwin hload hrideOpt
  obtain ⟨hLP1Opt, hOpt1, _⟩ :=
    greedyPrefixWait_lp1_optimal_of_rideTime_nonbinding (directTravel := directTravel)
      hprec hwin hload hrideOpt
  have hLP2Sub : IsLP2Feasible arr dep service travel pickup dropoff maxRide wSub := by
    rw [isLP2Feasible_iff]
    refine ⟨isPrefixWaitFeasible_fin6 (Δ := Δ) (Θ := Θ)
      (fun i ↦ by fin_cases i <;> norm_num [wSub])
      (by rw [hmin0, hmax0]; norm_num [wSub]) (by rw [hmin1, hmax1]; norm_num [wSub])
      (by rw [hmin2, hmax2]; norm_num [wSub]) (by rw [hmin3, hmax3]; norm_num [wSub])
      (by rw [hmin4, hmax4]; norm_num [wSub]) (by rw [hmin5, hmax5]; norm_num [wSub]), fun r ↦ ?_⟩
    fin_cases r
    · change Scheduling.cumWait wSub 3 - Scheduling.cumWait wSub 1 ≤
        rideTimeWaitCap travel service pickup dropoff maxRide 0
      rw [cumWait_sub_fin6_pair wSub 1 2 3 (by decide) hset13 (by decide), hcap0]
      norm_num [wSub]
    · change Scheduling.cumWait wSub 4 - Scheduling.cumWait wSub 2 ≤
        rideTimeWaitCap travel service pickup dropoff maxRide 1
      rw [cumWait_sub_fin6_pair wSub 2 3 4 (by decide) hset24 (by decide), hcap1]
      norm_num [wSub]
  have hLP1Sub : IsLP1Feasible arr dep service travel pickup dropoff maxRide TSub :=
    (isLP1Feasible_scheduleOfWait_iff arr dep service travel pickup dropoff maxRide wSub).mpr
      hLP2Sub
  have hcostSub : ∑ j : Fin 6, c j * wSub j = 6 := by
    rw [Fin.sum_univ_six]
    simp_rw [hc_val]
    norm_num [wSub]
  have hlt2 : ∑ j : Fin 6, c j * wOpt j < ∑ j : Fin 6, c j * wSub j := by linarith
  have hlt1 : weightedExcessRideTime service pickup dropoff directTravel reqLoad TOpt <
      weightedExcessRideTime service pickup dropoff directTravel reqLoad TSub := by
    rw [weightedExcessRideTime_scheduleOfWait _ _ _ _ _ _ _ wOpt hprec,
      weightedExcessRideTime_scheduleOfWait _ _ _ _ _ _ _ wSub hprec]
    linarith
  have htight : ∑ i : Fin 6, wOpt i = Δ (Fin.last 5) :=
    Scheduling.sum_greedyPrefixWait_eq (Scheduling.minCumWait_mono arr step)
      (Scheduling.minCumWait_nonneg arr step 0) hwin
  refine ⟨fun i ↦ by fin_cases i <;> norm_num [travel],
    fun i ↦ by fin_cases i <;> norm_num [service], hprec,
    ⟨0, by rw [hls0]; norm_num [dep]⟩, by change 0 < Δ 5; linarith, ?_,
    hLP1Opt, hLP2Opt, hLP1Sub, hLP2Sub, hOpt1, hOpt2, hlt2, hlt1, htight⟩
  intro r
  fin_cases r
  · exact hcap0.symm ▸ (by norm_num : (0 : ℝ) < 2)
  · exact hcap1.symm ▸ (by norm_num : (0 : ℝ) < 3)

/-- Concrete 4-node (`Fin 4`), 1-request (`Fin 1`) DARP witness where time windows and consecutive
step durations alone are feasible (`IsRouteTimeFeasible` is nonempty) and `rideTimeWaitCap` is
strictly positive, yet `(LP1)` and `(LP2)` are both infeasible due to the maximum ride-time
constraint. -/
theorem darpLP_rideTime_infeasible_witness_fin4 :
    let travel : Fin 3 → ℝ := ![2, 4, 2]
    let service : Fin 4 → ℝ := ![0, 1, 1, 0]
    let arr : Fin 4 → ℝ := ![0, 2, 10, 13]
    let dep : Fin 4 → ℝ := ![2, 3, 15, 17]
    let pickup : Fin 1 → Fin 4 := ![1]
    let dropoff : Fin 1 → Fin 4 := ![2]
    let maxRide : Fin 1 → ℝ := ![5]
    (∀ i, 0 < travel i) ∧
    (∀ i, 0 ≤ service i) ∧
    (∀ r, pickup r < dropoff r) ∧
    (∀ r, 0 < rideTimeWaitCap travel service pickup dropoff maxRide r) ∧
    (∃ T, Scheduling.IsRouteTimeFeasible arr dep (routeStep travel service) T) ∧
    (¬ ∃ T, IsLP1Feasible arr dep service travel pickup dropoff maxRide T) ∧
    (¬ ∃ w, IsLP2Feasible arr dep service travel pickup dropoff maxRide w) := by
  intro travel service arr dep pickup dropoff maxRide
  let step := routeStep travel service
  have hstep : ∀ i : Fin 3, step i = (![2, 5, 3] : Fin 3 → ℝ) i := fun i ↦ by
    fin_cases i <;> simp [step, routeStep_apply, travel, service] <;> norm_num
  have hcs0 : Scheduling.cumStep step 0 = 0 := Scheduling.cumStep_zero step
  have hcs1 : Scheduling.cumStep step 1 = 2 := by
    change Scheduling.cumStep step (0 : Fin 3).succ = 2
    rw [Scheduling.cumStep_succ, show (0 : Fin 3).castSucc = 0 from rfl, hcs0, hstep 0]
    norm_num
  have hcs2 : Scheduling.cumStep step 2 = 7 := by
    change Scheduling.cumStep step (1 : Fin 3).succ = 7
    rw [Scheduling.cumStep_succ, show (1 : Fin 3).castSucc = 1 from rfl, hcs1, hstep 1]
    norm_num
  have hcap0 : rideTimeWaitCap travel service pickup dropoff maxRide 0 = 1 := by
    rw [rideTimeWaitCap_apply]
    change maxRide 0 - (Scheduling.cumStep step 2 - Scheduling.cumStep step 1 - service 1) = 1
    rw [hcs2, hcs1]; norm_num [maxRide, service]
  have htw : ∃ T, Scheduling.IsRouteTimeFeasible arr dep step T := by
    refine ⟨![0, 2, 10, 13], (Scheduling.isRouteTimeFeasible_iff ..).mpr ⟨fun i ↦ ?_, fun i ↦ ?_⟩⟩
    · fin_cases i
      · change (0 : ℝ) + step 0 ≤ 2; rw [hstep 0]; norm_num
      · change (2 : ℝ) + step 1 ≤ 10; rw [hstep 1]; norm_num
      · change (10 : ℝ) + step 2 ≤ 13; rw [hstep 2]; norm_num
    · fin_cases i <;> norm_num [arr, dep]
  have hnoLP1 : ¬ ∃ T, IsLP1Feasible arr dep service travel pickup dropoff maxRide T := by
    rintro ⟨T, hT⟩
    rw [isLP1Feasible_iff, Scheduling.isRouteTimeFeasible_iff] at hT
    have h1 : T 1 ≤ 3 := by simpa [dep] using (hT.1.2 1).2
    have h2 : 10 ≤ T 2 := by simpa [arr] using (hT.1.2 2).1
    have hride : T 2 - T 1 - 1 ≤ 5 := by simpa [pickup, dropoff, service, maxRide] using hT.2 0
    linarith
  have hnoLP2 : ¬ ∃ w, IsLP2Feasible arr dep service travel pickup dropoff maxRide w := by
    rintro ⟨w, hw⟩
    exact hnoLP1 ⟨Scheduling.scheduleOfWait (arr 0) step w,
      (isLP1Feasible_scheduleOfWait_iff arr dep service travel pickup dropoff maxRide w).mpr hw⟩
  refine ⟨fun i ↦ by fin_cases i <;> norm_num [travel],
    fun i ↦ by fin_cases i <;> norm_num [service],
    fun r ↦ by fin_cases r; simp [pickup, dropoff],
    fun r ↦ by fin_cases r; exact hcap0.symm ▸ (by norm_num : (0 : ℝ) < 1),
    htw, hnoLP1, hnoLP2⟩

end ConcreteWitnesses

end Papers.arxiv_2211_07347
