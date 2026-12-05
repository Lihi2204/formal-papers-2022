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

public import Papers.arxiv_2211_07347.SchedulingLP

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases

/-!
# Battery Management Constraints and Heuristic for e-ADARP Routes

Formalization of the integrated electric autonomous dial-a-ride (e-ADARP) battery management
constraints, closed-form battery inventory trajectory, empty-station request invariance, repaired
forward-pass battery management heuristic, zero- and single-station optimality theorems, and
concrete feasibility/suboptimality witnesses from Section 4 (`\label{battery}`) of Claudia
Bongiovanni, Nikolas Geroliminis, and Mor Kaspi, *A ride time-oriented scheduling algorithm for
dial-a-ride problems* (arXiv:2211.07347).

## Main declarations

All declarations live in `namespace Papers.«arxiv-2211.07347»`:

- **Battery and e-ADARP feasibility**: `IsBatteryFeasible`, `IsEADARPFeasible`,
  `IsEmptyAtStations`, `isEmptyAtStations_iff_onboardCount_zero`.
- **Closed-form battery trajectory**: `cumDischarge`, `cumRecharge`, `batteryTrajectory`,
  `batteryLevel_eq_trajectory`, `batteryLevel_eq_trajectory_of_feasible`.
- **Empty-station shift invariance**: `shiftFrom`, `shiftFrom_preserves_ride`,
  `shiftFrom_preserves_totalExcessRideTime`, `shiftFrom_preserves_weightedExcessRideTime`,
  `shiftFrom_preserves_isLP1Feasible`.
- **Repaired battery management heuristic**: `batteryHeuristicStep`, `batteryHeuristicState`,
  `batteryManagementHeuristic`, `station_gap_nonneg`, `batteryHeuristicStep_mem_stepOk`,
  `batteryManagementHeuristic_sound`.
- **Zero- and single-station optimality**: `isBatteryFeasible_empty_stations_iff`,
  `single_station_greedy_max_terminal_battery`, `isEADARPFeasible_singleton_terminal_le`.
- **Concrete witnesses**: `eadarp_single_station_feasible_witness_fin5`,
  `eadarp_two_station_suboptimal_witness_fin5`.

## Source correspondence

Corresponds to Section 4 (`\label{battery}`, lines 327–396) of
`template.tex` (arXiv:2211.07347):

- `\label{eq:batt1}`–`\label{eq:batt11}`: `IsBatteryFeasible`, `IsEADARPFeasible`,
  `IsEmptyAtStations`, `cumDischarge`, `cumRecharge`, `batteryTrajectory`,
  `batteryLevel_eq_trajectory`.
- `\label{alg:algorithm2}`: repaired forward-pass heuristic `batteryHeuristicStep`,
  `batteryHeuristicState`, `batteryManagementHeuristic`, `station_gap_nonneg`,
  `batteryHeuristicStep_mem_stepOk`, and soundness theorem `batteryManagementHeuristic_sound`.
- Section `\label{battery}` prose claims on zero- and single-station feasibility and
  multi-station heuristic suboptimality: `isBatteryFeasible_empty_stations_iff`,
  `single_station_greedy_max_terminal_battery`, `isEADARPFeasible_singleton_terminal_le`,
  `eadarp_single_station_feasible_witness_fin5`, `eadarp_two_station_suboptimal_witness_fin5`.
-/

@[expose] public section

namespace Papers.arxiv_2211_07347

/-! ### Integrated e-ADARP battery constraints and empty-station condition -/

section BatteryConstraints

/-- Battery feasibility predicate along a fixed route of `m + 1` nodes (`m` arcs), encoding
initial battery inventory `initBattery`, non-station discharge transitions, station recharge and
capacity upper bounds (`batteryCap`), terminal battery floor `minEndRatio * batteryCap`,
charging-duration consistency with node start times `T`, and nonnegativity of `B` and `E`. -/
def IsBatteryFeasible {m : ℕ} (stations : Finset (Fin m))
    (initBattery batteryCap minEndRatio : ℝ)
    (travel discharge chargeRate : Fin m → ℝ)
    (T B : Fin (m + 1) → ℝ) (E : Fin m → ℝ) : Prop :=
  B 0 = initBattery ∧
    (∀ i : Fin m, i ∉ stations → B i.succ = B i.castSucc - discharge i) ∧
    (∀ s ∈ stations, B s.succ = B s.castSucc + chargeRate s * E s - discharge s) ∧
    (∀ s ∈ stations, B s.castSucc + chargeRate s * E s ≤ batteryCap) ∧
    minEndRatio * batteryCap ≤ B (Fin.last m) ∧
    (∀ s ∈ stations, E s = T s.succ - travel s - T s.castSucc) ∧
    (∀ i : Fin (m + 1), 0 ≤ B i) ∧
    (∀ s ∈ stations, 0 ≤ E s)

lemma isBatteryFeasible_def {m : ℕ} (stations : Finset (Fin m))
    (initBattery batteryCap minEndRatio : ℝ) (travel discharge chargeRate : Fin m → ℝ)
    (T B : Fin (m + 1) → ℝ) (E : Fin m → ℝ) :
    IsBatteryFeasible stations initBattery batteryCap minEndRatio travel discharge chargeRate
        T B E =
      (B 0 = initBattery ∧
        (∀ i : Fin m, i ∉ stations → B i.succ = B i.castSucc - discharge i) ∧
        (∀ s ∈ stations, B s.succ = B s.castSucc + chargeRate s * E s - discharge s) ∧
        (∀ s ∈ stations, B s.castSucc + chargeRate s * E s ≤ batteryCap) ∧
        minEndRatio * batteryCap ≤ B (Fin.last m) ∧
        (∀ s ∈ stations, E s = T s.succ - travel s - T s.castSucc) ∧
        (∀ i : Fin (m + 1), 0 ≤ B i) ∧ (∀ s ∈ stations, 0 ≤ E s)) := rfl

@[simp, grind =]
lemma isBatteryFeasible_iff {m : ℕ} (stations : Finset (Fin m))
    (initBattery batteryCap minEndRatio : ℝ) (travel discharge chargeRate : Fin m → ℝ)
    (T B : Fin (m + 1) → ℝ) (E : Fin m → ℝ) :
    IsBatteryFeasible stations initBattery batteryCap minEndRatio travel discharge chargeRate
        T B E ↔
      B 0 = initBattery ∧
        (∀ i : Fin m, i ∉ stations → B i.succ = B i.castSucc - discharge i) ∧
        (∀ s ∈ stations, B s.succ = B s.castSucc + chargeRate s * E s - discharge s) ∧
        (∀ s ∈ stations, B s.castSucc + chargeRate s * E s ≤ batteryCap) ∧
        minEndRatio * batteryCap ≤ B (Fin.last m) ∧
        (∀ s ∈ stations, E s = T s.succ - travel s - T s.castSucc) ∧
        (∀ i : Fin (m + 1), 0 ≤ B i) ∧ (∀ s ∈ stations, 0 ≤ E s) := Iff.rfl

/-- Integrated e-ADARP feasibility combining `(LP1)` time-window, precedence, and maximum
ride-time feasibility with `IsBatteryFeasible`. -/
def IsEADARPFeasible {m n : ℕ} (arr dep service : Fin (m + 1) → ℝ) (travel : Fin m → ℝ)
    (pickup dropoff : Fin n → Fin (m + 1)) (maxRide : Fin n → ℝ)
    (stations : Finset (Fin m)) (initBattery batteryCap minEndRatio : ℝ)
    (discharge chargeRate : Fin m → ℝ)
    (T B : Fin (m + 1) → ℝ) (E : Fin m → ℝ) : Prop :=
  IsLP1Feasible arr dep service travel pickup dropoff maxRide T ∧
    IsBatteryFeasible stations initBattery batteryCap minEndRatio travel discharge chargeRate T B E

lemma isEADARPFeasible_def {m n : ℕ} (arr dep service : Fin (m + 1) → ℝ) (travel : Fin m → ℝ)
    (pickup dropoff : Fin n → Fin (m + 1)) (maxRide : Fin n → ℝ)
    (stations : Finset (Fin m)) (initBattery batteryCap minEndRatio : ℝ)
    (discharge chargeRate : Fin m → ℝ) (T B : Fin (m + 1) → ℝ) (E : Fin m → ℝ) :
    IsEADARPFeasible arr dep service travel pickup dropoff maxRide stations initBattery batteryCap
        minEndRatio discharge chargeRate T B E =
      (IsLP1Feasible arr dep service travel pickup dropoff maxRide T ∧
        IsBatteryFeasible stations initBattery batteryCap minEndRatio travel discharge chargeRate
          T B E) := rfl

@[simp, grind =]
lemma isEADARPFeasible_iff {m n : ℕ} (arr dep service : Fin (m + 1) → ℝ) (travel : Fin m → ℝ)
    (pickup dropoff : Fin n → Fin (m + 1)) (maxRide : Fin n → ℝ)
    (stations : Finset (Fin m)) (initBattery batteryCap minEndRatio : ℝ)
    (discharge chargeRate : Fin m → ℝ) (T B : Fin (m + 1) → ℝ) (E : Fin m → ℝ) :
    IsEADARPFeasible arr dep service travel pickup dropoff maxRide stations initBattery batteryCap
        minEndRatio discharge chargeRate T B E ↔
      IsLP1Feasible arr dep service travel pickup dropoff maxRide T ∧
        IsBatteryFeasible stations initBattery batteryCap minEndRatio travel discharge chargeRate
          T B E := Iff.rfl

/-- Empty-vehicle condition at charging stations: for every station `s ∈ stations`, no request is
active across the arc from `s.castSucc` to `s.succ`. -/
def IsEmptyAtStations {m n : ℕ} (pickup dropoff : Fin n → Fin (m + 1))
    (stations : Finset (Fin m)) : Prop :=
  ∀ s ∈ stations, activeRequestsAt pickup dropoff s.succ = ∅

lemma isEmptyAtStations_def {m n : ℕ} (pickup dropoff : Fin n → Fin (m + 1))
    (stations : Finset (Fin m)) :
    IsEmptyAtStations pickup dropoff stations =
      ∀ s ∈ stations, activeRequestsAt pickup dropoff s.succ = ∅ := rfl

@[simp, grind =]
lemma isEmptyAtStations_iff {m n : ℕ} (pickup dropoff : Fin n → Fin (m + 1))
    (stations : Finset (Fin m)) :
    IsEmptyAtStations pickup dropoff stations ↔
      ∀ s ∈ stations, activeRequestsAt pickup dropoff s.succ = ∅ := Iff.rfl

/-- Charging stations have zero active requests if and only if the unit-load onboard count
vanishes at `s.succ` for every `s ∈ stations`. -/
theorem isEmptyAtStations_iff_onboardCount_zero {m n : ℕ}
    (pickup dropoff : Fin n → Fin (m + 1)) (stations : Finset (Fin m)) :
    IsEmptyAtStations pickup dropoff stations ↔
      ∀ s ∈ stations, onboardCount pickup dropoff s.succ = 0 := by
  rw [isEmptyAtStations_iff]
  refine forall₂_congr fun s _ ↦ ?_
  rw [onboardCount_apply, onboardLoad_apply]
  simp [Finset.card_eq_zero]

end BatteryConstraints

/-! ### Closed-form battery trajectory -/

section BatteryTrajectory

/-- Cumulative battery discharge prior to route node `i`. -/
def cumDischarge {m : ℕ} (discharge : Fin m → ℝ) (i : Fin (m + 1)) : ℝ :=
  ∑ j : Fin m with j.1 < i.1, discharge j

lemma cumDischarge_def {m : ℕ} (discharge : Fin m → ℝ) (i : Fin (m + 1)) :
    cumDischarge discharge i = ∑ j : Fin m with j.1 < i.1, discharge j := rfl

@[simp]
lemma cumDischarge_zero {m : ℕ} (discharge : Fin m → ℝ) :
    cumDischarge discharge 0 = 0 := by
  simp [cumDischarge]

lemma cumDischarge_succ {m : ℕ} (discharge : Fin m → ℝ) (i : Fin m) :
    cumDischarge discharge i.succ = cumDischarge discharge i.castSucc + discharge i := by
  have hset : (Finset.univ.filter fun j : Fin m ↦ j.1 < i.succ.1) =
      insert i (Finset.univ.filter fun j : Fin m ↦ j.1 < i.castSucc.1) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Fin.val_succ, Fin.val_castSucc, Fin.ext_iff]
    omega
  rw [cumDischarge, hset, Finset.sum_insert (by simp), cumDischarge, add_comm]

/-- Cumulative battery recharge at stations visited strictly prior to route node `i`. -/
def cumRecharge {m : ℕ} (stations : Finset (Fin m)) (chargeRate E : Fin m → ℝ)
    (i : Fin (m + 1)) : ℝ :=
  ∑ s ∈ stations with s.1 < i.1, chargeRate s * E s

lemma cumRecharge_def {m : ℕ} (stations : Finset (Fin m)) (chargeRate E : Fin m → ℝ)
    (i : Fin (m + 1)) :
    cumRecharge stations chargeRate E i =
      ∑ s ∈ stations with s.1 < i.1, chargeRate s * E s := rfl

@[simp]
lemma cumRecharge_zero {m : ℕ} (stations : Finset (Fin m)) (chargeRate E : Fin m → ℝ) :
    cumRecharge stations chargeRate E 0 = 0 := by
  simp [cumRecharge]

lemma cumRecharge_empty {m : ℕ} (chargeRate E : Fin m → ℝ) (i : Fin (m + 1)) :
    cumRecharge (∅ : Finset (Fin m)) chargeRate E i = 0 := by
  simp [cumRecharge]

lemma cumRecharge_succ_mem {m : ℕ} {stations : Finset (Fin m)} (chargeRate E : Fin m → ℝ)
    {i : Fin m} (hi : i ∈ stations) :
    cumRecharge stations chargeRate E i.succ =
      cumRecharge stations chargeRate E i.castSucc + chargeRate i * E i := by
  have hset : (stations.filter fun s : Fin m ↦ s.1 < i.succ.1) =
      insert i (stations.filter fun s : Fin m ↦ s.1 < i.castSucc.1) := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_insert, Fin.val_succ, Fin.val_castSucc]
    constructor
    · intro ⟨hs, hlt⟩
      by_cases heq : s = i
      · exact Or.inl heq
      · have hne : s.1 ≠ i.1 := fun h ↦ heq (Fin.ext h)
        exact Or.inr ⟨hs, by omega⟩
    · rintro (heq | ⟨hs, hlt⟩)
      · exact ⟨heq ▸ hi, by subst heq; omega⟩
      · exact ⟨hs, by omega⟩
  rw [cumRecharge, hset, Finset.sum_insert (by simp), cumRecharge, add_comm]

lemma cumRecharge_succ_not_mem {m : ℕ} {stations : Finset (Fin m)} (chargeRate E : Fin m → ℝ)
    {i : Fin m} (hi : i ∉ stations) :
    cumRecharge stations chargeRate E i.succ = cumRecharge stations chargeRate E i.castSucc := by
  have hset : (stations.filter fun s : Fin m ↦ s.1 < i.succ.1) =
      stations.filter fun s : Fin m ↦ s.1 < i.castSucc.1 := by
    ext s
    simp only [Finset.mem_filter, Fin.val_succ, Fin.val_castSucc]
    constructor
    · intro ⟨hs, hlt⟩
      have hne : s ≠ i := fun h ↦ hi (h ▸ hs)
      have hne1 : s.1 ≠ i.1 := fun h ↦ hne (Fin.ext h)
      exact ⟨hs, by omega⟩
    · intro ⟨hs, hlt⟩
      exact ⟨hs, by omega⟩
  rw [cumRecharge, hset, cumRecharge]

lemma cumRecharge_singleton_last {m : ℕ} (s : Fin m) (chargeRate E : Fin m → ℝ) :
    cumRecharge ({s} : Finset (Fin m)) chargeRate E (Fin.last m) = chargeRate s * E s := by
  have hset : (({s} : Finset (Fin m)).filter fun j ↦ j.1 < (Fin.last m).1) = {s} := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_singleton, Fin.val_last, and_iff_left_iff_imp]
    intro hj
    subst hj
    exact j.2
  rw [cumRecharge, hset, Finset.sum_singleton]

/-- Closed-form battery inventory trajectory at route node `i`: initial battery plus cumulative
recharge prior to `i` minus cumulative discharge prior to `i`. -/
def batteryTrajectory {m : ℕ} (stations : Finset (Fin m)) (initBattery : ℝ)
    (discharge chargeRate E : Fin m → ℝ) (i : Fin (m + 1)) : ℝ :=
  initBattery + cumRecharge stations chargeRate E i - cumDischarge discharge i

lemma batteryTrajectory_def {m : ℕ} (stations : Finset (Fin m)) (initBattery : ℝ)
    (discharge chargeRate E : Fin m → ℝ) (i : Fin (m + 1)) :
    batteryTrajectory stations initBattery discharge chargeRate E i =
      initBattery + cumRecharge stations chargeRate E i - cumDischarge discharge i := rfl

@[simp, grind =]
lemma batteryTrajectory_apply {m : ℕ} (stations : Finset (Fin m)) (initBattery : ℝ)
    (discharge chargeRate E : Fin m → ℝ) (i : Fin (m + 1)) :
    batteryTrajectory stations initBattery discharge chargeRate E i =
      initBattery + cumRecharge stations chargeRate E i - cumDischarge discharge i := rfl

lemma batteryTrajectory_zero {m : ℕ} (stations : Finset (Fin m)) (initBattery : ℝ)
    (discharge chargeRate E : Fin m → ℝ) :
    batteryTrajectory stations initBattery discharge chargeRate E 0 = initBattery := by
  simp [batteryTrajectory_apply]

/-- Closed-form battery trajectory identity under the initial and consecutive battery transition
equations. -/
theorem batteryLevel_eq_trajectory {m : ℕ} (stations : Finset (Fin m)) (initBattery : ℝ)
    (discharge chargeRate : Fin m → ℝ) (B : Fin (m + 1) → ℝ) (E : Fin m → ℝ)
    (hinit : B 0 = initBattery)
    (hnon : ∀ i : Fin m, i ∉ stations → B i.succ = B i.castSucc - discharge i)
    (hstat : ∀ s ∈ stations, B s.succ = B s.castSucc + chargeRate s * E s - discharge s)
    (i : Fin (m + 1)) :
    B i = batteryTrajectory stations initBattery discharge chargeRate E i := by
  induction i using Fin.induction with
  | zero => rw [hinit, batteryTrajectory_zero]
  | succ j ih =>
    rw [batteryTrajectory_apply, cumDischarge_succ]
    by_cases hj : j ∈ stations
    · rw [hstat j hj, ih, batteryTrajectory_apply, cumRecharge_succ_mem chargeRate E hj]
      ring
    · rw [hnon j hj, ih, batteryTrajectory_apply, cumRecharge_succ_not_mem chargeRate E hj]
      ring

/-- Closed-form battery trajectory identity under `IsBatteryFeasible`. -/
theorem batteryLevel_eq_trajectory_of_feasible {m : ℕ} {stations : Finset (Fin m)}
    {initBattery batteryCap minEndRatio : ℝ} {travel discharge chargeRate : Fin m → ℝ}
    {T B : Fin (m + 1) → ℝ} {E : Fin m → ℝ}
    (hB : IsBatteryFeasible stations initBattery batteryCap minEndRatio travel discharge
      chargeRate T B E) (i : Fin (m + 1)) :
    B i = batteryTrajectory stations initBattery discharge chargeRate E i := by
  rw [isBatteryFeasible_iff] at hB
  exact batteryLevel_eq_trajectory stations initBattery discharge chargeRate B E hB.1 hB.2.1
    hB.2.2.1 i

end BatteryTrajectory

/-! ### Request-invariance across empty-vehicle charging stations -/

section StationShiftInvariance

/-- Uniformly shifts all schedule start times from node `k₀` onward by `δ`, leaving start times
strictly prior to `k₀` unchanged. -/
def shiftFrom {m : ℕ} (k₀ : Fin (m + 1)) (δ : ℝ) (T : Fin (m + 1) → ℝ)
    (k : Fin (m + 1)) : ℝ :=
  if k₀ ≤ k then T k + δ else T k

lemma shiftFrom_def {m : ℕ} (k₀ : Fin (m + 1)) (δ : ℝ) (T : Fin (m + 1) → ℝ)
    (k : Fin (m + 1)) :
    shiftFrom k₀ δ T k = if k₀ ≤ k then T k + δ else T k := rfl

@[simp, grind =]
lemma shiftFrom_apply {m : ℕ} (k₀ : Fin (m + 1)) (δ : ℝ) (T : Fin (m + 1) → ℝ)
    (k : Fin (m + 1)) :
    shiftFrom k₀ δ T k = if k₀ ≤ k then T k + δ else T k := rfl

/-- Shifting start times from node `s.succ` onward preserves the duration between pickup and
dropoff for any request `r` not active at `s.succ`. -/
theorem shiftFrom_preserves_ride {m n : ℕ} (pickup dropoff : Fin n → Fin (m + 1))
    (s : Fin m) (δ : ℝ) (T : Fin (m + 1) → ℝ) {r : Fin n}
    (hprec : pickup r < dropoff r) (hnot : r ∉ activeRequestsAt pickup dropoff s.succ) :
    shiftFrom s.succ δ T (dropoff r) - shiftFrom s.succ δ T (pickup r) =
      T (dropoff r) - T (pickup r) := by
  rw [mem_activeRequestsAt_iff] at hnot
  simp only [shiftFrom_apply]
  by_cases hp : s.succ ≤ pickup r
  · have hd : s.succ ≤ dropoff r := le_trans hp (le_of_lt hprec)
    simp only [hp, hd, ↓reduceIte]
    ring
  · have hp_lt : pickup r < s.succ := lt_of_not_ge hp
    have hd_lt : ¬ s.succ ≤ dropoff r := fun hd ↦ hnot ⟨hp_lt, hd⟩
    simp only [hp, hd_lt, ↓reduceIte]

/-- Shifting start times at an empty charging station `s ∈ stations` preserves
`totalExcessRideTime`. -/
theorem shiftFrom_preserves_totalExcessRideTime {m n : ℕ} (service : Fin (m + 1) → ℝ)
    (pickup dropoff : Fin n → Fin (m + 1)) (directTravel : Fin n → ℝ)
    (stations : Finset (Fin m)) {s : Fin m} (hs : s ∈ stations)
    (hempty : IsEmptyAtStations pickup dropoff stations) (hprec : ∀ r, pickup r < dropoff r)
    (δ : ℝ) (T : Fin (m + 1) → ℝ) :
    totalExcessRideTime service pickup dropoff directTravel (shiftFrom s.succ δ T) =
      totalExcessRideTime service pickup dropoff directTravel T := by
  rw [totalExcessRideTime_apply, totalExcessRideTime_apply]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hnot : r ∉ activeRequestsAt pickup dropoff s.succ := by
    rw [((isEmptyAtStations_iff pickup dropoff stations).mp hempty) s hs]
    exact Finset.notMem_empty r
  rw [excessRideTime_apply, excessRideTime_apply,
    shiftFrom_preserves_ride pickup dropoff s δ T (hprec r) hnot]

/-- Shifting start times at an empty charging station `s ∈ stations` preserves
`weightedExcessRideTime`. -/
theorem shiftFrom_preserves_weightedExcessRideTime {m n : ℕ} (service : Fin (m + 1) → ℝ)
    (pickup dropoff : Fin n → Fin (m + 1)) (directTravel reqLoad : Fin n → ℝ)
    (stations : Finset (Fin m)) {s : Fin m} (hs : s ∈ stations)
    (hempty : IsEmptyAtStations pickup dropoff stations) (hprec : ∀ r, pickup r < dropoff r)
    (δ : ℝ) (T : Fin (m + 1) → ℝ) :
    weightedExcessRideTime service pickup dropoff directTravel reqLoad (shiftFrom s.succ δ T) =
      weightedExcessRideTime service pickup dropoff directTravel reqLoad T := by
  rw [weightedExcessRideTime_apply, weightedExcessRideTime_apply]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hnot : r ∉ activeRequestsAt pickup dropoff s.succ := by
    rw [((isEmptyAtStations_iff pickup dropoff stations).mp hempty) s hs]
    exact Finset.notMem_empty r
  rw [excessRideTime_apply, excessRideTime_apply,
    shiftFrom_preserves_ride pickup dropoff s δ T (hprec r) hnot]

/-- Shifting start times at an empty charging station `s ∈ stations` by a nonnegative increment
`δ` that respects tightened latest-start bounds on all nodes `k ≥ s.succ` preserves `(LP1)`
feasibility. -/
theorem shiftFrom_preserves_isLP1Feasible {m n : ℕ} (arr dep service : Fin (m + 1) → ℝ)
    (travel : Fin m → ℝ) (pickup dropoff : Fin n → Fin (m + 1)) (maxRide : Fin n → ℝ)
    (stations : Finset (Fin m)) {s : Fin m} (hs : s ∈ stations)
    (hempty : IsEmptyAtStations pickup dropoff stations) (hprec : ∀ r, pickup r < dropoff r)
    {δ : ℝ} (hδ : 0 ≤ δ) {T : Fin (m + 1) → ℝ}
    (hT : IsLP1Feasible arr dep service travel pickup dropoff maxRide T)
    (hslack : ∀ k, s.succ ≤ k →
      T k + δ ≤ Scheduling.latestStart dep (routeStep travel service) k) :
    IsLP1Feasible arr dep service travel pickup dropoff maxRide (shiftFrom s.succ δ T) := by
  rw [isLP1Feasible_iff] at hT ⊢
  obtain ⟨hRT, hride⟩ := hT
  rw [Scheduling.isRouteTimeFeasible_iff] at hRT ⊢
  refine ⟨⟨fun i ↦ ?_, fun k ↦ ?_⟩, fun r ↦ ?_⟩
  · simp only [shiftFrom_apply]
    by_cases hcs : s.succ ≤ i.castSucc
    · have hsc : s.succ ≤ i.succ := le_trans hcs (Fin.castSucc_le_succ i)
      simp only [hcs, hsc, ↓reduceIte]
      linarith [hRT.1 i]
    · by_cases hsc : s.succ ≤ i.succ
      · simp only [hcs, hsc, ↓reduceIte]; linarith [hRT.1 i]
      · simp only [hcs, hsc, ↓reduceIte]; exact hRT.1 i
  · simp only [shiftFrom_apply]
    split_ifs with hk
    · exact ⟨le_trans (hRT.2 k).1 (by linarith),
        le_trans (hslack k hk) (Scheduling.latestStart_le dep (routeStep travel service) k)⟩
    · exact hRT.2 k
  · have hnot : r ∉ activeRequestsAt pickup dropoff s.succ := by
      rw [((isEmptyAtStations_iff pickup dropoff stations).mp hempty) s hs]
      exact Finset.notMem_empty r
    rw [shiftFrom_preserves_ride pickup dropoff s δ T (hprec r) hnot]
    exact hride r

end StationShiftInvariance

/-! ### Repaired battery management heuristic and soundness -/

section BatteryHeuristic

/-- Single forward-pass step of the repaired battery management heuristic at arc index `i : Fin m`:
checks nonnegativity of `B i.castSucc`; at charging stations `i ∈ stations`, expands charging
duration by the maximum nonnegative shift bounded by downstream latest-start slack and remaining
battery capacity, shifts `T` from `i.succ` onward, checks charging nonnegativity and capacity
bounds, and updates `B i.succ`; at non-station arcs, sets `E i = 0` and subtracts `discharge i`. -/
noncomputable def batteryHeuristicStep {m : ℕ}
    (dep service : Fin (m + 1) → ℝ) (travel : Fin m → ℝ)
    (stations : Finset (Fin m)) (batteryCap : ℝ)
    (discharge chargeRate : Fin m → ℝ) (i : Fin m)
    (state : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ) × (Fin m → ℝ) × Bool) :
    (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ) × (Fin m → ℝ) × Bool :=
  let T := state.1
  let B := state.2.1
  let E := state.2.2.1
  let check := state.2.2.2
  if i ∈ stations then
    let gap := T i.succ - travel i - T i.castSucc
    let slackT := (Finset.Ici i.succ).inf' ⟨i.succ, Finset.mem_Ici.mpr le_rfl⟩
      (fun k ↦ Scheduling.latestStart dep (routeStep travel service) k - T k)
    let maxRemCharge := (batteryCap - B i.castSucc) / chargeRate i - gap
    let δ := max 0 (min slackT maxRemCharge)
    let E_i := gap + δ
    let T' := shiftFrom i.succ δ T
    let E' := Function.update E i E_i
    let B' := Function.update B i.succ (B i.castSucc + chargeRate i * E_i - discharge i)
    let stepOk :=
      if 0 ≤ B i.castSucc ∧ 0 ≤ E_i ∧ B i.castSucc + chargeRate i * E_i ≤ batteryCap
      then true else false
    (T', B', E', check && stepOk)
  else
    let E' := Function.update E i 0
    let B' := Function.update B i.succ (B i.castSucc - discharge i)
    let stepOk := if 0 ≤ B i.castSucc then true else false
    (T, B', E', check && stepOk)

lemma batteryHeuristicStep_def {m : ℕ}
    (dep service : Fin (m + 1) → ℝ) (travel : Fin m → ℝ)
    (stations : Finset (Fin m)) (batteryCap : ℝ) (discharge chargeRate : Fin m → ℝ) (i : Fin m)
    (state : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ) × (Fin m → ℝ) × Bool) :
    batteryHeuristicStep dep service travel stations batteryCap discharge chargeRate i state =
      (let T := state.1; let B := state.2.1; let E := state.2.2.1; let check := state.2.2.2
      if i ∈ stations then
        let gap := T i.succ - travel i - T i.castSucc
        let slackT := (Finset.Ici i.succ).inf' ⟨i.succ, Finset.mem_Ici.mpr le_rfl⟩
          (fun k ↦ Scheduling.latestStart dep (routeStep travel service) k - T k)
        let maxRemCharge := (batteryCap - B i.castSucc) / chargeRate i - gap
        let δ := max 0 (min slackT maxRemCharge)
        let E_i := gap + δ
        let stepOk :=
          if 0 ≤ B i.castSucc ∧ 0 ≤ E_i ∧ B i.castSucc + chargeRate i * E_i ≤ batteryCap
          then true else false
        (shiftFrom i.succ δ T,
          Function.update B i.succ (B i.castSucc + chargeRate i * E_i - discharge i),
          Function.update E i E_i, check && stepOk)
      else
        let stepOk := if 0 ≤ B i.castSucc then true else false
        (T, Function.update B i.succ (B i.castSucc - discharge i), Function.update E i 0,
          check && stepOk)) := rfl

lemma batteryHeuristicStep_mem {m : ℕ}
    (dep service : Fin (m + 1) → ℝ) (travel : Fin m → ℝ)
    (stations : Finset (Fin m)) (batteryCap : ℝ) (discharge chargeRate : Fin m → ℝ)
    {i : Fin m} (hi : i ∈ stations)
    (state : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ) × (Fin m → ℝ) × Bool) :
    batteryHeuristicStep dep service travel stations batteryCap discharge chargeRate i state =
      (let T := state.1; let B := state.2.1; let E := state.2.2.1; let check := state.2.2.2
      let gap := T i.succ - travel i - T i.castSucc
      let slackT := (Finset.Ici i.succ).inf' ⟨i.succ, Finset.mem_Ici.mpr le_rfl⟩
        (fun k ↦ Scheduling.latestStart dep (routeStep travel service) k - T k)
      let maxRemCharge := (batteryCap - B i.castSucc) / chargeRate i - gap
      let δ := max 0 (min slackT maxRemCharge)
      let E_i := gap + δ
      let stepOk :=
        if 0 ≤ B i.castSucc ∧ 0 ≤ E_i ∧ B i.castSucc + chargeRate i * E_i ≤ batteryCap
        then true else false
      (shiftFrom i.succ δ T,
        Function.update B i.succ (B i.castSucc + chargeRate i * E_i - discharge i),
        Function.update E i E_i, check && stepOk)) := by
  simp [batteryHeuristicStep_def, hi]

lemma batteryHeuristicStep_not_mem {m : ℕ}
    (dep service : Fin (m + 1) → ℝ) (travel : Fin m → ℝ)
    (stations : Finset (Fin m)) (batteryCap : ℝ) (discharge chargeRate : Fin m → ℝ)
    {i : Fin m} (hi : i ∉ stations)
    (state : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ) × (Fin m → ℝ) × Bool) :
    batteryHeuristicStep dep service travel stations batteryCap discharge chargeRate i state =
      (let T := state.1; let B := state.2.1; let E := state.2.2.1; let check := state.2.2.2
      let stepOk := if 0 ≤ B i.castSucc then true else false
      (T, Function.update B i.succ (B i.castSucc - discharge i), Function.update E i 0,
        check && stepOk)) := by
  simp [batteryHeuristicStep_def, hi]

/-- Prefix forward-pass state of the repaired battery management heuristic at route node `k`,
initialized with `B 0 = initBattery` and stepping through `0, ..., k - 1`. -/
noncomputable def batteryHeuristicState {m : ℕ}
    (dep service : Fin (m + 1) → ℝ) (travel : Fin m → ℝ)
    (stations : Finset (Fin m)) (initBattery batteryCap : ℝ)
    (discharge chargeRate : Fin m → ℝ) (T : Fin (m + 1) → ℝ) :
    Fin (m + 1) → (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ) × (Fin m → ℝ) × Bool :=
  Fin.induction
    (T, (fun j ↦ if j = 0 then initBattery else 0), 0, true)
    (fun k prev ↦
      batteryHeuristicStep dep service travel stations batteryCap discharge chargeRate k prev)

lemma batteryHeuristicState_def {m : ℕ}
    (dep service : Fin (m + 1) → ℝ) (travel : Fin m → ℝ)
    (stations : Finset (Fin m)) (initBattery batteryCap : ℝ)
    (discharge chargeRate : Fin m → ℝ) (T : Fin (m + 1) → ℝ) (k : Fin (m + 1)) :
    batteryHeuristicState dep service travel stations initBattery batteryCap discharge chargeRate
        T k =
      Fin.induction (T, (fun j ↦ if j = 0 then initBattery else 0), 0, true)
        (fun i prev ↦
          batteryHeuristicStep dep service travel stations batteryCap discharge chargeRate i prev)
        k := rfl

lemma batteryHeuristicState_zero {m : ℕ}
    (dep service : Fin (m + 1) → ℝ) (travel : Fin m → ℝ)
    (stations : Finset (Fin m)) (initBattery batteryCap : ℝ)
    (discharge chargeRate : Fin m → ℝ) (T : Fin (m + 1) → ℝ) :
    batteryHeuristicState dep service travel stations initBattery batteryCap discharge chargeRate
        T 0 =
      (T, (fun j ↦ if j = 0 then initBattery else 0), 0, true) :=
  Fin.induction_zero _ _

lemma batteryHeuristicState_succ {m : ℕ}
    (dep service : Fin (m + 1) → ℝ) (travel : Fin m → ℝ)
    (stations : Finset (Fin m)) (initBattery batteryCap : ℝ)
    (discharge chargeRate : Fin m → ℝ) (T : Fin (m + 1) → ℝ) (k : Fin m) :
    batteryHeuristicState dep service travel stations initBattery batteryCap discharge chargeRate
        T k.succ =
      batteryHeuristicStep dep service travel stations batteryCap discharge chargeRate k
        (batteryHeuristicState dep service travel stations initBattery batteryCap discharge
          chargeRate T k.castSucc) :=
  Fin.induction_succ _ _ k

/-- Repaired forward-pass battery management heuristic returning `(T', B', E', check)` after
scanning all arcs `0, ..., m - 1` and checking terminal nonnegativity and minimum battery level
`minEndRatio * batteryCap ≤ B' (Fin.last m)`. -/
noncomputable def batteryManagementHeuristic {m : ℕ}
    (dep service : Fin (m + 1) → ℝ) (travel : Fin m → ℝ)
    (stations : Finset (Fin m)) (initBattery batteryCap minEndRatio : ℝ)
    (discharge chargeRate : Fin m → ℝ) (T : Fin (m + 1) → ℝ) :
    (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ) × (Fin m → ℝ) × Bool :=
  let res :=
    batteryHeuristicState dep service travel stations initBattery batteryCap discharge chargeRate
      T (Fin.last m)
  let endOk :=
    if 0 ≤ res.2.1 (Fin.last m) ∧ minEndRatio * batteryCap ≤ res.2.1 (Fin.last m)
    then true else false
  (res.1, res.2.1, res.2.2.1, res.2.2.2 && endOk)

lemma batteryManagementHeuristic_def {m : ℕ}
    (dep service : Fin (m + 1) → ℝ) (travel : Fin m → ℝ)
    (stations : Finset (Fin m)) (initBattery batteryCap minEndRatio : ℝ)
    (discharge chargeRate : Fin m → ℝ) (T : Fin (m + 1) → ℝ) :
    batteryManagementHeuristic dep service travel stations initBattery batteryCap minEndRatio
        discharge chargeRate T =
      (let res :=
        batteryHeuristicState dep service travel stations initBattery batteryCap discharge
          chargeRate T (Fin.last m)
      let endOk :=
        if 0 ≤ res.2.1 (Fin.last m) ∧ minEndRatio * batteryCap ≤ res.2.1 (Fin.last m)
        then true else false
      (res.1, res.2.1, res.2.2.1, res.2.2.2 && endOk)) := rfl

private structure HeuristicInv {m n : ℕ}
    (arr dep service : Fin (m + 1) → ℝ) (travel : Fin m → ℝ)
    (pickup dropoff : Fin n → Fin (m + 1)) (maxRide : Fin n → ℝ)
    (stations : Finset (Fin m)) (initBattery batteryCap : ℝ)
    (discharge chargeRate : Fin m → ℝ) (T₀ : Fin (m + 1) → ℝ) (k : Fin (m + 1))
    (state : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ) × (Fin m → ℝ) × Bool) : Prop where
  lp1 : IsLP1Feasible arr dep service travel pickup dropoff maxRide state.1
  ride_eq : ∀ r : Fin n,
    state.1 (dropoff r) - state.1 (pickup r) = T₀ (dropoff r) - T₀ (pickup r)
  init_b : state.2.1 0 = initBattery
  nonstat : ∀ j : Fin m, j.succ ≤ k → j ∉ stations →
    state.2.1 j.succ = state.2.1 j.castSucc - discharge j ∧ state.2.2.1 j = 0
  stat_eq : ∀ j : Fin m, j.succ ≤ k → j ∈ stations →
    state.2.1 j.succ =
      state.2.1 j.castSucc + chargeRate j * state.2.2.1 j - discharge j ∧
    state.2.2.1 j = state.1 j.succ - travel j - state.1 j.castSucc
  b_nonneg : state.2.2.2 = true → ∀ j : Fin (m + 1), j < k → 0 ≤ state.2.1 j
  stat_ok : state.2.2.2 = true → ∀ j : Fin m, j.succ ≤ k → j ∈ stations →
    state.2.1 j.castSucc + chargeRate j * state.2.2.1 j ≤ batteryCap ∧ 0 ≤ state.2.2.1 j

private lemma fin_lt_castSucc_of_lt_succ_ne {m : ℕ} {i : Fin m} {j : Fin (m + 1)}
    (hj : j < i.succ) (hne : j ≠ i.castSucc) : j < i.castSucc := by
  change j.1 < i.1
  have h1 : j.1 < i.1 + 1 := hj
  have h2 : j.1 ≠ i.1 := fun h ↦ hne (Fin.ext h)
  omega

private lemma batteryHeuristicStep_inv {m n : ℕ}
    {arr dep service : Fin (m + 1) → ℝ} {travel : Fin m → ℝ}
    {pickup dropoff : Fin n → Fin (m + 1)} {maxRide : Fin n → ℝ}
    {stations : Finset (Fin m)} {initBattery batteryCap : ℝ}
    {discharge chargeRate : Fin m → ℝ} {T₀ : Fin (m + 1) → ℝ}
    (hprec : ∀ r, pickup r < dropoff r) (hempty : IsEmptyAtStations pickup dropoff stations)
    (i : Fin m) {state : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ) × (Fin m → ℝ) × Bool}
    (hinv : HeuristicInv arr dep service travel pickup dropoff maxRide stations initBattery
      batteryCap discharge chargeRate T₀ i.castSucc state) :
    HeuristicInv arr dep service travel pickup dropoff maxRide stations initBattery
      batteryCap discharge chargeRate T₀ i.succ
      (batteryHeuristicStep dep service travel stations batteryCap discharge chargeRate i
        state) := by
  rcases state with ⟨T, B, E, check⟩
  have hcast_ne : i.castSucc ≠ i.succ := ne_of_lt Fin.castSucc_lt_succ
  by_cases hi : i ∈ stations
  · have hstep := batteryHeuristicStep_mem dep service travel stations batteryCap discharge
      chargeRate hi (T, B, E, check)
    let gap := T i.succ - travel i - T i.castSucc
    let slackT := (Finset.Ici i.succ).inf' ⟨i.succ, Finset.mem_Ici.mpr le_rfl⟩
      (fun k ↦ Scheduling.latestStart dep (routeStep travel service) k - T k)
    let maxRemCharge := (batteryCap - B i.castSucc) / chargeRate i - gap
    let δ := max 0 (min slackT maxRemCharge)
    let E_i := gap + δ
    let T' := shiftFrom i.succ δ T
    let E' := Function.update E i E_i
    let B' := Function.update B i.succ (B i.castSucc + chargeRate i * E_i - discharge i)
    let stepOk :=
      if 0 ≤ B i.castSucc ∧ 0 ≤ E_i ∧ B i.castSucc + chargeRate i * E_i ≤ batteryCap
      then true else false
    have hB' : ∀ j ≠ i.succ, B' j = B j := fun j hj ↦ by simp [B', hj]
    have hE' : ∀ j ≠ i, E' j = E j := fun j hj ↦ by simp [E', hj]
    have hδ_nonneg : 0 ≤ δ := le_max_left 0 _
    have hslack : ∀ k, i.succ ≤ k →
        T k + δ ≤ Scheduling.latestStart dep (routeStep travel service) k := by
      intro k hk
      rcases le_max_iff.mp (le_refl δ) with h0 | hmin
      · have hRT := ((isLP1Feasible_iff ..).mp hinv.lp1).1
        linarith [Scheduling.le_latestStart_of_feasible hRT k]
      · have hle_slack : δ ≤ slackT := le_trans hmin (min_le_left _ _)
        have hinf := Finset.inf'_le
          (fun r ↦ Scheduling.latestStart dep (routeStep travel service) r - T r)
          (Finset.mem_Ici.mpr hk)
        linarith
    have hnot_i : ∀ r, r ∉ activeRequestsAt pickup dropoff i.succ := by
      intro r
      rw [((isEmptyAtStations_iff pickup dropoff stations).mp hempty) i hi]
      exact Finset.notMem_empty r
    have hlp1' : IsLP1Feasible arr dep service travel pickup dropoff maxRide T' :=
      shiftFrom_preserves_isLP1Feasible arr dep service travel pickup dropoff maxRide stations
        hi hempty hprec hδ_nonneg hinv.lp1 hslack
    have hride' : ∀ r : Fin n, T' (dropoff r) - T' (pickup r) = T₀ (dropoff r) - T₀ (pickup r) :=
      fun r ↦ by
        rw [shiftFrom_preserves_ride pickup dropoff i δ T (hprec r) (hnot_i r), hinv.ride_eq r]
    have hinit' : B' 0 = initBattery := by
      rw [hB' 0 (Fin.succ_ne_zero i).symm]; exact hinv.init_b
    have hnonstat' : ∀ j : Fin m, j.succ ≤ i.succ → j ∉ stations →
        B' j.succ = B' j.castSucc - discharge j ∧ E' j = 0 := by
      intro j hj hjn
      have hne : j ≠ i := fun h ↦ hjn (h ▸ hi)
      have hlt : j.succ ≤ i.castSucc := lt_of_le_of_ne (Fin.succ_le_succ_iff.mp hj) hne
      rw [hB' j.succ (ne_of_lt (lt_of_le_of_lt hlt Fin.castSucc_lt_succ)),
        hB' j.castSucc (ne_of_lt (lt_trans Fin.castSucc_lt_succ
          (lt_of_le_of_lt hlt Fin.castSucc_lt_succ))), hE' j hne]
      exact hinv.nonstat j hlt hjn
    have hstat_eq' : ∀ j : Fin m, j.succ ≤ i.succ → j ∈ stations →
        B' j.succ = B' j.castSucc + chargeRate j * E' j - discharge j ∧
        E' j = T' j.succ - travel j - T' j.castSucc := by
      intro j hj hjs
      by_cases hjeq : j = i
      · subst hjeq
        have hBs : B' j.succ = B j.castSucc + chargeRate j * E_i - discharge j :=
          Function.update_self ..
        have hEs : E' j = E_i := Function.update_self ..
        rw [hBs, hB' j.castSucc hcast_ne, hEs]
        refine ⟨rfl, ?_⟩
        simp only [T', shiftFrom_apply, le_refl, ↓reduceIte, not_le.mpr Fin.castSucc_lt_succ,
          E_i, gap]
        ring
      · have hlt : j.succ ≤ i.castSucc := lt_of_le_of_ne (Fin.succ_le_succ_iff.mp hj) hjeq
        have hjs_lt : j.succ < i.succ := lt_of_le_of_lt hlt Fin.castSucc_lt_succ
        have hjc_lt : j.castSucc < i.succ := lt_trans Fin.castSucc_lt_succ hjs_lt
        rw [hB' j.succ (ne_of_lt hjs_lt), hB' j.castSucc (ne_of_lt hjc_lt), hE' j hjeq]
        simp only [T', shiftFrom_apply, not_le.mpr hjs_lt, not_le.mpr hjc_lt, ↓reduceIte]
        exact hinv.stat_eq j hlt hjs
    have hb_nonneg' : (check && stepOk) = true → ∀ j : Fin (m + 1), j < i.succ → 0 ≤ B' j := by
      intro hok j hj
      rw [Bool.and_eq_true] at hok
      have hstep_ok : 0 ≤ B i.castSucc ∧ 0 ≤ E_i ∧
          B i.castSucc + chargeRate i * E_i ≤ batteryCap := by
        simpa [stepOk] using hok.2
      rw [hB' j (ne_of_lt hj)]
      by_cases hjeq : j = i.castSucc
      · subst hjeq; exact hstep_ok.1
      · exact hinv.b_nonneg hok.1 j (fin_lt_castSucc_of_lt_succ_ne hj hjeq)
    have hstat_ok' : (check && stepOk) = true → ∀ j : Fin m, j.succ ≤ i.succ → j ∈ stations →
        B' j.castSucc + chargeRate j * E' j ≤ batteryCap ∧ 0 ≤ E' j := by
      intro hok j hj hjs
      rw [Bool.and_eq_true] at hok
      have hstep_ok : 0 ≤ B i.castSucc ∧ 0 ≤ E_i ∧
          B i.castSucc + chargeRate i * E_i ≤ batteryCap := by
        simpa [stepOk] using hok.2
      by_cases hjeq : j = i
      · subst hjeq
        have hEs : E' j = E_i := Function.update_self ..
        rw [hB' j.castSucc hcast_ne, hEs]
        exact ⟨hstep_ok.2.2, hstep_ok.2.1⟩
      · have hlt : j.succ ≤ i.castSucc := lt_of_le_of_ne (Fin.succ_le_succ_iff.mp hj) hjeq
        have hjc_lt : j.castSucc < i.succ :=
          lt_trans Fin.castSucc_lt_succ (lt_of_le_of_lt hlt Fin.castSucc_lt_succ)
        rw [hB' j.castSucc (ne_of_lt hjc_lt), hE' j hjeq]
        exact hinv.stat_ok hok.1 j hlt hjs
    rw [hstep]
    exact ⟨hlp1', hride', hinit', hnonstat', hstat_eq', hb_nonneg', hstat_ok'⟩
  · have hstep := batteryHeuristicStep_not_mem dep service travel stations batteryCap discharge
      chargeRate hi (T, B, E, check)
    let E' := Function.update E i 0
    let B' := Function.update B i.succ (B i.castSucc - discharge i)
    let stepOk := if 0 ≤ B i.castSucc then true else false
    have hB' : ∀ j ≠ i.succ, B' j = B j := fun j hj ↦ by simp [B', hj]
    have hE' : ∀ j ≠ i, E' j = E j := fun j hj ↦ by simp [E', hj]
    have hinit' : B' 0 = initBattery := by
      rw [hB' 0 (Fin.succ_ne_zero i).symm]; exact hinv.init_b
    have hnonstat' : ∀ j : Fin m, j.succ ≤ i.succ → j ∉ stations →
        B' j.succ = B' j.castSucc - discharge j ∧ E' j = 0 := by
      intro j hj hjn
      by_cases hjeq : j = i
      · subst hjeq
        have hBs : B' j.succ = B j.castSucc - discharge j := Function.update_self ..
        have hEs : E' j = 0 := Function.update_self ..
        rw [hBs, hB' j.castSucc hcast_ne, hEs]
        exact ⟨rfl, rfl⟩
      · have hlt : j.succ ≤ i.castSucc := lt_of_le_of_ne (Fin.succ_le_succ_iff.mp hj) hjeq
        have hjs_lt : j.succ < i.succ := lt_of_le_of_lt hlt Fin.castSucc_lt_succ
        rw [hB' j.succ (ne_of_lt hjs_lt),
          hB' j.castSucc (ne_of_lt (lt_trans Fin.castSucc_lt_succ hjs_lt)), hE' j hjeq]
        exact hinv.nonstat j hlt hjn
    have hstat_eq' : ∀ j : Fin m, j.succ ≤ i.succ → j ∈ stations →
        B' j.succ = B' j.castSucc + chargeRate j * E' j - discharge j ∧
        E' j = T j.succ - travel j - T j.castSucc := by
      intro j hj hjs
      have hne : j ≠ i := fun h ↦ hi (h ▸ hjs)
      have hlt : j.succ ≤ i.castSucc := lt_of_le_of_ne (Fin.succ_le_succ_iff.mp hj) hne
      have hjs_lt : j.succ < i.succ := lt_of_le_of_lt hlt Fin.castSucc_lt_succ
      rw [hB' j.succ (ne_of_lt hjs_lt),
        hB' j.castSucc (ne_of_lt (lt_trans Fin.castSucc_lt_succ hjs_lt)), hE' j hne]
      exact hinv.stat_eq j hlt hjs
    have hb_nonneg' : (check && stepOk) = true → ∀ j : Fin (m + 1), j < i.succ → 0 ≤ B' j := by
      intro hok j hj
      rw [Bool.and_eq_true] at hok
      have hstep_ok : 0 ≤ B i.castSucc := by simpa [stepOk] using hok.2
      rw [hB' j (ne_of_lt hj)]
      by_cases hjeq : j = i.castSucc
      · subst hjeq; exact hstep_ok
      · exact hinv.b_nonneg hok.1 j (fin_lt_castSucc_of_lt_succ_ne hj hjeq)
    have hstat_ok' : (check && stepOk) = true → ∀ j : Fin m, j.succ ≤ i.succ → j ∈ stations →
        B' j.castSucc + chargeRate j * E' j ≤ batteryCap ∧ 0 ≤ E' j := by
      intro hok j hj hjs
      rw [Bool.and_eq_true] at hok
      have hne : j ≠ i := fun h ↦ hi (h ▸ hjs)
      have hlt : j.succ ≤ i.castSucc := lt_of_le_of_ne (Fin.succ_le_succ_iff.mp hj) hne
      have hjc_lt : j.castSucc < i.succ :=
        lt_trans Fin.castSucc_lt_succ (lt_of_le_of_lt hlt Fin.castSucc_lt_succ)
      rw [hB' j.castSucc (ne_of_lt hjc_lt), hE' j hne]
      exact hinv.stat_ok hok.1 j hlt hjs
    rw [hstep]
    exact ⟨hinv.lp1, hinv.ride_eq, hinit', hnonstat', hstat_eq', hb_nonneg', hstat_ok'⟩

private lemma batteryHeuristicState_inv {m n : ℕ}
    {arr dep service : Fin (m + 1) → ℝ} {travel : Fin m → ℝ}
    {pickup dropoff : Fin n → Fin (m + 1)} {maxRide : Fin n → ℝ}
    {stations : Finset (Fin m)} (initBattery batteryCap : ℝ)
    (discharge chargeRate : Fin m → ℝ) {T₀ : Fin (m + 1) → ℝ}
    (hLP1 : IsLP1Feasible arr dep service travel pickup dropoff maxRide T₀)
    (hprec : ∀ r, pickup r < dropoff r)
    (hempty : IsEmptyAtStations pickup dropoff stations) (k : Fin (m + 1)) :
    HeuristicInv arr dep service travel pickup dropoff maxRide stations initBattery
      batteryCap discharge chargeRate T₀ k
      (batteryHeuristicState dep service travel stations initBattery batteryCap discharge
        chargeRate T₀ k) := by
  induction k using Fin.induction with
  | zero =>
    rw [batteryHeuristicState_zero]
    refine ⟨hLP1, fun _ ↦ rfl, by simp, ?_, ?_, ?_, ?_⟩
    · intro j hj; exact absurd hj (not_le.mpr (Fin.succ_pos j))
    · intro j hj; exact absurd hj (not_le.mpr (Fin.succ_pos j))
    · intro _ j hj; exact absurd hj (not_lt_of_ge (Fin.zero_le j))
    · intro _ j hj; exact absurd hj (not_le.mpr (Fin.succ_pos j))
  | succ i ih =>
    rw [batteryHeuristicState_succ]
    exact batteryHeuristicStep_inv hprec hempty i ih

/-- Along an `(LP1)`-feasible schedule, any arc with zero fixed service duration has nonnegative
inter-node time gap `T s.succ - travel s - T s.castSucc`. -/
lemma station_gap_nonneg {m n : ℕ} {arr dep service : Fin (m + 1) → ℝ}
    {travel : Fin m → ℝ} {pickup dropoff : Fin n → Fin (m + 1)} {maxRide : Fin n → ℝ}
    {T : Fin (m + 1) → ℝ}
    (hLP1 : IsLP1Feasible arr dep service travel pickup dropoff maxRide T)
    {s : Fin m} (hserv : service s.castSucc = 0) :
    0 ≤ T s.succ - travel s - T s.castSucc := by
  have hstep :=
    ((Scheduling.isRouteTimeFeasible_iff ..).mp ((isLP1Feasible_iff ..).mp hLP1).1).1 s
  rw [routeStep_apply, hserv, add_zero] at hstep
  linarith

/-- At any charging station `i ∈ stations` with zero service time and strictly positive charging
rate along an `(LP1)`-feasible schedule, if arrival battery `B i.castSucc` is nonnegative and the
initial inter-node gap does not already overcharge the battery, the step feasibility flag of
`batteryHeuristicStep` holds automatically. -/
theorem batteryHeuristicStep_mem_stepOk {m n : ℕ} {arr dep service : Fin (m + 1) → ℝ}
    {travel : Fin m → ℝ} {pickup dropoff : Fin n → Fin (m + 1)} {maxRide : Fin n → ℝ}
    {stations : Finset (Fin m)} {batteryCap : ℝ} {discharge chargeRate : Fin m → ℝ}
    {T B : Fin (m + 1) → ℝ} {E : Fin m → ℝ} {i : Fin m}
    (hLP1 : IsLP1Feasible arr dep service travel pickup dropoff maxRide T)
    (hi : i ∈ stations) (hserv : service i.castSucc = 0) (hrate : 0 < chargeRate i)
    (hB_nn : 0 ≤ B i.castSucc)
    (hgap_cap : B i.castSucc + chargeRate i * (T i.succ - travel i - T i.castSucc) ≤
      batteryCap) :
    (batteryHeuristicStep dep service travel stations batteryCap discharge chargeRate i
      (T, B, E, true)).2.2.2 = true := by
  rw [batteryHeuristicStep_mem dep service travel stations batteryCap discharge chargeRate hi]
  dsimp only
  set gap := T i.succ - travel i - T i.castSucc
  set slackT := (Finset.Ici i.succ).inf' ⟨i.succ, Finset.mem_Ici.mpr le_rfl⟩
    (fun k ↦ Scheduling.latestStart dep (routeStep travel service) k - T k)
  set maxRemCharge := (batteryCap - B i.castSucc) / chargeRate i - gap
  have hgap_nn : 0 ≤ gap := station_gap_nonneg hLP1 hserv
  have hsl_nn : 0 ≤ slackT := (Finset.le_inf'_iff _ _).mpr fun k _ ↦
    sub_nonneg.mpr (Scheduling.le_latestStart_of_feasible ((isLP1Feasible_iff ..).mp hLP1).1 k)
  have hrem_nn : 0 ≤ maxRemCharge := by
    have hle : gap ≤ (batteryCap - B i.castSucc) / chargeRate i :=
      (le_div_iff₀ hrate).mpr (by linarith)
    linarith
  have hmin_nn : 0 ≤ min slackT maxRemCharge := le_min hsl_nn hrem_nn
  have hδ_eq : max 0 (min slackT maxRemCharge) = min slackT maxRemCharge := max_eq_right hmin_nn
  have hE_nn : 0 ≤ gap + max 0 (min slackT maxRemCharge) := add_nonneg hgap_nn (le_max_left 0 _)
  have hE_cap : B i.castSucc + chargeRate i * (gap + max 0 (min slackT maxRemCharge)) ≤
      batteryCap := by
    have hle : gap + max 0 (min slackT maxRemCharge) ≤
        (batteryCap - B i.castSucc) / chargeRate i := by
      rw [hδ_eq]; linarith [min_le_right slackT maxRemCharge]
    have hmul : (gap + max 0 (min slackT maxRemCharge)) * chargeRate i ≤
        batteryCap - B i.castSucc := (le_div_iff₀ hrate).mp hle
    linarith
  simp [hB_nn, hE_nn, hE_cap]

/-- Soundness of the repaired battery management heuristic: whenever `T` is `(LP1)`-feasible,
pickups precede dropoffs, vehicles are empty at charging stations, and
`batteryManagementHeuristic` returns `check = true`, the output `(T', B', E')` satisfies
`IsEADARPFeasible` and leaves both `totalExcessRideTime` and `weightedExcessRideTime`
unchanged. -/
theorem batteryManagementHeuristic_sound {m n : ℕ}
    {arr dep service : Fin (m + 1) → ℝ} {travel : Fin m → ℝ}
    {pickup dropoff : Fin n → Fin (m + 1)} {directTravel reqLoad maxRide : Fin n → ℝ}
    {stations : Finset (Fin m)} {initBattery batteryCap minEndRatio : ℝ}
    {discharge chargeRate : Fin m → ℝ} {T : Fin (m + 1) → ℝ}
    (hLP1 : IsLP1Feasible arr dep service travel pickup dropoff maxRide T)
    (hprec : ∀ r, pickup r < dropoff r)
    (hempty : IsEmptyAtStations pickup dropoff stations)
    (hcheck : (batteryManagementHeuristic dep service travel stations initBattery batteryCap
      minEndRatio discharge chargeRate T).2.2.2 = true) :
    let res := batteryManagementHeuristic dep service travel stations initBattery batteryCap
      minEndRatio discharge chargeRate T
    IsEADARPFeasible arr dep service travel pickup dropoff maxRide stations initBattery batteryCap
      minEndRatio discharge chargeRate res.1 res.2.1 res.2.2.1 ∧
    totalExcessRideTime service pickup dropoff directTravel res.1 =
      totalExcessRideTime service pickup dropoff directTravel T ∧
    weightedExcessRideTime service pickup dropoff directTravel reqLoad res.1 =
      weightedExcessRideTime service pickup dropoff directTravel reqLoad T := by
  intro res
  set stLast := batteryHeuristicState dep service travel stations initBattery batteryCap discharge
    chargeRate T (Fin.last m)
  have hinv := batteryHeuristicState_inv initBattery batteryCap discharge chargeRate hLP1 hprec
    hempty (Fin.last m)
  dsimp only [res, batteryManagementHeuristic_def] at hcheck ⊢
  change (stLast.2.2.2 && if 0 ≤ stLast.2.1 (Fin.last m) ∧
    minEndRatio * batteryCap ≤ stLast.2.1 (Fin.last m) then true else false) = true at hcheck
  rw [Bool.and_eq_true] at hcheck
  have hend : 0 ≤ stLast.2.1 (Fin.last m) ∧
      minEndRatio * batteryCap ≤ stLast.2.1 (Fin.last m) := by
    simpa using hcheck.2
  have hB_nn : ∀ i : Fin (m + 1), 0 ≤ stLast.2.1 i := by
    intro i
    by_cases hlast : i = Fin.last m
    · subst hlast; exact hend.1
    · exact hinv.b_nonneg hcheck.1 i (lt_of_le_of_ne (Fin.le_last i) hlast)
  have hbatt : IsBatteryFeasible stations initBattery batteryCap minEndRatio travel discharge
      chargeRate stLast.1 stLast.2.1 stLast.2.2.1 := by
    rw [isBatteryFeasible_iff]
    refine ⟨hinv.init_b, fun j hj ↦ (hinv.nonstat j (Fin.le_last j.succ) hj).1,
      fun s hs ↦ (hinv.stat_eq s (Fin.le_last s.succ) hs).1,
      fun s hs ↦ (hinv.stat_ok hcheck.1 s (Fin.le_last s.succ) hs).1, hend.2,
      fun s hs ↦ (hinv.stat_eq s (Fin.le_last s.succ) hs).2, hB_nn,
      fun s hs ↦ (hinv.stat_ok hcheck.1 s (Fin.le_last s.succ) hs).2⟩
  refine ⟨(isEADARPFeasible_iff ..).mpr ⟨hinv.lp1, hbatt⟩, ?_, ?_⟩
  · rw [totalExcessRideTime_apply, totalExcessRideTime_apply]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [excessRideTime_apply, excessRideTime_apply, hinv.ride_eq r]
  · rw [weightedExcessRideTime_apply, weightedExcessRideTime_apply]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [excessRideTime_apply, excessRideTime_apply, hinv.ride_eq r]

end BatteryHeuristic

/-! ### Zero-station and single-station optimality theorems -/

section StationOptimality

/-- When no charging stations are visited (`stations = ∅`), a battery-feasible plan `(B, E)`
exists if and only if cumulative discharge never exceeds `initBattery` along the route and the
terminal battery level meets `minEndRatio * batteryCap`. -/
theorem isBatteryFeasible_empty_stations_iff {m : ℕ}
    (initBattery batteryCap minEndRatio : ℝ) (travel discharge chargeRate : Fin m → ℝ)
    (T : Fin (m + 1) → ℝ) :
    (∃ B E, IsBatteryFeasible (∅ : Finset (Fin m)) initBattery batteryCap minEndRatio
        travel discharge chargeRate T B E) ↔
      (∀ i : Fin (m + 1), 0 ≤ initBattery - cumDischarge discharge i) ∧
        minEndRatio * batteryCap ≤ initBattery - cumDischarge discharge (Fin.last m) := by
  constructor
  · rintro ⟨B, E, hB⟩
    have htraj : ∀ i, B i = initBattery - cumDischarge discharge i := fun i ↦ by
      rw [batteryLevel_eq_trajectory_of_feasible hB i, batteryTrajectory_apply, cumRecharge_empty]
      ring
    rw [isBatteryFeasible_iff] at hB
    exact ⟨fun i ↦ htraj i ▸ hB.2.2.2.2.2.2.1 i, htraj (Fin.last m) ▸ hB.2.2.2.2.1⟩
  · rintro ⟨hnn, hend⟩
    refine ⟨fun i ↦ initBattery - cumDischarge discharge i, 0, ?_⟩
    rw [isBatteryFeasible_iff]
    refine ⟨by simp, fun i _ ↦ ?_, fun s hs ↦ absurd hs (Finset.notMem_empty s),
      fun s hs ↦ absurd hs (Finset.notMem_empty s), hend,
      fun s hs ↦ absurd hs (Finset.notMem_empty s), hnn,
      fun s hs ↦ absurd hs (Finset.notMem_empty s)⟩
    rw [cumDischarge_succ]
    ring

/-- Single-station optimality: for a single charging station with `0 < chargeRate s`, among all
feasible charging durations `E_s` satisfying `0 ≤ E_s`, `T_s + travel s + E_s ≤ LT s.succ`, and
`B_s + chargeRate s * E_s ≤ batteryCap`, the greedy choice
`min (LT s.succ - T_s - travel s) ((batteryCap - B_s) / chargeRate s)` is feasible and maximizes
terminal battery `initBattery + chargeRate s * E_s - cumDischarge discharge (Fin.last m)`. -/
theorem single_station_greedy_max_terminal_battery {m : ℕ} (s : Fin m)
    (initBattery batteryCap T_s : ℝ) (LT : Fin (m + 1) → ℝ) (B_s : ℝ)
    (travel discharge chargeRate : Fin m → ℝ) (hrate : 0 < chargeRate s)
    {E_s : ℝ} (hE_nonneg : 0 ≤ E_s) (hE_time : T_s + travel s + E_s ≤ LT s.succ)
    (hE_cap : B_s + chargeRate s * E_s ≤ batteryCap) :
    let E_greedy := min (LT s.succ - T_s - travel s) ((batteryCap - B_s) / chargeRate s)
    0 ≤ E_greedy ∧
      T_s + travel s + E_greedy ≤ LT s.succ ∧
      B_s + chargeRate s * E_greedy ≤ batteryCap ∧
      initBattery + chargeRate s * E_s - cumDischarge discharge (Fin.last m) ≤
        initBattery + chargeRate s * E_greedy - cumDischarge discharge (Fin.last m) := by
  intro E_greedy
  have h1 : E_s ≤ LT s.succ - T_s - travel s := by linarith
  have h2 : E_s ≤ (batteryCap - B_s) / chargeRate s := (le_div_iff₀ hrate).mpr (by linarith)
  have hEs_le : E_s ≤ E_greedy := le_min h1 h2
  have hG_time : T_s + travel s + E_greedy ≤ LT s.succ := by
    have hle : E_greedy ≤ LT s.succ - T_s - travel s := min_le_left _ _
    linarith
  have hG_cap : B_s + chargeRate s * E_greedy ≤ batteryCap := by
    have hmul : E_greedy * chargeRate s ≤ batteryCap - B_s :=
      (le_div_iff₀ hrate).mp (min_le_right _ _)
    linarith
  have hterm : initBattery + chargeRate s * E_s - cumDischarge discharge (Fin.last m) ≤
      initBattery + chargeRate s * E_greedy - cumDischarge discharge (Fin.last m) := by
    have hmul := mul_le_mul_of_nonneg_left hEs_le (le_of_lt hrate)
    linarith
  exact ⟨le_trans hE_nonneg hEs_le, hG_time, hG_cap, hterm⟩

/-- Any integrated e-ADARP schedule visiting a single charging station `{s}` with `0 < chargeRate s`
has terminal battery bounded above by the single-station greedy recharge level evaluated at arrival
time `T s.castSucc` and arrival battery `B s.castSucc`. -/
theorem isEADARPFeasible_singleton_terminal_le {m n : ℕ} {arr dep service : Fin (m + 1) → ℝ}
    {travel : Fin m → ℝ} {pickup dropoff : Fin n → Fin (m + 1)} {maxRide : Fin n → ℝ}
    {s : Fin m} {initBattery batteryCap minEndRatio : ℝ}
    {discharge chargeRate : Fin m → ℝ} {T B : Fin (m + 1) → ℝ} {E : Fin m → ℝ}
    (hrate : 0 < chargeRate s)
    (hfeas : IsEADARPFeasible arr dep service travel pickup dropoff maxRide {s} initBattery
      batteryCap minEndRatio discharge chargeRate T B E) :
    let LT := Scheduling.latestStart dep (routeStep travel service)
    let E_greedy :=
      min (LT s.succ - T s.castSucc - travel s) ((batteryCap - B s.castSucc) / chargeRate s)
    B (Fin.last m) ≤
      initBattery + chargeRate s * E_greedy - cumDischarge discharge (Fin.last m) := by
  intro LT E_greedy
  rw [isEADARPFeasible_iff] at hfeas
  obtain ⟨hLP1, hB⟩ := hfeas
  have htraj : B (Fin.last m) =
      initBattery + chargeRate s * E s - cumDischarge discharge (Fin.last m) := by
    rw [batteryLevel_eq_trajectory_of_feasible hB (Fin.last m), batteryTrajectory_apply,
      cumRecharge_singleton_last]
  rw [isBatteryFeasible_iff] at hB
  have hs : s ∈ ({s} : Finset (Fin m)) := Finset.mem_singleton_self s
  have hT_le : T s.succ ≤ LT s.succ :=
    Scheduling.le_latestStart_of_feasible ((isLP1Feasible_iff ..).mp hLP1).1 s.succ
  have hE_time : T s.castSucc + travel s + E s ≤ LT s.succ := by
    linarith [hB.2.2.2.2.2.1 s hs]
  have hopt := single_station_greedy_max_terminal_battery s initBattery batteryCap
    (T s.castSucc) LT (B s.castSucc) travel discharge chargeRate hrate
    (hB.2.2.2.2.2.2.2 s hs) hE_time (hB.2.2.2.1 s hs)
  rw [htraj]
  exact hopt.2.2.2

end StationOptimality

/-! ### Concrete `Fin 5` feasibility and suboptimality witnesses -/

section BatteryWitnesses

private lemma fin5_inf_Ici_2 (f : Fin 5 → ℝ) :
    (Finset.Ici (2 : Fin 5)).inf' ⟨2, Finset.mem_Ici.mpr le_rfl⟩ f =
      min (f 2) (min (f 3) (f 4)) := by
  refine le_antisymm ?_ ?_
  · exact le_min (Finset.inf'_le f (by simp))
      (le_min (Finset.inf'_le f (by simp)) (Finset.inf'_le f (by simp)))
  · refine (Finset.le_inf'_iff _ _).mpr fun k hk ↦ ?_
    fin_cases k
    · simp at hk
    · simp at hk
    · exact min_le_left _ _
    · exact le_trans (min_le_right _ _) (min_le_left _ _)
    · exact le_trans (min_le_right _ _) (min_le_right _ _)

private lemma fin5_inf_Ici_3 (f : Fin 5 → ℝ) :
    (Finset.Ici (3 : Fin 5)).inf' ⟨3, Finset.mem_Ici.mpr le_rfl⟩ f =
      min (f 3) (f 4) := by
  refine le_antisymm ?_ ?_
  · exact le_min (Finset.inf'_le f (by simp)) (Finset.inf'_le f (by simp))
  · refine (Finset.le_inf'_iff _ _).mpr fun k hk ↦ ?_
    fin_cases k
    · simp at hk
    · simp at hk
    · simp at hk
    · exact min_le_left _ _
    · exact min_le_right _ _

private lemma fin5_inf_Ici_4 (f : Fin 5 → ℝ) :
    (Finset.Ici (4 : Fin 5)).inf' ⟨4, Finset.mem_Ici.mpr le_rfl⟩ f = f 4 := by
  refine le_antisymm (Finset.inf'_le f (by simp)) ?_
  refine (Finset.le_inf'_iff _ _).mpr fun k hk ↦ ?_
  fin_cases k <;> simp_all

private lemma fin5_latestStart_of_step (dep : Fin 5 → ℝ) {step : Fin 4 → ℝ}
    (hstep : ∀ i : Fin 4, step i = 1) (k4 k3 k2 k1 k0 : ℝ)
    (h4 : dep 4 = k4) (h3 : min (dep 3) (k4 - 1) = k3) (h2 : min (dep 2) (k3 - 1) = k2)
    (h1 : min (dep 1) (k2 - 1) = k1) (h0 : min (dep 0) (k1 - 1) = k0) :
    Scheduling.latestStart dep step 4 = k4 ∧
      Scheduling.latestStart dep step 3 = k3 ∧
      Scheduling.latestStart dep step 2 = k2 ∧
      Scheduling.latestStart dep step 1 = k1 ∧
      Scheduling.latestStart dep step 0 = k0 := by
  have hls4 : Scheduling.latestStart dep step 4 = k4 := by
    rw [show (4 : Fin 5) = Fin.last 4 from rfl, Scheduling.latestStart_last]
    simpa using h4
  have hls3 : Scheduling.latestStart dep step 3 = k3 := by
    change Scheduling.latestStart dep step (3 : Fin 4).castSucc = k3
    rw [Scheduling.latestStart_castSucc, show (3 : Fin 4).succ = 4 from rfl, hls4, hstep 3]
    simpa using h3
  have hls2 : Scheduling.latestStart dep step 2 = k2 := by
    change Scheduling.latestStart dep step (2 : Fin 4).castSucc = k2
    rw [Scheduling.latestStart_castSucc, show (2 : Fin 4).succ = 3 from rfl, hls3, hstep 2]
    simpa using h2
  have hls1 : Scheduling.latestStart dep step 1 = k1 := by
    change Scheduling.latestStart dep step (1 : Fin 4).castSucc = k1
    rw [Scheduling.latestStart_castSucc, show (1 : Fin 4).succ = 2 from rfl, hls2, hstep 1]
    simpa using h1
  have hls0 : Scheduling.latestStart dep step 0 = k0 := by
    change Scheduling.latestStart dep step (0 : Fin 4).castSucc = k0
    rw [Scheduling.latestStart_castSucc, show (0 : Fin 4).succ = 1 from rfl, hls1, hstep 0]
    simpa using h0
  exact ⟨hls4, hls3, hls2, hls1, hls0⟩

private lemma cumDischarge_fin5_const (d : ℝ) (discharge : Fin 4 → ℝ)
    (hd : ∀ i : Fin 4, discharge i = d) :
    cumDischarge discharge 0 = 0 ∧ cumDischarge discharge 1 = d ∧
      cumDischarge discharge 2 = 2 * d ∧ cumDischarge discharge 3 = 3 * d ∧
      cumDischarge discharge 4 = 4 * d := by
  have hc0 : cumDischarge discharge 0 = 0 := cumDischarge_zero discharge
  have hc1 : cumDischarge discharge 1 = d := by
    change cumDischarge discharge (0 : Fin 4).succ = d
    rw [cumDischarge_succ, show (0 : Fin 4).castSucc = 0 from rfl, hc0, hd 0]; ring
  have hc2 : cumDischarge discharge 2 = 2 * d := by
    change cumDischarge discharge (1 : Fin 4).succ = 2 * d
    rw [cumDischarge_succ, show (1 : Fin 4).castSucc = 1 from rfl, hc1, hd 1]; ring
  have hc3 : cumDischarge discharge 3 = 3 * d := by
    change cumDischarge discharge (2 : Fin 4).succ = 3 * d
    rw [cumDischarge_succ, show (2 : Fin 4).castSucc = 2 from rfl, hc2, hd 2]; ring
  have hc4 : cumDischarge discharge 4 = 4 * d := by
    change cumDischarge discharge (3 : Fin 4).succ = 4 * d
    rw [cumDischarge_succ, show (3 : Fin 4).castSucc = 3 from rfl, hc3, hd 3]; ring
  exact ⟨hc0, hc1, hc2, hc3, hc4⟩

private lemma fin5_step_not_mem {dep service : Fin 5 → ℝ} {travel : Fin 4 → ℝ}
    {stations : Finset (Fin 4)} {batteryCap : ℝ} {discharge chargeRate : Fin 4 → ℝ}
    {k : Fin 4} (hk : k ∉ stations) {T B B' : Fin 5 → ℝ} {E E' : Fin 4 → ℝ}
    (hB0 : 0 ≤ B k.castSucc)
    (hB : ∀ j : Fin 5, B' j = if j = k.succ then B k.castSucc - discharge k else B j)
    (hE : ∀ j : Fin 4, E' j = if j = k then 0 else E j) :
    batteryHeuristicStep dep service travel stations batteryCap discharge chargeRate k
      (T, B, E, true) = (T, B', E', true) := by
  rw [batteryHeuristicStep_not_mem dep service travel stations batteryCap discharge chargeRate hk]
  dsimp only
  refine Prod.ext rfl (Prod.ext (funext fun j ↦ ?_) (Prod.ext (funext fun j ↦ ?_) ?_))
  · dsimp only; rw [hB j]; by_cases h : j = k.succ <;> simp [h]
  · dsimp only; rw [hE j]; by_cases h : j = k <;> simp [h]
  · simp [hB0]

private lemma fin5_step_mem {dep service : Fin 5 → ℝ} {travel : Fin 4 → ℝ}
    {stations : Finset (Fin 4)} {batteryCap : ℝ} {discharge chargeRate : Fin 4 → ℝ}
    {k : Fin 4} (hk : k ∈ stations) {T T' B B' : Fin 5 → ℝ} {E E' : Fin 4 → ℝ} (δ E_k : ℝ)
    (hsl : max 0 (min
      ((Finset.Ici k.succ).inf' ⟨k.succ, Finset.mem_Ici.mpr le_rfl⟩
        (fun j ↦ Scheduling.latestStart dep (routeStep travel service) j - T j))
      ((batteryCap - B k.castSucc) / chargeRate k - (T k.succ - travel k - T k.castSucc))) = δ)
    (hEk : T k.succ - travel k - T k.castSucc + δ = E_k)
    (hok : 0 ≤ B k.castSucc ∧ 0 ≤ E_k ∧ B k.castSucc + chargeRate k * E_k ≤ batteryCap)
    (hT : ∀ j : Fin 5, T' j = if k.succ ≤ j then T j + δ else T j)
    (hB : ∀ j : Fin 5, B' j =
      if j = k.succ then B k.castSucc + chargeRate k * E_k - discharge k else B j)
    (hE : ∀ j : Fin 4, E' j = if j = k then E_k else E j) :
    batteryHeuristicStep dep service travel stations batteryCap discharge chargeRate k
      (T, B, E, true) = (T', B', E', true) := by
  rw [batteryHeuristicStep_mem dep service travel stations batteryCap discharge chargeRate hk]
  dsimp only
  rw [hsl, hEk]
  refine Prod.ext (funext fun j ↦ ?_) (Prod.ext (funext fun j ↦ ?_)
    (Prod.ext (funext fun j ↦ ?_) ?_))
  · dsimp only; rw [hT j, shiftFrom_apply]
  · dsimp only; rw [hB j]; by_cases h : j = k.succ <;> simp [h]
  · dsimp only; rw [hE j]; by_cases h : j = k <;> simp [h]
  · simp [hok]

/-- Concrete 5-node (`Fin 5`), 2-request (`Fin 2`) single-station e-ADARP witness (`r_0 = (1, 2)`,
`r_1 = (3, 4)`, station `s = 2`, `service = 0`, `travel = 1`, `discharge = 2`, `initBattery = 5`,
`batteryCap = 20`, `chargeRate 2 = 2`, `minEndRatio = 1/2`): without charging, battery becomes
negative and falls below `minEndRatio * batteryCap`, whereas `batteryManagementHeuristic` returns
`check = true` and produces an `IsEADARPFeasible` schedule with unchanged excess ride time. -/
theorem eadarp_single_station_feasible_witness_fin5 :
    let arr : Fin 5 → ℝ := ![0, 1, 2, 3, 4]
    let dep : Fin 5 → ℝ := ![2, 3, 4, 11, 12]
    let service : Fin 5 → ℝ := 0
    let travel : Fin 4 → ℝ := ![1, 1, 1, 1]
    let pickup : Fin 2 → Fin 5 := ![1, 3]
    let dropoff : Fin 2 → Fin 5 := ![2, 4]
    let directTravel : Fin 2 → ℝ := ![1, 1]
    let reqLoad : Fin 2 → ℝ := ![1, 2]
    let maxRide : Fin 2 → ℝ := ![2, 2]
    let stations : Finset (Fin 4) := {2}
    let initBattery : ℝ := 5
    let batteryCap : ℝ := 20
    let minEndRatio : ℝ := 1 / 2
    let discharge : Fin 4 → ℝ := ![2, 2, 2, 2]
    let chargeRate : Fin 4 → ℝ := ![1, 1, 2, 1]
    let T : Fin 5 → ℝ := ![0, 1, 2, 3, 4]
    let res := batteryManagementHeuristic dep service travel stations initBattery batteryCap
      minEndRatio discharge chargeRate T
    (∀ r, pickup r < dropoff r) ∧
      IsLP1Feasible arr dep service travel pickup dropoff maxRide T ∧
      IsEmptyAtStations pickup dropoff stations ∧
      initBattery - cumDischarge discharge 3 < 0 ∧
      initBattery - cumDischarge discharge (Fin.last 4) < minEndRatio * batteryCap ∧
      (¬ ∃ B E, IsBatteryFeasible (∅ : Finset (Fin 4)) initBattery batteryCap minEndRatio
        travel discharge chargeRate T B E) ∧
      (¬ ∃ B, IsBatteryFeasible stations initBattery batteryCap minEndRatio
        travel discharge chargeRate T B 0) ∧
      res.2.2.2 = true ∧
      IsEADARPFeasible arr dep service travel pickup dropoff maxRide stations initBattery batteryCap
        minEndRatio discharge chargeRate res.1 res.2.1 res.2.2.1 ∧
      totalExcessRideTime service pickup dropoff directTravel res.1 =
        totalExcessRideTime service pickup dropoff directTravel T ∧
      weightedExcessRideTime service pickup dropoff directTravel reqLoad res.1 =
        weightedExcessRideTime service pickup dropoff directTravel reqLoad T := by
  intro arr dep service travel pickup dropoff directTravel reqLoad maxRide stations
    initBattery batteryCap minEndRatio discharge chargeRate T res
  have hprec : ∀ r : Fin 2, pickup r < dropoff r := fun r ↦ by
    fin_cases r <;> simp [pickup, dropoff]
  have hstep : ∀ i : Fin 4, routeStep travel service i = 1 := fun i ↦ by
    rw [routeStep_apply]; fin_cases i <;> norm_num [travel, service]
  have hLP1 : IsLP1Feasible arr dep service travel pickup dropoff maxRide T := by
    rw [isLP1Feasible_iff, Scheduling.isRouteTimeFeasible_iff]
    refine ⟨⟨fun i ↦ ?_, fun k ↦ ?_⟩, fun r ↦ ?_⟩
    · rw [hstep i]; fin_cases i <;> norm_num [T]
    · fin_cases k <;> norm_num [arr, dep, T]
    · fin_cases r <;> norm_num [pickup, dropoff, service, maxRide, T]
  have hempty : IsEmptyAtStations pickup dropoff stations := by
    rw [isEmptyAtStations_iff]
    intro s hs; rw [Finset.mem_singleton] at hs; subst hs
    ext r; simp only [Finset.notMem_empty, iff_false]
    rw [mem_activeRequestsAt_iff]; fin_cases r <;> simp [pickup, dropoff]
  obtain ⟨_, _, _, hcd3, hcd4⟩ := cumDischarge_fin5_const 2 discharge (fun i ↦ by
    fin_cases i <;> norm_num [discharge])
  have hneg3 : initBattery - cumDischarge discharge 3 < 0 := by
    rw [hcd3]; norm_num [initBattery]
  have hneg4 : initBattery - cumDischarge discharge (Fin.last 4) < minEndRatio * batteryCap := by
    change initBattery - cumDischarge discharge 4 < minEndRatio * batteryCap
    rw [hcd4]; norm_num [initBattery, minEndRatio, batteryCap]
  have hno_empty : ¬ ∃ B E, IsBatteryFeasible (∅ : Finset (Fin 4)) initBattery batteryCap
      minEndRatio travel discharge chargeRate T B E := by
    rw [isBatteryFeasible_empty_stations_iff]
    rintro ⟨hnn, _⟩; linarith [hnn 3]
  have hno_zero : ¬ ∃ B, IsBatteryFeasible stations initBattery batteryCap minEndRatio
      travel discharge chargeRate T B 0 := by
    rintro ⟨B, hB⟩
    have htraj := batteryLevel_eq_trajectory_of_feasible hB 3
    rw [batteryTrajectory_apply, cumRecharge] at htraj
    have hzero_r : (∑ s ∈ stations with s.1 < (3 : Fin 5).1, chargeRate s * (0 : Fin 4 → ℝ) s) =
        0 := by simp
    rw [hzero_r, hcd3] at htraj
    rw [isBatteryFeasible_iff] at hB
    linarith [hB.2.2.2.2.2.2.1 3]
  have hls := fin5_latestStart_of_step dep hstep 12 11 4 3 2
    (by norm_num [dep]) (by norm_num [dep]) (by norm_num [dep])
    (by norm_num [dep]) (by norm_num [dep])
  set st := batteryHeuristicState dep service travel stations initBattery batteryCap discharge
    chargeRate T
  have hst_succ : ∀ k : Fin 4, st k.succ = batteryHeuristicStep dep service travel stations
      batteryCap discharge chargeRate k (st k.castSucc) :=
    batteryHeuristicState_succ dep service travel stations initBattery batteryCap discharge
      chargeRate T
  have hst0 : st 0 = (T, ![5, 0, 0, 0, 0], ![0, 0, 0, 0], true) := by
    dsimp only [st]; rw [batteryHeuristicState_zero]
    refine Prod.ext rfl (Prod.ext (funext fun j ↦ ?_) (Prod.ext (funext fun j ↦ ?_) rfl))
    · fin_cases j <;> simp [initBattery]
    · fin_cases j <;> simp
  have hst1 : st 1 = (T, ![5, 3, 0, 0, 0], ![0, 0, 0, 0], true) := by
    rw [show (1 : Fin 5) = (0 : Fin 4).succ from rfl, hst_succ 0,
      show (0 : Fin 4).castSucc = 0 from rfl, hst0]
    exact fin5_step_not_mem (by simp [stations]) (by norm_num)
      (fun j ↦ by fin_cases j <;> norm_num [discharge]) (fun j ↦ by fin_cases j <;> norm_num)
  have hst2 : st 2 = (T, ![5, 3, 1, 0, 0], ![0, 0, 0, 0], true) := by
    rw [show (2 : Fin 5) = (1 : Fin 4).succ from rfl, hst_succ 1,
      show (1 : Fin 4).castSucc = 1 from rfl, hst1]
    exact fin5_step_not_mem (by simp [stations]) (by norm_num)
      (fun j ↦ by fin_cases j <;> norm_num [discharge]) (fun j ↦ by fin_cases j <;> norm_num)
  have hst3 : st 3 = (![0, 1, 2, 11, 12], ![5, 3, 1, 15, 0], ![0, 0, 8, 0], true) := by
    rw [show (3 : Fin 5) = (2 : Fin 4).succ from rfl, hst_succ 2,
      show (2 : Fin 4).castSucc = 2 from rfl, hst2]
    refine fin5_step_mem (by simp [stations]) 8 8 ?_ (by norm_num [T, travel])
      (by norm_num [chargeRate, batteryCap])
      (fun j ↦ by fin_cases j <;> norm_num [T])
      (fun j ↦ by fin_cases j <;> norm_num [chargeRate, discharge])
      (fun j ↦ by fin_cases j <;> norm_num)
    rw [show (2 : Fin 4).succ = 3 from rfl, fin5_inf_Ici_3, hls.1, hls.2.1]
    norm_num [T, travel, batteryCap, chargeRate]
  have hst4 : st 4 = (![0, 1, 2, 11, 12], ![5, 3, 1, 15, 13], ![0, 0, 8, 0], true) := by
    rw [show (4 : Fin 5) = (3 : Fin 4).succ from rfl, hst_succ 3,
      show (3 : Fin 4).castSucc = 3 from rfl, hst3]
    exact fin5_step_not_mem (by simp [stations]) (by norm_num)
      (fun j ↦ by fin_cases j <;> norm_num [discharge]) (fun j ↦ by fin_cases j <;> norm_num)
  have hcheck : res.2.2.2 = true := by
    dsimp only [res]; rw [batteryManagementHeuristic_def]; dsimp only
    rw [show batteryHeuristicState dep service travel stations initBattery batteryCap discharge
      chargeRate T (Fin.last 4) = st 4 from rfl, hst4]
    norm_num [minEndRatio, batteryCap]
  obtain ⟨hEADARP, htot, hwgt⟩ := batteryManagementHeuristic_sound (directTravel := directTravel)
    (reqLoad := reqLoad) hLP1 hprec hempty hcheck
  exact ⟨hprec, hLP1, hempty, hneg3, hneg4, hno_empty, hno_zero, hcheck, hEADARP, htot, hwgt⟩

/-- Concrete 5-node (`Fin 5`), 1-request (`Fin 1`) two-station counterexample (`stations = {1, 3}`,
`chargeRate = ![1, 1, 1, 4]`, `r_0 = (2, 3)`, `initBattery = 5`, `batteryCap = 20`,
`minEndRatio = 3/4`): the repaired forward-pass heuristic greedily consumes slack at station `1`
(rate `1`), leaving terminal battery `12 < 15 = minEndRatio * batteryCap` and returning
`check = false`, even though deferring charging to station `3` (rate `4`) yields an
`IsEADARPFeasible` schedule with the same excess ride time. -/
theorem eadarp_two_station_suboptimal_witness_fin5 :
    let arr : Fin 5 → ℝ := ![0, 1, 2, 3, 4]
    let dep : Fin 5 → ℝ := ![0, 8, 9, 10, 12]
    let service : Fin 5 → ℝ := 0
    let travel : Fin 4 → ℝ := ![1, 1, 1, 1]
    let pickup : Fin 1 → Fin 5 := ![2]
    let dropoff : Fin 1 → Fin 5 := ![3]
    let directTravel : Fin 1 → ℝ := ![1]
    let maxRide : Fin 1 → ℝ := ![2]
    let stations : Finset (Fin 4) := {1, 3}
    let initBattery : ℝ := 5
    let batteryCap : ℝ := 20
    let minEndRatio : ℝ := 3 / 4
    let discharge : Fin 4 → ℝ := ![1, 1, 1, 1]
    let chargeRate : Fin 4 → ℝ := ![1, 1, 1, 4]
    let T : Fin 5 → ℝ := ![0, 1, 2, 3, 4]
    let res := batteryManagementHeuristic dep service travel stations initBattery batteryCap
      minEndRatio discharge chargeRate T
    let T' : Fin 5 → ℝ := ![0, 1, 2, 3, 8]
    let B' : Fin 5 → ℝ := ![5, 4, 3, 2, 17]
    let E' : Fin 4 → ℝ := ![0, 0, 0, 4]
    (∀ r, pickup r < dropoff r) ∧
      IsLP1Feasible arr dep service travel pickup dropoff maxRide T ∧
      IsEmptyAtStations pickup dropoff stations ∧
      chargeRate 1 < chargeRate 3 ∧
      res.2.1 (Fin.last 4) = 12 ∧
      res.2.1 (Fin.last 4) < minEndRatio * batteryCap ∧
      res.2.2.2 = false ∧
      IsEADARPFeasible arr dep service travel pickup dropoff maxRide stations initBattery batteryCap
        minEndRatio discharge chargeRate T' B' E' ∧
      totalExcessRideTime service pickup dropoff directTravel T' =
        totalExcessRideTime service pickup dropoff directTravel T := by
  intro arr dep service travel pickup dropoff directTravel maxRide stations
    initBattery batteryCap minEndRatio discharge chargeRate T res T' B' E'
  have hprec : ∀ r : Fin 1, pickup r < dropoff r := fun r ↦ by fin_cases r; simp [pickup, dropoff]
  have hstep : ∀ i : Fin 4, routeStep travel service i = 1 := fun i ↦ by
    rw [routeStep_apply]; fin_cases i <;> norm_num [travel, service]
  have hLP1 : IsLP1Feasible arr dep service travel pickup dropoff maxRide T := by
    rw [isLP1Feasible_iff, Scheduling.isRouteTimeFeasible_iff]
    refine ⟨⟨fun i ↦ ?_, fun k ↦ ?_⟩, fun r ↦ ?_⟩
    · rw [hstep i]; fin_cases i <;> norm_num [T]
    · fin_cases k <;> norm_num [arr, dep, T]
    · fin_cases r; norm_num [pickup, dropoff, service, maxRide, T]
  have hempty : IsEmptyAtStations pickup dropoff stations := by
    rw [isEmptyAtStations_iff]
    intro s hs; ext r; simp only [Finset.notMem_empty, iff_false]
    rw [mem_activeRequestsAt_iff]; fin_cases r
    rcases Finset.mem_insert.mp hs with h1 | h3
    · subst h1; simp [pickup, dropoff]
    · rw [Finset.mem_singleton] at h3; subst h3; simp [pickup, dropoff]
  have hls := fin5_latestStart_of_step dep hstep 12 10 9 8 0
    (by norm_num [dep]) (by norm_num [dep]) (by norm_num [dep])
    (by norm_num [dep]) (by norm_num [dep])
  set st := batteryHeuristicState dep service travel stations initBattery batteryCap discharge
    chargeRate T
  have hst_succ : ∀ k : Fin 4, st k.succ = batteryHeuristicStep dep service travel stations
      batteryCap discharge chargeRate k (st k.castSucc) :=
    batteryHeuristicState_succ dep service travel stations initBattery batteryCap discharge
      chargeRate T
  have hst0 : st 0 = (T, ![5, 0, 0, 0, 0], ![0, 0, 0, 0], true) := by
    dsimp only [st]; rw [batteryHeuristicState_zero]
    refine Prod.ext rfl (Prod.ext (funext fun j ↦ ?_) (Prod.ext (funext fun j ↦ ?_) rfl))
    · fin_cases j <;> simp [initBattery]
    · fin_cases j <;> simp
  have hst1 : st 1 = (T, ![5, 4, 0, 0, 0], ![0, 0, 0, 0], true) := by
    rw [show (1 : Fin 5) = (0 : Fin 4).succ from rfl, hst_succ 0,
      show (0 : Fin 4).castSucc = 0 from rfl, hst0]
    exact fin5_step_not_mem (by simp [stations]) (by norm_num)
      (fun j ↦ by fin_cases j <;> norm_num [discharge]) (fun j ↦ by fin_cases j <;> norm_num)
  have hst2 : st 2 = (![0, 1, 9, 10, 11], ![5, 4, 10, 0, 0], ![0, 7, 0, 0], true) := by
    rw [show (2 : Fin 5) = (1 : Fin 4).succ from rfl, hst_succ 1,
      show (1 : Fin 4).castSucc = 1 from rfl, hst1]
    refine fin5_step_mem (by simp [stations]) 7 7 ?_ (by norm_num [T, travel])
      (by norm_num [chargeRate, batteryCap])
      (fun j ↦ by fin_cases j <;> norm_num [T])
      (fun j ↦ by fin_cases j <;> norm_num [chargeRate, discharge])
      (fun j ↦ by fin_cases j <;> norm_num)
    rw [show (1 : Fin 4).succ = 2 from rfl, fin5_inf_Ici_2, hls.1, hls.2.1, hls.2.2.1]
    norm_num [T, travel, batteryCap, chargeRate]
  have hst3 : st 3 = (![0, 1, 9, 10, 11], ![5, 4, 10, 9, 0], ![0, 7, 0, 0], true) := by
    rw [show (3 : Fin 5) = (2 : Fin 4).succ from rfl, hst_succ 2,
      show (2 : Fin 4).castSucc = 2 from rfl, hst2]
    exact fin5_step_not_mem (by simp [stations]) (by norm_num)
      (fun j ↦ by fin_cases j <;> norm_num [discharge]) (fun j ↦ by fin_cases j <;> norm_num)
  have hst4 : st 4 = (![0, 1, 9, 10, 12], ![5, 4, 10, 9, 12], ![0, 7, 0, 1], true) := by
    rw [show (4 : Fin 5) = (3 : Fin 4).succ from rfl, hst_succ 3,
      show (3 : Fin 4).castSucc = 3 from rfl, hst3]
    refine fin5_step_mem (by simp [stations]) 1 1 ?_ (by norm_num [travel])
      (by norm_num [chargeRate, batteryCap])
      (fun j ↦ by fin_cases j <;> norm_num)
      (fun j ↦ by fin_cases j <;> norm_num [chargeRate, discharge])
      (fun j ↦ by fin_cases j <;> norm_num)
    rw [show (3 : Fin 4).succ = 4 from rfl, fin5_inf_Ici_4, hls.1]
    norm_num [travel, batteryCap, chargeRate]
  have hB_val : res.2.1 (Fin.last 4) = 12 := by
    dsimp only [res]; rw [batteryManagementHeuristic_def]; dsimp only
    rw [show batteryHeuristicState dep service travel stations initBattery batteryCap discharge
      chargeRate T (Fin.last 4) = st 4 from rfl, hst4]
    norm_num
  have hB_lt : res.2.1 (Fin.last 4) < minEndRatio * batteryCap := by
    rw [hB_val]; norm_num [minEndRatio, batteryCap]
  have hcheck : res.2.2.2 = false := by
    dsimp only [res]; rw [batteryManagementHeuristic_def]; dsimp only
    rw [show batteryHeuristicState dep service travel stations initBattery batteryCap discharge
      chargeRate T (Fin.last 4) = st 4 from rfl, hst4]
    norm_num [minEndRatio, batteryCap]
  have hfeas' : IsEADARPFeasible arr dep service travel pickup dropoff maxRide stations
      initBattery batteryCap minEndRatio discharge chargeRate T' B' E' := by
    rw [isEADARPFeasible_iff, isLP1Feasible_iff, Scheduling.isRouteTimeFeasible_iff,
      isBatteryFeasible_iff]
    refine ⟨⟨⟨fun i ↦ ?_, fun k ↦ ?_⟩, fun r ↦ ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hstep i]; fin_cases i <;> norm_num [T']
    · fin_cases k <;> norm_num [arr, dep, T']
    · fin_cases r; norm_num [pickup, dropoff, service, maxRide, T']
    · norm_num [B', initBattery]
    · intro i hi; fin_cases i <;> simp_all [stations, B', discharge] <;> norm_num
    · intro s hs; rcases Finset.mem_insert.mp hs with h1 | h3
      · subst h1; norm_num [B', chargeRate, E', discharge]
      · rw [Finset.mem_singleton] at h3; subst h3; norm_num [B', chargeRate, E', discharge]
    · intro s hs; rcases Finset.mem_insert.mp hs with h1 | h3
      · subst h1; norm_num [B', chargeRate, E', batteryCap]
      · rw [Finset.mem_singleton] at h3; subst h3; norm_num [B', chargeRate, E', batteryCap]
    · norm_num [minEndRatio, batteryCap, B']
    · intro s hs; rcases Finset.mem_insert.mp hs with h1 | h3
      · subst h1; norm_num [E', T', travel]
      · rw [Finset.mem_singleton] at h3; subst h3; norm_num [E', T', travel]
    · intro i; fin_cases i <;> norm_num [B']
    · intro s hs; rcases Finset.mem_insert.mp hs with h1 | h3
      · subst h1; norm_num [E']
      · rw [Finset.mem_singleton] at h3; subst h3; norm_num [E']
  have htot' : totalExcessRideTime service pickup dropoff directTravel T' =
      totalExcessRideTime service pickup dropoff directTravel T := by
    rw [totalExcessRideTime_apply, totalExcessRideTime_apply]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [excessRideTime_apply, excessRideTime_apply]
    fin_cases r; norm_num [pickup, dropoff, service, directTravel, T', T]
  exact ⟨hprec, hLP1, hempty, by norm_num [chargeRate], hB_val, hB_lt, hcheck, hfeas', htot'⟩

end BatteryWitnesses

end Papers.arxiv_2211_07347
