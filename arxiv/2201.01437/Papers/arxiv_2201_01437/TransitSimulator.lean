module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Baichuan Mo, Haris N. Koutsopoulos, Max
   Zuo-Jun Shen, Jinhua Zhao, "Robust Path Recommendations During Public Transit Disruptions
   Under Demand Uncertainty", arXiv:2201.01437v2, https://arxiv.org/abs/2201.01437, DOI:
   https://doi.org/10.1016/j.trb.2023.02.004. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Basic

/-!
# Event-Based First-Come-First-Serve Public Transit Network Loading Simulator

This module formalizes the discrete-event first-come-first-serve (FCFS) public transit network
loading simulator and service-disruption supply/demand transformations from Baichuan Mo, Haris N.
Koutsopoulos, Max Zuo-Jun Shen, and Jinhua Zhao, *Robust Path Recommendations During Public Transit
Disruptions Under Demand Uncertainty* (`arXiv:2201.01437v2`).

## Main declarations

- **Transit journeys, vehicles, events, and network loading** (`Papers.arxiv_2201_01437`):
  `RideLeg`, `PassengerJourney`, `TransitVehicle`, `TransitEvent`, `TransitEvent.time`,
  `NetworkLoading`, `initialLoading`, `transferArrivals`, `stepArrival`,
  `platformArrivalTime_stepArrival_of_transfer`, `mem_pendingTransfers_stepArrival_of_transfer`,
  `pairwise_platformArrivalTime_transferArrivals`, `arrivedTransferPassengers`,
  `pairwise_platformArrivalTime_arrivedTransferPassengers`, `newTapInPassengers`,
  `pairwise_tapInTime_newTapInPassengers`, `newlyArrivedAtPlatform`,
  `pairwise_arrivalTime_newlyArrivedAtPlatform`, `preDepartureQueue`, `boardedOnDeparture`,
  `leftBehindOnDeparture`, `boardedOnDeparture_append_leftBehindOnDeparture`, `stepDeparture`,
  `stepEvent`, `runEvents`, `length_onboard_stepDeparture_eq_capacity_iff`,
  `queue_stepDeparture_ne_nil_iff`, `not_mem_preDepartureQueue_of_lt_platformArrivalTime`,
  `newlyArrivedAtPlatform_eq_tapIn_then_transfer_of_lt`.
- **Service-disruption transformations and capacity invariants** (`Papers.arxiv_2201_01437`):
  `offloadBlockedVehicles`, `onboard_offloadBlockedVehicles_of_mem`,
  `mem_queue_offloadBlockedVehicles_of_onboard`,
  `platformArrivalTime_offloadBlockedVehicles_of_onboard`, `appendShuttleEvents`,
  `mem_appendShuttleEvents_iff`, `length_appendShuttleEvents`,
  `pairwise_time_le_appendShuttleEvents`, `systemTravelTime`, `RespectsVehicleCapacity`,
  `respectsVehicleCapacity_initialLoading`, `RespectsVehicleCapacity.stepArrival`,
  `RespectsVehicleCapacity.stepDeparture`, `RespectsVehicleCapacity.stepEvent`,
  `RespectsVehicleCapacity.runEvents`, `RespectsVehicleCapacity.offloadBlockedVehicles`,
  `RespectsVehicleCapacity.runEvents_appendShuttleEvents`.

## Source correspondence

- `main.tex`, Section 3.1 (Event-based public transit simulator, lines 259–284):
  - Section 3.1.1 and Figure 1 (lines 262–279, event-based FCFS network loading, arrival
    offloading, transfer platform arrival time calculation, pending-transfer gating by
    `platformArrivalTime ≤ departureTime`, chronological interleaving with new tap-in passengers,
    capacity-constrained departure boarding, and left-behind queue head preservation): `RideLeg`,
    `PassengerJourney`, `TransitVehicle`, `TransitEvent`, `NetworkLoading`, `initialLoading`,
    `transferArrivals`, `stepArrival`, `platformArrivalTime_stepArrival_of_transfer`,
    `mem_pendingTransfers_stepArrival_of_transfer`, `arrivedTransferPassengers`,
    `newTapInPassengers`, `newlyArrivedAtPlatform`, `pairwise_arrivalTime_newlyArrivedAtPlatform`,
    `preDepartureQueue`, `boardedOnDeparture`, `leftBehindOnDeparture`, `stepDeparture`,
    `stepEvent`, `runEvents`, `systemTravelTime`, `RespectsVehicleCapacity`,
    `length_onboard_stepDeparture_eq_capacity_iff`, `queue_stepDeparture_ne_nil_iff`.
  - Section 3.1.2 (Simulating service disruptions, lines 280–284, offloading passengers from
    blocked vehicles at incident onset $T_s$ onto alternative paths and merging dispatched
    shuttle-bus events chronologically): `offloadBlockedVehicles`,
    `onboard_offloadBlockedVehicles_of_mem`, `mem_queue_offloadBlockedVehicles_of_onboard`,
    `platformArrivalTime_offloadBlockedVehicles_of_onboard`, `appendShuttleEvents`,
    `pairwise_time_le_appendShuttleEvents`, `RespectsVehicleCapacity.offloadBlockedVehicles`,
    `RespectsVehicleCapacity.runEvents_appendShuttleEvents`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2201_01437

/-! ### 1. Transit journeys, vehicles, events, and network loading -/

section EventSimulator

/-- A single transit ride leg specifying boarding station, alighting station, transit line, and
post-alighting transfer walking time to the next platform. -/
@[ext]
structure RideLeg (Station Line : Type*) where
  /-- Boarding station of this transit leg. -/
  boardStation : Station
  /-- Alighting station of this transit leg. -/
  alightStation : Station
  /-- Transit line used on this leg. -/
  line : Line
  /-- Transfer walking time to reach the next boarding platform after alighting. -/
  transferTime : ℝ

/-- Complete journey of a passenger through the public transit network: origin tap-in timestamp,
ordered transit ride legs, and final egress walking time to tap-out. -/
@[ext]
structure PassengerJourney (Station Line : Type*) where
  /-- Timestamp at which the passenger taps in at the origin station. -/
  tapInTime : ℝ
  /-- Ordered list of transit ride legs forming the assigned path. -/
  legs : List (RideLeg Station Line)
  /-- Walking egress time added after final alighting to obtain tap-out time. -/
  egressTime : ℝ

/-- Transit vehicle characterized by its operated transit line and passenger capacity. -/
@[ext]
structure TransitVehicle (Line : Type*) where
  /-- Transit line served by this vehicle. -/
  line : Line
  /-- Maximum number of onboard passengers allowed on this vehicle. -/
  capacity : ℕ

/-- Discrete transit simulation event: vehicle arrival or departure at a station and timestamp. -/
inductive TransitEvent (Station : Type*) where
  /-- Vehicle `veh` arrives at `station` at timestamp `time`. -/
  | arrival (veh : ℕ) (station : Station) (time : ℝ)
  /-- Vehicle `veh` departs from `station` at timestamp `time`. -/
  | departure (veh : ℕ) (station : Station) (time : ℝ)

variable {Station Line Pass : Type*}

/-- Extracts the occurrence timestamp of a `TransitEvent`. -/
def TransitEvent.time : TransitEvent Station → ℝ
  | .arrival _ _ t | .departure _ _ t => t

@[simp, grind =] theorem TransitEvent.time_arrival (v : ℕ) (s : Station) (t : ℝ) :
    (TransitEvent.arrival v s t).time = t := by rfl

@[simp, grind =] theorem TransitEvent.time_departure (v : ℕ) (s : Station) (t : ℝ) :
    (TransitEvent.departure v s t).time = t := by rfl

/-- Dynamic passenger and vehicle loading across the transit network during event-based FCFS
simulation, tracking onboard passenger lists per vehicle, platform FCFS waiting queues per
`(station, line)`, transferring passengers en route to `(station, line)` (`pendingTransfers`),
remaining ride legs per passenger, network-entry indicators, current platform arrival timestamps,
and recorded tap-out completion timestamps. -/
@[ext]
structure NetworkLoading (Station Line Pass : Type*) where
  /-- Ordered list of passengers currently aboard each vehicle `veh : ℕ`. -/
  onboard : ℕ → List Pass
  /-- Platform FCFS waiting queue at each `(station, line)` pair (head = earliest / left-behind). -/
  queue : Station × Line → List Pass
  /-- Transferring passengers alighted from a previous leg and walking to `(station, line)` with
  arrival timestamp `platformArrivalTime p`. -/
  pendingTransfers : Station × Line → List Pass
  /-- Remaining ride legs for each passenger (head = active onboard leg or next boarding leg). -/
  remLegs : Pass → List (RideLeg Station Line)
  /-- Whether each passenger has already entered the transit system at their origin platform. -/
  entered : Pass → Bool
  /-- Recorded arrival timestamp of each passenger at their current or most recent boarding
  platform (initialized to `tapInTime` and updated upon inter-line transfers or offloading). -/
  platformArrivalTime : Pass → ℝ
  /-- Recorded tap-out timestamp for each passenger (initialized to `tapInTime`). -/
  tapOutTime : Pass → ℝ

/-- Initial network loading prior to processing any transit events. -/
def initialLoading (journey : Pass → PassengerJourney Station Line) :
    NetworkLoading Station Line Pass :=
  ⟨fun _ ↦ [], fun _ ↦ [], fun _ ↦ [], fun p ↦ (journey p).legs, fun _ ↦ false,
    fun p ↦ (journey p).tapInTime, fun p ↦ (journey p).tapInTime⟩

theorem initialLoading_def (journey : Pass → PassengerJourney Station Line) :
    initialLoading journey = ⟨fun _ ↦ [], fun _ ↦ [], fun _ ↦ [], fun p ↦ (journey p).legs,
      fun _ ↦ false, fun p ↦ (journey p).tapInTime, fun p ↦ (journey p).tapInTime⟩ := by rfl

@[simp, grind =] theorem onboard_initialLoading (journey : Pass → PassengerJourney Station Line)
    (veh : ℕ) : (initialLoading journey).onboard veh = [] := by rfl

@[simp, grind =] theorem queue_initialLoading (journey : Pass → PassengerJourney Station Line)
    (sl : Station × Line) : (initialLoading journey).queue sl = [] := by rfl

@[simp, grind =] theorem pendingTransfers_initialLoading
    (journey : Pass → PassengerJourney Station Line) (sl : Station × Line) :
    (initialLoading journey).pendingTransfers sl = [] := by rfl

@[simp, grind =] theorem remLegs_initialLoading (journey : Pass → PassengerJourney Station Line)
    (p : Pass) : (initialLoading journey).remLegs p = (journey p).legs := by rfl

@[simp, grind =] theorem entered_initialLoading (journey : Pass → PassengerJourney Station Line)
    (p : Pass) : (initialLoading journey).entered p = false := by rfl

@[simp, grind =] theorem platformArrivalTime_initialLoading
    (journey : Pass → PassengerJourney Station Line) (p : Pass) :
    (initialLoading journey).platformArrivalTime p = (journey p).tapInTime := by rfl

@[simp, grind =] theorem tapOutTime_initialLoading (journey : Pass → PassengerJourney Station Line)
    (p : Pass) : (initialLoading journey).tapOutTime p = (journey p).tapInTime := by rfl

/-! ### 2. Arrival offloading, transfer queuing, and FCFS departure boarding -/

private def activeTransferTime (state : NetworkLoading Station Line Pass) (p : Pass) : ℝ :=
  match state.remLegs p with | leg :: _ => leg.transferTime | [] => 0

private noncomputable def alightsAt (state : NetworkLoading Station Line Pass) (station : Station)
    (p : Pass) : Bool := by
  classical exact match state.remLegs p with
    | leg :: _ => decide (leg.alightStation = station) | [] => false

private noncomputable def transfersTo (state : NetworkLoading Station Line Pass)
    (station : Station) (line : Line) (p : Pass) : Bool := by
  classical exact match state.remLegs p with
    | _ :: nextLeg :: _ => decide (nextLeg.boardStation = station ∧ nextLeg.line = line)
    | _ => false

private noncomputable def boardsAt (state : NetworkLoading Station Line Pass) (station : Station)
    (line : Line) (p : Pass) : Bool := by
  classical exact match state.remLegs p with
    | leg :: _ => decide (leg.boardStation = station ∧ leg.line = line) | [] => false

/-- Transferring passengers alighting from `veh` at `station` at timestamp `time` whose next ride
leg boards `nextLine` at `nextStation`, sorted chronologically by their next-platform arrival times
`time + leg.transferTime`. -/
noncomputable def transferArrivals (state : NetworkLoading Station Line Pass) (veh : ℕ)
    (station nextStation : Station) (nextLine : Line) (time : ℝ) : List Pass := by
  classical
  let alighting := (state.onboard veh).filter (alightsAt state station)
  exact (alighting.filter (transfersTo state nextStation nextLine)).mergeSort fun p₁ p₂ ↦
    decide (time + activeTransferTime state p₁ ≤ time + activeTransferTime state p₂)

/-- Arrival event transition: onboard passengers whose active leg alights at `station` leave `veh`;
passengers completing their final leg record `tapOutTime = time + egressTime`, while transferring
passengers record `platformArrivalTime = time + leg.transferTime`, advance to their next leg, and
enter `pendingTransfers (nextLeg.boardStation, nextLeg.line)` to join the platform queue once
`platformArrivalTime ≤ departureTime`. -/
noncomputable def stepArrival (journey : Pass → PassengerJourney Station Line)
    (state : NetworkLoading Station Line Pass) (veh : ℕ) (station : Station) (time : ℝ) :
    NetworkLoading Station Line Pass := by
  classical
  let alighting := (state.onboard veh).filter (alightsAt state station)
  let continuing := (state.onboard veh).filter (fun p ↦ !alightsAt state station p)
  exact {
    onboard := Function.update state.onboard veh continuing
    queue := state.queue
    pendingTransfers := fun sl ↦
      state.pendingTransfers sl ++ transferArrivals state veh station sl.1 sl.2 time
    remLegs := fun p ↦ if p ∈ alighting then (state.remLegs p).tail else state.remLegs p
    entered := state.entered
    platformArrivalTime := fun p ↦
      if p ∈ alighting ∧ !(state.remLegs p).tail.isEmpty then time + activeTransferTime state p
      else state.platformArrivalTime p
    tapOutTime := fun p ↦
      if p ∈ alighting ∧ (state.remLegs p).tail.isEmpty then time + (journey p).egressTime
      else state.tapOutTime p
  }

@[simp, grind =] theorem entered_stepArrival (journey : Pass → PassengerJourney Station Line)
    (state : NetworkLoading Station Line Pass) (veh : ℕ) (station : Station) (time : ℝ) :
    (stepArrival journey state veh station time).entered = state.entered := by rfl

@[simp, grind =] theorem queue_stepArrival (journey : Pass → PassengerJourney Station Line)
    (state : NetworkLoading Station Line Pass) (veh : ℕ) (station : Station) (time : ℝ) :
    (stepArrival journey state veh station time).queue = state.queue := by rfl

@[simp, grind =] theorem pendingTransfers_stepArrival
    (journey : Pass → PassengerJourney Station Line)
    (state : NetworkLoading Station Line Pass) (veh : ℕ) (station : Station) (time : ℝ)
    (sl : Station × Line) :
    (stepArrival journey state veh station time).pendingTransfers sl =
      state.pendingTransfers sl ++ transferArrivals state veh station sl.1 sl.2 time := by rfl

/-- When a transferring passenger `p ∈ state.onboard veh` with remaining legs
`leg :: nextLeg :: rest` alights at `station`, `stepArrival` updates `platformArrivalTime p` to
`time + leg.transferTime`. -/
theorem platformArrivalTime_stepArrival_of_transfer
    (journey : Pass → PassengerJourney Station Line)
    {state : NetworkLoading Station Line Pass} {veh : ℕ} {station : Station} (time : ℝ)
    {p : Pass} {leg nextLeg : RideLeg Station Line} {rest : List (RideLeg Station Line)}
    (hp : p ∈ state.onboard veh) (hlegs : state.remLegs p = leg :: nextLeg :: rest)
    (halight : leg.alightStation = station) :
    (stepArrival journey state veh station time).platformArrivalTime p =
      time + leg.transferTime := by
  classical
  have hal : alightsAt state station p = true := by simp [alightsAt, hlegs, halight]
  simp [stepArrival, activeTransferTime, hp, hal, hlegs]

/-- When a transferring passenger `p ∈ state.onboard veh` with remaining legs
`leg :: nextLeg :: rest` alights at `station`, `stepArrival` records `p` in
`pendingTransfers (nextLeg.boardStation, nextLeg.line)`. -/
theorem mem_pendingTransfers_stepArrival_of_transfer
    (journey : Pass → PassengerJourney Station Line)
    {state : NetworkLoading Station Line Pass} {veh : ℕ} {station : Station} (time : ℝ)
    {p : Pass} {leg nextLeg : RideLeg Station Line} {rest : List (RideLeg Station Line)}
    (hp : p ∈ state.onboard veh) (hlegs : state.remLegs p = leg :: nextLeg :: rest)
    (halight : leg.alightStation = station) :
    p ∈ (stepArrival journey state veh station time).pendingTransfers
      (nextLeg.boardStation, nextLeg.line) := by
  classical
  rw [pendingTransfers_stepArrival, List.mem_append]
  refine Or.inr ?_
  simp only [transferArrivals, List.mem_mergeSort, List.mem_filter]
  refine ⟨⟨hp, by simp [alightsAt, hlegs, halight]⟩, by simp [transfersTo, hlegs]⟩

/-- Transferring passengers appended by `transferArrivals` are ordered chronologically by their
updated next-platform arrival timestamps. -/
theorem pairwise_platformArrivalTime_transferArrivals
    (journey : Pass → PassengerJourney Station Line)
    (state : NetworkLoading Station Line Pass) (veh : ℕ)
    (station nextStation : Station) (nextLine : Line) (time : ℝ) :
    List.Pairwise
      (fun p₁ p₂ ↦ (stepArrival journey state veh station time).platformArrivalTime p₁ ≤
        (stepArrival journey state veh station time).platformArrivalTime p₂)
      (transferArrivals state veh station nextStation nextLine time) := by
  classical
  have hsort : List.Pairwise
      (fun p₁ p₂ ↦ time + activeTransferTime state p₁ ≤ time + activeTransferTime state p₂)
      (transferArrivals state veh station nextStation nextLine time) := by
    dsimp only [transferArrivals]
    exact (List.pairwise_mergeSort
      (le := fun p₁ p₂ : Pass ↦
        decide (time + activeTransferTime state p₁ ≤ time + activeTransferTime state p₂))
      (fun a b c hab hbc ↦ by simp only [decide_eq_true_eq] at hab hbc ⊢; exact hab.trans hbc)
      (fun a b ↦ by simp only [Bool.or_eq_true, decide_eq_true_eq]; exact le_total _ _)
      _).imp fun h ↦ of_decide_eq_true h
  have heval : ∀ p ∈ transferArrivals state veh station nextStation nextLine time,
      (stepArrival journey state veh station time).platformArrivalTime p =
        time + activeTransferTime state p := fun p hp ↦ by
    simp only [transferArrivals, List.mem_mergeSort, List.mem_filter] at hp
    have htail : (state.remLegs p).tail ≠ [] := by
      rcases hrem : state.remLegs p with _ | ⟨leg, _ | ⟨nextLeg, rest⟩⟩
      · simp [transfersTo, hrem] at hp
      · simp [transfersTo, hrem] at hp
      · simp
    simp [stepArrival, hp.1.1, hp.1.2, htail]
  rw [List.pairwise_iff_forall_sublist] at hsort ⊢
  intro a b hsub
  have ha := hsub.subset (List.mem_cons_self ..)
  have hb := hsub.subset (List.mem_cons_of_mem a (List.mem_cons_self ..))
  rw [heval a ha, heval b hb]
  exact hsort hsub

/-- If vehicle `veh` has no onboard passengers, `stepArrival` leaves the network loading
unchanged. -/
theorem stepArrival_eq_self_of_onboard_nil (journey : Pass → PassengerJourney Station Line)
    {state : NetworkLoading Station Line Pass} {veh : ℕ} (honb : state.onboard veh = [])
    (station : Station) (time : ℝ) :
    stepArrival journey state veh station time = state := by
  classical
  refine NetworkLoading.ext (funext fun v ↦ ?_) rfl (funext fun sl ↦ ?_) (funext fun p ↦ ?_) rfl
    (funext fun p ↦ ?_) (funext fun p ↦ ?_)
  · by_cases hv : v = veh
    · subst hv; simp [stepArrival, honb]
    · simp [stepArrival, hv]
  · simp [stepArrival, transferArrivals, honb]
  · simp [stepArrival, honb]
  · simp [stepArrival, honb]
  · simp [stepArrival, honb]

/-- Exact arrival transition when `veh` carries a single passenger `p₀` completing their final leg
`[leg]` at `station`. -/
theorem stepArrival_of_onboard_singleton_final [DecidableEq Pass]
    (journey : Pass → PassengerJourney Station Line)
    {state : NetworkLoading Station Line Pass} {veh : ℕ} {station : Station} (time : ℝ)
    {p₀ : Pass} {leg : RideLeg Station Line}
    (honb : state.onboard veh = [p₀]) (hlegs : state.remLegs p₀ = [leg])
    (halight : leg.alightStation = station) :
    stepArrival journey state veh station time =
      { onboard := Function.update state.onboard veh []
        queue := state.queue
        pendingTransfers := state.pendingTransfers
        remLegs := Function.update state.remLegs p₀ []
        entered := state.entered
        platformArrivalTime := state.platformArrivalTime
        tapOutTime := Function.update state.tapOutTime p₀ (time + (journey p₀).egressTime) } := by
  classical
  have hal_p₀ : alightsAt state station p₀ = true := by simp [alightsAt, hlegs, halight]
  have hal_list : (state.onboard veh).filter (alightsAt state station) = [p₀] := by
    rw [honb, List.filter_cons_of_pos hal_p₀, List.filter_nil]
  have hcont_list : (state.onboard veh).filter (fun p ↦ !alightsAt state station p) = [] := by
    rw [honb, List.filter_cons_of_neg (by simp [hal_p₀]), List.filter_nil]
  have htr_nil : ∀ sl : Station × Line,
      transferArrivals state veh station sl.1 sl.2 time = [] := fun sl ↦ by
    simp [transferArrivals, hal_list, transfersTo, hlegs]
  refine NetworkLoading.ext (funext fun v ↦ ?_) rfl (funext fun sl ↦ ?_) (funext fun p ↦ ?_) rfl
    (funext fun p ↦ ?_) (funext fun p ↦ ?_)
  · by_cases hv : v = veh <;> simp [stepArrival, hcont_list, hv]
  · simp [stepArrival, htr_nil]
  · by_cases hp : p = p₀
    · subst hp; simp [stepArrival, hal_list, hlegs]
    · simp [stepArrival, hal_list, hp]
  · by_cases hp : p = p₀
    · subst hp; simp [stepArrival, hal_list, hlegs]
    · simp [stepArrival, hal_list, hp]
  · by_cases hp : p = p₀
    · subst hp; simp [stepArrival, hal_list, hlegs]
    · simp [stepArrival, hal_list, hp]

/-- New tap-in passengers from `roster` entering `(station, line)` at or before `time`, sorted
chronologically by origin `tapInTime`. -/
noncomputable def newTapInPassengers (journey : Pass → PassengerJourney Station Line)
    (roster : List Pass) (state : NetworkLoading Station Line Pass)
    (station : Station) (line : Line) (time : ℝ) : List Pass := by
  classical
  exact (roster.filter fun p ↦
    !state.entered p && decide ((journey p).tapInTime ≤ time) &&
      boardsAt state station line p).mergeSort
    fun p₁ p₂ ↦ decide ((journey p₁).tapInTime ≤ (journey p₂).tapInTime)

@[simp, grind =] theorem mem_newTapInPassengers_iff (journey : Pass → PassengerJourney Station Line)
    (roster : List Pass) (state : NetworkLoading Station Line Pass)
    (station : Station) (line : Line) (time : ℝ) (p : Pass) :
    p ∈ newTapInPassengers journey roster state station line time ↔
      p ∈ roster ∧ state.entered p = false ∧ (journey p).tapInTime ≤ time ∧
        ∃ leg rest, state.remLegs p = leg :: rest ∧
          leg.boardStation = station ∧ leg.line = line := by
  classical
  simp only [newTapInPassengers, List.mem_mergeSort, List.mem_filter, Bool.and_eq_true,
    Bool.not_eq_true', decide_eq_true_eq, boardsAt]
  refine ⟨fun ⟨hro, ⟨hent, htap⟩, hb⟩ ↦ ⟨hro, hent, htap, ?_⟩,
    fun ⟨hro, hent, htap, leg, rest, hlegs, hbs, hln⟩ ↦ ⟨hro, ⟨hent, htap⟩, ?_⟩⟩
  · rcases hlegs : state.remLegs p with _ | ⟨leg, rest⟩
    · simp [hlegs] at hb
    · simp only [hlegs, decide_eq_true_eq] at hb; exact ⟨leg, rest, rfl, hb.1, hb.2⟩
  · simp [hlegs, hbs, hln]

/-- `newTapInPassengers` preserves duplicate-freeness of `roster`. -/
theorem nodup_newTapInPassengers (journey : Pass → PassengerJourney Station Line)
    {roster : List Pass} (hro : roster.Nodup) (state : NetworkLoading Station Line Pass)
    (station : Station) (line : Line) (time : ℝ) :
    (newTapInPassengers journey roster state station line time).Nodup := by
  classical
  refine (List.mergeSort_perm _ _).nodup_iff.mpr (hro.filter fun p ↦
    !state.entered p && decide ((journey p).tapInTime ≤ time) && boardsAt state station line p)

/-- When `roster` has no duplicates and `j` is the unique passenger in `newTapInPassengers`, the
sorted tap-in arrival list equals `[j]`. -/
theorem newTapInPassengers_eq_singleton_of_nodup (journey : Pass → PassengerJourney Station Line)
    {roster : List Pass} (hro : roster.Nodup) (state : NetworkLoading Station Line Pass)
    (station : Station) (line : Line) (time : ℝ) {j : Pass}
    (huniq : ∀ p, p ∈ newTapInPassengers journey roster state station line time ↔ p = j) :
    newTapInPassengers journey roster state station line time = [j] := by
  have hnodup := nodup_newTapInPassengers journey hro state station line time
  have hmem_j : j ∈ newTapInPassengers journey roster state station line time := (huniq j).mpr rfl
  rcases hl : newTapInPassengers journey roster state station line time with _ | ⟨a, tl⟩
  · rw [hl] at hmem_j; cases hmem_j
  · rw [hl] at hnodup huniq
    obtain rfl : a = j := (huniq a).mp (List.mem_cons_self ..)
    have htl : tl = [] := List.eq_nil_iff_forall_not_mem.mpr fun x hx ↦ by
      obtain rfl : x = a := (huniq x).mp (List.mem_cons_of_mem a hx)
      exact (List.nodup_cons.mp hnodup).1 hx
    rw [htl]

/-- New tap-in passengers joining a platform queue are ordered chronologically by `tapInTime`. -/
theorem pairwise_tapInTime_newTapInPassengers (journey : Pass → PassengerJourney Station Line)
    (roster : List Pass) (state : NetworkLoading Station Line Pass)
    (station : Station) (line : Line) (time : ℝ) :
    List.Pairwise (fun p₁ p₂ ↦ (journey p₁).tapInTime ≤ (journey p₂).tapInTime)
      (newTapInPassengers journey roster state station line time) := by
  classical
  dsimp only [newTapInPassengers]
  exact (List.pairwise_mergeSort
    (le := fun p₁ p₂ : Pass ↦ decide ((journey p₁).tapInTime ≤ (journey p₂).tapInTime))
    (fun a b c hab hbc ↦ by simp only [decide_eq_true_eq] at hab hbc ⊢; exact hab.trans hbc)
    (fun a b ↦ by simp only [Bool.or_eq_true, decide_eq_true_eq]; exact le_total _ _)
    (roster.filter fun p ↦
      !state.entered p && decide ((journey p).tapInTime ≤ time) &&
        boardsAt state station line p)).imp fun h ↦ of_decide_eq_true h

/-- Transferring passengers in `state.pendingTransfers (station, line)` who have arrived at
`(station, line)` on or before `time` (`platformArrivalTime p ≤ time`), sorted chronologically by
`platformArrivalTime`. -/
noncomputable def arrivedTransferPassengers (state : NetworkLoading Station Line Pass)
    (station : Station) (line : Line) (time : ℝ) : List Pass := by
  classical
  exact ((state.pendingTransfers (station, line)).filter fun p ↦
    decide (state.platformArrivalTime p ≤ time)).mergeSort fun p₁ p₂ ↦
      decide (state.platformArrivalTime p₁ ≤ state.platformArrivalTime p₂)

@[simp, grind =] theorem mem_arrivedTransferPassengers_iff
    (state : NetworkLoading Station Line Pass) (station : Station) (line : Line) (time : ℝ)
    (p : Pass) :
    p ∈ arrivedTransferPassengers state station line time ↔
      p ∈ state.pendingTransfers (station, line) ∧ state.platformArrivalTime p ≤ time := by
  classical
  simp [arrivedTransferPassengers, List.mem_mergeSort, List.mem_filter]

/-- Transferring passengers admitted at `(station, line)` on or before `time` are ordered
chronologically by `state.platformArrivalTime`. -/
theorem pairwise_platformArrivalTime_arrivedTransferPassengers
    (state : NetworkLoading Station Line Pass) (station : Station) (line : Line) (time : ℝ) :
    List.Pairwise (fun p₁ p₂ ↦ state.platformArrivalTime p₁ ≤ state.platformArrivalTime p₂)
      (arrivedTransferPassengers state station line time) := by
  classical
  dsimp only [arrivedTransferPassengers]
  exact (List.pairwise_mergeSort
    (le := fun p₁ p₂ : Pass ↦
      decide (state.platformArrivalTime p₁ ≤ state.platformArrivalTime p₂))
    (fun a b c hab hbc ↦ by simp only [decide_eq_true_eq] at hab hbc ⊢; exact hab.trans hbc)
    (fun a b ↦ by simp only [Bool.or_eq_true, decide_eq_true_eq]; exact le_total _ _)
    _).imp fun h ↦ of_decide_eq_true h

theorem arrivedTransferPassengers_eq_nil_of_pendingTransfers_nil
    {state : NetworkLoading Station Line Pass} {station : Station} {line : Line} (time : ℝ)
    (hpend : state.pendingTransfers (station, line) = []) :
    arrivedTransferPassengers state station line time = [] := by
  classical simp [arrivedTransferPassengers, hpend]

section StepDynamics

variable (journey : Pass → PassengerJourney Station Line) (vehicles : ℕ → TransitVehicle Line)
  (roster : List Pass) (state : NetworkLoading Station Line Pass)

/-- Newly arrived passengers at `(station, (vehicles veh).line)` by departure `time`:
transferring passengers with `platformArrivalTime ≤ time` interleaved chronologically with new
tap-in passengers (`tapInTime ≤ time`). -/
noncomputable def newlyArrivedAtPlatform (veh : ℕ) (station : Station) (time : ℝ) : List Pass := by
  classical
  let line := (vehicles veh).line
  let transfers := arrivedTransferPassengers state station line time
  let tapIns := newTapInPassengers journey roster state station line time
  exact if transfers.isEmpty then tapIns
    else ((transfers.map fun p ↦ (p, state.platformArrivalTime p)) ++
      (tapIns.map fun p ↦ (p, (journey p).tapInTime))).mergeSort
        (fun a b ↦ decide (a.2 ≤ b.2)) |>.map Prod.fst

theorem newlyArrivedAtPlatform_eq_newTapInPassengers_of_arrivedTransfer_nil
    {veh : ℕ} {station : Station} {time : ℝ}
    (htr : arrivedTransferPassengers state station (vehicles veh).line time = []) :
    newlyArrivedAtPlatform journey vehicles roster state veh station time =
      newTapInPassengers journey roster state station (vehicles veh).line time := by
  classical simp [newlyArrivedAtPlatform, htr]

@[simp, grind =] theorem mem_newlyArrivedAtPlatform_iff
    (veh : ℕ) (station : Station) (time : ℝ) (p : Pass) :
    p ∈ newlyArrivedAtPlatform journey vehicles roster state veh station time ↔
      p ∈ arrivedTransferPassengers state station (vehicles veh).line time ∨
        p ∈ newTapInPassengers journey roster state station (vehicles veh).line time := by
  classical
  dsimp only [newlyArrivedAtPlatform]
  split_ifs with htr
  · simp [List.isEmpty_iff.mp htr]
  · simp only [List.mem_map, List.mem_mergeSort, List.mem_append, Prod.exists]
    constructor
    · rintro ⟨a, t, (⟨p', hp', hpt⟩ | ⟨p', hp', hpt⟩), rfl⟩
      · exact Or.inl (by cases hpt; exact hp')
      · exact Or.inr (by cases hpt; exact hp')
    · rintro (hp | hp)
      · exact ⟨p, state.platformArrivalTime p, Or.inl ⟨p, hp, rfl⟩, rfl⟩
      · exact ⟨p, (journey p).tapInTime, Or.inr ⟨p, hp, rfl⟩, rfl⟩

/-- Newly arrived transfer and tap-in passengers entering `(station, (vehicles veh).line)` are
interleaved in chronological order of their platform arrival times. -/
theorem pairwise_arrivalTime_newlyArrivedAtPlatform (veh : ℕ) (station : Station) (time : ℝ)
    (htap : ∀ p ∈ newTapInPassengers journey roster state station (vehicles veh).line time,
      state.platformArrivalTime p = (journey p).tapInTime) :
    List.Pairwise (fun p₁ p₂ ↦ state.platformArrivalTime p₁ ≤ state.platformArrivalTime p₂)
      (newlyArrivedAtPlatform journey vehicles roster state veh station time) := by
  classical
  dsimp only [newlyArrivedAtPlatform]
  split_ifs with htr
  · exact (pairwise_tapInTime_newTapInPassengers journey roster state station
      (vehicles veh).line time).imp_of_mem fun hp₁ hp₂ hle ↦ by
        rwa [htap _ hp₁, htap _ hp₂]
  · set pairs := (arrivedTransferPassengers state station (vehicles veh).line time).map
        (fun p ↦ (p, state.platformArrivalTime p)) ++
      (newTapInPassengers journey roster state station (vehicles veh).line time).map
        (fun p ↦ (p, (journey p).tapInTime))
    have hsort : List.Pairwise (fun a b : Pass × ℝ ↦ a.2 ≤ b.2)
        (pairs.mergeSort fun a b ↦ decide (a.2 ≤ b.2)) :=
      (List.pairwise_mergeSort
        (le := fun a b : Pass × ℝ ↦ decide (a.2 ≤ b.2))
        (fun a b c hab hbc ↦ by simp only [decide_eq_true_eq] at hab hbc ⊢; exact hab.trans hbc)
        (fun a b ↦ by simp only [Bool.or_eq_true, decide_eq_true_eq]; exact le_total _ _)
        pairs).imp fun h ↦ of_decide_eq_true h
    have heval : ∀ x ∈ pairs.mergeSort fun a b ↦ decide (a.2 ≤ b.2),
        x.2 = state.platformArrivalTime x.1 := by
      intro x hx
      rw [List.mem_mergeSort, List.mem_append] at hx
      rcases hx with hx | hx <;> rcases List.mem_map.mp hx with ⟨p, hp, rfl⟩
      · rfl
      · exact (htap p hp).symm
    exact (hsort.imp_of_mem fun hx₁ hx₂ hle ↦ by
      rwa [← heval _ hx₁, ← heval _ hx₂]).map Prod.fst (fun _ _ h ↦ h)

/-- Combined FCFS platform queue at `(station, (vehicles veh).line)` prior to boarding `veh`,
keeping left-behind passengers at the head followed by newly arrived transfer and tap-in passengers
interleaved chronologically by platform arrival time. -/
noncomputable def preDepartureQueue (veh : ℕ) (station : Station) (time : ℝ) : List Pass :=
  state.queue (station, (vehicles veh).line) ++
    newlyArrivedAtPlatform journey vehicles roster state veh station time

theorem preDepartureQueue_def (veh : ℕ) (station : Station) (time : ℝ) :
    preDepartureQueue journey vehicles roster state veh station time =
      state.queue (station, (vehicles veh).line) ++
        newlyArrivedAtPlatform journey vehicles roster state veh station time := by rfl

theorem preDepartureQueue_eq_queue_append_newTapIn_of_arrivedTransfer_nil
    {veh : ℕ} {station : Station} {time : ℝ}
    (htr : arrivedTransferPassengers state station (vehicles veh).line time = []) :
    preDepartureQueue journey vehicles roster state veh station time =
      state.queue (station, (vehicles veh).line) ++
        newTapInPassengers journey roster state station (vehicles veh).line time := by
  rw [preDepartureQueue_def,
    newlyArrivedAtPlatform_eq_newTapInPassengers_of_arrivedTransfer_nil
      journey vehicles roster state htr]

@[simp, grind =] theorem mem_preDepartureQueue_iff
    (veh : ℕ) (station : Station) (time : ℝ) (p : Pass) :
    p ∈ preDepartureQueue journey vehicles roster state veh station time ↔
      p ∈ state.queue (station, (vehicles veh).line) ∨
        p ∈ arrivedTransferPassengers state station (vehicles veh).line time ∨
        p ∈ newTapInPassengers journey roster state station (vehicles veh).line time := by
  simp [preDepartureQueue, mem_newlyArrivedAtPlatform_iff]

/-- A transferring passenger whose platform arrival timestamp is strictly after departure `time`
cannot enter `preDepartureQueue` via transfers (and thus is excluded from `preDepartureQueue`
unless already in `queue` or `newTapInPassengers`). -/
theorem not_mem_preDepartureQueue_of_lt_platformArrivalTime
    {veh : ℕ} {station : Station} {time : ℝ} {p : Pass}
    (hlt : time < state.platformArrivalTime p)
    (hq : p ∉ state.queue (station, (vehicles veh).line))
    (hnew : p ∉ newTapInPassengers journey roster state station (vehicles veh).line time) :
    p ∉ preDepartureQueue journey vehicles roster state veh station time := by
  rw [mem_preDepartureQueue_iff, mem_arrivedTransferPassengers_iff]
  rintro (hp | ⟨_, hle⟩ | hp)
  · exact hq hp
  · exact absurd hle (not_le_of_gt hlt)
  · exact hnew hp

/-- When `newTapInPassengers` is `[p_in]` and `arrivedTransferPassengers` is `[p_tr]` with
`(journey p_in).tapInTime < state.platformArrivalTime p_tr`, chronological interleaving places
`p_in` ahead of `p_tr` in `newlyArrivedAtPlatform`. -/
theorem newlyArrivedAtPlatform_eq_tapIn_then_transfer_of_lt
    {veh : ℕ} {station : Station} {time : ℝ} {p_in p_tr : Pass}
    (htap : newTapInPassengers journey roster state station (vehicles veh).line time = [p_in])
    (htr : arrivedTransferPassengers state station (vehicles veh).line time = [p_tr])
    (hlt : (journey p_in).tapInTime < state.platformArrivalTime p_tr) :
    newlyArrivedAtPlatform journey vehicles roster state veh station time = [p_in, p_tr] := by
  classical
  dsimp only [newlyArrivedAtPlatform]
  simp only [htr, htap, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.map_cons,
    List.map_nil, List.cons_append, List.nil_append]
  set xs : List (Pass × ℝ) :=
    [(p_tr, state.platformArrivalTime p_tr), (p_in, (journey p_in).tapInTime)]
  set ms := xs.mergeSort (fun a b ↦ decide (a.2 ≤ b.2))
  have hperm : ms.Perm xs := List.mergeSort_perm _ _
  have hsort : List.Pairwise (fun a b : Pass × ℝ ↦ a.2 ≤ b.2) ms :=
    (List.pairwise_mergeSort
      (le := fun a b : Pass × ℝ ↦ decide (a.2 ≤ b.2))
      (fun a b c hab hbc ↦ by simp only [decide_eq_true_eq] at hab hbc ⊢; exact hab.trans hbc)
      (fun a b ↦ by simp only [Bool.or_eq_true, decide_eq_true_eq]; exact le_total _ _)
      xs).imp fun h ↦ of_decide_eq_true h
  have hlen : ms.length = 2 := by simpa [xs] using hperm.length_eq
  rcases ms with _ | ⟨a, _ | ⟨b, _ | ⟨c, tl⟩⟩⟩
  · simp at hlen
  · simp at hlen
  · have hmem_a : a ∈ xs := hperm.subset (by simp)
    have hmem_b : b ∈ xs := hperm.subset (by simp)
    have hle : a.2 ≤ b.2 := (List.pairwise_cons.mp hsort).1 b (by simp)
    have hab : [a, b].Perm xs := hperm
    simp only [xs, List.mem_cons, List.not_mem_nil, or_false] at hmem_a hmem_b
    rcases hmem_a with rfl | rfl <;> rcases hmem_b with rfl | rfl
    · have hmem : (p_in, (journey p_in).tapInTime) ∈
          [(p_tr, state.platformArrivalTime p_tr), (p_tr, state.platformArrivalTime p_tr)] :=
        hab.symm.subset (by simp [xs])
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq, or_self] at hmem
      exact absurd hmem.2 (ne_of_lt hlt)
    · exact absurd hle (not_le_of_gt hlt)
    · simp
    · have hmem : (p_tr, state.platformArrivalTime p_tr) ∈
          [(p_in, (journey p_in).tapInTime), (p_in, (journey p_in).tapInTime)] :=
        hab.symm.subset (by simp [xs])
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq, or_self] at hmem
      exact absurd hmem.2 (ne_of_gt hlt)
  · simp at hlen

/-- Passengers from `preDepartureQueue` boarding `veh` under FCFS up to remaining capacity. -/
noncomputable def boardedOnDeparture (veh : ℕ) (station : Station) (time : ℝ) : List Pass :=
  (preDepartureQueue journey vehicles roster state veh station time).take
    ((vehicles veh).capacity - (state.onboard veh).length)

theorem boardedOnDeparture_def (veh : ℕ) (station : Station) (time : ℝ) :
    boardedOnDeparture journey vehicles roster state veh station time =
      (preDepartureQueue journey vehicles roster state veh station time).take
        ((vehicles veh).capacity - (state.onboard veh).length) := by rfl

/-- Passengers from `preDepartureQueue` denied boarding on `veh` and left behind at queue head. -/
noncomputable def leftBehindOnDeparture (veh : ℕ) (station : Station) (time : ℝ) : List Pass :=
  (preDepartureQueue journey vehicles roster state veh station time).drop
    ((vehicles veh).capacity - (state.onboard veh).length)

theorem leftBehindOnDeparture_def (veh : ℕ) (station : Station) (time : ℝ) :
    leftBehindOnDeparture journey vehicles roster state veh station time =
      (preDepartureQueue journey vehicles roster state veh station time).drop
        ((vehicles veh).capacity - (state.onboard veh).length) := by rfl

/-- Exact FCFS queue conservation: `boardedOnDeparture ++ leftBehindOnDeparture` recovers
`preDepartureQueue` in arrival order. -/
@[simp, grind =]
theorem boardedOnDeparture_append_leftBehindOnDeparture (veh : ℕ) (station : Station) (time : ℝ) :
    boardedOnDeparture journey vehicles roster state veh station time ++
        leftBehindOnDeparture journey vehicles roster state veh station time =
      preDepartureQueue journey vehicles roster state veh station time := List.take_append_drop _ _

/-- Departure event transition: admits transfer passengers with `platformArrivalTime ≤ time` and
new tap-in passengers (`tapInTime ≤ time`) into `(station, (vehicles veh).line)` in chronological
arrival order, boards passengers onto `veh` in FCFS order up to capacity, keeps left-behind
passengers at the head of `queue`, and retains unarrived transfers in `pendingTransfers`. -/
noncomputable def stepDeparture (veh : ℕ) (station : Station) (time : ℝ) :
    NetworkLoading Station Line Pass := by
  classical
  let line := (vehicles veh).line
  exact {
    onboard := Function.update state.onboard veh
      (state.onboard veh ++ boardedOnDeparture journey vehicles roster state veh station time)
    queue := Function.update state.queue (station, line)
      (leftBehindOnDeparture journey vehicles roster state veh station time)
    pendingTransfers := Function.update state.pendingTransfers (station, line)
      ((state.pendingTransfers (station, line)).filter fun p ↦
        !decide (state.platformArrivalTime p ≤ time))
    remLegs := state.remLegs
    entered := fun p ↦ state.entered p ||
      decide (p ∈ newTapInPassengers journey roster state station line time)
    platformArrivalTime := state.platformArrivalTime
    tapOutTime := state.tapOutTime
  }

@[simp, grind =] theorem onboard_stepDeparture_self (veh : ℕ) (station : Station) (time : ℝ) :
    (stepDeparture journey vehicles roster state veh station time).onboard veh =
      state.onboard veh ++ boardedOnDeparture journey vehicles roster state veh station time := by
  classical simp [stepDeparture]

theorem onboard_stepDeparture_of_ne {veh v' : ℕ} (hne : v' ≠ veh) (station : Station) (time : ℝ) :
    (stepDeparture journey vehicles roster state veh station time).onboard v' =
      state.onboard v' := by classical simp [stepDeparture, hne]

@[simp, grind =] theorem queue_stepDeparture_self (veh : ℕ) (station : Station) (time : ℝ) :
    (stepDeparture journey vehicles roster state veh station time).queue
        (station, (vehicles veh).line) =
      leftBehindOnDeparture journey vehicles roster state veh station time := by
  classical simp [stepDeparture]

theorem queue_stepDeparture_of_ne (veh : ℕ) (station : Station) (time : ℝ)
    {sl : Station × Line} (hne : sl ≠ (station, (vehicles veh).line)) :
    (stepDeparture journey vehicles roster state veh station time).queue sl = state.queue sl := by
  classical simp [stepDeparture, hne]

@[simp, grind =] theorem pendingTransfers_stepDeparture_self
    (veh : ℕ) (station : Station) (time : ℝ) :
    (stepDeparture journey vehicles roster state veh station time).pendingTransfers
        (station, (vehicles veh).line) =
      (state.pendingTransfers (station, (vehicles veh).line)).filter fun p ↦
        !decide (state.platformArrivalTime p ≤ time) := by
  classical simp [stepDeparture]

theorem pendingTransfers_stepDeparture_of_ne (veh : ℕ) (station : Station) (time : ℝ)
    {sl : Station × Line} (hne : sl ≠ (station, (vehicles veh).line)) :
    (stepDeparture journey vehicles roster state veh station time).pendingTransfers sl =
      state.pendingTransfers sl := by
  classical simp [stepDeparture, hne]

@[simp, grind =] theorem remLegs_stepDeparture (veh : ℕ) (station : Station) (time : ℝ) :
    (stepDeparture journey vehicles roster state veh station time).remLegs = state.remLegs := by rfl

@[simp, grind =] theorem entered_stepDeparture_eq_true_iff
    (veh : ℕ) (station : Station) (time : ℝ) (p : Pass) :
    (stepDeparture journey vehicles roster state veh station time).entered p = true ↔
      state.entered p = true ∨
        p ∈ newTapInPassengers journey roster state station (vehicles veh).line time := by
  classical simp [stepDeparture]

@[simp, grind =] theorem entered_stepDeparture_eq_false_iff
    (veh : ℕ) (station : Station) (time : ℝ) (p : Pass) :
    (stepDeparture journey vehicles roster state veh station time).entered p = false ↔
      state.entered p = false ∧
        p ∉ newTapInPassengers journey roster state station (vehicles veh).line time := by
  classical simp [stepDeparture]

@[simp, grind =] theorem platformArrivalTime_stepDeparture
    (veh : ℕ) (station : Station) (time : ℝ) :
    (stepDeparture journey vehicles roster state veh station time).platformArrivalTime =
      state.platformArrivalTime := by rfl

@[simp, grind =] theorem tapOutTime_stepDeparture (veh : ℕ) (station : Station) (time : ℝ) :
    (stepDeparture journey vehicles roster state veh station time).tapOutTime =
      state.tapOutTime := by rfl

/-- When the existing platform queue, arrived transfers, and new tap-in arrivals at
`(station, (vehicles veh).line)` are all empty, `stepDeparture` leaves the loading unchanged. -/
theorem stepDeparture_eq_self_of_empty {veh : ℕ} {station : Station} {time : ℝ}
    (hq : state.queue (station, (vehicles veh).line) = [])
    (htr : arrivedTransferPassengers state station (vehicles veh).line time = [])
    (hnew : newTapInPassengers journey roster state station (vehicles veh).line time = []) :
    stepDeparture journey vehicles roster state veh station time = state := by
  classical
  have hpre : preDepartureQueue journey vehicles roster state veh station time = [] := by
    rw [preDepartureQueue_eq_queue_append_newTapIn_of_arrivedTransfer_nil
      journey vehicles roster state htr, hq, hnew, List.append_nil]
  have hfilt : ((state.pendingTransfers (station, (vehicles veh).line)).filter fun p ↦
      !decide (state.platformArrivalTime p ≤ time)) =
      state.pendingTransfers (station, (vehicles veh).line) := by
    refine List.filter_eq_self.mpr fun p hp ↦ ?_
    simp only [Bool.not_eq_true', decide_eq_false_iff_not]
    intro hle
    have hmem : p ∈ arrivedTransferPassengers state station (vehicles veh).line time :=
      (mem_arrivedTransferPassengers_iff ..).mpr ⟨hp, hle⟩
    rw [htr] at hmem
    cases hmem
  refine NetworkLoading.ext (funext fun v ↦ ?_) (funext fun sl ↦ ?_) (funext fun sl ↦ ?_) rfl
    (funext fun p ↦ ?_) rfl rfl
  · by_cases hv : v = veh <;> simp [stepDeparture, boardedOnDeparture, hpre, hv]
  · by_cases hsl : sl = (station, (vehicles veh).line)
    · subst hsl; simp [stepDeparture, leftBehindOnDeparture, hpre, hq]
    · simp [stepDeparture, hsl]
  · by_cases hsl : sl = (station, (vehicles veh).line)
    · subst hsl; simp [stepDeparture, hfilt]
    · simp [stepDeparture, hsl]
  · simp [stepDeparture, hnew]

/-- Processes a single `TransitEvent` by dispatching to `stepArrival` or `stepDeparture`. -/
noncomputable def stepEvent : TransitEvent Station → NetworkLoading Station Line Pass
  | .arrival veh station time => stepArrival journey state veh station time
  | .departure veh station time => stepDeparture journey vehicles roster state veh station time

@[simp, grind =] theorem stepEvent_arrival (veh : ℕ) (station : Station) (time : ℝ) :
    stepEvent journey vehicles roster state (.arrival veh station time) =
      stepArrival journey state veh station time := by rfl

@[simp, grind =] theorem stepEvent_departure (veh : ℕ) (station : Station) (time : ℝ) :
    stepEvent journey vehicles roster state (.departure veh station time) =
      stepDeparture journey vehicles roster state veh station time := by rfl

/-- Sequentially processes an ordered list of transit events via `List.foldl`. -/
noncomputable def runEvents (events : List (TransitEvent Station)) :
    NetworkLoading Station Line Pass := events.foldl (stepEvent journey vehicles roster) state

theorem runEvents_def (events : List (TransitEvent Station)) :
    runEvents journey vehicles roster state events =
      events.foldl (stepEvent journey vehicles roster) state := by rfl

@[simp, grind =] theorem runEvents_nil : runEvents journey vehicles roster state [] = state := by
  rfl

@[simp, grind =] theorem runEvents_cons (e : TransitEvent Station)
    (es : List (TransitEvent Station)) :
    runEvents journey vehicles roster state (e :: es) =
      runEvents journey vehicles roster (stepEvent journey vehicles roster state e) es := by rfl

@[simp, grind =] theorem runEvents_append (es₁ es₂ : List (TransitEvent Station)) :
    runEvents journey vehicles roster state (es₁ ++ es₂) =
      runEvents journey vehicles roster (runEvents journey vehicles roster state es₁) es₂ :=
  List.foldl_append

/-- Full-vehicle departure characterization: when `veh` enters `stepDeparture` within capacity,
`veh` departs full iff `capacity ≤ (onboard veh).length + preDepartureQueue.length`. -/
theorem length_onboard_stepDeparture_eq_capacity_iff (veh : ℕ) (station : Station) (time : ℝ)
    (hlen : (state.onboard veh).length ≤ (vehicles veh).capacity) :
    ((stepDeparture journey vehicles roster state veh station time).onboard veh).length =
        (vehicles veh).capacity ↔ (vehicles veh).capacity ≤ (state.onboard veh).length +
          (preDepartureQueue journey vehicles roster state veh station time).length := by
  rw [onboard_stepDeparture_self, List.length_append, boardedOnDeparture, List.length_take]; omega

/-- Left-behind characterization on departure: when `veh` enters `stepDeparture` within capacity,
the post-departure queue is nonempty iff `capacity < (onboard veh).length +
preDepartureQueue.length`. -/
theorem queue_stepDeparture_ne_nil_iff (veh : ℕ) (station : Station) (time : ℝ)
    (hlen : (state.onboard veh).length ≤ (vehicles veh).capacity) :
    (stepDeparture journey vehicles roster state veh station time).queue
        (station, (vehicles veh).line) ≠ [] ↔ (vehicles veh).capacity < (state.onboard veh).length +
          (preDepartureQueue journey vehicles roster state veh station time).length := by
  rw [queue_stepDeparture_self, leftBehindOnDeparture, ne_eq, List.drop_eq_nil_iff]; omega

end StepDynamics

/-! ### 3. Service-disruption transformations, system travel time, and capacity invariants -/

/-- Disruption passenger-offloading transformation at incident onset `T_s`: passengers aboard
vehicles in `blockedVehs` are offloaded at timestamp `T_s`, reassigned to `altLegs`, and appended
to the corresponding boarding queues (or complete tap-out at `T_s + egressTime` if `altLegs` is
empty). -/
noncomputable def offloadBlockedVehicles (journey : Pass → PassengerJourney Station Line)
    (blockedVehs : List ℕ) (altLegs : Pass → List (RideLeg Station Line)) (T_s : ℝ)
    (state : NetworkLoading Station Line Pass) : NetworkLoading Station Line Pass := by
  classical
  let offloaded := blockedVehs.flatMap state.onboard
  exact {
    onboard := fun veh ↦ if veh ∈ blockedVehs then [] else state.onboard veh
    queue := fun sl ↦ state.queue sl ++ offloaded.filter fun p ↦
      match altLegs p with
      | leg :: _ => decide (leg.boardStation = sl.1 ∧ leg.line = sl.2) | [] => false
    pendingTransfers := state.pendingTransfers
    remLegs := fun p ↦ if p ∈ offloaded then altLegs p else state.remLegs p
    entered := fun p ↦ state.entered p || decide (p ∈ offloaded)
    platformArrivalTime := fun p ↦ if p ∈ offloaded then T_s else state.platformArrivalTime p
    tapOutTime := fun p ↦
      if p ∈ offloaded ∧ (altLegs p).isEmpty then T_s + (journey p).egressTime
      else state.tapOutTime p
  }

@[simp, grind =] theorem pendingTransfers_offloadBlockedVehicles
    (journey : Pass → PassengerJourney Station Line) (blockedVehs : List ℕ)
    (altLegs : Pass → List (RideLeg Station Line)) (T_s : ℝ)
    (state : NetworkLoading Station Line Pass) :
    (offloadBlockedVehicles journey blockedVehs altLegs T_s state).pendingTransfers =
      state.pendingTransfers := by rfl

/-- Disruption supply-side schedule augmentation: merges newly dispatched shuttle-bus events into
`baseEvents` sorted chronologically by occurrence timestamp. -/
noncomputable def appendShuttleEvents
    (baseEvents shuttleEvents : List (TransitEvent Station)) : List (TransitEvent Station) := by
  classical exact (baseEvents ++ shuttleEvents).mergeSort fun e₁ e₂ ↦ decide (e₁.time ≤ e₂.time)

/-- Total system travel time `Z(f) = ∑ p, (tapOutTime p - tapInTime p)` across all passengers. -/
noncomputable def systemTravelTime [Fintype Pass] (journey : Pass → PassengerJourney Station Line)
    (state : NetworkLoading Station Line Pass) : ℝ :=
  ∑ p : Pass, (state.tapOutTime p - (journey p).tapInTime)

theorem systemTravelTime_def [Fintype Pass] (journey : Pass → PassengerJourney Station Line)
    (state : NetworkLoading Station Line Pass) :
    systemTravelTime journey state =
      ∑ p : Pass, (state.tapOutTime p - (journey p).tapInTime) := by rfl

@[simp, grind =] theorem systemTravelTime_initialLoading [Fintype Pass]
    (journey : Pass → PassengerJourney Station Line) :
    systemTravelTime journey (initialLoading journey) = 0 := by simp [systemTravelTime]

/-- Vehicle capacity invariant: on every vehicle `veh`, `(state.onboard veh).length ≤ capacity`. -/
def RespectsVehicleCapacity (vehicles : ℕ → TransitVehicle Line)
    (state : NetworkLoading Station Line Pass) : Prop :=
  ∀ veh : ℕ, (state.onboard veh).length ≤ (vehicles veh).capacity

theorem respectsVehicleCapacity_def (vehicles : ℕ → TransitVehicle Line)
    (state : NetworkLoading Station Line Pass) :
    RespectsVehicleCapacity vehicles state =
      ∀ veh : ℕ, (state.onboard veh).length ≤ (vehicles veh).capacity := by rfl

@[simp, grind =] theorem respectsVehicleCapacity_iff (vehicles : ℕ → TransitVehicle Line)
    (state : NetworkLoading Station Line Pass) :
    RespectsVehicleCapacity vehicles state ↔
      ∀ veh : ℕ, (state.onboard veh).length ≤ (vehicles veh).capacity := by rfl

/-- The initial network loading satisfies `RespectsVehicleCapacity`. -/
theorem respectsVehicleCapacity_initialLoading (journey : Pass → PassengerJourney Station Line)
    (vehicles : ℕ → TransitVehicle Line) :
    RespectsVehicleCapacity vehicles (initialLoading journey) := fun _ ↦ Nat.zero_le _

section CapacityPreservation

variable {vehicles : ℕ → TransitVehicle Line} {state : NetworkLoading Station Line Pass}

/-- `stepArrival` preserves `RespectsVehicleCapacity`. -/
theorem RespectsVehicleCapacity.stepArrival (hcap : RespectsVehicleCapacity vehicles state)
    (journey : Pass → PassengerJourney Station Line) (veh : ℕ) (station : Station) (time : ℝ) :
    RespectsVehicleCapacity vehicles
      (arxiv_2201_01437.stepArrival journey state veh station time) := by
  classical
  intro v
  by_cases hv : v = veh
  · subst hv
    simp only [arxiv_2201_01437.stepArrival, Function.update_self]
    exact List.length_filter_le _ _ |>.trans (hcap v)
  · simp only [arxiv_2201_01437.stepArrival, Function.update_of_ne hv]; exact hcap v

/-- `stepDeparture` preserves `RespectsVehicleCapacity`. -/
theorem RespectsVehicleCapacity.stepDeparture (hcap : RespectsVehicleCapacity vehicles state)
    (journey : Pass → PassengerJourney Station Line) (roster : List Pass)
    (veh : ℕ) (station : Station) (time : ℝ) :
    RespectsVehicleCapacity vehicles
      (arxiv_2201_01437.stepDeparture journey vehicles roster state veh station time) := by
  intro v
  by_cases hv : v = veh
  · subst hv
    rw [onboard_stepDeparture_self, List.length_append, boardedOnDeparture, List.length_take]
    have hv_le := hcap v; omega
  · rw [onboard_stepDeparture_of_ne _ _ _ _ hv]; exact hcap v

/-- Every single-event transition `stepEvent` preserves `RespectsVehicleCapacity`. -/
theorem RespectsVehicleCapacity.stepEvent (hcap : RespectsVehicleCapacity vehicles state)
    (journey : Pass → PassengerJourney Station Line) (roster : List Pass)
    (e : TransitEvent Station) :
    RespectsVehicleCapacity vehicles
      (arxiv_2201_01437.stepEvent journey vehicles roster state e) := by
  cases e with
  | arrival veh station time => exact hcap.stepArrival journey veh station time
  | departure veh station time => exact hcap.stepDeparture journey roster veh station time

/-- Sequential execution `runEvents` preserves `RespectsVehicleCapacity` across any event list. -/
theorem RespectsVehicleCapacity.runEvents (hcap : RespectsVehicleCapacity vehicles state)
    (journey : Pass → PassengerJourney Station Line) (roster : List Pass)
    (events : List (TransitEvent Station)) :
    RespectsVehicleCapacity vehicles
      (arxiv_2201_01437.runEvents journey vehicles roster state events) := by
  induction events generalizing state with
  | nil => exact hcap
  | cons e es ih => exact ih (hcap.stepEvent journey roster e)

/-- `offloadBlockedVehicles` preserves `RespectsVehicleCapacity`. -/
theorem RespectsVehicleCapacity.offloadBlockedVehicles
    (hcap : RespectsVehicleCapacity vehicles state)
    (journey : Pass → PassengerJourney Station Line) (blockedVehs : List ℕ)
    (altLegs : Pass → List (RideLeg Station Line)) (T_s : ℝ) :
    RespectsVehicleCapacity vehicles
      (arxiv_2201_01437.offloadBlockedVehicles journey blockedVehs altLegs T_s state) := by
  classical
  intro veh
  simp only [arxiv_2201_01437.offloadBlockedVehicles]
  split_ifs; exacts [Nat.zero_le _, hcap veh]

/-- Running an augmented shuttle-bus schedule preserves `RespectsVehicleCapacity`. -/
theorem RespectsVehicleCapacity.runEvents_appendShuttleEvents
    (hcap : RespectsVehicleCapacity vehicles state)
    (journey : Pass → PassengerJourney Station Line) (roster : List Pass)
    (baseEvents shuttleEvents : List (TransitEvent Station)) :
    RespectsVehicleCapacity vehicles (arxiv_2201_01437.runEvents journey vehicles roster state
      (appendShuttleEvents baseEvents shuttleEvents)) :=
  hcap.runEvents journey roster (appendShuttleEvents baseEvents shuttleEvents)

end CapacityPreservation

/-- Every blocked vehicle `veh ∈ blockedVehs` is empty after `offloadBlockedVehicles`. -/
theorem onboard_offloadBlockedVehicles_of_mem (journey : Pass → PassengerJourney Station Line)
    {blockedVehs : List ℕ} (altLegs : Pass → List (RideLeg Station Line)) (T_s : ℝ)
    (state : NetworkLoading Station Line Pass) {veh : ℕ} (hmem : veh ∈ blockedVehs) :
    (offloadBlockedVehicles journey blockedVehs altLegs T_s state).onboard veh = [] := by
  classical
  change (if veh ∈ blockedVehs then [] else state.onboard veh) = []
  simp [hmem]

/-- Every offloaded passenger reassigned to `leg :: rest` joins `(leg.boardStation, leg.line)`. -/
theorem mem_queue_offloadBlockedVehicles_of_onboard
    (journey : Pass → PassengerJourney Station Line) {blockedVehs : List ℕ}
    {altLegs : Pass → List (RideLeg Station Line)} (T_s : ℝ)
    (state : NetworkLoading Station Line Pass) {veh : ℕ} (hveh : veh ∈ blockedVehs)
    {p : Pass} (hp : p ∈ state.onboard veh) {leg : RideLeg Station Line}
    {rest : List (RideLeg Station Line)} (halt : altLegs p = leg :: rest) :
    p ∈ (offloadBlockedVehicles journey blockedVehs altLegs T_s state).queue
      (leg.boardStation, leg.line) := by
  classical
  simp only [offloadBlockedVehicles, List.mem_append, List.mem_filter, List.mem_flatMap]
  exact Or.inr ⟨⟨veh, hveh, hp⟩, by simp [halt]⟩

/-- Every passenger offloaded from a blocked vehicle at incident onset `T_s` has their
`platformArrivalTime` updated to `T_s`. -/
theorem platformArrivalTime_offloadBlockedVehicles_of_onboard
    (journey : Pass → PassengerJourney Station Line) {blockedVehs : List ℕ}
    (altLegs : Pass → List (RideLeg Station Line)) (T_s : ℝ)
    (state : NetworkLoading Station Line Pass) {veh : ℕ} (hveh : veh ∈ blockedVehs)
    {p : Pass} (hp : p ∈ state.onboard veh) :
    (offloadBlockedVehicles journey blockedVehs altLegs T_s state).platformArrivalTime p = T_s := by
  classical
  have hmem : p ∈ blockedVehs.flatMap state.onboard := List.mem_flatMap.mpr ⟨veh, hveh, hp⟩
  change (if p ∈ blockedVehs.flatMap state.onboard then T_s else state.platformArrivalTime p) = T_s
  simp [hmem]

@[simp, grind =] theorem mem_appendShuttleEvents_iff
    (baseEvents shuttleEvents : List (TransitEvent Station)) (e : TransitEvent Station) :
    e ∈ appendShuttleEvents baseEvents shuttleEvents ↔ e ∈ baseEvents ∨ e ∈ shuttleEvents := by
  classical rw [appendShuttleEvents, List.mem_mergeSort, List.mem_append]

@[simp, grind =] theorem length_appendShuttleEvents
    (baseEvents shuttleEvents : List (TransitEvent Station)) :
    (appendShuttleEvents baseEvents shuttleEvents).length =
      baseEvents.length + shuttleEvents.length := by
  classical rw [appendShuttleEvents, List.length_mergeSort, List.length_append]

/-- `appendShuttleEvents` produces a chronologically ordered event list. -/
theorem pairwise_time_le_appendShuttleEvents
    (baseEvents shuttleEvents : List (TransitEvent Station)) :
    List.Pairwise (fun e₁ e₂ ↦ e₁.time ≤ e₂.time)
      (appendShuttleEvents baseEvents shuttleEvents) := by
  classical exact (List.pairwise_mergeSort
    (le := fun e₁ e₂ : TransitEvent Station ↦ decide (e₁.time ≤ e₂.time))
    (fun a b c hab hbc ↦ by simp only [decide_eq_true_eq] at hab hbc ⊢; exact hab.trans hbc)
    (fun a b ↦ by simp only [Bool.or_eq_true, decide_eq_true_eq]; exact le_total a.time b.time)
    (baseEvents ++ shuttleEvents)).imp fun h ↦ of_decide_eq_true h

end EventSimulator

end Papers.arxiv_2201_01437
