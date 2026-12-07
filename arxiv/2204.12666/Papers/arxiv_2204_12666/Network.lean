module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaotong Guo, Baichuan Mo, Haris N.
   Koutsopoulos, Shenhao Wang, Jinhua Zhao, "Transit Frequency Setting Problem with Demand
   Uncertainty", arXiv:2204.12666 (v2), https://arxiv.org/abs/2204.12666. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Single-Line Transit Network and Feasible Schedule Set

Core network, passenger flow, stop-ordering, boarding-window, and feasible dispatch schedule
structures for the Transit Frequency Setting Problem (`arXiv:2204.12666v2`, Section 3.1).

## Main declarations

- `Papers.«arxiv-2204.12666».PassengerFlow`: origin-destination-period tuple `(o, d, t)`.
- `Papers.«arxiv-2204.12666».TransitLine`: single-line transit network parameters (stops, patterns,
  vehicle types, capacities, operating costs, wait times, travel times, and boarding windows).
- `Papers.«arxiv-2204.12666».TransitLine.patternsServing`, `TransitLine.stopsBefore`,
  `TransitLine.stopsAfter`, `TransitLine.eligibleDepartures`, `TransitLine.eligibleFlows`:
  pattern-stop incidence sets `\mathcal{P}^{o,d}`, `\mathcal{S}_p^{\mathrm{before}}(s)`,
  `\mathcal{S}_p^{\mathrm{after}}(s)`, and boarding time windows.
- `Papers.«arxiv-2204.12666».TransitLine.IsFeasibleSchedule`: feasible dispatch schedule set
  `\mathcal{X}_B` (`eq:feasible_x`) incorporating binary dispatch, budget,
  single-vehicle-per-period, and pattern-sparsity constraints (`eq:sparsity`).
- `Papers.«arxiv-2204.12666».TransitLine.isFeasibleSchedule_iff_activePatterns_card_le`: exact
  combinatorial characterization eliminating the auxiliary binary pattern variables `y_p`.

## Source correspondence

Corresponds to Section 3.1 (`\label{eq:sparsity}`, `\label{eq:feasible_x}`) of
`main.tex` (`arXiv:2204.12666v2`).
-/

@[expose] public section

namespace Papers.arxiv_2204_12666

/-! ### Passenger flows -/

/-- A passenger flow `(o, d, t)` with origin stop `o`, destination stop `d`, and arrival time
period `t`. -/
@[ext]
structure PassengerFlow (numStops horizon : ℕ) where
  /-- Origin boarding stop `o ∈ 𝒮`. -/
  origin : Fin numStops
  /-- Destination alighting stop `d ∈ 𝒮`. -/
  dest : Fin numStops
  /-- Arrival time period `t ∈ {1, ..., T}` (0-indexed in `Fin horizon`). -/
  period : Fin horizon
  deriving DecidableEq

/-- Equivalence between `PassengerFlow numStops horizon` and
`Fin numStops × Fin numStops × Fin horizon`. -/
def passengerFlowEquiv (numStops horizon : ℕ) :
    PassengerFlow numStops horizon ≃ Fin numStops × Fin numStops × Fin horizon where
  toFun f := (f.origin, f.dest, f.period)
  invFun x := ⟨x.1, x.2.1, x.2.2⟩
  left_inv f := by ext <;> rfl
  right_inv x := by rcases x with ⟨o, d, t⟩; rfl

@[simp]
lemma passengerFlowEquiv_apply {numStops horizon : ℕ} (f : PassengerFlow numStops horizon) :
    passengerFlowEquiv numStops horizon f = (f.origin, f.dest, f.period) := rfl

@[simp]
lemma passengerFlowEquiv_symm_apply {numStops horizon : ℕ}
    (x : Fin numStops × Fin numStops × Fin horizon) :
    (passengerFlowEquiv numStops horizon).symm x = ⟨x.1, x.2.1, x.2.2⟩ := rfl

/-- `Fintype` instance for `PassengerFlow numStops horizon`. -/
instance instFintypePassengerFlow (numStops horizon : ℕ) :
    Fintype (PassengerFlow numStops horizon) :=
  Fintype.ofEquiv _ (passengerFlowEquiv numStops horizon).symm

/-! ### Single-line transit network -/

/-- Single-line urban transit network and operating parameters (`arXiv:2204.12666v2`,
Sections 3.1--3.2). -/
@[ext]
structure TransitLine where
  /-- Number of ordered stops `N` along the transit line. -/
  numStops : ℕ
  /-- Number of discretized planning periods `T`. -/
  horizon : ℕ
  /-- Type indexing candidate service patterns `p ∈ 𝒫`. -/
  Pattern : Type
  /-- Type indexing candidate vehicle types `v ∈ 𝒱`. -/
  Vehicle : Type
  /-- Finiteness of the service-pattern type `Pattern`. -/
  [fintypePattern : Fintype Pattern]
  /-- Decidable equality on service patterns `Pattern`. -/
  [decidableEqPattern : DecidableEq Pattern]
  /-- Finiteness of the vehicle-type index `Vehicle`. -/
  [fintypeVehicle : Fintype Vehicle]
  /-- Decidable equality on vehicle types `Vehicle`. -/
  [decidableEqVehicle : DecidableEq Vehicle]
  /-- Subset of stops `𝒮_p ⊆ 𝒮` served by pattern `p`. -/
  patternStops : Pattern → Finset (Fin numStops)
  /-- Seated capacity `C_v` for vehicle type `v`. -/
  seatedCap : Vehicle → ℝ
  /-- Maximum vehicle capacity `\bar{C}_v` for vehicle type `v`. -/
  maxCap : Vehicle → ℝ
  /-- Operating cost `c^{p, v}` for dispatching vehicle type `v` on pattern `p`. -/
  operatingCost : Pattern → Vehicle → ℝ
  /-- Waiting time `w_{t, τ}^{o, d, p, v}` for flow `(o, d, t)` boarding `(p, v)` at `τ`. -/
  waitTime : Fin horizon → Fin horizon → Fin numStops → Fin numStops → Pattern → Vehicle → ℝ
  /-- In-vehicle travel time `φ^{o, d, p}` from `o` to `d` on pattern `p`. -/
  inVehicleTime : Fin numStops → Fin numStops → Pattern → ℝ
  /-- Segment running time `φ^{p, s}` after passing stop `s` on pattern `p`. -/
  segmentTime : Pattern → Fin numStops → ℝ
  /-- Earliest 1-indexed departure period `τ_t^{o, d, p} ∈ {1, ..., T + 1}` boardable by
  passengers arriving in period `t`. -/
  earliestDep : Fin numStops → Fin numStops → Pattern → Fin horizon → ℕ
  /-- Latest 1-indexed arrival period `T_{τ, p}^{o, d} ∈ {0, ..., T}` able to board a
  departure at period `τ`. -/
  latestArr : Fin horizon → Pattern → Fin numStops → Fin numStops → ℕ

namespace TransitLine

instance (net : TransitLine) : Fintype net.Pattern := net.fintypePattern
instance (net : TransitLine) : DecidableEq net.Pattern := net.decidableEqPattern
instance (net : TransitLine) : Fintype net.Vehicle := net.fintypeVehicle
instance (net : TransitLine) : DecidableEq net.Vehicle := net.decidableEqVehicle

/-- Nonnegativity and capacity-ordering conditions for a transit line's physical parameters. -/
def IsPhysical (net : TransitLine) : Prop :=
  (∀ v, 0 ≤ net.seatedCap v ∧ net.seatedCap v ≤ net.maxCap v) ∧
  (∀ p v, 0 ≤ net.operatingCost p v) ∧
  (∀ t τ o d p v, 0 ≤ net.waitTime t τ o d p v) ∧
  (∀ o d p, 0 ≤ net.inVehicleTime o d p) ∧
  (∀ p s, 0 ≤ net.segmentTime p s)

lemma isPhysical_def (net : TransitLine) :
    net.IsPhysical =
      ((∀ v, 0 ≤ net.seatedCap v ∧ net.seatedCap v ≤ net.maxCap v) ∧
       (∀ p v, 0 ≤ net.operatingCost p v) ∧
       (∀ t τ o d p v, 0 ≤ net.waitTime t τ o d p v) ∧
       (∀ o d p, 0 ≤ net.inVehicleTime o d p) ∧
       (∀ p s, 0 ≤ net.segmentTime p s)) := rfl

@[simp, grind =]
lemma isPhysical_iff (net : TransitLine) :
    net.IsPhysical ↔
      (∀ v, 0 ≤ net.seatedCap v ∧ net.seatedCap v ≤ net.maxCap v) ∧
      (∀ p v, 0 ≤ net.operatingCost p v) ∧
      (∀ t τ o d p v, 0 ≤ net.waitTime t τ o d p v) ∧
      (∀ o d p, 0 ≤ net.inVehicleTime o d p) ∧
      (∀ p s, 0 ≤ net.segmentTime p s) := Iff.rfl

/-- Set of service patterns `\mathcal{P}^{o, d} ⊆ \mathcal{P}` serving both stops `o` and `d`. -/
def patternsServing (net : TransitLine) (o d : Fin net.numStops) : Finset net.Pattern :=
  Finset.univ.filter fun p ↦ o ∈ net.patternStops p ∧ d ∈ net.patternStops p

lemma patternsServing_def (net : TransitLine) (o d : Fin net.numStops) :
    net.patternsServing o d =
      Finset.univ.filter fun p ↦ o ∈ net.patternStops p ∧ d ∈ net.patternStops p := rfl

@[simp, grind =]
lemma mem_patternsServing_iff {net : TransitLine} {o d : Fin net.numStops} {p : net.Pattern} :
    p ∈ net.patternsServing o d ↔ o ∈ net.patternStops p ∧ d ∈ net.patternStops p := by
  simp [patternsServing_def]

/-- Subset `\mathcal{S}_p^{\mathrm{before}}(s)` of stops in `\mathcal{S}_p` before (and
including) stop `s`. -/
def stopsBefore (net : TransitLine) (p : net.Pattern) (s : Fin net.numStops) :
    Finset (Fin net.numStops) :=
  (net.patternStops p).filter (· ≤ s)

lemma stopsBefore_def (net : TransitLine) (p : net.Pattern) (s : Fin net.numStops) :
    net.stopsBefore p s = (net.patternStops p).filter (· ≤ s) := rfl

@[simp, grind =]
lemma mem_stopsBefore_iff {net : TransitLine} {p : net.Pattern} {s o : Fin net.numStops} :
    o ∈ net.stopsBefore p s ↔ o ∈ net.patternStops p ∧ o ≤ s := by
  simp [stopsBefore_def]

/-- Subset `\mathcal{S}_p^{\mathrm{after}}(s)` of stops in `\mathcal{S}_p` strictly after `s`. -/
def stopsAfter (net : TransitLine) (p : net.Pattern) (s : Fin net.numStops) :
    Finset (Fin net.numStops) :=
  (net.patternStops p).filter (s < ·)

lemma stopsAfter_def (net : TransitLine) (p : net.Pattern) (s : Fin net.numStops) :
    net.stopsAfter p s = (net.patternStops p).filter (s < ·) := rfl

@[simp, grind =]
lemma mem_stopsAfter_iff {net : TransitLine} {p : net.Pattern} {s d : Fin net.numStops} :
    d ∈ net.stopsAfter p s ↔ d ∈ net.patternStops p ∧ s < d := by
  simp [stopsAfter_def]

/-- Any origin `o ∈ \mathcal{S}_p^{\mathrm{before}}(s)` and destination
`d ∈ \mathcal{S}_p^{\mathrm{after}}(s)` satisfy `o < d` and `p ∈ \mathcal{P}^{o, d}`. -/
lemma lt_and_mem_patternsServing_of_stopsBefore_after {net : TransitLine} {p : net.Pattern}
    {s o d : Fin net.numStops} (ho : o ∈ net.stopsBefore p s) (hd : d ∈ net.stopsAfter p s) :
    o < d ∧ p ∈ net.patternsServing o d := by
  rw [mem_stopsBefore_iff] at ho
  rw [mem_stopsAfter_iff] at hd
  exact ⟨lt_of_le_of_lt ho.2 hd.2, mem_patternsServing_iff.mpr ⟨ho.1, hd.1⟩⟩

/-- Set of departure periods `τ ∈ {1, ..., T}` at or after `τ_t^{o, d, p}`. -/
def eligibleDepartures (net : TransitLine) (o d : Fin net.numStops) (p : net.Pattern)
    (t : Fin net.horizon) : Finset (Fin net.horizon) :=
  Finset.univ.filter fun τ ↦ net.earliestDep o d p t ≤ τ.val + 1

lemma eligibleDepartures_def (net : TransitLine) (o d : Fin net.numStops) (p : net.Pattern)
    (t : Fin net.horizon) :
    net.eligibleDepartures o d p t =
      Finset.univ.filter fun τ ↦ net.earliestDep o d p t ≤ τ.val + 1 := rfl

@[simp, grind =]
lemma mem_eligibleDepartures_iff {net : TransitLine} {o d : Fin net.numStops}
    {p : net.Pattern} {t τ : Fin net.horizon} :
    τ ∈ net.eligibleDepartures o d p t ↔ net.earliestDep o d p t ≤ τ.val + 1 := by
  simp [eligibleDepartures_def]

/-- Subset of passenger flows `f ∈ F` contributing to the load of `(p, v)` after stop `s` at
departure period `τ` (`eq:load_function`). -/
def eligibleFlows (net : TransitLine) (F : Finset (PassengerFlow net.numStops net.horizon))
    (p : net.Pattern) (s : Fin net.numStops) (τ : Fin net.horizon) :
    Finset (PassengerFlow net.numStops net.horizon) :=
  F.filter fun f ↦
    f.origin ∈ net.stopsBefore p s ∧
    f.dest ∈ net.stopsAfter p s ∧
    f.period.val + 1 ≤ net.latestArr τ p f.origin f.dest

lemma eligibleFlows_def (net : TransitLine)
    (F : Finset (PassengerFlow net.numStops net.horizon))
    (p : net.Pattern) (s : Fin net.numStops) (τ : Fin net.horizon) :
    net.eligibleFlows F p s τ =
      F.filter fun f ↦
        f.origin ∈ net.stopsBefore p s ∧
        f.dest ∈ net.stopsAfter p s ∧
        f.period.val + 1 ≤ net.latestArr τ p f.origin f.dest := rfl

@[simp, grind =]
lemma mem_eligibleFlows_iff {net : TransitLine}
    {F : Finset (PassengerFlow net.numStops net.horizon)}
    {p : net.Pattern} {s : Fin net.numStops} {τ : Fin net.horizon}
    {f : PassengerFlow net.numStops net.horizon} :
    f ∈ net.eligibleFlows F p s τ ↔
      f ∈ F ∧ f.origin ∈ net.stopsBefore p s ∧ f.dest ∈ net.stopsAfter p s ∧
      f.period.val + 1 ≤ net.latestArr τ p f.origin f.dest := by
  simp [eligibleFlows_def]

/-! ### Feasible dispatch schedules `𝒳_B` -/

/-- A dispatch schedule `x : Fin net.horizon → net.Pattern → net.Vehicle → ℝ` belongs to the
feasible schedule set `\mathcal{X}_B` (`eq:feasible_x`) with budget `budget` and maximum active
pattern count `maxPatterns` iff `x` is binary, satisfies the total budget and single-vehicle
constraints, and admits a binary pattern-activation vector `y` satisfying the sparsity constraints
(`eq:sparsity`). -/
def IsFeasibleSchedule (net : TransitLine) (budget : ℝ) (maxPatterns : ℕ)
    (x : Fin net.horizon → net.Pattern → net.Vehicle → ℝ) : Prop :=
  (∀ τ p v, x τ p v = 0 ∨ x τ p v = 1) ∧
  (∑ p, ∑ v, ∑ τ, net.operatingCost p v * x τ p v ≤ budget) ∧
  (∀ τ p, ∑ v, x τ p v ≤ 1) ∧
  ∃ y : net.Pattern → ℝ,
    (∀ p, y p = 0 ∨ y p = 1) ∧
    (∀ τ p v, x τ p v ≤ y p) ∧
    ∑ p, y p ≤ (maxPatterns : ℝ)

lemma isFeasibleSchedule_def (net : TransitLine) (budget : ℝ) (maxPatterns : ℕ)
    (x : Fin net.horizon → net.Pattern → net.Vehicle → ℝ) :
    net.IsFeasibleSchedule budget maxPatterns x =
      ((∀ τ p v, x τ p v = 0 ∨ x τ p v = 1) ∧
       (∑ p, ∑ v, ∑ τ, net.operatingCost p v * x τ p v ≤ budget) ∧
       (∀ τ p, ∑ v, x τ p v ≤ 1) ∧
       ∃ y : net.Pattern → ℝ,
         (∀ p, y p = 0 ∨ y p = 1) ∧
         (∀ τ p v, x τ p v ≤ y p) ∧
         ∑ p, y p ≤ (maxPatterns : ℝ)) := rfl

/-- Every entry of a feasible dispatch schedule `x ∈ \mathcal{X}_B` is nonnegative. -/
lemma isFeasibleSchedule_nonneg {net : TransitLine} {budget : ℝ} {maxPatterns : ℕ}
    {x : Fin net.horizon → net.Pattern → net.Vehicle → ℝ}
    (hx : net.IsFeasibleSchedule budget maxPatterns x) (τ : Fin net.horizon) (p : net.Pattern)
    (v : net.Vehicle) : 0 ≤ x τ p v := by
  rcases hx.1 τ p v with h | h <;> linarith

/-- Every entry of a feasible dispatch schedule `x ∈ \mathcal{X}_B` is at most `1`. -/
lemma isFeasibleSchedule_le_one {net : TransitLine} {budget : ℝ} {maxPatterns : ℕ}
    {x : Fin net.horizon → net.Pattern → net.Vehicle → ℝ}
    (hx : net.IsFeasibleSchedule budget maxPatterns x) (τ : Fin net.horizon) (p : net.Pattern)
    (v : net.Vehicle) : x τ p v ≤ 1 := by
  rcases hx.1 τ p v with h | h <;> linarith

/-- Whenever `0 ≤ budget`, the all-zero schedule belongs to `\mathcal{X}_B`. -/
theorem zero_isFeasibleSchedule (net : TransitLine) {budget : ℝ} (hB : 0 ≤ budget)
    (maxPatterns : ℕ) :
    net.IsFeasibleSchedule budget maxPatterns 0 := by
  refine ⟨fun _ _ _ ↦ Or.inl rfl, ?_, fun _ _ ↦ by simp, 0, fun _ ↦ Or.inl rfl,
    fun _ _ _ ↦ le_rfl, ?_⟩
  · simpa using hB
  · simp

/-- Exact elimination of the auxiliary pattern-selection variables `y_p` in `eq:sparsity`:
a schedule `x` lies in `\mathcal{X}_B` if and only if it is binary, respects `budget` and
single-vehicle dispatch, and activates at most `maxPatterns` distinct patterns. -/
theorem isFeasibleSchedule_iff_activePatterns_card_le (net : TransitLine) (budget : ℝ)
    (maxPatterns : ℕ) (x : Fin net.horizon → net.Pattern → net.Vehicle → ℝ) :
    net.IsFeasibleSchedule budget maxPatterns x ↔
      (∀ τ p v, x τ p v = 0 ∨ x τ p v = 1) ∧
      (∑ p, ∑ v, ∑ τ, net.operatingCost p v * x τ p v ≤ budget) ∧
      (∀ τ p, ∑ v, x τ p v ≤ 1) ∧
      (Finset.univ.filter fun p ↦ ∃ τ v, x τ p v = 1).card ≤ maxPatterns := by
  classical
  rw [isFeasibleSchedule_def]
  refine and_congr_right fun hbin ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  let active : Finset net.Pattern := Finset.univ.filter fun p ↦ ∃ τ v, x τ p v = 1
  constructor
  · rintro ⟨y, hybin, hxy, hsum⟩
    have hcard_le : (active.card : ℝ) ≤ ∑ p : net.Pattern, y p := by
      calc (active.card : ℝ)
          = ∑ _p ∈ active, (1 : ℝ) := by simp
        _ ≤ ∑ p ∈ active, y p := by
            refine Finset.sum_le_sum fun p hp ↦ ?_
            obtain ⟨τ, v, hτpv⟩ := (Finset.mem_filter.mp hp).2
            have h1 : (1 : ℝ) ≤ y p := hτpv ▸ hxy τ p v
            exact h1
        _ ≤ ∑ p : net.Pattern, y p :=
            Finset.sum_le_univ_sum_of_nonneg fun p ↦ by
              rcases hybin p with h | h <;> linarith
    exact Nat.cast_le.mp (hcard_le.trans hsum)
  · intro hcard
    let y : net.Pattern → ℝ := fun p ↦ if p ∈ active then 1 else 0
    refine ⟨y, fun p ↦ ?_, fun τ p v ↦ ?_, ?_⟩
    · by_cases hp : p ∈ active <;> simp [y, hp]
    · rcases hbin τ p v with h0 | h1
      · rw [h0]
        by_cases hp : p ∈ active <;> simp [y, hp]
      · have hp : p ∈ active := Finset.mem_filter.mpr ⟨Finset.mem_univ p, τ, v, h1⟩
        simp [y, hp, h1]
    · calc ∑ p : net.Pattern, y p
          = ∑ p : net.Pattern, if p ∈ active then (1 : ℝ) else 0 := rfl
        _ = (active.card : ℝ) := by simp [Finset.sum_ite_mem]
        _ ≤ (maxPatterns : ℝ) := Nat.cast_le.mpr hcard

end TransitLine

end Papers.arxiv_2204_12666
