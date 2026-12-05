module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zheng Cao, Benjamin Lu Davis, Wanchaloem
   Wunkaew, Xinyu Chang, "Elevator Optimization: Application of Spatial Process and Gibbs Random
   Field Approaches for Dumbwaiter Modeling and Multi-Dumbwaiter Systems", arXiv:2209.12401,
   https://arxiv.org/abs/2209.12401v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Order.WithBot
public import PaperLib.Probability.MarkovProcess.IntertwiningDuality

/-!
# Shared Definitions for Dumbwaiter and Gibbs Elevator Optimization Models

Shared structures, predicates, and transition kernels for Cao, Davis, Wunkaew, and Chang
(`arXiv:2209.12401`, `main.tex`).
-/

public section

namespace Papers.arxiv_2209_12401

open Finset

/-! ### Section 2: Multiple-User Positive-Sum Systems -/

/-- A finite collection of users with utility profile `u : ι → ℝ` forms a positive-sum system
when aggregate utility across all users is strictly positive (`main.tex:93-96`). -/
def IsPositiveSumSystem {ι : Type*} (users : Finset ι) (u : ι → ℝ) : Prop :=
  0 < ∑ i ∈ users, u i

@[simp]
theorem isPositiveSumSystem_iff {ι : Type*} (users : Finset ι) (u : ι → ℝ) :
    IsPositiveSumSystem users u ↔ 0 < ∑ i ∈ users, u i :=
  Iff.rfl

/-- A multiple-user positive-sum system is a positive-sum system in which at least one user
incurs a strictly negative utility cost (`main.tex:94-96`). -/
def IsMultipleUserPositiveSumSystem {ι : Type*} (users : Finset ι) (u : ι → ℝ) : Prop :=
  IsPositiveSumSystem users u ∧ ∃ i ∈ users, u i < 0

@[simp]
theorem isMultipleUserPositiveSumSystem_iff {ι : Type*} (users : Finset ι) (u : ι → ℝ) :
    IsMultipleUserPositiveSumSystem users u ↔
      (0 < ∑ i ∈ users, u i) ∧ ∃ i ∈ users, u i < 0 :=
  Iff.rfl

/-! ### Sections 3–4 & 5.5: Dumbwaiter System and Sweep Definitions -/

/-- A passenger elevator call from `origin` to a distinct `destination` floor (`main.tex:110`). -/
@[ext]
structure ElevatorCall (Floor : Type*) where
  /-- Floor where the passenger calls the elevator. -/
  origin : Floor
  /-- Destination floor requested by the passenger. -/
  destination : Floor
  /-- Assumption 2: passengers do not ride the elevator to the floor they are already on. -/
  nontrivial : origin ≠ destination

/-- Distance traversed while serving a single call from `origin` to `destination`. -/
def ElevatorCall.legDistance {Floor : Type*} [Dist Floor] (c : ElevatorCall Floor) : ℝ :=
  dist c.origin c.destination

@[simp]
theorem ElevatorCall.legDistance_apply {Floor : Type*} [Dist Floor] (c : ElevatorCall Floor) :
    c.legDistance = dist c.origin c.destination := by
  unfold ElevatorCall.legDistance; rfl

/-- Sequence of floors visited when serving a list of calls in FIFO order (`main.tex:173`). -/
def ElevatorCall.trajectory {Floor : Type*} : List (ElevatorCall Floor) → List Floor
  | [] => []
  | c :: rest => c.origin :: c.destination :: ElevatorCall.trajectory rest

/-- A single-elevator uncapacitated FIFO dumbwaiter system (`main.tex:107-127`). -/
@[ext]
structure DumbwaiterSystem (Floor : Type*) where
  /-- Initial resting floor of the elevator in the building. -/
  initialFloor : Floor
  /-- Assumption 1: number of elevators in the building is `1`. -/
  numElevators : ℕ := 1
  /-- Confirmation that the system consists of a single elevator. -/
  single_elevator : numElevators = 1 := by rfl
  /-- Assumption 3: human capacity is unlimited (`⊤`). -/
  capacity : WithTop ℕ := ⊤
  /-- Confirmation that capacity is unlimited. -/
  unlimited_capacity : capacity = ⊤ := by rfl
  /-- Number of non-elevator transport media between floors (`0`, as the elevator is sole). -/
  numAlternativeTransports : ℕ := 0
  /-- Confirmation that the elevator is the sole transport medium. -/
  sole_transport : numAlternativeTransports = 0 := by rfl

/-- Total distance traversed by a dumbwaiter serving a list of calls in direct FIFO order. -/
def dumbwaiterRouteLength {Floor : Type*} [Dist Floor] : List (ElevatorCall Floor) → ℝ
  | [] => 0
  | [c] => c.legDistance
  | c₁ :: c₂ :: rest =>
    c₁.legDistance + dist c₁.destination c₂.origin + dumbwaiterRouteLength (c₂ :: rest)

/-- Sequential path length along a finite trajectory of real floor positions `x₀, x₁, …, xₖ`. -/
def sequentialPathLength : List ℝ → ℝ
  | [] => 0
  | [_] => 0
  | x :: y :: rest => |y - x| + sequentialPathLength (y :: rest)

/-- Total route length starting from `sys.initialFloor` and serving `calls` in FIFO order. -/
def DumbwaiterSystem.routeLength {Floor : Type*} [Dist Floor] (sys : DumbwaiterSystem Floor) :
    List (ElevatorCall Floor) → ℝ
  | [] => 0
  | c :: rest => dist sys.initialFloor c.origin + dumbwaiterRouteLength (c :: rest)

/-- Sweep path length required to serve three calls `xa, xb, xc ∈ ℝ` in a monotonic pass. -/
def waitressSweepLength (xa xb xc : ℝ) : ℝ :=
  max (max xa xb) xc - min (min xa xb) xc

theorem waitressSweepLength_def (xa xb xc : ℝ) :
    waitressSweepLength xa xb xc = max (max xa xb) xc - min (min xa xb) xc := by
  unfold waitressSweepLength; rfl

/-! ### Section 7: Multi-Dumbwaiter System Definitions -/

/-- A Multi-Dumbwaiter System consists of `m` elevators in a single building, each with finite
human capacity `n`, functioning as the sole transport medium (`main.tex:372-390`). -/
@[ext]
structure MultiDumbwaiterSystem (Floor : Type*) where
  /-- Number of elevators `m` in the building. -/
  numElevators : ℕ
  /-- Assumption: at least one elevator is present. -/
  numElevators_pos : 0 < numElevators
  /-- Per-elevator passenger capacity `n`. -/
  elevatorCapacity : ℕ
  /-- Number of non-elevator transport media between floors (`0`, as elevators are sole). -/
  numAlternativeTransports : ℕ := 0
  /-- Confirmation that the elevators form the sole transport medium. -/
  sole_transport : numAlternativeTransports = 0 := by rfl

/-- Total simultaneous passenger capacity `m * n` of a multi-dumbwaiter system. -/
def MultiDumbwaiterSystem.totalCapacity {Floor : Type*}
    (sys : MultiDumbwaiterSystem Floor) : ℕ :=
  sys.numElevators * sys.elevatorCapacity

theorem MultiDumbwaiterSystem.totalCapacity_def {Floor : Type*}
    (sys : MultiDumbwaiterSystem Floor) :
    sys.totalCapacity = sys.numElevators * sys.elevatorCapacity := by
  unfold MultiDumbwaiterSystem.totalCapacity; rfl

/-- Balanced allocation of `A` passengers across `m` elevators via Euclidean division. -/
def balancedPassengerAllocation (A m : ℕ) (i : Fin m) : ℕ :=
  A / m + if (i : ℕ) < A % m then 1 else 0

theorem balancedPassengerAllocation_def (A m : ℕ) (i : Fin m) :
    balancedPassengerAllocation A m i = A / m + if (i : ℕ) < A % m then 1 else 0 := by
  unfold balancedPassengerAllocation; rfl

/-! ### Section 6: Baseline Elevator Chain and Floor Waiting State Definitions -/

/-- Baseline `N`-floor reflective nearest-neighbor elevator transition matrix (`main.tex:316-328`).
-/
def IsBaselineElevatorMatrix {N : ℕ} (P : Matrix (Fin N) (Fin N) ℝ) : Prop :=
  0 < N ∧
    ProbabilityTheory.IsStochasticMatrix P ∧
    (∀ a b : Fin N, 1 < Int.natAbs ((b : ℤ) - (a : ℤ)) → P a b = 0) ∧
    (∀ a b : Fin N, Int.natAbs ((b : ℤ) - (a : ℤ)) = 1 → 0 < P a b)

@[simp]
theorem isBaselineElevatorMatrix_iff {N : ℕ} (P : Matrix (Fin N) (Fin N) ℝ) :
    IsBaselineElevatorMatrix P ↔
      0 < N ∧
        ProbabilityTheory.IsStochasticMatrix P ∧
        (∀ a b : Fin N, 1 < Int.natAbs ((b : ℤ) - (a : ℤ)) → P a b = 0) ∧
        (∀ a b : Fin N, Int.natAbs ((b : ℤ) - (a : ℤ)) = 1 → 0 < P a b) :=
  Iff.rfl

/-- Joint state `(c, w)` of the Floor Waiting Time Markov chain (`main.tex:346-353`). -/
abbrev FloorWaitingState (N : ℕ) : Type :=
  Fin N × (Fin N → Bool)

theorem floorWaitingState_def (N : ℕ) :
    FloorWaitingState N = (Fin N × (Fin N → Bool)) := rfl

/-- Condition 1 (`main.tex:357`): `(c, w)` is valid when `w c = false`. -/
def IsValidFloorWaitingState {N : ℕ} (s : FloorWaitingState N) : Prop :=
  s.2 s.1 = false

@[simp]
theorem isValidFloorWaitingState_iff {N : ℕ} (s : FloorWaitingState N) :
    IsValidFloorWaitingState s ↔ s.2 s.1 = false :=
  Iff.rfl

instance instDecidablePredIsValidFloorWaitingState {N : ℕ} :
    DecidablePred (@IsValidFloorWaitingState N) :=
  fun s ↦ inferInstanceAs (Decidable (s.2 s.1 = false))

/-- Single-floor conditional waiting-indicator transition probability (`main.tex:357-358`). -/
def floorWaitStepProb {N : ℕ} (p : Fin N → ℝ) (c' j : Fin N) (wj wj' : Bool) : ℝ :=
  if j = c' then if wj' = false then 1 else 0
  else if wj = true then if wj' = true then 1 else 0
  else if wj' = true then p j else 1 - p j

theorem floorWaitStepProb_def {N : ℕ} (p : Fin N → ℝ) (c' j : Fin N) (wj wj' : Bool) :
    floorWaitStepProb p c' j wj wj' =
      if j = c' then if wj' = false then 1 else 0
      else if wj = true then if wj' = true then 1 else 0
      else if wj' = true then p j else 1 - p j := by
  unfold floorWaitStepProb; rfl

/-- Joint Markov transition matrix `Q((c, w), (c', w'))` (`main.tex:357-358`). -/
def floorWaitingTransitionMatrix {N : ℕ} (P : Matrix (Fin N) (Fin N) ℝ) (p : Fin N → ℝ) :
    Matrix (FloorWaitingState N) (FloorWaitingState N) ℝ :=
  fun s s' ↦ P s.1 s'.1 * ∏ j : Fin N, floorWaitStepProb p s'.1 j (s.2 j) (s'.2 j)

@[simp]
theorem floorWaitingTransitionMatrix_apply {N : ℕ} (P : Matrix (Fin N) (Fin N) ℝ) (p : Fin N → ℝ)
    (s s' : FloorWaitingState N) :
    floorWaitingTransitionMatrix P p s s' =
      P s.1 s'.1 * ∏ j : Fin N, floorWaitStepProb p s'.1 j (s.2 j) (s'.2 j) := by
  unfold floorWaitingTransitionMatrix; rfl

/-- All-clear target state `s_i = (i, (false, …, false))` (`main.tex:365`). -/
def allClearState {N : ℕ} (i : Fin N) : FloorWaitingState N :=
  (i, fun _ ↦ false)

@[simp]
theorem allClearState_fst {N : ℕ} (i : Fin N) : (allClearState i).1 = i := by
  unfold allClearState; rfl

@[simp]
theorem allClearState_snd {N : ℕ} (i : Fin N) (j : Fin N) : (allClearState i).2 j = false := by
  unfold allClearState; rfl

end Papers.arxiv_2209_12401
