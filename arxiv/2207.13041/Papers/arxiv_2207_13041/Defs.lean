module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pamela E. Harris, Brian M. Kamau, J. Carlos
   Martínez Mori, Roger Tian, "On the Outcome Map of MVP Parking Functions: Permutations
   Avoiding 321 and 3412, and Motzkin Paths", arXiv:2207.13041,
   https://arxiv.org/abs/2207.13041, DOI: https://doi.org/10.54550/ECA2023V3S2R11. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ParkingFunction.Excess

/-!
# MVP Parking Functions: Sequential Rules, Characterization, and Enumeration

This module formalizes Section 1 and Section 2.1 of `arXiv:2207.13041`: the operational classical
and MVP parking procedures on `Fin n → Fin n`, the equality of classical and MVP parking
functions via occupancy-indicator induction, the Konheim–Weiss enumeration, and the nondecreasing
rearrangement characterization.

## Main declarations

- `Papers.arxiv_2207_13041.firstEmptyGe`, `Papers.arxiv_2207_13041.firstEmptyGt`:
  first unoccupied spot on or to the right of (respectively strictly to the right of) a spot.
- `Papers.arxiv_2207_13041.classicalStep`, `Papers.arxiv_2207_13041.classicalStreet`,
  `Papers.arxiv_2207_13041.classicalOccupied`, `Papers.arxiv_2207_13041.IsClassicalParking`:
  sequential classical parking dynamics and occupancy indicators $\chi^i(\alpha)$.
- `Papers.arxiv_2207_13041.mvpStep`, `Papers.arxiv_2207_13041.mvpStreet`,
  `Papers.arxiv_2207_13041.mvpOccupied`, `Papers.arxiv_2207_13041.IsMVPParkingFunction`,
  `Papers.arxiv_2207_13041.mvpParkingFunctions`:
  sequential MVP parking dynamics, occupancy indicators $\psi^i(\alpha)$, and $\mathrm{MVP}_n$.
- `Papers.arxiv_2207_13041.classicalOccupied_eq_mvpOccupied`,
  `Papers.arxiv_2207_13041.isClassicalParking_iff_isMVPParkingFunction`,
  `Papers.arxiv_2207_13041.isMVPParkingFunction_iff_isParkingFunction`:
  set equality $\mathrm{PF}_n = \mathrm{MVP}_n$ and bridge to `Combinatorics.IsParkingFunction`.
- `Papers.arxiv_2207_13041.card_mvpParkingFunctions`,
  `Papers.arxiv_2207_13041.isMVPParkingFunction_iff_comp_sort_le`:
  Konheim–Weiss cardinality $(n + 1)^{n - 1}$ and rearrangement characterization.

## Source correspondence

- `main.tex` (`arXiv:2207.13041`):
  - Section 1 (lines 105–136): classical and MVP parking rules.
  - `\label{theorem: v in PF iff v in MVP}` (lines 178–209):
    `classicalOccupied_eq_mvpOccupied`, `isClassicalParking_iff_isMVPParkingFunction`,
    `isMVPParkingFunction_iff_isParkingFunction`, `mvpParkingFunctions_eq_parkingFunctions`.
  - Unlabelled corollary after `\label{theorem: v in PF iff v in MVP}` (lines 212–214):
    `card_mvpParkingFunctions`.
  - Unlabelled corollary on rearrangement (lines 216–220):
    `isMVPParkingFunction_iff_comp_sort_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2207_13041

open Combinatorics Equiv Finset

/-! ### Spot search primitives -/

/-- The smallest unoccupied spot `j ≥ p` in `street`, or `none` if every spot `j ≥ p` is
occupied. -/
def firstEmptyGe {n : ℕ} (street : Fin n → Option (Fin n)) (p : Fin n) : Option (Fin n) :=
  if h : (Finset.univ.filter fun j : Fin n ↦ p ≤ j ∧ street j = none).Nonempty then
    some ((Finset.univ.filter fun j : Fin n ↦ p ≤ j ∧ street j = none).min' h)
  else
    none

/-- Unfolding formula for `firstEmptyGe`. -/
theorem firstEmptyGe_def {n : ℕ} (street : Fin n → Option (Fin n)) (p : Fin n) :
    firstEmptyGe street p =
      if h : (Finset.univ.filter fun j : Fin n ↦ p ≤ j ∧ street j = none).Nonempty then
        some ((Finset.univ.filter fun j : Fin n ↦ p ≤ j ∧ street j = none).min' h)
      else
        none := by
  rfl

/-- The smallest unoccupied spot `j > p` in `street`, or `none` if every spot `j > p` is
occupied. -/
def firstEmptyGt {n : ℕ} (street : Fin n → Option (Fin n)) (p : Fin n) : Option (Fin n) :=
  if h : (Finset.univ.filter fun j : Fin n ↦ p < j ∧ street j = none).Nonempty then
    some ((Finset.univ.filter fun j : Fin n ↦ p < j ∧ street j = none).min' h)
  else
    none

/-- Unfolding formula for `firstEmptyGt`. -/
theorem firstEmptyGt_def {n : ℕ} (street : Fin n → Option (Fin n)) (p : Fin n) :
    firstEmptyGt street p =
      if h : (Finset.univ.filter fun j : Fin n ↦ p < j ∧ street j = none).Nonempty then
        some ((Finset.univ.filter fun j : Fin n ↦ p < j ∧ street j = none).min' h)
      else
        none := by
  rfl

/-- If spot `p` is unoccupied, `firstEmptyGe street p` selects `p` itself. -/
theorem firstEmptyGe_of_eq_none {n : ℕ} {street : Fin n → Option (Fin n)} {p : Fin n}
    (hp : street p = none) : firstEmptyGe street p = some p := by
  have hne : (Finset.univ.filter fun j : Fin n ↦ p ≤ j ∧ street j = none).Nonempty :=
    ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, le_rfl, hp⟩⟩
  rw [firstEmptyGe_def]
  split_ifs
  congr 1
  exact le_antisymm
    (Finset.min'_le _ p (Finset.mem_filter.mpr ⟨Finset.mem_univ p, le_rfl, hp⟩))
    (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2.1

/-- If spot `p` is occupied, `firstEmptyGe street p` coincides with `firstEmptyGt street p`. -/
theorem firstEmptyGe_eq_firstEmptyGt_of_isSome {n : ℕ} {street : Fin n → Option (Fin n)}
    {p : Fin n} (hp : (street p).isSome) :
    firstEmptyGe street p = firstEmptyGt street p := by
  have hset : (Finset.univ.filter fun j : Fin n ↦ p ≤ j ∧ street j = none) =
      Finset.univ.filter fun j : Fin n ↦ p < j ∧ street j = none := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun ⟨hle, hj⟩ ↦ ⟨lt_of_le_of_ne hle ?_, hj⟩, fun ⟨hlt, hj⟩ ↦ ⟨hlt.le, hj⟩⟩
    rintro rfl
    simp [hj] at hp
  simp only [firstEmptyGe_def, firstEmptyGt_def, hset]

private theorem filter_min'_eq_some_iff {n : ℕ} {P : Fin n → Prop} [DecidablePred P]
    {street : Fin n → Option (Fin n)} {j : Fin n} :
    (if h : (Finset.univ.filter fun k : Fin n ↦ P k ∧ street k = none).Nonempty then
      some ((Finset.univ.filter fun k : Fin n ↦ P k ∧ street k = none).min' h)
    else none) = some j ↔
      P j ∧ street j = none ∧ ∀ k : Fin n, P k → k < j → (street k).isSome := by
  split_ifs with hne
  · simp only [Option.some.injEq]
    constructor
    · rintro rfl
      have hmem := Finset.mem_filter.mp (Finset.min'_mem _ hne)
      refine ⟨hmem.2.1, hmem.2.2, fun k hpk hkj ↦ ?_⟩
      by_contra hk
      rw [Bool.not_eq_true, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at hk
      exact not_le_of_gt hkj
        (Finset.min'_le _ k (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hpk, hk⟩))
    · rintro ⟨hpj, hj, hmin⟩
      refine le_antisymm
        (Finset.min'_le _ j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hpj, hj⟩)) ?_
      by_contra hlt
      have hm := Finset.mem_filter.mp (Finset.min'_mem _ hne)
      have his := hmin _ hm.2.1 (not_le.mp hlt)
      simp [hm.2.2] at his
  · simp only [false_iff, not_and]
    intro hpj hj _
    exact hne ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hpj, hj⟩⟩

private theorem filter_min'_eq_none_iff {n : ℕ} {P : Fin n → Prop} [DecidablePred P]
    {street : Fin n → Option (Fin n)} :
    (if h : (Finset.univ.filter fun k : Fin n ↦ P k ∧ street k = none).Nonempty then
      some ((Finset.univ.filter fun k : Fin n ↦ P k ∧ street k = none).min' h)
    else none) = none ↔ ∀ j : Fin n, P j → (street j).isSome := by
  split_ifs with hne
  · simp only [false_iff, not_forall]
    obtain ⟨j, hj⟩ := hne
    obtain ⟨_, hpj, hnone⟩ := Finset.mem_filter.mp hj
    exact ⟨j, hpj, by simp [hnone]⟩
  · simp only [true_iff]
    intro j hpj
    by_contra hj
    rw [Bool.not_eq_true, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at hj
    exact hne ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hpj, hj⟩⟩

/-- Characterization of `firstEmptyGe street p = some j`. -/
theorem firstEmptyGe_eq_some_iff {n : ℕ} {street : Fin n → Option (Fin n)} {p j : Fin n} :
    firstEmptyGe street p = some j ↔
      p ≤ j ∧ street j = none ∧ ∀ k : Fin n, p ≤ k → k < j → (street k).isSome :=
  filter_min'_eq_some_iff

/-- Characterization of `firstEmptyGe street p = none`. -/
theorem firstEmptyGe_eq_none_iff {n : ℕ} {street : Fin n → Option (Fin n)} {p : Fin n} :
    firstEmptyGe street p = none ↔ ∀ j : Fin n, p ≤ j → (street j).isSome :=
  filter_min'_eq_none_iff

/-- Characterization of `firstEmptyGt street p = some j`. -/
theorem firstEmptyGt_eq_some_iff {n : ℕ} {street : Fin n → Option (Fin n)} {p j : Fin n} :
    firstEmptyGt street p = some j ↔
      p < j ∧ street j = none ∧ ∀ k : Fin n, p < k → k < j → (street k).isSome :=
  filter_min'_eq_some_iff

/-- Characterization of `firstEmptyGt street p = none`. -/
theorem firstEmptyGt_eq_none_iff {n : ℕ} {street : Fin n → Option (Fin n)} {p : Fin n} :
    firstEmptyGt street p = none ↔ ∀ j : Fin n, p < j → (street j).isSome :=
  filter_min'_eq_none_iff

private theorem firstEmptyGe_congr_isSome {n : ℕ} {s₁ s₂ : Fin n → Option (Fin n)}
    (h : ∀ j : Fin n, (s₁ j).isSome = (s₂ j).isSome) (p : Fin n) :
    firstEmptyGe s₁ p = firstEmptyGe s₂ p := by
  have hset : (Finset.univ.filter fun j : Fin n ↦ p ≤ j ∧ s₁ j = none) =
      Finset.univ.filter fun j : Fin n ↦ p ≤ j ∧ s₂ j = none := by
    ext j
    have hj := h j
    cases hs₁ : s₁ j <;> cases hs₂ : s₂ j <;> simp_all
  simp only [firstEmptyGe_def, hset]

private theorem firstEmptyGt_congr_isSome {n : ℕ} {s₁ s₂ : Fin n → Option (Fin n)}
    (h : ∀ j : Fin n, (s₁ j).isSome = (s₂ j).isSome) (p : Fin n) :
    firstEmptyGt s₁ p = firstEmptyGt s₂ p := by
  have hset : (Finset.univ.filter fun j : Fin n ↦ p < j ∧ s₁ j = none) =
      Finset.univ.filter fun j : Fin n ↦ p < j ∧ s₂ j = none := by
    ext j
    have hj := h j
    cases hs₁ : s₁ j <;> cases hs₂ : s₂ j <;> simp_all
  simp only [firstEmptyGt_def, hset]

/-! ### Classical and MVP parking dynamics -/

/-- One arrival step under the classical parking rule: car `c` with preferred spot `p` parks in
the first unoccupied spot `j ≥ p`, leaving `street` unchanged if none exists. -/
def classicalStep {n : ℕ} (street : Fin n → Option (Fin n)) (c p : Fin n) :
    Fin n → Option (Fin n) :=
  match firstEmptyGe street p with
  | some j => Function.update street j (some c)
  | none => street

/-- Unfolding formula for `classicalStep`. -/
theorem classicalStep_def {n : ℕ} (street : Fin n → Option (Fin n)) (c p : Fin n) :
    classicalStep street c p =
      match firstEmptyGe street p with
      | some j => Function.update street j (some c)
      | none => street := by
  rfl

private theorem classicalStep_of_eq_some {n : ℕ} {street : Fin n → Option (Fin n)} {c p k : Fin n}
    (h : firstEmptyGe street p = some k) :
    classicalStep street c p = Function.update street k (some c) := by
  simp [classicalStep, h]

private theorem classicalStep_of_eq_none {n : ℕ} {street : Fin n → Option (Fin n)} {c p : Fin n}
    (h : firstEmptyGe street p = none) :
    classicalStep street c p = street := by
  simp [classicalStep, h]

/-- Street state after the first `t` cars arrive under the classical parking rule. -/
def classicalStreet {n : ℕ} (α : Fin n → Fin n) : ℕ → Fin n → Option (Fin n)
  | 0 => fun _ ↦ none
  | t + 1 =>
    if h : t < n then classicalStep (classicalStreet α t) ⟨t, h⟩ (α ⟨t, h⟩)
    else classicalStreet α t

@[simp] theorem classicalStreet_zero {n : ℕ} (α : Fin n → Fin n) (j : Fin n) :
    classicalStreet α 0 j = none := by
  rfl

/-- Step recurrence for `classicalStreet` when `t < n`. -/
theorem classicalStreet_succ_of_lt {n : ℕ} (α : Fin n → Fin n) {t : ℕ} (ht : t < n) :
    classicalStreet α (t + 1) = classicalStep (classicalStreet α t) ⟨t, ht⟩ (α ⟨t, ht⟩) := by
  simp [classicalStreet, ht]

/-- Stationarity of `classicalStreet` for `t ≥ n`. -/
theorem classicalStreet_succ_of_ge {n : ℕ} (α : Fin n → Fin n) {t : ℕ} (ht : n ≤ t) :
    classicalStreet α (t + 1) = classicalStreet α t := by
  simp [classicalStreet, Nat.not_lt.mpr ht]

/-- Occupancy indicator $\chi^t_j(\alpha) \in \mathrm{Bool}$ after `t` arrivals under the
classical parking rule (`true` iff spot `j` is occupied). -/
def classicalOccupied {n : ℕ} (α : Fin n → Fin n) (t : ℕ) (j : Fin n) : Bool :=
  (classicalStreet α t j).isSome

@[simp] theorem classicalOccupied_apply {n : ℕ} (α : Fin n → Fin n) (t : ℕ) (j : Fin n) :
    classicalOccupied α t j = (classicalStreet α t j).isSome := by
  rfl

/-- A preference vector `α : Fin n → Fin n` allows all cars to park under the classical parking
rule if every arriving car `c` finds an unoccupied spot `j ≥ α c`. -/
def IsClassicalParking {n : ℕ} (α : Fin n → Fin n) : Prop :=
  ∀ c : Fin n, (firstEmptyGe (classicalStreet α c.1) (α c)).isSome = true

/-- Unfolding formula for `IsClassicalParking`. -/
theorem isClassicalParking_def {n : ℕ} (α : Fin n → Fin n) :
    IsClassicalParking α =
      ∀ c : Fin n, (firstEmptyGe (classicalStreet α c.1) (α c)).isSome = true := by
  rfl

@[simp] theorem isClassicalParking_iff {n : ℕ} {α : Fin n → Fin n} :
    IsClassicalParking α ↔
      ∀ c : Fin n, (firstEmptyGe (classicalStreet α c.1) (α c)).isSome = true := by
  rfl

/-- Decidability of `IsClassicalParking`. -/
instance instDecidableIsClassicalParking {n : ℕ} (α : Fin n → Fin n) :
    Decidable (IsClassicalParking α) :=
  decidable_of_iff _ isClassicalParking_iff.symm

/-- One arrival step under the MVP parking rule: car `c` with preferred spot `p` parks in `p`; if
`p` was occupied by an earlier car `old`, then `old` is bumped to the first unoccupied spot
`j > p` (if any). -/
def mvpStep {n : ℕ} (street : Fin n → Option (Fin n)) (c p : Fin n) :
    Fin n → Option (Fin n) :=
  match street p with
  | none => Function.update street p (some c)
  | some old =>
    match firstEmptyGt street p with
    | some j => Function.update (Function.update street p (some c)) j (some old)
    | none => Function.update street p (some c)

/-- Unfolding formula for `mvpStep`. -/
theorem mvpStep_def {n : ℕ} (street : Fin n → Option (Fin n)) (c p : Fin n) :
    mvpStep street c p =
      match street p with
      | none => Function.update street p (some c)
      | some old =>
        match firstEmptyGt street p with
        | some j => Function.update (Function.update street p (some c)) j (some old)
        | none => Function.update street p (some c) := by
  rfl

/-- Evaluation of `mvpStep` when spot `p` is unoccupied. -/
theorem mvpStep_of_eq_none {n : ℕ} {street : Fin n → Option (Fin n)} {c p : Fin n}
    (hp : street p = none) :
    mvpStep street c p = Function.update street p (some c) := by
  simp [mvpStep, hp]

/-- Evaluation of `mvpStep` when spot `p` holds `old` and `firstEmptyGt street p = some k`. -/
theorem mvpStep_of_eq_some_of_eq_some {n : ℕ} {street : Fin n → Option (Fin n)}
    {c p old k : Fin n} (hp : street p = some old) (hgt : firstEmptyGt street p = some k) :
    mvpStep street c p = Function.update (Function.update street p (some c)) k (some old) := by
  simp [mvpStep, hp, hgt]

/-- Evaluation of `mvpStep` when spot `p` holds `old` and `firstEmptyGt street p = none`. -/
theorem mvpStep_of_eq_some_of_eq_none {n : ℕ} {street : Fin n → Option (Fin n)}
    {c p old : Fin n} (hp : street p = some old) (hgt : firstEmptyGt street p = none) :
    mvpStep street c p = Function.update street p (some c) := by
  simp [mvpStep, hp, hgt]

/-- Street state after the first `t` cars arrive under the MVP parking rule. -/
def mvpStreet {n : ℕ} (α : Fin n → Fin n) : ℕ → Fin n → Option (Fin n)
  | 0 => fun _ ↦ none
  | t + 1 =>
    if h : t < n then mvpStep (mvpStreet α t) ⟨t, h⟩ (α ⟨t, h⟩)
    else mvpStreet α t

@[simp] theorem mvpStreet_zero {n : ℕ} (α : Fin n → Fin n) (j : Fin n) :
    mvpStreet α 0 j = none := by
  rfl

/-- Step recurrence for `mvpStreet` when `t < n`. -/
theorem mvpStreet_succ_of_lt {n : ℕ} (α : Fin n → Fin n) {t : ℕ} (ht : t < n) :
    mvpStreet α (t + 1) = mvpStep (mvpStreet α t) ⟨t, ht⟩ (α ⟨t, ht⟩) := by
  simp [mvpStreet, ht]

/-- Stationarity of `mvpStreet` for `t ≥ n`. -/
theorem mvpStreet_succ_of_ge {n : ℕ} (α : Fin n → Fin n) {t : ℕ} (ht : n ≤ t) :
    mvpStreet α (t + 1) = mvpStreet α t := by
  simp [mvpStreet, Nat.not_lt.mpr ht]

/-- Occupancy indicator $\psi^t_j(\alpha) \in \mathrm{Bool}$ after `t` arrivals under the MVP
parking rule (`true` iff spot `j` is occupied). -/
def mvpOccupied {n : ℕ} (α : Fin n → Fin n) (t : ℕ) (j : Fin n) : Bool :=
  (mvpStreet α t j).isSome

@[simp] theorem mvpOccupied_apply {n : ℕ} (α : Fin n → Fin n) (t : ℕ) (j : Fin n) :
    mvpOccupied α t j = (mvpStreet α t j).isSome := by
  rfl

/-- A preference vector `α : Fin n → Fin n` is an *MVP parking function* of length `n` if upon
every car `c`'s arrival, either its preferred spot `α c` is unoccupied or the bumped car finds an
unoccupied spot `j > α c`. -/
def IsMVPParkingFunction {n : ℕ} (α : Fin n → Fin n) : Prop :=
  ∀ c : Fin n, mvpStreet α c.1 (α c) = none ∨
    (firstEmptyGt (mvpStreet α c.1) (α c)).isSome = true

/-- Unfolding formula for `IsMVPParkingFunction`. -/
theorem isMVPParkingFunction_def {n : ℕ} (α : Fin n → Fin n) :
    IsMVPParkingFunction α =
      ∀ c : Fin n, mvpStreet α c.1 (α c) = none ∨
        (firstEmptyGt (mvpStreet α c.1) (α c)).isSome = true := by
  rfl

@[simp] theorem isMVPParkingFunction_iff {n : ℕ} {α : Fin n → Fin n} :
    IsMVPParkingFunction α ↔
      ∀ c : Fin n, mvpStreet α c.1 (α c) = none ∨
        (firstEmptyGt (mvpStreet α c.1) (α c)).isSome = true := by
  rfl

/-- Decidability of `IsMVPParkingFunction`. -/
instance instDecidableIsMVPParkingFunction {n : ℕ} (α : Fin n → Fin n) :
    Decidable (IsMVPParkingFunction α) :=
  decidable_of_iff _ isMVPParkingFunction_iff.symm

/-- The finite set $\mathrm{MVP}_n \subseteq [n]^n$ of MVP parking functions of length `n`. -/
def mvpParkingFunctions (n : ℕ) : Finset (Fin n → Fin n) :=
  Finset.univ.filter IsMVPParkingFunction

/-- Unfolding formula for `mvpParkingFunctions`. -/
theorem mvpParkingFunctions_def (n : ℕ) :
    mvpParkingFunctions n = Finset.univ.filter IsMVPParkingFunction := by
  rfl

@[simp] theorem mem_mvpParkingFunctions {n : ℕ} {α : Fin n → Fin n} :
    α ∈ mvpParkingFunctions n ↔ IsMVPParkingFunction α :=
  Finset.mem_filter.trans (and_iff_right (Finset.mem_univ α))

/-! ### Section 2.1: Equality of classical and MVP parking functions -/

private theorem classicalStep_isSome_eq_mvpStep_isSome {n : ℕ}
    {s₁ s₂ : Fin n → Option (Fin n)} (h : ∀ j : Fin n, (s₁ j).isSome = (s₂ j).isSome)
    (c p : Fin n) (j : Fin n) :
    (classicalStep s₁ c p j).isSome = (mvpStep s₂ c p j).isSome := by
  cases hs₂ : s₂ p with
  | none =>
    have hs₁ : s₁ p = none := by
      have hp := h p; rw [hs₂] at hp; simpa using hp
    rw [classicalStep_of_eq_some (firstEmptyGe_of_eq_none hs₁), mvpStep_of_eq_none hs₂]
    by_cases hjp : j = p
    · subst hjp; simp
    · simp [hjp, h j]
  | some old =>
    have hs₁ : (s₁ p).isSome = true := by
      have hp := h p; rw [hs₂] at hp; simpa using hp
    have hge : firstEmptyGe s₁ p = firstEmptyGt s₂ p :=
      (firstEmptyGe_eq_firstEmptyGt_of_isSome hs₁).trans (firstEmptyGt_congr_isSome h p)
    cases hgt : firstEmptyGt s₂ p with
    | none =>
      rw [classicalStep_of_eq_none (hge.trans hgt), mvpStep_of_eq_some_of_eq_none hs₂ hgt]
      by_cases hjp : j = p
      · subst hjp; simp [hs₁]
      · simp [hjp, h j]
    | some k =>
      rw [classicalStep_of_eq_some (hge.trans hgt), mvpStep_of_eq_some_of_eq_some hs₂ hgt]
      by_cases hjk : j = k
      · subst hjk; simp
      · by_cases hjp : j = p
        · subst hjp; simp [hjk, hs₁]
        · simp [hjk, hjp, h j]

/-- At every arrival step `t` and every spot `j`, the occupancy indicators under the classical
and MVP parking rules coincide: $\chi^t_j(\alpha) = \psi^t_j(\alpha)$. -/
theorem classicalOccupied_eq_mvpOccupied {n : ℕ} (α : Fin n → Fin n) (t : ℕ) (j : Fin n) :
    classicalOccupied α t j = mvpOccupied α t j := by
  induction t generalizing j with
  | zero => rfl
  | succ t ih =>
    by_cases ht : t < n
    · simp only [classicalOccupied_apply, mvpOccupied_apply, classicalStreet_succ_of_lt α ht,
        mvpStreet_succ_of_lt α ht]
      exact classicalStep_isSome_eq_mvpStep_isSome ih ⟨t, ht⟩ (α ⟨t, ht⟩) j
    · simp only [classicalOccupied_apply, mvpOccupied_apply,
        classicalStreet_succ_of_ge α (Nat.not_lt.mp ht),
        mvpStreet_succ_of_ge α (Nat.not_lt.mp ht)]
      exact ih j

/-- A preference vector `α : Fin n → Fin n` allows all cars to park under the classical parking
rule if and only if it is an MVP parking function ($\alpha \in \mathrm{PF}_n \iff \alpha \in
\mathrm{MVP}_n$). -/
theorem isClassicalParking_iff_isMVPParkingFunction {n : ℕ} (α : Fin n → Fin n) :
    IsClassicalParking α ↔ IsMVPParkingFunction α := by
  simp only [isClassicalParking_iff, isMVPParkingFunction_iff]
  refine forall_congr' fun c ↦ ?_
  have hocc : ∀ j : Fin n,
      (classicalStreet α c.1 j).isSome = (mvpStreet α c.1 j).isSome :=
    classicalOccupied_eq_mvpOccupied α c.1
  rw [firstEmptyGe_congr_isSome hocc (α c)]
  cases hs : mvpStreet α c.1 (α c) with
  | none =>
    rw [firstEmptyGe_of_eq_none hs]
    simp
  | some old =>
    have his : (mvpStreet α c.1 (α c)).isSome = true := by simp [hs]
    rw [firstEmptyGe_eq_firstEmptyGt_of_isSome his]
    simp

private theorem card_classicalOccupied_succ {n : ℕ} (α : Fin n → Fin n) {t : ℕ} (ht : t < n) :
    (Finset.univ.filter fun j : Fin n ↦ (classicalStreet α (t + 1) j).isSome).card =
      (Finset.univ.filter fun j : Fin n ↦ (classicalStreet α t j).isSome).card +
        if (firstEmptyGe (classicalStreet α t) (α ⟨t, ht⟩)).isSome then 1 else 0 := by
  rw [classicalStreet_succ_of_lt α ht]
  cases hge : firstEmptyGe (classicalStreet α t) (α ⟨t, ht⟩) with
  | none =>
    rw [classicalStep_of_eq_none hge]
    simp
  | some k =>
    rw [classicalStep_of_eq_some hge]
    have hk_none : classicalStreet α t k = none := (firstEmptyGe_eq_some_iff.mp hge).2.1
    have hnotmem : k ∉ Finset.univ.filter fun j : Fin n ↦ (classicalStreet α t j).isSome := by
      simp [hk_none]
    have hins : (Finset.univ.filter fun j : Fin n ↦
        (Function.update (classicalStreet α t) k (some ⟨t, ht⟩) j).isSome) =
          insert k (Finset.univ.filter fun j : Fin n ↦ (classicalStreet α t j).isSome) := by
      ext j
      by_cases hjk : j = k
      · subst hjk; simp
      · simp [hjk]
    simp [hins, Finset.card_insert_of_notMem hnotmem]

private theorem card_classicalOccupied_le {n : ℕ} (α : Fin n → Fin n) {t : ℕ} (ht : t ≤ n) :
    (Finset.univ.filter fun j : Fin n ↦ (classicalStreet α t j).isSome).card ≤ t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [card_classicalOccupied_succ α (Nat.lt_of_succ_le ht)]
    have := ih (Nat.le_of_succ_le ht)
    split_ifs <;> omega

private theorem classicalStreet_lt_step {n : ℕ} (α : Fin n → Fin n) :
    ∀ t {j c : Fin n}, classicalStreet α t j = some c → c.1 < t
  | 0, _, _, h => by simp at h
  | t + 1, j, c, h => by
    by_cases ht : t < n
    · rw [classicalStreet_succ_of_lt α ht] at h
      cases hge : firstEmptyGe (classicalStreet α t) (α ⟨t, ht⟩) with
      | none =>
        rw [classicalStep_of_eq_none hge] at h
        exact Nat.lt_succ_of_lt (classicalStreet_lt_step α t h)
      | some k =>
        rw [classicalStep_of_eq_some hge] at h
        by_cases hjk : j = k
        · subst hjk
          rw [Function.update_self, Option.some.injEq] at h
          subst h
          exact Nat.lt_succ_self t
        · rw [Function.update_of_ne hjk] at h
          exact Nat.lt_succ_of_lt (classicalStreet_lt_step α t h)
    · rw [classicalStreet_succ_of_ge α (Nat.not_lt.mp ht)] at h
      exact Nat.lt_succ_of_lt (classicalStreet_lt_step α t h)

private theorem classicalStreet_injective {n : ℕ} (α : Fin n → Fin n) :
    ∀ t {j₁ j₂ c : Fin n},
      classicalStreet α t j₁ = some c → classicalStreet α t j₂ = some c → j₁ = j₂
  | 0, _, _, _, h₁, _ => by simp at h₁
  | t + 1, j₁, j₂, c, h₁, h₂ => by
    by_cases ht : t < n
    · rw [classicalStreet_succ_of_lt α ht] at h₁ h₂
      cases hge : firstEmptyGe (classicalStreet α t) (α ⟨t, ht⟩) with
      | none =>
        rw [classicalStep_of_eq_none hge] at h₁ h₂
        exact classicalStreet_injective α t h₁ h₂
      | some k =>
        rw [classicalStep_of_eq_some hge] at h₁ h₂
        by_cases h1 : j₁ = k <;> by_cases h2 : j₂ = k
        · exact h1.trans h2.symm
        · subst h1; rw [Function.update_self, Option.some.injEq] at h₁; subst h₁
          rw [Function.update_of_ne h2] at h₂
          exact absurd (classicalStreet_lt_step α t h₂) (lt_irrefl t)
        · subst h2; rw [Function.update_self, Option.some.injEq] at h₂; subst h₂
          rw [Function.update_of_ne h1] at h₁
          exact absurd (classicalStreet_lt_step α t h₁) (lt_irrefl t)
        · rw [Function.update_of_ne h1] at h₁; rw [Function.update_of_ne h2] at h₂
          exact classicalStreet_injective α t h₁ h₂
    · rw [classicalStreet_succ_of_ge α (Nat.not_lt.mp ht)] at h₁ h₂
      exact classicalStreet_injective α t h₁ h₂

private theorem classicalStreet_pref_le {n : ℕ} (α : Fin n → Fin n) :
    ∀ t {j c : Fin n}, classicalStreet α t j = some c → α c ≤ j
  | 0, _, _, h => by simp at h
  | t + 1, j, c, h => by
    by_cases ht : t < n
    · rw [classicalStreet_succ_of_lt α ht] at h
      cases hge : firstEmptyGe (classicalStreet α t) (α ⟨t, ht⟩) with
      | none =>
        rw [classicalStep_of_eq_none hge] at h
        exact classicalStreet_pref_le α t h
      | some k =>
        rw [classicalStep_of_eq_some hge] at h
        by_cases hjk : j = k
        · subst hjk; rw [Function.update_self, Option.some.injEq] at h; subst h
          exact (firstEmptyGe_eq_some_iff.mp hge).1
        · rw [Function.update_of_ne hjk] at h
          exact classicalStreet_pref_le α t h
    · rw [classicalStreet_succ_of_ge α (Nat.not_lt.mp ht)] at h
      exact classicalStreet_pref_le α t h

private theorem classicalStreet_lt_of_empty {n : ℕ} (α : Fin n → Fin n) :
    ∀ t {j u c : Fin n},
      classicalStreet α t u = none → classicalStreet α t j = some c → α c ≤ u → j < u
  | 0, _, _, _, _, hj, _ => by simp at hj
  | t + 1, j, u, c, hu, hj, hcu => by
    by_cases ht : t < n
    · rw [classicalStreet_succ_of_lt α ht] at hu hj
      cases hge : firstEmptyGe (classicalStreet α t) (α ⟨t, ht⟩) with
      | none =>
        rw [classicalStep_of_eq_none hge] at hu hj
        exact classicalStreet_lt_of_empty α t hu hj hcu
      | some k =>
        rw [classicalStep_of_eq_some hge] at hu hj
        have huk : u ≠ k := by rintro rfl; simp at hu
        rw [Function.update_of_ne huk] at hu
        by_cases hjk : j = k
        · subst hjk; rw [Function.update_self, Option.some.injEq] at hj; subst hj
          obtain ⟨_, _, hmin⟩ := firstEmptyGe_eq_some_iff.mp hge
          by_contra hnotlt
          have his := hmin u hcu (lt_of_le_of_ne (not_lt.mp hnotlt) huk)
          simp [hu] at his
        · rw [Function.update_of_ne hjk] at hj
          exact classicalStreet_lt_of_empty α t hu hj hcu
    · rw [classicalStreet_succ_of_ge α (Nat.not_lt.mp ht)] at hu hj
      exact classicalStreet_lt_of_empty α t hu hj hcu

/-- `IsClassicalParking α` holds iff every spot is occupied at step `n`. -/
theorem isClassicalParking_iff_forall_isSome {n : ℕ} (α : Fin n → Fin n) :
    IsClassicalParking α ↔ ∀ j : Fin n, (classicalStreet α n j).isSome = true := by
  have hsum : ∀ m ≤ n,
      (Finset.univ.filter fun j : Fin n ↦ (classicalStreet α m j).isSome).card =
        (Finset.univ.filter fun c : Fin n ↦
          c.1 < m ∧ (firstEmptyGe (classicalStreet α c.1) (α c)).isSome = true).card := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih =>
      have hmlt : m < n := Nat.lt_of_succ_le hm
      rw [card_classicalOccupied_succ α hmlt, ih (Nat.le_of_succ_le hm)]
      by_cases hs : (firstEmptyGe (classicalStreet α m) (α ⟨m, hmlt⟩)).isSome = true
      · simp only [hs, ↓reduceIte]
        have hins : (Finset.univ.filter fun c : Fin n ↦
            c.1 < m + 1 ∧ (firstEmptyGe (classicalStreet α c.1) (α c)).isSome = true) =
          insert ⟨m, hmlt⟩ (Finset.univ.filter fun c : Fin n ↦
            c.1 < m ∧ (firstEmptyGe (classicalStreet α c.1) (α c)).isSome = true) := by
          ext c
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
          constructor
          · rintro ⟨hlt, hc⟩
            rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hlt) with heq | hlt'
            · left; exact Fin.ext heq
            · right; exact ⟨hlt', hc⟩
          · rintro (rfl | ⟨hlt, hc⟩)
            · exact ⟨Nat.lt_succ_self m, hs⟩
            · exact ⟨Nat.lt_succ_of_lt hlt, hc⟩
        rw [hins, Finset.card_insert_of_notMem]
        simp
      · simp only [hs, Bool.false_eq_true, ↓reduceIte, add_zero]
        congr 1
        ext c
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨fun ⟨hlt, hc⟩ ↦ ⟨Nat.lt_succ_of_lt hlt, hc⟩, fun ⟨hlt, hc⟩ ↦ ⟨?_, hc⟩⟩
        rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hlt) with heq | hlt'
        · exfalso
          have hce : c = ⟨m, hmlt⟩ := Fin.ext heq
          subst hce
          exact hs hc
        · exact hlt'
  have hn := hsum n le_rfl
  simp only [Fin.is_lt, true_and] at hn
  have hiff_univ : ∀ P : Fin n → Prop, [DecidablePred P] →
      ((∀ x : Fin n, P x) ↔ (Finset.univ.filter P).card = n) := by
    intro P _
    constructor
    · intro hP
      have heq : Finset.univ.filter P = Finset.univ := by ext x; simp [hP x]
      rw [heq, Finset.card_fin]
    · intro hcard x
      have heq : Finset.univ.filter P = Finset.univ :=
        Finset.eq_of_subset_of_card_le (Finset.filter_subset P Finset.univ) (by simp [hcard])
      have hx : x ∈ Finset.univ.filter P := by rw [heq]; exact Finset.mem_univ x
      exact (Finset.mem_filter.mp hx).2
  rw [isClassicalParking_iff, hiff_univ, hiff_univ, hn]

/-- `IsMVPParkingFunction α` holds iff every spot is occupied at step `n`. -/
theorem isMVPParkingFunction_iff_forall_isSome {n : ℕ} (α : Fin n → Fin n) :
    IsMVPParkingFunction α ↔ ∀ j : Fin n, (mvpStreet α n j).isSome = true := by
  rw [← isClassicalParking_iff_isMVPParkingFunction, isClassicalParking_iff_forall_isSome]
  exact forall_congr' fun j ↦ by
    have := classicalOccupied_eq_mvpOccupied α n j
    simpa using congrArg (· = true) this

/-- Equivalence between operational classical parking and `Combinatorics.IsParkingFunction`. -/
theorem isClassicalParking_iff_isParkingFunction {n : ℕ} (α : Fin n → Fin n) :
    IsClassicalParking α ↔ Combinatorics.IsParkingFunction α := by
  constructor
  · intro hcl
    rw [Combinatorics.isParkingFunction_iff]
    intro k
    have hall := (isClassicalParking_iff_forall_isSome α).mp hcl
    choose car hcar using fun j : Fin n ↦ Option.isSome_iff_exists.mp (hall j)
    have hinj : Function.Injective car := fun j₁ j₂ heq ↦
      classicalStreet_injective α n (hcar j₁) (heq ▸ hcar j₂)
    have hsub : (Finset.univ.filter fun j : Fin n ↦ j ≤ k).image car ⊆
        Finset.univ.filter fun i : Fin n ↦ α i ≤ k := by
      intro c hc
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hc
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (classicalStreet_pref_le α n (hcar j)).trans (Finset.mem_filter.mp hj).2⟩
    have hcard_le : k.1 + 1 = ((Finset.univ.filter fun j : Fin n ↦ j ≤ k).image car).card := by
      rw [Finset.card_image_of_injective _ hinj]
      have hset : (Finset.univ.filter fun j : Fin n ↦ j ≤ k) = Finset.Iic k := by
        ext j; simp
      rw [hset, Fin.card_Iic]
    exact hcard_le ▸ Finset.card_le_card hsub
  · intro hpf
    by_contra hnot
    rw [isClassicalParking_iff, not_forall] at hnot
    obtain ⟨c, hc⟩ := hnot
    rw [Bool.not_eq_true, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none,
      firstEmptyGe_eq_none_iff] at hc
    have htail_ne : (Finset.univ.filter fun m : Fin n ↦
        ∀ j : Fin n, m ≤ j → (classicalStreet α c.1 j).isSome = true).Nonempty :=
      ⟨α c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩⟩
    let j₀ := (Finset.univ.filter fun m : Fin n ↦
      ∀ j : Fin n, m ≤ j → (classicalStreet α c.1 j).isSome = true).min' htail_ne
    have hj₀ : ∀ j : Fin n, j₀ ≤ j → (classicalStreet α c.1 j).isSome = true :=
      (Finset.mem_filter.mp (Finset.min'_mem _ htail_ne)).2
    have hj₀_le_pref : j₀ ≤ α c :=
      Finset.min'_le _ (α c) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩)
    rcases Nat.eq_zero_or_pos j₀.1 with hj0 | hjpos
    · have hall : ∀ j : Fin n, (classicalStreet α c.1 j).isSome = true := fun j ↦
        hj₀ j (Fin.le_def.mpr (by omega))
      have hset_univ : (Finset.univ.filter fun j : Fin n ↦
          (classicalStreet α c.1 j).isSome = true) = Finset.univ := by
        ext j; simp [hall j]
      have hcard : (Finset.univ.filter fun j : Fin n ↦
          (classicalStreet α c.1 j).isSome = true).card = n := by
        rw [hset_univ, Finset.card_fin]
      have hle := card_classicalOccupied_le α c.isLt.le
      omega
    · have hlt_n : j₀.1 - 1 < n := by omega
      let u : Fin n := ⟨j₀.1 - 1, hlt_n⟩
      have hu_lt : u < j₀ := Fin.lt_def.mpr (by change j₀.1 - 1 < j₀.1; omega)
      have hu_not : ¬ ∀ j : Fin n, u ≤ j → (classicalStreet α c.1 j).isSome = true := fun hu ↦
        not_le_of_gt hu_lt (Finset.min'_le _ u (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩))
      have hu_none : classicalStreet α c.1 u = none := by
        cases hsu : classicalStreet α c.1 u with
        | none => rfl
        | some d =>
          exfalso; apply hu_not
          intro j huj
          rcases eq_or_lt_of_le huj with rfl | hlt
          · simp [hsu]
          · exact hj₀ j (Fin.le_def.mpr (by
              have hlt' : j₀.1 - 1 < j.1 := Fin.lt_def.mp hlt; omega))
      choose car hcar using fun j : {j : Fin n // j₀ ≤ j} ↦
        Option.isSome_iff_exists.mp (hj₀ j.1 j.2)
      have hinj : Function.Injective car := fun j₁ j₂ heq ↦
        Subtype.ext (classicalStreet_injective α c.1 (hcar j₁) (heq ▸ hcar j₂))
      let tailCars : Finset (Fin n) := Finset.univ.image car
      have hnotmem_c : c ∉ tailCars := by
        intro hmem
        obtain ⟨j, _, heq⟩ := Finset.mem_image.mp hmem
        exact lt_irrefl c.1 (classicalStreet_lt_step α c.1 (heq ▸ hcar j))
      have hsub_ge : insert c tailCars ⊆ Finset.univ.filter fun i : Fin n ↦ j₀ ≤ α i := by
        intro x hx
        rw [Finset.mem_insert] at hx
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ x, ?_⟩
        rcases hx with rfl | hx
        · exact hj₀_le_pref
        · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
          by_contra hlt
          rw [not_le] at hlt
          have hle_u : α (car j) ≤ u :=
            Fin.le_def.mpr (by
              have hlt' : (α (car j)).1 < j₀.1 := Fin.lt_def.mp hlt
              change (α (car j)).1 ≤ j₀.1 - 1; omega)
          have hj_lt_u : j.1 < u := classicalStreet_lt_of_empty α c.1 hu_none (hcar j) hle_u
          exact not_le_of_gt (hj_lt_u.trans hu_lt) j.2
      have hcard_tail : tailCars.card = n - j₀.1 := by
        rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_subtype]
        have hset : (Finset.univ.filter fun j : Fin n ↦ j₀ ≤ j) = Finset.Ici j₀ := by
          ext j; simp
        rw [hset, Fin.card_Ici]
      have hcard_ge : n - j₀.1 + 1 ≤ (Finset.univ.filter fun i : Fin n ↦ j₀ ≤ α i).card := by
        calc n - j₀.1 + 1 = (insert c tailCars).card := by
              rw [Finset.card_insert_of_notMem hnotmem_c, hcard_tail]
          _ ≤ (Finset.univ.filter fun i : Fin n ↦ j₀ ≤ α i).card := Finset.card_le_card hsub_ge
      have hexcess := (Combinatorics.isParkingFunction_iff_excess_le_zero α).mp hpf j₀
      rw [Combinatorics.excess_def] at hexcess
      omega

/-- A preference vector `α : Fin n → Fin n` is an MVP parking function if and only if it satisfies
`Combinatorics.IsParkingFunction α`. -/
theorem isMVPParkingFunction_iff_isParkingFunction {n : ℕ} (α : Fin n → Fin n) :
    IsMVPParkingFunction α ↔ Combinatorics.IsParkingFunction α :=
  (isClassicalParking_iff_isMVPParkingFunction α).symm.trans
    (isClassicalParking_iff_isParkingFunction α)

/-- Set equality $\mathrm{MVP}_n = \mathrm{PF}_n$ on `Finset (Fin n → Fin n)`. -/
theorem mvpParkingFunctions_eq_parkingFunctions (n : ℕ) :
    mvpParkingFunctions n = Combinatorics.parkingFunctions n := by
  ext α
  rw [mem_mvpParkingFunctions, Combinatorics.mem_parkingFunctions,
    isMVPParkingFunction_iff_isParkingFunction]

/-- Konheim–Weiss enumeration for MVP parking functions: $|\mathrm{MVP}_n| = (n + 1)^{n - 1}$. -/
theorem card_mvpParkingFunctions (n : ℕ) :
    (mvpParkingFunctions n).card = (n + 1) ^ (n - 1) := by
  rw [mvpParkingFunctions_eq_parkingFunctions, Combinatorics.card_parkingFunctions]

/-- Nondecreasing rearrangement characterization of MVP parking functions: letting
$b_i(\alpha) = \alpha(\mathrm{sort}(\alpha)(i))$, we have $\alpha \in \mathrm{MVP}_n$ iff
$b_i(\alpha) \le i$ for all $i$. -/
theorem isMVPParkingFunction_iff_comp_sort_le {n : ℕ} (α : Fin n → Fin n) :
    IsMVPParkingFunction α ↔ ∀ i : Fin n, α (Tuple.sort α i) ≤ i :=
  (isMVPParkingFunction_iff_isParkingFunction α).trans
    (Combinatorics.isParkingFunction_iff_comp_sort_le α)

/-- Permutation-bound characterization of MVP parking functions: $\alpha \in \mathrm{MVP}_n$ iff
there exists $\sigma \in \mathfrak{S}_n$ with $\alpha(\sigma(i)) \le i$ for all $i$. -/
theorem isMVPParkingFunction_iff_exists_perm_le {n : ℕ} (α : Fin n → Fin n) :
    IsMVPParkingFunction α ↔ ∃ σ : Equiv.Perm (Fin n), ∀ i : Fin n, α (σ i) ≤ i :=
  (isMVPParkingFunction_iff_isParkingFunction α).trans
    (Combinatorics.isParkingFunction_iff_exists_perm_le α)

end Papers.arxiv_2207_13041
