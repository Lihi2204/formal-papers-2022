module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Hossein Hojjat, Philipp Rümmer, "OptiRica: Towards an Efficient Optimizing Horn Solver",
arXiv:2211.12229 (EPTCS 373, 2022, pp. 35-43, DOI 10.4204/EPTCS.373.4),
https://arxiv.org/abs/2211.12229. Original paper copyright (c) 2022 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Set.Card
public import Papers.arxiv_2211_12229.OptLattice

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases

/-!
# Example 1: Square-Free Subset Optimization over `{0, 1, ..., 16}`

Formalization of Example 1 and Listing 1 from Section 2.2 of Hossein Hojjat
and Philipp Rümmer, *OptiRica: Towards an Efficient Optimizing Horn Solver* (`arXiv:2211.12229`,
EPTCS 373, 2022, pp. 35–43):

Consider the powerset lattice of `{0, 1, ..., 16}` (represented canonically on the complete
lattice `Set (Fin 17)`), with objective function `s ↦ ∑ x : Fin 17, if x ∈ s then x.val else 0`
and feasibility predicate `s ↦ ∀ x ∈ s, ∀ y ∈ s, y.val ≠ x.val * x.val` (no element and its
square are both contained in `s`). We prove:

1. `squareFreeFeasible` is downward closed (`isLowerSet_squareFreeFeasible`) and the element-sum
   objective is monotone (`monotone_setSum`), yielding the concrete optimization lattice
   `squaresOptLattice : OptLattice (Set (Fin 17)) ℕ`.
2. **Exact classification of all 4 maximal feasible subsets**
   (`maximalFeasibleSet_squaresOptLattice_eq`):
   - `{3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15}` (sum `108`),
   - `{4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15}` (sum `114`),
   - `{2, 3, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16}` (sum `122`),
   - `{2, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16}` (sum `128`).
   Hence there are exactly `4` maximal feasible objects
   (`ncard_maximalFeasibleSet_squaresOptLattice`), matching Listing 1 line 222.
3. **Unique optimum** (`optimalSet_squaresOptLattice_eq`):
   the unique optimal subset is `{2, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16}` with maximum sum
   `128`, matching Listing 1 lines 224–226.

## Main declarations

- `Papers.arxiv_2211_12229.SquaresExample.squareFreeFeasible`,
  `Papers.arxiv_2211_12229.SquaresExample.isLowerSet_squareFreeFeasible`
- `Papers.arxiv_2211_12229.SquaresExample.setSum`,
  `Papers.arxiv_2211_12229.SquaresExample.monotone_setSum`
- `Papers.arxiv_2211_12229.SquaresExample.squaresOptLattice`
- `Papers.arxiv_2211_12229.SquaresExample.sol₁`,
  `Papers.arxiv_2211_12229.SquaresExample.sol₂`,
  `Papers.arxiv_2211_12229.SquaresExample.sol₃`,
  `Papers.arxiv_2211_12229.SquaresExample.optSol`
- `Papers.arxiv_2211_12229.SquaresExample.maximalFeasibleSet_squaresOptLattice_eq`,
  `Papers.arxiv_2211_12229.SquaresExample.ncard_maximalFeasibleSet_squaresOptLattice`
- `Papers.arxiv_2211_12229.SquaresExample.optimalSet_squaresOptLattice_eq`,
  `Papers.arxiv_2211_12229.SquaresExample.isOptimal_optSol`,
  `Papers.arxiv_2211_12229.SquaresExample.setSum_optSol`

## Source correspondence

- `main.tex` (arXiv:2211.12229 / EPTCS 373):
  - Section 2.2, Example 1 & Listing 1 (`\label{lst:squares}`, lines 188–227):
    `squaresOptLattice`, `maximalFeasibleSet_squaresOptLattice_eq`,
    `ncard_maximalFeasibleSet_squaresOptLattice`, `optimalSet_squaresOptLattice_eq`.

## Formalization Notes

None. See `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2211_12229.SquaresExample

/-- A subset `s ⊆ {0, …, 16}` is square-free feasible if it contains no element `x` together with
its square `x * x`. -/
def squareFreeFeasible (s : Set (Fin 17)) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, y.val ≠ x.val * x.val

/-- Definitional equality for `squareFreeFeasible`. -/
theorem squareFreeFeasible_def (s : Set (Fin 17)) :
    squareFreeFeasible s = (∀ x ∈ s, ∀ y ∈ s, y.val ≠ x.val * x.val) := rfl

@[simp, grind =]
lemma squareFreeFeasible_iff {s : Set (Fin 17)} :
    squareFreeFeasible s ↔ ∀ x ∈ s, ∀ y ∈ s, y.val ≠ x.val * x.val := Iff.rfl

/-- `squareFreeFeasible` is downward closed under set inclusion. -/
theorem isLowerSet_squareFreeFeasible :
    IsLowerSet {s : Set (Fin 17) | squareFreeFeasible s} :=
  fun _ _ hsub ht x hx y hy ↦ ht x (hsub hx) y (hsub hy)

/-- Objective function assigning to `s ⊆ {0, …, 16}` the sum of the natural-number values of its
elements. -/
noncomputable def setSum (s : Set (Fin 17)) : ℕ :=
  ∑ x : Fin 17, by classical exact if x ∈ s then x.val else 0

/-- Definitional equality for `setSum` on a coerced `Finset (Fin 17)`. -/
theorem setSum_coe (s : Finset (Fin 17)) : setSum (s : Set (Fin 17)) = ∑ x ∈ s, x.val := by
  classical
  simp [setSum, Finset.sum_ite_mem]

/-- `setSum` is monotone with respect to subset inclusion. -/
theorem monotone_setSum : Monotone setSum := by
  intro s t hsub
  classical
  refine Finset.sum_le_sum fun x _ ↦ ?_
  by_cases hx : x ∈ s
  · simp [hx, hsub hx]
  · simp [hx]

/-- The powerset optimization lattice on `{0, …, 16}` scored by element sum and filtered by
`squareFreeFeasible`. -/
noncomputable def squaresOptLattice : OptLattice (Set (Fin 17)) ℕ :=
  (OptLattice.powerset (α := Fin 17)).withScore setSum monotone_setSum
    |>.filter {s | squareFreeFeasible s} isLowerSet_squareFreeFeasible

@[simp, grind =]
lemma mem_squaresOptLattice_feasible_iff {s : Set (Fin 17)} :
    s ∈ squaresOptLattice.feasible ↔ squareFreeFeasible s := by
  simp [squaresOptLattice]

@[simp, grind =]
lemma squaresOptLattice_obj (s : Set (Fin 17)) :
    squaresOptLattice.obj s = setSum s := rfl

/-- Maximal feasible solution 1: `{3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15}` (sum `108`). -/
def sol₁Finset : Finset (Fin 17) :=
  {3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15}

/-- Maximal feasible solution 2: `{4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15}` (sum `114`). -/
def sol₂Finset : Finset (Fin 17) :=
  {4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15}

/-- Maximal feasible solution 3: `{2, 3, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16}` (sum `122`). -/
def sol₃Finset : Finset (Fin 17) :=
  {2, 3, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16}

/-- Optimal feasible solution: `{2, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16}` (sum `128`). -/
def optSolFinset : Finset (Fin 17) :=
  {2, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16}

/-- Set view of maximal feasible solution 1. -/
def sol₁ : Set (Fin 17) := sol₁Finset

/-- Set view of maximal feasible solution 2. -/
def sol₂ : Set (Fin 17) := sol₂Finset

/-- Set view of maximal feasible solution 3. -/
def sol₃ : Set (Fin 17) := sol₃Finset

/-- Set view of the unique optimal feasible solution
`{2, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16}`. -/
def optSol : Set (Fin 17) := optSolFinset

/-- Exact sum of `sol₁` is `108`. -/
theorem setSum_sol₁ : setSum sol₁ = 108 := by
  rw [sol₁, setSum_coe]; decide

/-- Exact sum of `sol₂` is `114`. -/
theorem setSum_sol₂ : setSum sol₂ = 114 := by
  rw [sol₂, setSum_coe]; decide

/-- Exact sum of `sol₃` is `122`. -/
theorem setSum_sol₃ : setSum sol₃ = 122 := by
  rw [sol₃, setSum_coe]; decide

/-- The maximum element sum attained by `optSol` is `128`. -/
theorem setSum_optSol : setSum optSol = 128 := by
  rw [optSol, setSum_coe]; decide

private lemma squareFreeFeasible_iff_constraints (s : Set (Fin 17)) :
    squareFreeFeasible s ↔
      (0 : Fin 17) ∉ s ∧ (1 : Fin 17) ∉ s ∧
      ¬((2 : Fin 17) ∈ s ∧ (4 : Fin 17) ∈ s) ∧
      ¬((3 : Fin 17) ∈ s ∧ (9 : Fin 17) ∈ s) ∧
      ¬((4 : Fin 17) ∈ s ∧ (16 : Fin 17) ∈ s) := by
  constructor
  · intro h
    refine ⟨fun h0 ↦ h 0 h0 0 h0 (by decide),
            fun h1 ↦ h 1 h1 1 h1 (by decide),
            fun ⟨h2, h4⟩ ↦ h 2 h2 4 h4 (by decide),
            fun ⟨h3, h9⟩ ↦ h 3 h3 9 h9 (by decide),
            fun ⟨h4, h16⟩ ↦ h 4 h4 16 h16 (by decide)⟩
  · rintro ⟨h0, h1, h24, h39, h416⟩ x hx y hy heq
    fin_cases x <;> fin_cases y <;> simp_all

private lemma isMaximalFeasible_of_constraints {s : Set (Fin 17)}
    (hs : squareFreeFeasible s)
    (hins : ∀ a : Fin 17, a ∉ s → ¬ squareFreeFeasible (insert a s)) :
    squaresOptLattice.IsMaximalFeasible s := by
  refine ⟨by simpa using hs, fun t hlt ht ↦ ?_⟩
  obtain ⟨a, hat, has⟩ := Set.exists_of_ssubset hlt
  have hsub : insert a s ⊆ t := Set.insert_subset hat hlt.le
  exact hins a has (isLowerSet_squareFreeFeasible hsub (by simpa using ht))

/-- `sol₁` is maximal feasible in `squaresOptLattice`. -/
theorem isMaximalFeasible_sol₁ : squaresOptLattice.IsMaximalFeasible sol₁ := by
  apply isMaximalFeasible_of_constraints
  · rw [squareFreeFeasible_iff_constraints]; simp [sol₁, sol₁Finset]
  · intro a ha; rw [squareFreeFeasible_iff_constraints]
    fin_cases a <;> simp_all [sol₁, sol₁Finset]

/-- `sol₂` is maximal feasible in `squaresOptLattice`. -/
theorem isMaximalFeasible_sol₂ : squaresOptLattice.IsMaximalFeasible sol₂ := by
  apply isMaximalFeasible_of_constraints
  · rw [squareFreeFeasible_iff_constraints]; simp [sol₂, sol₂Finset]
  · intro a ha; rw [squareFreeFeasible_iff_constraints]
    fin_cases a <;> simp_all [sol₂, sol₂Finset]

/-- `sol₃` is maximal feasible in `squaresOptLattice`. -/
theorem isMaximalFeasible_sol₃ : squaresOptLattice.IsMaximalFeasible sol₃ := by
  apply isMaximalFeasible_of_constraints
  · rw [squareFreeFeasible_iff_constraints]; simp [sol₃, sol₃Finset]
  · intro a ha; rw [squareFreeFeasible_iff_constraints]
    fin_cases a <;> simp_all [sol₃, sol₃Finset]

/-- `optSol` is maximal feasible in `squaresOptLattice`. -/
theorem isMaximalFeasible_optSol : squaresOptLattice.IsMaximalFeasible optSol := by
  apply isMaximalFeasible_of_constraints
  · rw [squareFreeFeasible_iff_constraints]; simp [optSol, optSolFinset]
  · intro a ha; rw [squareFreeFeasible_iff_constraints]
    fin_cases a <;> simp_all [optSol, optSolFinset]

/-- Every square-free feasible subset of `{0, …, 16}` is contained in at least one of the four
maximal feasible solutions. -/
theorem subset_one_of_four {s : Set (Fin 17)} (hs : squareFreeFeasible s) :
    s ⊆ sol₁ ∨ s ⊆ sol₂ ∨ s ⊆ sol₃ ∨ s ⊆ optSol := by
  rw [squareFreeFeasible_iff_constraints] at hs
  obtain ⟨h0, h1, h24, h39, h416⟩ := hs
  by_cases h4 : (4 : Fin 17) ∈ s
  · have h2 : (2 : Fin 17) ∉ s := fun h2 ↦ h24 ⟨h2, h4⟩
    have h16 : (16 : Fin 17) ∉ s := fun h16 ↦ h416 ⟨h4, h16⟩
    by_cases h3 : (3 : Fin 17) ∈ s
    · have h9 : (9 : Fin 17) ∉ s := fun h9 ↦ h39 ⟨h3, h9⟩
      left
      intro x hx
      fin_cases x <;> simp_all [sol₁, sol₁Finset]
    · right; left
      intro x hx
      fin_cases x <;> simp_all [sol₂, sol₂Finset]
  · by_cases h3 : (3 : Fin 17) ∈ s
    · have h9 : (9 : Fin 17) ∉ s := fun h9 ↦ h39 ⟨h3, h9⟩
      right; right; left
      intro x hx
      fin_cases x <;> simp_all [sol₃, sol₃Finset]
    · right; right; right
      intro x hx
      fin_cases x <;> simp_all [optSol, optSolFinset]

/-- Complete classification of the maximal feasible objects of `squaresOptLattice`: there are
precisely four maximal feasible subsets (`sol₁`, `sol₂`, `sol₃`, `optSol`). -/
theorem maximalFeasibleSet_squaresOptLattice_eq :
    squaresOptLattice.maximalFeasibleSet = {sol₁, sol₂, sol₃, optSol} := by
  ext s
  simp only [OptLattice.mem_maximalFeasibleSet_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hs
    have hfeas : squareFreeFeasible s := by simpa using hs.1
    rcases subset_one_of_four hfeas with h | h | h | h
    · left
      exact ((squaresOptLattice.isMaximalFeasible_iff_forall_le.mp hs).2 sol₁
        isMaximalFeasible_sol₁.1 h).symm
    · right; left
      exact ((squaresOptLattice.isMaximalFeasible_iff_forall_le.mp hs).2 sol₂
        isMaximalFeasible_sol₂.1 h).symm
    · right; right; left
      exact ((squaresOptLattice.isMaximalFeasible_iff_forall_le.mp hs).2 sol₃
        isMaximalFeasible_sol₃.1 h).symm
    · right; right; right
      exact ((squaresOptLattice.isMaximalFeasible_iff_forall_le.mp hs).2 optSol
        isMaximalFeasible_optSol.1 h).symm
  · rintro (rfl | rfl | rfl | rfl)
    · exact isMaximalFeasible_sol₁
    · exact isMaximalFeasible_sol₂
    · exact isMaximalFeasible_sol₃
    · exact isMaximalFeasible_optSol

/-- The four maximal feasible solutions of `squaresOptLattice` are pairwise distinct, so the
number of maximal feasible objects is `4`. -/
theorem ncard_maximalFeasibleSet_squaresOptLattice :
    squaresOptLattice.maximalFeasibleSet.ncard = 4 := by
  rw [maximalFeasibleSet_squaresOptLattice_eq]
  have h12 : sol₁ ≠ sol₂ := fun h ↦ by
    have : (3 : Fin 17) ∈ sol₂ := h ▸ by simp [sol₁, sol₁Finset]
    simp [sol₂, sol₂Finset] at this
  have h13 : sol₁ ≠ sol₃ := fun h ↦ by
    have : (4 : Fin 17) ∈ sol₃ := h ▸ by simp [sol₁, sol₁Finset]
    simp [sol₃, sol₃Finset] at this
  have h14 : sol₁ ≠ optSol := fun h ↦ by
    have : (4 : Fin 17) ∈ optSol := h ▸ by simp [sol₁, sol₁Finset]
    simp [optSol, optSolFinset] at this
  have h23 : sol₂ ≠ sol₃ := fun h ↦ by
    have : (4 : Fin 17) ∈ sol₃ := h ▸ by simp [sol₂, sol₂Finset]
    simp [sol₃, sol₃Finset] at this
  have h24 : sol₂ ≠ optSol := fun h ↦ by
    have : (4 : Fin 17) ∈ optSol := h ▸ by simp [sol₂, sol₂Finset]
    simp [optSol, optSolFinset] at this
  have h34 : sol₃ ≠ optSol := fun h ↦ by
    have : (3 : Fin 17) ∈ optSol := h ▸ by simp [sol₃, sol₃Finset]
    simp [optSol, optSolFinset] at this
  rw [Set.ncard_insert_of_notMem (by simp [h12, h13, h14]),
      Set.ncard_insert_of_notMem (by simp [h23, h24]),
      Set.ncard_insert_of_notMem (by simp [h34]),
      Set.ncard_singleton]

/-- `optSol = {2, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16}` is optimal in `squaresOptLattice`. -/
theorem isOptimal_optSol : squaresOptLattice.IsOptimal optSol := by
  rw [squaresOptLattice.isOptimal_iff_forall_maximalFeasible]
  refine ⟨isMaximalFeasible_optSol, fun m hm ↦ ?_⟩
  rw [maximalFeasibleSet_squaresOptLattice_eq] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · simp [setSum_sol₁, setSum_optSol]
  · simp [setSum_sol₂, setSum_optSol]
  · simp [setSum_sol₃, setSum_optSol]
  · exact le_rfl

/-- `optSol` is the unique optimal feasible object in `squaresOptLattice`. -/
theorem optimalSet_squaresOptLattice_eq :
    squaresOptLattice.optimalSet = {optSol} := by
  ext s
  simp only [OptLattice.mem_optimalSet_iff, Set.mem_singleton_iff]
  constructor
  · intro hs
    have hmem : s ∈ squaresOptLattice.maximalFeasibleSet := hs.1
    rw [maximalFeasibleSet_squaresOptLattice_eq] at hmem
    have hobj : squaresOptLattice.obj s = 128 := by
      rw [squaresOptLattice.obj_eq_of_isOptimal hs isOptimal_optSol]
      exact setSum_optSol
    rcases hmem with rfl | rfl | rfl | rfl
    · exfalso; simp [setSum_sol₁] at hobj
    · exfalso; simp [setSum_sol₂] at hobj
    · exfalso; simp [setSum_sol₃] at hobj
    · rfl
  · rintro rfl
    exact isOptimal_optSol

end Papers.arxiv_2211_12229.SquaresExample
