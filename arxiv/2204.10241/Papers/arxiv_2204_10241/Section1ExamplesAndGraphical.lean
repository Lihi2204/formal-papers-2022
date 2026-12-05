module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir Gurvich, Mariya Naumova, "On
   Nash-Solvability of Finite Two-Person Tight Vector Game Forms", arXiv:2204.10241 (v1),
   https://arxiv.org/abs/2204.10241. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_10241.Section1TightGameForms
public import PaperLib.Combinatorics.Digraph.Basic
public import PaperLib.Combinatorics.Digraph.Components

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Section 1: Concrete Examples, NE-A vs. NE-B Separation, and Graphical Game Structures

This module formalizes Subsections 1.3, 1.6 (separation remarks on NE-A and NE-B), and 1.7 of
Vladimir Gurvich and Mariya Naumova, *On Nash-Solvability of Finite Two-Person Tight Vector Game
Forms* (`arXiv:2204.10241v1`):

- **Subsection 1.3 (`gameFormG1`–`gameFormG9`)**: the nine finite two-person game forms of
  Figure 1, tightness of `g₁`–`g₆` versus non-tightness of `g₇`–`g₉`, basic (inclusion-minimal)
  strategies in `g₁`–`g₉`, injectivity of player support maps across all nine forms, and
  rectangularity / simple-situation classifications.
- **Subsection 1.6 (`IsNEA` vs. `IsNEB`)**: lexicographically safe strategies `IsLexSafeRow` and
  `IsLexSafeCol`, the induced Nash equilibrium subsets `IsNEA` and `IsNEB`, payoff equality in
  zero-sum games, coincidence on a tight game with a unique Nash equilibrium (`gameFormG1`), and
  disjointness of `IsNEA` and `IsNEB` together with failure of the lexicographically safe pair
  `(x₀, y₀)` to be a Nash equilibrium (`gameFormG3`).
- **Subsection 1.7 (Outcome merging, DGGS, MSDGGS, and Washburn–Gurvich backward induction)**:
  preservation of tightness and solvability under outcome merging `π : O → O'`, deterministic
  graphical multi-stage game structures `GraphicalGameStructure V`, stationary strategy spaces
  `AliceGraphicalStrategy` and `BobGraphicalStrategy`, the terminal-versus-lasso play trichotomy,
  normal-form game forms `msdggsGameForm` and `dggsGameForm`, non-realizability of transient SCCs,
  and the Washburn–Gurvich backward induction theorem establishing win-lose solvability,
  tightness, and Nash-solvability of both `msdggsGameForm` and `dggsGameForm`.

## Main declarations

- `Papers.«arxiv-2204.10241».gameFormG1` .. `Papers.«arxiv-2204.10241».gameFormG9`
- `Papers.«arxiv-2204.10241».IsLexSafeRow`, `Papers.«arxiv-2204.10241».IsLexSafeCol`,
  `Papers.«arxiv-2204.10241».IsNEA`, `Papers.«arxiv-2204.10241».IsNEB`
- `Papers.«arxiv-2204.10241».IsTight.map_outcomes`,
  `Papers.«arxiv-2204.10241».IsWinLoseSolvable.map_outcomes`,
  `Papers.«arxiv-2204.10241».IsZeroSumSolvable.map_outcomes`,
  `Papers.«arxiv-2204.10241».IsNashSolvable.map_outcomes`
- `Papers.«arxiv-2204.10241».GraphicalGameStructure`,
  `Papers.«arxiv-2204.10241».AliceGraphicalStrategy`,
  `Papers.«arxiv-2204.10241».BobGraphicalStrategy`,
  `Papers.«arxiv-2204.10241».graphicalStep`, `Papers.«arxiv-2204.10241».graphicalPlay`,
  `Papers.«arxiv-2204.10241».msdggsGameForm`, `Papers.«arxiv-2204.10241».dggsGameForm`,
  `Papers.«arxiv-2204.10241».IsTransientSCC`
- `Papers.«arxiv-2204.10241».isWinLoseSolvable_msdggsGameForm`,
  `Papers.«arxiv-2204.10241».isTight_msdggsGameForm`,
  `Papers.«arxiv-2204.10241».isNashSolvable_msdggsGameForm`,
  `Papers.«arxiv-2204.10241».isWinLoseSolvable_dggsGameForm`,
  `Papers.«arxiv-2204.10241».isTight_dggsGameForm`,
  `Papers.«arxiv-2204.10241».isNashSolvable_dggsGameForm`
-/

@[expose] public section

namespace Papers.arxiv_2204_10241

open Finset Function

/-! ### Subsection 1.3: Concrete Game Forms `g₁`–`g₉` -/

section ExamplesFigure1

/-- Game form `g₁` of Figure 1 (`2 × 2` with 3 outcomes; Section 1.3, lines 270–278). -/
def gameFormG1 (i j : Fin 2) : Fin 3 :=
  match i.1, j.1 with
  | 0, 0 | 0, 1 => 0
  | 1, 0 => 1
  | 1, 1 => 2
  | _, _ => 0

/-- Game form `g₂` of Figure 1 (`2 × 4` with 4 outcomes; Section 1.3, lines 280–290). -/
def gameFormG2 (i : Fin 2) (j : Fin 4) : Fin 4 :=
  match i.1, j.1 with
  | 0, 0 | 0, 1 => 0
  | 0, 2 | 0, 3 => 1
  | 1, 0 | 1, 2 => 2
  | 1, 1 | 1, 3 => 3
  | _, _ => 0

/-- Game form `g₃` of Figure 1 (`3 × 3` symmetric tight form with 3 outcomes; Section 1.3,
lines 292–301). -/
def gameFormG3 (i j : Fin 3) : Fin 3 :=
  match i.1, j.1 with
  | 0, 0 | 0, 1 | 1, 0 => 0
  | 1, 1 | 1, 2 | 2, 1 => 1
  | 0, 2 | 2, 0 | 2, 2 => 2
  | _, _ => 0

/-- Game form `g₄` of Figure 1 (`3 × 3` tight form with 4 outcomes; Section 1.3,
lines 306–316). -/
def gameFormG4 (i j : Fin 3) : Fin 4 :=
  match i.1, j.1 with
  | 0, 0 | 0, 1 | 1, 0 | 1, 1 => 0
  | 1, 2 | 2, 1 | 2, 2 => 1
  | 0, 2 => 2
  | 2, 0 => 3
  | _, _ => 0

/-- Game form `g₅` of Figure 1 (`4 × 4` tight form with 6 outcomes; Section 1.3,
lines 319–330). -/
def gameFormG5 (i j : Fin 4) : Fin 6 :=
  match i.1, j.1 with
  | 0, 0 | 0, 2 | 2, 0 | 2, 2 => 0
  | 0, 1 | 0, 3 | 3, 1 | 3, 3 => 1
  | 1, 0 | 1, 3 | 3, 0 => 2
  | 1, 1 | 1, 2 | 2, 1 => 3
  | 2, 3 => 4
  | 3, 2 => 5
  | _, _ => 0

/-- Game form `g₆` of Figure 1 (`2 × 2` tight form with 2 outcomes; Section 1.3,
lines 333–342). -/
def gameFormG6 (i j : Fin 2) : Fin 2 :=
  match i.1, j.1 with
  | 0, 0 | 0, 1 | 1, 0 => 0
  | 1, 1 => 1
  | _, _ => 0

/-- Game form `g₇` of Figure 1 (`2 × 2` non-tight matching-pennies form; Section 1.3,
lines 347–356). -/
def gameFormG7 (i j : Fin 2) : Fin 2 :=
  match i.1, j.1 with
  | 0, 0 | 1, 1 => 0
  | 0, 1 | 1, 0 => 1
  | _, _ => 0

/-- Game form `g₈` of Figure 1 (`2 × 3` rectangular non-tight form; Section 1.3,
lines 359–369). -/
def gameFormG8 (i : Fin 2) (j : Fin 3) : Fin 4 :=
  match i.1, j.1 with
  | 0, 0 | 0, 1 => 0
  | 0, 2 => 1
  | 1, 0 | 1, 2 => 2
  | 1, 1 => 3
  | _, _ => 0

/-- Game form `g₉` of Figure 1 (`3 × 3` rectangular non-tight form; Section 1.3,
lines 372–382). -/
def gameFormG9 (i j : Fin 3) : Fin 5 :=
  match i.1, j.1 with
  | 0, 0 | 0, 1 => 0
  | 0, 2 | 1, 2 => 1
  | 2, 1 | 2, 2 => 2
  | 1, 0 | 2, 0 => 3
  | 1, 1 => 4
  | _, _ => 0

private lemma isTight_of_forall_fin {m n : ℕ} {O : Type*} {g : Fin m → Fin n → O}
    (h : ∀ φ : Fin m → Fin n, ∃ y : Fin n, ∀ x : Fin m, ∃ x' : Fin m, g x' (φ x') = g x y) :
    IsTight g :=
  isTight_iff_isTightJJA.mpr fun φ ↦ by
    obtain ⟨y, hy⟩ := h φ
    exact ⟨y, by rintro o ⟨x, rfl⟩; obtain ⟨x', hx'⟩ := hy x; exact ⟨x', hx'⟩⟩

private lemma isTight_of_forall_fin4 {O : Type*} {g : Fin 4 → Fin 4 → O}
    (h : ∀ a b c d : Fin 4, ∃ y : Fin 4, ∀ x : Fin 4,
      ∃ x' : Fin 4, g x' (![a, b, c, d] x') = g x y) :
    IsTight g :=
  isTight_of_forall_fin fun φ ↦ by
    obtain ⟨y, hy⟩ := h (φ 0) (φ 1) (φ 2) (φ 3)
    refine ⟨y, fun x ↦ ?_⟩
    obtain ⟨x', hx'⟩ := hy x
    have hφ : ![φ 0, φ 1, φ 2, φ 3] x' = φ x' := by fin_cases x' <;> rfl
    exact ⟨x', hφ ▸ hx'⟩

private lemma isBasicRow_of_fin {m n : ℕ} {O : Type*} {g : Fin m → Fin n → O} (x : Fin m)
    (h : ∀ x' : Fin m, (∀ y : Fin n, ∃ y' : Fin n, g x y' = g x' y) →
      ∀ y : Fin n, ∃ y' : Fin n, g x' y' = g x y) :
    IsBasicRow g x := by
  rw [isBasicRow_iff]
  rintro x' ⟨hsub, hnot⟩
  apply hnot
  rintro o ⟨y, rfl⟩
  exact h x' (fun y₀ ↦ hsub ⟨y₀, rfl⟩) y

private lemma isBasicCol_of_fin {m n : ℕ} {O : Type*} {g : Fin m → Fin n → O} (y : Fin n)
    (h : ∀ y' : Fin n, (∀ x : Fin m, ∃ x' : Fin m, g x' y = g x y') →
      ∀ x : Fin m, ∃ x' : Fin m, g x' y' = g x y) :
    IsBasicCol g y := by
  rw [isBasicCol_iff]
  rintro y' ⟨hsub, hnot⟩
  apply hnot
  rintro o ⟨x, rfl⟩
  exact h y' (fun x₀ ↦ hsub ⟨x₀, rfl⟩) x

private lemma injective_rowSupport_of_fin {m n : ℕ} {O : Type*} {g : Fin m → Fin n → O}
    (h : ∀ x₁ x₂ : Fin m,
      (∀ y : Fin n, ∃ y' : Fin n, g x₁ y' = g x₂ y) →
      (∀ y : Fin n, ∃ y' : Fin n, g x₂ y' = g x₁ y) → x₁ = x₂) :
    Function.Injective (rowSupport g) := fun x₁ x₂ heq ↦
  h x₁ x₂ (fun y ↦ by rw [← mem_rowSupport_iff, heq, mem_rowSupport_iff]; exact ⟨y, rfl⟩)
    (fun y ↦ by rw [← mem_rowSupport_iff, ← heq, mem_rowSupport_iff]; exact ⟨y, rfl⟩)

private lemma injective_colSupport_of_fin {m n : ℕ} {O : Type*} {g : Fin m → Fin n → O}
    (h : ∀ y₁ y₂ : Fin n,
      (∀ x : Fin m, ∃ x' : Fin m, g x' y₁ = g x y₂) →
      (∀ x : Fin m, ∃ x' : Fin m, g x' y₂ = g x y₁) → y₁ = y₂) :
    Function.Injective (colSupport g) := fun y₁ y₂ heq ↦
  h y₁ y₂ (fun x ↦ by rw [← mem_colSupport_iff, heq, mem_colSupport_iff]; exact ⟨x, rfl⟩)
    (fun x ↦ by rw [← mem_colSupport_iff, ← heq, mem_colSupport_iff]; exact ⟨x, rfl⟩)

/-- Game form `g₁` is tight (Section 1.3, lines 386, 451). -/
theorem isTight_gameFormG1 : IsTight gameFormG1 := isTight_of_forall_fin (by decide)

/-- Game form `g₂` is tight (Section 1.3, lines 386, 451). -/
theorem isTight_gameFormG2 : IsTight gameFormG2 := isTight_of_forall_fin (by decide)

/-- Game form `g₃` is tight (Section 1.3, lines 386, 451). -/
theorem isTight_gameFormG3 : IsTight gameFormG3 := isTight_of_forall_fin (by decide)

/-- Game form `g₄` is tight (Section 1.3, lines 386, 451). -/
theorem isTight_gameFormG4 : IsTight gameFormG4 := isTight_of_forall_fin (by decide)

/-- Game form `g₅` is tight (Section 1.3, lines 386, 451). -/
theorem isTight_gameFormG5 : IsTight gameFormG5 := isTight_of_forall_fin4 (by decide)

/-- Game form `g₆` is tight (Section 1.3, lines 386, 451). -/
theorem isTight_gameFormG6 : IsTight gameFormG6 := isTight_of_forall_fin (by decide)

/-- Game form `g₇` is not tight (Section 1.3, lines 386, 452). -/
theorem not_isTight_gameFormG7 : ¬ IsTight gameFormG7 := by
  intro h
  obtain ⟨o, ⟨i, hi⟩, ⟨j, hj⟩⟩ := h (fun i ↦ i) (fun j ↦ j + 1)
  fin_cases i <;> fin_cases j <;> revert o hi hj <;> decide

/-- Game form `g₈` is not tight (Section 1.3, lines 386, 452). -/
theorem not_isTight_gameFormG8 : ¬ IsTight gameFormG8 := by
  intro h
  let φ : Fin 2 → Fin 3 := fun i ↦ match i.1 with | 0 => 2 | _ => 1
  let ψ : Fin 3 → Fin 2 := fun j ↦ match j.1 with | 0 => 0 | 1 => 0 | _ => 1
  obtain ⟨o, ⟨i, hi⟩, ⟨j, hj⟩⟩ := h φ ψ
  have hne : gameFormG8 i (φ i) ≠ gameFormG8 (ψ j) j := by
    fin_cases i <;> fin_cases j <;> decide
  exact hne (hi.trans hj.symm)

/-- Game form `g₉` is not tight (Section 1.3, lines 386, 452). -/
theorem not_isTight_gameFormG9 : ¬ IsTight gameFormG9 := by
  intro h
  let φ : Fin 3 → Fin 3 := fun i ↦ match i.1 with | 0 => 2 | 1 => 1 | _ => 0
  let ψ : Fin 3 → Fin 3 := fun j ↦ match j.1 with | 0 => 0 | 1 => 0 | _ => 2
  obtain ⟨o, ⟨i, hi⟩, ⟨j, hj⟩⟩ := h φ ψ
  have hne : gameFormG9 i (φ i) ≠ gameFormG9 (ψ j) j := by
    fin_cases i <;> fin_cases j <;> decide
  exact hne (hi.trans hj.symm)

/-- Alice's first strategy `0` in `g₆` is basic (Section 1.4, line 397). -/
theorem isBasicRow_gameFormG6_zero : IsBasicRow gameFormG6 0 :=
  isBasicRow_of_fin 0 (by decide)

/-- Alice's second strategy `1` in `g₆` is not basic, since `g₆(0) = {0} ⊂ {0, 1} = g₆(1)`
(Section 1.4, line 397). -/
theorem not_isBasicRow_gameFormG6_one : ¬ IsBasicRow gameFormG6 1 := by
  rw [isBasicRow_iff]; push Not
  refine ⟨0, ⟨?_, ?_⟩⟩
  · rintro o ⟨j, rfl⟩; fin_cases j <;> exact ⟨0, rfl⟩
  · intro hsub; obtain ⟨j, hj⟩ := hsub ⟨1, rfl⟩; fin_cases j <;> simp [gameFormG6] at hj

/-- Bob's first strategy `0` in `g₆` is basic (Section 1.4, line 397). -/
theorem isBasicCol_gameFormG6_zero : IsBasicCol gameFormG6 0 :=
  isBasicCol_of_fin 0 (by decide)

/-- Bob's second strategy `1` in `g₆` is not basic, since `g₆(0) = {0} ⊂ {0, 1} = g₆(1)`
(Section 1.4, line 397). -/
theorem not_isBasicCol_gameFormG6_one : ¬ IsBasicCol gameFormG6 1 := by
  rw [isBasicCol_iff]; push Not
  refine ⟨0, ⟨?_, ?_⟩⟩
  · rintro o ⟨i, rfl⟩; fin_cases i <;> exact ⟨0, rfl⟩
  · intro hsub; obtain ⟨i, hi⟩ := hsub ⟨1, rfl⟩; fin_cases i <;> simp [gameFormG6] at hi

/-- Under literal inclusion-maximality (`IsMaximalSupportRow`), Alice's strategy `0` in `g₆` is
not selected because `g₆(0) = {0} ⊂ {0, 1} = g₆(1)` (Section 1.4, lines 396–397). -/
theorem not_isMaximalSupportRow_gameFormG6_zero : ¬ IsMaximalSupportRow gameFormG6 0 := by
  rw [isMaximalSupportRow_iff]; push Not
  refine ⟨1, ⟨?_, ?_⟩⟩
  · rintro o ⟨j, rfl⟩; fin_cases j <;> exact ⟨0, rfl⟩
  · intro hsub; obtain ⟨j, hj⟩ := hsub ⟨1, rfl⟩; fin_cases j <;> simp [gameFormG6] at hj

/-- Under literal inclusion-maximality (`IsMaximalSupportRow`), Alice's strategy `1` in `g₆` is
maximal, opposite to the paper's minimal-support usage (Section 1.4, lines 396–397). -/
theorem isMaximalSupportRow_gameFormG6_one : IsMaximalSupportRow gameFormG6 1 := by
  rw [isMaximalSupportRow_iff]
  intro x' hsub
  fin_cases x'
  · obtain ⟨j, hj⟩ := hsub.1 ⟨1, rfl⟩; fin_cases j <;> simp [gameFormG6] at hj
  · exact hsub.2 subset_rfl

/-- Under literal inclusion-maximality (`IsMaximalSupportCol`), Bob's strategy `0` in `g₆` is
not selected because `g₆(0) = {0} ⊂ {0, 1} = g₆(1)` (Section 1.4, lines 396–397). -/
theorem not_isMaximalSupportCol_gameFormG6_zero : ¬ IsMaximalSupportCol gameFormG6 0 := by
  rw [isMaximalSupportCol_iff]; push Not
  refine ⟨1, ⟨?_, ?_⟩⟩
  · rintro o ⟨i, rfl⟩; fin_cases i <;> exact ⟨0, rfl⟩
  · intro hsub; obtain ⟨i, hi⟩ := hsub ⟨1, rfl⟩; fin_cases i <;> simp [gameFormG6] at hi

/-- Under literal inclusion-maximality (`IsMaximalSupportCol`), Bob's strategy `1` in `g₆` is
maximal, opposite to the paper's minimal-support usage (Section 1.4, lines 396–397). -/
theorem isMaximalSupportCol_gameFormG6_one : IsMaximalSupportCol gameFormG6 1 := by
  rw [isMaximalSupportCol_iff]
  intro y' hsub
  fin_cases y'
  · obtain ⟨i, hi⟩ := hsub.1 ⟨1, rfl⟩; fin_cases i <;> simp [gameFormG6] at hi
  · exact hsub.2 subset_rfl

/-- All strategies of Alice and Bob in `g₁, g₂, g₃, g₄, g₅, g₇, g₈, g₉` are basic
(Section 1.4, line 398). -/
theorem forall_isBasic_gameForms :
    (∀ i, IsBasicRow gameFormG1 i) ∧ (∀ j, IsBasicCol gameFormG1 j) ∧
    (∀ i, IsBasicRow gameFormG2 i) ∧ (∀ j, IsBasicCol gameFormG2 j) ∧
    (∀ i, IsBasicRow gameFormG3 i) ∧ (∀ j, IsBasicCol gameFormG3 j) ∧
    (∀ i, IsBasicRow gameFormG4 i) ∧ (∀ j, IsBasicCol gameFormG4 j) ∧
    (∀ i, IsBasicRow gameFormG5 i) ∧ (∀ j, IsBasicCol gameFormG5 j) ∧
    (∀ i, IsBasicRow gameFormG7 i) ∧ (∀ j, IsBasicCol gameFormG7 j) ∧
    (∀ i, IsBasicRow gameFormG8 i) ∧ (∀ j, IsBasicCol gameFormG8 j) ∧
    (∀ i, IsBasicRow gameFormG9 i) ∧ (∀ j, IsBasicCol gameFormG9 j) :=
  ⟨fun i ↦ isBasicRow_of_fin i (by revert i; decide),
   fun j ↦ isBasicCol_of_fin j (by revert j; decide),
   fun i ↦ isBasicRow_of_fin i (by revert i; decide),
   fun j ↦ isBasicCol_of_fin j (by revert j; decide),
   fun i ↦ isBasicRow_of_fin i (by revert i; decide),
   fun j ↦ isBasicCol_of_fin j (by revert j; decide),
   fun i ↦ isBasicRow_of_fin i (by revert i; decide),
   fun j ↦ isBasicCol_of_fin j (by revert j; decide),
   fun i ↦ isBasicRow_of_fin i (by revert i; decide),
   fun j ↦ isBasicCol_of_fin j (by revert j; decide),
   fun i ↦ isBasicRow_of_fin i (by revert i; decide),
   fun j ↦ isBasicCol_of_fin j (by revert j; decide),
   fun i ↦ isBasicRow_of_fin i (by revert i; decide),
   fun j ↦ isBasicCol_of_fin j (by revert j; decide),
   fun i ↦ isBasicRow_of_fin i (by revert i; decide),
   fun j ↦ isBasicCol_of_fin j (by revert j; decide)⟩

/-- Distinct strategies of Alice have distinct supports in `g₁`–`g₆, g₈, g₉`, whereas in `g₇`
both rows have identical support `{o₁, o₂}` (Section 1.4, line 399). -/
theorem injective_rowSupport_gameForms :
    Function.Injective (rowSupport gameFormG1) ∧
    Function.Injective (rowSupport gameFormG2) ∧
    Function.Injective (rowSupport gameFormG3) ∧
    Function.Injective (rowSupport gameFormG4) ∧
    Function.Injective (rowSupport gameFormG5) ∧
    Function.Injective (rowSupport gameFormG6) ∧
    rowSupport gameFormG7 0 = rowSupport gameFormG7 1 ∧
    Function.Injective (rowSupport gameFormG8) ∧
    Function.Injective (rowSupport gameFormG9) :=
  ⟨injective_rowSupport_of_fin (by decide), injective_rowSupport_of_fin (by decide),
   injective_rowSupport_of_fin (by decide), injective_rowSupport_of_fin (by decide),
   injective_rowSupport_of_fin (by decide), injective_rowSupport_of_fin (by decide),
   Set.ext fun o ↦ ⟨fun ⟨j, hj⟩ ↦ ⟨j + 1, by fin_cases j <;> simpa [gameFormG7] using hj⟩,
     fun ⟨j, hj⟩ ↦ ⟨j + 1, by fin_cases j <;> simpa [gameFormG7] using hj⟩⟩,
   injective_rowSupport_of_fin (by decide), injective_rowSupport_of_fin (by decide)⟩

/-- Distinct strategies of Bob have distinct supports in `g₁`–`g₆, g₈, g₉`, whereas in `g₇`
both columns have identical support `{o₁, o₂}` (Section 1.4, line 399). -/
theorem injective_colSupport_gameForms :
    Function.Injective (colSupport gameFormG1) ∧
    Function.Injective (colSupport gameFormG2) ∧
    Function.Injective (colSupport gameFormG3) ∧
    Function.Injective (colSupport gameFormG4) ∧
    Function.Injective (colSupport gameFormG5) ∧
    Function.Injective (colSupport gameFormG6) ∧
    colSupport gameFormG7 0 = colSupport gameFormG7 1 ∧
    Function.Injective (colSupport gameFormG8) ∧
    Function.Injective (colSupport gameFormG9) :=
  ⟨injective_colSupport_of_fin (by decide), injective_colSupport_of_fin (by decide),
   injective_colSupport_of_fin (by decide), injective_colSupport_of_fin (by decide),
   injective_colSupport_of_fin (by decide), injective_colSupport_of_fin (by decide),
   Set.ext fun o ↦ ⟨fun ⟨i, hi⟩ ↦ ⟨i + 1, by fin_cases i <;> simpa [gameFormG7] using hi⟩,
     fun ⟨i, hi⟩ ↦ ⟨i + 1, by fin_cases i <;> simpa [gameFormG7] using hi⟩⟩,
   injective_colSupport_of_fin (by decide), injective_colSupport_of_fin (by decide)⟩

/-- Game form `g₁` is rectangular (Section 1.4, lines 403, 419). -/
theorem isRectangular_gameFormG1 : IsRectangular gameFormG1 :=
  fun i j ↦ isSimpleSituation_iff_forall_eq.mpr (by revert i j; decide)

/-- Game form `g₂` is rectangular (Section 1.4, lines 403, 419). -/
theorem isRectangular_gameFormG2 : IsRectangular gameFormG2 :=
  fun i j ↦ isSimpleSituation_iff_forall_eq.mpr (by revert i j; decide)

/-- Game form `g₈` is rectangular (Section 1.4, lines 403, 419). -/
theorem isRectangular_gameFormG8 : IsRectangular gameFormG8 :=
  fun i j ↦ isSimpleSituation_iff_forall_eq.mpr (by revert i j; decide)

/-- Game form `g₉` is rectangular (Section 1.4, lines 403, 419). -/
theorem isRectangular_gameFormG9 : IsRectangular gameFormG9 :=
  fun i j ↦ isSimpleSituation_iff_forall_eq.mpr (by revert i j; decide)

/-- No situation of `g₇` is simple (Section 1.4, line 405). -/
theorem not_isSimpleSituation_gameFormG7 (i j : Fin 2) :
    ¬ IsSimpleSituation gameFormG7 i j := by
  rw [isSimpleSituation_iff_forall_eq]; revert i j; decide

/-- In `g₃`, a situation `(i, j)` is simple iff it is off the main diagonal `i ≠ j`
(Section 1.4, line 406). -/
theorem isSimpleSituation_gameFormG3_iff (i j : Fin 3) :
    IsSimpleSituation gameFormG3 i j ↔ i ≠ j :=
  isSimpleSituation_iff_forall_eq.trans (by revert i j; decide)

/-- In `g₄`, every situation except the central situation `(1, 1)` is simple
(Section 1.4, line 407). -/
theorem isSimpleSituation_gameFormG4_iff (i j : Fin 3) :
    IsSimpleSituation gameFormG4 i j ↔ ¬(i = 1 ∧ j = 1) :=
  isSimpleSituation_iff_forall_eq.trans (by revert i j; decide)

/-- In `g₆`, every situation except `(1, 1)` (with outcome `o₂`) is simple
(Section 1.4, line 408). -/
theorem isSimpleSituation_gameFormG6_iff (i j : Fin 2) :
    IsSimpleSituation gameFormG6 i j ↔ ¬(i = 1 ∧ j = 1) :=
  isSimpleSituation_iff_forall_eq.trans (by revert i j; decide)

end ExamplesFigure1

/-! ### Subsection 1.6: NE-A vs. NE-B Separation Properties -/

section NEASeparation

variable {X Y O : Type*}

/-- Alice's strategy `x₀` is **lexicographically safe** for `(g, rA)` if for every strategy `x`
with distinct support, at the worst `rA`-value `v` where `g(x₀)` and `g(x)` differ, `g(x)`
contains an outcome of value `v` outside `g(x₀)` while `g(x₀)` contains no outcome of value `≤ v`
outside `g(x)` (Section 1.6, lines 559–563). -/
def IsLexSafeRow (g : X → Y → O) (rA : O → ℝ) (x₀ : X) : Prop :=
  ∀ x : X, rowSupport g x₀ = rowSupport g x ∨
    ∃ v : ℝ, (∃ o ∈ rowSupport g x, o ∉ rowSupport g x₀ ∧ rA o = v) ∧
      ∀ o ∈ rowSupport g x₀, o ∉ rowSupport g x → v < rA o

/-- Characterization of `IsLexSafeRow`. -/
@[simp, grind =]
theorem isLexSafeRow_iff {g : X → Y → O} {rA : O → ℝ} {x₀ : X} :
    IsLexSafeRow g rA x₀ ↔
      ∀ x : X, rowSupport g x₀ = rowSupport g x ∨
        ∃ v : ℝ, (∃ o ∈ rowSupport g x, o ∉ rowSupport g x₀ ∧ rA o = v) ∧
          ∀ o ∈ rowSupport g x₀, o ∉ rowSupport g x → v < rA o :=
  Iff.rfl

/-- Bob's strategy `y₀` is **lexicographically safe** for `(g, rB)` if it is lexicographically
safe for Alice in the transposed game form (Section 1.6, lines 565–566). -/
def IsLexSafeCol (g : X → Y → O) (rB : O → ℝ) (y₀ : Y) : Prop :=
  IsLexSafeRow (fun y x ↦ g x y) rB y₀

/-- Characterization of `IsLexSafeCol`. -/
@[simp, grind =]
theorem isLexSafeCol_iff {g : X → Y → O} {rB : O → ℝ} {y₀ : Y} :
    IsLexSafeCol g rB y₀ ↔ IsLexSafeRow (fun y x ↦ g x y) rB y₀ :=
  Iff.rfl

/-- Every lexicographically safe strategy of Alice is basic. -/
theorem IsLexSafeRow.isBasicRow {g : X → Y → O} {rA : O → ℝ} {x₀ : X}
    (h : IsLexSafeRow g rA x₀) : IsBasicRow g x₀ := by
  rw [isBasicRow_iff]
  rintro x ⟨hsub, hnot⟩
  rcases h x with heq | ⟨_, ⟨o, hox, hnot₀, _⟩, _⟩
  · exact hnot (heq ▸ Set.Subset.rfl)
  · exact hnot₀ (hsub hox)

/-- Every lexicographically safe strategy of Bob is basic. -/
theorem IsLexSafeCol.isBasicCol {g : X → Y → O} {rB : O → ℝ} {y₀ : Y}
    (h : IsLexSafeCol g rB y₀) : IsBasicCol g y₀ :=
  h.isBasicRow

/-- Set predicate **NE-A**: Nash equilibria `(x₀, y)` whose Alice strategy `x₀` is
lexicographically safe for `(g, rA)` (Section 1.6, lines 558–566). -/
def IsNEA (g : X → Y → O) (rA rB : O → ℝ) (x : X) (y : Y) : Prop :=
  IsLexSafeRow g rA x ∧ IsNashEquilibrium g rA rB x y

/-- Characterization of `IsNEA`. -/
@[simp, grind =]
theorem isNEA_iff {g : X → Y → O} {rA rB : O → ℝ} {x : X} {y : Y} :
    IsNEA g rA rB x y ↔ IsLexSafeRow g rA x ∧ IsNashEquilibrium g rA rB x y :=
  Iff.rfl

/-- Set predicate **NE-B**: Nash equilibria `(x, y₀)` whose Bob strategy `y₀` is
lexicographically safe for `(g, rB)` (Section 1.6, lines 565–566). -/
def IsNEB (g : X → Y → O) (rA rB : O → ℝ) (x : X) (y : Y) : Prop :=
  IsLexSafeCol g rB y ∧ IsNashEquilibrium g rA rB x y

/-- Characterization of `IsNEB`. -/
@[simp, grind =]
theorem isNEB_iff {g : X → Y → O} {rA rB : O → ℝ} {x : X} {y : Y} :
    IsNEB g rA rB x y ↔ IsLexSafeCol g rB y ∧ IsNashEquilibrium g rA rB x y :=
  Iff.rfl

/-- In any zero-sum game `(g, rA, -rA)`, any `(x, y)` in `NE-A` and `(x', y')` in `NE-B` yield the
same payoff `rA (g x y) = rA (g x' y')` (Section 1.6, line 567). -/
theorem zeroSum_eq_payoff_of_isNEA_isNEB {g : X → Y → O} {rA : O → ℝ}
    {x x' : X} {y y' : Y}
    (hA : IsNEA g rA (fun o ↦ -rA o) x y) (hB : IsNEB g rA (fun o ↦ -rA o) x' y') :
    rA (g x y) = rA (g x' y') := by
  have hs₁ := isZeroSumSaddlePoint_iff_isNashEquilibrium.mpr hA.2
  have hs₂ := isZeroSumSaddlePoint_iff_isNashEquilibrium.mpr hB.2
  exact le_antisymm ((hs₁.2 y').trans (hs₂.1 x)) ((hs₂.2 y).trans (hs₁.1 x'))

/-- On the tight game form `gameFormG1`, the reward pair `rA = rB = (0, 2, 1)` admits a unique
Nash equilibrium `(1, 0)`, on which `IsNEA` and `IsNEB` coincide (Section 1.6, lines 568–569). -/
theorem exists_unique_isNashEquilibrium_nea_eq_neb :
    ∃ rA rB : Fin 3 → ℝ,
      (∃! p : Fin 2 × Fin 2, IsNashEquilibrium gameFormG1 rA rB p.1 p.2) ∧
      ∀ x y : Fin 2, IsNEA gameFormG1 rA rB x y ↔ IsNEB gameFormG1 rA rB x y := by
  let r : Fin 3 → ℝ := fun o ↦ match o.1 with | 0 => 0 | 1 => 2 | _ => 1
  have huniq : ∀ x y : Fin 2, IsNashEquilibrium gameFormG1 r r x y → x = 1 ∧ y = 0 := by
    intro x y hNE
    fin_cases x <;> fin_cases y
    · have h := hNE.1 1; simp [gameFormG1, r] at h; linarith
    · have h := hNE.1 1; simp [gameFormG1, r] at h; linarith
    · exact ⟨rfl, rfl⟩
    · have h := hNE.2 0; simp [gameFormG1, r] at h
  have hlexA : IsLexSafeRow gameFormG1 r 1 := by
    intro x; fin_cases x
    · right; refine ⟨0, ⟨0, ⟨0, rfl⟩, ?_, rfl⟩, ?_⟩
      · rintro ⟨j, hj⟩; fin_cases j <;> simp [gameFormG1] at hj
      · rintro o ⟨j, rfl⟩ _; fin_cases j <;> norm_num [gameFormG1, r]
    · exact Or.inl rfl
  have hlexB : IsLexSafeCol gameFormG1 r 0 := by
    intro y; fin_cases y
    · exact Or.inl rfl
    · right; refine ⟨1, ⟨2, ⟨1, rfl⟩, ?_, rfl⟩, ?_⟩
      · rintro ⟨i, hi⟩; fin_cases i <;> simp [gameFormG1] at hi
      · rintro o ⟨i, rfl⟩ hnot; fin_cases i
        · exact (hnot ⟨0, rfl⟩).elim
        · norm_num [gameFormG1, r]
  refine ⟨r, r, ⟨(1, 0), ⟨fun z ↦ by fin_cases z <;> simp [gameFormG1, r],
    fun z ↦ by fin_cases z <;> simp [gameFormG1, r]⟩, fun ⟨x, y⟩ h ↦ ?_⟩, fun x y ↦ ?_⟩
  · obtain ⟨rfl, rfl⟩ := huniq x y h; rfl
  · constructor
    · rintro ⟨_, hNE⟩; obtain ⟨rfl, rfl⟩ := huniq x y hNE; exact ⟨hlexB, hNE⟩
    · rintro ⟨_, hNE⟩; obtain ⟨rfl, rfl⟩ := huniq x y hNE; exact ⟨hlexA, hNE⟩

/-- On the tight game form `gameFormG3`, with `rA = rB = (1, 0, 2)`, Alice has unique
lexicographically safe strategy `x₀ = 0`, Bob has unique lexicographically safe strategy `y₀ = 0`,
`IsNEA` and `IsNEB` are disjoint, and `(x₀, y₀)` is not a Nash equilibrium
(Section 1.6, lines 570–574). -/
theorem exists_disjoint_nea_neb_not_isNashEquilibrium :
    ∃ (rA rB : Fin 3 → ℝ) (x₀ y₀ : Fin 3),
      (∀ x, IsLexSafeRow gameFormG3 rA x ↔ x = x₀) ∧
      (∀ y, IsLexSafeCol gameFormG3 rB y ↔ y = y₀) ∧
      (∀ x y, ¬ (IsNEA gameFormG3 rA rB x y ∧ IsNEB gameFormG3 rA rB x y)) ∧
      ¬ IsNashEquilibrium gameFormG3 rA rB x₀ y₀ := by
  let r : Fin 3 → ℝ := fun o ↦ match o.1 with | 0 => 1 | 1 => 0 | _ => 2
  have hlex0 : IsLexSafeRow gameFormG3 r 0 := by
    intro x; fin_cases x
    · exact Or.inl rfl
    · right; refine ⟨0, ⟨1, ⟨1, rfl⟩, ?_, rfl⟩, ?_⟩
      · rintro ⟨j, hj⟩; fin_cases j <;> simp [gameFormG3] at hj
      · rintro o ⟨j, rfl⟩ _; fin_cases j <;> norm_num [gameFormG3, r]
    · right; refine ⟨0, ⟨1, ⟨1, rfl⟩, ?_, rfl⟩, ?_⟩
      · rintro ⟨j, hj⟩; fin_cases j <;> simp [gameFormG3] at hj
      · rintro o ⟨j, rfl⟩ _; fin_cases j <;> norm_num [gameFormG3, r]
  have hnot0 : (1 : Fin 3) ∉ rowSupport gameFormG3 0 := by
    rintro ⟨j, hj⟩; fin_cases j <;> simp [gameFormG3] at hj
  have hlex_iff : ∀ x : Fin 3, IsLexSafeRow gameFormG3 r x ↔ x = 0 := by
    intro x
    refine ⟨fun hx ↦ ?_, fun h ↦ h ▸ hlex0⟩
    fin_cases x
    · rfl
    · rcases hx 0 with heq | ⟨v, ⟨o, ⟨j, rfl⟩, _, hrov⟩, hgt⟩
      · exact absurd (injective_rowSupport_gameForms.2.2.1 heq) (by decide)
      · fin_cases j <;>
          (have hlt := hgt 1 ⟨1, rfl⟩ hnot0; rw [← hrov] at hlt; norm_num [gameFormG3, r] at hlt)
    · rcases hx 0 with heq | ⟨v, ⟨o, ⟨j, rfl⟩, hnot2, hrov⟩, hgt⟩
      · exact absurd (injective_rowSupport_gameForms.2.2.1 heq) (by decide)
      · fin_cases j
        · have hlt := hgt 1 ⟨1, rfl⟩ hnot0; rw [← hrov] at hlt; norm_num [gameFormG3, r] at hlt
        · have hlt := hgt 1 ⟨1, rfl⟩ hnot0; rw [← hrov] at hlt; norm_num [gameFormG3, r] at hlt
        · exact (hnot2 ⟨0, by decide⟩).elim
  have hsymm : (fun y x : Fin 3 ↦ gameFormG3 x y) = gameFormG3 := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hlexB_iff : ∀ y : Fin 3, IsLexSafeCol gameFormG3 r y ↔ y = 0 := fun y ↦ by
    rw [isLexSafeCol_iff, hsymm]; exact hlex_iff y
  have hnotNE00 : ¬ IsNashEquilibrium gameFormG3 r r 0 0 := fun hNE ↦ by
    have h := hNE.1 2; simp [gameFormG3, r] at h
  refine ⟨r, r, 0, 0, hlex_iff, hlexB_iff, ?_, hnotNE00⟩
  rintro x y ⟨⟨hx, hNE⟩, ⟨hy, _⟩⟩
  rw [hlex_iff] at hx; rw [hlexB_iff] at hy; subst hx hy
  exact hnotNE00 hNE

end NEASeparation

/-! ### Subsection 1.7: Outcome Merging, DGGS, MSDGGS, and Washburn–Gurvich Solvability -/

section OutcomeMergingAndGraphical

section OutcomeMerging

variable {X Y O O' : Type*}

/-- Merging outcomes along any map `π : O → O'` preserves tightness (Section 1.7, line 663). -/
theorem IsTight.map_outcomes {g : X → Y → O} (htight : IsTight g) (π : O → O') :
    IsTight (fun x y ↦ π (g x y)) := fun φ ψ ↦ by
  obtain ⟨o, ⟨x, hx⟩, ⟨y, hy⟩⟩ := htight φ ψ
  exact ⟨π o, ⟨x, congrArg π hx⟩, ⟨y, congrArg π hy⟩⟩

/-- Merging outcomes along any map `π : O → O'` preserves win-lose-solvability
(Section 1.7, lines 663–665). -/
theorem IsWinLoseSolvable.map_outcomes {g : X → Y → O} (h : IsWinLoseSolvable g) (π : O → O') :
    IsWinLoseSolvable (fun x y ↦ π (g x y)) := fun r hr ↦
  h (fun o ↦ r (π o)) (fun o ↦ hr (π o))

/-- Merging outcomes along any map `π : O → O'` preserves zero-sum-solvability. -/
theorem IsZeroSumSolvable.map_outcomes {g : X → Y → O} (h : IsZeroSumSolvable g) (π : O → O') :
    IsZeroSumSolvable (fun x y ↦ π (g x y)) := fun r ↦ h (fun o ↦ r (π o))

/-- Merging outcomes along any map `π : O → O'` preserves Nash-solvability. -/
theorem IsNashSolvable.map_outcomes {g : X → Y → O} (h : IsNashSolvable g) (π : O → O') :
    IsNashSolvable (fun x y ↦ π (g x y)) := fun rA rB ↦ h (fun o ↦ rA (π o)) (fun o ↦ rB (π o))

end OutcomeMerging

/-- A deterministic graphical multi-stage game structure on vertex set `V`: a digraph `D` whose
vertices partition into Alice's positions `V_A`, Bob's positions `V_B`, and terminal positions
`V_T` of out-degree zero (Section 1.7, lines 588–594). -/
structure GraphicalGameStructure (V : Type*) where
  /-- Underlying directed graph of positions and moves. -/
  D : Digraph V
  /-- Positions controlled by Alice. -/
  V_A : Set V
  /-- Positions controlled by Bob. -/
  V_B : Set V
  /-- Terminal positions of out-degree zero. -/
  V_T : Set V
  /-- Alice's and Bob's position sets are disjoint. -/
  disjoint_AB : Disjoint V_A V_B
  /-- Alice's and terminal position sets are disjoint. -/
  disjoint_AT : Disjoint V_A V_T
  /-- Bob's and terminal position sets are disjoint. -/
  disjoint_BT : Disjoint V_B V_T
  /-- The three position sets cover all vertices. -/
  union_eq_univ : V_A ∪ V_B ∪ V_T = Set.univ
  /-- A vertex is terminal iff it has no outgoing arcs. -/
  mem_V_T_iff : ∀ v : V, v ∈ V_T ↔ D.outNeighborSet v = ∅

/-- Stationary strategy of Alice assigning an outgoing move to every `v ∈ S.V_A`
(Section 1.7, lines 594–597). -/
abbrev AliceGraphicalStrategy {V : Type*} (S : GraphicalGameStructure V) : Type _ :=
  ∀ v : S.V_A, {w : V // S.D.Adj v.1 w}

/-- Stationary strategy of Bob assigning an outgoing move to every `v ∈ S.V_B`
(Section 1.7, lines 594–597). -/
abbrev BobGraphicalStrategy {V : Type*} (S : GraphicalGameStructure V) : Type _ :=
  ∀ v : S.V_B, {w : V // S.D.Adj v.1 w}

/-- Swapping the roles of Alice (`V_A`) and Bob (`V_B`) in a `GraphicalGameStructure`. -/
def GraphicalGameStructure.swap {V : Type*} (S : GraphicalGameStructure V) :
    GraphicalGameStructure V where
  D := S.D
  V_A := S.V_B
  V_B := S.V_A
  V_T := S.V_T
  disjoint_AB := S.disjoint_AB.symm
  disjoint_AT := S.disjoint_BT
  disjoint_BT := S.disjoint_AT
  union_eq_univ := by rw [Set.union_comm S.V_B S.V_A]; exact S.union_eq_univ
  mem_V_T_iff := S.mem_V_T_iff

/-- Every vertex belongs to `S.V_A`, `S.V_B`, or `S.V_T`. -/
theorem GraphicalGameStructure.mem_trichotomy {V : Type*} (S : GraphicalGameStructure V) (v : V) :
    v ∈ S.V_A ∨ v ∈ S.V_B ∨ v ∈ S.V_T := by
  have hv : v ∈ S.V_A ∪ S.V_B ∪ S.V_T := S.union_eq_univ.symm ▸ Set.mem_univ v
  rcases hv with (hvA | hvB) | hvT
  · exact Or.inl hvA
  · exact Or.inr (Or.inl hvB)
  · exact Or.inr (Or.inr hvT)

/-- Every vertex controlled by Alice has at least one outgoing arc. -/
theorem GraphicalGameStructure.nonempty_adj_of_mem_V_A {V : Type*} (S : GraphicalGameStructure V)
    {v : V} (hv : v ∈ S.V_A) : Nonempty {w : V // S.D.Adj v w} := by
  have hnotT : v ∉ S.V_T := Set.disjoint_left.mp S.disjoint_AT hv
  obtain ⟨w, hw⟩ := Set.nonempty_iff_ne_empty.mpr (mt (S.mem_V_T_iff v).mpr hnotT)
  exact ⟨⟨w, hw⟩⟩

/-- Every vertex controlled by Bob has at least one outgoing arc. -/
theorem GraphicalGameStructure.nonempty_adj_of_mem_V_B {V : Type*} (S : GraphicalGameStructure V)
    {v : V} (hv : v ∈ S.V_B) : Nonempty {w : V // S.D.Adj v w} :=
  S.swap.nonempty_adj_of_mem_V_A hv

instance {V : Type*} (S : GraphicalGameStructure V) : Nonempty (AliceGraphicalStrategy S) :=
  ⟨fun v ↦ Classical.choice (S.nonempty_adj_of_mem_V_A v.2)⟩

instance {V : Type*} (S : GraphicalGameStructure V) : Nonempty (BobGraphicalStrategy S) :=
  ⟨fun v ↦ Classical.choice (S.nonempty_adj_of_mem_V_B v.2)⟩

/-- One-step transition function induced by stationary strategies `(x, y)` on `S`: moves according
to `x` on `S.V_A`, according to `y` on `S.V_B`, and fixes `S.V_T` (Section 1.7, lines 599–602). -/
noncomputable def graphicalStep {V : Type*} (S : GraphicalGameStructure V)
    (x : AliceGraphicalStrategy S) (y : BobGraphicalStrategy S) (v : V) : V := by
  classical
  exact if hvA : v ∈ S.V_A then (x ⟨v, hvA⟩).1
    else if hvB : v ∈ S.V_B then (y ⟨v, hvB⟩).1
    else v

/-- `graphicalStep` on Alice's vertex `v ∈ S.V_A`. -/
theorem graphicalStep_of_mem_V_A {V : Type*} {S : GraphicalGameStructure V}
    (x : AliceGraphicalStrategy S) (y : BobGraphicalStrategy S) {v : V} (hv : v ∈ S.V_A) :
    graphicalStep S x y v = (x ⟨v, hv⟩).1 := by
  classical
  dsimp only [graphicalStep]; split_ifs; rfl

/-- `graphicalStep` on Bob's vertex `v ∈ S.V_B`. -/
theorem graphicalStep_of_mem_V_B {V : Type*} {S : GraphicalGameStructure V}
    (x : AliceGraphicalStrategy S) (y : BobGraphicalStrategy S) {v : V} (hv : v ∈ S.V_B) :
    graphicalStep S x y v = (y ⟨v, hv⟩).1 := by
  classical
  have hnotA : v ∉ S.V_A := Set.disjoint_right.mp S.disjoint_AB hv
  dsimp only [graphicalStep]; split_ifs; rfl

/-- `graphicalStep` fixes terminal vertices `v ∈ S.V_T`. -/
theorem graphicalStep_of_mem_V_T {V : Type*} {S : GraphicalGameStructure V}
    (x : AliceGraphicalStrategy S) (y : BobGraphicalStrategy S) {v : V} (hv : v ∈ S.V_T) :
    graphicalStep S x y v = v := by
  classical
  have hnotA : v ∉ S.V_A := Set.disjoint_right.mp S.disjoint_AT hv
  have hnotB : v ∉ S.V_B := Set.disjoint_right.mp S.disjoint_BT hv
  dsimp only [graphicalStep]; split_ifs; rfl

/-- At any non-terminal vertex `v ∉ S.V_T`, `graphicalStep S x y v` is an out-neighbor of `v`. -/
theorem adj_graphicalStep_of_not_mem_V_T {V : Type*} {S : GraphicalGameStructure V}
    (x : AliceGraphicalStrategy S) (y : BobGraphicalStrategy S) {v : V} (hv : v ∉ S.V_T) :
    S.D.Adj v (graphicalStep S x y v) := by
  rcases S.mem_trichotomy v with hvA | hvB | hvT
  · rw [graphicalStep_of_mem_V_A x y hvA]; exact (x ⟨v, hvA⟩).2
  · rw [graphicalStep_of_mem_V_B x y hvB]; exact (y ⟨v, hvB⟩).2
  · exact (hv hvT).elim

/-- The swapped structure `S.swap` induces the identical transition step when strategies are
swapped. -/
theorem graphicalStep_swap {V : Type*} (S : GraphicalGameStructure V)
    (x : AliceGraphicalStrategy S) (y : BobGraphicalStrategy S) (v : V) :
    graphicalStep S.swap y x v = graphicalStep S x y v := by
  rcases S.mem_trichotomy v with hvA | hvB | hvT
  · rw [graphicalStep_of_mem_V_B (S := S.swap) y x hvA, graphicalStep_of_mem_V_A x y hvA]; rfl
  · rw [graphicalStep_of_mem_V_A (S := S.swap) y x hvB, graphicalStep_of_mem_V_B x y hvB]; rfl
  · rw [graphicalStep_of_mem_V_T (S := S.swap) y x hvT, graphicalStep_of_mem_V_T x y hvT]

/-- The `k`-th vertex along the play starting at `v₀` under stationary strategies `(x, y)`
(Section 1.7, lines 599–602). -/
noncomputable def graphicalPlay {V : Type*} (S : GraphicalGameStructure V)
    (x : AliceGraphicalStrategy S) (y : BobGraphicalStrategy S) (v₀ : V) (k : ℕ) : V :=
  (graphicalStep S x y)^[k] v₀

/-- At step `0`, the play is at the initial position `v₀`. -/
@[simp, grind =]
theorem graphicalPlay_zero {V : Type*} (S : GraphicalGameStructure V)
    (x : AliceGraphicalStrategy S) (y : BobGraphicalStrategy S) (v₀ : V) :
    graphicalPlay S x y v₀ 0 = v₀ :=
  rfl

/-- Advancing the play by one step applies `graphicalStep`. -/
@[simp, grind =]
theorem graphicalPlay_succ {V : Type*} (S : GraphicalGameStructure V)
    (x : AliceGraphicalStrategy S) (y : BobGraphicalStrategy S) (v₀ : V) (k : ℕ) :
    graphicalPlay S x y v₀ (k + 1) = graphicalStep S x y (graphicalPlay S x y v₀ k) :=
  Function.iterate_succ_apply' _ _ _

/-- Composing `m + n` steps of a play. -/
theorem graphicalPlay_add {V : Type*} (S : GraphicalGameStructure V)
    (x : AliceGraphicalStrategy S) (y : BobGraphicalStrategy S) (v₀ : V) (m n : ℕ) :
    graphicalPlay S x y v₀ (m + n) = graphicalPlay S x y (graphicalPlay S x y v₀ n) m :=
  Function.iterate_add_apply _ m n v₀

/-- Once a play reaches a terminal vertex `v ∈ S.V_T`, it remains fixed there forever. -/
theorem graphicalPlay_eq_of_mem_V_T {V : Type*} {S : GraphicalGameStructure V}
    {x : AliceGraphicalStrategy S} {y : BobGraphicalStrategy S} {v₀ : V} {k : ℕ}
    (ht : graphicalPlay S x y v₀ k ∈ S.V_T) (m : ℕ) :
    graphicalPlay S x y v₀ (k + m) = graphicalPlay S x y v₀ k := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [← Nat.add_assoc, graphicalPlay_succ, ih, graphicalStep_of_mem_V_T x y ht]

/-- Every vertex along a play is reachable from `v₀` in `S.D`. -/
theorem reflTransGen_graphicalPlay {V : Type*} (S : GraphicalGameStructure V)
    (x : AliceGraphicalStrategy S) (y : BobGraphicalStrategy S) (v₀ : V) (k : ℕ) :
    Relation.ReflTransGen S.D.Adj v₀ (graphicalPlay S x y v₀ k) := by
  induction k with
  | zero => exact .refl
  | succ k ih =>
    rw [graphicalPlay_succ]
    by_cases ht : graphicalPlay S x y v₀ k ∈ S.V_T
    · rwa [graphicalStep_of_mem_V_T x y ht]
    · exact ih.tail (adj_graphicalStep_of_not_mem_V_T x y ht)

private lemma eq_of_reflTransGen_of_mem_V_T {V : Type*} {S : GraphicalGameStructure V}
    {u w : V} (huw : Relation.ReflTransGen S.D.Adj u w) (huT : u ∈ S.V_T) : u = w := by
  induction huw with
  | refl => rfl
  | @tail y z _ hyz ih =>
    have hyT : y ∈ S.V_T := ih ▸ huT
    have hemp : S.D.outNeighborSet y = ∅ := (S.mem_V_T_iff y).mp hyT
    have hmem : z ∈ S.D.outNeighborSet y := hyz
    rw [hemp] at hmem
    exact False.elim hmem

/-- **Terminal vs. lasso trichotomy** on a finite graphical game structure (Section 1.7,
lines 602–609, 642–646): along any play starting at `v₀`, the SCC of `graphicalPlay S x y v₀ k`
stabilizes for all `k ≥ Fintype.card V`; either the play reaches a unique terminal `t ∈ S.V_T`
with `S.D.toSCC (graphicalPlay S x y v₀ (Fintype.card V)) = S.D.toSCC t`, or it never hits
`S.V_T` and its eventual SCC is non-terminal and contains a directed cycle. -/
theorem graphicalPlay_terminal_or_lasso {V : Type*} [Fintype V] (S : GraphicalGameStructure V)
    (x : AliceGraphicalStrategy S) (y : BobGraphicalStrategy S) (v₀ : V) :
    (∀ k ≥ Fintype.card V,
      S.D.toSCC (graphicalPlay S x y v₀ k) = S.D.toSCC (graphicalPlay S x y v₀ (Fintype.card V))) ∧
    ((∃ t ∈ S.V_T, (∃ k, graphicalPlay S x y v₀ k = t) ∧
        (∀ k, graphicalPlay S x y v₀ k ∈ S.V_T → graphicalPlay S x y v₀ k = t) ∧
        S.D.toSCC (graphicalPlay S x y v₀ (Fintype.card V)) = S.D.toSCC t) ∨
      ((∀ k, graphicalPlay S x y v₀ k ∉ S.V_T) ∧
        (S.D.toSCC (graphicalPlay S x y v₀ (Fintype.card V))).carrier ∩ S.V_T = ∅ ∧
        ¬ (S.D.induce
          (S.D.toSCC (graphicalPlay S x y v₀ (Fintype.card V))).carrier).IsAcyclic)) := by
  set N := Fintype.card V
  have hcard : Fintype.card V < Fintype.card (Fin (N + 1)) := by simp [N]
  obtain ⟨i, j, hne, hij⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt (fun m : Fin (N + 1) ↦ graphicalPlay S x y v₀ m.1) hcard
  have hab : ∃ a b : ℕ, a < b ∧ b ≤ N ∧ graphicalPlay S x y v₀ a = graphicalPlay S x y v₀ b := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ⟨i.1, j.1, hlt, Nat.le_of_lt_succ j.2, hij⟩
    · exact ⟨j.1, i.1, hgt, Nat.le_of_lt_succ i.2, hij.symm⟩
  obtain ⟨a, b, hab_lt, hbN, hpab⟩ := hab
  set d := b - a
  have hd_pos : 0 < d := Nat.sub_pos_of_lt hab_lt
  have hperiod : ∀ q : ℕ, graphicalPlay S x y v₀ (a + q * d) = graphicalPlay S x y v₀ a := by
    intro q; induction q with
    | zero => simp
    | succ q ih =>
      have heq : a + (q + 1) * d = q * d + b := by
        have had : a + d = b := Nat.add_sub_of_le hab_lt.le
        linarith
      rw [heq, graphicalPlay_add, ← hpab, ← graphicalPlay_add, Nat.add_comm (q * d) a, ih]
  have hscc_ge_a : ∀ k ≥ a, S.D.toSCC (graphicalPlay S x y v₀ k) =
      S.D.toSCC (graphicalPlay S x y v₀ a) := by
    intro k hka; rw [Digraph.toSCC_eq_iff]; refine ⟨?_, ?_⟩
    · set q := (k - a) + 1
      have hqd : q ≤ q * d := Nat.le_mul_of_pos_right q hd_pos
      have hle : k ≤ a + q * d := by omega
      have hrt := reflTransGen_graphicalPlay S x y (graphicalPlay S x y v₀ k) (a + q * d - k)
      rw [← graphicalPlay_add, Nat.sub_add_cancel hle, hperiod] at hrt; exact hrt
    · have hrt := reflTransGen_graphicalPlay S x y (graphicalPlay S x y v₀ a) (k - a)
      rw [← graphicalPlay_add, Nat.sub_add_cancel hka] at hrt; exact hrt
  have hscc_N : S.D.toSCC (graphicalPlay S x y v₀ N) = S.D.toSCC (graphicalPlay S x y v₀ a) :=
    hscc_ge_a N (le_trans hab_lt.le hbN)
  have hstab : ∀ k ≥ N,
      S.D.toSCC (graphicalPlay S x y v₀ k) = S.D.toSCC (graphicalPlay S x y v₀ N) := fun k hkN ↦ by
    rw [hscc_ge_a k (le_trans (le_trans hab_lt.le hbN) hkN), hscc_N]
  refine ⟨hstab, ?_⟩
  by_cases hexT : ∃ k, graphicalPlay S x y v₀ k ∈ S.V_T
  · left; obtain ⟨k₀, hk₀⟩ := hexT
    refine ⟨graphicalPlay S x y v₀ k₀, hk₀, ⟨k₀, rfl⟩, fun k' hk' ↦ ?_, ?_⟩
    · have h1 := graphicalPlay_eq_of_mem_V_T hk' k₀
      have h2 := graphicalPlay_eq_of_mem_V_T hk₀ k'
      rw [Nat.add_comm] at h2; exact h1.symm.trans h2
    · rw [← hstab (k₀ + N) (Nat.le_add_left N k₀), graphicalPlay_eq_of_mem_V_T hk₀ N]
  · right; push Not at hexT
    refine ⟨hexT, ?_, ?_⟩
    · ext u; simp only [Set.mem_inter_iff, Digraph.SCC.mem_carrier, Set.mem_empty_iff_false,
        iff_false, not_and]
      intro hu huT; obtain ⟨hrt, _⟩ := Digraph.toSCC_eq_iff.mp hu
      exact hexT N (eq_of_reflTransGen_of_mem_V_T hrt huT ▸ huT)
    · intro hacyc
      set C := S.D.toSCC (graphicalPlay S x y v₀ N)
      let v : ∀ k ≥ a, C.carrier := fun k hka ↦
        ⟨graphicalPlay S x y v₀ k, by rw [Digraph.SCC.mem_carrier, hscc_ge_a k hka, hscc_N]⟩
      have hadj0 : (S.D.induce C.carrier).Adj (v a le_rfl) (v (a + 1) (Nat.le_add_right a 1)) := by
        apply Digraph.induce_adj.mpr
        dsimp only [v]
        rw [graphicalPlay_succ]
        exact adj_graphicalStep_of_not_mem_V_T x y (hexT a)
      have hrest : ∀ r : ℕ, Relation.ReflTransGen (S.D.induce C.carrier).Adj
          (v (a + 1) (Nat.le_add_right a 1)) (v (a + 1 + r) (by omega)) := by
        intro r; induction r with
        | zero => exact .refl
        | succ r ihr =>
          refine ihr.tail (Digraph.induce_adj.mpr ?_)
          have heq : a + 1 + (r + 1) = (a + 1 + r) + 1 := by omega
          dsimp only [v]; rw [heq, graphicalPlay_succ]
          exact adj_graphicalStep_of_not_mem_V_T x y (hexT (a + 1 + r))
      have hsub_eq : v (a + 1 + (b - (a + 1))) (by omega) = v a le_rfl :=
        Subtype.ext (by
          have heq : a + 1 + (b - (a + 1)) = b := by omega
          dsimp only [v]; rw [heq, ← hpab])
      exact hacyc (v a le_rfl) (Relation.TransGen.head' hadj0 (hsub_eq ▸ hrest (b - (a + 1))))

/-- **MSDGGS normal-form game form** `g : X × Y → S.D.SCC` mapping `(x, y)` to the terminal or
lasso strongly connected component reached from `v₀` (Section 1.7, lines 641–650). -/
noncomputable def msdggsGameForm {V : Type*} [Fintype V] (S : GraphicalGameStructure V) (v₀ : V) :
    AliceGraphicalStrategy S → BobGraphicalStrategy S → S.D.SCC :=
  fun x y ↦ S.D.toSCC (graphicalPlay S x y v₀ (Fintype.card V))

/-- Evaluation of `msdggsGameForm`. -/
@[simp, grind =]
theorem msdggsGameForm_apply {V : Type*} [Fintype V] (S : GraphicalGameStructure V) (v₀ : V)
    (x : AliceGraphicalStrategy S) (y : BobGraphicalStrategy S) :
    msdggsGameForm S v₀ x y = S.D.toSCC (graphicalPlay S x y v₀ (Fintype.card V)) :=
  rfl

/-- Shifting a play by one step preserves the `msdggsGameForm` outcome. -/
theorem msdggsGameForm_graphicalStep {V : Type*} [Fintype V] (S : GraphicalGameStructure V)
    (v₀ : V) (x : AliceGraphicalStrategy S) (y : BobGraphicalStrategy S) :
    msdggsGameForm S (graphicalStep S x y v₀) x y = msdggsGameForm S v₀ x y := by
  dsimp only [msdggsGameForm]
  have h1 : graphicalPlay S x y (graphicalStep S x y v₀) (Fintype.card V) =
      graphicalPlay S x y v₀ (Fintype.card V + 1) := by
    dsimp only [graphicalPlay]; rw [← Function.iterate_succ_apply]
  rw [h1]; exact (graphicalPlay_terminal_or_lasso S x y v₀).1 (Fintype.card V + 1) (Nat.le_succ _)

/-- Swapping Alice and Bob transposes `msdggsGameForm`. -/
theorem msdggsGameForm_swap {V : Type*} [Fintype V] (S : GraphicalGameStructure V) (v₀ : V)
    (x : AliceGraphicalStrategy S) (y : BobGraphicalStrategy S) :
    msdggsGameForm S.swap v₀ y x = msdggsGameForm S v₀ x y := by
  have hplay : ∀ k : ℕ, graphicalPlay S.swap y x v₀ k = graphicalPlay S x y v₀ k := by
    intro k; induction k with
    | zero => rfl
    | succ k ih =>
      rw [graphicalPlay_succ (S := S.swap) y x, graphicalPlay_succ, ih, graphicalStep_swap]
  dsimp only [msdggsGameForm]; rw [hplay]; rfl

/-- Outcome-merging map sending terminal SCCs `{t}` (`t ∈ S.V_T`) to `some t` and all non-terminal
SCCs to `none` (representing the cycle outcome `c`; Section 1.7, lines 615–619, 660–662). -/
noncomputable def sccToOptionTerminal {V : Type*} (S : GraphicalGameStructure V)
    (C : S.D.SCC) : Option V := by
  classical
  exact if h : ∃ t : V, t ∈ C.carrier ∧ t ∈ S.V_T then some (Classical.choose h) else none

/-- For a terminal vertex `t ∈ S.V_T`, `sccToOptionTerminal S (S.D.toSCC t) = some t`. -/
theorem sccToOptionTerminal_toSCC_of_mem_V_T {V : Type*} (S : GraphicalGameStructure V)
    {t : V} (ht : t ∈ S.V_T) :
    sccToOptionTerminal S (S.D.toSCC t) = some t := by
  classical
  have hex : ∃ t' : V, t' ∈ (S.D.toSCC t).carrier ∧ t' ∈ S.V_T := ⟨t, rfl, ht⟩
  dsimp only [sccToOptionTerminal]
  split_ifs
  congr 1
  obtain ⟨hmem, hchooseT⟩ := Classical.choose_spec hex
  exact eq_of_reflTransGen_of_mem_V_T (Digraph.toSCC_eq_iff.mp hmem).1 hchooseT

/-- For an SCC disjoint from `S.V_T`, `sccToOptionTerminal S C = none`. -/
theorem sccToOptionTerminal_eq_none_of_not_exists_V_T {V : Type*} (S : GraphicalGameStructure V)
    {C : S.D.SCC} (hno : ¬ ∃ t : V, t ∈ C.carrier ∧ t ∈ S.V_T) :
    sccToOptionTerminal S C = none := by
  classical
  dsimp only [sccToOptionTerminal]
  exact dite_eq_right (fun h ↦ hno h)

/-- **DGGS normal-form game form** `g' : X × Y → Option V` obtained from `msdggsGameForm` by
merging all non-terminal SCCs into `none` (`c`) (Section 1.7, lines 615–619, 660–662). -/
noncomputable def dggsGameForm {V : Type*} [Fintype V] (S : GraphicalGameStructure V) (v₀ : V) :
    AliceGraphicalStrategy S → BobGraphicalStrategy S → Option V :=
  fun x y ↦ sccToOptionTerminal S (msdggsGameForm S v₀ x y)

/-- Evaluation of `dggsGameForm`. -/
@[simp, grind =]
theorem dggsGameForm_apply {V : Type*} [Fintype V] (S : GraphicalGameStructure V) (v₀ : V)
    (x : AliceGraphicalStrategy S) (y : BobGraphicalStrategy S) :
    dggsGameForm S v₀ x y = sccToOptionTerminal S (msdggsGameForm S v₀ x y) :=
  rfl

/-- An SCC `C` of `S.D` is **transient** if it is non-terminal and contains no directed cycle
(Section 1.7, lines 651–652). -/
def IsTransientSCC {V : Type*} (S : GraphicalGameStructure V) (C : S.D.SCC) : Prop :=
  C.carrier ∩ S.V_T = ∅ ∧ (S.D.induce C.carrier).IsAcyclic

/-- Characterization of `IsTransientSCC`. -/
@[simp, grind =]
theorem isTransientSCC_iff {V : Type*} {S : GraphicalGameStructure V} {C : S.D.SCC} :
    IsTransientSCC S C ↔ C.carrier ∩ S.V_T = ∅ ∧ (S.D.induce C.carrier).IsAcyclic :=
  Iff.rfl

/-- No play can result in a transient SCC (Section 1.7, lines 653–654). -/
theorem not_exists_msdggsGameForm_eq_of_isTransientSCC {V : Type*} [Fintype V]
    {S : GraphicalGameStructure V} {C : S.D.SCC} (htrans : IsTransientSCC S C)
    (v₀ : V) (x : AliceGraphicalStrategy S) (y : BobGraphicalStrategy S) :
    msdggsGameForm S v₀ x y ≠ C := by
  intro heq
  rcases (graphicalPlay_terminal_or_lasso S x y v₀).2 with
    ⟨t, htT, _, _, hscc⟩ | ⟨_, _, hnotacyc⟩
  · have htC : t ∈ C.carrier := by rw [Digraph.SCC.mem_carrier, ← hscc, ← heq]; rfl
    have hmem : t ∈ C.carrier ∩ S.V_T := ⟨htC, htT⟩
    rw [htrans.1] at hmem; exact hmem
  · dsimp only [msdggsGameForm] at heq; rw [heq] at hnotacyc; exact hnotacyc htrans.2

private noncomputable def bobAttractor {V : Type*} (S : GraphicalGameStructure V)
    (C : S.D.SCC) (B : Set V) : ℕ → Set V
  | 0 => ∅
  | m + 1 => bobAttractor S C B m ∪
      {u ∈ C.carrier |
        (u ∈ S.V_A ∧ ∀ w : V, S.D.Adj u w → w ∈ B ∪ bobAttractor S C B m) ∨
        (u ∈ S.V_B ∧ ∃ w : V, S.D.Adj u w ∧ w ∈ B ∪ bobAttractor S C B m)}

private lemma bobAttractor_mono {V : Type*} (S : GraphicalGameStructure V)
    (C : S.D.SCC) (B : Set V) {m n : ℕ} (hmn : m ≤ n) :
    bobAttractor S C B m ⊆ bobAttractor S C B n := by
  induction hmn with
  | refl => exact fun _ h ↦ h
  | step _ ih => exact ih.trans Set.subset_union_left

private lemma bobAttractor_subset_carrier {V : Type*} (S : GraphicalGameStructure V)
    (C : S.D.SCC) (B : Set V) (m : ℕ) :
    bobAttractor S C B m ⊆ C.carrier := by
  induction m with
  | zero => exact Set.empty_subset _
  | succ m ih => exact Set.union_subset ih (fun _ hu ↦ hu.1)

private lemma bobAttractor_stabilizes {V : Type*} [Fintype V] (S : GraphicalGameStructure V)
    (C : S.D.SCC) (B : Set V) :
    (⋃ m : ℕ, bobAttractor S C B m) = bobAttractor S C B (Fintype.card V) := by
  classical
  set N := Fintype.card V
  have hstep_eq : ∀ m, bobAttractor S C B (m + 1) = bobAttractor S C B m →
      ∀ j, bobAttractor S C B (m + j) = bobAttractor S C B m := by
    intro m hm j; induction j with
    | zero => rfl
    | succ j ih =>
      have h1 : bobAttractor S C B (m + (j + 1)) = bobAttractor S C B ((m + j) + 1) := by ring_nf
      rw [h1]; ext u; simp only [bobAttractor, Set.mem_union, Set.mem_ofPred_eq, ih]
      have hmem : u ∈ bobAttractor S C B (m + 1) ↔ u ∈ bobAttractor S C B m := by rw [hm]
      simpa only [bobAttractor, Set.mem_union, Set.mem_ofPred_eq] using hmem
  have hex_eq : ∃ m ≤ N, bobAttractor S C B (m + 1) = bobAttractor S C B m := by
    by_contra! hne
    let F : ℕ → Finset V := fun m ↦ Finset.univ.filter (fun v ↦ v ∈ bobAttractor S C B m)
    have hcard_le : ∀ m ≤ N + 1, m ≤ (F m).card := by
      intro m; induction m with
      | zero => intro _; exact Nat.zero_le _
      | succ m ih =>
        intro hm1; have hmN : m ≤ N := Nat.le_of_succ_le_succ hm1
        have hssub : F m ⊂ F (m + 1) := by
          refine ⟨fun v hv ↦ ?_, fun hsub ↦ hne m hmN (Set.Subset.antisymm ?_
            (bobAttractor_mono S C B (Nat.le_succ m)))⟩
          · rw [Finset.mem_filter] at hv ⊢
            exact ⟨hv.1, bobAttractor_mono S C B (Nat.le_succ m) hv.2⟩
          · intro v hv
            exact (Finset.mem_filter.mp (hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩))).2
        exact Nat.succ_le_of_lt
          (lt_of_le_of_lt (ih (Nat.le_succ_of_le hmN)) (Finset.card_lt_card hssub))
    have hbig := hcard_le (N + 1) le_rfl; have hleN : (F (N + 1)).card ≤ N := Finset.card_le_univ _
    omega
  obtain ⟨m, hmN, hm_eq⟩ := hex_eq
  ext u; simp only [Set.mem_iUnion]
  refine ⟨fun ⟨k, hk⟩ ↦ ?_, fun hu ↦ ⟨N, hu⟩⟩
  rcases le_or_gt k m with hkm | hmk
  · exact bobAttractor_mono S C B (le_trans hkm hmN) hk
  · have hkm' : k = m + (k - m) := (Nat.add_sub_of_le hmk.le).symm
    rw [hkm', hstep_eq m hm_eq (k - m)] at hk; exact bobAttractor_mono S C B hmN hk

private theorem extend_one_scc_alice {V : Type*} [Fintype V] (S : GraphicalGameStructure V)
    (r : S.D.SCC → ℝ) (U A B : Set V)
    (hAB_disj : Disjoint A B) (hAB_union : A ∪ B = U)
    (hU_closed : ∀ u ∈ U, ∀ w : V, S.D.Adj u w → w ∈ U)
    (C : S.D.SCC) (hC_disj : Disjoint C.carrier U)
    (hC_out : ∀ u ∈ C.carrier, ∀ w : V, S.D.Adj u w → w ∈ U ∪ C.carrier)
    (hrC : r C = 1)
    (x₀ : AliceGraphicalStrategy S) (y₀ : BobGraphicalStrategy S)
    (hwinA : ∀ v ∈ A, ∀ y : BobGraphicalStrategy S, r (msdggsGameForm S v x₀ y) = 1)
    (hwinB : ∀ v ∈ B, ∀ x : AliceGraphicalStrategy S, r (msdggsGameForm S v x y₀) = -1) :
    ∃ (A' B' : Set V) (x₁ : AliceGraphicalStrategy S) (y₁ : BobGraphicalStrategy S),
      Disjoint A' B' ∧ A' ∪ B' = U ∪ C.carrier ∧
      (∀ v ∈ A', ∀ y : BobGraphicalStrategy S, r (msdggsGameForm S v x₁ y) = 1) ∧
      (∀ v ∈ B', ∀ x : AliceGraphicalStrategy S, r (msdggsGameForm S v x y₁) = -1) := by
  classical
  set N := Fintype.card V
  let B_new : Set V := ⋃ m : ℕ, bobAttractor S C B m
  let A_new : Set V := C.carrier \ B_new
  have hB_new_sub : B_new ⊆ C.carrier := Set.iUnion_subset (bobAttractor_subset_carrier S C B)
  have hB_new_eq : B_new = bobAttractor S C B N := bobAttractor_stabilizes S C B
  have hchoiceA : ∀ v : S.V_A, ∃ w : {w : V // S.D.Adj v.1 w},
      v.1 ∈ A_new → w.1 ∈ A ∪ A_new := by
    intro v; by_cases hv : v.1 ∈ A_new
    · have hnotN1 : v.1 ∉ bobAttractor S C B (N + 1) := fun hm ↦
        hv.2 (Set.mem_iUnion.mpr ⟨N + 1, hm⟩)
      have hnotAll : ¬ ∀ w : V, S.D.Adj v.1 w → w ∈ B ∪ bobAttractor S C B N := fun hall ↦
        hnotN1 (Or.inr ⟨hv.1, Or.inl ⟨v.2, hall⟩⟩)
      push Not at hnotAll; obtain ⟨w, hadj, hw_not⟩ := hnotAll
      refine ⟨⟨w, hadj⟩, fun _ ↦ ?_⟩
      have hwUC : w ∈ A ∪ B ∪ C.carrier := by rw [hAB_union]; exact hC_out v.1 hv.1 w hadj
      rcases hwUC with (hwA | hwB) | hwC
      · exact Or.inl hwA
      · exact (hw_not (Or.inl hwB)).elim
      · exact Or.inr ⟨hwC, fun hwBn ↦ hw_not (Or.inr (hB_new_eq ▸ hwBn))⟩
    · exact ⟨x₀ v, fun h ↦ (hv h).elim⟩
  let x₁ : AliceGraphicalStrategy S := fun v ↦
    if hv : v.1 ∈ A_new then Classical.choose (hchoiceA v) else x₀ v
  have hx₁ : ∀ v : S.V_A, v.1 ∈ A_new → (x₁ v).1 ∈ A ∪ A_new := fun v hv ↦ by
    dsimp only [x₁]; split_ifs; exact Classical.choose_spec (hchoiceA v) hv
  have hx₁_out : ∀ v : S.V_A, v.1 ∉ C.carrier → x₁ v = x₀ v := fun v hvC ↦ by
    dsimp only [x₁]; split_ifs with hv
    · exact (hvC hv.1).elim
    · rfl
  have hchoiceB : ∀ v : S.V_B, ∃ w : {w : V // S.D.Adj v.1 w},
      ∀ m : ℕ, v.1 ∈ bobAttractor S C B (m + 1) → w.1 ∈ B ∪ bobAttractor S C B m := by
    intro v; by_cases hex : ∃ m : ℕ, v.1 ∈ bobAttractor S C B (m + 1)
    · have hnotm₀ : v.1 ∉ bobAttractor S C B (Nat.find hex) := by
        cases hfind : Nat.find hex with
        | zero => exact Set.notMem_empty v.1
        | succ k => exact Nat.find_min hex (hfind ▸ Nat.lt_succ_self k)
      rcases Nat.find_spec hex with hprev | ⟨_, ⟨hvA, _⟩ | ⟨_, w, hadj, hw⟩⟩
      · exact (hnotm₀ hprev).elim
      · exact (Set.disjoint_left.mp S.disjoint_AB hvA v.2).elim
      · refine ⟨⟨w, hadj⟩, fun m hm ↦ ?_⟩
        rcases hw with hwB | hwm₀
        · exact Or.inl hwB
        · exact Or.inr (bobAttractor_mono S C B (Nat.find_min' hex hm) hwm₀)
    · exact ⟨y₀ v, fun m hm ↦ (hex ⟨m, hm⟩).elim⟩
  let y₁ : BobGraphicalStrategy S := fun v ↦
    if hex : ∃ m : ℕ, v.1 ∈ bobAttractor S C B (m + 1) then Classical.choose (hchoiceB v) else y₀ v
  have hy₁ : ∀ v : S.V_B, ∀ m : ℕ, v.1 ∈ bobAttractor S C B (m + 1) →
      (y₁ v).1 ∈ B ∪ bobAttractor S C B m := fun v m hm ↦ by
    dsimp only [y₁]; split_ifs with hex
    · exact Classical.choose_spec (hchoiceB v) m hm
    · exact (hex ⟨m, hm⟩).elim
  have hy₁_out : ∀ v : S.V_B, v.1 ∉ C.carrier → y₁ v = y₀ v := fun v hvC ↦ by
    dsimp only [y₁]; split_ifs with hex
    · obtain ⟨m, hm⟩ := hex; exact (hvC (bobAttractor_subset_carrier S C B (m + 1) hm)).elim
    · rfl
  have hstep_U_x : ∀ y u, u ∈ U → graphicalStep S x₁ y u = graphicalStep S x₀ y u := by
    intro y u hu; rcases S.mem_trichotomy u with hvA | hvB | hvT
    · rw [graphicalStep_of_mem_V_A x₁ y hvA, graphicalStep_of_mem_V_A x₀ y hvA,
        hx₁_out ⟨u, hvA⟩ (Set.disjoint_right.mp hC_disj hu)]
    · rw [graphicalStep_of_mem_V_B x₁ y hvB, graphicalStep_of_mem_V_B x₀ y hvB]
    · rw [graphicalStep_of_mem_V_T x₁ y hvT, graphicalStep_of_mem_V_T x₀ y hvT]
  have hstep_U_y : ∀ x u, u ∈ U → graphicalStep S x y₁ u = graphicalStep S x y₀ u := by
    intro x u hu; rcases S.mem_trichotomy u with hvA | hvB | hvT
    · rw [graphicalStep_of_mem_V_A x y₁ hvA, graphicalStep_of_mem_V_A x y₀ hvA]
    · rw [graphicalStep_of_mem_V_B x y₁ hvB, graphicalStep_of_mem_V_B x y₀ hvB,
        hy₁_out ⟨u, hvB⟩ (Set.disjoint_right.mp hC_disj hu)]
    · rw [graphicalStep_of_mem_V_T x y₁ hvT, graphicalStep_of_mem_V_T x y₀ hvT]
  have hplay_U_x : ∀ y u (hu : u ∈ U) (k : ℕ),
      graphicalPlay S x₁ y u k ∈ U ∧ graphicalPlay S x₁ y u k = graphicalPlay S x₀ y u k := by
    intro y u hu k; induction k with
    | zero => exact ⟨hu, rfl⟩
    | succ k ih =>
      obtain ⟨hu_k, heq_k⟩ := ih
      rw [graphicalPlay_succ, graphicalPlay_succ, hstep_U_x y _ hu_k, heq_k]; rw [heq_k] at hu_k
      refine ⟨?_, rfl⟩
      by_cases ht : graphicalPlay S x₀ y u k ∈ S.V_T
      · rwa [graphicalStep_of_mem_V_T x₀ y ht]
      · exact hU_closed _ hu_k _ (adj_graphicalStep_of_not_mem_V_T x₀ y ht)
  have hplay_U_y : ∀ x u (hu : u ∈ U) (k : ℕ),
      graphicalPlay S x y₁ u k ∈ U ∧ graphicalPlay S x y₁ u k = graphicalPlay S x y₀ u k := by
    intro x u hu k; induction k with
    | zero => exact ⟨hu, rfl⟩
    | succ k ih =>
      obtain ⟨hu_k, heq_k⟩ := ih
      rw [graphicalPlay_succ, graphicalPlay_succ, hstep_U_y x _ hu_k, heq_k]; rw [heq_k] at hu_k
      refine ⟨?_, rfl⟩
      by_cases ht : graphicalPlay S x y₀ u k ∈ S.V_T
      · rwa [graphicalStep_of_mem_V_T x y₀ ht]
      · exact hU_closed _ hu_k _ (adj_graphicalStep_of_not_mem_V_T x y₀ ht)
  have hstep_A_new : ∀ y u, u ∈ A_new → graphicalStep S x₁ y u ∈ A ∪ A_new := by
    intro y u hu; rcases S.mem_trichotomy u with hvA | hvB | hvT
    · rw [graphicalStep_of_mem_V_A x₁ y hvA]; exact hx₁ ⟨u, hvA⟩ hu
    · have hadj : S.D.Adj u (graphicalStep S x₁ y u) :=
        adj_graphicalStep_of_not_mem_V_T x₁ y (Set.disjoint_left.mp S.disjoint_BT hvB)
      have hw_not : graphicalStep S x₁ y u ∉ B ∪ B_new := fun hwmem ↦
        hu.2 (Set.mem_iUnion.mpr ⟨N + 1, Or.inr ⟨hu.1, Or.inr ⟨hvB, _, hadj, hB_new_eq ▸ hwmem⟩⟩⟩)
      have hwUC := hC_out u hu.1 _ hadj; rw [← hAB_union] at hwUC
      rcases hwUC with (hwA | hwB) | hwC
      · exact Or.inl hwA
      · exact (hw_not (Or.inl hwB)).elim
      · exact Or.inr ⟨hwC, fun hwBn ↦ hw_not (Or.inr hwBn)⟩
    · rw [graphicalStep_of_mem_V_T x₁ y hvT]; exact Or.inr hu
  have hwinA' : ∀ v ∈ A ∪ A_new, ∀ y, r (msdggsGameForm S v x₁ y) = 1 := by
    intro v hv y
    by_cases hexU : ∃ k : ℕ, graphicalPlay S x₁ y v k ∈ U
    · obtain ⟨k₀, hk₀U, hk₀_min⟩ : ∃ k₀ : ℕ, graphicalPlay S x₁ y v k₀ ∈ U ∧
          ∀ j < k₀, graphicalPlay S x₁ y v j ∉ U :=
        ⟨Nat.find hexU, Nat.find_spec hexU, fun j hj ↦ Nat.find_min hexU hj⟩
      have hk₀A : graphicalPlay S x₁ y v k₀ ∈ A := by
        cases k₀ with
        | zero =>
          rcases hv with hvA | hvAn
          · exact hvA
          · exact (Set.disjoint_left.mp hC_disj hvAn.1 hk₀U).elim
        | succ m =>
          have hwalk_A : ∀ j ≤ m, graphicalPlay S x₁ y v j ∈ A_new := by
            intro j; induction j with
            | zero =>
              intro _
              rcases hv with hvA | hvAn
              · exact (hk₀_min 0 (Nat.zero_lt_succ m) (hAB_union ▸ Or.inl hvA)).elim
              · exact hvAn
            | succ j ihj =>
              intro hj1
              rcases hstep_A_new y _ (ihj (Nat.le_of_succ_le hj1)) with hA' | hAn'
              · rw [← graphicalPlay_succ] at hA'
                exact (hk₀_min (j + 1) (Nat.succ_lt_succ hj1) (hAB_union ▸ Or.inl hA')).elim
              · rwa [← graphicalPlay_succ] at hAn'
          rcases hstep_A_new y _ (hwalk_A m le_rfl) with hA' | hAn'
          · rwa [← graphicalPlay_succ] at hA'
          · rw [← graphicalPlay_succ] at hAn'
            exact (Set.disjoint_left.mp hC_disj hAn'.1 hk₀U).elim
      have hstab1 := (graphicalPlay_terminal_or_lasso S x₁ y v).1 (N + k₀) (Nat.le_add_right N k₀)
      rw [graphicalPlay_add, (hplay_U_x y _ hk₀U N).2] at hstab1
      dsimp only [msdggsGameForm]; rw [← hstab1]; exact hwinA _ hk₀A y
    · push Not at hexU
      have hstayAn : ∀ k : ℕ, graphicalPlay S x₁ y v k ∈ A_new := by
        intro k; induction k with
        | zero =>
          rcases hv with hvA | hvAn
          · exact (hexU 0 (hAB_union ▸ Or.inl hvA)).elim
          · exact hvAn
        | succ k ih =>
          rcases hstep_A_new y _ ih with hA' | hAn'
          · rw [← graphicalPlay_succ] at hA'
            exact (hexU (k + 1) (hAB_union ▸ Or.inl hA')).elim
          · rwa [← graphicalPlay_succ] at hAn'
      dsimp only [msdggsGameForm]; rw [(hstayAn N).1, hrC]
  have hwinB_attr : ∀ m : ℕ, ∀ v ∈ bobAttractor S C B m, ∀ x, r (msdggsGameForm S v x y₁) = -1 := by
    intro m; induction m with
    | zero => intro _ hv; exact False.elim hv
    | succ m ih =>
      intro v hv x; rcases hv with hprev | ⟨hvC, ⟨hvA, hall⟩ | ⟨hvB, hexw⟩⟩
      · exact ih v hprev x
      · rw [← msdggsGameForm_graphicalStep]
        have hadj : S.D.Adj v (graphicalStep S x y₁ v) :=
          adj_graphicalStep_of_not_mem_V_T x y₁ (Set.disjoint_left.mp S.disjoint_AT hvA)
        rcases hall _ hadj with hwB | hwm
        · have hwU : graphicalStep S x y₁ v ∈ U := hAB_union ▸ Or.inr hwB
          dsimp only [msdggsGameForm]; rw [(hplay_U_y x _ hwU N).2]; exact hwinB _ hwB x
        · exact ih _ hwm x
      · rw [← msdggsGameForm_graphicalStep, graphicalStep_of_mem_V_B x y₁ hvB]
        rcases hy₁ ⟨v, hvB⟩ m (Or.inr ⟨hvC, Or.inr ⟨hvB, hexw⟩⟩) with hwB | hwm
        · have hwU : (y₁ ⟨v, hvB⟩).1 ∈ U := hAB_union ▸ Or.inr hwB
          dsimp only [msdggsGameForm]; rw [(hplay_U_y x _ hwU N).2]; exact hwinB _ hwB x
        · exact ih _ hwm x
  refine ⟨A ∪ A_new, B ∪ B_new, x₁, y₁, ?_, ?_, hwinA', ?_⟩
  · rw [Set.disjoint_union_left, Set.disjoint_union_right, Set.disjoint_union_right]
    refine ⟨⟨hAB_disj, Set.disjoint_of_subset_left (hAB_union ▸ Set.subset_union_left)
        (Set.disjoint_of_subset_right hB_new_sub hC_disj.symm)⟩,
      ⟨Set.disjoint_of_subset_left Set.sdiff_subset
        (Set.disjoint_of_subset_right (hAB_union ▸ Set.subset_union_right) hC_disj),
       Set.disjoint_sdiff_left⟩⟩
  · have hC_split : A_new ∪ B_new = C.carrier := Set.sdiff_union_of_subset hB_new_sub
    calc (A ∪ A_new) ∪ (B ∪ B_new) = (A ∪ B) ∪ (A_new ∪ B_new) := by ac_rfl
      _ = U ∪ C.carrier := by rw [hAB_union, hC_split]
  · intro v hv x; rcases hv with hvB | hvBn
    · have hvU : v ∈ U := hAB_union ▸ Or.inr hvB
      dsimp only [msdggsGameForm]; rw [(hplay_U_y x v hvU N).2]; exact hwinB v hvB x
    · obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hvBn; exact hwinB_attr m v hm x

private theorem extend_one_scc_bob {V : Type*} [Fintype V] (S : GraphicalGameStructure V)
    (r : S.D.SCC → ℝ) (U A B : Set V)
    (hAB_disj : Disjoint A B) (hAB_union : A ∪ B = U)
    (hU_closed : ∀ u ∈ U, ∀ w : V, S.D.Adj u w → w ∈ U)
    (C : S.D.SCC) (hC_disj : Disjoint C.carrier U)
    (hC_out : ∀ u ∈ C.carrier, ∀ w : V, S.D.Adj u w → w ∈ U ∪ C.carrier)
    (hrC : r C = -1)
    (x₀ : AliceGraphicalStrategy S) (y₀ : BobGraphicalStrategy S)
    (hwinA : ∀ v ∈ A, ∀ y : BobGraphicalStrategy S, r (msdggsGameForm S v x₀ y) = 1)
    (hwinB : ∀ v ∈ B, ∀ x : AliceGraphicalStrategy S, r (msdggsGameForm S v x y₀) = -1) :
    ∃ (A' B' : Set V) (x₁ : AliceGraphicalStrategy S) (y₁ : BobGraphicalStrategy S),
      Disjoint A' B' ∧ A' ∪ B' = U ∪ C.carrier ∧
      (∀ v ∈ A', ∀ y : BobGraphicalStrategy S, r (msdggsGameForm S v x₁ y) = 1) ∧
      (∀ v ∈ B', ∀ x : AliceGraphicalStrategy S, r (msdggsGameForm S v x y₁) = -1) := by
  obtain ⟨B', A', y₁, x₁, hdisj, hunion, hwinB', hwinA'⟩ :=
    extend_one_scc_alice S.swap (fun C' ↦ -r C') U B A hAB_disj.symm
      (Set.union_comm B A ▸ hAB_union) hU_closed C hC_disj hC_out (by simp [hrC]) y₀ x₀
      (fun v hv x ↦ by
        have h := msdggsGameForm_swap S v x y₀
        dsimp only [GraphicalGameStructure.swap] at h ⊢
        rw [h]; simp [hwinB v hv x])
      (fun v hv y ↦ by
        have h := msdggsGameForm_swap S v x₀ y
        dsimp only [GraphicalGameStructure.swap] at h ⊢
        rw [h]; simp [hwinA v hv y])
  refine ⟨A', B', x₁, y₁, hdisj.symm, Set.union_comm A' B' ▸ hunion, ?_, ?_⟩
  · intro v hv y
    have h := hwinA' v hv y
    have hsw := msdggsGameForm_swap S v x₁ y
    dsimp only [GraphicalGameStructure.swap] at h hsw
    rw [hsw] at h; linarith
  · intro v hv x
    have h := hwinB' v hv x
    have hsw := msdggsGameForm_swap S v x y₁
    dsimp only [GraphicalGameStructure.swap] at h hsw
    rw [hsw] at h; linarith

/-- **Washburn–Gurvich Backward Induction Theorem** (Section 1.7, lines 666–703): for every finite
graphical game structure `S` and initial position `v₀`, `msdggsGameForm S v₀` is
win-lose-solvable. -/
theorem isWinLoseSolvable_msdggsGameForm {V : Type*} [Fintype V]
    (S : GraphicalGameStructure V) (v₀ : V) :
    IsWinLoseSolvable (msdggsGameForm S v₀) := by
  classical
  let instSCC : Fintype S.D.SCC := Fintype.ofSurjective S.D.toSCC S.D.toSCC_surjective
  let M := @Fintype.card S.D.SCC instSCC
  obtain ⟨e, _, _, hle_scc⟩ := @Digraph.exists_scc_equiv_fin_anti_fintype V S.D instSCC
  let U : ℕ → Set V := fun k ↦ {v : V | (e (S.D.toSCC v) : ℕ) < k}
  intro r hr
  have hind : ∀ k ≤ M, ∃ (A B : Set V) (x : AliceGraphicalStrategy S) (y : BobGraphicalStrategy S),
      Disjoint A B ∧ A ∪ B = U k ∧
      (∀ v ∈ A, ∀ y' : BobGraphicalStrategy S, r (msdggsGameForm S v x y') = 1) ∧
      (∀ v ∈ B, ∀ x' : AliceGraphicalStrategy S, r (msdggsGameForm S v x' y) = -1) := by
    intro k; induction k with
    | zero =>
      intro _
      refine ⟨∅, ∅, Classical.arbitrary _, Classical.arbitrary _, Set.disjoint_empty ∅, ?_,
        fun _ h ↦ False.elim h, fun _ h ↦ False.elim h⟩
      ext v; simp [U]
    | succ k ih =>
      intro hkM
      obtain ⟨A, B, x₀, y₀, hdisj, hunion, hwinA, hwinB⟩ := ih (Nat.le_of_succ_le hkM)
      let C : S.D.SCC := e.symm ⟨k, hkM⟩
      have heC : (e C : ℕ) = k := by simp [C]
      have hU_succ : U (k + 1) = U k ∪ C.carrier := by
        ext v; simp only [U, Set.mem_ofPred_eq, Set.mem_union, Digraph.SCC.mem_carrier]
        constructor
        · intro hlt; rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt' | heq
          · exact Or.inl hlt'
          · right; apply e.injective; ext; exact heq.trans heC.symm
        · rintro (hlt | heq)
          · exact Nat.lt_succ_of_lt hlt
          · rw [heq, heC]; exact Nat.lt_succ_self k
      have hU_closed : ∀ u ∈ U k, ∀ w : V, S.D.Adj u w → w ∈ U k := fun u hu w hadj ↦ by
        have hle : (e (S.D.toSCC w) : ℕ) ≤ (e (S.D.toSCC u) : ℕ) :=
          hle_scc (Digraph.toSCC_le_of_adj hadj)
        have hu' : (e (S.D.toSCC u) : ℕ) < k := hu
        exact lt_of_le_of_lt hle hu'
      have hC_disj : Disjoint C.carrier (U k) := by
        rw [Set.disjoint_left]; intro v hvC hvU
        have hv_eq : S.D.toSCC v = C := hvC; have hlt : (e (S.D.toSCC v) : ℕ) < k := hvU
        rw [hv_eq, heC] at hlt; exact Nat.lt_irrefl k hlt
      have hC_out : ∀ u ∈ C.carrier, ∀ w : V, S.D.Adj u w → w ∈ U k ∪ C.carrier := by
        intro u hu w hadj; rw [← hU_succ]
        have hu_eq : S.D.toSCC u = C := hu
        have hu_lt : (e (S.D.toSCC u) : ℕ) < k + 1 := by rw [hu_eq, heC]; exact Nat.lt_succ_self k
        have hle : (e (S.D.toSCC w) : ℕ) ≤ (e (S.D.toSCC u) : ℕ) :=
          hle_scc (Digraph.toSCC_le_of_adj hadj)
        exact lt_of_le_of_lt hle hu_lt
      rw [hU_succ]
      rcases hr C with hr1 | hrn1
      · exact extend_one_scc_alice S r (U k) A B hdisj hunion hU_closed C hC_disj hC_out
          hr1 x₀ y₀ hwinA hwinB
      · exact extend_one_scc_bob S r (U k) A B hdisj hunion hU_closed C hC_disj hC_out
          hrn1 x₀ y₀ hwinA hwinB
  obtain ⟨A, B, xstar, ystar, _, hunion, hwinA, hwinB⟩ := hind M le_rfl
  have hv₀ : v₀ ∈ A ∪ B := by rw [hunion]; exact (e (S.D.toSCC v₀)).isLt
  refine ⟨xstar, ystar, ?_, ?_⟩
  · intro x'; rcases hv₀ with hvA | hvB
    · rw [hwinA v₀ hvA ystar]
      rcases hr (msdggsGameForm S v₀ x' ystar) with h1 | hn1 <;> linarith
    · rw [hwinB v₀ hvB xstar, hwinB v₀ hvB x']
  · intro y'; rcases hv₀ with hvA | hvB
    · rw [hwinA v₀ hvA ystar, hwinA v₀ hvA y']
    · rw [hwinB v₀ hvB xstar]
      rcases hr (msdggsGameForm S v₀ xstar y') with h1 | hn1 <;> linarith

/-- For every finite graphical game structure `S` and initial position `v₀`, `msdggsGameForm S v₀`
is tight (Section 1.7, lines 664–668). -/
theorem isTight_msdggsGameForm {V : Type*} [Fintype V]
    (S : GraphicalGameStructure V) (v₀ : V) :
    IsTight (msdggsGameForm S v₀) :=
  (isWinLoseSolvable_msdggsGameForm S v₀).isTight

/-- For every finite graphical game structure `S` and initial position `v₀`, `msdggsGameForm S v₀`
is Nash-solvable (Section 1.7, lines 664–668). -/
theorem isNashSolvable_msdggsGameForm {V : Type*} [Fintype V]
    (S : GraphicalGameStructure V) (v₀ : V) :
    IsNashSolvable (msdggsGameForm S v₀) :=
  (isTight_msdggsGameForm S v₀).isNashSolvable

/-- For every finite graphical game structure `S` and initial position `v₀`, the DGGS game form
`dggsGameForm S v₀` is win-lose-solvable by outcome merging (Section 1.7, lines 660–667). -/
theorem isWinLoseSolvable_dggsGameForm {V : Type*} [Fintype V]
    (S : GraphicalGameStructure V) (v₀ : V) :
    IsWinLoseSolvable (dggsGameForm S v₀) :=
  (isWinLoseSolvable_msdggsGameForm S v₀).map_outcomes (sccToOptionTerminal S)

/-- For every finite graphical game structure `S` and initial position `v₀`, the DGGS game form
`dggsGameForm S v₀` is tight (Section 1.7, lines 660–667). -/
theorem isTight_dggsGameForm {V : Type*} [Fintype V]
    (S : GraphicalGameStructure V) (v₀ : V) :
    IsTight (dggsGameForm S v₀) :=
  (isTight_msdggsGameForm S v₀).map_outcomes (sccToOptionTerminal S)

/-- For every finite graphical game structure `S` and initial position `v₀`, the DGGS game form
`dggsGameForm S v₀` is Nash-solvable (Section 1.7, lines 660–667). -/
theorem isNashSolvable_dggsGameForm {V : Type*} [Fintype V]
    (S : GraphicalGameStructure V) (v₀ : V) :
    IsNashSolvable (dggsGameForm S v₀) :=
  (isNashSolvable_msdggsGameForm S v₀).map_outcomes (sccToOptionTerminal S)

end OutcomeMergingAndGraphical

end Papers.arxiv_2204_10241
