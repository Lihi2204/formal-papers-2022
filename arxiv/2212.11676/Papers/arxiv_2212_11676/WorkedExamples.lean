module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cian O'Brien, "Weighted Projections of
   Alternating Sign Matrices: Latin-Like Squares and the ASM Polytope", arXiv:2212.11676v2,
   https://arxiv.org/abs/2212.11676, DOI: https://doi.org/10.37236/11741. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_11676.WeightedProjections

import Mathlib.Tactic.FinCases

/-!
# Worked Examples from Section 2

This module formalizes the remaining worked examples and illustrations from Section 2 of Cian
O'Brien, *Weighted projections of alternating sign matrices: Latin-like squares and the ASM
polytope* (`arXiv:2212.11676v2`):

* **Non-monotone row-increasing triangles (`main.tex`, lines 288–317)**: the two order-`4`
  `(0, 1)`-matrices with row-sum vector `(1, 2, 3, 4)` (`exampleZeroOne4A`, `exampleZeroOne4B`)
  and their corresponding `RowIncreasingTriangle 4`s (`exampleRowIncreasing4A`,
  `exampleRowIncreasing4B`), neither of which is a monotone triangle.
* **Complete `7 × 7` construction (`main.tex`, lines 480–556)**: starting from the target
  weighted projection `v = (4, 3, 1, 4, 7, 5, 4)`, Krause's `(0, 1)`-matrix swap sequence
  `exampleKrauseInit7 → exampleKrauseStep7 → exampleKrauseFinal7`, the corresponding
  `RowIncreasingTriangle 7` (`exampleRowIncreasing7`), its height-`3` `InvertedTrapezoid`
  (`exampleTrapezoid7`), the switched monotone triangle (`exampleTrapezoid7.switch`), and the
  resulting `7 × 7` alternating sign matrix `exampleASM7` satisfying
  `asmWeightedProjection exampleASM7 = ![4, 3, 1, 4, 7, 5, 4]`.

All results are proved under standard Lean axioms.

## Source correspondence

* Section 2 (`main.tex`, lines 288–317): `exampleZeroOne4A`, `exampleRowIncreasing4A`,
  `exampleZeroOne4B`, `exampleRowIncreasing4B`, `exampleRowIncreasing4_not_monotone`.
* Section 2 (`main.tex`, lines 480–556): `exampleKrauseInit7`, `exampleKrauseStep7`,
  `exampleKrauseFinal7`, `exampleKrause7_steps`, `exampleRowIncreasing7`, `exampleTrapezoid7`,
  `exampleASM7`, `exampleASM7_construction`.
-/

public section

namespace Papers.arxiv_2212_11676

open Finset Matrix

/-! ### 1. Section 2 Order-4 Row-Increasing Triangles That Are Not Monotone -/

/-- First `4 × 4` `(0, 1)`-matrix with row sums `(1, 2, 3, 4)` (`main.tex`, lines 290–295). -/
def exampleZeroOne4A : Matrix (Fin 4) (Fin 4) ℕ :=
  Matrix.of ![![1, 0, 0, 0], ![0, 1, 1, 0], ![1, 1, 1, 0], ![1, 1, 1, 1]]

lemma exampleZeroOne4A_def : exampleZeroOne4A =
    Matrix.of ![![1, 0, 0, 0], ![0, 1, 1, 0], ![1, 1, 1, 0], ![1, 1, 1, 1]] := by rfl

/-- Second `4 × 4` `(0, 1)`-matrix with row sums `(1, 2, 3, 4)` (`main.tex`, lines 303–308). -/
def exampleZeroOne4B : Matrix (Fin 4) (Fin 4) ℕ :=
  Matrix.of ![![0, 0, 1, 0], ![1, 1, 0, 0], ![0, 1, 1, 1], ![1, 1, 1, 1]]

lemma exampleZeroOne4B_def : exampleZeroOne4B =
    Matrix.of ![![0, 0, 1, 0], ![1, 1, 0, 0], ![0, 1, 1, 1], ![1, 1, 1, 1]] := by rfl

/-- Explicit entry values for `exampleRowIncreasing4A`. -/
def exampleRowIncVal4A (i : Fin 4) (j : Fin (i.1 + 1)) : ℤ :=
  match i.1, j.1 with
  | 0, 0 => 1
  | 1, 0 => 2
  | 1, 1 => 3
  | 2, 0 => 1
  | 2, 1 => 2
  | 2, 2 => 3
  | 3, k => (k : ℤ) + 1
  | _, _ => 1

/-- Explicit entry values for `exampleRowIncreasing4B`. -/
def exampleRowIncVal4B (i : Fin 4) (j : Fin (i.1 + 1)) : ℤ :=
  match i.1, j.1 with
  | 0, 0 => 3
  | 1, 0 => 1
  | 1, 1 => 2
  | 2, 0 => 2
  | 2, 1 => 3
  | 2, 2 => 4
  | 3, k => (k : ℤ) + 1
  | _, _ => 1

/-- First order-`4` row-increasing triangle (`1 / 2 3 / 1 2 3 / 1 2 3 4`) from
`main.tex`, lines 297–302. -/
def exampleRowIncreasing4A : RowIncreasingTriangle 4 where
  val := exampleRowIncVal4A
  entry_bounds' i j := by fin_cases i <;> fin_cases j <;> decide
  row_strict' i j := by fin_cases i <;> fin_cases j <;> decide

/-- Second order-`4` row-increasing triangle (`3 / 1 2 / 2 3 4 / 1 2 3 4`) from
`main.tex`, lines 310–315. -/
def exampleRowIncreasing4B : RowIncreasingTriangle 4 where
  val := exampleRowIncVal4B
  entry_bounds' i j := by fin_cases i <;> fin_cases j <;> decide
  row_strict' i j := by fin_cases i <;> fin_cases j <;> decide

lemma exampleRowIncreasing4A_apply (i : Fin 4) (j : Fin (i.1 + 1)) :
    exampleRowIncreasing4A i j = exampleRowIncVal4A i j := by rfl

lemma exampleRowIncreasing4B_apply (i : Fin 4) (j : Fin (i.1 + 1)) :
    exampleRowIncreasing4B i j = exampleRowIncVal4B i j := by rfl

/-- Verification that `exampleZeroOne4A` and `exampleZeroOne4B` correspond to
`exampleRowIncreasing4A` and `exampleRowIncreasing4B`, neither of which is a monotone triangle
(`main.tex`, lines 290–317). -/
theorem exampleRowIncreasing4_not_monotone :
    exampleRowIncreasing4A.toZeroOneMatrix = exampleZeroOne4A ∧
    exampleRowIncreasing4B.toZeroOneMatrix = exampleZeroOne4B ∧
    (¬ ∃ M : MonotoneTriangle 4, M.val = exampleRowIncreasing4A.val) ∧
    (¬ ∃ M : MonotoneTriangle 4, M.val = exampleRowIncreasing4B.val) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i c
    rw [RowIncreasingTriangle.toZeroOneMatrix_apply]
    simp only [RowIncreasingTriangle.mem_rowFinset_iff, exampleRowIncreasing4A_apply,
      exampleZeroOne4A_def, Matrix.of_apply]
    fin_cases i <;> fin_cases c <;> decide
  · ext i c
    rw [RowIncreasingTriangle.toZeroOneMatrix_apply]
    simp only [RowIncreasingTriangle.mem_rowFinset_iff, exampleRowIncreasing4B_apply,
      exampleZeroOne4B_def, Matrix.of_apply]
    fin_cases i <;> fin_cases c <;> decide
  · rintro ⟨M, hM⟩
    have hne : M.val ⟨1, by decide⟩ ⟨0, by decide⟩ ≤ M.val ⟨0, by decide⟩ ⟨0, by decide⟩ :=
      M.ne_le ⟨0, by decide⟩ (by decide) ⟨0, by decide⟩
    rw [hM] at hne
    exact absurd hne (by decide)
  · rintro ⟨M, hM⟩
    have hse : M.val ⟨0, by decide⟩ ⟨0, by decide⟩ ≤ M.val ⟨1, by decide⟩ ⟨1, by decide⟩ :=
      M.se_le ⟨0, by decide⟩ (by decide) ⟨0, by decide⟩
    rw [hM] at hse
    exact absurd hse (by decide)

/-! ### 2. Section 2 Worked Construction of a `7 × 7` ASM with `v(A) = (4, 3, 1, 4, 7, 5, 4)` -/

/-- Initial `7 × 7` `(0, 1)`-matrix `S` with column sums `(4, 3, 1, 2, 7, 5, 6)`
(`main.tex`, lines 482–490). -/
def exampleKrauseInit7 : Matrix (Fin 7) (Fin 7) ℕ :=
  Matrix.of
    ![![0, 0, 0, 0, 1, 0, 0],
      ![0, 0, 0, 0, 1, 0, 1],
      ![0, 0, 0, 0, 1, 1, 1],
      ![1, 0, 0, 0, 1, 1, 1],
      ![1, 1, 0, 0, 1, 1, 1],
      ![1, 1, 0, 1, 1, 1, 1],
      ![1, 1, 1, 1, 1, 1, 1]]

lemma exampleKrauseInit7_def : exampleKrauseInit7 =
    Matrix.of
      ![![0, 0, 0, 0, 1, 0, 0],
        ![0, 0, 0, 0, 1, 0, 1],
        ![0, 0, 0, 0, 1, 1, 1],
        ![1, 0, 0, 0, 1, 1, 1],
        ![1, 1, 0, 0, 1, 1, 1],
        ![1, 1, 0, 1, 1, 1, 1],
        ![1, 1, 1, 1, 1, 1, 1]] := by rfl

/-- Intermediate `7 × 7` `(0, 1)`-matrix after swapping row `2` entries in columns `4` and `7`,
with column sums `(4, 3, 1, 3, 7, 5, 5)` (`main.tex`, lines 492–500). -/
def exampleKrauseStep7 : Matrix (Fin 7) (Fin 7) ℕ :=
  Matrix.of
    ![![0, 0, 0, 0, 1, 0, 0],
      ![0, 0, 0, 1, 1, 0, 0],
      ![0, 0, 0, 0, 1, 1, 1],
      ![1, 0, 0, 0, 1, 1, 1],
      ![1, 1, 0, 0, 1, 1, 1],
      ![1, 1, 0, 1, 1, 1, 1],
      ![1, 1, 1, 1, 1, 1, 1]]

lemma exampleKrauseStep7_def : exampleKrauseStep7 =
    Matrix.of
      ![![0, 0, 0, 0, 1, 0, 0],
        ![0, 0, 0, 1, 1, 0, 0],
        ![0, 0, 0, 0, 1, 1, 1],
        ![1, 0, 0, 0, 1, 1, 1],
        ![1, 1, 0, 0, 1, 1, 1],
        ![1, 1, 0, 1, 1, 1, 1],
        ![1, 1, 1, 1, 1, 1, 1]] := by rfl

/-- Final `7 × 7` `(0, 1)`-matrix after swapping row `4` entries in columns `4` and `7`,
with target column sums `(4, 3, 1, 4, 7, 5, 4)` (`main.tex`, lines 502–510). -/
def exampleKrauseFinal7 : Matrix (Fin 7) (Fin 7) ℕ :=
  Matrix.of
    ![![0, 0, 0, 0, 1, 0, 0],
      ![0, 0, 0, 1, 1, 0, 0],
      ![0, 0, 0, 0, 1, 1, 1],
      ![1, 0, 0, 1, 1, 1, 0],
      ![1, 1, 0, 0, 1, 1, 1],
      ![1, 1, 0, 1, 1, 1, 1],
      ![1, 1, 1, 1, 1, 1, 1]]

lemma exampleKrauseFinal7_def : exampleKrauseFinal7 =
    Matrix.of
      ![![0, 0, 0, 0, 1, 0, 0],
        ![0, 0, 0, 1, 1, 0, 0],
        ![0, 0, 0, 0, 1, 1, 1],
        ![1, 0, 0, 1, 1, 1, 0],
        ![1, 1, 0, 0, 1, 1, 1],
        ![1, 1, 0, 1, 1, 1, 1],
        ![1, 1, 1, 1, 1, 1, 1]] := by rfl

/-- Verification of `(0, 1)`-valuedness, row sums `(1, 2, ..., 7)`, and column-sum evolution
`(4,3,1,2,7,5,6) → (4,3,1,3,7,5,5) → (4,3,1,4,7,5,4)` (`main.tex`, lines 482–522). -/
theorem exampleKrause7_steps :
    exampleKrauseInit7.IsZeroOneValued ∧
    exampleKrauseStep7.IsZeroOneValued ∧
    exampleKrauseFinal7.IsZeroOneValued ∧
    (∀ i : Fin 7, exampleKrauseInit7.rowSum i = i.1 + 1) ∧
    (∀ i : Fin 7, exampleKrauseStep7.rowSum i = i.1 + 1) ∧
    (∀ i : Fin 7, exampleKrauseFinal7.rowSum i = i.1 + 1) ∧
    exampleKrauseInit7.colSum = ![4, 3, 1, 2, 7, 5, 6] ∧
    exampleKrauseStep7.colSum = ![4, 3, 1, 3, 7, 5, 5] ∧
    exampleKrauseFinal7.colSum = ![4, 3, 1, 4, 7, 5, 4] := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Matrix.isZeroOneValued_nat_iff_le_one]
    intro i j; fin_cases i <;> fin_cases j <;> decide
  · rw [Matrix.isZeroOneValued_nat_iff_le_one]
    intro i j; fin_cases i <;> fin_cases j <;> decide
  · rw [Matrix.isZeroOneValued_nat_iff_le_one]
    intro i j; fin_cases i <;> fin_cases j <;> decide
  · intro i; fin_cases i <;> decide
  · intro i; fin_cases i <;> decide
  · intro i; fin_cases i <;> decide
  · ext j; fin_cases j <;> decide
  · ext j; fin_cases j <;> decide
  · ext j; fin_cases j <;> decide

/-- Explicit entry values for `exampleRowIncreasing7`. -/
def exampleRowIncVal7 (i : Fin 7) (j : Fin (i.1 + 1)) : ℤ :=
  match i.1, j.1 with
  | 0, 0 => 5
  | 1, 0 => 4
  | 1, 1 => 5
  | 2, 0 => 5
  | 2, 1 => 6
  | 2, 2 => 7
  | 3, 0 => 1
  | 3, 1 => 4
  | 3, 2 => 5
  | 3, 3 => 6
  | 4, 0 => 1
  | 4, 1 => 2
  | 4, 2 => 5
  | 4, 3 => 6
  | 4, 4 => 7
  | 5, 0 => 1
  | 5, 1 => 2
  | 5, 2 => 4
  | 5, 3 => 5
  | 5, 4 => 6
  | 5, 5 => 7
  | 6, k => (k : ℤ) + 1
  | _, _ => 1

/-- Order-`7` row-increasing triangle corresponding to `exampleKrauseFinal7`
(`main.tex`, lines 528–536). -/
def exampleRowIncreasing7 : RowIncreasingTriangle 7 where
  val := exampleRowIncVal7
  entry_bounds' i j := by fin_cases i <;> fin_cases j <;> decide
  row_strict' i j := by fin_cases i <;> fin_cases j <;> decide

lemma exampleRowIncreasing7_apply (i : Fin 7) (j : Fin (i.1 + 1)) :
    exampleRowIncreasing7 i j = exampleRowIncVal7 i j := by rfl

/-- `exampleRowIncreasing7` is literally `rowIncreasingOfZeroOne exampleKrauseFinal7`. -/
theorem exampleRowIncreasing7_eq_rowIncreasingOfZeroOne :
    rowIncreasingOfZeroOne exampleKrauseFinal7 exampleKrause7_steps.2.2.1
      exampleKrause7_steps.2.2.2.2.2.1 = exampleRowIncreasing7 := by
  apply RowIncreasingTriangle.toZeroOneMatrix_injective
  rw [toZeroOneMatrix_rowIncreasingOfZeroOne]
  ext i c
  rw [RowIncreasingTriangle.toZeroOneMatrix_apply]
  simp only [RowIncreasingTriangle.mem_rowFinset_iff, exampleRowIncreasing7_apply,
    exampleKrauseFinal7_def, Matrix.of_apply]
  fin_cases i <;> fin_cases c <;> decide

/-- The single inverted trapezoid between rows `3` (`[5, 6, 7]`) and `4` (`[1, 4, 5, 6]`) of
`exampleRowIncreasing7` (`main.tex`, lines 528–536). -/
def exampleTrapezoid7 : InvertedTrapezoid exampleRowIncreasing7 where
  row := 2
  hrow := by omega
  left := 0
  right := 2
  hle := by omega
  hright := by omega
  inverted j hj := by
    rcases hj with ⟨hj0, hj2⟩
    rw [isInvertedSubtriangle_iff]; right
    rw [isDownwardSubtriangle_iff, exampleRowIncreasing7_apply, exampleRowIncreasing7_apply]
    obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    all_goals decide +revert
  max_left h := absurd h (by omega)
  max_right h := absurd h (by omega)

lemma exampleTrapezoid7_fields :
    exampleTrapezoid7.row = 2 ∧ exampleTrapezoid7.left = 0 ∧ exampleTrapezoid7.right = 2 :=
  ⟨rfl, rfl, rfl⟩

/-- Explicit target monotone triangle (`main.tex`, lines 538–546). -/
def exampleMonotoneVal7 (i : Fin 7) (j : Fin (i.1 + 1)) : ℤ :=
  match i.1, j.1 with
  | 0, 0 => 5
  | 1, 0 => 4
  | 1, 1 => 5
  | 2, 0 => 4
  | 2, 1 => 5
  | 2, 2 => 6
  | 3, 0 => 1
  | 3, 1 => 5
  | 3, 2 => 6
  | 3, 3 => 7
  | 4, 0 => 1
  | 4, 1 => 2
  | 4, 2 => 5
  | 4, 3 => 6
  | 4, 4 => 7
  | 5, 0 => 1
  | 5, 1 => 2
  | 5, 2 => 4
  | 5, 3 => 5
  | 5, 4 => 6
  | 5, 5 => 7
  | 6, k => (k : ℤ) + 1
  | _, _ => 1

lemma exampleMonotoneVal7_def (i : Fin 7) (j : Fin (i.1 + 1)) :
    exampleMonotoneVal7 i j =
      match i.1, j.1 with
      | 0, 0 => 5
      | 1, 0 => 4
      | 1, 1 => 5
      | 2, 0 => 4
      | 2, 1 => 5
      | 2, 2 => 6
      | 3, 0 => 1
      | 3, 1 => 5
      | 3, 2 => 6
      | 3, 3 => 7
      | 4, 0 => 1
      | 4, 1 => 2
      | 4, 2 => 5
      | 4, 3 => 6
      | 4, 4 => 7
      | 5, 0 => 1
      | 5, 1 => 2
      | 5, 2 => 4
      | 5, 3 => 5
      | 5, 4 => 6
      | 5, 5 => 7
      | 6, k => (k : ℤ) + 1
      | _, _ => 1 := by rfl

private def exampleMonotone7 : MonotoneTriangle 7 where
  val := exampleMonotoneVal7
  row_strict' := fun i j ↦ by fin_cases i <;> fin_cases j <;> decide
  ne_le' := fun i hi j ↦ by
    fin_cases i <;> (try exact absurd hi (by decide)) <;> fin_cases j <;> decide +revert
  se_le' := fun i hi j ↦ by
    fin_cases i <;> (try exact absurd hi (by decide)) <;> fin_cases j <;> decide +revert

private lemma exampleMonotone7_val (i : Fin 7) (j : Fin (i.1 + 1)) :
    exampleMonotone7 i j = exampleMonotoneVal7 i j := rfl

private lemma exampleMonotone7_bottomRow (j : Fin 7) :
    exampleMonotone7.bottomRow j = (j : ℤ) + 1 := by
  rw [MonotoneTriangle.bottomRow_def]; fin_cases j <;> decide

private lemma exampleMonotone7_toASM_eq :
    (exampleMonotone7.toAlternatingSignMatrix exampleMonotone7_bottomRow).toMatrix =
      Matrix.of
        ![![0, 0, 0, 0, 1, 0, 0],
          ![0, 0, 0, 1, 0, 0, 0],
          ![0, 0, 0, 0, 0, 1, 0],
          ![1, 0, 0, -1, 0, 0, 1],
          ![0, 1, 0, 0, 0, 0, 0],
          ![0, 0, 0, 1, 0, 0, 0],
          ![0, 0, 1, 0, 0, 0, 0]] := by
  ext i j
  simp only [MonotoneTriangle.toAlternatingSignMatrix, Matrix.of_apply,
    MonotoneTriangle.rowFinset, Finset.mem_map, Finset.mem_univ, true_and,
    RelEmbedding.coe_toEmbedding, Fin.ext_iff, MonotoneTriangle.val_rowOrderEmb,
    exampleMonotone7_val]
  fin_cases i <;> fin_cases j <;> decide

/-- Explicit `7 × 7` alternating sign matrix produced by the worked example
(`main.tex`, lines 548–556). -/
def exampleASM7 : AlternatingSignMatrix 7 where
  toMatrix := Matrix.of
    ![![0, 0, 0, 0, 1, 0, 0],
      ![0, 0, 0, 1, 0, 0, 0],
      ![0, 0, 0, 0, 0, 1, 0],
      ![1, 0, 0, -1, 0, 0, 1],
      ![0, 1, 0, 0, 0, 0, 0],
      ![0, 0, 0, 1, 0, 0, 0],
      ![0, 0, 1, 0, 0, 0, 0]]
  isAlternatingSign' :=
    exampleMonotone7_toASM_eq ▸
      (exampleMonotone7.toAlternatingSignMatrix exampleMonotone7_bottomRow).isAlternatingSign

lemma exampleASM7_apply (i j : Fin 7) :
    exampleASM7 i j =
      (![![0, 0, 0, 0, 1, 0, 0],
         ![0, 0, 0, 1, 0, 0, 0],
         ![0, 0, 0, 0, 0, 1, 0],
         ![1, 0, 0, -1, 0, 0, 1],
         ![0, 1, 0, 0, 0, 0, 0],
         ![0, 0, 0, 1, 0, 0, 0],
         ![0, 0, 1, 0, 0, 0, 0]] : Matrix (Fin 7) (Fin 7) ℤ) i j := by rfl

/-- Complete verification of the Section 2 `7 × 7` worked example (`main.tex`, lines 480–556):
switching `exampleTrapezoid7` in `exampleRowIncreasing7` produces `exampleMonotoneVal7` with zero
inversions, matching `exampleASM7.toMonotoneTriangle` and realizing weighted projection
`v(exampleASM7) = (4, 3, 1, 4, 7, 5, 4)`. -/
theorem exampleASM7_construction :
    exampleTrapezoid7.switch.val = exampleMonotoneVal7 ∧
    (¬ ∃ p q : TriPos 7, IsInversion exampleTrapezoid7.switch.val p q) ∧
    exampleASM7.toMonotoneTriangle.val = exampleMonotoneVal7 ∧
    asmWeightedProjection exampleASM7 = ![4, 3, 1, 4, 7, 5, 4] := by
  have hdown : ∀ j : ℕ, exampleTrapezoid7.left ≤ j → j ≤ exampleTrapezoid7.right →
      ∀ hj : j ≤ exampleTrapezoid7.row,
        ¬ IsUpwardSubtriangle exampleRowIncreasing7 exampleTrapezoid7.row
          exampleTrapezoid7.hrow j hj := by
    intro j hj0 hj2 hj
    rw [exampleTrapezoid7_fields.2.1] at hj0
    rw [exampleTrapezoid7_fields.2.2] at hj2
    rw [isUpwardSubtriangle_iff, exampleRowIncreasing7_apply, exampleRowIncreasing7_apply]
    obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    all_goals decide +revert
  have hsw : exampleTrapezoid7.switch.val = exampleMonotoneVal7 := by
    ext i j
    rw [exampleTrapezoid7.switch_apply_of_all_downward hdown i j]
    simp only [exampleRowIncreasing7_apply]
    change (if hi0 : i.1 = 2 ∧ 0 ≤ j.1 ∧ j.1 ≤ 2 then
        exampleRowIncVal7 ⟨3, by decide⟩
          ⟨j.1 + 1, by change j.1 + 1 < 3 + 1; have := hi0.2.2; omega⟩
      else if hi1 : i.1 = 3 ∧ 1 ≤ j.1 ∧ 0 ≤ j.1 - 1 ∧ j.1 - 1 ≤ 2 then
        exampleRowIncVal7 ⟨2, by decide⟩
          ⟨j.1 - 1, by change j.1 - 1 < 2 + 1; have := hi1.2.2.2; omega⟩
      else exampleRowIncVal7 i j) = exampleMonotoneVal7 i j
    fin_cases i <;> fin_cases j <;> decide
  have hno : ¬ ∃ p q : TriPos 7, IsInversion exampleTrapezoid7.switch.val p q := by
    rw [hsw]
    rintro ⟨⟨⟨i₁, hi₁⟩, ⟨j₁, hj₁⟩⟩, ⟨⟨i₂, hi₂⟩, ⟨j₂, hj₂⟩⟩, hinv⟩
    rw [isInversion_iff, directStep_iff] at hinv
    obtain ⟨⟨hr, hc⟩ | ⟨hr, hc⟩, hlt⟩ := hinv
    · dsimp only at hr hc
      have hhi : i₂ + 1 < 7 := by rw [← hr]; exact hi₁
      have hp : (⟨⟨i₁, hi₁⟩, ⟨j₁, hj₁⟩⟩ : TriPos 7) =
          ⟨⟨i₂ + 1, hhi⟩, ⟨j₂, Nat.lt_succ_of_lt hj₂⟩⟩ := by
        cases hr; cases hc; rfl
      rw [hp, triEval_apply, triEval_apply] at hlt
      have hne := exampleMonotone7.ne_le ⟨i₂, hi₂⟩ hhi ⟨j₂, hj₂⟩
      rw [exampleMonotone7_val, exampleMonotone7_val] at hne
      exact absurd hlt (not_lt_of_ge hne)
    · dsimp only at hr hc
      have hhi : i₁ + 1 < 7 := by rw [← hr]; exact hi₂
      have hq : (⟨⟨i₂, hi₂⟩, ⟨j₂, hj₂⟩⟩ : TriPos 7) =
          ⟨⟨i₁ + 1, hhi⟩, ⟨j₁ + 1, Nat.succ_lt_succ hj₁⟩⟩ := by
        cases hr; cases hc; rfl
      rw [hq, triEval_apply, triEval_apply] at hlt
      have hse := exampleMonotone7.se_le ⟨i₁, hi₁⟩ hhi ⟨j₁, hj₁⟩
      rw [exampleMonotone7_val, exampleMonotone7_val] at hse
      exact absurd hlt (not_lt_of_ge hse)
  refine ⟨hsw, hno, ?_, ?_⟩
  · have hASM :
        exampleMonotone7.toAlternatingSignMatrix exampleMonotone7_bottomRow = exampleASM7 :=
      AlternatingSignMatrix.ext exampleMonotone7_toASM_eq
    have heq := congrArg (AlternatingSignMatrix.equivMonotoneTriangle 7) hASM
    change (AlternatingSignMatrix.equivMonotoneTriangle 7)
      ((AlternatingSignMatrix.equivMonotoneTriangle 7).symm
        ⟨exampleMonotone7, exampleMonotone7_bottomRow⟩) =
      AlternatingSignMatrix.equivMonotoneTriangle 7 exampleASM7 at heq
    rw [(AlternatingSignMatrix.equivMonotoneTriangle 7).apply_symm_apply] at heq
    exact congrArg (fun x ↦ x.1.val) heq.symm
  · ext j
    rw [asmWeightedProjection_apply]
    fin_cases j <;>
      simp [exampleASM7_apply, Fin.sum_univ_succ]

end Papers.arxiv_2212_11676
