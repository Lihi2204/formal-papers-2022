module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Goldwyn Millar, Michel Kulhandjian,
   Ayse Alaca, Saban Alaca, Claude D'Amours, Halim Yanikomeroglu, "Low-Density Spreading
   Design Based on an Algebraic Scheme for NOMA Systems", arXiv:2201.00204 (v1),
   https://arxiv.org/abs/2201.00204. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md. -/

public import PaperLib.Combinatorics.Configuration.BlockDesign
public import PaperLib.Combinatorics.Configuration.CyclicPlane
public import PaperLib.Combinatorics.DifferenceSet.Defs
public import PaperLib.Combinatorics.DifferenceSet.Singer
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Circulant

import Mathlib.FieldTheory.Finite.Basic

/-!
# Projective Plane Incidence Matrices and Singer's Difference-Set Theorem

This module formalizes Sections IV.A and the finite-field difference-set core of Section IV.B
(lines 640–677) of Millar, Kulhandjian, A. Alaca, S. Alaca, D'Amours, and Yanikomeroglu,
*Low-Density Spreading Design Based on an Algebraic Scheme for NOMA Systems* (`arXiv:2201.00204v1`):

- **Section IV.A** (lines 640–653, Eq. (2)): `IsProjectivePlaneIncidenceMatrix` (with canonical
  bridges to `Configuration.ProjectivePlane` and `Configuration.incidenceMatrix`),
  `IsCirculantMatrix` and `circulantIncidenceMatrix` (bridged to Mathlib's `Matrix.circulant`),
  and the Fano plane incidence matrix $\mathbf{I}_7$.
- **Section IV.B** (Theorem IV.1, lines 662–677): the relative Galois trace `galoisTrace`,
  `traceSubfield`, `traceKernel`, `singerTraceSet`, `singerTraceIncidenceMatrix`,
  `isDifferenceSet_singerTraceSet`, and `singer_theorem_circulant_incidenceMatrix`.

The projective-plane realization on $\mathbb{P}(\mathbb{F}_q^3)$, sharp transitivity of the Singer
collineation action, and the explicit $\mathbb{F}_3[x]/\langle x^3 + 2x + 1\rangle$ construction of
$\mathbf{I}_{13}$ are in `Papers.arxiv_2201_00204.SingerProjectivePlane`.

All results are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2201_00204.IsProjectivePlaneIncidenceMatrix`,
  `Papers.arxiv_2201_00204.isProjectivePlaneIncidenceMatrix_of_projectivePlane`,
  `Papers.arxiv_2201_00204.exists_projectivePlane_of_circulant_isDifferenceSet`
- `Papers.arxiv_2201_00204.IsCirculantMatrix`,
  `Papers.arxiv_2201_00204.circulantIncidenceMatrix`,
  `Papers.arxiv_2201_00204.circulantIncidenceMatrix_eq_circulant`,
  `Papers.arxiv_2201_00204.isCirculantMatrix_iff_exists_circulant`,
  `Papers.arxiv_2201_00204.isProjectivePlaneIncidenceMatrix_circulantIncidenceMatrix`
- `Papers.arxiv_2201_00204.fanoFirstColSet`, `Papers.arxiv_2201_00204.fanoIncidenceMatrix`
- `Papers.arxiv_2201_00204.galoisTrace`, `Papers.arxiv_2201_00204.singerTraceSet`,
  `Papers.arxiv_2201_00204.singerTraceIncidenceMatrix`,
  `Papers.arxiv_2201_00204.traceSubfield`, `Papers.arxiv_2201_00204.traceKernel`,
  `Papers.arxiv_2201_00204.isDifferenceSet_singerTraceSet`,
  `Papers.arxiv_2201_00204.singer_theorem_circulant_incidenceMatrix`

## Source correspondence

- `LDS_Algebraic_Letters.tex`:
  - Section IV.A (lines 640–653, Eq. (2)): `IsProjectivePlaneIncidenceMatrix`,
    `IsCirculantMatrix`, `circulantIncidenceMatrix`, `fanoFirstColSet`, `fanoIncidenceMatrix`.
  - Section IV.B, Theorem IV.1 (lines 662–677): `galoisTrace`, `singerTraceSet`,
    `singerTraceIncidenceMatrix`, `isDifferenceSet_singerTraceSet`,
    `singer_theorem_circulant_incidenceMatrix`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2201_00204

open Finset

/-! ### Section IV.A: Projective Plane Incidence Matrices, Circulant Matrices, and $\mathbf{I}_7$ -/

/-- Scoped `NeZero` witness for the projective plane size `k ^ 2 + k + 1`. -/
scoped instance instNeZeroSqAddSelfAddOne (k : ℕ) : NeZero (k ^ 2 + k + 1) :=
  ⟨by positivity⟩

/-- A `{0, 1}`-matrix `B` indexed by `ZMod n` is the incidence matrix of a finite projective plane
of order `k` if `n = k ^ 2 + k + 1`, every entry is `0` or `1`, every column and row has sum
`k + 1`, any two distinct columns or rows have inner product `1`, and `2 ≤ k`. -/
def IsProjectivePlaneIncidenceMatrix {n : ℕ} [NeZero n] (k : ℕ)
    (B : Matrix (ZMod n) (ZMod n) ℕ) : Prop :=
  n = k ^ 2 + k + 1 ∧
    (∀ i j : ZMod n, B i j = 0 ∨ B i j = 1) ∧
    (∀ j : ZMod n, (∑ i : ZMod n, B i j) = k + 1) ∧
    (∀ i : ZMod n, (∑ j : ZMod n, B i j) = k + 1) ∧
    (∀ j₁ j₂ : ZMod n, j₁ ≠ j₂ → (∑ i : ZMod n, B i j₁ * B i j₂) = 1) ∧
    (∀ i₁ i₂ : ZMod n, i₁ ≠ i₂ → (∑ j : ZMod n, B i₁ j * B i₂ j) = 1) ∧
    2 ≤ k

/-- Propositional unfolding of `IsProjectivePlaneIncidenceMatrix`. -/
lemma isProjectivePlaneIncidenceMatrix_def {n : ℕ} [NeZero n] (k : ℕ)
    (B : Matrix (ZMod n) (ZMod n) ℕ) :
    IsProjectivePlaneIncidenceMatrix k B =
      (n = k ^ 2 + k + 1 ∧
        (∀ i j : ZMod n, B i j = 0 ∨ B i j = 1) ∧
        (∀ j : ZMod n, (∑ i : ZMod n, B i j) = k + 1) ∧
        (∀ i : ZMod n, (∑ j : ZMod n, B i j) = k + 1) ∧
        (∀ j₁ j₂ : ZMod n, j₁ ≠ j₂ → (∑ i : ZMod n, B i j₁ * B i j₂) = 1) ∧
        (∀ i₁ i₂ : ZMod n, i₁ ≠ i₂ → (∑ j : ZMod n, B i₁ j * B i₂ j) = 1) ∧
        2 ≤ k) := by rfl

/-- Characterization of `IsProjectivePlaneIncidenceMatrix`. -/
@[simp, grind =]
lemma isProjectivePlaneIncidenceMatrix_iff {n : ℕ} [NeZero n] {k : ℕ}
    {B : Matrix (ZMod n) (ZMod n) ℕ} :
    IsProjectivePlaneIncidenceMatrix k B ↔
      n = k ^ 2 + k + 1 ∧
        (∀ i j : ZMod n, B i j = 0 ∨ B i j = 1) ∧
        (∀ j : ZMod n, (∑ i : ZMod n, B i j) = k + 1) ∧
        (∀ i : ZMod n, (∑ j : ZMod n, B i j) = k + 1) ∧
        (∀ j₁ j₂ : ZMod n, j₁ ≠ j₂ → (∑ i : ZMod n, B i j₁ * B i j₂) = 1) ∧
        (∀ i₁ i₂ : ZMod n, i₁ ≠ i₂ → (∑ j : ZMod n, B i₁ j * B i₂ j) = 1) ∧
        2 ≤ k := by rfl

/-- Accessor for the matrix size `n = k ^ 2 + k + 1`. -/
lemma IsProjectivePlaneIncidenceMatrix.size_eq {n k : ℕ} [NeZero n]
    {B : Matrix (ZMod n) (ZMod n) ℕ} (hB : IsProjectivePlaneIncidenceMatrix k B) :
    n = k ^ 2 + k + 1 := hB.1

/-- Accessor for `{0, 1}` entries of a projective plane incidence matrix. -/
lemma IsProjectivePlaneIncidenceMatrix.entry_zero_or_one {n k : ℕ} [NeZero n]
    {B : Matrix (ZMod n) (ZMod n) ℕ} (hB : IsProjectivePlaneIncidenceMatrix k B)
    (i j : ZMod n) : B i j = 0 ∨ B i j = 1 := hB.2.1 i j

/-- Accessor for column sums of a projective plane incidence matrix. -/
lemma IsProjectivePlaneIncidenceMatrix.col_sum {n k : ℕ} [NeZero n]
    {B : Matrix (ZMod n) (ZMod n) ℕ} (hB : IsProjectivePlaneIncidenceMatrix k B)
    (j : ZMod n) : (∑ i : ZMod n, B i j) = k + 1 := hB.2.2.1 j

/-- Accessor for row sums of a projective plane incidence matrix. -/
lemma IsProjectivePlaneIncidenceMatrix.row_sum {n k : ℕ} [NeZero n]
    {B : Matrix (ZMod n) (ZMod n) ℕ} (hB : IsProjectivePlaneIncidenceMatrix k B)
    (i : ZMod n) : (∑ j : ZMod n, B i j) = k + 1 := hB.2.2.2.1 i

/-- Accessor for distinct-column inner products of a projective plane incidence matrix. -/
lemma IsProjectivePlaneIncidenceMatrix.col_dot {n k : ℕ} [NeZero n]
    {B : Matrix (ZMod n) (ZMod n) ℕ} (hB : IsProjectivePlaneIncidenceMatrix k B)
    {j₁ j₂ : ZMod n} (hne : j₁ ≠ j₂) : (∑ i : ZMod n, B i j₁ * B i j₂) = 1 :=
  hB.2.2.2.2.1 j₁ j₂ hne

/-- Accessor for distinct-row inner products of a projective plane incidence matrix. -/
lemma IsProjectivePlaneIncidenceMatrix.row_dot {n k : ℕ} [NeZero n]
    {B : Matrix (ZMod n) (ZMod n) ℕ} (hB : IsProjectivePlaneIncidenceMatrix k B)
    {i₁ i₂ : ZMod n} (hne : i₁ ≠ i₂) : (∑ j : ZMod n, B i₁ j * B i₂ j) = 1 :=
  hB.2.2.2.2.2.1 i₁ i₂ hne

/-- Accessor for the non-degeneracy bound `2 ≤ k` on the projective plane order. -/
lemma IsProjectivePlaneIncidenceMatrix.two_le {n k : ℕ} [NeZero n]
    {B : Matrix (ZMod n) (ZMod n) ℕ} (hB : IsProjectivePlaneIncidenceMatrix k B) :
    2 ≤ k := hB.2.2.2.2.2.2

/-- A square matrix `M` indexed by `ZMod n` is *circulant* if shifting both row and column indices
by `1` preserves entries: `M (i + 1) (j + 1) = M i j` for all `i, j : ZMod n`. -/
def IsCirculantMatrix {n : ℕ} {R : Type*} (M : Matrix (ZMod n) (ZMod n) R) : Prop :=
  ∀ i j : ZMod n, M (i + 1) (j + 1) = M i j

/-- Propositional unfolding of `IsCirculantMatrix`. -/
lemma isCirculantMatrix_def {n : ℕ} {R : Type*} (M : Matrix (ZMod n) (ZMod n) R) :
    IsCirculantMatrix M = ∀ i j : ZMod n, M (i + 1) (j + 1) = M i j := by rfl

/-- Characterization of `IsCirculantMatrix`. -/
@[simp, grind =]
lemma isCirculantMatrix_iff {n : ℕ} {R : Type*} {M : Matrix (ZMod n) (ZMod n) R} :
    IsCirculantMatrix M ↔ ∀ i j : ZMod n, M (i + 1) (j + 1) = M i j := by rfl

/-- In a circulant matrix `M`, shifting both indices by any integer `z : ℤ` preserves entries. -/
lemma IsCirculantMatrix.apply_add_intCast {n : ℕ} {R : Type*} {M : Matrix (ZMod n) (ZMod n) R}
    (hM : IsCirculantMatrix M) (i j : ZMod n) (z : ℤ) :
    M (i + (z : ZMod n)) (j + (z : ZMod n)) = M i j := by
  induction z using Int.induction_on with
  | zero => simp
  | succ k ih => rw [Int.cast_add, Int.cast_one, ← add_assoc i, ← add_assoc j, hM, ih]
  | pred k ih =>
    have hstep := hM (i + ((↑(-↑k : ℤ) : ZMod n) - 1)) (j + ((↑(-↑k : ℤ) : ZMod n) - 1))
    rw [show i + ((↑(-↑k : ℤ) : ZMod n) - 1) + 1 = i + (↑(-↑k : ℤ) : ZMod n) by ring,
      show j + ((↑(-↑k : ℤ) : ZMod n) - 1) + 1 = j + (↑(-↑k : ℤ) : ZMod n) by ring] at hstep
    rw [Int.cast_sub, Int.cast_one, ← hstep, ih]

/-- In a circulant matrix `M`, shifting both indices by any `d : ZMod n` preserves entries. -/
lemma IsCirculantMatrix.apply_add {n : ℕ} {R : Type*} {M : Matrix (ZMod n) (ZMod n) R}
    (hM : IsCirculantMatrix M) (i j d : ZMod n) : M (i + d) (j + d) = M i j := by
  cases n with
  | zero => exact hM.apply_add_intCast i j d
  | succ m =>
    have hd : d = ((d.val : ℤ) : ZMod (m + 1)) := by simp
    rw [hd]; exact hM.apply_add_intCast i j d.val

/-- Every entry `M i j` of a circulant matrix is determined by its first column at row `i - j`. -/
theorem IsCirculantMatrix.apply_eq_sub_zero {n : ℕ} {R : Type*} {M : Matrix (ZMod n) (ZMod n) R}
    (hM : IsCirculantMatrix M) (i j : ZMod n) : M i j = M (i - j) 0 := by
  simpa using hM.apply_add (i - j) 0 j

/-- `IsCirculantMatrix M` is equivalent to `M = Matrix.circulant v` for some generator vector
`v : ZMod n → R`. -/
theorem isCirculantMatrix_iff_exists_circulant {n : ℕ} {R : Type*}
    {M : Matrix (ZMod n) (ZMod n) R} :
    IsCirculantMatrix M ↔ ∃ v : ZMod n → R, M = Matrix.circulant v :=
  ⟨fun hM ↦ ⟨fun i ↦ M i 0, Matrix.ext fun i j ↦ by
      simpa [Matrix.circulant_apply] using hM.apply_eq_sub_zero i j⟩,
   fun ⟨v, hv⟩ ↦ by
      subst hv; rw [isCirculantMatrix_iff]; intro i j
      simp [Matrix.circulant_apply, add_sub_add_right_eq_sub]⟩

/-- The circulant `{0, 1}`-incidence matrix associated to a first-column index subset
`D : Finset (ZMod n)`, with `(i, j)`-entry equal to `1` if `i - j ∈ D` and `0` otherwise. -/
@[expose] def circulantIncidenceMatrix {n : ℕ} (D : Finset (ZMod n)) :
    Matrix (ZMod n) (ZMod n) ℕ :=
  Matrix.of (fun i j ↦ if i - j ∈ D then 1 else 0)

/-- Definitional unfolding of `circulantIncidenceMatrix`. -/
lemma circulantIncidenceMatrix_def {n : ℕ} (D : Finset (ZMod n)) :
    circulantIncidenceMatrix D = Matrix.of (fun i j ↦ if i - j ∈ D then 1 else 0) := rfl

/-- Evaluation of `circulantIncidenceMatrix D` at row `i` and column `j`. -/
@[simp, grind =]
lemma circulantIncidenceMatrix_apply {n : ℕ} (D : Finset (ZMod n)) (i j : ZMod n) :
    circulantIncidenceMatrix D i j = if i - j ∈ D then 1 else 0 := rfl

/-- `circulantIncidenceMatrix D` coincides with Mathlib's `Matrix.circulant` applied to the
indicator vector of `D`. -/
theorem circulantIncidenceMatrix_eq_circulant {n : ℕ} (D : Finset (ZMod n)) :
    circulantIncidenceMatrix D = Matrix.circulant (fun i ↦ if i ∈ D then 1 else 0) := rfl

/-- For any `D : Finset (ZMod n)`, `circulantIncidenceMatrix D` is circulant. -/
theorem isCirculantMatrix_circulantIncidenceMatrix {n : ℕ} (D : Finset (ZMod n)) :
    IsCirculantMatrix (circulantIncidenceMatrix D) :=
  isCirculantMatrix_iff_exists_circulant.mpr ⟨_, circulantIncidenceMatrix_eq_circulant D⟩

/-- Every column `j` of `circulantIncidenceMatrix D` has sum `#D`. -/
lemma sum_col_circulantIncidenceMatrix {n : ℕ} [NeZero n] (D : Finset (ZMod n)) (j : ZMod n) :
    (∑ i : ZMod n, circulantIncidenceMatrix D i j) = #D := by
  simp only [circulantIncidenceMatrix_apply]
  rw [Fintype.sum_equiv (Equiv.subRight j)
      (fun i ↦ if i - j ∈ D then (1 : ℕ) else 0)
      (fun x ↦ if x ∈ D then (1 : ℕ) else 0) (fun _ ↦ rfl),
    sum_boole, filter_mem_eq_inter, univ_inter, Nat.cast_id]

/-- Every row `i` of `circulantIncidenceMatrix D` has sum `#D`. -/
lemma sum_row_circulantIncidenceMatrix {n : ℕ} [NeZero n] (D : Finset (ZMod n)) (i : ZMod n) :
    (∑ j : ZMod n, circulantIncidenceMatrix D i j) = #D := by
  simp only [circulantIncidenceMatrix_apply]
  rw [Fintype.sum_equiv (Equiv.subLeft i)
      (fun j ↦ if i - j ∈ D then (1 : ℕ) else 0)
      (fun x ↦ if x ∈ D then (1 : ℕ) else 0) (fun _ ↦ rfl),
    sum_boole, filter_mem_eq_inter, univ_inter, Nat.cast_id]

/-- The inner product of columns `j₁` and `j₂` of `circulantIncidenceMatrix D` equals the
difference multiplicity `#((D ×ˢ D).filter (fun p ↦ p.1 - p.2 = j₂ - j₁))`. -/
lemma sum_mul_col_circulantIncidenceMatrix {n : ℕ} [NeZero n] (D : Finset (ZMod n))
    (j₁ j₂ : ZMod n) :
    (∑ i : ZMod n, circulantIncidenceMatrix D i j₁ * circulantIncidenceMatrix D i j₂) =
      #((D ×ˢ D).filter (fun p ↦ p.1 - p.2 = j₂ - j₁)) := by
  have hmul : ∀ i : ZMod n, circulantIncidenceMatrix D i j₁ * circulantIncidenceMatrix D i j₂ =
      if i - j₁ ∈ D ∧ i - j₂ ∈ D then 1 else 0 := fun i ↦ by
    simp only [circulantIncidenceMatrix_apply]; split_ifs <;> simp_all
  simp_rw [hmul, sum_boole, Nat.cast_id]
  refine Finset.card_bij (fun i _ ↦ (i - j₁, i - j₂))
    (fun i hi ↦ mem_filter.mpr ⟨mem_product.mpr (mem_filter.mp hi).2, by ring⟩)
    (fun _ _ _ _ h ↦ sub_left_inj.mp (Prod.mk.inj h).1) fun ⟨a, b⟩ hp ↦ ?_
  rw [mem_filter, mem_product] at hp
  have hb : a + j₁ - j₂ = b := by
    calc a + j₁ - j₂ = (a - b) + b + j₁ - j₂ := by ring
      _ = (j₂ - j₁) + b + j₁ - j₂ := by rw [hp.2]
      _ = b := by ring
  exact ⟨a + j₁, mem_filter.mpr ⟨mem_univ _, by simpa using hp.1.1, hb ▸ hp.1.2⟩,
    Prod.ext (add_sub_cancel_right a j₁) hb⟩

/-- The inner product of rows `i₁` and `i₂` of `circulantIncidenceMatrix D` equals the
difference multiplicity `#((D ×ˢ D).filter (fun p ↦ p.1 - p.2 = i₁ - i₂))`. -/
lemma sum_mul_row_circulantIncidenceMatrix {n : ℕ} [NeZero n] (D : Finset (ZMod n))
    (i₁ i₂ : ZMod n) :
    (∑ j : ZMod n, circulantIncidenceMatrix D i₁ j * circulantIncidenceMatrix D i₂ j) =
      #((D ×ˢ D).filter (fun p ↦ p.1 - p.2 = i₁ - i₂)) := by
  have hmul : ∀ j : ZMod n, circulantIncidenceMatrix D i₁ j * circulantIncidenceMatrix D i₂ j =
      if i₁ - j ∈ D ∧ i₂ - j ∈ D then 1 else 0 := fun j ↦ by
    simp only [circulantIncidenceMatrix_apply]; split_ifs <;> simp_all
  simp_rw [hmul, sum_boole, Nat.cast_id]
  refine Finset.card_bij (fun j _ ↦ (i₁ - j, i₂ - j))
    (fun j hj ↦ mem_filter.mpr ⟨mem_product.mpr (mem_filter.mp hj).2, by ring⟩)
    (fun _ _ _ _ h ↦ sub_right_inj.mp (Prod.mk.inj h).1) fun ⟨a, b⟩ hp ↦ ?_
  rw [mem_filter, mem_product] at hp
  have hb : i₂ - (i₁ - a) = b := by
    calc i₂ - (i₁ - a) = i₂ - i₁ + a := by ring
      _ = -(i₁ - i₂) + a := by ring
      _ = -(a - b) + a := by rw [hp.2]
      _ = b := by ring
  exact ⟨i₁ - a, mem_filter.mpr ⟨mem_univ _, by simpa using hp.1.1, hb ▸ hp.1.2⟩,
    Prod.ext (sub_sub_cancel i₁ a) hb⟩

/-- If `D : Finset (ZMod n)` is a `(n, k + 1, 1)`-difference set with `2 ≤ k` and
`n = k ^ 2 + k + 1`, then `circulantIncidenceMatrix D` is a projective plane incidence matrix of
order `k`. -/
theorem isProjectivePlaneIncidenceMatrix_circulantIncidenceMatrix {n k : ℕ} [NeZero n]
    {D : Finset (ZMod n)} (hk : 2 ≤ k) (hn : n = k ^ 2 + k + 1)
    (hD : D.IsDifferenceSet n (k + 1) 1) :
    IsProjectivePlaneIncidenceMatrix k (circulantIncidenceMatrix D) := by
  refine ⟨hn, fun i j ↦ ?_, fun j ↦ ?_, fun i ↦ ?_, fun j₁ j₂ hne ↦ ?_, fun i₁ i₂ hne ↦ ?_, hk⟩
  · simp only [circulantIncidenceMatrix_apply]; split_ifs <;> simp
  · rw [sum_col_circulantIncidenceMatrix, hD.card]
  · rw [sum_row_circulantIncidenceMatrix, hD.card]
  · rw [sum_mul_col_circulantIncidenceMatrix]
    exact hD.card_filter_sub_eq (sub_ne_zero.mpr hne.symm)
  · rw [sum_mul_row_circulantIncidenceMatrix]
    exact hD.card_filter_sub_eq (sub_ne_zero.mpr hne)

/-- Any finite `Configuration.ProjectivePlane P L` of order `k`, enumerated by bijections
`eP : ZMod n ≃ P` and `eL : ZMod n ≃ L`, has permuted incidence matrix satisfying
`IsProjectivePlaneIncidenceMatrix k`. -/
theorem isProjectivePlaneIncidenceMatrix_of_projectivePlane {P L : Type*} [Membership P L]
    [Finite P] [Finite L] [Configuration.ProjectivePlane P L] {n : ℕ} [NeZero n]
    (eP : ZMod n ≃ P) (eL : ZMod n ≃ L) :
    IsProjectivePlaneIncidenceMatrix (Configuration.ProjectivePlane.order P L)
      ((Configuration.incidenceMatrix ℕ P L).submatrix eP eL) := by
  classical
  cases nonempty_fintype P
  cases nonempty_fintype L
  refine ⟨?_, fun i j ↦ ?_, fun j ↦ ?_, fun i ↦ ?_, fun j₁ j₂ hne ↦ ?_, fun i₁ i₂ hne ↦ ?_,
    Configuration.ProjectivePlane.one_lt_order P L⟩
  · rw [← ZMod.card n, Fintype.card_congr eP, Configuration.ProjectivePlane.card_points P L]
  · simp only [Matrix.submatrix_apply, Configuration.incidenceMatrix_apply]; split_ifs <;> simp
  · simp only [Matrix.submatrix_apply]
    rw [Fintype.sum_equiv eP _ (fun p ↦ Configuration.incidenceMatrix ℕ P L p (eL j)) (fun _ ↦ rfl),
      Configuration.sum_incidenceMatrix_col ℕ P (eL j), Nat.cast_id,
      Configuration.ProjectivePlane.pointCount_eq P (eL j)]
  · simp only [Matrix.submatrix_apply]
    rw [Fintype.sum_equiv eL _ (fun l ↦ Configuration.incidenceMatrix ℕ P L (eP i) l) (fun _ ↦ rfl),
      Configuration.sum_incidenceMatrix_row ℕ L (eP i), Nat.cast_id,
      Configuration.ProjectivePlane.lineCount_eq L (eP i)]
  · simp only [Matrix.submatrix_apply]
    rw [Fintype.sum_equiv eP _ (fun p ↦ Configuration.incidenceMatrix ℕ P L p (eL j₁) *
        Configuration.incidenceMatrix ℕ P L p (eL j₂)) (fun _ ↦ rfl)]
    have hmul : (∑ p : P, Configuration.incidenceMatrix ℕ P L p (eL j₁) *
          Configuration.incidenceMatrix ℕ P L p (eL j₂)) =
        ((Configuration.incidenceMatrix ℕ P L).transpose *
          Configuration.incidenceMatrix ℕ P L) (eL j₁) (eL j₂) := by simp [Matrix.mul_apply]
    rw [hmul, Configuration.incidenceMatrix_transpose_mul_apply, Nat.cast_id]
    obtain ⟨p₀, hp₀, huniq⟩ :=
      Configuration.HasPoints.existsUnique_point (P := P) (L := L)
        (eL j₁) (eL j₂) (eL.injective.ne hne)
    have : Unique {p : P // p ∈ eL j₁ ∧ p ∈ eL j₂} :=
      ⟨⟨⟨p₀, hp₀⟩⟩, fun q ↦ Subtype.ext (huniq q.1 q.2)⟩
    exact Nat.card_unique
  · simp only [Matrix.submatrix_apply]
    rw [Fintype.sum_equiv eL _ (fun l ↦ Configuration.incidenceMatrix ℕ P L (eP i₁) l *
        Configuration.incidenceMatrix ℕ P L (eP i₂) l) (fun _ ↦ rfl)]
    have hmul : (∑ l : L, Configuration.incidenceMatrix ℕ P L (eP i₁) l *
          Configuration.incidenceMatrix ℕ P L (eP i₂) l) =
        (Configuration.incidenceMatrix ℕ P L *
          (Configuration.incidenceMatrix ℕ P L).transpose) (eP i₁) (eP i₂) := by
      simp [Matrix.mul_apply]
    rw [hmul, Configuration.incidenceMatrix_mul_transpose_apply, Nat.cast_id]
    obtain ⟨l₀, hl₀, huniq⟩ :=
      Configuration.HasLines.existsUnique_line (P := P) (L := L)
        (eP i₁) (eP i₂) (eP.injective.ne hne)
    have : Unique {l : L // eP i₁ ∈ l ∧ eP i₂ ∈ l} :=
      ⟨⟨⟨l₀, hl₀⟩⟩, fun q ↦ Subtype.ext (huniq q.1 q.2)⟩
    exact Nat.card_unique

/-- The circulant incidence matrix `circulantIncidenceMatrix D` equals the permuted
`Configuration.incidenceMatrix` of the cyclic configuration `(ZMod n, CyclicLine n D)`. -/
theorem circulantIncidenceMatrix_eq_incidenceMatrix_cyclicLine {n : ℕ} (D : Finset (ZMod n)) :
    circulantIncidenceMatrix D =
      (Configuration.incidenceMatrix ℕ (ZMod n) (Configuration.CyclicLine n D)).submatrix
        (Equiv.refl (ZMod n)) (Configuration.CyclicLine.equiv n D).symm := by
  ext i j
  simp [Matrix.submatrix_apply, Configuration.incidenceMatrix_apply, circulantIncidenceMatrix_apply]

/-- For any `(n, k + 1, 1)`-difference set `D` with `2 ≤ k` and `n = k ^ 2 + k + 1`,
`Configuration.CyclicLine.projectivePlaneOfIsDifferenceSet` yields a `Configuration.ProjectivePlane`
of order `k` whose `Configuration.incidenceMatrix` coincides with `circulantIncidenceMatrix D`. -/
theorem exists_projectivePlane_of_circulant_isDifferenceSet {n k : ℕ} [NeZero n]
    {D : Finset (ZMod n)} (hk : 2 ≤ k) (hn : n = k ^ 2 + k + 1)
    (hD : D.IsDifferenceSet n (k + 1) 1) :
    ∃ (inst : Configuration.ProjectivePlane (ZMod n) (Configuration.CyclicLine n D)),
      @Configuration.ProjectivePlane.order (ZMod n) (Configuration.CyclicLine n D) _ inst = k ∧
        (Configuration.incidenceMatrix ℕ (ZMod n) (Configuration.CyclicLine n D)).submatrix
          (Equiv.refl (ZMod n)) (Configuration.CyclicLine.equiv n D).symm =
          circulantIncidenceMatrix D :=
  ⟨Configuration.CyclicLine.projectivePlaneOfIsDifferenceSet hk hn hD,
   Configuration.CyclicLine.order_eq_of_isDifferenceSet hk hn hD,
   (circulantIncidenceMatrix_eq_incidenceMatrix_cyclicLine D).symm⟩

/-- First-column support set `{1, 2, 4}` in `ZMod 7` of the Fano plane matrix $\mathbf{I}_7$. -/
@[expose] def fanoFirstColSet : Finset (ZMod 7) := {1, 2, 4}

/-- Definitional unfolding of `fanoFirstColSet`. -/
lemma fanoFirstColSet_def : fanoFirstColSet = ({1, 2, 4} : Finset (ZMod 7)) := rfl

/-- Membership characterization for `fanoFirstColSet`. -/
@[simp, grind =]
lemma mem_fanoFirstColSet {x : ZMod 7} : x ∈ fanoFirstColSet ↔ x = 1 ∨ x = 2 ∨ x = 4 := by
  simp [fanoFirstColSet]

/-- The Fano plane incidence matrix $\mathbf{I}_7$. -/
@[expose] def fanoIncidenceMatrix : Matrix (ZMod 7) (ZMod 7) ℕ :=
  circulantIncidenceMatrix fanoFirstColSet

/-- Definitional unfolding of `fanoIncidenceMatrix`. -/
lemma fanoIncidenceMatrix_def :
    fanoIncidenceMatrix = circulantIncidenceMatrix fanoFirstColSet := rfl

/-- Entry evaluation of `fanoIncidenceMatrix`. -/
@[simp, grind =]
lemma fanoIncidenceMatrix_apply (i j : ZMod 7) :
    fanoIncidenceMatrix i j = if i - j ∈ fanoFirstColSet then 1 else 0 := rfl

/-- `fanoFirstColSet = {1, 2, 4}` is a `(7, 3, 1)`-difference set in `ZMod 7`. -/
theorem isDifferenceSet_fanoFirstColSet : fanoFirstColSet.IsDifferenceSet 7 3 1 :=
  Finset.isDifferenceSet_paleySevenDiffSet

/-- The Fano plane incidence matrix $\mathbf{I}_7$ is circulant. -/
theorem isCirculantMatrix_fanoIncidenceMatrix : IsCirculantMatrix fanoIncidenceMatrix :=
  isCirculantMatrix_circulantIncidenceMatrix fanoFirstColSet

/-- The Fano plane incidence matrix $\mathbf{I}_7$ is a projective plane incidence matrix of order
$k = 2$. -/
theorem isProjectivePlaneIncidenceMatrix_fanoIncidenceMatrix :
    IsProjectivePlaneIncidenceMatrix 2 fanoIncidenceMatrix :=
  isProjectivePlaneIncidenceMatrix_circulantIncidenceMatrix le_rfl rfl
    isDifferenceSet_fanoFirstColSet

/-- The first column of $\mathbf{I}_7$ is `[0, 1, 1, 0, 1, 0, 0]^T`. -/
theorem fanoIncidenceMatrix_col_zero :
    List.ofFn (fun i : Fin 7 ↦ fanoIncidenceMatrix (i.val : ZMod 7) 0) =
      [0, 1, 1, 0, 1, 0, 0] := by decide

/-- Entry-by-entry verification of $\mathbf{I}_7$. -/
theorem fanoIncidenceMatrix_eq_table :
    List.ofFn (fun i : Fin 7 ↦
      List.ofFn (fun j : Fin 7 ↦ fanoIncidenceMatrix (i.val : ZMod 7) (j.val : ZMod 7))) =
      [[0, 0, 0, 1, 0, 1, 1], [1, 0, 0, 0, 1, 0, 1], [1, 1, 0, 0, 0, 1, 0],
       [0, 1, 1, 0, 0, 0, 1], [1, 0, 1, 1, 0, 0, 0], [0, 1, 0, 1, 1, 0, 0],
       [0, 0, 1, 0, 1, 1, 0]] := by decide

/-! ### Section IV.B: Relative Galois Trace and Singer's Difference-Set Theorem -/

/-- The relative Galois trace $\mathrm{Tr}(\gamma) = \gamma + \gamma^q + \gamma^{q^2}$ for a cubic
extension $\mathbb{F}_{q^3}/\mathbb{F}_q$. -/
@[expose] def galoisTrace {E : Type*} [CommSemiring E] (q : ℕ) (x : E) : E :=
  x + x ^ q + x ^ (q ^ 2)

/-- Definitional unfolding of `galoisTrace`. -/
lemma galoisTrace_def {E : Type*} [CommSemiring E] (q : ℕ) (x : E) :
    galoisTrace q x = x + x ^ q + x ^ (q ^ 2) := rfl

/-- Evaluation of `galoisTrace q x`. -/
@[grind =]
lemma galoisTrace_apply {E : Type*} [CommSemiring E] (q : ℕ) (x : E) :
    galoisTrace q x = x + x ^ q + x ^ (q ^ 2) := rfl

/-- When `0 < q`, `galoisTrace q 0 = 0`. -/
lemma galoisTrace_zero {E : Type*} [CommSemiring E] {q : ℕ} (hq : 0 < q) :
    galoisTrace q (0 : E) = 0 := by
  simp [galoisTrace, zero_pow hq.ne', zero_pow (by positivity : q ^ 2 ≠ 0)]

/-- Additivity of `galoisTrace (p ^ k)` in characteristic `p`. -/
lemma galoisTrace_add {E : Type*} [CommRing E] (p : ℕ) [Fact p.Prime] [CharP E p] (k : ℕ)
    (x y : E) :
    galoisTrace (p ^ k) (x + y) = galoisTrace (p ^ k) x + galoisTrace (p ^ k) y := by
  have hsq : (p ^ k) ^ 2 = p ^ (k * 2) := (pow_mul p k 2).symm
  simp only [galoisTrace, hsq, add_pow_char_pow]; ring

/-- Negation equivariance of `galoisTrace (p ^ k)` in characteristic `p`. -/
lemma galoisTrace_neg {E : Type*} [CommRing E] (p : ℕ) [Fact p.Prime] [CharP E p] (k : ℕ)
    (x : E) : galoisTrace (p ^ k) (-x) = -galoisTrace (p ^ k) x := by
  have h0 : galoisTrace (p ^ k) (x + -x) = 0 := by
    rw [add_neg_cancel, galoisTrace_zero (pow_pos (Fact.out : p.Prime).pos k)]
  rw [galoisTrace_add p k] at h0; exact eq_neg_of_add_eq_zero_right h0

/-- Subtraction linearity of `galoisTrace (p ^ k)` in characteristic `p`. -/
lemma galoisTrace_sub {E : Type*} [CommRing E] (p : ℕ) [Fact p.Prime] [CharP E p] (k : ℕ)
    (x y : E) :
    galoisTrace (p ^ k) (x - y) = galoisTrace (p ^ k) x - galoisTrace (p ^ k) y := by
  rw [sub_eq_add_neg, galoisTrace_add p k, galoisTrace_neg p k, ← sub_eq_add_neg]

/-- `galoisTrace q` is linear with respect to scalars `c` satisfying `c ^ q = c`. -/
lemma galoisTrace_smul_subfield {E : Type*} [CommSemiring E] {q : ℕ} {c : E} (hc : c ^ q = c)
    (x : E) : galoisTrace q (c * x) = c * galoisTrace q x := by
  have hc2 : c ^ (q ^ 2) = c := by rw [sq, pow_mul, hc, hc]
  simp only [galoisTrace, mul_pow, hc, hc2]; ring

/-- `galoisTrace q (x ^ q) = galoisTrace q x` whenever `x ^ (q ^ 3) = x`. -/
lemma galoisTrace_pow_q {E : Type*} [CommSemiring E] {q : ℕ} {x : E} (hx : x ^ (q ^ 3) = x) :
    galoisTrace q (x ^ q) = galoisTrace q x := by
  have h2 : (x ^ q) ^ q = x ^ (q ^ 2) := by rw [← pow_mul, ← sq]
  have h3 : (x ^ q) ^ (q ^ 2) = x := by rw [← pow_mul, show q * q ^ 2 = q ^ 3 by ring, hx]
  simp only [galoisTrace, h2, h3]; ring

/-- In characteristic `p` with `q = p ^ k`, `(galoisTrace q x) ^ q = galoisTrace q x` whenever
`x ^ (q ^ 3) = x`. -/
lemma pow_q_galoisTrace {E : Type*} [CommRing E] (p : ℕ) [Fact p.Prime] [CharP E p] (k : ℕ)
    {x : E} (hx : x ^ ((p ^ k) ^ 3) = x) :
    (galoisTrace (p ^ k) x) ^ (p ^ k) = galoisTrace (p ^ k) x := by
  have h2 : (x ^ (p ^ k)) ^ (p ^ k) = x ^ ((p ^ k) ^ 2) := by rw [← pow_mul, ← sq]
  have h3 : (x ^ ((p ^ k) ^ 2)) ^ (p ^ k) = x := by
    rw [← pow_mul, show (p ^ k) ^ 2 * p ^ k = (p ^ k) ^ 3 by ring, hx]
  dsimp [galoisTrace]; rw [add_pow_char_pow, add_pow_char_pow, h2, h3]; ring

/-- Singer's trace-zero exponent set
`{i ∈ ZMod (q ^ 2 + q + 1) | galoisTrace q (α ^ i.val) = 0}`. -/
@[expose] def singerTraceSet {E : Type*} [Field E] [DecidableEq E] (q : ℕ) (α : Eˣ) :
    Finset (ZMod (q ^ 2 + q + 1)) :=
  univ.filter (fun i : ZMod (q ^ 2 + q + 1) ↦ galoisTrace q ((α ^ i.val : Eˣ) : E) = 0)

/-- Definitional unfolding of `singerTraceSet`. -/
lemma singerTraceSet_def {E : Type*} [Field E] [DecidableEq E] (q : ℕ) (α : Eˣ) :
    singerTraceSet q α =
      univ.filter (fun i : ZMod (q ^ 2 + q + 1) ↦ galoisTrace q ((α ^ i.val : Eˣ) : E) = 0) :=
  rfl

/-- Membership characterization for `singerTraceSet q α`. -/
@[simp, grind =]
lemma mem_singerTraceSet {E : Type*} [Field E] [DecidableEq E] {q : ℕ} {α : Eˣ}
    {i : ZMod (q ^ 2 + q + 1)} :
    i ∈ singerTraceSet q α ↔ galoisTrace q ((α ^ i.val : Eˣ) : E) = 0 := by simp [singerTraceSet]

/-- The circulant incidence matrix constructed from Singer's trace-zero set `singerTraceSet q α`. -/
@[expose] def singerTraceIncidenceMatrix {E : Type*} [Field E] [DecidableEq E] (q : ℕ)
    (α : Eˣ) : Matrix (ZMod (q ^ 2 + q + 1)) (ZMod (q ^ 2 + q + 1)) ℕ :=
  circulantIncidenceMatrix (singerTraceSet q α)

/-- Definitional unfolding of `singerTraceIncidenceMatrix`. -/
lemma singerTraceIncidenceMatrix_def {E : Type*} [Field E] [DecidableEq E] (q : ℕ)
    (α : Eˣ) :
    singerTraceIncidenceMatrix q α = circulantIncidenceMatrix (singerTraceSet q α) := rfl

/-- The first column (column `0`) of `singerTraceIncidenceMatrix q α` has entry `1` at row `i` if
`galoisTrace q (α ^ i.val) = 0` and `0` otherwise. -/
@[simp, grind =]
theorem singerTraceIncidenceMatrix_col_zero {E : Type*} [Field E] [DecidableEq E]
    (q : ℕ) (α : Eˣ) (i : ZMod (q ^ 2 + q + 1)) :
    singerTraceIncidenceMatrix q α i 0 =
      if galoisTrace q ((α ^ i.val : Eˣ) : E) = 0 then 1 else 0 := by
  simp [singerTraceIncidenceMatrix]

section SingerTraceProof

/-- The fixed ground subfield $\mathbb{F}_q = \{x \in E \mid x^q = x\}$ inside a finite field $E$.
-/
def traceSubfield (E : Type*) [Field E] [Fintype E] [DecidableEq E] (q : ℕ) : Finset E :=
  univ.filter (fun x : E ↦ x ^ q = x)

/-- Definitional unfolding of `traceSubfield`. -/
lemma traceSubfield_def (E : Type*) [Field E] [Fintype E] [DecidableEq E] (q : ℕ) :
    traceSubfield E q = univ.filter (fun x : E ↦ x ^ q = x) := by rfl

/-- Membership characterization for `traceSubfield E q`. -/
@[simp, grind =]
lemma mem_traceSubfield {E : Type*} [Field E] [Fintype E] [DecidableEq E] {q : ℕ}
    {x : E} : x ∈ traceSubfield E q ↔ x ^ q = x := by simp [traceSubfield]

/-- `0` lies in `traceSubfield E q` whenever `0 < q`. -/
lemma zero_mem_traceSubfield {E : Type*} [Field E] [Fintype E] [DecidableEq E] {q : ℕ}
    (hq : 0 < q) : (0 : E) ∈ traceSubfield E q := mem_traceSubfield.mpr (zero_pow hq.ne')

/-- `1` lies in `traceSubfield E q`. -/
lemma one_mem_traceSubfield {E : Type*} [Field E] [Fintype E] [DecidableEq E] {q : ℕ} :
    (1 : E) ∈ traceSubfield E q := mem_traceSubfield.mpr (one_pow _)

/-- `traceSubfield E (p ^ k)` is closed under addition in characteristic `p`. -/
lemma add_mem_traceSubfield {E : Type*} [Field E] [Fintype E] [DecidableEq E]
    (p : ℕ) [Fact p.Prime] [CharP E p] (k : ℕ) {a b : E}
    (ha : a ∈ traceSubfield E (p ^ k)) (hb : b ∈ traceSubfield E (p ^ k)) :
    a + b ∈ traceSubfield E (p ^ k) := by
  rw [mem_traceSubfield] at ha hb ⊢; rw [add_pow_char_pow, ha, hb]

/-- `traceSubfield E q` is closed under multiplication. -/
lemma mul_mem_traceSubfield {E : Type*} [Field E] [Fintype E] [DecidableEq E] {q : ℕ}
    {a b : E} (ha : a ∈ traceSubfield E q) (hb : b ∈ traceSubfield E q) :
    a * b ∈ traceSubfield E q := by
  rw [mem_traceSubfield] at ha hb ⊢; rw [mul_pow, ha, hb]

/-- `traceSubfield E (p ^ k)` is closed under negation in characteristic `p`. -/
lemma neg_mem_traceSubfield {E : Type*} [Field E] [Fintype E] [DecidableEq E]
    (p : ℕ) [Fact p.Prime] [CharP E p] (k : ℕ) {b : E}
    (hb : b ∈ traceSubfield E (p ^ k)) : -b ∈ traceSubfield E (p ^ k) := by
  have h0 : (b + -b) ^ (p ^ k) = 0 := by
    rw [add_neg_cancel, zero_pow (pow_pos (Fact.out : p.Prime).pos k).ne']
  rw [mem_traceSubfield] at hb ⊢; rw [add_pow_char_pow, hb] at h0
  exact eq_neg_of_add_eq_zero_right h0

/-- `traceSubfield E (p ^ k)` is closed under subtraction in characteristic `p`. -/
lemma sub_mem_traceSubfield {E : Type*} [Field E] [Fintype E] [DecidableEq E]
    (p : ℕ) [Fact p.Prime] [CharP E p] (k : ℕ) {a b : E}
    (ha : a ∈ traceSubfield E (p ^ k)) (hb : b ∈ traceSubfield E (p ^ k)) :
    a - b ∈ traceSubfield E (p ^ k) := by
  rw [sub_eq_add_neg]; exact add_mem_traceSubfield p k ha (neg_mem_traceSubfield p k hb)

/-- `traceSubfield E q` is closed under multiplicative inversion. -/
lemma inv_mem_traceSubfield {E : Type*} [Field E] [Fintype E] [DecidableEq E] {q : ℕ}
    {a : E} (ha : a ∈ traceSubfield E q) : a⁻¹ ∈ traceSubfield E q := by
  rw [mem_traceSubfield] at ha ⊢; rw [inv_pow, ha]

/-- For a generator `g : Eˣ` of order `(q - 1) * m`, `g ^ r` lies in `traceSubfield E q` iff
`m ∣ r`. -/
lemma pow_mem_traceSubfield_iff_dvd {E : Type*} [Field E] [Fintype E] [DecidableEq E]
    {q m : ℕ} (hq : 1 < q) {g : Eˣ} (hord : orderOf g = (q - 1) * m) (r : ℕ) :
    ((g ^ r : Eˣ) : E) ∈ traceSubfield E q ↔ m ∣ r := by
  have hrq : r * q = r + r * (q - 1) := by
    calc r * q = r * (1 + (q - 1)) := by congr 1; omega
      _ = r + r * (q - 1) := by ring
  rw [mem_traceSubfield, ← Units.val_pow_eq_pow_val, ← pow_mul, hrq, pow_add, ← Units.ext_iff,
    mul_eq_left, ← orderOf_dvd_iff_pow_eq_one, hord, mul_comm (q - 1) m]
  exact mul_dvd_mul_iff_right (by omega)

private lemma exists_pow_lt_of_orderOf_eq_trace {E : Type*} [Field E] [Fintype E] {q m : ℕ}
    {g : Eˣ} (hord : orderOf g = (q - 1) * m) (hcard : Fintype.card E = (q - 1) * m + 1)
    (u : Eˣ) : ∃ r < (q - 1) * m, g ^ r = u := by
  classical
  have hinj : Set.InjOn (fun r : ℕ ↦ g ^ r) (range ((q - 1) * m) : Set ℕ) :=
    fun _ h₁ _ h₂ h ↦ pow_injOn_Iio_orderOf (hord ▸ mem_range.mp h₁) (hord ▸ mem_range.mp h₂) h
  have himg : (range ((q - 1) * m)).image (fun r : ℕ ↦ g ^ r) = univ :=
    eq_univ_of_card _ <| by
      rw [card_image_of_injOn hinj, card_range, Fintype.card_units, hcard, Nat.add_sub_cancel]
  rcases mem_image.mp (himg ▸ mem_univ u) with ⟨r, hr, rfl⟩
  exact ⟨r, mem_range.mp hr, rfl⟩

private lemma traceSubfield_erase_zero_eq_image {E : Type*} [Field E] [Fintype E] [DecidableEq E]
    {q m : ℕ} (hq : 1 < q) {g : Eˣ} (hord : orderOf g = (q - 1) * m)
    (hcard : Fintype.card E = (q - 1) * m + 1) :
    (traceSubfield E q).erase 0 =
      (range (q - 1)).image (fun j : ℕ ↦ ((g ^ (j * m) : Eˣ) : E)) := by
  ext x; simp only [mem_erase, mem_traceSubfield, mem_image, mem_range]
  refine ⟨fun ⟨hx0, hxq⟩ ↦ ?_, fun ⟨j, _, hx⟩ ↦ hx ▸ ⟨Units.ne_zero _, by
    rw [← mem_traceSubfield, pow_mem_traceSubfield_iff_dvd hq hord]; exact dvd_mul_left m j⟩⟩
  rcases exists_pow_lt_of_orderOf_eq_trace hord hcard (Units.mk0 x hx0) with ⟨r, hr, hru⟩
  rcases (pow_mem_traceSubfield_iff_dvd hq hord r).mp
    (by rw [mem_traceSubfield, hru]; exact hxq) with ⟨j, rfl⟩
  have hm_pos : 0 < m := Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt hr)
  exact ⟨j, by nlinarith, by rw [mul_comm j m, hru]; rfl⟩

private lemma card_traceSubfield_erase_zero {E : Type*} [Field E] [Fintype E] [DecidableEq E]
    {q m : ℕ} (hq : 1 < q) {g : Eˣ} (hord : orderOf g = (q - 1) * m)
    (hcard : Fintype.card E = (q - 1) * m + 1) :
    #((traceSubfield E q).erase 0) = q - 1 := by
  rw [traceSubfield_erase_zero_eq_image hq hord hcard]
  have hm : 0 < m := Nat.pos_of_mul_pos_left (hord ▸ orderOf_pos g)
  rw [card_image_of_injOn fun _ h₁ _ h₂ h ↦ Nat.eq_of_mul_eq_mul_right hm (pow_injOn_Iio_orderOf
    (hord ▸ Nat.mul_lt_mul_of_pos_right (mem_range.mp h₁) hm)
    (hord ▸ Nat.mul_lt_mul_of_pos_right (mem_range.mp h₂) hm) (Units.ext h)), card_range]

/-- The ground subfield `traceSubfield E q` has cardinality `q`. -/
lemma card_traceSubfield {E : Type*} [Field E] [Fintype E] [DecidableEq E]
    {q m : ℕ} (hq : 1 < q) {g : Eˣ} (hord : orderOf g = (q - 1) * m)
    (hcard : Fintype.card E = (q - 1) * m + 1) : #(traceSubfield E q) = q := by
  have h1 := card_erase_add_one (zero_mem_traceSubfield (E := E) (by omega : 0 < q))
  rw [card_traceSubfield_erase_zero hq hord hcard] at h1; omega

/-- Linear combinations `a * u₀ + b * u₁` with coefficients in `traceSubfield E (p ^ k)` are
injective whenever `u₀ ≠ 0` and `u₁` is not a scalar multiple of `u₀`. -/
lemma injOn_linearComb_traceSubfield {E : Type*} [Field E] [Fintype E] [DecidableEq E]
    (p : ℕ) [Fact p.Prime] [CharP E p] (k : ℕ) {u₀ u₁ : E} (hu₀ : u₀ ≠ 0)
    (hu₁ : ∀ c ∈ traceSubfield E (p ^ k), u₁ ≠ c * u₀) :
    Set.InjOn (fun x : E × E ↦ x.1 * u₀ + x.2 * u₁)
      ↑(traceSubfield E (p ^ k) ×ˢ traceSubfield E (p ^ k)) := by
  rintro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ (heq : a₁ * u₀ + b₁ * u₁ = a₂ * u₀ + b₂ * u₁)
  rw [mem_coe, mem_product] at h₁ h₂
  have hb : b₁ = b₂ := by
    by_contra hne
    have hsub : b₁ - b₂ ≠ 0 := sub_ne_zero.mpr hne
    have hu₁_eq : u₁ = ((a₂ - a₁) * (b₁ - b₂)⁻¹) * u₀ := by
      have hrel : (b₁ - b₂) * u₁ = (a₂ - a₁) * u₀ := by linear_combination heq
      rw [← inv_mul_cancel_left₀ hsub u₁, hrel]; ring
    exact hu₁ _ (mul_mem_traceSubfield (sub_mem_traceSubfield p k h₂.1 h₁.1)
      (inv_mem_traceSubfield (sub_mem_traceSubfield p k h₁.2 h₂.2))) hu₁_eq
  subst hb; exact Prod.ext (mul_right_cancel₀ hu₀ (add_right_cancel heq)) rfl

private def traceOrbitMap {E : Type*} [Field E] (m : ℕ) (g : Eˣ) (w : E × ZMod m) : E :=
  w.1 * ((g ^ ZMod.val w.2 : Eˣ) : E)

private lemma injOn_traceOrbitMap {E : Type*} [Field E] [Fintype E] [DecidableEq E]
    {q m : ℕ} [NeZero m] (hq : 1 < q) {g : Eˣ} (hord : orderOf g = (q - 1) * m)
    (hcard : Fintype.card E = (q - 1) * m + 1) :
    Set.InjOn (traceOrbitMap m g)
      ↑((traceSubfield E q).erase 0 ×ˢ (univ : Finset (ZMod m))) := by
  rintro ⟨c₁, i₁⟩ h₁ ⟨c₂, i₂⟩ h₂
    (heq : c₁ * ((g ^ i₁.val : Eˣ) : E) = c₂ * ((g ^ i₂.val : Eˣ) : E))
  rw [mem_coe, mem_product, traceSubfield_erase_zero_eq_image hq hord hcard, mem_image] at h₁ h₂
  rcases h₁.1 with ⟨j₁, hj₁, rfl⟩; rcases h₂.1 with ⟨j₂, hj₂, rfl⟩
  rw [mem_range] at hj₁ hj₂
  have hlt : ∀ {j : ℕ} {i : ZMod m}, j < q - 1 → j * m + i.val < orderOf g := fun {j i} hj ↦ by
    rw [hord]; calc j * m + i.val < j * m + m := Nat.add_lt_add_left (ZMod.val_lt i) _
      _ = (j + 1) * m := by ring
      _ ≤ (q - 1) * m := Nat.mul_le_mul_right m hj
  have hexp : j₁ * m + i₁.val = j₂ * m + i₂.val :=
    pow_injOn_Iio_orderOf (hlt hj₁) (hlt hj₂) (Units.ext (by simpa [pow_add,
      Units.val_mul] using heq))
  have hmod : (j₁ * m + i₁.val) % m = (j₂ * m + i₂.val) % m := congrArg (· % m) hexp
  rw [Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (ZMod.val_lt i₁),
    Nat.mod_eq_of_lt (ZMod.val_lt i₂)] at hmod
  have hi_eq : i₁ = i₂ := ZMod.val_injective m hmod; subst hi_eq
  have hj_eq : j₁ = j₂ := Nat.eq_of_mul_eq_mul_right (NeZero.pos m) (Nat.add_right_cancel hexp)
  subst hj_eq; rfl

private lemma image_traceOrbitMap {E : Type*} [Field E] [Fintype E] [DecidableEq E]
    {q m : ℕ} [NeZero m] (hq : 1 < q) {g : Eˣ} (hord : orderOf g = (q - 1) * m)
    (hcard : Fintype.card E = (q - 1) * m + 1) :
    (((traceSubfield E q).erase 0 ×ˢ (univ : Finset (ZMod m))).image (traceOrbitMap m g)) =
      univ.erase (0 : E) := by
  refine eq_of_subset_of_card_le (fun y hy ↦ ?_) ?_
  · rcases mem_image.mp hy with ⟨⟨c, i⟩, hci, rfl⟩
    exact mem_erase.mpr ⟨mul_ne_zero (mem_erase.mp (mem_product.mp hci).1).1 (Units.ne_zero _),
      mem_univ _⟩
  · rw [card_image_of_injOn (injOn_traceOrbitMap hq hord hcard), card_product,
      card_traceSubfield_erase_zero hq hord hcard, card_univ, ZMod.card,
      card_erase_of_mem (mem_univ (0 : E)), card_univ, hcard]; omega

private lemma card_filter_erase_zero_eq_mul_trace {E : Type*} [Field E] [Fintype E] [DecidableEq E]
    {q m : ℕ} [NeZero m] (hq : 1 < q) {g : Eˣ} (hord : orderOf g = (q - 1) * m)
    (hcard : Fintype.card E = (q - 1) * m + 1) (P : E → Prop) [DecidablePred P]
    (hP : ∀ c ∈ (traceSubfield E q).erase 0, ∀ y : E, P (c * y) ↔ P y) :
    #((univ.erase (0 : E)).filter P) =
      (q - 1) * #(univ.filter (fun i : ZMod m ↦ P ((g ^ ZMod.val i : Eˣ) : E))) := by
  set K' := (traceSubfield E q).erase 0
  set S_Z := univ.filter (fun i : ZMod m ↦ P ((g ^ ZMod.val i : Eˣ) : E))
  have hfilter_eq : (K' ×ˢ (univ : Finset (ZMod m))).filter (fun x ↦ P (traceOrbitMap m g x)) =
      K' ×ˢ S_Z := by
    ext ⟨c, i⟩; simp only [mem_filter, mem_product, mem_univ, and_true, true_and, S_Z]
    exact and_congr_right fun hc ↦ hP c hc _
  rw [← image_traceOrbitMap hq hord hcard, filter_image, hfilter_eq,
    card_image_of_injOn ((injOn_traceOrbitMap hq hord hcard).mono
      (coe_subset.mpr (product_subset_product (Subset.refl K') (subset_univ S_Z)))),
    card_product, card_traceSubfield_erase_zero hq hord hcard]

/-- Distinct powers `g ^ i₁.val` and `g ^ i₂.val` (`i₁ ≠ i₂` in `ZMod m`) are linearly independent
over `traceSubfield E q`. -/
lemma orbit_pow_ne_mul_of_ne {E : Type*} [Field E] [Fintype E] [DecidableEq E]
    {q m : ℕ} [NeZero m] (hq : 1 < q) {g : Eˣ} (hord : orderOf g = (q - 1) * m)
    (hcard : Fintype.card E = (q - 1) * m + 1) {i₁ i₂ : ZMod m} (hne : i₁ ≠ i₂)
    {c : E} (hc : c ∈ traceSubfield E q) :
    ((g ^ i₂.val : Eˣ) : E) ≠ c * ((g ^ i₁.val : Eˣ) : E) := by
  intro heq
  have hc0 : c ≠ 0 := fun h0 ↦ Units.ne_zero (g ^ i₂.val) (by rwa [h0, zero_mul] at heq)
  have hinj := injOn_traceOrbitMap hq hord hcard
    (mem_coe.mpr (mem_product.mpr ⟨mem_erase.mpr ⟨one_ne_zero, one_mem_traceSubfield⟩, mem_univ _⟩))
    (mem_coe.mpr (mem_product.mpr ⟨mem_erase.mpr ⟨hc0, hc⟩, mem_univ _⟩))
    (show traceOrbitMap m g (1, i₂) = traceOrbitMap m g (c, i₁) by
      simp only [traceOrbitMap, one_mul]; exact heq)
  exact hne (Prod.mk.inj hinj).2.symm

/-- The kernel $\{x \in E \mid \mathrm{galoisTrace}\ q\ x = 0\}$ of the relative Galois trace on a
finite field $E$. -/
def traceKernel (E : Type*) [Field E] [Fintype E] [DecidableEq E] (q : ℕ) : Finset E :=
  univ.filter (fun x : E ↦ galoisTrace q x = 0)

/-- Definitional unfolding of `traceKernel`. -/
lemma traceKernel_def (E : Type*) [Field E] [Fintype E] [DecidableEq E] (q : ℕ) :
    traceKernel E q = univ.filter (fun x : E ↦ galoisTrace q x = 0) := by rfl

/-- Membership characterization for `traceKernel E q`. -/
@[simp, grind =]
lemma mem_traceKernel {E : Type*} [Field E] [Fintype E] [DecidableEq E] {q : ℕ} {x : E} :
    x ∈ traceKernel E q ↔ galoisTrace q x = 0 := by simp [traceKernel]

/-- `0` lies in `traceKernel E q` whenever `0 < q`. -/
lemma zero_mem_traceKernel {E : Type*} [Field E] [Fintype E] [DecidableEq E] {q : ℕ}
    (hq : 0 < q) : (0 : E) ∈ traceKernel E q := mem_traceKernel.mpr (galoisTrace_zero hq)

/-- `traceKernel E (p ^ k)` is closed under addition in characteristic `p`. -/
lemma add_mem_traceKernel {E : Type*} [Field E] [Fintype E] [DecidableEq E]
    (p : ℕ) [Fact p.Prime] [CharP E p] (k : ℕ) {x y : E}
    (hx : x ∈ traceKernel E (p ^ k)) (hy : y ∈ traceKernel E (p ^ k)) :
    x + y ∈ traceKernel E (p ^ k) := by
  rw [mem_traceKernel] at hx hy ⊢; rw [galoisTrace_add p k, hx, hy, add_zero]

/-- `traceKernel E (p ^ k)` is closed under subtraction in characteristic `p`. -/
lemma sub_mem_traceKernel {E : Type*} [Field E] [Fintype E] [DecidableEq E]
    (p : ℕ) [Fact p.Prime] [CharP E p] (k : ℕ) {x y : E}
    (hx : x ∈ traceKernel E (p ^ k)) (hy : y ∈ traceKernel E (p ^ k)) :
    x - y ∈ traceKernel E (p ^ k) := by
  rw [mem_traceKernel] at hx hy ⊢; rw [galoisTrace_sub p k, hx, hy, sub_zero]

/-- `traceKernel E q` is closed under scalar multiplication by elements of `traceSubfield E q`. -/
lemma mul_mem_traceKernel_of_mem_traceSubfield {E : Type*} [Field E] [Fintype E]
    [DecidableEq E] {q : ℕ} {c x : E} (hc : c ∈ traceSubfield E q) (hx : x ∈ traceKernel E q) :
    c * x ∈ traceKernel E q := by
  rw [mem_traceKernel] at hx ⊢
  rw [galoisTrace_smul_subfield (mem_traceSubfield.mp hc), hx, mul_zero]

/-- Nonzero scalar multiplication by `c ∈ traceSubfield E q` preserves membership in
`traceKernel E q`. -/
lemma mul_mem_traceKernel_iff_of_mem_traceSubfield {E : Type*} [Field E] [Fintype E]
    [DecidableEq E] {q : ℕ} {c x : E} (hc : c ∈ traceSubfield E q) (hc0 : c ≠ 0) :
    c * x ∈ traceKernel E q ↔ x ∈ traceKernel E q :=
  ⟨fun hcx ↦ by
      have h := mul_mem_traceKernel_of_mem_traceSubfield (inv_mem_traceSubfield hc) hcx
      rwa [inv_mul_cancel_left₀ hc0] at h,
    mul_mem_traceKernel_of_mem_traceSubfield hc⟩

/-- In a finite field `E` of cardinality `q ^ 3` with generator `g : Eˣ` of order `(q - 1) * m`
(`1 < q`, `1 < m`), the relative Galois trace `galoisTrace q` is not identically zero. -/
lemma exists_galoisTrace_ne_zero {E : Type*} [Field E] [Fintype E]
    {q m : ℕ} (hq : 1 < q) (hm : 1 < m) {g : Eˣ} (hord : orderOf g = (q - 1) * m)
    (hcard : Fintype.card E = q ^ 3) : ∃ x₀ : E, galoisTrace q x₀ ≠ 0 := by
  classical
  by_contra! hall
  let y : E := (g : E)
  have hy_pow : y ^ (q ^ 3) = y := hcard ▸ FiniteField.pow_card y
  have hy2_q : (y ^ (q ^ 2)) ^ q = y := by rw [← pow_mul, show q ^ 2 * q = q ^ 3 by ring, hy_pow]
  have hy2_q2 : (y ^ (q ^ 2)) ^ (q ^ 2) = y ^ q := by
    rw [← pow_mul, show q ^ 2 * q ^ 2 = q ^ 3 * q by ring, pow_mul, hy_pow]
  have hid : (y ^ q - y) ^ 2 = y * galoisTrace q (y ^ (q ^ 2)) +
      (galoisTrace q y - y * galoisTrace q (1 : E)) * y ^ q - galoisTrace q (y * y ^ (q ^ 2)) := by
    simp only [galoisTrace, mul_pow, hy2_q, hy2_q2, one_pow]; ring
  rw [hall (y ^ (q ^ 2)), hall y, hall 1, hall (y * y ^ (q ^ 2))] at hid
  have hyq : y ^ q = y := sub_eq_zero.mp (sq_eq_zero_iff.mp (by linear_combination hid))
  exact Nat.not_dvd_of_pos_of_lt Nat.zero_lt_one hm
    ((pow_mem_traceSubfield_iff_dvd hq hord 1).mp (by rw [pow_one, mem_traceSubfield]; exact hyq))

/-- The trace kernel `traceKernel E (p ^ k)` has cardinality `(p ^ k) ^ 2` in a finite field `E` of
cardinality `(p ^ k) ^ 3`. -/
lemma card_traceKernel {E : Type*} [Field E] [Fintype E] [DecidableEq E]
    (p : ℕ) [Fact p.Prime] [CharP E p] (k : ℕ) {m : ℕ} (hq : 1 < p ^ k) (hm : 1 < m)
    {g : Eˣ} (hord : orderOf g = (p ^ k - 1) * m)
    (hcard_m : Fintype.card E = (p ^ k - 1) * m + 1)
    (hcard : Fintype.card E = (p ^ k) ^ 3) :
    #(traceKernel E (p ^ k)) = (p ^ k) ^ 2 := by
  let K := traceSubfield E (p ^ k); let H := traceKernel E (p ^ k)
  rcases exists_galoisTrace_ne_zero hq hm hord hcard with ⟨x₀, hx₀⟩
  have htr_mem : ∀ x : E, galoisTrace (p ^ k) x ∈ K := fun x ↦
    mem_traceSubfield.mpr (pow_q_galoisTrace p k (hcard ▸ FiniteField.pow_card x))
  let u₀ : E := (galoisTrace (p ^ k) x₀)⁻¹ * x₀
  have htr_u₀ : galoisTrace (p ^ k) u₀ = 1 := by
    rw [show galoisTrace (p ^ k) u₀ =
      galoisTrace (p ^ k) ((galoisTrace (p ^ k) x₀)⁻¹ * x₀) from rfl,
      galoisTrace_smul_subfield (mem_traceSubfield.mp (inv_mem_traceSubfield (htr_mem x₀))),
      inv_mul_cancel₀ hx₀]
  have hbij : #(K ×ˢ H) = #(univ : Finset E) := by
    refine Finset.card_bij (fun w _ ↦ w.1 * u₀ + w.2) (fun _ _ ↦ mem_univ _) ?_ fun x _ ↦ ?_
    · rintro ⟨c₁, h₁⟩ hw₁ ⟨c₂, h₂⟩ hw₂ (heq : c₁ * u₀ + h₁ = c₂ * u₀ + h₂)
      rw [mem_product] at hw₁ hw₂
      have htr_eq := congrArg (galoisTrace (p ^ k)) heq
      rw [galoisTrace_add p k, galoisTrace_add p k,
        galoisTrace_smul_subfield (mem_traceSubfield.mp hw₁.1),
        galoisTrace_smul_subfield (mem_traceSubfield.mp hw₂.1), htr_u₀,
        mem_traceKernel.mp hw₁.2, mem_traceKernel.mp hw₂.2, mul_one, mul_one, add_zero, add_zero]
        at htr_eq
      subst htr_eq; exact Prod.ext rfl (add_left_cancel heq)
    · refine ⟨(galoisTrace (p ^ k) x, x - galoisTrace (p ^ k) x * u₀),
        mem_product.mpr ⟨htr_mem x, mem_traceKernel.mpr ?_⟩, add_sub_cancel _ x⟩
      rw [galoisTrace_sub p k, galoisTrace_smul_subfield (mem_traceSubfield.mp (htr_mem x)),
        htr_u₀, mul_one, sub_self]
  rw [card_product, card_traceSubfield hq hord hcard_m, card_univ, hcard] at hbij
  exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < p ^ k) (hbij.trans (by ring))

private lemma sq_sub_one_eq_mul {q : ℕ} (hq : 1 < q) : q ^ 2 - 1 = (q - 1) * (q + 1) := by
  have h1 : 1 ≤ q ^ 2 := by nlinarith
  zify [hq.le, h1]; ring

private lemma cube_eq_mul_sq_add_self_add_one {q : ℕ} (hq : 1 < q) :
    q ^ 3 = (q - 1) * (q ^ 2 + q + 1) + 1 := by zify [hq.le]; ring

/-- Any element `x : E` that maps `traceKernel E (p ^ k)` into itself under multiplication belongs
to the ground subfield `traceSubfield E (p ^ k)`. -/
lemma mem_traceSubfield_of_forall_mul_mem_traceKernel
    {E : Type*} [Field E] [Fintype E] [DecidableEq E]
    (p : ℕ) [Fact p.Prime] [CharP E p] (k : ℕ) {m : ℕ} (hq : 1 < p ^ k)
    (hm : m = (p ^ k) ^ 2 + p ^ k + 1) {g : Eˣ} (hord : orderOf g = (p ^ k - 1) * m)
    (hcard_m : Fintype.card E = (p ^ k - 1) * m + 1)
    (hcard : Fintype.card E = (p ^ k) ^ 3) {x : E}
    (hx : ∀ h ∈ traceKernel E (p ^ k), x * h ∈ traceKernel E (p ^ k)) :
    x ∈ traceSubfield E (p ^ k) := by
  set H := traceKernel E (p ^ k)
  by_cases hx0 : x = 0
  · subst hx0; exact zero_mem_traceSubfield (by omega)
  · set H' := H.erase 0
    have hH'_card : #H' = (p ^ k) ^ 2 - 1 := by
      have h1 : #H' + 1 = #(traceKernel E (p ^ k)) :=
        card_erase_add_one (zero_mem_traceKernel (E := E) (by omega : 0 < p ^ k))
      rw [card_traceKernel p k hq (by nlinarith) hord hcard_m hcard] at h1
      have hpos : 1 ≤ (p ^ k) ^ 2 := by nlinarith
      omega
    have hinj : Function.Injective (x * ·) := mul_right_injective₀ hx0
    have himg : H'.image (x * ·) = H' := eq_of_subset_of_card_le (fun y hy ↦ by
      rcases mem_image.mp hy with ⟨h, hh, rfl⟩
      rw [mem_erase] at hh ⊢; exact ⟨mul_ne_zero hx0 hh.1, hx h hh.2⟩)
      (by rw [card_image_of_injective H' hinj])
    let P : E := ∏ z ∈ H', z
    have hP0 : P ≠ 0 := prod_ne_zero_iff.mpr fun z hz ↦ (mem_erase.mp hz).1
    have hP_eq : x ^ ((p ^ k) ^ 2 - 1) * P = P := by
      calc x ^ ((p ^ k) ^ 2 - 1) * P = (∏ _z ∈ H', x) * (∏ z ∈ H', z) := by
            rw [prod_const, hH'_card]
        _ = ∏ z ∈ H', (x * z) := prod_mul_distrib.symm
        _ = ∏ z ∈ H'.image (x * ·), z := (prod_image (f := id) hinj.injOn).symm
        _ = P := by rw [himg]
    have hx_pow : x ^ ((p ^ k) ^ 2 - 1) = 1 := (mul_left_eq_self₀.mp hP_eq).resolve_right hP0
    rcases exists_pow_lt_of_orderOf_eq_trace hord hcard_m (Units.mk0 x hx0) with ⟨r, _, hru⟩
    have hpow1 : (g ^ r) ^ ((p ^ k) ^ 2 - 1) = 1 :=
      Units.ext (by rw [hru, Units.val_pow_eq_pow_val, Units.val_mk0, hx_pow, Units.val_one])
    rw [← pow_mul, ← orderOf_dvd_iff_pow_eq_one, hord,
      show r * ((p ^ k) ^ 2 - 1) = (p ^ k - 1) * (r * (p ^ k + 1)) by
        rw [sq_sub_one_eq_mul hq]; ring] at hpow1
    have hcop : Nat.Coprime m (p ^ k + 1) := by
      rw [show m = 1 + p ^ k * (p ^ k + 1) by rw [hm]; ring, Nat.coprime_add_mul_right_left]
      exact Nat.coprime_one_left _
    have hdvd : m ∣ r := hcop.dvd_of_dvd_mul_left (mul_comm r (p ^ k + 1) ▸
      (mul_dvd_mul_iff_left (by omega : p ^ k - 1 ≠ 0)).mp hpow1)
    have hmem := (pow_mem_traceSubfield_iff_dvd hq hord r).mpr hdvd; rwa [hru] at hmem

private lemma le_card_filter_mul_mem_traceKernel {E : Type*} [Field E] [Fintype E] [DecidableEq E]
    (p : ℕ) [Fact p.Prime] [CharP E p] (k : ℕ) {m : ℕ} (hq : 1 < p ^ k)
    (hm : m = (p ^ k) ^ 2 + p ^ k + 1) {g : Eˣ} (hord : orderOf g = (p ^ k - 1) * m)
    (hcard_m : Fintype.card E = (p ^ k - 1) * m + 1)
    (hcard : Fintype.card E = (p ^ k) ^ 3) (x : E) :
    p ^ k ≤ #((traceKernel E (p ^ k)).filter (fun h ↦ x * h ∈ traceKernel E (p ^ k))) := by
  set H := traceKernel E (p ^ k); set I := H.filter (fun h ↦ x * h ∈ H)
  let f : E × E → E := fun w ↦ w.1 - x * w.2
  have hfib : ∀ z ∈ (H ×ˢ H).image f, #((H ×ˢ H).filter (fun w ↦ f w = z)) ≤ #I := fun z hz ↦ by
    rcases mem_image.mp hz with ⟨⟨h₁, h₂⟩, hh₁₂, rfl⟩
    rw [mem_product] at hh₁₂
    refine (card_le_card (t := I.image (fun u ↦ (h₁ + x * u, h₂ + u))) fun ⟨h₁', h₂'⟩ hw ↦ ?_).trans
      card_image_le
    simp only [mem_filter, mem_product, f] at hw
    refine mem_image.mpr ⟨h₂' - h₂, mem_filter.mpr ⟨sub_mem_traceKernel p k hw.1.2 hh₁₂.2, ?_⟩,
      Prod.ext (by linear_combination -hw.2) (by ring)⟩
    rw [show x * (h₂' - h₂) = h₁' - h₁ by linear_combination -hw.2]
    exact sub_mem_traceKernel p k hw.1.1 hh₁₂.1
  have hprod_le : #(H ×ˢ H) ≤ #I * Fintype.card E :=
    (card_le_mul_card_image (H ×ˢ H) #I hfib).trans
      (Nat.mul_le_mul_left #I ((card_le_card (subset_univ _)).trans_eq (card_univ)))
  rw [card_product, card_traceKernel p k hq (by nlinarith) hord hcard_m hcard, hcard] at hprod_le
  have hpos : 0 < (p ^ k) ^ 3 := by positivity
  nlinarith

private lemma card_filter_mul_mem_traceKernel_le {E : Type*} [Field E] [Fintype E] [DecidableEq E]
    (p : ℕ) [Fact p.Prime] [CharP E p] (k : ℕ) {m : ℕ} (hq : 1 < p ^ k)
    (hm : m = (p ^ k) ^ 2 + p ^ k + 1) {g : Eˣ} (hord : orderOf g = (p ^ k - 1) * m)
    (hcard_m : Fintype.card E = (p ^ k - 1) * m + 1)
    (hcard : Fintype.card E = (p ^ k) ^ 3) {x : E}
    (hxK : x ∉ traceSubfield E (p ^ k)) :
    #((traceKernel E (p ^ k)).filter (fun h ↦ x * h ∈ traceKernel E (p ^ k))) ≤ p ^ k := by
  set K := traceSubfield E (p ^ k); set H := traceKernel E (p ^ k)
  set I := H.filter (fun h ↦ x * h ∈ H)
  have hI_ge : p ^ k ≤ #I := le_card_filter_mul_mem_traceKernel p k hq hm hord hcard_m hcard x
  have h0I : (0 : E) ∈ I :=
    mem_filter.mpr ⟨zero_mem_traceKernel (by omega),
      by rw [mul_zero]; exact zero_mem_traceKernel (by omega)⟩
  have hI_erase_pos : 0 < #(I.erase 0) := by
    have h1 := card_erase_add_one h0I
    omega
  rcases card_pos.mp hI_erase_pos with ⟨u₀, hu₀⟩
  rw [mem_erase, mem_filter] at hu₀; rcases hu₀ with ⟨hu₀0, hu₀H, hxu₀H⟩
  by_contra! hgt
  have hK_img : #(K.image (· * u₀)) = p ^ k := by
    rw [card_image_of_injective K (mul_left_injective₀ hu₀0), card_traceSubfield hq hord hcard_m]
  rcases not_subset.mp (fun hsub ↦ by have := card_le_card hsub; omega : ¬ I ⊆ K.image (· * u₀))
    with ⟨u₁, hu₁I, hu₁_not⟩
  rw [mem_filter] at hu₁I
  have hinj := injOn_linearComb_traceSubfield p k hu₀0 fun c hc heq ↦
    hu₁_not (mem_image.mpr ⟨c, hc, heq.symm⟩)
  have himg_sub : (K ×ˢ K).image (fun w : E × E ↦ w.1 * u₀ + w.2 * u₁) ⊆ I := fun y hy ↦ by
    rcases mem_image.mp hy with ⟨⟨a, b⟩, hab, rfl⟩; rw [mem_product] at hab
    refine mem_filter.mpr ⟨add_mem_traceKernel p k
      (mul_mem_traceKernel_of_mem_traceSubfield hab.1 hu₀H)
      (mul_mem_traceKernel_of_mem_traceSubfield hab.2 hu₁I.1), ?_⟩
    rw [show x * (a * u₀ + b * u₁) = a * (x * u₀) + b * (x * u₁) by ring]
    exact add_mem_traceKernel p k (mul_mem_traceKernel_of_mem_traceSubfield hab.1 hxu₀H)
      (mul_mem_traceKernel_of_mem_traceSubfield hab.2 hu₁I.2)
  have hI_card_ge : (p ^ k) ^ 2 ≤ #I := by
    calc (p ^ k) ^ 2 = #(traceSubfield E (p ^ k)) ^ 2 := by
          rw [card_traceSubfield hq hord hcard_m]
      _ = #(K ×ˢ K) := by rw [card_product, sq]
      _ = #((K ×ˢ K).image (fun w : E × E ↦ w.1 * u₀ + w.2 * u₁)) :=
          (card_image_of_injOn hinj).symm
      _ ≤ #I := card_le_card himg_sub
  have hH_card : #H = (p ^ k) ^ 2 :=
    card_traceKernel p k hq (by nlinarith) hord hcard_m hcard
  have hIH : I = H :=
    eq_of_subset_of_card_le (filter_subset _ H) (by rw [hH_card]; exact hI_card_ge)
  exact hxK (mem_traceSubfield_of_forall_mul_mem_traceKernel p k hq hm hord hcard_m hcard
    fun h hh ↦ (mem_filter.mp (Eq.mp (congrArg (h ∈ ·) hIH.symm) hh)).2)

/-- Product of powers `(g ^ d.val) * (g ^ i.val)` lies in `traceKernel E q` iff
`i + d ∈ singerTraceSet q g`. -/
lemma mul_pow_mem_traceKernel_iff {E : Type*} [Field E] [Fintype E] [DecidableEq E]
    {q : ℕ} (hq : 1 < q) {g : Eˣ} (hord : orderOf g = (q - 1) * (q ^ 2 + q + 1))
    (d i : ZMod (q ^ 2 + q + 1)) :
    ((g ^ ZMod.val d : Eˣ) : E) * ((g ^ ZMod.val i : Eˣ) : E) ∈ traceKernel E q ↔
      i + d ∈ singerTraceSet q g := by
  let m := q ^ 2 + q + 1; let r := (ZMod.val i + ZMod.val d) / m
  have hdiv : ZMod.val d + ZMod.val i = r * m + ZMod.val (i + d) := by
    rw [add_comm (ZMod.val d), ZMod.val_add, mul_comm r m]
    exact (Nat.div_add_mod (ZMod.val i + ZMod.val d) m).symm
  have hpow : ((g ^ ZMod.val d : Eˣ) : E) * ((g ^ ZMod.val i : Eˣ) : E) =
      ((g ^ (r * m) : Eˣ) : E) * ((g ^ ZMod.val (i + d) : Eˣ) : E) := by
    rw [← Units.val_mul, ← pow_add, hdiv, pow_add, Units.val_mul]
  have hcK : ((g ^ (r * m) : Eˣ) : E) ∈ traceSubfield E q :=
    (pow_mem_traceSubfield_iff_dvd hq hord (r * m)).mpr (dvd_mul_left m r)
  rw [hpow, mul_mem_traceKernel_iff_of_mem_traceSubfield hcK (Units.ne_zero _),
    mem_traceKernel, mem_singerTraceSet]

/-- Cardinality of Singer's trace-zero exponent set: `#(singerTraceSet q α) = q + 1`. -/
theorem card_singerTraceSet {E : Type*} [Field E] [Fintype E] [DecidableEq E]
    (p : ℕ) [Fact p.Prime] [CharP E p] {k q : ℕ} (hk : 0 < k) (hq_eq : q = p ^ k) {α : Eˣ}
    (hord : orderOf α = (q - 1) * (q ^ 2 + q + 1))
    (hcard : Fintype.card E = q ^ 3) : #(singerTraceSet q α) = q + 1 := by
  subst hq_eq; set H := traceKernel E (p ^ k)
  have hq : 1 < p ^ k := one_lt_pow₀ (Fact.out : p.Prime).one_lt hk.ne'
  have hcard_m := hcard.trans (cube_eq_mul_sq_add_self_add_one hq)
  have horb := card_filter_erase_zero_eq_mul_trace hq hord hcard_m (· ∈ H) fun c hc _ ↦
    mul_mem_traceKernel_iff_of_mem_traceSubfield (mem_erase.mp hc).2 (mem_erase.mp hc).1
  rw [show (univ.erase (0 : E)).filter (· ∈ H) = H.erase 0 by ext y; simp [and_comm],
    show univ.filter (fun i : ZMod ((p ^ k) ^ 2 + p ^ k + 1) ↦
      ((α ^ ZMod.val i : Eˣ) : E) ∈ H) = singerTraceSet (p ^ k) α by
      ext i; simp [singerTraceSet, H, traceKernel]] at horb
  have hH_erase : #(H.erase 0) = (p ^ k - 1) * (p ^ k + 1) := by
    have h1 : #(H.erase 0) + 1 = #(traceKernel E (p ^ k)) :=
      card_erase_add_one (zero_mem_traceKernel (E := E) (by omega : 0 < p ^ k))
    rw [card_traceKernel p k hq (by nlinarith) hord hcard_m hcard] at h1
    have hpos : 1 ≤ (p ^ k) ^ 2 := by nlinarith
    rw [← sq_sub_one_eq_mul hq]; omega
  rw [hH_erase] at horb; exact Nat.eq_of_mul_eq_mul_left (by omega) horb.symm

/-- **Singer's Theorem (difference-set form)**: for any prime power `q = p ^ k` (`p` prime,
`0 < k`), finite field `E` of cardinality `q ^ 3` in characteristic `p`, and multiplicative
generator `α : Eˣ` of order `(q - 1) * (q ^ 2 + q + 1)`, `singerTraceSet q α` is a
`(q ^ 2 + q + 1, q + 1, 1)`-difference set in `ZMod (q ^ 2 + q + 1)`. -/
theorem isDifferenceSet_singerTraceSet {E : Type*} [Field E] [Fintype E] [DecidableEq E]
    (p : ℕ) [Fact p.Prime] [CharP E p] {k q : ℕ} (hk : 0 < k) (hq_eq : q = p ^ k) {α : Eˣ}
    (hord : orderOf α = (q - 1) * (q ^ 2 + q + 1))
    (hcard : Fintype.card E = q ^ 3) :
    (singerTraceSet q α).IsDifferenceSet (q ^ 2 + q + 1) (q + 1) 1 := by
  have hcard_D := card_singerTraceSet p hk hq_eq hord hcard; subst hq_eq
  have hq : 1 < p ^ k := one_lt_pow₀ (Fact.out : p.Prime).one_lt hk.ne'
  have hcard_m := hcard.trans (cube_eq_mul_sq_add_self_add_one hq)
  rw [isDifferenceSet_iff, ZMod.card ((p ^ k) ^ 2 + p ^ k + 1)]
  refine ⟨rfl, hcard_D, fun d hd ↦ ?_⟩
  set H := traceKernel E (p ^ k); set D := singerTraceSet (p ^ k) α
  have hbij : (D ×ˢ D).filter (fun w ↦ w.1 - w.2 = d) =
      (D.filter (fun i ↦ i + d ∈ D)).image (fun i ↦ (i + d, i)) := by
    ext ⟨a, b⟩; simp only [mem_filter, mem_product, mem_image, Prod.mk.injEq]
    exact ⟨fun ⟨⟨ha, hb⟩, hab⟩ ↦ by
        obtain rfl : a = b + d := eq_add_of_sub_eq' hab
        exact ⟨b, ⟨hb, ha⟩, rfl, rfl⟩,
      fun ⟨i, ⟨hi, hid⟩, h1, h2⟩ ↦ h1 ▸ h2 ▸ ⟨⟨hid, hi⟩, add_sub_cancel_left i d⟩⟩
  rw [hbij, card_image_of_injective _ fun _ _ h ↦ (Prod.mk.inj h).2]
  let x : E := ((α ^ ZMod.val d : Eˣ) : E)
  have hxK : x ∉ traceSubfield E (p ^ k) := by
    rw [pow_mem_traceSubfield_iff_dvd hq hord]
    exact Nat.not_dvd_of_pos_of_lt
      (Nat.pos_of_ne_zero (by rwa [ne_eq, ZMod.val_eq_zero])) (ZMod.val_lt d)
  let P : E → Prop := fun y ↦ y ∈ H ∧ x * y ∈ H
  have horb := card_filter_erase_zero_eq_mul_trace hq hord hcard_m P fun c hc y ↦ by
    rcases mem_erase.mp hc with ⟨hc0, hcK⟩; dsimp [P]
    rw [mul_left_comm x c y, mul_mem_traceKernel_iff_of_mem_traceSubfield hcK hc0,
      mul_mem_traceKernel_iff_of_mem_traceSubfield hcK hc0]
  have hLHS : (univ.erase (0 : E)).filter P = (H.filter (fun y ↦ x * y ∈ H)).erase 0 := by
    ext y; simp only [mem_filter, mem_erase, mem_univ, P]; tauto
  have hRHS : univ.filter (fun i : ZMod ((p ^ k) ^ 2 + p ^ k + 1) ↦
      P ((α ^ ZMod.val i : Eˣ) : E)) = D.filter (fun i ↦ i + d ∈ D) := by
    ext i; simp only [mem_filter, mem_univ, true_and, P, H, D]
    rw [mem_traceKernel, ← mem_singerTraceSet, mul_pow_mem_traceKernel_iff hq hord d i]
  have herase : #((H.filter (fun y ↦ x * y ∈ H)).erase 0) = p ^ k - 1 := by
    have h0 : (0 : E) ∈ H.filter (fun y ↦ x * y ∈ H) :=
      mem_filter.mpr ⟨zero_mem_traceKernel (by omega),
        by rw [mul_zero]; exact zero_mem_traceKernel (by omega)⟩
    have hcard_eq : #(H.filter (fun y ↦ x * y ∈ H)) = p ^ k := le_antisymm
      (card_filter_mul_mem_traceKernel_le p k hq rfl hord hcard_m hcard hxK)
      (le_card_filter_mul_mem_traceKernel p k hq rfl hord hcard_m hcard x)
    have h1 := card_erase_add_one h0; omega
  rw [hLHS, hRHS, herase] at horb
  have hmul : (p ^ k - 1) * #(D.filter (fun i ↦ i + d ∈ D)) = (p ^ k - 1) * 1 := by
    rw [mul_one]; exact horb.symm
  exact Nat.eq_of_mul_eq_mul_left (by omega) hmul

/-- **Singer's Theorem (incidence-matrix form)**: for any prime power `q = p ^ k` (`p` prime,
`0 < k`), finite field `E` of cardinality `q ^ 3` in characteristic `p`, and generator `α : Eˣ` of
order `(q - 1) * (q ^ 2 + q + 1)`, the matrix `singerTraceIncidenceMatrix q α` is circulant, is a
projective plane incidence matrix of order `q`, and its first column has entry `1` at row `i` iff
`galoisTrace q (α ^ i.val) = 0`. -/
theorem singer_theorem_circulant_incidenceMatrix {E : Type*} [Field E] [Fintype E] [DecidableEq E]
    (p : ℕ) [Fact p.Prime] [CharP E p] {k q : ℕ} (hk : 0 < k) (hq_eq : q = p ^ k) {α : Eˣ}
    (hord : orderOf α = (q - 1) * (q ^ 2 + q + 1))
    (hcard : Fintype.card E = q ^ 3) :
    IsCirculantMatrix (singerTraceIncidenceMatrix q α) ∧
      IsProjectivePlaneIncidenceMatrix q (singerTraceIncidenceMatrix q α) ∧
      (∀ i : ZMod (q ^ 2 + q + 1),
        singerTraceIncidenceMatrix q α i 0 =
          if galoisTrace q ((α ^ i.val : Eˣ) : E) = 0 then 1 else 0) :=
  have hq2 : 2 ≤ q := by
    subst hq_eq
    exact Nat.le_trans (Fact.out : p.Prime).two_le (Nat.le_self_pow hk.ne' p)
  ⟨isCirculantMatrix_circulantIncidenceMatrix (singerTraceSet q α),
   isProjectivePlaneIncidenceMatrix_circulantIncidenceMatrix hq2 rfl
     (isDifferenceSet_singerTraceSet p hk hq_eq hord hcard),
   singerTraceIncidenceMatrix_col_zero q α⟩

end SingerTraceProof

end Papers.arxiv_2201_00204
