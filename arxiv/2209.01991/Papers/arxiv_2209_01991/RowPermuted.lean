module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gernot Michael Engel, Sergei Sergeev,
   "Bounding the row sum arithmetic mean by Perron roots of row-permuted matrices",
   arXiv:2209.01991 (v1), https://arxiv.org/abs/2209.01991, DOI:
   https://doi.org/10.1016/j.laa.2023.05.014. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.PerronReducible

import PaperLib.LinearAlgebra.Matrix.SmallGain
import Mathlib.Algebra.Order.Rearrangement
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Nonnegative

/-!
# Row-Permuted Nonnegative Matrices, Collatz–Wielandt Bounds, and Extremal Perron Ordering

Foundational definitions and preliminary Perron–Frobenius inequalities for row-permuted matrices:
the row-permuted matrix set `Papers.arxiv_2209_01991.rowPermutedSet` (`Ω(A)`) and its finiteness
and Perron-root extrema API, the Perron eigenvector predicate
`Papers.arxiv_2209_01991.IsPerronEigenvector`, Frobenius row-sum bounds for `Matrix.perronRoot`,
Collatz–Wielandt sub- and super-invariance inequalities, the finite rearrangement inequality on
`Fin n`, and the row-entry monotonicity/antitonicity criterion with respect to Perron eigenvector
entries for irreducible matrices attaining the maximum or minimum Perron root over `Ω(A)`.

## Main declarations

* `Papers.arxiv_2209_01991.rowPermutedSet`,
  `Papers.arxiv_2209_01991.mem_rowPermutedSet_iff`,
  `Papers.arxiv_2209_01991.mem_rowPermutedSet_iff_of_nonneg`,
  `Papers.arxiv_2209_01991.rowPermutedSet_eq_of_mem`,
  `Papers.arxiv_2209_01991.sum_row_eq_of_mem_rowPermutedSet`,
  `Papers.arxiv_2209_01991.mul_mem_rowPermutedSet_of_isPermutationMatrix`,
  `Papers.arxiv_2209_01991.rowPermutedSet_finite`.
* `Papers.arxiv_2209_01991.exists_mem_rowPermutedSet_perronRoot_eq_sSup`,
  `Papers.arxiv_2209_01991.exists_mem_rowPermutedSet_perronRoot_eq_sInf`,
  `Papers.arxiv_2209_01991.perronRoot_eq_sSup_rowPermutedSet_iff`,
  `Papers.arxiv_2209_01991.perronRoot_eq_sInf_rowPermutedSet_iff`.
* `Papers.arxiv_2209_01991.IsPerronEigenvector`,
  `Papers.arxiv_2209_01991.exists_isPerronEigenvector_of_nonneg`,
  `Papers.arxiv_2209_01991.exists_isPerronEigenvector_sum_eq_one`,
  `Papers.arxiv_2209_01991.pos_of_isIrreducible_of_isPerronEigenvector`,
  `Papers.arxiv_2209_01991.isPerronEigenvector_of_isIrreducible_mulVec_eq_smul`.
* `Papers.arxiv_2209_01991.perronRoot_le_of_rowSum_le`,
  `Papers.arxiv_2209_01991.inf'_rowSum_le_perronRoot_and_le_sup'_rowSum`.
* `Papers.arxiv_2209_01991.le_perronRoot_of_smul_le_mulVec`,
  `Papers.arxiv_2209_01991.perronRoot_le_of_mulVec_le_smul`,
  `Papers.arxiv_2209_01991.lt_perronRoot_of_isIrreducible_of_smul_le_mulVec_of_exists_lt`,
  `Papers.arxiv_2209_01991.perronRoot_lt_of_isIrreducible_of_mulVec_le_smul_of_exists_lt`.
* `Papers.arxiv_2209_01991.sum_mul_rev_le_sum_mul_perm_and_le_sum_mul`.
* `Papers.arxiv_2209_01991.le_of_isIrreducible_perronRoot_eq_sSup_rowPermutedSet`,
  `Papers.arxiv_2209_01991.ge_of_isIrreducible_perronRoot_eq_sInf_rowPermutedSet`.

## Source correspondence

Corresponds to `arXiv:2209.01991v1` (`main.tex`), Section 1
(`\label{s:intro}`, lines 497–602) and Section 2 (`\label{s:lemmas}`, lines 606–636):
* Definition 1.1 (lines 550–554, eq. (1)): `Papers.arxiv_2209_01991.rowPermutedSet`,
  `Papers.arxiv_2209_01991.rowPermutedSet_def`,
  `Papers.arxiv_2209_01991.mem_rowPermutedSet_iff`,
  `Papers.arxiv_2209_01991.mem_rowPermutedSet_iff_of_nonneg`,
  `Papers.arxiv_2209_01991.self_mem_rowPermutedSet`,
  `Papers.arxiv_2209_01991.rowPermutedSet_nonempty`,
  `Papers.arxiv_2209_01991.symm_mem_rowPermutedSet`,
  `Papers.arxiv_2209_01991.trans_mem_rowPermutedSet`,
  `Papers.arxiv_2209_01991.rowPermutedSet_eq_of_mem`,
  `Papers.arxiv_2209_01991.nonneg_of_mem_rowPermutedSet`,
  `Papers.arxiv_2209_01991.pos_of_mem_rowPermutedSet`,
  `Papers.arxiv_2209_01991.sum_row_eq_of_mem_rowPermutedSet`,
  `Papers.arxiv_2209_01991.mul_mem_rowPermutedSet_of_isPermutationMatrix`,
  `Papers.arxiv_2209_01991.rowPermutedSet_finite`,
  `Papers.arxiv_2209_01991.exists_mem_rowPermutedSet_perronRoot_eq_sSup`,
  `Papers.arxiv_2209_01991.exists_mem_rowPermutedSet_perronRoot_eq_sInf`,
  `Papers.arxiv_2209_01991.perronRoot_eq_sSup_rowPermutedSet_iff`,
  `Papers.arxiv_2209_01991.perronRoot_eq_sInf_rowPermutedSet_iff`.
* Definition 1.2 (lines 557–559): `Matrix.perronRoot` (from
  `PaperLib.LinearAlgebra.Matrix.PerronReducible`),
  `Papers.arxiv_2209_01991.IsPerronEigenvector`,
  `Papers.arxiv_2209_01991.exists_isPerronEigenvector_of_nonneg`,
  `Papers.arxiv_2209_01991.exists_isPerronEigenvector_sum_eq_one`,
  `Papers.arxiv_2209_01991.pos_of_isIrreducible_of_isPerronEigenvector`,
  `Papers.arxiv_2209_01991.isPerronEigenvector_of_isIrreducible_mulVec_eq_smul`.
* Frobenius row-sum display (line 562): `Papers.arxiv_2209_01991.perronRoot_le_of_rowSum_le`,
  `Papers.arxiv_2209_01991.inf'_rowSum_le_perronRoot_and_le_sup'_rowSum`.
* Proposition 1.3 (`\label{BP28}`, lines 573–586):
  `Papers.arxiv_2209_01991.le_perronRoot_of_smul_le_mulVec`,
  `Papers.arxiv_2209_01991.perronRoot_le_of_mulVec_le_smul`,
  `Papers.arxiv_2209_01991.lt_perronRoot_of_isIrreducible_of_smul_le_mulVec_of_exists_lt`,
  `Papers.arxiv_2209_01991.perronRoot_lt_of_isIrreducible_of_mulVec_le_smul_of_exists_lt`.
* Proposition 1.4 (`\label{p:rearrange}`, lines 591–598):
  `Papers.arxiv_2209_01991.sum_mul_rev_le_sum_mul_perm_and_le_sum_mul`.
* Lemma 2.1 (`\label{primary tool}`, lines 611–625):
  `Papers.arxiv_2209_01991.le_of_isIrreducible_perronRoot_eq_sSup_rowPermutedSet`,
  `Papers.arxiv_2209_01991.ge_of_isIrreducible_perronRoot_eq_sInf_rowPermutedSet`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2209_01991

open Matrix
open scoped Matrix

/-! ### 1. Row-permuted matrix set and Perron-root extrema -/

section RowPermutedSet

section Basic
variable {ι R : Type*}

/-- The set `Ω(A)` of matrices obtained from a square matrix `A` by independently permuting the
entries within each row. -/
def rowPermutedSet (A : Matrix ι ι R) : Set (Matrix ι ι R) :=
  {B | ∀ i, ∃ φ : Equiv.Perm ι, ∀ j, B i j = A i (φ j)}

theorem rowPermutedSet_def (A : Matrix ι ι R) :
    rowPermutedSet A = {B | ∀ i, ∃ φ : Equiv.Perm ι, ∀ j, B i j = A i (φ j)} := by
  unfold rowPermutedSet; rfl

@[simp, grind =]
theorem mem_rowPermutedSet_iff {A B : Matrix ι ι R} :
    B ∈ rowPermutedSet A ↔ ∀ i, ∃ φ : Equiv.Perm ι, ∀ j, B i j = A i (φ j) := Iff.rfl

/-- Every square matrix belongs to its own row-permuted set. -/
theorem self_mem_rowPermutedSet (A : Matrix ι ι R) : A ∈ rowPermutedSet A :=
  fun _ ↦ ⟨Equiv.refl ι, fun _ ↦ rfl⟩

/-- The row-permuted set of any square matrix is nonempty. -/
theorem rowPermutedSet_nonempty (A : Matrix ι ι R) : (rowPermutedSet A).Nonempty :=
  ⟨A, self_mem_rowPermutedSet A⟩

/-- Membership in `rowPermutedSet` is symmetric. -/
theorem symm_mem_rowPermutedSet {A B : Matrix ι ι R} (hB : B ∈ rowPermutedSet A) :
    A ∈ rowPermutedSet B :=
  fun i ↦ let ⟨φ, hφ⟩ := hB i; ⟨φ.symm, fun j ↦ by rw [hφ (φ.symm j), Equiv.apply_symm_apply]⟩

/-- Membership in `rowPermutedSet` is transitive. -/
theorem trans_mem_rowPermutedSet {A B C : Matrix ι ι R} (hAB : A ∈ rowPermutedSet B)
    (hBC : B ∈ rowPermutedSet C) : A ∈ rowPermutedSet C :=
  fun i ↦ by
    obtain ⟨φ, hφ⟩ := hAB i
    obtain ⟨ψ, hψ⟩ := hBC i
    exact ⟨φ.trans ψ, fun j ↦ (hφ j).trans (hψ (φ j))⟩

/-- Any matrix in `rowPermutedSet A` generates the same row-permuted set as `A`. -/
theorem rowPermutedSet_eq_of_mem {A B : Matrix ι ι R} (hB : B ∈ rowPermutedSet A) :
    rowPermutedSet B = rowPermutedSet A :=
  Set.ext fun _ ↦ ⟨fun hC ↦ trans_mem_rowPermutedSet hC hB,
    fun hC ↦ trans_mem_rowPermutedSet hC (symm_mem_rowPermutedSet hB)⟩

/-- Entrywise nonnegativity is preserved across `rowPermutedSet A`. -/
theorem nonneg_of_mem_rowPermutedSet [Zero R] [Preorder R] {A B : Matrix ι ι R}
    (hA : ∀ i j, 0 ≤ A i j) (hB : B ∈ rowPermutedSet A) (i j : ι) : 0 ≤ B i j := by
  obtain ⟨φ, hφ⟩ := hB i
  rw [hφ j]
  exact hA i (φ j)

/-- For an entrywise nonnegative matrix `A`, membership in `rowPermutedSet A` is equivalent to
entrywise nonnegativity together with row-wise permutation from `A`. -/
theorem mem_rowPermutedSet_iff_of_nonneg [Zero R] [Preorder R] {A B : Matrix ι ι R}
    (hA : ∀ i j, 0 ≤ A i j) :
    B ∈ rowPermutedSet A ↔
      (∀ i j, 0 ≤ B i j) ∧ ∀ i, ∃ φ : Equiv.Perm ι, ∀ j, B i j = A i (φ j) :=
  ⟨fun hB ↦ ⟨nonneg_of_mem_rowPermutedSet hA hB, hB⟩, fun h ↦ h.2⟩

/-- Strict entrywise positivity is preserved across `rowPermutedSet A`. -/
theorem pos_of_mem_rowPermutedSet [Zero R] [Preorder R] {A B : Matrix ι ι R}
    (hA : ∀ i j, 0 < A i j) (hB : B ∈ rowPermutedSet A) (i j : ι) : 0 < B i j := by
  obtain ⟨φ, hφ⟩ := hB i
  rw [hφ j]
  exact hA i (φ j)

/-- Every matrix in `rowPermutedSet A` has the same row sums as `A`. -/
theorem sum_row_eq_of_mem_rowPermutedSet [Fintype ι] [AddCommMonoid R] {A B : Matrix ι ι R}
    (hB : B ∈ rowPermutedSet A) (i : ι) : ∑ j, B i j = ∑ j, A i j := by
  obtain ⟨φ, hφ⟩ := hB i
  simp_rw [hφ]
  exact Equiv.sum_comp φ fun j ↦ A i j

/-- Right-multiplying a member of `rowPermutedSet A` by a permutation matrix keeps it in
`rowPermutedSet A`. -/
theorem mul_mem_rowPermutedSet_of_isPermutationMatrix [Fintype ι] [DecidableEq ι] [Semiring R]
    {A B P : Matrix ι ι R} (hB : B ∈ rowPermutedSet A) (hP : IsPermutationMatrix P) :
    B * P ∈ rowPermutedSet A := by
  rw [isPermutationMatrix_def] at hP
  obtain ⟨σ, rfl⟩ := hP
  intro i
  obtain ⟨φ, hφ⟩ := hB i
  refine ⟨σ.symm.trans φ, fun j ↦ ?_⟩
  rw [Matrix.mul_apply, Finset.sum_eq_single (σ.symm j)]
  · simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, hφ]
  · intro k _ hk
    have hne : σ k ≠ j := fun h ↦ hk (σ.symm_apply_eq.mpr h.symm).symm
    simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, hne]
  · intro hj
    exact absurd (Finset.mem_univ _) hj

/-- On a finite index type, `rowPermutedSet A` is finite. -/
theorem rowPermutedSet_finite [Finite ι] (A : Matrix ι ι R) : (rowPermutedSet A).Finite := by
  refine (Set.finite_range fun φ : ι → Equiv.Perm ι ↦ Matrix.of fun i j ↦ A i (φ i j)).subset ?_
  intro B hB
  choose φ hφ using hB
  exact ⟨φ, Matrix.ext fun i j ↦ (hφ i j).symm⟩

end Basic

section Extrema
variable {ι : Type*} [Fintype ι]

/-- The set of Perron roots over `rowPermutedSet A` is nonempty. -/
theorem image_perronRoot_rowPermutedSet_nonempty (A : Matrix ι ι ℝ) :
    (perronRoot '' rowPermutedSet A).Nonempty :=
  (rowPermutedSet_nonempty A).image perronRoot

/-- The set of Perron roots over `rowPermutedSet A` is finite. -/
theorem image_perronRoot_rowPermutedSet_finite (A : Matrix ι ι ℝ) :
    (perronRoot '' rowPermutedSet A).Finite :=
  (rowPermutedSet_finite A).image perronRoot

/-- The set of Perron roots over `rowPermutedSet A` is bounded above. -/
theorem bddAbove_image_perronRoot_rowPermutedSet (A : Matrix ι ι ℝ) :
    BddAbove (perronRoot '' rowPermutedSet A) :=
  (image_perronRoot_rowPermutedSet_finite A).bddAbove

/-- The set of Perron roots over `rowPermutedSet A` is bounded below. -/
theorem bddBelow_image_perronRoot_rowPermutedSet (A : Matrix ι ι ℝ) :
    BddBelow (perronRoot '' rowPermutedSet A) :=
  (image_perronRoot_rowPermutedSet_finite A).bddBelow

/-- For every `B ∈ rowPermutedSet A`, `perronRoot B` is at most the supremum of `perronRoot` over
`rowPermutedSet A`. -/
theorem perronRoot_le_sSup_rowPermutedSet {A B : Matrix ι ι ℝ} (hB : B ∈ rowPermutedSet A) :
    perronRoot B ≤ sSup (perronRoot '' rowPermutedSet A) :=
  le_csSup (bddAbove_image_perronRoot_rowPermutedSet A) (Set.mem_image_of_mem perronRoot hB)

/-- For every `B ∈ rowPermutedSet A`, the infimum of `perronRoot` over `rowPermutedSet A` is at
most `perronRoot B`. -/
theorem sInf_rowPermutedSet_le_perronRoot {A B : Matrix ι ι ℝ} (hB : B ∈ rowPermutedSet A) :
    sInf (perronRoot '' rowPermutedSet A) ≤ perronRoot B :=
  csInf_le (bddBelow_image_perronRoot_rowPermutedSet A) (Set.mem_image_of_mem perronRoot hB)

/-- There exists a matrix in `rowPermutedSet A` attaining the maximum Perron root over
`rowPermutedSet A`. -/
theorem exists_mem_rowPermutedSet_perronRoot_eq_sSup (A : Matrix ι ι ℝ) :
    ∃ C ∈ rowPermutedSet A, perronRoot C = sSup (perronRoot '' rowPermutedSet A) :=
  (image_perronRoot_rowPermutedSet_nonempty A).csSup_mem
    (image_perronRoot_rowPermutedSet_finite A)

/-- There exists a matrix in `rowPermutedSet A` attaining the minimum Perron root over
`rowPermutedSet A`. -/
theorem exists_mem_rowPermutedSet_perronRoot_eq_sInf (A : Matrix ι ι ℝ) :
    ∃ C ∈ rowPermutedSet A, perronRoot C = sInf (perronRoot '' rowPermutedSet A) :=
  (image_perronRoot_rowPermutedSet_nonempty A).csInf_mem
    (image_perronRoot_rowPermutedSet_finite A)

/-- A matrix `B ∈ rowPermutedSet A` attains `sSup (perronRoot '' rowPermutedSet A)` if and only if
its Perron root dominates `perronRoot C` for every `C ∈ rowPermutedSet A`. -/
theorem perronRoot_eq_sSup_rowPermutedSet_iff {A B : Matrix ι ι ℝ} (hB : B ∈ rowPermutedSet A) :
    perronRoot B = sSup (perronRoot '' rowPermutedSet A) ↔
      ∀ C ∈ rowPermutedSet A, perronRoot C ≤ perronRoot B := by
  refine ⟨fun heq C hC ↦ heq ▸ perronRoot_le_sSup_rowPermutedSet hC, fun h ↦ ?_⟩
  refine le_antisymm (perronRoot_le_sSup_rowPermutedSet hB) ?_
  exact csSup_le (image_perronRoot_rowPermutedSet_nonempty A) fun _ ⟨C, hC, hrfl⟩ ↦ hrfl ▸ h C hC

/-- A matrix `B ∈ rowPermutedSet A` attains `sInf (perronRoot '' rowPermutedSet A)` if and only if
its Perron root is at most `perronRoot C` for every `C ∈ rowPermutedSet A`. -/
theorem perronRoot_eq_sInf_rowPermutedSet_iff {A B : Matrix ι ι ℝ} (hB : B ∈ rowPermutedSet A) :
    perronRoot B = sInf (perronRoot '' rowPermutedSet A) ↔
      ∀ C ∈ rowPermutedSet A, perronRoot B ≤ perronRoot C := by
  refine ⟨fun heq C hC ↦ heq ▸ sInf_rowPermutedSet_le_perronRoot hC, fun h ↦ ?_⟩
  refine le_antisymm ?_ (sInf_rowPermutedSet_le_perronRoot hB)
  exact le_csInf (image_perronRoot_rowPermutedSet_nonempty A) fun _ ⟨C, hC, hrfl⟩ ↦ hrfl ▸ h C hC

end Extrema

end RowPermutedSet

/-! ### 2. Perron eigenvectors -/

section PerronEigenvector

variable {ι : Type*} [Fintype ι]

/-- A vector `x : ι → ℝ` is a Perron eigenvector of `A : Matrix ι ι ℝ` if `x` is entrywise
nonnegative, nonzero, and satisfies `A *ᵥ x = perronRoot A • x`. -/
def IsPerronEigenvector (A : Matrix ι ι ℝ) (x : ι → ℝ) : Prop :=
  0 ≤ x ∧ x ≠ 0 ∧ A *ᵥ x = perronRoot A • x

theorem isPerronEigenvector_def (A : Matrix ι ι ℝ) (x : ι → ℝ) :
    IsPerronEigenvector A x ↔ 0 ≤ x ∧ x ≠ 0 ∧ A *ᵥ x = perronRoot A • x := Iff.rfl

@[simp, grind =]
theorem isPerronEigenvector_iff {A : Matrix ι ι ℝ} {x : ι → ℝ} :
    IsPerronEigenvector A x ↔ 0 ≤ x ∧ x ≠ 0 ∧ A *ᵥ x = perronRoot A • x := Iff.rfl

/-- A Perron eigenvector is entrywise nonnegative. -/
theorem IsPerronEigenvector.nonneg {A : Matrix ι ι ℝ} {x : ι → ℝ}
    (hx : IsPerronEigenvector A x) : 0 ≤ x := hx.1

/-- A Perron eigenvector is nonzero. -/
theorem IsPerronEigenvector.ne_zero {A : Matrix ι ι ℝ} {x : ι → ℝ}
    (hx : IsPerronEigenvector A x) : x ≠ 0 := hx.2.1

/-- A Perron eigenvector satisfies `A *ᵥ x = perronRoot A • x`. -/
theorem IsPerronEigenvector.mulVec_eq {A : Matrix ι ι ℝ} {x : ι → ℝ}
    (hx : IsPerronEigenvector A x) : A *ᵥ x = perronRoot A • x := hx.2.2

/-- Existence of a Perron eigenvector witnesses that the index type is nonempty. -/
theorem IsPerronEigenvector.nonempty {A : Matrix ι ι ℝ} {x : ι → ℝ}
    (hx : IsPerronEigenvector A x) : Nonempty ι :=
  let ⟨i, _⟩ := Function.ne_iff.mp hx.ne_zero
  ⟨i⟩

/-- Scaling a Perron eigenvector by a strictly positive scalar preserves `IsPerronEigenvector`. -/
theorem IsPerronEigenvector.smul {A : Matrix ι ι ℝ} {x : ι → ℝ} {c : ℝ} (hc : 0 < c)
    (hx : IsPerronEigenvector A x) : IsPerronEigenvector A (c • x) := by
  refine ⟨smul_nonneg hc.le hx.nonneg, smul_ne_zero hc.ne' hx.ne_zero, ?_⟩
  rw [mulVec_smul, hx.mulVec_eq, smul_comm]

/-- Every entrywise nonnegative real matrix on a nonempty finite index type admits a Perron
eigenvector. -/
theorem exists_isPerronEigenvector_of_nonneg [Nonempty ι] {A : Matrix ι ι ℝ}
    (hA : ∀ i j, 0 ≤ A i j) : ∃ x, IsPerronEigenvector A x := by
  obtain ⟨r, hr0, hspec, x, hx0, hxne, hAx⟩ := exists_mulVec_eq_smul_of_nonneg hA
  have hr : perronRoot A = r := by rw [perronRoot_def, hspec, ENNReal.toReal_ofReal hr0]
  exact ⟨x, hx0, hxne, hr ▸ hAx⟩

/-- Every entrywise nonnegative real matrix on a nonempty finite index type admits a Perron
eigenvector whose entries sum to `1`. -/
theorem exists_isPerronEigenvector_sum_eq_one [Nonempty ι] {A : Matrix ι ι ℝ}
    (hA : ∀ i j, 0 ≤ A i j) : ∃ x, IsPerronEigenvector A x ∧ ∑ i, x i = 1 := by
  obtain ⟨x, hx⟩ := exists_isPerronEigenvector_of_nonneg hA
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx.ne_zero
  have hs : 0 < ∑ i, x i := Finset.sum_pos' (fun i _ ↦ hx.nonneg i)
    ⟨i₀, Finset.mem_univ i₀, (hx.nonneg i₀).lt_of_ne' hi₀⟩
  refine ⟨(∑ i, x i)⁻¹ • x, hx.smul (inv_pos.mpr hs), ?_⟩
  simp [← Finset.mul_sum, hs.ne']

/-- Every Perron eigenvector of an irreducible matrix is strictly positive in every coordinate. -/
theorem pos_of_isIrreducible_of_isPerronEigenvector {A : Matrix ι ι ℝ} (hA : A.IsIrreducible)
    {x : ι → ℝ} (hx : IsPerronEigenvector A x) (i : ι) : 0 < x i :=
  hA.pos_of_mulVec_eq_smul hx.nonneg hx.ne_zero hx.mulVec_eq i

/-- Any nonzero entrywise nonnegative eigenvector of an irreducible real matrix has eigenvalue
`perronRoot A` and is a Perron eigenvector. -/
theorem isPerronEigenvector_of_isIrreducible_mulVec_eq_smul {A : Matrix ι ι ℝ}
    (hA : A.IsIrreducible) {r : ℝ} {x : ι → ℝ} (hx : 0 ≤ x) (hx0 : x ≠ 0)
    (hAx : A *ᵥ x = r • x) : r = perronRoot A ∧ IsPerronEigenvector A x := by
  obtain ⟨i₀, _⟩ := Function.ne_iff.mp hx0
  have : Nonempty ι := ⟨i₀⟩
  have hxpos : ∀ i, 0 < x i := hA.pos_of_mulVec_eq_smul hx hx0 hAx
  have hr0 : 0 ≤ r := by
    have hnn : 0 ≤ (A *ᵥ x) i₀ :=
      Finset.sum_nonneg fun j _ ↦ mul_nonneg (hA.nonneg i₀ j) (hx j)
    rw [hAx, Pi.smul_apply, smul_eq_mul] at hnn
    exact nonneg_of_mul_nonneg_left hnn (hxpos i₀)
  have hr : perronRoot A = r := perronRoot_eq_of_isIrreducible_mulVec hA hr0 hxpos hAx
  exact ⟨hr.symm, hx, hx0, hr ▸ hAx⟩

end PerronEigenvector

/-! ### 3. Frobenius row-sum inequality and Collatz–Wielandt bounds -/

section FrobeniusAndCollatzWielandt

variable {ι : Type*} [Fintype ι]

/-- If every row sum of an entrywise nonnegative matrix `A` on a nonempty finite index type is at
most `M`, then `perronRoot A ≤ M`. -/
theorem perronRoot_le_of_rowSum_le [Nonempty ι] {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 ≤ A i j)
    {M : ℝ} (hrow : ∀ i, ∑ j, A i j ≤ M) : perronRoot A ≤ M := by
  obtain ⟨r, hr0, hspec, v, hv0, hvne, hAv⟩ := exists_mulVec_eq_smul_of_nonneg hA
  have hr : perronRoot A = r := by rw [perronRoot_def, hspec, ENNReal.toReal_ofReal hr0]
  rw [hr]
  exact le_of_smul_le_mulVec hA (v := fun _ ↦ 1) (fun _ ↦ one_pos)
    (fun i ↦ by simpa [mulVec, dotProduct] using hrow i) hv0 hvne hAv.ge

/-- **Frobenius row-sum inequality**: for an entrywise nonnegative real matrix `A` on a nonempty
finite index type, `perronRoot A` lies between the minimum and maximum row sums of `A`. -/
theorem inf'_rowSum_le_perronRoot_and_le_sup'_rowSum [Nonempty ι] {A : Matrix ι ι ℝ}
    (hA : ∀ i j, 0 ≤ A i j) :
    Finset.univ.inf' Finset.univ_nonempty (fun i ↦ ∑ j, A i j) ≤ perronRoot A ∧
      perronRoot A ≤ Finset.univ.sup' Finset.univ_nonempty (fun i ↦ ∑ j, A i j) := by
  refine ⟨le_perronRoot_of_le_rowSum hA ?_ fun i ↦
    Finset.inf'_le (fun k ↦ ∑ j, A k j) (Finset.mem_univ i),
    perronRoot_le_of_rowSum_le hA fun i ↦
      Finset.le_sup' (fun k ↦ ∑ j, A k j) (Finset.mem_univ i)⟩
  exact Finset.le_inf' Finset.univ_nonempty _ fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hA i j

/-- **Collatz–Wielandt lower bound**: if `A` is entrywise nonnegative and `α • x ≤ A *ᵥ x` for a
nonzero entrywise nonnegative vector `x`, then `α ≤ perronRoot A`. -/
theorem le_perronRoot_of_smul_le_mulVec {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 ≤ A i j) {α : ℝ}
    {x : ι → ℝ} (hx : 0 ≤ x) (hx0 : x ≠ 0) (h : α • x ≤ A *ᵥ x) : α ≤ perronRoot A := by
  have hle := ofReal_le_spectralRadius_of_smul_le_mulVec hA hx hx0 h
  rw [← spectralRadius_map_ofReal_eq_ofReal_perronRoot] at hle
  exact (ENNReal.ofReal_le_ofReal_iff (perronRoot_nonneg A)).mp hle

/-- **Collatz–Wielandt upper bound**: if `A` is entrywise nonnegative and `A *ᵥ x ≤ β • x` for a
nonzero strictly positive vector `x`, then `perronRoot A ≤ β`. -/
theorem perronRoot_le_of_mulVec_le_smul {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 ≤ A i j) {β : ℝ}
    {x : ι → ℝ} (hx : ∀ i, 0 < x i) (hx0 : x ≠ 0) (h : A *ᵥ x ≤ β • x) : perronRoot A ≤ β := by
  obtain ⟨i₀, _⟩ := Function.ne_iff.mp hx0
  have : Nonempty ι := ⟨i₀⟩
  obtain ⟨r, hr0, hspec, y, hy0, hyne, hAy⟩ := exists_mulVec_eq_smul_of_nonneg hA
  have hr : perronRoot A = r := by rw [perronRoot_def, hspec, ENNReal.toReal_ofReal hr0]
  rw [hr]
  exact le_of_smul_le_mulVec hA hx h hy0 hyne hAy.ge

/-- **Strict Collatz–Wielandt lower bound for irreducible matrices**: if `A` is irreducible,
`x` is nonzero and entrywise nonnegative, `α • x ≤ A *ᵥ x`, and strict inequality holds in at
least one coordinate, then `α < perronRoot A`. -/
theorem lt_perronRoot_of_isIrreducible_of_smul_le_mulVec_of_exists_lt {A : Matrix ι ι ℝ}
    (hA : A.IsIrreducible) {α : ℝ} {x : ι → ℝ} (hx : 0 ≤ x) (hx0 : x ≠ 0)
    (hle : α • x ≤ A *ᵥ x) (hlt : ∃ i, α * x i < ∑ j, A i j * x j) : α < perronRoot A := by
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hx0
  have : Nonempty ι := ⟨j₀⟩
  obtain ⟨r, u, v, hr, hu, hv, hAu, hvA, _⟩ := exists_left_right_perron_eigenvectors hA
  have hr_eq : perronRoot A = r := perronRoot_eq_of_isIrreducible_mulVec hA hr.le hu hAu
  have hvx : 0 < v ⬝ᵥ x := Finset.sum_pos' (fun k _ ↦ mul_nonneg (hv k).le (hx k))
    ⟨j₀, Finset.mem_univ j₀, mul_pos (hv j₀) ((hx j₀).lt_of_ne' hj₀)⟩
  obtain ⟨i₀, hi₀⟩ := hlt
  have hpair : α * (v ⬝ᵥ x) < r * (v ⬝ᵥ x) := calc
    α * (v ⬝ᵥ x) = ∑ k, v k * (α * x k) := by
      simp only [dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    _ < ∑ k, v k * (A *ᵥ x) k :=
      Finset.sum_lt_sum (fun k _ ↦ mul_le_mul_of_nonneg_left (hle k) (hv k).le)
        ⟨i₀, Finset.mem_univ i₀, mul_lt_mul_of_pos_left (by simpa [mulVec, dotProduct] using hi₀)
          (hv i₀)⟩
    _ = v ⬝ᵥ (A *ᵥ x) := rfl
    _ = r * (v ⬝ᵥ x) := by rw [dotProduct_mulVec, hvA, smul_dotProduct, smul_eq_mul]
  rw [hr_eq]
  exact lt_of_mul_lt_mul_right hpair hvx.le

/-- **Strict Collatz–Wielandt upper bound for irreducible matrices**: if `A` is irreducible,
`x` is nonzero and entrywise nonnegative, `A *ᵥ x ≤ β • x`, and strict inequality holds in at
least one coordinate, then `perronRoot A < β`. -/
theorem perronRoot_lt_of_isIrreducible_of_mulVec_le_smul_of_exists_lt {A : Matrix ι ι ℝ}
    (hA : A.IsIrreducible) {β : ℝ} {x : ι → ℝ} (hx : 0 ≤ x) (hx0 : x ≠ 0)
    (hle : A *ᵥ x ≤ β • x) (hlt : ∃ i, ∑ j, A i j * x j < β * x i) : perronRoot A < β := by
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hx0
  have : Nonempty ι := ⟨j₀⟩
  obtain ⟨r, u, v, hr, hu, hv, hAu, hvA, _⟩ := exists_left_right_perron_eigenvectors hA
  have hr_eq : perronRoot A = r := perronRoot_eq_of_isIrreducible_mulVec hA hr.le hu hAu
  have hvx : 0 < v ⬝ᵥ x := Finset.sum_pos' (fun k _ ↦ mul_nonneg (hv k).le (hx k))
    ⟨j₀, Finset.mem_univ j₀, mul_pos (hv j₀) ((hx j₀).lt_of_ne' hj₀)⟩
  obtain ⟨i₀, hi₀⟩ := hlt
  have hpair : r * (v ⬝ᵥ x) < β * (v ⬝ᵥ x) := calc
    r * (v ⬝ᵥ x) = v ⬝ᵥ (A *ᵥ x) := by
      rw [dotProduct_mulVec, hvA, smul_dotProduct, smul_eq_mul]
    _ = ∑ k, v k * (A *ᵥ x) k := rfl
    _ < ∑ k, v k * (β * x k) :=
      Finset.sum_lt_sum (fun k _ ↦ mul_le_mul_of_nonneg_left (hle k) (hv k).le)
        ⟨i₀, Finset.mem_univ i₀, mul_lt_mul_of_pos_left (by simpa [mulVec, dotProduct] using hi₀)
          (hv i₀)⟩
    _ = β * (v ⬝ᵥ x) := by
      simp only [dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hr_eq]
  exact lt_of_mul_lt_mul_right hpair hvx.le

end FrobeniusAndCollatzWielandt

/-! ### 4. Finite rearrangement inequality -/

section Rearrangement

/-- **Rearrangement inequality on `Fin n`**: for monotone vectors `x, y : Fin n → ℝ` and any
permutation `φ : Equiv.Perm (Fin n)`, the inner product `∑ i, x i * y (φ i)` lies between the
oppositely ordered sum `∑ i, x i * y (Fin.rev i)` and the similarly ordered sum `∑ i, x i * y i`. -/
theorem sum_mul_rev_le_sum_mul_perm_and_le_sum_mul {n : ℕ} {x y : Fin n → ℝ} (hx : Monotone x)
    (hy : Monotone y) (φ : Equiv.Perm (Fin n)) :
    ∑ i : Fin n, x i * y (Fin.rev i) ≤ ∑ i : Fin n, x i * y (φ i) ∧
      ∑ i : Fin n, x i * y (φ i) ≤ ∑ i : Fin n, x i * y i := by
  refine ⟨?_, (hx.monovary hy).sum_mul_comp_perm_le_sum_mul⟩
  have hanti : Antivary x (y ∘ Fin.rev) :=
    hx.antivary (hy.comp_antitone fun _ _ hij ↦ Fin.rev_le_rev.mpr hij)
  let σ : Equiv.Perm (Fin n) := φ.trans Fin.revPerm
  simpa [σ, Function.comp_apply, Fin.rev_rev] using hanti.sum_mul_le_sum_mul_comp_perm (σ := σ)

end Rearrangement

/-! ### 5. Extremal Perron-root row ordering for irreducible matrices -/

section ExtremalRowOrdering

variable {ι : Type*} [Fintype ι]

/-- Single-row perturbation contradiction: if an entrywise nonnegative matrix `B` agrees with an
irreducible matrix `A` on all rows other than `i` and has `perronRoot B = perronRoot A`, then no
vector `x` can satisfy `c * ((B *ᵥ x) s - perronRoot A * x s) ≥ 0` for all `s` with strict
inequality at `s = i`. -/
private theorem false_of_perronRoot_eq_of_row_perturbation {A B : Matrix ι ι ℝ}
    (hA : A.IsIrreducible) (hB : ∀ s l, 0 ≤ B s l) {i : ι}
    (hBA : ∀ s, s ≠ i → ∀ l, B s l = A s l) (heq : perronRoot B = perronRoot A) {x : ι → ℝ}
    {c : ℝ} (hsign : ∀ s, 0 ≤ c * ((B *ᵥ x) s - perronRoot A * x s))
    (hstrict : 0 < c * ((B *ᵥ x) i - perronRoot A * x i)) : False := by
  have : Nonempty ι := ⟨i⟩
  obtain ⟨u, hu⟩ := exists_isPerronEigenvector_of_nonneg (A := Bᵀ) fun s l ↦ hB l s
  have huB : u ᵥ* B = perronRoot A • u := by
    have hmul := hu.mulVec_eq
    rwa [mulVec_transpose, perronRoot_transpose, heq] at hmul
  have horth : ∑ s, u s * (c * ((B *ᵥ x) s - perronRoot A * x s)) = 0 := calc
    ∑ s, u s * (c * ((B *ᵥ x) s - perronRoot A * x s))
      = c * (u ⬝ᵥ (B *ᵥ x) - u ⬝ᵥ (perronRoot A • x)) := by
          simp only [dotProduct, Finset.mul_sum, ← Finset.sum_sub_distrib, Pi.smul_apply,
            smul_eq_mul]
          exact Finset.sum_congr rfl fun s _ ↦ by ring
    _ = c * 0 := by
          rw [dotProduct_mulVec, huB, smul_dotProduct, dotProduct_smul, sub_self]
    _ = 0 := mul_zero c
  have hterm : u i * (c * ((B *ᵥ x) i - perronRoot A * x i)) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun s _ ↦ mul_nonneg (hu.nonneg s) (hsign s)).mp horth i
      (Finset.mem_univ i)
  have hui : u i = 0 := (mul_eq_zero.mp hterm).resolve_right hstrict.ne'
  have hATu : Aᵀ *ᵥ u = perronRoot A • u := by
    rw [mulVec_transpose, ← huB]
    ext l
    simp only [vecMul, dotProduct]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    by_cases hsi : s = i
    · subst hsi; simp [hui]
    · rw [hBA s hsi l]
  exact (hA.transpose.pos_of_mulVec_eq_smul hu.nonneg hu.ne_zero hATu i).ne' hui

/-- Swapping columns `j` and `k` (`j ≠ k`) in row `i` of `A` produces a matrix `B` in
`rowPermutedSet A` that agrees with `A` off row `i` and changes `(B *ᵥ x) i - (A *ᵥ x) i` by
`(A i k - A i j) * (x j - x k)`. -/
private theorem exists_swap_row_mem_rowPermutedSet {A : Matrix ι ι ℝ} (i : ι) {j k : ι}
    (hjk : j ≠ k) (x : ι → ℝ) :
    ∃ B ∈ rowPermutedSet A, (∀ s, s ≠ i → ∀ l, B s l = A s l) ∧
      (B *ᵥ x) i - (A *ᵥ x) i = (A i k - A i j) * (x j - x k) := by
  classical
  let B : Matrix ι ι ℝ := Matrix.of fun s l ↦ if s = i then A i (Equiv.swap j k l) else A s l
  have hBmem : B ∈ rowPermutedSet A := fun s ↦ by
    by_cases hsi : s = i
    · subst hsi; exact ⟨Equiv.swap j k, fun l ↦ by simp [B]⟩
    · exact ⟨Equiv.refl ι, fun l ↦ by simp [B, hsi]⟩
  have hBA : ∀ s, s ≠ i → ∀ l, B s l = A s l := fun s hsi l ↦ by simp [B, hsi]
  refine ⟨B, hBmem, hBA, ?_⟩
  simp only [mulVec, dotProduct, ← Finset.sum_sub_distrib, ← sub_mul]
  have hsub : ∑ l, (B i l - A i l) * x l = ∑ l ∈ ({j, k} : Finset ι), (B i l - A i l) * x l := by
    refine (Finset.sum_subset (Finset.subset_univ _) fun l _ hl ↦ ?_).symm
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
    simp [B, Equiv.swap_apply_of_ne_of_ne hl.1 hl.2]
  rw [hsub, Finset.sum_pair hjk]
  simp only [B, of_apply, ↓reduceIte, Equiv.swap_apply_left, Equiv.swap_apply_right]
  ring

/-- If an irreducible matrix `A` attains the maximum Perron root over `rowPermutedSet A` and `x` is
a Perron eigenvector of `A`, then `x k < x j` implies `A i k ≤ A i j` in every row `i`. -/
theorem le_of_isIrreducible_perronRoot_eq_sSup_rowPermutedSet {A : Matrix ι ι ℝ}
    (hA : A.IsIrreducible) (hmax : perronRoot A = sSup (perronRoot '' rowPermutedSet A))
    {x : ι → ℝ} (hx : IsPerronEigenvector A x) {i j k : ι} (hxkj : x k < x j) :
    A i k ≤ A i j := by
  by_contra! hlt_A
  obtain ⟨B, hBmem, hBA, hdiff⟩ :=
    exists_swap_row_mem_rowPermutedSet i (ne_of_apply_ne x (ne_of_lt hxkj).symm) x
  have hBnn : ∀ s l, 0 ≤ B s l := nonneg_of_mem_rowPermutedSet hA.nonneg hBmem
  have hAx_i : (A *ᵥ x) i = perronRoot A * x i := congrFun hx.mulVec_eq i
  have hpos_diff : 0 < (B *ᵥ x) i - perronRoot A * x i := by
    rw [← hAx_i, hdiff]
    exact mul_pos (sub_pos.mpr hlt_A) (sub_pos.mpr hxkj)
  have hle_Bx : perronRoot A • x ≤ B *ᵥ x := fun s ↦ by
    by_cases hsi : s = i
    · subst hsi; simp only [Pi.smul_apply, smul_eq_mul]; linarith
    · have hs : (B *ᵥ x) s = (A *ᵥ x) s := by simp only [mulVec, dotProduct, hBA s hsi]
      rw [hs, hx.mulVec_eq]
  have hρ_le : perronRoot A ≤ perronRoot B :=
    le_perronRoot_of_smul_le_mulVec hBnn hx.nonneg hx.ne_zero hle_Bx
  have hρ_ge : perronRoot B ≤ perronRoot A := hmax ▸ perronRoot_le_sSup_rowPermutedSet hBmem
  exact false_of_perronRoot_eq_of_row_perturbation hA hBnn hBA (le_antisymm hρ_ge hρ_le)
    (c := 1) (fun s ↦ by have := hle_Bx s; simp only [Pi.smul_apply, smul_eq_mul] at this; linarith)
    (by linarith)

/-- If an irreducible matrix `A` attains the minimum Perron root over `rowPermutedSet A` and `x` is
a Perron eigenvector of `A`, then `x k < x j` implies `A i j ≤ A i k` in every row `i`. -/
theorem ge_of_isIrreducible_perronRoot_eq_sInf_rowPermutedSet {A : Matrix ι ι ℝ}
    (hA : A.IsIrreducible) (hmin : perronRoot A = sInf (perronRoot '' rowPermutedSet A))
    {x : ι → ℝ} (hx : IsPerronEigenvector A x) {i j k : ι} (hxkj : x k < x j) :
    A i j ≤ A i k := by
  by_contra! hlt_A
  obtain ⟨B, hBmem, hBA, hdiff⟩ :=
    exists_swap_row_mem_rowPermutedSet i (ne_of_apply_ne x (ne_of_lt hxkj).symm) x
  have hBnn : ∀ s l, 0 ≤ B s l := nonneg_of_mem_rowPermutedSet hA.nonneg hBmem
  have hAx_i : (A *ᵥ x) i = perronRoot A * x i := congrFun hx.mulVec_eq i
  have hneg_diff : (B *ᵥ x) i - perronRoot A * x i < 0 := by
    rw [← hAx_i, hdiff]
    exact mul_neg_of_neg_of_pos (sub_neg.mpr hlt_A) (sub_pos.mpr hxkj)
  have hle_Bx : B *ᵥ x ≤ perronRoot A • x := fun s ↦ by
    by_cases hsi : s = i
    · subst hsi; simp only [Pi.smul_apply, smul_eq_mul]; linarith
    · have hs : (B *ᵥ x) s = (A *ᵥ x) s := by simp only [mulVec, dotProduct, hBA s hsi]
      rw [hs, hx.mulVec_eq]
  have hρ_le : perronRoot B ≤ perronRoot A :=
    perronRoot_le_of_mulVec_le_smul hBnn
      (pos_of_isIrreducible_of_isPerronEigenvector hA hx) hx.ne_zero hle_Bx
  have hρ_ge : perronRoot A ≤ perronRoot B := hmin ▸ sInf_rowPermutedSet_le_perronRoot hBmem
  exact false_of_perronRoot_eq_of_row_perturbation hA hBnn hBA (le_antisymm hρ_le hρ_ge)
    (c := -1)
    (fun s ↦ by have := hle_Bx s; simp only [Pi.smul_apply, smul_eq_mul] at this; linarith)
    (by linarith)

end ExtremalRowOrdering

end Papers.arxiv_2209_01991
