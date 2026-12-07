module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: F. Scott Dahlgren, Zachary Gershkoff,
   Leslie Hogben, Sara Motlaghian, Derek Young, "Inverse eigenvalue and related problems for
   hollow matrices described by graphs", arXiv:2202.02633 (v2),
   https://arxiv.org/abs/2202.02633, DOI: https://doi.org/10.13001/ela.2022.6941. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.Interlacing

import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import TauCeti.LinearAlgebra.Matrix.Charpoly.Roots

/-!
# Hollow Symmetric Matrices, Real Spectra, and Ordered Multiplicity Lists

This module develops the matrix-level spectral definitions and structural API for
`arXiv:2202.02633v2`, connecting hollow real symmetric matrices to ascending Hermitian eigenvalues
from `PaperLib.Analysis.Matrix.Interlacing`.

## Main declarations

- `Papers.«arxiv-2202.02633».IsHollow`: hollow square matrices (`∀ i, A i i = 0`), closure lemmas,
  and `IsHollow.trace_eq_zero`.
- `Papers.«arxiv-2202.02633».symmSpectrum`: multiset of real characteristic roots of a finite real
  square matrix, bridges to `charpoly.roots` and `Matrix.IsHermitian.eigenvaluesInc`, block sums,
  polynomial spectral mapping, orthogonal conjugation, and the hollow trace constraint.
- `Papers.«arxiv-2202.02633».eigenvalueMultiplicity`,
  `Papers.«arxiv-2202.02633».distinctEigenvalueCount`,
  `Papers.«arxiv-2202.02633».distinctEigenvalues`, and
  `Papers.«arxiv-2202.02633».orderedMultiplicityList`: algebraic multiplicities
  $\mathrm{mult}_A(\mu)$, distinct eigenvalue count $q(A)$, strictly increasing distinct
  eigenvalues $\mu_1(A) < \dots < \mu_q(A)$, ordered multiplicity list $\mathbf{m}(A)$, spectrum
  reconstruction, and the ordered-multiplicity trace constraint $\sum_{i=1}^q m_i(A)\mu_i(A) = 0$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2202.02633v2`), Section 1
(lines 196--231, including equation `\label{trace-eq}` (1)).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2202_02633

open Finset Matrix Polynomial

/-! ### 1. Hollow Matrices and Symmetric-to-Hermitian Bridge -/

section IsHollow

/-- Every symmetric matrix over a `Star` type with trivial involution is Hermitian. -/
theorem isHermitian_of_isSymm {V R : Type*} [Star R] [TrivialStar R] {A : Matrix V V R}
    (hA : A.IsSymm) : A.IsHermitian :=
  isHermitian_iff_isSymm.mpr hA

/-- A square matrix `A` is **hollow** if every diagonal entry vanishes (`∀ i, A i i = 0`). -/
def IsHollow {V R : Type*} [Zero R] (A : Matrix V V R) : Prop :=
  ∀ i, A i i = 0

theorem isHollow_def {V R : Type*} [Zero R] (A : Matrix V V R) :
    IsHollow A ↔ ∀ i, A i i = 0 :=
  Iff.rfl

@[simp, grind =]
theorem isHollow_iff {V R : Type*} [Zero R] {A : Matrix V V R} :
    IsHollow A ↔ ∀ i, A i i = 0 :=
  Iff.rfl

theorem IsHollow.zero {V R : Type*} [Zero R] : IsHollow (0 : Matrix V V R) :=
  fun _ ↦ rfl

theorem IsHollow.neg {V R : Type*} [NegZeroClass R] {A : Matrix V V R} (hA : IsHollow A) :
    IsHollow (-A) :=
  fun i ↦ by simp [hA i]

theorem IsHollow.smul {V S R : Type*} [Zero R] [SMulZeroClass S R] {A : Matrix V V R}
    (hA : IsHollow A) (c : S) : IsHollow (c • A) :=
  fun i ↦ by simp [hA i]

theorem IsHollow.add {V R : Type*} [AddZeroClass R] {A B : Matrix V V R}
    (hA : IsHollow A) (hB : IsHollow B) : IsHollow (A + B) :=
  fun i ↦ by simp [hA i, hB i]

theorem IsHollow.sub {V R : Type*} [SubNegZeroMonoid R] {A B : Matrix V V R}
    (hA : IsHollow A) (hB : IsHollow B) : IsHollow (A - B) :=
  fun i ↦ by simp [hA i, hB i]

theorem IsHollow.transpose {V R : Type*} [Zero R] {A : Matrix V V R} (hA : IsHollow A) :
    IsHollow Aᵀ :=
  fun i ↦ hA i

theorem IsHollow.submatrix {V W R : Type*} [Zero R] {A : Matrix V V R} (hA : IsHollow A)
    (f : W → V) : IsHollow (A.submatrix f f) :=
  fun i ↦ hA (f i)

theorem IsHollow.reindex {V W R : Type*} [Zero R] {A : Matrix V V R} (hA : IsHollow A)
    (e : V ≃ W) : IsHollow (A.reindex e e) :=
  fun i ↦ hA (e.symm i)

theorem isHollow_reindex_iff {V W R : Type*} [Zero R] (e : V ≃ W) {A : Matrix V V R} :
    IsHollow (A.reindex e e) ↔ IsHollow A :=
  ⟨fun h i ↦ by simpa using h (e i), fun h ↦ h.reindex e⟩

theorem IsHollow.fromBlocks {V W R : Type*} [Zero R] {A : Matrix V V R} {D : Matrix W W R}
    (hA : IsHollow A) (B : Matrix V W R) (C : Matrix W V R) (hD : IsHollow D) :
    IsHollow (Matrix.fromBlocks A B C D) := by
  rintro (i | j) <;> [exact hA i; exact hD j]

/-- Every finite hollow matrix has trace `0`. -/
theorem IsHollow.trace_eq_zero {V R : Type*} [Fintype V] [AddCommMonoid R] {A : Matrix V V R}
    (hA : IsHollow A) : A.trace = 0 :=
  Finset.sum_eq_zero fun i _ ↦ hA i

end IsHollow

/-! ### 2. Real Spectrum of a Symmetric Matrix (`symmSpectrum`) -/

section SymmSpectrum

variable {V : Type*} [Fintype V]

/-- The multiset of real characteristic roots of a finite real square matrix `A`, defined without
requiring `[DecidableEq V]`. -/
noncomputable def symmSpectrum (A : Matrix V V ℝ) : Multiset ℝ :=
  (@Matrix.charpoly ℝ _ V (Classical.decEq V) _ A).roots

theorem symmSpectrum_def (A : Matrix V V ℝ) :
    symmSpectrum A = (@Matrix.charpoly ℝ _ V (Classical.decEq V) _ A).roots := by
  rfl

theorem symmSpectrum_eq_charpoly_roots [DecidableEq V] (A : Matrix V V ℝ) :
    symmSpectrum A = A.charpoly.roots := by
  have h : Classical.decEq V = ‹DecidableEq V› := Subsingleton.elim _ _
  rw [symmSpectrum_def, h]

theorem symmSpectrum_eq_map_eigenvalues [DecidableEq V] {A : Matrix V V ℝ} (hA : A.IsSymm) :
    symmSpectrum A = Finset.univ.val.map (isHermitian_of_isSymm hA).eigenvalues := by
  rw [symmSpectrum_eq_charpoly_roots, (isHermitian_of_isSymm hA).roots_charpoly_eq_eigenvalues]
  rfl

theorem symmSpectrum_eq_map_eigenvalues₀ [DecidableEq V] {A : Matrix V V ℝ} (hA : A.IsSymm) :
    symmSpectrum A = Finset.univ.val.map (isHermitian_of_isSymm hA).eigenvalues₀ := by
  rw [symmSpectrum_eq_charpoly_roots, (isHermitian_of_isSymm hA).roots_charpoly_eq_eigenvalues₀]
  rfl

theorem symmSpectrum_eq_map_eigenvaluesInc [DecidableEq V] {A : Matrix V V ℝ} (hA : A.IsSymm) :
    symmSpectrum A = Finset.univ.val.map (isHermitian_of_isSymm hA).eigenvaluesInc := by
  rw [symmSpectrum_eq_map_eigenvalues₀ hA]
  have hperm :
      Finset.univ.val.map Fin.revPerm = (Finset.univ : Finset (Fin (Fintype.card V))).val :=
    congrArg Finset.val (Finset.map_univ_equiv Fin.revPerm)
  calc Finset.univ.val.map (isHermitian_of_isSymm hA).eigenvalues₀
      = (Finset.univ.val.map Fin.revPerm).map (isHermitian_of_isSymm hA).eigenvalues₀ := by
          rw [hperm]
    _ = Finset.univ.val.map (isHermitian_of_isSymm hA).eigenvaluesInc := by
          rw [Multiset.map_map]; rfl

@[simp]
theorem card_symmSpectrum {A : Matrix V V ℝ} (hA : A.IsSymm) :
    (symmSpectrum A).card = Fintype.card V := by
  classical
  rw [symmSpectrum_eq_map_eigenvalues hA, Multiset.card_map, Finset.card_val, Finset.card_univ]

theorem sum_symmSpectrum {A : Matrix V V ℝ} (hA : A.IsSymm) :
    (symmSpectrum A).sum = A.trace := by
  classical
  rw [symmSpectrum_eq_charpoly_roots,
    ← Matrix.trace_eq_sum_roots_charpoly_of_splits (isHermitian_of_isSymm hA).splits_charpoly]

/-- **Trace constraint**: the eigenvalues (with multiplicity) of a hollow real symmetric matrix sum
to zero. -/
theorem sum_symmSpectrum_eq_zero_of_isHollow {A : Matrix V V ℝ} (hA : A.IsSymm)
    (hHollow : IsHollow A) : (symmSpectrum A).sum = 0 := by
  rw [sum_symmSpectrum hA, hHollow.trace_eq_zero]

theorem mem_symmSpectrum_iff {A : Matrix V V ℝ} (hA : A.IsSymm) {μ : ℝ} :
    μ ∈ symmSpectrum A ↔ ∃ v : V → ℝ, v ≠ 0 ∧ A *ᵥ v = μ • v := by
  classical
  constructor
  · rw [symmSpectrum_eq_map_eigenvalues hA]
    simp only [Multiset.mem_map, Finset.mem_val, Finset.mem_univ, true_and]
    rintro ⟨i, rfl⟩
    exact ⟨⇑((isHermitian_of_isSymm hA).eigenvectorBasis i),
      (WithLp.ofLp_eq_zero 2).ne.2
        ((isHermitian_of_isSymm hA).eigenvectorBasis.orthonormal.ne_zero i),
      (isHermitian_of_isSymm hA).mulVec_eigenvectorBasis i⟩
  · rintro ⟨v, hv, hAv⟩
    rw [symmSpectrum_eq_charpoly_roots, Polynomial.mem_roots A.charpoly_monic.ne_zero,
      Polynomial.IsRoot.def, Matrix.eval_charpoly]
    obtain ⟨i, hvi⟩ := Function.ne_iff.mp hv
    have hmul : (Matrix.scalar V μ - A) *ᵥ v = 0 := by
      ext j; simp [Matrix.sub_mulVec, Matrix.scalar_apply, hAv]
    exact Matrix.det_eq_zero_of_mulVec_eq_zero_of_mem_nonZeroDivisors hmul
      (mem_nonZeroDivisors_of_ne_zero hvi)

@[simp]
theorem symmSpectrum_submatrix_equiv {W : Type*} [Fintype W] (e : W ≃ V) (A : Matrix V V ℝ) :
    symmSpectrum (A.submatrix e e) = symmSpectrum A := by
  classical
  have h : A.submatrix e e = A.reindex e.symm e.symm := rfl
  rw [h, symmSpectrum_eq_charpoly_roots, symmSpectrum_eq_charpoly_roots, Matrix.charpoly_reindex]

theorem symmSpectrum_reindex {W : Type*} [Fintype W] (e : V ≃ W) (A : Matrix V V ℝ) :
    symmSpectrum (A.reindex e e) = symmSpectrum A :=
  symmSpectrum_submatrix_equiv e.symm A

@[simp]
theorem symmSpectrum_fromBlocks_zero {W : Type*} [Fintype W] (A : Matrix V V ℝ)
    (B : Matrix W W ℝ) :
    symmSpectrum (Matrix.fromBlocks A 0 0 B) = symmSpectrum A + symmSpectrum B := by
  classical
  rw [symmSpectrum_eq_charpoly_roots, symmSpectrum_eq_charpoly_roots,
    symmSpectrum_eq_charpoly_roots, Matrix.charpoly_fromBlocks_zero₁₂,
    Polynomial.roots_mul (mul_ne_zero A.charpoly_monic.ne_zero B.charpoly_monic.ne_zero)]

/-- Polynomial spectral mapping for real symmetric matrices. -/
theorem symmSpectrum_aeval [DecidableEq V] {A : Matrix V V ℝ} (hA : A.IsSymm) (p : ℝ[X]) :
    symmSpectrum (Polynomial.aeval A p) = (symmSpectrum A).map p.eval := by
  rw [symmSpectrum_eq_charpoly_roots, symmSpectrum_eq_charpoly_roots,
    Matrix.charpoly_aeval_eq_prod_roots_charpoly_of_splits
      (isHermitian_of_isSymm hA).splits_charpoly p]
  have hmap :
      (A.charpoly.roots.map fun μ ↦ X - C (p.eval μ)) =
        (A.charpoly.roots.map p.eval).map fun x ↦ X - C x := by
    rw [Multiset.map_map]; rfl
  rw [hmap, Polynomial.roots_multiset_prod_X_sub_C]

theorem symmSpectrum_neg {A : Matrix V V ℝ} (hA : A.IsSymm) :
    symmSpectrum (-A) = (symmSpectrum A).map Neg.neg := by
  classical
  simpa only [map_neg, aeval_X, eval_neg, eval_X] using symmSpectrum_aeval hA (-X : ℝ[X])

private lemma symmSpectrum_aeval_eq [DecidableEq V] {A B : Matrix V V ℝ} (hA : A.IsSymm)
    (p : ℝ[X]) {f : ℝ → ℝ} (hp : Polynomial.aeval A p = B) (hf : ∀ x, p.eval x = f x) :
    symmSpectrum B = (symmSpectrum A).map f := by
  have hev : (fun x ↦ p.eval x) = f := funext hf
  simpa [hp, hev] using symmSpectrum_aeval hA p

theorem symmSpectrum_smul {A : Matrix V V ℝ} (hA : A.IsSymm) (c : ℝ) :
    symmSpectrum (c • A) = (symmSpectrum A).map (c * ·) := by
  classical
  exact symmSpectrum_aeval_eq hA (C c * X)
    (by rw [map_mul, aeval_C, aeval_X, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul])
    (fun x ↦ by simp)

theorem symmSpectrum_add_smul_one [DecidableEq V] {A : Matrix V V ℝ} (hA : A.IsSymm) (c : ℝ) :
    symmSpectrum (A + c • (1 : Matrix V V ℝ)) = (symmSpectrum A).map (· + c) :=
  symmSpectrum_aeval_eq hA (X + C c) (by simp [Algebra.algebraMap_eq_smul_one]) (fun x ↦ by simp)

theorem symmSpectrum_sub_smul_one [DecidableEq V] {A : Matrix V V ℝ} (hA : A.IsSymm) (c : ℝ) :
    symmSpectrum (A - c • (1 : Matrix V V ℝ)) = (symmSpectrum A).map (· - c) :=
  symmSpectrum_aeval_eq hA (X - C c) (by simp [Algebra.algebraMap_eq_smul_one]) (fun x ↦ by simp)

theorem symmSpectrum_sq [DecidableEq V] {A : Matrix V V ℝ} (hA : A.IsSymm) :
    symmSpectrum (A ^ 2) = (symmSpectrum A).map (· ^ 2) :=
  symmSpectrum_aeval_eq hA (X ^ 2) (by simp) (fun x ↦ by simp)

/-- Orthogonal conjugation `Uᵀ * A * U` (for square `U` with `Uᵀ * U = 1`) preserves
`symmSpectrum`. -/
theorem symmSpectrum_conj_of_orthogonal [DecidableEq V] {A U : Matrix V V ℝ}
    (hA : A.IsSymm) (hU : Uᵀ * U = 1) : symmSpectrum (Uᵀ * A * U) = symmSpectrum A := by
  have hUH : Uᴴ * U = 1 := by rwa [conjTranspose_eq_transpose_of_trivial]
  have hconj : (Uᵀ * A * U).IsSymm := by
    rw [IsSymm, transpose_mul, transpose_mul, transpose_transpose, hA.eq, Matrix.mul_assoc]
  rw [symmSpectrum_eq_map_eigenvaluesInc hconj, symmSpectrum_eq_map_eigenvaluesInc hA]
  congr 1; ext i
  have heq : Uᵀ * A * U = Uᴴ * A * U := by rw [conjTranspose_eq_transpose_of_trivial]
  rw [IsHermitian.eigenvaluesInc_congr heq (isHermitian_of_isSymm hconj)
    (isHermitian_conjTranspose_mul_mul U (isHermitian_of_isSymm hA))]
  exact (isHermitian_of_isSymm hA).eigenvaluesInc_conjTranspose_mul_mul_of_unitary hUH i

theorem symmSpectrum_diagonal [DecidableEq V] (d : V → ℝ) :
    symmSpectrum (diagonal d) = Finset.univ.val.map d := by
  rw [symmSpectrum_eq_charpoly_roots, Matrix.charpoly_diagonal]
  change (Finset.univ.val.map fun i ↦ X - C (d i)).prod.roots = Finset.univ.val.map d
  have hmap : (Finset.univ.val.map fun i ↦ X - C (d i)) =
      (Finset.univ.val.map d).map fun x ↦ X - C x := by
    rw [Multiset.map_map]; rfl
  rw [hmap, Polynomial.roots_multiset_prod_X_sub_C]

@[simp]
theorem symmSpectrum_zero :
    symmSpectrum (0 : Matrix V V ℝ) = Multiset.replicate (Fintype.card V) 0 := by
  classical
  have h0 : (0 : Matrix V V ℝ) = diagonal (fun _ : V ↦ (0 : ℝ)) := by simp
  rw [h0, symmSpectrum_diagonal]; simp

@[simp]
theorem symmSpectrum_one [DecidableEq V] :
    symmSpectrum (1 : Matrix V V ℝ) = Multiset.replicate (Fintype.card V) 1 := by
  have h1 : (1 : Matrix V V ℝ) = diagonal (fun _ : V ↦ (1 : ℝ)) :=
    (diagonal_one : diagonal (fun _ : V ↦ (1 : ℝ)) = 1).symm
  rw [h1, symmSpectrum_diagonal]; simp

end SymmSpectrum

/-! ### 3. Eigenvalue Multiplicities and Rank-Nullity Relations -/

section EigenvalueMultiplicity

variable {V : Type*} [Fintype V]

/-- The algebraic multiplicity $\mathrm{mult}_A(\mu)$ of $\mu \in \mathbb{R}$ in
`symmSpectrum A`. -/
noncomputable def eigenvalueMultiplicity (A : Matrix V V ℝ) (μ : ℝ) : ℕ :=
  (symmSpectrum A).count μ

theorem eigenvalueMultiplicity_def (A : Matrix V V ℝ) (μ : ℝ) :
    eigenvalueMultiplicity A μ = (symmSpectrum A).count μ := by
  rfl

@[simp, grind =]
theorem eigenvalueMultiplicity_pos_iff {A : Matrix V V ℝ} {μ : ℝ} :
    0 < eigenvalueMultiplicity A μ ↔ μ ∈ symmSpectrum A :=
  Multiset.count_pos

@[simp, grind =]
theorem eigenvalueMultiplicity_eq_zero_iff {A : Matrix V V ℝ} {μ : ℝ} :
    eigenvalueMultiplicity A μ = 0 ↔ μ ∉ symmSpectrum A :=
  Multiset.count_eq_zero

@[simp]
theorem eigenvalueMultiplicity_submatrix_equiv {W : Type*} [Fintype W] (e : W ≃ V)
    (A : Matrix V V ℝ) (μ : ℝ) :
    eigenvalueMultiplicity (A.submatrix e e) μ = eigenvalueMultiplicity A μ := by
  simp [eigenvalueMultiplicity_def]

theorem eigenvalueMultiplicity_reindex {W : Type*} [Fintype W] (e : V ≃ W)
    (A : Matrix V V ℝ) (μ : ℝ) :
    eigenvalueMultiplicity (A.reindex e e) μ = eigenvalueMultiplicity A μ :=
  eigenvalueMultiplicity_submatrix_equiv e.symm A μ

@[simp]
theorem eigenvalueMultiplicity_fromBlocks_zero {W : Type*} [Fintype W]
    (A : Matrix V V ℝ) (B : Matrix W W ℝ) (μ : ℝ) :
    eigenvalueMultiplicity (Matrix.fromBlocks A 0 0 B) μ =
      eigenvalueMultiplicity A μ + eigenvalueMultiplicity B μ := by
  simp [eigenvalueMultiplicity_def]

theorem eigenvalueMultiplicity_neg {A : Matrix V V ℝ} (hA : A.IsSymm) (μ : ℝ) :
    eigenvalueMultiplicity (-A) μ = eigenvalueMultiplicity A (-μ) := by
  rw [eigenvalueMultiplicity_def, eigenvalueMultiplicity_def, symmSpectrum_neg hA]
  conv_lhs => rw [← neg_neg μ]
  exact Multiset.count_map_eq_count' Neg.neg (symmSpectrum A) neg_injective (-μ)

theorem eigenvalueMultiplicity_smul {A : Matrix V V ℝ} (hA : A.IsSymm) {c : ℝ}
    (hc : c ≠ 0) (μ : ℝ) :
    eigenvalueMultiplicity (c • A) (c * μ) = eigenvalueMultiplicity A μ := by
  rw [eigenvalueMultiplicity_def, eigenvalueMultiplicity_def, symmSpectrum_smul hA]
  exact Multiset.count_map_eq_count' (c * ·) (symmSpectrum A) (mul_right_injective₀ hc) μ

theorem eigenvalueMultiplicity_add_smul_one [DecidableEq V] {A : Matrix V V ℝ}
    (hA : A.IsSymm) (c μ : ℝ) :
    eigenvalueMultiplicity (A + c • (1 : Matrix V V ℝ)) (μ + c) = eigenvalueMultiplicity A μ := by
  rw [eigenvalueMultiplicity_def, eigenvalueMultiplicity_def, symmSpectrum_add_smul_one hA]
  exact Multiset.count_map_eq_count' (· + c) (symmSpectrum A) (add_left_injective c) μ

theorem eigenvalueMultiplicity_sub_smul_one [DecidableEq V] {A : Matrix V V ℝ}
    (hA : A.IsSymm) (c μ : ℝ) :
    eigenvalueMultiplicity (A - c • (1 : Matrix V V ℝ)) (μ - c) = eigenvalueMultiplicity A μ := by
  rw [eigenvalueMultiplicity_def, eigenvalueMultiplicity_def, symmSpectrum_sub_smul_one hA]
  exact Multiset.count_map_eq_count' (· - c) (symmSpectrum A) sub_left_injective μ

theorem rank_eq_countP_symmSpectrum_ne_zero {A : Matrix V V ℝ} (hA : A.IsSymm) :
    A.rank = (symmSpectrum A).countP (· ≠ 0) := by
  classical
  rw [(isHermitian_of_isSymm hA).rank_eq_card_non_zero_eigs, symmSpectrum_eq_map_eigenvalues hA,
    Fintype.card_subtype, Multiset.countP_map]
  rfl

theorem eigenvalueMultiplicity_zero {A : Matrix V V ℝ} (hA : A.IsSymm) :
    eigenvalueMultiplicity A 0 = Fintype.card V - A.rank := by
  rw [← card_symmSpectrum hA, rank_eq_countP_symmSpectrum_ne_zero hA, eigenvalueMultiplicity_def]
  have hsplit := Multiset.card_eq_countP_add_countP (p := (· ≠ (0 : ℝ))) (symmSpectrum A)
  have hzero : (symmSpectrum A).countP (fun x : ℝ ↦ ¬ x ≠ 0) = (symmSpectrum A).count 0 := by
    simp only [not_ne_iff, Multiset.count]; congr 1; ext x; exact eq_comm
  omega

theorem eigenvalueMultiplicity_eq_sub_rank [DecidableEq V] {A : Matrix V V ℝ}
    (hA : A.IsSymm) (μ : ℝ) :
    eigenvalueMultiplicity A μ = Fintype.card V - (A - μ • (1 : Matrix V V ℝ)).rank := by
  have hsub : (A - μ • (1 : Matrix V V ℝ)).IsSymm := hA.sub (isSymm_one.smul μ)
  calc eigenvalueMultiplicity A μ
      = eigenvalueMultiplicity (A - μ • (1 : Matrix V V ℝ)) (μ - μ) :=
          (eigenvalueMultiplicity_sub_smul_one hA μ μ).symm
    _ = eigenvalueMultiplicity (A - μ • (1 : Matrix V V ℝ)) 0 := by rw [sub_self]
    _ = Fintype.card V - (A - μ • (1 : Matrix V V ℝ)).rank := eigenvalueMultiplicity_zero hsub

theorem eigenvalueMultiplicity_le_card {A : Matrix V V ℝ} (hA : A.IsSymm) (μ : ℝ) :
    eigenvalueMultiplicity A μ ≤ Fintype.card V := by
  rw [eigenvalueMultiplicity_def, ← card_symmSpectrum hA]
  exact Multiset.count_le_card μ (symmSpectrum A)

end EigenvalueMultiplicity

/-! ### 4. Distinct Eigenvalues and Ordered Multiplicity Lists -/

section OrderedMultiplicityList

variable {V : Type*} [Fintype V]

/-- The number of distinct real characteristic roots $q(A)$ of a finite real square matrix `A`. -/
noncomputable def distinctEigenvalueCount (A : Matrix V V ℝ) : ℕ :=
  (symmSpectrum A).toFinset.card

theorem distinctEigenvalueCount_def (A : Matrix V V ℝ) :
    distinctEigenvalueCount A = (symmSpectrum A).toFinset.card := by
  rfl

@[simp]
theorem distinctEigenvalueCount_submatrix_equiv {W : Type*} [Fintype W] (e : W ≃ V)
    (A : Matrix V V ℝ) :
    distinctEigenvalueCount (A.submatrix e e) = distinctEigenvalueCount A := by
  simp [distinctEigenvalueCount_def]

theorem distinctEigenvalueCount_reindex {W : Type*} [Fintype W] (e : V ≃ W) (A : Matrix V V ℝ) :
    distinctEigenvalueCount (A.reindex e e) = distinctEigenvalueCount A :=
  distinctEigenvalueCount_submatrix_equiv e.symm A

theorem distinctEigenvalueCount_neg {A : Matrix V V ℝ} (hA : A.IsSymm) :
    distinctEigenvalueCount (-A) = distinctEigenvalueCount A := by
  rw [distinctEigenvalueCount_def, distinctEigenvalueCount_def, symmSpectrum_neg hA,
    Multiset.toFinset_map, Finset.card_image_of_injective _ neg_injective]

theorem distinctEigenvalueCount_smul {A : Matrix V V ℝ} (hA : A.IsSymm) {c : ℝ}
    (hc : c ≠ 0) : distinctEigenvalueCount (c • A) = distinctEigenvalueCount A := by
  rw [distinctEigenvalueCount_def, distinctEigenvalueCount_def, symmSpectrum_smul hA,
    Multiset.toFinset_map, Finset.card_image_of_injective _ (mul_right_injective₀ hc)]

theorem distinctEigenvalueCount_pos [Nonempty V] {A : Matrix V V ℝ} (hA : A.IsSymm) :
    0 < distinctEigenvalueCount A := by
  rw [distinctEigenvalueCount_def, Finset.card_pos, Multiset.toFinset_nonempty,
    ← Multiset.card_pos, card_symmSpectrum hA]
  exact Fintype.card_pos

theorem distinctEigenvalueCount_le_card {A : Matrix V V ℝ} (hA : A.IsSymm) :
    distinctEigenvalueCount A ≤ Fintype.card V := by
  rw [distinctEigenvalueCount_def, ← card_symmSpectrum hA]
  exact Multiset.toFinset_card_le _

/-- The strictly increasing list $\mu_1(A) < \dots < \mu_q(A)$ of distinct real characteristic
roots of `A`. -/
noncomputable def distinctEigenvalues (A : Matrix V V ℝ) : List ℝ :=
  (symmSpectrum A).toFinset.sort (· ≤ ·)

theorem distinctEigenvalues_def (A : Matrix V V ℝ) :
    distinctEigenvalues A = (symmSpectrum A).toFinset.sort (· ≤ ·) := by
  rfl

theorem pairwise_lt_distinctEigenvalues (A : Matrix V V ℝ) :
    (distinctEigenvalues A).Pairwise (· < ·) := by
  rw [distinctEigenvalues_def]
  exact (Finset.sortedLT_sort (symmSpectrum A).toFinset).pairwise

theorem nodup_distinctEigenvalues (A : Matrix V V ℝ) : (distinctEigenvalues A).Nodup := by
  rw [distinctEigenvalues_def]
  exact Finset.sort_nodup (symmSpectrum A).toFinset (· ≤ ·)

@[simp]
theorem length_distinctEigenvalues (A : Matrix V V ℝ) :
    (distinctEigenvalues A).length = distinctEigenvalueCount A := by
  rw [distinctEigenvalues_def, distinctEigenvalueCount_def]
  exact Finset.length_sort (· ≤ ·)

@[simp, grind =]
theorem mem_distinctEigenvalues_iff {A : Matrix V V ℝ} {μ : ℝ} :
    μ ∈ distinctEigenvalues A ↔ μ ∈ symmSpectrum A := by
  rw [distinctEigenvalues_def, Finset.mem_sort, Multiset.mem_toFinset]

@[simp]
theorem distinctEigenvalues_submatrix_equiv {W : Type*} [Fintype W] (e : W ≃ V)
    (A : Matrix V V ℝ) : distinctEigenvalues (A.submatrix e e) = distinctEigenvalues A := by
  simp [distinctEigenvalues_def]

theorem distinctEigenvalues_reindex {W : Type*} [Fintype W] (e : V ≃ W) (A : Matrix V V ℝ) :
    distinctEigenvalues (A.reindex e e) = distinctEigenvalues A :=
  distinctEigenvalues_submatrix_equiv e.symm A

theorem distinctEigenvalues_neg {A : Matrix V V ℝ} (hA : A.IsSymm) :
    distinctEigenvalues (-A) = (distinctEigenvalues A).reverse.map Neg.neg := by
  set l := (distinctEigenvalues A).reverse.map Neg.neg
  have hnodup : l.Nodup :=
    List.Nodup.map neg_injective (List.nodup_reverse.mpr (nodup_distinctEigenvalues A))
  have hfin : l.toFinset = (symmSpectrum (-A)).toFinset := by ext x; simp [l, symmSpectrum_neg hA]
  have hp : l.Pairwise (· ≤ ·) := by
    rw [List.pairwise_map, List.pairwise_reverse, distinctEigenvalues_def]
    exact (Finset.pairwise_sort (symmSpectrum A).toFinset (· ≤ ·)).imp fun h ↦ neg_le_neg h
  rw [distinctEigenvalues_def, ← hfin, (List.toFinset_sort (· ≤ ·) hnodup).mpr hp]

theorem distinctEigenvalues_smul_of_pos {A : Matrix V V ℝ} (hA : A.IsSymm) {c : ℝ}
    (hc : 0 < c) : distinctEigenvalues (c • A) = (distinctEigenvalues A).map (c * ·) := by
  set l := (distinctEigenvalues A).map (c * ·)
  have hnodup : l.Nodup :=
    List.Nodup.map (mul_right_injective₀ hc.ne') (nodup_distinctEigenvalues A)
  have hfin : l.toFinset = (symmSpectrum (c • A)).toFinset := by
    ext x; simp [l, symmSpectrum_smul hA]
  have hp : l.Pairwise (· ≤ ·) := by
    rw [List.pairwise_map, distinctEigenvalues_def]
    exact (Finset.pairwise_sort (symmSpectrum A).toFinset (· ≤ ·)).imp
      fun h ↦ mul_le_mul_of_nonneg_left h hc.le
  rw [distinctEigenvalues_def, ← hfin, (List.toFinset_sort (· ≤ ·) hnodup).mpr hp]

/-- The **ordered multiplicity list** $\mathbf{m}(A) = (m_1(A), \dots, m_q(A))$. -/
noncomputable def orderedMultiplicityList (A : Matrix V V ℝ) : List ℕ :=
  (distinctEigenvalues A).map (eigenvalueMultiplicity A)

theorem orderedMultiplicityList_def (A : Matrix V V ℝ) :
    orderedMultiplicityList A = (distinctEigenvalues A).map (eigenvalueMultiplicity A) := by
  rfl

@[simp]
theorem length_orderedMultiplicityList (A : Matrix V V ℝ) :
    (orderedMultiplicityList A).length = distinctEigenvalueCount A := by
  rw [orderedMultiplicityList_def, List.length_map, length_distinctEigenvalues]

theorem pos_of_mem_orderedMultiplicityList {A : Matrix V V ℝ} {k : ℕ}
    (hk : k ∈ orderedMultiplicityList A) : 0 < k := by
  rw [orderedMultiplicityList_def, List.mem_map] at hk
  obtain ⟨μ, hμ, rfl⟩ := hk
  exact eigenvalueMultiplicity_pos_iff.mpr (mem_distinctEigenvalues_iff.mp hμ)

@[simp]
theorem orderedMultiplicityList_submatrix_equiv {W : Type*} [Fintype W] (e : W ≃ V)
    (A : Matrix V V ℝ) :
    orderedMultiplicityList (A.submatrix e e) = orderedMultiplicityList A := by
  simp [orderedMultiplicityList_def]

theorem orderedMultiplicityList_reindex {W : Type*} [Fintype W] (e : V ≃ W) (A : Matrix V V ℝ) :
    orderedMultiplicityList (A.reindex e e) = orderedMultiplicityList A :=
  orderedMultiplicityList_submatrix_equiv e.symm A

theorem orderedMultiplicityList_neg {A : Matrix V V ℝ} (hA : A.IsSymm) :
    orderedMultiplicityList (-A) = (orderedMultiplicityList A).reverse := by
  rw [orderedMultiplicityList_def, distinctEigenvalues_neg hA, List.map_map]
  have hcomp : eigenvalueMultiplicity (-A) ∘ Neg.neg = eigenvalueMultiplicity A := by
    ext μ; simp [eigenvalueMultiplicity_neg hA]
  rw [hcomp, List.map_reverse, orderedMultiplicityList_def]

theorem orderedMultiplicityList_smul_of_pos {A : Matrix V V ℝ} (hA : A.IsSymm) {c : ℝ}
    (hc : 0 < c) : orderedMultiplicityList (c • A) = orderedMultiplicityList A := by
  rw [orderedMultiplicityList_def, distinctEigenvalues_smul_of_pos hA hc, List.map_map]
  have hcomp : eigenvalueMultiplicity (c • A) ∘ (c * ·) = eigenvalueMultiplicity A := by
    ext μ; exact eigenvalueMultiplicity_smul hA hc.ne' μ
  rw [hcomp, orderedMultiplicityList_def]

private lemma list_count_flatMap_replicate {α : Type*} [DecidableEq α] {l : List α}
    (hl : l.Nodup) (f : α → ℕ) (a : α) :
    (l.flatMap fun x ↦ List.replicate (f x) x).count a = if a ∈ l then f a else 0 := by
  induction l with
  | nil => simp
  | cons b bs ih =>
    obtain ⟨hb, hbs⟩ := List.nodup_cons.mp hl
    rw [List.flatMap_cons, List.count_append, ih hbs]
    by_cases hba : a = b
    · subst hba; simp [hb]
    · simp [hba, List.count_eq_zero.mpr fun hm ↦ hba (List.eq_of_mem_replicate hm)]

private lemma zip_map_left {α β : Type*} (l : List α) (f : α → β) :
    List.zip (l.map f) l = l.map fun x ↦ (f x, x) := by
  induction l with
  | nil => rfl
  | cons _ _ ih => simp [ih]

/-- Reconstruction of `symmSpectrum A` from `orderedMultiplicityList A` and
`distinctEigenvalues A`. -/
theorem symmSpectrum_eq_flatMap_orderedMultiplicityList (A : Matrix V V ℝ) :
    symmSpectrum A = Multiset.ofList (List.flatMap (fun p : ℕ × ℝ ↦ List.replicate p.1 p.2)
      (List.zip (orderedMultiplicityList A) (distinctEigenvalues A))) := by
  rw [orderedMultiplicityList_def, zip_map_left, List.flatMap_map]
  ext a
  change (symmSpectrum A).count a = Multiset.count a (Multiset.ofList
    ((distinctEigenvalues A).flatMap fun x ↦ List.replicate (eigenvalueMultiplicity A x) x))
  rw [Multiset.coe_count, list_count_flatMap_replicate (nodup_distinctEigenvalues A)]
  by_cases ha : a ∈ distinctEigenvalues A
  · simp [ha, eigenvalueMultiplicity_def]
  · simp [ha, Multiset.count_eq_zero.mpr (mt mem_distinctEigenvalues_iff.mpr ha)]

/-- Characterization of `distinctEigenvalues A` and `orderedMultiplicityList A` from an explicit
strictly increasing decomposition `symmSpectrum A = ∑ i : Fin q, Multiset.replicate (m i) (μ i)`. -/
theorem orderedMultiplicityList_eq_of_symmSpectrum_eq {A : Matrix V V ℝ} {q : ℕ}
    {μ : Fin q → ℝ} (hμ : StrictMono μ) {m : Fin q → ℕ} (hm : ∀ i, 0 < m i)
    (hspec : symmSpectrum A = ∑ i : Fin q, Multiset.replicate (m i) (μ i)) :
    distinctEigenvalues A = List.ofFn μ ∧ orderedMultiplicityList A = List.ofFn m := by
  have hnodup : (List.ofFn μ).Nodup := List.nodup_ofFn.mpr hμ.injective
  have htoFinset : (List.ofFn μ).toFinset = (symmSpectrum A).toFinset := by
    ext x
    simp only [List.mem_toFinset, List.mem_ofFn, Multiset.mem_toFinset, hspec,
      Multiset.mem_sum, Finset.mem_univ, true_and]
    exact ⟨fun ⟨i, hx⟩ ↦ hx ▸ ⟨i, Multiset.mem_replicate.mpr ⟨(hm i).ne', rfl⟩⟩,
      fun ⟨i, hx⟩ ↦ ⟨i, (Multiset.mem_replicate.mp hx).2.symm⟩⟩
  have hdist : distinctEigenvalues A = List.ofFn μ := by
    rw [distinctEigenvalues_def, ← htoFinset, (List.toFinset_sort (· ≤ ·) hnodup).mpr]
    exact List.pairwise_ofFn.mpr fun _ _ hij ↦ (hμ hij).le
  refine ⟨hdist, ?_⟩
  rw [orderedMultiplicityList_def, hdist, List.map_ofFn]
  congr 1; ext i
  simp only [Function.comp_apply, eigenvalueMultiplicity_def, hspec, Multiset.count_sum',
    Multiset.count_replicate, hμ.injective.eq_iff, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private lemma length_flatMap_replicate_zip :
    ∀ (m : List ℕ) (μ : List ℝ), μ.length = m.length →
      (List.flatMap (fun p : ℕ × ℝ ↦ List.replicate p.1 p.2) (List.zip m μ)).length = m.sum
  | [], [], _ => rfl
  | _ :: _, [], h => by simp at h
  | [], _ :: _, h => by simp at h
  | _ :: ms, _ :: xs, h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h
    simp [length_flatMap_replicate_zip ms xs h]

private lemma sum_flatMap_replicate_zip :
    ∀ (m : List ℕ) (μ : List ℝ),
      (List.flatMap (fun p : ℕ × ℝ ↦ List.replicate p.1 p.2) (List.zip m μ)).sum =
        (List.zipWith (fun (k : ℕ) (x : ℝ) ↦ (k : ℝ) * x) m μ).sum
  | [], _ => by simp
  | _ :: _, [] => by simp
  | _ :: ms, _ :: xs => by simp [sum_flatMap_replicate_zip ms xs]

theorem sum_orderedMultiplicityList {A : Matrix V V ℝ} (hA : A.IsSymm) :
    (orderedMultiplicityList A).sum = Fintype.card V := by
  have hlen : (distinctEigenvalues A).length = (orderedMultiplicityList A).length := by
    rw [length_distinctEigenvalues, length_orderedMultiplicityList]
  rw [← card_symmSpectrum hA, symmSpectrum_eq_flatMap_orderedMultiplicityList A]
  exact (length_flatMap_replicate_zip _ _ hlen).symm

theorem sum_orderedMultiplicityList_mul_distinctEigenvalues {A : Matrix V V ℝ} (hA : A.IsSymm) :
    (List.zipWith (fun (m : ℕ) (μ : ℝ) ↦ (m : ℝ) * μ)
      (orderedMultiplicityList A) (distinctEigenvalues A)).sum = A.trace := by
  rw [← sum_symmSpectrum hA, symmSpectrum_eq_flatMap_orderedMultiplicityList A]
  exact (sum_flatMap_replicate_zip _ _).symm

/-- **Trace constraint** in ordered-multiplicity form: $\sum_{i=1}^q m_i(A)\mu_i(A) = 0$. -/
theorem sum_orderedMultiplicityList_mul_distinctEigenvalues_eq_zero {A : Matrix V V ℝ}
    (hA : A.IsSymm) (hHollow : IsHollow A) :
    (List.zipWith (fun (m : ℕ) (μ : ℝ) ↦ (m : ℝ) * μ)
      (orderedMultiplicityList A) (distinctEigenvalues A)).sum = 0 := by
  rw [sum_orderedMultiplicityList_mul_distinctEigenvalues hA, hHollow.trace_eq_zero]

end OrderedMultiplicityList

end Papers.arxiv_2202_02633
