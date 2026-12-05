module

/-
Copyright (c) 2026 Google DeepMind. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Adrien Kassel, Thierry Lévy, "On the mean
projection theorem for determinantal point processes", arXiv:2203.04628v2
(https://arxiv.org/abs/2203.04628v2), DOI: https://doi.org/10.30757/ALEA.v20-17,
ALEA, Lat. Am. J. Probab. Math. Stat. 20, 497-504 (2023). Original paper copyright (c) 2022
Adrien Kassel, Thierry Lévy, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Orthonormal
public import Mathlib.Data.Finset.Sort
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Cramer's Identity for Minors and Gram-Replacement Block Determinants

Algebraic and block-determinant identities for rectangular row/column submatrices and column
replacement in square matrices:

1. **Row submatrices and column replacement**: for an $n \times m$ matrix $A$, an $n \times n$
   matrix $M$, an $n \times m$ matrix $F$, and an index injection $I : \mathrm{Fin}\, m
   \hookrightarrow \mathrm{Fin}\, n$ (or an $m$-element subset $S \subseteq \mathrm{Fin}\, n$),
   `rowSubmatrix A I` extracts the $m \times m$ submatrix $A^I$ and `replaceCols M I F` replaces
   the columns indexed by $I$ in $M$ with the columns of $F$, forming $M_{[I \leftarrow F]}$.
2. **Cramer's identity for minors**: the product identity
   $M \cdot I_{[I \leftarrow A]} = M_{[I \leftarrow MA]}$, the block lower-triangular identity
   $\det(I_{[I \leftarrow A]}) = \det(A^I)$, the ring-level minor identity
   $\det(M)\det(A^I) = \det(M_{[I \leftarrow F]})$ whenever $MA = F$, and its unit and field
   forms $\det(A^I) = (\det M)^{-1}\det(M_{[I \leftarrow F]})$, together with transpose and
   conjugate-transpose variants.
3. **Gram-replacement determinant identities**: the block-triangular determinant for replacing
   columns of the identity matrix by an inner-product matrix $G$, and the Schur-complement
   determinant formula for the Gram matrix of an orthonormal family in which the vectors
   indexed by $I$ are replaced by $f_1, \dots, f_m$.

## Main declarations

- `rowSubmatrix`, `finsetRowSubmatrix`, `replaceCols`, `finsetReplaceCols`, `colSubmatrix`,
  `replaceRows`.
- `mul_replaceCols_one`, `det_replaceCols_one`, `det_mul_rowSubmatrix_eq_det_replaceCols`,
  `cramer_minor_det_units`, `cramer_minor_det`, `finset_cramer_minor_det`,
  `cramer_minor_det_row`, `cramer_minor_det_mul_normSq`,
  `star_cramer_minor_det_conjTranspose`.
- `det_gram_replaceCols_one`, `finset_det_gram_replaceCols_one`,
  `det_gramReplace_eq_det_schurComplement`, `finset_det_gramReplace_eq_det_schurComplement`,
  `replaceVectorFamily`, `det_inner_gramReplace_eq_det_schurComplement`.

## Source correspondence

- `mean-projection-fevrier-2023.tex` (`arXiv:2203.04628v2`):
  - Proposition 2.3: `rowSubmatrix`, `finsetRowSubmatrix`, `replaceCols`,
    `finsetReplaceCols`, `mul_replaceCols_one`, `det_replaceCols_one`,
    `det_mul_rowSubmatrix_eq_det_replaceCols`, `cramer_minor_det_units`, `cramer_minor_det`,
    `finset_cramer_minor_det`.
  - Section 2 proof of the first moment (Equation (9)): `cramer_minor_det_mul_normSq`,
    `det_gram_replaceCols_one`, `finset_det_gram_replaceCols_one`.
  - Section 2 proof of the second moment (Equation (11)):
    `det_gramReplace_eq_det_schurComplement`, `finset_det_gramReplace_eq_det_schurComplement`,
    `replaceVectorFamily`, `det_inner_gramReplace_eq_det_schurComplement`.
-/

@[expose] public section

namespace Papers.arxiv_2203_04628

open scoped InnerProductSpace Matrix

/-! ### Section 1: Row Submatrices and Column Replacement -/

/-- The $m \times m$ row submatrix $A^I$ obtained by selecting the rows of an $n \times m$ matrix
$A$ indexed by an injection $I : \mathrm{Fin}\, m \hookrightarrow \mathrm{Fin}\, n$. -/
def rowSubmatrix {n m : ℕ} {R : Type*}
    (A : Matrix (Fin n) (Fin m) R) (I : Fin m ↪ Fin n) : Matrix (Fin m) (Fin m) R :=
  A.submatrix I id

theorem rowSubmatrix_def {n m : ℕ} {R : Type*}
    (A : Matrix (Fin n) (Fin m) R) (I : Fin m ↪ Fin n) :
    rowSubmatrix A I = A.submatrix I id := rfl

@[simp]
theorem rowSubmatrix_apply {n m : ℕ} {R : Type*}
    (A : Matrix (Fin n) (Fin m) R) (I : Fin m ↪ Fin n) (i j : Fin m) :
    rowSubmatrix A I i j = A (I i) j := rfl

/-- Selecting rows indexed by $I$ commutes with right multiplication by a matrix. -/
theorem rowSubmatrix_mul {n m p : ℕ} {R : Type*} [Semiring R]
    (M : Matrix (Fin n) (Fin m) R) (A : Matrix (Fin m) (Fin p) R) (I : Fin p ↪ Fin n) :
    rowSubmatrix (M * A) I = M.submatrix I id * A := by
  ext i j
  simp [rowSubmatrix, Matrix.mul_apply]

/-- The $m \times m$ row submatrix $A^S$ obtained by selecting the rows of $A$ belonging to an
$m$-element subset $S \subseteq \mathrm{Fin}\, n$ in increasing order. -/
def finsetRowSubmatrix {n m : ℕ} {R : Type*}
    (A : Matrix (Fin n) (Fin m) R) (S : Finset (Fin n)) (hS : S.card = m) :
    Matrix (Fin m) (Fin m) R :=
  rowSubmatrix A (S.orderEmbOfFin hS).toEmbedding

theorem finsetRowSubmatrix_def {n m : ℕ} {R : Type*}
    (A : Matrix (Fin n) (Fin m) R) (S : Finset (Fin n)) (hS : S.card = m) :
    finsetRowSubmatrix A S hS = rowSubmatrix A (S.orderEmbOfFin hS).toEmbedding := rfl

@[simp]
theorem finsetRowSubmatrix_apply {n m : ℕ} {R : Type*}
    (A : Matrix (Fin n) (Fin m) R) (S : Finset (Fin n)) (hS : S.card = m) (i j : Fin m) :
    finsetRowSubmatrix A S hS i j = A (S.orderEmbOfFin hS i) j := rfl

/-- The $n \times n$ matrix $M_{[I \leftarrow F]}$ obtained from $M$ by replacing the columns
indexed by $I : \mathrm{Fin}\, m \hookrightarrow \mathrm{Fin}\, n$ with the corresponding columns
of $F : \mathrm{Matrix}\, (\mathrm{Fin}\, n)\, (\mathrm{Fin}\, m)\, R$. -/
noncomputable def replaceCols {n m : ℕ} {R : Type*}
    (M : Matrix (Fin n) (Fin n) R) (I : Fin m ↪ Fin n) (F : Matrix (Fin n) (Fin m) R) :
    Matrix (Fin n) (Fin n) R := by
  classical
  exact Matrix.of fun i j ↦ if h : j ∈ Set.range I then F i (Classical.choose h) else M i j

theorem replaceCols_def {n m : ℕ} {R : Type*}
    (M : Matrix (Fin n) (Fin n) R) (I : Fin m ↪ Fin n)
    (F : Matrix (Fin n) (Fin m) R) (i j : Fin n) :
    replaceCols M I F i j =
      if h : j ∈ Set.range I then F i (Classical.choose h) else M i j := by
  classical
  by_cases h : j ∈ Set.range I
  · simp only [replaceCols, Matrix.of_apply, h, ↓reduceDIte]
  · simp only [replaceCols, Matrix.of_apply, h, ↓reduceDIte]

@[simp]
theorem replaceCols_apply_range {n m : ℕ} {R : Type*}
    (M : Matrix (Fin n) (Fin n) R) (I : Fin m ↪ Fin n) (F : Matrix (Fin n) (Fin m) R)
    (i : Fin n) (k : Fin m) :
    replaceCols M I F i (I k) = F i k := by
  rw [replaceCols_def]
  have hk : I k ∈ Set.range I := ⟨k, rfl⟩
  simp only [hk, ↓reduceDIte]
  exact congrArg (F i) (I.injective (Classical.choose_spec hk))

@[simp]
theorem replaceCols_apply_not_mem_range {n m : ℕ} {R : Type*}
    (M : Matrix (Fin n) (Fin n) R) (I : Fin m ↪ Fin n) (F : Matrix (Fin n) (Fin m) R)
    (i j : Fin n) (hj : j ∉ Set.range I) :
    replaceCols M I F i j = M i j := by
  rw [replaceCols_def]
  simp only [hj, ↓reduceDIte]

/-- Evaluation of `replaceCols M I F` at a column index `j = I k`. -/
theorem replaceCols_apply_of_eq {n m : ℕ} {R : Type*}
    (M : Matrix (Fin n) (Fin n) R) (I : Fin m ↪ Fin n) (F : Matrix (Fin n) (Fin m) R)
    (i j : Fin n) (k : Fin m) (hj : j = I k) :
    replaceCols M I F i j = F i k := by
  subst hj
  exact replaceCols_apply_range M I F i k

/-- Replacing the columns of $M$ indexed by $I$ with the columns of $M$ itself leaves $M$
unchanged. -/
theorem replaceCols_self {n m : ℕ} {R : Type*}
    (M : Matrix (Fin n) (Fin n) R) (I : Fin m ↪ Fin n) :
    replaceCols M I (M.submatrix id I) = M := by
  ext i j
  by_cases hj : j ∈ Set.range I
  · rcases hj with ⟨k, rfl⟩
    simp
  · simp [hj]

/-- The $n \times n$ matrix $M_{[S \leftarrow F]}$ obtained from $M$ by replacing the columns in an
$m$-element subset $S \subseteq \mathrm{Fin}\, n$ (ordered increasingly) by the columns of $F$. -/
noncomputable def finsetReplaceCols {n m : ℕ} {R : Type*}
    (M : Matrix (Fin n) (Fin n) R) (S : Finset (Fin n)) (hS : S.card = m)
    (F : Matrix (Fin n) (Fin m) R) : Matrix (Fin n) (Fin n) R :=
  replaceCols M (S.orderEmbOfFin hS).toEmbedding F

theorem finsetReplaceCols_def {n m : ℕ} {R : Type*}
    (M : Matrix (Fin n) (Fin n) R) (S : Finset (Fin n)) (hS : S.card = m)
    (F : Matrix (Fin n) (Fin m) R) :
    finsetReplaceCols M S hS F = replaceCols M (S.orderEmbOfFin hS).toEmbedding F := rfl

@[simp]
theorem finsetReplaceCols_apply_orderEmbOfFin {n m : ℕ} {R : Type*}
    (M : Matrix (Fin n) (Fin n) R) (S : Finset (Fin n)) (hS : S.card = m)
    (F : Matrix (Fin n) (Fin m) R) (i : Fin n) (k : Fin m) :
    finsetReplaceCols M S hS F i (S.orderEmbOfFin hS k) = F i k :=
  replaceCols_apply_range M (S.orderEmbOfFin hS).toEmbedding F i k

@[simp]
theorem finsetReplaceCols_apply_not_mem {n m : ℕ} {R : Type*}
    (M : Matrix (Fin n) (Fin n) R) (S : Finset (Fin n)) (hS : S.card = m)
    (F : Matrix (Fin n) (Fin m) R) (i j : Fin n) (hj : j ∉ S) :
    finsetReplaceCols M S hS F i j = M i j := by
  apply replaceCols_apply_not_mem_range
  simpa [Finset.range_orderEmbOfFin] using hj

/-! ### Section 2: Cramer's Identity for Minors -/

private noncomputable def rangeComplEquiv {n m : ℕ} (I : Fin m ↪ Fin n) :
    Fin m ⊕ {j : Fin n // j ∉ Set.range I} ≃ Fin n := by
  classical
  exact
    { toFun := Sum.elim I Subtype.val
      invFun := fun x ↦
        if h : x ∈ Set.range I then Sum.inl (Classical.choose h) else Sum.inr ⟨x, h⟩
      left_inv := by
        rintro (k | ⟨j, hj⟩)
        · have hk : I k ∈ Set.range I := ⟨k, rfl⟩
          simp only [Sum.elim_inl, hk, ↓reduceDIte, Sum.inl.injEq]
          exact I.injective (Classical.choose_spec hk)
        · simp [hj]
      right_inv := by
        intro x
        by_cases hx : x ∈ Set.range I
        · simp [hx, Classical.choose_spec hx]
        · simp [hx] }

private theorem rangeComplEquiv_inl {n m : ℕ} (I : Fin m ↪ Fin n) (k : Fin m) :
    rangeComplEquiv I (Sum.inl k) = I k := rfl

private theorem rangeComplEquiv_inr {n m : ℕ} (I : Fin m ↪ Fin n)
    (j : {j : Fin n // j ∉ Set.range I}) :
    rangeComplEquiv I (Sum.inr j) = j.1 := rfl

/-- Multiplying $M$ on the right by $1_{[I \leftarrow A]}$ yields $M_{[I \leftarrow MA]}$. -/
theorem mul_replaceCols_one {n m : ℕ} {R : Type*} [Semiring R]
    (M : Matrix (Fin n) (Fin n) R) (I : Fin m ↪ Fin n) (A : Matrix (Fin n) (Fin m) R) :
    M * replaceCols (1 : Matrix (Fin n) (Fin n) R) I A = replaceCols M I (M * A) := by
  ext i j
  by_cases hj : j ∈ Set.range I
  · rcases hj with ⟨k, rfl⟩
    simp [Matrix.mul_apply]
  · simp [hj, Matrix.mul_apply, Matrix.one_apply]

/-- Replacing columns indexed by $I$ in the $n \times n$ identity matrix by $A$ produces a matrix
whose determinant equals the minor $\det(A^I)$, via block lower-triangular reindexing. -/
theorem det_replaceCols_one {n m : ℕ} {R : Type*} [CommRing R]
    (I : Fin m ↪ Fin n) (A : Matrix (Fin n) (Fin m) R) :
    (replaceCols (1 : Matrix (Fin n) (Fin n) R) I A).det = (rowSubmatrix A I).det := by
  let e := rangeComplEquiv I
  let C : Matrix {j : Fin n // j ∉ Set.range I} (Fin m) R := Matrix.of fun i l ↦ A i.1 l
  have hblock :
      (replaceCols (1 : Matrix (Fin n) (Fin n) R) I A).submatrix e e =
        Matrix.fromBlocks (rowSubmatrix A I) 0 C 1 := by
    ext (k | ⟨i, hi⟩) (l | ⟨j, hj⟩)
    · simp [e, rangeComplEquiv_inl]
    · have hne : I k ≠ j := fun h ↦ hj ⟨k, h⟩
      simp [e, rangeComplEquiv_inl, rangeComplEquiv_inr, hj, hne]
    · simp [e, rangeComplEquiv_inl, rangeComplEquiv_inr, C]
    · simp [e, rangeComplEquiv_inr, hj, Matrix.one_apply, Subtype.mk.injEq]
  calc
    (replaceCols (1 : Matrix (Fin n) (Fin n) R) I A).det
        = ((replaceCols (1 : Matrix (Fin n) (Fin n) R) I A).submatrix e e).det :=
          (Matrix.det_submatrix_equiv_self e _).symm
    _ = (Matrix.fromBlocks (rowSubmatrix A I) 0 C 1).det := by rw [hblock]
    _ = (rowSubmatrix A I).det * (1 : Matrix {j : Fin n // j ∉ Set.range I} _ R).det :=
          Matrix.det_fromBlocks_zero₁₂ _ _ _
    _ = (rowSubmatrix A I).det := by simp

/-- Ring-theoretic Cramer identity for minors:
$\det(M)\det(A^I) = \det(M_{[I \leftarrow MA]})$. -/
theorem det_mul_rowSubmatrix_eq_det_replaceCols_mul {n m : ℕ} {R : Type*} [CommRing R]
    (M : Matrix (Fin n) (Fin n) R) (I : Fin m ↪ Fin n) (A : Matrix (Fin n) (Fin m) R) :
    M.det * (rowSubmatrix A I).det = (replaceCols M I (M * A)).det := by
  calc
    M.det * (rowSubmatrix A I).det
        = M.det * (replaceCols (1 : Matrix (Fin n) (Fin n) R) I A).det := by
          rw [det_replaceCols_one]
    _ = (M * replaceCols (1 : Matrix (Fin n) (Fin n) R) I A).det := (Matrix.det_mul M _).symm
    _ = (replaceCols M I (M * A)).det := by rw [mul_replaceCols_one]

/-- Ring-theoretic Cramer identity for minors of a linear system $MA = F$:
$\det(M)\det(A^I) = \det(M_{[I \leftarrow F]})$. -/
theorem det_mul_rowSubmatrix_eq_det_replaceCols {n m : ℕ} {R : Type*} [CommRing R]
    (M : Matrix (Fin n) (Fin n) R) (I : Fin m ↪ Fin n)
    (A F : Matrix (Fin n) (Fin m) R) (hMA : M * A = F) :
    M.det * (rowSubmatrix A I).det = (replaceCols M I F).det := by
  rw [← hMA]
  exact det_mul_rowSubmatrix_eq_det_replaceCols_mul M I A

/-- Cramer's identity for minors over a commutative ring when $\det(M)$ is a unit $u$:
$\det(A^I) = u^{-1}\det(M_{[I \leftarrow F]})$ whenever $MA = F$. -/
theorem cramer_minor_det_units {n m : ℕ} {R : Type*} [CommRing R]
    (M : Matrix (Fin n) (Fin n) R) (I : Fin m ↪ Fin n)
    (A F : Matrix (Fin n) (Fin m) R) (hMA : M * A = F) (u : Rˣ) (hu : (u : R) = M.det) :
    (rowSubmatrix A I).det = (u⁻¹ : Rˣ) * (replaceCols M I F).det := by
  have h := det_mul_rowSubmatrix_eq_det_replaceCols M I A F hMA
  rw [← hu] at h
  have hmul := congrArg (fun x : R ↦ (u⁻¹ : Rˣ) * x) h
  simpa [Units.inv_mul_cancel_left] using hmul

/-- Cramer's identity for minors over a field: for an invertible $n \times n$ matrix $M$ and
$MA = F$, $\det(A^I) = (\det M)^{-1}\det(M_{[I \leftarrow F]})$. -/
theorem cramer_minor_det {n m : ℕ} {K : Type*} [Field K]
    (M : Matrix (Fin n) (Fin n) K) (hM : M.det ≠ 0) (I : Fin m ↪ Fin n)
    (A F : Matrix (Fin n) (Fin m) K) (hMA : M * A = F) :
    (rowSubmatrix A I).det = M.det⁻¹ * (replaceCols M I F).det := by
  have h := det_mul_rowSubmatrix_eq_det_replaceCols M I A F hMA
  have hmul := congrArg (fun x : K ↦ M.det⁻¹ * x) h
  simpa [inv_mul_cancel_left₀ hM] using hmul

/-- Ring-theoretic Cramer identity for minors indexed by an $m$-element subset $S$. -/
theorem finset_det_mul_rowSubmatrix_eq_det_replaceCols {n m : ℕ} {R : Type*} [CommRing R]
    (M : Matrix (Fin n) (Fin n) R) (S : Finset (Fin n)) (hS : S.card = m)
    (A F : Matrix (Fin n) (Fin m) R) (hMA : M * A = F) :
    M.det * (finsetRowSubmatrix A S hS).det = (finsetReplaceCols M S hS F).det :=
  det_mul_rowSubmatrix_eq_det_replaceCols M (S.orderEmbOfFin hS).toEmbedding A F hMA

/-- Cramer's identity for minors indexed by an $m$-element subset $S$ when $\det(M)$ is a unit. -/
theorem finset_cramer_minor_det_units {n m : ℕ} {R : Type*} [CommRing R]
    (M : Matrix (Fin n) (Fin n) R) (S : Finset (Fin n)) (hS : S.card = m)
    (A F : Matrix (Fin n) (Fin m) R) (hMA : M * A = F) (u : Rˣ) (hu : (u : R) = M.det) :
    (finsetRowSubmatrix A S hS).det = (u⁻¹ : Rˣ) * (finsetReplaceCols M S hS F).det :=
  cramer_minor_det_units M (S.orderEmbOfFin hS).toEmbedding A F hMA u hu

/-- Cramer's identity for minors indexed by an $m$-element subset $S$ over a field. -/
theorem finset_cramer_minor_det {n m : ℕ} {K : Type*} [Field K]
    (M : Matrix (Fin n) (Fin n) K) (hM : M.det ≠ 0) (S : Finset (Fin n)) (hS : S.card = m)
    (A F : Matrix (Fin n) (Fin m) K) (hMA : M * A = F) :
    (finsetRowSubmatrix A S hS).det = M.det⁻¹ * (finsetReplaceCols M S hS F).det :=
  cramer_minor_det M hM (S.orderEmbOfFin hS).toEmbedding A F hMA

/-! ### Section 3: Row Replacement and Conjugate-Transpose Variants -/

/-- The $m \times m$ column submatrix $A_I$ obtained by selecting the columns of an $m \times n$
matrix $A$ indexed by $I : \mathrm{Fin}\, m \hookrightarrow \mathrm{Fin}\, n$. -/
def colSubmatrix {n m : ℕ} {R : Type*}
    (A : Matrix (Fin m) (Fin n) R) (I : Fin m ↪ Fin n) : Matrix (Fin m) (Fin m) R :=
  A.submatrix id I

theorem colSubmatrix_def {n m : ℕ} {R : Type*}
    (A : Matrix (Fin m) (Fin n) R) (I : Fin m ↪ Fin n) :
    colSubmatrix A I = A.submatrix id I := rfl

@[simp]
theorem colSubmatrix_apply {n m : ℕ} {R : Type*}
    (A : Matrix (Fin m) (Fin n) R) (I : Fin m ↪ Fin n) (i j : Fin m) :
    colSubmatrix A I i j = A i (I j) := rfl

/-- Transposing a column submatrix produces the corresponding row submatrix of $A^{\mathsf{T}}$. -/
theorem colSubmatrix_transpose {n m : ℕ} {R : Type*}
    (A : Matrix (Fin m) (Fin n) R) (I : Fin m ↪ Fin n) :
    (colSubmatrix A I)ᵀ = rowSubmatrix Aᵀ I := rfl

/-- The $n \times n$ matrix obtained from $M$ by replacing the rows indexed by $I$ with the rows
of $F : \mathrm{Matrix}\, (\mathrm{Fin}\, m)\, (\mathrm{Fin}\, n)\, R$. -/
noncomputable def replaceRows {n m : ℕ} {R : Type*}
    (M : Matrix (Fin n) (Fin n) R) (I : Fin m ↪ Fin n) (F : Matrix (Fin m) (Fin n) R) :
    Matrix (Fin n) (Fin n) R :=
  (replaceCols Mᵀ I Fᵀ)ᵀ

theorem replaceRows_def {n m : ℕ} {R : Type*}
    (M : Matrix (Fin n) (Fin n) R) (I : Fin m ↪ Fin n) (F : Matrix (Fin m) (Fin n) R) :
    replaceRows M I F = (replaceCols Mᵀ I Fᵀ)ᵀ := rfl

@[simp]
theorem replaceRows_apply_range {n m : ℕ} {R : Type*}
    (M : Matrix (Fin n) (Fin n) R) (I : Fin m ↪ Fin n) (F : Matrix (Fin m) (Fin n) R)
    (k : Fin m) (j : Fin n) :
    replaceRows M I F (I k) j = F k j :=
  replaceCols_apply_range Mᵀ I Fᵀ j k

@[simp]
theorem replaceRows_apply_not_mem_range {n m : ℕ} {R : Type*}
    (M : Matrix (Fin n) (Fin n) R) (I : Fin m ↪ Fin n) (F : Matrix (Fin m) (Fin n) R)
    (i j : Fin n) (hi : i ∉ Set.range I) :
    replaceRows M I F i j = M i j :=
  replaceCols_apply_not_mem_range Mᵀ I Fᵀ j i hi

/-- Transposing row replacement yields column replacement on transposed matrices. -/
theorem replaceRows_transpose {n m : ℕ} {R : Type*}
    (M : Matrix (Fin n) (Fin n) R) (I : Fin m ↪ Fin n) (F : Matrix (Fin m) (Fin n) R) :
    (replaceRows M I F)ᵀ = replaceCols Mᵀ I Fᵀ := rfl

/-- Transpose Cramer identity for column minors of $A \cdot M$:
$\det(A_I)\det(M) = \det(M^{\mathrm{row}}_{[I \leftarrow AM]})$. -/
theorem det_colSubmatrix_mul_eq_det_replaceRows_mul {n m : ℕ} {R : Type*} [CommRing R]
    (M : Matrix (Fin n) (Fin n) R) (I : Fin m ↪ Fin n) (A : Matrix (Fin m) (Fin n) R) :
    (colSubmatrix A I).det * M.det = (replaceRows M I (A * M)).det := by
  calc
    (colSubmatrix A I).det * M.det
        = Mᵀ.det * (rowSubmatrix Aᵀ I).det := by
          rw [mul_comm, Matrix.det_transpose, ← colSubmatrix_transpose, Matrix.det_transpose]
    _ = (replaceCols Mᵀ I (Mᵀ * Aᵀ)).det := det_mul_rowSubmatrix_eq_det_replaceCols_mul Mᵀ I Aᵀ
    _ = (replaceCols Mᵀ I (A * M)ᵀ).det := by rw [← Matrix.transpose_mul]
    _ = (replaceRows M I (A * M)).det := by rw [replaceRows_def, Matrix.det_transpose]

/-- Transpose Cramer identity for column minors of a right-hand linear system $AM = F$. -/
theorem cramer_minor_det_row {n m : ℕ} {K : Type*} [Field K]
    (M : Matrix (Fin n) (Fin n) K) (hM : M.det ≠ 0) (I : Fin m ↪ Fin n)
    (A F : Matrix (Fin m) (Fin n) K) (hAM : A * M = F) :
    (colSubmatrix A I).det = (replaceRows M I F).det * M.det⁻¹ := by
  have h := det_colSubmatrix_mul_eq_det_replaceRows_mul M I A
  rw [hAM] at h
  have hmul := congrArg (fun x : K ↦ x * M.det⁻¹) h
  simpa [mul_inv_cancel_right₀ hM] using hmul

/-- Multiplying $\det(A^I)$ by $|\det M|^2 = \det(M)\overline{\det(M)}$ cancels $(\det M)^{-1}$
when $MA = F$. -/
theorem cramer_minor_det_mul_normSq {n m : ℕ} {K : Type*} [Field K] [StarRing K]
    (M : Matrix (Fin n) (Fin n) K) (hM : M.det ≠ 0) (I : Fin m ↪ Fin n)
    (A F : Matrix (Fin n) (Fin m) K) (hMA : M * A = F) :
    (rowSubmatrix A I).det * (M.det * star M.det) = (replaceCols M I F).det * star M.det := by
  calc
    (rowSubmatrix A I).det * (M.det * star M.det)
        = (M.det⁻¹ * (replaceCols M I F).det) * (M.det * star M.det) := by
          rw [cramer_minor_det M hM I A F hMA]
    _ = (M.det⁻¹ * M.det) * ((replaceCols M I F).det * star M.det) := by ring
    _ = (replaceCols M I F).det * star M.det := by rw [inv_mul_cancel₀ hM, one_mul]

/-- Conjugate-transpose Cramer identity for minors of $MA = F$:
$\overline{\det(A^I)} =
(\overline{\det M})^{-1}\det(M^{\mathsf{H}}_{[I \leftarrow F^{\mathsf{H}}]})$. -/
theorem star_cramer_minor_det_conjTranspose {n m : ℕ} {K : Type*} [Field K] [StarRing K]
    (M : Matrix (Fin n) (Fin n) K) (hM : M.det ≠ 0) (I : Fin m ↪ Fin n)
    (A F : Matrix (Fin n) (Fin m) K) (hMA : M * A = F) :
    star (rowSubmatrix A I).det = (star M.det)⁻¹ * (replaceRows Mᴴ I Fᴴ).det := by
  have hconj : (replaceRows Mᴴ I Fᴴ)ᴴ = replaceCols M I F := by
    ext i j
    by_cases hj : j ∈ Set.range I
    · rcases hj with ⟨k, rfl⟩
      simp [Matrix.conjTranspose_apply]
    · simp [hj, Matrix.conjTranspose_apply]
  calc
    star (rowSubmatrix A I).det = star (M.det⁻¹ * (replaceCols M I F).det) := by
          rw [cramer_minor_det M hM I A F hMA]
    _ = (star M.det)⁻¹ * star (replaceCols M I F).det := by rw [star_mul, star_inv₀, mul_comm]
    _ = (star M.det)⁻¹ * (replaceCols M I F)ᴴ.det := by rw [Matrix.det_conjTranspose]
    _ = (star M.det)⁻¹ * (replaceRows Mᴴ I Fᴴ).det := by
          rw [← hconj]
          simp

/-! ### Section 4: Gram-Replacement Block Determinants -/

/-- Determinant of the $n \times n$ matrix obtained by replacing the columns of the identity
matrix indexed by $I$ with the columns of $G$, written in explicit entrywise `Classical.choose`
form: it equals the minor $\det(G^I)$. -/
theorem det_gram_replaceCols_one {n m : ℕ} {R : Type*} [CommRing R]
    (I : Fin m ↪ Fin n) (G : Matrix (Fin n) (Fin m) R) :
    (Matrix.of fun a b : Fin n ↦
      if h : b ∈ Set.range I then G a (Classical.choose h)
      else if a = b then (1 : R) else 0).det = (rowSubmatrix G I).det := by
  have hmat :
      (Matrix.of fun a b : Fin n ↦
        if h : b ∈ Set.range I then G a (Classical.choose h)
        else if a = b then (1 : R) else 0) =
      replaceCols (1 : Matrix (Fin n) (Fin n) R) I G := by
    ext a b
    by_cases hb : b ∈ Set.range I
    · rcases hb with ⟨k, rfl⟩
      have hk : I k ∈ Set.range I := ⟨k, rfl⟩
      simp only [Matrix.of_apply, hk, ↓reduceDIte, replaceCols_apply_range]
      exact congrArg (G a) (I.injective (Classical.choose_spec hk))
    · simp only [Matrix.of_apply, hb, ↓reduceDIte]
      rw [replaceCols_apply_not_mem_range _ _ _ _ _ hb, Matrix.one_apply]
  rw [hmat, det_replaceCols_one]

/-- Subset form of `det_gram_replaceCols_one` for an $m$-element subset
$S \subseteq \mathrm{Fin}\, n$. -/
theorem finset_det_gram_replaceCols_one {n m : ℕ} {R : Type*} [CommRing R]
    (S : Finset (Fin n)) (hS : S.card = m) (G : Matrix (Fin n) (Fin m) R) :
    (Matrix.of fun a b : Fin n ↦
      if h : b ∈ S then
        G a (Classical.choose (show b ∈ Set.range (S.orderEmbOfFin hS) by
          simpa [Finset.range_orderEmbOfFin] using h))
      else if a = b then (1 : R) else 0).det = (finsetRowSubmatrix G S hS).det := by
  have hmat :
      (Matrix.of fun a b : Fin n ↦
        if h : b ∈ S then
          G a (Classical.choose (show b ∈ Set.range (S.orderEmbOfFin hS) by
            simpa [Finset.range_orderEmbOfFin] using h))
        else if a = b then (1 : R) else 0) =
      Matrix.of fun a b : Fin n ↦
        if h : b ∈ Set.range (S.orderEmbOfFin hS).toEmbedding then G a (Classical.choose h)
        else if a = b then (1 : R) else 0 := by
    ext a b
    by_cases hb : b ∈ S
    · have hb' : b ∈ Set.range (S.orderEmbOfFin hS).toEmbedding := by
        simpa [Finset.range_orderEmbOfFin] using hb
      simp only [Matrix.of_apply, hb, ↓reduceDIte, hb']
    · have hb' : b ∉ Set.range (S.orderEmbOfFin hS).toEmbedding := by
        simpa [Finset.range_orderEmbOfFin] using hb
      simp only [Matrix.of_apply, hb, ↓reduceDIte, hb']
  rw [hmat]
  exact det_gram_replaceCols_one (S.orderEmbOfFin hS).toEmbedding G

/-- Schur-complement determinant formula for an $n \times n$ replaced Gram matrix `ΨGram` whose
diagonal block on $(\mathrm{range}\, I)^c$ is the identity matrix:
$$\det(\Psi) = \det(\mathrm{innerFF} - \mathrm{innerFPhi}_{I^c}\,\mathrm{innerPhiF}_{I^c}).$$ -/
theorem det_gramReplace_eq_det_schurComplement {n m : ℕ} {R : Type*} [CommRing R]
    (I : Fin m ↪ Fin n) (ΨGram : Matrix (Fin n) (Fin n) R)
    (innerFF : Matrix (Fin m) (Fin m) R) (innerFPhi : Matrix (Fin m) (Fin n) R)
    (innerPhiF : Matrix (Fin n) (Fin m) R)
    (hII : ∀ k l : Fin m, ΨGram (I k) (I l) = innerFF k l)
    (hIc : ∀ (k : Fin m) (b : Fin n), b ∉ Set.range I → ΨGram (I k) b = innerFPhi k b)
    (hcI : ∀ (a : Fin n) (l : Fin m), a ∉ Set.range I → ΨGram a (I l) = innerPhiF a l)
    (hcc : ∀ a b : Fin n, a ∉ Set.range I → b ∉ Set.range I →
      ΨGram a b = if a = b then (1 : R) else 0) :
    ΨGram.det =
      (innerFF - Matrix.of fun k l : Fin m ↦
        ∑ b : {j : Fin n // j ∉ Set.range I}, innerFPhi k b.1 * innerPhiF b.1 l).det := by
  let e := rangeComplEquiv I
  let B : Matrix (Fin m) {j : Fin n // j ∉ Set.range I} R := Matrix.of fun k b ↦ innerFPhi k b.1
  let C : Matrix {j : Fin n // j ∉ Set.range I} (Fin m) R := Matrix.of fun a l ↦ innerPhiF a.1 l
  have hblock : ΨGram.submatrix e e = Matrix.fromBlocks innerFF B C 1 := by
    ext (k | ⟨a, ha⟩) (l | ⟨b, hb⟩)
    · simp [e, rangeComplEquiv_inl, hII]
    · simp [e, rangeComplEquiv_inl, rangeComplEquiv_inr, hIc k b hb, B]
    · simp [e, rangeComplEquiv_inl, rangeComplEquiv_inr, hcI a l ha, C]
    · simp [e, rangeComplEquiv_inr, hcc a b ha hb, Matrix.one_apply, Subtype.mk.injEq]
  have hprod : B * C = Matrix.of fun k l : Fin m ↦
      ∑ b : {j : Fin n // j ∉ Set.range I}, innerFPhi k b.1 * innerPhiF b.1 l := by
    ext k l
    simp [Matrix.mul_apply, B, C]
  calc
    ΨGram.det = (ΨGram.submatrix e e).det := (Matrix.det_submatrix_equiv_self e ΨGram).symm
    _ = (Matrix.fromBlocks innerFF B C 1).det := by rw [hblock]
    _ = (innerFF - B * C).det := Matrix.det_fromBlocks_one₂₂ innerFF B C
    _ = (innerFF - Matrix.of fun k l : Fin m ↦
          ∑ b : {j : Fin n // j ∉ Set.range I}, innerFPhi k b.1 * innerPhiF b.1 l).det := by
        rw [hprod]

/-- Subset form of `det_gramReplace_eq_det_schurComplement` for an $m$-element subset
$S \subseteq \mathrm{Fin}\, n$. -/
theorem finset_det_gramReplace_eq_det_schurComplement {n m : ℕ} {R : Type*} [CommRing R]
    (S : Finset (Fin n)) (hS : S.card = m) (ΨGram : Matrix (Fin n) (Fin n) R)
    (innerFF : Matrix (Fin m) (Fin m) R) (innerFPhi : Matrix (Fin m) (Fin n) R)
    (innerPhiF : Matrix (Fin n) (Fin m) R)
    (hSS : ∀ k l : Fin m, ΨGram (S.orderEmbOfFin hS k) (S.orderEmbOfFin hS l) = innerFF k l)
    (hSc : ∀ (k : Fin m) (b : Fin n), b ∉ S → ΨGram (S.orderEmbOfFin hS k) b = innerFPhi k b)
    (hcS : ∀ (a : Fin n) (l : Fin m), a ∉ S → ΨGram a (S.orderEmbOfFin hS l) = innerPhiF a l)
    (hcc : ∀ a b : Fin n, a ∉ S → b ∉ S → ΨGram a b = if a = b then (1 : R) else 0) :
    ΨGram.det =
      (innerFF - Matrix.of fun k l : Fin m ↦
        ∑ b : {j : Fin n // j ∉ S}, innerFPhi k b.1 * innerPhiF b.1 l).det := by
  let I : Fin m ↪ Fin n := (S.orderEmbOfFin hS).toEmbedding
  have hrange : Set.range I = S := by simp [I, Finset.range_orderEmbOfFin]
  have hdet := det_gramReplace_eq_det_schurComplement I ΨGram innerFF innerFPhi innerPhiF hSS
    (fun k b hb ↦ hSc k b (by simpa [hrange] using hb))
    (fun a l ha ↦ hcS a l (by simpa [hrange] using ha))
    (fun a b ha hb ↦ hcc a b (by simpa [hrange] using ha) (by simpa [hrange] using hb))
  rw [hdet]
  congr 2
  ext k l
  simp only [Matrix.of_apply]
  refine Finset.sum_equiv (Equiv.subtypeEquivRight fun x ↦ ?_) (by simp) (fun _ _ ↦ rfl)
  simp [hrange]

/-- The family $(\psi_{I,1}, \dots, \psi_{I,n})$ obtained from $(\varphi_1, \dots, \varphi_n)$ by
replacing $\varphi_{I(k)}$ with $f_k$ for each $k \in \mathrm{Fin}\, m$. -/
noncomputable def replaceVectorFamily {n m : ℕ} {E : Type*}
    (φ : Fin n → E) (I : Fin m ↪ Fin n) (f : Fin m → E) (a : Fin n) : E := by
  classical
  exact if h : a ∈ Set.range I then f (Classical.choose h) else φ a

@[simp]
theorem replaceVectorFamily_apply_range {n m : ℕ} {E : Type*}
    (φ : Fin n → E) (I : Fin m ↪ Fin n) (f : Fin m → E) (k : Fin m) :
    replaceVectorFamily φ I f (I k) = f k := by
  classical
  have hk : I k ∈ Set.range I := ⟨k, rfl⟩
  simp only [replaceVectorFamily, hk, ↓reduceDIte]
  exact congrArg f (I.injective (Classical.choose_spec hk))

@[simp]
theorem replaceVectorFamily_apply_not_mem_range {n m : ℕ} {E : Type*}
    (φ : Fin n → E) (I : Fin m ↪ Fin n) (f : Fin m → E) (a : Fin n) (ha : a ∉ Set.range I) :
    replaceVectorFamily φ I f a = φ a := by
  classical
  simp only [replaceVectorFamily, ha, ↓reduceDIte]

/-- Inner-product space specialization of `det_gramReplace_eq_det_schurComplement`: for an
orthonormal family $(\varphi_1, \dots, \varphi_n)$ and vectors $(f_1, \dots, f_m)$, the Gram
determinant $\det(\langle \psi_{I,a}, \psi_{I,b} \rangle)_{1 \le a,b \le n}$ equals
$\det(\langle f_k, f_l \rangle - \sum_{b \notin \mathrm{range}\, I}
\langle f_k, \varphi_b \rangle \langle \varphi_b, f_l \rangle)$. -/
theorem det_inner_gramReplace_eq_det_schurComplement {n m : ℕ} {𝕜 E : Type*}
    [RCLike 𝕜] [SeminormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    {φ : Fin n → E} (hφ : Orthonormal 𝕜 φ) (I : Fin m ↪ Fin n) (f : Fin m → E) :
    (Matrix.of fun a b : Fin n ↦
      ⟪replaceVectorFamily φ I f a, replaceVectorFamily φ I f b⟫_𝕜).det =
      (Matrix.of (fun k l : Fin m ↦ ⟪f k, f l⟫_𝕜) - Matrix.of fun k l : Fin m ↦
        ∑ b : {j : Fin n // j ∉ Set.range I}, ⟪f k, φ b.1⟫_𝕜 * ⟪φ b.1, f l⟫_𝕜).det := by
  classical
  refine det_gramReplace_eq_det_schurComplement I
    (Matrix.of fun a b : Fin n ↦ ⟪replaceVectorFamily φ I f a, replaceVectorFamily φ I f b⟫_𝕜)
    (Matrix.of fun (k : Fin m) (l : Fin m) ↦ ⟪f k, f l⟫_𝕜)
    (Matrix.of fun (k : Fin m) (b : Fin n) ↦ ⟪f k, φ b⟫_𝕜)
    (Matrix.of fun (a : Fin n) (l : Fin m) ↦ ⟪φ a, f l⟫_𝕜)
    (fun k l ↦ by simp) (fun k b hb ↦ by simp [hb]) (fun a l ha ↦ by simp [ha])
    (fun a b ha hb ↦ ?_)
  simp [ha, hb, orthonormal_iff_ite.mp hφ a b]

end Papers.arxiv_2203_04628
