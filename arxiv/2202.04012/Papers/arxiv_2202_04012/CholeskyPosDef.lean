module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Joshua Cooper, Erin Hanna, and Hays Whitlatch, "Positive-Definite Matrices over Finite Fields",
arXiv:2202.04012 (v1), https://arxiv.org/abs/2202.04012. Original paper copyright (c) 2022 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2202_04012.DefiniteFields
public import Papers.arxiv_2202_04012.MatrixProperties

import TauCeti.LinearAlgebra.Matrix.Cholesky.Basic
import TauCeti.LinearAlgebra.Matrix.Triangular

/-!
# Cholesky Decomposition and Positive-Definite Matrices over Definite Fields

This module formalizes Cholesky decompositions and positive-definite matrices over definite fields,
establishing the leading-principal-minor (Sylvester) and `LDU` characterizations, consistency with
classical positive-definiteness over `ℝ`, the relationship with Gram matrices, and preservation of
positive-definiteness under positive scalar multiplication, anti-inversion, and Kronecker products.

## Main declarations

- Cholesky factors and positive-definiteness over definite fields:
  `Matrix.IsCholeskyFactor`, `Matrix.HasCholesky`, `Matrix.IsFieldPosDef`,
  `Matrix.isFieldPosDef_iff_hasCholesky`, `Matrix.isFieldPosDef_one`,
  `Matrix.not_isFieldPosDef_zero`, `Matrix.isFieldPosDef_real_iff_posDef`.
- Leading principal minors and `LDU` criteria:
  `Matrix.leadingPrincipalMinor_isPositive_of_mul_transpose_of_isLowerTriangular`,
  `Matrix.HasCholesky.leadingPrincipalMinor_isPositive`,
  `Matrix.IsFieldPosDef.leadingPrincipalMinor_isPositive`,
  `Matrix.hasCholesky_of_ldu`, `Matrix.isFieldPosDef_of_ldu`,
  `Matrix.hasCholesky_of_leadingPrincipalMinor_isPositive`,
  `Matrix.hasCholesky_of_one_le_leadingPrincipalMinor_isPositive`,
  `Matrix.isFieldPosDef_of_leadingPrincipalMinor_isPositive`,
  `Matrix.isFieldPosDef_of_one_le_leadingPrincipalMinor_isPositive`,
  `Matrix.isFieldPosDef_iff_isSymm_and_leadingPrincipalMinor_isPositive`,
  `Matrix.isFieldPosDef_iff_isSymm_and_one_le_leadingPrincipalMinor_isPositive`.
- Gram matrices, counterexamples, and repaired characterizations:
  `Matrix.gramMatrix`, `Matrix.IsGramMatrix`, `Matrix.IsSquareGramMatrix`,
  `Matrix.isSquareGramMatrix_iff_exists_isUnit`,
  `Matrix.IsGramMatrix.leadingPrincipalSubmatrix`,
  `Matrix.IsFieldPosDef.isSquareGramMatrix`, `Matrix.IsFieldPosDef.isGramMatrix`,
  `Matrix.isSquareGramMatrix_iff_isFieldPosDef_of_le_one`,
  `Matrix.isGramMatrix_real_iff_isFieldPosDef`,
  `Matrix.isSquareGramMatrix_real_iff_isFieldPosDef`,
  `Matrix.gramCounterexampleFactorZMod2`,
  `Matrix.gramCounterexampleZMod2_isSquareGramMatrix_and_not_isFieldPosDef`,
  `Matrix.gramCounterexampleFactorZMod3`,
  `Matrix.gramCounterexampleZMod3_isSquareGramMatrix_and_not_isFieldPosDef`,
  `Matrix.isFieldPosDef_iff_isSquareGramMatrix_and_proper_leadingPrincipalMinor_isPositive`,
  `Matrix.isFieldPosDef_iff_isGramMatrix_and_leadingPrincipalMinor_isPositive`,
  `Matrix.isFieldPosDef_iff_exists_isUpperTriangular_gram`.
- Positive-definiteness preservation properties:
  `Matrix.HasCholesky.smul`, `Matrix.IsFieldPosDef.smul`,
  `Matrix.IsCholeskyFactor.antiInverse`, `Matrix.HasCholesky.antiInverse`,
  `Matrix.IsFieldPosDef.antiInverse`,
  `Matrix.kronecker_eq_mul_transpose`, `Matrix.kroneckerFin`,
  `Matrix.IsLowerTriangular.kroneckerFin`, `Matrix.IsCholeskyFactor.kroneckerFin`,
  `Matrix.HasCholesky.kroneckerFin`, `Matrix.IsFieldPosDef.kroneckerFin`.

## Source correspondence

Formalizes Section 2, Section 4, and the Appendix of Cooper, Hanna, and Whitlatch,
*Positive-Definite Matrices over Finite Fields* (`arXiv:2202.04012v1`):

- Section 2, Definitions 6 and 7, and real consistency remark (Section 3, opening paragraph):
  `Matrix.IsCholeskyFactor`, `Matrix.HasCholesky`, `Matrix.IsFieldPosDef`,
  `Matrix.isFieldPosDef_real_iff_posDef`.
- Section 2 and Appendix, Theorem 2:
  `Matrix.leadingPrincipalMinor_isPositive_of_mul_transpose_of_isLowerTriangular`,
  `Matrix.HasCholesky.leadingPrincipalMinor_isPositive`,
  `Matrix.IsFieldPosDef.leadingPrincipalMinor_isPositive`.
- Section 2 and Appendix, Lemmas 2 and 4:
  `Matrix.hasCholesky_of_ldu`, `Matrix.isFieldPosDef_of_ldu`.
- Section 2 and Appendix, Corollary 1:
  `Matrix.hasCholesky_of_leadingPrincipalMinor_isPositive`,
  `Matrix.hasCholesky_of_one_le_leadingPrincipalMinor_isPositive`,
  `Matrix.isFieldPosDef_of_leadingPrincipalMinor_isPositive`,
  `Matrix.isFieldPosDef_of_one_le_leadingPrincipalMinor_isPositive`,
  `Matrix.isFieldPosDef_iff_isSymm_and_leadingPrincipalMinor_isPositive`,
  `Matrix.isFieldPosDef_iff_isSymm_and_one_le_leadingPrincipalMinor_isPositive`.
- Section 2 and Appendix, Lemma 5:
  `Matrix.gramMatrix`, `Matrix.IsGramMatrix`, `Matrix.IsGramMatrix.leadingPrincipalSubmatrix`.
- Section 2 and Appendix, Theorem 4:
  `Matrix.IsSquareGramMatrix`, `Matrix.IsFieldPosDef.isSquareGramMatrix`,
  `Matrix.IsFieldPosDef.isGramMatrix`, `Matrix.isSquareGramMatrix_iff_isFieldPosDef_of_le_one`,
  `Matrix.isGramMatrix_real_iff_isFieldPosDef`,
  `Matrix.isSquareGramMatrix_real_iff_isFieldPosDef`,
  `Matrix.gramCounterexampleZMod2_isSquareGramMatrix_and_not_isFieldPosDef`,
  `Matrix.gramCounterexampleZMod3_isSquareGramMatrix_and_not_isFieldPosDef`,
  `Matrix.isFieldPosDef_iff_isSquareGramMatrix_and_proper_leadingPrincipalMinor_isPositive`,
  `Matrix.isFieldPosDef_iff_isGramMatrix_and_leadingPrincipalMinor_isPositive`,
  `Matrix.isFieldPosDef_iff_exists_isUpperTriangular_gram`.
- Section 4, Theorem 7 (positive scalar multiple):
  `Matrix.HasCholesky.smul`, `Matrix.IsFieldPosDef.smul`.
- Section 4, Theorem 8 (anti-inverse):
  `Matrix.IsCholeskyFactor.antiInverse`, `Matrix.HasCholesky.antiInverse`,
  `Matrix.IsFieldPosDef.antiInverse`.
- Section 4, Theorem 9 (Kronecker product):
  `Matrix.kronecker_eq_mul_transpose`, `Matrix.kroneckerFin`,
  `Matrix.IsCholeskyFactor.kroneckerFin`, `Matrix.HasCholesky.kroneckerFin`,
  `Matrix.IsFieldPosDef.kroneckerFin`.
-/

@[expose] public section

open scoped Matrix Kronecker

namespace Papers.arxiv_2202_04012

namespace Matrix

open _root_.Matrix

/-! ### 1. Cholesky decomposition and positive-definiteness over definite fields -/

section CholeskyDefs

/-- A matrix `L` is a *Cholesky factor* of `A` over a field `F` if `L` is lower triangular, every
diagonal entry of `L` is positive in `F`, and `A = L * Lᵀ`. -/
def IsCholeskyFactor {n : ℕ} {F : Type*} [Field F] (A L : Matrix (Fin n) (Fin n) F) : Prop :=
  L.IsLowerTriangular ∧ (∀ i, Field.IsPositive (L i i)) ∧ A = L * Lᵀ

theorem isCholeskyFactor_def {n : ℕ} {F : Type*} [Field F] (A L : Matrix (Fin n) (Fin n) F) :
    IsCholeskyFactor A L =
      (L.IsLowerTriangular ∧ (∀ i, Field.IsPositive (L i i)) ∧ A = L * Lᵀ) :=
  rfl

@[simp, grind =]
theorem isCholeskyFactor_iff {n : ℕ} {F : Type*} [Field F] (A L : Matrix (Fin n) (Fin n) F) :
    IsCholeskyFactor A L ↔
      L.IsLowerTriangular ∧ (∀ i, Field.IsPositive (L i i)) ∧ A = L * Lᵀ :=
  Iff.rfl

/-- The factor `L` in a Cholesky factorization `IsCholeskyFactor A L` is lower triangular. -/
theorem IsCholeskyFactor.isLowerTriangular {n : ℕ} {F : Type*} [Field F]
    {A L : Matrix (Fin n) (Fin n) F} (h : IsCholeskyFactor A L) :
    L.IsLowerTriangular :=
  h.1

/-- Every diagonal entry of a Cholesky factor `L` is positive. -/
theorem IsCholeskyFactor.diag_isPositive {n : ℕ} {F : Type*} [Field F]
    {A L : Matrix (Fin n) (Fin n) F} (h : IsCholeskyFactor A L) (i : Fin n) :
    Field.IsPositive (L i i) :=
  h.2.1 i

/-- A matrix `A` with Cholesky factor `L` satisfies `A = L * Lᵀ`. -/
theorem IsCholeskyFactor.eq_mul_transpose {n : ℕ} {F : Type*} [Field F]
    {A L : Matrix (Fin n) (Fin n) F} (h : IsCholeskyFactor A L) :
    A = L * Lᵀ :=
  h.2.2

/-- Any matrix possessing a Cholesky factor is symmetric. -/
theorem IsCholeskyFactor.isSymm {n : ℕ} {F : Type*} [Field F]
    {A L : Matrix (Fin n) (Fin n) F} (h : IsCholeskyFactor A L) :
    A.IsSymm := by
  rw [IsSymm, h.eq_mul_transpose, transpose_mul, transpose_transpose]

/-- Every Cholesky factor `L` is invertible as a matrix. -/
theorem IsCholeskyFactor.isUnit_factor {n : ℕ} {F : Type*} [Field F]
    {A L : Matrix (Fin n) (Fin n) F} (h : IsCholeskyFactor A L) :
    IsUnit L :=
  (isUnit_iff_isUnit_det L).mpr
    (IsLowerTriangular.isUnit_det h.isLowerTriangular fun i ↦ (h.diag_isPositive i).ne_zero)

/-- Any matrix possessing a Cholesky factor is invertible. -/
theorem IsCholeskyFactor.isUnit {n : ℕ} {F : Type*} [Field F]
    {A L : Matrix (Fin n) (Fin n) F} (h : IsCholeskyFactor A L) :
    IsUnit A := by
  have hLt : IsUnit Lᵀ := by
    rw [isUnit_transpose]
    exact h.isUnit_factor
  rw [h.eq_mul_transpose]
  exact h.isUnit_factor.mul hLt

/-- Any matrix possessing a Cholesky factor has positive determinant. -/
theorem IsCholeskyFactor.det_isPositive {n : ℕ} {F : Type*} [Field F]
    {A L : Matrix (Fin n) (Fin n) F} (h : IsCholeskyFactor A L) :
    Field.IsPositive A.det := by
  have hLdet : L.det ≠ 0 :=
    isUnit_iff_ne_zero.mp ((isUnit_iff_isUnit_det L).mp h.isUnit_factor)
  rw [h.eq_mul_transpose, det_mul, det_transpose, ← pow_two]
  exact Field.isPositive_sq_of_ne_zero hLdet

/-- A square matrix `A` over a field `F` *has a Cholesky decomposition* if `A = L * Lᵀ` for some
lower-triangular matrix `L` with positive diagonal entries. -/
def HasCholesky {n : ℕ} {F : Type*} [Field F] (A : Matrix (Fin n) (Fin n) F) : Prop :=
  ∃ L, IsCholeskyFactor A L

theorem hasCholesky_def {n : ℕ} {F : Type*} [Field F] (A : Matrix (Fin n) (Fin n) F) :
    HasCholesky A = ∃ L, IsCholeskyFactor A L :=
  rfl

@[grind =]
theorem hasCholesky_iff {n : ℕ} {F : Type*} [Field F] (A : Matrix (Fin n) (Fin n) F) :
    HasCholesky A ↔ ∃ L, IsCholeskyFactor A L :=
  Iff.rfl

/-- Any matrix admitting a Cholesky factor `L` has a Cholesky decomposition. -/
theorem IsCholeskyFactor.hasCholesky {n : ℕ} {F : Type*} [Field F]
    {A L : Matrix (Fin n) (Fin n) F} (h : IsCholeskyFactor A L) :
    HasCholesky A :=
  ⟨L, h⟩

/-- Every matrix possessing a Cholesky decomposition is symmetric. -/
theorem HasCholesky.isSymm {n : ℕ} {F : Type*} [Field F]
    {A : Matrix (Fin n) (Fin n) F} (hA : HasCholesky A) :
    A.IsSymm := by
  obtain ⟨L, hL⟩ := hA
  exact hL.isSymm

/-- Every matrix possessing a Cholesky decomposition is invertible. -/
theorem HasCholesky.isUnit {n : ℕ} {F : Type*} [Field F]
    {A : Matrix (Fin n) (Fin n) F} (hA : HasCholesky A) :
    IsUnit A := by
  obtain ⟨L, hL⟩ := hA
  exact hL.isUnit

/-- Every matrix possessing a Cholesky decomposition has positive determinant. -/
theorem HasCholesky.det_isPositive {n : ℕ} {F : Type*} [Field F]
    {A : Matrix (Fin n) (Fin n) F} (hA : HasCholesky A) :
    Field.IsPositive A.det := by
  obtain ⟨L, hL⟩ := hA
  exact hL.det_isPositive

/-- The identity matrix over any field has a Cholesky decomposition (with factor `1`). -/
@[simp]
theorem hasCholesky_one {n : ℕ} {F : Type*} [Field F] :
    HasCholesky (1 : Matrix (Fin n) (Fin n) F) :=
  ⟨1, blockTriangular_one, fun _ ↦ by simp, by simp⟩

/-- A matrix `A` over a definite field `F` is *positive definite* if `A` is symmetric and
possesses a Cholesky decomposition. -/
@[nolint unusedArguments]
def IsFieldPosDef {n : ℕ} {F : Type*} [Field F] [Field.IsDefinite F]
    (A : Matrix (Fin n) (Fin n) F) : Prop :=
  A.IsSymm ∧ HasCholesky A

theorem isFieldPosDef_def {n : ℕ} {F : Type*} [Field F] [Field.IsDefinite F]
    (A : Matrix (Fin n) (Fin n) F) :
    IsFieldPosDef A = (A.IsSymm ∧ HasCholesky A) :=
  rfl

theorem isFieldPosDef_iff {n : ℕ} {F : Type*} [Field F] [Field.IsDefinite F]
    (A : Matrix (Fin n) (Fin n) F) :
    IsFieldPosDef A ↔ A.IsSymm ∧ HasCholesky A :=
  Iff.rfl

/-- Since every matrix with a Cholesky decomposition is symmetric, `Matrix.IsFieldPosDef` over a
definite field is equivalent to `Matrix.HasCholesky`. -/
@[simp, grind =]
theorem isFieldPosDef_iff_hasCholesky {n : ℕ} {F : Type*} [Field F] [Field.IsDefinite F]
    (A : Matrix (Fin n) (Fin n) F) :
    IsFieldPosDef A ↔ HasCholesky A :=
  ⟨fun h ↦ h.2, fun h ↦ ⟨h.isSymm, h⟩⟩

/-- Every positive-definite matrix over a definite field is symmetric. -/
theorem IsFieldPosDef.isSymm {n : ℕ} {F : Type*} [Field F] [Field.IsDefinite F]
    {A : Matrix (Fin n) (Fin n) F} (hA : IsFieldPosDef A) :
    A.IsSymm :=
  hA.1

/-- Every positive-definite matrix over a definite field possesses a Cholesky decomposition. -/
theorem IsFieldPosDef.hasCholesky {n : ℕ} {F : Type*} [Field F] [Field.IsDefinite F]
    {A : Matrix (Fin n) (Fin n) F} (hA : IsFieldPosDef A) :
    HasCholesky A :=
  hA.2

/-- Every positive-definite matrix over a definite field is invertible. -/
theorem IsFieldPosDef.isUnit {n : ℕ} {F : Type*} [Field F] [Field.IsDefinite F]
    {A : Matrix (Fin n) (Fin n) F} (hA : IsFieldPosDef A) :
    IsUnit A :=
  hA.hasCholesky.isUnit

/-- Every positive-definite matrix over a definite field has positive determinant. -/
theorem IsFieldPosDef.det_isPositive {n : ℕ} {F : Type*} [Field F] [Field.IsDefinite F]
    {A : Matrix (Fin n) (Fin n) F} (hA : IsFieldPosDef A) :
    Field.IsPositive A.det :=
  hA.hasCholesky.det_isPositive

/-- The identity matrix over a definite field is positive definite. -/
theorem isFieldPosDef_one {n : ℕ} {F : Type*} [Field F] [Field.IsDefinite F] :
    IsFieldPosDef (1 : Matrix (Fin n) (Fin n) F) :=
  ⟨isSymm_one, hasCholesky_one⟩

/-- For `1 ≤ n`, the `n × n` zero matrix over a definite field is not positive definite. -/
theorem not_isFieldPosDef_zero {n : ℕ} {F : Type*} [Field F] [Field.IsDefinite F] (hn : 1 ≤ n) :
    ¬IsFieldPosDef (0 : Matrix (Fin n) (Fin n) F) := by
  intro h
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have hdet := h.det_isPositive
  rw [det_zero] at hdet
  exact Field.not_isPositive_zero hdet

/-- Over `ℝ`, Cholesky positive-definiteness (`Matrix.IsFieldPosDef`) coincides with classical
Hermitian positive-definiteness (`Matrix.PosDef`). -/
theorem isFieldPosDef_real_iff_posDef {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    IsFieldPosDef A ↔ A.PosDef := by
  rw [isFieldPosDef_iff_hasCholesky]
  constructor
  · rintro ⟨L, hL⟩
    have hvec : Function.Injective L.vecMul := vecMul_injective_of_isUnit hL.isUnit_factor
    have hpos : (L * Lᴴ).PosDef := PosDef.mul_conjTranspose_self L hvec
    rwa [conjTranspose_eq_transpose_of_trivial, ← hL.eq_mul_transpose] at hpos
  · intro hA
    let P : TauCeti.PosDefMatrix n := ⟨⟨A, isHermitian_iff_isSelfAdjoint.mp hA.isHermitian⟩, hA⟩
    refine ⟨(TauCeti.cholesky P).1, (TauCeti.cholesky P).2.1, ?_,
      (TauCeti.cholesky_mul_transpose P).symm⟩
    intro i
    rw [Field.isPositive_real_iff]
    exact (TauCeti.cholesky P).2.2 i

end CholeskyDefs

/-! ### 2. Leading principal minors and `LDU` criteria -/

section LeadingPrincipalAndLDU

/-- Every leading principal submatrix of a Cholesky factorization is a Cholesky factorization of
the corresponding leading principal submatrix. -/
theorem IsCholeskyFactor.leadingPrincipalSubmatrix {n : ℕ} {F : Type*} [Field F]
    {A L : Matrix (Fin n) (Fin n) F} (h : IsCholeskyFactor A L) (k : ℕ) (hk : k ≤ n) :
    IsCholeskyFactor (leadingPrincipalSubmatrix A k hk) (leadingPrincipalSubmatrix L k hk) := by
  refine ⟨IsLowerTriangular.leadingPrincipalSubmatrix h.isLowerTriangular k hk, fun i ↦ ?_, ?_⟩
  · rw [leadingPrincipalSubmatrix_apply]
    exact h.diag_isPositive (Fin.castLE hk i)
  · rw [h.eq_mul_transpose,
      leadingPrincipalSubmatrix_mul_of_isLowerTriangular h.isLowerTriangular Lᵀ k hk,
      leadingPrincipalSubmatrix_transpose]

/-- If `A = L * Lᵀ` where `L` is lower triangular over a field `F` and all diagonal entries of
`L` are nonzero, then every leading principal minor of `A` is positive in `F`. -/
theorem leadingPrincipalMinor_isPositive_of_mul_transpose_of_isLowerTriangular
    {n : ℕ} {F : Type*} [Field F] {A L : Matrix (Fin n) (Fin n) F}
    (hL : L.IsLowerTriangular) (hdiag : ∀ i, L i i ≠ 0) (hA : A = L * Lᵀ)
    (k : ℕ) (hk : k ≤ n) :
    Field.IsPositive (leadingPrincipalMinor A k hk) := by
  have hLmin_ne : leadingPrincipalMinor L k hk ≠ 0 := by
    rw [leadingPrincipalMinor_def,
      det_of_isLowerTriangular _ (IsLowerTriangular.leadingPrincipalSubmatrix hL k hk)]
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ hdiag (Fin.castLE hk i)
  rw [hA, leadingPrincipalMinor_mul_of_isLowerTriangular hL Lᵀ k hk,
    leadingPrincipalMinor_transpose, ← pow_two]
  exact Field.isPositive_sq_of_ne_zero hLmin_ne

/-- Every leading principal minor of a matrix possessing a Cholesky decomposition is positive. -/
theorem HasCholesky.leadingPrincipalMinor_isPositive {n : ℕ} {F : Type*} [Field F]
    {A : Matrix (Fin n) (Fin n) F} (hA : HasCholesky A) (k : ℕ) (hk : k ≤ n) :
    Field.IsPositive (leadingPrincipalMinor A k hk) := by
  obtain ⟨L, hL⟩ := hA
  exact leadingPrincipalMinor_isPositive_of_mul_transpose_of_isLowerTriangular
    hL.isLowerTriangular (fun i ↦ (hL.diag_isPositive i).ne_zero) hL.eq_mul_transpose k hk

/-- Every leading principal minor of a positive-definite matrix over a definite field is
positive. -/
theorem IsFieldPosDef.leadingPrincipalMinor_isPositive {n : ℕ} {F : Type*} [Field F]
    [Field.IsDefinite F] {A : Matrix (Fin n) (Fin n) F} (hA : IsFieldPosDef A)
    (k : ℕ) (hk : k ≤ n) :
    Field.IsPositive (leadingPrincipalMinor A k hk) :=
  hA.hasCholesky.leadingPrincipalMinor_isPositive k hk

/-- Every leading principal submatrix of a positive-definite matrix over a definite field is
positive definite. -/
theorem IsFieldPosDef.leadingPrincipalSubmatrix {n : ℕ} {F : Type*} [Field F]
    [Field.IsDefinite F] {A : Matrix (Fin n) (Fin n) F} (hA : IsFieldPosDef A)
    (k : ℕ) (hk : k ≤ n) :
    IsFieldPosDef (leadingPrincipalSubmatrix A k hk) := by
  obtain ⟨L, hL⟩ := hA.hasCholesky
  exact ⟨IsSymm.leadingPrincipalSubmatrix hA.isSymm k hk, ⟨_, hL.leadingPrincipalSubmatrix k hk⟩⟩

/-- If a symmetric matrix `A` over a definite field admits a unit-triangular `LDU` factorization
`A = L * diagonal d * U` whose diagonal entries `d i` are all positive, then `A` has a Cholesky
decomposition. -/
theorem hasCholesky_of_ldu {n : ℕ} {F : Type*} [Field F] [Field.IsDefinite F]
    {A L U : Matrix (Fin n) (Fin n) F} {d : Fin n → F}
    (hA_symm : A.IsSymm)
    (hL : L.IsLowerTriangular) (hLdiag : ∀ i, L i i = 1)
    (hU : U.IsUpperTriangular) (hUdiag : ∀ i, U i i = 1)
    (hd : ∀ i, Field.IsPositive (d i))
    (hA : A = L * diagonal d * U) :
    HasCholesky A := by
  have hd_ne : ∀ i, d i ≠ 0 := fun i ↦ (hd i).ne_zero
  have hUL : U = Lᵀ := ldu_transpose_eq_of_isSymm hA_symm hL hLdiag hU hUdiag hd_ne hA
  let s : Fin n → F := fun i ↦ Field.posSqrt (hd i)
  refine ⟨L * diagonal s, hL.mul (blockTriangular_diagonal s), fun i ↦ ?_, ?_⟩
  · rw [mul_apply_diag_of_isLowerTriangular hL (blockTriangular_diagonal s) i, hLdiag i,
      diagonal_apply_eq, one_mul]
    exact Field.posSqrt_isPositive (hd i)
  · have hss : diagonal s * diagonal s = diagonal d := by
      rw [diagonal_mul_diagonal]
      congr 1
      funext i
      exact Field.posSqrt_mul_self (hd i)
    calc
      A = L * diagonal d * Lᵀ := by rw [hA, hUL]
      _ = L * (diagonal s * diagonal s) * Lᵀ := by rw [hss]
      _ = (L * diagonal s) * (L * diagonal s)ᵀ := by
        simp only [transpose_mul, diagonal_transpose, Matrix.mul_assoc]

/-- If a symmetric matrix `A` over a definite field admits a unit-triangular `LDU` factorization
`A = L * diagonal d * U` whose diagonal entries `d i` are all positive, then `A` is positive
definite. -/
theorem isFieldPosDef_of_ldu {n : ℕ} {F : Type*} [Field F] [Field.IsDefinite F]
    {A L U : Matrix (Fin n) (Fin n) F} {d : Fin n → F}
    (hA_symm : A.IsSymm)
    (hL : L.IsLowerTriangular) (hLdiag : ∀ i, L i i = 1)
    (hU : U.IsUpperTriangular) (hUdiag : ∀ i, U i i = 1)
    (hd : ∀ i, Field.IsPositive (d i))
    (hA : A = L * diagonal d * U) :
    IsFieldPosDef A :=
  ⟨hA_symm, hasCholesky_of_ldu hA_symm hL hLdiag hU hUdiag hd hA⟩

/-- If all leading principal minors of a symmetric matrix `A` over a definite field are positive,
then `A` has a Cholesky decomposition. -/
theorem hasCholesky_of_leadingPrincipalMinor_isPositive
    {n : ℕ} {F : Type*} [Field F] [Field.IsDefinite F]
    {A : Matrix (Fin n) (Fin n) F} (hA_symm : A.IsSymm)
    (hmin : ∀ k (hk : k ≤ n), Field.IsPositive (leadingPrincipalMinor A k hk)) :
    HasCholesky A := by
  have hmin_ne : ∀ k (hk : k ≤ n), leadingPrincipalMinor A k hk ≠ 0 :=
    fun k hk ↦ (hmin k hk).ne_zero
  obtain ⟨L, U, d, hL, hLdiag, hU, hUdiag, -, hA⟩ :=
    (exists_ldu_iff_leadingPrincipalMinor_ne_zero A).mp hmin_ne
  refine hasCholesky_of_ldu hA_symm hL hLdiag hU hUdiag (fun i ↦ ?_) hA
  rw [diag_eq_div_leadingPrincipalMinor_of_ldu hL hLdiag hU hUdiag hA i.isLt
    (hmin_ne i.val (Nat.le_of_succ_le i.isLt))]
  exact (hmin (i.val + 1) i.isLt).div (hmin i.val (Nat.le_of_succ_le i.isLt))

/-- If all positive-order (`1 ≤ k ≤ n`) leading principal minors of a symmetric matrix `A` over a
definite field are positive, then `A` has a Cholesky decomposition. -/
theorem hasCholesky_of_one_le_leadingPrincipalMinor_isPositive
    {n : ℕ} {F : Type*} [Field F] [Field.IsDefinite F]
    {A : Matrix (Fin n) (Fin n) F} (hA_symm : A.IsSymm)
    (hmin : ∀ k, 1 ≤ k → ∀ hk : k ≤ n, Field.IsPositive (leadingPrincipalMinor A k hk)) :
    HasCholesky A := by
  refine hasCholesky_of_leadingPrincipalMinor_isPositive hA_symm fun k hk ↦ ?_
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · rw [leadingPrincipalMinor_zero]
    exact Field.isPositive_one
  · exact hmin k hkpos hk

/-- If all leading principal minors of a symmetric matrix `A` over a definite field are positive,
then `A` is positive definite. -/
theorem isFieldPosDef_of_leadingPrincipalMinor_isPositive
    {n : ℕ} {F : Type*} [Field F] [Field.IsDefinite F]
    {A : Matrix (Fin n) (Fin n) F} (hA_symm : A.IsSymm)
    (hmin : ∀ k (hk : k ≤ n), Field.IsPositive (leadingPrincipalMinor A k hk)) :
    IsFieldPosDef A :=
  ⟨hA_symm, hasCholesky_of_leadingPrincipalMinor_isPositive hA_symm hmin⟩

/-- If all positive-order (`1 ≤ k ≤ n`) leading principal minors of a symmetric matrix `A` over a
definite field are positive, then `A` is positive definite. -/
theorem isFieldPosDef_of_one_le_leadingPrincipalMinor_isPositive
    {n : ℕ} {F : Type*} [Field F] [Field.IsDefinite F]
    {A : Matrix (Fin n) (Fin n) F} (hA_symm : A.IsSymm)
    (hmin : ∀ k, 1 ≤ k → ∀ hk : k ≤ n, Field.IsPositive (leadingPrincipalMinor A k hk)) :
    IsFieldPosDef A :=
  ⟨hA_symm, hasCholesky_of_one_le_leadingPrincipalMinor_isPositive hA_symm hmin⟩

/-- Sylvester's criterion over definite fields: a matrix `A` over a definite field is positive
definite if and only if `A` is symmetric and all leading principal minors of `A` are positive. -/
theorem isFieldPosDef_iff_isSymm_and_leadingPrincipalMinor_isPositive
    {n : ℕ} {F : Type*} [Field F] [Field.IsDefinite F]
    (A : Matrix (Fin n) (Fin n) F) :
    IsFieldPosDef A ↔
      A.IsSymm ∧ ∀ k (hk : k ≤ n), Field.IsPositive (leadingPrincipalMinor A k hk) :=
  ⟨fun hA ↦ ⟨hA.isSymm, hA.leadingPrincipalMinor_isPositive⟩,
   fun ⟨hA_symm, hmin⟩ ↦ isFieldPosDef_of_leadingPrincipalMinor_isPositive hA_symm hmin⟩

/-- Sylvester's criterion over definite fields (positive-order minors): a matrix `A` over a
definite field is positive definite if and only if `A` is symmetric and all leading principal
minors of order `1 ≤ k ≤ n` are positive. -/
theorem isFieldPosDef_iff_isSymm_and_one_le_leadingPrincipalMinor_isPositive
    {n : ℕ} {F : Type*} [Field F] [Field.IsDefinite F]
    (A : Matrix (Fin n) (Fin n) F) :
    IsFieldPosDef A ↔
      A.IsSymm ∧ ∀ k, 1 ≤ k → ∀ hk : k ≤ n, Field.IsPositive (leadingPrincipalMinor A k hk) :=
  ⟨fun hA ↦ ⟨hA.isSymm, fun k _ hk ↦ hA.leadingPrincipalMinor_isPositive k hk⟩,
   fun ⟨hA_symm, hmin⟩ ↦ isFieldPosDef_of_one_le_leadingPrincipalMinor_isPositive hA_symm hmin⟩

end LeadingPrincipalAndLDU

/-! ### 3. Gram matrices, counterexamples over finite definite fields, and sharp equivalences -/

section GramMatrices

/-- The `n × n` Gram matrix of `n` vectors `v : Fin n → Fin m → R` with respect to the standard
dot product, with `(i, j)`-entry `v i ⬝ᵥ v j`. -/
def gramMatrix {m n : ℕ} {R : Type*} [CommSemiring R] (v : Fin n → Fin m → R) :
    Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦ v i ⬝ᵥ v j

theorem gramMatrix_def {m n : ℕ} {R : Type*} [CommSemiring R] (v : Fin n → Fin m → R) :
    gramMatrix v = Matrix.of fun i j ↦ v i ⬝ᵥ v j :=
  rfl

@[simp, grind =]
theorem gramMatrix_apply {m n : ℕ} {R : Type*} [CommSemiring R] (v : Fin n → Fin m → R)
    (i j : Fin n) :
    gramMatrix v i j = v i ⬝ᵥ v j :=
  rfl

/-- Every Gram matrix over a commutative semiring is symmetric. -/
theorem gramMatrix_isSymm {m n : ℕ} {R : Type*} [CommSemiring R] (v : Fin n → Fin m → R) :
    (gramMatrix v).IsSymm := by
  ext i j
  simp [dotProduct_comm]

/-- For an `m × n` matrix `B`, the Gram matrix of its columns `Bᵀ` equals `Bᵀ * B`. -/
theorem gramMatrix_eq_transpose_mul {m n : ℕ} {R : Type*} [CommSemiring R]
    (B : Matrix (Fin m) (Fin n) R) :
    gramMatrix Bᵀ = Bᵀ * B := by
  ext i j
  rfl

@[simp, grind =]
theorem leadingPrincipalSubmatrix_gramMatrix {m n : ℕ} {R : Type*} [CommSemiring R]
    (v : Fin n → Fin m → R) (k : ℕ) (hk : k ≤ n) :
    leadingPrincipalSubmatrix (gramMatrix v) k hk = gramMatrix (v ∘ Fin.castLE hk) := by
  ext i j
  rfl

/-- A matrix `M ∈ M_n(F)` over a field `F` is a *Gram matrix* if `M = gramMatrix v` for some
ambient dimension `m` and some `F`-linearly independent family of vectors `v : Fin n → Fin m → F`.
-/
def IsGramMatrix {n : ℕ} {F : Type*} [Field F] (M : Matrix (Fin n) (Fin n) F) : Prop :=
  ∃ (m : ℕ) (v : Fin n → Fin m → F), LinearIndependent F v ∧ M = gramMatrix v

theorem isGramMatrix_def {n : ℕ} {F : Type*} [Field F] (M : Matrix (Fin n) (Fin n) F) :
    IsGramMatrix M =
      ∃ (m : ℕ) (v : Fin n → Fin m → F), LinearIndependent F v ∧ M = gramMatrix v :=
  rfl

@[grind =]
theorem isGramMatrix_iff {n : ℕ} {F : Type*} [Field F] (M : Matrix (Fin n) (Fin n) F) :
    IsGramMatrix M ↔
      ∃ (m : ℕ) (v : Fin n → Fin m → F), LinearIndependent F v ∧ M = gramMatrix v :=
  Iff.rfl

/-- Every Gram matrix over a field is symmetric. -/
theorem IsGramMatrix.isSymm {n : ℕ} {F : Type*} [Field F] {M : Matrix (Fin n) (Fin n) F}
    (hM : IsGramMatrix M) :
    M.IsSymm := by
  obtain ⟨m, v, -, rfl⟩ := hM
  exact gramMatrix_isSymm v

/-- A matrix `M ∈ M_n(F)` over a field `F` is a *square Gram matrix* if `M = Aᵀ * A` for some
square matrix `A ∈ M_n(F)` whose columns `Aᵀ : Fin n → Fin n → F` are linearly independent over
`F`. -/
def IsSquareGramMatrix {n : ℕ} {F : Type*} [Field F] (M : Matrix (Fin n) (Fin n) F) : Prop :=
  ∃ A : Matrix (Fin n) (Fin n) F, LinearIndependent F Aᵀ ∧ M = Aᵀ * A

theorem isSquareGramMatrix_def {n : ℕ} {F : Type*} [Field F] (M : Matrix (Fin n) (Fin n) F) :
    IsSquareGramMatrix M =
      ∃ A : Matrix (Fin n) (Fin n) F, LinearIndependent F Aᵀ ∧ M = Aᵀ * A :=
  rfl

@[grind =]
theorem isSquareGramMatrix_iff {n : ℕ} {F : Type*} [Field F] (M : Matrix (Fin n) (Fin n) F) :
    IsSquareGramMatrix M ↔
      ∃ A : Matrix (Fin n) (Fin n) F, LinearIndependent F Aᵀ ∧ M = Aᵀ * A :=
  Iff.rfl

/-- Every square Gram matrix is a Gram matrix (with ambient dimension `m = n`). -/
theorem IsSquareGramMatrix.isGramMatrix {n : ℕ} {F : Type*} [Field F]
    {M : Matrix (Fin n) (Fin n) F} (hM : IsSquareGramMatrix M) :
    IsGramMatrix M := by
  obtain ⟨A, hli, rfl⟩ := hM
  exact ⟨n, Aᵀ, hli, (gramMatrix_eq_transpose_mul A).symm⟩

/-- A matrix `M ∈ M_n(F)` is a square Gram matrix if and only if `M = Aᵀ * A` for some invertible
matrix `A ∈ M_n(F)`. -/
theorem isSquareGramMatrix_iff_exists_isUnit {n : ℕ} {F : Type*} [Field F]
    (M : Matrix (Fin n) (Fin n) F) :
    IsSquareGramMatrix M ↔ ∃ A : Matrix (Fin n) (Fin n) F, IsUnit A ∧ M = Aᵀ * A := by
  refine exists_congr fun A ↦ and_congr_left fun _ ↦ ?_
  change LinearIndependent F Aᵀ.row ↔ IsUnit A
  rw [linearIndependent_row_iff_isUnit, isUnit_transpose]

/-- Every leading principal submatrix of a Gram matrix is also a Gram matrix. -/
theorem IsGramMatrix.leadingPrincipalSubmatrix {n : ℕ} {F : Type*} [Field F]
    {M : Matrix (Fin n) (Fin n) F} (hM : IsGramMatrix M) (k : ℕ) (hk : k ≤ n) :
    IsGramMatrix (leadingPrincipalSubmatrix M k hk) := by
  obtain ⟨m, v, hv, rfl⟩ := hM
  exact ⟨m, v ∘ Fin.castLE hk, hv.comp (Fin.castLE hk) (Fin.castLE_injective hk),
    leadingPrincipalSubmatrix_gramMatrix v k hk⟩

/-- Every positive-definite matrix over a definite field is a square Gram matrix. -/
theorem IsFieldPosDef.isSquareGramMatrix {n : ℕ} {F : Type*} [Field F] [Field.IsDefinite F]
    {M : Matrix (Fin n) (Fin n) F} (hM : IsFieldPosDef M) :
    IsSquareGramMatrix M := by
  obtain ⟨L, hL⟩ := hM.hasCholesky
  rw [isSquareGramMatrix_iff_exists_isUnit]
  have hLt : IsUnit Lᵀ := by
    rw [isUnit_transpose]
    exact hL.isUnit_factor
  refine ⟨Lᵀ, hLt, ?_⟩
  rw [transpose_transpose, ← hL.eq_mul_transpose]

/-- Every positive-definite matrix over a definite field is a Gram matrix. -/
theorem IsFieldPosDef.isGramMatrix {n : ℕ} {F : Type*} [Field F] [Field.IsDefinite F]
    {M : Matrix (Fin n) (Fin n) F} (hM : IsFieldPosDef M) :
    IsGramMatrix M :=
  hM.isSquareGramMatrix.isGramMatrix

/-- For `n ≤ 1`, a matrix over a definite field is a square Gram matrix if and only if it is
positive definite. -/
theorem isSquareGramMatrix_iff_isFieldPosDef_of_le_one {n : ℕ} {F : Type*} [Field F]
    [Field.IsDefinite F] (hn : n ≤ 1) (M : Matrix (Fin n) (Fin n) F) :
    IsSquareGramMatrix M ↔ IsFieldPosDef M := by
  refine ⟨fun hM ↦ ?_, IsFieldPosDef.isSquareGramMatrix⟩
  obtain ⟨A, hA_unit, rfl⟩ := (isSquareGramMatrix_iff_exists_isUnit M).mp hM
  refine isFieldPosDef_of_leadingPrincipalMinor_isPositive hM.isGramMatrix.isSymm fun k hk ↦ ?_
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · rw [leadingPrincipalMinor_zero]
    exact Field.isPositive_one
  · have hkn : k = n := by omega
    subst hkn
    have hdetA : A.det ≠ 0 :=
      isUnit_iff_ne_zero.mp ((isUnit_iff_isUnit_det A).mp hA_unit)
    rw [leadingPrincipalMinor_self, det_mul, det_transpose, ← pow_two]
    exact Field.isPositive_sq_of_ne_zero hdetA

/-- Over `ℝ`, a matrix is a Gram matrix if and only if it is positive definite. -/
theorem isGramMatrix_real_iff_isFieldPosDef {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    IsGramMatrix M ↔ IsFieldPosDef M := by
  refine ⟨?_, IsFieldPosDef.isGramMatrix⟩
  rintro ⟨m, v, hv, rfl⟩
  let C : Matrix (Fin n) (Fin m) ℝ := Matrix.of v
  have hvec : Function.Injective C.vecMul := vecMul_injective_iff.mpr hv
  have hpos : (C * Cᴴ).PosDef := PosDef.mul_conjTranspose_self C hvec
  have hCeq : C * Cᴴ = gramMatrix v := by
    ext i j
    simp [C, Matrix.mul_apply, dotProduct]
  rw [hCeq] at hpos
  exact (isFieldPosDef_real_iff_posDef (gramMatrix v)).mpr hpos

/-- Over `ℝ`, a matrix is a square Gram matrix if and only if it is positive definite. -/
theorem isSquareGramMatrix_real_iff_isFieldPosDef {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    IsSquareGramMatrix M ↔ IsFieldPosDef M :=
  ⟨fun h ↦ (isGramMatrix_real_iff_isFieldPosDef M).mp h.isGramMatrix,
   IsFieldPosDef.isSquareGramMatrix⟩

/-- The `2 × 2` matrix `[[1, 0], [1, 1]]` over `𝔽₂`, whose Gram product `Aᵀ * A` is a square Gram
matrix that is not positive definite over `𝔽₂`. -/
def gramCounterexampleFactorZMod2 : Matrix (Fin 2) (Fin 2) (ZMod 2) :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 1 => 0
    | _, _ => 1

/-- Over the finite definite field `𝔽₂`, the `2 × 2` matrix `Aᵀ * A` for
`A = gramCounterexampleFactorZMod2` is both a square Gram matrix and a Gram matrix, yet is not
positive definite because its first leading principal minor vanishes. -/
theorem gramCounterexampleZMod2_isSquareGramMatrix_and_not_isFieldPosDef :
    IsSquareGramMatrix (gramCounterexampleFactorZMod2ᵀ * gramCounterexampleFactorZMod2) ∧
    IsGramMatrix (gramCounterexampleFactorZMod2ᵀ * gramCounterexampleFactorZMod2) ∧
    ¬IsFieldPosDef (gramCounterexampleFactorZMod2ᵀ * gramCounterexampleFactorZMod2) := by
  have hunit : IsUnit gramCounterexampleFactorZMod2 := by
    rw [isUnit_iff_isUnit_det, isUnit_iff_ne_zero, det_fin_two]
    decide
  have hsq :
      IsSquareGramMatrix (gramCounterexampleFactorZMod2ᵀ * gramCounterexampleFactorZMod2) :=
    (isSquareGramMatrix_iff_exists_isUnit _).mpr ⟨gramCounterexampleFactorZMod2, hunit, rfl⟩
  refine ⟨hsq, hsq.isGramMatrix, fun hpd ↦ ?_⟩
  have hmin := hpd.leadingPrincipalMinor_isPositive 1 (by decide)
  have hzero :
      leadingPrincipalMinor (gramCounterexampleFactorZMod2ᵀ * gramCounterexampleFactorZMod2) 1
        (by decide) = 0 := by
    rw [leadingPrincipalMinor_one]
    decide
  rw [hzero] at hmin
  exact Field.not_isPositive_zero hmin

/-- The `2 × 2` matrix `[[1, 0], [1, 1]]` over `𝔽₃`, whose Gram product `Aᵀ * A` is a square Gram
matrix that is not positive definite over `𝔽₃`. -/
def gramCounterexampleFactorZMod3 : Matrix (Fin 2) (Fin 2) (ZMod 3) :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 1 => 0
    | _, _ => 1

/-- Over the odd-characteristic finite definite field `𝔽₃`, the `2 × 2` matrix `Aᵀ * A` for
`A = gramCounterexampleFactorZMod3` is both a square Gram matrix and a Gram matrix, yet is not
positive definite because its first leading principal minor equals `2`, which is not positive in
`𝔽₃`. -/
theorem gramCounterexampleZMod3_isSquareGramMatrix_and_not_isFieldPosDef :
    IsSquareGramMatrix (gramCounterexampleFactorZMod3ᵀ * gramCounterexampleFactorZMod3) ∧
    IsGramMatrix (gramCounterexampleFactorZMod3ᵀ * gramCounterexampleFactorZMod3) ∧
    ¬IsFieldPosDef (gramCounterexampleFactorZMod3ᵀ * gramCounterexampleFactorZMod3) := by
  have hunit : IsUnit gramCounterexampleFactorZMod3 := by
    rw [isUnit_iff_isUnit_det, isUnit_iff_ne_zero, det_fin_two]
    decide
  have hsq :
      IsSquareGramMatrix (gramCounterexampleFactorZMod3ᵀ * gramCounterexampleFactorZMod3) :=
    (isSquareGramMatrix_iff_exists_isUnit _).mpr ⟨gramCounterexampleFactorZMod3, hunit, rfl⟩
  refine ⟨hsq, hsq.isGramMatrix, fun hpd ↦ ?_⟩
  have hmin := hpd.leadingPrincipalMinor_isPositive 1 (by decide)
  have htwo :
      leadingPrincipalMinor (gramCounterexampleFactorZMod3ᵀ * gramCounterexampleFactorZMod3) 1
        (by decide) = 2 := by
    rw [leadingPrincipalMinor_one]
    decide
  rw [htwo] at hmin
  exact Field.not_isPositive_two_zmod_three hmin

/-- Over any definite field `F`, a matrix `M ∈ M_n(F)` is positive definite if and only if `M` is
a square Gram matrix and all of its proper leading principal minors (`k < n`) are positive. -/
theorem isFieldPosDef_iff_isSquareGramMatrix_and_proper_leadingPrincipalMinor_isPositive
    {n : ℕ} {F : Type*} [Field F] [Field.IsDefinite F]
    (M : Matrix (Fin n) (Fin n) F) :
    IsFieldPosDef M ↔
      IsSquareGramMatrix M ∧
        ∀ k (hk : k < n), Field.IsPositive (leadingPrincipalMinor M k hk.le) := by
  refine ⟨fun hM ↦ ⟨hM.isSquareGramMatrix, fun k hk ↦ hM.leadingPrincipalMinor_isPositive k hk.le⟩,
    fun ⟨hsq, hprop⟩ ↦ ?_⟩
  obtain ⟨A, hA_unit, rfl⟩ := (isSquareGramMatrix_iff_exists_isUnit M).mp hsq
  refine isFieldPosDef_of_leadingPrincipalMinor_isPositive hsq.isGramMatrix.isSymm fun k hk ↦ ?_
  rcases hk.lt_or_eq with hlt | rfl
  · exact hprop k hlt
  · have hdetA : A.det ≠ 0 :=
      isUnit_iff_ne_zero.mp ((isUnit_iff_isUnit_det A).mp hA_unit)
    rw [leadingPrincipalMinor_self, det_mul, det_transpose, ← pow_two]
    exact Field.isPositive_sq_of_ne_zero hdetA

/-- Over any definite field `F`, a matrix `M ∈ M_n(F)` is positive definite if and only if `M` is
a Gram matrix and all of its leading principal minors are positive. -/
theorem isFieldPosDef_iff_isGramMatrix_and_leadingPrincipalMinor_isPositive
    {n : ℕ} {F : Type*} [Field F] [Field.IsDefinite F]
    (M : Matrix (Fin n) (Fin n) F) :
    IsFieldPosDef M ↔
      IsGramMatrix M ∧ ∀ k (hk : k ≤ n), Field.IsPositive (leadingPrincipalMinor M k hk) :=
  ⟨fun hM ↦ ⟨hM.isGramMatrix, hM.leadingPrincipalMinor_isPositive⟩,
   fun ⟨hgram, hmin⟩ ↦ isFieldPosDef_of_leadingPrincipalMinor_isPositive hgram.isSymm hmin⟩

/-- Over any definite field `F`, a matrix `M ∈ M_n(F)` is positive definite if and only if
`M = Aᵀ * A` for some upper-triangular matrix `A ∈ M_n(F)` with linearly independent columns. -/
theorem isFieldPosDef_iff_exists_isUpperTriangular_gram
    {n : ℕ} {F : Type*} [Field F] [Field.IsDefinite F]
    (M : Matrix (Fin n) (Fin n) F) :
    IsFieldPosDef M ↔
      ∃ A : Matrix (Fin n) (Fin n) F,
        A.IsUpperTriangular ∧ LinearIndependent F Aᵀ ∧ M = Aᵀ * A := by
  constructor
  · intro hM
    obtain ⟨L, hL⟩ := hM.hasCholesky
    have hli : LinearIndependent F (Lᵀ)ᵀ.row :=
      linearIndependent_row_iff_isUnit.mpr (by simpa using hL.isUnit_factor)
    refine ⟨Lᵀ, hL.isLowerTriangular.transpose, hli, ?_⟩
    rw [transpose_transpose, ← hL.eq_mul_transpose]
  · rintro ⟨A, hAtri, hAli, rfl⟩
    have hA_unit : IsUnit A := by
      have hli_row : LinearIndependent F Aᵀ.row := hAli
      have hAt_unit : IsUnit Aᵀ := linearIndependent_row_iff_isUnit.mp hli_row
      rwa [isUnit_transpose] at hAt_unit
    have hdetA : A.det ≠ 0 :=
      isUnit_iff_ne_zero.mp ((isUnit_iff_isUnit_det A).mp hA_unit)
    have hdiag : ∀ i, Aᵀ i i ≠ 0 := by
      rw [det_of_isUpperTriangular hAtri, Finset.prod_ne_zero_iff] at hdetA
      exact fun i ↦ hdetA i (Finset.mem_univ i)
    have hsymm : (Aᵀ * A).IsSymm := by
      rw [IsSymm, transpose_mul, transpose_transpose]
    refine isFieldPosDef_of_leadingPrincipalMinor_isPositive hsymm fun k hk ↦ ?_
    exact leadingPrincipalMinor_isPositive_of_mul_transpose_of_isLowerTriangular
      hAtri.transpose hdiag (by rw [transpose_transpose]) k hk

end GramMatrices

/-! ### 4. Preservation under positive scalar multiples, anti-inverses, and Kronecker products -/

section PositiveProperties

/-- Scaling a matrix possessing a Cholesky decomposition over a definite field by a positive
scalar preserves the existence of a Cholesky decomposition. -/
theorem HasCholesky.smul {n : ℕ} {F : Type*} [Field F] [Field.IsDefinite F]
    {A : Matrix (Fin n) (Fin n) F} (hA : HasCholesky A) {r : F} (hr : Field.IsPositive r) :
    HasCholesky (r • A) := by
  obtain ⟨L, hL⟩ := hA
  let s : F := Field.posSqrt hr
  refine ⟨s • L, fun i j hij ↦ by simp [hL.isLowerTriangular hij], fun i ↦ ?_, ?_⟩
  · rw [Matrix.smul_apply, smul_eq_mul]
    exact (Field.posSqrt_isPositive hr).mul (hL.diag_isPositive i)
  · rw [transpose_smul, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
      Field.posSqrt_mul_self hr, ← hL.eq_mul_transpose]

/-- If `A` is positive definite over a definite field `F` and `r` is positive in `F`, then `r • A`
is positive definite. -/
theorem IsFieldPosDef.smul {n : ℕ} {F : Type*} [Field F] [Field.IsDefinite F]
    {A : Matrix (Fin n) (Fin n) F} (hA : IsFieldPosDef A) {r : F} (hr : Field.IsPositive r) :
    IsFieldPosDef (r • A) :=
  ⟨hA.isSymm.smul r, hA.hasCholesky.smul hr⟩

/-- If `L` is a Cholesky factor of `A`, then `exchangeMatrix n F * (L⁻¹)ᵀ * exchangeMatrix n F`
is a Cholesky factor of `antiInverse A`. -/
theorem IsCholeskyFactor.antiInverse {n : ℕ} {F : Type*} [Field F]
    {A L : Matrix (Fin n) (Fin n) F} (h : IsCholeskyFactor A L) :
    IsCholeskyFactor (antiInverse A) (exchangeMatrix n F * (L⁻¹)ᵀ * exchangeMatrix n F) := by
  let J : Matrix (Fin n) (Fin n) F := exchangeMatrix n F
  have hdiag_ne : ∀ i, L i i ≠ 0 := fun i ↦ (h.diag_isPositive i).ne_zero
  have hLinv_tri : L⁻¹.IsLowerTriangular :=
    IsLowerTriangular.inv_isLowerTriangular h.isLowerTriangular hdiag_ne
  have hLdet : IsUnit L.det := IsLowerTriangular.isUnit_det h.isLowerTriangular hdiag_ne
  refine ⟨exchangeMatrix_conj_isLowerTriangular hLinv_tri.transpose, fun i ↦ ?_, ?_⟩
  · rw [exchangeMatrix_conj_diag, transpose_apply,
      IsLowerTriangular.inv_apply_diag h.isLowerTriangular hdiag_ne i.rev]
    exact (h.diag_isPositive i.rev).inv
  · have hAinv : A⁻¹ = (L⁻¹)ᵀ * L⁻¹ := by
      rw [h.eq_mul_transpose]
      refine inv_eq_left_inv ?_
      calc
        (L⁻¹)ᵀ * L⁻¹ * (L * Lᵀ) = (L⁻¹)ᵀ * (L⁻¹ * L) * Lᵀ := by simp only [Matrix.mul_assoc]
        _ = (L⁻¹)ᵀ * Lᵀ := by rw [nonsing_inv_mul L hLdet, Matrix.mul_one]
        _ = (L * L⁻¹)ᵀ := (transpose_mul L L⁻¹).symm
        _ = 1 := by rw [mul_nonsing_inv L hLdet, transpose_one]
    rw [antiInverse_def, hAinv, exchangeMatrix_conj_transpose, transpose_transpose]
    calc
      J * ((L⁻¹)ᵀ * L⁻¹) * J = J * (L⁻¹)ᵀ * 1 * L⁻¹ * J := by
        simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = J * (L⁻¹)ᵀ * (J * J) * L⁻¹ * J := by rw [exchangeMatrix_mul_self]
      _ = (J * (L⁻¹)ᵀ * J) * (J * L⁻¹ * J) := by simp only [Matrix.mul_assoc]

/-- The anti-inverse of a matrix possessing a Cholesky decomposition also possesses a Cholesky
decomposition. -/
theorem HasCholesky.antiInverse {n : ℕ} {F : Type*} [Field F]
    {A : Matrix (Fin n) (Fin n) F} (hA : HasCholesky A) :
    HasCholesky (antiInverse A) := by
  obtain ⟨L, hL⟩ := hA
  exact ⟨_, hL.antiInverse⟩

/-- If `A` is positive definite over a definite field `F`, then its anti-inverse `antiInverse A`
is also positive definite. -/
theorem IsFieldPosDef.antiInverse {n : ℕ} {F : Type*} [Field F] [Field.IsDefinite F]
    {A : Matrix (Fin n) (Fin n) F} (hA : IsFieldPosDef A) :
    IsFieldPosDef (antiInverse A) :=
  ⟨IsSymm.antiInverse hA.isSymm, hA.hasCholesky.antiInverse⟩

/-- If `A = L * Lᵀ` and `B = M * Mᵀ` over a commutative semiring, then
`A ⊗ₖ B = (L ⊗ₖ M) * (L ⊗ₖ M)ᵀ`. -/
theorem kronecker_eq_mul_transpose {m n : ℕ} {R : Type*} [CommSemiring R]
    {A L : Matrix (Fin m) (Fin m) R} {B M : Matrix (Fin n) (Fin n) R}
    (hA : A = L * Lᵀ) (hB : B = M * Mᵀ) :
    A ⊗ₖ B = (L ⊗ₖ M) * (L ⊗ₖ M)ᵀ := by
  rw [hA, hB, mul_kronecker_mul, ← kroneckerMap_transpose]

/-- The Kronecker product of two square matrices `A ∈ M_m(R)` and `B ∈ M_n(R)`, reindexed via
`finProdFinEquiv` into a square `(m * n) × (m * n)` matrix. -/
def kroneckerFin {m n : ℕ} {R : Type*} [Mul R]
    (A : Matrix (Fin m) (Fin m) R) (B : Matrix (Fin n) (Fin n) R) :
    Matrix (Fin (m * n)) (Fin (m * n)) R :=
  (A ⊗ₖ B).submatrix finProdFinEquiv.symm finProdFinEquiv.symm

theorem kroneckerFin_def {m n : ℕ} {R : Type*} [Mul R]
    (A : Matrix (Fin m) (Fin m) R) (B : Matrix (Fin n) (Fin n) R) :
    kroneckerFin A B = (A ⊗ₖ B).submatrix finProdFinEquiv.symm finProdFinEquiv.symm :=
  rfl

@[simp, grind =]
theorem kroneckerFin_apply {m n : ℕ} {R : Type*} [Mul R]
    (A : Matrix (Fin m) (Fin m) R) (B : Matrix (Fin n) (Fin n) R)
    (i j : Fin (m * n)) :
    kroneckerFin A B i j =
      A (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm j).1 *
        B (finProdFinEquiv.symm i).2 (finProdFinEquiv.symm j).2 :=
  rfl

@[simp, grind =]
theorem kroneckerFin_transpose {m n : ℕ} {R : Type*} [Mul R]
    (A : Matrix (Fin m) (Fin m) R) (B : Matrix (Fin n) (Fin n) R) :
    (kroneckerFin A B)ᵀ = kroneckerFin Aᵀ Bᵀ := by
  rw [kroneckerFin_def, kroneckerFin_def, transpose_submatrix, kroneckerMap_transpose]

/-- The flattened Kronecker product distributes over matrix multiplication:
`kroneckerFin (A * B) (C * D) = kroneckerFin A C * kroneckerFin B D`. -/
theorem mul_kroneckerFin_mul {m n : ℕ} {R : Type*} [CommSemiring R]
    (A B : Matrix (Fin m) (Fin m) R) (C D : Matrix (Fin n) (Fin n) R) :
    kroneckerFin (A * B) (C * D) = kroneckerFin A C * kroneckerFin B D := by
  rw [kroneckerFin_def, kroneckerFin_def, kroneckerFin_def, mul_kronecker_mul,
    submatrix_mul_equiv]

/-- The flattened Kronecker product of two lower-triangular matrices is lower triangular. -/
theorem IsLowerTriangular.kroneckerFin {m n : ℕ} {R : Type*} [MulZeroClass R]
    {L : Matrix (Fin m) (Fin m) R} {M : Matrix (Fin n) (Fin n) R}
    (hL : L.IsLowerTriangular) (hM : M.IsLowerTriangular) :
    (kroneckerFin L M).IsLowerTriangular := by
  intro i j hij
  have hij_lt : i.val < j.val := Fin.lt_def.mp (OrderDual.toDual_lt_toDual.mp hij)
  let p := finProdFinEquiv.symm i
  let q := finProdFinEquiv.symm j
  have hi_eq : p.2.val + n * p.1.val = i.val :=
    congrArg Fin.val (finProdFinEquiv.apply_symm_apply i)
  have hj_eq : q.2.val + n * q.1.val = j.val :=
    congrArg Fin.val (finProdFinEquiv.apply_symm_apply j)
  have hpq : p.1.val ≤ q.1.val := by
    by_contra hgt
    have h1 : q.1.val + 1 ≤ p.1.val := Nat.succ_le_of_lt (Nat.lt_of_not_ge hgt)
    have h2 : n * q.1.val + n ≤ n * p.1.val := by
      simpa only [Nat.mul_add, Nat.mul_one] using Nat.mul_le_mul_left n h1
    have hq2 := q.2.isLt
    omega
  rw [kroneckerFin_apply]
  rcases lt_or_eq_of_le hpq with hlt1 | heq1
  · rw [show L p.1 q.1 = 0 from hL (OrderDual.toDual_lt_toDual.mpr (Fin.lt_def.mpr hlt1)),
      zero_mul]
  · have hlt2 : p.2.val < q.2.val := by
      rw [heq1] at hi_eq
      omega
    rw [show M p.2 q.2 = 0 from hM (OrderDual.toDual_lt_toDual.mpr (Fin.lt_def.mpr hlt2)),
      mul_zero]

/-- If `L` is a Cholesky factor of `A` and `M` is a Cholesky factor of `B`, then
`kroneckerFin L M` is a Cholesky factor of `kroneckerFin A B`. -/
theorem IsCholeskyFactor.kroneckerFin {m n : ℕ} {F : Type*} [Field F]
    {A L : Matrix (Fin m) (Fin m) F} {B M : Matrix (Fin n) (Fin n) F}
    (hA : IsCholeskyFactor A L) (hB : IsCholeskyFactor B M) :
    IsCholeskyFactor (kroneckerFin A B) (kroneckerFin L M) := by
  refine ⟨IsLowerTriangular.kroneckerFin hA.isLowerTriangular hB.isLowerTriangular, fun i ↦ ?_, ?_⟩
  · rw [kroneckerFin_apply]
    exact (hA.diag_isPositive _).mul (hB.diag_isPositive _)
  · rw [kroneckerFin_transpose, ← mul_kroneckerFin_mul, ← hA.eq_mul_transpose,
      ← hB.eq_mul_transpose]

/-- The flattened Kronecker product of two matrices possessing Cholesky decompositions also
possesses a Cholesky decomposition. -/
theorem HasCholesky.kroneckerFin {m n : ℕ} {F : Type*} [Field F]
    {A : Matrix (Fin m) (Fin m) F} {B : Matrix (Fin n) (Fin n) F}
    (hA : HasCholesky A) (hB : HasCholesky B) :
    HasCholesky (kroneckerFin A B) := by
  obtain ⟨L, hL⟩ := hA
  obtain ⟨M, hM⟩ := hB
  exact ⟨Papers.arxiv_2202_04012.Matrix.kroneckerFin L M, hL.kroneckerFin hM⟩

/-- The flattened Kronecker product of two positive-definite matrices over a definite field is
positive definite. -/
theorem IsFieldPosDef.kroneckerFin {m n : ℕ} {F : Type*} [Field F] [Field.IsDefinite F]
    {A : Matrix (Fin m) (Fin m) F} {B : Matrix (Fin n) (Fin n) F}
    (hA : IsFieldPosDef A) (hB : IsFieldPosDef B) :
    IsFieldPosDef (kroneckerFin A B) := by
  rw [isFieldPosDef_iff_hasCholesky] at hA hB ⊢
  exact hA.kroneckerFin hB

end PositiveProperties

end Matrix

end Papers.arxiv_2202_04012
