module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Joshua Cooper, Erin Hanna, and Hays Whitlatch, "Positive-Definite Matrices over Finite Fields",
arXiv:2202.04012 (v1), https://arxiv.org/abs/2202.04012. Original paper copyright (c) 2022 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.LinearAlgebra.Matrix.Block

import TauCeti.LinearAlgebra.Matrix.LDU
import TauCeti.LinearAlgebra.Matrix.Triangular

/-!
# Matrix Properties, Classical Positive-Definiteness, LDU Factorization, and Anti-Inverses

This module provides the field-independent matrix foundations used in the formalization of
Cooper, Hanna, and Whitlatch, *Positive-Definite Matrices over Finite Fields*
(`arXiv:2202.04012v1`). It covers:

1. Bilinear and Hermitian Frobenius inner products (`Matrix.frobeniusInner`,
   `Matrix.hermitianFrobeniusInner`) and classical positive-definite properties over `ℝ` and `ℂ`
   (`Matrix.PosDef.mul_of_commute`, `Matrix.PosDef.classical_properties`,
   `Matrix.PosDef.classical_further_properties`).
2. Leading principal submatrices and minors (`Matrix.leadingPrincipalSubmatrix`,
   `Matrix.leadingPrincipalMinor`) and their triangular multiplicativity laws.
3. Unit-triangular `LDU` factorization over fields: pivot ratios, existence, and uniqueness
   (`Matrix.diag_eq_div_leadingPrincipalMinor_of_ldu`,
   `Matrix.exists_ldu_iff_leadingPrincipalMinor_ne_zero`, `Matrix.ldu_unique`).
4. The exchange matrix (`Matrix.exchangeMatrix`), anti-inverse (`Matrix.antiInverse`), and
   lower-triangular submatrices and inverses (`Matrix.IsLowerTriangular.submatrix_of_strictMono`,
   `Matrix.IsLowerTriangular.inv_isLowerTriangular`, `Matrix.IsLowerTriangular.inv_apply_diag`).
5. The six classical characterizations of Hermitian positive-definite `n × n` matrices over `ℝ`
   and `ℂ` (`Matrix.IsHermitian.posDef_iff_dotProduct_mulVec_pos`,
   `Matrix.IsHermitian.posDef_iff_re_nonneg_and_eq_zero_imp`,
   `Matrix.IsHermitian.posDef_iff_exists_gram`,
   `Matrix.IsHermitian.posDef_iff_leadingPrincipalMinor_pos`,
   `Matrix.IsHermitian.posDef_iff_existsUnique_cholesky`, `Matrix.IsHermitian.posDef_tfae`).

## Main declarations

* `Matrix.frobeniusInner`, `Matrix.hermitianFrobeniusInner`
* `Matrix.PosSemidef.hermitianFrobeniusInner_nonneg`,
  `Matrix.PosDef.hermitianFrobeniusInner_nonneg`, `Matrix.PosDef.hermitianFrobeniusInner_pos`,
  `Matrix.PosDef.re_hermitianFrobeniusInner_pos`,
  `Matrix.PosDef.hermitianFrobeniusInner_eq_ofReal_re`, `Matrix.PosDef.frobeniusInner_pos`
* `Matrix.PosDef.mul_mul_self`, `Matrix.PosDef.mul_of_commute`,
  `Matrix.PosDef.toInnerProductSpace_inner_eq`, `Matrix.PosDef.classical_properties`,
  `Matrix.PosDef.classical_further_properties`
* `Matrix.leadingPrincipalSubmatrix`, `Matrix.leadingPrincipalMinor`
* `Matrix.leadingPrincipalMinor_eq_prod_of_ldu`, `Matrix.leadingPrincipalMinor_one_eq_of_ldu`,
  `Matrix.diag_eq_div_leadingPrincipalMinor_of_ldu`,
  `Matrix.exists_ldu_iff_leadingPrincipalMinor_ne_zero`, `Matrix.exists_ldu_of_isUnit_iff`,
  `Matrix.ldu_unique`, `Matrix.ldu_transpose_eq_of_isSymm`
* `Matrix.exchangeMatrix`, `Matrix.antiInverse`
* `Matrix.IsLowerTriangular.submatrix_of_strictMono`,
  `Matrix.IsLowerTriangular.submatrix_succAbove`, `Matrix.IsLowerTriangular.isUnit_det`,
  `Matrix.IsLowerTriangular.inv_isLowerTriangular`, `Matrix.IsLowerTriangular.inv_apply_diag`
* `Matrix.IsHermitian.posDef_iff_dotProduct_mulVec_pos`,
  `Matrix.IsHermitian.posDef_iff_re_nonneg_and_eq_zero_imp`,
  `Matrix.IsHermitian.posDef_iff_exists_gram`,
  `Matrix.IsHermitian.posDef_iff_leadingPrincipalMinor_pos`,
  `Matrix.IsHermitian.posDef_iff_existsUnique_cholesky`, `Matrix.IsHermitian.posDef_tfae`

## Source correspondence

From `main.tex` (`arXiv:2202.04012v1`):

* Section 1, Definition 2 (L197–207) -> `Matrix.IsHermitian.posDef_iff_dotProduct_mulVec_pos`,
  `Matrix.IsHermitian.posDef_iff_re_nonneg_and_eq_zero_imp`,
  `Matrix.IsHermitian.posDef_iff_exists_gram`,
  `Matrix.IsHermitian.posDef_iff_leadingPrincipalMinor_pos`,
  `Matrix.IsHermitian.posDef_iff_existsUnique_cholesky`, `Matrix.IsHermitian.posDef_tfae`,
  `Matrix.PosDef.toInnerProductSpace_inner_eq`
* Section 1, Classical properties list (L210–220) -> `Matrix.PosDef.mul_of_commute`,
  `Matrix.PosDef.classical_further_properties`, `Matrix.PosDef.classical_properties`,
  `Matrix.PosDef.mul_mul_self`, `Matrix.PosDef.hermitianFrobeniusInner_nonneg`
* Section 2 and Appendix, Lemma 3 ->
  `Matrix.leadingPrincipalMinor_eq_prod_of_ldu`, `Matrix.leadingPrincipalMinor_one_eq_of_ldu`,
  `Matrix.diag_eq_div_leadingPrincipalMinor_of_ldu`
* Section 2, Theorem 3 (Horn–Johnson Corollary 3.5.5) ->
  `Matrix.exists_ldu_iff_leadingPrincipalMinor_ne_zero`, `Matrix.exists_ldu_of_isUnit_iff`,
  `Matrix.ldu_unique`, `Matrix.ldu_transpose_eq_of_isSymm`
* Section 3, Theorem 5 ->
  `Matrix.PosDef.classical_properties`, `Matrix.PosDef.hermitianFrobeniusInner_pos`,
  `Matrix.PosDef.mul_mul_self`
* Section 4, Definition 8 (anti-inverse) -> `Matrix.exchangeMatrix`, `Matrix.antiInverse`
* Section 4, Lemma 6 (principal submatrices of lower-triangular matrices) ->
  `Matrix.IsLowerTriangular.submatrix_of_strictMono`,
  `Matrix.IsLowerTriangular.submatrix_succAbove`
-/

@[expose] public section

open scoped Matrix ComplexOrder Kronecker

namespace Papers.arxiv_2202_04012

namespace Matrix

open _root_.Matrix

/-! ### 1. Frobenius inner products and classical Hermitian positive-definite properties -/

section FrobeniusInner

variable {m n R : Type*} [Fintype m] [Fintype n]

/-- The bilinear Frobenius inner product `∑ i, ∑ j, A i j * B i j` of two `m × n` matrices over a
semiring `R`. -/
def frobeniusInner [Semiring R] (A B : Matrix m n R) : R :=
  ∑ i, ∑ j, A i j * B i j

theorem frobeniusInner_def [Semiring R] (A B : Matrix m n R) :
    frobeniusInner A B = ∑ i, ∑ j, A i j * B i j :=
  rfl

/-- The bilinear Frobenius inner product `frobeniusInner A B` equals `(Aᵀ * B).trace`. -/
theorem frobeniusInner_eq_trace_transpose_mul [Semiring R] (A B : Matrix m n R) :
    frobeniusInner A B = (Aᵀ * B).trace := by
  simp only [frobeniusInner_def, trace, diag_apply, Matrix.mul_apply, transpose_apply]
  exact Finset.sum_comm

@[simp, grind =]
theorem frobeniusInner_zero_left [Semiring R] (B : Matrix m n R) :
    frobeniusInner (0 : Matrix m n R) B = 0 := by
  simp [frobeniusInner_def]

@[simp, grind =]
theorem frobeniusInner_zero_right [Semiring R] (A : Matrix m n R) :
    frobeniusInner A 0 = 0 := by
  simp [frobeniusInner_def]

theorem frobeniusInner_add_left [Semiring R] (A₁ A₂ B : Matrix m n R) :
    frobeniusInner (A₁ + A₂) B = frobeniusInner A₁ B + frobeniusInner A₂ B := by
  simp only [frobeniusInner_def, Matrix.add_apply, add_mul, Finset.sum_add_distrib]

theorem frobeniusInner_add_right [Semiring R] (A B₁ B₂ : Matrix m n R) :
    frobeniusInner A (B₁ + B₂) = frobeniusInner A B₁ + frobeniusInner A B₂ := by
  simp only [frobeniusInner_def, Matrix.add_apply, mul_add, Finset.sum_add_distrib]

@[simp, grind =]
theorem frobeniusInner_transpose [Semiring R] (A B : Matrix m n R) :
    frobeniusInner Aᵀ Bᵀ = frobeniusInner A B := by
  simp only [frobeniusInner_def, transpose_apply]
  exact Finset.sum_comm

theorem frobeniusInner_comm [CommSemiring R] (A B : Matrix m n R) :
    frobeniusInner A B = frobeniusInner B A := by
  simp only [frobeniusInner_def, mul_comm]

/-- The Hermitian Frobenius inner product `(Aᴴ * B).trace` of two `m × n` matrices over a
semiring with star operation. -/
def hermitianFrobeniusInner [Semiring R] [Star R] (A B : Matrix m n R) : R :=
  (Aᴴ * B).trace

theorem hermitianFrobeniusInner_def [Semiring R] [Star R] (A B : Matrix m n R) :
    hermitianFrobeniusInner A B = (Aᴴ * B).trace :=
  rfl

/-- The Hermitian Frobenius inner product equals `∑ i, ∑ j, star (A i j) * B i j`. -/
theorem hermitianFrobeniusInner_eq_sum [Semiring R] [Star R] (A B : Matrix m n R) :
    hermitianFrobeniusInner A B = ∑ i, ∑ j, star (A i j) * B i j := by
  simp only [hermitianFrobeniusInner_def, trace, diag_apply, Matrix.mul_apply, conjTranspose_apply]
  exact Finset.sum_comm

@[simp, grind =]
theorem hermitianFrobeniusInner_zero_left [Semiring R] [StarRing R] (B : Matrix m n R) :
    hermitianFrobeniusInner (0 : Matrix m n R) B = 0 := by
  simp [hermitianFrobeniusInner_def]

@[simp, grind =]
theorem hermitianFrobeniusInner_zero_right [Semiring R] [StarRing R] (A : Matrix m n R) :
    hermitianFrobeniusInner A 0 = 0 := by
  simp [hermitianFrobeniusInner_def]

@[simp, grind =]
theorem hermitianFrobeniusInner_eq_frobeniusInner [Semiring R] [Star R] [TrivialStar R]
    (A B : Matrix m n R) :
    hermitianFrobeniusInner A B = frobeniusInner A B := by
  simp only [hermitianFrobeniusInner_eq_sum, frobeniusInner_def, star_trivial]

/-- For a Hermitian matrix `A`, `hermitianFrobeniusInner A B = (A * B).trace`. -/
theorem hermitianFrobeniusInner_eq_trace_mul [Semiring R] [Star R] {A B : Matrix n n R}
    (hA : A.IsHermitian) :
    hermitianFrobeniusInner A B = (A * B).trace := by
  rw [hermitianFrobeniusInner_def, hA.eq]

end FrobeniusInner

section ClassicalPosDef

private lemma trace_hermitian_mul_eq_sum_eigenvalues {n 𝕜 : Type*} [Fintype n] [DecidableEq n]
    [RCLike 𝕜] {A : Matrix n n 𝕜} (hA : A.IsHermitian) (B : Matrix n n 𝕜) :
    hermitianFrobeniusInner A B =
      ∑ i, (hA.eigenvalues i : 𝕜) *
        ((hA.eigenvectorUnitary : Matrix n n 𝕜)ᴴ * B *
          (hA.eigenvectorUnitary : Matrix n n 𝕜)) i i := by
  let U : Matrix n n 𝕜 := hA.eigenvectorUnitary
  let d : n → 𝕜 := RCLike.ofReal ∘ hA.eigenvalues
  have hspec : A = U * diagonal d * Uᴴ := by
    simpa only [Unitary.conjStarAlgAut_apply, Unitary.coe_star, star_eq_conjTranspose] using
      hA.spectral_theorem
  rw [hermitianFrobeniusInner_eq_trace_mul hA]
  conv_lhs => rw [hspec]
  have hcyc : (U * diagonal d * Uᴴ * B).trace = (diagonal d * (Uᴴ * B * U)).trace := by
    calc
      (U * diagonal d * Uᴴ * B).trace
          = (U * (diagonal d * Uᴴ * B)).trace := by simp only [Matrix.mul_assoc]
      _ = ((diagonal d * Uᴴ * B) * U).trace := trace_mul_comm _ _
      _ = (diagonal d * (Uᴴ * B * U)).trace := by simp only [Matrix.mul_assoc]
  rw [hcyc, trace]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [diag_apply, diagonal_mul, d, U, Function.comp_apply]

/-- The Hermitian Frobenius inner product of two positive-semidefinite matrices over `ℝ` or `ℂ` is
nonnegative in the standard `RCLike` partial order. -/
theorem PosSemidef.hermitianFrobeniusInner_nonneg {n 𝕜 : Type*} [Fintype n] [RCLike 𝕜]
    {A B : Matrix n n 𝕜} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ hermitianFrobeniusInner A B := by
  classical
  rw [trace_hermitian_mul_eq_sum_eigenvalues hA.isHermitian B]
  let C : Matrix n n 𝕜 :=
    (hA.isHermitian.eigenvectorUnitary : Matrix n n 𝕜)ᴴ * B *
      (hA.isHermitian.eigenvectorUnitary : Matrix n n 𝕜)
  have hC : C.PosSemidef := hB.conjTranspose_mul_mul_same _
  rw [RCLike.nonneg_iff]
  refine ⟨?_, ?_⟩
  · rw [map_sum]
    refine Finset.sum_nonneg fun i _ ↦ ?_
    rw [RCLike.re_ofReal_mul]
    exact mul_nonneg (hA.eigenvalues_nonneg i) (RCLike.nonneg_iff.mp hC.diag_nonneg).1
  · rw [map_sum]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [RCLike.im_ofReal_mul, (RCLike.nonneg_iff.mp hC.diag_nonneg).2, mul_zero]

/-- The Hermitian Frobenius inner product of two positive-definite matrices over `ℝ` or `ℂ` is
nonnegative (including for empty index types). -/
theorem PosDef.hermitianFrobeniusInner_nonneg {n 𝕜 : Type*} [Fintype n] [RCLike 𝕜]
    {A B : Matrix n n 𝕜} (hA : A.PosDef) (hB : B.PosDef) :
    0 ≤ hermitianFrobeniusInner A B :=
  PosSemidef.hermitianFrobeniusInner_nonneg hA.posSemidef hB.posSemidef

/-- The Hermitian Frobenius inner product of two positive-definite matrices over `ℝ` or `ℂ` on a
nonempty finite index type is strictly positive in the `RCLike` partial order. -/
theorem PosDef.hermitianFrobeniusInner_pos {n 𝕜 : Type*} [Fintype n] [Nonempty n] [RCLike 𝕜]
    {A B : Matrix n n 𝕜} (hA : A.PosDef) (hB : B.PosDef) :
    0 < hermitianFrobeniusInner A B := by
  classical
  rw [trace_hermitian_mul_eq_sum_eigenvalues hA.isHermitian B]
  let U := hA.isHermitian.eigenvectorUnitary
  let C : Matrix n n 𝕜 := (U : Matrix n n 𝕜)ᴴ * B * (U : Matrix n n 𝕜)
  have hC : C.PosDef :=
    hB.conjTranspose_mul_mul_same (mulVec_injective_of_isUnit (Unitary.isUnit_coe (U := U)))
  rw [RCLike.pos_iff]
  refine ⟨?_, ?_⟩
  · rw [map_sum]
    refine Finset.sum_pos (fun i _ ↦ ?_) Finset.univ_nonempty
    rw [RCLike.re_ofReal_mul]
    exact mul_pos (hA.eigenvalues_pos i) (RCLike.pos_iff.mp hC.diag_pos).1
  · rw [map_sum]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [RCLike.im_ofReal_mul, (RCLike.pos_iff.mp hC.diag_pos).2, mul_zero]

/-- The real part of the Hermitian Frobenius inner product of two positive-definite matrices on a
nonempty finite index type is strictly positive. -/
theorem PosDef.re_hermitianFrobeniusInner_pos {n 𝕜 : Type*} [Fintype n] [Nonempty n] [RCLike 𝕜]
    {A B : Matrix n n 𝕜} (hA : A.PosDef) (hB : B.PosDef) :
    0 < RCLike.re (hermitianFrobeniusInner A B) :=
  (RCLike.pos_iff.mp (PosDef.hermitianFrobeniusInner_pos hA hB)).1

/-- The Hermitian Frobenius inner product of two positive-definite matrices over `ℝ` or `ℂ` is
real. -/
theorem PosDef.hermitianFrobeniusInner_eq_ofReal_re {n 𝕜 : Type*} [Fintype n] [RCLike 𝕜]
    {A B : Matrix n n 𝕜} (hA : A.PosDef) (hB : B.PosDef) :
    hermitianFrobeniusInner A B = (RCLike.re (hermitianFrobeniusInner A B) : 𝕜) := by
  have him : RCLike.im (hermitianFrobeniusInner A B) = 0 :=
    (RCLike.nonneg_iff.mp (PosDef.hermitianFrobeniusInner_nonneg hA hB)).2
  exact (RCLike.conj_eq_iff_re.mp (RCLike.conj_eq_iff_im.mpr him)).symm

/-- The bilinear Frobenius inner product of two real positive-definite matrices on a nonempty
finite index type is strictly positive. -/
theorem PosDef.frobeniusInner_pos {n : Type*} [Fintype n] [Nonempty n]
    {A B : Matrix n n ℝ} (hA : A.PosDef) (hB : B.PosDef) :
    0 < frobeniusInner A B := by
  simpa only [hermitianFrobeniusInner_eq_frobeniusInner] using
    PosDef.hermitianFrobeniusInner_pos hA hB

/-- If `A` and `B` are positive-definite matrices over a partially ordered star-ring, then
`A * B * A` is positive definite. -/
theorem PosDef.mul_mul_self {n R : Type*} [Fintype n] [Ring R] [PartialOrder R] [StarRing R]
    {A B : Matrix n n R} (hA : A.PosDef) (hB : B.PosDef) :
    (A * B * A).PosDef := by
  simpa only [hA.isHermitian.eq] using hB.conjTranspose_mul_mul_same hA.mulVec_injective

/-- The inner product induced by a positive-definite matrix `A` via `Matrix.toInnerProductSpace`
(with the norm `Matrix.toNormedAddCommGroup`) evaluates to `star x ⬝ᵥ (A *ᵥ y)`. -/
theorem PosDef.toInnerProductSpace_inner_eq {n 𝕜 : Type*} [Fintype n] [RCLike 𝕜]
    {A : Matrix n n 𝕜} (hA : A.PosDef) (x y : n → 𝕜) :
    @inner 𝕜 (n → 𝕜) (A.toInnerProductSpace hA.posSemidef).toInner x y = star x ⬝ᵥ (A *ᵥ y) :=
  dotProduct_comm (A *ᵥ y) (star x)

/-- Classical properties of positive-definite Hermitian matrices `A` and `B` over `ℝ` or `ℂ` on a
nonempty finite index type: (1) all eigenvalues are positive; (2) the associated Hermitian form is
strictly positive on nonzero vectors (and induces an inner product via
`Matrix.toInnerProductSpace` and `Matrix.toNormedAddCommGroup`); (3) every principal submatrix is
positive definite; (4) `A⁻¹` is positive definite; (5) `A + B` is positive definite; (6) `A * B * A`
and `B * A * B` are positive definite; and (7) the Hadamard product `A ⊙ B` is positive definite
and the Hermitian Frobenius inner product `hermitianFrobeniusInner A B` is positive. -/
theorem PosDef.classical_properties {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    [RCLike 𝕜] {A B : Matrix n n 𝕜} (hA : A.PosDef) (hB : B.PosDef) :
    (∀ i, 0 < hA.isHermitian.eigenvalues i) ∧
    (∀ x : n → 𝕜, x ≠ 0 → 0 < star x ⬝ᵥ (A *ᵥ x)) ∧
    (∀ S : Finset n, (A.submatrix (Subtype.val : S → n) Subtype.val).PosDef) ∧
    A⁻¹.PosDef ∧
    (A + B).PosDef ∧
    ((A * B * A).PosDef ∧ (B * A * B).PosDef) ∧
    ((A ⊙ B).PosDef ∧ 0 < hermitianFrobeniusInner A B) :=
  ⟨hA.eigenvalues_pos,
   fun _ hx ↦ hA.dotProduct_mulVec_pos hx,
   fun _ ↦ hA.submatrix Subtype.val_injective,
   hA.inv,
   hA.add hB,
   ⟨PosDef.mul_mul_self hA hB, PosDef.mul_mul_self hB hA⟩,
   ⟨hA.hadamard hB, PosDef.hermitianFrobeniusInner_pos hA hB⟩⟩

section CommutingProduct
open scoped MatrixOrder

/-- If `A` and `B` are commuting positive-definite matrices over `ℝ` or `ℂ`, then `A * B` is
positive definite. -/
theorem PosDef.mul_of_commute {n 𝕜 : Type*} [Fintype n] [RCLike 𝕜]
    {A B : Matrix n n 𝕜} (hA : A.PosDef) (hB : B.PosDef) (hcomm : Commute A B) :
    (A * B).PosDef := by
  classical
  exact (Matrix.nonneg_iff_posSemidef.mp
    (hcomm.mul_nonneg hA.posSemidef.nonneg hB.posSemidef.nonneg)).posDef_iff_isUnit.mpr
    (hA.isUnit.mul hB.isUnit)

end CommutingProduct

/-- Further classical properties of positive-definite Hermitian matrices `A` and `B` over `ℝ` or
`ℂ`: `A` is invertible, `r • A` is positive definite for `0 < r`, `A * B` is positive definite when
`A` and `B` commute, `A ⊗ₖ B` is positive definite, and `0 ≤ hermitianFrobeniusInner A B`. -/
theorem PosDef.classical_further_properties {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜]
    {A B : Matrix n n 𝕜} (hA : A.PosDef) (hB : B.PosDef) :
    IsUnit A ∧ (∀ r : ℝ, 0 < r → (r • A).PosDef) ∧ (Commute A B → (A * B).PosDef) ∧
    (A ⊗ₖ B).PosDef ∧ 0 ≤ hermitianFrobeniusInner A B :=
  ⟨hA.isUnit, fun _ hr ↦ hA.smul hr, PosDef.mul_of_commute hA hB, hA.kronecker hB,
   PosDef.hermitianFrobeniusInner_nonneg hA hB⟩

end ClassicalPosDef

/-! ### 2. Leading principal submatrices and minors -/

section LeadingPrincipal

variable {n : ℕ} {R : Type*}

/-- The leading `k × k` principal submatrix of an `n × n` matrix `A`, indexed via
`Fin.castLE hk`. -/
def leadingPrincipalSubmatrix (A : Matrix (Fin n) (Fin n) R) (k : ℕ) (hk : k ≤ n) :
    Matrix (Fin k) (Fin k) R :=
  A.submatrix (Fin.castLE hk) (Fin.castLE hk)

theorem leadingPrincipalSubmatrix_def (A : Matrix (Fin n) (Fin n) R) (k : ℕ) (hk : k ≤ n) :
    leadingPrincipalSubmatrix A k hk = A.submatrix (Fin.castLE hk) (Fin.castLE hk) :=
  rfl

@[simp, grind =]
theorem leadingPrincipalSubmatrix_apply (A : Matrix (Fin n) (Fin n) R) (k : ℕ) (hk : k ≤ n)
    (i j : Fin k) :
    leadingPrincipalSubmatrix A k hk i j = A (Fin.castLE hk i) (Fin.castLE hk j) :=
  rfl

@[simp, grind =]
theorem leadingPrincipalSubmatrix_self (A : Matrix (Fin n) (Fin n) R) (hn : n ≤ n := le_rfl) :
    leadingPrincipalSubmatrix A n hn = A := by
  ext i j
  simp [leadingPrincipalSubmatrix_apply]

@[simp, grind =]
theorem leadingPrincipalSubmatrix_transpose (A : Matrix (Fin n) (Fin n) R) (k : ℕ) (hk : k ≤ n) :
    leadingPrincipalSubmatrix Aᵀ k hk = (leadingPrincipalSubmatrix A k hk)ᵀ :=
  rfl

/-- Every leading principal submatrix of a symmetric matrix is symmetric. -/
theorem IsSymm.leadingPrincipalSubmatrix {A : Matrix (Fin n) (Fin n) R} (hA : A.IsSymm)
    (k : ℕ) (hk : k ≤ n) :
    (leadingPrincipalSubmatrix A k hk).IsSymm := by
  rw [IsSymm, ← leadingPrincipalSubmatrix_transpose, hA.eq]

@[simp, grind =]
theorem leadingPrincipalSubmatrix_diagonal [Zero R] (d : Fin n → R) (k : ℕ) (hk : k ≤ n) :
    leadingPrincipalSubmatrix (diagonal d) k hk = diagonal (d ∘ Fin.castLE hk) := by
  ext i j
  simp [leadingPrincipalSubmatrix_apply, diagonal_apply]

@[simp, grind =]
theorem leadingPrincipalSubmatrix_one [Zero R] [One R] (k : ℕ) (hk : k ≤ n) :
    leadingPrincipalSubmatrix (1 : Matrix (Fin n) (Fin n) R) k hk = 1 := by
  ext i j
  simp [leadingPrincipalSubmatrix_apply, Matrix.one_apply]

@[simp, grind =]
theorem leadingPrincipalSubmatrix_smul {S : Type*} [SMul S R] (c : S)
    (A : Matrix (Fin n) (Fin n) R) (k : ℕ) (hk : k ≤ n) :
    leadingPrincipalSubmatrix (c • A) k hk = c • leadingPrincipalSubmatrix A k hk :=
  rfl

private lemma leadingPrincipalSubmatrix_mul_of_tail_zero [NonUnitalNonAssocSemiring R]
    {A B : Matrix (Fin n) (Fin n) R} (k : ℕ) (hk : k ≤ n)
    (h : ∀ (i j : Fin k) (l : Fin n), k ≤ l.val →
      A (Fin.castLE hk i) l * B l (Fin.castLE hk j) = 0) :
    leadingPrincipalSubmatrix (A * B) k hk =
      leadingPrincipalSubmatrix A k hk * leadingPrincipalSubmatrix B k hk := by
  ext i j
  rw [leadingPrincipalSubmatrix_apply, Matrix.mul_apply, Matrix.mul_apply]
  have hvanish : ∀ l ∈ (Finset.univ : Finset (Fin n)),
      l ∉ Finset.univ.image (Fin.castLE hk) →
      A (Fin.castLE hk i) l * B l (Fin.castLE hk j) = 0 := by
    intro l _ hl
    refine h i j l ?_
    by_contra hlt
    exact hl (Finset.mem_image.2 ⟨⟨l.val, Nat.lt_of_not_ge hlt⟩, Finset.mem_univ _, by ext; rfl⟩)
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (Fin.castLE hk))) hvanish,
    Finset.sum_image fun _ _ _ _ heq ↦ Fin.castLE_injective hk heq]
  rfl

/-- Left multiplication by a lower-triangular matrix commutes with taking leading principal
submatrices. -/
theorem leadingPrincipalSubmatrix_mul_of_isLowerTriangular [NonUnitalNonAssocSemiring R]
    {L : Matrix (Fin n) (Fin n) R} (hL : L.IsLowerTriangular) (A : Matrix (Fin n) (Fin n) R)
    (k : ℕ) (hk : k ≤ n) :
    leadingPrincipalSubmatrix (L * A) k hk =
      leadingPrincipalSubmatrix L k hk * leadingPrincipalSubmatrix A k hk :=
  leadingPrincipalSubmatrix_mul_of_tail_zero k hk fun i _ _ hl ↦ by
    rw [show L (Fin.castLE hk i) _ = 0 from hL (Fin.lt_def.mpr (lt_of_lt_of_le i.isLt hl)),
      zero_mul]

/-- Right multiplication by an upper-triangular matrix commutes with taking leading principal
submatrices. -/
theorem leadingPrincipalSubmatrix_mul_of_isUpperTriangular [NonUnitalNonAssocSemiring R]
    (A : Matrix (Fin n) (Fin n) R) {U : Matrix (Fin n) (Fin n) R} (hU : U.IsUpperTriangular)
    (k : ℕ) (hk : k ≤ n) :
    leadingPrincipalSubmatrix (A * U) k hk =
      leadingPrincipalSubmatrix A k hk * leadingPrincipalSubmatrix U k hk :=
  leadingPrincipalSubmatrix_mul_of_tail_zero k hk fun _ j _ hl ↦ by
    rw [show U _ (Fin.castLE hk j) = 0 from hU (Fin.lt_def.mpr (lt_of_lt_of_le j.isLt hl)),
      mul_zero]

/-- Every leading principal submatrix of a lower-triangular matrix is lower triangular. -/
theorem IsLowerTriangular.leadingPrincipalSubmatrix [Zero R] {L : Matrix (Fin n) (Fin n) R}
    (hL : L.IsLowerTriangular) (k : ℕ) (hk : k ≤ n) :
    (leadingPrincipalSubmatrix L k hk).IsLowerTriangular :=
  fun _ _ hij ↦ hL (OrderDual.toDual_lt_toDual.mpr
    (Fin.lt_def.mpr (Fin.lt_def.mp (OrderDual.toDual_lt_toDual.mp hij))))

/-- Every leading principal submatrix of an upper-triangular matrix is upper triangular. -/
theorem IsUpperTriangular.leadingPrincipalSubmatrix [Zero R] {U : Matrix (Fin n) (Fin n) R}
    (hU : U.IsUpperTriangular) (k : ℕ) (hk : k ≤ n) :
    (leadingPrincipalSubmatrix U k hk).IsUpperTriangular :=
  fun _ _ hij ↦ hU (Fin.lt_def.mpr (Fin.lt_def.mp hij))

section Minor

variable [CommRing R]

/-- The `k`-th leading principal minor of an `n × n` matrix `A`, defined as the determinant of its
leading `k × k` principal submatrix. -/
def leadingPrincipalMinor (A : Matrix (Fin n) (Fin n) R) (k : ℕ) (hk : k ≤ n) : R :=
  (leadingPrincipalSubmatrix A k hk).det

theorem leadingPrincipalMinor_def (A : Matrix (Fin n) (Fin n) R) (k : ℕ) (hk : k ≤ n) :
    leadingPrincipalMinor A k hk = (leadingPrincipalSubmatrix A k hk).det :=
  rfl

@[simp, grind =]
theorem leadingPrincipalMinor_zero (A : Matrix (Fin n) (Fin n) R) (h0 : 0 ≤ n := Nat.zero_le n) :
    leadingPrincipalMinor A 0 h0 = 1 := by
  rw [leadingPrincipalMinor_def, det_isEmpty]

@[simp, grind =]
theorem leadingPrincipalMinor_one (A : Matrix (Fin n) (Fin n) R) (h1 : 1 ≤ n) :
    leadingPrincipalMinor A 1 h1 = A ⟨0, h1⟩ ⟨0, h1⟩ := by
  rw [leadingPrincipalMinor_def, det_fin_one, leadingPrincipalSubmatrix_apply]
  rfl

@[simp, grind =]
theorem leadingPrincipalMinor_self (A : Matrix (Fin n) (Fin n) R) (hn : n ≤ n := le_rfl) :
    leadingPrincipalMinor A n hn = A.det := by
  rw [leadingPrincipalMinor_def, leadingPrincipalSubmatrix_self]

@[simp, grind =]
theorem leadingPrincipalMinor_transpose (A : Matrix (Fin n) (Fin n) R) (k : ℕ) (hk : k ≤ n) :
    leadingPrincipalMinor Aᵀ k hk = leadingPrincipalMinor A k hk := by
  rw [leadingPrincipalMinor_def, leadingPrincipalSubmatrix_transpose, det_transpose,
    leadingPrincipalMinor_def]

@[simp, grind =]
theorem leadingPrincipalMinor_diagonal (d : Fin n → R) (k : ℕ) (hk : k ≤ n) :
    leadingPrincipalMinor (diagonal d) k hk = ∏ i : Fin k, d (Fin.castLE hk i) := by
  rw [leadingPrincipalMinor_def, leadingPrincipalSubmatrix_diagonal, det_diagonal]
  rfl

/-- Scaling a matrix by `c` scales its `k`-th leading principal minor by `c ^ k`. -/
theorem leadingPrincipalMinor_smul (c : R) (A : Matrix (Fin n) (Fin n) R) (k : ℕ) (hk : k ≤ n) :
    leadingPrincipalMinor (c • A) k hk = c ^ k * leadingPrincipalMinor A k hk := by
  rw [leadingPrincipalMinor_def, leadingPrincipalSubmatrix_smul, det_smul, Fintype.card_fin,
    leadingPrincipalMinor_def]

/-- Left multiplication by a lower-triangular matrix multiplies leading principal minors. -/
theorem leadingPrincipalMinor_mul_of_isLowerTriangular {L : Matrix (Fin n) (Fin n) R}
    (hL : L.IsLowerTriangular) (A : Matrix (Fin n) (Fin n) R) (k : ℕ) (hk : k ≤ n) :
    leadingPrincipalMinor (L * A) k hk =
      leadingPrincipalMinor L k hk * leadingPrincipalMinor A k hk := by
  rw [leadingPrincipalMinor_def, leadingPrincipalSubmatrix_mul_of_isLowerTriangular hL A k hk,
    det_mul, leadingPrincipalMinor_def, leadingPrincipalMinor_def]

/-- Right multiplication by an upper-triangular matrix multiplies leading principal minors. -/
theorem leadingPrincipalMinor_mul_of_isUpperTriangular (A : Matrix (Fin n) (Fin n) R)
    {U : Matrix (Fin n) (Fin n) R} (hU : U.IsUpperTriangular) (k : ℕ) (hk : k ≤ n) :
    leadingPrincipalMinor (A * U) k hk =
      leadingPrincipalMinor A k hk * leadingPrincipalMinor U k hk := by
  rw [leadingPrincipalMinor_def, leadingPrincipalSubmatrix_mul_of_isUpperTriangular A hU k hk,
    det_mul, leadingPrincipalMinor_def, leadingPrincipalMinor_def]

end Minor

end LeadingPrincipal

/-! ### 3. LDU factorization, pivots, existence, and uniqueness -/

section LDUFactorization

variable {n : ℕ}

/-- If `A = L * diagonal d * U` with unit lower-triangular `L` and unit upper-triangular `U`, then
the `k`-th leading principal minor of `A` is the product of the first `k` entries of `d`. -/
theorem leadingPrincipalMinor_eq_prod_of_ldu {R : Type*} [CommRing R]
    {A L U : Matrix (Fin n) (Fin n) R} {d : Fin n → R}
    (hL : L.IsLowerTriangular) (hLdiag : ∀ i, L i i = 1)
    (hU : U.IsUpperTriangular) (hUdiag : ∀ i, U i i = 1)
    (hA : A = L * diagonal d * U) (k : ℕ) (hk : k ≤ n) :
    leadingPrincipalMinor A k hk = ∏ i : Fin k, d (Fin.castLE hk i) := by
  rw [hA, leadingPrincipalMinor_mul_of_isUpperTriangular _ hU k hk,
    leadingPrincipalMinor_mul_of_isLowerTriangular hL _ k hk, leadingPrincipalMinor_diagonal]
  have hLdet : leadingPrincipalMinor L k hk = 1 := by
    rw [leadingPrincipalMinor_def,
      det_of_isLowerTriangular _ (IsLowerTriangular.leadingPrincipalSubmatrix hL k hk)]
    exact Finset.prod_eq_one fun i _ ↦ hLdiag (Fin.castLE hk i)
  have hUdet : leadingPrincipalMinor U k hk = 1 := by
    rw [leadingPrincipalMinor_def,
      det_of_isUpperTriangular (IsUpperTriangular.leadingPrincipalSubmatrix hU k hk)]
    exact Finset.prod_eq_one fun i _ ↦ hUdiag (Fin.castLE hk i)
  rw [hLdet, hUdet, one_mul, mul_one]

/-- For an `LDU` factorization `A = L * diagonal d * U` of an `n × n` matrix with `1 ≤ n`, the
first leading principal minor equals both `d 0` and `A 0 0`. -/
theorem leadingPrincipalMinor_one_eq_of_ldu {R : Type*} [CommRing R]
    {A L U : Matrix (Fin n) (Fin n) R} {d : Fin n → R}
    (hL : L.IsLowerTriangular) (hLdiag : ∀ i, L i i = 1)
    (hU : U.IsUpperTriangular) (hUdiag : ∀ i, U i i = 1)
    (hA : A = L * diagonal d * U) (h1 : 1 ≤ n) :
    leadingPrincipalMinor A 1 h1 = d ⟨0, h1⟩ ∧
      leadingPrincipalMinor A 1 h1 = A ⟨0, h1⟩ ⟨0, h1⟩ := by
  refine ⟨?_, leadingPrincipalMinor_one A h1⟩
  rw [leadingPrincipalMinor_eq_prod_of_ldu hL hLdiag hU hUdiag hA 1 h1, Fin.prod_univ_one]
  rfl

/-- In an `LDU` factorization `A = L * diagonal d * U` over a field `F`, whenever the `k`-th
leading principal minor is nonzero (with `k < n`), the pivot `d ⟨k, hk⟩` equals the ratio of the
`(k + 1)`-st and `k`-th leading principal minors. -/
theorem diag_eq_div_leadingPrincipalMinor_of_ldu {F : Type*} [Field F]
    {A L U : Matrix (Fin n) (Fin n) F} {d : Fin n → F}
    (hL : L.IsLowerTriangular) (hLdiag : ∀ i, L i i = 1)
    (hU : U.IsUpperTriangular) (hUdiag : ∀ i, U i i = 1)
    (hA : A = L * diagonal d * U) {k : ℕ} (hk : k < n)
    (hdet : leadingPrincipalMinor A k (Nat.le_of_succ_le hk) ≠ 0) :
    d ⟨k, hk⟩ = leadingPrincipalMinor A (k + 1) hk /
      leadingPrincipalMinor A k (Nat.le_of_succ_le hk) := by
  have hsucc : leadingPrincipalMinor A (k + 1) hk =
      leadingPrincipalMinor A k (Nat.le_of_succ_le hk) * d ⟨k, hk⟩ := by
    rw [leadingPrincipalMinor_eq_prod_of_ldu hL hLdiag hU hUdiag hA (k + 1) hk,
      leadingPrincipalMinor_eq_prod_of_ldu hL hLdiag hU hUdiag hA k (Nat.le_of_succ_le hk),
      Fin.prod_univ_castSucc]
    rfl
  rw [hsucc, mul_div_cancel_left₀ _ hdet]

private lemma det_toSquareBlockProp_le_eq_leadingPrincipalMinor {R : Type*} [CommRing R]
    (A : Matrix (Fin n) (Fin n) R) (i : Fin n) :
    (A.toSquareBlockProp fun j : Fin n ↦ j ≤ i).det =
      leadingPrincipalMinor A (i.val + 1) i.isLt := by
  let e : Fin (i.val + 1) ≃ {j : Fin n // j ≤ i} :=
    { toFun := fun r ↦ ⟨Fin.castLE i.isLt r, Nat.le_of_lt_succ r.isLt⟩
      invFun := fun j ↦ ⟨j.1.val, Nat.lt_succ_of_le j.2⟩
      left_inv := fun _ ↦ Fin.ext rfl
      right_inv := fun _ ↦ Subtype.ext (Fin.ext rfl) }
  rw [← det_submatrix_equiv_self e]
  rfl

private lemma blockUnitriangular_toDual_id_iff {R : Type*} [Zero R] [One R]
    {L : Matrix (Fin n) (Fin n) R} :
    L.BlockUnitriangular (OrderDual.toDual ∘ id) ↔ L.IsLowerTriangular ∧ ∀ i, L i i = 1 := by
  rw [blockUnitriangular_iff]
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun i ↦ by simpa [one_apply_eq] using h2 (i := i) (j := i) rfl⟩,
    fun ⟨h1, h2⟩ ↦ ⟨h1, fun i j hij ↦ ?_⟩⟩
  have heq : i = j := OrderDual.toDual.injective hij
  subst heq
  simpa [one_apply_eq] using h2 i

private lemma blockUnitriangular_id_iff {R : Type*} [Zero R] [One R]
    {U : Matrix (Fin n) (Fin n) R} :
    U.BlockUnitriangular id ↔ U.IsUpperTriangular ∧ ∀ i, U i i = 1 := by
  rw [blockUnitriangular_iff]
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun i ↦ by simpa [one_apply_eq] using h2 (i := i) (j := i) rfl⟩,
    fun ⟨h1, h2⟩ ↦ ⟨h1, fun i j hij ↦ ?_⟩⟩
  have heq : i = j := hij
  subst heq
  simpa [one_apply_eq] using h2 i

private lemma eq_diagonal_of_blockTriangular {R : Type*} [Zero R] {D : Matrix (Fin n) (Fin n) R}
    (hU : D.BlockTriangular id) (hL : D.BlockTriangular (OrderDual.toDual ∘ id)) :
    D = diagonal (diag D) := by
  ext i j
  rcases lt_trichotomy i j with hij | rfl | hij
  · rw [diagonal_apply_ne _ hij.ne]
    exact hL (OrderDual.toDual_lt_toDual.mpr hij)
  · simp
  · rw [diagonal_apply_ne _ hij.ne']
    exact hU hij

/-- A square matrix over a field has all leading principal minors nonzero if and only if it admits
a unit-triangular `LDU` factorization `A = L * diagonal d * U` with every diagonal entry `d i`
nonzero. -/
theorem exists_ldu_iff_leadingPrincipalMinor_ne_zero {F : Type*} [Field F]
    (A : Matrix (Fin n) (Fin n) F) :
    (∀ k (hk : k ≤ n), leadingPrincipalMinor A k hk ≠ 0) ↔
      ∃ (L U : Matrix (Fin n) (Fin n) F) (d : Fin n → F),
        L.IsLowerTriangular ∧ (∀ i, L i i = 1) ∧
        U.IsUpperTriangular ∧ (∀ i, U i i = 1) ∧
        (∀ i, d i ≠ 0) ∧ A = L * diagonal d * U := by
  constructor
  · intro hmin
    have hblock : ∀ i : Fin n, IsUnit (A.toSquareBlockProp fun j : Fin n ↦ j ≤ i).det := by
      intro i
      rw [det_toSquareBlockProp_le_eq_leadingPrincipalMinor, isUnit_iff_ne_zero]
      exact hmin (i.val + 1) i.isLt
    obtain ⟨L, D, U, hL, hD, hD', hU, hDdet, hA⟩ := (exists_blockLDU_iff (b := id) A).mp hblock
    obtain ⟨hLtri, hLdiag⟩ := blockUnitriangular_toDual_id_iff.mp hL
    obtain ⟨hUtri, hUdiag⟩ := blockUnitriangular_id_iff.mp hU
    have hDeq : D = diagonal (diag D) := eq_diagonal_of_blockTriangular hD hD'
    have hdiag_ne : ∀ i, diag D i ≠ 0 := by
      rw [hDeq, det_diagonal, isUnit_iff_ne_zero, Finset.prod_ne_zero_iff] at hDdet
      exact fun i ↦ hDdet i (Finset.mem_univ i)
    exact ⟨L, U, diag D, hLtri, hLdiag, hUtri, hUdiag, hdiag_ne, hDeq ▸ hA⟩
  · rintro ⟨L, U, d, hL, hLdiag, hU, hUdiag, hd, hA⟩ k hk
    rw [leadingPrincipalMinor_eq_prod_of_ldu hL hLdiag hU hUdiag hA k hk]
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ hd (Fin.castLE hk i)

/-- An invertible square matrix over a field admits a unit-triangular `LDU` factorization if and
only if all of its leading principal minors are nonzero. -/
theorem exists_ldu_of_isUnit_iff {F : Type*} [Field F] {A : Matrix (Fin n) (Fin n) F}
    (hA : IsUnit A) :
    (∃ (L U : Matrix (Fin n) (Fin n) F) (d : Fin n → F),
      L.IsLowerTriangular ∧ (∀ i, L i i = 1) ∧
      U.IsUpperTriangular ∧ (∀ i, U i i = 1) ∧ A = L * diagonal d * U) ↔
      ∀ k (hk : k ≤ n), leadingPrincipalMinor A k hk ≠ 0 := by
  rw [exists_ldu_iff_leadingPrincipalMinor_ne_zero]
  constructor
  · rintro ⟨L, U, d, hL, hLdiag, hU, hUdiag, hfac⟩
    have hdetA : A.det ≠ 0 := isUnit_iff_ne_zero.mp ((isUnit_iff_isUnit_det A).mp hA)
    have hdet_eq : A.det = ∏ i : Fin n, d i := by
      simpa only [leadingPrincipalMinor_self, Fin.castLE_refl, id_eq] using
        leadingPrincipalMinor_eq_prod_of_ldu hL hLdiag hU hUdiag hfac n le_rfl
    have hd : ∀ i, d i ≠ 0 := by
      rw [hdet_eq, Finset.prod_ne_zero_iff] at hdetA
      exact fun i ↦ hdetA i (Finset.mem_univ i)
    exact ⟨L, U, d, hL, hLdiag, hU, hUdiag, hd, hfac⟩
  · rintro ⟨L, U, d, hL, hLdiag, hU, hUdiag, _, hfac⟩
    exact ⟨L, U, d, hL, hLdiag, hU, hUdiag, hfac⟩

/-- Uniqueness of a unit-triangular `LDU` factorization over a field when all diagonal entries of
the middle factor are nonzero. -/
theorem ldu_unique {F : Type*} [Field F]
    {L U L' U' : Matrix (Fin n) (Fin n) F} {d d' : Fin n → F}
    (hL : L.IsLowerTriangular) (hLdiag : ∀ i, L i i = 1)
    (hU : U.IsUpperTriangular) (hUdiag : ∀ i, U i i = 1)
    (hd : ∀ i, d i ≠ 0)
    (hL' : L'.IsLowerTriangular) (hL'diag : ∀ i, L' i i = 1)
    (hU' : U'.IsUpperTriangular) (hU'diag : ∀ i, U' i i = 1)
    (h : L * diagonal d * U = L' * diagonal d' * U') :
    L = L' ∧ d = d' ∧ U = U' := by
  have hDdet : IsUnit (diagonal d).det := by
    rw [det_diagonal, isUnit_iff_ne_zero]
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ hd i
  obtain ⟨rfl, hD, rfl⟩ := eq_of_blockLDU_eq (b := id)
    (blockUnitriangular_toDual_id_iff.mpr ⟨hL, hLdiag⟩)
    (blockTriangular_diagonal d) (blockTriangular_diagonal d)
    (blockUnitriangular_id_iff.mpr ⟨hU, hUdiag⟩)
    (blockUnitriangular_toDual_id_iff.mpr ⟨hL', hL'diag⟩)
    (blockTriangular_diagonal d') (blockTriangular_diagonal d')
    (blockUnitriangular_id_iff.mpr ⟨hU', hU'diag⟩)
    hDdet h
  refine ⟨rfl, funext fun i ↦ ?_, rfl⟩
  simpa only [diagonal_apply_eq] using congrFun (congrFun hD i) i

/-- If a symmetric matrix over a field admits a unit-triangular `LDU` factorization with nonzero
diagonal entries, then `U = Lᵀ`. -/
theorem ldu_transpose_eq_of_isSymm {F : Type*} [Field F]
    {A L U : Matrix (Fin n) (Fin n) F} {d : Fin n → F}
    (hA_symm : A.IsSymm)
    (hL : L.IsLowerTriangular) (hLdiag : ∀ i, L i i = 1)
    (hU : U.IsUpperTriangular) (hUdiag : ∀ i, U i i = 1)
    (hd : ∀ i, d i ≠ 0) (hA : A = L * diagonal d * U) :
    U = Lᵀ := by
  have hsymm_eq : L * diagonal d * U = Uᵀ * diagonal d * Lᵀ := by
    calc
      L * diagonal d * U = A := hA.symm
      _ = Aᵀ := hA_symm.eq.symm
      _ = (L * diagonal d * U)ᵀ := congrArg transpose hA
      _ = Uᵀ * (L * diagonal d)ᵀ := transpose_mul _ _
      _ = Uᵀ * ((diagonal d)ᵀ * Lᵀ) := by rw [transpose_mul]
      _ = Uᵀ * diagonal d * Lᵀ := by rw [diagonal_transpose, Matrix.mul_assoc]
  exact (ldu_unique hL hLdiag hU hUdiag hd hU.transpose (fun i ↦ hUdiag i)
    hL.transpose (fun i ↦ hLdiag i) hsymm_eq).2.2

end LDUFactorization

/-! ### 4. Exchange matrix, anti-inverse, and lower-triangular submatrices and inverses -/

section ExchangeAndAntiInverse

/-- The `n × n` exchange (anti-diagonal identity) matrix over `R`, with `1` at `(i, i.rev)` and
`0` elsewhere. -/
def exchangeMatrix (n : ℕ) (R : Type*) [Zero R] [One R] : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦ if i = j.rev then 1 else 0

theorem exchangeMatrix_def (n : ℕ) (R : Type*) [Zero R] [One R] :
    exchangeMatrix n R = Matrix.of fun i j ↦ if i = j.rev then 1 else 0 :=
  rfl

@[simp, grind =]
theorem exchangeMatrix_apply (n : ℕ) (R : Type*) [Zero R] [One R] (i j : Fin n) :
    exchangeMatrix n R i j = if i = j.rev then 1 else 0 :=
  rfl

@[simp, grind =]
theorem exchangeMatrix_transpose (n : ℕ) (R : Type*) [Zero R] [One R] :
    (exchangeMatrix n R)ᵀ = exchangeMatrix n R := by
  ext i j
  simp only [transpose_apply, exchangeMatrix_apply]
  exact if_congr (eq_comm.trans Fin.rev_eq_iff) rfl rfl

/-- Left multiplication by `exchangeMatrix m R` reverses the row order. -/
theorem exchangeMatrix_mul {m n : ℕ} {R : Type*} [NonAssocSemiring R]
    (A : Matrix (Fin m) (Fin n) R) :
    exchangeMatrix m R * A = A.submatrix Fin.rev id := by
  ext i j
  simp only [Matrix.mul_apply, exchangeMatrix_apply, submatrix_apply, id_eq]
  rw [Finset.sum_eq_single i.rev]
  · simp
  · intro l _ hl
    have hne : i ≠ l.rev := fun h ↦ hl (Fin.rev_eq_iff.mpr h).symm
    simp [hne]
  · intro hi
    exact absurd (Finset.mem_univ i.rev) hi

/-- Right multiplication by `exchangeMatrix n R` reverses the column order. -/
theorem mul_exchangeMatrix {m n : ℕ} {R : Type*} [NonAssocSemiring R]
    (A : Matrix (Fin m) (Fin n) R) :
    A * exchangeMatrix n R = A.submatrix id Fin.rev := by
  ext i j
  simp only [Matrix.mul_apply, exchangeMatrix_apply, submatrix_apply, id_eq]
  rw [Finset.sum_eq_single j.rev]
  · simp
  · intro l _ hl
    simp [hl]
  · intro hj
    exact absurd (Finset.mem_univ j.rev) hj

/-- The exchange matrix is an involution: `exchangeMatrix n R * exchangeMatrix n R = 1`. -/
@[simp, grind =]
theorem exchangeMatrix_mul_self (n : ℕ) (R : Type*) [NonAssocSemiring R] :
    exchangeMatrix n R * exchangeMatrix n R = 1 := by
  rw [mul_exchangeMatrix]
  ext i j
  simp [Matrix.one_apply]

/-- Conjugation by `exchangeMatrix n R` reverses both rows and columns. -/
theorem exchangeMatrix_conj {n : ℕ} {R : Type*} [Semiring R]
    (A : Matrix (Fin n) (Fin n) R) :
    exchangeMatrix n R * A * exchangeMatrix n R = A.submatrix Fin.rev Fin.rev := by
  rw [exchangeMatrix_mul, mul_exchangeMatrix, submatrix_submatrix, Function.id_comp,
    Function.comp_id]

/-- Conjugating an upper-triangular matrix by the exchange matrix produces a lower-triangular
matrix. -/
theorem exchangeMatrix_conj_isLowerTriangular {n : ℕ} {R : Type*} [Semiring R]
    {U : Matrix (Fin n) (Fin n) R} (hU : U.IsUpperTriangular) :
    (exchangeMatrix n R * U * exchangeMatrix n R).IsLowerTriangular := by
  rw [exchangeMatrix_conj]
  intro i j hij
  exact hU (Fin.rev_lt_rev.mpr (OrderDual.toDual_lt_toDual.mp hij))

/-- Conjugating a lower-triangular matrix by the exchange matrix produces an upper-triangular
matrix. -/
theorem exchangeMatrix_conj_isUpperTriangular {n : ℕ} {R : Type*} [Semiring R]
    {L : Matrix (Fin n) (Fin n) R} (hL : L.IsLowerTriangular) :
    (exchangeMatrix n R * L * exchangeMatrix n R).IsUpperTriangular := by
  rw [exchangeMatrix_conj]
  intro i j hij
  exact hL (OrderDual.toDual_lt_toDual.mpr (Fin.rev_lt_rev.mpr hij))

/-- Conjugation by the exchange matrix reverses the diagonal entries. -/
theorem exchangeMatrix_conj_diag {n : ℕ} {R : Type*} [Semiring R]
    (A : Matrix (Fin n) (Fin n) R) (i : Fin n) :
    (exchangeMatrix n R * A * exchangeMatrix n R) i i = A i.rev i.rev := by
  rw [exchangeMatrix_conj, submatrix_apply]

/-- Conjugation by the exchange matrix commutes with transposition. -/
theorem exchangeMatrix_conj_transpose {n : ℕ} {R : Type*} [Semiring R]
    (A : Matrix (Fin n) (Fin n) R) :
    (exchangeMatrix n R * A * exchangeMatrix n R)ᵀ =
      exchangeMatrix n R * Aᵀ * exchangeMatrix n R := by
  rw [exchangeMatrix_conj, exchangeMatrix_conj, transpose_submatrix]

/-- The anti-inverse of a square matrix `A`, defined as
`exchangeMatrix n R * A⁻¹ * exchangeMatrix n R`. -/
noncomputable def antiInverse {n : ℕ} {R : Type*} [CommRing R] (A : Matrix (Fin n) (Fin n) R) :
    Matrix (Fin n) (Fin n) R :=
  exchangeMatrix n R * A⁻¹ * exchangeMatrix n R

theorem antiInverse_def {n : ℕ} {R : Type*} [CommRing R] (A : Matrix (Fin n) (Fin n) R) :
    antiInverse A = exchangeMatrix n R * A⁻¹ * exchangeMatrix n R :=
  rfl

@[simp, grind =]
theorem antiInverse_apply {n : ℕ} {R : Type*} [CommRing R] (A : Matrix (Fin n) (Fin n) R)
    (i j : Fin n) :
    antiInverse A i j = A⁻¹ i.rev j.rev := by
  rw [antiInverse_def, exchangeMatrix_conj, submatrix_apply]

/-- The anti-inverse of a symmetric matrix is symmetric. -/
theorem IsSymm.antiInverse {n : ℕ} {R : Type*} [CommRing R] {A : Matrix (Fin n) (Fin n) R}
    (hA : A.IsSymm) :
    (antiInverse A).IsSymm := by
  rw [IsSymm, antiInverse_def, exchangeMatrix_conj_transpose, transpose_nonsing_inv, hA.eq]

end ExchangeAndAntiInverse

section LowerTriangularSubmatrixAndInv

/-- Selecting rows and columns by the same strictly increasing map preserves lower triangularity.
In particular, every principal submatrix of a lower-triangular matrix is lower triangular. -/
theorem IsLowerTriangular.submatrix_of_strictMono {m n R : Type*} [Preorder m] [Preorder n]
    [Zero R] {L : Matrix n n R} (hL : L.IsLowerTriangular) {f : m → n} (hf : StrictMono f) :
    (L.submatrix f f).IsLowerTriangular :=
  fun _ _ hij ↦ hL (OrderDual.toDual_lt_toDual.mpr (hf (OrderDual.toDual_lt_toDual.mp hij)))

/-- Deleting the `i`-th row and column of a lower-triangular matrix produces a lower-triangular
matrix. -/
theorem IsLowerTriangular.submatrix_succAbove {n : ℕ} {R : Type*} [Zero R]
    {L : Matrix (Fin (n + 1)) (Fin (n + 1)) R} (hL : L.IsLowerTriangular) (i : Fin (n + 1)) :
    (L.submatrix i.succAbove i.succAbove).IsLowerTriangular :=
  IsLowerTriangular.submatrix_of_strictMono hL i.strictMono_succAbove

/-- A lower-triangular matrix over a field whose diagonal entries are all nonzero has unit
determinant. -/
theorem IsLowerTriangular.isUnit_det {n F : Type*} [Fintype n] [LinearOrder n] [Field F]
    {L : Matrix n n F} (hL : L.IsLowerTriangular) (hdiag : ∀ i, L i i ≠ 0) :
    IsUnit L.det := by
  rw [det_of_isLowerTriangular L hL, isUnit_iff_ne_zero]
  exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ hdiag i

/-- The inverse of a lower-triangular matrix over a field with nonzero diagonal entries is lower
triangular. -/
theorem IsLowerTriangular.inv_isLowerTriangular {n F : Type*} [Fintype n] [LinearOrder n]
    [Field F] {L : Matrix n n F} (hL : L.IsLowerTriangular) (hdiag : ∀ i, L i i ≠ 0) :
    L⁻¹.IsLowerTriangular := by
  let _ : Invertible L := L.invertibleOfIsUnitDet (IsLowerTriangular.isUnit_det hL hdiag)
  exact blockTriangular_inv_of_blockTriangular hL

/-- Each diagonal entry of the inverse of a lower-triangular matrix over a field with nonzero
diagonal is the reciprocal of the corresponding diagonal entry. -/
theorem IsLowerTriangular.inv_apply_diag {n F : Type*} [Fintype n] [LinearOrder n] [Field F]
    {L : Matrix n n F} (hL : L.IsLowerTriangular) (hdiag : ∀ i, L i i ≠ 0) (i : n) :
    L⁻¹ i i = (L i i)⁻¹ := by
  have hdet : IsUnit L.det := IsLowerTriangular.isUnit_det hL hdiag
  have hinv : L⁻¹.IsLowerTriangular := IsLowerTriangular.inv_isLowerTriangular hL hdiag
  have hmul : L⁻¹ i i * L i i = 1 := by
    rw [← mul_apply_diag_of_isLowerTriangular hinv hL i, nonsing_inv_mul L hdet, one_apply_eq]
  exact eq_inv_of_mul_eq_one_left hmul

end LowerTriangularSubmatrixAndInv

/-! ### 5. Classical characterizations of Hermitian positive-definite matrices -/

section ClassicalCharacterizations
variable {n : ℕ} {𝕜 : Type*} [RCLike 𝕜] {A : Matrix (Fin n) (Fin n) 𝕜}

private lemma isUpperTriangular_conjTranspose {L : Matrix (Fin n) (Fin n) 𝕜}
    (hL : L.IsLowerTriangular) : Lᴴ.IsUpperTriangular :=
  fun i j hij ↦ by have h0 : L j i = 0 := hL (OrderDual.toDual_lt_toDual.mpr hij); simp [h0]

private lemma isLowerTriangular_conjTranspose {U : Matrix (Fin n) (Fin n) 𝕜}
    (hU : U.IsUpperTriangular) : Uᴴ.IsLowerTriangular :=
  fun i j hij ↦ by have h0 : U j i = 0 := hU (OrderDual.toDual_lt_toDual.mp hij); simp [h0]

private lemma exists_cholesky_of_leadingPrincipalMinor_pos (hA : A.IsHermitian)
    (hmin : ∀ k (hk : k ≤ n), 0 < leadingPrincipalMinor A k hk) :
    ∃ L : Matrix (Fin n) (Fin n) 𝕜, L.IsLowerTriangular ∧ (∀ i, 0 < L i i) ∧ A = L * Lᴴ := by
  obtain ⟨L₀, U₀, d, hL₀, hL₀diag, hU₀, hU₀diag, hd_ne, hfac⟩ :=
    (exists_ldu_iff_leadingPrincipalMinor_ne_zero A).mp fun k hk ↦ (hmin k hk).ne'
  have hherm : L₀ * diagonal d * U₀ = U₀ᴴ * diagonal (star d) * L₀ᴴ := by
    rw [← hfac, ← hA.eq, hfac, conjTranspose_mul, conjTranspose_mul, diagonal_conjTranspose,
      Matrix.mul_assoc]
  have hU₀_eq : U₀ = L₀ᴴ := (ldu_unique hL₀ hL₀diag hU₀ hU₀diag hd_ne
    (isLowerTriangular_conjTranspose hU₀) (fun i ↦ by simp [hU₀diag i])
    (isUpperTriangular_conjTranspose hL₀) (fun i ↦ by simp [hL₀diag i]) hherm).2.2
  have hd_pos : ∀ i : Fin n, 0 < d i := fun i ↦ by
    rw [diag_eq_div_leadingPrincipalMinor_of_ldu hL₀ hL₀diag hU₀ hU₀diag hfac i.isLt
      (hmin i.val (Nat.le_of_succ_le i.isLt)).ne', div_eq_mul_inv]
    exact mul_pos (hmin (i.val + 1) i.isLt)
      (RCLike.inv_pos_of_pos (hmin i.val (Nat.le_of_succ_le i.isLt)))
  let s : Fin n → 𝕜 := fun i ↦ ((√(RCLike.re (d i)) : ℝ) : 𝕜)
  have hs_pos : ∀ i, 0 < s i := fun i ↦
    RCLike.ofReal_pos.mpr (Real.sqrt_pos.mpr (RCLike.pos_iff.mp (hd_pos i)).1)
  have hss : diagonal s * (diagonal s)ᴴ = diagonal d := by
    rw [diagonal_conjTranspose, diagonal_mul_diagonal]; congr 1; funext i
    obtain ⟨r, hr, hr_eq⟩ := RCLike.pos_iff_exists_ofReal.mp (hd_pos i)
    simp only [s, Pi.star_apply, RCLike.star_def, RCLike.conj_ofReal, ← hr_eq, RCLike.ofReal_re,
      ← RCLike.ofReal_mul, Real.mul_self_sqrt hr.le]
  refine ⟨L₀ * diagonal s, hL₀.mul (blockTriangular_diagonal s),
    fun i ↦ by simpa [mul_diagonal, hL₀diag i] using hs_pos i, ?_⟩
  rw [hfac, hU₀_eq, ← hss]; simp only [conjTranspose_mul, Matrix.mul_assoc]

private lemma posDef_of_cholesky {L : Matrix (Fin n) (Fin n) 𝕜} (hL : L.IsLowerTriangular)
    (hLpos : ∀ i, 0 < L i i) : (L * Lᴴ).PosDef :=
  PosDef.mul_conjTranspose_self L (vecMul_injective_of_isUnit
    ((isUnit_iff_isUnit_det L).mpr (IsLowerTriangular.isUnit_det hL fun i ↦ (hLpos i).ne')))

private lemma unit_ldu_of_cholesky {L : Matrix (Fin n) (Fin n) 𝕜} (hL : L.IsLowerTriangular)
    (hp : ∀ i, 0 < L i i) : (L * diagonal fun i ↦ (L i i)⁻¹).IsLowerTriangular ∧
    (∀ i, (L * diagonal fun j ↦ (L j j)⁻¹) i i = 1) ∧
    L * diagonal (fun i ↦ (L i i)⁻¹) * diagonal (diag L) = L ∧
    (L * diagonal fun i ↦ (L i i)⁻¹) * diagonal (fun i ↦ L i i * L i i) *
      (L * diagonal fun i ↦ (L i i)⁻¹)ᴴ = L * Lᴴ := by
  have hinv : L * diagonal (fun i ↦ (L i i)⁻¹) * diagonal (diag L) = L := by
    rw [Matrix.mul_assoc, diagonal_mul_diagonal,
      show (fun i ↦ (L i i)⁻¹ * diag L i) = fun _ ↦ 1 from
        funext fun i ↦ inv_mul_cancel₀ (hp i).ne', diagonal_one, Matrix.mul_one]
  refine ⟨hL.mul (blockTriangular_diagonal _),
    fun i ↦ by simp [mul_diagonal, mul_inv_cancel₀ (hp i).ne'], hinv, ?_⟩
  have hsq : diagonal (fun i ↦ L i i * L i i) = diagonal (diag L) * (diagonal (diag L))ᴴ := by
    rw [diagonal_conjTranspose, diagonal_mul_diagonal]; congr 1; funext i
    rw [Pi.star_apply, diag_apply, RCLike.star_def,
      RCLike.conj_eq_iff_im.mpr (RCLike.pos_iff.mp (hp i)).2]
  rw [hsq]; simpa only [conjTranspose_mul, Matrix.mul_assoc] using congrArg (fun M ↦ M * Mᴴ) hinv

private lemma cholesky_unique {L₁ L₂ : Matrix (Fin n) (Fin n) 𝕜}
    (hL₁ : L₁.IsLowerTriangular) (hL₁pos : ∀ i, 0 < L₁ i i)
    (hL₂ : L₂.IsLowerTriangular) (hL₂pos : ∀ i, 0 < L₂ i i) (hgram : L₁ * L₁ᴴ = L₂ * L₂ᴴ) :
    L₁ = L₂ := by
  obtain ⟨hL₁', hL₁'d, hL₁inv, hL₁eq⟩ := unit_ldu_of_cholesky hL₁ hL₁pos
  obtain ⟨hL₂', hL₂'d, hL₂inv, hL₂eq⟩ := unit_ldu_of_cholesky hL₂ hL₂pos
  obtain ⟨hL'eq, hdeq, -⟩ := ldu_unique hL₁' hL₁'d (isUpperTriangular_conjTranspose hL₁')
    (fun i ↦ by simp [hL₁'d i]) (fun i ↦ mul_ne_zero (hL₁pos i).ne' (hL₁pos i).ne') hL₂' hL₂'d
    (isUpperTriangular_conjTranspose hL₂') (fun i ↦ by simp [hL₂'d i])
    (hL₁eq.trans (hgram.trans hL₂eq.symm))
  have hdiag : diag L₁ = diag L₂ := funext fun i ↦ by
    have hsq : (L₁ i i - L₂ i i) * (L₁ i i + L₂ i i) = 0 := by
      calc (L₁ i i - L₂ i i) * (L₁ i i + L₂ i i) = L₁ i i * L₁ i i - L₂ i i * L₂ i i := by ring
        _ = 0 := by rw [congrFun hdeq i, sub_self]
    have hsum_ne : L₁ i i + L₂ i i ≠ 0 := fun h0 ↦ by
      have hre := congrArg RCLike.re h0; simp only [map_add, map_zero] at hre
      linarith [(RCLike.pos_iff.mp (hL₁pos i)).1, (RCLike.pos_iff.mp (hL₂pos i)).1]
    exact sub_eq_zero.mp ((mul_eq_zero.mp hsq).resolve_right hsum_ne)
  rw [← hL₁inv, ← hL₂inv, hL'eq, hdiag]

/-- A Hermitian `n × n` matrix `A` over `ℝ` or `ℂ` is positive definite iff
`0 < star z ⬝ᵥ (A *ᵥ z)` for all nonzero `z : Fin n → 𝕜`. -/
theorem IsHermitian.posDef_iff_dotProduct_mulVec_pos (hA : A.IsHermitian) :
    A.PosDef ↔ ∀ z : Fin n → 𝕜, z ≠ 0 → 0 < star z ⬝ᵥ (A *ᵥ z) :=
  ⟨fun h _ hz ↦ h.dotProduct_mulVec_pos hz, fun h ↦ .of_dotProduct_mulVec_pos hA h⟩

/-- A Hermitian `n × n` matrix `A` over `ℝ` or `ℂ` is positive definite iff its sesquilinear form
has nonnegative real part on the diagonal and vanishes on the diagonal only at `0`. -/
theorem IsHermitian.posDef_iff_re_nonneg_and_eq_zero_imp (hA : A.IsHermitian) :
    A.PosDef ↔ (∀ z : Fin n → 𝕜, 0 ≤ RCLike.re (star z ⬝ᵥ (A *ᵥ z))) ∧
      (∀ z : Fin n → 𝕜, star z ⬝ᵥ (A *ᵥ z) = 0 → z = 0) := by
  refine ⟨fun h ↦ ⟨h.posSemidef.re_dotProduct_nonneg, fun z hz ↦ ?_⟩, fun ⟨hre, hdef⟩ ↦ ?_⟩
  · by_contra hz0; exact (h.dotProduct_mulVec_pos hz0).ne' hz
  · refine .of_dotProduct_mulVec_pos hA fun z hz ↦ ?_
    have him : RCLike.im (star z ⬝ᵥ (A *ᵥ z)) = 0 := hA.im_star_dotProduct_mulVec_self z
    have hre_ne : RCLike.re (star z ⬝ᵥ (A *ᵥ z)) ≠ 0 := fun hr ↦
      hz (hdef z (RCLike.ext (by simp [hr]) (by simp [him])))
    exact RCLike.pos_iff.mpr ⟨lt_of_le_of_ne' (hre z) hre_ne, him⟩

/-- **Sylvester's criterion**: a Hermitian `n × n` matrix `A` over `ℝ` or `ℂ` is positive definite
iff all of its leading principal minors are strictly positive in `ComplexOrder`. -/
theorem IsHermitian.posDef_iff_leadingPrincipalMinor_pos (hA : A.IsHermitian) :
    A.PosDef ↔ ∀ k (hk : k ≤ n), 0 < leadingPrincipalMinor A k hk := by
  refine ⟨fun h k hk ↦ (h.submatrix (Fin.castLE_injective hk)).det_pos, fun hmin ↦ ?_⟩
  obtain ⟨L, hL, hLpos, hLA⟩ := exists_cholesky_of_leadingPrincipalMinor_pos hA hmin
  exact hLA ▸ posDef_of_cholesky hL hLpos

/-- A Hermitian `n × n` matrix `A` over `ℝ` or `ℂ` is positive definite iff it admits a unique
Cholesky decomposition `A = L * Lᴴ` with lower-triangular `L` and positive diagonal. -/
theorem IsHermitian.posDef_iff_existsUnique_cholesky (hA : A.IsHermitian) :
    A.PosDef ↔ ∃! L : Matrix (Fin n) (Fin n) 𝕜,
      L.IsLowerTriangular ∧ (∀ i, 0 < L i i) ∧ A = L * Lᴴ := by
  refine ⟨fun h ↦ ?_, fun ⟨L, ⟨hL, hLpos, hLA⟩, _⟩ ↦ hLA ▸ posDef_of_cholesky hL hLpos⟩
  obtain ⟨L, hL, hLpos, hLA⟩ := exists_cholesky_of_leadingPrincipalMinor_pos hA
    ((IsHermitian.posDef_iff_leadingPrincipalMinor_pos hA).mp h)
  exact ⟨L, ⟨hL, hLpos, hLA⟩, fun M ⟨hM, hMpos, hMA⟩ ↦
    cholesky_unique hM hMpos hL hLpos (hMA.symm.trans hLA)⟩

/-- A Hermitian `n × n` matrix `A` over `ℝ` or `ℂ` is positive definite iff `A = Bᴴ * B` for some
`n × n` matrix `B` with linearly independent columns (`LinearIndependent 𝕜 Bᵀ`). -/
theorem IsHermitian.posDef_iff_exists_gram (hA : A.IsHermitian) :
    A.PosDef ↔ ∃ B : Matrix (Fin n) (Fin n) 𝕜, LinearIndependent 𝕜 Bᵀ ∧ A = Bᴴ * B := by
  refine ⟨fun h ↦ ?_, fun ⟨B, hli, hAB⟩ ↦
    hAB ▸ PosDef.conjTranspose_mul_self B (mulVec_injective_iff.mpr hli)⟩
  obtain ⟨L, hL, hLpos, hLA⟩ := exists_cholesky_of_leadingPrincipalMinor_pos hA
    ((IsHermitian.posDef_iff_leadingPrincipalMinor_pos hA).mp h)
  have hunit : IsUnit Lᴴ :=
    ((isUnit_iff_isUnit_det L).mpr (IsLowerTriangular.isUnit_det hL fun i ↦ (hLpos i).ne')).star
  exact ⟨Lᴴ, mulVec_injective_iff.mp (mulVec_injective_of_isUnit hunit), by simpa using hLA⟩

/-- Pairwise equivalence of `A.PosDef` and all six classical characterizations for a Hermitian
`n × n` matrix `A` over `ℝ` or `ℂ`: quadratic-form positivity, eigenvalue positivity, inner-product
definiteness, Gram factorization, Sylvester's criterion, and unique Cholesky decomposition. -/
theorem IsHermitian.posDef_tfae (hA : A.IsHermitian) :
    List.TFAE [A.PosDef, ∀ z : Fin n → 𝕜, z ≠ 0 → 0 < star z ⬝ᵥ (A *ᵥ z), ∀ i, 0 < hA.eigenvalues i,
      (∀ z : Fin n → 𝕜, 0 ≤ RCLike.re (star z ⬝ᵥ (A *ᵥ z))) ∧
        (∀ z : Fin n → 𝕜, star z ⬝ᵥ (A *ᵥ z) = 0 → z = 0),
      ∃ B : Matrix (Fin n) (Fin n) 𝕜, LinearIndependent 𝕜 Bᵀ ∧ A = Bᴴ * B,
      ∀ k (hk : k ≤ n), 0 < leadingPrincipalMinor A k hk,
      ∃! L : Matrix (Fin n) (Fin n) 𝕜, L.IsLowerTriangular ∧ (∀ i, 0 < L i i) ∧ A = L * Lᴴ] := by
  refine List.tfae_of_forall (b := A.PosDef) ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨trivial, (IsHermitian.posDef_iff_dotProduct_mulVec_pos hA).symm,
    hA.posDef_iff_eigenvalues_pos.symm,
    (IsHermitian.posDef_iff_re_nonneg_and_eq_zero_imp hA).symm,
    (IsHermitian.posDef_iff_exists_gram hA).symm,
    (IsHermitian.posDef_iff_leadingPrincipalMinor_pos hA).symm,
    (IsHermitian.posDef_iff_existsUnique_cholesky hA).symm⟩

end ClassicalCharacterizations

end Matrix

end Papers.arxiv_2202_04012
