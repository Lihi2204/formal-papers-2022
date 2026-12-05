module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Rogerson, Frank Pollmann, Ananda Roy,
   "Entanglement entropy and negativity in the Ising model with defects", arXiv:2204.03601 (v1),
   https://arxiv.org/abs/2204.03601, DOI: https://doi.org/10.1007/JHEP06(2022)165. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.Kronecker
public import TauCeti.LinearAlgebra.Matrix.Trace.Partial

/-!
# Bipartite Partial Transposition for Spin-Chain Density Operators

This module develops bipartite partial transposition (`partialTransposeRight` and
`partialTransposeLeft`) on finite-dimensional matrix algebras `Matrix (m × n) (m × n) R` for use in
entanglement negativity and Matrix Product State (MPS) compression in `arXiv:2204.03601v1`.

## Main declarations

- `Papers.arxiv_2204_03601.partialTransposeRight`,
  `Papers.arxiv_2204_03601.partialTransposeLeft`,
  `Papers.arxiv_2204_03601.partialTransposeRightLinearEquiv`,
  `Papers.arxiv_2204_03601.partialTransposeLeftLinearEquiv`,
  `trace_partialTransposeRight`, `trace_partialTransposeLeft`,
  `partialTransposeRight_kronecker`, `partialTransposeLeft_kronecker`,
  `partialTransposeRight_conjTranspose`, `partialTransposeLeft_conjTranspose`,
  `isHermitian_partialTransposeRight`, `isHermitian_partialTransposeLeft`,
  `partialTransposeRight_kronecker_mul`, `partialTransposeLeft_kronecker_mul`,
  `partialTraceRight_partialTransposeRight`, `partialTraceLeft_partialTransposeRight`,
  `partialTraceRight_partialTransposeLeft`, `partialTraceLeft_partialTransposeLeft`.

## Source correspondence

Supports Sections 1, 4, and Appendix A of `EE_EN_TFI_defect.tex`
(`arXiv:2204.03601v1`), providing the partial-transposition calculus underlying the logarithmic
entanglement negativity and MPS compression theorems.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Matrix
open scoped Kronecker

namespace Papers.arxiv_2204_03601

section PartialTranspose

variable {R m n : Type*}

/-- Partial transposition of a bipartite matrix `Y : Matrix (m × n) (m × n) R` with respect to the
second tensor factor `n`: `(partialTransposeRight Y) (i₁, i₂) (j₁, j₂) = Y (i₁, j₂) (j₁, i₂)`. -/
def partialTransposeRight (Y : Matrix (m × n) (m × n) R) : Matrix (m × n) (m × n) R :=
  Matrix.of fun p q ↦ Y (p.1, q.2) (q.1, p.2)

/-- Partial transposition of a bipartite matrix `Y : Matrix (m × n) (m × n) R` with respect to the
first tensor factor `m`: `(partialTransposeLeft Y) (i₁, i₂) (j₁, j₂) = Y (j₁, i₂) (i₁, j₂)`. -/
def partialTransposeLeft (Y : Matrix (m × n) (m × n) R) : Matrix (m × n) (m × n) R :=
  Matrix.of fun p q ↦ Y (q.1, p.2) (p.1, q.2)

/-- Definitional expansion of `partialTransposeRight`. -/
theorem partialTransposeRight_def (Y : Matrix (m × n) (m × n) R) :
    partialTransposeRight Y = Matrix.of fun p q ↦ Y (p.1, q.2) (q.1, p.2) := by rfl

/-- Entrywise formula for `partialTransposeRight`. -/
@[simp, grind =]
theorem partialTransposeRight_apply (Y : Matrix (m × n) (m × n) R) (p q : m × n) :
    partialTransposeRight Y p q = Y (p.1, q.2) (q.1, p.2) := by rfl

/-- Definitional expansion of `partialTransposeLeft`. -/
theorem partialTransposeLeft_def (Y : Matrix (m × n) (m × n) R) :
    partialTransposeLeft Y = Matrix.of fun p q ↦ Y (q.1, p.2) (p.1, q.2) := by rfl

/-- Entrywise formula for `partialTransposeLeft`. -/
@[simp, grind =]
theorem partialTransposeLeft_apply (Y : Matrix (m × n) (m × n) R) (p q : m × n) :
    partialTransposeLeft Y p q = Y (q.1, p.2) (p.1, q.2) := by rfl

@[simp]
theorem partialTransposeRight_zero [Zero R] :
    partialTransposeRight (0 : Matrix (m × n) (m × n) R) = 0 := by
  ext; rfl

@[simp]
theorem partialTransposeLeft_zero [Zero R] :
    partialTransposeLeft (0 : Matrix (m × n) (m × n) R) = 0 := by
  ext; rfl

@[simp]
theorem partialTransposeRight_add [Add R] (Y Z : Matrix (m × n) (m × n) R) :
    partialTransposeRight (Y + Z) = partialTransposeRight Y + partialTransposeRight Z := by
  ext; rfl

@[simp]
theorem partialTransposeLeft_add [Add R] (Y Z : Matrix (m × n) (m × n) R) :
    partialTransposeLeft (Y + Z) = partialTransposeLeft Y + partialTransposeLeft Z := by
  ext; rfl

@[simp]
theorem partialTransposeRight_sub [Sub R] (Y Z : Matrix (m × n) (m × n) R) :
    partialTransposeRight (Y - Z) = partialTransposeRight Y - partialTransposeRight Z := by
  ext; rfl

@[simp]
theorem partialTransposeLeft_sub [Sub R] (Y Z : Matrix (m × n) (m × n) R) :
    partialTransposeLeft (Y - Z) = partialTransposeLeft Y - partialTransposeLeft Z := by
  ext; rfl

@[simp]
theorem partialTransposeRight_smul {S : Type*} [SMul S R] (c : S)
    (Y : Matrix (m × n) (m × n) R) :
    partialTransposeRight (c • Y) = c • partialTransposeRight Y := by
  ext; rfl

@[simp]
theorem partialTransposeLeft_smul {S : Type*} [SMul S R] (c : S)
    (Y : Matrix (m × n) (m × n) R) :
    partialTransposeLeft (c • Y) = c • partialTransposeLeft Y := by
  ext; rfl

@[simp]
theorem partialTransposeRight_neg [Neg R] (Y : Matrix (m × n) (m × n) R) :
    partialTransposeRight (-Y) = -partialTransposeRight Y := by
  ext; rfl

@[simp]
theorem partialTransposeLeft_neg [Neg R] (Y : Matrix (m × n) (m × n) R) :
    partialTransposeLeft (-Y) = -partialTransposeLeft Y := by
  ext; rfl

@[simp]
theorem partialTransposeRight_partialTransposeRight (Y : Matrix (m × n) (m × n) R) :
    partialTransposeRight (partialTransposeRight Y) = Y := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩; rfl

@[simp]
theorem partialTransposeLeft_partialTransposeLeft (Y : Matrix (m × n) (m × n) R) :
    partialTransposeLeft (partialTransposeLeft Y) = Y := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩; rfl

/-- Right partial transposition is involutive. -/
theorem partialTransposeRight_involutive :
    Function.Involutive (partialTransposeRight (R := R) (m := m) (n := n)) :=
  partialTransposeRight_partialTransposeRight

/-- Left partial transposition is involutive. -/
theorem partialTransposeLeft_involutive :
    Function.Involutive (partialTransposeLeft (R := R) (m := m) (n := n)) :=
  partialTransposeLeft_partialTransposeLeft

@[simp]
theorem transpose_partialTransposeRight (Y : Matrix (m × n) (m × n) R) :
    (partialTransposeRight Y)ᵀ = partialTransposeLeft Y := by
  ext; rfl

@[simp]
theorem transpose_partialTransposeLeft (Y : Matrix (m × n) (m × n) R) :
    (partialTransposeLeft Y)ᵀ = partialTransposeRight Y := by
  ext; rfl

@[simp]
theorem partialTransposeRight_transpose (Y : Matrix (m × n) (m × n) R) :
    partialTransposeRight Yᵀ = partialTransposeLeft Y := by
  ext; rfl

@[simp]
theorem partialTransposeLeft_transpose (Y : Matrix (m × n) (m × n) R) :
    partialTransposeLeft Yᵀ = partialTransposeRight Y := by
  ext; rfl

@[simp]
theorem partialTransposeLeft_partialTransposeRight (Y : Matrix (m × n) (m × n) R) :
    partialTransposeLeft (partialTransposeRight Y) = Yᵀ := by
  ext; rfl

@[simp]
theorem partialTransposeRight_partialTransposeLeft (Y : Matrix (m × n) (m × n) R) :
    partialTransposeRight (partialTransposeLeft Y) = Yᵀ := by
  ext; rfl

@[simp]
theorem partialTransposeRight_submatrix_swap (Y : Matrix (m × n) (m × n) R) :
    partialTransposeRight (Y.submatrix Prod.swap Prod.swap) =
      (partialTransposeLeft Y).submatrix Prod.swap Prod.swap := by
  ext; rfl

@[simp]
theorem partialTransposeLeft_submatrix_swap (Y : Matrix (m × n) (m × n) R) :
    partialTransposeLeft (Y.submatrix Prod.swap Prod.swap) =
      (partialTransposeRight Y).submatrix Prod.swap Prod.swap := by
  ext; rfl

/-- Right partial transposition bundled as an `R`-linear equivalence. -/
def partialTransposeRightLinearEquiv (R m n : Type*) [Semiring R] :
    Matrix (m × n) (m × n) R ≃ₗ[R] Matrix (m × n) (m × n) R where
  toFun := partialTransposeRight
  invFun := partialTransposeRight
  left_inv := partialTransposeRight_partialTransposeRight
  right_inv := partialTransposeRight_partialTransposeRight
  map_add' := partialTransposeRight_add
  map_smul' := partialTransposeRight_smul

/-- Definitional expansion of `partialTransposeRightLinearEquiv`. -/
theorem partialTransposeRightLinearEquiv_def (R m n : Type*) [Semiring R] :
    partialTransposeRightLinearEquiv R m n =
      { toFun := partialTransposeRight, invFun := partialTransposeRight,
        left_inv := partialTransposeRight_partialTransposeRight,
        right_inv := partialTransposeRight_partialTransposeRight,
        map_add' := partialTransposeRight_add, map_smul' := partialTransposeRight_smul } := by
  rfl

@[simp, grind =]
theorem partialTransposeRightLinearEquiv_apply [Semiring R] (Y : Matrix (m × n) (m × n) R) :
    partialTransposeRightLinearEquiv R m n Y = partialTransposeRight Y := by
  rfl

@[simp]
theorem partialTransposeRightLinearEquiv_symm (R m n : Type*) [Semiring R] :
    (partialTransposeRightLinearEquiv R m n).symm = partialTransposeRightLinearEquiv R m n := by
  rfl

/-- Left partial transposition bundled as an `R`-linear equivalence. -/
def partialTransposeLeftLinearEquiv (R m n : Type*) [Semiring R] :
    Matrix (m × n) (m × n) R ≃ₗ[R] Matrix (m × n) (m × n) R where
  toFun := partialTransposeLeft
  invFun := partialTransposeLeft
  left_inv := partialTransposeLeft_partialTransposeLeft
  right_inv := partialTransposeLeft_partialTransposeLeft
  map_add' := partialTransposeLeft_add
  map_smul' := partialTransposeLeft_smul

/-- Definitional expansion of `partialTransposeLeftLinearEquiv`. -/
theorem partialTransposeLeftLinearEquiv_def (R m n : Type*) [Semiring R] :
    partialTransposeLeftLinearEquiv R m n =
      { toFun := partialTransposeLeft, invFun := partialTransposeLeft,
        left_inv := partialTransposeLeft_partialTransposeLeft,
        right_inv := partialTransposeLeft_partialTransposeLeft,
        map_add' := partialTransposeLeft_add, map_smul' := partialTransposeLeft_smul } := by
  rfl

@[simp, grind =]
theorem partialTransposeLeftLinearEquiv_apply [Semiring R] (Y : Matrix (m × n) (m × n) R) :
    partialTransposeLeftLinearEquiv R m n Y = partialTransposeLeft Y := by
  rfl

@[simp]
theorem partialTransposeLeftLinearEquiv_symm (R m n : Type*) [Semiring R] :
    (partialTransposeLeftLinearEquiv R m n).symm = partialTransposeLeftLinearEquiv R m n := by
  rfl

@[simp]
theorem trace_partialTransposeRight [AddCommMonoid R] [Fintype m] [Fintype n]
    (Y : Matrix (m × n) (m × n) R) : (partialTransposeRight Y).trace = Y.trace := by
  rfl

@[simp]
theorem trace_partialTransposeLeft [AddCommMonoid R] [Fintype m] [Fintype n]
    (Y : Matrix (m × n) (m × n) R) : (partialTransposeLeft Y).trace = Y.trace := by
  rfl

@[simp]
theorem partialTransposeRight_kronecker [Mul R] (A : Matrix m m R) (B : Matrix n n R) :
    partialTransposeRight (A ⊗ₖ B) = A ⊗ₖ Bᵀ := by
  ext; rfl

@[simp]
theorem partialTransposeLeft_kronecker [Mul R] (A : Matrix m m R) (B : Matrix n n R) :
    partialTransposeLeft (A ⊗ₖ B) = Aᵀ ⊗ₖ B := by
  ext; rfl

@[simp]
theorem partialTransposeRight_one [Zero R] [One R] [DecidableEq m] [DecidableEq n] :
    partialTransposeRight (1 : Matrix (m × n) (m × n) R) = 1 := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  by_cases h : i₂ = j₂ <;> simp [Matrix.one_apply, h, eq_comm]

@[simp]
theorem partialTransposeLeft_one [Zero R] [One R] [DecidableEq m] [DecidableEq n] :
    partialTransposeLeft (1 : Matrix (m × n) (m × n) R) = 1 := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  by_cases h : i₁ = j₁ <;> simp [Matrix.one_apply, h, eq_comm]

@[simp]
theorem partialTransposeRight_conjTranspose [Star R] (Y : Matrix (m × n) (m × n) R) :
    partialTransposeRight Yᴴ = (partialTransposeRight Y)ᴴ := by
  ext; rfl

@[simp]
theorem partialTransposeLeft_conjTranspose [Star R] (Y : Matrix (m × n) (m × n) R) :
    partialTransposeLeft Yᴴ = (partialTransposeLeft Y)ᴴ := by
  ext; rfl

/-- Right partial transposition preserves Hermiticity. -/
theorem isHermitian_partialTransposeRight [Star R] {Y : Matrix (m × n) (m × n) R}
    (hY : Y.IsHermitian) : (partialTransposeRight Y).IsHermitian := by
  rw [IsHermitian, ← partialTransposeRight_conjTranspose, hY.eq]

/-- Left partial transposition preserves Hermiticity. -/
theorem isHermitian_partialTransposeLeft [Star R] {Y : Matrix (m × n) (m × n) R}
    (hY : Y.IsHermitian) : (partialTransposeLeft Y).IsHermitian := by
  rw [IsHermitian, ← partialTransposeLeft_conjTranspose, hY.eq]

/-- For Hermitian `Y`, `(partialTransposeRight Y)ᴴ = partialTransposeRight Y`. -/
theorem conjTranspose_partialTransposeRight_of_isHermitian [Star R] {Y : Matrix (m × n) (m × n) R}
    (hY : Y.IsHermitian) :
    (partialTransposeRight Y)ᴴ = partialTransposeRight Y :=
  (isHermitian_partialTransposeRight hY).eq

/-- For Hermitian `Y`, `(partialTransposeLeft Y)ᴴ = partialTransposeLeft Y`. -/
theorem conjTranspose_partialTransposeLeft_of_isHermitian [Star R] {Y : Matrix (m × n) (m × n) R}
    (hY : Y.IsHermitian) :
    (partialTransposeLeft Y)ᴴ = partialTransposeLeft Y :=
  (isHermitian_partialTransposeLeft hY).eq

/-- For Hermitian `Y`, entrywise star conjugation of `partialTransposeRight Y` equals
`partialTransposeLeft Y`. -/
theorem map_star_partialTransposeRight_of_isHermitian [Star R] {Y : Matrix (m × n) (m × n) R}
    (hY : Y.IsHermitian) :
    (partialTransposeRight Y).map star = partialTransposeLeft Y := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simpa only [map_apply, partialTransposeRight_apply, partialTransposeLeft_apply,
    conjTranspose_apply] using congr_fun₂ hY.eq (j₁, i₂) (i₁, j₂)

/-- For Hermitian `Y`, entrywise star conjugation of `partialTransposeLeft Y` equals
`partialTransposeRight Y`. -/
theorem map_star_partialTransposeLeft_of_isHermitian [Star R] {Y : Matrix (m × n) (m × n) R}
    (hY : Y.IsHermitian) :
    (partialTransposeLeft Y).map star = partialTransposeRight Y := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simpa only [map_apply, partialTransposeLeft_apply, partialTransposeRight_apply,
    conjTranspose_apply] using congr_fun₂ hY.eq (i₁, j₂) (j₁, i₂)

private def prodSwapInner (m n : Type*) : (m × n) × (m × n) ≃ (m × n) × (m × n) where
  toFun x := ((x.1.1, x.2.2), (x.2.1, x.1.2))
  invFun x := ((x.1.1, x.2.2), (x.2.1, x.1.2))
  left_inv _ := rfl
  right_inv _ := rfl

private def prodSwapOuter (m n : Type*) : (m × n) × (m × n) ≃ (m × n) × (m × n) where
  toFun x := ((x.2.1, x.1.2), (x.1.1, x.2.2))
  invFun x := ((x.2.1, x.1.2), (x.1.1, x.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

/-- Bimodule action of two-sided Kronecker multiplication under right partial transposition:
`partialTransposeRight ((A ⊗ₖ B) * Y * (C ⊗ₖ D)) = (A ⊗ₖ Dᵀ) * partialTransposeRight Y * (C ⊗ₖ Bᵀ)`.
-/
theorem partialTransposeRight_kronecker_mul {m' n' : Type*} [CommSemiring R]
    [Fintype m] [Fintype n]
    (A : Matrix m' m R) (B : Matrix n' n R) (Y : Matrix (m × n) (m × n) R)
    (C : Matrix m m' R) (D : Matrix n n' R) :
    partialTransposeRight ((A ⊗ₖ B) * Y * (C ⊗ₖ D)) =
      (A ⊗ₖ Dᵀ) * partialTransposeRight Y * (C ⊗ₖ Bᵀ) := by
  ext ⟨i', l'⟩ ⟨k', j'⟩
  simp only [partialTransposeRight_apply, Matrix.mul_apply,
    Finset.sum_mul, ← Fintype.sum_prod_type']
  refine Fintype.sum_equiv (prodSwapInner m n) _ _ fun ⟨⟨a, b⟩, ⟨c, d⟩⟩ ↦ ?_
  simp only [prodSwapInner, Equiv.coe_fn_mk, kronecker_apply, transpose_apply]
  ring

/-- Bimodule action of two-sided Kronecker multiplication under left partial transposition:
`partialTransposeLeft ((A ⊗ₖ B) * Y * (C ⊗ₖ D)) = (Cᵀ ⊗ₖ B) * partialTransposeLeft Y * (Aᵀ ⊗ₖ D)`.
-/
theorem partialTransposeLeft_kronecker_mul {m' n' : Type*} [CommSemiring R]
    [Fintype m] [Fintype n]
    (A : Matrix m' m R) (B : Matrix n' n R) (Y : Matrix (m × n) (m × n) R)
    (C : Matrix m m' R) (D : Matrix n n' R) :
    partialTransposeLeft ((A ⊗ₖ B) * Y * (C ⊗ₖ D)) =
      (Cᵀ ⊗ₖ B) * partialTransposeLeft Y * (Aᵀ ⊗ₖ D) := by
  ext ⟨k', l'⟩ ⟨i', j'⟩
  simp only [partialTransposeLeft_apply, Matrix.mul_apply,
    Finset.sum_mul, ← Fintype.sum_prod_type']
  refine Fintype.sum_equiv (prodSwapOuter m n) _ _ fun ⟨⟨a, b⟩, ⟨c, d⟩⟩ ↦ ?_
  simp only [prodSwapOuter, Equiv.coe_fn_mk, kronecker_apply, transpose_apply]
  ring

@[simp]
theorem partialTraceRight_partialTransposeRight [AddCommMonoid R] [Fintype n]
    (Y : Matrix (m × n) (m × n) R) :
    partialTraceRight (partialTransposeRight Y) = partialTraceRight Y := by
  ext i j
  simp [partialTraceRight_apply]

@[simp]
theorem partialTraceLeft_partialTransposeRight [AddCommMonoid R] [Fintype m]
    (Y : Matrix (m × n) (m × n) R) :
    partialTraceLeft (partialTransposeRight Y) = (partialTraceLeft Y)ᵀ := by
  ext i j
  simp [partialTraceLeft_apply]

@[simp]
theorem partialTraceRight_partialTransposeLeft [AddCommMonoid R] [Fintype n]
    (Y : Matrix (m × n) (m × n) R) :
    partialTraceRight (partialTransposeLeft Y) = (partialTraceRight Y)ᵀ := by
  ext i j
  simp [partialTraceRight_apply]

@[simp]
theorem partialTraceLeft_partialTransposeLeft [AddCommMonoid R] [Fintype m]
    (Y : Matrix (m × n) (m × n) R) :
    partialTraceLeft (partialTransposeLeft Y) = partialTraceLeft Y := by
  ext i j
  simp [partialTraceLeft_apply]

end PartialTranspose

end Papers.arxiv_2204_03601

end

end
