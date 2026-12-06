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

public import PaperLib.LinearAlgebra.Matrix.PartialTranspose.Basic

import PaperLib.LinearAlgebra.Matrix.PartialTranspose.BipartiteSchmidt

/-!
# Bipartite Partial Transposition for Spin-Chain Density Operators

This module recalls bipartite partial transposition (`partialTransposeRight` and
`partialTransposeLeft`) from `PaperLib.LinearAlgebra.Matrix.PartialTranspose.Basic` and provides the
bundled linear equivalences, partial-trace/hermiticity wrappers, Hermitian conjugate-map lemmas,
and square Kronecker-bimodule lemmas used in entanglement negativity and Matrix Product State (MPS)
compression in `arXiv:2204.03601v1`.

## Main declarations

- `Papers.arxiv_2204_03601.partialTransposeRight`,
  `Papers.arxiv_2204_03601.partialTransposeLeft` (upstream `PaperLib.Matrix` recalls),
  `Papers.arxiv_2204_03601.partialTransposeRightLinearEquiv`,
  `Papers.arxiv_2204_03601.partialTransposeLeftLinearEquiv`,
  `trace_partialTransposeRight`, `trace_partialTransposeLeft`,
  `partialTransposeRight_kronecker`, `partialTransposeLeft_kronecker`,
  `partialTransposeRight_conjTranspose`, `partialTransposeLeft_conjTranspose`,
  `isHermitian_partialTransposeRight`, `isHermitian_partialTransposeLeft`,
  `map_star_partialTransposeRight_of_isHermitian`,
  `map_star_partialTransposeLeft_of_isHermitian`,
  `partialTransposeRight_kronecker_mul`, `partialTransposeLeft_kronecker_mul`,
  `partialTraceRight_partialTransposeRight`, `partialTraceLeft_partialTransposeRight`,
  `partialTraceRight_partialTransposeLeft`, `partialTraceLeft_partialTransposeLeft`.

## Source correspondence

Supports Sections 1, 4, and Appendix A of `EE_EN_TFI_defect.tex` (`arXiv:2204.03601v1`), providing
the partial-transposition calculus underlying the logarithmic entanglement negativity and MPS
compression theorems.

## Formalization Notes

None.
-/

public section

noncomputable section

open Matrix
open scoped Kronecker

namespace Papers.arxiv_2204_03601

section PartialTranspose

variable {R m n : Type*}

/-- Partial transposition of a bipartite matrix `Y : Matrix (m × n) (m × n) R` with respect to the
second tensor factor `n` (recalled from `PaperLib.Matrix.partialTransposeRight`). -/
abbrev partialTransposeRight (Y : Matrix (m × n) (m × n) R) : Matrix (m × n) (m × n) R :=
  PaperLib.Matrix.partialTransposeRight Y

/-- Partial transposition of a bipartite matrix `Y : Matrix (m × n) (m × n) R` with respect to the
first tensor factor `m` (recalled from `PaperLib.Matrix.partialTransposeLeft`). -/
abbrev partialTransposeLeft (Y : Matrix (m × n) (m × n) R) : Matrix (m × n) (m × n) R :=
  PaperLib.Matrix.partialTransposeLeft Y

/-- Definitional equality between `partialTransposeRight` and
`PaperLib.Matrix.partialTransposeRight`. -/
theorem partialTransposeRight_eq (Y : Matrix (m × n) (m × n) R) :
    partialTransposeRight Y = PaperLib.Matrix.partialTransposeRight Y := by rfl

/-- Definitional equality between `partialTransposeLeft` and
`PaperLib.Matrix.partialTransposeLeft`. -/
theorem partialTransposeLeft_eq (Y : Matrix (m × n) (m × n) R) :
    partialTransposeLeft Y = PaperLib.Matrix.partialTransposeLeft Y := by rfl

/-- Definitional expansion of `partialTransposeRight`. -/
theorem partialTransposeRight_def (Y : Matrix (m × n) (m × n) R) :
    partialTransposeRight Y = Matrix.of fun p q ↦ Y (p.1, q.2) (q.1, p.2) :=
  PaperLib.Matrix.partialTransposeRight_def Y

/-- Entrywise formula for `partialTransposeRight`. -/
theorem partialTransposeRight_apply (Y : Matrix (m × n) (m × n) R) (p q : m × n) :
    partialTransposeRight Y p q = Y (p.1, q.2) (q.1, p.2) :=
  PaperLib.Matrix.partialTransposeRight_apply Y p q

/-- Definitional expansion of `partialTransposeLeft`. -/
theorem partialTransposeLeft_def (Y : Matrix (m × n) (m × n) R) :
    partialTransposeLeft Y = Matrix.of fun p q ↦ Y (q.1, p.2) (p.1, q.2) :=
  PaperLib.Matrix.partialTransposeLeft_def Y

/-- Entrywise formula for `partialTransposeLeft`. -/
theorem partialTransposeLeft_apply (Y : Matrix (m × n) (m × n) R) (p q : m × n) :
    partialTransposeLeft Y p q = Y (q.1, p.2) (p.1, q.2) :=
  PaperLib.Matrix.partialTransposeLeft_apply Y p q

theorem partialTransposeRight_zero [Zero R] :
    partialTransposeRight (0 : Matrix (m × n) (m × n) R) = 0 :=
  PaperLib.Matrix.partialTransposeRight_zero

theorem partialTransposeLeft_zero [Zero R] :
    partialTransposeLeft (0 : Matrix (m × n) (m × n) R) = 0 :=
  PaperLib.Matrix.partialTransposeLeft_zero

theorem partialTransposeRight_add [Add R] (Y Z : Matrix (m × n) (m × n) R) :
    partialTransposeRight (Y + Z) = partialTransposeRight Y + partialTransposeRight Z :=
  PaperLib.Matrix.partialTransposeRight_add Y Z

theorem partialTransposeLeft_add [Add R] (Y Z : Matrix (m × n) (m × n) R) :
    partialTransposeLeft (Y + Z) = partialTransposeLeft Y + partialTransposeLeft Z :=
  PaperLib.Matrix.partialTransposeLeft_add Y Z

theorem partialTransposeRight_sub [Sub R] (Y Z : Matrix (m × n) (m × n) R) :
    partialTransposeRight (Y - Z) = partialTransposeRight Y - partialTransposeRight Z :=
  PaperLib.Matrix.partialTransposeRight_sub Y Z

theorem partialTransposeLeft_sub [Sub R] (Y Z : Matrix (m × n) (m × n) R) :
    partialTransposeLeft (Y - Z) = partialTransposeLeft Y - partialTransposeLeft Z :=
  PaperLib.Matrix.partialTransposeLeft_sub Y Z

theorem partialTransposeRight_smul {S : Type*} [SMul S R] (c : S)
    (Y : Matrix (m × n) (m × n) R) :
    partialTransposeRight (c • Y) = c • partialTransposeRight Y :=
  PaperLib.Matrix.partialTransposeRight_smul c Y

theorem partialTransposeLeft_smul {S : Type*} [SMul S R] (c : S)
    (Y : Matrix (m × n) (m × n) R) :
    partialTransposeLeft (c • Y) = c • partialTransposeLeft Y :=
  PaperLib.Matrix.partialTransposeLeft_smul c Y

theorem partialTransposeRight_neg [Neg R] (Y : Matrix (m × n) (m × n) R) :
    partialTransposeRight (-Y) = -partialTransposeRight Y :=
  PaperLib.Matrix.partialTransposeRight_neg Y

theorem partialTransposeLeft_neg [Neg R] (Y : Matrix (m × n) (m × n) R) :
    partialTransposeLeft (-Y) = -partialTransposeLeft Y :=
  PaperLib.Matrix.partialTransposeLeft_neg Y

theorem partialTransposeRight_partialTransposeRight (Y : Matrix (m × n) (m × n) R) :
    partialTransposeRight (partialTransposeRight Y) = Y :=
  PaperLib.Matrix.partialTransposeRight_partialTransposeRight Y

theorem partialTransposeLeft_partialTransposeLeft (Y : Matrix (m × n) (m × n) R) :
    partialTransposeLeft (partialTransposeLeft Y) = Y :=
  PaperLib.Matrix.partialTransposeLeft_partialTransposeLeft Y

/-- Right partial transposition is involutive. -/
theorem partialTransposeRight_involutive :
    Function.Involutive (partialTransposeRight (R := R) (m := m) (n := n)) :=
  partialTransposeRight_partialTransposeRight

/-- Left partial transposition is involutive. -/
theorem partialTransposeLeft_involutive :
    Function.Involutive (partialTransposeLeft (R := R) (m := m) (n := n)) :=
  partialTransposeLeft_partialTransposeLeft

theorem transpose_partialTransposeRight (Y : Matrix (m × n) (m × n) R) :
    (partialTransposeRight Y)ᵀ = partialTransposeLeft Y :=
  PaperLib.Matrix.transpose_partialTransposeRight Y

theorem transpose_partialTransposeLeft (Y : Matrix (m × n) (m × n) R) :
    (partialTransposeLeft Y)ᵀ = partialTransposeRight Y :=
  PaperLib.Matrix.transpose_partialTransposeLeft Y

theorem partialTransposeRight_transpose (Y : Matrix (m × n) (m × n) R) :
    partialTransposeRight Yᵀ = partialTransposeLeft Y :=
  PaperLib.Matrix.partialTransposeRight_transpose Y

theorem partialTransposeLeft_transpose (Y : Matrix (m × n) (m × n) R) :
    partialTransposeLeft Yᵀ = partialTransposeRight Y :=
  PaperLib.Matrix.partialTransposeLeft_transpose Y

theorem partialTransposeLeft_partialTransposeRight (Y : Matrix (m × n) (m × n) R) :
    partialTransposeLeft (partialTransposeRight Y) = Yᵀ :=
  PaperLib.Matrix.partialTransposeLeft_partialTransposeRight Y

theorem partialTransposeRight_partialTransposeLeft (Y : Matrix (m × n) (m × n) R) :
    partialTransposeRight (partialTransposeLeft Y) = Yᵀ :=
  PaperLib.Matrix.partialTransposeRight_partialTransposeLeft Y

@[simp]
theorem partialTransposeRight_submatrix_swap (Y : Matrix (m × n) (m × n) R) :
    partialTransposeRight (Y.submatrix Prod.swap Prod.swap) =
      (partialTransposeLeft Y).submatrix Prod.swap Prod.swap := by
  ext p q
  simp [PaperLib.Matrix.partialTransposeRight_apply, PaperLib.Matrix.partialTransposeLeft_apply]

@[simp]
theorem partialTransposeLeft_submatrix_swap (Y : Matrix (m × n) (m × n) R) :
    partialTransposeLeft (Y.submatrix Prod.swap Prod.swap) =
      (partialTransposeRight Y).submatrix Prod.swap Prod.swap := by
  ext p q
  simp [PaperLib.Matrix.partialTransposeLeft_apply, PaperLib.Matrix.partialTransposeRight_apply]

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

theorem trace_partialTransposeRight [AddCommMonoid R] [Fintype m] [Fintype n]
    (Y : Matrix (m × n) (m × n) R) : (partialTransposeRight Y).trace = Y.trace :=
  PaperLib.Matrix.trace_partialTransposeRight Y

theorem trace_partialTransposeLeft [AddCommMonoid R] [Fintype m] [Fintype n]
    (Y : Matrix (m × n) (m × n) R) : (partialTransposeLeft Y).trace = Y.trace :=
  PaperLib.Matrix.trace_partialTransposeLeft Y

theorem partialTransposeRight_kronecker [Mul R] (A : Matrix m m R) (B : Matrix n n R) :
    partialTransposeRight (A ⊗ₖ B) = A ⊗ₖ Bᵀ :=
  PaperLib.Matrix.partialTransposeRight_kronecker A B

theorem partialTransposeLeft_kronecker [Mul R] (A : Matrix m m R) (B : Matrix n n R) :
    partialTransposeLeft (A ⊗ₖ B) = Aᵀ ⊗ₖ B :=
  PaperLib.Matrix.partialTransposeLeft_kronecker A B

theorem partialTransposeRight_one [Zero R] [One R] [DecidableEq m] [DecidableEq n] :
    partialTransposeRight (1 : Matrix (m × n) (m × n) R) = 1 :=
  PaperLib.Matrix.partialTransposeRight_one

theorem partialTransposeLeft_one [Zero R] [One R] [DecidableEq m] [DecidableEq n] :
    partialTransposeLeft (1 : Matrix (m × n) (m × n) R) = 1 :=
  PaperLib.Matrix.partialTransposeLeft_one

theorem partialTransposeRight_conjTranspose [Star R] (Y : Matrix (m × n) (m × n) R) :
    partialTransposeRight Yᴴ = (partialTransposeRight Y)ᴴ :=
  PaperLib.Matrix.partialTransposeRight_conjTranspose Y

theorem partialTransposeLeft_conjTranspose [Star R] (Y : Matrix (m × n) (m × n) R) :
    partialTransposeLeft Yᴴ = (partialTransposeLeft Y)ᴴ :=
  PaperLib.Matrix.partialTransposeLeft_conjTranspose Y

/-- Right partial transposition preserves Hermiticity. -/
theorem isHermitian_partialTransposeRight [Star R] {Y : Matrix (m × n) (m × n) R}
    (hY : Y.IsHermitian) : (partialTransposeRight Y).IsHermitian :=
  PaperLib.Matrix.isHermitian_partialTransposeRight_iff.mpr hY

/-- Left partial transposition preserves Hermiticity. -/
theorem isHermitian_partialTransposeLeft [Star R] {Y : Matrix (m × n) (m × n) R}
    (hY : Y.IsHermitian) : (partialTransposeLeft Y).IsHermitian :=
  PaperLib.Matrix.isHermitian_partialTransposeLeft_iff.mpr hY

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
  simpa only [map_apply, PaperLib.Matrix.partialTransposeRight_apply,
    PaperLib.Matrix.partialTransposeLeft_apply, conjTranspose_apply] using
    congr_fun₂ hY.eq (j₁, i₂) (i₁, j₂)

/-- For Hermitian `Y`, entrywise star conjugation of `partialTransposeLeft Y` equals
`partialTransposeRight Y`. -/
theorem map_star_partialTransposeLeft_of_isHermitian [Star R] {Y : Matrix (m × n) (m × n) R}
    (hY : Y.IsHermitian) :
    (partialTransposeLeft Y).map star = partialTransposeRight Y := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simpa only [map_apply, PaperLib.Matrix.partialTransposeLeft_apply,
    PaperLib.Matrix.partialTransposeRight_apply, conjTranspose_apply] using
    congr_fun₂ hY.eq (i₁, j₂) (j₁, i₂)

/-- Bimodule action of two-sided Kronecker multiplication under right partial transposition:
`partialTransposeRight ((A ⊗ₖ B) * Y * (C ⊗ₖ D)) =`
`(A ⊗ₖ Dᵀ) * partialTransposeRight Y * (C ⊗ₖ Bᵀ)`. -/
theorem partialTransposeRight_kronecker_mul {m' n' : Type*} [CommSemiring R]
    [Fintype m] [Fintype n]
    (A : Matrix m' m R) (B : Matrix n' n R) (Y : Matrix (m × n) (m × n) R)
    (C : Matrix m m' R) (D : Matrix n n' R) :
    partialTransposeRight ((A ⊗ₖ B) * Y * (C ⊗ₖ D)) =
      (A ⊗ₖ Dᵀ) * partialTransposeRight Y * (C ⊗ₖ Bᵀ) := by
  simpa only [PaperLib.Matrix.partialTransposeRightRect_eq_partialTransposeRight] using
    PaperLib.Matrix.partialTransposeRightRect_mul_kronecker A B Y C D

/-- Bimodule action of two-sided Kronecker multiplication under left partial transposition:
`partialTransposeLeft ((A ⊗ₖ B) * Y * (C ⊗ₖ D)) =`
`(Cᵀ ⊗ₖ B) * partialTransposeLeft Y * (Aᵀ ⊗ₖ D)`. -/
theorem partialTransposeLeft_kronecker_mul {m' n' : Type*} [CommSemiring R]
    [Fintype m] [Fintype n]
    (A : Matrix m' m R) (B : Matrix n' n R) (Y : Matrix (m × n) (m × n) R)
    (C : Matrix m m' R) (D : Matrix n n' R) :
    partialTransposeLeft ((A ⊗ₖ B) * Y * (C ⊗ₖ D)) =
      (Cᵀ ⊗ₖ B) * partialTransposeLeft Y * (Aᵀ ⊗ₖ D) := by
  simpa only [PaperLib.Matrix.partialTransposeLeftRect_eq_partialTransposeLeft] using
    PaperLib.Matrix.partialTransposeLeftRect_mul_kronecker A B Y C D

theorem partialTraceRight_partialTransposeRight [AddCommMonoid R] [Fintype n]
    (Y : Matrix (m × n) (m × n) R) :
    partialTraceRight (partialTransposeRight Y) = partialTraceRight Y :=
  PaperLib.Matrix.partialTraceRight_partialTransposeRight Y

theorem partialTraceLeft_partialTransposeRight [AddCommMonoid R] [Fintype m]
    (Y : Matrix (m × n) (m × n) R) :
    partialTraceLeft (partialTransposeRight Y) = (partialTraceLeft Y)ᵀ :=
  PaperLib.Matrix.partialTraceLeft_partialTransposeRight Y

theorem partialTraceRight_partialTransposeLeft [AddCommMonoid R] [Fintype n]
    (Y : Matrix (m × n) (m × n) R) :
    partialTraceRight (partialTransposeLeft Y) = (partialTraceRight Y)ᵀ :=
  PaperLib.Matrix.partialTraceRight_partialTransposeLeft Y

theorem partialTraceLeft_partialTransposeLeft [AddCommMonoid R] [Fintype m]
    (Y : Matrix (m × n) (m × n) R) :
    partialTraceLeft (partialTransposeLeft Y) = partialTraceLeft Y :=
  PaperLib.Matrix.partialTraceLeft_partialTransposeLeft Y

end PartialTranspose

end Papers.arxiv_2204_03601

end

end
