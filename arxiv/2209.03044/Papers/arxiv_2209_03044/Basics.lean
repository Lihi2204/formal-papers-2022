module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Elia Saini,
"Centering toric arrangements of maximal rank", arXiv:2209.03044v5 (2026-06-29 revision),
https://arxiv.org/abs/2209.03044. Original paper copyright (c) 2022-2026 Elia Saini, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md.
-/

public import PaperLib.Geometry.ToricArrangement.Minimality

import TauCeti.LinearAlgebra.Matrix.HermiteNormalForm.Existence
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Section 1: Unimodular Integer Matrices, Maximal Rank, and Complexified Arrangements

This module formalizes Section 1 (*Basics*) of Elia Saini, *Centering toric arrangements of maximal
rank* (`arXiv:2209.03044v5`, `2026-06-29` revision).

Working over the canonical complex algebraic torus `(Fin n → ℂ)ˣ` and the general toric arrangement
API from `PaperLib.Geometry.ToricArrangement`, we establish:

1. **Unimodular square integer matrices and integer inverses**
   (`Papers.arxiv_2209_03044.IsUnimodular`,
   `Papers.arxiv_2209_03044.isUnimodular_iff_isUnit`,
   `Papers.arxiv_2209_03044.IsUnimodular.exists_mul_eq_one`,
   `Papers.arxiv_2209_03044.IsUnimodular.toGL`), formalizing Note 1.1: a square integer matrix
   has determinant `1` or `-1` if and only if it is invertible over `ℤ`, so its inverse retains
   integer entries and defines an element of `Matrix.GeneralLinearGroup (Fin m) ℤ`.
2. **Maximal-rank characterizations for associated integer matrices**
   (`Papers.arxiv_2209_03044.rank_map_rat_eq`,
   `Papers.arxiv_2209_03044.rank_eq_iff_linearIndependent_row`,
   `Papers.arxiv_2209_03044.rank_eq_iff_exists_submatrix_det_ne_zero`): an integer exponent
   matrix `M : Matrix (Fin m) (Fin n) ℤ` has rank `m` over `ℤ` if and only if its rational scalar
   extension has rank `m`, if and only if its rows are `ℤ`-linearly independent, and if and only if
   it admits an $m \times m$ column minor `(M.submatrix id e).det ≠ 0`.
3. **Minimality of complexified toric arrangement complements**
   (`Papers.arxiv_2209_03044.isMinimalCWSpace_complement_of_isComplexified`), specializing the
   published d'Antonio–Delucchi minimality pillar to Section 1.2's setting.

## Main declarations

- `Papers.arxiv_2209_03044.IsUnimodular`: unimodularity predicate `M.det = 1 ∨ M.det = -1` for
  square integer matrices `M : Matrix (Fin m) (Fin m) ℤ`.
- `Papers.arxiv_2209_03044.isUnimodular_iff_isUnit_det`,
  `Papers.arxiv_2209_03044.isUnimodular_iff_isUnit`,
  `Papers.arxiv_2209_03044.IsUnimodular.exists_mul_eq_one`,
  `Papers.arxiv_2209_03044.IsUnimodular.toGL`: equivalence with invertibility over `ℤ`,
  existence of a two-sided integer inverse matrix, and bundling into `GL_m(ℤ)`.
- `Papers.arxiv_2209_03044.rank_map_rat_eq`,
  `Papers.arxiv_2209_03044.rank_eq_iff_linearIndependent_row`,
  `Papers.arxiv_2209_03044.rank_eq_iff_exists_submatrix_det_ne_zero`: equivalence of
  `M.rank = m`, rational rank `m`, `ℤ`-linearly independent rows, and existence of a nonvanishing
  maximal $m \times m$ column minor.
- `Papers.arxiv_2209_03044.isMinimalCWSpace_complement_of_isComplexified`: the complement
  manifold `A.complement` of any complexified toric arrangement `A : ToricArrangement m n` is a
  minimal topological space.

## Source correspondence

- `arXiv:2209.03044v5` (`2026-06-29` revision):
  - Section 1.1: toric arrangements `ToricArrangement m n`,
    subtori `ToricArrangement.subtorus`, complement manifolds `ToricArrangement.complement`, and
    associated integer matrices `ToricArrangement.matrix`, together with maximal-rank minor
    characterizations `Papers.arxiv_2209_03044.rank_map_rat_eq`,
    `Papers.arxiv_2209_03044.rank_eq_iff_linearIndependent_row`,
    `Papers.arxiv_2209_03044.rank_eq_iff_exists_submatrix_det_ne_zero`.
  - Note 1.1: `Papers.arxiv_2209_03044.IsUnimodular`,
    `Papers.arxiv_2209_03044.isUnimodular_iff_isUnit`,
    `Papers.arxiv_2209_03044.IsUnimodular.exists_mul_eq_one`,
    `Papers.arxiv_2209_03044.IsUnimodular.toGL`.
  - Section 1.2: `ToricArrangement.IsComplexified`,
    `ToricArrangement.IsCentered`, `ToricArrangement.IsCentered.isComplexified`,
    `PaperLib.TopologicalSpace.IsMinimalCWSpace`.
  - Theorem 1.1 (citing d'Antonio–Delucchi, J. Eur. Math. Soc. 17 (2015), Corollary 93):
    `Papers.arxiv_2209_03044.isMinimalCWSpace_complement_of_isComplexified`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2209_03044

open PaperLib.TopologicalSpace ToricArrangement

/-! ### 1. Unimodular Square Integer Matrices and Integer Inverses -/

section Unimodular

variable {m : ℕ}

/-- A square integer matrix `M : Matrix (Fin m) (Fin m) ℤ` is **unimodular** if its determinant
equals `1` or `-1`. -/
@[expose] def IsUnimodular (M : Matrix (Fin m) (Fin m) ℤ) : Prop :=
  M.det = 1 ∨ M.det = -1

/-- Explicit disjunction unfolding of `Papers.arxiv_2209_03044.IsUnimodular`. -/
theorem isUnimodular_def (M : Matrix (Fin m) (Fin m) ℤ) :
    IsUnimodular M = (M.det = 1 ∨ M.det = -1) := rfl

@[simp, grind =]
theorem isUnimodular_iff {M : Matrix (Fin m) (Fin m) ℤ} :
    IsUnimodular M ↔ M.det = 1 ∨ M.det = -1 := Iff.rfl

/-- A square integer matrix is unimodular if and only if its determinant is a unit in `ℤ`. -/
theorem isUnimodular_iff_isUnit_det {M : Matrix (Fin m) (Fin m) ℤ} :
    IsUnimodular M ↔ IsUnit M.det :=
  Int.isUnit_iff.symm

/-- A square integer matrix is unimodular if and only if it is a unit in the integer matrix ring
`Matrix (Fin m) (Fin m) ℤ`. -/
theorem isUnimodular_iff_isUnit {M : Matrix (Fin m) (Fin m) ℤ} :
    IsUnimodular M ↔ IsUnit M := by
  rw [isUnimodular_iff_isUnit_det, Matrix.isUnit_iff_isUnit_det]

/-- Every matrix `U : Matrix.GeneralLinearGroup (Fin m) ℤ` has unimodular underlying integer
matrix. -/
theorem isUnimodular_coe_gl (U : Matrix.GeneralLinearGroup (Fin m) ℤ) :
    IsUnimodular (U : Matrix (Fin m) (Fin m) ℤ) :=
  isUnimodular_iff_isUnit.mpr U.isUnit

/-- Every unimodular integer matrix `M : Matrix (Fin m) (Fin m) ℤ` admits a two-sided inverse
`K : Matrix (Fin m) (Fin m) ℤ` with integer entries satisfying `M * K = 1` and `K * M = 1`. -/
theorem IsUnimodular.exists_mul_eq_one {M : Matrix (Fin m) (Fin m) ℤ} (hM : IsUnimodular M) :
    ∃ K : Matrix (Fin m) (Fin m) ℤ, M * K = 1 ∧ K * M = 1 := by
  obtain ⟨u, rfl⟩ := isUnimodular_iff_isUnit.mp hM
  exact ⟨↑u⁻¹, u.mul_inv, u.inv_mul⟩

/-- Bundle a unimodular square integer matrix `M : Matrix (Fin m) (Fin m) ℤ` into an element of
`Matrix.GeneralLinearGroup (Fin m) ℤ` using its nonsingular integer inverse `M⁻¹`. -/
@[expose] def IsUnimodular.toGL {M : Matrix (Fin m) (Fin m) ℤ} (hM : IsUnimodular M) :
    Matrix.GeneralLinearGroup (Fin m) ℤ :=
  Matrix.GeneralLinearGroup.mk'' M (isUnimodular_iff_isUnit_det.mp hM)

@[simp]
theorem IsUnimodular.coe_toGL {M : Matrix (Fin m) (Fin m) ℤ} (hM : IsUnimodular M) :
    (hM.toGL : Matrix (Fin m) (Fin m) ℤ) = M := rfl

theorem IsUnimodular.coe_toGL_inv {M : Matrix (Fin m) (Fin m) ℤ} (hM : IsUnimodular M) :
    (↑hM.toGL⁻¹ : Matrix (Fin m) (Fin m) ℤ) = M⁻¹ := rfl

/-- The nonsingular inverse `M⁻¹` of a unimodular integer matrix `M` is a two-sided integer inverse
of `M`. -/
theorem IsUnimodular.mul_inv_and_inv_mul {M : Matrix (Fin m) (Fin m) ℤ} (hM : IsUnimodular M) :
    M * M⁻¹ = 1 ∧ M⁻¹ * M = 1 :=
  ⟨Matrix.mul_nonsing_inv M (isUnimodular_iff_isUnit_det.mp hM),
    Matrix.nonsing_inv_mul M (isUnimodular_iff_isUnit_det.mp hM)⟩

end Unimodular

/-! ### 2. Maximal Rank of Integer Exponent Matrices and Nonvanishing Minors -/

section MaximalRank

variable {m n : ℕ}

/-- Scalar extension from `ℤ` to `ℚ` preserves the rank of any integer matrix
`M : Matrix (Fin m) (Fin n) ℤ`. -/
theorem rank_map_rat_eq (M : Matrix (Fin m) (Fin n) ℤ) :
    (M.map (Int.cast : ℤ → ℚ)).rank = M.rank := by
  obtain ⟨k, H, U, hdecomp⟩ := Matrix.exists_isHermiteDecomposition M
  rw [hdecomp.rank_map_eq, hdecomp.rank_eq]

/-- An $m \times n$ integer matrix `M : Matrix (Fin m) (Fin n) ℤ` has maximal rank `M.rank = m` if
and only if its `m` rows are `ℤ`-linearly independent. -/
theorem rank_eq_iff_linearIndependent_row {M : Matrix (Fin m) (Fin n) ℤ} :
    M.rank = m ↔ LinearIndependent ℤ M.row := by
  let MQ : Matrix (Fin m) (Fin n) ℚ := M.map (Int.cast : ℤ → ℚ)
  rw [← rank_map_rat_eq M, ← Matrix.linearIndependent_rat_row_iff]
  change MQ.rank = m ↔ LinearIndependent ℚ MQ.row
  rw [Matrix.rank_eq_finrank_span_row, linearIndependent_iff_card_eq_finrank_span, Set.finrank,
    Fintype.card_fin, eq_comm]

/-- An $m \times n$ integer matrix `M : Matrix (Fin m) (Fin n) ℤ` has maximal rank `M.rank = m` if
and only if it possesses an $m \times m$ column submatrix `M.submatrix id e` with nonzero integer
determinant. -/
theorem rank_eq_iff_exists_submatrix_det_ne_zero {M : Matrix (Fin m) (Fin n) ℤ} :
    M.rank = m ↔ ∃ e : Fin m ↪ Fin n, (M.submatrix id e).det ≠ 0 := by
  rw [rank_eq_iff_linearIndependent_row,
    Matrix.linearIndependent_row_iff_exists_det_submatrix_ne_zero]

/-- Any square integer matrix `M : Matrix (Fin m) (Fin m) ℤ` with nonzero determinant has rank `m`
over `ℤ`. -/
theorem rank_eq_of_det_ne_zero {M : Matrix (Fin m) (Fin m) ℤ} (hdet : M.det ≠ 0) :
    M.rank = m := by
  refine rank_eq_iff_exists_submatrix_det_ne_zero.mpr ⟨Function.Embedding.refl (Fin m), ?_⟩
  simpa only [Function.Embedding.coe_refl, Matrix.submatrix_id_id] using hdet

end MaximalRank

/-! ### 3. Minimality of Complexified Toric Arrangement Complements -/

/-- If `A : ToricArrangement m n` is a complexified toric arrangement (`‖(A.param i : ℂ)‖ = 1` for
all `i : Fin m`), then its complement manifold `A.complement` is a minimal topological space
(d'Antonio and Delucchi, *Minimality of toric arrangements*, J. Eur. Math. Soc. 17 (2015),
Corollary 93). -/
theorem isMinimalCWSpace_complement_of_isComplexified {m n : ℕ} {A : ToricArrangement m n}
    (hA : A.IsComplexified) : IsMinimalCWSpace A.complement :=
  hA.isMinimalCWSpace_complement

end Papers.arxiv_2209_03044

end
