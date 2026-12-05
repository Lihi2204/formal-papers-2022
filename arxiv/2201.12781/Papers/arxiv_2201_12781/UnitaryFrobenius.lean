module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liqun Qi, David M. Alexander, Zhongming
   Chen, Chen Ling, Ziyan Luo, "Low Rank Approximation of Dual Complex Matrices",
   arXiv:2201.12781v1, https://arxiv.org/abs/2201.12781. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2201_12781.DualComplexNorms
public import TauCeti.Analysis.Matrix.Frobenius

import PaperLib.Algebra.DualNumber.Matrix

/-!
# Unitary Invariance and Frobenius Norm of Dual Complex Matrices

This module formalizes Section 3 of Qi, Alexander, Chen, Ling, and Luo (`arXiv:2201.12781v1`) on
the algebra and norm theory of dual complex matrices `Matrix m n ℂ[ε]`:

1. **Standard/infinitesimal matrix calculus, Hermiticity, and invertibility**: componentwise
   formulas for `1`, `*`, and `ᴴ` under `fst` and `snd`, the decomposition
   `A = (A.map fst).map inl + (A.map snd).map inr`, the characterization of Hermitian dual complex
   matrices via Hermitian standard and infinitesimal parts, and appreciability of every column and
   row vector of an invertible square dual complex matrix.
2. **Unitary and partially unitary dual complex matrices**: unitary (`IsDualUnitary`) and partially
   unitary (`IsPartiallyDualUnitary`) predicates, equivalence with orthonormal dual complex column
   bases and membership in `unitary (Matrix n n ℂ[ε])`, right-unitarity `A * Aᴴ = 1`, standard and
   infinitesimal characterizations, one-column orthogonal extension (`snocDualCol`), full square
   unitary completion (`extendDualCols`), and relative unitary freedom (`W = V * H`).
3. **Dual complex Frobenius norm and unitary invariance**: the `ℝ[ε]`-valued Frobenius norm
   `dualFrobNorm`, vectorization identity `dualFrobNorm A = dualVecNorm (Function.uncurry A)`,
   agreement of the infinitesimal branch with the complex Frobenius norm `‖A.map snd‖ • ε`, norm
   axioms and adjoint symmetries, matrix-vector submultiplicativity
   `dualVecNorm (A *ᵥ x) ≤ dualFrobNorm A * dualVecNorm x`, isometric action of partially unitary
   matrices on `dualVecNorm`, and two-sided unitary invariance
   `dualFrobNorm (U * A * V) = dualFrobNorm A`.

## Main declarations

All declarations live in `namespace Papers.arxiv_2201_12781`:

* `eq_map_fst_inl_add_map_snd_inr`, `map_fst_conjTranspose`, `map_snd_conjTranspose`,
  `map_fst_mul`, `map_snd_mul`, `isHermitian_dualComplex_iff`,
  `isAppreciableVec_col_and_row_of_isUnit`: componentwise calculus, Hermiticity, and row/column
  appreciability of invertible matrices.
* `IsDualUnitary`, `isDualUnitary_iff_isOrthonormalDualBasis`, `IsPartiallyDualUnitary`,
  `isPartiallyDualUnitary_iff`, `isDualUnitary_iff_isPartiallyDualUnitary`: unitary and partially
  unitary dual complex matrices.
* `IsDualUnitary.mul_conjTranspose_self`, `isDualUnitary_iff_mem_unitary`,
  `isPartiallyDualUnitary_iff_fst_and_snd`, `IsPartiallyDualUnitary.fst_and_snd`,
  `IsPartiallyDualUnitary.le`: right-unitarity, group closure, and standard/infinitesimal
  characterizations.
* `snocDualCol`, `IsPartiallyDualUnitary.exists_snocDualCol`, `extendDualCols`,
  `isDualUnitary_extendDualCols_iff`, `IsPartiallyDualUnitary.exists_extendDualCols_isDualUnitary`,
  `IsPartiallyDualUnitary.exists_extendDualCols_isDualUnitary_of_lt`,
  `exists_isDualUnitary_mul_eq_of_extendDualCols`,
  `exists_isDualUnitary_mul_eq_of_extendDualCols_of_lt`: constructive column extension, unitary
  completion, and unitary transition between completions.
* `dualFrobNorm`, `dualFrobNorm_eq_dualVecNorm_uncurry`, `dualFrobNorm_of_map_fst_ne_zero`,
  `dualFrobNorm_of_map_fst_eq_zero`, `dualVecNorm_mulVec_le_dualFrobNorm_mul`,
  `dualVecNorm_mulVec_le_dualFrobNorm_mul_sq`, `IsPartiallyDualUnitary.dualVecNorm_mulVec`,
  `IsPartiallyDualUnitary.dualFrobNorm_mul_left`, `dualFrobNorm_unitary_mul`,
  `dualFrobNorm_mul_unitary`, `dualFrobNorm_unitary_mul_mul_unitary`,
  `dualFrobNorm_unitary_fin_two_witness`: dual Frobenius norm, submultiplicativity, isometry,
  unitary invariance, and `Fin 2` non-vacuity witness.

## Source correspondence

* Section 3 (`DCMbrain.tex`, lines 246–265):
  -  (standard and infinitesimal matrix parts): `eq_map_fst_inl_add_map_snd_inr`.
  -  (transpose and conjugate transpose of products): Mathlib's
    `Matrix.transpose_mul` and `Matrix.conjTranspose_mul`, complemented componentwise by
    `map_fst_conjTranspose`, `map_snd_conjTranspose`, `map_fst_mul`, and `map_snd_mul`.
  - Hermitian characterization (line 258): `isHermitian_dualComplex_iff`.
  - Unitary and partially unitary definitions and orthonormal column-basis equivalence
    (lines 258–259): `IsDualUnitary`, `isDualUnitary_iff_isOrthonormalDualBasis`,
    `IsPartiallyDualUnitary`, `isPartiallyDualUnitary_iff`.
  - Appreciability of rows and columns of invertible matrices (line 265):
    `isAppreciableVec_col_of_isUnit`, `isAppreciableVec_row_of_isUnit`,
    `isAppreciableVec_col_and_row_of_isUnit`.
*  (`DCMbrain.tex`, lines 267–289): `IsDualUnitary.mul_conjTranspose_self`,
  `isDualUnitary_iff_mem_unitary`.
*  (`DCMbrain.tex`, lines 293–307): `isPartiallyDualUnitary_iff_fst_and_snd`,
  `IsPartiallyDualUnitary.fst_and_snd`, `IsPartiallyDualUnitary.le`.
*  (`DCMbrain.tex`, lines 309–326): `snocDualCol`,
  `IsPartiallyDualUnitary.exists_snocDualCol`.
*  (`DCMbrain.tex`, lines 329–331): `extendDualCols`,
  `IsPartiallyDualUnitary.exists_extendDualCols_isDualUnitary`,
  `IsPartiallyDualUnitary.exists_extendDualCols_isDualUnitary_of_lt`.
*  (`DCMbrain.tex`, lines 334–349):
  `exists_isDualUnitary_mul_eq_of_extendDualCols`,
  `exists_isDualUnitary_mul_eq_of_extendDualCols_of_lt`.
* Section 3 Frobenius norm and submultiplicativity (`DCMbrain.tex`, lines 364–374):
  `dualFrobNorm`, `dualFrobNorm_eq_dualVecNorm_uncurry`, `dualFrobNorm_of_map_fst_ne_zero`,
  `dualFrobNorm_of_map_fst_eq_zero`, `dualVecNorm_mulVec_le_dualFrobNorm_mul`,
  `dualVecNorm_mulVec_le_dualFrobNorm_mul_sq`.
*  (`DCMbrain.tex`, lines 378–394): `IsPartiallyDualUnitary.dualVecNorm_mulVec`.
*  (`DCMbrain.tex`, lines 399–414):
  `IsPartiallyDualUnitary.dualFrobNorm_mul_left`, `dualFrobNorm_unitary_mul`,
  `dualFrobNorm_mul_unitary`, `dualFrobNorm_unitary_mul_mul_unitary`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2201_12781

open Matrix DualNumber TrivSqZeroExt
open scoped Matrix Papers.arxiv_2201_12781

/-! ### 1. Componentwise dual matrix calculus, Hermiticity, and invertibility -/

section DualComponents

private lemma ext_dual {R m n : Type*} {A B : Matrix m n R[ε]}
    (hf : A.map fst = B.map fst) (hs : A.map snd = B.map snd) : A = B := by
  ext i j : 2
  · exact congr_fun₂ hf i j
  · exact congr_fun₂ hs i j

/-- Decomposition of a dual-number matrix `A : Matrix m n R[ε]` into its standard part
`(A.map fst).map inl` and its infinitesimal part `(A.map snd).map inr`. -/
theorem eq_map_fst_inl_add_map_snd_inr {R m n : Type*} [AddZeroClass R] (A : Matrix m n R[ε]) :
    A = (A.map fst).map inl + (A.map snd).map inr := by
  ext i j : 2 <;> simp

@[scoped simp, scoped grind =] theorem map_fst_one {R n : Type*} [Zero R] [One R] [DecidableEq n] :
    (1 : Matrix n n R[ε]).map fst = 1 := by
  ext i j; by_cases h : i = j <;> simp [Matrix.one_apply, h]

@[scoped simp, scoped grind =] theorem map_snd_one {R n : Type*} [Zero R] [One R] [DecidableEq n] :
    (1 : Matrix n n R[ε]).map snd = 0 := by
  ext i j; by_cases h : i = j <;> simp [h]

/-- Standard part of the conjugate transpose `Aᴴ` of a dual-number matrix. -/
@[scoped simp, scoped grind =] theorem map_fst_conjTranspose {R m n : Type*} [Star R]
    (A : Matrix m n R[ε]) :
    Aᴴ.map fst = (A.map fst)ᴴ := rfl

/-- Infinitesimal part of the conjugate transpose `Aᴴ` of a dual-number matrix. -/
@[scoped simp, scoped grind =] theorem map_snd_conjTranspose {R m n : Type*} [Star R]
    (A : Matrix m n R[ε]) :
    Aᴴ.map snd = (A.map snd)ᴴ := rfl

/-- Standard part of a dual-number matrix product `A * B`. -/
@[scoped simp, scoped grind =] theorem map_fst_mul {R l m n : Type*} [Semiring R] [Fintype m]
    (A : Matrix l m R[ε]) (B : Matrix m n R[ε]) :
    (A * B).map fst = A.map fst * B.map fst := by
  ext i j; simp [Matrix.mul_apply, fst_sum]

/-- Infinitesimal part of a dual-number matrix product `A * B`. -/
@[scoped simp, scoped grind =] theorem map_snd_mul {R l m n : Type*} [Semiring R] [Fintype m]
    (A : Matrix l m R[ε]) (B : Matrix m n R[ε]) :
    (A * B).map snd = A.map fst * B.map snd + A.map snd * B.map fst := by
  ext i j; simp [Matrix.mul_apply, snd_sum, Finset.sum_add_distrib]

/-- A square dual complex matrix `A : Matrix n n ℂ[ε]` is Hermitian (`Aᴴ = A`) if and only if both
its standard part `A.map fst` and its infinitesimal part `A.map snd` are Hermitian complex
matrices. -/
theorem isHermitian_dualComplex_iff {n : Type*} (A : Matrix n n ℂ[ε]) :
    A.IsHermitian ↔ (A.map fst).IsHermitian ∧ (A.map snd).IsHermitian :=
  ⟨fun hA ↦ ⟨by rw [IsHermitian, ← map_fst_conjTranspose, hA.eq],
      by rw [IsHermitian, ← map_snd_conjTranspose, hA.eq]⟩,
    fun ⟨hf, hs⟩ ↦ ext_dual (by simpa using hf.eq) (by simpa using hs.eq)⟩

/-- Every column vector of an invertible square dual complex matrix `A : Matrix n n ℂ[ε]` is
appreciable. -/
theorem isAppreciableVec_col_of_isUnit {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ[ε]} (hA : IsUnit A) (j : n) :
    IsAppreciableVec (fun i ↦ A i j) := by
  obtain ⟨u, rfl⟩ := hA
  by_contra hnot
  rw [not_isAppreciableVec_iff_isInfinitesimalVec] at hnot
  have hmul : (((↑u⁻¹ : Matrix n n ℂ[ε]) * (u : Matrix n n ℂ[ε])) j j).fst = 0 := by
    rw [Matrix.mul_apply, fst_sum]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hk : ((u : Matrix n n ℂ[ε]) k j).fst = 0 := by simpa using hnot k
    simp [hk]
  rw [Units.inv_mul, Matrix.one_apply_eq, fst_one] at hmul
  exact one_ne_zero hmul

/-- Every row vector of an invertible square dual complex matrix `A : Matrix n n ℂ[ε]` is
appreciable. -/
theorem isAppreciableVec_row_of_isUnit {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ[ε]} (hA : IsUnit A) (i : n) :
    IsAppreciableVec (fun j ↦ A i j) := by
  obtain ⟨u, rfl⟩ := hA
  by_contra hnot
  rw [not_isAppreciableVec_iff_isInfinitesimalVec] at hnot
  have hmul : (((u : Matrix n n ℂ[ε]) * (↑u⁻¹ : Matrix n n ℂ[ε])) i i).fst = 0 := by
    rw [Matrix.mul_apply, fst_sum]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hk : ((u : Matrix n n ℂ[ε]) i k).fst = 0 := by simpa using hnot k
    simp [hk]
  rw [Units.mul_inv, Matrix.one_apply_eq, fst_one] at hmul
  exact one_ne_zero hmul

/-- If a square dual complex matrix `A : Matrix n n ℂ[ε]` is invertible, then all column and row
vectors of `A` are appreciable. -/
theorem isAppreciableVec_col_and_row_of_isUnit {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ[ε]} (hA : IsUnit A) :
    (∀ j, IsAppreciableVec (fun i ↦ A i j)) ∧
      (∀ i, IsAppreciableVec (fun j ↦ A i j)) :=
  ⟨isAppreciableVec_col_of_isUnit hA, isAppreciableVec_row_of_isUnit hA⟩

end DualComponents

/-! ### 2. Unitary and partially unitary dual complex matrices -/

section SquareUnitary

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- A square dual complex matrix `A : Matrix n n ℂ[ε]` is *unitary* if `Aᴴ * A = 1`. -/
def IsDualUnitary (A : Matrix n n ℂ[ε]) : Prop := Aᴴ * A = 1

/-- Definitional characterization of `IsDualUnitary`. -/
theorem isDualUnitary_def (A : Matrix n n ℂ[ε]) : IsDualUnitary A ↔ Aᴴ * A = 1 := Iff.rfl

@[simp, grind =] theorem isDualUnitary_iff (A : Matrix n n ℂ[ε]) :
    IsDualUnitary A ↔ Aᴴ * A = 1 := Iff.rfl

/-- A square dual complex matrix `A : Matrix n n ℂ[ε]` is unitary if and only if its column vectors
form an orthonormal basis of `(ℂ[ε])^n`. -/
theorem isDualUnitary_iff_isOrthonormalDualBasis (A : Matrix n n ℂ[ε]) :
    IsDualUnitary A ↔ IsOrthonormalDualBasis (fun j i ↦ A i j) := by
  rw [isDualUnitary_def, isOrthonormalDualBasis_iff, ← Matrix.ext_iff]
  exact forall₂_congr fun _ _ ↦ by simp [Matrix.mul_apply, dotProduct, Matrix.one_apply]

/-- If `A : Matrix n n ℂ[ε]` is unitary (`Aᴴ * A = 1`), then `A * Aᴴ = 1`. -/
theorem IsDualUnitary.mul_conjTranspose_self {A : Matrix n n ℂ[ε]} (hA : IsDualUnitary A) :
    A * Aᴴ = 1 := mul_eq_one_comm.mp hA

/-- Right-unitarity characterization `IsDualUnitary A ↔ A * Aᴴ = 1`. -/
theorem isDualUnitary_iff_mul_conjTranspose_self (A : Matrix n n ℂ[ε]) :
    IsDualUnitary A ↔ A * Aᴴ = 1 := mul_eq_one_comm

/-- `A : Matrix n n ℂ[ε]` satisfies `IsDualUnitary A` if and only if `A` belongs to the unitary
group `unitary (Matrix n n ℂ[ε])`. -/
@[grind =] theorem isDualUnitary_iff_mem_unitary (A : Matrix n n ℂ[ε]) :
    IsDualUnitary A ↔ A ∈ unitary (Matrix n n ℂ[ε]) := by
  rw [isDualUnitary_def, Unitary.mem_iff, Matrix.star_eq_conjTranspose]
  exact ⟨fun h ↦ ⟨h, mul_eq_one_comm.mp h⟩, And.left⟩

/-- Every unitary dual complex matrix is invertible (`IsUnit A`). -/
theorem IsDualUnitary.isUnit {A : Matrix n n ℂ[ε]} (hA : IsDualUnitary A) : IsUnit A :=
  ⟨⟨A, Aᴴ, hA.mul_conjTranspose_self, hA⟩, rfl⟩

/-- The identity matrix `1 : Matrix n n ℂ[ε]` is unitary. -/
theorem isDualUnitary_one : IsDualUnitary (1 : Matrix n n ℂ[ε]) := by simp

/-- The product of two unitary dual complex matrices is unitary. -/
theorem IsDualUnitary.mul {A B : Matrix n n ℂ[ε]} (hA : IsDualUnitary A) (hB : IsDualUnitary B) :
    IsDualUnitary (A * B) := by
  rw [isDualUnitary_iff_mem_unitary] at hA hB ⊢; exact mul_mem hA hB

/-- The conjugate transpose `Aᴴ` of a unitary dual complex matrix `A` is unitary. -/
theorem IsDualUnitary.conjTranspose {A : Matrix n n ℂ[ε]} (hA : IsDualUnitary A) :
    IsDualUnitary Aᴴ := by
  rw [isDualUnitary_def, conjTranspose_conjTranspose]; exact hA.mul_conjTranspose_self

theorem isDualUnitary_conjTranspose_iff (A : Matrix n n ℂ[ε]) :
    IsDualUnitary Aᴴ ↔ IsDualUnitary A :=
  ⟨fun h ↦ by simpa using h.conjTranspose, IsDualUnitary.conjTranspose⟩

/-- The transpose `Aᵀ` of a unitary dual complex matrix `A` is unitary. -/
theorem IsDualUnitary.transpose {A : Matrix n n ℂ[ε]} (hA : IsDualUnitary A) :
    IsDualUnitary Aᵀ := by
  have h : Aᵀᴴ * Aᵀ = (A * Aᴴ)ᵀ := Matrix.ext fun i j ↦ by simp [Matrix.mul_apply, mul_comm]
  rw [isDualUnitary_def, h, hA.mul_conjTranspose_self, transpose_one]

theorem isDualUnitary_transpose_iff (A : Matrix n n ℂ[ε]) :
    IsDualUnitary Aᵀ ↔ IsDualUnitary A :=
  ⟨fun h ↦ by simpa using h.transpose, IsDualUnitary.transpose⟩

/-- Entrywise complex conjugation `A.map star` preserves `IsDualUnitary`. -/
theorem IsDualUnitary.map_star {A : Matrix n n ℂ[ε]} (hA : IsDualUnitary A) :
    IsDualUnitary (A.map star) := by
  have h : A.map star = (Aᴴ)ᵀ := rfl
  rw [h]; exact hA.conjTranspose.transpose

theorem isDualUnitary_map_star_iff (A : Matrix n n ℂ[ε]) :
    IsDualUnitary (A.map star) ↔ IsDualUnitary A :=
  ⟨fun h ↦ by
    have hss : (A.map star).map star = A := Matrix.ext fun i j ↦ star_star (A i j)
    simpa only [hss] using h.map_star, IsDualUnitary.map_star⟩

end SquareUnitary

section PartiallyUnitary

/-- A dual complex matrix `U : Matrix n k ℂ[ε]` is *partially unitary* if its column vectors are
unit dual complex vectors and pairwise orthogonal. -/
def IsPartiallyDualUnitary {n k : Type*} [Fintype n] (U : Matrix n k ℂ[ε]) : Prop :=
  (∀ j, IsUnitDualVec (fun i ↦ U i j)) ∧
    ∀ j₁ j₂, j₁ ≠ j₂ → star (fun i ↦ U i j₁) ⬝ᵥ (fun i ↦ U i j₂) = 0

/-- Definitional characterization of `IsPartiallyDualUnitary`. -/
theorem isPartiallyDualUnitary_def {n k : Type*} [Fintype n] (U : Matrix n k ℂ[ε]) :
    IsPartiallyDualUnitary U ↔ (∀ j, IsUnitDualVec (fun i ↦ U i j)) ∧
      ∀ j₁ j₂, j₁ ≠ j₂ → star (fun i ↦ U i j₁) ⬝ᵥ (fun i ↦ U i j₂) = 0 := Iff.rfl

@[simp, grind =] theorem isPartiallyDualUnitary_iff {n k : Type*} [Fintype n] [DecidableEq k]
    (U : Matrix n k ℂ[ε]) : IsPartiallyDualUnitary U ↔ Uᴴ * U = 1 := by
  rw [isPartiallyDualUnitary_def]; simp_rw [isUnitDualVec_iff_dotProduct_self]
  rw [← Matrix.ext_iff]
  have entry_eq : ∀ j₁ j₂ : k, (Uᴴ * U) j₁ j₂ = star (fun i ↦ U i j₁) ⬝ᵥ (fun i ↦ U i j₂) :=
    fun _ _ ↦ by simp [Matrix.mul_apply, dotProduct]
  simp_rw [entry_eq, Matrix.one_apply]
  refine ⟨fun ⟨hdiag, hoff⟩ j₁ j₂ ↦ ?_, fun h ↦
    ⟨fun j ↦ by simpa using h j j, fun j₁ j₂ hne ↦ by simpa [hne] using h j₁ j₂⟩⟩
  by_cases h : j₁ = j₂
  · subst h; simp [hdiag j₁]
  · simp [h, hoff j₁ j₂ h]

/-- A square dual complex matrix is unitary if and only if it is partially unitary. -/
theorem isDualUnitary_iff_isPartiallyDualUnitary {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ[ε]) : IsDualUnitary A ↔ IsPartiallyDualUnitary A := by
  rw [isDualUnitary_def, isPartiallyDualUnitary_iff]

/-- Every column of a partially unitary dual complex matrix is a unit dual complex vector. -/
theorem IsPartiallyDualUnitary.isUnitDualVec_col {n k : Type*} [Fintype n]
    {U : Matrix n k ℂ[ε]} (hU : IsPartiallyDualUnitary U) (j : k) :
    IsUnitDualVec (fun i ↦ U i j) := hU.1 j

/-- Every column of a partially unitary dual complex matrix is appreciable. -/
theorem IsPartiallyDualUnitary.isAppreciableVec_col {n k : Type*} [Fintype n]
    {U : Matrix n k ℂ[ε]} (hU : IsPartiallyDualUnitary U) (j : k) :
    IsAppreciableVec (fun i ↦ U i j) := (hU.isUnitDualVec_col j).isAppreciableVec

/-- Reindexing rows and columns along equivalences preserves `IsPartiallyDualUnitary`. -/
theorem IsPartiallyDualUnitary.reindex {m m' k k' : Type*} [Fintype m] [Fintype m']
    (e₁ : m ≃ m') (e₂ : k ≃ k') {U : Matrix m k ℂ[ε]} (hU : IsPartiallyDualUnitary U) :
    IsPartiallyDualUnitary (Matrix.reindex e₁ e₂ U) := by
  classical
  rw [isPartiallyDualUnitary_iff] at hU ⊢; refine Matrix.ext fun j₁ j₂ ↦ ?_
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hsum : (∑ i : m', (Matrix.reindex e₁ e₂ U)ᴴ j₁ i * Matrix.reindex e₁ e₂ U i j₂) =
      ∑ i : m, Uᴴ (e₂.symm j₁) i * U i (e₂.symm j₂) := by
    rw [← Equiv.sum_comp e₁]; simp [Matrix.reindex_apply, conjTranspose_apply]
  rw [hsum, ← Matrix.mul_apply, hU, Matrix.one_apply]; simp [Equiv.eq_symm_apply]

/-- Reindexing along an equivalence `e : m ≃ n` preserves `IsDualUnitary`. -/
theorem IsDualUnitary.reindex {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (e : m ≃ n) {A : Matrix m m ℂ[ε]} (hA : IsDualUnitary A) :
    IsDualUnitary (Matrix.reindex e e A) := by
  rw [isDualUnitary_iff_isPartiallyDualUnitary] at hA ⊢; exact hA.reindex e e

/-- Standard and infinitesimal part characterization of partially unitary dual complex matrices:
`U : Matrix n k ℂ[ε]` is partially unitary if and only if `(U.map fst)ᴴ * U.map fst = 1` and
`(U.map fst)ᴴ * U.map snd + (U.map snd)ᴴ * U.map fst = 0`. -/
theorem isPartiallyDualUnitary_iff_fst_and_snd {n k : Type*} [Fintype n] [DecidableEq k]
    (U : Matrix n k ℂ[ε]) : IsPartiallyDualUnitary U ↔
      (U.map fst)ᴴ * U.map fst = 1 ∧ (U.map fst)ᴴ * U.map snd + (U.map snd)ᴴ * U.map fst = 0 := by
  rw [isPartiallyDualUnitary_iff]
  refine ⟨fun hU ↦ ?_, fun ⟨hf, hs⟩ ↦ ext_dual (by simpa using hf) (by simpa using hs)⟩
  have hf := congrArg (Matrix.map · fst) hU; have hs := congrArg (Matrix.map · snd) hU
  simp only [map_fst_mul, map_fst_conjTranspose, map_fst_one] at hf
  simp only [map_snd_mul, map_fst_conjTranspose, map_snd_conjTranspose, map_snd_one] at hs
  exact ⟨hf, hs⟩

/-- If `U : Matrix n k ℂ[ε]` is partially unitary with finite index types `n` and `k`, then
`Fintype.card k ≤ Fintype.card n`. -/
theorem IsPartiallyDualUnitary.card_le {n k : Type*} [Fintype n] [Fintype k]
    {U : Matrix n k ℂ[ε]} (hU : IsPartiallyDualUnitary U) : Fintype.card k ≤ Fintype.card n := by
  classical
  obtain ⟨hfst, _⟩ := (isPartiallyDualUnitary_iff_fst_and_snd U).mp hU
  have hinj : Function.Injective (Matrix.toLin' (U.map fst)) :=
    Function.LeftInverse.injective (g := Matrix.toLin' (U.map fst)ᴴ) fun x ↦ by simp [hfst]
  simpa [Module.finrank_fintype_fun_eq_card] using LinearMap.finrank_le_finrank_of_injective hinj

/-- If `U : Matrix (Fin n) (Fin k) ℂ[ε]` is partially unitary, then `k ≤ n`. -/
theorem IsPartiallyDualUnitary.le {n k : ℕ} {U : Matrix (Fin n) (Fin k) ℂ[ε]}
    (hU : IsPartiallyDualUnitary U) : k ≤ n := by simpa using hU.card_le

/-- Concrete `Fin n × Fin k` standard and infinitesimal characterization of partially unitary dual
complex matrices (note that `k ≤ n` holds automatically via `IsPartiallyDualUnitary.le`). -/
theorem IsPartiallyDualUnitary.fst_and_snd {n k : ℕ} {U : Matrix (Fin n) (Fin k) ℂ[ε]}
    (hU : IsPartiallyDualUnitary U) :
    (U.map fst)ᴴ * U.map fst = 1 ∧ (U.map fst)ᴴ * U.map snd + (U.map snd)ᴴ * U.map fst = 0 :=
  (isPartiallyDualUnitary_iff_fst_and_snd U).mp hU

end PartiallyUnitary

/-! ### 3. Column extension and unitary completion (`Fin n × Fin k`) -/

section ColumnExtension

/-- Append a column vector `v : Fin n → ℂ[ε]` to `U : Matrix (Fin n) (Fin k) ℂ[ε]`, forming
`(U, v) : Matrix (Fin n) (Fin (k + 1)) ℂ[ε]`. -/
def snocDualCol {n k : ℕ} (U : Matrix (Fin n) (Fin k) ℂ[ε]) (v : Fin n → ℂ[ε]) :
    Matrix (Fin n) (Fin (k + 1)) ℂ[ε] :=
  Matrix.of fun i j ↦ Fin.lastCases (v i) (U i) j

/-- Definitional formula for `snocDualCol`. -/
theorem snocDualCol_def {n k : ℕ} (U : Matrix (Fin n) (Fin k) ℂ[ε]) (v : Fin n → ℂ[ε]) :
    snocDualCol U v = Matrix.of fun i j ↦ Fin.lastCases (v i) (U i) j := rfl

@[simp, grind =] theorem snocDualCol_apply_castSucc {n k : ℕ} (U : Matrix (Fin n) (Fin k) ℂ[ε])
    (v : Fin n → ℂ[ε]) (i : Fin n) (j : Fin k) :
    snocDualCol U v i j.castSucc = U i j := by simp [snocDualCol]

@[simp, grind =] theorem snocDualCol_apply_last {n k : ℕ} (U : Matrix (Fin n) (Fin k) ℂ[ε])
    (v : Fin n → ℂ[ε]) (i : Fin n) :
    snocDualCol U v i (Fin.last k) = v i := by simp [snocDualCol]

private lemma star_dotProduct_eq_zero {R α : Type*} [CommSemiring R] [StarRing R] [Fintype α]
    {u v : α → R} (h : star u ⬝ᵥ v = 0) : star v ⬝ᵥ u = 0 := by
  rw [star_dotProduct v u, h, star_zero]

/-- Characterization of when `snocDualCol U v` is partially unitary: `U` is partially unitary, `v`
is a unit dual complex vector, and `v` is orthogonal to every column of `U`. -/
theorem isPartiallyDualUnitary_snocDualCol_iff {n k : ℕ} (U : Matrix (Fin n) (Fin k) ℂ[ε])
    (v : Fin n → ℂ[ε]) :
    IsPartiallyDualUnitary (snocDualCol U v) ↔
      IsPartiallyDualUnitary U ∧ IsUnitDualVec v ∧
        ∀ j : Fin k, star (fun i ↦ U i j) ⬝ᵥ v = 0 := by
  rw [isPartiallyDualUnitary_def, isPartiallyDualUnitary_def]
  constructor
  · rintro ⟨hunit, horth⟩
    refine ⟨⟨fun j ↦ by simpa using hunit j.castSucc,
      fun j₁ j₂ hne ↦ by simpa using horth j₁.castSucc j₂.castSucc (Fin.castSucc_inj.not.mpr hne)⟩,
      by simpa using hunit (Fin.last k),
      fun j ↦ by simpa using horth j.castSucc (Fin.last k) (Fin.castSucc_ne_last j)⟩
  · rintro ⟨⟨hU_unit, hU_orth⟩, hv_unit, hv_orth⟩
    refine ⟨fun j ↦ Fin.lastCases (by simpa using hv_unit) (fun j₀ ↦ by simpa using hU_unit j₀) j,
      fun j₁ j₂ ↦ Fin.lastCases ?_ (fun a ↦ ?_) j₁⟩
    · refine Fin.lastCases (fun h ↦ (h rfl).elim) (fun b _ ↦ ?_) j₂
      simp only [snocDualCol_apply_last, snocDualCol_apply_castSucc]
      exact star_dotProduct_eq_zero (hv_orth b)
    · refine Fin.lastCases (fun _ ↦ by simpa using hv_orth a)
        (fun b hab ↦ by simpa using hU_orth a b (Fin.castSucc_inj.not.mp hab)) j₂

/-- If `U : Matrix (Fin n) (Fin k) ℂ[ε]` is partially unitary and `k < n`, then there exists a
dual complex vector `v : Fin n → ℂ[ε]` such that `snocDualCol U v` is partially unitary. -/
theorem IsPartiallyDualUnitary.exists_snocDualCol {n k : ℕ} {U : Matrix (Fin n) (Fin k) ℂ[ε]}
    (hU : IsPartiallyDualUnitary U) (hk : k < n) :
    ∃ v : Fin n → ℂ[ε], IsPartiallyDualUnitary (snocDualCol U v) := by
  let uSt : Fin k → EuclideanSpace ℂ (Fin n) := fun j ↦ WithLp.toLp 2 (fun i ↦ (U i j).fst)
  let L : (Fin k → ℂ) →ₗ[ℂ] EuclideanSpace ℂ (Fin n) := Fintype.linearCombination ℂ uSt
  let S : Submodule ℂ (EuclideanSpace ℂ (Fin n)) := LinearMap.range L
  have hrank_le : Module.finrank ℂ S ≤ k := by
    simpa [S, Module.finrank_fin_fun] using LinearMap.finrank_range_le L
  have hrank_orth : 0 < Module.finrank ℂ Sᗮ := by
    have hsum := Submodule.finrank_add_finrank_orthogonal S
    rw [finrank_euclideanSpace_fin] at hsum; omega
  obtain ⟨w, hw_mem, hw_ne⟩ : ∃ w ∈ Sᗮ, w ≠ 0 :=
    Submodule.exists_mem_ne_zero_of_ne_bot fun hbot ↦ by
      rw [hbot, finrank_bot] at hrank_orth; exact lt_irrefl 0 hrank_orth
  let w₀ : EuclideanSpace ℂ (Fin n) := (‖w‖⁻¹ : ℝ) • w
  have hw₀_mem : w₀ ∈ Sᗮ := Sᗮ.smul_mem (‖w‖⁻¹ : ℝ) hw_mem
  have hw₀_norm : ‖w₀‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw_ne)]
  let vSt : Fin n → ℂ := w₀.ofLp
  have hvSt_unit : star vSt ⬝ᵥ vSt = 1 := by
    have hinner : inner ℂ w₀ w₀ = (1 : ℂ) := by rw [inner_self_eq_norm_sq_to_K, hw₀_norm]; simp
    have heq : star vSt ⬝ᵥ vSt = inner ℂ w₀ w₀ := by
      rw [PiLp.inner_apply, dotProduct]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [vSt, Complex.conj_mul']
    exact heq.trans hinner
  have hvSt_orth : ∀ j : Fin k, star (fun i ↦ (U i j).fst) ⬝ᵥ vSt = 0 := fun j ↦ by
    have hj_mem : uSt j ∈ S := ⟨Pi.single j 1, by simp [L]⟩
    have hinner : inner ℂ (uSt j) w₀ = 0 := (Submodule.mem_orthogonal S w₀).mp hw₀_mem _ hj_mem
    rw [← hinner, PiLp.inner_apply]; simp [dotProduct, uSt, vSt, mul_comm]
  have hvSt_orth' : ∀ j : Fin k, star vSt ⬝ᵥ (fun i ↦ (U i j).fst) = 0 := fun j ↦
    star_dotProduct_eq_zero (hvSt_orth j)
  let vInf : Fin n → ℂ :=
    -∑ j : Fin k, (star (fun i ↦ (U i j).snd) ⬝ᵥ vSt) • (fun i ↦ (U i j).fst)
  have hvSt_vInf : star vSt ⬝ᵥ vInf = 0 := by
    simp [vInf, dotProduct_neg, dotProduct_sum, dotProduct_smul, hvSt_orth']
  have hvInf_vSt : star vInf ⬝ᵥ vSt = 0 := star_dotProduct_eq_zero hvSt_vInf
  let v : Fin n → ℂ[ε] := fun i ↦ inl (vSt i) + inr (vInf i)
  refine ⟨v, (isPartiallyDualUnitary_snocDualCol_iff U v).mpr ⟨hU, ?_, ?_⟩⟩
  · rw [isUnitDualVec_iff_dotProduct_self]
    ext
    · simpa [v, dotProduct, fst_sum] using hvSt_unit
    · have hsnd : (star v ⬝ᵥ v).snd = star vSt ⬝ᵥ vInf + star vInf ⬝ᵥ vSt := by
        simp [v, dotProduct, snd_sum, Finset.sum_add_distrib, add_comm]
      rw [hsnd, hvSt_vInf, hvInf_vSt, add_zero, snd_one]
  · intro j₀
    obtain ⟨hfst_U, _⟩ := hU.fst_and_snd
    ext
    · simpa [v, dotProduct, fst_sum] using hvSt_orth j₀
    · have hsnd : (star (fun i ↦ U i j₀) ⬝ᵥ v).snd =
          star (fun i ↦ (U i j₀).fst) ⬝ᵥ vInf + star (fun i ↦ (U i j₀).snd) ⬝ᵥ vSt := by
        simp [v, dotProduct, snd_sum, Finset.sum_add_distrib]
      have hcol : ∀ j : Fin k,
          star (fun i ↦ (U i j₀).fst) ⬝ᵥ (fun i ↦ (U i j).fst) = if j₀ = j then 1 else 0 :=
        fun j ↦ by
          simpa [Matrix.mul_apply, dotProduct, Matrix.one_apply] using congr_fun₂ hfst_U j₀ j
      have hvInf_proj :
          star (fun i ↦ (U i j₀).fst) ⬝ᵥ vInf = -(star (fun i ↦ (U i j₀).snd) ⬝ᵥ vSt) := by
        simp [vInf, dotProduct_neg, dotProduct_sum, dotProduct_smul, hcol]
      rw [hsnd, hvInf_proj, neg_add_cancel, snd_zero]

/-- Horizontally concatenate `U : Matrix (Fin n) (Fin k) R` and
`V : Matrix (Fin n) (Fin (n - k)) R` when `k ≤ n` into `(U, V) : Matrix (Fin n) (Fin n) R`. -/
def extendDualCols {R : Type*} {n k : ℕ} (hk : k ≤ n) (U : Matrix (Fin n) (Fin k) R)
    (V : Matrix (Fin n) (Fin (n - k)) R) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun (i : Fin n) (j : Fin n) ↦
    if h : (j : ℕ) < k then U i ⟨j, h⟩ else V i ⟨(j : ℕ) - k, by omega⟩

/-- Definitional formula for `extendDualCols`. -/
theorem extendDualCols_def {R : Type*} {n k : ℕ} (hk : k ≤ n) (U : Matrix (Fin n) (Fin k) R)
    (V : Matrix (Fin n) (Fin (n - k)) R) :
    extendDualCols hk U V = Matrix.of fun (i : Fin n) (j : Fin n) ↦
      if h : (j : ℕ) < k then U i ⟨j, h⟩ else V i ⟨(j : ℕ) - k, by omega⟩ := rfl

theorem extendDualCols_apply_of_lt {R : Type*} {n k : ℕ} (hk : k ≤ n)
    (U : Matrix (Fin n) (Fin k) R) (V : Matrix (Fin n) (Fin (n - k)) R) (i j : Fin n)
    (hj : (j : ℕ) < k) : extendDualCols hk U V i j = U i ⟨j, hj⟩ := by simp [extendDualCols, hj]

theorem extendDualCols_apply_of_le {R : Type*} {n k : ℕ} (hk : k ≤ n)
    (U : Matrix (Fin n) (Fin k) R) (V : Matrix (Fin n) (Fin (n - k)) R) (i j : Fin n)
    (hj : k ≤ (j : ℕ)) : extendDualCols hk U V i j = V i ⟨(j : ℕ) - k, by omega⟩ := by
  simp [extendDualCols, not_lt.mpr hj]

@[simp, grind =] theorem extendDualCols_apply_left {R : Type*} {n k : ℕ} (hk : k ≤ n)
    (U : Matrix (Fin n) (Fin k) R) (V : Matrix (Fin n) (Fin (n - k)) R) (i : Fin n) (j : Fin k) :
    extendDualCols hk U V i (Fin.castLE hk j) = U i j := by simp [extendDualCols, j.isLt]

@[simp, grind =] theorem extendDualCols_apply_right {R : Type*} {n k : ℕ} (hk : k ≤ n)
    (U : Matrix (Fin n) (Fin k) R) (V : Matrix (Fin n) (Fin (n - k)) R) (i : Fin n)
    (j : Fin (n - k)) : extendDualCols hk U V i ⟨k + j, by omega⟩ = V i j := by
  have hnot : ¬k + (j : ℕ) < k := by omega
  simp [extendDualCols, hnot]

@[simp, grind =] theorem map_extendDualCols {R S : Type*} {n k : ℕ} (f : R → S) (hk : k ≤ n)
    (U : Matrix (Fin n) (Fin k) R) (V : Matrix (Fin n) (Fin (n - k)) R) :
    (extendDualCols hk U V).map f = extendDualCols hk (U.map f) (V.map f) := by
  ext i j; by_cases hj : (j : ℕ) < k <;> simp [extendDualCols, hj]

private def finSplitEquiv {n k : ℕ} (hk : k ≤ n) : Fin k ⊕ Fin (n - k) ≃ Fin n :=
  finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hk))

private lemma extendDualCols_apply_finSplitEquiv_inl {R : Type*} {n k : ℕ} (hk : k ≤ n)
    (U : Matrix (Fin n) (Fin k) R) (V : Matrix (Fin n) (Fin (n - k)) R) (i : Fin n) (j : Fin k) :
    extendDualCols hk U V i (finSplitEquiv hk (Sum.inl j)) = U i j := by
  simp [finSplitEquiv, extendDualCols, j.isLt]

private lemma extendDualCols_apply_finSplitEquiv_inr {R : Type*} {n k : ℕ} (hk : k ≤ n)
    (U : Matrix (Fin n) (Fin k) R) (V : Matrix (Fin n) (Fin (n - k)) R) (i : Fin n)
    (j : Fin (n - k)) : extendDualCols hk U V i (finSplitEquiv hk (Sum.inr j)) = V i j := by
  have hnot : ¬k + (j : ℕ) < k := by omega
  simp [finSplitEquiv, extendDualCols, hnot]

/-- Outer-product splitting `(U, V)(U, V)^* = U U^* + V V^*` for `extendDualCols hk U V`. -/
theorem extendDualCols_mul_conjTranspose {n k : ℕ} (hk : k ≤ n)
    (U : Matrix (Fin n) (Fin k) ℂ[ε]) (V : Matrix (Fin n) (Fin (n - k)) ℂ[ε]) :
    extendDualCols hk U V * (extendDualCols hk U V)ᴴ = U * Uᴴ + V * Vᴴ := by
  refine Matrix.ext fun i₁ i₂ ↦ ?_
  rw [Matrix.mul_apply, ← Equiv.sum_comp (finSplitEquiv hk), Fintype.sum_sum_type,
    Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply]
  exact congrArg₂ (· + ·)
    (Finset.sum_congr rfl fun j _ ↦ by
      simp [conjTranspose_apply, extendDualCols_apply_finSplitEquiv_inl])
    (Finset.sum_congr rfl fun j _ ↦ by
      simp [conjTranspose_apply, extendDualCols_apply_finSplitEquiv_inr])

/-- Block Gram criterion for unitarity of `(U, V) = extendDualCols hk U V`:
`IsDualUnitary (extendDualCols hk U V) ↔ Uᴴ * U = 1 ∧ Uᴴ * V = 0 ∧ Vᴴ * V = 1`. -/
@[grind =] theorem isDualUnitary_extendDualCols_iff {n k : ℕ} (hk : k ≤ n)
    (U : Matrix (Fin n) (Fin k) ℂ[ε]) (V : Matrix (Fin n) (Fin (n - k)) ℂ[ε]) :
    IsDualUnitary (extendDualCols hk U V) ↔ Uᴴ * U = 1 ∧ Uᴴ * V = 0 ∧ Vᴴ * V = 1 := by
  rw [isDualUnitary_def, ← Matrix.ext_iff]
  have heq : (∀ j₁ j₂ : Fin n,
      ((extendDualCols hk U V)ᴴ * extendDualCols hk U V) j₁ j₂ =
        (1 : Matrix (Fin n) (Fin n) ℂ[ε]) j₁ j₂) ↔
      ∀ s₁ s₂ : Fin k ⊕ Fin (n - k),
        ((extendDualCols hk U V)ᴴ * extendDualCols hk U V)
          (finSplitEquiv hk s₁) (finSplitEquiv hk s₂) =
          (1 : Matrix (Fin n) (Fin n) ℂ[ε]) (finSplitEquiv hk s₁) (finSplitEquiv hk s₂) :=
    ⟨fun h s₁ s₂ ↦ h _ _, fun h j₁ j₂ ↦ by
      have h₁ := (finSplitEquiv hk).apply_symm_apply j₁
      have h₂ := (finSplitEquiv hk).apply_symm_apply j₂
      exact h₁ ▸ h₂ ▸ h ((finSplitEquiv hk).symm j₁) ((finSplitEquiv hk).symm j₂)⟩
  rw [heq]
  constructor
  · intro h
    refine ⟨Matrix.ext fun a b ↦ ?_, Matrix.ext fun a b ↦ ?_, Matrix.ext fun a b ↦ ?_⟩
    · simpa [Matrix.mul_apply, Matrix.one_apply, (finSplitEquiv hk).injective.eq_iff,
        extendDualCols_apply_finSplitEquiv_inl] using h (Sum.inl a) (Sum.inl b)
    · simpa [Matrix.mul_apply, Matrix.one_apply, (finSplitEquiv hk).injective.eq_iff,
        extendDualCols_apply_finSplitEquiv_inl, extendDualCols_apply_finSplitEquiv_inr] using
        h (Sum.inl a) (Sum.inr b)
    · simpa [Matrix.mul_apply, Matrix.one_apply, (finSplitEquiv hk).injective.eq_iff,
        extendDualCols_apply_finSplitEquiv_inr] using h (Sum.inr a) (Sum.inr b)
  · rintro ⟨hUU, hUV, hVV⟩ s₁ s₂
    rcases s₁ with a | a <;> rcases s₂ with b | b
    · simpa [Matrix.mul_apply, Matrix.one_apply, (finSplitEquiv hk).injective.eq_iff,
        extendDualCols_apply_finSplitEquiv_inl] using congr_fun₂ hUU a b
    · simpa [Matrix.mul_apply, Matrix.one_apply, (finSplitEquiv hk).injective.eq_iff,
        extendDualCols_apply_finSplitEquiv_inl, extendDualCols_apply_finSplitEquiv_inr] using
        congr_fun₂ hUV a b
    · have hVU : Vᴴ * U = 0 := by simpa using congrArg conjTranspose hUV
      simpa [Matrix.mul_apply, Matrix.one_apply, (finSplitEquiv hk).injective.eq_iff,
        extendDualCols_apply_finSplitEquiv_inl, extendDualCols_apply_finSplitEquiv_inr] using
        congr_fun₂ hVU a b
    · simpa [Matrix.mul_apply, Matrix.one_apply, (finSplitEquiv hk).injective.eq_iff,
        extendDualCols_apply_finSplitEquiv_inr] using congr_fun₂ hVV a b

private lemma exists_unitary_completion_aux (n : ℕ) :
    ∀ (d k : ℕ) (hkd : k + d = n) {U : Matrix (Fin n) (Fin k) ℂ[ε]},
      IsPartiallyDualUnitary U →
      ∃ Q : Matrix (Fin n) (Fin n) ℂ[ε],
        IsDualUnitary Q ∧ ∀ (i : Fin n) (j : Fin k), Q i ⟨j, by omega⟩ = U i j
  | 0, k, hkd, U, hU => by
    have hkn : k = n := by omega
    subst hkn
    exact ⟨U, (isDualUnitary_iff_isPartiallyDualUnitary U).mpr hU, fun _ _ ↦ rfl⟩
  | d + 1, k, hkd, U, hU => by
    obtain ⟨v, hv⟩ := hU.exists_snocDualCol (by omega)
    obtain ⟨Q, hQ_unit, hQ_col⟩ := exists_unitary_completion_aux n d (k + 1) (by omega) hv
    exact ⟨Q, hQ_unit, fun i j ↦ by simpa using hQ_col i j.castSucc⟩

/-- If `U : Matrix (Fin n) (Fin k) ℂ[ε]` is partially unitary and `k ≤ n`, then there exists
`V : Matrix (Fin n) (Fin (n - k)) ℂ[ε]` such that `extendDualCols hk U V` is unitary. -/
theorem IsPartiallyDualUnitary.exists_extendDualCols_isDualUnitary {n k : ℕ}
    {U : Matrix (Fin n) (Fin k) ℂ[ε]} (hU : IsPartiallyDualUnitary U) (hk : k ≤ n) :
    ∃ V : Matrix (Fin n) (Fin (n - k)) ℂ[ε], IsDualUnitary (extendDualCols hk U V) := by
  obtain ⟨Q, hQ_unit, hQ_col⟩ :=
    exists_unitary_completion_aux n (n - k) k (Nat.add_sub_of_le hk) hU
  let V : Matrix (Fin n) (Fin (n - k)) ℂ[ε] := Matrix.of fun i j ↦ Q i ⟨k + j, by omega⟩
  refine ⟨V, ?_⟩
  have hQ_eq : extendDualCols hk U V = Q := Matrix.ext fun i j ↦ by
    by_cases hj : (j : ℕ) < k
    · rw [extendDualCols_apply_of_lt hk U V i j hj, ← hQ_col i ⟨j, hj⟩]
    · have hle : k ≤ (j : ℕ) := not_lt.mp hj
      rw [extendDualCols_apply_of_le hk U V i j hle]
      simp only [V, of_apply]
      exact congrArg (Q i) (Fin.ext (Nat.add_sub_of_le hle))
  rwa [hQ_eq]

/-- Strict-inequality (`k < n`) specialization of unitary completion: every partially unitary
`U : Matrix (Fin n) (Fin k) ℂ[ε]` with `k < n` extends via some
`V : Matrix (Fin n) (Fin (n - k)) ℂ[ε]` to a unitary matrix `extendDualCols hk.le U V`. -/
theorem IsPartiallyDualUnitary.exists_extendDualCols_isDualUnitary_of_lt {n k : ℕ}
    {U : Matrix (Fin n) (Fin k) ℂ[ε]} (hU : IsPartiallyDualUnitary U) (hk : k < n) :
    ∃ V : Matrix (Fin n) (Fin (n - k)) ℂ[ε], IsDualUnitary (extendDualCols hk.le U V) :=
  hU.exists_extendDualCols_isDualUnitary hk.le

/-- If `extendDualCols hk U V` and `extendDualCols hk U W` are both unitary dual complex matrices
with `k ≤ n`, then there exists a unitary matrix `H : Matrix (Fin (n - k)) (Fin (n - k)) ℂ[ε]`
such that `W = V * H`. -/
theorem exists_isDualUnitary_mul_eq_of_extendDualCols {n k : ℕ} (hk : k ≤ n)
    {U : Matrix (Fin n) (Fin k) ℂ[ε]} {V W : Matrix (Fin n) (Fin (n - k)) ℂ[ε]}
    (hUV : IsDualUnitary (extendDualCols hk U V))
    (hUW : IsDualUnitary (extendDualCols hk U W)) :
    ∃ H : Matrix (Fin (n - k)) (Fin (n - k)) ℂ[ε], IsDualUnitary H ∧ W = V * H := by
  obtain ⟨_, _, hVV⟩ := (isDualUnitary_extendDualCols_iff hk U V).mp hUV
  obtain ⟨_, _, hWW⟩ := (isDualUnitary_extendDualCols_iff hk U W).mp hUW
  have hsumV : U * Uᴴ + V * Vᴴ = 1 := by
    rw [← extendDualCols_mul_conjTranspose hk U V]; exact hUV.mul_conjTranspose_self
  have hsumW : U * Uᴴ + W * Wᴴ = 1 := by
    rw [← extendDualCols_mul_conjTranspose hk U W]; exact hUW.mul_conjTranspose_self
  have hproj : V * Vᴴ = W * Wᴴ := add_left_cancel (hsumV.trans hsumW.symm)
  refine ⟨Vᴴ * W, ?_, ?_⟩
  · rw [isDualUnitary_def, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc,
      ← Matrix.mul_assoc V Vᴴ W, hproj, Matrix.mul_assoc W Wᴴ W, hWW, Matrix.mul_one, hWW]
  · rw [← Matrix.mul_assoc, hproj, Matrix.mul_assoc, hWW, Matrix.mul_one]

/-- Strict-inequality (`k < n`) specialization of relative unitary freedom between two unitary
completions `extendDualCols hk.le U V` and `extendDualCols hk.le U W`. -/
theorem exists_isDualUnitary_mul_eq_of_extendDualCols_of_lt {n k : ℕ} (hk : k < n)
    {U : Matrix (Fin n) (Fin k) ℂ[ε]} {V W : Matrix (Fin n) (Fin (n - k)) ℂ[ε]}
    (hUV : IsDualUnitary (extendDualCols hk.le U V))
    (hUW : IsDualUnitary (extendDualCols hk.le U W)) :
    ∃ H : Matrix (Fin (n - k)) (Fin (n - k)) ℂ[ε], IsDualUnitary H ∧ W = V * H :=
  exists_isDualUnitary_mul_eq_of_extendDualCols hk.le hUV hUW

end ColumnExtension

/-! ### 4. Dual complex Frobenius norm, submultiplicativity, and unitary invariance -/

section FrobeniusNormBasic

variable {m n : Type*} [Fintype m] [Fintype n]

/-- The `ℝ[ε]`-valued Frobenius norm `‖A‖_F` of a dual complex matrix `A : Matrix m n ℂ[ε]`,
defined as `dualSqrt (∑ i, ∑ j, dualAbs (A i j) ^ 2)` when `A.map fst ≠ 0` and
`⟨0, √(∑ i, ∑ j, ‖(A i j).snd‖ ^ 2)⟩` otherwise. -/
noncomputable def dualFrobNorm (A : Matrix m n ℂ[ε]) : ℝ[ε] :=
  if A.map fst ≠ 0 then dualSqrt (∑ i, ∑ j, dualAbs (A i j) ^ 2)
  else ⟨0, √(∑ i, ∑ j, ‖(A i j).snd‖ ^ 2)⟩

/-- Definitional formula for `dualFrobNorm`. -/
theorem dualFrobNorm_def (A : Matrix m n ℂ[ε]) :
    dualFrobNorm A =
      if A.map fst ≠ 0 then dualSqrt (∑ i, ∑ j, dualAbs (A i j) ^ 2)
      else ⟨0, √(∑ i, ∑ j, ‖(A i j).snd‖ ^ 2)⟩ := rfl

/-- Appreciable-branch formula for `dualFrobNorm A` when `A.map fst ≠ 0`. -/
theorem dualFrobNorm_of_map_fst_ne_zero {A : Matrix m n ℂ[ε]} (hA : A.map fst ≠ 0) :
    dualFrobNorm A = dualSqrt (∑ i, ∑ j, dualAbs (A i j) ^ 2) :=
  ite_eq_left hA

private lemma dualFrobNorm_of_map_fst_eq_zero_raw {A : Matrix m n ℂ[ε]} (hA : A.map fst = 0) :
    dualFrobNorm A = ⟨0, √(∑ i, ∑ j, ‖(A i j).snd‖ ^ 2)⟩ := ite_eq_right (not_not.mpr hA)

open scoped Matrix.Norms.Frobenius in
/-- Infinitesimal-branch formula for `dualFrobNorm A`: when `A.map fst = 0`, `dualFrobNorm A`
equals `‖A.map snd‖ • ε`, where `‖A.map snd‖` is the complex Frobenius norm. -/
theorem dualFrobNorm_of_map_fst_eq_zero {A : Matrix m n ℂ[ε]} (hA : A.map fst = 0) :
    dualFrobNorm A = ‖A.map snd‖ • ε := by
  rw [dualFrobNorm_of_map_fst_eq_zero_raw hA, ← inr_eq_smul_eps]
  have hsq : ‖A.map snd‖ ^ 2 = ∑ i, ∑ j, ‖(A i j).snd‖ ^ 2 := by
    rw [frobenius_norm_sq_eq_sum_normSq]; simp [Complex.normSq_eq_norm_sq]
  have hsqrt : √(∑ i, ∑ j, ‖(A i j).snd‖ ^ 2) = ‖A.map snd‖ := by
    rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
  rw [hsqrt]; rfl

/-- Vectorization identity: the Frobenius norm of `A : Matrix m n ℂ[ε]` equals the `2`-norm
`dualVecNorm (Function.uncurry A)` of its vectorization on `m × n`. -/
@[grind =] theorem dualFrobNorm_eq_dualVecNorm_uncurry (A : Matrix m n ℂ[ε]) :
    dualFrobNorm A = dualVecNorm (Function.uncurry A) := by
  have hcond : A.map fst ≠ 0 ↔ (fun p : m × n ↦ (Function.uncurry A p).fst) ≠ 0 := by
    simp only [Ne, ← Matrix.ext_iff, funext_iff, Prod.forall, map_apply, Pi.zero_apply]; rfl
  by_cases hA : A.map fst ≠ 0
  · rw [dualFrobNorm_of_map_fst_ne_zero hA, dualVecNorm_def,
      ite_eq_left (hcond.mp hA), Fintype.sum_prod_type]; rfl
  · push Not at hA
    have hvec : ¬(fun p : m × n ↦ (Function.uncurry A p).fst) ≠ 0 :=
      mt hcond.mpr (not_not.mpr hA)
    rw [dualFrobNorm_of_map_fst_eq_zero_raw hA, dualVecNorm_def,
      ite_eq_right hvec, Fintype.sum_prod_type]; rfl

@[simp, grind =] theorem fst_dualFrobNorm (A : Matrix m n ℂ[ε]) :
    (dualFrobNorm A).fst = √(∑ i, ∑ j, ‖(A i j).fst‖ ^ 2) := by
  rw [dualFrobNorm_eq_dualVecNorm_uncurry, fst_dualVecNorm, Fintype.sum_prod_type]; rfl

/-- For every `A : Matrix m n ℂ[ε]`, `dualFrobNorm A ^ 2 = ∑ i, ∑ j, dualAbs (A i j) ^ 2`. -/
theorem dualFrobNorm_sq (A : Matrix m n ℂ[ε]) :
    dualFrobNorm A ^ 2 = ∑ i, ∑ j, dualAbs (A i j) ^ 2 := by
  rw [dualFrobNorm_eq_dualVecNorm_uncurry, dualVecNorm_sq, Fintype.sum_prod_type]; rfl

/-- Trace identity `ofReal (dualFrobNorm A ^ 2) = (Aᴴ * A).trace` for `A : Matrix m n ℂ[ε]`. -/
theorem ofReal_dualFrobNorm_sq (A : Matrix m n ℂ[ε]) :
    ofReal (dualFrobNorm A ^ 2) = (Aᴴ * A).trace := by
  rw [dualFrobNorm_sq, map_sum, trace]
  simp_rw [map_sum, ofReal_dualAbs_sq, diag_apply, Matrix.mul_apply,
    conjTranspose_apply, mul_comm]
  exact Finset.sum_comm

@[simp, grind =] theorem dualFrobNorm_zero : dualFrobNorm (0 : Matrix m n ℂ[ε]) = 0 := by
  have h0 : Function.uncurry (0 : Matrix m n ℂ[ε]) = 0 := rfl
  rw [dualFrobNorm_eq_dualVecNorm_uncurry, h0, dualVecNorm_zero]

/-- `dualFrobNorm A` is nonnegative for every `A : Matrix m n ℂ[ε]`. -/
theorem dualFrobNorm_nonneg (A : Matrix m n ℂ[ε]) : 0 ≤ dualFrobNorm A := by
  rw [dualFrobNorm_eq_dualVecNorm_uncurry]; exact dualVecNorm_nonneg _

@[simp, grind =] theorem dualFrobNorm_eq_zero_iff (A : Matrix m n ℂ[ε]) :
    dualFrobNorm A = 0 ↔ A = 0 := by
  rw [dualFrobNorm_eq_dualVecNorm_uncurry, dualVecNorm_eq_zero_iff]
  simp only [← Matrix.ext_iff, funext_iff, Prod.forall, Pi.zero_apply]; rfl

/-- `0 < dualFrobNorm A` holds if and only if `A ≠ 0`. -/
theorem dualFrobNorm_pos_iff {A : Matrix m n ℂ[ε]} : 0 < dualFrobNorm A ↔ A ≠ 0 := by
  rw [lt_iff_le_and_ne, and_iff_right (dualFrobNorm_nonneg A), ne_comm, Ne,
    dualFrobNorm_eq_zero_iff]

/-- Scalar homogeneity `dualFrobNorm (q • A) = dualAbs q * dualFrobNorm A`. -/
theorem dualFrobNorm_smul (q : ℂ[ε]) (A : Matrix m n ℂ[ε]) :
    dualFrobNorm (q • A) = dualAbs q * dualFrobNorm A := by
  have hsmul : Function.uncurry (q • A) = q • Function.uncurry A := rfl
  rw [dualFrobNorm_eq_dualVecNorm_uncurry, dualFrobNorm_eq_dualVecNorm_uncurry, hsmul,
    dualVecNorm_smul]

/-- Triangle inequality `dualFrobNorm (A + B) ≤ dualFrobNorm A + dualFrobNorm B`. -/
theorem dualFrobNorm_add_le (A B : Matrix m n ℂ[ε]) :
    dualFrobNorm (A + B) ≤ dualFrobNorm A + dualFrobNorm B := by
  have hadd : Function.uncurry (A + B) = Function.uncurry A + Function.uncurry B := rfl
  rw [dualFrobNorm_eq_dualVecNorm_uncurry, dualFrobNorm_eq_dualVecNorm_uncurry,
    dualFrobNorm_eq_dualVecNorm_uncurry, hadd]
  exact dualVecNorm_add_le _ _

@[simp, grind =] theorem dualFrobNorm_neg (A : Matrix m n ℂ[ε]) :
    dualFrobNorm (-A) = dualFrobNorm A := by
  have hneg : Function.uncurry (-A) = -Function.uncurry A := rfl
  rw [dualFrobNorm_eq_dualVecNorm_uncurry, dualFrobNorm_eq_dualVecNorm_uncurry, hneg,
    dualVecNorm_neg]

@[simp, grind =] theorem dualFrobNorm_transpose (A : Matrix m n ℂ[ε]) :
    dualFrobNorm Aᵀ = dualFrobNorm A := by
  have htr : Function.uncurry Aᵀ = Function.uncurry A ∘ Equiv.prodComm n m := rfl
  rw [dualFrobNorm_eq_dualVecNorm_uncurry, dualFrobNorm_eq_dualVecNorm_uncurry, htr,
    dualVecNorm_reindex]

@[simp, grind =] theorem dualFrobNorm_map_star (A : Matrix m n ℂ[ε]) :
    dualFrobNorm (A.map star) = dualFrobNorm A := by
  have hcond : (A.map star).map fst ≠ 0 ↔ A.map fst ≠ 0 := by simp [← Matrix.ext_iff]
  by_cases hA : A.map fst ≠ 0
  · rw [dualFrobNorm_of_map_fst_ne_zero (hcond.mpr hA), dualFrobNorm_of_map_fst_ne_zero hA]; simp
  · push Not at hA
    have hAs : (A.map star).map fst = 0 := not_not.mp (mt hcond.mp (not_not.mpr hA))
    rw [dualFrobNorm_of_map_fst_eq_zero_raw hAs, dualFrobNorm_of_map_fst_eq_zero_raw hA]
    ext <;> simp

@[simp, grind =] theorem dualFrobNorm_conjTranspose (A : Matrix m n ℂ[ε]) :
    dualFrobNorm Aᴴ = dualFrobNorm A := by
  have h : Aᴴ = (A.map star)ᵀ := rfl
  rw [h, dualFrobNorm_transpose, dualFrobNorm_map_star]

end FrobeniusNormBasic

section FrobeniusInvariance

/-- Reindexing rows and columns by equivalences preserves `dualFrobNorm`. -/
@[grind =] theorem dualFrobNorm_reindex {m m' n n' : Type*}
    [Fintype m] [Fintype m'] [Fintype n] [Fintype n']
    (e₁ : m ≃ m') (e₂ : n ≃ n') (A : Matrix m n ℂ[ε]) :
    dualFrobNorm (Matrix.reindex e₁ e₂ A) = dualFrobNorm A := by
  have hre : Function.uncurry (Matrix.reindex e₁ e₂ A) =
      Function.uncurry A ∘ (e₁.symm.prodCongr e₂.symm) := by funext ⟨i, j⟩; rfl
  rw [dualFrobNorm_eq_dualVecNorm_uncurry, dualFrobNorm_eq_dualVecNorm_uncurry, hre,
    dualVecNorm_reindex]

private lemma dualAbs_sum_le {ι : Type*} (s : Finset ι) (f : ι → ℂ[ε]) :
    dualAbs (∑ i ∈ s, f i) ≤ ∑ i ∈ s, dualAbs (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (dualAbs_add_le _ _).trans (add_le_add le_rfl ih)

private lemma dualVecNorm_ofReal_dualAbs {n : Type*} [Fintype n] (x : n → ℂ[ε]) :
    dualVecNorm (fun j ↦ ofReal (dualAbs (x j))) = dualVecNorm x := by
  rw [dualVecNorm_def, dualVecNorm_def]
  have hcond : (fun j ↦ (ofReal (dualAbs (x j))).fst) ≠ 0 ↔
      (fun j ↦ (x j).fst) ≠ 0 := by simp [funext_iff]
  by_cases hx : (fun j ↦ (x j).fst) ≠ 0
  · rw [ite_eq_left (hcond.mpr hx), ite_eq_left hx]
    exact congrArg dualSqrt (Finset.sum_congr rfl fun j _ ↦ by
      rw [dualAbs_ofReal_of_nonneg (dualAbs_nonneg _)])
  · rw [ite_eq_right (mt hcond.mp hx), ite_eq_right hx]
    push Not at hx; congr 2; refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj_inf := (isInfinitesimal_iff (x j)).mpr (congrFun hx j)
    rw [snd_ofReal, dualAbs_of_isInfinitesimal hj_inf]; simp

private lemma sum_dualAbs_mul_le {n : Type*} [Fintype n] (y x : n → ℂ[ε]) :
    (∑ j, dualAbs (y j) * dualAbs (x j)) ≤ dualVecNorm y * dualVecNorm x := by
  let u : n → ℂ[ε] := fun j ↦ ofReal (dualAbs (y j))
  let v : n → ℂ[ε] := fun j ↦ ofReal (dualAbs (x j))
  have htri : dualVecNorm (u + v) ≤ dualVecNorm y + dualVecNorm x := by
    simpa [u, v, dualVecNorm_ofReal_dualAbs] using dualVecNorm_add_le u v
  have hsq := pow_two_le_pow_two_of_nonneg (dualVecNorm_nonneg _) htri
  have hlhs : dualVecNorm (u + v) ^ 2 =
      dualVecNorm y ^ 2 + dualVecNorm x ^ 2 +
        2 * ∑ j, dualAbs (y j) * dualAbs (x j) := by
    rw [dualVecNorm_sq, dualVecNorm_sq, dualVecNorm_sq]
    have hterm : ∀ j, dualAbs ((u + v) j) ^ 2 = dualAbs (y j) ^ 2 +
        dualAbs (x j) ^ 2 + 2 * (dualAbs (y j) * dualAbs (x j)) :=
      fun j ↦ by
        have hnn := add_nonneg (dualAbs_nonneg (y j)) (dualAbs_nonneg (x j))
        change dualAbs (ofReal (dualAbs (y j)) + ofReal (dualAbs (x j))) ^ 2 = _
        rw [← map_add, dualAbs_ofReal_of_nonneg hnn]; ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hrhs : (dualVecNorm y + dualVecNorm x) ^ 2 =
      dualVecNorm y ^ 2 + dualVecNorm x ^ 2 +
        2 * (dualVecNorm y * dualVecNorm x) := by ring
  rw [hlhs, hrhs] at hsq
  have hhalf_nn : (0 : ℝ[ε]) ≤ inl (2⁻¹ : ℝ) :=
    (le_iff 0 (inl 2⁻¹)).mpr (Or.inl (by norm_num))
  have hhalf_two : (inl (2⁻¹ : ℝ) : ℝ[ε]) * 2 = 1 := by
    have h2f : (2 : ℝ[ε]).fst = 2 := fst_natCast 2
    have h2s : (2 : ℝ[ε]).snd = 0 := snd_natCast 2
    ext <;> simp [h2f, h2s]
  simpa [← mul_assoc, hhalf_two] using
    dualMul_le_mul_of_nonneg_left (le_of_add_le_add_left hsq) hhalf_nn

private lemma dualVecNorm_ofReal_row_norms {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℂ[ε]) :
    dualVecNorm (fun i ↦ ofReal (dualVecNorm (A i))) = dualFrobNorm A := by
  have hcond : (fun i ↦ (ofReal (dualVecNorm (A i))).fst) ≠ 0 ↔ A.map fst ≠ 0 := by
    simp only [Ne, funext_iff, Pi.zero_apply, fst_ofReal, fst_dualVecNorm,
      Complex.ofReal_eq_zero, ← Matrix.ext_iff, map_apply]
    refine not_congr ⟨fun h i j ↦ ?_, fun h i ↦ by simp [h i]⟩
    have hsum0 := (Real.sqrt_eq_zero (Finset.sum_nonneg fun k _ ↦ sq_nonneg _)).mp (h i)
    have hj0 := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ sq_nonneg _).mp hsum0 j
      (Finset.mem_univ j)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hj0)
  by_cases hA : A.map fst ≠ 0
  · rw [dualVecNorm_def, ite_eq_left (hcond.mpr hA), dualFrobNorm_of_map_fst_ne_zero hA]
    exact congrArg dualSqrt (Finset.sum_congr rfl fun i _ ↦ by
      rw [dualAbs_ofReal_of_nonneg (dualVecNorm_nonneg _), dualVecNorm_sq])
  · have hvec_neg := mt hcond.mp hA
    push Not at hA
    rw [dualVecNorm_def, ite_eq_right hvec_neg, dualFrobNorm_of_map_fst_eq_zero_raw hA]
    have hrow_inf : ∀ i, (fun j ↦ (A i j).fst) = 0 := fun i ↦ funext fun j ↦ by
      simpa using congr_fun₂ hA i j
    have hsum : (∑ i, ‖(ofReal (dualVecNorm (A i))).snd‖ ^ 2) =
        ∑ i, ∑ j, ‖(A i j).snd‖ ^ 2 := Finset.sum_congr rfl fun i _ ↦ by
      rw [dualVecNorm_def, ite_eq_right (not_not.mpr (hrow_inf i)), ofReal_inr]
      simp only [snd_inr, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
        Real.sq_sqrt (Finset.sum_nonneg fun j _ ↦ sq_nonneg _)]
    rw [hsum]; rfl

/-- Matrix-vector submultiplicativity of the dual Frobenius norm: for every
`A : Matrix m n ℂ[ε]` and `x : n → ℂ[ε]`,
`dualVecNorm (A *ᵥ x) ≤ dualFrobNorm A * dualVecNorm x`. -/
theorem dualVecNorm_mulVec_le_dualFrobNorm_mul {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℂ[ε]) (x : n → ℂ[ε]) :
    dualVecNorm (A *ᵥ x) ≤ dualFrobNorm A * dualVecNorm x := by
  have hrow : ∀ i : m, dualAbs ((A *ᵥ x) i) ≤ dualVecNorm (A i) * dualVecNorm x := fun i ↦
    calc dualAbs ((A *ᵥ x) i)
        = dualAbs (∑ j, A i j * x j) := rfl
      _ ≤ ∑ j, dualAbs (A i j * x j) := dualAbs_sum_le Finset.univ _
      _ = ∑ j, dualAbs (A i j) * dualAbs (x j) := by simp_rw [dualAbs_mul]
      _ ≤ dualVecNorm (A i) * dualVecNorm x := sum_dualAbs_mul_le (A i) x
  have hmono := dualVecNorm_ofReal_mono
    (u := fun i ↦ dualAbs ((A *ᵥ x) i))
    (v := fun i ↦ dualVecNorm (A i) * dualVecNorm x)
    (fun i ↦ dualAbs_nonneg _) hrow
  have hlhs : dualVecNorm (ofReal ∘ fun i ↦ dualAbs ((A *ᵥ x) i)) = dualVecNorm (A *ᵥ x) :=
    dualVecNorm_ofReal_dualAbs (A *ᵥ x)
  have hrhs : dualVecNorm (ofReal ∘ fun i ↦ dualVecNorm (A i) * dualVecNorm x) =
      dualFrobNorm A * dualVecNorm x := by
    have hsmul_fn :
        (ofReal ∘ fun i ↦ dualVecNorm (A i) * dualVecNorm x) =
          ofReal (dualVecNorm x) • fun i ↦ ofReal (dualVecNorm (A i)) :=
      funext fun i ↦ by simp [Function.comp_apply, mul_comm]
    rw [hsmul_fn, dualVecNorm_smul, dualAbs_ofReal_of_nonneg (dualVecNorm_nonneg x),
      dualVecNorm_ofReal_row_norms, mul_comm]
  rwa [hlhs, hrhs] at hmono

/-- Square-matrix specialization of `dualVecNorm_mulVec_le_dualFrobNorm_mul`: for
`A : Matrix n n ℂ[ε]` and `x : n → ℂ[ε]`, `dualVecNorm (A *ᵥ x) ≤ dualFrobNorm A * dualVecNorm x`.
-/
theorem dualVecNorm_mulVec_le_dualFrobNorm_mul_sq {n : Type*} [Fintype n]
    (A : Matrix n n ℂ[ε]) (x : n → ℂ[ε]) :
    dualVecNorm (A *ᵥ x) ≤ dualFrobNorm A * dualVecNorm x :=
  dualVecNorm_mulVec_le_dualFrobNorm_mul A x

private lemma complex_sum_norm_sq_eq_dotProduct {α : Type*} [Fintype α] (v : α → ℂ) :
    ((∑ k : α, ‖v k‖ ^ 2 : ℝ) : ℂ) = star v ⬝ᵥ v := by
  rw [Complex.ofReal_sum, dotProduct]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Pi.star_apply, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow]

/-- Partially unitary dual complex matrices preserve the dual vector `2`-norm: if
`U : Matrix m n ℂ[ε]` is partially unitary and `x : n → ℂ[ε]`, then
`dualVecNorm (U *ᵥ x) = dualVecNorm x`. -/
theorem IsPartiallyDualUnitary.dualVecNorm_mulVec {m n : Type*} [Fintype m] [Fintype n]
    {U : Matrix m n ℂ[ε]} (hU : IsPartiallyDualUnitary U) (x : n → ℂ[ε]) :
    dualVecNorm (U *ᵥ x) = dualVecNorm x := by
  classical
  have hU_eq : Uᴴ * U = 1 := (isPartiallyDualUnitary_iff U).mp hU
  obtain ⟨hU_fst, _⟩ := (isPartiallyDualUnitary_iff_fst_and_snd U).mp hU
  have hnorm_fst : ∀ w : n → ℂ, (∑ i : m, ‖(U.map fst *ᵥ w) i‖ ^ 2) = ∑ j : n, ‖w j‖ ^ 2 :=
    fun w ↦ Complex.ofReal_injective (by
      rw [complex_sum_norm_sq_eq_dotProduct, complex_sum_norm_sq_eq_dotProduct,
        star_mulVec, dotProduct_mulVec, vecMul_vecMul, hU_fst, vecMul_one])
  by_cases hx : IsAppreciableVec x
  · obtain ⟨j₀, hj₀⟩ := (isAppreciableVec_def x).mp hx
    have hj₀_ne : (x j₀).fst ≠ 0 := (isAppreciable_iff (x j₀)).mp hj₀
    have hx_sum_pos : 0 < ∑ j : n, ‖(x j).fst‖ ^ 2 := Finset.sum_pos' (fun j _ ↦ sq_nonneg _)
      ⟨j₀, Finset.mem_univ j₀, sq_pos_of_pos (norm_pos_iff.mpr hj₀_ne)⟩
    have hUx_sum : (∑ i : m, ‖((U *ᵥ x) i).fst‖ ^ 2) = ∑ j : n, ‖(x j).fst‖ ^ 2 := by
      simpa only [fst_mulVec_apply] using hnorm_fst (fun j ↦ (x j).fst)
    have hUx_pos : 0 < (dualVecNorm (U *ᵥ x)).fst := by
      rw [fst_dualVecNorm, hUx_sum]; exact Real.sqrt_pos.mpr hx_sum_pos
    have hx_pos : 0 < (dualVecNorm x).fst := by
      rw [fst_dualVecNorm]; exact Real.sqrt_pos.mpr hx_sum_pos
    have hsq : dualVecNorm (U *ᵥ x) ^ 2 = dualVecNorm x ^ 2 :=
      ofReal_injective (by
        rw [ofReal_dualVecNorm_sq, ofReal_dualVecNorm_sq,
          star_mulVec, dotProduct_mulVec, vecMul_vecMul, hU_eq, vecMul_one])
    exact (eq_dualSqrt_of_sq_eq hUx_pos hsq).trans (eq_dualSqrt_of_sq_eq hx_pos rfl).symm
  · rw [not_isAppreciableVec_iff_isInfinitesimalVec] at hx
    have hx_fst : (fun j ↦ (x j).fst) = 0 := (isInfinitesimalVec_iff_fst_eq_zero x).mp hx
    have hUx_fst : (fun i ↦ ((U *ᵥ x) i).fst) = 0 := funext fun i ↦ by
      simp [fst_mulVec_apply, hx_fst]
    have hUx_snd : (fun i ↦ ((U *ᵥ x) i).snd) = U.map fst *ᵥ (fun j ↦ (x j).snd) :=
      funext fun i ↦ by simp [snd_mulVec_apply, hx_fst]
    rw [dualVecNorm_def, ite_eq_right (not_not.mpr hUx_fst),
      dualVecNorm_def, ite_eq_right (not_not.mpr hx_fst)]
    have hsnd_sum : (∑ i : m, ‖((U *ᵥ x) i).snd‖ ^ 2) = ∑ j : n, ‖(x j).snd‖ ^ 2 := by
      simpa [congrFun hUx_snd] using hnorm_fst (fun j ↦ (x j).snd)
    rw [hsnd_sum]

/-- Left multiplication by a partially unitary matrix preserves `dualFrobNorm`: if
`U : Matrix p m ℂ[ε]` is partially unitary and `A : Matrix m n ℂ[ε]`, then
`dualFrobNorm (U * A) = dualFrobNorm A`. -/
theorem IsPartiallyDualUnitary.dualFrobNorm_mul_left {p m n : Type*}
    [Fintype p] [Fintype m] [Fintype n] {U : Matrix p m ℂ[ε]}
    (hU : IsPartiallyDualUnitary U) (A : Matrix m n ℂ[ε]) :
    dualFrobNorm (U * A) = dualFrobNorm A := by
  classical
  let B : Matrix (p × n) (m × n) ℂ[ε] :=
    Matrix.of fun q r ↦ if q.2 = r.2 then U q.1 r.1 else 0
  have hB : IsPartiallyDualUnitary B := by
    rw [isPartiallyDualUnitary_iff]
    have hU_eq : Uᴴ * U = 1 := (isPartiallyDualUnitary_iff U).mp hU
    refine Matrix.ext fun ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ ↦ ?_
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    by_cases hj : j₁ = j₂
    · subst hj
      have hsum : (∑ k : p, ∑ j : n, Bᴴ (i₁, j₁) (k, j) * B (k, j) (i₂, j₁)) =
          ∑ k : p, star (U k i₁) * U k i₂ := Finset.sum_congr rfl fun k _ ↦ by
        rw [Finset.sum_eq_single j₁]
        · simp [B, conjTranspose_apply]
        · intro j _ hjne; simp [B, conjTranspose_apply, hjne]
        · intro hjmem; exact (hjmem (Finset.mem_univ j₁)).elim
      rw [hsum]
      simpa [Matrix.mul_apply, Matrix.one_apply, Prod.ext_iff] using congr_fun₂ hU_eq i₁ i₂
    · have hzero : (∑ k : p, ∑ j : n, Bᴴ (i₁, j₁) (k, j) * B (k, j) (i₂, j₂)) = 0 :=
        Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun j _ ↦ by
          by_cases hj₁ : j = j₁
          · subst hj₁; simp [B, conjTranspose_apply, hj]
          · simp [B, conjTranspose_apply, hj₁]
      rw [hzero, Matrix.one_apply]; simp [Prod.ext_iff, hj]
  have hB_vec : B *ᵥ Function.uncurry A = Function.uncurry (U * A) := by
    funext ⟨k, j⟩
    change (B *ᵥ Function.uncurry A) (k, j) = (U * A) k j
    rw [mulVec, dotProduct, Fintype.sum_prod_type, Matrix.mul_apply]
    simp only [B, of_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single j]
    · simp only [↓reduceIte]; rfl
    · intro j' _ hj'; simp [Ne.symm hj']
    · intro hjmem; exact (hjmem (Finset.mem_univ j)).elim
  rw [dualFrobNorm_eq_dualVecNorm_uncurry, dualFrobNorm_eq_dualVecNorm_uncurry, ← hB_vec,
    hB.dualVecNorm_mulVec]

/-- Left unitary invariance of `dualFrobNorm`: if `U : Matrix m m ℂ[ε]` is unitary, then
`dualFrobNorm (U * A) = dualFrobNorm A`. -/
theorem dualFrobNorm_unitary_mul {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    {U : Matrix m m ℂ[ε]} (hU : IsDualUnitary U) (A : Matrix m n ℂ[ε]) :
    dualFrobNorm (U * A) = dualFrobNorm A :=
  ((isDualUnitary_iff_isPartiallyDualUnitary U).mp hU).dualFrobNorm_mul_left A

/-- Right unitary invariance of `dualFrobNorm`: if `V : Matrix n n ℂ[ε]` is unitary, then
`dualFrobNorm (A * V) = dualFrobNorm A`. -/
theorem dualFrobNorm_mul_unitary {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {V : Matrix n n ℂ[ε]} (hV : IsDualUnitary V) (A : Matrix m n ℂ[ε]) :
    dualFrobNorm (A * V) = dualFrobNorm A := by
  rw [← dualFrobNorm_conjTranspose (A * V), conjTranspose_mul,
    dualFrobNorm_unitary_mul hV.conjTranspose, dualFrobNorm_conjTranspose]

/-- Two-sided unitary invariance of the dual complex Frobenius norm: if `U : Matrix m m ℂ[ε]` and
`V : Matrix n n ℂ[ε]` are unitary dual complex matrices, then for every `A : Matrix m n ℂ[ε]`,
`dualFrobNorm (U * A * V) = dualFrobNorm A`. -/
theorem dualFrobNorm_unitary_mul_mul_unitary {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {U : Matrix m m ℂ[ε]} {V : Matrix n n ℂ[ε]}
    (hU : IsDualUnitary U) (hV : IsDualUnitary V) (A : Matrix m n ℂ[ε]) :
    dualFrobNorm (U * A * V) = dualFrobNorm A := by
  rw [dualFrobNorm_mul_unitary hV, dualFrobNorm_unitary_mul hU]

/-- Concrete `Fin 2` non-vacuity witness: there exist a dual unitary matrix
`U : Matrix (Fin 2) (Fin 2) ℂ[ε]` with nonzero infinitesimal part (`U.map snd ≠ 0`) and a nonzero
matrix `A : Matrix (Fin 2) (Fin 2) ℂ[ε]` with `U * A ≠ A` and
`dualFrobNorm (U * A) = dualFrobNorm A`. -/
theorem dualFrobNorm_unitary_fin_two_witness :
    ∃ U A : Matrix (Fin 2) (Fin 2) ℂ[ε],
      IsDualUnitary U ∧ U.map snd ≠ 0 ∧ A ≠ 0 ∧ U * A ≠ A ∧
        dualFrobNorm (U * A) = dualFrobNorm A := by
  let K : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦ if i ≠ j then Complex.I else 0
  let U : Matrix (Fin 2) (Fin 2) ℂ[ε] := 1 + K.map inr
  let A : Matrix (Fin 2) (Fin 2) ℂ[ε] := 1
  have hU_unitary : IsDualUnitary U := by
    rw [isDualUnitary_def]
    refine Matrix.ext fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;> ext <;> simp [U, K, Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨U, A, hU_unitary, ?_, ?_, ?_, dualFrobNorm_unitary_mul hU_unitary A⟩
  · intro h; have h01 := congr_fun₂ h 0 1; simp [U, K, Complex.I_ne_zero] at h01
  · intro h; have h00 := congr_fun₂ h 0 0; simp [A] at h00
  · intro h
    have h01 := congrArg TrivSqZeroExt.snd (congr_fun₂ h 0 1)
    simp [U, A, K, Complex.I_ne_zero] at h01

end FrobeniusInvariance

end Papers.arxiv_2201_12781
