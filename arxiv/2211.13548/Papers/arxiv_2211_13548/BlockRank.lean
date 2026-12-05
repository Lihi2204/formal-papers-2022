module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ho V. N. Phuong, Quang Hoa Tran, "A new
   proof of Stanley's theorem on the strong Lefschetz property", arXiv:2211.13548,
   https://arxiv.org/abs/2211.13548. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import PaperLib.RingTheory.GradedAlgebra.StrongLefschetz

import PaperLib.LinearAlgebra.Matrix.SchurComplement

/-!
# Matrix Maximal Rank and the Block Matrix Rank Lemma

This module formalizes under standard Lean axioms the matrix maximal-rank predicate, its bridge
to `LinearMap.HasMaximalRank` via `LinearMap.toMatrix`, and the `2 × 2` block matrix elimination
and rank additivity lemma from Section 2 of Ho V. N. Phuong and Quang Hoa Tran,
*A new proof of Stanley's theorem on the strong Lefschetz property* (`arXiv:2211.13548`).

## Main declarations

* `Papers.arxiv_2211_13548.HasMaximalMatrixRank`,
  `Papers.arxiv_2211_13548.hasMaximalMatrixRank_def`,
  `Papers.arxiv_2211_13548.matrix_rank_le_min_card`: maximal rank
  `M.rank = min (Fintype.card m) (Fintype.card n)` for rectangular matrices over a field.
* `Papers.arxiv_2211_13548.hasMaximalMatrixRank_one`,
  `Papers.arxiv_2211_13548.hasMaximalMatrixRank_reindex`,
  `Papers.arxiv_2211_13548.hasMaximalMatrixRank_iff_isUnit`,
  `Papers.arxiv_2211_13548.hasMaximalMatrixRank_iff_det_ne_zero`,
  `Papers.arxiv_2211_13548.hasMaximalMatrixRank_of_card_eq_iff_isUnit`: invariance under
  reindexing and characterizations for square and equicardinal matrices.
* `Papers.arxiv_2211_13548.rank_toMatrix_eq_finrank_range`,
  `Papers.arxiv_2211_13548.hasMaximalRank_iff_hasMaximalMatrixRank_toMatrix`,
  `Papers.arxiv_2211_13548.hasMaximalMatrixRank_toMatrix_iff`,
  `Papers.arxiv_2211_13548.bijective_iff_hasMaximalMatrixRank_toMatrix_of_card_eq`: equivalence
  between maximal rank (and bijectivity in equal dimensions) of a linear map and maximal rank of
  its matrix with respect to finite bases.
* `Papers.arxiv_2211_13548.fromBlocks_elim_mul_zero_self_mul`,
  `Papers.arxiv_2211_13548.rank_fromBlocks_mul_zero_self_mul`,
  `Papers.arxiv_2211_13548.lemma_3_5`,
  `Papers.arxiv_2211_13548.rank_fromBlocks_of_smul_isUnit`: two-sided block elimination and the
  rank formula `rank [A P, 0; P, P B] = card n + rank (A P B)` together with its scaled-pivot
  corollary.

## Source correspondence

* `main.tex`, Section 2, lines 144–148:
  `HasMaximalMatrixRank`, `matrix_rank_le_min_card`, `hasMaximalMatrixRank_one`,
  `rank_toMatrix_eq_finrank_range`, `hasMaximalRank_iff_hasMaximalMatrixRank_toMatrix`,
  `bijective_iff_hasMaximalMatrixRank_toMatrix_of_card_eq`.
* `main.tex`, Section 2, Lemma 2.6 (lines 196–207) and inductive block step in Theorem 2.7
  (lines 221–226):
  `fromBlocks_elim_mul_zero_self_mul`, `rank_fromBlocks_mul_zero_self_mul`, `lemma_3_5`,
  `rank_fromBlocks_of_smul_isUnit`.
-/

@[expose] public section

namespace Papers.arxiv_2211_13548

/-! ### 1. Maximal rank of a matrix and linear map bridge -/

/-- A matrix `M : Matrix m n k` over a field `k` has *maximal rank* if its rank equals
`min (Fintype.card m) (Fintype.card n)`. -/
def HasMaximalMatrixRank {m n k : Type*} [Field k] [Fintype m] [Fintype n]
    (M : Matrix m n k) : Prop :=
  M.rank = min (Fintype.card m) (Fintype.card n)

/-- Definitional formula for `HasMaximalMatrixRank`. -/
theorem hasMaximalMatrixRank_def {m n k : Type*} [Field k] [Fintype m] [Fintype n]
    (M : Matrix m n k) :
    HasMaximalMatrixRank M ↔ M.rank = min (Fintype.card m) (Fintype.card n) :=
  Iff.rfl

/-- The rank of an `m × n` matrix over a field is at most
`min (Fintype.card m) (Fintype.card n)`. -/
theorem matrix_rank_le_min_card {m n k : Type*} [Field k] [Fintype m] [Fintype n]
    (M : Matrix m n k) :
    M.rank ≤ min (Fintype.card m) (Fintype.card n) :=
  le_min M.rank_le_card_height M.rank_le_card_width

/-- The identity matrix on a finite index type has maximal rank. -/
@[simp]
theorem hasMaximalMatrixRank_one {n k : Type*} [Field k] [Fintype n] [DecidableEq n] :
    HasMaximalMatrixRank (1 : Matrix n n k) := by
  simp [HasMaximalMatrixRank]

/-- Reindexing rows and columns along equivalences preserves `HasMaximalMatrixRank`. -/
theorem hasMaximalMatrixRank_reindex {m m' n n' k : Type*} [Field k]
    [Fintype m] [Fintype m'] [Fintype n] [Fintype n']
    (em : m ≃ m') (en : n ≃ n') (M : Matrix m n k) :
    HasMaximalMatrixRank (M.reindex em en) ↔ HasMaximalMatrixRank M := by
  simp [HasMaximalMatrixRank, Fintype.card_congr em, Fintype.card_congr en]

/-- A square matrix over a field has maximal rank if and only if it is a unit. -/
theorem hasMaximalMatrixRank_iff_isUnit {n k : Type*} [Field k] [Fintype n] [DecidableEq n]
    (M : Matrix n n k) :
    HasMaximalMatrixRank M ↔ IsUnit M := by
  rw [hasMaximalMatrixRank_def, min_self]
  refine ⟨fun hrank ↦ ?_, Matrix.rank_of_isUnit M⟩
  have hsurj : Function.Surjective (Matrix.toLin' M) :=
    Matrix.mulVec_surjective_iff_rank_eq_card.mpr hrank
  have hinj : Function.Injective (Matrix.toLin' M) :=
    LinearMap.injective_iff_surjective.mpr hsurj
  let e : (n → k) ≃ₗ[k] (n → k) := LinearEquiv.ofBijective (Matrix.toLin' M) ⟨hinj, hsurj⟩
  let N : Matrix n n k := LinearMap.toMatrix' (e.symm : (n → k) →ₗ[k] (n → k))
  have hMN : M * N = 1 := by
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul, Matrix.toLin'_toMatrix', Matrix.toLin'_one]
    exact LinearMap.ext fun v ↦ e.apply_symm_apply v
  have hNM : N * M = 1 := by
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul, Matrix.toLin'_toMatrix', Matrix.toLin'_one]
    exact LinearMap.ext fun v ↦ e.symm_apply_apply v
  exact ⟨⟨M, N, hMN, hNM⟩, rfl⟩

/-- A square matrix over a field has maximal rank if and only if its determinant is nonzero. -/
theorem hasMaximalMatrixRank_iff_det_ne_zero {n k : Type*} [Field k] [Fintype n] [DecidableEq n]
    (M : Matrix n n k) :
    HasMaximalMatrixRank M ↔ M.det ≠ 0 := by
  rw [hasMaximalMatrixRank_iff_isUnit, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]

/-- For a matrix `M : Matrix m n k` whose row and column types are linked by `e : m ≃ n`, maximal
rank is equivalent to invertibility of the reindexed square matrix `M.reindex e (Equiv.refl n)`. -/
theorem hasMaximalMatrixRank_of_card_eq_iff_isUnit {m n k : Type*} [Field k]
    [Fintype m] [Fintype n] [DecidableEq n] (e : m ≃ n) (M : Matrix m n k) :
    HasMaximalMatrixRank M ↔ IsUnit (M.reindex e (Equiv.refl n)) := by
  rw [← hasMaximalMatrixRank_reindex e (Equiv.refl n) M, hasMaximalMatrixRank_iff_isUnit]

/-- The rank of the matrix of a linear map `f : V →ₗ[k] W` with respect to finite bases `bV` and
`bW` equals `Module.finrank k (LinearMap.range f)`. -/
theorem rank_toMatrix_eq_finrank_range {V W m n k : Type*} [Field k]
    [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    [Fintype m] [Finite n] [DecidableEq m]
    (bV : Module.Basis m k V) (bW : Module.Basis n k W) (f : V →ₗ[k] W) :
    (LinearMap.toMatrix bV bW f).rank = Module.finrank k (LinearMap.range f) := by
  rw [Matrix.rank_eq_finrank_range_toLin _ bW bV, Matrix.toLin_toMatrix]

/-- A linear map `f : V →ₗ[k] W` between vector spaces equipped with finite bases `bV` and `bW`
has maximal rank if and only if its matrix `LinearMap.toMatrix bV bW f` has maximal rank. -/
theorem hasMaximalRank_iff_hasMaximalMatrixRank_toMatrix {V W m n k : Type*} [Field k]
    [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    [Fintype m] [Fintype n] [DecidableEq m]
    (bV : Module.Basis m k V) (bW : Module.Basis n k W) (f : V →ₗ[k] W) :
    f.HasMaximalRank ↔ HasMaximalMatrixRank (LinearMap.toMatrix bV bW f) := by
  have hfinV : Module.Finite k V := Module.Finite.of_basis bV
  have hfinW : Module.Finite k W := Module.Finite.of_basis bW
  rw [LinearMap.hasMaximalRank_def, hasMaximalMatrixRank_def, rank_toMatrix_eq_finrank_range,
    Module.finrank_eq_card_basis bV, Module.finrank_eq_card_basis bW, min_comm]
  exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨hfinV, hfinW, h⟩⟩

/-- The matrix `LinearMap.toMatrix bV bW f` has maximal rank if and only if `f` has maximal rank. -/
@[simp, grind =]
theorem hasMaximalMatrixRank_toMatrix_iff {V W m n k : Type*} [Field k]
    [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    [Fintype m] [Fintype n] [DecidableEq m]
    (bV : Module.Basis m k V) (bW : Module.Basis n k W) (f : V →ₗ[k] W) :
    HasMaximalMatrixRank (LinearMap.toMatrix bV bW f) ↔ f.HasMaximalRank :=
  (hasMaximalRank_iff_hasMaximalMatrixRank_toMatrix bV bW f).symm

/-- When `bV` and `bW` are bases of equal finite cardinality, a linear map `f : V →ₗ[k] W` is
bijective if and only if its matrix `LinearMap.toMatrix bV bW f` has maximal rank. -/
theorem bijective_iff_hasMaximalMatrixRank_toMatrix_of_card_eq {V W m n k : Type*} [Field k]
    [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    [Fintype m] [Fintype n] [DecidableEq m]
    (bV : Module.Basis m k V) (bW : Module.Basis n k W) (f : V →ₗ[k] W)
    (hcard : Fintype.card m = Fintype.card n) :
    Function.Bijective f ↔ HasMaximalMatrixRank (LinearMap.toMatrix bV bW f) := by
  have _ : Module.Finite k V := Module.Finite.of_basis bV
  have _ : Module.Finite k W := Module.Finite.of_basis bW
  have hfin : Module.finrank k V = Module.finrank k W := by
    rw [Module.finrank_eq_card_basis bV, Module.finrank_eq_card_basis bW, hcard]
  have hinj_surj : Function.Injective f ↔ Function.Surjective f :=
    LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin
  rw [hasMaximalRank_iff_hasMaximalMatrixRank_toMatrix bV bW f |>.symm,
    LinearMap.hasMaximalRank_iff_injective_or_surjective, Function.Bijective, hinj_surj,
    and_self, or_self]

/-! ### 2. Two-sided block elimination and the block matrix rank lemma -/

/-- Two-sided block elimination identity: multiplying `fromBlocks (A * P) 0 P (P * B)` on the left
by `fromBlocks 1 (-A) 0 P⁻¹` and on the right by `fromBlocks 1 B 0 (-1)` yields the anti-diagonal
block form `fromBlocks 0 (A * P * B) 1 0` whenever `P` is invertible. -/
theorem fromBlocks_elim_mul_zero_self_mul {m n p R : Type*} [CommRing R]
    [Fintype m] [Fintype n] [Fintype p] [DecidableEq m] [DecidableEq n] [DecidableEq p]
    (A : Matrix m n R) (B : Matrix n p R) {P : Matrix n n R} (hP : IsUnit P) :
    Matrix.fromBlocks (1 : Matrix m m R) (-A) (0 : Matrix n m R) P⁻¹ *
      Matrix.fromBlocks (A * P) (0 : Matrix m p R) P (P * B) *
      Matrix.fromBlocks (1 : Matrix n n R) B (0 : Matrix p n R) (-(1 : Matrix p p R)) =
    Matrix.fromBlocks (0 : Matrix m n R) (A * P * B) (1 : Matrix n n R) (0 : Matrix n p R) := by
  have hPdet : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hP
  have hPinvP : P⁻¹ * P = 1 := Matrix.nonsing_inv_mul P hPdet
  have hPinvPB : P⁻¹ * (P * B) = B := by rw [← Matrix.mul_assoc, hPinvP, Matrix.one_mul]
  simp [Matrix.fromBlocks_multiply, hPinvP, hPinvPB, Matrix.mul_assoc]

private theorem reindex_sumComm_fromBlocks_antiDiag {m n p R : Type*} [Zero R]
    (X : Matrix m p R) (Y : Matrix n n R) :
    (Matrix.fromBlocks (0 : Matrix m n R) X Y (0 : Matrix n p R)).reindex
      (Equiv.sumComm m n) (Equiv.refl (n ⊕ p)) =
    Matrix.fromBlocks Y (0 : Matrix n p R) (0 : Matrix m n R) X := by
  ext (i | i) (j | j) <;> rfl

/-- **Block matrix rank lemma** over arbitrary finite index types: if `P : Matrix n n k` is
invertible over a field `k`, then the rank of `fromBlocks (A * P) 0 P (P * B)` equals
`Fintype.card n + (A * P * B).rank`. -/
theorem rank_fromBlocks_mul_zero_self_mul {m n p k : Type*} [Field k]
    [Finite m] [Fintype n] [DecidableEq n] [Fintype p]
    (A : Matrix m n k) (B : Matrix n p k) {P : Matrix n n k} (hP : IsUnit P) :
    (Matrix.fromBlocks (A * P) (0 : Matrix m p k) P (P * B)).rank =
      Fintype.card n + (A * P * B).rank := by
  classical
  cases nonempty_fintype m
  have hPdet : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hP
  let L : Matrix (m ⊕ n) (m ⊕ n) k :=
    Matrix.fromBlocks (1 : Matrix m m k) (-A) (0 : Matrix n m k) P⁻¹
  let U : Matrix (n ⊕ p) (n ⊕ p) k :=
    Matrix.fromBlocks (1 : Matrix n n k) B (0 : Matrix p n k) (-(1 : Matrix p p k))
  have hLdet : IsUnit L.det := by
    rw [Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul]
    exact Matrix.isUnit_nonsing_inv_det P hPdet
  have hUdet : IsUnit U.det := by
    rw [Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul, Matrix.det_neg, Matrix.det_one,
      mul_one]
    exact isUnit_one.neg.pow (Fintype.card p)
  have helim := congrArg Matrix.rank (fromBlocks_elim_mul_zero_self_mul A B hP)
  rw [Matrix.rank_mul_eq_left_of_isUnit_det U _ hUdet,
    Matrix.rank_mul_eq_right_of_isUnit_det L _ hLdet] at helim
  rw [helim, ← Matrix.rank_reindex (Equiv.sumComm m n) (Equiv.refl (n ⊕ p)),
    reindex_sumComm_fromBlocks_antiDiag, Matrix.rank_fromBlocks_zero, Matrix.rank_one]

/-- **`Fin`-indexed block matrix rank lemma**: for `A : Matrix (Fin m) (Fin n) k`,
`B : Matrix (Fin n) (Fin p) k`, and nonsingular `P : Matrix (Fin n) (Fin n) k`, the `2 × 2` block
matrix `fromBlocks (A * P) 0 P (P * B)` has rank `n + (A * P * B).rank`. -/
theorem lemma_3_5 {k : Type*} [Field k] {m n p : ℕ}
    (A : Matrix (Fin m) (Fin n) k) (B : Matrix (Fin n) (Fin p) k)
    {P : Matrix (Fin n) (Fin n) k} (hP : IsUnit P) :
    (Matrix.fromBlocks (A * P) (0 : Matrix (Fin m) (Fin p) k) P (P * B)).rank =
      n + (A * P * B).rank := by
  simpa using rank_fromBlocks_mul_zero_self_mul A B hP

/-- Scaled-pivot corollary of the block matrix rank lemma: if `P₀ : Matrix n n k` is invertible and
`c : k` is nonzero, then `fromBlocks (A₀ * P₀) 0 (c • P₀) (P₀ * B₀)` has rank
`Fintype.card n + (A₀ * P₀ * B₀).rank`. -/
theorem rank_fromBlocks_of_smul_isUnit {m n p k : Type*} [Field k]
    [Finite m] [Fintype n] [DecidableEq n] [Fintype p]
    (A₀ : Matrix m n k) (B₀ : Matrix n p k) {P₀ : Matrix n n k} (hP₀ : IsUnit P₀)
    {c : k} (hc : c ≠ 0) :
    (Matrix.fromBlocks (A₀ * P₀) (0 : Matrix m p k) (c • P₀) (P₀ * B₀)).rank =
      Fintype.card n + (A₀ * P₀ * B₀).rank := by
  let P : Matrix n n k := c • P₀
  let A : Matrix m n k := c⁻¹ • A₀
  let B : Matrix n p k := c⁻¹ • B₀
  have hP : IsUnit P := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_smul]
    exact (hc.isUnit.pow (Fintype.card n)).mul ((Matrix.isUnit_iff_isUnit_det P₀).mp hP₀)
  have hAP : A * P = A₀ * P₀ := by
    simp [A, P, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc]
  have hPB : P * B = P₀ * B₀ := by
    simp [P, B, Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hc]
  have hAPB : A * P * B = c⁻¹ • (A₀ * P₀ * B₀) := by
    rw [hAP]
    simp [B, Matrix.mul_smul]
  calc
    (Matrix.fromBlocks (A₀ * P₀) (0 : Matrix m p k) (c • P₀) (P₀ * B₀)).rank
      = (Matrix.fromBlocks (A * P) (0 : Matrix m p k) P (P * B)).rank := by rw [hAP, hPB]
    _ = Fintype.card n + (A * P * B).rank := rank_fromBlocks_mul_zero_self_mul A B hP
    _ = Fintype.card n + (c⁻¹ • (A₀ * P₀ * B₀)).rank := by rw [hAPB]
    _ = Fintype.card n + (A₀ * P₀ * B₀).rank := by
          rw [Matrix.rank_smul_of_mem_nonZeroDivisors _
            (mem_nonZeroDivisors_of_ne_zero (inv_ne_zero hc))]

end Papers.arxiv_2211_13548
