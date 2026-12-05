module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Susanne Bradley, Chen Greif,
   "Augmentation-Based Preconditioners for Saddle-Point Systems with Singular Leading Blocks",
   arXiv:2206.13624 (v1), https://arxiv.org/abs/2206.13624v1. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.SaddlePoint.Stabilized
public import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Saddle-Point Augmentation Background and Maximally Rank-Deficient Identities

Formalization of Section 1 and Sections 2.1–2.2 of Bradley–Greif (`arXiv:2206.13624v1`) under
standard Lean axioms:

1. **Saddle-point and augmented matrices**: `saddleMatrix`, `augmentedLeadingBlock`, and
   `augmentedSaddleMatrix` with `_def`, `_apply*`, `_transpose`, `isSymm_*`, and `*_mulVec_*` APIs.
2. **Invertibility, nullity bound, reformulation, and SPD augmentation**: equivalence between
   `IsUnit (saddleMatrix A B)` and `Disjoint (ker A) (ker B)`, nullity bound `nullity(A) ≤ m`,
   augmented system reformulation, SPD augmentation, and maximal-nullity converse.
3. **Augmented inverse update**: block inverse identity relating `(saddleMatrix A B)⁻¹` and
   `(augmentedSaddleMatrix A B W)⁻¹`.
4. **Complementary-rank identities**: `M * (M + N)⁻¹ * N = 0`, idempotence, and rank
   preservation for `(M + N)⁻¹ * M` and `M * (M + N)⁻¹`.
5. **Maximally rank-deficient Schur identity**: invertibility of `augmentedLeadingBlock A B W`,
   `A * (augmentedLeadingBlock A B W)⁻¹ * Bᵀ = 0`, and
   `B * (augmentedLeadingBlock A B W)⁻¹ * Bᵀ = W⁻¹`.
6. **Non-vacuity witness**: concrete `Fin 2` / `Fin 1` realization.

## Main declarations

- Matrix APIs: `saddleMatrix`, `augmentedLeadingBlock`, `augmentedSaddleMatrix`, with `_def`,
  `_apply*`, `_transpose`, `isSymm_*`, `*_mulVec_sumElim`.
- Invertibility & augmentation: `disjoint_ker_of_isUnit_saddleMatrix`,
  `isUnit_saddleMatrix_iff_disjoint_ker`, `finrank_ker_le_of_disjoint_ker`,
  `finrank_ker_le_of_isUnit_saddleMatrix`, `saddleSystem_reformulation_iff`,
  `posDef_augmentedLeadingBlock_of_posDef`, `isSymm_of_isSymm_augmentedLeadingBlock`,
  `posDef_of_posDef_augmentedLeadingBlock_of_finrank_ker_eq`,
  `posDef_of_posDef_augmentedLeadingBlock_of_finrank_ker_eq_of_isSymm`.
- Augmented inverse update: `saddleMatrix_inv_eq`.
- Complementary-rank projectors: `mul_inv_add_mul_eq_zero`, `isIdempotentElem_inv_add_mul_left`,
  `rank_inv_add_mul_left`, `isIdempotentElem_mul_inv_add_right`, `rank_mul_inv_add_right`.
- Maximal-nullity Schur: `isUnit_augmentedLeadingBlock_of_finrank_ker_eq`,
  `mul_inv_augmentedLeadingBlock_mul_transpose_eq_zero`,
  `mul_inv_augmentedLeadingBlock_mul_transpose`.
- Witness: `exists_background_mrd_witness`.

## Source correspondence

Corresponds to `bg22.tex` (`arXiv:2206.13624v1`):
- Section 1, `\eqref{eq:sp-system}`: `saddleMatrix`, `isUnit_saddleMatrix_iff_disjoint_ker`,
  `finrank_ker_le_of_disjoint_ker`, `finrank_ker_le_of_isUnit_saddleMatrix`,
  `posDef_augmentedLeadingBlock_of_posDef`,
  `posDef_of_posDef_augmentedLeadingBlock_of_finrank_ker_eq`.
- Section 2.1, `\eqref{eq:ABTWB}`, `\label{lem:kw}`: `augmentedLeadingBlock`,
  `augmentedSaddleMatrix`, `saddleSystem_reformulation_iff`, `saddleMatrix_inv_eq`.
- Section 2.2, `\label{lem:mrd_schur}`: `isUnit_augmentedLeadingBlock_of_finrank_ker_eq`,
  `mul_inv_augmentedLeadingBlock_mul_transpose_eq_zero`,
  `mul_inv_augmentedLeadingBlock_mul_transpose`.
- Section 2.2, `\label{lem:MandN}`: `mul_inv_add_mul_eq_zero`,
  `isIdempotentElem_inv_add_mul_left`, `rank_inv_add_mul_left`,
  `isIdempotentElem_mul_inv_add_right`, `rank_mul_inv_add_right`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2206_13624

open Matrix
open scoped MatrixOrder

/-! ### Private Helpers -/

private lemma finrank_range_of_hasFullRowRank {n m : Type*} [Fintype n] [Fintype m]
    {B : Matrix m n ℝ} (hB : B.HasFullRowRank) :
    Module.finrank ℝ (LinearMap.range B.mulVecLin) = Fintype.card m := by
  rw [LinearMap.range_eq_top.mpr ((hasFullRowRank_def B).mp hB), finrank_top, Module.finrank_pi]

private lemma isCompl_ker_of_finrank_ker_eq {n m : Type*} [Fintype n] [Fintype m]
    {A : Matrix n n ℝ} {B : Matrix m n ℝ} (hB : B.HasFullRowRank)
    (hker : Disjoint (LinearMap.ker A.mulVecLin) (LinearMap.ker B.mulVecLin))
    (hnull : Module.finrank ℝ (LinearMap.ker A.mulVecLin) = Fintype.card m) :
    IsCompl (LinearMap.ker A.mulVecLin) (LinearMap.ker B.mulVecLin) := by
  refine (Submodule.isCompl_iff_disjoint _ _ ?_).mpr hker
  have hrnB := LinearMap.finrank_range_add_finrank_ker B.mulVecLin
  have hrangeB := finrank_range_of_hasFullRowRank hB
  rw [Module.finrank_fintype_fun_eq_card] at hrnB ⊢; omega

private lemma mulVec_injective_of_isUnit {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    {M : Matrix n n R} (hM : IsUnit M) : Function.Injective M.mulVec := by
  obtain ⟨u, rfl⟩ := hM
  intro x y hxy
  calc x = ((↑u⁻¹ : Matrix n n R) * (↑u : Matrix n n R)) *ᵥ x := by rw [Units.inv_mul, one_mulVec]
    _ = (↑u⁻¹ : Matrix n n R) *ᵥ ((↑u : Matrix n n R) *ᵥ y) := by rw [← mulVec_mulVec, hxy]
    _ = y := by rw [mulVec_mulVec, Units.inv_mul, one_mulVec]

private lemma finrank_ker_le_of_disjoint_ker_aux {n m : Type*} [Fintype n] [Fintype m]
    {A : Matrix n n ℝ} {B : Matrix m n ℝ}
    (hker : Disjoint (LinearMap.ker A.mulVecLin) (LinearMap.ker B.mulVecLin))
    (hrange_le : Module.finrank ℝ (LinearMap.range B.mulVecLin) ≤ Fintype.card m) :
    Module.finrank ℝ (LinearMap.ker A.mulVecLin) ≤ Fintype.card m := by
  have hsup_inf :=
    Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.ker A.mulVecLin) (LinearMap.ker B.mulVecLin)
  rw [hker.eq_bot, finrank_bot, add_zero] at hsup_inf
  have hle_n : Module.finrank ℝ ↥(LinearMap.ker A.mulVecLin ⊔ LinearMap.ker B.mulVecLin) ≤
      Fintype.card n := by
    simpa only [Module.finrank_fintype_fun_eq_card] using
      Submodule.finrank_le (LinearMap.ker A.mulVecLin ⊔ LinearMap.ker B.mulVecLin)
  have hrnB := LinearMap.finrank_range_add_finrank_ker B.mulVecLin
  rw [Module.finrank_fintype_fun_eq_card] at hrnB; omega

/-! ### 1. Saddle-Point and Augmented Matrices -/

section SaddleMatrices
variable {n m R : Type*}

/-- Symmetric $2 \times 2$ saddle-point matrix `[[A, Bᵀ], [B, 0]]`. -/
def saddleMatrix [Zero R] [Neg R] (A : Matrix n n R) (B : Matrix m n R) :
    Matrix (n ⊕ m) (n ⊕ m) R := Matrix.stabilizedSaddleMatrix A B 0
/-- Definitional unfolding of `saddleMatrix`. -/
theorem saddleMatrix_def [Zero R] [Neg R] (A : Matrix n n R) (B : Matrix m n R) :
    saddleMatrix A B = Matrix.stabilizedSaddleMatrix A B 0 := by rfl
/-- Explicit `fromBlocks` representation of `saddleMatrix A B`. -/
theorem saddleMatrix_eq_fromBlocks [NegZeroClass R] (A : Matrix n n R) (B : Matrix m n R) :
    saddleMatrix A B = Matrix.fromBlocks A Bᵀ B 0 := by
  rw [saddleMatrix_def, Matrix.stabilizedSaddleMatrix_def]; ext (i | i) (j | j) <;> simp
@[simp, grind =] theorem saddleMatrix_apply₁₁ [Zero R] [Neg R] (A : Matrix n n R)
    (B : Matrix m n R) (i j : n) : saddleMatrix A B (Sum.inl i) (Sum.inl j) = A i j := by
  rw [saddleMatrix_def, Matrix.stabilizedSaddleMatrix_apply₁₁]
@[simp, grind =] theorem saddleMatrix_apply₁₂ [Zero R] [Neg R] (A : Matrix n n R)
    (B : Matrix m n R) (i : n) (j : m) : saddleMatrix A B (Sum.inl i) (Sum.inr j) = B j i := by
  rw [saddleMatrix_def, Matrix.stabilizedSaddleMatrix_apply₁₂]
@[simp, grind =] theorem saddleMatrix_apply₂₁ [Zero R] [Neg R] (A : Matrix n n R)
    (B : Matrix m n R) (i : m) (j : n) : saddleMatrix A B (Sum.inr i) (Sum.inl j) = B i j := by
  rw [saddleMatrix_def, Matrix.stabilizedSaddleMatrix_apply₂₁]
@[simp, grind =] theorem saddleMatrix_apply₂₂ [NegZeroClass R] (A : Matrix n n R)
    (B : Matrix m n R) (i j : m) : saddleMatrix A B (Sum.inr i) (Sum.inr j) = 0 := by
  rw [saddleMatrix_def, Matrix.stabilizedSaddleMatrix_apply₂₂, Matrix.zero_apply, neg_zero]
/-- Transpose of `saddleMatrix A B`. -/
theorem saddleMatrix_transpose [Zero R] [Neg R] (A : Matrix n n R) (B : Matrix m n R) :
    (saddleMatrix A B)ᵀ = saddleMatrix Aᵀ B := by
  rw [saddleMatrix_def, Matrix.stabilizedSaddleMatrix_transpose, transpose_zero, saddleMatrix_def]
/-- Symmetry of `saddleMatrix A B` when `A` is symmetric. -/
theorem isSymm_saddleMatrix [Zero R] [Neg R] {A : Matrix n n R} (hA : A.IsSymm)
    (B : Matrix m n R) : (saddleMatrix A B).IsSymm := by
  rw [Matrix.IsSymm, saddleMatrix_transpose, hA.eq]
/-- Block matrix-vector multiplication for `saddleMatrix A B`. -/
theorem saddleMatrix_mulVec_sumElim [Fintype n] [Fintype m] [Ring R]
    (A : Matrix n n R) (B : Matrix m n R) (x : n → R) (y : m → R) :
    saddleMatrix A B *ᵥ Sum.elim x y = Sum.elim (A *ᵥ x + Bᵀ *ᵥ y) (B *ᵥ x) := by
  rw [saddleMatrix_def, Matrix.stabilizedSaddleMatrix_mulVec_sumElim, zero_mulVec, sub_zero]

/-- Augmented leading block `A + Bᵀ * W * B`. -/
def augmentedLeadingBlock [Fintype m] [Mul R] [AddCommMonoid R]
    (A : Matrix n n R) (B : Matrix m n R) (W : Matrix m m R) : Matrix n n R := A + Bᵀ * W * B
/-- Definitional unfolding of `augmentedLeadingBlock`. -/
theorem augmentedLeadingBlock_def [Fintype m] [Mul R] [AddCommMonoid R]
    (A : Matrix n n R) (B : Matrix m n R) (W : Matrix m m R) :
    augmentedLeadingBlock A B W = A + Bᵀ * W * B := by rfl
@[simp, grind =] theorem augmentedLeadingBlock_apply [Fintype m] [Mul R] [AddCommMonoid R]
    (A : Matrix n n R) (B : Matrix m n R) (W : Matrix m m R) (i j : n) :
    augmentedLeadingBlock A B W i j = A i j + (Bᵀ * W * B) i j := by rfl
/-- When `W = 0`, `augmentedLeadingBlock A B 0` reduces to `A`. -/
@[simp, grind =] theorem augmentedLeadingBlock_zero_right [Fintype m] [Semiring R]
    (A : Matrix n n R) (B : Matrix m n R) : augmentedLeadingBlock A B 0 = A := by
  rw [augmentedLeadingBlock_def, Matrix.mul_zero, Matrix.zero_mul, add_zero]
/-- Transpose of `augmentedLeadingBlock A B W`. -/
theorem augmentedLeadingBlock_transpose [Fintype m] [CommSemiring R]
    (A : Matrix n n R) (B : Matrix m n R) (W : Matrix m m R) :
    (augmentedLeadingBlock A B W)ᵀ = augmentedLeadingBlock Aᵀ B Wᵀ := by
  rw [augmentedLeadingBlock_def, augmentedLeadingBlock_def, transpose_add, transpose_mul,
    transpose_mul, transpose_transpose, Matrix.mul_assoc]
/-- Symmetry of `augmentedLeadingBlock A B W` when `A` and `W` are symmetric. -/
theorem isSymm_augmentedLeadingBlock [Fintype m] [CommSemiring R]
    {A : Matrix n n R} {W : Matrix m m R} (hA : A.IsSymm) (hW : W.IsSymm) (B : Matrix m n R) :
    (augmentedLeadingBlock A B W).IsSymm := by
  rw [Matrix.IsSymm, augmentedLeadingBlock_transpose, hA.eq, hW.eq]
/-- Matrix-vector action of `augmentedLeadingBlock A B W`. -/
theorem augmentedLeadingBlock_mulVec [Fintype n] [Fintype m] [Semiring R]
    (A : Matrix n n R) (B : Matrix m n R) (W : Matrix m m R) (x : n → R) :
    augmentedLeadingBlock A B W *ᵥ x = A *ᵥ x + Bᵀ *ᵥ (W *ᵥ (B *ᵥ x)) := by
  rw [augmentedLeadingBlock_def, add_mulVec, mulVec_mulVec, mulVec_mulVec]
/-- Quadratic-form expansion of `augmentedLeadingBlock A B W`. -/
theorem dotProduct_augmentedLeadingBlock_mulVec [Fintype n] [Fintype m] [CommSemiring R]
    (A : Matrix n n R) (B : Matrix m n R) (W : Matrix m m R) (u v : n → R) :
    u ⬝ᵥ augmentedLeadingBlock A B W *ᵥ v = u ⬝ᵥ (A *ᵥ v) + (B *ᵥ u) ⬝ᵥ (W *ᵥ (B *ᵥ v)) := by
  rw [augmentedLeadingBlock_mulVec, dotProduct_add]
  congr 1; rw [dotProduct_mulVec, vecMul_transpose]

/-- Augmented saddle-point matrix `[[A + Bᵀ * W * B, Bᵀ], [B, 0]]`. -/
def augmentedSaddleMatrix [Fintype m] [Mul R] [AddCommMonoid R] [Neg R]
    (A : Matrix n n R) (B : Matrix m n R) (W : Matrix m m R) : Matrix (n ⊕ m) (n ⊕ m) R :=
  saddleMatrix (augmentedLeadingBlock A B W) B
/-- Definitional unfolding of `augmentedSaddleMatrix`. -/
theorem augmentedSaddleMatrix_def [Fintype m] [Mul R] [AddCommMonoid R] [Neg R]
    (A : Matrix n n R) (B : Matrix m n R) (W : Matrix m m R) :
    augmentedSaddleMatrix A B W = saddleMatrix (augmentedLeadingBlock A B W) B := by rfl
/-- Explicit `fromBlocks` representation of `augmentedSaddleMatrix A B W`. -/
theorem augmentedSaddleMatrix_eq_fromBlocks [Fintype m] [Ring R]
    (A : Matrix n n R) (B : Matrix m n R) (W : Matrix m m R) :
    augmentedSaddleMatrix A B W = Matrix.fromBlocks (augmentedLeadingBlock A B W) Bᵀ B 0 := by
  rw [augmentedSaddleMatrix_def, saddleMatrix_eq_fromBlocks]
@[simp, grind =] theorem augmentedSaddleMatrix_apply₁₁ [Fintype m] [Mul R] [AddCommMonoid R]
    [Neg R] (A : Matrix n n R) (B : Matrix m n R) (W : Matrix m m R) (i j : n) :
    augmentedSaddleMatrix A B W (Sum.inl i) (Sum.inl j) = augmentedLeadingBlock A B W i j := by
  rw [augmentedSaddleMatrix_def, saddleMatrix_apply₁₁]
@[simp, grind =] theorem augmentedSaddleMatrix_apply₁₂ [Fintype m] [Mul R] [AddCommMonoid R]
    [Neg R] (A : Matrix n n R) (B : Matrix m n R) (W : Matrix m m R) (i : n) (j : m) :
    augmentedSaddleMatrix A B W (Sum.inl i) (Sum.inr j) = B j i := by
  rw [augmentedSaddleMatrix_def, saddleMatrix_apply₁₂]
@[simp, grind =] theorem augmentedSaddleMatrix_apply₂₁ [Fintype m] [Mul R] [AddCommMonoid R]
    [Neg R] (A : Matrix n n R) (B : Matrix m n R) (W : Matrix m m R) (i : m) (j : n) :
    augmentedSaddleMatrix A B W (Sum.inr i) (Sum.inl j) = B i j := by
  rw [augmentedSaddleMatrix_def, saddleMatrix_apply₂₁]
@[simp, grind =] theorem augmentedSaddleMatrix_apply₂₂ [Fintype m] [NonUnitalNonAssocRing R]
    (A : Matrix n n R) (B : Matrix m n R) (W : Matrix m m R) (i j : m) :
    augmentedSaddleMatrix A B W (Sum.inr i) (Sum.inr j) = 0 := by
  rw [augmentedSaddleMatrix_def, saddleMatrix_apply₂₂]
/-- Transpose of `augmentedSaddleMatrix A B W`. -/
theorem augmentedSaddleMatrix_transpose [Fintype m] [CommRing R]
    (A : Matrix n n R) (B : Matrix m n R) (W : Matrix m m R) :
    (augmentedSaddleMatrix A B W)ᵀ = augmentedSaddleMatrix Aᵀ B Wᵀ := by
  rw [augmentedSaddleMatrix_def, saddleMatrix_transpose, augmentedLeadingBlock_transpose,
    augmentedSaddleMatrix_def]
/-- Symmetry of `augmentedSaddleMatrix A B W` when `A` and `W` are symmetric. -/
theorem isSymm_augmentedSaddleMatrix [Fintype m] [CommRing R]
    {A : Matrix n n R} {W : Matrix m m R} (hA : A.IsSymm) (hW : W.IsSymm) (B : Matrix m n R) :
    (augmentedSaddleMatrix A B W).IsSymm := by
  rw [Matrix.IsSymm, augmentedSaddleMatrix_transpose, hA.eq, hW.eq]
/-- Block matrix-vector multiplication for `augmentedSaddleMatrix A B W`. -/
theorem augmentedSaddleMatrix_mulVec_sumElim [Fintype n] [Fintype m] [Ring R]
    (A : Matrix n n R) (B : Matrix m n R) (W : Matrix m m R) (x : n → R) (y : m → R) :
    augmentedSaddleMatrix A B W *ᵥ Sum.elim x y =
      Sum.elim (augmentedLeadingBlock A B W *ᵥ x + Bᵀ *ᵥ y) (B *ᵥ x) := by
  rw [augmentedSaddleMatrix_def, saddleMatrix_mulVec_sumElim]

end SaddleMatrices

/-! ### 2. Invertibility Criterion, Nullity Bound, Reformulation, and SPD Augmentation -/

section SaddleInvertibilityAndAugmentation

/-- Any invertible saddle-point matrix `saddleMatrix A B` has trivially intersecting kernels
`ker(A) ∩ ker(B) = {0}`. -/
theorem disjoint_ker_of_isUnit_saddleMatrix {n m R : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m] [CommRing R] {A : Matrix n n R} {B : Matrix m n R}
    (hK : IsUnit (saddleMatrix A B)) :
    Disjoint (LinearMap.ker A.mulVecLin) (LinearMap.ker B.mulVecLin) := by
  rw [Submodule.disjoint_def]
  intro x hxA hxB
  have hzero : saddleMatrix A B *ᵥ Sum.elim x 0 = saddleMatrix A B *ᵥ Sum.elim 0 0 := by
    rw [saddleMatrix_mulVec_sumElim, saddleMatrix_mulVec_sumElim]
    have hAx : A *ᵥ x = 0 := hxA; have hBx : B *ᵥ x = 0 := hxB
    simp only [hAx, hBx, mulVec_zero, add_zero]
  ext i; simpa only [Sum.elim_inl] using congrFun (mulVec_injective_of_isUnit hK hzero) (Sum.inl i)

/-- **Saddle-point invertibility criterion**: when `A` is symmetric positive semidefinite and
`B` has full row rank, `saddleMatrix A B` is invertible if and only if
`ker(A) ∩ ker(B) = {0}`. -/
theorem isUnit_saddleMatrix_iff_disjoint_ker {n m : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m] {A : Matrix n n ℝ} {B : Matrix m n ℝ}
    (hA : A.PosSemidef) (hB : B.HasFullRowRank) :
    IsUnit (saddleMatrix A B) ↔
      Disjoint (LinearMap.ker A.mulVecLin) (LinearMap.ker B.mulVecLin) := by
  refine ⟨disjoint_ker_of_isUnit_saddleMatrix, fun hker ↦ ?_⟩
  refine mulVec_injective_iff_isUnit.mp fun z₁ z₂ hz ↦ ?_
  have hsub : saddleMatrix A B *ᵥ (z₁ - z₂) = 0 := by rw [mulVec_sub, hz, sub_self]
  let x : n → ℝ := fun i ↦ (z₁ - z₂) (Sum.inl i)
  let y : m → ℝ := fun j ↦ (z₁ - z₂) (Sum.inr j)
  have hdecomp : z₁ - z₂ = Sum.elim x y := by ext (i | j) <;> rfl
  rw [hdecomp, saddleMatrix_mulVec_sumElim] at hsub
  have h1 : A *ᵥ x + Bᵀ *ᵥ y = 0 := funext fun i ↦ by
    simpa only [Sum.elim_inl, Pi.zero_apply] using congrFun hsub (Sum.inl i)
  have h2 : B *ᵥ x = 0 := funext fun j ↦ by
    simpa only [Sum.elim_inr, Pi.zero_apply] using congrFun hsub (Sum.inr j)
  have hdot : x ⬝ᵥ (A *ᵥ x) = 0 := by
    have hsum : x ⬝ᵥ (A *ᵥ x) + x ⬝ᵥ (Bᵀ *ᵥ y) = 0 := by rw [← dotProduct_add, h1, dotProduct_zero]
    have hBT : x ⬝ᵥ (Bᵀ *ᵥ y) = 0 := by
      rw [dotProduct_mulVec, vecMul_transpose, h2, zero_dotProduct]
    linarith
  have hAx : A *ᵥ x = 0 :=
    hA.dotProduct_mulVec_zero_iff.mp (by simpa only [star_trivial] using hdot)
  have hx0 : x = 0 := (Submodule.disjoint_def.mp hker) x hAx h2
  have hy0 : y = 0 :=
    hB.transpose_mulVec_eq_zero_iff.mp (by simpa only [hx0, mulVec_zero, zero_add] using h1)
  exact sub_eq_zero.mp (by rw [hdecomp, hx0, hy0]; ext (i | j) <;> rfl)

/-- **Maximal nullity bound**: when `B` has full row rank and `ker(A) ∩ ker(B) = {0}`,
the nullity of `A` is at most `Fintype.card m`. -/
theorem finrank_ker_le_of_disjoint_ker {n m : Type*} [Fintype n] [Fintype m]
    {A : Matrix n n ℝ} {B : Matrix m n ℝ} (hB : B.HasFullRowRank)
    (hker : Disjoint (LinearMap.ker A.mulVecLin) (LinearMap.ker B.mulVecLin)) :
    Module.finrank ℝ (LinearMap.ker A.mulVecLin) ≤ Fintype.card m :=
  finrank_ker_le_of_disjoint_ker_aux hker (finrank_range_of_hasFullRowRank hB).le

/-- Any invertible saddle-point matrix `saddleMatrix A B` forces the nullity of `A` to be at
most `Fintype.card m`. -/
theorem finrank_ker_le_of_isUnit_saddleMatrix {n m : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m] {A : Matrix n n ℝ} {B : Matrix m n ℝ}
    (hK : IsUnit (saddleMatrix A B)) :
    Module.finrank ℝ (LinearMap.ker A.mulVecLin) ≤ Fintype.card m :=
  finrank_ker_le_of_disjoint_ker_aux (disjoint_ker_of_isUnit_saddleMatrix hK) <| by
    simpa only [Module.finrank_fintype_fun_eq_card] using
      Submodule.finrank_le (LinearMap.range B.mulVecLin)

/-- **Augmented saddle-point reformulation**: solving `saddleMatrix A B *ᵥ [x, y] = [f, g]`
is equivalent to solving `augmentedSaddleMatrix A B W *ᵥ [x, y] = [f + Bᵀ *ᵥ (W *ᵥ g), g]`. -/
theorem saddleSystem_reformulation_iff {n m R : Type*} [Fintype n] [Fintype m] [Ring R]
    (A : Matrix n n R) (B : Matrix m n R) (W : Matrix m m R)
    (x : n → R) (y : m → R) (f : n → R) (g : m → R) :
    saddleMatrix A B *ᵥ Sum.elim x y = Sum.elim f g ↔
      augmentedSaddleMatrix A B W *ᵥ Sum.elim x y = Sum.elim (f + Bᵀ *ᵥ (W *ᵥ g)) g := by
  rw [saddleMatrix_mulVec_sumElim, augmentedSaddleMatrix_mulVec_sumElim,
    augmentedLeadingBlock_mulVec]
  constructor
  · intro h
    have h1 : A *ᵥ x + Bᵀ *ᵥ y = f := funext fun i ↦ by
      simpa only [Sum.elim_inl] using congrFun h (Sum.inl i)
    have h2 : B *ᵥ x = g := funext fun j ↦ by
      simpa only [Sum.elim_inr] using congrFun h (Sum.inr j)
    ext (i | j)
    · simp only [Sum.elim_inl, Pi.add_apply, h2, ← h1]; abel
    · simp only [Sum.elim_inr, h2]
  · intro h
    have h1 : A *ᵥ x + Bᵀ *ᵥ (W *ᵥ (B *ᵥ x)) + Bᵀ *ᵥ y = f + Bᵀ *ᵥ (W *ᵥ g) := funext fun i ↦ by
      simpa only [Sum.elim_inl] using congrFun h (Sum.inl i)
    have h2 : B *ᵥ x = g := funext fun j ↦ by
      simpa only [Sum.elim_inr] using congrFun h (Sum.inr j)
    rw [h2] at h1
    have h1' : A *ᵥ x + Bᵀ *ᵥ y = f := add_right_cancel <| by
      simpa only [add_assoc, add_comm (Bᵀ *ᵥ (W *ᵥ g)) (Bᵀ *ᵥ y)] using h1
    ext (i | j) <;> simp only [Sum.elim_inl, Sum.elim_inr, h1', h2]

/-- **SPD augmentation**: if `A` is positive semidefinite, `W` is positive definite, and
`ker(A) ∩ ker(B) = {0}`, then `augmentedLeadingBlock A B W` is positive definite. -/
theorem posDef_augmentedLeadingBlock_of_posDef {n m : Type*} [Fintype n] [Fintype m]
    {A : Matrix n n ℝ} {B : Matrix m n ℝ} {W : Matrix m m ℝ}
    (hA : A.PosSemidef) (hW : W.PosDef)
    (hker : Disjoint (LinearMap.ker A.mulVecLin) (LinearMap.ker B.mulVecLin)) :
    (augmentedLeadingBlock A B W).PosDef := by
  have hBWB : (Bᵀ * W * B).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      hW.posSemidef.conjTranspose_mul_mul_same B
  have hPSD : (augmentedLeadingBlock A B W).PosSemidef := by
    rw [augmentedLeadingBlock_def]; exact hA.add hBWB
  refine posDef_iff_dotProduct_mulVec.mpr ⟨hPSD.isHermitian, fun x hx ↦ ?_⟩
  have h1 : 0 ≤ x ⬝ᵥ (A *ᵥ x) := by simpa only [star_trivial] using hA.dotProduct_mulVec_nonneg x
  have h2 : 0 ≤ (B *ᵥ x) ⬝ᵥ (W *ᵥ (B *ᵥ x)) := by
    simpa only [star_trivial] using hW.posSemidef.dotProduct_mulVec_nonneg (B *ᵥ x)
  rw [show star x ⬝ᵥ augmentedLeadingBlock A B W *ᵥ x =
      x ⬝ᵥ (A *ᵥ x) + (B *ᵥ x) ⬝ᵥ (W *ᵥ (B *ᵥ x)) by
    simpa only [star_trivial] using dotProduct_augmentedLeadingBlock_mulVec A B W x x]
  refine lt_of_le_of_ne (add_nonneg h1 h2) fun heq ↦ hx ?_
  have hAx0 : A *ᵥ x = 0 := by
    have hxAx : x ⬝ᵥ (A *ᵥ x) = 0 := by linarith
    exact hA.dotProduct_mulVec_zero_iff.mp (by simpa only [star_trivial] using hxAx)
  have hBx0 : B *ᵥ x = 0 := by
    by_contra hne
    linarith [show 0 < (B *ᵥ x) ⬝ᵥ (W *ᵥ (B *ᵥ x)) by
      simpa only [star_trivial] using hW.dotProduct_mulVec_pos hne]
  exact (Submodule.disjoint_def.mp hker) x hAx0 hBx0

/-- When `A` is symmetric, `B` has full row rank, and `augmentedLeadingBlock A B W` is
symmetric, `W` must also be symmetric. -/
theorem isSymm_of_isSymm_augmentedLeadingBlock {n m : Type*} [Fintype n] [Fintype m]
    {A : Matrix n n ℝ} {B : Matrix m n ℝ} {W : Matrix m m ℝ}
    (hA : A.IsSymm) (hB : B.HasFullRowRank) (hAW : (augmentedLeadingBlock A B W).IsSymm) :
    W.IsSymm := by
  classical
  have hBWB : (Bᵀ * W * B)ᵀ = Bᵀ * W * B := by
    have heq : Bᵀ * W * B = augmentedLeadingBlock A B W - A := by
      rw [augmentedLeadingBlock_def, add_sub_cancel_left]
    rw [heq, transpose_sub, hAW.eq, hA.eq]
  have hconj : (B * Bᵀ) * Wᵀ * (B * Bᵀ) = (B * Bᵀ) * W * (B * Bᵀ) := by
    calc (B * Bᵀ) * Wᵀ * (B * Bᵀ) = B * (Bᵀ * W * B)ᵀ * Bᵀ := by
          rw [transpose_mul, transpose_mul, transpose_transpose]; simp only [Matrix.mul_assoc]
      _ = (B * Bᵀ) * W * (B * Bᵀ) := by rw [hBWB]; simp only [Matrix.mul_assoc]
  obtain ⟨u, hu⟩ := hB.posDef_mul_transpose.isUnit
  rw [← hu] at hconj
  have h1 : Wᵀ * (↑u : Matrix m m ℝ) = W * (↑u : Matrix m m ℝ) := by
    calc Wᵀ * (↑u : Matrix m m ℝ) = (↑u⁻¹ : Matrix m m ℝ) * ((↑u : Matrix m m ℝ) * Wᵀ * ↑u) := by
          rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
      _ = (↑u⁻¹ : Matrix m m ℝ) * ((↑u : Matrix m m ℝ) * W * ↑u) := by rw [hconj]
      _ = W * (↑u : Matrix m m ℝ) := by
          rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
  calc Wᵀ = (Wᵀ * (↑u : Matrix m m ℝ)) * (↑u⁻¹ : Matrix m m ℝ) := by
        rw [Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
    _ = W := by rw [h1, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]

/-- **Maximal-nullity converse**: when `nullity(A) = m`, `B` has full row rank,
`ker(A) ∩ ker(B) = {0}`, and `W` is symmetric, positive definiteness of
`augmentedLeadingBlock A B W` forces `W` to be positive definite. -/
theorem posDef_of_posDef_augmentedLeadingBlock_of_finrank_ker_eq {n m : Type*}
    [Fintype n] [Fintype m] {A : Matrix n n ℝ} {B : Matrix m n ℝ} {W : Matrix m m ℝ}
    (hB : B.HasFullRowRank)
    (hker : Disjoint (LinearMap.ker A.mulVecLin) (LinearMap.ker B.mulVecLin))
    (hnull : Module.finrank ℝ (LinearMap.ker A.mulVecLin) = Fintype.card m)
    (hW_symm : W.IsSymm) (hAW : (augmentedLeadingBlock A B W).PosDef) : W.PosDef := by
  have hcompl := isCompl_ker_of_finrank_ker_eq hB hker hnull
  have hW_herm : W.IsHermitian := by
    rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial, hW_symm.eq]
  refine posDef_iff_dotProduct_mulVec.mpr ⟨hW_herm, fun y hy ↦ ?_⟩
  obtain ⟨z, hz⟩ := hB.surjective_mulVec y
  obtain ⟨x, hxA, k, hkB, hzk⟩ :=
    Submodule.mem_sup.mp (hcompl.sup_eq_top.symm ▸ Submodule.mem_top : z ∈ _)
  have hAx : A *ᵥ x = 0 := hxA; have hBk : B *ᵥ k = 0 := hkB
  have hBx : B *ᵥ x = y := by
    calc B *ᵥ x = B *ᵥ x + B *ᵥ k := by rw [hBk, add_zero]
      _ = y := by rw [← mulVec_add, hzk, hz]
  have hx0 : x ≠ 0 := fun h0 ↦ hy (by rw [← hBx, h0, mulVec_zero])
  have hpos := hAW.dotProduct_mulVec_pos hx0
  rwa [show star x ⬝ᵥ augmentedLeadingBlock A B W *ᵥ x = star y ⬝ᵥ W *ᵥ y by
    simp only [star_trivial]
    rw [dotProduct_augmentedLeadingBlock_mulVec, hAx, dotProduct_zero, zero_add, hBx]] at hpos

/-- Maximal-nullity converse assuming symmetry of `A` rather than symmetry of `W`. -/
theorem posDef_of_posDef_augmentedLeadingBlock_of_finrank_ker_eq_of_isSymm {n m : Type*}
    [Fintype n] [Fintype m] {A : Matrix n n ℝ} {B : Matrix m n ℝ} {W : Matrix m m ℝ}
    (hA_symm : A.IsSymm) (hB : B.HasFullRowRank)
    (hker : Disjoint (LinearMap.ker A.mulVecLin) (LinearMap.ker B.mulVecLin))
    (hnull : Module.finrank ℝ (LinearMap.ker A.mulVecLin) = Fintype.card m)
    (hAW : (augmentedLeadingBlock A B W).PosDef) : W.PosDef :=
  posDef_of_posDef_augmentedLeadingBlock_of_finrank_ker_eq hB hker hnull
    (isSymm_of_isSymm_augmentedLeadingBlock hA_symm hB hAW.isHermitian.isSymm) hAW

end SaddleInvertibilityAndAugmentation

/-! ### 3. Augmented Inverse Update (`lem:kw`) -/

section LemmaKW

/-- **Augmented saddle-point inverse formula**: over any commutative ring `R`, if
`K = saddleMatrix A B` and `K(W) = augmentedSaddleMatrix A B W` are both invertible, then
`K⁻¹ = K(W)⁻¹ + [[0, 0], [0, W]]`. -/
theorem saddleMatrix_inv_eq {n m R : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m] [CommRing R]
    {A : Matrix n n R} {B : Matrix m n R} {W : Matrix m m R}
    (hK : IsUnit (saddleMatrix A B)) (hKW : IsUnit (augmentedSaddleMatrix A B W)) :
    (saddleMatrix A B)⁻¹ = (augmentedSaddleMatrix A B W)⁻¹ + Matrix.fromBlocks 0 0 0 W := by
  have hmid : augmentedSaddleMatrix A B W * Matrix.fromBlocks (0 : Matrix n n R) 0 0 W *
      saddleMatrix A B = augmentedSaddleMatrix A B W - saddleMatrix A B := by
    rw [augmentedSaddleMatrix_eq_fromBlocks, saddleMatrix_eq_fromBlocks,
      fromBlocks_multiply, fromBlocks_multiply]
    ext (i | i) (j | j) <;>
      simp [Matrix.mul_zero, Matrix.zero_mul, augmentedLeadingBlock_def, Matrix.mul_assoc]
  have hK_mul : saddleMatrix A B * (saddleMatrix A B)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((saddleMatrix A B).isUnit_iff_isUnit_det.mp hK)
  have hKW_inv : (augmentedSaddleMatrix A B W)⁻¹ * augmentedSaddleMatrix A B W = 1 :=
    Matrix.nonsing_inv_mul _ ((augmentedSaddleMatrix A B W).isUnit_iff_isUnit_det.mp hKW)
  have hmul := congrArg
    (fun M ↦ (augmentedSaddleMatrix A B W)⁻¹ * M * (saddleMatrix A B)⁻¹) hmid
  have hlhs : (augmentedSaddleMatrix A B W)⁻¹ * (augmentedSaddleMatrix A B W *
      Matrix.fromBlocks (0 : Matrix n n R) 0 0 W * saddleMatrix A B) *
      (saddleMatrix A B)⁻¹ = Matrix.fromBlocks (0 : Matrix n n R) 0 0 W := by
    calc _ = ((augmentedSaddleMatrix A B W)⁻¹ * augmentedSaddleMatrix A B W) *
            Matrix.fromBlocks (0 : Matrix n n R) 0 0 W *
            (saddleMatrix A B * (saddleMatrix A B)⁻¹) := by simp only [Matrix.mul_assoc]
      _ = Matrix.fromBlocks (0 : Matrix n n R) 0 0 W := by
        rw [hKW_inv, hK_mul, Matrix.one_mul, Matrix.mul_one]
  have hrhs : (augmentedSaddleMatrix A B W)⁻¹ * (augmentedSaddleMatrix A B W - saddleMatrix A B) *
      (saddleMatrix A B)⁻¹ = (saddleMatrix A B)⁻¹ - (augmentedSaddleMatrix A B W)⁻¹ := by
    rw [Matrix.mul_sub, Matrix.sub_mul, hKW_inv, Matrix.one_mul,
      Matrix.mul_assoc, hK_mul, Matrix.mul_one]
  rw [hlhs, hrhs] at hmul
  exact eq_add_of_sub_eq' hmul.symm

end LemmaKW

/-! ### 4. Complementary-Rank Matrix Identities (`lem:MandN`) -/

section LemmaMandN

private lemma mul_left_inv_add_mul_right_inv_add_eq_zero {n K : Type*} [Fintype n] [DecidableEq n]
    [Field K] {M N : Matrix n n K} {r : ℕ}
    (hM : M.rank = r) (hN : N.rank = Fintype.card n - r) (hMN : IsUnit (M + N)) :
    ((M + N)⁻¹ * M) * ((M + N)⁻¹ * N) = 0 := by
  let S := M + N; let P := S⁻¹ * M; let Q := S⁻¹ * N
  have hSinv : IsUnit S⁻¹ := Matrix.isUnit_nonsing_inv_iff.mpr hMN
  have hSinv_mul : S⁻¹ * S = 1 := Matrix.nonsing_inv_mul S (S.isUnit_iff_isUnit_det.mp hMN)
  have hPQ_sum : P + Q = 1 := by dsimp only [P, Q, S]; rw [← Matrix.mul_add, hSinv_mul]
  have hP_rank : P.rank = r := by
    dsimp only [P]
    rw [rank_mul_eq_right_of_isUnit_det S⁻¹ M (S⁻¹.isUnit_iff_isUnit_det.mp hSinv), hM]
  have hQ_rank : Q.rank = Fintype.card n - r := by
    dsimp only [Q]
    rw [rank_mul_eq_right_of_isUnit_det S⁻¹ N (S⁻¹.isUnit_iff_isUnit_det.mp hSinv), hN]
  have hr_le : r ≤ Fintype.card n := by rw [← hM]; simpa only using M.rank_le_card_width
  have hsup : LinearMap.range P.mulVecLin ⊔ LinearMap.range Q.mulVecLin = ⊤ := by
    rw [eq_top_iff]; intro x _
    rw [show x = P *ᵥ x + Q *ᵥ x by rw [← add_mulVec, hPQ_sum, one_mulVec]]
    exact Submodule.add_mem _ (Submodule.mem_sup_left ⟨x, rfl⟩) (Submodule.mem_sup_right ⟨x, rfl⟩)
  have hinf : LinearMap.range P.mulVecLin ⊓ LinearMap.range Q.mulVecLin = ⊥ := by
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq
      (LinearMap.range P.mulVecLin) (LinearMap.range Q.mulVecLin)
    rw [hsup, finrank_top, Module.finrank_fintype_fun_eq_card] at hsum
    have hP_fin : Module.finrank K (LinearMap.range P.mulVecLin) = r := hP_rank
    have hQ_fin : Module.finrank K (LinearMap.range Q.mulVecLin) = Fintype.card n - r := hQ_rank
    exact Submodule.finrank_eq_zero.mp (by omega)
  have hcomm : P * Q = Q * P := by
    rw [eq_sub_of_add_eq' hPQ_sum, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul]
  ext i j
  have hvec : (P * Q) *ᵥ Pi.single j (1 : K) = 0 := by
    have hmemP : (P * Q) *ᵥ Pi.single j (1 : K) ∈ LinearMap.range P.mulVecLin := by
      rw [← mulVec_mulVec]; exact ⟨Q *ᵥ Pi.single j 1, rfl⟩
    have hmemQ : (P * Q) *ᵥ Pi.single j (1 : K) ∈ LinearMap.range Q.mulVecLin := by
      rw [hcomm, ← mulVec_mulVec]; exact ⟨P *ᵥ Pi.single j 1, rfl⟩
    exact (Submodule.mem_bot K).mp (hinf ▸ ⟨hmemP, hmemQ⟩)
  simpa only [mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Pi.zero_apply, Matrix.zero_apply] using
    congrFun hvec i

/-- **Complementary-rank orthogonality**: over a field `K`, if `M.rank = r`,
`N.rank = Fintype.card n - r`, and `M + N` is invertible, then `M * (M + N)⁻¹ * N = 0`. -/
theorem mul_inv_add_mul_eq_zero {n K : Type*} [Fintype n] [DecidableEq n] [Field K]
    {M N : Matrix n n K} {r : ℕ}
    (hM : M.rank = r) (hN : N.rank = Fintype.card n - r) (hMN : IsUnit (M + N)) :
    M * (M + N)⁻¹ * N = 0 := by
  have hPQ := mul_left_inv_add_mul_right_inv_add_eq_zero hM hN hMN
  have hS_mul : (M + N) * (M + N)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((M + N).isUnit_iff_isUnit_det.mp hMN)
  calc M * (M + N)⁻¹ * N = ((M + N) * (M + N)⁻¹) * M * (M + N)⁻¹ * N := by
        rw [hS_mul, Matrix.one_mul]
    _ = (M + N) * (((M + N)⁻¹ * M) * ((M + N)⁻¹ * N)) := by simp only [Matrix.mul_assoc]
    _ = 0 := by rw [hPQ, Matrix.mul_zero]

/-- **Complementary-rank left projector**: `(M + N)⁻¹ * M` is idempotent whenever
`M.rank = r`, `N.rank = Fintype.card n - r`, and `M + N` is invertible. -/
theorem isIdempotentElem_inv_add_mul_left {n K : Type*} [Fintype n] [DecidableEq n] [Field K]
    {M N : Matrix n n K} {r : ℕ}
    (hM : M.rank = r) (hN : N.rank = Fintype.card n - r) (hMN : IsUnit (M + N)) :
    IsIdempotentElem ((M + N)⁻¹ * M) := by
  have hPQ := mul_left_inv_add_mul_right_inv_add_eq_zero hM hN hMN
  have hS_inv : (M + N)⁻¹ * (M + N) = 1 :=
    Matrix.nonsing_inv_mul _ ((M + N).isUnit_iff_isUnit_det.mp hMN)
  have h1 : (M + N)⁻¹ * M + (M + N)⁻¹ * N = 1 := by rw [← Matrix.mul_add, hS_inv]
  have hadd : ((M + N)⁻¹ * M) * ((M + N)⁻¹ * M) +
      ((M + N)⁻¹ * M) * ((M + N)⁻¹ * N) = (M + N)⁻¹ * M := by
    rw [← Matrix.mul_add, h1, Matrix.mul_one]
  rw [IsIdempotentElem]; rwa [hPQ, add_zero] at hadd

/-- Rank of `(M + N)⁻¹ * M` equals `M.rank = r` whenever `M + N` is invertible. -/
theorem rank_inv_add_mul_left {n K : Type*} [Fintype n] [DecidableEq n] [Field K]
    {M N : Matrix n n K} {r : ℕ} (hM : M.rank = r) (hMN : IsUnit (M + N)) :
    ((M + N)⁻¹ * M).rank = r := by
  have hSinv : IsUnit (M + N)⁻¹ := Matrix.isUnit_nonsing_inv_iff.mpr hMN
  rw [rank_mul_eq_right_of_isUnit_det (M + N)⁻¹ M ((M + N)⁻¹.isUnit_iff_isUnit_det.mp hSinv), hM]

/-- **Complementary-rank right projector**: `M * (M + N)⁻¹` is idempotent whenever
`M.rank = r`, `N.rank = Fintype.card n - r`, and `M + N` is invertible. -/
theorem isIdempotentElem_mul_inv_add_right {n K : Type*} [Fintype n] [DecidableEq n] [Field K]
    {M N : Matrix n n K} {r : ℕ}
    (hM : M.rank = r) (hN : N.rank = Fintype.card n - r) (hMN : IsUnit (M + N)) :
    IsIdempotentElem (M * (M + N)⁻¹) := by
  have hzero := mul_inv_add_mul_eq_zero hM hN hMN
  have hS_mul : (M + N) * (M + N)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((M + N).isUnit_iff_isUnit_det.mp hMN)
  have hadd : (M * (M + N)⁻¹) * (M * (M + N)⁻¹) + (M * (M + N)⁻¹ * N) * (M + N)⁻¹ =
      M * (M + N)⁻¹ := by
    calc (M * (M + N)⁻¹) * (M * (M + N)⁻¹) + (M * (M + N)⁻¹ * N) * (M + N)⁻¹
          = (M * (M + N)⁻¹ * (M + N)) * (M + N)⁻¹ := by
            simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
      _ = M * (M + N)⁻¹ := by rw [Matrix.mul_assoc, hS_mul, Matrix.mul_one]
  rw [IsIdempotentElem]; rwa [hzero, Matrix.zero_mul, add_zero] at hadd

/-- Rank of `M * (M + N)⁻¹` equals `M.rank = r` whenever `M + N` is invertible. -/
theorem rank_mul_inv_add_right {n K : Type*} [Fintype n] [DecidableEq n] [Field K]
    {M N : Matrix n n K} {r : ℕ} (hM : M.rank = r) (hMN : IsUnit (M + N)) :
    (M * (M + N)⁻¹).rank = r := by
  have hSinv : IsUnit (M + N)⁻¹ := Matrix.isUnit_nonsing_inv_iff.mpr hMN
  rw [rank_mul_eq_left_of_isUnit_det (M + N)⁻¹ M ((M + N)⁻¹.isUnit_iff_isUnit_det.mp hSinv), hM]

end LemmaMandN

/-! ### 5. Maximally Rank-Deficient Schur Identity (`lem:mrd_schur`) -/

section LemmaMRDSchur

/-- **Invertibility of `augmentedLeadingBlock` in the maximally rank-deficient case**:
when `A` is symmetric, `B` has full row rank, `ker(A) ∩ ker(B) = {0}`, `nullity(A) = m`, and
`W` is invertible, `A + Bᵀ * W * B` is invertible. -/
theorem isUnit_augmentedLeadingBlock_of_finrank_ker_eq {n m : Type*}
    [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    {A : Matrix n n ℝ} {B : Matrix m n ℝ} {W : Matrix m m ℝ}
    (hA : A.IsSymm) (hB : B.HasFullRowRank)
    (hker : Disjoint (LinearMap.ker A.mulVecLin) (LinearMap.ker B.mulVecLin))
    (hnull : Module.finrank ℝ (LinearMap.ker A.mulVecLin) = Fintype.card m)
    (hW : IsUnit W) : IsUnit (augmentedLeadingBlock A B W) := by
  have hcompl := isCompl_ker_of_finrank_ker_eq hB hker hnull
  have hdisj_range : Disjoint (LinearMap.range A.mulVecLin) (LinearMap.range Bᵀ.mulVecLin) := by
    rw [Submodule.disjoint_def]
    rintro z ⟨u, hu⟩ ⟨v, hv⟩
    have hdot_zero : ∀ w : n → ℝ, w ⬝ᵥ z = 0 := fun w ↦ by
      obtain ⟨w₁, hw₁, w₂, hw₂, hww⟩ :=
        Submodule.mem_sup.mp (hcompl.sup_eq_top.symm ▸ Submodule.mem_top : w ∈ _)
      have h1 : w₁ ⬝ᵥ z = 0 := by
        have hw₁' : A *ᵥ w₁ = 0 := hw₁
        rw [← hu, mulVecLin_apply, dotProduct_mulVec, ← mulVec_transpose,
          hA.eq, hw₁', zero_dotProduct]
      have h2 : w₂ ⬝ᵥ z = 0 := by
        have hw₂' : B *ᵥ w₂ = 0 := hw₂
        rw [← hv, mulVecLin_apply, dotProduct_mulVec, vecMul_transpose, hw₂', zero_dotProduct]
      rw [← hww, add_dotProduct, h1, h2, add_zero]
    exact dotProduct_star_self_eq_zero.mp (by simpa only [star_trivial] using hdot_zero z)
  refine mulVec_injective_iff_isUnit.mp fun x₁ x₂ hx ↦ ?_
  have hsub : augmentedLeadingBlock A B W *ᵥ (x₁ - x₂) = 0 := by rw [mulVec_sub, hx, sub_self]
  rw [augmentedLeadingBlock_mulVec] at hsub
  have hA_eq : A *ᵥ (x₁ - x₂) = Bᵀ *ᵥ (-(W *ᵥ (B *ᵥ (x₁ - x₂)))) := by
    rw [mulVec_neg]; exact eq_neg_of_add_eq_zero_left hsub
  have hAx : A *ᵥ (x₁ - x₂) = 0 :=
    (Submodule.disjoint_def.mp hdisj_range) (A *ᵥ (x₁ - x₂)) ⟨x₁ - x₂, rfl⟩
      ⟨-(W *ᵥ (B *ᵥ (x₁ - x₂))), hA_eq.symm⟩
  have hBTx : Bᵀ *ᵥ (W *ᵥ (B *ᵥ (x₁ - x₂))) = 0 := by simpa only [hAx, zero_add] using hsub
  have hWx : W *ᵥ (B *ᵥ (x₁ - x₂)) = 0 := hB.transpose_mulVec_eq_zero_iff.mp hBTx
  have hBx : B *ᵥ (x₁ - x₂) = 0 :=
    mulVec_injective_of_isUnit hW (by simpa only [mulVec_zero] using hWx)
  exact sub_eq_zero.mp ((Submodule.disjoint_def.mp hker) (x₁ - x₂) hAx hBx)

/-- **Maximally rank-deficient null-space identity**: when `A` is symmetric, `B` has full row
rank, `ker(A) ∩ ker(B) = {0}`, `nullity(A) = m`, and `W` is invertible,
`A * (augmentedLeadingBlock A B W)⁻¹ * Bᵀ = 0`. -/
theorem mul_inv_augmentedLeadingBlock_mul_transpose_eq_zero {n m : Type*}
    [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    {A : Matrix n n ℝ} {B : Matrix m n ℝ} {W : Matrix m m ℝ}
    (hA : A.IsSymm) (hB : B.HasFullRowRank)
    (hker : Disjoint (LinearMap.ker A.mulVecLin) (LinearMap.ker B.mulVecLin))
    (hnull : Module.finrank ℝ (LinearMap.ker A.mulVecLin) = Fintype.card m)
    (hW : IsUnit W) : A * (augmentedLeadingBlock A B W)⁻¹ * Bᵀ = 0 := by
  have hAW := isUnit_augmentedLeadingBlock_of_finrank_ker_eq hA hB hker hnull hW
  have hrnA := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  have hcard : Fintype.card m ≤ Fintype.card n := by
    have hrnB := LinearMap.finrank_range_add_finrank_ker B.mulVecLin
    have hrangeB := finrank_range_of_hasFullRowRank hB
    rw [Module.finrank_fintype_fun_eq_card] at hrnB; omega
  have hA_rank : A.rank = Fintype.card n - Fintype.card m := by
    change Module.finrank ℝ (LinearMap.range A.mulVecLin) = Fintype.card n - Fintype.card m
    rw [Module.finrank_fintype_fun_eq_card, hnull] at hrnA; omega
  have hB_rank : B.rank = Fintype.card m := finrank_range_of_hasFullRowRank hB
  have hBT_rank : Bᵀ.rank = Fintype.card m := by rw [rank_transpose, hB_rank]
  have hWB_rank : (W * B).rank = Fintype.card m := by
    rw [rank_mul_eq_right_of_isUnit_det W B (W.isUnit_iff_isUnit_det.mp hW), hB_rank]
  have hBWB_rank : (Bᵀ * W * B).rank = Fintype.card n - (Fintype.card n - Fintype.card m) := by
    rw [Matrix.mul_assoc, rank_mul_eq_right_of_rank_eq_card Bᵀ (W * B) hBT_rank, hWB_rank]; omega
  have hMandN :=
    mul_inv_add_mul_eq_zero hA_rank hBWB_rank (by simpa only [augmentedLeadingBlock_def] using hAW)
  rw [← augmentedLeadingBlock_def] at hMandN
  have hcancelB : (A * (augmentedLeadingBlock A B W)⁻¹ * Bᵀ * W) * B = 0 := by
    simpa only [Matrix.mul_assoc] using hMandN
  have hZW : A * (augmentedLeadingBlock A B W)⁻¹ * Bᵀ * W = 0 := by
    ext i k
    obtain ⟨x, hx⟩ := hB.surjective_mulVec (Pi.single k 1)
    have hvec : (A * (augmentedLeadingBlock A B W)⁻¹ * Bᵀ * W) *ᵥ (Pi.single k 1) = 0 := by
      rw [← hx, mulVec_mulVec, hcancelB, zero_mulVec]
    simpa only [mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Pi.zero_apply, Matrix.zero_apply] using
      congrFun hvec i
  obtain ⟨u, hu⟩ := hW
  have hW_mul : W * (↑u⁻¹ : Matrix m m ℝ) = 1 := by rw [← hu, Units.mul_inv]
  calc A * (augmentedLeadingBlock A B W)⁻¹ * Bᵀ
        = (A * (augmentedLeadingBlock A B W)⁻¹ * Bᵀ) * (W * (↑u⁻¹ : Matrix m m ℝ)) := by
          rw [hW_mul, Matrix.mul_one]
    _ = (A * (augmentedLeadingBlock A B W)⁻¹ * Bᵀ * W) * (↑u⁻¹ : Matrix m m ℝ) := by
          simp only [Matrix.mul_assoc]
    _ = 0 := by rw [hZW, Matrix.zero_mul]

/-- **Maximally rank-deficient Schur identity**: when `A` is symmetric, `B` has full row rank,
`ker(A) ∩ ker(B) = {0}`, `nullity(A) = m`, and `W` is invertible,
`B * (augmentedLeadingBlock A B W)⁻¹ * Bᵀ = W⁻¹`. -/
theorem mul_inv_augmentedLeadingBlock_mul_transpose {n m : Type*}
    [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    {A : Matrix n n ℝ} {B : Matrix m n ℝ} {W : Matrix m m ℝ}
    (hA : A.IsSymm) (hB : B.HasFullRowRank)
    (hker : Disjoint (LinearMap.ker A.mulVecLin) (LinearMap.ker B.mulVecLin))
    (hnull : Module.finrank ℝ (LinearMap.ker A.mulVecLin) = Fintype.card m)
    (hW : IsUnit W) : B * (augmentedLeadingBlock A B W)⁻¹ * Bᵀ = W⁻¹ := by
  have hAW := isUnit_augmentedLeadingBlock_of_finrank_ker_eq hA hB hker hnull hW
  have hzero := mul_inv_augmentedLeadingBlock_mul_transpose_eq_zero hA hB hker hnull hW
  have hAW_mul : augmentedLeadingBlock A B W * (augmentedLeadingBlock A B W)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((augmentedLeadingBlock A B W).isUnit_iff_isUnit_det.mp hAW)
  have hBT : Bᵀ = Bᵀ * (W * (B * (augmentedLeadingBlock A B W)⁻¹ * Bᵀ)) := by
    calc Bᵀ = (augmentedLeadingBlock A B W * (augmentedLeadingBlock A B W)⁻¹) * Bᵀ := by
          rw [hAW_mul, Matrix.one_mul]
      _ = (A + Bᵀ * W * B) * ((augmentedLeadingBlock A B W)⁻¹ * Bᵀ) := by
          rw [augmentedLeadingBlock_def, Matrix.mul_assoc]
      _ = (A * (augmentedLeadingBlock A B W)⁻¹ * Bᵀ) +
          Bᵀ * (W * (B * (augmentedLeadingBlock A B W)⁻¹ * Bᵀ)) := by
          rw [Matrix.add_mul]; simp only [Matrix.mul_assoc]
      _ = Bᵀ * (W * (B * (augmentedLeadingBlock A B W)⁻¹ * Bᵀ)) := by rw [hzero, zero_add]
  have hW_schur : W * (B * (augmentedLeadingBlock A B W)⁻¹ * Bᵀ) = 1 := by
    ext i j
    have hcol :
        Bᵀ *ᵥ (fun k ↦ (W * (B * (augmentedLeadingBlock A B W)⁻¹ * Bᵀ)) k j) =
          Bᵀ *ᵥ (fun k ↦ (1 : Matrix m m ℝ) k j) := by
      ext l
      calc (Bᵀ *ᵥ fun k ↦ (W * (B * (augmentedLeadingBlock A B W)⁻¹ * Bᵀ)) k j) l
            = (Bᵀ * (W * (B * (augmentedLeadingBlock A B W)⁻¹ * Bᵀ))) l j := rfl
        _ = Bᵀ l j := (congrFun (congrFun hBT l) j).symm
        _ = (Bᵀ * (1 : Matrix m m ℝ)) l j := by rw [Matrix.mul_one]
        _ = (Bᵀ *ᵥ fun k ↦ (1 : Matrix m m ℝ) k j) l := rfl
    exact congrFun (hB.transpose_mulVec_injective hcol) i
  exact (Matrix.inv_eq_right_inv hW_schur).symm

end LemmaMRDSchur

/-! ### 6. Non-Vacuity Witnesses -/

section Witnesses

/-- Concrete `Fin 2` / `Fin 1` non-vacuity witness satisfying all hypotheses and conclusions of the
maximally rank-deficient saddle-point background theory. -/
theorem exists_background_mrd_witness :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (B : Matrix (Fin 1) (Fin 2) ℝ)
      (W : Matrix (Fin 1) (Fin 1) ℝ),
      A.PosSemidef ∧ B.HasFullRowRank ∧
        Disjoint (LinearMap.ker A.mulVecLin) (LinearMap.ker B.mulVecLin) ∧
        Module.finrank ℝ (LinearMap.ker A.mulVecLin) = Fintype.card (Fin 1) ∧
        W.PosDef ∧ IsUnit (saddleMatrix A B) ∧ (augmentedLeadingBlock A B W).PosDef ∧
        B * (augmentedLeadingBlock A B W)⁻¹ * Bᵀ = W⁻¹ ∧
        A * (augmentedLeadingBlock A B W)⁻¹ * Bᵀ = 0 := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal fun i ↦ if i = 0 then (1 : ℝ) else 0
  let B : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j = 1 then (1 : ℝ) else 0
  let W : Matrix (Fin 1) (Fin 1) ℝ := Matrix.diagonal fun _ ↦ (2 : ℝ)
  have hA : A.PosSemidef := PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hB : B.HasFullRowRank := by
    rw [hasFullRowRank_def]; intro y
    refine ⟨fun j ↦ if j = 1 then y 0 else 0, ?_⟩
    ext i; obtain rfl := Fin.eq_zero i
    change (B *ᵥ fun j ↦ if j = 1 then y 0 else 0) 0 = y 0; simp [B, mulVec, dotProduct]
  have hker : Disjoint (LinearMap.ker A.mulVecLin) (LinearMap.ker B.mulVecLin) := by
    rw [Submodule.disjoint_def]; intro x hxA hxB
    have hAx0 : (A *ᵥ x) 0 = 0 := congrFun (show A *ᵥ x = 0 from hxA) 0
    have hBx0 : (B *ᵥ x) 0 = 0 := congrFun (show B *ᵥ x = 0 from hxB) 0
    simp only [A, mulVec_diagonal, ↓reduceIte, one_mul] at hAx0
    simp only [B, mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply, Fin.isValue,
      zero_ne_one, ↓reduceIte, zero_mul, one_mul, zero_add] at hBx0
    ext i; fin_cases i <;> simp [hAx0, hBx0]
  have hnull : Module.finrank ℝ (LinearMap.ker A.mulVecLin) = Fintype.card (Fin 1) := by
    let e : LinearMap.ker A.mulVecLin ≃ₗ[ℝ] ℝ :=
      { toFun := fun x ↦ x.1 1, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
        invFun := fun c ↦ ⟨fun j ↦ if j = 1 then c else 0, by
          change A *ᵥ (fun j ↦ if j = 1 then c else 0) = 0
          ext i; fin_cases i <;> simp [A, mulVec_diagonal]⟩
        left_inv := fun x ↦ Subtype.ext <| by
          have hAx0 : (A *ᵥ x.1) 0 = 0 := congrFun (show A *ᵥ x.1 = 0 from x.2) 0
          simp only [A, mulVec_diagonal, ↓reduceIte, one_mul] at hAx0
          ext i; fin_cases i <;> simp [hAx0]
        right_inv := fun c ↦ by simp }
    rw [e.finrank_eq, Module.finrank_self, Fintype.card_fin]
  have hW : W.PosDef := PosDef.diagonal fun _ ↦ by norm_num
  exact ⟨A, B, W, hA, hB, hker, hnull, hW,
    (isUnit_saddleMatrix_iff_disjoint_ker hA hB).mpr hker,
    posDef_augmentedLeadingBlock_of_posDef hA hW hker,
    mul_inv_augmentedLeadingBlock_mul_transpose hA.isHermitian.isSymm hB hker hnull hW.isUnit,
    mul_inv_augmentedLeadingBlock_mul_transpose_eq_zero
      hA.isHermitian.isSymm hB hker hnull hW.isUnit⟩

end Witnesses

end Papers.arxiv_2206_13624
