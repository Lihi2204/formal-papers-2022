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

public import Papers.arxiv_2206_13624.Background

/-!
# Schur Complement Approximations and Structured Saddle-Point Formulations

Formalization of Section 3.3 and Section 4 problem formulations of Bradley–Greif under standard
Lean axioms:

1. **WkI Schur complement approximation**: `wkiSchurApprox W_k c = W_k + c • 1`, with `_def`,
   `_apply`, symmetry (`isSymm_wkiSchurApprox`), and positive definiteness for positive-semidefinite
   `W_k` and `0 < β` (`posDef_wkiSchurApprox`).
2. **Orthogonal row-space projector and BFBT Schur complement approximation**:
   `orthProjRowSpace B = Bᵀ * (B * Bᵀ)⁻¹ * B` and
   `bfbtSchurApprox A B W_k = W_k + (B * Bᵀ)⁻¹ * B * A * Bᵀ * (B * Bᵀ)⁻¹`, including symmetry,
   idempotence, kernel equality `ker(P_B) = ker(B)`, projector simplification
   `(B * Bᵀ)⁻¹ * B * A * P_B * Bᵀ * (B * Bᵀ)⁻¹ = (B * Bᵀ)⁻¹ * B * A * Bᵀ * (B * Bᵀ)⁻¹`, and
   positive definiteness of `bfbtSchurApprox A B W_k` whenever `A` and `W_k` are positive
   semidefinite, `B` has full row rank, and `augmentedLeadingBlock A B W_k` is positive definite.
3. **Structured saddle-point constructions**:
   - Diagonal weight matrices (`binaryWeightMatrix`), rank characterization
     (`rank_binaryWeightMatrix`), rank-one row outer-product expansion
     `Bᵀ * binaryWeightMatrix w * B = ∑ i, w i • vecMulVec (B i) (B i)`, and binary-weight
     filtered outer-product sums (`transpose_mul_binaryWeight_mul_eq_sum_filter`,
     `rank_binaryWeightMatrix_eq_card_filter`,
     `augmentedLeadingBlock_binaryWeightMatrix_eq_add_sum`).
   - Quadratic programming interior-point saddle-point systems (`qpIpmSaddleMatrix`), symmetry
     for diagonal scaling matrices `X, Z` (`isSymm_qpIpmSaddleMatrix`), positive
     semidefiniteness/definiteness of `H + X⁻¹ * Z` (`posSemidef_qpLeadingBlock`,
     `posDef_qpLeadingBlock`), and invertibility (`isUnit_qpIpmSaddleMatrix`).
   - Geophysical inverse problem 3×3 Gauss–Newton saddle-point matrix (`geophysGaussNewtonMatrix`)
     with rectangular observation operator `Q : Matrix n_q n_u R` and regularization operator
     `W : Matrix n_w n_m R`, symmetry, 2×2 `saddleMatrix` equivalence, positive semidefiniteness
     of the leading block (`posSemidef_geophysLeadingBlock`), and 2×2 block formula for its
     unit-weight augmented leading block.
4. **Non-maximal nullity witness**: concrete `Fin 3` / `Fin 2` / `Fin 1` realization with
   `0 < k = 1 < m = 2 < n = 3`.

## Main declarations

- WkI Schur approximation: `wkiSchurApprox`, `wkiSchurApprox_def`, `wkiSchurApprox_apply`,
  `isSymm_wkiSchurApprox`, `posDef_wkiSchurApprox`.
- Row-space projector & BFBT approximation: `orthProjRowSpace`, `orthProjRowSpace_def`,
  `isSymm_orthProjRowSpace`, `isIdempotentElem_orthProjRowSpace`, `ker_orthProjRowSpace_eq_ker`,
  `bfbt_proj_simplification`, `bfbtSchurApprox`, `bfbtSchurApprox_def`,
  `isSymm_bfbtSchurApprox`, `posDef_bfbtSchurApprox`.
- Section 4.1 weight selection: `binaryWeightMatrix`, `binaryWeightMatrix_def`,
  `binaryWeightMatrix_apply`, `isSymm_binaryWeightMatrix`, `posSemidef_binaryWeightMatrix`,
  `transpose_mul_binaryWeight_mul_eq_sum`, `rank_binaryWeightMatrix`,
  `transpose_mul_binaryWeight_mul_eq_sum_filter`, `rank_binaryWeightMatrix_eq_card_filter`,
  `augmentedLeadingBlock_binaryWeightMatrix_eq_add_sum`.
- Section 4.2 QP/LP IPM systems: `qpIpmSaddleMatrix`, `qpIpmSaddleMatrix_def`,
  `isSymm_qpIpmSaddleMatrix`, `posSemidef_qpLeadingBlock`, `posDef_qpLeadingBlock`,
  `isUnit_qpIpmSaddleMatrix`.
- Section 4.3 geophysical inverse problem: `geophysGaussNewtonMatrix`,
  `geophysGaussNewtonMatrix_def`, `isSymm_geophysGaussNewtonMatrix`,
  `geophysGaussNewtonMatrix_eq_saddleMatrix`, `geophysAugmentedLeadingBlock_eq_fromBlocks`,
  `posSemidef_geophysLeadingBlock`.
- Witness: `exists_partialAug_nonmaximal_witness`.

## Source correspondence

Corresponds to `bg22.tex` (Section 3.3 and Section 4):
- Section 3.3, `\eqref{eq:sk_wki}`: `wkiSchurApprox`, `isSymm_wkiSchurApprox`,
  `posDef_wkiSchurApprox`.
- Section 3.3, `\eqref{eq:sk_bfbt}`: `orthProjRowSpace`, `isIdempotentElem_orthProjRowSpace`,
  `ker_orthProjRowSpace_eq_ker`, `bfbt_proj_simplification`, `bfbtSchurApprox`,
  `isSymm_bfbtSchurApprox`, `posDef_bfbtSchurApprox`.
- Section 4.1: `binaryWeightMatrix`, `posSemidef_binaryWeightMatrix`,
  `transpose_mul_binaryWeight_mul_eq_sum`, `rank_binaryWeightMatrix`,
  `transpose_mul_binaryWeight_mul_eq_sum_filter`, `rank_binaryWeightMatrix_eq_card_filter`,
  `augmentedLeadingBlock_binaryWeightMatrix_eq_add_sum`.
- Section 4.2, `\eqref{eq:QP}`: `qpIpmSaddleMatrix`, `isSymm_qpIpmSaddleMatrix`,
  `posSemidef_qpLeadingBlock`, `posDef_qpLeadingBlock`, `isUnit_qpIpmSaddleMatrix`.
- Section 4.3: `geophysGaussNewtonMatrix`, `isSymm_geophysGaussNewtonMatrix`,
  `geophysGaussNewtonMatrix_eq_saddleMatrix`, `geophysAugmentedLeadingBlock_eq_fromBlocks`,
  `posSemidef_geophysLeadingBlock`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2206_13624

open Matrix
open scoped MatrixOrder

/-! ### Private Helpers -/

private lemma gram_mul_inv_eq_one {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    {B : Matrix m n ℝ} (hB : B.HasFullRowRank) :
    (B * Bᵀ) * (B * Bᵀ)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ ((B * Bᵀ).isUnit_iff_isUnit_det.mp hB.posDef_mul_transpose.isUnit)

private lemma inv_mul_gram_eq_one {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    {B : Matrix m n ℝ} (hB : B.HasFullRowRank) :
    (B * Bᵀ)⁻¹ * (B * Bᵀ) = 1 :=
  Matrix.nonsing_inv_mul _ ((B * Bᵀ).isUnit_iff_isUnit_det.mp hB.posDef_mul_transpose.isUnit)

private lemma nonsing_inv_apply_eq_zero_of_isDiag {n R : Type*} [Fintype n] [DecidableEq n]
    [CommRing R] {X : Matrix n n R} (hX : ∀ i j, i ≠ j → X i j = 0) {i j : n} (hij : i ≠ j) :
    X⁻¹ i j = 0 := by
  have hadj : X.adjugate i j = 0 := by
    rw [Matrix.adjugate_apply]
    refine Matrix.det_eq_zero_of_column_eq_zero j fun k ↦ ?_
    by_cases hkj : k = j
    · subst hkj
      simp only [Matrix.updateRow_self, Pi.single_eq_of_ne hij.symm]
    · simp only [Matrix.updateRow_ne hkj, hX k j hkj]
  rw [Matrix.inv_def, Matrix.smul_apply, hadj, smul_zero]

private lemma eq_diagonal_of_isDiag {n R : Type*} [DecidableEq n] [Zero R]
    {M : Matrix n n R} (hM : ∀ i j, i ≠ j → M i j = 0) :
    M = Matrix.diagonal fun i ↦ M i i := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp
  · simp [Matrix.diagonal_apply_ne _ hij, hM i j hij]

private lemma inv_mul_diagonal_of_pos {n : Type*} [Fintype n] [DecidableEq n]
    {X Z : Matrix n n ℝ} (hX : ∀ i j, i ≠ j → X i j = 0)
    (hZ : ∀ i j, i ≠ j → Z i j = 0) (hX_pos : ∀ i, 0 < X i i) :
    X⁻¹ * Z = Matrix.diagonal fun i ↦ (X i i)⁻¹ * Z i i := by
  have hX_eq : X = Matrix.diagonal fun i ↦ X i i := eq_diagonal_of_isDiag hX
  have hZ_eq : Z = Matrix.diagonal fun i ↦ Z i i := eq_diagonal_of_isDiag hZ
  have hX_inv : X⁻¹ = Matrix.diagonal fun i ↦ (X i i)⁻¹ := by
    have hmul : (Matrix.diagonal fun i ↦ (X i i)⁻¹) * X = 1 := by
      rw [hX_eq, Matrix.diagonal_mul_diagonal]
      ext i j
      by_cases hij : i = j
      · subst hij; simp [(hX_pos i).ne']
      · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
    exact Matrix.inv_eq_left_inv hmul
  rw [hX_inv]
  conv_lhs => rhs; rw [hZ_eq]
  rw [Matrix.diagonal_mul_diagonal]

private lemma posSemidef_transpose_mul_self {m n : Type*} [Fintype m] (A : Matrix m n ℝ) :
    (Aᵀ * A).PosSemidef := by
  refine ⟨?_, fun x ↦ ?_⟩
  · rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_mul,
      transpose_transpose]
  · simp only [star_trivial, Finsupp.sum]
    calc ∑ i ∈ x.support, ∑ j ∈ x.support, x i * (Aᵀ * A) i j * x j
        = ∑ i ∈ x.support, ∑ j ∈ x.support, ∑ k : m, (x i * A k i) * (x j * A k j) := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          simp only [Matrix.mul_apply, transpose_apply, Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ ↦ by ring
      _ = ∑ i ∈ x.support, ∑ k : m, ∑ j ∈ x.support, (x i * A k i) * (x j * A k j) :=
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
      _ = ∑ k : m, ∑ i ∈ x.support, ∑ j ∈ x.support, (x i * A k i) * (x j * A k j) :=
          Finset.sum_comm
      _ = ∑ k : m, (∑ i ∈ x.support, x i * A k i) * (∑ j ∈ x.support, x j * A k j) := by
          refine Finset.sum_congr rfl fun k _ ↦ (Finset.sum_mul_sum _ _ _ _).symm
      _ ≥ 0 := Finset.sum_nonneg fun k _ ↦ mul_self_nonneg _

private lemma posSemidef_fromBlocks_diag {n m : Type*}
    {A : Matrix n n ℝ} {D : Matrix m m ℝ} (hA : A.PosSemidef) (hD : D.PosSemidef) :
    (Matrix.fromBlocks A 0 0 D).PosSemidef := by
  classical
  refine ⟨?_, fun x ↦ ?_⟩
  · have hAT : Aᵀ = A := by simpa [conjTranspose_eq_transpose_of_trivial] using hA.isHermitian.eq
    have hDT : Dᵀ = D := by simpa [conjTranspose_eq_transpose_of_trivial] using hD.isHermitian.eq
    simp only [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial,
      Matrix.fromBlocks_transpose, transpose_zero, hAT, hDT]
  · let x₁ : n →₀ ℝ := x.comapDomain Sum.inl Sum.inl_injective.injOn
    let x₂ : m →₀ ℝ := x.comapDomain Sum.inr Sum.inr_injective.injOn
    let y₁ : n ⊕ m →₀ ℝ := Finsupp.mapDomain Sum.inl x₁
    let y₂ : n ⊕ m →₀ ℝ := Finsupp.mapDomain Sum.inr x₂
    have hx : x = y₁ + y₂ := by
      ext (i | j)
      · have h1 : y₁ (Sum.inl i) = x₁ i :=
          Finsupp.mapDomain_apply' Set.univ x₁ (Set.subset_univ _)
            Sum.inl_injective.injOn trivial
        have h2 : y₂ (Sum.inl i) = 0 :=
          Finsupp.mapDomain_of_notMem_range x₂ (Sum.inl i) (by simp)
        simp [h1, h2, x₁, Finsupp.comapDomain_apply]
      · have h1 : y₁ (Sum.inr j) = 0 :=
          Finsupp.mapDomain_of_notMem_range x₁ (Sum.inr j) (by simp)
        have h2 : y₂ (Sum.inr j) = x₂ j :=
          Finsupp.mapDomain_apply' Set.univ x₂ (Set.subset_univ _)
            Sum.inr_injective.injOn trivial
        simp [h1, h2, x₂, Finsupp.comapDomain_apply]
    let M := Matrix.fromBlocks A (0 : Matrix n m ℝ) (0 : Matrix m n ℝ) D
    have hquad : (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * M i j * xj) =
        (x₁.sum fun i xi ↦ x₁.sum fun j xj ↦ star xi * A i j * xj) +
          (x₂.sum fun i xi ↦ x₂.sum fun j xj ↦ star xi * D i j * xj) := by
      rw [hx]
      have h_inner_add : ∀ a : n ⊕ m, ∀ b : ℝ,
          ((y₁ + y₂).sum fun j xj ↦ star b * M a j * xj) =
            (y₁.sum fun j xj ↦ star b * M a j * xj) +
              (y₂.sum fun j xj ↦ star b * M a j * xj) := fun a b ↦
        Finsupp.sum_add_index (fun _ _ ↦ by simp) (fun _ _ _ _ ↦ by simp [mul_add])
      have h_outer_add :
          ((y₁ + y₂).sum fun i xi ↦ (y₁ + y₂).sum fun j xj ↦ star xi * M i j * xj) =
            (y₁.sum fun i xi ↦ (y₁ + y₂).sum fun j xj ↦ star xi * M i j * xj) +
              (y₂.sum fun i xi ↦ (y₁ + y₂).sum fun j xj ↦ star xi * M i j * xj) :=
        Finsupp.sum_add_index (fun _ _ ↦ by simp) (fun _ _ _ _ ↦ by
          simp [add_mul, Finsupp.sum_add])
      rw [h_outer_add]
      simp_rw [h_inner_add, Finsupp.sum_add]
      have h_map₁ : ∀ (f : n ⊕ m → ℝ → ℝ), (∀ a, f a 0 = 0) →
          (∀ a b₁ b₂, f a (b₁ + b₂) = f a b₁ + f a b₂) →
          y₁.sum f = x₁.sum fun i xi ↦ f (Sum.inl i) xi := fun f h₀ hₐ ↦
        Finsupp.sum_mapDomain_index h₀ hₐ
      have h_map₂ : ∀ (f : n ⊕ m → ℝ → ℝ), (∀ a, f a 0 = 0) →
          (∀ a b₁ b₂, f a (b₁ + b₂) = f a b₁ + f a b₂) →
          y₂.sum f = x₂.sum fun j xj ↦ f (Sum.inr j) xj := fun f h₀ hₐ ↦
        Finsupp.sum_mapDomain_index h₀ hₐ
      have h11 : (y₁.sum fun i xi ↦ y₁.sum fun j xj ↦ star xi * M i j * xj) =
          x₁.sum fun i xi ↦ x₁.sum fun j xj ↦ star xi * A i j * xj := by
        rw [h_map₁ _ (fun _ ↦ by simp) (fun _ _ _ ↦ by simp [add_mul, Finsupp.sum_add])]
        refine Finsupp.sum_congr fun i _ ↦ ?_
        rw [h_map₁ _ (fun _ ↦ by simp) (fun _ _ _ ↦ by simp [mul_add])]
        rfl
      have h12 : (y₁.sum fun i xi ↦ y₂.sum fun j xj ↦ star xi * M i j * xj) = 0 := by
        rw [h_map₁ _ (fun _ ↦ by simp) (fun _ _ _ ↦ by simp [add_mul, Finsupp.sum_add]),
          Finsupp.sum]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        rw [h_map₂ _ (fun _ ↦ by simp) (fun _ _ _ ↦ by simp [mul_add])]
        simp [M]
      have h21 : (y₂.sum fun i xi ↦ y₁.sum fun j xj ↦ star xi * M i j * xj) = 0 := by
        rw [h_map₂ _ (fun _ ↦ by simp) (fun _ _ _ ↦ by simp [add_mul, Finsupp.sum_add]),
          Finsupp.sum]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        rw [h_map₁ _ (fun _ ↦ by simp) (fun _ _ _ ↦ by simp [mul_add])]
        simp [M]
      have h22 : (y₂.sum fun i xi ↦ y₂.sum fun j xj ↦ star xi * M i j * xj) =
          x₂.sum fun i xi ↦ x₂.sum fun j xj ↦ star xi * D i j * xj := by
        rw [h_map₂ _ (fun _ ↦ by simp) (fun _ _ _ ↦ by simp [add_mul, Finsupp.sum_add])]
        refine Finsupp.sum_congr fun i _ ↦ ?_
        rw [h_map₂ _ (fun _ ↦ by simp) (fun _ _ _ ↦ by simp [mul_add])]
        rfl
      rw [h11, h12, h21, h22, add_zero, zero_add]
    rw [hquad]
    exact add_nonneg (hA.2 x₁) (hD.2 x₂)

/-! ### 1. Schur Complement Approximations (Section 3.3) -/

section SchurApproximations

/-- **WkI Schur complement approximation**: `W_k + c • 1`, adding a scalar multiple of the
identity to the weight matrix `W_k` to ensure nonsingularity when `A` has non-maximal nullity. -/
def wkiSchurApprox {m R β : Type*} [DecidableEq m] [AddCommMonoid R] [One R] [SMul β R]
    (W_k : Matrix m m R) (c : β) : Matrix m m R :=
  W_k + c • 1

/-- Definitional unfolding of `wkiSchurApprox`. -/
theorem wkiSchurApprox_def {m R β : Type*} [DecidableEq m] [AddCommMonoid R] [One R] [SMul β R]
    (W_k : Matrix m m R) (c : β) :
    wkiSchurApprox W_k c = W_k + c • 1 := by rfl

@[simp, grind =]
theorem wkiSchurApprox_apply {m R β : Type*} [DecidableEq m] [AddCommMonoid R] [One R] [SMul β R]
    (W_k : Matrix m m R) (c : β) (i j : m) :
    wkiSchurApprox W_k c i j = W_k i j + c • (1 : Matrix m m R) i j := by rfl

/-- Symmetry of `wkiSchurApprox W_k c` when `W_k` is symmetric. -/
theorem isSymm_wkiSchurApprox {m R β : Type*} [DecidableEq m] [AddCommMonoid R] [One R] [SMul β R]
    {W_k : Matrix m m R} (hW : W_k.IsSymm) (c : β) :
    (wkiSchurApprox W_k c).IsSymm := by
  rw [Matrix.IsSymm, wkiSchurApprox_def, transpose_add, transpose_smul, transpose_one, hW.eq]

/-- Over `ℝ`, if `W_k` is positive semidefinite and `0 < β`, then `wkiSchurApprox W_k β` is
positive definite. -/
theorem posDef_wkiSchurApprox {m : Type*} [DecidableEq m]
    {W_k : Matrix m m ℝ} (hW : W_k.PosSemidef) {β : ℝ} (hβ : 0 < β) :
    (wkiSchurApprox W_k β).PosDef := by
  rw [wkiSchurApprox_def, add_comm]
  exact (PosDef.one.smul hβ).add_posSemidef hW

/-- Orthogonal projector `P_B = Bᵀ * (B * Bᵀ)⁻¹ * B` onto the row space `range(Bᵀ)`. -/
noncomputable def orthProjRowSpace {m n R : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    [CommRing R] (B : Matrix m n R) : Matrix n n R :=
  Bᵀ * (B * Bᵀ)⁻¹ * B

/-- Definitional unfolding of `orthProjRowSpace`. -/
theorem orthProjRowSpace_def {m n R : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    [CommRing R] (B : Matrix m n R) :
    orthProjRowSpace B = Bᵀ * (B * Bᵀ)⁻¹ * B := by rfl

/-- `orthProjRowSpace B` is symmetric over any commutative ring. -/
theorem isSymm_orthProjRowSpace {m n R : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    [CommRing R] (B : Matrix m n R) :
    (orthProjRowSpace B).IsSymm := by
  rw [Matrix.IsSymm, orthProjRowSpace_def, transpose_mul, transpose_mul,
    transpose_nonsing_inv, transpose_mul, transpose_transpose, Matrix.mul_assoc]

/-- Over `ℝ`, if `B` has full row rank then `orthProjRowSpace B` is idempotent. -/
theorem isIdempotentElem_orthProjRowSpace {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    {B : Matrix m n ℝ} (hB : B.HasFullRowRank) :
    IsIdempotentElem (orthProjRowSpace B) := by
  rw [IsIdempotentElem, orthProjRowSpace_def]
  calc (Bᵀ * (B * Bᵀ)⁻¹ * B) * (Bᵀ * (B * Bᵀ)⁻¹ * B)
      = Bᵀ * ((B * Bᵀ)⁻¹ * (B * Bᵀ)) * (B * Bᵀ)⁻¹ * B := by simp only [Matrix.mul_assoc]
    _ = Bᵀ * (B * Bᵀ)⁻¹ * B := by rw [inv_mul_gram_eq_one hB, Matrix.mul_one]

/-- Over `ℝ`, if `B` has full row rank then `ker(P_B) = ker(B)`. -/
theorem ker_orthProjRowSpace_eq_ker {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    {B : Matrix m n ℝ} (hB : B.HasFullRowRank) :
    LinearMap.ker (orthProjRowSpace B).mulVecLin = LinearMap.ker B.mulVecLin := by
  ext x
  simp only [LinearMap.mem_ker, mulVecLin_apply, orthProjRowSpace_def]
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · have hBx : B *ᵥ ((Bᵀ * (B * Bᵀ)⁻¹ * B) *ᵥ x) = 0 := by rw [hx, mulVec_zero]
    have hmul : B * (Bᵀ * (B * Bᵀ)⁻¹ * B) = B := by
      calc B * (Bᵀ * (B * Bᵀ)⁻¹ * B)
          = ((B * Bᵀ) * (B * Bᵀ)⁻¹) * B := by simp only [Matrix.mul_assoc]
        _ = B := by rw [gram_mul_inv_eq_one hB, Matrix.one_mul]
    rwa [mulVec_mulVec, hmul] at hBx
  · rw [← mulVec_mulVec, ← mulVec_mulVec, hx, mulVec_zero, mulVec_zero]

/-- **BFBT projector simplification**: when `B` has full row rank over `ℝ`, replacing `I - V A`
by `P_B = orthProjRowSpace B` collapses `(B * Bᵀ)⁻¹ * B * A * P_B * Bᵀ * (B * Bᵀ)⁻¹` to
`(B * Bᵀ)⁻¹ * B * A * Bᵀ * (B * Bᵀ)⁻¹`. -/
theorem bfbt_proj_simplification {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    (A : Matrix n n ℝ) {B : Matrix m n ℝ} (hB : B.HasFullRowRank) :
    (B * Bᵀ)⁻¹ * B * A * orthProjRowSpace B * Bᵀ * (B * Bᵀ)⁻¹ =
      (B * Bᵀ)⁻¹ * B * A * Bᵀ * (B * Bᵀ)⁻¹ := by
  have hPB : orthProjRowSpace B * Bᵀ = Bᵀ := by
    calc orthProjRowSpace B * Bᵀ
        = Bᵀ * ((B * Bᵀ)⁻¹ * (B * Bᵀ)) := by
          rw [orthProjRowSpace_def]; simp only [Matrix.mul_assoc]
      _ = Bᵀ := by rw [inv_mul_gram_eq_one hB, Matrix.mul_one]
  calc (B * Bᵀ)⁻¹ * B * A * orthProjRowSpace B * Bᵀ * (B * Bᵀ)⁻¹
      = (B * Bᵀ)⁻¹ * B * A * (orthProjRowSpace B * Bᵀ) * (B * Bᵀ)⁻¹ := by
        simp only [Matrix.mul_assoc]
    _ = (B * Bᵀ)⁻¹ * B * A * Bᵀ * (B * Bᵀ)⁻¹ := by rw [hPB]

/-- **BFBT Schur complement approximation**:
`W_k + (B * Bᵀ)⁻¹ * B * A * Bᵀ * (B * Bᵀ)⁻¹`. -/
noncomputable def bfbtSchurApprox {m n R : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    [CommRing R] (A : Matrix n n R) (B : Matrix m n R) (W_k : Matrix m m R) : Matrix m m R :=
  W_k + (B * Bᵀ)⁻¹ * B * A * Bᵀ * (B * Bᵀ)⁻¹

/-- Definitional unfolding of `bfbtSchurApprox`. -/
theorem bfbtSchurApprox_def {m n R : Type*} [Fintype m] [Fintype n] [DecidableEq m] [CommRing R]
    (A : Matrix n n R) (B : Matrix m n R) (W_k : Matrix m m R) :
    bfbtSchurApprox A B W_k = W_k + (B * Bᵀ)⁻¹ * B * A * Bᵀ * (B * Bᵀ)⁻¹ := by rfl

/-- Symmetry of `bfbtSchurApprox A B W_k` when `A` and `W_k` are symmetric. -/
theorem isSymm_bfbtSchurApprox {m n R : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    [CommRing R] {A : Matrix n n R} {W_k : Matrix m m R} (hA : A.IsSymm) (hW : W_k.IsSymm)
    (B : Matrix m n R) :
    (bfbtSchurApprox A B W_k).IsSymm := by
  have hG : ((B * Bᵀ)⁻¹)ᵀ = (B * Bᵀ)⁻¹ := by
    rw [transpose_nonsing_inv, transpose_mul, transpose_transpose]
  rw [Matrix.IsSymm, bfbtSchurApprox_def, transpose_add, hW.eq, transpose_mul, transpose_mul,
    transpose_mul, transpose_mul, transpose_transpose, hG, hA.eq, Matrix.mul_assoc,
    Matrix.mul_assoc, Matrix.mul_assoc]

/-- Over `ℝ`, if `A` and `W_k` are positive semidefinite, `B` has full row rank, and the
augmented leading block `A + Bᵀ * W_k * B` is positive definite, then `bfbtSchurApprox A B W_k`
is positive definite. -/
theorem posDef_bfbtSchurApprox {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    {A : Matrix n n ℝ} {B : Matrix m n ℝ} {W_k : Matrix m m ℝ}
    (hA : A.PosSemidef) (hW : W_k.PosSemidef)
    (hAW : (augmentedLeadingBlock A B W_k).PosDef) (hB : B.HasFullRowRank) :
    (bfbtSchurApprox A B W_k).PosDef := by
  let M : Matrix m n ℝ := (B * Bᵀ)⁻¹ * B
  have hG_symm : ((B * Bᵀ)⁻¹)ᵀ = (B * Bᵀ)⁻¹ := by
    rw [transpose_nonsing_inv, transpose_mul, transpose_transpose]
  have hMT : Mᵀ = Bᵀ * (B * Bᵀ)⁻¹ := by
    rw [transpose_mul, hG_symm]
  have hMAM : (B * Bᵀ)⁻¹ * B * A * Bᵀ * (B * Bᵀ)⁻¹ = M * A * Mᵀ := by
    rw [hMT]; simp only [M, Matrix.mul_assoc]
  have hMAM_psd : (M * A * Mᵀ).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hA.mul_mul_conjTranspose_same M
  have hPSD : (bfbtSchurApprox A B W_k).PosSemidef := by
    rw [bfbtSchurApprox_def, hMAM]; exact hW.add hMAM_psd
  refine posDef_iff_dotProduct_mulVec.mpr ⟨hPSD.isHermitian, fun y hy ↦ ?_⟩
  have hquad : star y ⬝ᵥ bfbtSchurApprox A B W_k *ᵥ y =
      y ⬝ᵥ (W_k *ᵥ y) + (Mᵀ *ᵥ y) ⬝ᵥ (A *ᵥ (Mᵀ *ᵥ y)) := by
    simp only [star_trivial]
    rw [bfbtSchurApprox_def, hMAM, add_mulVec, dotProduct_add]
    congr 1
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, mulVec_transpose]
  have h1 : 0 ≤ y ⬝ᵥ (W_k *ᵥ y) := by
    simpa only [star_trivial] using hW.dotProduct_mulVec_nonneg y
  have h2 : 0 ≤ (Mᵀ *ᵥ y) ⬝ᵥ (A *ᵥ (Mᵀ *ᵥ y)) := by
    simpa only [star_trivial] using hA.dotProduct_mulVec_nonneg (Mᵀ *ᵥ y)
  rw [hquad]
  refine lt_of_le_of_ne (add_nonneg h1 h2) fun heq ↦ hy ?_
  have hWy : W_k *ᵥ y = 0 := by
    have hyWy : y ⬝ᵥ (W_k *ᵥ y) = 0 := by linarith
    exact hW.dotProduct_mulVec_zero_iff.mp (by simpa only [star_trivial] using hyWy)
  have hAMTy : A *ᵥ (Mᵀ *ᵥ y) = 0 := by
    have hyAy : (Mᵀ *ᵥ y) ⬝ᵥ (A *ᵥ (Mᵀ *ᵥ y)) = 0 := by linarith
    exact hA.dotProduct_mulVec_zero_iff.mp (by simpa only [star_trivial] using hyAy)
  let x : n → ℝ := Mᵀ *ᵥ y
  have hBx : B *ᵥ x = y := by
    dsimp only [x]
    rw [hMT, mulVec_mulVec, ← Matrix.mul_assoc, gram_mul_inv_eq_one hB, one_mulVec]
  by_cases hx : x = 0
  · rw [← hBx, hx, mulVec_zero]
  · exfalso
    have hpos : 0 < x ⬝ᵥ augmentedLeadingBlock A B W_k *ᵥ x := by
      simpa only [star_trivial] using hAW.dotProduct_mulVec_pos hx
    rw [dotProduct_augmentedLeadingBlock_mulVec, show A *ᵥ x = 0 from hAMTy,
      dotProduct_zero, zero_add, hBx, hWy, dotProduct_zero] at hpos
    exact lt_irrefl 0 hpos

end SchurApproximations

/-! ### 2. Structured Saddle-Point Formulations (Section 4) -/

section Section4Problems

/-- Diagonal row-selection weight matrix `W_k = diag(w)` used to select rows of `B` for partial
augmentation (Section 4.1). -/
def binaryWeightMatrix {m R : Type*} [DecidableEq m] [Zero R] (w : m → R) : Matrix m m R :=
  Matrix.diagonal w

/-- Definitional unfolding of `binaryWeightMatrix`. -/
theorem binaryWeightMatrix_def {m R : Type*} [DecidableEq m] [Zero R] (w : m → R) :
    binaryWeightMatrix w = Matrix.diagonal w := by rfl

@[simp, grind =]
theorem binaryWeightMatrix_apply {m R : Type*} [DecidableEq m] [Zero R] (w : m → R) (i j : m) :
    binaryWeightMatrix w i j = if i = j then w i else 0 := by
  rw [binaryWeightMatrix_def, Matrix.diagonal_apply]

/-- `binaryWeightMatrix w` is always symmetric. -/
theorem isSymm_binaryWeightMatrix {m R : Type*} [DecidableEq m] [Zero R] (w : m → R) :
    (binaryWeightMatrix w).IsSymm := by
  rw [Matrix.IsSymm, binaryWeightMatrix_def, Matrix.diagonal_transpose]

/-- Over `ℝ`, `binaryWeightMatrix w` is positive semidefinite whenever `0 ≤ w i` for all `i`. -/
theorem posSemidef_binaryWeightMatrix {m : Type*} [DecidableEq m] {w : m → ℝ}
    (hw : ∀ i, 0 ≤ w i) :
    (binaryWeightMatrix w).PosSemidef := by
  rw [binaryWeightMatrix_def]
  exact PosSemidef.diagonal hw

/-- Augmenting by `Bᵀ * binaryWeightMatrix w * B` adds the weighted sum of row outer products
`∑ i, w i • vecMulVec (B i) (B i)` (Section 4.1). -/
theorem transpose_mul_binaryWeight_mul_eq_sum {m n R : Type*} [Fintype m] [DecidableEq m]
    [CommSemiring R] (B : Matrix m n R) (w : m → R) :
    Bᵀ * binaryWeightMatrix w * B = ∑ i : m, w i • Matrix.vecMulVec (B i) (B i) := by
  ext j k
  simp only [binaryWeightMatrix_def, Matrix.mul_apply, Matrix.diagonal_apply, transpose_apply,
    Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Rank of the diagonal weight matrix `binaryWeightMatrix w` over a field `K` equals the number
of nonzero diagonal weights (Section 4.1). -/
theorem rank_binaryWeightMatrix {m K : Type*} [Fintype m] [DecidableEq m]
    [Field K] [DecidableEq K] (w : m → K) :
    (binaryWeightMatrix w).rank = Fintype.card {i : m // w i ≠ 0} := by
  rw [binaryWeightMatrix_def, Matrix.rank_diagonal]

/-- When the diagonal weights take values in `{0, 1}`, augmenting by
`Bᵀ * binaryWeightMatrix w * B` adds only the outer products `vecMulVec (B i) (B i)` of the
selected rows `w i = 1` (Section 4.1). -/
theorem transpose_mul_binaryWeight_mul_eq_sum_filter {m n R : Type*}
    [Fintype m] [DecidableEq m] [CommSemiring R] [DecidableEq R]
    (B : Matrix m n R) {w : m → R} (hw : ∀ i, w i = 0 ∨ w i = 1) :
    Bᵀ * binaryWeightMatrix w * B =
      ∑ i ∈ Finset.univ.filter (fun i ↦ w i = 1), Matrix.vecMulVec (B i) (B i) := by
  rw [transpose_mul_binaryWeight_mul_eq_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rcases hw i with h0 | h1
  · split_ifs with h
    · rw [h, one_smul]
    · rw [h0, zero_smul]
  · simp [h1]

/-- When `w : m → K` takes values in `({0, 1} : Set K)` over a field `K` (in particular `K = ℝ`),
the rank of `binaryWeightMatrix w` equals the number of rows selected with weight `1`
(Section 4.1). -/
theorem rank_binaryWeightMatrix_eq_card_filter {m K : Type*} [Fintype m] [DecidableEq m]
    [Field K] [DecidableEq K] {w : m → K} (hw : ∀ i, w i ∈ ({0, 1} : Set K)) :
    (binaryWeightMatrix w).rank = (Finset.univ.filter fun i ↦ w i = 1).card := by
  rw [rank_binaryWeightMatrix, Fintype.card_subtype]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rcases hw i with h0 | h1
  · rw [h0]; simp
  · rw [Set.mem_singleton_iff.mp h1]; simp

/-- For binary diagonal weights `w i ∈ {0, 1}`, the augmented leading block
`augmentedLeadingBlock A B (binaryWeightMatrix w)` equals `A` plus the outer products of the
selected rows `w i = 1` (Section 4.1). -/
theorem augmentedLeadingBlock_binaryWeightMatrix_eq_add_sum {m n R : Type*}
    [Fintype m] [DecidableEq m] [CommSemiring R] [DecidableEq R]
    (A : Matrix n n R) (B : Matrix m n R) {w : m → R} (hw : ∀ i, w i = 0 ∨ w i = 1) :
    augmentedLeadingBlock A B (binaryWeightMatrix w) =
      A + ∑ i ∈ Finset.univ.filter (fun i ↦ w i = 1), Matrix.vecMulVec (B i) (B i) := by
  rw [augmentedLeadingBlock_def, transpose_mul_binaryWeight_mul_eq_sum_filter B hw]

/-- Primal-dual interior-point KKT saddle-point matrix `[[H + X⁻¹ * Z, Jᵀ], [J, 0]]` for
quadratic programming (`\eqref{eq:QP}`, Section 4.2). -/
noncomputable def qpIpmSaddleMatrix {n m R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    (H : Matrix n n R) (X Z : Matrix n n R) (J : Matrix m n R) :
    Matrix (n ⊕ m) (n ⊕ m) R :=
  saddleMatrix (H + X⁻¹ * Z) J

/-- Definitional unfolding of `qpIpmSaddleMatrix`. -/
theorem qpIpmSaddleMatrix_def {n m R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    (H : Matrix n n R) (X Z : Matrix n n R) (J : Matrix m n R) :
    qpIpmSaddleMatrix H X Z J = saddleMatrix (H + X⁻¹ * Z) J := by rfl

/-- `qpIpmSaddleMatrix H X Z J` is symmetric whenever `H` is symmetric and `X, Z` are diagonal. -/
theorem isSymm_qpIpmSaddleMatrix {n m R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    {H X Z : Matrix n n R} (hH : H.IsSymm)
    (hX : ∀ i j, i ≠ j → X i j = 0) (hZ : ∀ i j, i ≠ j → Z i j = 0)
    (J : Matrix m n R) :
    (qpIpmSaddleMatrix H X Z J).IsSymm := by
  have hXinvZ : (X⁻¹ * Z).IsSymm := by
    ext i j
    by_cases hij : i = j
    · subst hij; rfl
    · have h1 : (X⁻¹ * Z) j i = 0 := by
        rw [Matrix.mul_apply]
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        by_cases hkj : k = j
        · subst hkj; rw [hZ k i (Ne.symm hij), mul_zero]
        · rw [nonsing_inv_apply_eq_zero_of_isDiag hX (Ne.symm hkj), zero_mul]
      have h2 : (X⁻¹ * Z) i j = 0 := by
        rw [Matrix.mul_apply]
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        by_cases hki : k = i
        · subst hki; rw [hZ k j hij, mul_zero]
        · rw [nonsing_inv_apply_eq_zero_of_isDiag hX (Ne.symm hki), zero_mul]
      simp only [transpose_apply, h1, h2]
  rw [qpIpmSaddleMatrix_def]
  exact isSymm_saddleMatrix (by rw [Matrix.IsSymm, transpose_add, hH.eq, hXinvZ.eq]) J

/-- Over `ℝ`, if `H` is positive semidefinite and `X, Z` are diagonal matrices with `0 < X i i`
and `0 ≤ Z i i`, then the QP/LP interior-point leading block `H + X⁻¹ * Z` is positive
semidefinite (Section 4.2). -/
theorem posSemidef_qpLeadingBlock {n : Type*} [Fintype n] [DecidableEq n]
    {H X Z : Matrix n n ℝ} (hH : H.PosSemidef)
    (hX : ∀ i j, i ≠ j → X i j = 0) (hZ : ∀ i j, i ≠ j → Z i j = 0)
    (hX_pos : ∀ i, 0 < X i i) (hZ_nonneg : ∀ i, 0 ≤ Z i i) :
    (H + X⁻¹ * Z).PosSemidef := by
  rw [inv_mul_diagonal_of_pos hX hZ hX_pos]
  exact hH.add (PosSemidef.diagonal fun i ↦ mul_nonneg (inv_nonneg.mpr (hX_pos i).le) (hZ_nonneg i))

/-- Over `ℝ`, if `H` is positive semidefinite and `X, Z` are diagonal matrices with `0 < X i i`
and `0 < Z i i`, then the QP/LP interior-point leading block `H + X⁻¹ * Z` is positive definite
(Section 4.2). -/
theorem posDef_qpLeadingBlock {n : Type*} [Fintype n] [DecidableEq n]
    {H X Z : Matrix n n ℝ} (hH : H.PosSemidef)
    (hX : ∀ i j, i ≠ j → X i j = 0) (hZ : ∀ i j, i ≠ j → Z i j = 0)
    (hX_pos : ∀ i, 0 < X i i) (hZ_pos : ∀ i, 0 < Z i i) :
    (H + X⁻¹ * Z).PosDef := by
  rw [inv_mul_diagonal_of_pos hX hZ hX_pos, add_comm]
  exact (PosDef.diagonal fun i ↦ mul_pos (inv_pos.mpr (hX_pos i)) (hZ_pos i)).add_posSemidef hH

/-- Over `ℝ`, if `H` is positive semidefinite, `X, Z` are diagonal with strictly positive
diagonal entries, and `J` has full row rank, then `qpIpmSaddleMatrix H X Z J` is invertible
(Section 4.2). -/
theorem isUnit_qpIpmSaddleMatrix {n m : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m]
    {H X Z : Matrix n n ℝ} {J : Matrix m n ℝ} (hH : H.PosSemidef)
    (hX : ∀ i j, i ≠ j → X i j = 0) (hZ : ∀ i j, i ≠ j → Z i j = 0)
    (hX_pos : ∀ i, 0 < X i i) (hZ_pos : ∀ i, 0 < Z i i)
    (hJ : J.HasFullRowRank) :
    IsUnit (qpIpmSaddleMatrix H X Z J) := by
  rw [qpIpmSaddleMatrix_def, saddleMatrix_def]
  exact (Matrix.isUnit_stabilizedSaddleMatrix_zero_iff
    (posDef_qpLeadingBlock hH hX hZ hX_pos hZ_pos)).mpr hJ

/-- 3×3 Gauss–Newton KKT matrix `[[Qᵀ * Q, 0, Aᵀ], [0, β • (Wᵀ * W), Gᵀ], [A, G, 0]]` arising
in the regularized geophysical inverse problem with observation operator `Q : Matrix n_q n_u R`
and regularization operator `W : Matrix n_w n_m R` (Section 4.3). -/
def geophysGaussNewtonMatrix {n_u n_m n_l n_q n_w R : Type*} [Fintype n_q] [Fintype n_w]
    [Semiring R] (Q : Matrix n_q n_u R) (W : Matrix n_w n_m R) (β : R)
    (A : Matrix n_l n_u R) (G : Matrix n_l n_m R) :
    Matrix ((n_u ⊕ n_m) ⊕ n_l) ((n_u ⊕ n_m) ⊕ n_l) R :=
  Matrix.fromBlocks3 (Qᵀ * Q) 0 Aᵀ 0 (β • (Wᵀ * W)) Gᵀ A G 0

/-- Definitional unfolding of `geophysGaussNewtonMatrix`. -/
theorem geophysGaussNewtonMatrix_def {n_u n_m n_l n_q n_w R : Type*}
    [Fintype n_q] [Fintype n_w] [Semiring R]
    (Q : Matrix n_q n_u R) (W : Matrix n_w n_m R) (β : R)
    (A : Matrix n_l n_u R) (G : Matrix n_l n_m R) :
    geophysGaussNewtonMatrix Q W β A G =
      Matrix.fromBlocks3 (Qᵀ * Q) 0 Aᵀ 0 (β • (Wᵀ * W)) Gᵀ A G 0 := by rfl

/-- `geophysGaussNewtonMatrix Q W β A G` is symmetric over any commutative semiring. -/
theorem isSymm_geophysGaussNewtonMatrix {n_u n_m n_l n_q n_w R : Type*}
    [Fintype n_q] [Fintype n_w] [CommSemiring R]
    (Q : Matrix n_q n_u R) (W : Matrix n_w n_m R) (β : R)
    (A : Matrix n_l n_u R) (G : Matrix n_l n_m R) :
    (geophysGaussNewtonMatrix Q W β A G).IsSymm := by
  have hQQ : (Qᵀ * Q)ᵀ = Qᵀ * Q := by rw [transpose_mul, transpose_transpose]
  have hWW : (Wᵀ * W)ᵀ = Wᵀ * W := by rw [transpose_mul, transpose_transpose]
  simp only [Matrix.IsSymm, geophysGaussNewtonMatrix_def, Matrix.fromBlocks3_transpose,
    transpose_zero, transpose_smul, transpose_transpose, hQQ, hWW]

/-- Grouping the `(u, m)` variables identifies `geophysGaussNewtonMatrix Q W β A G` with the
2×2 saddle-point matrix `saddleMatrix (fromBlocks (Qᵀ * Q) 0 0 (β • (Wᵀ * W))) (fromCols A G)`. -/
theorem geophysGaussNewtonMatrix_eq_saddleMatrix {n_u n_m n_l n_q n_w R : Type*}
    [Fintype n_q] [Fintype n_w] [Ring R]
    (Q : Matrix n_q n_u R) (W : Matrix n_w n_m R) (β : R)
    (A : Matrix n_l n_u R) (G : Matrix n_l n_m R) :
    geophysGaussNewtonMatrix Q W β A G =
      saddleMatrix (Matrix.fromBlocks (Qᵀ * Q) 0 0 (β • (Wᵀ * W))) (Matrix.fromCols A G) := by
  rw [geophysGaussNewtonMatrix_def, saddleMatrix_eq_fromBlocks, Matrix.fromBlocks3_def,
    Matrix.transpose_fromCols]

/-- Full-weight (`W_k = 1`) augmentation of the geophysical leading block yields
`fromBlocks (Qᵀ * Q + Aᵀ * A) (Aᵀ * G) (Gᵀ * A) (β • (Wᵀ * W) + Gᵀ * G)` (Section 4.3). -/
theorem geophysAugmentedLeadingBlock_eq_fromBlocks {n_u n_m n_l n_q n_w R : Type*}
    [Fintype n_q] [Fintype n_w] [Fintype n_l] [DecidableEq n_l] [Semiring R]
    (Q : Matrix n_q n_u R) (W : Matrix n_w n_m R) (β : R)
    (A : Matrix n_l n_u R) (G : Matrix n_l n_m R) :
    augmentedLeadingBlock (Matrix.fromBlocks (Qᵀ * Q) 0 0 (β • (Wᵀ * W)))
        (Matrix.fromCols A G) 1 =
      Matrix.fromBlocks (Qᵀ * Q + Aᵀ * A) (Aᵀ * G) (Gᵀ * A) (β • (Wᵀ * W) + Gᵀ * G) := by
  rw [augmentedLeadingBlock_def, Matrix.mul_one, Matrix.transpose_fromCols,
    Matrix.fromRows_mul_fromCols, Matrix.fromBlocks_add]
  simp only [zero_add]

/-- Over `ℝ`, for `0 ≤ β`, the geophysical leading block
`fromBlocks (Qᵀ * Q) 0 0 (β • (Wᵀ * W))` is positive semidefinite (Section 4.3). -/
theorem posSemidef_geophysLeadingBlock {n_u n_m n_q n_w : Type*}
    [Fintype n_q] [Fintype n_w] (Q : Matrix n_q n_u ℝ) (W : Matrix n_w n_m ℝ)
    {β : ℝ} (hβ : 0 ≤ β) :
    (Matrix.fromBlocks (Qᵀ * Q) 0 0 (β • (Wᵀ * W))).PosSemidef :=
  posSemidef_fromBlocks_diag (posSemidef_transpose_mul_self Q)
    ((posSemidef_transpose_mul_self W).smul hβ)

end Section4Problems

/-! ### 3. Concrete Non-Maximal Nullity Witness (`0 < k < m < n`) -/

section Witnesses

/-- Concrete intended-domain witness with `0 < k = 1 < m = 2 < n = 3`: `A` has nullity `1`,
`B` has full row rank `2`, `saddleMatrix A B` is invertible, `W_k = diag(1, 0)` has rank `1`,
`augmentedLeadingBlock A B W_k` is positive definite, `B * Z = 0`, and
`bfbtSchurApprox A B W_k` is positive definite. -/
theorem exists_partialAug_nonmaximal_witness :
    ∃ (A : Matrix (Fin 3) (Fin 3) ℝ) (B : Matrix (Fin 2) (Fin 3) ℝ)
      (W_k : Matrix (Fin 2) (Fin 2) ℝ) (Z : Matrix (Fin 3) (Fin 1) ℝ),
      A.PosSemidef ∧ B.HasFullRowRank ∧ IsUnit (saddleMatrix A B) ∧
        Module.finrank ℝ (LinearMap.ker A.mulVecLin) = 1 ∧ W_k.rank = 1 ∧
        (augmentedLeadingBlock A B W_k).PosDef ∧ B * Z = 0 ∧
        (bfbtSchurApprox A B W_k).PosDef := by
  let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![1, 1, 0]
  let B : Matrix (Fin 2) (Fin 3) ℝ := !![0, 0, 1; 0, 1, 0]
  let W_k : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 0]
  let Z : Matrix (Fin 3) (Fin 1) ℝ := !![1; 0; 0]
  have hA : A.PosSemidef := PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hB : B.HasFullRowRank := by
    rw [hasFullRowRank_def]
    intro y
    refine ⟨![0, y 1, y 0], ?_⟩
    ext i
    fin_cases i <;> simp [B, mulVec, dotProduct, Fin.sum_univ_three]
  have hker : Disjoint (LinearMap.ker A.mulVecLin) (LinearMap.ker B.mulVecLin) := by
    rw [Submodule.disjoint_def]
    intro x hxA hxB
    have hAx0 : (A *ᵥ x) 0 = 0 := congrFun (show A *ᵥ x = 0 from hxA) 0
    have hAx1 : (A *ᵥ x) 1 = 0 := congrFun (show A *ᵥ x = 0 from hxA) 1
    have hBx0 : (B *ᵥ x) 0 = 0 := congrFun (show B *ᵥ x = 0 from hxB) 0
    simp only [A, mulVec_diagonal, Matrix.cons_val_zero, one_mul, Matrix.cons_val_one] at hAx0 hAx1
    simp [B, mulVec, dotProduct, Fin.sum_univ_three] at hBx0
    ext i
    fin_cases i <;> simp [hAx0, hAx1, hBx0]
  have hnull : Module.finrank ℝ (LinearMap.ker A.mulVecLin) = 1 := by
    let e : LinearMap.ker A.mulVecLin ≃ₗ[ℝ] ℝ :=
      { toFun := fun x ↦ x.1 2
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        invFun := fun c ↦ ⟨![0, 0, c], by
          change A *ᵥ (![0, 0, c] : Fin 3 → ℝ) = 0
          ext i
          fin_cases i <;> simp [A, mulVec_diagonal]⟩
        left_inv := fun x ↦ Subtype.ext <| by
          have hAx0 : (A *ᵥ x.1) 0 = 0 := congrFun (show A *ᵥ x.1 = 0 from x.2) 0
          have hAx1 : (A *ᵥ x.1) 1 = 0 := congrFun (show A *ᵥ x.1 = 0 from x.2) 1
          simp only [A, mulVec_diagonal, Matrix.cons_val_zero, one_mul,
            Matrix.cons_val_one] at hAx0 hAx1
          ext i
          fin_cases i <;> simp [hAx0, hAx1]
        right_inv := fun _ ↦ by simp }
    rw [e.finrank_eq, Module.finrank_self]
  have hWk_psd : W_k.PosSemidef := PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hWk_rank : W_k.rank = 1 := by
    dsimp only [W_k]
    rw [Matrix.rank_diagonal]
    have hcard : Fintype.card {i : Fin 2 // (![1, 0] : Fin 2 → ℝ) i ≠ 0} = 1 := by
      rw [Fintype.card_eq_one_iff]
      refine ⟨⟨0, by norm_num⟩, ?_⟩
      rintro ⟨i, hi⟩
      fin_cases i
      · rfl
      · simp at hi
    exact hcard
  have hAW_eq : augmentedLeadingBlock A B W_k = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A, B, W_k, Matrix.mul_apply, Fin.sum_univ_two]
  have hAW : (augmentedLeadingBlock A B W_k).PosDef := by
    rw [hAW_eq]
    exact PosDef.one
  have hBZ : B * Z = 0 := by
    ext i j
    fin_cases i
    · fin_cases j
      simp [B, Z, Matrix.mul_apply, Fin.sum_univ_three]
    · fin_cases j
      simp [B, Z, Matrix.mul_apply, Fin.sum_univ_three]
  exact ⟨A, B, W_k, Z, hA, hB, (isUnit_saddleMatrix_iff_disjoint_ker hA hB).mpr hker,
    hnull, hWk_rank, hAW, hBZ, posDef_bfbtSchurApprox hA hWk_psd hAW hB⟩

end Witnesses

end Papers.arxiv_2206_13624
