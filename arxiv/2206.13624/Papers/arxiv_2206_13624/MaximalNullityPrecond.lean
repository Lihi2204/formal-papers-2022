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

public import Papers.arxiv_2206_13624.SpectralBounds

import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.LinearAlgebra.Eigenspace.DiagonalBasis

/-!
# Maximal-Nullity Block Diagonal Preconditioner and Split Spectrum

Formalization of Section 2.3 (preconditioning when $\mathrm{nullity}(A) = m$) of Bradley–Greif
(`arXiv:2206.13624v1`) under standard Lean axioms:

1. **Block diagonal preconditioner (`\eqref{eqn:sM}`)**: `mrdPrecond`, `mrdPrecond_def`,
   `isSymm_mrdPrecond`, `posDef_mrdPrecond`, `isUnit_mrdPrecond`, and `mrdPrecond_inv_eq`.
2. **Split preconditioned operator blocks**: proof-witness-free
   definitions `splitPrecondLeadingBlock`, `splitPrecondCouplingBlock`, and
   `splitPrecondSaddleMatrix` with `_def` and `invSqrt` bridge lemmas
   (`splitPrecondLeadingBlock_eq_invSqrt_mul`, `splitPrecondCouplingBlock_eq_sqrt_mul_invSqrt`,
   `splitPrecondSaddleMatrix_eq_invSqrt_mul`), plus `splitPrecondBlocks_wishlist` proving the
   three spectral and orthogonality properties of the split blocks.
3. **Characteristic polynomial and eigenvalues**:
   `charpoly_mrdPrecond_inv_mul_saddleMatrix` proving
   `((mrdPrecond A B W)⁻¹ * saddleMatrix A B).charpoly = (X - 1) ^ card n * (X + 1) ^ card m`,
   and `mrdPrecond_inv_mul_saddleMatrix_eigs` establishing the distinct eigenvalues `1` and `-1`
   with algebraic and geometric multiplicities `card n` and `card m`.
4. **Source typographical witness and non-vacuity**:
   `splitPrecondCouplingBlock_ne_sqrt_typo_witness` (verifying the typographical discrepancy
   $W^{1/2} B A_W^{1/2} \neq W^{1/2} B A_W^{-1/2}$ at `bg22.tex:218`) and
   `exists_spectralBounds_mrd_witness`.

## Main declarations

- Preconditioner API: `mrdPrecond`, `mrdPrecond_def`, `isSymm_mrdPrecond`, `posDef_mrdPrecond`,
  `isUnit_mrdPrecond`, `mrdPrecond_inv_eq`.
- Split blocks & properties: `splitPrecondLeadingBlock`, `splitPrecondLeadingBlock_def`,
  `splitPrecondLeadingBlock_eq_invSqrt_mul`, `splitPrecondCouplingBlock`,
  `splitPrecondCouplingBlock_def`, `splitPrecondCouplingBlock_eq_sqrt_mul_invSqrt`,
  `splitPrecondSaddleMatrix`, `splitPrecondSaddleMatrix_def`,
  `splitPrecondSaddleMatrix_eq_invSqrt_mul`, `splitPrecondBlocks_wishlist`.
- Spectrum & multiplicities: `charpoly_mrdPrecond_inv_mul_saddleMatrix`,
  `mrdPrecond_inv_mul_saddleMatrix_eigs`.
- Witnesses: `splitPrecondCouplingBlock_ne_sqrt_typo_witness`, `exists_spectralBounds_mrd_witness`.

## Source correspondence

Corresponds to `bg22.tex` (`arXiv:2206.13624v1`, lines 204–253):
- Section 2.3, `\eqref{eqn:sM}`: `mrdPrecond`, `isSymm_mrdPrecond`, `posDef_mrdPrecond`,
  `isUnit_mrdPrecond`, `mrdPrecond_inv_eq`.
- Section 2.3, `\label{lem:wishlist}`: `splitPrecondLeadingBlock`, `splitPrecondCouplingBlock`,
  `splitPrecondSaddleMatrix`, `splitPrecondBlocks_wishlist`.
- Section 2.3, `\label{prop:gs07}`: `charpoly_mrdPrecond_inv_mul_saddleMatrix`,
  `mrdPrecond_inv_mul_saddleMatrix_eigs`.

## Formalization Notes

Minor typographical slip in `bg22.tex`, line 218 (printing $W^{1/2} B A_W^{1/2}$ instead of
$W^{1/2} B A_W^{-1/2}$ in the $(2,1)$ split block display), witnessed on a concrete `Fin 2` /
`Fin 1` instance in `splitPrecondCouplingBlock_ne_sqrt_typo_witness` and recorded in
`README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2206_13624

open Matrix
open scoped InnerProductSpace MatrixOrder

/-! ### Private Helpers -/

private lemma finrank_range_of_hasFullRowRank {n m : Type*} [Fintype n] [Fintype m]
    {B : Matrix m n ℝ} (hB : B.HasFullRowRank) :
    Module.finrank ℝ (LinearMap.range B.mulVecLin) = Fintype.card m := by
  rw [LinearMap.range_eq_top.mpr ((hasFullRowRank_def B).mp hB), finrank_top, Module.finrank_pi]

private lemma card_le_of_hasFullRowRank {n m : Type*} [Fintype n] [Fintype m]
    {B : Matrix m n ℝ} (hB : B.HasFullRowRank) :
    Fintype.card m ≤ Fintype.card n := by
  have hrnB := LinearMap.finrank_range_add_finrank_ker B.mulVecLin
  rw [Module.finrank_fintype_fun_eq_card, finrank_range_of_hasFullRowRank hB] at hrnB
  omega

private lemma rank_eq_card_sub_of_finrank_ker_eq {n m : Type*} [Fintype n] [Fintype m]
    {A : Matrix n n ℝ} {B : Matrix m n ℝ} (hB : B.HasFullRowRank)
    (hnull : Module.finrank ℝ (LinearMap.ker A.mulVecLin) = Fintype.card m) :
    A.rank = Fintype.card n - Fintype.card m := by
  have hrnA := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  have hm := card_le_of_hasFullRowRank hB
  rw [Module.finrank_fintype_fun_eq_card] at hrnA
  change Module.finrank ℝ (LinearMap.range A.mulVecLin) = Fintype.card n - Fintype.card m
  omega

private lemma isSymmetric_toEuclideanLin_of_isSymm {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsSymm) : A.toEuclideanLin.IsSymmetric := by
  rw [isSymmetric_toEuclideanLin_iff]
  simpa only [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial] using hA.eq

private lemma toEuclideanLin_transpose_eq_adjoint {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (B : Matrix m n ℝ) :
    Bᵀ.toEuclideanLin = B.toEuclideanLin.adjoint := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using toEuclideanLin_conjTranspose_eq_adjoint B

private lemma trace_eq_sum_eigenvalues {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.IsHermitian) :
    M.trace = ∑ i : ι, hM.eigenvalues i := by
  have hdiag : (diagonal (RCLike.ofReal ∘ hM.eigenvalues)).trace = ∑ i : ι, hM.eigenvalues i := by
    simp [Matrix.trace_diagonal]
  rw [← hdiag]
  conv_lhs => rw [hM.spectral_theorem, Unitary.conjStarAlgAut_apply, ← Unitary.coe_star]
  let u : (Matrix ι ι ℝ)ˣ :=
    ⟨hM.eigenvectorUnitary, (star hM.eigenvectorUnitary : Matrix ι ι ℝ),
      Unitary.coe_mul_star_self hM.eigenvectorUnitary,
      Unitary.coe_star_mul_self hM.eigenvectorUnitary⟩
  exact Matrix.trace_units_conj u (diagonal (RCLike.ofReal ∘ hM.eigenvalues))

private lemma singularValues_eq_one_of_mul_transpose_eq_one {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    {B : Matrix m n ℝ} (hBB : B * Bᵀ = 1) {i : ℕ} (hi : i < Fintype.card m) :
    B.toEuclideanLin.singularValues i = 1 := by
  have hadj : B.toEuclideanLin.singularValues = Bᵀ.toEuclideanLin.singularValues := by
    rw [toEuclideanLin_transpose_eq_adjoint, LinearMap.singularValues_adjoint]
  rw [hadj]
  set T : EuclideanSpace ℝ m →ₗ[ℝ] EuclideanSpace ℝ n := Bᵀ.toEuclideanLin
  have hm : Module.finrank ℝ (EuclideanSpace ℝ m) = Fintype.card m := finrank_euclideanSpace
  have hcomp : T.adjoint ∘ₗ T = LinearMap.id := by
    refine LinearMap.ext fun y ↦ ?_
    have hmul : (B * Bᵀ).toEuclideanLin y = B.toEuclideanLin (Bᵀ.toEuclideanLin y) := by
      apply WithLp.ofLp_injective 2
      simp [Matrix.mulVec_mulVec]
    change Bᵀ.toEuclideanLin.adjoint (Bᵀ.toEuclideanLin y) = y
    rw [← toEuclideanLin_transpose_eq_adjoint, transpose_transpose, ← hmul, hBB]
    apply WithLp.ofLp_injective 2
    simp
  let w : OrthonormalBasis (Fin (Fintype.card m)) ℝ (EuclideanSpace ℝ m) :=
    (EuclideanSpace.basisFun m ℝ).reindex (Fintype.equivOfCardEq (Fintype.card_fin _)).symm
  have hw : ∀ k : Fin (Fintype.card m), (T.adjoint ∘ₗ T) (w k) = ((1 : ℝ)) • w k := by
    intro k
    rw [hcomp, LinearMap.id_apply, one_smul]
  have heig : T.isSymmetric_adjoint_comp_self.eigenvalues hm = fun _ ↦ (1 : ℝ) :=
    T.isSymmetric_adjoint_comp_self.eigenvalues_eq_of_eigenbasis hm w antitone_const hw
  rw [T.singularValues_of_lt hm hi, congrFun heig ⟨i, hi⟩, Real.sqrt_one]

private lemma eigenvalues_sq_eq_one_of_mul_self_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.IsHermitian) (hsq : M * M = 1) (i : ι) :
    hM.eigenvalues i = 1 ∨ hM.eigenvalues i = -1 := by
  let v := hM.eigenvectorBasis i
  have hv_ne : (⇑v : ι → ℝ) ≠ 0 := fun h0 ↦
    hM.eigenvectorBasis.orthonormal.ne_zero i (WithLp.ofLp_injective 2 h0)
  have hmul : (hM.eigenvalues i * hM.eigenvalues i - 1) • (⇑v : ι → ℝ) = 0 := by
    calc (hM.eigenvalues i * hM.eigenvalues i - 1) • (⇑v : ι → ℝ)
        = (hM.eigenvalues i) • ((hM.eigenvalues i) • (⇑v : ι → ℝ)) -
            (1 : Matrix ι ι ℝ) *ᵥ (⇑v : ι → ℝ) := by
          rw [sub_smul, mul_smul, one_smul, one_mulVec]
      _ = M *ᵥ (M *ᵥ (⇑v : ι → ℝ)) - (M * M) *ᵥ (⇑v : ι → ℝ) := by
          rw [hM.mulVec_eigenvectorBasis i, mulVec_smul, hM.mulVec_eigenvectorBasis i, hsq]
      _ = 0 := by rw [mulVec_mulVec, sub_self]
  have hsq1 : hM.eigenvalues i * hM.eigenvalues i = 1 :=
    sub_eq_zero.mp ((smul_eq_zero.mp hmul).resolve_right hv_ne)
  have hfac : (hM.eigenvalues i - 1) * (hM.eigenvalues i + 1) = 0 := by linarith
  rcases mul_eq_zero.mp hfac with h1 | h2
  · exact Or.inl (sub_eq_zero.mp h1)
  · exact Or.inr (eq_neg_of_add_eq_zero_left h2)

private lemma trace_eq_rank_of_isIdempotentElem {n : Type*} [Fintype n]
    {M : Matrix n n ℝ} (hM : M.IsHermitian) (hidem : IsIdempotentElem M) :
    M.trace = (M.rank : ℝ) := by
  classical
  have heigs : ∀ j : n, hM.eigenvalues j = 1 ∨ hM.eigenvalues j = 0 := by
    intro j
    let v := hM.eigenvectorBasis j
    have hv_ne : (⇑v : n → ℝ) ≠ 0 := fun h0 ↦
      hM.eigenvectorBasis.orthonormal.ne_zero j (WithLp.ofLp_injective 2 h0)
    have hmul : (hM.eigenvalues j * hM.eigenvalues j - hM.eigenvalues j) • (⇑v : n → ℝ) = 0 := by
      calc (hM.eigenvalues j * hM.eigenvalues j - hM.eigenvalues j) • (⇑v : n → ℝ)
          = (hM.eigenvalues j) • ((hM.eigenvalues j) • (⇑v : n → ℝ)) -
              (hM.eigenvalues j) • (⇑v : n → ℝ) := by rw [sub_smul, mul_smul]
        _ = M *ᵥ (M *ᵥ (⇑v : n → ℝ)) - M *ᵥ (⇑v : n → ℝ) := by
            rw [hM.mulVec_eigenvectorBasis j, mulVec_smul, hM.mulVec_eigenvectorBasis j]
        _ = 0 := by rw [mulVec_mulVec, hidem.eq, sub_self]
    have hfac : hM.eigenvalues j * (hM.eigenvalues j - 1) = 0 := by
      have h0 := (smul_eq_zero.mp hmul).resolve_right hv_ne
      linarith
    rcases mul_eq_zero.mp hfac with h0 | h1
    · exact Or.inr h0
    · exact Or.inl (sub_eq_zero.mp h1)
  rw [trace_eq_sum_eigenvalues hM]
  have hsum_ite : ∑ j : n, hM.eigenvalues j =
      ∑ j : n, if hM.eigenvalues j ≠ 0 then (1 : ℝ) else 0 := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rcases heigs j with h1 | h0
    · simp [h1]
    · simp [h0]
  rw [hsum_ite, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
    ← Fintype.card_subtype, ← hM.rank_eq_card_non_zero_eigs]

/-! ### 1. Block Diagonal Preconditioner (`eqn:sM`) -/

section PreconditionerDef

/-- Block diagonal preconditioner $\mathcal{M}_W = \mathrm{diag}(A_W, W^{-1})$ from
\eqref{eqn:sM} for saddle-point systems with maximal nullity. -/
noncomputable def mrdPrecond {n m : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix n n ℝ) (B : Matrix m n ℝ) (W : Matrix m m ℝ) :
    Matrix (n ⊕ m) (n ⊕ m) ℝ :=
  Matrix.fromBlocks (augmentedLeadingBlock A B W) 0 0 W⁻¹

/-- Definitional expansion of `mrdPrecond`. -/
theorem mrdPrecond_def {n m : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix n n ℝ) (B : Matrix m n ℝ) (W : Matrix m m ℝ) :
    mrdPrecond A B W = Matrix.fromBlocks (augmentedLeadingBlock A B W) 0 0 W⁻¹ := by
  rfl

/-- Symmetry of `mrdPrecond A B W` when `A` and `W` are symmetric. -/
theorem isSymm_mrdPrecond {n m : Type*} [Fintype m] [DecidableEq m]
    {A : Matrix n n ℝ} {W : Matrix m m ℝ} (hA : A.IsSymm) (hW : W.IsSymm) (B : Matrix m n ℝ) :
    (mrdPrecond A B W).IsSymm := by
  rw [mrdPrecond_def, Matrix.IsSymm, fromBlocks_transpose, transpose_zero, transpose_zero,
    (isSymm_augmentedLeadingBlock hA hW B).eq, Matrix.transpose_nonsing_inv, hW.eq]

/-- Positive definiteness of `mrdPrecond A B W` when `A` is positive semidefinite, `W` is positive
definite, and `ker(A) ∩ ker(B) = {0}`. -/
theorem posDef_mrdPrecond {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    {A : Matrix n n ℝ} {B : Matrix m n ℝ} {W : Matrix m m ℝ}
    (hA : A.PosSemidef) (hW : W.PosDef)
    (hker : Disjoint (LinearMap.ker A.mulVecLin) (LinearMap.ker B.mulVecLin)) :
    (mrdPrecond A B W).PosDef := by
  have hAW : (augmentedLeadingBlock A B W).PosDef :=
    posDef_augmentedLeadingBlock_of_posDef hA hW hker
  rw [mrdPrecond_def]
  refine posDef_iff_dotProduct_mulVec.mpr ⟨?_, fun z hz ↦ ?_⟩
  · rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial]
    exact (isSymm_mrdPrecond hA.isHermitian.isSymm hW.isHermitian.isSymm B).eq
  · let x : n → ℝ := fun i ↦ z (Sum.inl i)
    let y : m → ℝ := fun j ↦ z (Sum.inr j)
    have hdecomp : z = Sum.elim x y := by ext (i | j) <;> rfl
    have hmul : fromBlocks (augmentedLeadingBlock A B W) 0 0 W⁻¹ *ᵥ Sum.elim x y =
        Sum.elim (augmentedLeadingBlock A B W *ᵥ x) (W⁻¹ *ᵥ y) := by
      ext (i | j) <;>
        simp [mulVec, dotProduct, Fintype.sum_sum_type, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
          fromBlocks_apply₂₁, fromBlocks_apply₂₂]
    have hdot : star z ⬝ᵥ fromBlocks (augmentedLeadingBlock A B W) 0 0 W⁻¹ *ᵥ z =
        star x ⬝ᵥ augmentedLeadingBlock A B W *ᵥ x + star y ⬝ᵥ W⁻¹ *ᵥ y := by
      rw [hdecomp, hmul]
      simp [dotProduct, Fintype.sum_sum_type]
    rw [hdot]
    have hx_nonneg : 0 ≤ star x ⬝ᵥ augmentedLeadingBlock A B W *ᵥ x :=
      hAW.posSemidef.dotProduct_mulVec_nonneg x
    have hy_nonneg : 0 ≤ star y ⬝ᵥ W⁻¹ *ᵥ y :=
      hW.inv.posSemidef.dotProduct_mulVec_nonneg y
    by_cases hx0 : x = 0
    · have hy0 : y ≠ 0 := fun hy ↦ hz (by rw [hdecomp, hx0, hy]; ext (i | j) <;> rfl)
      linarith [hW.inv.dotProduct_mulVec_pos hy0]
    · linarith [hAW.dotProduct_mulVec_pos hx0]

/-- Invertibility of `mrdPrecond A B W` when `augmentedLeadingBlock A B W` and `W` are units. -/
theorem isUnit_mrdPrecond {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    {A : Matrix n n ℝ} {B : Matrix m n ℝ} {W : Matrix m m ℝ}
    (hAW : IsUnit (augmentedLeadingBlock A B W)) (hW : IsUnit W) :
    IsUnit (mrdPrecond A B W) := by
  rw [mrdPrecond_def, isUnit_fromBlocks_zero₁₂]
  exact ⟨hAW, isUnit_nonsing_inv_iff.mpr hW⟩

/-- Explicit block inverse
`(mrdPrecond A B W)⁻¹ = fromBlocks (augmentedLeadingBlock A B W)⁻¹ 0 0 W`. -/
theorem mrdPrecond_inv_eq {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    {A : Matrix n n ℝ} {B : Matrix m n ℝ} {W : Matrix m m ℝ}
    (hAW : IsUnit (augmentedLeadingBlock A B W)) (hW : IsUnit W) :
    (mrdPrecond A B W)⁻¹ = Matrix.fromBlocks (augmentedLeadingBlock A B W)⁻¹ 0 0 W := by
  apply Matrix.inv_eq_left_inv
  rw [mrdPrecond_def, fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
    Matrix.nonsing_inv_mul _ ((augmentedLeadingBlock A B W).isUnit_iff_isUnit_det.mp hAW),
    Matrix.mul_nonsing_inv _ (W.isUnit_iff_isUnit_det.mp hW), fromBlocks_one]

end PreconditionerDef

/-! ### 2. Split Preconditioned Operator Blocks (`lem:wishlist`) -/

section SplitPreconditioner

/-- Leading block $\tilde{A} = A_W^{-1/2} A A_W^{-1/2}$ of the split preconditioned saddle-point
matrix. -/
noncomputable def splitPrecondLeadingBlock {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n]
    (A : Matrix n n ℝ) (B : Matrix m n ℝ) (W : Matrix m m ℝ) : Matrix n n ℝ :=
  (CFC.sqrt (augmentedLeadingBlock A B W))⁻¹ * A * (CFC.sqrt (augmentedLeadingBlock A B W))⁻¹

/-- Definitional expansion of `splitPrecondLeadingBlock`. -/
theorem splitPrecondLeadingBlock_def {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n]
    (A : Matrix n n ℝ) (B : Matrix m n ℝ) (W : Matrix m m ℝ) :
    splitPrecondLeadingBlock A B W =
      (CFC.sqrt (augmentedLeadingBlock A B W))⁻¹ * A *
        (CFC.sqrt (augmentedLeadingBlock A B W))⁻¹ := by
  rfl

/-- `invSqrt` form of `splitPrecondLeadingBlock` when `augmentedLeadingBlock A B W` is positive
definite. -/
theorem splitPrecondLeadingBlock_eq_invSqrt_mul {n m : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] {A : Matrix n n ℝ} {B : Matrix m n ℝ} {W : Matrix m m ℝ}
    (hAW : (augmentedLeadingBlock A B W).PosDef) :
    splitPrecondLeadingBlock A B W = hAW.invSqrt * A * hAW.invSqrt := by
  rw [splitPrecondLeadingBlock_def, hAW.invSqrt_def]

/-- Coupling block $\tilde{B} = W^{1/2} B A_W^{-1/2}$ of the split preconditioned saddle-point
matrix. -/
noncomputable def splitPrecondCouplingBlock {n m : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m]
    (A : Matrix n n ℝ) (B : Matrix m n ℝ) (W : Matrix m m ℝ) : Matrix m n ℝ :=
  CFC.sqrt W * B * (CFC.sqrt (augmentedLeadingBlock A B W))⁻¹

/-- Definitional expansion of `splitPrecondCouplingBlock`. -/
theorem splitPrecondCouplingBlock_def {n m : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m]
    (A : Matrix n n ℝ) (B : Matrix m n ℝ) (W : Matrix m m ℝ) :
    splitPrecondCouplingBlock A B W =
      CFC.sqrt W * B * (CFC.sqrt (augmentedLeadingBlock A B W))⁻¹ := by
  rfl

/-- `invSqrt` form of `splitPrecondCouplingBlock` when `augmentedLeadingBlock A B W` is positive
definite. -/
theorem splitPrecondCouplingBlock_eq_sqrt_mul_invSqrt {n m : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m] {A : Matrix n n ℝ} {B : Matrix m n ℝ} {W : Matrix m m ℝ}
    (hAW : (augmentedLeadingBlock A B W).PosDef) :
    splitPrecondCouplingBlock A B W = CFC.sqrt W * B * hAW.invSqrt := by
  rw [splitPrecondCouplingBlock_def, hAW.invSqrt_def]

/-- Split preconditioned saddle-point matrix `saddleMatrix A_tilde B_tilde`. -/
noncomputable def splitPrecondSaddleMatrix {n m : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m]
    (A : Matrix n n ℝ) (B : Matrix m n ℝ) (W : Matrix m m ℝ) :
    Matrix (n ⊕ m) (n ⊕ m) ℝ :=
  saddleMatrix (splitPrecondLeadingBlock A B W) (splitPrecondCouplingBlock A B W)

/-- Definitional expansion of `splitPrecondSaddleMatrix`. -/
theorem splitPrecondSaddleMatrix_def {n m : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m]
    (A : Matrix n n ℝ) (B : Matrix m n ℝ) (W : Matrix m m ℝ) :
    splitPrecondSaddleMatrix A B W =
      saddleMatrix (splitPrecondLeadingBlock A B W) (splitPrecondCouplingBlock A B W) := by
  rfl

private lemma splitPrecondSaddleMatrix_conj_eq {n m : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m] {A : Matrix n n ℝ} {B : Matrix m n ℝ} {W : Matrix m m ℝ}
    (hAW : (augmentedLeadingBlock A B W).PosDef) (hW : W.PosDef) :
    let D : Matrix (n ⊕ m) (n ⊕ m) ℝ := Matrix.fromBlocks hAW.invSqrt 0 0 (CFC.sqrt W)
    let D_inv : Matrix (n ⊕ m) (n ⊕ m) ℝ :=
      Matrix.fromBlocks (CFC.sqrt (augmentedLeadingBlock A B W)) 0 0 hW.invSqrt
    D * D_inv = 1 ∧ D_inv * D = 1 ∧ D * D = (mrdPrecond A B W)⁻¹ ∧
      D * splitPrecondSaddleMatrix A B W * D_inv = (mrdPrecond A B W)⁻¹ * saddleMatrix A B := by
  intro D D_inv
  have hsqrtW_symm : (CFC.sqrt W).IsSymm :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg W)).isHermitian.isSymm
  have hDD_inv : D * D_inv = 1 := by
    dsimp only [D, D_inv]
    rw [fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
      hAW.invSqrt_mul_sqrt, hW.sqrt_mul_invSqrt, fromBlocks_one]
  have hD_invD : D_inv * D = 1 := by
    dsimp only [D, D_inv]
    rw [fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
      hAW.sqrt_mul_invSqrt, hW.invSqrt_mul_sqrt, fromBlocks_one]
  have hDD_eq : D * D = (mrdPrecond A B W)⁻¹ := by
    rw [mrdPrecond_inv_eq hAW.isUnit hW.isUnit]
    dsimp only [D]
    rw [fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
      hAW.invSqrt_mul_invSqrt, CFC.sqrt_mul_sqrt_self W hW.posSemidef.nonneg]
  have hK_mid : D * saddleMatrix A B * D = splitPrecondSaddleMatrix A B W := by
    dsimp only [D]
    rw [splitPrecondSaddleMatrix_def, splitPrecondLeadingBlock_eq_invSqrt_mul hAW,
      splitPrecondCouplingBlock_eq_sqrt_mul_invSqrt hAW,
      saddleMatrix_eq_fromBlocks, saddleMatrix_eq_fromBlocks,
      fromBlocks_multiply, fromBlocks_multiply, Matrix.transpose_mul, Matrix.transpose_mul,
      hAW.isSymm_invSqrt.eq, hsqrtW_symm.eq]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.mul_assoc]
  have hsim : D * splitPrecondSaddleMatrix A B W * D_inv =
      (mrdPrecond A B W)⁻¹ * saddleMatrix A B := by
    calc D * splitPrecondSaddleMatrix A B W * D_inv
        = D * (D * saddleMatrix A B * D) * D_inv := by rw [hK_mid]
      _ = (D * D) * saddleMatrix A B * (D * D_inv) := by simp only [Matrix.mul_assoc]
      _ = (mrdPrecond A B W)⁻¹ * saddleMatrix A B := by
          rw [hDD_eq, hDD_inv, Matrix.mul_one]
  exact ⟨hDD_inv, hD_invD, hDD_eq, hsim⟩

/-- Congruence identity
`splitPrecondSaddleMatrix A B W = hMW.invSqrt * saddleMatrix A B * hMW.invSqrt` when
`augmentedLeadingBlock A B W`, `W`, and `mrdPrecond A B W` are positive definite. -/
theorem splitPrecondSaddleMatrix_eq_invSqrt_mul {n m : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m] {A : Matrix n n ℝ} {B : Matrix m n ℝ} {W : Matrix m m ℝ}
    (hAW : (augmentedLeadingBlock A B W).PosDef) (hW : W.PosDef)
    (hMW : (mrdPrecond A B W).PosDef) :
    splitPrecondSaddleMatrix A B W = hMW.invSqrt * saddleMatrix A B * hMW.invSqrt := by
  let D : Matrix (n ⊕ m) (n ⊕ m) ℝ := Matrix.fromBlocks hAW.invSqrt 0 0 (CFC.sqrt W)
  have hsqrtW_symm : (CFC.sqrt W).IsSymm :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg W)).isHermitian.isSymm
  have hD_symm : D.IsSymm := by
    dsimp only [D]
    rw [Matrix.IsSymm, fromBlocks_transpose, transpose_zero, transpose_zero,
      hAW.isSymm_invSqrt.eq, hsqrtW_symm.eq]
  have hD_herm : D.IsHermitian := by
    rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial, hD_symm.eq]
  have hD_psd : D.PosSemidef := by
    refine posSemidef_iff_dotProduct_mulVec.mpr ⟨hD_herm, fun z ↦ ?_⟩
    let x : n → ℝ := fun i ↦ z (Sum.inl i)
    let y : m → ℝ := fun j ↦ z (Sum.inr j)
    have hdecomp : z = Sum.elim x y := by ext (i | j) <;> rfl
    have hmul : D *ᵥ Sum.elim x y = Sum.elim (hAW.invSqrt *ᵥ x) (CFC.sqrt W *ᵥ y) := by
      ext (i | j) <;>
        simp [D, mulVec, dotProduct, Fintype.sum_sum_type, fromBlocks_apply₁₁,
          fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂]
    have hdot : star z ⬝ᵥ D *ᵥ z =
        star x ⬝ᵥ hAW.invSqrt *ᵥ x + star y ⬝ᵥ CFC.sqrt W *ᵥ y := by
      rw [hdecomp, hmul]
      simp [dotProduct, Fintype.sum_sum_type]
    rw [hdot]
    have hsqrtW_psd : (CFC.sqrt W).PosSemidef :=
      Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg W)
    exact add_nonneg (hAW.posDef_invSqrt.posSemidef.dotProduct_mulVec_nonneg x)
      (hsqrtW_psd.dotProduct_mulVec_nonneg y)
  have hDD_eq : D * D = (mrdPrecond A B W)⁻¹ :=
    (splitPrecondSaddleMatrix_conj_eq hAW hW).2.2.1
  have hD_eq_sqrt : D = CFC.sqrt (mrdPrecond A B W)⁻¹ := by
    symm
    exact (CFC.sqrt_eq_iff (mrdPrecond A B W)⁻¹ D
      (Matrix.nonneg_iff_posSemidef.mpr hMW.inv.posSemidef)
      (Matrix.nonneg_iff_posSemidef.mpr hD_psd)).mpr hDD_eq
  have hinv_sqrt_comm : CFC.sqrt (mrdPrecond A B W)⁻¹ = (CFC.sqrt (mrdPrecond A B W))⁻¹ := by
    have hsqrt_pos : (CFC.sqrt (mrdPrecond A B W)).PosDef :=
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (mrdPrecond A B W))).posDef_iff_isUnit.mpr
        (hMW.isStrictlyPositive.isUnit_cfcSqrt (mrdPrecond A B W))
    have hsq : (CFC.sqrt (mrdPrecond A B W))⁻¹ * (CFC.sqrt (mrdPrecond A B W))⁻¹ =
        (mrdPrecond A B W)⁻¹ := by
      calc (CFC.sqrt (mrdPrecond A B W))⁻¹ * (CFC.sqrt (mrdPrecond A B W))⁻¹
          = (CFC.sqrt (mrdPrecond A B W) * CFC.sqrt (mrdPrecond A B W))⁻¹ :=
            (Matrix.mul_inv_rev _ _).symm
        _ = (mrdPrecond A B W)⁻¹ := by
            rw [CFC.sqrt_mul_sqrt_self (mrdPrecond A B W) hMW.posSemidef.nonneg]
    exact (CFC.sqrt_eq_iff (mrdPrecond A B W)⁻¹ (CFC.sqrt (mrdPrecond A B W))⁻¹
      (Matrix.nonneg_iff_posSemidef.mpr hMW.inv.posSemidef)
      (Matrix.nonneg_iff_posSemidef.mpr hsqrt_pos.inv.posSemidef)).mpr hsq
  have hD_invSqrt : hMW.invSqrt = D := by
    rw [hMW.invSqrt_def, ← hinv_sqrt_comm, ← hD_eq_sqrt]
  rw [hD_invSqrt, splitPrecondSaddleMatrix_def, splitPrecondLeadingBlock_eq_invSqrt_mul hAW,
    splitPrecondCouplingBlock_eq_sqrt_mul_invSqrt hAW]
  dsimp only [D]
  rw [saddleMatrix_eq_fromBlocks, saddleMatrix_eq_fromBlocks,
    fromBlocks_multiply, fromBlocks_multiply, Matrix.transpose_mul, Matrix.transpose_mul,
    hAW.isSymm_invSqrt.eq, hsqrtW_symm.eq]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.mul_assoc]

private lemma splitPrecondLeadingBlock_isIdempotentElem {n m : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] {A : Matrix n n ℝ} {B : Matrix m n ℝ} {W : Matrix m m ℝ}
    (hB : B.HasFullRowRank)
    (hnull : Module.finrank ℝ (LinearMap.ker A.mulVecLin) = Fintype.card m)
    (hW : W.PosDef) (hAW : (augmentedLeadingBlock A B W).PosDef) :
    IsIdempotentElem (splitPrecondLeadingBlock A B W) := by
  classical
  have hA_rank : A.rank = Fintype.card n - Fintype.card m :=
    rank_eq_card_sub_of_finrank_ker_eq hB hnull
  have hB_rank : B.rank = Fintype.card m := finrank_range_of_hasFullRowRank hB
  have hBT_rank : Bᵀ.rank = Fintype.card m := by rw [rank_transpose, hB_rank]
  have hWB_rank : (W * B).rank = Fintype.card m := by
    rw [rank_mul_eq_right_of_isUnit_det W B (W.isUnit_iff_isUnit_det.mp hW.isUnit), hB_rank]
  have hcard : Fintype.card m ≤ Fintype.card n := card_le_of_hasFullRowRank hB
  have hBWB_rank : (Bᵀ * W * B).rank = Fintype.card n - (Fintype.card n - Fintype.card m) := by
    rw [Matrix.mul_assoc, rank_mul_eq_right_of_rank_eq_card Bᵀ (W * B) hBT_rank, hWB_rank]
    omega
  have hproj : IsIdempotentElem (A * (augmentedLeadingBlock A B W)⁻¹) := by
    rw [augmentedLeadingBlock_def]
    exact isIdempotentElem_mul_inv_add_right hA_rank hBWB_rank
      (by simpa only [augmentedLeadingBlock_def] using hAW.isUnit)
  have hS_inv : (augmentedLeadingBlock A B W)⁻¹ * augmentedLeadingBlock A B W = 1 :=
    Matrix.nonsing_inv_mul _ ((augmentedLeadingBlock A B W).isUnit_iff_isUnit_det.mp hAW.isUnit)
  have hASinvA : A * ((augmentedLeadingBlock A B W)⁻¹ * A) = A := by
    calc A * ((augmentedLeadingBlock A B W)⁻¹ * A)
        = (A * (augmentedLeadingBlock A B W)⁻¹) *
            (A * ((augmentedLeadingBlock A B W)⁻¹ * augmentedLeadingBlock A B W)) := by
          rw [hS_inv, Matrix.mul_one, Matrix.mul_assoc]
      _ = ((A * (augmentedLeadingBlock A B W)⁻¹) *
            (A * (augmentedLeadingBlock A B W)⁻¹)) * augmentedLeadingBlock A B W := by
          simp only [Matrix.mul_assoc]
      _ = A := by rw [hproj.eq, Matrix.mul_assoc, hS_inv, Matrix.mul_one]
  rw [IsIdempotentElem, splitPrecondLeadingBlock_eq_invSqrt_mul hAW]
  calc (hAW.invSqrt * A * hAW.invSqrt) * (hAW.invSqrt * A * hAW.invSqrt)
      = hAW.invSqrt * (A * ((hAW.invSqrt * hAW.invSqrt) * A)) * hAW.invSqrt := by
        simp only [Matrix.mul_assoc]
    _ = hAW.invSqrt * A * hAW.invSqrt := by rw [hAW.invSqrt_mul_invSqrt, hASinvA]

private lemma splitPrecondCouplingBlock_mul_transpose {n m : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m] {A : Matrix n n ℝ} {B : Matrix m n ℝ} {W : Matrix m m ℝ}
    (hA : A.PosSemidef) (hB : B.HasFullRowRank)
    (hker : Disjoint (LinearMap.ker A.mulVecLin) (LinearMap.ker B.mulVecLin))
    (hnull : Module.finrank ℝ (LinearMap.ker A.mulVecLin) = Fintype.card m)
    (hW : W.PosDef) (hAW : (augmentedLeadingBlock A B W).PosDef) :
    splitPrecondCouplingBlock A B W * (splitPrecondCouplingBlock A B W)ᵀ = 1 := by
  have hsqrtW_symm : (CFC.sqrt W).IsSymm :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg W)).isHermitian.isSymm
  have hschur : B * (augmentedLeadingBlock A B W)⁻¹ * Bᵀ = W⁻¹ :=
    mul_inv_augmentedLeadingBlock_mul_transpose hA.isHermitian.isSymm hB hker hnull hW.isUnit
  rw [splitPrecondCouplingBlock_eq_sqrt_mul_invSqrt hAW, Matrix.transpose_mul, Matrix.transpose_mul,
    hAW.isSymm_invSqrt.eq, hsqrtW_symm.eq]
  calc (CFC.sqrt W * B * hAW.invSqrt) * (hAW.invSqrt * (Bᵀ * CFC.sqrt W))
      = CFC.sqrt W * (B * (hAW.invSqrt * hAW.invSqrt) * Bᵀ) * CFC.sqrt W := by
        simp only [Matrix.mul_assoc]
    _ = CFC.sqrt W * (hW.invSqrt * hW.invSqrt) * CFC.sqrt W := by
        rw [hAW.invSqrt_mul_invSqrt, hschur, hW.invSqrt_mul_invSqrt]
    _ = (CFC.sqrt W * hW.invSqrt) * (hW.invSqrt * CFC.sqrt W) := by simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hW.sqrt_mul_invSqrt, hW.invSqrt_mul_sqrt, Matrix.one_mul]

private lemma splitPrecondLeadingBlock_mul_couplingBlock_transpose {n m : Type*}
    [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    {A : Matrix n n ℝ} {B : Matrix m n ℝ} {W : Matrix m m ℝ}
    (hA : A.PosSemidef) (hB : B.HasFullRowRank)
    (hker : Disjoint (LinearMap.ker A.mulVecLin) (LinearMap.ker B.mulVecLin))
    (hnull : Module.finrank ℝ (LinearMap.ker A.mulVecLin) = Fintype.card m)
    (hW : W.PosDef) (hAW : (augmentedLeadingBlock A B W).PosDef) :
    splitPrecondLeadingBlock A B W * (splitPrecondCouplingBlock A B W)ᵀ = 0 := by
  have hsqrtW_symm : (CFC.sqrt W).IsSymm :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg W)).isHermitian.isSymm
  have hnull_schur : A * (augmentedLeadingBlock A B W)⁻¹ * Bᵀ = 0 :=
    mul_inv_augmentedLeadingBlock_mul_transpose_eq_zero
      hA.isHermitian.isSymm hB hker hnull hW.isUnit
  rw [splitPrecondLeadingBlock_eq_invSqrt_mul hAW,
    splitPrecondCouplingBlock_eq_sqrt_mul_invSqrt hAW,
    Matrix.transpose_mul, Matrix.transpose_mul, hAW.isSymm_invSqrt.eq, hsqrtW_symm.eq]
  calc (hAW.invSqrt * A * hAW.invSqrt) * (hAW.invSqrt * (Bᵀ * CFC.sqrt W))
      = hAW.invSqrt * (A * (hAW.invSqrt * hAW.invSqrt) * Bᵀ) * CFC.sqrt W := by
        simp only [Matrix.mul_assoc]
    _ = 0 := by rw [hAW.invSqrt_mul_invSqrt, hnull_schur, Matrix.mul_zero, Matrix.zero_mul]

/-- **Spectral and orthogonality properties of the split preconditioned blocks**: when
`A.PosSemidef`, `B.HasFullRowRank`, `ker(A) ∩ ker(B) = {0}`, `nullity(A) = m`, and `W.PosDef`:
(i) `A_tilde` is idempotent and every nonzero eigenvalue of `A_tilde` equals `1`;
(ii) `B_tilde * B_tildeᵀ = 1` and all `m` singular values of `B_tilde` equal `1`;
(iii) `A_tilde * B_tildeᵀ = 0` and `range(A_tilde)` is orthogonal to `range(B_tildeᵀ)`. -/
theorem splitPrecondBlocks_wishlist {n m : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m] {A : Matrix n n ℝ} {B : Matrix m n ℝ} {W : Matrix m m ℝ}
    (hA : A.PosSemidef) (hB : B.HasFullRowRank)
    (hker : Disjoint (LinearMap.ker A.mulVecLin) (LinearMap.ker B.mulVecLin))
    (hnull : Module.finrank ℝ (LinearMap.ker A.mulVecLin) = Fintype.card m)
    (hW : W.PosDef) :
    let A_tilde := splitPrecondLeadingBlock A B W
    let B_tilde := splitPrecondCouplingBlock A B W
    IsIdempotentElem A_tilde ∧
      (∀ μ : ℝ, μ ≠ 0 → (∃ v ≠ 0, A_tilde *ᵥ v = μ • v) → μ = 1) ∧
      B_tilde * B_tildeᵀ = 1 ∧
      (∀ i < Fintype.card m, B_tilde.toEuclideanLin.singularValues i = 1) ∧
      A_tilde * B_tildeᵀ = 0 ∧
      LinearMap.range A_tilde.toEuclideanLin ⟂ LinearMap.range B_tildeᵀ.toEuclideanLin := by
  intro A_tilde B_tilde
  have hAW : (augmentedLeadingBlock A B W).PosDef :=
    posDef_augmentedLeadingBlock_of_posDef hA hW hker
  have hidem := splitPrecondLeadingBlock_isIdempotentElem hB hnull hW hAW
  have hBBT := splitPrecondCouplingBlock_mul_transpose hA hB hker hnull hW hAW
  have hABT := splitPrecondLeadingBlock_mul_couplingBlock_transpose hA hB hker hnull hW hAW
  have heig1 : ∀ μ : ℝ, μ ≠ 0 → (∃ v ≠ 0, A_tilde *ᵥ v = μ • v) → μ = 1 := by
    rintro μ hμ ⟨v, hv, hev⟩
    have hquad : (μ * μ - μ) • v = 0 := by
      calc (μ * μ - μ) • v = μ • (μ • v) - μ • v := by rw [sub_smul, mul_smul]
        _ = μ • (A_tilde *ᵥ v) - A_tilde *ᵥ v := by rw [hev]
        _ = A_tilde *ᵥ (μ • v) - A_tilde *ᵥ v := by rw [mulVec_smul]
        _ = (A_tilde * A_tilde) *ᵥ v - A_tilde *ᵥ v := by rw [← hev, ← mulVec_mulVec]
        _ = 0 := by rw [hidem.eq, sub_self]
    have hfac : μ * (μ - 1) = 0 := by
      have h0 := (smul_eq_zero.mp hquad).resolve_right hv
      linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hμ)
  have hsing : ∀ i < Fintype.card m, B_tilde.toEuclideanLin.singularValues i = 1 :=
    fun i hi ↦ singularValues_eq_one_of_mul_transpose_eq_one hBBT hi
  have hortho : LinearMap.range A_tilde.toEuclideanLin ⟂
      LinearMap.range B_tildeᵀ.toEuclideanLin := by
    rw [Submodule.isOrtho_iff_inner_eq]
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    have hSymmAt : A_tilde.toEuclideanLin.IsSymmetric := by
      rw [show A_tilde = hAW.invSqrt * A * hAW.invSqrt from
        splitPrecondLeadingBlock_eq_invSqrt_mul hAW]
      exact isSymmetric_toEuclideanLin_of_isSymm
        (hAW.isSymm_invSqrt_mul_mul_invSqrt hA.isHermitian.isSymm)
    have hcomp : A_tilde.toEuclideanLin (B_tildeᵀ.toEuclideanLin y) = 0 := by
      apply WithLp.ofLp_injective 2
      dsimp only [A_tilde, B_tilde]
      simp only [toLpLin_apply, Matrix.mulVec_mulVec, hABT, zero_mulVec, WithLp.ofLp_zero]
    rw [hSymmAt x _, hcomp, inner_zero_right]
  exact ⟨hidem, heig1, hBBT, hsing, hABT, hortho⟩

end SplitPreconditioner

/-! ### 3. Characteristic Polynomial and Eigenvalues (`prop:gs07`) -/

section PreconditionedSpectrum

private lemma splitPrecondSaddleMatrix_spectral_counts {n m : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m] {A : Matrix n n ℝ} {B : Matrix m n ℝ} {W : Matrix m m ℝ}
    (hA : A.PosSemidef) (hB : B.HasFullRowRank)
    (hker : Disjoint (LinearMap.ker A.mulVecLin) (LinearMap.ker B.mulVecLin))
    (hnull : Module.finrank ℝ (LinearMap.ker A.mulVecLin) = Fintype.card m)
    (hW : W.PosDef) :
    ∃ hKt_herm : (splitPrecondSaddleMatrix A B W).IsHermitian,
      (∀ i : n ⊕ m, hKt_herm.eigenvalues i = 1 ∨ hKt_herm.eigenvalues i = -1) ∧
      (Finset.univ.filter fun i : n ⊕ m ↦ hKt_herm.eigenvalues i = 1).card = Fintype.card n ∧
      (Finset.univ.filter fun i : n ⊕ m ↦ ¬ hKt_herm.eigenvalues i = 1).card =
        Fintype.card m := by
  have hAW : (augmentedLeadingBlock A B W).PosDef :=
    posDef_augmentedLeadingBlock_of_posDef hA hW hker
  set A_tilde := splitPrecondLeadingBlock A B W
  set B_tilde := splitPrecondCouplingBlock A B W
  set K_tilde := splitPrecondSaddleMatrix A B W
  obtain ⟨hidem, -, hBBT, -, hABT, -⟩ :=
    splitPrecondBlocks_wishlist hA hB hker hnull hW
  have hA_symm : A.IsSymm := hA.isHermitian.isSymm
  have hsqrtW_symm : (CFC.sqrt W).IsSymm :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg W)).isHermitian.isSymm
  have hAt_eq : A_tilde = hAW.invSqrt * A * hAW.invSqrt :=
    splitPrecondLeadingBlock_eq_invSqrt_mul hAW
  have hBt_eq : B_tilde = CFC.sqrt W * B * hAW.invSqrt :=
    splitPrecondCouplingBlock_eq_sqrt_mul_invSqrt hAW
  have hAt_symm : A_tilde.IsSymm := by
    rw [hAt_eq]
    exact hAW.isSymm_invSqrt_mul_mul_invSqrt hA_symm
  have hAt_herm : A_tilde.IsHermitian := by
    rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial, hAt_symm.eq]
  have hKt_symm : K_tilde.IsSymm := isSymm_saddleMatrix hAt_symm B_tilde
  have hKt_herm : K_tilde.IsHermitian := by
    rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial, hKt_symm.eq]
  have hsum_id : A_tilde + B_tildeᵀ * B_tilde = 1 := by
    rw [hAt_eq, hBt_eq, Matrix.transpose_mul, Matrix.transpose_mul,
      hAW.isSymm_invSqrt.eq, hsqrtW_symm.eq]
    calc hAW.invSqrt * A * hAW.invSqrt +
            (hAW.invSqrt * (Bᵀ * CFC.sqrt W)) * (CFC.sqrt W * B * hAW.invSqrt)
        = hAW.invSqrt * (A + Bᵀ * (CFC.sqrt W * CFC.sqrt W) * B) * hAW.invSqrt := by
          simp only [Matrix.mul_assoc, Matrix.add_mul, Matrix.mul_add]
      _ = 1 := by
          rw [CFC.sqrt_mul_sqrt_self W hW.posSemidef.nonneg,
            ← augmentedLeadingBlock_def, hAW.invSqrt_mul_self_mul_invSqrt]
  have hBAt : B_tilde * A_tilde = 0 := by
    calc B_tilde * A_tilde = (A_tilde * B_tildeᵀ)ᵀ := by
          rw [transpose_mul, transpose_transpose, hAt_symm.eq]
      _ = 0 := by rw [hABT, transpose_zero]
  have hKt_sq : K_tilde * K_tilde = 1 := by
    dsimp only [K_tilde]
    rw [splitPrecondSaddleMatrix_def, saddleMatrix_eq_fromBlocks, fromBlocks_multiply,
      ← fromBlocks_one]
    congr 1
    · rw [hidem.eq, hsum_id]
    · rw [Matrix.mul_zero, add_zero, hABT]
    · rw [Matrix.zero_mul, add_zero, hBAt]
    · rw [Matrix.zero_mul, add_zero, hBBT]
  have hKt_eigs : ∀ i : n ⊕ m,
      hKt_herm.eigenvalues i = 1 ∨ hKt_herm.eigenvalues i = -1 :=
    eigenvalues_sq_eq_one_of_mul_self_eq_one hKt_herm hKt_sq
  have hAt_rank : A_tilde.rank = Fintype.card n - Fintype.card m := by
    rw [hAt_eq, rank_mul_eq_left_of_isUnit_det hAW.invSqrt (hAW.invSqrt * A)
        (hAW.invSqrt.isUnit_iff_isUnit_det.mp hAW.isUnit_invSqrt),
      rank_mul_eq_right_of_isUnit_det hAW.invSqrt A
        (hAW.invSqrt.isUnit_iff_isUnit_det.mp hAW.isUnit_invSqrt),
      rank_eq_card_sub_of_finrank_ker_eq hB hnull]
  have hAt_trace : A_tilde.trace = (Fintype.card n : ℝ) - (Fintype.card m : ℝ) := by
    rw [trace_eq_rank_of_isIdempotentElem hAt_herm hidem, hAt_rank,
      Nat.cast_sub (card_le_of_hasFullRowRank hB)]
  have hKt_trace : K_tilde.trace = A_tilde.trace := by
    change (saddleMatrix A_tilde B_tilde).trace = A_tilde.trace
    rw [saddleMatrix_eq_fromBlocks]
    simp [Matrix.trace, Fintype.sum_sum_type]
  let sPos : Finset (n ⊕ m) := Finset.univ.filter fun i ↦ hKt_herm.eigenvalues i = 1
  let sNeg : Finset (n ⊕ m) := Finset.univ.filter fun i ↦ ¬ hKt_herm.eigenvalues i = 1
  have hs_sum : sPos.card + sNeg.card = Fintype.card n + Fintype.card m := by
    have hpart := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (n ⊕ m))) (fun i ↦ hKt_herm.eigenvalues i = 1)
    simpa [sPos, sNeg, Fintype.card_sum] using hpart
  have hKt_trace_card :
      (sPos.card : ℝ) - (sNeg.card : ℝ) = (Fintype.card n : ℝ) - (Fintype.card m : ℝ) := by
    rw [← hAt_trace, ← hKt_trace, trace_eq_sum_eigenvalues hKt_herm,
      ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ hKt_herm.eigenvalues i = 1)]
    have hsumPos : ∑ i ∈ sPos, hKt_herm.eigenvalues i = (sPos.card : ℝ) := by
      have : ∀ i ∈ sPos, hKt_herm.eigenvalues i = 1 := fun i hi ↦ (Finset.mem_filter.mp hi).2
      rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hsumNeg : ∑ i ∈ sNeg, hKt_herm.eigenvalues i = -(sNeg.card : ℝ) := by
      have : ∀ i ∈ sNeg, hKt_herm.eigenvalues i = -1 := fun i hi ↦
        (hKt_eigs i).resolve_left (Finset.mem_filter.mp hi).2
      rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul, mul_neg_one]
    rw [show (Finset.univ.filter fun i ↦ hKt_herm.eigenvalues i = 1) = sPos from rfl,
      show (Finset.univ.filter fun i ↦ ¬ hKt_herm.eigenvalues i = 1) = sNeg from rfl,
      hsumPos, hsumNeg]
    ring
  have hs_int :
      (sPos.card : ℤ) - (sNeg.card : ℤ) = (Fintype.card n : ℤ) - (Fintype.card m : ℤ) := by
    exact_mod_cast hKt_trace_card
  have hsPos_card : sPos.card = Fintype.card n := by omega
  have hsNeg_card : sNeg.card = Fintype.card m := by omega
  exact ⟨hKt_herm, hKt_eigs, hsPos_card, hsNeg_card⟩

/-- **Characteristic polynomial of the preconditioned saddle-point operator**: when
`A.PosSemidef`, `B.HasFullRowRank`, `ker(A) ∩ ker(B) = {0}`, `nullity(A) = m`, and `W.PosDef`,
`((mrdPrecond A B W)⁻¹ * saddleMatrix A B).charpoly = (X - 1) ^ card n * (X + 1) ^ card m`. -/
theorem charpoly_mrdPrecond_inv_mul_saddleMatrix {n m : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m] {A : Matrix n n ℝ} {B : Matrix m n ℝ} {W : Matrix m m ℝ}
    (hA : A.PosSemidef) (hB : B.HasFullRowRank)
    (hker : Disjoint (LinearMap.ker A.mulVecLin) (LinearMap.ker B.mulVecLin))
    (hnull : Module.finrank ℝ (LinearMap.ker A.mulVecLin) = Fintype.card m)
    (hW : W.PosDef) :
    ((mrdPrecond A B W)⁻¹ * saddleMatrix A B).charpoly =
      (Polynomial.X - 1) ^ Fintype.card n * (Polynomial.X + 1) ^ Fintype.card m := by
  have hAW : (augmentedLeadingBlock A B W).PosDef :=
    posDef_augmentedLeadingBlock_of_posDef hA hW hker
  let D : Matrix (n ⊕ m) (n ⊕ m) ℝ := Matrix.fromBlocks hAW.invSqrt 0 0 (CFC.sqrt W)
  let D_inv : Matrix (n ⊕ m) (n ⊕ m) ℝ :=
    Matrix.fromBlocks (CFC.sqrt (augmentedLeadingBlock A B W)) 0 0 hW.invSqrt
  obtain ⟨hDD_inv, hD_invD, -, hsim⟩ := splitPrecondSaddleMatrix_conj_eq hAW hW
  let uD : (Matrix (n ⊕ m) (n ⊕ m) ℝ)ˣ := ⟨D, D_inv, hDD_inv, hD_invD⟩
  have hinv_eq : (uD : Matrix (n ⊕ m) (n ⊕ m) ℝ)⁻¹ = D_inv := Matrix.inv_eq_left_inv hD_invD
  have hchar_sim : ((mrdPrecond A B W)⁻¹ * saddleMatrix A B).charpoly =
      (splitPrecondSaddleMatrix A B W).charpoly := by
    rw [← hsim]
    change (D * splitPrecondSaddleMatrix A B W * D_inv).charpoly = _
    rw [← hinv_eq]
    exact Matrix.charpoly_units_conj uD (splitPrecondSaddleMatrix A B W)
  obtain ⟨hKt_herm, hKt_eigs, hsPos_card, hsNeg_card⟩ :=
    splitPrecondSaddleMatrix_spectral_counts hA hB hker hnull hW
  let sPos : Finset (n ⊕ m) := Finset.univ.filter fun i ↦ hKt_herm.eigenvalues i = 1
  let sNeg : Finset (n ⊕ m) := Finset.univ.filter fun i ↦ ¬ hKt_herm.eigenvalues i = 1
  rw [hchar_sim, hKt_herm.charpoly_eq,
    ← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i ↦ hKt_herm.eigenvalues i = 1)]
  simp only [RCLike.ofReal_real_eq_id, id_eq]
  have hprodPos :
      ∏ i ∈ sPos, (Polynomial.X - Polynomial.C (hKt_herm.eigenvalues i)) =
        (Polynomial.X - 1) ^ Fintype.card n := by
    have : ∀ i ∈ sPos,
        Polynomial.X - Polynomial.C (hKt_herm.eigenvalues i) = Polynomial.X - 1 := by
      intro i hi
      rw [(Finset.mem_filter.mp hi).2, map_one]
    rw [Finset.prod_congr rfl this, Finset.prod_const, hsPos_card]
  have hprodNeg :
      ∏ i ∈ sNeg, (Polynomial.X - Polynomial.C (hKt_herm.eigenvalues i)) =
        (Polynomial.X + 1) ^ Fintype.card m := by
    have : ∀ i ∈ sNeg,
        Polynomial.X - Polynomial.C (hKt_herm.eigenvalues i) = Polynomial.X + 1 := by
      intro i hi
      rw [(hKt_eigs i).resolve_left (Finset.mem_filter.mp hi).2, map_neg, map_one, sub_neg_eq_add]
    rw [Finset.prod_congr rfl this, Finset.prod_const, hsNeg_card]
  change (∏ i ∈ sPos, (Polynomial.X - Polynomial.C (hKt_herm.eigenvalues i))) *
      (∏ i ∈ sNeg, (Polynomial.X - Polynomial.C (hKt_herm.eigenvalues i))) =
    (Polynomial.X - 1) ^ Fintype.card n * (Polynomial.X + 1) ^ Fintype.card m
  rw [hprodPos, hprodNeg]

/-- **Distinct eigenvalues and multiplicities of `(mrdPrecond A B W)⁻¹ * saddleMatrix A B`**:
when `A.PosSemidef`, `B.HasFullRowRank`, `ker(A) ∩ ker(B) = {0}`, `nullity(A) = m`, and `W.PosDef`,
the preconditioned matrix has two distinct eigenvalues `1` and `-1` with algebraic and geometric
multiplicities `Fintype.card n` and `Fintype.card m` respectively. -/
theorem mrdPrecond_inv_mul_saddleMatrix_eigs {n m : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m] {A : Matrix n n ℝ} {B : Matrix m n ℝ} {W : Matrix m m ℝ}
    (hA : A.PosSemidef) (hB : B.HasFullRowRank)
    (hker : Disjoint (LinearMap.ker A.mulVecLin) (LinearMap.ker B.mulVecLin))
    (hnull : Module.finrank ℝ (LinearMap.ker A.mulVecLin) = Fintype.card m)
    (hW : W.PosDef) :
    let T := (mrdPrecond A B W)⁻¹ * saddleMatrix A B
    (1 : ℝ) ≠ -1 ∧
      T.charpoly.rootMultiplicity 1 = Fintype.card n ∧
      T.charpoly.rootMultiplicity (-1) = Fintype.card m ∧
      Module.finrank ℝ (Module.End.eigenspace T.mulVecLin 1) = Fintype.card n ∧
      Module.finrank ℝ (Module.End.eigenspace T.mulVecLin (-1)) = Fintype.card m := by
  intro T
  have hdist : (1 : ℝ) ≠ -1 := by norm_num
  have hchar := charpoly_mrdPrecond_inv_mul_saddleMatrix hA hB hker hnull hW
  have hp_ne : ∀ (a : ℝ) (r : ℕ), (Polynomial.X - Polynomial.C a) ^ r ≠ 0 :=
    fun a r ↦ pow_ne_zero r (Polynomial.X_sub_C_ne_zero a)
  have hX_add_one : (Polynomial.X + 1 : Polynomial ℝ) = Polynomial.X - Polynomial.C (-1) := by
    rw [map_neg, map_one, sub_neg_eq_add]
  have hX_sub_one : (Polynomial.X - 1 : Polynomial ℝ) = Polynomial.X - Polynomial.C 1 := by
    rw [map_one]
  have hrm_self : ∀ (a : ℝ) (r : ℕ),
      ((Polynomial.X - Polynomial.C a) ^ r).rootMultiplicity a = r :=
    fun a r ↦ Polynomial.rootMultiplicity_X_sub_C_pow a r
  have hrm_other : ∀ (a b : ℝ) (r : ℕ), a ≠ b →
      ((Polynomial.X - Polynomial.C a) ^ r).rootMultiplicity b = 0 := by
    intro a b r hab
    refine Polynomial.rootMultiplicity_eq_zero ?_
    simp only [Polynomial.IsRoot.def, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C]
    exact pow_ne_zero r (sub_ne_zero.mpr hab.symm)
  have hprod_ne : ((Polynomial.X - Polynomial.C (1 : ℝ)) ^ Fintype.card n *
      (Polynomial.X - Polynomial.C (-1)) ^ Fintype.card m) ≠ 0 :=
    mul_ne_zero (hp_ne _ _) (hp_ne _ _)
  have hchar' : T.charpoly = (Polynomial.X - Polynomial.C (1 : ℝ)) ^ Fintype.card n *
      (Polynomial.X - Polynomial.C (-1)) ^ Fintype.card m := by
    dsimp only [T]
    rw [hchar, hX_add_one, hX_sub_one]
  have halg1 : T.charpoly.rootMultiplicity 1 = Fintype.card n := by
    rw [hchar', Polynomial.rootMultiplicity_mul hprod_ne, hrm_self,
      hrm_other (-1) 1 _ hdist.symm, add_zero]
  have halg_neg1 : T.charpoly.rootMultiplicity (-1) = Fintype.card m := by
    rw [hchar', Polynomial.rootMultiplicity_mul hprod_ne,
      hrm_other 1 (-1) _ hdist, hrm_self, zero_add]
  have hAW : (augmentedLeadingBlock A B W).PosDef :=
    posDef_augmentedLeadingBlock_of_posDef hA hW hker
  set K_tilde := splitPrecondSaddleMatrix A B W
  let D : Matrix (n ⊕ m) (n ⊕ m) ℝ := Matrix.fromBlocks hAW.invSqrt 0 0 (CFC.sqrt W)
  let D_inv : Matrix (n ⊕ m) (n ⊕ m) ℝ :=
    Matrix.fromBlocks (CFC.sqrt (augmentedLeadingBlock A B W)) 0 0 hW.invSqrt
  obtain ⟨hDD_inv, hD_invD, -, hsim⟩ := splitPrecondSaddleMatrix_conj_eq hAW hW
  obtain ⟨hKt_herm, hKt_eigs, hsPos_card, hsNeg_card⟩ :=
    splitPrecondSaddleMatrix_spectral_counts hA hB hker hnull hW
  let e : (n ⊕ m → ℝ) ≃ₗ[ℝ] (n ⊕ m → ℝ) :=
    { toFun := fun v ↦ D *ᵥ v
      map_add' := fun u v ↦ mulVec_add D u v
      map_smul' := fun c v ↦ mulVec_smul D c v
      invFun := fun v ↦ D_inv *ᵥ v
      left_inv := fun v ↦ by dsimp only; rw [mulVec_mulVec, hD_invD, one_mulVec]
      right_inv := fun v ↦ by dsimp only; rw [mulVec_mulVec, hDD_inv, one_mulVec] }
  have he_conj : ∀ v : n ⊕ m → ℝ, T.mulVecLin (e v) = e (K_tilde.mulVecLin v) := fun v ↦ by
    change T *ᵥ (D *ᵥ v) = D *ᵥ (K_tilde *ᵥ v)
    calc T *ᵥ (D *ᵥ v) = (T * D) *ᵥ v := by rw [mulVec_mulVec]
      _ = ((D * K_tilde * D_inv) * D) *ᵥ v := by rw [hsim]
      _ = (D * K_tilde * (D_inv * D)) *ᵥ v := by simp only [Matrix.mul_assoc]
      _ = D *ᵥ (K_tilde *ᵥ v) := by rw [hD_invD, Matrix.mul_one, mulVec_mulVec]
  have heigenspace_eq : ∀ μ : ℝ,
      Module.finrank ℝ (Module.End.eigenspace T.mulVecLin μ) =
        Module.finrank ℝ (Module.End.eigenspace K_tilde.mulVecLin μ) := by
    intro μ
    let f : Module.End.eigenspace K_tilde.mulVecLin μ ≃ₗ[ℝ]
        Module.End.eigenspace T.mulVecLin μ :=
      { toFun := fun v ↦ ⟨e v.1, by
          have hv := Module.End.mem_eigenspace_iff.mp v.2
          rw [Module.End.mem_eigenspace_iff, he_conj, hv, map_smul]⟩
        map_add' := fun u v ↦ Subtype.ext (e.map_add u.1 v.1)
        map_smul' := fun c v ↦ Subtype.ext (e.map_smul c v.1)
        invFun := fun v ↦ ⟨e.symm v.1, by
          have hv := Module.End.mem_eigenspace_iff.mp v.2
          rw [Module.End.mem_eigenspace_iff]
          apply e.injective
          rw [← he_conj, e.apply_symm_apply, hv, map_smul, e.apply_symm_apply]⟩
        left_inv := fun v ↦ Subtype.ext (e.symm_apply_apply v.1)
        right_inv := fun v ↦ Subtype.ext (e.apply_symm_apply v.1) }
    exact f.symm.finrank_eq
  let bKt : Module.Basis (n ⊕ m) ℝ (n ⊕ m → ℝ) :=
    hKt_herm.eigenvectorBasis.toBasis.map (WithLp.linearEquiv 2 ℝ (n ⊕ m → ℝ))
  have hbKt_apply : ∀ i : n ⊕ m,
      K_tilde.mulVecLin (bKt i) = (hKt_herm.eigenvalues i) • bKt i := by
    intro i
    change K_tilde *ᵥ ⇑(hKt_herm.eigenvectorBasis i) =
      (hKt_herm.eigenvalues i) • ⇑(hKt_herm.eigenvectorBasis i)
    exact hKt_herm.mulVec_eigenvectorBasis i
  have hfinrank_Kt : ∀ μ : ℝ,
      Module.finrank ℝ (Module.End.eigenspace K_tilde.mulVecLin μ) =
        (Finset.univ.filter fun i : n ⊕ m ↦ hKt_herm.eigenvalues i = μ).card := by
    intro μ
    have hcard_eq : Nat.card {i : n ⊕ m // hKt_herm.eigenvalues i = μ} =
        (Finset.univ.filter fun i : n ⊕ m ↦ hKt_herm.eigenvalues i = μ).card := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    rw [bKt.finrank_eigenspace_eq_card hbKt_apply μ, hcard_eq]
  have hgeom1 : Module.finrank ℝ (Module.End.eigenspace T.mulVecLin 1) = Fintype.card n := by
    rw [heigenspace_eq 1, hfinrank_Kt 1]
    exact hsPos_card
  have hgeom_neg1 :
      Module.finrank ℝ (Module.End.eigenspace T.mulVecLin (-1)) = Fintype.card m := by
    rw [heigenspace_eq (-1), hfinrank_Kt (-1)]
    have hsNeg_eq :
        (Finset.univ.filter fun i : n ⊕ m ↦ hKt_herm.eigenvalues i = -1) =
          Finset.univ.filter fun i : n ⊕ m ↦ ¬ hKt_herm.eigenvalues i = 1 := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hni h1
        linarith [h1 ▸ hni]
      · intro hne
        exact (hKt_eigs i).resolve_left hne
    rw [hsNeg_eq]
    exact hsNeg_card
  exact ⟨hdist, halg1, halg_neg1, hgeom1, hgeom_neg1⟩

end PreconditionedSpectrum

/-! ### 4. Source Typographical Witness and Non-Vacuity -/

section Witnesses

/-- Concrete `Fin 2` / `Fin 1` witness verifying the typographical discrepancy in `bg22.tex`
(line 218), where the $(2,1)$ split preconditioned block is printed as $W^{1/2} B A_W^{1/2}$
instead of the intended $W^{1/2} B A_W^{-1/2}$ (`splitPrecondCouplingBlock A B W`). -/
theorem splitPrecondCouplingBlock_ne_sqrt_typo_witness :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (B : Matrix (Fin 1) (Fin 2) ℝ)
      (W : Matrix (Fin 1) (Fin 1) ℝ),
      A.PosSemidef ∧ B.HasFullRowRank ∧
        Disjoint (LinearMap.ker A.mulVecLin) (LinearMap.ker B.mulVecLin) ∧
        Module.finrank ℝ (LinearMap.ker A.mulVecLin) = Fintype.card (Fin 1) ∧
        W.PosDef ∧
        CFC.sqrt W * B * CFC.sqrt (augmentedLeadingBlock A B W) ≠
          splitPrecondCouplingBlock A B W := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal fun i ↦ if i = 0 then (1 : ℝ) else 0
  let B : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j = 1 then (1 : ℝ) else 0
  let W : Matrix (Fin 1) (Fin 1) ℝ := Matrix.diagonal fun _ ↦ (2 : ℝ)
  have hA : A.PosSemidef := PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hB : B.HasFullRowRank := by
    rw [hasFullRowRank_def]
    intro y
    refine ⟨fun j ↦ if j = 1 then y 0 else 0, ?_⟩
    ext i
    obtain rfl := Fin.eq_zero i
    change (B *ᵥ fun j ↦ if j = 1 then y 0 else 0) 0 = y 0
    simp [B, mulVec, dotProduct]
  have hker : Disjoint (LinearMap.ker A.mulVecLin) (LinearMap.ker B.mulVecLin) := by
    rw [Submodule.disjoint_def]
    intro x hxA hxB
    have hAx0 : (A *ᵥ x) 0 = 0 := congrFun (show A *ᵥ x = 0 from hxA) 0
    have hBx0 : (B *ᵥ x) 0 = 0 := congrFun (show B *ᵥ x = 0 from hxB) 0
    simp only [A, mulVec_diagonal, ↓reduceIte, one_mul] at hAx0
    simp only [B, mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply, Fin.isValue,
      zero_ne_one, ↓reduceIte, zero_mul, one_mul, zero_add] at hBx0
    ext i
    fin_cases i <;> simp [hAx0, hBx0]
  have hnull : Module.finrank ℝ (LinearMap.ker A.mulVecLin) = Fintype.card (Fin 1) := by
    let e : LinearMap.ker A.mulVecLin ≃ₗ[ℝ] ℝ :=
      { toFun := fun x ↦ x.1 1
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        invFun := fun c ↦ ⟨fun j ↦ if j = 1 then c else 0, by
          change A *ᵥ (fun j ↦ if j = 1 then c else 0) = 0
          ext i
          fin_cases i <;> simp [A, mulVec_diagonal]⟩
        left_inv := fun x ↦ Subtype.ext <| by
          have hAx0 : (A *ᵥ x.1) 0 = 0 := congrFun (show A *ᵥ x.1 = 0 from x.2) 0
          simp only [A, mulVec_diagonal, ↓reduceIte, one_mul] at hAx0
          ext i
          fin_cases i <;> simp [hAx0]
        right_inv := fun c ↦ by simp }
    rw [e.finrank_eq, Module.finrank_self, Fintype.card_fin]
  have hW : W.PosDef := PosDef.diagonal fun _ ↦ by norm_num
  have hAW : (augmentedLeadingBlock A B W).PosDef :=
    posDef_augmentedLeadingBlock_of_posDef hA hW hker
  have hAW_eq : augmentedLeadingBlock A B W =
      Matrix.diagonal fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else 2 := by
    rw [augmentedLeadingBlock_def]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A, B, W, Matrix.mul_apply]
  have hsqrtW_eq : CFC.sqrt W = Matrix.diagonal fun _ : Fin 1 ↦ Real.sqrt 2 := by
    have hdiag_psd : (Matrix.diagonal fun _ : Fin 1 ↦ Real.sqrt 2).PosSemidef :=
      PosSemidef.diagonal fun _ ↦ Real.sqrt_nonneg 2
    have hsq : (Matrix.diagonal fun _ : Fin 1 ↦ Real.sqrt 2) *
        (Matrix.diagonal fun _ : Fin 1 ↦ Real.sqrt 2) = W := by
      ext i j
      obtain rfl := Fin.eq_zero i
      obtain rfl := Fin.eq_zero j
      simp [W]
    exact (CFC.sqrt_eq_iff W (Matrix.diagonal fun _ : Fin 1 ↦ Real.sqrt 2)
      (Matrix.nonneg_iff_posSemidef.mpr hW.posSemidef)
      (Matrix.nonneg_iff_posSemidef.mpr hdiag_psd)).mpr hsq
  have hsqrtAW_eq : CFC.sqrt (augmentedLeadingBlock A B W) =
      Matrix.diagonal fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else Real.sqrt 2 := by
    have hdiag_psd :
        (Matrix.diagonal fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else Real.sqrt 2).PosSemidef :=
      PosSemidef.diagonal fun i ↦ by
        fin_cases i
        · norm_num
        · exact Real.sqrt_nonneg 2
    have hsq : (Matrix.diagonal fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else Real.sqrt 2) *
        (Matrix.diagonal fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else Real.sqrt 2) =
        augmentedLeadingBlock A B W := by
      rw [hAW_eq]
      ext i j
      fin_cases i <;> fin_cases j <;> simp
    exact (CFC.sqrt_eq_iff (augmentedLeadingBlock A B W) _
      (Matrix.nonneg_iff_posSemidef.mpr hAW.posSemidef)
      (Matrix.nonneg_iff_posSemidef.mpr hdiag_psd)).mpr hsq
  have hinv_sqrtAW_eq : (CFC.sqrt (augmentedLeadingBlock A B W))⁻¹ =
      Matrix.diagonal fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else (Real.sqrt 2)⁻¹ := by
    rw [hsqrtAW_eq]
    refine Matrix.inv_eq_left_inv
      (A := Matrix.diagonal fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else Real.sqrt 2)
      (B := Matrix.diagonal fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else (Real.sqrt 2)⁻¹) ?_
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have hne : CFC.sqrt W * B * CFC.sqrt (augmentedLeadingBlock A B W) ≠
      splitPrecondCouplingBlock A B W := by
    intro heq
    have h01 := congrFun (congrFun heq 0) 1
    rw [splitPrecondCouplingBlock_def, hsqrtW_eq, hinv_sqrtAW_eq, hsqrtAW_eq] at h01
    simp only [B, Matrix.mul_apply, Fin.sum_univ_one, Fin.sum_univ_two, Matrix.diagonal_apply,
      Matrix.of_apply, Fin.isValue, zero_ne_one, ↓reduceIte, one_ne_zero, mul_zero,
      zero_add, mul_one] at h01
    have h2 : Real.sqrt 2 * (Real.sqrt 2)⁻¹ = 1 :=
      mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr (by norm_num))
    have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    nlinarith
  exact ⟨A, B, W, hA, hB, hker, hnull, hW, hne⟩

/-- Concrete `Fin 2` / `Fin 1` non-vacuity witness satisfying all hypotheses and conclusions of the
maximally rank-deficient preconditioner theory (`splitPrecondBlocks_wishlist`,
`charpoly_mrdPrecond_inv_mul_saddleMatrix`, and `mrdPrecond_inv_mul_saddleMatrix_eigs`). -/
theorem exists_spectralBounds_mrd_witness :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (B : Matrix (Fin 1) (Fin 2) ℝ)
      (W : Matrix (Fin 1) (Fin 1) ℝ),
      A.PosSemidef ∧ B.HasFullRowRank ∧
        Disjoint (LinearMap.ker A.mulVecLin) (LinearMap.ker B.mulVecLin) ∧
        Module.finrank ℝ (LinearMap.ker A.mulVecLin) = Fintype.card (Fin 1) ∧
        W.PosDef ∧
        ((mrdPrecond A B W)⁻¹ * saddleMatrix A B).charpoly =
          (Polynomial.X - 1) ^ Fintype.card (Fin 2) *
            (Polynomial.X + 1) ^ Fintype.card (Fin 1) ∧
        (Module.finrank ℝ (Module.End.eigenspace
            (((mrdPrecond A B W)⁻¹ * saddleMatrix A B).mulVecLin) 1) = Fintype.card (Fin 2) ∧
          Module.finrank ℝ (Module.End.eigenspace
            (((mrdPrecond A B W)⁻¹ * saddleMatrix A B).mulVecLin) (-1)) =
            Fintype.card (Fin 1)) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal fun i ↦ if i = 0 then (1 : ℝ) else 0
  let B : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j = 1 then (1 : ℝ) else 0
  let W : Matrix (Fin 1) (Fin 1) ℝ := Matrix.diagonal fun _ ↦ (2 : ℝ)
  have hA : A.PosSemidef := PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hB : B.HasFullRowRank := by
    rw [hasFullRowRank_def]
    intro y
    refine ⟨fun j ↦ if j = 1 then y 0 else 0, ?_⟩
    ext i
    obtain rfl := Fin.eq_zero i
    change (B *ᵥ fun j ↦ if j = 1 then y 0 else 0) 0 = y 0
    simp [B, mulVec, dotProduct]
  have hker : Disjoint (LinearMap.ker A.mulVecLin) (LinearMap.ker B.mulVecLin) := by
    rw [Submodule.disjoint_def]
    intro x hxA hxB
    have hAx0 : (A *ᵥ x) 0 = 0 := congrFun (show A *ᵥ x = 0 from hxA) 0
    have hBx0 : (B *ᵥ x) 0 = 0 := congrFun (show B *ᵥ x = 0 from hxB) 0
    simp only [A, mulVec_diagonal, ↓reduceIte, one_mul] at hAx0
    simp only [B, mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply, Fin.isValue,
      zero_ne_one, ↓reduceIte, zero_mul, one_mul, zero_add] at hBx0
    ext i
    fin_cases i <;> simp [hAx0, hBx0]
  have hnull : Module.finrank ℝ (LinearMap.ker A.mulVecLin) = Fintype.card (Fin 1) := by
    let e : LinearMap.ker A.mulVecLin ≃ₗ[ℝ] ℝ :=
      { toFun := fun x ↦ x.1 1
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        invFun := fun c ↦ ⟨fun j ↦ if j = 1 then c else 0, by
          change A *ᵥ (fun j ↦ if j = 1 then c else 0) = 0
          ext i
          fin_cases i <;> simp [A, mulVec_diagonal]⟩
        left_inv := fun x ↦ Subtype.ext <| by
          have hAx0 : (A *ᵥ x.1) 0 = 0 := congrFun (show A *ᵥ x.1 = 0 from x.2) 0
          simp only [A, mulVec_diagonal, ↓reduceIte, one_mul] at hAx0
          ext i
          fin_cases i <;> simp [hAx0]
        right_inv := fun c ↦ by simp }
    rw [e.finrank_eq, Module.finrank_self, Fintype.card_fin]
  have hW : W.PosDef := PosDef.diagonal fun _ ↦ by norm_num
  have heigs := mrdPrecond_inv_mul_saddleMatrix_eigs hA hB hker hnull hW
  exact ⟨A, B, W, hA, hB, hker, hnull, hW,
    charpoly_mrdPrecond_inv_mul_saddleMatrix hA hB hker hnull hW, heigs.2.2.2.1, heigs.2.2.2.2⟩

end Witnesses

end Papers.arxiv_2206_13624

