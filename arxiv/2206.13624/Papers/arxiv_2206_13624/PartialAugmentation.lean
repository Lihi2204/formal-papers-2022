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
# Partial Augmentation Preconditioners, Derivation, and Projectors

Formalization of Section 3.1 and Section 3.2 Lemmas 7–8 of Bradley–Greif
(`arXiv:2206.13624v1`) under standard Lean axioms:

1. **General split preconditioner derivation (`\eqref{eq:bSub}`, Section 3.1)**:
   - Algebraic absorption identity `A * (A + G)⁻¹ * Bᵀ = Bᵀ - G * (A + G)⁻¹ * Bᵀ`.
   - Split leading-block idempotence `IsIdempotentElem ((A + G)^{-1/2} * A * (A + G)^{-1/2})`
     when `nullity(A) = rank(G) = k`, so all nonzero eigenvalues equal `1`.
   - Split coupling row-orthonormality equivalence `(C^{-1/2} * B * (A + G)^{-1/2}) * (...)ᵀ = 1`
     iff `C = B * (A + G)⁻¹ * Bᵀ`.
   - Rank-`k` augmentation projector `(Bᵀ * W_k * B) * A_k⁻¹` and nullity
     `nullity(A_tilde * B_tildeᵀ) = k` (with `A_tilde * B_tildeᵀ ≠ 0` when `k < m`).
2. **Partial augmentation preconditioner (`\eqref{eqn:Mk}` and Remark 1)**:
   `partialAugPrecond A B W_k = fromBlocks (augmentedLeadingBlock A B W_k) 0 0 S_k`, its symmetry,
   positive definiteness, invertibility, block inverse, and reductions in the maximally
   rank-deficient (`nullity(A) = m`) and nonsingular (`W_k = 0`) boundary regimes.
3. **Null-space block inverse and Schur complement decomposition**:
   existence of a null-space basis matrix `Z`, nonsingularity of `Zᵀ * A * Z`, explicit block
   inverses of `saddleMatrix A B` and `augmentedSaddleMatrix A B W_k`, Lemma 7
   `S_k⁻¹ = W_k + (B * Bᵀ)⁻¹ * B * (A - A * V * A) * Bᵀ * (B * Bᵀ)⁻¹`, and the bridge identity
   `A_k⁻¹ * Bᵀ * S_k⁻¹ * B = 1 - V * A`.
4. **Commuting projectors (`\label{lem:commute}` and `bg22.tex:473`)**: idempotence and rank of
   `V * A` and `A_k⁻¹ * A`, commutativity `Commute (V * A) (A_k⁻¹ * A)`, and the range/kernel
   identities `range(1 - V * A) = ker(Zᵀ * A)` and `ker(1 - V * A) = ker(B)`.

## Main declarations

- Split derivation (Section 3.1): `generalSplitSaddle_absorption`,
  `isIdempotentElem_splitGeneralLeadingBlock`, `splitGeneralCoupling_mul_transpose_eq_one_iff`,
  `isIdempotentElem_splitAug_augTerm`, `finrank_ker_splitAug_leading_mul_coupling_transpose`.
- Preconditioner API & Remark 1: `partialAugPrecond`, `partialAugPrecond_def`,
  `partialAugPrecond_apply₁₁`, `partialAugPrecond_apply₁₂`, `partialAugPrecond_apply₂₁`,
  `partialAugPrecond_apply₂₂`, `partialAugPrecond_mulVec_sumElim`, `isSymm_partialAugPrecond`,
  `posDef_partialAugPrecond`, `isUnit_partialAugPrecond`, `partialAugPrecond_inv_eq`,
  `partialAugPrecond_eq_fromBlocks_inv_of_finrank_ker_eq`, `partialAugPrecond_zero`,
  `partialAugPrecond_of_rank_eq_zero`.
- Null-space inverse & Lemma 7: `exists_nullSpaceBasisMatrix`,
  `rank_transpose_mul_mul_of_hasFullRowRank`, `isUnit_transpose_mul_mul_of_isUnit_saddleMatrix`,
  `saddleMatrix_inv_eq_of_nullSpaceMatrix`, `augmentedSaddleMatrix_inv_eq`,
  `schurComplement_inv_eq`, `augInv_mul_transpose_mul_schurInv_mul`.
- Commuting projectors (Lemma 8): `isIdempotentElem_nullSpaceProj`,
  `isIdempotentElem_augProj`, `commute_nullSpaceProj_augProj`,
  `range_one_sub_nullSpaceProj_eq_ker`, `ker_one_sub_nullSpaceProj_eq_ker`.

## Source correspondence

Corresponds to `bg22.tex` (`arXiv:2206.13624v1`):
- Section 3.1 (`\eqref{eq:bSub}`, `\eqref{eqn:Mk}`, Remark 1, lines 264–318): Section 1 & Section 2.
- Section 3.2, `\label{lem:sc_add}` (lines 324–349): Section 3.
- Section 3.2, `\label{lem:commute}` (lines 351–380) and Section 3.3 (`bg22.tex:473`): Section 4.

## Formalization Notes

- In `\eqref{eq:bSub}` (`bg22.tex:298`), the paper writes `B - G(A+G)^{-1}B^T` with `B` instead of
  `B^T` in the leading term; the dimensionally consistent identity is
  `A * (A + G)⁻¹ * Bᵀ = Bᵀ - G * (A + G)⁻¹ * Bᵀ`.
-/

public section

namespace Papers.arxiv_2206_13624

open Matrix
open scoped MatrixOrder

/-! ### Private Rank Helpers -/

private lemma rank_eq_card_sub_of_finrank_ker_eq {n : Type*} [Fintype n]
    {A : Matrix n n ℝ} {k : ℕ} (hnull : Module.finrank ℝ (LinearMap.ker A.mulVecLin) = k) :
    k ≤ Fintype.card n ∧ A.rank = Fintype.card n - k := by
  have hk_le : k ≤ Fintype.card n := by
    rw [← hnull]
    simpa only [Module.finrank_fintype_fun_eq_card] using
      Submodule.finrank_le (LinearMap.ker A.mulVecLin)
  have hrnA := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  rw [Module.finrank_fintype_fun_eq_card, hnull] at hrnA
  exact ⟨hk_le, by change Module.finrank ℝ (LinearMap.range A.mulVecLin) = _; omega⟩

/-! ### 1. General Split Preconditioner Derivation (Section 3.1, `\eqref{eq:bSub}`) -/

section SplitDerivation

/-- **Split preconditioner absorption identity (`\eqref{eq:bSub}`)**: over any commutative ring
`R`, if `A + G` is invertible, then `A * (A + G)⁻¹ * Bᵀ = Bᵀ - G * (A + G)⁻¹ * Bᵀ`. -/
theorem generalSplitSaddle_absorption {n m R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    (A G : Matrix n n R) (B : Matrix m n R) (hAG : IsUnit (A + G)) :
    A * (A + G)⁻¹ * Bᵀ = Bᵀ - G * (A + G)⁻¹ * Bᵀ := by
  have hmul : (A + G) * (A + G)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((A + G).isUnit_iff_isUnit_det.mp hAG)
  have hsum : A * (A + G)⁻¹ * Bᵀ + G * (A + G)⁻¹ * Bᵀ = Bᵀ := by
    calc A * (A + G)⁻¹ * Bᵀ + G * (A + G)⁻¹ * Bᵀ
          = ((A + G) * (A + G)⁻¹) * Bᵀ := by rw [Matrix.add_mul, Matrix.add_mul]
        _ = Bᵀ := by rw [hmul, Matrix.one_mul]
  exact eq_sub_of_add_eq hsum

/-- **Split leading block idempotence (`bg22.tex:284`)**: when `A` is positive semidefinite of
nullity `k`, `G` has rank `k`, and `A + G` is positive definite, the split preconditioned leading
block `A_tilde = (A + G)^{-1/2} * A * (A + G)^{-1/2}` is idempotent and positive semidefinite, and
every nonzero eigenvalue of `A_tilde` equals `1`. -/
theorem isIdempotentElem_splitGeneralLeadingBlock {n : Type*} [Fintype n] [DecidableEq n]
    {A G : Matrix n n ℝ} {k : ℕ} (hA : A.PosSemidef)
    (hnull : Module.finrank ℝ (LinearMap.ker A.mulVecLin) = k) (hG : G.rank = k)
    (hAG : (A + G).PosDef) :
    let A_tilde := hAG.invSqrt * A * hAG.invSqrt
    IsIdempotentElem A_tilde ∧ A_tilde.PosSemidef ∧
      (∀ μ : ℝ, μ ≠ 0 → (∃ v ≠ 0, A_tilde *ᵥ v = μ • v) → μ = 1) := by
  intro A_tilde
  obtain ⟨hk_le, hA_rank⟩ := rank_eq_card_sub_of_finrank_ker_eq hnull
  have hG_rank : G.rank = Fintype.card n - (Fintype.card n - k) := by rw [hG]; omega
  have hproj : IsIdempotentElem (A * (A + G)⁻¹) :=
    isIdempotentElem_mul_inv_add_right hA_rank hG_rank hAG.isUnit
  have hS_inv : (A + G)⁻¹ * (A + G) = 1 :=
    Matrix.nonsing_inv_mul _ ((A + G).isUnit_iff_isUnit_det.mp hAG.isUnit)
  have hA_inv_A : A * ((A + G)⁻¹ * A) = A := by
    calc A * ((A + G)⁻¹ * A)
          = (A * (A + G)⁻¹) * (A * ((A + G)⁻¹ * (A + G))) := by
            rw [hS_inv, Matrix.mul_one, Matrix.mul_assoc]
        _ = ((A * (A + G)⁻¹) * (A * (A + G)⁻¹)) * (A + G) := by simp only [Matrix.mul_assoc]
        _ = A := by rw [hproj.eq, Matrix.mul_assoc, hS_inv, Matrix.mul_one]
  have hidem : IsIdempotentElem A_tilde := by
    rw [IsIdempotentElem]
    dsimp only [A_tilde]
    calc (hAG.invSqrt * A * hAG.invSqrt) * (hAG.invSqrt * A * hAG.invSqrt)
          = hAG.invSqrt * (A * ((hAG.invSqrt * hAG.invSqrt) * A)) * hAG.invSqrt := by
            simp only [Matrix.mul_assoc]
        _ = hAG.invSqrt * A * hAG.invSqrt := by rw [hAG.invSqrt_mul_invSqrt, hA_inv_A]
  have hAt_psd : A_tilde.PosSemidef := by
    dsimp only [A_tilde]
    simpa only [conjTranspose_eq_transpose_of_trivial, hAG.isSymm_invSqrt.eq] using
      hA.conjTranspose_mul_mul_same hAG.invSqrt
  refine ⟨hidem, hAt_psd, ?_⟩
  rintro μ hμ ⟨v, hv, hev⟩
  have hquad : (μ * μ - μ) • v = 0 := by
    calc (μ * μ - μ) • v = μ • (μ • v) - μ • v := by rw [sub_smul, mul_smul]
      _ = μ • (A_tilde *ᵥ v) - A_tilde *ᵥ v := by rw [hev]
      _ = A_tilde *ᵥ (μ • v) - A_tilde *ᵥ v := by rw [mulVec_smul]
      _ = A_tilde *ᵥ (A_tilde *ᵥ v) - A_tilde *ᵥ v := by rw [← hev]
      _ = (A_tilde * A_tilde) *ᵥ v - A_tilde *ᵥ v := by rw [mulVec_mulVec]
      _ = 0 := by rw [hidem.eq, sub_self]
  have hfac : μ * (μ - 1) = 0 := by linarith [(smul_eq_zero.mp hquad).resolve_right hv]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hμ)

/-- **Split coupling block row-orthonormality criterion (`bg22.tex:285-287`)**:
for positive-definite `C` and `A + G`, the split coupling block
`B_tilde = C^{-1/2} * B * (A+G)^{-1/2}` satisfies `B_tilde * B_tildeᵀ = 1` iff
`C = B * (A + G)⁻¹ * Bᵀ`. -/
theorem splitGeneralCoupling_mul_transpose_eq_one_iff {n m : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m]
    {A G : Matrix n n ℝ} {B : Matrix m n ℝ} {C : Matrix m m ℝ}
    (hC : C.PosDef) (hAG : (A + G).PosDef) :
    (hC.invSqrt * B * hAG.invSqrt) * (hC.invSqrt * B * hAG.invSqrt)ᵀ = 1 ↔
      C = B * (A + G)⁻¹ * Bᵀ := by
  have hmul : (hC.invSqrt * B * hAG.invSqrt) * (hC.invSqrt * B * hAG.invSqrt)ᵀ =
      hC.invSqrt * (B * (A + G)⁻¹ * Bᵀ) * hC.invSqrt := by
    rw [transpose_mul, transpose_mul, hAG.isSymm_invSqrt.eq, hC.isSymm_invSqrt.eq]
    calc (hC.invSqrt * B * hAG.invSqrt) * (hAG.invSqrt * (Bᵀ * hC.invSqrt))
          = hC.invSqrt * (B * (hAG.invSqrt * hAG.invSqrt) * Bᵀ) * hC.invSqrt := by
            simp only [Matrix.mul_assoc]
        _ = hC.invSqrt * (B * (A + G)⁻¹ * Bᵀ) * hC.invSqrt := by rw [hAG.invSqrt_mul_invSqrt]
  rw [hmul]
  constructor
  · intro h
    calc C = CFC.sqrt C * CFC.sqrt C := (CFC.sqrt_mul_sqrt_self C hC.posSemidef.nonneg).symm
      _ = CFC.sqrt C * 1 * CFC.sqrt C := by rw [Matrix.mul_one]
      _ = CFC.sqrt C * (hC.invSqrt * (B * (A + G)⁻¹ * Bᵀ) * hC.invSqrt) * CFC.sqrt C := by rw [h]
      _ = (CFC.sqrt C * hC.invSqrt) * (B * (A + G)⁻¹ * Bᵀ) * (hC.invSqrt * CFC.sqrt C) := by
          simp only [Matrix.mul_assoc]
      _ = B * (A + G)⁻¹ * Bᵀ := by
          rw [hC.sqrt_mul_invSqrt, hC.invSqrt_mul_sqrt, Matrix.one_mul, Matrix.mul_one]
  · intro hC_eq
    rw [← hC_eq, hC.invSqrt_mul_self_mul_invSqrt]

/-- Rank of `Bᵀ * W_k * B` equals `rank(W_k)` whenever `B` has full row rank. -/
theorem rank_transpose_mul_mul_of_hasFullRowRank {n m : Type*} [Fintype n] [Fintype m]
    {B : Matrix m n ℝ} {W_k : Matrix m m ℝ} (hB : B.HasFullRowRank) :
    (Bᵀ * W_k * B).rank = W_k.rank := by
  have hBT_rank : Bᵀ.rank = Fintype.card m := by
    rw [rank_transpose]
    change Module.finrank ℝ (LinearMap.range B.mulVecLin) = Fintype.card m
    rw [LinearMap.range_eq_top.mpr ((hasFullRowRank_def B).mp hB), finrank_top, Module.finrank_pi]
  have hWB_rank : (W_k * B).rank = W_k.rank := by
    calc (W_k * B).rank = (W_k * B)ᵀ.rank := (rank_transpose _).symm
      _ = (Bᵀ * W_kᵀ).rank := by rw [transpose_mul]
      _ = W_kᵀ.rank := Matrix.rank_mul_eq_right_of_rank_eq_card Bᵀ W_kᵀ hBT_rank
      _ = W_k.rank := rank_transpose _
  rw [Matrix.mul_assoc, Matrix.rank_mul_eq_right_of_rank_eq_card Bᵀ (W_k * B) hBT_rank, hWB_rank]

/-- **Rank-`k` augmentation projector (`bg22.tex:302-305`)**: when `B` has full row rank,
`nullity(A) = k`, `rank(W_k) = k`, and `A_k = A + Bᵀ * W_k * B` is invertible,
`(Bᵀ * W_k * B) * A_k⁻¹` is a projector of rank `k` whose range lies in `range(Bᵀ)`. -/
theorem isIdempotentElem_splitAug_augTerm {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n]
    {A : Matrix n n ℝ} {B : Matrix m n ℝ} {W_k : Matrix m m ℝ} {k : ℕ}
    (hB : B.HasFullRowRank) (hnull : Module.finrank ℝ (LinearMap.ker A.mulVecLin) = k)
    (hW_rank : W_k.rank = k) (hAk : IsUnit (augmentedLeadingBlock A B W_k)) :
    let G := Bᵀ * W_k * B
    let A_k := augmentedLeadingBlock A B W_k
    IsIdempotentElem (G * A_k⁻¹) ∧ (G * A_k⁻¹).rank = k ∧
      LinearMap.range (G * A_k⁻¹).mulVecLin ≤ LinearMap.range Bᵀ.mulVecLin := by
  intro G A_k
  obtain ⟨hk_le, hA_rank⟩ := rank_eq_card_sub_of_finrank_ker_eq hnull
  have hG_rank : G.rank = k := by
    dsimp only [G]; rw [rank_transpose_mul_mul_of_hasFullRowRank hB, hW_rank]
  have hAk_swap : IsUnit (G + A) := by
    dsimp only [G]
    rwa [add_comm, ← augmentedLeadingBlock_def]
  have hA_comp : A.rank = Fintype.card n - k := hA_rank
  have hGA_eq : G * A_k⁻¹ = G * (G + A)⁻¹ := by
    dsimp only [G, A_k]; rw [augmentedLeadingBlock_def, add_comm A (Bᵀ * W_k * B)]
  refine ⟨?_, ?_, ?_⟩
  · rw [hGA_eq]; exact isIdempotentElem_mul_inv_add_right hG_rank hA_comp hAk_swap
  · rw [hGA_eq]; exact rank_mul_inv_add_right hG_rank hAk_swap
  · rintro _ ⟨x, rfl⟩
    refine ⟨(W_k * B * A_k⁻¹) *ᵥ x, ?_⟩
    change Bᵀ *ᵥ ((W_k * B * A_k⁻¹) *ᵥ x) = (G * A_k⁻¹) *ᵥ x
    dsimp only [G]
    simp only [mulVec_mulVec, Matrix.mul_assoc]

/-- **Split block orthogonality nullity (`bg22.tex:302-306`)**: for `A_k = A + Bᵀ * W_k * B`
positive definite, `B` of full row rank, and `nullity(A) = k`, the split blocks
`A_tilde = A_k^{-1/2} * A * A_k^{-1/2}` and `B_tilde = S_k^{-1/2} * B * A_k^{-1/2}` satisfy
`nullity(A_tilde * B_tildeᵀ) = k`, `A_tilde * B_tildeᵀ = 0 ↔ k = Fintype.card m`, and
`A_tilde * B_tildeᵀ ≠ 0` whenever `k < Fintype.card m`. -/
theorem finrank_ker_splitAug_leading_mul_coupling_transpose {n m : Type*}
    [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    {A : Matrix n n ℝ} {B : Matrix m n ℝ} {W_k : Matrix m m ℝ} {k : ℕ}
    (hB : B.HasFullRowRank) (hnull : Module.finrank ℝ (LinearMap.ker A.mulVecLin) = k)
    (hAk : (augmentedLeadingBlock A B W_k).PosDef) :
    let hSk := hAk.posDef_schurComplement1 hB
    let A_tilde := hAk.invSqrt * A * hAk.invSqrt
    let B_tilde := hSk.invSqrt * B * hAk.invSqrt
    Module.finrank ℝ (LinearMap.ker (A_tilde * B_tildeᵀ).mulVecLin) = k ∧
      (A_tilde * B_tildeᵀ = 0 ↔ k = Fintype.card m) ∧
      (k < Fintype.card m → A_tilde * B_tildeᵀ ≠ 0) := by
  intro hSk A_tilde B_tilde
  let A_k := augmentedLeadingBlock A B W_k
  let S_k := Matrix.schurComplement1 A_k B
  have hprod : A_tilde * B_tildeᵀ = hAk.invSqrt * (A * A_k⁻¹ * Bᵀ) * hSk.invSqrt := by
    dsimp only [A_tilde, B_tilde, A_k]
    rw [transpose_mul, transpose_mul, hAk.isSymm_invSqrt.eq, hSk.isSymm_invSqrt.eq]
    calc (hAk.invSqrt * A * hAk.invSqrt) * (hAk.invSqrt * (Bᵀ * hSk.invSqrt))
          = hAk.invSqrt * (A * (hAk.invSqrt * hAk.invSqrt) * Bᵀ) * hSk.invSqrt := by
            simp only [Matrix.mul_assoc]
        _ = hAk.invSqrt * (A * A_k⁻¹ * Bᵀ) * hSk.invSqrt := by rw [hAk.invSqrt_mul_invSqrt]
  have hAk_inv_mul : A_k⁻¹ * A_k = 1 :=
    Matrix.nonsing_inv_mul _ (A_k.isUnit_iff_isUnit_det.mp hAk.isUnit)
  have hAk_mul_inv : A_k * A_k⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ (A_k.isUnit_iff_isUnit_det.mp hAk.isUnit)
  have hAk_sqrt_inv : CFC.sqrt A_k * hAk.invSqrt = 1 := hAk.sqrt_mul_invSqrt
  let e₁ : LinearMap.ker (A_tilde * B_tildeᵀ).mulVecLin ≃ₗ[ℝ]
      LinearMap.ker (A * A_k⁻¹ * Bᵀ).mulVecLin :=
    { toFun := fun y ↦ ⟨hSk.invSqrt *ᵥ y.1, by
        have hy : (hAk.invSqrt * (A * A_k⁻¹ * Bᵀ) * hSk.invSqrt) *ᵥ y.1 = 0 := by
          rw [← hprod]; exact y.2
        change (A * A_k⁻¹ * Bᵀ) *ᵥ (hSk.invSqrt *ᵥ y.1) = 0
        calc (A * A_k⁻¹ * Bᵀ) *ᵥ (hSk.invSqrt *ᵥ y.1)
              = (CFC.sqrt A_k * hAk.invSqrt) *ᵥ ((A * A_k⁻¹ * Bᵀ) *ᵥ (hSk.invSqrt *ᵥ y.1)) := by
                rw [hAk_sqrt_inv, one_mulVec]
            _ = CFC.sqrt A_k *ᵥ ((hAk.invSqrt * (A * A_k⁻¹ * Bᵀ) * hSk.invSqrt) *ᵥ y.1) := by
                simp only [← mulVec_mulVec]
            _ = 0 := by rw [hy, mulVec_zero]⟩
      invFun := fun z ↦ ⟨CFC.sqrt S_k *ᵥ z.1, by
        have hz : (A * A_k⁻¹ * Bᵀ) *ᵥ z.1 = 0 := z.2
        change (A_tilde * B_tildeᵀ) *ᵥ (CFC.sqrt S_k *ᵥ z.1) = 0
        calc (A_tilde * B_tildeᵀ) *ᵥ (CFC.sqrt S_k *ᵥ z.1)
              = (hAk.invSqrt * (A * A_k⁻¹ * Bᵀ) * hSk.invSqrt) *ᵥ (CFC.sqrt S_k *ᵥ z.1) := by
                rw [hprod]
            _ = hAk.invSqrt *ᵥ ((A * A_k⁻¹ * Bᵀ) *ᵥ ((hSk.invSqrt * CFC.sqrt S_k) *ᵥ z.1)) := by
                simp only [← mulVec_mulVec]
            _ = 0 := by rw [show hSk.invSqrt * CFC.sqrt S_k = 1 from hSk.invSqrt_mul_sqrt,
                one_mulVec, hz, mulVec_zero]⟩
      map_add' := fun _ _ ↦ Subtype.ext (mulVec_add _ _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (mulVec_smul _ _ _)
      left_inv := fun y ↦ Subtype.ext <| by
        change CFC.sqrt S_k *ᵥ (hSk.invSqrt *ᵥ y.1) = y.1
        rw [mulVec_mulVec, show CFC.sqrt S_k * hSk.invSqrt = 1 from hSk.sqrt_mul_invSqrt,
          one_mulVec]
      right_inv := fun z ↦ Subtype.ext <| by
        change hSk.invSqrt *ᵥ (CFC.sqrt S_k *ᵥ z.1) = z.1
        rw [mulVec_mulVec, show hSk.invSqrt * CFC.sqrt S_k = 1 from hSk.invSqrt_mul_sqrt,
          one_mulVec] }
  let e₂ : LinearMap.ker (A * A_k⁻¹ * Bᵀ).mulVecLin ≃ₗ[ℝ] LinearMap.ker A.mulVecLin :=
    { toFun := fun y ↦ ⟨A_k⁻¹ *ᵥ (Bᵀ *ᵥ y.1), by
        change A *ᵥ (A_k⁻¹ *ᵥ (Bᵀ *ᵥ y.1)) = 0
        rw [mulVec_mulVec, mulVec_mulVec]
        exact y.2⟩
      invFun := fun x ↦ ⟨W_k *ᵥ (B *ᵥ x.1), by
        have hAx : A *ᵥ x.1 = 0 := x.2
        have hBTWx : Bᵀ *ᵥ (W_k *ᵥ (B *ᵥ x.1)) = A_k *ᵥ x.1 := by
          dsimp only [A_k]
          rw [augmentedLeadingBlock_mulVec, hAx, zero_add]
        change (A * A_k⁻¹ * Bᵀ) *ᵥ (W_k *ᵥ (B *ᵥ x.1)) = 0
        calc (A * A_k⁻¹ * Bᵀ) *ᵥ (W_k *ᵥ (B *ᵥ x.1))
              = ((A * A_k⁻¹) * Bᵀ) *ᵥ (W_k *ᵥ (B *ᵥ x.1)) := rfl
            _ = (A * A_k⁻¹) *ᵥ (Bᵀ *ᵥ (W_k *ᵥ (B *ᵥ x.1))) := by rw [← mulVec_mulVec]
            _ = (A * A_k⁻¹) *ᵥ (A_k *ᵥ x.1) := by rw [hBTWx]
            _ = ((A * A_k⁻¹) * A_k) *ᵥ x.1 := by rw [mulVec_mulVec]
            _ = (A * (A_k⁻¹ * A_k)) *ᵥ x.1 := by rw [Matrix.mul_assoc]
            _ = 0 := by rw [hAk_inv_mul, Matrix.mul_one, hAx]⟩
      map_add' := fun x y ↦ Subtype.ext <| by
        change A_k⁻¹ *ᵥ (Bᵀ *ᵥ (x.1 + y.1)) = _
        rw [mulVec_add, mulVec_add]; rfl
      map_smul' := fun r x ↦ Subtype.ext <| by
        change A_k⁻¹ *ᵥ (Bᵀ *ᵥ (r • x.1)) = _
        rw [mulVec_smul, mulVec_smul]; rfl
      left_inv := fun y ↦ Subtype.ext <| by
        let x := A_k⁻¹ *ᵥ (Bᵀ *ᵥ y.1)
        have hAx : A *ᵥ x = 0 := by
          dsimp only [x]; rw [mulVec_mulVec, mulVec_mulVec]; exact y.2
        have hcol : Bᵀ *ᵥ (W_k *ᵥ (B *ᵥ x)) = Bᵀ *ᵥ y.1 := by
          calc Bᵀ *ᵥ (W_k *ᵥ (B *ᵥ x))
                = A_k *ᵥ x := by dsimp only [A_k]; rw [augmentedLeadingBlock_mulVec, hAx, zero_add]
            _ = (A_k * A_k⁻¹) *ᵥ (Bᵀ *ᵥ y.1) := by dsimp only [x]; rw [mulVec_mulVec]
            _ = Bᵀ *ᵥ y.1 := by rw [hAk_mul_inv, one_mulVec]
        exact hB.transpose_mulVec_injective hcol
      right_inv := fun x ↦ Subtype.ext <| by
        have hAx : A *ᵥ x.1 = 0 := x.2
        have hBTWx : Bᵀ *ᵥ (W_k *ᵥ (B *ᵥ x.1)) = A_k *ᵥ x.1 := by
          dsimp only [A_k]; rw [augmentedLeadingBlock_mulVec, hAx, zero_add]
        change A_k⁻¹ *ᵥ (Bᵀ *ᵥ (W_k *ᵥ (B *ᵥ x.1))) = x.1
        rw [hBTWx, mulVec_mulVec, hAk_inv_mul, one_mulVec] }
  have hker_dim : Module.finrank ℝ (LinearMap.ker (A_tilde * B_tildeᵀ).mulVecLin) = k := by
    rw [(e₁.trans e₂).finrank_eq, hnull]
  have hzero_iff : A_tilde * B_tildeᵀ = 0 ↔ k = Fintype.card m := by
    constructor
    · intro h0
      have htop : LinearMap.ker (A_tilde * B_tildeᵀ).mulVecLin = ⊤ := by
        rw [eq_top_iff]; intro y _; change (A_tilde * B_tildeᵀ) *ᵥ y = 0; rw [h0, zero_mulVec]
      rw [← hker_dim, htop, finrank_top, Module.finrank_pi]
    · intro hk
      have htop : LinearMap.ker (A_tilde * B_tildeᵀ).mulVecLin = ⊤ :=
        Submodule.eq_top_of_finrank_eq (by rw [hker_dim, hk, Module.finrank_pi])
      ext i j
      have hj : (A_tilde * B_tildeᵀ) *ᵥ Pi.single j (1 : ℝ) = 0 :=
        LinearMap.mem_ker.mp (htop ▸ Submodule.mem_top)
      have hij := congrFun hj i
      rw [mulVec_single] at hij
      simpa only [MulOpposite.op_one, one_smul, col_apply, Pi.zero_apply, Matrix.zero_apply]
        using hij
  exact ⟨hker_dim, hzero_iff, fun hkm ↦ hzero_iff.not.mpr (Nat.ne_of_lt hkm)⟩

end SplitDerivation

/-! ### 2. Partial Augmentation Preconditioner (`\eqref{eqn:Mk}` and Remark 1) -/

section PartialAugPrecond

/-- **Partial augmentation block-diagonal preconditioner**
`M_k = diag(A + Bᵀ * W_k * B, B * (A + Bᵀ * W_k * B)⁻¹ * Bᵀ)`. -/
noncomputable def partialAugPrecond {n m R : Type*} [Fintype n] [Fintype m] [DecidableEq n]
    [CommRing R] (A : Matrix n n R) (B : Matrix m n R) (W_k : Matrix m m R) :
    Matrix (n ⊕ m) (n ⊕ m) R :=
  Matrix.fromBlocks (augmentedLeadingBlock A B W_k) 0 0
    (Matrix.schurComplement1 (augmentedLeadingBlock A B W_k) B)

/-- Definitional unfolding of `partialAugPrecond`. -/
theorem partialAugPrecond_def {n m R : Type*} [Fintype n] [Fintype m] [DecidableEq n]
    [CommRing R] (A : Matrix n n R) (B : Matrix m n R) (W_k : Matrix m m R) :
    partialAugPrecond A B W_k =
      Matrix.fromBlocks (augmentedLeadingBlock A B W_k) 0 0
        (Matrix.schurComplement1 (augmentedLeadingBlock A B W_k) B) := by rfl

@[simp, grind =] theorem partialAugPrecond_apply₁₁ {n m R : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] [CommRing R] (A : Matrix n n R) (B : Matrix m n R) (W_k : Matrix m m R)
    (i j : n) :
    partialAugPrecond A B W_k (Sum.inl i) (Sum.inl j) = augmentedLeadingBlock A B W_k i j := by rfl
@[simp, grind =] theorem partialAugPrecond_apply₁₂ {n m R : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] [CommRing R] (A : Matrix n n R) (B : Matrix m n R) (W_k : Matrix m m R)
    (i : n) (j : m) :
    partialAugPrecond A B W_k (Sum.inl i) (Sum.inr j) = 0 := by rfl
@[simp, grind =] theorem partialAugPrecond_apply₂₁ {n m R : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] [CommRing R] (A : Matrix n n R) (B : Matrix m n R) (W_k : Matrix m m R)
    (i : m) (j : n) :
    partialAugPrecond A B W_k (Sum.inr i) (Sum.inl j) = 0 := by rfl
@[simp, grind =] theorem partialAugPrecond_apply₂₂ {n m R : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] [CommRing R] (A : Matrix n n R) (B : Matrix m n R) (W_k : Matrix m m R)
    (i j : m) :
    partialAugPrecond A B W_k (Sum.inr i) (Sum.inr j) =
      Matrix.schurComplement1 (augmentedLeadingBlock A B W_k) B i j := by rfl

/-- Block matrix-vector action of `partialAugPrecond A B W_k`. -/
theorem partialAugPrecond_mulVec_sumElim {n m R : Type*} [Fintype n] [Fintype m] [DecidableEq n]
    [CommRing R] (A : Matrix n n R) (B : Matrix m n R) (W_k : Matrix m m R)
    (x : n → R) (y : m → R) :
    partialAugPrecond A B W_k *ᵥ Sum.elim x y =
      Sum.elim (augmentedLeadingBlock A B W_k *ᵥ x)
        (Matrix.schurComplement1 (augmentedLeadingBlock A B W_k) B *ᵥ y) := by
  rw [partialAugPrecond_def, fromBlocks_mulVec]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, zero_mulVec, add_zero, zero_add]

/-- When `A` and `W_k` are symmetric, `partialAugPrecond A B W_k` is symmetric. -/
theorem isSymm_partialAugPrecond {n m R : Type*} [Fintype n] [Fintype m] [DecidableEq n]
    [CommRing R] {A : Matrix n n R} {W_k : Matrix m m R} (hA : A.IsSymm) (hW : W_k.IsSymm)
    (B : Matrix m n R) : (partialAugPrecond A B W_k).IsSymm := by
  have hAk : (augmentedLeadingBlock A B W_k).IsSymm := isSymm_augmentedLeadingBlock hA hW B
  have hSk : (Matrix.schurComplement1 (augmentedLeadingBlock A B W_k) B).IsSymm := by
    rw [Matrix.IsSymm, Matrix.schurComplement1_def, transpose_mul, transpose_mul,
      transpose_transpose, transpose_nonsing_inv, hAk.eq, Matrix.mul_assoc]
  simp only [Matrix.IsSymm, partialAugPrecond_def, fromBlocks_transpose, transpose_zero,
    hAk.eq, hSk.eq]

/-- When both `A_k = augmentedLeadingBlock A B W_k` and `S_k = schurComplement1 A_k B` are
invertible, `partialAugPrecond A B W_k` is invertible. -/
theorem isUnit_partialAugPrecond {n m R : Type*} [Fintype n] [Fintype m] [DecidableEq n]
    [DecidableEq m] [CommRing R] {A : Matrix n n R} {B : Matrix m n R} {W_k : Matrix m m R}
    (hAk : IsUnit (augmentedLeadingBlock A B W_k))
    (hSk : IsUnit (Matrix.schurComplement1 (augmentedLeadingBlock A B W_k) B)) :
    IsUnit (partialAugPrecond A B W_k) := by
  rw [partialAugPrecond_def, isUnit_fromBlocks_zero₁₂]; exact ⟨hAk, hSk⟩

/-- Over `ℝ`, if `B` has full row rank and `augmentedLeadingBlock A B W_k` is positive definite,
then `partialAugPrecond A B W_k` is positive definite. -/
theorem posDef_partialAugPrecond {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n]
    {A : Matrix n n ℝ} {B : Matrix m n ℝ} {W_k : Matrix m m ℝ}
    (hB : B.HasFullRowRank) (hAk : (augmentedLeadingBlock A B W_k).PosDef) :
    (partialAugPrecond A B W_k).PosDef := by
  classical
  have hSk : (Matrix.schurComplement1 (augmentedLeadingBlock A B W_k) B).PosDef :=
    hAk.posDef_schurComplement1 hB
  let : Invertible (augmentedLeadingBlock A B W_k) := hAk.isUnit.invertible
  have hpsd : (partialAugPrecond A B W_k).PosSemidef := by
    rw [partialAugPrecond_def]
    have h0 : (0 : Matrix m n ℝ) = (0 : Matrix n m ℝ)ᴴ := by simp
    rw [h0, hAk.fromBlocks₁₁]
    simpa only [conjTranspose_zero, Matrix.zero_mul, sub_zero] using hSk.posSemidef
  exact hpsd.posDef_iff_isUnit.mpr (isUnit_partialAugPrecond hAk.isUnit hSk.isUnit)

/-- Block-diagonal inverse of `partialAugPrecond A B W_k`. -/
theorem partialAugPrecond_inv_eq {n m R : Type*} [Fintype n] [Fintype m] [DecidableEq n]
    [DecidableEq m] [CommRing R] {A : Matrix n n R} {B : Matrix m n R} {W_k : Matrix m m R}
    (hAk : IsUnit (augmentedLeadingBlock A B W_k))
    (hSk : IsUnit (Matrix.schurComplement1 (augmentedLeadingBlock A B W_k) B)) :
    (partialAugPrecond A B W_k)⁻¹ =
      Matrix.fromBlocks (augmentedLeadingBlock A B W_k)⁻¹ 0 0
        (Matrix.schurComplement1 (augmentedLeadingBlock A B W_k) B)⁻¹ := by
  apply Matrix.inv_eq_left_inv
  rw [partialAugPrecond_def, fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
    Matrix.nonsing_inv_mul _ ((augmentedLeadingBlock A B W_k).isUnit_iff_isUnit_det.mp hAk),
    Matrix.nonsing_inv_mul _
      ((Matrix.schurComplement1 (augmentedLeadingBlock A B W_k) B).isUnit_iff_isUnit_det.mp hSk),
    fromBlocks_one]

/-- **Remark 1 (maximal-nullity reduction)**: when `nullity(A) = m`, `partialAugPrecond A B W`
reduces to `diag(A + Bᵀ * W * B, W⁻¹)`. -/
theorem partialAugPrecond_eq_fromBlocks_inv_of_finrank_ker_eq {n m : Type*}
    [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    {A : Matrix n n ℝ} {B : Matrix m n ℝ} {W : Matrix m m ℝ}
    (hA : A.IsSymm) (hB : B.HasFullRowRank)
    (hker : Disjoint (LinearMap.ker A.mulVecLin) (LinearMap.ker B.mulVecLin))
    (hnull : Module.finrank ℝ (LinearMap.ker A.mulVecLin) = Fintype.card m)
    (hW : IsUnit W) :
    partialAugPrecond A B W = Matrix.fromBlocks (augmentedLeadingBlock A B W) 0 0 W⁻¹ := by
  rw [partialAugPrecond_def, Matrix.schurComplement1_def,
    mul_inv_augmentedLeadingBlock_mul_transpose hA hB hker hnull hW]

/-- **Remark 1 (nonsingular / `W_k = 0` reduction)**: when `W_k = 0`, `partialAugPrecond A B 0`
reduces to `diag(A, B * A⁻¹ * Bᵀ)`. -/
theorem partialAugPrecond_zero {n m R : Type*} [Fintype n] [Fintype m] [DecidableEq n]
    [CommRing R] (A : Matrix n n R) (B : Matrix m n R) :
    partialAugPrecond A B 0 = Matrix.fromBlocks A 0 0 (Matrix.schurComplement1 A B) := by
  rw [partialAugPrecond_def, augmentedLeadingBlock_zero_right]

/-- When `W_k` has rank `0` over a field `K` (the `k = 0` case), `partialAugPrecond A B W_k`
reduces to `diag(A, B * A⁻¹ * Bᵀ)`. -/
theorem partialAugPrecond_of_rank_eq_zero {n m K : Type*} [Fintype n] [Fintype m] [DecidableEq n]
    [Field K] {A : Matrix n n K} {B : Matrix m n K} {W_k : Matrix m m K}
    (hW : W_k.rank = 0) :
    partialAugPrecond A B W_k = Matrix.fromBlocks A 0 0 (Matrix.schurComplement1 A B) := by
  classical
  have hW0 : W_k = 0 := by
    have hrange : LinearMap.range W_k.mulVecLin = ⊥ := Submodule.finrank_eq_zero.mp hW
    ext i j
    have hj : W_k *ᵥ Pi.single j 1 ∈ (⊥ : Submodule K (m → K)) :=
      hrange ▸ LinearMap.mem_range_self W_k.mulVecLin (Pi.single j 1)
    rw [Submodule.mem_bot] at hj
    simpa [mulVec_single] using congrFun hj i
  rw [hW0, partialAugPrecond_zero]

end PartialAugPrecond

/-! ### 3. Null-Space Block Inverse of `K` and Lemma 7 -/

section NullSpaceAndSchur

private lemma range_mulVecLin_eq_ker_of_nullSpaceMatrix {n m l : Type*}
    [Fintype n] [Fintype m] [Fintype l]
    {B : Matrix m n ℝ} {Z : Matrix n l ℝ} (hB : B.HasFullRowRank)
    (hBZ : B * Z = 0) (hZ_rank : Z.rank = Fintype.card l)
    (hl : Fintype.card l = Fintype.card n - Fintype.card m) :
    LinearMap.range Z.mulVecLin = LinearMap.ker B.mulVecLin := by
  refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
  · rintro _ ⟨u, rfl⟩; change B *ᵥ (Z *ᵥ u) = 0; rw [mulVec_mulVec, hBZ, zero_mulVec]
  · have hrnB := LinearMap.finrank_range_add_finrank_ker B.mulVecLin
    have hrange : Module.finrank ℝ (LinearMap.range B.mulVecLin) = Fintype.card m := by
      rw [LinearMap.range_eq_top.mpr ((hasFullRowRank_def B).mp hB), finrank_top, Module.finrank_pi]
    rw [Module.finrank_fintype_fun_eq_card] at hrnB
    change Z.rank = Module.finrank ℝ (LinearMap.ker B.mulVecLin); omega

private lemma exists_transpose_mulVec_of_transpose_mulVec_eq_zero {n m l : Type*}
    [Fintype n] [Fintype m] [Fintype l]
    {B : Matrix m n ℝ} {Z : Matrix n l ℝ} (hB : B.HasFullRowRank)
    (hBZ : B * Z = 0) (hZ_rank : Z.rank = Fintype.card l)
    (hl : Fintype.card l = Fintype.card n - Fintype.card m)
    {w : n → ℝ} (hw : Zᵀ *ᵥ w = 0) : ∃ y : m → ℝ, w = Bᵀ *ᵥ y := by
  have hcompl : IsCompl (LinearMap.ker B.mulVecLin) (LinearMap.range Bᵀ.mulVecLin) := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      Matrix.isCompl_ker_mulVecLin_range_mulVecLin_conjTranspose B
  obtain ⟨z, hz, r, ⟨y, hy⟩, hzr⟩ :=
    Submodule.mem_sup.mp (hcompl.sup_eq_top.symm ▸ Submodule.mem_top : w ∈ _)
  have hBz : B *ᵥ z = 0 := hz
  have hr_eq : r = Bᵀ *ᵥ y := hy.symm
  obtain ⟨u, hu⟩ :=
    (range_mulVecLin_eq_ker_of_nullSpaceMatrix hB hBZ hZ_rank hl).symm ▸ hz
  have hu' : Z *ᵥ u = z := hu
  have hzw : z ⬝ᵥ w = 0 := by
    calc z ⬝ᵥ w = (Z *ᵥ u) ⬝ᵥ w := by rw [← hu']
      _ = u ⬝ᵥ (Zᵀ *ᵥ w) := by rw [dotProduct_mulVec, vecMul_transpose, dotProduct_comm]
      _ = 0 := by rw [hw, dotProduct_zero]
  have hz_self : z ⬝ᵥ z = 0 := by
    have hzr_orth : z ⬝ᵥ r = 0 := by
      rw [hr_eq, dotProduct_mulVec, vecMul_transpose, hBz, zero_dotProduct]
    linarith [show z ⬝ᵥ w = z ⬝ᵥ z + z ⬝ᵥ r by rw [← hzr, dotProduct_add]]
  have hz0 : z = 0 :=
    dotProduct_star_self_eq_zero.mp (by simpa only [star_trivial] using hz_self)
  exact ⟨y, by rw [← hzr, hz0, zero_add, hr_eq]⟩

private lemma one_sub_orthProj_mul_eq_zero_of_transpose_mul_eq_zero {n m l r : Type*}
    [Fintype n] [Fintype m] [Fintype l] [DecidableEq n] [DecidableEq m]
    {B : Matrix m n ℝ} {Z : Matrix n l ℝ} (hB : B.HasFullRowRank)
    (hBZ : B * Z = 0) (hZ_rank : Z.rank = Fintype.card l)
    (hl : Fintype.card l = Fintype.card n - Fintype.card m)
    {M : Matrix n r ℝ} (hZM : Zᵀ * M = 0) :
    (1 - Bᵀ * (B * Bᵀ)⁻¹ * B) * M = 0 := by
  have hBBT : (B * Bᵀ)⁻¹ * (B * Bᵀ) = 1 :=
    Matrix.nonsing_inv_mul _ ((B * Bᵀ).isUnit_iff_isUnit_det.mp hB.posDef_mul_transpose.isUnit)
  ext i j
  have hcol : Zᵀ *ᵥ (fun k ↦ M k j) = 0 := by ext a; exact congrFun (congrFun hZM a) j
  obtain ⟨y, hy⟩ := exists_transpose_mulVec_of_transpose_mulVec_eq_zero hB hBZ hZ_rank hl hcol
  have hvec : (1 - Bᵀ * (B * Bᵀ)⁻¹ * B) *ᵥ (fun k ↦ M k j) = 0 := by
    rw [hy, sub_mulVec, one_mulVec, mulVec_mulVec, Matrix.mul_assoc (Bᵀ * (B * Bᵀ)⁻¹) B Bᵀ,
      Matrix.mul_assoc Bᵀ (B * Bᵀ)⁻¹ (B * Bᵀ), hBBT, Matrix.mul_one, sub_self]
  exact congrFun hvec i

private lemma mul_one_sub_orthProj_eq_zero_of_mul_eq_zero {n m l r : Type*}
    [Fintype n] [Fintype m] [Fintype l] [DecidableEq n] [DecidableEq m]
    {B : Matrix m n ℝ} {Z : Matrix n l ℝ} (hB : B.HasFullRowRank)
    (hBZ : B * Z = 0) (hZ_rank : Z.rank = Fintype.card l)
    (hl : Fintype.card l = Fintype.card n - Fintype.card m)
    {M : Matrix r n ℝ} (hMZ : M * Z = 0) :
    M * (1 - Bᵀ * (B * Bᵀ)⁻¹ * B) = 0 := by
  have hZM : Zᵀ * Mᵀ = 0 := by rw [← transpose_mul, hMZ, transpose_zero]
  have hleft := one_sub_orthProj_mul_eq_zero_of_transpose_mul_eq_zero hB hBZ hZ_rank hl hZM
  have hsymm : (1 - Bᵀ * (B * Bᵀ)⁻¹ * B)ᵀ = 1 - Bᵀ * (B * Bᵀ)⁻¹ * B := by
    have hBBT_symm : (B * Bᵀ).IsSymm := by rw [Matrix.IsSymm, transpose_mul, transpose_transpose]
    rw [transpose_sub, transpose_one, transpose_mul, transpose_mul, transpose_transpose,
      transpose_nonsing_inv, hBBT_symm.eq, Matrix.mul_assoc]
  rw [← transpose_transpose (M * (1 - Bᵀ * (B * Bᵀ)⁻¹ * B)), transpose_mul, hsymm, hleft,
    transpose_zero]

/-- **Existence of a full-column-rank null-space basis matrix**: when `B` has full row rank,
there exists `Z : Matrix n (Fin (card n - card m)) ℝ` with `B * Z = 0` and full column rank. -/
theorem exists_nullSpaceBasisMatrix {n m : Type*} [Fintype n] [Fintype m]
    {B : Matrix m n ℝ} (hB : B.HasFullRowRank) :
    ∃ Z : Matrix n (Fin (Fintype.card n - Fintype.card m)) ℝ,
      B * Z = 0 ∧ Z.rank = Fintype.card (Fin (Fintype.card n - Fintype.card m)) := by
  have hkerB_dim :
      Module.finrank ℝ (LinearMap.ker B.mulVecLin) = Fintype.card n - Fintype.card m := by
    have hrnB := LinearMap.finrank_range_add_finrank_ker B.mulVecLin
    have hrange : Module.finrank ℝ (LinearMap.range B.mulVecLin) = Fintype.card m := by
      rw [LinearMap.range_eq_top.mpr ((hasFullRowRank_def B).mp hB), finrank_top, Module.finrank_pi]
    rw [Module.finrank_fintype_fun_eq_card] at hrnB; omega
  let l := Fin (Fintype.card n - Fintype.card m)
  let bZ : Module.Basis l ℝ (LinearMap.ker B.mulVecLin) :=
    Module.finBasisOfFinrankEq ℝ (LinearMap.ker B.mulVecLin) hkerB_dim
  refine ⟨Matrix.of fun i j ↦ (bZ j : n → ℝ) i, ?_, ?_⟩
  · ext i j
    change (B *ᵥ (bZ j : n → ℝ)) i = 0
    have hj : B *ᵥ (bZ j : n → ℝ) = 0 := (bZ j).2
    rw [hj, Pi.zero_apply]
  · rw [Matrix.rank_eq_card_iff_mulVec_injective]
    intro u₁ u₂ hu
    have hsum : ∑ j : l, (u₁ - u₂) j • bZ j = 0 := by
      apply Subtype.ext; ext i
      have hvec : (Matrix.of fun r c ↦ (bZ c : n → ℝ) r) *ᵥ (u₁ - u₂) = 0 := by
        rw [mulVec_sub, hu, sub_self]
      simpa only [mulVec, dotProduct, Matrix.of_apply, mul_comm, smul_eq_mul,
        Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply, Pi.smul_apply,
        ZeroMemClass.coe_zero, Pi.zero_apply] using congrFun hvec i
    ext j
    exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp bZ.linearIndependent (u₁ - u₂) hsum j)

/-- **Nonsingularity of reduced Hessian `Zᵀ * A * Z`**: when `B` has full row rank,
`saddleMatrix A B` is invertible, and `Z` is a null-space basis matrix of `B`, `Zᵀ * A * Z` is
invertible. -/
theorem isUnit_transpose_mul_mul_of_isUnit_saddleMatrix {n m l : Type*}
    [Fintype n] [Fintype m] [Fintype l] [DecidableEq n] [DecidableEq m] [DecidableEq l]
    {A : Matrix n n ℝ} {B : Matrix m n ℝ} {Z : Matrix n l ℝ}
    (hB : B.HasFullRowRank) (hK : IsUnit (saddleMatrix A B))
    (hBZ : B * Z = 0) (hZ_rank : Z.rank = Fintype.card l)
    (hl : Fintype.card l = Fintype.card n - Fintype.card m) :
    IsUnit (Zᵀ * A * Z) := by
  refine mulVec_injective_iff_isUnit.mp fun u₁ u₂ hu ↦ ?_
  have hsub : (Zᵀ * A * Z) *ᵥ (u₁ - u₂) = 0 := by rw [mulVec_sub, hu, sub_self]
  have hZAZ : Zᵀ *ᵥ (A *ᵥ (Z *ᵥ (u₁ - u₂))) = 0 := by
    rw [mulVec_mulVec, mulVec_mulVec]; exact hsub
  obtain ⟨y, hy⟩ := exists_transpose_mulVec_of_transpose_mulVec_eq_zero hB hBZ hZ_rank hl hZAZ
  have hk_mul : saddleMatrix A B *ᵥ Sum.elim (Z *ᵥ (u₁ - u₂)) (-y) =
      saddleMatrix A B *ᵥ Sum.elim 0 0 := by
    simp only [saddleMatrix_mulVec_sumElim, mulVec_neg, hy, add_neg_cancel, mulVec_mulVec, hBZ,
      zero_mulVec, mulVec_zero, add_zero]
  obtain ⟨k, hk⟩ := hK
  have hinj : Function.Injective (saddleMatrix A B).mulVec := by
    intro v₁ v₂ hv
    calc v₁ = ((↑k⁻¹ : Matrix (n ⊕ m) (n ⊕ m) ℝ) * ↑k) *ᵥ v₁ := by rw [Units.inv_mul, one_mulVec]
      _ = (↑k⁻¹ : Matrix (n ⊕ m) (n ⊕ m) ℝ) *ᵥ ((↑k : Matrix (n ⊕ m) (n ⊕ m) ℝ) *ᵥ v₂) := by
          rw [← mulVec_mulVec, hk, hv]
      _ = v₂ := by rw [mulVec_mulVec, Units.inv_mul, one_mulVec]
  have hZu : Z *ᵥ (u₁ - u₂) = 0 := by
    ext i; simpa only [Sum.elim_inl] using congrFun (hinj hk_mul) (Sum.inl i)
  exact sub_eq_zero.mp ((Matrix.rank_eq_card_iff_mulVec_injective Z).mp hZ_rank
    (by simpa only [mulVec_zero] using hZu))

/-- **Null-space block inverse of `saddleMatrix A B`** (`\cite[Eq. (3.8)]{bgl05}`):
for `V = Z * (Zᵀ * A * Z)⁻¹ * Zᵀ` with `Z` a null-space basis matrix of `B`, `(saddleMatrix A B)⁻¹`
admits the explicit `2 × 2` block formula in terms of `V` and `(B * Bᵀ)⁻¹`. -/
theorem saddleMatrix_inv_eq_of_nullSpaceMatrix {n m l : Type*}
    [Fintype n] [Fintype m] [Fintype l] [DecidableEq n] [DecidableEq m] [DecidableEq l]
    {A : Matrix n n ℝ} {B : Matrix m n ℝ} {Z : Matrix n l ℝ}
    (hB : B.HasFullRowRank) (hK : IsUnit (saddleMatrix A B))
    (hBZ : B * Z = 0) (hZ_rank : Z.rank = Fintype.card l)
    (hl : Fintype.card l = Fintype.card n - Fintype.card m) :
    let V := Z * (Zᵀ * A * Z)⁻¹ * Zᵀ
    (saddleMatrix A B)⁻¹ =
      Matrix.fromBlocks V
        ((1 - V * A) * Bᵀ * (B * Bᵀ)⁻¹)
        ((B * Bᵀ)⁻¹ * B * (1 - A * V))
        (-((B * Bᵀ)⁻¹ * B * (A - A * V * A) * Bᵀ * (B * Bᵀ)⁻¹)) := by
  intro V
  have hZAZ := isUnit_transpose_mul_mul_of_isUnit_saddleMatrix hB hK hBZ hZ_rank hl
  have hZAZ_inv : (Zᵀ * A * Z) * (Zᵀ * A * Z)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((Zᵀ * A * Z).isUnit_iff_isUnit_det.mp hZAZ)
  have hBBT_mul : (B * Bᵀ) * (B * Bᵀ)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((B * Bᵀ).isUnit_iff_isUnit_det.mp hB.posDef_mul_transpose.isUnit)
  have hBV : B * V = 0 := by
    dsimp only [V]; rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hBZ, Matrix.zero_mul,
      Matrix.zero_mul]
  have hZT_one_sub_AV : Zᵀ * (1 - A * V) = 0 := by
    dsimp only [V]
    calc Zᵀ * (1 - A * (Z * (Zᵀ * A * Z)⁻¹ * Zᵀ))
          = Zᵀ - (Zᵀ * A * Z) * (Zᵀ * A * Z)⁻¹ * Zᵀ := by
            rw [Matrix.mul_sub, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hZAZ_inv, Matrix.one_mul, sub_self]
  have hZT_A_sub_AVA : Zᵀ * (A - A * V * A) = 0 := by
    rw [show A - A * V * A = (1 - A * V) * A by rw [Matrix.sub_mul, Matrix.one_mul],
      ← Matrix.mul_assoc, hZT_one_sub_AV, Matrix.zero_mul]
  have hproj1 :=
    one_sub_orthProj_mul_eq_zero_of_transpose_mul_eq_zero hB hBZ hZ_rank hl hZT_one_sub_AV
  have hproj2 :=
    one_sub_orthProj_mul_eq_zero_of_transpose_mul_eq_zero hB hBZ hZ_rank hl hZT_A_sub_AVA
  apply Matrix.inv_eq_right_inv
  rw [saddleMatrix_eq_fromBlocks, fromBlocks_multiply, ← fromBlocks_one, fromBlocks_inj]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h1 : A * V + Bᵀ * ((B * Bᵀ)⁻¹ * B * (1 - A * V)) =
        1 - (1 - Bᵀ * (B * Bᵀ)⁻¹ * B) * (1 - A * V) := by
      simp only [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc]; abel
    rw [h1, hproj1, sub_zero]
  · have h2 : A * ((1 - V * A) * Bᵀ * (B * Bᵀ)⁻¹) +
        Bᵀ * (-((B * Bᵀ)⁻¹ * B * (A - A * V * A) * Bᵀ * (B * Bᵀ)⁻¹)) =
        ((1 - Bᵀ * (B * Bᵀ)⁻¹ * B) * (A - A * V * A)) * Bᵀ * (B * Bᵀ)⁻¹ := by
      have hA_sub : A * (1 - V * A) = A - A * V * A := by
        rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc]
      rw [← Matrix.mul_assoc A ((1 - V * A) * Bᵀ) (B * Bᵀ)⁻¹,
        ← Matrix.mul_assoc A (1 - V * A) Bᵀ, hA_sub]
      simp only [Matrix.mul_neg, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc]; abel
    rw [h2, hproj2, Matrix.zero_mul, Matrix.zero_mul]
  · rw [hBV, Matrix.zero_mul, add_zero]
  · have hB_sub : B * (1 - V * A) = B := by
      rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hBV, Matrix.zero_mul, sub_zero]
    rw [← Matrix.mul_assoc B ((1 - V * A) * Bᵀ) (B * Bᵀ)⁻¹,
      ← Matrix.mul_assoc B (1 - V * A) Bᵀ, hB_sub, Matrix.zero_mul, add_zero, hBBT_mul]

/-- **Block inverse of `augmentedSaddleMatrix A B W_k`** (`\cite[Eq. (3.4)]{bgl05}`) over any
commutative ring `R` when `A_k = augmentedLeadingBlock A B W_k` and
`S_k = schurComplement1 A_k B` are both invertible. -/
theorem augmentedSaddleMatrix_inv_eq {n m R : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m] [CommRing R]
    (A : Matrix n n R) (B : Matrix m n R) (W_k : Matrix m m R)
    (hAk : IsUnit (augmentedLeadingBlock A B W_k))
    (hSk : IsUnit (Matrix.schurComplement1 (augmentedLeadingBlock A B W_k) B)) :
    let A_k := augmentedLeadingBlock A B W_k
    let S_k := Matrix.schurComplement1 A_k B
    (augmentedSaddleMatrix A B W_k)⁻¹ =
      Matrix.fromBlocks (A_k⁻¹ - A_k⁻¹ * Bᵀ * S_k⁻¹ * B * A_k⁻¹)
        (A_k⁻¹ * Bᵀ * S_k⁻¹) (S_k⁻¹ * B * A_k⁻¹) (-S_k⁻¹) := by
  intro A_k S_k
  have hAk_mul : A_k * A_k⁻¹ = 1 := Matrix.mul_nonsing_inv _ (A_k.isUnit_iff_isUnit_det.mp hAk)
  have hSk_mul : S_k * S_k⁻¹ = 1 := Matrix.mul_nonsing_inv _ (S_k.isUnit_iff_isUnit_det.mp hSk)
  apply Matrix.inv_eq_right_inv
  rw [augmentedSaddleMatrix_eq_fromBlocks, fromBlocks_multiply, ← fromBlocks_one, fromBlocks_inj]
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc A_k * (A_k⁻¹ - A_k⁻¹ * Bᵀ * S_k⁻¹ * B * A_k⁻¹) + Bᵀ * (S_k⁻¹ * B * A_k⁻¹)
          = (A_k * A_k⁻¹ - (A_k * A_k⁻¹) * Bᵀ * S_k⁻¹ * B * A_k⁻¹) +
              Bᵀ * S_k⁻¹ * B * A_k⁻¹ := by rw [Matrix.mul_sub]; simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hAk_mul, Matrix.one_mul, sub_add_cancel]
  · calc A_k * (A_k⁻¹ * Bᵀ * S_k⁻¹) + Bᵀ * (-S_k⁻¹)
          = (A_k * A_k⁻¹) * Bᵀ * S_k⁻¹ - Bᵀ * S_k⁻¹ := by
            rw [Matrix.mul_neg, ← sub_eq_add_neg]; simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hAk_mul, Matrix.one_mul, sub_self]
  · calc B * (A_k⁻¹ - A_k⁻¹ * Bᵀ * S_k⁻¹ * B * A_k⁻¹) +
            (0 : Matrix m m R) * (S_k⁻¹ * B * A_k⁻¹)
          = B * A_k⁻¹ - (S_k * S_k⁻¹) * B * A_k⁻¹ := by
            rw [Matrix.zero_mul, add_zero, Matrix.mul_sub]
            simp only [← Matrix.mul_assoc, ← Matrix.schurComplement1_def]; rfl
        _ = 0 := by rw [hSk_mul, Matrix.one_mul, sub_self]
  · calc B * (A_k⁻¹ * Bᵀ * S_k⁻¹) + (0 : Matrix m m R) * (-S_k⁻¹)
          = S_k * S_k⁻¹ := by
            rw [Matrix.zero_mul, add_zero, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
              ← Matrix.schurComplement1_def]
        _ = 1 := hSk_mul

/-- **Lemma 7**: explicit inverse of the Schur complement
`S_k = B * (A + Bᵀ * W_k * B)⁻¹ * Bᵀ` in terms of `W_k` and the null-space projector `V`. -/
theorem schurComplement_inv_eq {n m l : Type*}
    [Fintype n] [Fintype m] [Fintype l] [DecidableEq n] [DecidableEq m] [DecidableEq l]
    {A : Matrix n n ℝ} {B : Matrix m n ℝ} {W_k : Matrix m m ℝ} {Z : Matrix n l ℝ}
    (hB : B.HasFullRowRank) (hK : IsUnit (saddleMatrix A B))
    (hAk : IsUnit (augmentedLeadingBlock A B W_k))
    (hSk : IsUnit (Matrix.schurComplement1 (augmentedLeadingBlock A B W_k) B))
    (hBZ : B * Z = 0) (hZ_rank : Z.rank = Fintype.card l)
    (hl : Fintype.card l = Fintype.card n - Fintype.card m) :
    let V := Z * (Zᵀ * A * Z)⁻¹ * Zᵀ
    (Matrix.schurComplement1 (augmentedLeadingBlock A B W_k) B)⁻¹ =
      W_k + (B * Bᵀ)⁻¹ * B * (A - A * V * A) * Bᵀ * (B * Bᵀ)⁻¹ := by
  intro V
  have hKW_inv_eq := augmentedSaddleMatrix_inv_eq A B W_k hAk hSk
  have hKW : IsUnit (augmentedSaddleMatrix A B W_k) := by
    rw [augmentedSaddleMatrix_def, saddleMatrix_def,
      Matrix.isUnit_stabilizedSaddleMatrix_iff B 0 hAk, Matrix.stabilizedSchur_zero_right]
    exact hSk
  have hdiff := saddleMatrix_inv_eq (W := W_k) hK hKW
  rw [saddleMatrix_inv_eq_of_nullSpaceMatrix hB hK hBZ hZ_rank hl, hKW_inv_eq] at hdiff
  have h22 : -((B * Bᵀ)⁻¹ * B * (A - A * V * A) * Bᵀ * (B * Bᵀ)⁻¹) =
      -(Matrix.schurComplement1 (augmentedLeadingBlock A B W_k) B)⁻¹ + W_k := by
    ext i j
    simpa only [fromBlocks_apply₂₂, Matrix.add_apply] using
      congrFun (congrFun hdiff (Sum.inr i)) (Sum.inr j)
  ext i j
  have hij := congrFun (congrFun h22 i) j
  simp only [Matrix.neg_apply, Matrix.add_apply] at hij ⊢; linarith

end NullSpaceAndSchur

/-! ### 4. Commuting Projectors (Lemma 8) & Bridge Identity -/

section CommutingProjectors

/-- **Lemma 8 (null-space projector)**: `V * A = Z * (Zᵀ * A * Z)⁻¹ * Zᵀ * A` is idempotent of
rank `n - m`. -/
theorem isIdempotentElem_nullSpaceProj {n m l : Type*}
    [Fintype n] [Fintype m] [Fintype l] [DecidableEq n] [DecidableEq m] [DecidableEq l]
    {A : Matrix n n ℝ} {B : Matrix m n ℝ} {Z : Matrix n l ℝ}
    (hB : B.HasFullRowRank) (hK : IsUnit (saddleMatrix A B))
    (hBZ : B * Z = 0) (hZ_rank : Z.rank = Fintype.card l)
    (hl : Fintype.card l = Fintype.card n - Fintype.card m) :
    let V := Z * (Zᵀ * A * Z)⁻¹ * Zᵀ
    IsIdempotentElem (V * A) ∧ (V * A).rank = Fintype.card n - Fintype.card m := by
  intro V
  have hZAZ := isUnit_transpose_mul_mul_of_isUnit_saddleMatrix hB hK hBZ hZ_rank hl
  have hZAZ_inv : (Zᵀ * A * Z)⁻¹ * (Zᵀ * A * Z) = 1 :=
    Matrix.nonsing_inv_mul _ ((Zᵀ * A * Z).isUnit_iff_isUnit_det.mp hZAZ)
  have hVA_Z : (V * A) * Z = Z := by
    dsimp only [V]
    calc (Z * (Zᵀ * A * Z)⁻¹ * Zᵀ * A) * Z
          = Z * ((Zᵀ * A * Z)⁻¹ * (Zᵀ * A * Z)) := by simp only [Matrix.mul_assoc]
        _ = Z := by rw [hZAZ_inv, Matrix.mul_one]
  refine ⟨?_, le_antisymm ?_ ?_⟩
  · rw [IsIdempotentElem]; dsimp only [V]
    calc (Z * (Zᵀ * A * Z)⁻¹ * Zᵀ * A) * (Z * (Zᵀ * A * Z)⁻¹ * Zᵀ * A)
          = Z * ((Zᵀ * A * Z)⁻¹ * (Zᵀ * A * Z)) * (Zᵀ * A * Z)⁻¹ * Zᵀ * A := by
            simp only [Matrix.mul_assoc]
        _ = Z * (Zᵀ * A * Z)⁻¹ * Zᵀ * A := by rw [hZAZ_inv, Matrix.mul_one]
  · rw [← hl, ← hZ_rank]; dsimp only [V]
    exact (Matrix.rank_mul_le_left _ _).trans
      ((Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_left _ _))
  · rw [← hl, ← hZ_rank, ← hVA_Z]; exact Matrix.rank_mul_le_left (V * A) Z

/-- **Lemma 8 (i)**: when `nullity(A) = k`, `rank(W_k) = k`, and `A_k = A + Bᵀ * W_k * B` is
invertible, `A_k⁻¹ * A` is idempotent of rank `n - k`. -/
theorem isIdempotentElem_augProj {n m : Type*}
    [Fintype n] [Fintype m] [DecidableEq n]
    {A : Matrix n n ℝ} {B : Matrix m n ℝ} {W_k : Matrix m m ℝ} {k : ℕ}
    (hB : B.HasFullRowRank) (hnull : Module.finrank ℝ (LinearMap.ker A.mulVecLin) = k)
    (hW_rank : W_k.rank = k) (hAk : IsUnit (augmentedLeadingBlock A B W_k)) :
    let A_k := augmentedLeadingBlock A B W_k
    IsIdempotentElem (A_k⁻¹ * A) ∧ (A_k⁻¹ * A).rank = Fintype.card n - k := by
  intro A_k
  obtain ⟨hk_le, hA_rank⟩ := rank_eq_card_sub_of_finrank_ker_eq hnull
  have hBWB_rank : (Bᵀ * W_k * B).rank = Fintype.card n - (Fintype.card n - k) := by
    rw [rank_transpose_mul_mul_of_hasFullRowRank hB, hW_rank]; omega
  have hAk' : IsUnit (A + Bᵀ * W_k * B) := by simpa only [augmentedLeadingBlock_def] using hAk
  dsimp only [A_k]; rw [augmentedLeadingBlock_def]
  exact ⟨isIdempotentElem_inv_add_mul_left hA_rank hBWB_rank hAk',
    rank_inv_add_mul_left hA_rank hAk'⟩

/-- **Lemma 8 (ii)**: the projectors `V * A` and `A_k⁻¹ * A` commute, with
`(A_k⁻¹ * A) * (V * A) = V * A` and `(V * A) * (A_k⁻¹ * A) = V * A`. -/
theorem commute_nullSpaceProj_augProj {n m l : Type*}
    [Fintype n] [Fintype m] [Fintype l] [DecidableEq n] [DecidableEq l]
    {A : Matrix n n ℝ} {B : Matrix m n ℝ} {W_k : Matrix m m ℝ} {Z : Matrix n l ℝ} {k : ℕ}
    (hB : B.HasFullRowRank) (hnull : Module.finrank ℝ (LinearMap.ker A.mulVecLin) = k)
    (hW_rank : W_k.rank = k) (hAk : IsUnit (augmentedLeadingBlock A B W_k)) (hBZ : B * Z = 0) :
    let A_k := augmentedLeadingBlock A B W_k
    let V := Z * (Zᵀ * A * Z)⁻¹ * Zᵀ
    (A_k⁻¹ * A) * (V * A) = V * A ∧
      (V * A) * (A_k⁻¹ * A) = V * A ∧
      Commute (V * A) (A_k⁻¹ * A) := by
  intro A_k V
  obtain ⟨hk_le, hA_rank⟩ := rank_eq_card_sub_of_finrank_ker_eq hnull
  have hBWB_rank : (Bᵀ * W_k * B).rank = Fintype.card n - (Fintype.card n - k) := by
    rw [rank_transpose_mul_mul_of_hasFullRowRank hB, hW_rank]; omega
  have hAk_inv_mul : A_k⁻¹ * A_k = 1 :=
    Matrix.nonsing_inv_mul _ (A_k.isUnit_iff_isUnit_det.mp hAk)
  have hA_eq : A = A_k - Bᵀ * W_k * B := by
    dsimp only [A_k]; rw [augmentedLeadingBlock_def, add_sub_cancel_right]
  have hAk_inv_A_Z : (A_k⁻¹ * A) * Z = Z := by
    calc (A_k⁻¹ * A) * Z = (A_k⁻¹ * (A_k - Bᵀ * W_k * B)) * Z := by rw [hA_eq]
      _ = Z - A_k⁻¹ * Bᵀ * W_k * (B * Z) := by
          rw [Matrix.mul_sub, hAk_inv_mul, Matrix.sub_mul, Matrix.one_mul]
          simp only [Matrix.mul_assoc]
      _ = Z := by rw [hBZ, Matrix.mul_zero, sub_zero]
  have hleft : (A_k⁻¹ * A) * (V * A) = V * A := by
    dsimp only [V]
    calc (A_k⁻¹ * A) * (Z * (Zᵀ * A * Z)⁻¹ * Zᵀ * A)
          = ((A_k⁻¹ * A) * Z) * (Zᵀ * A * Z)⁻¹ * Zᵀ * A := by simp only [Matrix.mul_assoc]
        _ = Z * (Zᵀ * A * Z)⁻¹ * Zᵀ * A := by rw [hAk_inv_A_Z]
  have hAk' : IsUnit (A + Bᵀ * W_k * B) := by simpa only [augmentedLeadingBlock_def] using hAk
  have hMandN : A * A_k⁻¹ * (Bᵀ * W_k * B) = 0 := by
    have h := mul_inv_add_mul_eq_zero hA_rank hBWB_rank hAk'
    dsimp only [A_k]; rwa [augmentedLeadingBlock_def]
  have hA_Ak_inv_A : A * (A_k⁻¹ * A) = A := by
    calc A * (A_k⁻¹ * A) = (A * A_k⁻¹) * (A_k - Bᵀ * W_k * B) := by rw [← Matrix.mul_assoc, hA_eq]
      _ = A * (A_k⁻¹ * A_k) - A * A_k⁻¹ * (Bᵀ * W_k * B) := by
          rw [Matrix.mul_sub]; simp only [Matrix.mul_assoc]
      _ = A := by rw [hAk_inv_mul, Matrix.mul_one, hMandN, sub_zero]
  have hright : (V * A) * (A_k⁻¹ * A) = V * A := by rw [Matrix.mul_assoc, hA_Ak_inv_A]
  exact ⟨hleft, hright, by rw [Commute, SemiconjBy, hright, hleft]⟩

/-- **Range of `1 - V * A` (`bg22.tex:473`)**: `range(1 - V * A) = ker(Zᵀ * A)`. -/
theorem range_one_sub_nullSpaceProj_eq_ker {n m l : Type*}
    [Fintype n] [Fintype m] [Fintype l] [DecidableEq n] [DecidableEq m] [DecidableEq l]
    {A : Matrix n n ℝ} {B : Matrix m n ℝ} {Z : Matrix n l ℝ}
    (hB : B.HasFullRowRank) (hK : IsUnit (saddleMatrix A B))
    (hBZ : B * Z = 0) (hZ_rank : Z.rank = Fintype.card l)
    (hl : Fintype.card l = Fintype.card n - Fintype.card m) :
    let V := Z * (Zᵀ * A * Z)⁻¹ * Zᵀ
    LinearMap.range (1 - V * A).mulVecLin = LinearMap.ker (Zᵀ * A).mulVecLin := by
  intro V
  have hZAZ := isUnit_transpose_mul_mul_of_isUnit_saddleMatrix hB hK hBZ hZ_rank hl
  have hZAZ_inv : (Zᵀ * A * Z) * (Zᵀ * A * Z)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((Zᵀ * A * Z).isUnit_iff_isUnit_det.mp hZAZ)
  ext y
  refine ⟨?_, ?_⟩
  · rintro ⟨x, rfl⟩
    change (Zᵀ * A) *ᵥ ((1 - V * A) *ᵥ x) = 0
    have hmul : (Zᵀ * A) * (1 - V * A) = 0 := by
      dsimp only [V]
      calc (Zᵀ * A) * (1 - Z * (Zᵀ * A * Z)⁻¹ * Zᵀ * A)
            = Zᵀ * A - ((Zᵀ * A * Z) * (Zᵀ * A * Z)⁻¹) * (Zᵀ * A) := by
              rw [Matrix.mul_sub, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = 0 := by rw [hZAZ_inv, Matrix.one_mul, sub_self]
    rw [mulVec_mulVec, hmul, zero_mulVec]
  · intro hy
    have hZTAy : Zᵀ *ᵥ (A *ᵥ y) = 0 := by rw [mulVec_mulVec]; exact hy
    refine ⟨y, ?_⟩
    change (1 - V * A) *ᵥ y = y
    have hVAx : (V * A) *ᵥ y = 0 := by
      dsimp only [V]
      calc (Z * (Zᵀ * A * Z)⁻¹ * Zᵀ * A) *ᵥ y
            = (Z * (Zᵀ * A * Z)⁻¹) *ᵥ (Zᵀ *ᵥ (A *ᵥ y)) := by simp only [← mulVec_mulVec]
          _ = 0 := by rw [hZTAy, mulVec_zero]
    rw [sub_mulVec, one_mulVec, hVAx, sub_zero]

/-- **Kernel of `1 - V * A` (`bg22.tex:473`)**: `ker(1 - V * A) = ker(B)`. -/
theorem ker_one_sub_nullSpaceProj_eq_ker {n m l : Type*}
    [Fintype n] [Fintype m] [Fintype l] [DecidableEq n] [DecidableEq m] [DecidableEq l]
    {A : Matrix n n ℝ} {B : Matrix m n ℝ} {Z : Matrix n l ℝ}
    (hB : B.HasFullRowRank) (hK : IsUnit (saddleMatrix A B))
    (hBZ : B * Z = 0) (hZ_rank : Z.rank = Fintype.card l)
    (hl : Fintype.card l = Fintype.card n - Fintype.card m) :
    let V := Z * (Zᵀ * A * Z)⁻¹ * Zᵀ
    LinearMap.ker (1 - V * A).mulVecLin = LinearMap.ker B.mulVecLin := by
  intro V
  have hZAZ := isUnit_transpose_mul_mul_of_isUnit_saddleMatrix hB hK hBZ hZ_rank hl
  have hZAZ_inv : (Zᵀ * A * Z)⁻¹ * (Zᵀ * A * Z) = 1 :=
    Matrix.nonsing_inv_mul _ ((Zᵀ * A * Z).isUnit_iff_isUnit_det.mp hZAZ)
  have hVA_Z : (V * A) * Z = Z := by
    dsimp only [V]
    calc (Z * (Zᵀ * A * Z)⁻¹ * Zᵀ * A) * Z
          = Z * ((Zᵀ * A * Z)⁻¹ * (Zᵀ * A * Z)) := by simp only [Matrix.mul_assoc]
        _ = Z := by rw [hZAZ_inv, Matrix.mul_one]
  have hBV : B * V = 0 := by
    dsimp only [V]; rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hBZ, Matrix.zero_mul,
      Matrix.zero_mul]
  ext x
  simp only [LinearMap.mem_ker, mulVecLin_apply]
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · have hVAx : (V * A) *ᵥ x = x := (sub_eq_zero.mp (by rwa [sub_mulVec, one_mulVec] at hx)).symm
    calc B *ᵥ x = B *ᵥ ((V * A) *ᵥ x) := by rw [hVAx]
      _ = (B * (V * A)) *ᵥ x := by rw [mulVec_mulVec]
      _ = (B * V * A) *ᵥ x := by dsimp only [V]; simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hBV, Matrix.zero_mul, zero_mulVec]
  · have hx' : x ∈ LinearMap.ker B.mulVecLin := hx
    rw [← range_mulVecLin_eq_ker_of_nullSpaceMatrix hB hBZ hZ_rank hl] at hx'
    obtain ⟨u, hu⟩ := hx'
    have hu' : Z *ᵥ u = x := hu
    have hVAx : (V * A) *ᵥ x = x := by
      calc (V * A) *ᵥ x = ((V * A) * Z) *ᵥ u := by rw [← hu', mulVec_mulVec]
        _ = x := by rw [hVA_Z, hu']
    rw [sub_mulVec, one_mulVec, hVAx, sub_self]

/-- **Bridge identity for Schur complement substitution (`\eqref{eqn:absb}`)**:
`A_k⁻¹ * Bᵀ * S_k⁻¹ * B = 1 - V * A`. -/
theorem augInv_mul_transpose_mul_schurInv_mul {n m l : Type*}
    [Fintype n] [Fintype m] [Fintype l] [DecidableEq n] [DecidableEq m] [DecidableEq l]
    {A : Matrix n n ℝ} {B : Matrix m n ℝ} {W_k : Matrix m m ℝ} {Z : Matrix n l ℝ} {k : ℕ}
    (hB : B.HasFullRowRank) (hK : IsUnit (saddleMatrix A B))
    (hnull : Module.finrank ℝ (LinearMap.ker A.mulVecLin) = k)
    (hW_rank : W_k.rank = k) (hAk : IsUnit (augmentedLeadingBlock A B W_k))
    (hSk : IsUnit (Matrix.schurComplement1 (augmentedLeadingBlock A B W_k) B))
    (hBZ : B * Z = 0) (hZ_rank : Z.rank = Fintype.card l)
    (hl : Fintype.card l = Fintype.card n - Fintype.card m) :
    let A_k := augmentedLeadingBlock A B W_k
    let S_k := Matrix.schurComplement1 A_k B
    let V := Z * (Zᵀ * A * Z)⁻¹ * Zᵀ
    A_k⁻¹ * Bᵀ * S_k⁻¹ * B = 1 - V * A := by
  intro A_k S_k V
  have hZAZ := isUnit_transpose_mul_mul_of_isUnit_saddleMatrix hB hK hBZ hZ_rank hl
  have hZAZ_inv : (Zᵀ * A * Z) * (Zᵀ * A * Z)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((Zᵀ * A * Z).isUnit_iff_isUnit_det.mp hZAZ)
  have hZAZ_inv' : (Zᵀ * A * Z)⁻¹ * (Zᵀ * A * Z) = 1 :=
    Matrix.nonsing_inv_mul _ ((Zᵀ * A * Z).isUnit_iff_isUnit_det.mp hZAZ)
  have hZT_A_sub : Zᵀ * (A - A * V * A) = 0 := by
    dsimp only [V]
    calc Zᵀ * (A - A * (Z * (Zᵀ * A * Z)⁻¹ * Zᵀ) * A)
          = Zᵀ * A - ((Zᵀ * A * Z) * (Zᵀ * A * Z)⁻¹) * Zᵀ * A := by
            rw [Matrix.mul_sub]; simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hZAZ_inv, Matrix.one_mul, sub_self]
  have hA_sub_Z : (A - A * V * A) * Z = 0 := by
    dsimp only [V]
    calc (A - A * (Z * (Zᵀ * A * Z)⁻¹ * Zᵀ) * A) * Z
          = A * Z - A * Z * ((Zᵀ * A * Z)⁻¹ * (Zᵀ * A * Z)) := by
            rw [Matrix.sub_mul]; simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hZAZ_inv', Matrix.mul_one, sub_self]
  have hP_left : (Bᵀ * (B * Bᵀ)⁻¹ * B) * (A - A * V * A) = A - A * V * A := by
    have h0 := one_sub_orthProj_mul_eq_zero_of_transpose_mul_eq_zero hB hBZ hZ_rank hl hZT_A_sub
    rw [Matrix.sub_mul, Matrix.one_mul] at h0; exact (sub_eq_zero.mp h0).symm
  have hP_right : (A - A * V * A) * (Bᵀ * (B * Bᵀ)⁻¹ * B) = A - A * V * A := by
    have h0 := mul_one_sub_orthProj_eq_zero_of_mul_eq_zero hB hBZ hZ_rank hl hA_sub_Z
    rw [Matrix.mul_sub, Matrix.mul_one] at h0; exact (sub_eq_zero.mp h0).symm
  have hcomm := commute_nullSpaceProj_augProj hB hnull hW_rank hAk hBZ
  have hAk_inv_mul : A_k⁻¹ * A_k = 1 :=
    Matrix.nonsing_inv_mul _ (A_k.isUnit_iff_isUnit_det.mp hAk)
  calc A_k⁻¹ * Bᵀ * S_k⁻¹ * B
        = A_k⁻¹ * Bᵀ * (W_k + (B * Bᵀ)⁻¹ * B * (A - A * V * A) * Bᵀ * (B * Bᵀ)⁻¹) * B := by
          rw [schurComplement_inv_eq hB hK hAk hSk hBZ hZ_rank hl]
      _ = A_k⁻¹ * (Bᵀ * W_k * B) +
            A_k⁻¹ * ((Bᵀ * (B * Bᵀ)⁻¹ * B) * (A - A * V * A) * (Bᵀ * (B * Bᵀ)⁻¹ * B)) := by
          rw [Matrix.mul_add, Matrix.add_mul]; simp only [Matrix.mul_assoc]
      _ = A_k⁻¹ * (Bᵀ * W_k * B + A) - (A_k⁻¹ * A) * (V * A) := by
          rw [hP_left, hP_right, Matrix.mul_sub, Matrix.mul_add,
            Matrix.mul_assoc A_k⁻¹ A (V * A), ← Matrix.mul_assoc A V A]
          abel
      _ = 1 - V * A := by
          have hAk_def : Bᵀ * W_k * B + A = A_k := by
            dsimp only [A_k]; rw [augmentedLeadingBlock_def, add_comm]
          rw [hAk_def, hAk_inv_mul, hcomm.1]

end CommutingProjectors

end Papers.arxiv_2206_13624
