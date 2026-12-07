module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianliang Zhang, Feiqi Deng, Peng Shi,
   "Non-fragile Finite-time Stabilization for Discrete Mean-field Stochastic Systems",
   arXiv:2208.01414v3 (2022-08-02), https://arxiv.org/abs/2208.01414. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_01414.StateTransition

/-!
# Normalized System and State Transition Matrices

This module constructs the block-diagonal weighting matrices `Rbar`, their continuous-functional
square roots `sqrtRbar` and inverse square roots `invSqrtRbar`, the normalized augmented linear
stochastic system and trajectory `normAugState`, the equivalence between finite-time stability of
the closed-loop LDMFS system and finite-time stability of the normalized system, and the
intertwining and congruence identities relating the original and normalized state transition
matrices from Section 3 of Tianliang Zhang, Feiqi Deng, and Peng Shi, *Non-fragile Finite-time
Stabilization for Discrete Mean-field Stochastic Systems* (`ss.tex`,
`arXiv:2208.01414v3`).

## Main declarations

- `Papers.arxiv_2208_01414.Rbar`, `Papers.arxiv_2208_01414.sqrtRbar`,
  `Papers.arxiv_2208_01414.invSqrtRbar`, `Papers.arxiv_2208_01414.posDef_Rbar`,
  `Papers.arxiv_2208_01414.sqrtRbar_eq_fromBlocks`,
  `Papers.arxiv_2208_01414.invSqrtRbar_eq_fromBlocks`
- `Papers.arxiv_2208_01414.normA₁`, `Papers.arxiv_2208_01414.normA₂`,
  `Papers.arxiv_2208_01414.normC₁`, `Papers.arxiv_2208_01414.normC₂`,
  `Papers.arxiv_2208_01414.normAugState`,
  `Papers.arxiv_2208_01414.normAugState_eq_sqrtRbar_mulVec`,
  `Papers.arxiv_2208_01414.isLinearStochFiniteTimeStableOn_iff_normAugLinear`,
  `Papers.arxiv_2208_01414.isLinearStochFiniteTimeStable_iff_normAugLinear`,
  `Papers.arxiv_2208_01414.isFiniteTimeStable_iff_normAugLinear`,
  `Papers.arxiv_2208_01414.isFiniteTimeStabilizable_iff_normAugLinear`,
  `Papers.arxiv_2208_01414.isFiniteTimeStable_of_normAugLinear`
- `Papers.arxiv_2208_01414.normStepBlocks`, `Papers.arxiv_2208_01414.psiBarBlock`,
  `Papers.arxiv_2208_01414.phiBarBlock`, `Papers.arxiv_2208_01414.psiBarSTM`,
  `Papers.arxiv_2208_01414.phiBarSTM`
- `Papers.arxiv_2208_01414.pathMatrix_normStepBlocks`,
  `Papers.arxiv_2208_01414.one_kronecker_sqrtRbar_mul_psiBlock`,
  `Papers.arxiv_2208_01414.one_kronecker_sqrtRbar_mul_phiBlock`,
  `Papers.arxiv_2208_01414.phiBlock_transpose_mul_one_kronecker_Rbar_mul_phiBlock`,
  `Papers.arxiv_2208_01414.psiBlock_transpose_mul_one_kronecker_Rbar_mul_psiBlock`,
  `Papers.arxiv_2208_01414.phiSTM_transpose_mul_one_kronecker_Rbar_mul_phiSTM`,
  `Papers.arxiv_2208_01414.psiSTM_transpose_mul_one_kronecker_Rbar_mul_psiSTM`

## Source correspondence

- Section 3 & Lemma 3.3:
  `Papers.arxiv_2208_01414.Rbar`, `Papers.arxiv_2208_01414.sqrtRbar`,
  `Papers.arxiv_2208_01414.invSqrtRbar`, `Papers.arxiv_2208_01414.normA₁`,
  `Papers.arxiv_2208_01414.normA₂`, `Papers.arxiv_2208_01414.normC₁`,
  `Papers.arxiv_2208_01414.normC₂`, `Papers.arxiv_2208_01414.normAugState`,
  `Papers.arxiv_2208_01414.isFiniteTimeStable_iff_normAugLinear`,
  `Papers.arxiv_2208_01414.isFiniteTimeStabilizable_iff_normAugLinear`,
  `Papers.arxiv_2208_01414.isLinearStochFiniteTimeStable_iff_normAugLinear`,
  `Papers.arxiv_2208_01414.psiBarSTM`, `Papers.arxiv_2208_01414.phiBarSTM`.
- Lemma 3.4:
  `Papers.arxiv_2208_01414.one_kronecker_sqrtRbar_mul_phiBlock`,
  `Papers.arxiv_2208_01414.phiBlock_transpose_mul_one_kronecker_Rbar_mul_phiBlock`,
  `Papers.arxiv_2208_01414.phiSTM_transpose_mul_one_kronecker_Rbar_mul_phiSTM`.
- Lemma 3.5:
  `Papers.arxiv_2208_01414.one_kronecker_sqrtRbar_mul_psiBlock`,
  `Papers.arxiv_2208_01414.psiBlock_transpose_mul_one_kronecker_Rbar_mul_psiBlock`,
  `Papers.arxiv_2208_01414.psiSTM_transpose_mul_one_kronecker_Rbar_mul_psiSTM`.

## Formalization Notes

- In Lemma 3.3 of `ss.tex`, the third
  and fourth block rows of `\bar{\phi}_{l,k}` print `\bar{\mathcal{C}}_{1,k}` instead of the
  step-matched matrix `\bar{\mathcal{C}}_{1,l-1}` (while Section 4 uses `\bar{\mathcal{C}}_{1,k-1}`
  in `\bar{\varphi}_{k,0}`). The formalization defines `normC₁` and `phiBarBlock` / `phiBarSTM`
  with the time-consistent step index `k + m` (`l - 1`), which is required for Lemmas 3.4 and 3.5
  to hold.
-/

@[expose] public section

namespace Papers.arxiv_2208_01414

open MeasureTheory ProbabilityTheory Matrix Filter
open scoped MatrixOrder ENNReal Kronecker

/-! ### Block-diagonal weight matrices `Rbar`, `sqrtRbar`, and `invSqrtRbar` -/

/-- Block-diagonal augmented weight matrix `R̄_k = diag(R_k, R_k)` on `Fin n ⊕ Fin n`. -/
def Rbar {n T : ℕ} (R : Fin (T + 1) → Matrix (Fin n) (Fin n) ℝ) (k : Fin (T + 1)) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  fromBlocks (R k) 0 0 (R k)

/-- Definitional equation for `Rbar`. -/
theorem Rbar_def {n T : ℕ} (R : Fin (T + 1) → Matrix (Fin n) (Fin n) ℝ) (k : Fin (T + 1)) :
    Rbar R k = fromBlocks (R k) 0 0 (R k) := rfl

@[simp]
theorem toBlocks₁₁_Rbar {n T : ℕ} (R : Fin (T + 1) → Matrix (Fin n) (Fin n) ℝ)
    (k : Fin (T + 1)) : (Rbar R k).toBlocks₁₁ = R k := rfl

@[simp]
theorem toBlocks₁₂_Rbar {n T : ℕ} (R : Fin (T + 1) → Matrix (Fin n) (Fin n) ℝ)
    (k : Fin (T + 1)) : (Rbar R k).toBlocks₁₂ = 0 := rfl

@[simp]
theorem toBlocks₂₁_Rbar {n T : ℕ} (R : Fin (T + 1) → Matrix (Fin n) (Fin n) ℝ)
    (k : Fin (T + 1)) : (Rbar R k).toBlocks₂₁ = 0 := rfl

@[simp]
theorem toBlocks₂₂_Rbar {n T : ℕ} (R : Fin (T + 1) → Matrix (Fin n) (Fin n) ℝ)
    (k : Fin (T + 1)) : (Rbar R k).toBlocks₂₂ = R k := rfl

/-- Symmetry is inherited by `Rbar`. -/
theorem isSymm_Rbar {n T : ℕ} {R : Fin (T + 1) → Matrix (Fin n) (Fin n) ℝ} {k : Fin (T + 1)}
    (hRk : (R k).IsSymm) : (Rbar R k).IsSymm := by
  rw [Matrix.IsSymm, Rbar_def, fromBlocks_transpose, transpose_zero, hRk.eq]

/-- Positive semidefiniteness is inherited by `Rbar`. -/
theorem posSemidef_Rbar {n T : ℕ} {R : Fin (T + 1) → Matrix (Fin n) (Fin n) ℝ}
    {k : Fin (T + 1)} (hRk : (R k).PosSemidef) : (Rbar R k).PosSemidef := by
  rw [posSemidef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_iff_isSymm.mpr (isSymm_Rbar (isHermitian_iff_isSymm.mp hRk.isHermitian)),
    fun x ↦ ?_⟩
  simp only [Rbar_def, fromBlocks_mulVec, zero_mulVec, add_zero, zero_add, star_trivial,
    dotProduct_block, Sum.elim_comp_inl, Sum.elim_comp_inr]
  exact add_nonneg (hRk.dotProduct_mulVec_nonneg _) (hRk.dotProduct_mulVec_nonneg _)

/-- Positive definiteness is inherited by `Rbar`. -/
theorem posDef_Rbar {n T : ℕ} {R : Fin (T + 1) → Matrix (Fin n) (Fin n) ℝ}
    {k : Fin (T + 1)} (hRk : (R k).PosDef) : (Rbar R k).PosDef := by
  rw [posDef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_iff_isSymm.mpr (isSymm_Rbar (isHermitian_iff_isSymm.mp hRk.isHermitian)),
    fun x hx ↦ ?_⟩
  have hquad : star x ⬝ᵥ (Rbar R k *ᵥ x) =
      (x ∘ Sum.inl) ⬝ᵥ (R k *ᵥ (x ∘ Sum.inl)) +
        (x ∘ Sum.inr) ⬝ᵥ (R k *ᵥ (x ∘ Sum.inr)) := by
    simp [Rbar_def, fromBlocks_mulVec, dotProduct_block]
  rw [hquad]
  have h1_nonneg : 0 ≤ (x ∘ Sum.inl) ⬝ᵥ (R k *ᵥ (x ∘ Sum.inl)) :=
    hRk.posSemidef.dotProduct_mulVec_nonneg _
  have h2_nonneg : 0 ≤ (x ∘ Sum.inr) ⬝ᵥ (R k *ᵥ (x ∘ Sum.inr)) :=
    hRk.posSemidef.dotProduct_mulVec_nonneg _
  by_cases h1 : x ∘ Sum.inl = 0
  · have h2 : x ∘ Sum.inr ≠ 0 := fun h2 ↦ hx (by
      ext (i | i)
      · exact congrFun h1 i
      · exact congrFun h2 i)
    exact add_pos_of_nonneg_of_pos h1_nonneg (hRk.dotProduct_mulVec_pos h2)
  · exact add_pos_of_pos_of_nonneg (hRk.dotProduct_mulVec_pos h1) h2_nonneg

/-- Principal symmetric square root `R̄_k^{1/2}` defined via `CFC.sqrt`. -/
noncomputable def sqrtRbar {n T : ℕ} (R : Fin (T + 1) → Matrix (Fin n) (Fin n) ℝ)
    (k : Fin (T + 1)) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  CFC.sqrt (Rbar R k)

/-- Definitional equation for `sqrtRbar`. -/
theorem sqrtRbar_def {n T : ℕ} (R : Fin (T + 1) → Matrix (Fin n) (Fin n) ℝ) (k : Fin (T + 1)) :
    sqrtRbar R k = CFC.sqrt (Rbar R k) := rfl

/-- Inverse square root `R̄_k^{-1/2}` defined via `Matrix.PosDef.invSqrt`. -/
noncomputable def invSqrtRbar {n T : ℕ} {R : Fin (T + 1) → Matrix (Fin n) (Fin n) ℝ}
    (hR : ∀ k, (R k).PosDef) (k : Fin (T + 1)) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  (posDef_Rbar (hR k)).invSqrt

/-- Definitional equation for `invSqrtRbar`. -/
theorem invSqrtRbar_def {n T : ℕ} {R : Fin (T + 1) → Matrix (Fin n) (Fin n) ℝ}
    (hR : ∀ k, (R k).PosDef) (k : Fin (T + 1)) :
    invSqrtRbar hR k = (posDef_Rbar (hR k)).invSqrt := rfl

/-- `sqrtRbar R k` is symmetric. -/
theorem sqrtRbar_transpose {n T : ℕ} (R : Fin (T + 1) → Matrix (Fin n) (Fin n) ℝ)
    (k : Fin (T + 1)) : (sqrtRbar R k)ᵀ = sqrtRbar R k := by
  rw [sqrtRbar_def, ← conjTranspose_eq_transpose_of_trivial]
  exact (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg (Rbar R k))).isHermitian.eq

/-- `invSqrtRbar hR k` is symmetric. -/
theorem invSqrtRbar_transpose {n T : ℕ} {R : Fin (T + 1) → Matrix (Fin n) (Fin n) ℝ}
    (hR : ∀ k, (R k).PosDef) (k : Fin (T + 1)) :
    (invSqrtRbar hR k)ᵀ = invSqrtRbar hR k :=
  (posDef_Rbar (hR k)).isSymm_invSqrt.eq

/-- Squaring `sqrtRbar R k` recovers `Rbar R k` when `(R k).PosSemidef`. -/
theorem sqrtRbar_mul_sqrtRbar {n T : ℕ} {R : Fin (T + 1) → Matrix (Fin n) (Fin n) ℝ}
    {k : Fin (T + 1)} (hRk : (R k).PosSemidef) :
    sqrtRbar R k * sqrtRbar R k = Rbar R k :=
  CFC.sqrt_mul_sqrt_self (Rbar R k) (posSemidef_Rbar hRk).nonneg

/-- `sqrtRbar R k * invSqrtRbar hR k = 1`. -/
theorem sqrtRbar_mul_invSqrtRbar {n T : ℕ} {R : Fin (T + 1) → Matrix (Fin n) (Fin n) ℝ}
    (hR : ∀ k, (R k).PosDef) (k : Fin (T + 1)) :
    sqrtRbar R k * invSqrtRbar hR k = 1 :=
  (posDef_Rbar (hR k)).sqrt_mul_invSqrt

/-- `invSqrtRbar hR k * sqrtRbar R k = 1`. -/
theorem invSqrtRbar_mul_sqrtRbar {n T : ℕ} {R : Fin (T + 1) → Matrix (Fin n) (Fin n) ℝ}
    (hR : ∀ k, (R k).PosDef) (k : Fin (T + 1)) :
    invSqrtRbar hR k * sqrtRbar R k = 1 :=
  (posDef_Rbar (hR k)).invSqrt_mul_sqrt

/-- Squaring `invSqrtRbar hR k` recovers `(Rbar R k)⁻¹`. -/
theorem invSqrtRbar_mul_invSqrtRbar {n T : ℕ} {R : Fin (T + 1) → Matrix (Fin n) (Fin n) ℝ}
    (hR : ∀ k, (R k).PosDef) (k : Fin (T + 1)) :
    invSqrtRbar hR k * invSqrtRbar hR k = (Rbar R k)⁻¹ :=
  (posDef_Rbar (hR k)).invSqrt_mul_invSqrt

/-- `sqrtRbar R k` is positive definite when `(R k).PosDef`. -/
theorem posDef_sqrtRbar {n T : ℕ} {R : Fin (T + 1) → Matrix (Fin n) (Fin n) ℝ}
    {k : Fin (T + 1)} (hRk : (R k).PosDef) : (sqrtRbar R k).PosDef := by
  rw [sqrtRbar_def]
  exact (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg (Rbar R k))).posDef_iff_isUnit.mpr
    ((posDef_Rbar hRk).isStrictlyPositive.isUnit_cfcSqrt (Rbar R k))

/-- `invSqrtRbar hR k` is positive definite. -/
theorem posDef_invSqrtRbar {n T : ℕ} {R : Fin (T + 1) → Matrix (Fin n) (Fin n) ℝ}
    (hR : ∀ k, (R k).PosDef) (k : Fin (T + 1)) : (invSqrtRbar hR k).PosDef :=
  (posDef_Rbar (hR k)).posDef_invSqrt

/-- `sqrtRbar R k` is invertible when `(R k).PosDef`. -/
theorem isUnit_sqrtRbar {n T : ℕ} {R : Fin (T + 1) → Matrix (Fin n) (Fin n) ℝ}
    {k : Fin (T + 1)} (hRk : (R k).PosDef) : IsUnit (sqrtRbar R k) :=
  (posDef_sqrtRbar hRk).isUnit

/-- `invSqrtRbar hR k` is invertible. -/
theorem isUnit_invSqrtRbar {n T : ℕ} {R : Fin (T + 1) → Matrix (Fin n) (Fin n) ℝ}
    (hR : ∀ k, (R k).PosDef) (k : Fin (T + 1)) : IsUnit (invSqrtRbar hR k) :=
  (posDef_Rbar (hR k)).isUnit_invSqrt

/-- Block-diagonal formula `sqrtRbar R k = diag(CFC.sqrt (R k), CFC.sqrt (R k))`. -/
theorem sqrtRbar_eq_fromBlocks {n T : ℕ} {R : Fin (T + 1) → Matrix (Fin n) (Fin n) ℝ}
    {k : Fin (T + 1)} (hRk : (R k).PosSemidef) :
    sqrtRbar R k = fromBlocks (CFC.sqrt (R k)) 0 0 (CFC.sqrt (R k)) := by
  rw [sqrtRbar_def]
  refine CFC.sqrt_unique ?_ ?_
  · rw [fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
      CFC.sqrt_mul_sqrt_self (R k) hRk.nonneg, Rbar_def]
  · rw [Matrix.nonneg_iff_posSemidef, posSemidef_iff_dotProduct_mulVec]
    have hs : (CFC.sqrt (R k)).PosSemidef := Matrix.LE.le.posSemidef (CFC.sqrt_nonneg (R k))
    refine ⟨?_, fun x ↦ ?_⟩
    · rw [isHermitian_iff_isSymm, Matrix.IsSymm, fromBlocks_transpose, transpose_zero,
        ← conjTranspose_eq_transpose_of_trivial, hs.isHermitian.eq]
    · simp only [fromBlocks_mulVec, zero_mulVec, add_zero, zero_add, star_trivial,
        dotProduct_block, Sum.elim_comp_inl, Sum.elim_comp_inr]
      exact add_nonneg (hs.dotProduct_mulVec_nonneg _) (hs.dotProduct_mulVec_nonneg _)

/-- Block-diagonal formula `invSqrtRbar hR k = diag((hR k).invSqrt, (hR k).invSqrt)`. -/
theorem invSqrtRbar_eq_fromBlocks {n T : ℕ} {R : Fin (T + 1) → Matrix (Fin n) (Fin n) ℝ}
    (hR : ∀ k, (R k).PosDef) (k : Fin (T + 1)) :
    invSqrtRbar hR k = fromBlocks (hR k).invSqrt 0 0 (hR k).invSqrt := by
  rw [invSqrtRbar_def, PosDef.invSqrt_def]
  apply Matrix.inv_eq_left_inv
  rw [← sqrtRbar_def, sqrtRbar_eq_fromBlocks (hR k).posSemidef, fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, (hR k).invSqrt_mul_sqrt,
    fromBlocks_one]

/-- Action of `sqrtRbar R 0` on block vectors `[ξ; 0]`. -/
theorem sqrtRbar_mulVec_sumElim {n T : ℕ} {R : Fin (T + 1) → Matrix (Fin n) (Fin n) ℝ}
    (hR₀ : (R 0).PosSemidef) (ξ : Fin n → ℝ) :
    sqrtRbar R 0 *ᵥ Sum.elim ξ 0 = Sum.elim (CFC.sqrt (R 0) *ᵥ ξ) 0 := by
  rw [sqrtRbar_eq_fromBlocks hR₀, fromBlocks_mulVec]
  simp

private lemma dotProduct_sqrtRbar_mulVec {n T : ℕ} {R : Fin (T + 1) → Matrix (Fin n) (Fin n) ℝ}
    {k : Fin (T + 1)} (hRk : (R k).PosSemidef) (u v : Fin n ⊕ Fin n → ℝ) :
    (sqrtRbar R k *ᵥ u) ⬝ᵥ (sqrtRbar R k *ᵥ v) = u ⬝ᵥ (Rbar R k *ᵥ v) := by
  rw [← vecMul_transpose, sqrtRbar_transpose, ← dotProduct_mulVec, mulVec_mulVec,
    sqrtRbar_mul_sqrtRbar hRk]

/-! ### Normalized augmented system and Lemma 3.3 -/

/-- Congruence-normalized matrix sequence `R̄_{k+1}^{1/2} M_k R̄_k^{-1/2}`. -/
noncomputable def normWeightMatrix {n T : ℕ} {R : Fin (T + 1) → Matrix (Fin n) (Fin n) ℝ}
    (hR : ∀ k, (R k).PosDef) (M : Fin T → Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)
    (k : Fin T) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  sqrtRbar R k.succ * M k * invSqrtRbar hR k.castSucc

/-- Definitional equation for `normWeightMatrix`. -/
theorem normWeightMatrix_def {n T : ℕ} {R : Fin (T + 1) → Matrix (Fin n) (Fin n) ℝ}
    (hR : ∀ k, (R k).PosDef) (M : Fin T → Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)
    (k : Fin T) :
    normWeightMatrix hR M k = sqrtRbar R k.succ * M k * invSqrtRbar hR k.castSucc := rfl

/-- Normalized nominal drift matrix `Ā_{1,k} = R̄_{k+1}^{1/2} A_{1,k} R̄_k^{-1/2}`. -/
noncomputable def normA₁ {n m p q T : ℕ} (plant : Plant n m p q) (ctrl : Controller m n)
    (F : Fin T → Matrix (Fin p) (Fin q) ℝ) (αBar : ℝ)
    {R : Fin (T + 1) → Matrix (Fin n) (Fin n) ℝ} (hR : ∀ k, (R k).PosDef) (k : Fin T) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  sqrtRbar R k.succ * augA₁ plant ctrl F αBar k * invSqrtRbar hR k.castSucc

/-- Definitional equation for `normA₁`. -/
theorem normA₁_def {n m p q T : ℕ} (plant : Plant n m p q) (ctrl : Controller m n)
    (F : Fin T → Matrix (Fin p) (Fin q) ℝ) (αBar : ℝ)
    {R : Fin (T + 1) → Matrix (Fin n) (Fin n) ℝ} (hR : ∀ k, (R k).PosDef) (k : Fin T) :
    normA₁ plant ctrl F αBar hR k =
      sqrtRbar R k.succ * augA₁ plant ctrl F αBar k * invSqrtRbar hR k.castSucc := rfl

/-- Normalized Bernoulli drift matrix `Ā_{2,k} = R̄_{k+1}^{1/2} A_{2,k} R̄_k^{-1/2}`. -/
noncomputable def normA₂ {n m p q T : ℕ} (plant : Plant n m p q)
    (F : Fin T → Matrix (Fin p) (Fin q) ℝ) {R : Fin (T + 1) → Matrix (Fin n) (Fin n) ℝ}
    (hR : ∀ k, (R k).PosDef) (k : Fin T) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  sqrtRbar R k.succ * augA₂ plant F k * invSqrtRbar hR k.castSucc

/-- Definitional equation for `normA₂`. -/
theorem normA₂_def {n m p q T : ℕ} (plant : Plant n m p q)
    (F : Fin T → Matrix (Fin p) (Fin q) ℝ) {R : Fin (T + 1) → Matrix (Fin n) (Fin n) ℝ}
    (hR : ∀ k, (R k).PosDef) (k : Fin T) :
    normA₂ plant F hR k =
      sqrtRbar R k.succ * augA₂ plant F k * invSqrtRbar hR k.castSucc := rfl

/-- Normalized nominal multiplicative-noise matrix `C̄_{1,k} = R̄_{k+1}^{1/2} C_{1,k} R̄_k^{-1/2}`
indexed at the step-consistent time `k`. -/
noncomputable def normC₁ {n m p q T : ℕ} (plant : Plant n m p q) (ctrl : Controller m n)
    {R : Fin (T + 1) → Matrix (Fin n) (Fin n) ℝ} (hR : ∀ k, (R k).PosDef) (k : Fin T) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  sqrtRbar R k.succ * augC₁ plant ctrl * invSqrtRbar hR k.castSucc

/-- Definitional equation for `normC₁`. -/
theorem normC₁_def {n m p q T : ℕ} (plant : Plant n m p q) (ctrl : Controller m n)
    {R : Fin (T + 1) → Matrix (Fin n) (Fin n) ℝ} (hR : ∀ k, (R k).PosDef) (k : Fin T) :
    normC₁ plant ctrl hR k =
      sqrtRbar R k.succ * augC₁ plant ctrl * invSqrtRbar hR k.castSucc := rfl

/-- Normalized Bernoulli noise matrix `C̄_{2,k} = R̄_{k+1}^{1/2} C_{2,k} R̄_k^{-1/2}`. -/
noncomputable def normC₂ {n m p q T : ℕ} (plant : Plant n m p q)
    (F : Fin T → Matrix (Fin p) (Fin q) ℝ) {R : Fin (T + 1) → Matrix (Fin n) (Fin n) ℝ}
    (hR : ∀ k, (R k).PosDef) (k : Fin T) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  sqrtRbar R k.succ * augC₂ plant F k * invSqrtRbar hR k.castSucc

/-- Definitional equation for `normC₂`. -/
theorem normC₂_def {n m p q T : ℕ} (plant : Plant n m p q)
    (F : Fin T → Matrix (Fin p) (Fin q) ℝ) {R : Fin (T + 1) → Matrix (Fin n) (Fin n) ℝ}
    (hR : ∀ k, (R k).PosDef) (k : Fin T) :
    normC₂ plant F hR k =
      sqrtRbar R k.succ * augC₂ plant F k * invSqrtRbar hR k.castSucc := rfl

/-- Normalized augmented state trajectory `x̄_k` driven by `(normA₁, normA₂, normC₁, normC₂)`. -/
noncomputable def normAugState {n m p q T : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (plant : Plant n m p q) (ctrl : Controller m n) (F : Fin T → Matrix (Fin p) (Fin q) ℝ)
    (noise : BernoulliWhiteNoise Ω P T) {R : Fin (T + 1) → Matrix (Fin n) (Fin n) ℝ}
    (hR : ∀ k, (R k).PosDef) (z₀ : Fin n ⊕ Fin n → ℝ) : ℕ → Ω → Fin n ⊕ Fin n → ℝ :=
  augLinearState (normA₁ plant ctrl F noise.αBar hR) (normA₂ plant F hR)
    (normC₁ plant ctrl hR) (normC₂ plant F hR) noise z₀

/-- Definitional equation for `normAugState`. -/
theorem normAugState_def {n m p q T : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (plant : Plant n m p q) (ctrl : Controller m n) (F : Fin T → Matrix (Fin p) (Fin q) ℝ)
    (noise : BernoulliWhiteNoise Ω P T) {R : Fin (T + 1) → Matrix (Fin n) (Fin n) ℝ}
    (hR : ∀ k, (R k).PosDef) (z₀ : Fin n ⊕ Fin n → ℝ) :
    normAugState plant ctrl F noise hR z₀ =
      augLinearState (normA₁ plant ctrl F noise.αBar hR) (normA₂ plant F hR)
        (normC₁ plant ctrl hR) (normC₂ plant F hR) noise z₀ := rfl

private lemma normWeightMatrix_mulVec_sqrtRbar {n T : ℕ}
    {R : Fin (T + 1) → Matrix (Fin n) (Fin n) ℝ} (hR : ∀ k, (R k).PosDef)
    (M : Fin T → Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) (k : Fin T)
    (v : Fin n ⊕ Fin n → ℝ) :
    normWeightMatrix hR M k *ᵥ (sqrtRbar R k.castSucc *ᵥ v) = sqrtRbar R k.succ *ᵥ (M k *ᵥ v) := by
  rw [normWeightMatrix_def, mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc,
    invSqrtRbar_mul_sqrtRbar hR k.castSucc, Matrix.mul_one, ← mulVec_mulVec]

private lemma augLinearState_normWeightMatrix_eq {n T : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (A₁ A₂ C₁ C₂ : Fin T → Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)
    (noise : BernoulliWhiteNoise Ω P T) {R : Fin (T + 1) → Matrix (Fin n) (Fin n) ℝ}
    (hR : ∀ k, (R k).PosDef) (z₀ : Fin n ⊕ Fin n → ℝ) :
    ∀ (k : ℕ) (hk : k ≤ T) (ω : Ω),
      augLinearState (normWeightMatrix hR A₁) (normWeightMatrix hR A₂)
          (normWeightMatrix hR C₁) (normWeightMatrix hR C₂) noise (sqrtRbar R 0 *ᵥ z₀) k ω =
        sqrtRbar R ⟨k, Nat.lt_succ_of_le hk⟩ *ᵥ augLinearState A₁ A₂ C₁ C₂ noise z₀ k ω
  | 0, _, ω => by
    rw [augLinearState_zero, augLinearState_zero]
    rfl
  | k + 1, hk1, ω => by
    have hk : k < T := hk1
    have hk_le : k ≤ T := hk.le
    let k' : Fin T := ⟨k, hk⟩
    rw [augLinearState_succ_of_lt _ _ _ _ noise _ hk ω,
      augLinearState_succ_of_lt _ _ _ _ noise _ hk ω, augLinearStep_def, augLinearStep_def,
      augLinearState_normWeightMatrix_eq A₁ A₂ C₁ C₂ noise hR z₀ k hk_le ω]
    change (normWeightMatrix hR A₁ k' + noise.α k' ω • normWeightMatrix hR A₂ k') *ᵥ
          (sqrtRbar R k'.castSucc *ᵥ augLinearState A₁ A₂ C₁ C₂ noise z₀ k ω) +
        noise.w k' ω •
          ((normWeightMatrix hR C₁ k' + noise.α k' ω • normWeightMatrix hR C₂ k') *ᵥ
            (sqrtRbar R k'.castSucc *ᵥ augLinearState A₁ A₂ C₁ C₂ noise z₀ k ω)) =
      sqrtRbar R k'.succ *ᵥ
        ((A₁ k' + noise.α k' ω • A₂ k') *ᵥ augLinearState A₁ A₂ C₁ C₂ noise z₀ k ω +
          noise.w k' ω •
            ((C₁ k' + noise.α k' ω • C₂ k') *ᵥ augLinearState A₁ A₂ C₁ C₂ noise z₀ k ω))
    simp only [add_mulVec, smul_mulVec, normWeightMatrix_mulVec_sqrtRbar, mulVec_add, mulVec_smul]

/-- State correspondence `x̄_k = R̄_k^{1/2} x̃_k` for `k ≤ T`. -/
theorem normAugState_eq_sqrtRbar_mulVec {n m p q T : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (plant : Plant n m p q) (ctrl : Controller m n)
    (F : Fin T → Matrix (Fin p) (Fin q) ℝ) (noise : BernoulliWhiteNoise Ω P T)
    {R : Fin (T + 1) → Matrix (Fin n) (Fin n) ℝ} (hR : ∀ k, (R k).PosDef)
    (z₀ : Fin n ⊕ Fin n → ℝ) {k : ℕ} (hk : k ≤ T) (ω : Ω) :
    normAugState plant ctrl F noise hR (sqrtRbar R 0 *ᵥ z₀) k ω =
      sqrtRbar R ⟨k, Nat.lt_succ_of_le hk⟩ *ᵥ
        augLinearState (augA₁ plant ctrl F noise.αBar) (augA₂ plant F)
          (fun _ ↦ augC₁ plant ctrl) (augC₂ plant F) noise z₀ k ω := by
  have hA₁ : normA₁ plant ctrl F noise.αBar hR =
      normWeightMatrix hR (augA₁ plant ctrl F noise.αBar) :=
    funext fun j ↦ normA₁_def plant ctrl F noise.αBar hR j
  have hA₂ : normA₂ plant F hR = normWeightMatrix hR (augA₂ plant F) :=
    funext fun j ↦ normA₂_def plant F hR j
  have hC₁ : normC₁ plant ctrl hR = normWeightMatrix hR (fun _ ↦ augC₁ plant ctrl) :=
    funext fun j ↦ normC₁_def plant ctrl hR j
  have hC₂ : normC₂ plant F hR = normWeightMatrix hR (augC₂ plant F) :=
    funext fun j ↦ normC₂_def plant F hR j
  rw [normAugState_def, hA₁, hA₂, hC₁, hC₂]
  exact augLinearState_normWeightMatrix_eq _ _ _ _ noise hR z₀ k hk ω

/-- Subspace equivalence under `Rbar R` normalization: finite-time stability on `S` is
equivalent to identity-weighted finite-time stability on `(fun z ↦ sqrtRbar R 0 *ᵥ z) '' S`. -/
theorem isLinearStochFiniteTimeStableOn_iff_normAugLinear {n T : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (A₁ A₂ C₁ C₂ : Fin T → Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)
    (noise : BernoulliWhiteNoise Ω P T) (ε₁ ε₂ : ℝ)
    (R : Fin (T + 1) → Matrix (Fin n) (Fin n) ℝ) (hR : ∀ k, (R k).PosDef)
    (S : Set (Fin n ⊕ Fin n → ℝ)) :
    IsLinearStochFiniteTimeStableOn P A₁ A₂ C₁ C₂ noise ε₁ ε₂ (Rbar R) S ↔
      IsLinearStochFiniteTimeStableOn P (normWeightMatrix hR A₁) (normWeightMatrix hR A₂)
        (normWeightMatrix hR C₁) (normWeightMatrix hR C₂) noise ε₁ ε₂ (fun _ ↦ 1)
        ((fun z ↦ sqrtRbar R 0 *ᵥ z) '' S) := by
  have hinit : ∀ z₀, (sqrtRbar R 0 *ᵥ z₀) ⬝ᵥ ((1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) *ᵥ
      (sqrtRbar R 0 *ᵥ z₀)) = z₀ ⬝ᵥ (Rbar R 0 *ᵥ z₀) := fun z₀ ↦ by
    rw [one_mulVec, dotProduct_sqrtRbar_mulVec (hR 0).posSemidef]
  have hstep : ∀ z₀ (k : Fin (T + 1)) ω,
      augLinearState (normWeightMatrix hR A₁) (normWeightMatrix hR A₂)
          (normWeightMatrix hR C₁) (normWeightMatrix hR C₂) noise (sqrtRbar R 0 *ᵥ z₀) k ω ⬝ᵥ
        ((1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) *ᵥ
          augLinearState (normWeightMatrix hR A₁) (normWeightMatrix hR A₂)
            (normWeightMatrix hR C₁) (normWeightMatrix hR C₂) noise (sqrtRbar R 0 *ᵥ z₀) k ω) =
        augLinearState A₁ A₂ C₁ C₂ noise z₀ k ω ⬝ᵥ
          (Rbar R k *ᵥ augLinearState A₁ A₂ C₁ C₂ noise z₀ k ω) := by
    intro z₀ k ω
    have hk_le : (k : ℕ) ≤ T := Nat.le_of_lt_succ k.isLt
    rw [one_mulVec, augLinearState_normWeightMatrix_eq A₁ A₂ C₁ C₂ noise hR z₀ k hk_le ω,
      dotProduct_sqrtRbar_mulVec (hR k).posSemidef]
  constructor
  · intro hstab
    rw [isLinearStochFiniteTimeStableOn_iff] at hstab ⊢
    rintro _ ⟨z₀, hzS, rfl⟩ hz₀ k
    rw [hinit z₀] at hz₀
    simpa only [hstep z₀ k] using hstab z₀ hzS hz₀ k
  · intro hnorm
    rw [isLinearStochFiniteTimeStableOn_iff] at hnorm ⊢
    intro z₀ hzS hz₀ k
    have hgoal := hnorm (sqrtRbar R 0 *ᵥ z₀) ⟨z₀, hzS, rfl⟩ ((hinit z₀).symm ▸ hz₀) k
    simpa only [hstep z₀ k] using hgoal

/-- Full-space equivalence under `Rbar R` normalization: `IsLinearStochFiniteTimeStable`
with weights `Rbar R` is equivalent to `IsLinearStochFiniteTimeStable` of the normalized system
with identity weights. -/
theorem isLinearStochFiniteTimeStable_iff_normAugLinear {n T : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (A₁ A₂ C₁ C₂ : Fin T → Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)
    (noise : BernoulliWhiteNoise Ω P T) (ε₁ ε₂ : ℝ)
    (R : Fin (T + 1) → Matrix (Fin n) (Fin n) ℝ) (hR : ∀ k, (R k).PosDef) :
    IsLinearStochFiniteTimeStable P A₁ A₂ C₁ C₂ noise ε₁ ε₂ (Rbar R) ↔
      IsLinearStochFiniteTimeStable P (normWeightMatrix hR A₁) (normWeightMatrix hR A₂)
        (normWeightMatrix hR C₁) (normWeightMatrix hR C₂) noise ε₁ ε₂ (fun _ ↦ 1) := by
  have himage : (fun z ↦ sqrtRbar R 0 *ᵥ z) '' Set.univ = Set.univ := by
    ext w
    refine ⟨fun _ ↦ Set.mem_univ w, fun _ ↦ ⟨invSqrtRbar hR 0 *ᵥ w, Set.mem_univ _, ?_⟩⟩
    dsimp only
    rw [mulVec_mulVec, sqrtRbar_mul_invSqrtRbar hR 0, one_mulVec]
  have hon := isLinearStochFiniteTimeStableOn_iff_normAugLinear P A₁ A₂ C₁ C₂ noise ε₁ ε₂ R hR
    Set.univ
  rw [himage] at hon
  simpa only [isLinearStochFiniteTimeStable_iff, isLinearStochFiniteTimeStableOn_iff,
    Set.mem_univ, forall_true_left] using hon

/-- Closed-loop finite-time stability with weights `R` is equivalent to identity-weighted
finite-time stability of the normalized augmented system on initial states `[R₀^{1/2} ξ; 0]`. -/
theorem isFiniteTimeStable_iff_normAugLinear {n m p q T : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (plant : Plant n m p q) (ctrl : Controller m n)
    (F : Fin T → Matrix (Fin p) (Fin q) ℝ) (noise : BernoulliWhiteNoise Ω P T)
    (ε₁ ε₂ : ℝ) (R : Fin (T + 1) → Matrix (Fin n) (Fin n) ℝ) (hR : ∀ k, (R k).PosDef) :
    IsFiniteTimeStable P plant ctrl F noise ε₁ ε₂ R ↔
      IsLinearStochFiniteTimeStableOn P (normA₁ plant ctrl F noise.αBar hR)
        (normA₂ plant F hR) (normC₁ plant ctrl hR) (normC₂ plant F hR) noise ε₁ ε₂ (fun _ ↦ 1)
        (Set.range fun ξ : Fin n → ℝ ↦ Sum.elim (CFC.sqrt (R 0) *ᵥ ξ) 0) := by
  have hRbar : (fun k ↦ fromBlocks (R k) 0 0 (R k)) = Rbar R := funext fun k ↦ rfl
  have himage : (fun z ↦ sqrtRbar R 0 *ᵥ z) '' (Set.range fun ξ : Fin n → ℝ ↦ Sum.elim ξ 0) =
      Set.range fun ξ : Fin n → ℝ ↦ Sum.elim (CFC.sqrt (R 0) *ᵥ ξ) 0 := by
    ext w
    constructor
    · rintro ⟨_, ⟨ξ, rfl⟩, rfl⟩
      exact ⟨ξ, (sqrtRbar_mulVec_sumElim (hR 0).posSemidef ξ).symm⟩
    · rintro ⟨ξ, rfl⟩
      exact ⟨Sum.elim ξ 0, ⟨ξ, rfl⟩, sqrtRbar_mulVec_sumElim (hR 0).posSemidef ξ⟩
  have hA₁ : normA₁ plant ctrl F noise.αBar hR =
      normWeightMatrix hR (augA₁ plant ctrl F noise.αBar) :=
    funext fun j ↦ normA₁_def plant ctrl F noise.αBar hR j
  have hA₂ : normA₂ plant F hR = normWeightMatrix hR (augA₂ plant F) :=
    funext fun j ↦ normA₂_def plant F hR j
  have hC₁ : normC₁ plant ctrl hR = normWeightMatrix hR (fun _ ↦ augC₁ plant ctrl) :=
    funext fun j ↦ normC₁_def plant ctrl hR j
  have hC₂ : normC₂ plant F hR = normWeightMatrix hR (augC₂ plant F) :=
    funext fun j ↦ normC₂_def plant F hR j
  rw [isFiniteTimeStable_iff_augLinear P plant ctrl F noise ε₁ ε₂ R, hRbar,
    isLinearStochFiniteTimeStableOn_iff_normAugLinear (hR := hR), himage,
    ← hA₁, ← hA₂, ← hC₁, ← hC₂]

/-- Finite-time stabilizability of the LDMFS system with weights `R` is equivalent to existence
of a feedback controller whose normalized augmented system has identity-weighted finite-time
stability across all admissible uncertainties on initial states `[R₀^{1/2} ξ; 0]`. -/
theorem isFiniteTimeStabilizable_iff_normAugLinear {n m p q T : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (plant : Plant n m p q)
    (noise : BernoulliWhiteNoise Ω P T) (ε₁ ε₂ : ℝ)
    (R : Fin (T + 1) → Matrix (Fin n) (Fin n) ℝ) (hR : ∀ k, (R k).PosDef) :
    IsFiniteTimeStabilizable P plant noise ε₁ ε₂ R ↔
      ∃ ctrl : Controller m n, ∀ F : Fin T → Matrix (Fin p) (Fin q) ℝ,
        IsAdmissibleUncertainty F →
        IsLinearStochFiniteTimeStableOn P (normA₁ plant ctrl F noise.αBar hR)
          (normA₂ plant F hR) (normC₁ plant ctrl hR) (normC₂ plant F hR) noise ε₁ ε₂
          (fun _ ↦ 1)
          (Set.range fun ξ : Fin n → ℝ ↦ Sum.elim (CFC.sqrt (R 0) *ᵥ ξ) 0) := by
  rw [isFiniteTimeStabilizable_iff]
  refine exists_congr fun ctrl ↦ forall_congr' fun F ↦ imp_congr_right fun _ ↦ ?_
  exact isFiniteTimeStable_iff_normAugLinear P plant ctrl F noise ε₁ ε₂ R hR

/-- Full-space identity-weighted finite-time stability of the normalized augmented system
implies finite-time stability of the original LDMFS closed-loop system. -/
theorem isFiniteTimeStable_of_normAugLinear {n m p q T : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (plant : Plant n m p q) (ctrl : Controller m n)
    (F : Fin T → Matrix (Fin p) (Fin q) ℝ) (noise : BernoulliWhiteNoise Ω P T)
    (ε₁ ε₂ : ℝ) (R : Fin (T + 1) → Matrix (Fin n) (Fin n) ℝ) (hR : ∀ k, (R k).PosDef)
    (hnorm : IsLinearStochFiniteTimeStable P (normA₁ plant ctrl F noise.αBar hR)
      (normA₂ plant F hR) (normC₁ plant ctrl hR) (normC₂ plant F hR) noise ε₁ ε₂ (fun _ ↦ 1)) :
    IsFiniteTimeStable P plant ctrl F noise ε₁ ε₂ R :=
  (isFiniteTimeStable_iff_normAugLinear P plant ctrl F noise ε₁ ε₂ R hR).mpr (hnorm.on _)

/-! ### Normalized STMs and Lemmas 3.4 & 3.5 -/

/-- Four-branch step-block family for the normalized augmented system. -/
noncomputable def normStepBlocks {n m p q T : ℕ} (plant : Plant n m p q) (ctrl : Controller m n)
    (F : Fin T → Matrix (Fin p) (Fin q) ℝ) (αBar : ℝ)
    {R : Fin (T + 1) → Matrix (Fin n) (Fin n) ℝ} (hR : ∀ k, (R k).PosDef) (k : ℕ) :
    Fin 4 → Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  augLinearStepBlocks (normA₁ plant ctrl F αBar hR) (normA₂ plant F hR)
    (normC₁ plant ctrl hR) (normC₂ plant F hR) αBar k

/-- Definitional equation for `normStepBlocks`. -/
theorem normStepBlocks_def {n m p q T : ℕ} (plant : Plant n m p q) (ctrl : Controller m n)
    (F : Fin T → Matrix (Fin p) (Fin q) ℝ) (αBar : ℝ)
    {R : Fin (T + 1) → Matrix (Fin n) (Fin n) ℝ} (hR : ∀ k, (R k).PosDef) (k : ℕ) :
    normStepBlocks plant ctrl F αBar hR k =
      augLinearStepBlocks (normA₁ plant ctrl F αBar hR) (normA₂ plant F hR)
        (normC₁ plant ctrl hR) (normC₂ plant F hR) αBar k := rfl

/-- Backward-recursive normalized STM `ψ̄_{k+m, k}` on `Fin (4 ^ m) × (Fin n ⊕ Fin n)`. -/
noncomputable def psiBarBlock {n m' p q T : ℕ} (plant : Plant n m' p q)
    (ctrl : Controller m' n) (F : Fin T → Matrix (Fin p) (Fin q) ℝ) (αBar : ℝ)
    {R : Fin (T + 1) → Matrix (Fin n) (Fin n) ℝ} (hR : ∀ k, (R k).PosDef) (k m : ℕ) :
    Matrix (Fin (4 ^ m) × (Fin n ⊕ Fin n)) (Fin n ⊕ Fin n) ℝ :=
  psiBlock (normStepBlocks plant ctrl F αBar hR) k m

/-- Definitional equation for `psiBarBlock`. -/
theorem psiBarBlock_def {n m' p q T : ℕ} (plant : Plant n m' p q)
    (ctrl : Controller m' n) (F : Fin T → Matrix (Fin p) (Fin q) ℝ) (αBar : ℝ)
    {R : Fin (T + 1) → Matrix (Fin n) (Fin n) ℝ} (hR : ∀ k, (R k).PosDef) (k m : ℕ) :
    psiBarBlock plant ctrl F αBar hR k m = psiBlock (normStepBlocks plant ctrl F αBar hR) k m := rfl

/-- Forward-recursive normalized STM `ϕ̄_{k+m, k}` on `Fin (4 ^ m) × (Fin n ⊕ Fin n)`. -/
noncomputable def phiBarBlock {n m' p q T : ℕ} (plant : Plant n m' p q)
    (ctrl : Controller m' n) (F : Fin T → Matrix (Fin p) (Fin q) ℝ) (αBar : ℝ)
    {R : Fin (T + 1) → Matrix (Fin n) (Fin n) ℝ} (hR : ∀ k, (R k).PosDef) (k m : ℕ) :
    Matrix (Fin (4 ^ m) × (Fin n ⊕ Fin n)) (Fin n ⊕ Fin n) ℝ :=
  phiBlock (normStepBlocks plant ctrl F αBar hR) k m

/-- Definitional equation for `phiBarBlock`. -/
theorem phiBarBlock_def {n m' p q T : ℕ} (plant : Plant n m' p q)
    (ctrl : Controller m' n) (F : Fin T → Matrix (Fin p) (Fin q) ℝ) (αBar : ℝ)
    {R : Fin (T + 1) → Matrix (Fin n) (Fin n) ℝ} (hR : ∀ k, (R k).PosDef) (k m : ℕ) :
    phiBarBlock plant ctrl F αBar hR k m = phiBlock (normStepBlocks plant ctrl F αBar hR) k m := rfl

/-- Two-time normalized STM `ψ̄_{l, k}`. -/
noncomputable def psiBarSTM {n m' p q T : ℕ} (plant : Plant n m' p q)
    (ctrl : Controller m' n) (F : Fin T → Matrix (Fin p) (Fin q) ℝ) (αBar : ℝ)
    {R : Fin (T + 1) → Matrix (Fin n) (Fin n) ℝ} (hR : ∀ k, (R k).PosDef) (l k : ℕ) :
    Matrix (Fin (4 ^ (l - k)) × (Fin n ⊕ Fin n)) (Fin n ⊕ Fin n) ℝ :=
  psiSTM (normStepBlocks plant ctrl F αBar hR) l k

/-- Definitional equation for `psiBarSTM`. -/
theorem psiBarSTM_def {n m' p q T : ℕ} (plant : Plant n m' p q)
    (ctrl : Controller m' n) (F : Fin T → Matrix (Fin p) (Fin q) ℝ) (αBar : ℝ)
    {R : Fin (T + 1) → Matrix (Fin n) (Fin n) ℝ} (hR : ∀ k, (R k).PosDef) (l k : ℕ) :
    psiBarSTM plant ctrl F αBar hR l k = psiSTM (normStepBlocks plant ctrl F αBar hR) l k := rfl

/-- Two-time normalized STM `ϕ̄_{l, k}`. -/
noncomputable def phiBarSTM {n m' p q T : ℕ} (plant : Plant n m' p q)
    (ctrl : Controller m' n) (F : Fin T → Matrix (Fin p) (Fin q) ℝ) (αBar : ℝ)
    {R : Fin (T + 1) → Matrix (Fin n) (Fin n) ℝ} (hR : ∀ k, (R k).PosDef) (l k : ℕ) :
    Matrix (Fin (4 ^ (l - k)) × (Fin n ⊕ Fin n)) (Fin n ⊕ Fin n) ℝ :=
  phiSTM (normStepBlocks plant ctrl F αBar hR) l k

/-- Definitional equation for `phiBarSTM`. -/
theorem phiBarSTM_def {n m' p q T : ℕ} (plant : Plant n m' p q)
    (ctrl : Controller m' n) (F : Fin T → Matrix (Fin p) (Fin q) ℝ) (αBar : ℝ)
    {R : Fin (T + 1) → Matrix (Fin n) (Fin n) ℝ} (hR : ∀ k, (R k).PosDef) (l k : ℕ) :
    phiBarSTM plant ctrl F αBar hR l k = phiSTM (normStepBlocks plant ctrl F αBar hR) l k := rfl

private lemma normStepBlocks_of_lt {n m' p q T : ℕ} (plant : Plant n m' p q)
    (ctrl : Controller m' n) (F : Fin T → Matrix (Fin p) (Fin q) ℝ) (αBar : ℝ)
    {R : Fin (T + 1) → Matrix (Fin n) (Fin n) ℝ} (hR : ∀ j, (R j).PosDef)
    {k : ℕ} (hk : k < T) (b : Fin 4) :
    normStepBlocks plant ctrl F αBar hR k b =
      sqrtRbar R ⟨k + 1, Nat.succ_lt_succ hk⟩ * augStepBlocks plant ctrl F αBar k b *
        invSqrtRbar hR ⟨k, Nat.lt_succ_of_lt hk⟩ := by
  rw [normStepBlocks_def, augStepBlocks_def, augLinearStepBlocks_of_lt _ _ _ _ _ hk,
    augLinearStepBlocks_of_lt _ _ _ _ _ hk]
  fin_cases b
  · simp [normA₁_def, normA₂_def, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
  · simp [normA₁_def, Matrix.mul_assoc]
  · simp [normC₁_def, normC₂_def, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
  · simp [normC₁_def, Matrix.mul_assoc]

private lemma pathMatrix_normStepBlocks_aux {n m' p q T : ℕ} (plant : Plant n m' p q)
    (ctrl : Controller m' n) (F : Fin T → Matrix (Fin p) (Fin q) ℝ) (αBar : ℝ)
    {R : Fin (T + 1) → Matrix (Fin n) (Fin n) ℝ} (hR : ∀ j, (R j).PosDef) :
    ∀ (m k : ℕ) (hkm : k + m ≤ T) (f : Fin m → Fin 4),
      pathMatrix (normStepBlocks plant ctrl F αBar hR) k m f =
        sqrtRbar R ⟨k + m, Nat.lt_succ_of_le hkm⟩ *
          pathMatrix (augStepBlocks plant ctrl F αBar) k m f *
          invSqrtRbar hR ⟨k, Nat.lt_succ_of_le (Nat.le_trans (Nat.le_add_right k m) hkm)⟩
  | 0, k, hkm, f => by
    simp only [pathMatrix_zero, Matrix.mul_one]
    exact (sqrtRbar_mul_invSqrtRbar hR ⟨k, Nat.lt_succ_of_le hkm⟩).symm
  | m + 1, k, hkm, f => by
    have hk_add : k + m < T := Nat.lt_of_lt_of_le (Nat.lt_succ_self (k + m)) hkm
    have hkm' : k + m ≤ T := hk_add.le
    rw [pathMatrix_succ, pathMatrix_succ, normStepBlocks_of_lt plant ctrl F αBar hR hk_add,
      pathMatrix_normStepBlocks_aux plant ctrl F αBar hR m k hkm' (Fin.init f)]
    have hmid :
        invSqrtRbar hR ⟨k + m, Nat.lt_succ_of_lt hk_add⟩ *
          sqrtRbar R ⟨k + m, Nat.lt_succ_of_le hkm'⟩ = 1 :=
      invSqrtRbar_mul_sqrtRbar hR _
    calc sqrtRbar R ⟨k + m + 1, Nat.succ_lt_succ hk_add⟩ *
            augStepBlocks plant ctrl F αBar (k + m) (f (Fin.last m)) *
            invSqrtRbar hR ⟨k + m, Nat.lt_succ_of_lt hk_add⟩ *
            (sqrtRbar R ⟨k + m, Nat.lt_succ_of_le hkm'⟩ *
              pathMatrix (augStepBlocks plant ctrl F αBar) k m (Fin.init f) *
              invSqrtRbar hR ⟨k, Nat.lt_succ_of_le (Nat.le_trans (Nat.le_add_right k m) hkm')⟩)
        = sqrtRbar R ⟨k + m + 1, Nat.succ_lt_succ hk_add⟩ *
            augStepBlocks plant ctrl F αBar (k + m) (f (Fin.last m)) *
            (invSqrtRbar hR ⟨k + m, Nat.lt_succ_of_lt hk_add⟩ *
              sqrtRbar R ⟨k + m, Nat.lt_succ_of_le hkm'⟩) *
            pathMatrix (augStepBlocks plant ctrl F αBar) k m (Fin.init f) *
            invSqrtRbar hR ⟨k, Nat.lt_succ_of_le (Nat.le_trans (Nat.le_add_right k m) hkm')⟩ := by
          simp only [Matrix.mul_assoc]
      _ = sqrtRbar R ⟨k + (m + 1), Nat.lt_succ_of_le hkm⟩ *
            (augStepBlocks plant ctrl F αBar (k + m) (f (Fin.last m)) *
              pathMatrix (augStepBlocks plant ctrl F αBar) k m (Fin.init f)) *
            invSqrtRbar hR
              ⟨k, Nat.lt_succ_of_le (Nat.le_trans (Nat.le_add_right k (m + 1)) hkm)⟩ := by
          rw [hmid, Matrix.mul_one]
          simp only [Matrix.mul_assoc, Nat.add_assoc]

/-- Path-product conjugation identity for the normalized system:
for `k + m ≤ T`,
`pathMatrix normB k m f = R̄_{k+m}^{1/2} * pathMatrix origB k m f * R̄_k^{-1/2}`. -/
theorem pathMatrix_normStepBlocks {n m' p q T : ℕ} (plant : Plant n m' p q)
    (ctrl : Controller m' n) (F : Fin T → Matrix (Fin p) (Fin q) ℝ) (αBar : ℝ)
    {R : Fin (T + 1) → Matrix (Fin n) (Fin n) ℝ} (hR : ∀ j, (R j).PosDef)
    {k m : ℕ} (hkm : k + m ≤ T) (f : Fin m → Fin 4) :
    pathMatrix (normStepBlocks plant ctrl F αBar hR) k m f =
      sqrtRbar R ⟨k + m, Nat.lt_succ_of_le hkm⟩ *
        pathMatrix (augStepBlocks plant ctrl F αBar) k m f *
        invSqrtRbar hR ⟨k, Nat.lt_succ_of_le (Nat.le_trans (Nat.le_add_right k m) hkm)⟩ :=
  pathMatrix_normStepBlocks_aux plant ctrl F αBar hR m k hkm f

private lemma one_kronecker_sqrtRbar_mul_of_pathMatrix {n m' p q T : ℕ} (plant : Plant n m' p q)
    (ctrl : Controller m' n) (F : Fin T → Matrix (Fin p) (Fin q) ℝ) (αBar : ℝ)
    {R : Fin (T + 1) → Matrix (Fin n) (Fin n) ℝ} (hR : ∀ j, (R j).PosDef)
    {k m : ℕ} (hkm : k + m ≤ T) (g : Fin (4 ^ m) → Fin m → Fin 4)
    (M Mbar : Matrix (Fin (4 ^ m) × (Fin n ⊕ Fin n)) (Fin n ⊕ Fin n) ℝ)
    (hM : ∀ r i j, M (r, i) j = pathMatrix (augStepBlocks plant ctrl F αBar) k m (g r) i j)
    (hMbar : ∀ r i j,
      Mbar (r, i) j = pathMatrix (normStepBlocks plant ctrl F αBar hR) k m (g r) i j) :
    ((1 : Matrix (Fin (4 ^ m)) (Fin (4 ^ m)) ℝ) ⊗ₖ
        sqrtRbar R ⟨k + m, Nat.lt_succ_of_le hkm⟩) * M =
      Mbar * sqrtRbar R ⟨k, Nat.lt_succ_of_le (Nat.le_trans (Nat.le_add_right k m) hkm)⟩ := by
  let S₂ := sqrtRbar R ⟨k + m, Nat.lt_succ_of_le hkm⟩
  let S₁ := sqrtRbar R ⟨k, Nat.lt_succ_of_le (Nat.le_trans (Nat.le_add_right k m) hkm)⟩
  let I₁ := invSqrtRbar hR ⟨k, Nat.lt_succ_of_le (Nat.le_trans (Nat.le_add_right k m) hkm)⟩
  ext ⟨r, i⟩ j
  have hL : (((1 : Matrix (Fin (4 ^ m)) (Fin (4 ^ m)) ℝ) ⊗ₖ S₂) * M) (r, i) j =
      (S₂ * pathMatrix (augStepBlocks plant ctrl F αBar) k m (g r)) i j := by
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, kronecker_apply, Matrix.one_apply, ite_mul,
      one_mul, zero_mul]
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    exact Finset.sum_congr rfl fun u _ ↦ by rw [hM r u j]
  have hR' : (Mbar * S₁) (r, i) j =
      (pathMatrix (normStepBlocks plant ctrl F αBar hR) k m (g r) * S₁) i j := by
    simp only [Matrix.mul_apply]
    exact Finset.sum_congr rfl fun u _ ↦ by rw [hMbar r i u]
  rw [hL, hR', pathMatrix_normStepBlocks plant ctrl F αBar hR hkm (g r)]
  change (S₂ * pathMatrix (augStepBlocks plant ctrl F αBar) k m (g r)) i j =
    (S₂ * pathMatrix (augStepBlocks plant ctrl F αBar) k m (g r) * I₁ * S₁) i j
  rw [Matrix.mul_assoc _ I₁ S₁, invSqrtRbar_mul_sqrtRbar hR _, Matrix.mul_one]

/-- Backward STM intertwining identity:
`(1 ⊗ₖ R̄_{k+m}^{1/2}) * ψ_{k+m, k} = ψ̄_{k+m, k} * R̄_k^{1/2}`. -/
theorem one_kronecker_sqrtRbar_mul_psiBlock {n m' p q T : ℕ} (plant : Plant n m' p q)
    (ctrl : Controller m' n) (F : Fin T → Matrix (Fin p) (Fin q) ℝ) (αBar : ℝ)
    {R : Fin (T + 1) → Matrix (Fin n) (Fin n) ℝ} (hR : ∀ j, (R j).PosDef)
    {k m : ℕ} (hkm : k + m ≤ T) :
    ((1 : Matrix (Fin (4 ^ m)) (Fin (4 ^ m)) ℝ) ⊗ₖ
        sqrtRbar R ⟨k + m, Nat.lt_succ_of_le hkm⟩) *
      psiBlock (augStepBlocks plant ctrl F αBar) k m =
      psiBarBlock plant ctrl F αBar hR k m *
        sqrtRbar R ⟨k, Nat.lt_succ_of_le (Nat.le_trans (Nat.le_add_right k m) hkm)⟩ :=
  one_kronecker_sqrtRbar_mul_of_pathMatrix plant ctrl F αBar hR hkm (baseFourEquiv m) _ _
    (fun r i j ↦ psiBlock_eq_pathMatrix _ k m r i j)
    (fun r i j ↦ by rw [psiBarBlock_def, psiBlock_eq_pathMatrix])

/-- Forward STM intertwining identity:
`(1 ⊗ₖ R̄_{k+m}^{1/2}) * ϕ_{k+m, k} = ϕ̄_{k+m, k} * R̄_k^{1/2}`. -/
theorem one_kronecker_sqrtRbar_mul_phiBlock {n m' p q T : ℕ} (plant : Plant n m' p q)
    (ctrl : Controller m' n) (F : Fin T → Matrix (Fin p) (Fin q) ℝ) (αBar : ℝ)
    {R : Fin (T + 1) → Matrix (Fin n) (Fin n) ℝ} (hR : ∀ j, (R j).PosDef)
    {k m : ℕ} (hkm : k + m ≤ T) :
    ((1 : Matrix (Fin (4 ^ m)) (Fin (4 ^ m)) ℝ) ⊗ₖ
        sqrtRbar R ⟨k + m, Nat.lt_succ_of_le hkm⟩) *
      phiBlock (augStepBlocks plant ctrl F αBar) k m =
      phiBarBlock plant ctrl F αBar hR k m *
        sqrtRbar R ⟨k, Nat.lt_succ_of_le (Nat.le_trans (Nat.le_add_right k m) hkm)⟩ :=
  one_kronecker_sqrtRbar_mul_of_pathMatrix plant ctrl F αBar hR hkm
    (fun r ↦ (baseFourEquiv m r) ∘ Fin.rev) _ _
    (fun r i j ↦ phiBlock_eq_pathMatrix _ k m r i j)
    (fun r i j ↦ by rw [phiBarBlock_def, phiBlock_eq_pathMatrix])

private lemma transpose_mul_one_kronecker_Rbar_mul_of_intertwine {n T m : ℕ}
    {R : Fin (T + 1) → Matrix (Fin n) (Fin n) ℝ} (hR : ∀ j, (R j).PosDef)
    (k₁ k₂ : Fin (T + 1))
    (M Mbar : Matrix (Fin (4 ^ m) × (Fin n ⊕ Fin n)) (Fin n ⊕ Fin n) ℝ)
    (hinter : ((1 : Matrix (Fin (4 ^ m)) (Fin (4 ^ m)) ℝ) ⊗ₖ sqrtRbar R k₂) * M =
      Mbar * sqrtRbar R k₁) :
    Mᵀ * ((1 : Matrix (Fin (4 ^ m)) (Fin (4 ^ m)) ℝ) ⊗ₖ Rbar R k₂) * M =
      sqrtRbar R k₁ * Mbarᵀ * Mbar * sqrtRbar R k₁ := by
  have hfac : (1 : Matrix (Fin (4 ^ m)) (Fin (4 ^ m)) ℝ) ⊗ₖ Rbar R k₂ =
      ((1 : Matrix (Fin (4 ^ m)) (Fin (4 ^ m)) ℝ) ⊗ₖ sqrtRbar R k₂)ᵀ *
        ((1 : Matrix (Fin (4 ^ m)) (Fin (4 ^ m)) ℝ) ⊗ₖ sqrtRbar R k₂) := by
    rw [← kroneckerMap_transpose, transpose_one, sqrtRbar_transpose, ← mul_kronecker_mul,
      Matrix.one_mul, sqrtRbar_mul_sqrtRbar (hR k₂).posSemidef]
  calc Mᵀ * ((1 : Matrix (Fin (4 ^ m)) (Fin (4 ^ m)) ℝ) ⊗ₖ Rbar R k₂) * M
      = (((1 : Matrix (Fin (4 ^ m)) (Fin (4 ^ m)) ℝ) ⊗ₖ sqrtRbar R k₂) * M)ᵀ *
          (((1 : Matrix (Fin (4 ^ m)) (Fin (4 ^ m)) ℝ) ⊗ₖ sqrtRbar R k₂) * M) := by
        rw [hfac, Matrix.transpose_mul]
        simp only [Matrix.mul_assoc]
    _ = (Mbar * sqrtRbar R k₁)ᵀ * (Mbar * sqrtRbar R k₁) := by rw [hinter]
    _ = sqrtRbar R k₁ * Mbarᵀ * Mbar * sqrtRbar R k₁ := by
        rw [Matrix.transpose_mul, sqrtRbar_transpose]
        simp only [Matrix.mul_assoc]

/-- Weighted `phiBlock` congruence identity: for `k + m ≤ T`,
`ϕ_{k+m, k}ᵀ (1 ⊗ₖ R̄_{k+m}) ϕ_{k+m, k} = R̄_k^{1/2} ϕ̄_{k+m, k}ᵀ ϕ̄_{k+m, k} R̄_k^{1/2}`. -/
theorem phiBlock_transpose_mul_one_kronecker_Rbar_mul_phiBlock {n m' p q T : ℕ}
    (plant : Plant n m' p q) (ctrl : Controller m' n) (F : Fin T → Matrix (Fin p) (Fin q) ℝ)
    (αBar : ℝ) {R : Fin (T + 1) → Matrix (Fin n) (Fin n) ℝ} (hR : ∀ j, (R j).PosDef)
    {k m : ℕ} (hkm : k + m ≤ T) :
    (phiBlock (augStepBlocks plant ctrl F αBar) k m)ᵀ *
        ((1 : Matrix (Fin (4 ^ m)) (Fin (4 ^ m)) ℝ) ⊗ₖ
          Rbar R ⟨k + m, Nat.lt_succ_of_le hkm⟩) *
        phiBlock (augStepBlocks plant ctrl F αBar) k m =
      sqrtRbar R ⟨k, Nat.lt_succ_of_le (Nat.le_trans (Nat.le_add_right k m) hkm)⟩ *
        (phiBarBlock plant ctrl F αBar hR k m)ᵀ *
        phiBarBlock plant ctrl F αBar hR k m *
        sqrtRbar R ⟨k, Nat.lt_succ_of_le (Nat.le_trans (Nat.le_add_right k m) hkm)⟩ :=
  transpose_mul_one_kronecker_Rbar_mul_of_intertwine hR _ _ _ _
    (one_kronecker_sqrtRbar_mul_phiBlock plant ctrl F αBar hR hkm)

/-- Weighted `psiBlock` congruence identity: for `k + m ≤ T`,
`ψ_{k+m, k}ᵀ (1 ⊗ₖ R̄_{k+m}) ψ_{k+m, k} = R̄_k^{1/2} ψ̄_{k+m, k}ᵀ ψ̄_{k+m, k} R̄_k^{1/2}`. -/
theorem psiBlock_transpose_mul_one_kronecker_Rbar_mul_psiBlock {n m' p q T : ℕ}
    (plant : Plant n m' p q) (ctrl : Controller m' n) (F : Fin T → Matrix (Fin p) (Fin q) ℝ)
    (αBar : ℝ) {R : Fin (T + 1) → Matrix (Fin n) (Fin n) ℝ} (hR : ∀ j, (R j).PosDef)
    {k m : ℕ} (hkm : k + m ≤ T) :
    (psiBlock (augStepBlocks plant ctrl F αBar) k m)ᵀ *
        ((1 : Matrix (Fin (4 ^ m)) (Fin (4 ^ m)) ℝ) ⊗ₖ
          Rbar R ⟨k + m, Nat.lt_succ_of_le hkm⟩) *
        psiBlock (augStepBlocks plant ctrl F αBar) k m =
      sqrtRbar R ⟨k, Nat.lt_succ_of_le (Nat.le_trans (Nat.le_add_right k m) hkm)⟩ *
        (psiBarBlock plant ctrl F αBar hR k m)ᵀ *
        psiBarBlock plant ctrl F αBar hR k m *
        sqrtRbar R ⟨k, Nat.lt_succ_of_le (Nat.le_trans (Nat.le_add_right k m) hkm)⟩ :=
  transpose_mul_one_kronecker_Rbar_mul_of_intertwine hR _ _ _ _
    (one_kronecker_sqrtRbar_mul_psiBlock plant ctrl F αBar hR hkm)

/-- Weighted `phiSTM` congruence identity: for `k ≤ l ≤ T`,
`ϕ_{l, k}ᵀ (1 ⊗ₖ R̄_l) ϕ_{l, k} = R̄_k^{1/2} ϕ̄_{l, k}ᵀ ϕ̄_{l, k} R̄_k^{1/2}`. -/
theorem phiSTM_transpose_mul_one_kronecker_Rbar_mul_phiSTM {n m' p q T : ℕ}
    (plant : Plant n m' p q) (ctrl : Controller m' n) (F : Fin T → Matrix (Fin p) (Fin q) ℝ)
    (αBar : ℝ) {R : Fin (T + 1) → Matrix (Fin n) (Fin n) ℝ} (hR : ∀ j, (R j).PosDef)
    {k l : ℕ} (hkl : k ≤ l) (hlT : l ≤ T) :
    (phiSTM (augStepBlocks plant ctrl F αBar) l k)ᵀ *
        ((1 : Matrix (Fin (4 ^ (l - k))) (Fin (4 ^ (l - k))) ℝ) ⊗ₖ
          Rbar R ⟨l, Nat.lt_succ_of_le hlT⟩) *
        phiSTM (augStepBlocks plant ctrl F αBar) l k =
      sqrtRbar R ⟨k, Nat.lt_succ_of_le (hkl.trans hlT)⟩ *
        (phiBarSTM plant ctrl F αBar hR l k)ᵀ *
        phiBarSTM plant ctrl F αBar hR l k *
        sqrtRbar R ⟨k, Nat.lt_succ_of_le (hkl.trans hlT)⟩ := by
  have hadd : k + (l - k) = l := Nat.add_sub_cancel' hkl
  have hkm : k + (l - k) ≤ T := hadd.le.trans hlT
  have h := phiBlock_transpose_mul_one_kronecker_Rbar_mul_phiBlock plant ctrl F αBar hR hkm
  simpa only [phiSTM_def, phiBarSTM_def, phiBarBlock_def, hadd] using h

/-- Weighted `psiSTM` congruence identity: for `k ≤ l ≤ T`,
`ψ_{l, k}ᵀ (1 ⊗ₖ R̄_l) ψ_{l, k} = R̄_k^{1/2} ψ̄_{l, k}ᵀ ψ̄_{l, k} R̄_k^{1/2}`. -/
theorem psiSTM_transpose_mul_one_kronecker_Rbar_mul_psiSTM {n m' p q T : ℕ}
    (plant : Plant n m' p q) (ctrl : Controller m' n) (F : Fin T → Matrix (Fin p) (Fin q) ℝ)
    (αBar : ℝ) {R : Fin (T + 1) → Matrix (Fin n) (Fin n) ℝ} (hR : ∀ j, (R j).PosDef)
    {k l : ℕ} (hkl : k ≤ l) (hlT : l ≤ T) :
    (psiSTM (augStepBlocks plant ctrl F αBar) l k)ᵀ *
        ((1 : Matrix (Fin (4 ^ (l - k))) (Fin (4 ^ (l - k))) ℝ) ⊗ₖ
          Rbar R ⟨l, Nat.lt_succ_of_le hlT⟩) *
        psiSTM (augStepBlocks plant ctrl F αBar) l k =
      sqrtRbar R ⟨k, Nat.lt_succ_of_le (hkl.trans hlT)⟩ *
        (psiBarSTM plant ctrl F αBar hR l k)ᵀ *
        psiBarSTM plant ctrl F αBar hR l k *
        sqrtRbar R ⟨k, Nat.lt_succ_of_le (hkl.trans hlT)⟩ := by
  have hadd : k + (l - k) = l := Nat.add_sub_cancel' hkl
  have hkm : k + (l - k) ≤ T := hadd.le.trans hlT
  have h := psiBlock_transpose_mul_one_kronecker_Rbar_mul_psiBlock plant ctrl F αBar hR hkm
  simpa only [psiSTM_def, psiBarSTM_def, psiBarBlock_def, hadd] using h

end Papers.arxiv_2208_01414
