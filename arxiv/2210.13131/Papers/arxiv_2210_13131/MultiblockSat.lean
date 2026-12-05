module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gustav Eriksson, Jonatan Werpers, David
   Niemelä, Niklas Wik, Valter Zethrin, Ken Mattsson, "Boundary and interface methods for energy
   stable finite difference discretizations of the dynamic beam equation", arXiv:2210.13131,
   https://arxiv.org/abs/2210.13131, DOI: https://doi.org/10.1016/j.jcp.2023.111907. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_13131.Defs
public import Papers.arxiv_2210_13131.HomogeneousSbp

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Multiblock Dual-Block Operators and Interface SBP-SAT Stability

Dual-block Kronecker-product operators, interface constraint matrices, and simultaneous
approximation term (SBP-SAT) formulations and energy-stability theorems for the piecewise
homogeneous Euler--Bernoulli dynamic beam equation across $x = 0$, on both bounded two-block
domains and periodic two-interface rings.

## Main declarations

- **Kronecker & dual-block operators**:
  `finTwoSumEquiv`, `kronecker_finTwo_eq_fromBlocks`, `dualMassMat`, `dualDiffMat`,
  `dualMassNormMat`, `dualMassNormMat_eq_dualMassMat_mul`, `dualMassNormMat_eq_mul_dualMassMat`,
  `dualMassNormMat_mul_inv_dualMassMat`, `dualMassMat_posDef`, `dualMassNormMat_posDef`,
  `dualInterfaceConstraintMat`, `dualHybridConstraintMat`, `dualRingInterfaceConstraintMat`,
  `dualRingHybridConstraintMat`, `HasDualOuterFreeBC`, `dualOuterWork`.
- **Interface SBP-SAT**:
  `dualSat1`, `dualSat2`, `dualSat3`, `dualSat4`, `dualSatOp`, `dualSatSystemMat`, `dualSatA1`,
  `dualSatA2`, `posSemidef_dualSatA1_iff`, `posSemidef_dualSatA2_iff`,
  `posSemidef_dualSatA1_of_eq`, `posSemidef_dualSatA2_of_eq`, `dualSatInterfaceEnergy`,
  `dualSatInterfaceEnergy_nonneg`, `hInner_dualDiffMat`, `hInner_dualSat3`, `hInner_dualSat4`,
  `dualSat_interface_energy_hasDerivAt`, `dualSat_energy_hasDerivAt_zero`,
  `dualSatSystemMat_isSelfAdjoint_negSemidef`, `dualOuterFreeSatOp`, `dualIbvpFreeSatSystemMat`,
  `dualIbvpFreeSatSystemMat_isSelfAdjoint_negSemidef`, `dualRingSatOp`, `dualRingSatSystemMat`,
  `dualRingSatSystemMat_isSelfAdjoint_negSemidef`.

## Source correspondence

- `report.tex` (`arXiv:2210.13131v1`):
  - Section `\label{sec: p_hom_beam}` (`\label{eq: disc_system_ode}`,
    `\label{eq: disc_inter_conds}`): `dualMassMat`, `dualDiffMat`, `dualMassNormMat`,
    `dualInterfaceConstraintMat`, `dualHybridConstraintMat`.
  - Section `\label{sec: proj_multiblock_sat}` (`\label{eq: disc_system_ode_sat}`,
    `\label{eq: disc_system_sat_enest1}`, `\label{eq: disc_multiblock_sat_params}`):
    `dualSat1`..`dualSat4`, `dualSatOp`, `dualSatSystemMat`, `dualSatA1`, `dualSatA2`,
    `posSemidef_dualSatA1_iff`, `posSemidef_dualSatA2_iff`, `dualSatInterfaceEnergy`,
    `dualSat_interface_energy_hasDerivAt`, `dualSat_energy_hasDerivAt_zero`,
    `dualSatSystemMat_isSelfAdjoint_negSemidef`,
    `dualIbvpFreeSatSystemMat_isSelfAdjoint_negSemidef`.
  - Section `\label{sec: num_exp}` (periodic two-interface ring):
    `dualRingSatOp`, `dualRingSatSystemMat`, `dualRingSatSystemMat_isSelfAdjoint_negSemidef`.
-/

@[expose] public section

namespace Papers.arxiv_2210_13131
open scoped Matrix Kronecker

section Helpers

private lemma blockNormMatrix_mul_fromBlocks {m : ℕ}
    (H B₁₁ B₁₂ B₂₁ B₂₂ : Matrix (Fin m) (Fin m) ℝ) :
    blockNormMatrix H * Matrix.fromBlocks B₁₁ B₁₂ B₂₁ B₂₂ =
      Matrix.fromBlocks (H * B₁₁) (H * B₁₂) (H * B₂₁) (H * B₂₂) := by
  simp only [blockNormMatrix_def, Matrix.fromBlocks_multiply, Matrix.zero_mul, add_zero, zero_add]

private lemma dotProduct_sumElim {m : ℕ} (a b : Fin m → ℝ) (u : Fin m ⊕ Fin m → ℝ) :
    dotProduct (Sum.elim a b) u = dotProduct a (u ∘ Sum.inl) + dotProduct b (u ∘ Sum.inr) := by
  simp [dotProduct, Fintype.sum_sum_type]

private lemma dotProduct_fromBlocks_mulVec {m : ℕ}
    (A₁₁ A₁₂ A₂₁ A₂₂ : Matrix (Fin m) (Fin m) ℝ) (u v : Fin m ⊕ Fin m → ℝ) :
    dotProduct u (Matrix.fromBlocks A₁₁ A₁₂ A₂₁ A₂₂ *ᵥ v) =
      dotProduct (u ∘ Sum.inl) (A₁₁ *ᵥ (v ∘ Sum.inl)) +
        dotProduct (u ∘ Sum.inl) (A₁₂ *ᵥ (v ∘ Sum.inr)) +
        dotProduct (u ∘ Sum.inr) (A₂₁ *ᵥ (v ∘ Sum.inl)) +
        dotProduct (u ∘ Sum.inr) (A₂₂ *ᵥ (v ∘ Sum.inr)) := by
  rw [Matrix.fromBlocks_mulVec, dotProduct_comm, dotProduct_sumElim, add_dotProduct, add_dotProduct]
  simp only [dotProduct_comm _ (u ∘ Sum.inl), dotProduct_comm _ (u ∘ Sum.inr)]; ring

private lemma dotProduct_vecMulVec_mulVec {m : ℕ} (a b u v : Fin m → ℝ) :
    dotProduct u (Matrix.vecMulVec a b *ᵥ v) = dotProduct a u * dotProduct b v := by
  simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma dotProduct_submatrix_swap_row {κ : Type*} {m : ℕ}
    (M : Matrix κ (Fin m ⊕ Fin m) ℝ) (i : κ) (x : Fin m ⊕ Fin m → ℝ) :
    dotProduct (M.submatrix id (Equiv.sumComm (Fin m) (Fin m)) i) x =
      dotProduct (M i) (x ∘ Equiv.sumComm (Fin m) (Fin m)) := by
  simp only [dotProduct, Matrix.submatrix_apply, id_eq, Fintype.sum_sum_type,
    Function.comp_apply, Equiv.sumComm_apply, Sum.swap_inl, Sum.swap_inr]; exact add_comm _ _

private lemma hInner_blockNormMatrix_mulVec {m : ℕ} (H : Matrix (Fin m) (Fin m) ℝ)
    (M : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ) (u v : Fin m ⊕ Fin m → ℝ) :
    hInner (blockNormMatrix H) u (M *ᵥ v) = dotProduct u ((blockNormMatrix H * M) *ᵥ v) := by
  rw [hInner_def, Matrix.mulVec_mulVec]

private lemma hInner_blockNormMatrix_submatrix_swap {m : ℕ} (H : Matrix (Fin m) (Fin m) ℝ)
    (M : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ) (u v : Fin m ⊕ Fin m → ℝ) :
    hInner (blockNormMatrix H) u ((M.submatrix (Equiv.sumComm (Fin m) (Fin m))
        (Equiv.sumComm (Fin m) (Fin m))) *ᵥ v) =
      hInner (blockNormMatrix H) (u ∘ Equiv.sumComm (Fin m) (Fin m))
        (M *ᵥ (v ∘ Equiv.sumComm (Fin m) (Fin m))) := by
  have h1 : ((M.submatrix (Equiv.sumComm (Fin m) (Fin m))
      (Equiv.sumComm (Fin m) (Fin m))) *ᵥ v) ∘ Sum.inl =
      (M *ᵥ (v ∘ Equiv.sumComm (Fin m) (Fin m))) ∘ Sum.inr := by
    ext i; simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, add_comm]
  have h2 : ((M.submatrix (Equiv.sumComm (Fin m) (Fin m))
      (Equiv.sumComm (Fin m) (Fin m))) *ᵥ v) ∘ Sum.inr =
      (M *ᵥ (v ∘ Equiv.sumComm (Fin m) (Fin m))) ∘ Sum.inl := by
    ext i; simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, add_comm]
  rw [hInner_blockNormMatrix, hInner_blockNormMatrix, h1, h2]
  simp only [Function.comp_def, Equiv.sumComm_apply, Sum.swap_inl, Sum.swap_inr]; exact add_comm _ _

private lemma hasDerivAt_mulVec_local {ι κ : Type*} [Fintype ι] (Q : Matrix κ ι ℝ)
    {v : ℝ → ι → ℝ} {v' : ι → ℝ} {t : ℝ} (hv : ∀ j, HasDerivAt (fun s ↦ v s j) (v' j) t)
    (i : κ) : HasDerivAt (fun s ↦ (Q *ᵥ v s) i) ((Q *ᵥ v') i) t := by
  simpa [Matrix.mulVec, dotProduct] using HasDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) ↦
    (hv j).const_mul (Q i j)

private lemma hasDerivAt_dotProduct_const {ι : Type*} [Fintype ι] (a : ι → ℝ)
    {v : ℝ → ι → ℝ} {v' : ι → ℝ} {t : ℝ} (hv : ∀ i, HasDerivAt (fun s ↦ v s i) (v' i) t) :
    HasDerivAt (fun s ↦ dotProduct a (v s)) (dotProduct a v') t := by
  simpa [dotProduct] using HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦
    (hv i).const_mul (a i)

private lemma dotProduct_mulVec_symm {ι : Type*} [Fintype ι] {Q : Matrix ι ι ℝ}
    (hQ : Q.IsSymm) (u v : ι → ℝ) : dotProduct u (Q *ᵥ v) = dotProduct v (Q *ᵥ u) :=
  hInner_symm hQ u v

private lemma isSymm_and_neg_posSemidef_of_hInner {ι : Type*} [Fintype ι] {M D : Matrix ι ι ℝ}
    (hsymm : ∀ u v : ι → ℝ, hInner M u (D *ᵥ v) = hInner M v (D *ᵥ u))
    (hnonpos : ∀ v : ι → ℝ, hInner M v (D *ᵥ v) ≤ 0) :
    (M * D).IsSymm ∧ (-(M * D)).PosSemidef := by
  classical
  have hQsymm : (M * D).IsSymm := by
    ext i j; have h := (hsymm (Pi.single j 1) (Pi.single i 1)).symm
    rw [hInner_def, hInner_def, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      Matrix.mulVec_single_one, Matrix.mulVec_single_one, single_dotProduct, single_dotProduct,
      one_mul, one_mul] at h
    simpa [Matrix.transpose_apply] using h.symm
  refine ⟨hQsymm, Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (by rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm, Matrix.transpose_neg, hQsymm.eq])
    fun v ↦ ?_⟩
  have hv := hnonpos v; rw [hInner_def, Matrix.mulVec_mulVec] at hv
  simpa [star_trivial, Matrix.neg_mulVec, dotProduct_neg] using neg_nonneg.mpr hv

private lemma dotProduct_fin4 (x y : Fin 4 → ℝ) :
    dotProduct x y = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 + x 3 * y 3 := by
  simp [dotProduct, Fin.sum_univ_four, add_assoc]

private lemma posSemidef_quad_nonneg {ι : Type*} [Fintype ι] {Q : Matrix ι ι ℝ}
    (hQ : Q.PosSemidef) (v : ι → ℝ) : 0 ≤ dotProduct v (Q *ᵥ v) := by
  simpa [star_trivial] using hQ.dotProduct_mulVec_nonneg v

end Helpers

/-! ### Kronecker Product Bridge and Dual-Block Operators -/

section KroneckerDualBlock

/-- Equivalence between `Fin 2 × Fin m` and `Fin m ⊕ Fin m`. -/
def finTwoSumEquiv (m : ℕ) : Fin 2 × Fin m ≃ Fin m ⊕ Fin m where
  toFun p := if p.1 = 0 then Sum.inl p.2 else Sum.inr p.2
  invFun s := Sum.elim (fun i ↦ (0, i)) (fun i ↦ (1, i)) s
  left_inv p := by rcases p with ⟨i, j⟩; fin_cases i <;> rfl
  right_inv s := by rcases s with i | i <;> rfl
theorem finTwoSumEquiv_def (m : ℕ) : finTwoSumEquiv m =
    { toFun := fun p ↦ if p.1 = 0 then Sum.inl p.2 else Sum.inr p.2
      invFun := Sum.elim (fun i ↦ (0, i)) (fun i ↦ (1, i))
      left_inv := (finTwoSumEquiv m).left_inv, right_inv := (finTwoSumEquiv m).right_inv } := rfl
@[simp, grind =] theorem finTwoSumEquiv_zero (m : ℕ) (i : Fin m) :
    finTwoSumEquiv m (0, i) = Sum.inl i := rfl
@[simp, grind =] theorem finTwoSumEquiv_one (m : ℕ) (i : Fin m) :
    finTwoSumEquiv m (1, i) = Sum.inr i := rfl
@[simp, grind =] theorem finTwoSumEquiv_symm_inl (m : ℕ) (i : Fin m) :
    (finTwoSumEquiv m).symm (Sum.inl i) = (0, i) := rfl
@[simp, grind =] theorem finTwoSumEquiv_symm_inr (m : ℕ) (i : Fin m) :
    (finTwoSumEquiv m).symm (Sum.inr i) = (1, i) := rfl

/-- Kronecker product with a $2 \times 2$ diagonal matrix reindexed onto `Fin m ⊕ Fin m`. -/
theorem kronecker_finTwo_eq_fromBlocks {m : ℕ} (c₁ c₂ : ℝ) (M : Matrix (Fin m) (Fin m) ℝ) :
    (Matrix.diagonal ![c₁, c₂] ⊗ₖ M).submatrix
        (finTwoSumEquiv m).symm (finTwoSumEquiv m).symm =
      Matrix.fromBlocks (c₁ • M) 0 0 (c₂ • M) := by
  ext i j; rcases i with i | i <;> rcases j with j | j <;> simp

/-- Dual-block mass matrix $B \otimes I_m = \mathrm{diag}(b_1 I_m, b_2 I_m)$. -/
def dualMassMat (b₁ b₂ : ℝ) (m : ℕ) : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ :=
  Matrix.fromBlocks (b₁ • 1) 0 0 (b₂ • 1)
theorem dualMassMat_def (b₁ b₂ : ℝ) (m : ℕ) :
    dualMassMat b₁ b₂ m = Matrix.fromBlocks (b₁ • 1) 0 0 (b₂ • 1) := rfl
/-- Kronecker-product characterization of `dualMassMat`. -/
theorem dualMassMat_eq_kronecker (b₁ b₂ : ℝ) (m : ℕ) : dualMassMat b₁ b₂ m =
    (Matrix.diagonal ![b₁, b₂] ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℝ)).submatrix
      (finTwoSumEquiv m).symm (finTwoSumEquiv m).symm :=
  (kronecker_finTwo_eq_fromBlocks b₁ b₂ 1).symm
@[simp, grind =] theorem dualMassMat_transpose (b₁ b₂ : ℝ) (m : ℕ) :
    (dualMassMat b₁ b₂ m)ᵀ = dualMassMat b₁ b₂ m := by
  simp only [dualMassMat_def, Matrix.fromBlocks_transpose, Matrix.transpose_smul,
    Matrix.transpose_one, Matrix.transpose_zero]
/-- Symmetry of `dualMassMat b₁ b₂ m`. -/
theorem dualMassMat_isSymm (b₁ b₂ : ℝ) (m : ℕ) : (dualMassMat b₁ b₂ m).IsSymm :=
  dualMassMat_transpose b₁ b₂ m
/-- Right-inverse identity for `dualMassMat` when $b_1, b_2 \ne 0$. -/
theorem dualMassMat_mul_inv {b₁ b₂ : ℝ} (hb₁ : b₁ ≠ 0) (hb₂ : b₂ ≠ 0) (m : ℕ) :
    dualMassMat b₁ b₂ m * dualMassMat b₁⁻¹ b₂⁻¹ m = 1 := by
  simp only [dualMassMat_def, Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul,
    smul_zero, add_zero, zero_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
    smul_smul, inv_mul_cancel₀ hb₁, inv_mul_cancel₀ hb₂, one_smul, Matrix.fromBlocks_one]
/-- Explicit inverse `(dualMassMat b₁ b₂ m)⁻¹ = dualMassMat b₁⁻¹ b₂⁻¹ m`. -/
theorem dualMassMat_inv {b₁ b₂ : ℝ} (hb₁ : b₁ ≠ 0) (hb₂ : b₂ ≠ 0) (m : ℕ) :
    (dualMassMat b₁ b₂ m)⁻¹ = dualMassMat b₁⁻¹ b₂⁻¹ m :=
  Matrix.inv_eq_right_inv (dualMassMat_mul_inv hb₁ hb₂ m)

/-- Dual-block fourth-derivative matrix $A \otimes D_4 = \mathrm{diag}(a_1 D_4, a_2 D_4)$. -/
def dualDiffMat {m : ℕ} (a₁ a₂ : ℝ) (D4 : Matrix (Fin m) (Fin m) ℝ) :
    Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ := Matrix.fromBlocks (a₁ • D4) 0 0 (a₂ • D4)
theorem dualDiffMat_def {m : ℕ} (a₁ a₂ : ℝ) (D4 : Matrix (Fin m) (Fin m) ℝ) :
    dualDiffMat a₁ a₂ D4 = Matrix.fromBlocks (a₁ • D4) 0 0 (a₂ • D4) := rfl
/-- Kronecker-product characterization of `dualDiffMat`. -/
theorem dualDiffMat_eq_kronecker {m : ℕ} (a₁ a₂ : ℝ) (D4 : Matrix (Fin m) (Fin m) ℝ) :
    dualDiffMat a₁ a₂ D4 = (Matrix.diagonal ![a₁, a₂] ⊗ₖ D4).submatrix
      (finTwoSumEquiv m).symm (finTwoSumEquiv m).symm :=
  (kronecker_finTwo_eq_fromBlocks a₁ a₂ D4).symm

/-- Dual-block mass-weighted norm matrix $B \otimes H = \mathrm{diag}(b_1 H, b_2 H)$. -/
def dualMassNormMat {m : ℕ} (b₁ b₂ : ℝ) (H : Matrix (Fin m) (Fin m) ℝ) :
    Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ := Matrix.fromBlocks (b₁ • H) 0 0 (b₂ • H)
theorem dualMassNormMat_def {m : ℕ} (b₁ b₂ : ℝ) (H : Matrix (Fin m) (Fin m) ℝ) :
    dualMassNormMat b₁ b₂ H = Matrix.fromBlocks (b₁ • H) 0 0 (b₂ • H) := rfl
/-- Kronecker-product characterization of `dualMassNormMat`. -/
theorem dualMassNormMat_eq_kronecker {m : ℕ} (b₁ b₂ : ℝ) (H : Matrix (Fin m) (Fin m) ℝ) :
    dualMassNormMat b₁ b₂ H = (Matrix.diagonal ![b₁, b₂] ⊗ₖ H).submatrix
      (finTwoSumEquiv m).symm (finTwoSumEquiv m).symm :=
  (kronecker_finTwo_eq_fromBlocks b₁ b₂ H).symm
/-- Factorization $B \otimes H = (B \otimes I_m)(I_2 \otimes H)$. -/
theorem dualMassNormMat_eq_dualMassMat_mul {m : ℕ} (b₁ b₂ : ℝ) (H : Matrix (Fin m) (Fin m) ℝ) :
    dualMassNormMat b₁ b₂ H = dualMassMat b₁ b₂ m * blockNormMatrix H := by
  simp only [dualMassNormMat_def, dualMassMat_def, blockNormMatrix_def, Matrix.fromBlocks_multiply,
    Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.smul_mul, Matrix.one_mul]
/-- Commutation factorization $B \otimes H = (I_2 \otimes H)(B \otimes I_m)$. -/
theorem dualMassNormMat_eq_mul_dualMassMat {m : ℕ} (b₁ b₂ : ℝ) (H : Matrix (Fin m) (Fin m) ℝ) :
    dualMassNormMat b₁ b₂ H = blockNormMatrix H * dualMassMat b₁ b₂ m := by
  simp only [dualMassNormMat_def, dualMassMat_def, blockNormMatrix_def, Matrix.fromBlocks_multiply,
    Matrix.mul_zero, smul_zero, add_zero, zero_add, Matrix.mul_smul, Matrix.mul_one]

/-- Cancellation $(B \otimes H) ((B \otimes I_m)^{-1} M) = \bar{H} M$ when $b_1, b_2 \ne 0$. -/
theorem dualMassNormMat_mul_inv_dualMassMat {m : ℕ} {b₁ b₂ : ℝ} (hb₁ : b₁ ≠ 0)
    (hb₂ : b₂ ≠ 0) (H : Matrix (Fin m) (Fin m) ℝ)
    (M : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ) :
    dualMassNormMat b₁ b₂ H * ((dualMassMat b₁ b₂ m)⁻¹ * M) = blockNormMatrix H * M := by
  rw [dualMassNormMat_eq_mul_dualMassMat, Matrix.mul_assoc,
    ← Matrix.mul_assoc (dualMassMat b₁ b₂ m), dualMassMat_inv hb₁ hb₂ m,
    dualMassMat_mul_inv hb₁ hb₂ m, Matrix.one_mul]

@[simp, grind =] theorem dualMassNormMat_transpose {m : ℕ} (b₁ b₂ : ℝ)
    (H : Matrix (Fin m) (Fin m) ℝ) : (dualMassNormMat b₁ b₂ H)ᵀ = dualMassNormMat b₁ b₂ Hᵀ := by
  simp only [dualMassNormMat_def, Matrix.fromBlocks_transpose, Matrix.transpose_smul,
    Matrix.transpose_zero]
/-- Symmetry of `dualMassNormMat b₁ b₂ H` when $H$ is symmetric. -/
theorem dualMassNormMat_isSymm {m : ℕ} (b₁ b₂ : ℝ) {H : Matrix (Fin m) (Fin m) ℝ}
    (hH : H.IsSymm) : (dualMassNormMat b₁ b₂ H).IsSymm := by
  rw [Matrix.IsSymm, dualMassNormMat_transpose, hH.eq]
/-- Positive definiteness of `dualMassNormMat b₁ b₂ H` when $b_1, b_2 > 0$ and $H > 0$. -/
theorem dualMassNormMat_posDef {m : ℕ} {b₁ b₂ : ℝ} (hb₁ : 0 < b₁) (hb₂ : 0 < b₂)
    {H : Matrix (Fin m) (Fin m) ℝ} (hH : H.PosDef) : (dualMassNormMat b₁ b₂ H).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr (dualMassNormMat_isSymm b₁ b₂ hH.isHermitian)) fun x hx ↦ ?_
  have hsum : star x ⬝ᵥ dualMassNormMat b₁ b₂ H *ᵥ x =
      b₁ * ((x ∘ Sum.inl) ⬝ᵥ (H *ᵥ (x ∘ Sum.inl))) +
        b₂ * ((x ∘ Sum.inr) ⬝ᵥ (H *ᵥ (x ∘ Sum.inr))) := by
    simp only [star_trivial, dualMassNormMat_def, dotProduct_fromBlocks_mulVec, Matrix.zero_mulVec,
      dotProduct_zero, add_zero, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  rw [hsum]
  have hL0 : 0 ≤ (x ∘ Sum.inl) ⬝ᵥ (H *ᵥ (x ∘ Sum.inl)) := by
    simpa [star_trivial] using hH.posSemidef.dotProduct_mulVec_nonneg (x ∘ Sum.inl)
  have hR0 : 0 ≤ (x ∘ Sum.inr) ⬝ᵥ (H *ᵥ (x ∘ Sum.inr)) := by
    simpa [star_trivial] using hH.posSemidef.dotProduct_mulVec_nonneg (x ∘ Sum.inr)
  by_cases hL : x ∘ Sum.inl = 0
  · have hR : x ∘ Sum.inr ≠ 0 := fun hR ↦ hx (by
      ext i; rcases i with i | i; exacts [congr_fun hL i, congr_fun hR i])
    exact add_pos_of_nonneg_of_pos (mul_nonneg hb₁.le hL0)
      (mul_pos hb₂ (by simpa [star_trivial] using hH.dotProduct_mulVec_pos hR))
  · exact add_pos_of_pos_of_nonneg
      (mul_pos hb₁ (by simpa [star_trivial] using hH.dotProduct_mulVec_pos hL))
      (mul_nonneg hb₂.le hR0)
/-- Positive definiteness of `dualMassMat b₁ b₂ m` when $b_1, b_2 > 0$. -/
theorem dualMassMat_posDef {b₁ b₂ : ℝ} (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (m : ℕ) :
    (dualMassMat b₁ b₂ m).PosDef := by
  have h1 : (1 : Matrix (Fin m) (Fin m) ℝ).PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos Matrix.isHermitian_one fun x hx ↦ ?_
    obtain ⟨i₀, hi₀⟩ : ∃ i, x i ≠ 0 := by by_contra h; push Not at h; exact hx (funext h)
    simpa [star_trivial, Matrix.one_mulVec, dotProduct, sq] using
      Finset.sum_pos' (fun i _ ↦ sq_nonneg (x i)) ⟨i₀, Finset.mem_univ i₀, sq_pos_of_ne_zero hi₀⟩
  simpa only [dualMassMat_def, dualMassNormMat_def] using dualMassNormMat_posDef hb₁ hb₂ h1

@[simp, grind =] theorem hInner_dualMassNormMat {m : ℕ} (b₁ b₂ : ℝ) (H : Matrix (Fin m) (Fin m) ℝ)
    (u v : Fin m ⊕ Fin m → ℝ) : hInner (dualMassNormMat b₁ b₂ H) u v =
      b₁ * hInner H (u ∘ Sum.inl) (v ∘ Sum.inl) + b₂ * hInner H (u ∘ Sum.inr) (v ∘ Sum.inr) := by
  simp only [hInner_def, dualMassNormMat_def, dotProduct_fromBlocks_mulVec, Matrix.zero_mulVec,
    dotProduct_zero, add_zero, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
@[simp, grind =] theorem hNormSq_dualMassNormMat {m : ℕ} (b₁ b₂ : ℝ) (H : Matrix (Fin m) (Fin m) ℝ)
    (u : Fin m ⊕ Fin m → ℝ) : hNormSq (dualMassNormMat b₁ b₂ H) u =
      b₁ * hNormSq H (u ∘ Sum.inl) + b₂ * hNormSq H (u ∘ Sum.inr) :=
  hInner_dualMassNormMat b₁ b₂ H u u
/-- Inner product identity $(u, (B \otimes I_m) v)_{\bar{H}} = (u, v)_{B \otimes H}$. -/
theorem hInner_blockNormMatrix_dualMassMat {m : ℕ} (b₁ b₂ : ℝ) (H : Matrix (Fin m) (Fin m) ℝ)
    (u v : Fin m ⊕ Fin m → ℝ) :
    hInner (blockNormMatrix H) u (dualMassMat b₁ b₂ m *ᵥ v) =
      hInner (dualMassNormMat b₁ b₂ H) u v := by
  rw [hInner_def, Matrix.mulVec_mulVec, ← dualMassNormMat_eq_mul_dualMassMat, hInner_def]

/-- Four-row interface constraint matrix $L$ enforcing $u, u_x, a u_{xx}, a u_{xxx}$ continuity. -/
def dualInterfaceConstraintMat {m : ℕ} (S : FourthDerivSbpOp m) (a₁ a₂ : ℝ) :
    Matrix (Fin 4) (Fin m ⊕ Fin m) ℝ :=
  Matrix.of fun i ↦ match i with
    | 0 => Sum.elim (boundaryRightVec m) (-boundaryLeftVec m) | 1 => Sum.elim S.d1R S.d1L
    | 2 => Sum.elim (a₁ • S.d2R) (a₂ • S.d2L) | 3 => Sum.elim (a₁ • S.d3R) (a₂ • S.d3L)
theorem dualInterfaceConstraintMat_def {m : ℕ} (S : FourthDerivSbpOp m) (a₁ a₂ : ℝ) :
    dualInterfaceConstraintMat S a₁ a₂ = Matrix.of fun i ↦ match i with
      | 0 => Sum.elim (boundaryRightVec m) (-boundaryLeftVec m) | 1 => Sum.elim S.d1R S.d1L
      | 2 => Sum.elim (a₁ • S.d2R) (a₂ • S.d2L) | 3 => Sum.elim (a₁ • S.d3R) (a₂ • S.d3L) := rfl

/-- Two-row hybrid interface constraint matrix $L$ enforcing continuity of $u$ and $u_x$. -/
def dualHybridConstraintMat {m : ℕ} (S : FourthDerivSbpOp m) : Matrix (Fin 2) (Fin m ⊕ Fin m) ℝ :=
  Matrix.of fun i ↦ match i with
    | 0 => Sum.elim (boundaryRightVec m) (-boundaryLeftVec m) | 1 => Sum.elim S.d1R S.d1L
theorem dualHybridConstraintMat_def {m : ℕ} (S : FourthDerivSbpOp m) :
    dualHybridConstraintMat S = Matrix.of fun i ↦ match i with
      | 0 => Sum.elim (boundaryRightVec m) (-boundaryLeftVec m) | 1 => Sum.elim S.d1R S.d1L := rfl

/-- Periodic two-interface constraint matrix on `Fin 4 ⊕ Fin 4`. -/
def dualRingInterfaceConstraintMat {m : ℕ} (S : FourthDerivSbpOp m) (a₁ a₂ : ℝ) :
    Matrix (Fin 4 ⊕ Fin 4) (Fin m ⊕ Fin m) ℝ :=
  Sum.elim (dualInterfaceConstraintMat S a₁ a₂)
    ((dualInterfaceConstraintMat S a₂ a₁).submatrix id (Equiv.sumComm (Fin m) (Fin m)))
theorem dualRingInterfaceConstraintMat_def {m : ℕ} (S : FourthDerivSbpOp m) (a₁ a₂ : ℝ) :
    dualRingInterfaceConstraintMat S a₁ a₂ = Sum.elim (dualInterfaceConstraintMat S a₁ a₂)
      ((dualInterfaceConstraintMat S a₂ a₁).submatrix id (Equiv.sumComm (Fin m) (Fin m))) := rfl

/-- Periodic two-interface hybrid constraint matrix on `Fin 2 ⊕ Fin 2`. -/
def dualRingHybridConstraintMat {m : ℕ} (S : FourthDerivSbpOp m) :
    Matrix (Fin 2 ⊕ Fin 2) (Fin m ⊕ Fin m) ℝ :=
  Sum.elim (dualHybridConstraintMat S)
    ((dualHybridConstraintMat S).submatrix id (Equiv.sumComm (Fin m) (Fin m)))
theorem dualRingHybridConstraintMat_def {m : ℕ} (S : FourthDerivSbpOp m) :
    dualRingHybridConstraintMat S = Sum.elim (dualHybridConstraintMat S)
      ((dualHybridConstraintMat S).submatrix id (Equiv.sumComm (Fin m) (Fin m))) := rfl

/-- Homogeneous outer free boundary conditions $d_{2;l}^\top w^{(1)} = d_{3;l}^\top w^{(1)} = 0$
and $d_{2;r}^\top w^{(2)} = d_{3;r}^\top w^{(2)} = 0$. -/
def HasDualOuterFreeBC {m : ℕ} (S : FourthDerivSbpOp m) (w : Fin m ⊕ Fin m → ℝ) : Prop :=
  dotProduct S.d2L (w ∘ Sum.inl) = 0 ∧ dotProduct S.d3L (w ∘ Sum.inl) = 0 ∧
    dotProduct S.d2R (w ∘ Sum.inr) = 0 ∧ dotProduct S.d3R (w ∘ Sum.inr) = 0
theorem hasDualOuterFreeBC_def {m : ℕ} (S : FourthDerivSbpOp m) (w : Fin m ⊕ Fin m → ℝ) :
    HasDualOuterFreeBC S w = (dotProduct S.d2L (w ∘ Sum.inl) = 0 ∧
      dotProduct S.d3L (w ∘ Sum.inl) = 0 ∧ dotProduct S.d2R (w ∘ Sum.inr) = 0 ∧
      dotProduct S.d3R (w ∘ Sum.inr) = 0) := rfl
@[simp, grind =] theorem hasDualOuterFreeBC_iff {m : ℕ} (S : FourthDerivSbpOp m)
    (w : Fin m ⊕ Fin m → ℝ) : HasDualOuterFreeBC S w ↔ dotProduct S.d2L (w ∘ Sum.inl) = 0 ∧
      dotProduct S.d3L (w ∘ Sum.inl) = 0 ∧ dotProduct S.d2R (w ∘ Sum.inr) = 0 ∧
      dotProduct S.d3R (w ∘ Sum.inr) = 0 := Iff.rfl

/-- Outer boundary work bilinear form. -/
def dualOuterWork {m : ℕ} (S : FourthDerivSbpOp m) (a₁ a₂ : ℝ) (u v : Fin m ⊕ Fin m → ℝ) : ℝ :=
  a₁ * (dotProduct (boundaryLeftVec m) (u ∘ Sum.inl) * dotProduct S.d3L (v ∘ Sum.inl) +
      dotProduct S.d1L (u ∘ Sum.inl) * dotProduct S.d2L (v ∘ Sum.inl)) +
    a₂ * (dotProduct (boundaryRightVec m) (u ∘ Sum.inr) * dotProduct S.d3R (v ∘ Sum.inr) -
      dotProduct S.d1R (u ∘ Sum.inr) * dotProduct S.d2R (v ∘ Sum.inr))
theorem dualOuterWork_def {m : ℕ} (S : FourthDerivSbpOp m) (a₁ a₂ : ℝ) (u v : Fin m ⊕ Fin m → ℝ) :
    dualOuterWork S a₁ a₂ u v =
      a₁ * (dotProduct (boundaryLeftVec m) (u ∘ Sum.inl) * dotProduct S.d3L (v ∘ Sum.inl) +
          dotProduct S.d1L (u ∘ Sum.inl) * dotProduct S.d2L (v ∘ Sum.inl)) +
        a₂ * (dotProduct (boundaryRightVec m) (u ∘ Sum.inr) * dotProduct S.d3R (v ∘ Sum.inr) -
          dotProduct S.d1R (u ∘ Sum.inr) * dotProduct S.d2R (v ∘ Sum.inr)) := rfl

end KroneckerDualBlock

/-! ### Interface SBP-SAT Formulation and Stability -/

section InterfaceSat

/-- First interface SAT operator $SAT_1$ penalizing $e_r^\top v^{(1)} - e_l^\top v^{(2)}$. -/
noncomputable def dualSat1 {m : ℕ} (S : FourthDerivSbpOp m) (a₁ a₂ τ : ℝ) :
    Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ :=
  let c₁ := (τ / S.h ^ 3) • boundaryRightVec m + (a₁ / 2) • S.d3R
  let c₂ := (τ / S.h ^ 3) • boundaryLeftVec m + (a₂ / 2) • S.d3L
  Matrix.fromBlocks (-(S.H⁻¹ * Matrix.vecMulVec c₁ (boundaryRightVec m)))
    (S.H⁻¹ * Matrix.vecMulVec c₁ (boundaryLeftVec m))
    (S.H⁻¹ * Matrix.vecMulVec c₂ (boundaryRightVec m))
    (-(S.H⁻¹ * Matrix.vecMulVec c₂ (boundaryLeftVec m)))
theorem dualSat1_def {m : ℕ} (S : FourthDerivSbpOp m) (a₁ a₂ τ : ℝ) :
    dualSat1 S a₁ a₂ τ =
      let c₁ := (τ / S.h ^ 3) • boundaryRightVec m + (a₁ / 2) • S.d3R
      let c₂ := (τ / S.h ^ 3) • boundaryLeftVec m + (a₂ / 2) • S.d3L
      Matrix.fromBlocks (-(S.H⁻¹ * Matrix.vecMulVec c₁ (boundaryRightVec m)))
        (S.H⁻¹ * Matrix.vecMulVec c₁ (boundaryLeftVec m))
        (S.H⁻¹ * Matrix.vecMulVec c₂ (boundaryRightVec m))
        (-(S.H⁻¹ * Matrix.vecMulVec c₂ (boundaryLeftVec m))) := rfl

/-- Second interface SAT operator $SAT_2$ penalizing $d_{1;r}^\top v^{(1)} +
d_{1;l}^\top v^{(2)}$. -/
noncomputable def dualSat2 {m : ℕ} (S : FourthDerivSbpOp m) (a₁ a₂ σ : ℝ) :
    Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ :=
  let c₁ := (σ / S.h) • S.d1R - (a₁ / 2) • S.d2R
  let c₂ := (σ / S.h) • S.d1L + (a₂ / 2) • S.d2L
  Matrix.fromBlocks (-(S.H⁻¹ * Matrix.vecMulVec c₁ S.d1R))
    (-(S.H⁻¹ * Matrix.vecMulVec c₁ S.d1L)) (-(S.H⁻¹ * Matrix.vecMulVec c₂ S.d1R))
    (-(S.H⁻¹ * Matrix.vecMulVec c₂ S.d1L))
theorem dualSat2_def {m : ℕ} (S : FourthDerivSbpOp m) (a₁ a₂ σ : ℝ) :
    dualSat2 S a₁ a₂ σ =
      let c₁ := (σ / S.h) • S.d1R - (a₁ / 2) • S.d2R
      let c₂ := (σ / S.h) • S.d1L + (a₂ / 2) • S.d2L
      Matrix.fromBlocks (-(S.H⁻¹ * Matrix.vecMulVec c₁ S.d1R))
        (-(S.H⁻¹ * Matrix.vecMulVec c₁ S.d1L)) (-(S.H⁻¹ * Matrix.vecMulVec c₂ S.d1R))
        (-(S.H⁻¹ * Matrix.vecMulVec c₂ S.d1L)) := rfl

/-- Third interface SAT operator $SAT_3$ coupling $(d_1, d_2)$ traces. -/
noncomputable def dualSat3 {m : ℕ} (S : FourthDerivSbpOp m) (a₁ a₂ : ℝ) :
    Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ :=
  Matrix.fromBlocks (-((a₁ / 2) • (S.H⁻¹ * Matrix.vecMulVec S.d1R S.d2R)))
    (-((a₂ / 2) • (S.H⁻¹ * Matrix.vecMulVec S.d1R S.d2L)))
    ((a₁ / 2) • (S.H⁻¹ * Matrix.vecMulVec S.d1L S.d2R))
    ((a₂ / 2) • (S.H⁻¹ * Matrix.vecMulVec S.d1L S.d2L))
theorem dualSat3_def {m : ℕ} (S : FourthDerivSbpOp m) (a₁ a₂ : ℝ) :
    dualSat3 S a₁ a₂ = Matrix.fromBlocks (-((a₁ / 2) • (S.H⁻¹ * Matrix.vecMulVec S.d1R S.d2R)))
      (-((a₂ / 2) • (S.H⁻¹ * Matrix.vecMulVec S.d1R S.d2L)))
      ((a₁ / 2) • (S.H⁻¹ * Matrix.vecMulVec S.d1L S.d2R))
      ((a₂ / 2) • (S.H⁻¹ * Matrix.vecMulVec S.d1L S.d2L)) := rfl

/-- Fourth interface SAT operator $SAT_4$ coupling $(e, d_3)$ traces. -/
noncomputable def dualSat4 {m : ℕ} (S : FourthDerivSbpOp m) (a₁ a₂ : ℝ) :
    Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ :=
  Matrix.fromBlocks ((a₁ / 2) • (S.H⁻¹ * Matrix.vecMulVec (boundaryRightVec m) S.d3R))
    ((a₂ / 2) • (S.H⁻¹ * Matrix.vecMulVec (boundaryRightVec m) S.d3L))
    ((a₁ / 2) • (S.H⁻¹ * Matrix.vecMulVec (boundaryLeftVec m) S.d3R))
    ((a₂ / 2) • (S.H⁻¹ * Matrix.vecMulVec (boundaryLeftVec m) S.d3L))
theorem dualSat4_def {m : ℕ} (S : FourthDerivSbpOp m) (a₁ a₂ : ℝ) :
    dualSat4 S a₁ a₂ = Matrix.fromBlocks
      ((a₁ / 2) • (S.H⁻¹ * Matrix.vecMulVec (boundaryRightVec m) S.d3R))
      ((a₂ / 2) • (S.H⁻¹ * Matrix.vecMulVec (boundaryRightVec m) S.d3L))
      ((a₁ / 2) • (S.H⁻¹ * Matrix.vecMulVec (boundaryLeftVec m) S.d3R))
      ((a₂ / 2) • (S.H⁻¹ * Matrix.vecMulVec (boundaryLeftVec m) S.d3L)) := rfl

/-- Combined single-interface SAT matrix $SAT_1 + SAT_2 + SAT_3 + SAT_4$. -/
noncomputable def dualSatOp {m : ℕ} (S : FourthDerivSbpOp m) (a₁ a₂ τ σ : ℝ) :
    Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ :=
  dualSat1 S a₁ a₂ τ + dualSat2 S a₁ a₂ σ + dualSat3 S a₁ a₂ + dualSat4 S a₁ a₂
theorem dualSatOp_def {m : ℕ} (S : FourthDerivSbpOp m) (a₁ a₂ τ σ : ℝ) :
    dualSatOp S a₁ a₂ τ σ =
      dualSat1 S a₁ a₂ τ + dualSat2 S a₁ a₂ σ + dualSat3 S a₁ a₂ + dualSat4 S a₁ a₂ := rfl

/-- Single-interface SBP-SAT ODE system matrix $(B \otimes I_m)^{-1} (-(A \otimes D_4) + SAT)$. -/
noncomputable def dualSatSystemMat {m : ℕ} (S : FourthDerivSbpOp m) (a₁ a₂ b₁ b₂ τ σ : ℝ) :
    Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ :=
  (dualMassMat b₁ b₂ m)⁻¹ * (-dualDiffMat a₁ a₂ S.D4 + dualSatOp S a₁ a₂ τ σ)
theorem dualSatSystemMat_def {m : ℕ} (S : FourthDerivSbpOp m) (a₁ a₂ b₁ b₂ τ σ : ℝ) :
    dualSatSystemMat S a₁ a₂ b₁ b₂ τ σ =
      (dualMassMat b₁ b₂ m)⁻¹ * (-dualDiffMat a₁ a₂ S.D4 + dualSatOp S a₁ a₂ τ σ) := rfl

/-- Trace vector $w_1 = [e_r^\top v^{(1)}, d_{3;r}^\top v^{(1)}, e_l^\top v^{(2)},
d_{3;l}^\top v^{(2)}]^\top$. -/
def dualSatW1 {m : ℕ} (S : FourthDerivSbpOp m) (w : Fin m ⊕ Fin m → ℝ) : Fin 4 → ℝ :=
  fun i ↦ match i with
    | 0 => dotProduct (boundaryRightVec m) (w ∘ Sum.inl) | 1 => dotProduct S.d3R (w ∘ Sum.inl)
    | 2 => dotProduct (boundaryLeftVec m) (w ∘ Sum.inr) | 3 => dotProduct S.d3L (w ∘ Sum.inr)
theorem dualSatW1_def {m : ℕ} (S : FourthDerivSbpOp m) (w : Fin m ⊕ Fin m → ℝ) :
    dualSatW1 S w = fun i ↦ match i with
      | 0 => dotProduct (boundaryRightVec m) (w ∘ Sum.inl) | 1 => dotProduct S.d3R (w ∘ Sum.inl)
      | 2 => dotProduct (boundaryLeftVec m) (w ∘ Sum.inr)
      | 3 => dotProduct S.d3L (w ∘ Sum.inr) := rfl

/-- Trace vector $w_2 = [d_{1;r}^\top v^{(1)}, d_{2;r}^\top v^{(1)}, d_{1;l}^\top v^{(2)},
d_{2;l}^\top v^{(2)}]^\top$. -/
def dualSatW2 {m : ℕ} (S : FourthDerivSbpOp m) (w : Fin m ⊕ Fin m → ℝ) : Fin 4 → ℝ :=
  fun i ↦ match i with
    | 0 => dotProduct S.d1R (w ∘ Sum.inl) | 1 => dotProduct S.d2R (w ∘ Sum.inl)
    | 2 => dotProduct S.d1L (w ∘ Sum.inr) | 3 => dotProduct S.d2L (w ∘ Sum.inr)
theorem dualSatW2_def {m : ℕ} (S : FourthDerivSbpOp m) (w : Fin m ⊕ Fin m → ℝ) :
    dualSatW2 S w = fun i ↦ match i with
      | 0 => dotProduct S.d1R (w ∘ Sum.inl) | 1 => dotProduct S.d2R (w ∘ Sum.inl)
      | 2 => dotProduct S.d1L (w ∘ Sum.inr) | 3 => dotProduct S.d2L (w ∘ Sum.inr) := rfl

/-- $4 \times 4$ interface matrix $A_1$ governing $(e_r, d_{3;r}, e_l, d_{3;l})$. -/
noncomputable def dualSatA1 (a₁ a₂ h αIII τ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => τ / h ^ 3 | 0, 1 => a₁ / 2 | 0, 2 => -τ / h ^ 3 | 0, 3 => -a₂ / 2
    | 1, 0 => a₁ / 2 | 1, 1 => a₁ * h ^ 3 * αIII | 1, 2 => -a₁ / 2 | 1, 3 => 0
    | 2, 0 => -τ / h ^ 3 | 2, 1 => -a₁ / 2 | 2, 2 => τ / h ^ 3 | 2, 3 => a₂ / 2
    | 3, 0 => -a₂ / 2 | 3, 1 => 0 | 3, 2 => a₂ / 2 | 3, 3 => a₂ * h ^ 3 * αIII
theorem dualSatA1_def (a₁ a₂ h αIII τ : ℝ) :
    dualSatA1 a₁ a₂ h αIII τ = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => τ / h ^ 3 | 0, 1 => a₁ / 2 | 0, 2 => -τ / h ^ 3 | 0, 3 => -a₂ / 2
      | 1, 0 => a₁ / 2 | 1, 1 => a₁ * h ^ 3 * αIII | 1, 2 => -a₁ / 2 | 1, 3 => 0
      | 2, 0 => -τ / h ^ 3 | 2, 1 => -a₁ / 2 | 2, 2 => τ / h ^ 3 | 2, 3 => a₂ / 2
      | 3, 0 => -a₂ / 2 | 3, 1 => 0 | 3, 2 => a₂ / 2 | 3, 3 => a₂ * h ^ 3 * αIII := rfl
/-- Symmetry of `dualSatA1`. -/
theorem dualSatA1_isSymm (a₁ a₂ h αIII τ : ℝ) : (dualSatA1 a₁ a₂ h αIII τ).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- $4 \times 4$ interface matrix $A_2$ governing $(d_{1;r}, d_{2;r}, d_{1;l}, d_{2;l})$. -/
noncomputable def dualSatA2 (a₁ a₂ h αII σ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => σ / h | 0, 1 => -a₁ / 2 | 0, 2 => σ / h | 0, 3 => a₂ / 2
    | 1, 0 => -a₁ / 2 | 1, 1 => a₁ * h * αII | 1, 2 => -a₁ / 2 | 1, 3 => 0
    | 2, 0 => σ / h | 2, 1 => -a₁ / 2 | 2, 2 => σ / h | 2, 3 => a₂ / 2
    | 3, 0 => a₂ / 2 | 3, 1 => 0 | 3, 2 => a₂ / 2 | 3, 3 => a₂ * h * αII
theorem dualSatA2_def (a₁ a₂ h αII σ : ℝ) :
    dualSatA2 a₁ a₂ h αII σ = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => σ / h | 0, 1 => -a₁ / 2 | 0, 2 => σ / h | 0, 3 => a₂ / 2
      | 1, 0 => -a₁ / 2 | 1, 1 => a₁ * h * αII | 1, 2 => -a₁ / 2 | 1, 3 => 0
      | 2, 0 => σ / h | 2, 1 => -a₁ / 2 | 2, 2 => σ / h | 2, 3 => a₂ / 2
      | 3, 0 => a₂ / 2 | 3, 1 => 0 | 3, 2 => a₂ / 2 | 3, 3 => a₂ * h * αII := rfl
/-- Symmetry of `dualSatA2`. -/
theorem dualSatA2_isSymm (a₁ a₂ h αII σ : ℝ) : (dualSatA2 a₁ a₂ h αII σ).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

private lemma dotProduct_dualSatA1_mulVec (a₁ a₂ h αIII τ : ℝ) (hh : h ≠ 0) (hα : αIII ≠ 0)
    (u : Fin 4 → ℝ) : dotProduct u (dualSatA1 a₁ a₂ h αIII τ *ᵥ u) =
      a₁ * h ^ 3 * αIII * (u 1 + (u 0 - u 2) / (2 * h ^ 3 * αIII)) ^ 2 +
        a₂ * h ^ 3 * αIII * (u 3 - (u 0 - u 2) / (2 * h ^ 3 * αIII)) ^ 2 +
        (τ - (a₁ + a₂) / (4 * αIII)) / h ^ 3 * (u 0 - u 2) ^ 2 := by
  simp only [dotProduct_fin4, Matrix.mulVec, dualSatA1_def, Matrix.of_apply]; field_simp; ring

private lemma dotProduct_dualSatA2_mulVec (a₁ a₂ h αII σ : ℝ) (hh : h ≠ 0) (hα : αII ≠ 0)
    (u : Fin 4 → ℝ) : dotProduct u (dualSatA2 a₁ a₂ h αII σ *ᵥ u) =
      a₁ * h * αII * (u 1 - (u 0 + u 2) / (2 * h * αII)) ^ 2 +
        a₂ * h * αII * (u 3 + (u 0 + u 2) / (2 * h * αII)) ^ 2 +
        (σ - (a₁ + a₂) / (4 * αII)) / h * (u 0 + u 2) ^ 2 := by
  simp only [dotProduct_fin4, Matrix.mulVec, dualSatA2_def, Matrix.of_apply]; field_simp; ring

/-- Sharp positive-semidefiniteness criterion for `dualSatA1`. -/
theorem posSemidef_dualSatA1_iff {a₁ a₂ h αIII τ : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hh : 0 < h) (hα : 0 < αIII) :
    (dualSatA1 a₁ a₂ h αIII τ).PosSemidef ↔ (a₁ + a₂) / (4 * αIII) ≤ τ := by
  refine ⟨fun hpos ↦ ?_, fun hτ ↦ ?_⟩
  · let u : Fin 4 → ℝ := ![1, -(1 / (2 * h ^ 3 * αIII)), 0, 1 / (2 * h ^ 3 * αIII)]
    have hnn : 0 ≤ dotProduct u (dualSatA1 a₁ a₂ h αIII τ *ᵥ u) := by
      simpa [star_trivial] using hpos.dotProduct_mulVec_nonneg u
    rw [dotProduct_dualSatA1_mulVec a₁ a₂ h αIII τ hh.ne' hα.ne' u] at hnn
    have hs : a₁ * h ^ 3 * αIII * (u 1 + (u 0 - u 2) / (2 * h ^ 3 * αIII)) ^ 2 +
        a₂ * h ^ 3 * αIII * (u 3 - (u 0 - u 2) / (2 * h ^ 3 * αIII)) ^ 2 +
        (τ - (a₁ + a₂) / (4 * αIII)) / h ^ 3 * (u 0 - u 2) ^ 2 =
        (τ - (a₁ + a₂) / (4 * αIII)) / h ^ 3 := by simp [u]
    rw [hs] at hnn; have hm := mul_nonneg hnn (pow_pos hh 3).le
    rw [div_mul_cancel₀ _ (pow_ne_zero 3 hh.ne')] at hm; linarith
  · refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (Matrix.isHermitian_iff_isSymm.mpr (dualSatA1_isSymm a₁ a₂ h αIII τ)) fun u ↦ ?_
    rw [star_trivial, dotProduct_dualSatA1_mulVec a₁ a₂ h αIII τ hh.ne' hα.ne' u]
    have hsub : 0 ≤ τ - (a₁ + a₂) / (4 * αIII) := sub_nonneg.mpr hτ; positivity

/-- Sharp positive-semidefiniteness criterion for `dualSatA2`. -/
theorem posSemidef_dualSatA2_iff {a₁ a₂ h αII σ : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hh : 0 < h) (hα : 0 < αII) :
    (dualSatA2 a₁ a₂ h αII σ).PosSemidef ↔ (a₁ + a₂) / (4 * αII) ≤ σ := by
  refine ⟨fun hpos ↦ ?_, fun hσ ↦ ?_⟩
  · let u : Fin 4 → ℝ := ![1, 1 / (2 * h * αII), 0, -(1 / (2 * h * αII))]
    have hnn : 0 ≤ dotProduct u (dualSatA2 a₁ a₂ h αII σ *ᵥ u) := by
      simpa [star_trivial] using hpos.dotProduct_mulVec_nonneg u
    rw [dotProduct_dualSatA2_mulVec a₁ a₂ h αII σ hh.ne' hα.ne' u] at hnn
    have hs : a₁ * h * αII * (u 1 - (u 0 + u 2) / (2 * h * αII)) ^ 2 +
        a₂ * h * αII * (u 3 + (u 0 + u 2) / (2 * h * αII)) ^ 2 +
        (σ - (a₁ + a₂) / (4 * αII)) / h * (u 0 + u 2) ^ 2 =
        (σ - (a₁ + a₂) / (4 * αII)) / h := by simp [u]
    rw [hs] at hnn; have hm := mul_nonneg hnn hh.le; rw [div_mul_cancel₀ _ hh.ne'] at hm; linarith
  · refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (Matrix.isHermitian_iff_isSymm.mpr (dualSatA2_isSymm a₁ a₂ h αII σ)) fun u ↦ ?_
    rw [star_trivial, dotProduct_dualSatA2_mulVec a₁ a₂ h αII σ hh.ne' hα.ne' u]
    have hsub : 0 ≤ σ - (a₁ + a₂) / (4 * αII) := sub_nonneg.mpr hσ; positivity

/-- Positive semidefiniteness of `dualSatA1` for $\tau = (a_1 + a_2) / (4 \alpha_{III})$. -/
theorem posSemidef_dualSatA1_of_eq {a₁ a₂ h αIII τ : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
    (hh : 0 < h) (hα : 0 < αIII) (hτ : τ = (a₁ + a₂) / (4 * αIII)) :
    (dualSatA1 a₁ a₂ h αIII τ).PosSemidef :=
  (posSemidef_dualSatA1_iff ha₁ ha₂ hh hα).mpr hτ.ge
/-- Positive semidefiniteness of `dualSatA2` for $\sigma = (a_1 + a_2) / (4 \alpha_{II})$. -/
theorem posSemidef_dualSatA2_of_eq {a₁ a₂ h αII σ : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
    (hh : 0 < h) (hα : 0 < αII) (hσ : σ = (a₁ + a₂) / (4 * αII)) :
    (dualSatA2 a₁ a₂ h αII σ).PosSemidef :=
  (posSemidef_dualSatA2_iff ha₁ ha₂ hh hα).mpr hσ.ge

/-- Semi-discrete dual-block SBP-SAT energy for a single interface. -/
noncomputable def dualSatInterfaceEnergy {m : ℕ} (S : FourthDerivSbpOp m)
    (Ntilde : Matrix (Fin m) (Fin m) ℝ) (a₁ a₂ b₁ b₂ αII αIII τ σ : ℝ)
    (w wt : Fin m ⊕ Fin m → ℝ) : ℝ :=
  hNormSq (dualMassNormMat b₁ b₂ S.H) wt +
    a₁ * dotProduct (w ∘ Sum.inl) (Ntilde *ᵥ (w ∘ Sum.inl)) +
    a₂ * dotProduct (w ∘ Sum.inr) (Ntilde *ᵥ (w ∘ Sum.inr)) +
    dotProduct (dualSatW1 S w) (dualSatA1 a₁ a₂ S.h αIII τ *ᵥ dualSatW1 S w) +
    dotProduct (dualSatW2 S w) (dualSatA2 a₁ a₂ S.h αII σ *ᵥ dualSatW2 S w)
theorem dualSatInterfaceEnergy_def {m : ℕ} (S : FourthDerivSbpOp m)
    (Ntilde : Matrix (Fin m) (Fin m) ℝ) (a₁ a₂ b₁ b₂ αII αIII τ σ : ℝ)
    (w wt : Fin m ⊕ Fin m → ℝ) :
    dualSatInterfaceEnergy S Ntilde a₁ a₂ b₁ b₂ αII αIII τ σ w wt =
      hNormSq (dualMassNormMat b₁ b₂ S.H) wt +
        a₁ * dotProduct (w ∘ Sum.inl) (Ntilde *ᵥ (w ∘ Sum.inl)) +
        a₂ * dotProduct (w ∘ Sum.inr) (Ntilde *ᵥ (w ∘ Sum.inr)) +
        dotProduct (dualSatW1 S w) (dualSatA1 a₁ a₂ S.h αIII τ *ᵥ dualSatW1 S w) +
        dotProduct (dualSatW2 S w) (dualSatA2 a₁ a₂ S.h αII σ *ᵥ dualSatW2 S w) := rfl

private lemma dualSatA_quad_nonneg {m : ℕ} {S : FourthDerivSbpOp m}
    {Ntilde : Matrix (Fin m) (Fin m) ℝ} {αII αIII a₁ a₂ τ σ : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hsplit : HasSbpSplit S Ntilde αII αIII)
    (hτ : (a₁ + a₂) / (4 * αIII) ≤ τ) (hσ : (a₁ + a₂) / (4 * αII) ≤ σ)
    (w : Fin m ⊕ Fin m → ℝ) :
    0 ≤ dotProduct (dualSatW1 S w) (dualSatA1 a₁ a₂ S.h αIII τ *ᵥ dualSatW1 S w) ∧
      0 ≤ dotProduct (dualSatW2 S w) (dualSatA2 a₁ a₂ S.h αII σ *ᵥ dualSatW2 S w) :=
  ⟨posSemidef_quad_nonneg ((posSemidef_dualSatA1_iff ha₁ ha₂ S.h_pos hsplit.alphaIII_pos).mpr hτ) _,
   posSemidef_quad_nonneg ((posSemidef_dualSatA2_iff ha₁ ha₂ S.h_pos hsplit.alphaII_pos).mpr hσ) _⟩

/-- Nonnegativity of `dualSatInterfaceEnergy`. -/
theorem dualSatInterfaceEnergy_nonneg {m : ℕ} {S : FourthDerivSbpOp m}
    {Ntilde : Matrix (Fin m) (Fin m) ℝ} {a₁ a₂ b₁ b₂ αII αIII τ σ : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hb₁ : 0 ≤ b₁) (hb₂ : 0 ≤ b₂)
    (hsplit : HasSbpSplit S Ntilde αII αIII) (hτ : (a₁ + a₂) / (4 * αIII) ≤ τ)
    (hσ : (a₁ + a₂) / (4 * αII) ≤ σ) (w wt : Fin m ⊕ Fin m → ℝ) :
    0 ≤ dualSatInterfaceEnergy S Ntilde a₁ a₂ b₁ b₂ αII αIII τ σ w wt := by
  have hH1 := hNormSq_nonneg S.H_posDef.posSemidef (wt ∘ Sum.inl)
  have hH2 := hNormSq_nonneg S.H_posDef.posSemidef (wt ∘ Sum.inr)
  have hN1 := posSemidef_quad_nonneg hsplit.Ntilde_posSemidef (w ∘ Sum.inl)
  have hN2 := posSemidef_quad_nonneg hsplit.Ntilde_posSemidef (w ∘ Sum.inr)
  obtain ⟨hA1, hA2⟩ := dualSatA_quad_nonneg ha₁ ha₂ hsplit hτ hσ w
  rw [dualSatInterfaceEnergy_def, hNormSq_dualMassNormMat]; positivity

/-- $\bar{H}$-inner product expansion of `-dualDiffMat`. -/
theorem hInner_dualDiffMat {m : ℕ} (S : FourthDerivSbpOp m) (a₁ a₂ : ℝ)
    (u v : Fin m ⊕ Fin m → ℝ) :
    hInner (blockNormMatrix S.H) u (-dualDiffMat a₁ a₂ S.D4 *ᵥ v) =
      -(a₁ * hInner S.H (u ∘ Sum.inl) (S.D4 *ᵥ (v ∘ Sum.inl)) +
          a₂ * hInner S.H (u ∘ Sum.inr) (S.D4 *ᵥ (v ∘ Sum.inr))) := by
  rw [Matrix.neg_mulVec, hInner_neg_right, hInner_blockNormMatrix]
  simp only [dualDiffMat_def, Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, add_zero, zero_add,
    Function.comp_def, Sum.elim_inl, Sum.elim_inr, Matrix.smul_mulVec, hInner_smul_right]

private lemma dotProduct_N_split {m : ℕ} (S : FourthDerivSbpOp m)
    {Ntilde : Matrix (Fin m) (Fin m) ℝ} {αII αIII : ℝ} (hsplit : HasSbpSplit S Ntilde αII αIII)
    (x y : Fin m → ℝ) :
    dotProduct x (S.N *ᵥ y) = dotProduct x (Ntilde *ᵥ y) +
      S.h * αII * (dotProduct S.d2L x * dotProduct S.d2L y +
        dotProduct S.d2R x * dotProduct S.d2R y) +
      S.h ^ 3 * αIII * (dotProduct S.d3L x * dotProduct S.d3L y +
        dotProduct S.d3R x * dotProduct S.d3R y) := by
  rw [hsplit.N_eq]; simp only [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add,
    dotProduct_smul, smul_eq_mul, dotProduct_vecMulVec_mulVec]

private lemma hInner_dualSat1 {m : ℕ} (S : FourthDerivSbpOp m) (a₁ a₂ τ : ℝ)
    (u v : Fin m ⊕ Fin m → ℝ) :
    hInner (blockNormMatrix S.H) u (dualSat1 S a₁ a₂ τ *ᵥ v) =
      -((τ / S.h ^ 3) * dotProduct (boundaryRightVec m) (u ∘ Sum.inl) +
          (a₁ / 2) * dotProduct S.d3R (u ∘ Sum.inl) -
          ((τ / S.h ^ 3) * dotProduct (boundaryLeftVec m) (u ∘ Sum.inr) +
            (a₂ / 2) * dotProduct S.d3L (u ∘ Sum.inr))) *
        (dotProduct (boundaryRightVec m) (v ∘ Sum.inl) -
          dotProduct (boundaryLeftVec m) (v ∘ Sum.inr)) := by
  rw [hInner_blockNormMatrix_mulVec, dualSat1_def, blockNormMatrix_mul_fromBlocks]
  simp only [Matrix.mul_neg, ← Matrix.mul_assoc, S.H_mul_H_inv, Matrix.one_mul,
    dotProduct_fromBlocks_mulVec, Matrix.neg_mulVec, dotProduct_neg, dotProduct_vecMulVec_mulVec,
    add_dotProduct, smul_dotProduct, smul_eq_mul]; ring

private lemma hInner_dualSat2 {m : ℕ} (S : FourthDerivSbpOp m) (a₁ a₂ σ : ℝ)
    (u v : Fin m ⊕ Fin m → ℝ) :
    hInner (blockNormMatrix S.H) u (dualSat2 S a₁ a₂ σ *ᵥ v) =
      -((σ / S.h) * dotProduct S.d1R (u ∘ Sum.inl) - (a₁ / 2) * dotProduct S.d2R (u ∘ Sum.inl) +
          ((σ / S.h) * dotProduct S.d1L (u ∘ Sum.inr) +
            (a₂ / 2) * dotProduct S.d2L (u ∘ Sum.inr))) *
        (dotProduct S.d1R (v ∘ Sum.inl) + dotProduct S.d1L (v ∘ Sum.inr)) := by
  rw [hInner_blockNormMatrix_mulVec, dualSat2_def, blockNormMatrix_mul_fromBlocks]
  simp only [Matrix.mul_neg, ← Matrix.mul_assoc, S.H_mul_H_inv, Matrix.one_mul,
    dotProduct_fromBlocks_mulVec, Matrix.neg_mulVec, dotProduct_neg, dotProduct_vecMulVec_mulVec,
    sub_dotProduct, add_dotProduct, smul_dotProduct, smul_eq_mul]; ring

/-- $\bar{H}$-inner product expansion of `dualSat3`. -/
theorem hInner_dualSat3 {m : ℕ} (S : FourthDerivSbpOp m) (a₁ a₂ : ℝ)
    (u v : Fin m ⊕ Fin m → ℝ) :
    hInner (blockNormMatrix S.H) u (dualSat3 S a₁ a₂ *ᵥ v) =
      -(a₁ / 2) * (dotProduct S.d1R (u ∘ Sum.inl) * dotProduct S.d2R (v ∘ Sum.inl)) -
        (a₂ / 2) * (dotProduct S.d1R (u ∘ Sum.inl) * dotProduct S.d2L (v ∘ Sum.inr)) +
        (a₁ / 2) * (dotProduct S.d1L (u ∘ Sum.inr) * dotProduct S.d2R (v ∘ Sum.inl)) +
        (a₂ / 2) * (dotProduct S.d1L (u ∘ Sum.inr) * dotProduct S.d2L (v ∘ Sum.inr)) := by
  rw [hInner_blockNormMatrix_mulVec, dualSat3_def, blockNormMatrix_mul_fromBlocks]
  simp only [Matrix.mul_neg, Matrix.mul_smul, ← Matrix.mul_assoc, S.H_mul_H_inv, Matrix.one_mul,
    dotProduct_fromBlocks_mulVec, Matrix.neg_mulVec, Matrix.smul_mulVec, dotProduct_neg,
    dotProduct_smul, smul_eq_mul, dotProduct_vecMulVec_mulVec]; ring

/-- $\bar{H}$-inner product expansion of `dualSat4`. -/
theorem hInner_dualSat4 {m : ℕ} (S : FourthDerivSbpOp m) (a₁ a₂ : ℝ)
    (u v : Fin m ⊕ Fin m → ℝ) :
    hInner (blockNormMatrix S.H) u (dualSat4 S a₁ a₂ *ᵥ v) =
      (a₁ / 2) * (dotProduct (boundaryRightVec m) (u ∘ Sum.inl) * dotProduct S.d3R (v ∘ Sum.inl)) +
        (a₂ / 2) * (dotProduct (boundaryRightVec m) (u ∘ Sum.inl) *
          dotProduct S.d3L (v ∘ Sum.inr)) +
        (a₁ / 2) * (dotProduct (boundaryLeftVec m) (u ∘ Sum.inr) * dotProduct S.d3R (v ∘ Sum.inl)) +
        (a₂ / 2) * (dotProduct (boundaryLeftVec m) (u ∘ Sum.inr) *
          dotProduct S.d3L (v ∘ Sum.inr)) := by
  rw [hInner_blockNormMatrix_mulVec, dualSat4_def, blockNormMatrix_mul_fromBlocks]
  simp only [Matrix.mul_smul, ← Matrix.mul_assoc, S.H_mul_H_inv, Matrix.one_mul,
    dotProduct_fromBlocks_mulVec, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
    dotProduct_vecMulVec_mulVec]

private def outerLeftSatSplitBilin {m : ℕ} (S : FourthDerivSbpOp m) (αII αIII : ℝ)
    (u v : Fin m → ℝ) : ℝ :=
  dotProduct (boundaryLeftVec m) u * dotProduct S.d3L v + dotProduct S.d1L u * dotProduct S.d2L v +
    S.h * αII * (dotProduct S.d2L u * dotProduct S.d2L v) +
    S.h ^ 3 * αIII * (dotProduct S.d3L u * dotProduct S.d3L v)

private def outerRightSatSplitBilin {m : ℕ} (S : FourthDerivSbpOp m) (αII αIII : ℝ)
    (u v : Fin m → ℝ) : ℝ :=
  dotProduct (boundaryRightVec m) u * dotProduct S.d3R v - dotProduct S.d1R u * dotProduct S.d2R v +
    S.h * αII * (dotProduct S.d2R u * dotProduct S.d2R v) +
    S.h ^ 3 * αIII * (dotProduct S.d3R u * dotProduct S.d3R v)

private lemma sat_interface_bilinear {m : ℕ} (S : FourthDerivSbpOp m)
    {Ntilde : Matrix (Fin m) (Fin m) ℝ} {αII αIII : ℝ}
    (hsplit : HasSbpSplit S Ntilde αII αIII) (a₁ a₂ τ σ : ℝ) (u v : Fin m ⊕ Fin m → ℝ) :
    hInner (blockNormMatrix S.H) u ((-dualDiffMat a₁ a₂ S.D4 + dualSatOp S a₁ a₂ τ σ) *ᵥ v) =
      -(a₁ * dotProduct (u ∘ Sum.inl) (Ntilde *ᵥ (v ∘ Sum.inl)) +
          a₂ * dotProduct (u ∘ Sum.inr) (Ntilde *ᵥ (v ∘ Sum.inr)) +
          dotProduct (dualSatW1 S u) (dualSatA1 a₁ a₂ S.h αIII τ *ᵥ dualSatW1 S v) +
          dotProduct (dualSatW2 S u) (dualSatA2 a₁ a₂ S.h αII σ *ᵥ dualSatW2 S v)) -
        a₁ * outerLeftSatSplitBilin S αII αIII (u ∘ Sum.inl) (v ∘ Sum.inl) -
        a₂ * outerRightSatSplitBilin S αII αIII (u ∘ Sum.inr) (v ∘ Sum.inr) := by
  rw [Matrix.add_mulVec, hInner_add_right, hInner_dualDiffMat, dualSatOp_def, Matrix.add_mulVec,
    Matrix.add_mulVec, Matrix.add_mulVec, hInner_add_right, hInner_add_right, hInner_add_right,
    hInner_dualSat1, hInner_dualSat2, hInner_dualSat3, hInner_dualSat4,
    S.hInner_H_D4 (u ∘ Sum.inl) (v ∘ Sum.inl), S.hInner_H_D4 (u ∘ Sum.inr) (v ∘ Sum.inr),
    dotProduct_N_split S hsplit, dotProduct_N_split S hsplit]
  simp only [dotProduct_fin4, Matrix.mulVec, dualSatW1_def, dualSatW2_def,
    dualSatA1_def, dualSatA2_def, Matrix.of_apply, outerLeftSatSplitBilin,
    outerRightSatSplitBilin]; ring

private lemma hasDerivAt_dualSatW1 {m : ℕ} (S : FourthDerivSbpOp m)
    {w : ℝ → Fin m ⊕ Fin m → ℝ} {wt : Fin m ⊕ Fin m → ℝ} {t : ℝ}
    (hw : ∀ i, HasDerivAt (fun s ↦ w s i) (wt i) t) (j : Fin 4) :
    HasDerivAt (fun s ↦ dualSatW1 S (w s) j) (dualSatW1 S wt j) t := by
  fin_cases j <;> exact hasDerivAt_dotProduct_const _ fun i ↦ hw _

private lemma hasDerivAt_dualSatW2 {m : ℕ} (S : FourthDerivSbpOp m)
    {w : ℝ → Fin m ⊕ Fin m → ℝ} {wt : Fin m ⊕ Fin m → ℝ} {t : ℝ}
    (hw : ∀ i, HasDerivAt (fun s ↦ w s i) (wt i) t) (j : Fin 4) :
    HasDerivAt (fun s ↦ dualSatW2 S (w s) j) (dualSatW2 S wt j) t := by
  fin_cases j <;> exact hasDerivAt_dotProduct_const _ fun i ↦ hw _

private lemma hasDerivAt_dualSatInterfaceEnergy_rhs {m : ℕ} (S : FourthDerivSbpOp m)
    {Ntilde : Matrix (Fin m) (Fin m) ℝ} {αII αIII : ℝ}
    (hsplit : HasSbpSplit S Ntilde αII αIII) (a₁ a₂ b₁ b₂ τ σ : ℝ)
    {w wt : ℝ → Fin m ⊕ Fin m → ℝ} {wtt : Fin m ⊕ Fin m → ℝ} {t : ℝ}
    (hw : ∀ i, HasDerivAt (fun s ↦ w s i) (wt t i) t)
    (hwt : ∀ i, HasDerivAt (fun s ↦ wt s i) (wtt i) t) :
    HasDerivAt (fun s ↦ dualSatInterfaceEnergy S Ntilde a₁ a₂ b₁ b₂ αII αIII τ σ (w s) (wt s))
      (2 * (hInner (blockNormMatrix S.H) (wt t) (dualMassMat b₁ b₂ m *ᵥ wtt) +
        a₁ * dotProduct (wt t ∘ Sum.inl) (Ntilde *ᵥ (w t ∘ Sum.inl)) +
        a₂ * dotProduct (wt t ∘ Sum.inr) (Ntilde *ᵥ (w t ∘ Sum.inr)) +
        dotProduct (dualSatW1 S (wt t)) (dualSatA1 a₁ a₂ S.h αIII τ *ᵥ dualSatW1 S (w t)) +
        dotProduct (dualSatW2 S (wt t)) (dualSatA2 a₁ a₂ S.h αII σ *ᵥ dualSatW2 S (w t)))) t := by
  have hNsymm : Ntilde.IsSymm :=
    Matrix.isHermitian_iff_isSymm.mp hsplit.Ntilde_posSemidef.isHermitian
  have hd0 := hasDerivAt_hNormSq (dualMassNormMat_isSymm b₁ b₂ S.H_isSymm) hwt
  have hd1 := (hasDerivAt_quadForm hNsymm fun i ↦ hw (Sum.inl i)).const_mul a₁
  have hd2 := (hasDerivAt_quadForm hNsymm fun i ↦ hw (Sum.inr i)).const_mul a₂
  have hd3 := hasDerivAt_quadForm (dualSatA1_isSymm a₁ a₂ S.h αIII τ) (hasDerivAt_dualSatW1 S hw)
  have hd4 := hasDerivAt_quadForm (dualSatA2_isSymm a₁ a₂ S.h αII σ) (hasDerivAt_dualSatW2 S hw)
  have hsum := (((hd0.add hd1).add hd2).add hd3).add hd4
  rw [hInner_symm (dualMassNormMat_isSymm b₁ b₂ S.H_isSymm) wtt (wt t),
    ← hInner_blockNormMatrix_dualMassMat] at hsum
  refine (hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
  dsimp only [Function.comp_def]; ring

/-- Exact time derivative of `dualSatInterfaceEnergy` for the single-interface SBP-SAT system. -/
theorem dualSat_interface_energy_hasDerivAt {m : ℕ} (S : FourthDerivSbpOp m)
    {Ntilde : Matrix (Fin m) (Fin m) ℝ} {αII αIII : ℝ}
    (hsplit : HasSbpSplit S Ntilde αII αIII) (a₁ a₂ b₁ b₂ τ σ : ℝ)
    {w wt : ℝ → Fin m ⊕ Fin m → ℝ} {wtt : Fin m ⊕ Fin m → ℝ} {t : ℝ}
    (hw : ∀ i, HasDerivAt (fun s ↦ w s i) (wt t i) t)
    (hwt : ∀ i, HasDerivAt (fun s ↦ wt s i) (wtt i) t)
    (hode : dualMassMat b₁ b₂ m *ᵥ wtt = (-dualDiffMat a₁ a₂ S.D4 + dualSatOp S a₁ a₂ τ σ) *ᵥ w t) :
    HasDerivAt (fun s ↦ dualSatInterfaceEnergy S Ntilde a₁ a₂ b₁ b₂ αII αIII τ σ (w s) (wt s))
      (-2 * a₁ * (dotProduct (boundaryLeftVec m) (wt t ∘ Sum.inl) *
            dotProduct S.d3L (w t ∘ Sum.inl) +
          dotProduct S.d1L (wt t ∘ Sum.inl) * dotProduct S.d2L (w t ∘ Sum.inl) +
          S.h * αII * (dotProduct S.d2L (wt t ∘ Sum.inl) * dotProduct S.d2L (w t ∘ Sum.inl)) +
          S.h ^ 3 * αIII *
            (dotProduct S.d3L (wt t ∘ Sum.inl) * dotProduct S.d3L (w t ∘ Sum.inl))) -
        2 * a₂ * (dotProduct (boundaryRightVec m) (wt t ∘ Sum.inr) *
            dotProduct S.d3R (w t ∘ Sum.inr) -
          dotProduct S.d1R (wt t ∘ Sum.inr) * dotProduct S.d2R (w t ∘ Sum.inr) +
          S.h * αII * (dotProduct S.d2R (wt t ∘ Sum.inr) * dotProduct S.d2R (w t ∘ Sum.inr)) +
          S.h ^ 3 * αIII *
            (dotProduct S.d3R (wt t ∘ Sum.inr) * dotProduct S.d3R (w t ∘ Sum.inr)))) t := by
  have hder := hasDerivAt_dualSatInterfaceEnergy_rhs S hsplit a₁ a₂ b₁ b₂ τ σ hw hwt
  rw [hode, sat_interface_bilinear S hsplit] at hder
  refine hder.congr_deriv ?_; simp only [outerLeftSatSplitBilin, outerRightSatSplitBilin]; ring

/-- Energy conservation $\frac{d}{dt} E = 0$ for the single-interface SBP-SAT system under
`HasDualOuterFreeBC S (w t)`. -/
theorem dualSat_energy_hasDerivAt_zero {m : ℕ} (S : FourthDerivSbpOp m)
    {Ntilde : Matrix (Fin m) (Fin m) ℝ} {αII αIII : ℝ}
    (hsplit : HasSbpSplit S Ntilde αII αIII) (a₁ a₂ b₁ b₂ τ σ : ℝ)
    {w wt : ℝ → Fin m ⊕ Fin m → ℝ} {wtt : Fin m ⊕ Fin m → ℝ} {t : ℝ}
    (hw : ∀ i, HasDerivAt (fun s ↦ w s i) (wt t i) t)
    (hwt : ∀ i, HasDerivAt (fun s ↦ wt s i) (wtt i) t)
    (hode : dualMassMat b₁ b₂ m *ᵥ wtt = (-dualDiffMat a₁ a₂ S.D4 + dualSatOp S a₁ a₂ τ σ) *ᵥ w t)
    (houter : HasDualOuterFreeBC S (w t)) :
    HasDerivAt (fun s ↦ dualSatInterfaceEnergy S Ntilde a₁ a₂ b₁ b₂ αII αIII τ σ (w s) (wt s))
      0 t := by
  rw [hasDualOuterFreeBC_iff] at houter
  refine (dualSat_interface_energy_hasDerivAt S hsplit a₁ a₂ b₁ b₂ τ σ hw hwt hode).congr_deriv ?_
  simp [houter.1, houter.2.1, houter.2.2.1, houter.2.2.2]

private lemma sat_bilin_symm {m : ℕ} {S : FourthDerivSbpOp m}
    {Ntilde : Matrix (Fin m) (Fin m) ℝ} {αII αIII a₁ a₂ τ σ : ℝ}
    (hsplit : HasSbpSplit S Ntilde αII αIII) (u v : Fin m ⊕ Fin m → ℝ) :
    a₁ * dotProduct (u ∘ Sum.inl) (Ntilde *ᵥ (v ∘ Sum.inl)) +
        a₂ * dotProduct (u ∘ Sum.inr) (Ntilde *ᵥ (v ∘ Sum.inr)) +
        dotProduct (dualSatW1 S u) (dualSatA1 a₁ a₂ S.h αIII τ *ᵥ dualSatW1 S v) +
        dotProduct (dualSatW2 S u) (dualSatA2 a₁ a₂ S.h αII σ *ᵥ dualSatW2 S v) =
      a₁ * dotProduct (v ∘ Sum.inl) (Ntilde *ᵥ (u ∘ Sum.inl)) +
        a₂ * dotProduct (v ∘ Sum.inr) (Ntilde *ᵥ (u ∘ Sum.inr)) +
        dotProduct (dualSatW1 S v) (dualSatA1 a₁ a₂ S.h αIII τ *ᵥ dualSatW1 S u) +
        dotProduct (dualSatW2 S v) (dualSatA2 a₁ a₂ S.h αII σ *ᵥ dualSatW2 S u) := by
  have hNsymm : Ntilde.IsSymm :=
    Matrix.isHermitian_iff_isSymm.mp hsplit.Ntilde_posSemidef.isHermitian
  rw [dotProduct_mulVec_symm hNsymm (u ∘ Sum.inl), dotProduct_mulVec_symm hNsymm (u ∘ Sum.inr),
    dotProduct_mulVec_symm (dualSatA1_isSymm _ _ _ _ _) (dualSatW1 S u),
    dotProduct_mulVec_symm (dualSatA2_isSymm _ _ _ _ _) (dualSatW2 S u)]

private lemma sat_bilin_nonneg {m : ℕ} {S : FourthDerivSbpOp m}
    {Ntilde : Matrix (Fin m) (Fin m) ℝ} {αII αIII a₁ a₂ τ σ : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hsplit : HasSbpSplit S Ntilde αII αIII)
    (hτ : (a₁ + a₂) / (4 * αIII) ≤ τ) (hσ : (a₁ + a₂) / (4 * αII) ≤ σ)
    (v : Fin m ⊕ Fin m → ℝ) :
    0 ≤ a₁ * dotProduct (v ∘ Sum.inl) (Ntilde *ᵥ (v ∘ Sum.inl)) +
      a₂ * dotProduct (v ∘ Sum.inr) (Ntilde *ᵥ (v ∘ Sum.inr)) +
      dotProduct (dualSatW1 S v) (dualSatA1 a₁ a₂ S.h αIII τ *ᵥ dualSatW1 S v) +
      dotProduct (dualSatW2 S v) (dualSatA2 a₁ a₂ S.h αII σ *ᵥ dualSatW2 S v) := by
  have hN1 := posSemidef_quad_nonneg hsplit.Ntilde_posSemidef (v ∘ Sum.inl)
  have hN2 := posSemidef_quad_nonneg hsplit.Ntilde_posSemidef (v ∘ Sum.inr)
  obtain ⟨hA1, hA2⟩ := dualSatA_quad_nonneg ha₁ ha₂ hsplit hτ hσ v
  linarith [mul_nonneg ha₁.le hN1, mul_nonneg ha₂.le hN2]

/-- $(B \otimes H)$-self-adjointness and negative semidefiniteness of `dualSatSystemMat` on vectors
satisfying `HasDualOuterFreeBC S`. -/
theorem dualSatSystemMat_isSelfAdjoint_negSemidef {m : ℕ} (S : FourthDerivSbpOp m)
    {Ntilde : Matrix (Fin m) (Fin m) ℝ} {αII αIII a₁ a₂ b₁ b₂ τ σ : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hb₁ : b₁ ≠ 0) (hb₂ : b₂ ≠ 0)
    (hsplit : HasSbpSplit S Ntilde αII αIII)
    (hτ : (a₁ + a₂) / (4 * αIII) ≤ τ) (hσ : (a₁ + a₂) / (4 * αII) ≤ σ) :
    (∀ u v : Fin m ⊕ Fin m → ℝ, HasDualOuterFreeBC S u → HasDualOuterFreeBC S v →
      hInner (dualMassNormMat b₁ b₂ S.H) u (dualSatSystemMat S a₁ a₂ b₁ b₂ τ σ *ᵥ v) =
        hInner (dualMassNormMat b₁ b₂ S.H) (dualSatSystemMat S a₁ a₂ b₁ b₂ τ σ *ᵥ u) v) ∧
    (∀ v : Fin m ⊕ Fin m → ℝ, HasDualOuterFreeBC S v →
      hInner (dualMassNormMat b₁ b₂ S.H) v (dualSatSystemMat S a₁ a₂ b₁ b₂ τ σ *ᵥ v) ≤ 0) := by
  have hbilin : ∀ u v : Fin m ⊕ Fin m → ℝ, HasDualOuterFreeBC S v →
      hInner (dualMassNormMat b₁ b₂ S.H) u (dualSatSystemMat S a₁ a₂ b₁ b₂ τ σ *ᵥ v) =
        -(a₁ * dotProduct (u ∘ Sum.inl) (Ntilde *ᵥ (v ∘ Sum.inl)) +
          a₂ * dotProduct (u ∘ Sum.inr) (Ntilde *ᵥ (v ∘ Sum.inr)) +
          dotProduct (dualSatW1 S u) (dualSatA1 a₁ a₂ S.h αIII τ *ᵥ dualSatW1 S v) +
          dotProduct (dualSatW2 S u) (dualSatA2 a₁ a₂ S.h αII σ *ᵥ dualSatW2 S v)) := by
    intro u v hv; rw [hasDualOuterFreeBC_iff] at hv
    rw [hInner_def, Matrix.mulVec_mulVec, dualSatSystemMat_def,
      dualMassNormMat_mul_inv_dualMassMat hb₁ hb₂, ← hInner_blockNormMatrix_mulVec,
      sat_interface_bilinear S hsplit]
    simp [outerLeftSatSplitBilin, outerRightSatSplitBilin, hv.1, hv.2.1, hv.2.2.1, hv.2.2.2]
  refine ⟨fun u v hu hv ↦ ?_, fun v hv ↦ ?_⟩
  · rw [hbilin u v hv, hInner_symm (dualMassNormMat_isSymm b₁ b₂ S.H_isSymm), hbilin v u hu,
      sat_bilin_symm hsplit]
  · rw [hbilin v v hv]; linarith [sat_bilin_nonneg ha₁ ha₂ hsplit hτ hσ v]

/-- Periodic two-interface SAT matrix coupling both $x = 0$ and $x = \pm 1$. -/
noncomputable def dualRingSatOp {m : ℕ} (S : FourthDerivSbpOp m) (a₁ a₂ τ σ : ℝ) :
    Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ :=
  dualSatOp S a₁ a₂ τ σ + (dualSatOp S a₂ a₁ τ σ).submatrix
    (Equiv.sumComm (Fin m) (Fin m)) (Equiv.sumComm (Fin m) (Fin m))
theorem dualRingSatOp_def {m : ℕ} (S : FourthDerivSbpOp m) (a₁ a₂ τ σ : ℝ) :
    dualRingSatOp S a₁ a₂ τ σ = dualSatOp S a₁ a₂ τ σ + (dualSatOp S a₂ a₁ τ σ).submatrix
      (Equiv.sumComm (Fin m) (Fin m)) (Equiv.sumComm (Fin m) (Fin m)) := rfl

/-- Periodic two-interface SBP-SAT system matrix. -/
noncomputable def dualRingSatSystemMat {m : ℕ} (S : FourthDerivSbpOp m) (a₁ a₂ b₁ b₂ τ σ : ℝ) :
    Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ :=
  (dualMassMat b₁ b₂ m)⁻¹ * (-dualDiffMat a₁ a₂ S.D4 + dualRingSatOp S a₁ a₂ τ σ)
theorem dualRingSatSystemMat_def {m : ℕ} (S : FourthDerivSbpOp m) (a₁ a₂ b₁ b₂ τ σ : ℝ) :
    dualRingSatSystemMat S a₁ a₂ b₁ b₂ τ σ =
      (dualMassMat b₁ b₂ m)⁻¹ * (-dualDiffMat a₁ a₂ S.D4 + dualRingSatOp S a₁ a₂ τ σ) := rfl

private lemma ring_sat_bilinear {m : ℕ} (S : FourthDerivSbpOp m)
    {Ntilde : Matrix (Fin m) (Fin m) ℝ} {αII αIII : ℝ}
    (hsplit : HasSbpSplit S Ntilde αII αIII) (a₁ a₂ τ σ : ℝ) (u v : Fin m ⊕ Fin m → ℝ) :
    hInner (blockNormMatrix S.H) u ((-dualDiffMat a₁ a₂ S.D4 + dualRingSatOp S a₁ a₂ τ σ) *ᵥ v) =
      -(a₁ * dotProduct (u ∘ Sum.inl) (Ntilde *ᵥ (v ∘ Sum.inl)) +
          a₂ * dotProduct (u ∘ Sum.inr) (Ntilde *ᵥ (v ∘ Sum.inr)) +
          dotProduct (dualSatW1 S u) (dualSatA1 a₁ a₂ S.h αIII τ *ᵥ dualSatW1 S v) +
          dotProduct (dualSatW2 S u) (dualSatA2 a₁ a₂ S.h αII σ *ᵥ dualSatW2 S v) +
          dotProduct (dualSatW1 S (u ∘ Equiv.sumComm (Fin m) (Fin m)))
            (dualSatA1 a₂ a₁ S.h αIII τ *ᵥ dualSatW1 S (v ∘ Equiv.sumComm (Fin m) (Fin m))) +
          dotProduct (dualSatW2 S (u ∘ Equiv.sumComm (Fin m) (Fin m)))
            (dualSatA2 a₂ a₁ S.h αII σ *ᵥ dualSatW2 S (v ∘ Equiv.sumComm (Fin m) (Fin m)))) := by
  have hD4s : hInner (blockNormMatrix S.H) (u ∘ Equiv.sumComm (Fin m) (Fin m))
      (-dualDiffMat a₂ a₁ S.D4 *ᵥ (v ∘ Equiv.sumComm (Fin m) (Fin m))) =
      hInner (blockNormMatrix S.H) u (-dualDiffMat a₁ a₂ S.D4 *ᵥ v) := by
    rw [hInner_dualDiffMat, hInner_dualDiffMat]
    simp only [Function.comp_def, Equiv.sumComm_apply, Sum.swap_inl, Sum.swap_inr]; ring
  have hs : hInner (blockNormMatrix S.H) u
      ((-dualDiffMat a₁ a₂ S.D4 + dualRingSatOp S a₁ a₂ τ σ) *ᵥ v) =
      hInner (blockNormMatrix S.H) u ((-dualDiffMat a₁ a₂ S.D4 + dualSatOp S a₁ a₂ τ σ) *ᵥ v) +
      hInner (blockNormMatrix S.H) (u ∘ Equiv.sumComm (Fin m) (Fin m))
        ((-dualDiffMat a₂ a₁ S.D4 + dualSatOp S a₂ a₁ τ σ) *ᵥ
          (v ∘ Equiv.sumComm (Fin m) (Fin m))) -
      hInner (blockNormMatrix S.H) u (-dualDiffMat a₁ a₂ S.D4 *ᵥ v) := by
    simp only [dualRingSatOp_def, Matrix.add_mulVec, hInner_add_right,
      hInner_blockNormMatrix_submatrix_swap, hD4s]; ring
  rw [hs, sat_interface_bilinear S hsplit a₁ a₂ τ σ, sat_interface_bilinear S hsplit a₂ a₁ τ σ,
    hInner_dualDiffMat, S.hInner_H_D4 (u ∘ Sum.inl) (v ∘ Sum.inl),
    S.hInner_H_D4 (u ∘ Sum.inr) (v ∘ Sum.inr), dotProduct_N_split S hsplit,
    dotProduct_N_split S hsplit]
  simp only [Function.comp_def, Equiv.sumComm_apply, Sum.swap_inl, Sum.swap_inr,
    outerLeftSatSplitBilin, outerRightSatSplitBilin]; ring

/-- Unconditional $(B \otimes H)$-self-adjointness and negative semidefiniteness of
`dualRingSatSystemMat`. -/
theorem dualRingSatSystemMat_isSelfAdjoint_negSemidef {m : ℕ} (S : FourthDerivSbpOp m)
    {Ntilde : Matrix (Fin m) (Fin m) ℝ} {αII αIII a₁ a₂ b₁ b₂ τ σ : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hb₁ : 0 < b₁) (hb₂ : 0 < b₂)
    (hsplit : HasSbpSplit S Ntilde αII αIII) (hτ : (a₁ + a₂) / (4 * αIII) ≤ τ)
    (hσ : (a₁ + a₂) / (4 * αII) ≤ σ) :
    (dualMassNormMat b₁ b₂ S.H * dualRingSatSystemMat S a₁ a₂ b₁ b₂ τ σ).IsSymm ∧
      (-(dualMassNormMat b₁ b₂ S.H * dualRingSatSystemMat S a₁ a₂ b₁ b₂ τ σ)).PosSemidef := by
  have hbilin : ∀ u v : Fin m ⊕ Fin m → ℝ,
      hInner (dualMassNormMat b₁ b₂ S.H) u (dualRingSatSystemMat S a₁ a₂ b₁ b₂ τ σ *ᵥ v) = _ :=
    fun u v ↦ by rw [hInner_def, Matrix.mulVec_mulVec, dualRingSatSystemMat_def,
      dualMassNormMat_mul_inv_dualMassMat hb₁.ne' hb₂.ne', ← hInner_blockNormMatrix_mulVec,
      ring_sat_bilinear S hsplit]
  have hτ' : (a₂ + a₁) / (4 * αIII) ≤ τ := by simpa only [add_comm] using hτ
  have hσ' : (a₂ + a₁) / (4 * αII) ≤ σ := by simpa only [add_comm] using hσ
  refine isSymm_and_neg_posSemidef_of_hInner (fun u v ↦ ?_) (fun v ↦ ?_)
  · rw [hbilin u v, hbilin v u]
    have hs := sat_bilin_symm (a₁ := a₁) (a₂ := a₂) (τ := τ) (σ := σ) hsplit u v
    rw [dotProduct_mulVec_symm (dualSatA1_isSymm _ _ _ _ _)
        (dualSatW1 S (u ∘ Equiv.sumComm (Fin m) (Fin m))),
      dotProduct_mulVec_symm (dualSatA2_isSymm _ _ _ _ _)
        (dualSatW2 S (u ∘ Equiv.sumComm (Fin m) (Fin m)))]; linarith
  · rw [hbilin v v]
    obtain ⟨hA1', hA2'⟩ := dualSatA_quad_nonneg ha₂ ha₁ hsplit hτ' hσ'
      (v ∘ Equiv.sumComm (Fin m) (Fin m))
    linarith [sat_bilin_nonneg ha₁ ha₂ hsplit hτ hσ v]


/-- Outer two-block free-boundary SAT operator imposing homogeneous free boundary conditions at
the left endpoint of block 1 and right endpoint of block 2. -/
noncomputable def dualOuterFreeSatOp {m : ℕ} (S : FourthDerivSbpOp m) (a₁ a₂ : ℝ) :
    Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ :=
  Matrix.fromBlocks (a₁ • (S.H⁻¹ * freeSatLeftMat S 1 1)) 0 0
    (a₂ • (S.H⁻¹ * freeSatRightMat S 1 1))

theorem dualOuterFreeSatOp_def {m : ℕ} (S : FourthDerivSbpOp m) (a₁ a₂ : ℝ) :
    dualOuterFreeSatOp S a₁ a₂ =
      Matrix.fromBlocks (a₁ • (S.H⁻¹ * freeSatLeftMat S 1 1)) 0 0
        (a₂ • (S.H⁻¹ * freeSatRightMat S 1 1)) := rfl

/-- Full two-block IBVP SBP-SAT system matrix combining `dualSatOp` at the interior interface
with `dualOuterFreeSatOp` at the outer endpoints. -/
noncomputable def dualIbvpFreeSatSystemMat {m : ℕ} (S : FourthDerivSbpOp m)
    (a₁ a₂ b₁ b₂ τ σ : ℝ) : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ :=
  (dualMassMat b₁ b₂ m)⁻¹ *
    (-dualDiffMat a₁ a₂ S.D4 + dualSatOp S a₁ a₂ τ σ + dualOuterFreeSatOp S a₁ a₂)

theorem dualIbvpFreeSatSystemMat_def {m : ℕ} (S : FourthDerivSbpOp m)
    (a₁ a₂ b₁ b₂ τ σ : ℝ) :
    dualIbvpFreeSatSystemMat S a₁ a₂ b₁ b₂ τ σ =
      (dualMassMat b₁ b₂ m)⁻¹ *
        (-dualDiffMat a₁ a₂ S.D4 + dualSatOp S a₁ a₂ τ σ + dualOuterFreeSatOp S a₁ a₂) := rfl

private lemma hInner_dualOuterFreeSatOp {m : ℕ} (S : FourthDerivSbpOp m) (a₁ a₂ : ℝ)
    (u v : Fin m ⊕ Fin m → ℝ) :
    hInner (blockNormMatrix S.H) u (dualOuterFreeSatOp S a₁ a₂ *ᵥ v) =
      a₁ * (dotProduct (boundaryLeftVec m) (u ∘ Sum.inl) * dotProduct S.d3L (v ∘ Sum.inl) +
          dotProduct S.d1L (u ∘ Sum.inl) * dotProduct S.d2L (v ∘ Sum.inl)) +
        a₂ * (dotProduct (boundaryRightVec m) (u ∘ Sum.inr) * dotProduct S.d3R (v ∘ Sum.inr) -
          dotProduct S.d1R (u ∘ Sum.inr) * dotProduct S.d2R (v ∘ Sum.inr)) := by
  rw [hInner_blockNormMatrix_mulVec, dualOuterFreeSatOp_def, blockNormMatrix_mul_fromBlocks]
  simp only [Matrix.mul_zero, Matrix.mul_smul, ← Matrix.mul_assoc, S.H_mul_H_inv, Matrix.one_mul,
    freeSatLeftMat_def, freeSatRightMat_def, one_smul, dotProduct_fromBlocks_mulVec,
    Matrix.zero_mulVec, dotProduct_zero, add_zero, Matrix.smul_mulVec, Matrix.add_mulVec,
    Matrix.sub_mulVec, dotProduct_smul, dotProduct_add, dotProduct_sub, smul_eq_mul,
    dotProduct_vecMulVec_mulVec]
  ring

/-- Unconditional $(B \otimes H)$-self-adjointness and negative semidefiniteness of the full
two-block IBVP matrix `dualIbvpFreeSatSystemMat` on all of $\mathbb{R}^{2m}$. -/
theorem dualIbvpFreeSatSystemMat_isSelfAdjoint_negSemidef {m : ℕ} (S : FourthDerivSbpOp m)
    {Ntilde : Matrix (Fin m) (Fin m) ℝ} {αII αIII a₁ a₂ b₁ b₂ τ σ : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hb₁ : 0 < b₁) (hb₂ : 0 < b₂)
    (hsplit : HasSbpSplit S Ntilde αII αIII)
    (hτ : (a₁ + a₂) / (4 * αIII) ≤ τ) (hσ : (a₁ + a₂) / (4 * αII) ≤ σ) :
    (dualMassNormMat b₁ b₂ S.H * dualIbvpFreeSatSystemMat S a₁ a₂ b₁ b₂ τ σ).IsSymm ∧
      (-(dualMassNormMat b₁ b₂ S.H * dualIbvpFreeSatSystemMat S a₁ a₂ b₁ b₂ τ σ)).PosSemidef := by
  have hbilin : ∀ u v : Fin m ⊕ Fin m → ℝ,
      hInner (dualMassNormMat b₁ b₂ S.H) u (dualIbvpFreeSatSystemMat S a₁ a₂ b₁ b₂ τ σ *ᵥ v) =
        -(a₁ * dotProduct (u ∘ Sum.inl) (Ntilde *ᵥ (v ∘ Sum.inl)) +
          a₂ * dotProduct (u ∘ Sum.inr) (Ntilde *ᵥ (v ∘ Sum.inr)) +
          dotProduct (dualSatW1 S u) (dualSatA1 a₁ a₂ S.h αIII τ *ᵥ dualSatW1 S v) +
          dotProduct (dualSatW2 S u) (dualSatA2 a₁ a₂ S.h αII σ *ᵥ dualSatW2 S v) +
          a₁ * (S.h * αII * (dotProduct S.d2L (u ∘ Sum.inl) * dotProduct S.d2L (v ∘ Sum.inl)) +
            S.h ^ 3 * αIII *
              (dotProduct S.d3L (u ∘ Sum.inl) * dotProduct S.d3L (v ∘ Sum.inl))) +
          a₂ * (S.h * αII * (dotProduct S.d2R (u ∘ Sum.inr) * dotProduct S.d2R (v ∘ Sum.inr)) +
            S.h ^ 3 * αIII *
              (dotProduct S.d3R (u ∘ Sum.inr) * dotProduct S.d3R (v ∘ Sum.inr)))) := by
    intro u v
    rw [hInner_def, Matrix.mulVec_mulVec, dualIbvpFreeSatSystemMat_def,
      dualMassNormMat_mul_inv_dualMassMat hb₁.ne' hb₂.ne', ← hInner_blockNormMatrix_mulVec,
      Matrix.add_mulVec, hInner_add_right, sat_interface_bilinear S hsplit,
      hInner_dualOuterFreeSatOp]
    simp only [outerLeftSatSplitBilin, outerRightSatSplitBilin]; ring
  refine isSymm_and_neg_posSemidef_of_hInner (fun u v ↦ ?_) (fun v ↦ ?_)
  · rw [hbilin u v, hbilin v u]
    have hs := sat_bilin_symm (a₁ := a₁) (a₂ := a₂) (τ := τ) (σ := σ) hsplit u v
    have hout_symm :
        a₁ * (S.h * αII * (dotProduct S.d2L (u ∘ Sum.inl) * dotProduct S.d2L (v ∘ Sum.inl)) +
            S.h ^ 3 * αIII *
              (dotProduct S.d3L (u ∘ Sum.inl) * dotProduct S.d3L (v ∘ Sum.inl))) +
          a₂ * (S.h * αII * (dotProduct S.d2R (u ∘ Sum.inr) * dotProduct S.d2R (v ∘ Sum.inr)) +
            S.h ^ 3 * αIII *
              (dotProduct S.d3R (u ∘ Sum.inr) * dotProduct S.d3R (v ∘ Sum.inr))) =
        a₁ * (S.h * αII * (dotProduct S.d2L (v ∘ Sum.inl) * dotProduct S.d2L (u ∘ Sum.inl)) +
            S.h ^ 3 * αIII *
              (dotProduct S.d3L (v ∘ Sum.inl) * dotProduct S.d3L (u ∘ Sum.inl))) +
          a₂ * (S.h * αII * (dotProduct S.d2R (v ∘ Sum.inr) * dotProduct S.d2R (u ∘ Sum.inr)) +
            S.h ^ 3 * αIII *
              (dotProduct S.d3R (v ∘ Sum.inr) * dotProduct S.d3R (u ∘ Sum.inr))) := by
      ring
    linarith
  · rw [hbilin v v]
    have hh := S.h_pos
    have hαII := hsplit.alphaII_pos
    have hαIII := hsplit.alphaIII_pos
    have hout1 : 0 ≤ a₁ * (S.h * αII *
        (dotProduct S.d2L (v ∘ Sum.inl) * dotProduct S.d2L (v ∘ Sum.inl)) +
        S.h ^ 3 * αIII * (dotProduct S.d3L (v ∘ Sum.inl) * dotProduct S.d3L (v ∘ Sum.inl))) :=
      mul_nonneg ha₁.le (add_nonneg (mul_nonneg (mul_pos hh hαII).le (mul_self_nonneg _))
        (mul_nonneg (mul_pos (pow_pos hh 3) hαIII).le (mul_self_nonneg _)))
    have hout2 : 0 ≤ a₂ * (S.h * αII *
        (dotProduct S.d2R (v ∘ Sum.inr) * dotProduct S.d2R (v ∘ Sum.inr)) +
        S.h ^ 3 * αIII * (dotProduct S.d3R (v ∘ Sum.inr) * dotProduct S.d3R (v ∘ Sum.inr))) :=
      mul_nonneg ha₂.le (add_nonneg (mul_nonneg (mul_pos hh hαII).le (mul_self_nonneg _))
        (mul_nonneg (mul_pos (pow_pos hh 3) hαIII).le (mul_self_nonneg _)))
    linarith [sat_bilin_nonneg ha₁ ha₂ hsplit hτ hσ v]

end InterfaceSat

end Papers.arxiv_2210_13131
