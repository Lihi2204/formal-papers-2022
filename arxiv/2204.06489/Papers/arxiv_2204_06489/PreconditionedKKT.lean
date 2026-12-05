module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Malovichko, A. Orazbayev, N. Khokhlov,
   "Iterative PDE-constrained optimization for seismic full-waveform inversion",
   arXiv:2204.06489 (v1), https://arxiv.org/abs/2204.06489. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.Preconditioning
public import PaperLib.NumericalAnalysis.SaddlePoint.Spectral
public import Papers.arxiv_2204_06489.GaussNewtonKKT

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Block-LU Preconditioners and Krylov Spectral Properties for the FWI KKT System

Formalization of Section 5 of Malovichko, Orazbayev, and Khokhlov, *Iterative PDE-constrained
optimization for seismic full-waveform inversion* (`arXiv:2204.06489v1`, lines 531–740), in
Lean with standard Lean axioms:

1. **Multi-source partitioned KKT & receiver sparsity** (,
   lines 536–608): `weightedObsGram_blockDiagonal'`, `partitionedKkt_mulVec_iff`,
   `gridReceiverMatrix`, `weightedObsGram_gridReceiverMatrix_eq_diagonal`,
   `card_support_diag_weightedObsGram_gridReceiverMatrix`.
2. **Singular unpermuted blocks, permuted KKT & block-LU factorization**
   (, lines 628–660): `not_isUnit_kktMatrix_block33`,
   `not_isUnit_weightedObsGram_of_card_lt`, `permutedKktMatrix`, `kktRowPerm`, `kktColPerm`,
   `kktMatrix_submatrix_kktRowPerm_kktColPerm`, `permutedKktLUnit`, `permutedKktUBlock`,
   `permutedKktMatrix_eq_lu`, `permutedKktLUnit_sub_one_pow_three`, `isUnit_permutedKktUBlock_iff`,
   `permutedKktMatrix_mul_permutedKktUBlock_inv`,
   `permutedKktUBlock_inv_mul_permutedKktMatrix_sub_one_pow_three`,
   `eigenvalue_eq_one_of_permutedKktUBlock_inv_mul`,
   `spectrum_permutedKktUBlock_inv_mul_permutedKktMatrix`,
   `spectrum_permutedKktMatrix_mul_permutedKktUBlock_inv`,
   `gmresIterate_three_permutedKktUBlock_inv_mul`,
   `gmresIterate_three_permutedKktMatrix_mul_permutedKktUBlock_inv`.
3. **Exact KKT preconditioner $\mathcal{P}$ & FSGN-GMRes** (,
   , lines 662–716): `permutedKktPrecond`, `permutedKktPrecond_eq_lu`,
   `kktPrecond`, `kktPrecond_submatrix_kktRowPerm_kktColPerm`, `isUnit_kktPrecond_iff`,
   `kktPrecond_mulVec_vec3_iff`, `kktPrecond_inv_mulVec_vec3`,
   `kktPrecond_multiSource_solve_decouples`, `kktPrecond_inv_mul_kktMatrix`,
   `not_isHermitian_kktPrecond_inv_mul_kktMatrix`, `not_isSymm_kktPrecond_inv_mul_kktMatrix`,
   `eigenvalue_kktPrecond_inv_mul_kktMatrix_iff`, `gmresIterate_leftPreconditioned_eq_exact`,
   `gmresIterate_kktPrecond_eq_exact`.
4. **Inexact preconditioner $\tilde{\mathcal{P}}$ & canonical `Matrix.IsNoFillILU`**
   (, lines 719–739): `approxKktPrecond`,
   `approxKktPrecond_eq_kktPrecond`, `isUnit_approxKktPrecond_iff`,
   `approxKktPrecond_mulVec_vec3_iff`, `approxKktPrecond_inv_mulVec_vec3`,
   `gmresIterate_approxKktPrecond_eq_exact`, `isUnit_of_isNoFillILU`,
   `isUnit_approxKktPrecond_of_isNoFillILU`, `exists_isNoFillILU_fin_two`,
   `exists_isNoFillILU_tridiagonal_fin_three`, `exists_strict_isNoFillILU_fin_three`.
-/

public section

open Matrix Polynomial
open scoped Matrix

namespace Papers.arxiv_2204_06489

section Helpers

private theorem mulVec_eq_iff_eq_inv_mulVec {I : Type*} [Fintype I] [DecidableEq I]
    {A : Matrix I I ℂ} (hA : IsUnit A) {u v : I → ℂ} : A *ᵥ u = v ↔ u = A⁻¹ *ᵥ v := by
  have hdet : IsUnit A.det := A.isUnit_iff_isUnit_det.mp hA
  exact ⟨fun h ↦ by rw [← h, mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, one_mulVec],
    fun h ↦ by rw [h, mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, one_mulVec]⟩

private theorem isUnit_conjTranspose_of_isUnit {I : Type*} [Fintype I] [DecidableEq I]
    {A : Matrix I I ℂ} (hA : IsUnit A) : IsUnit Aᴴ := by
  rw [isUnit_iff_isUnit_det, det_conjTranspose]; exact (A.isUnit_iff_isUnit_det.mp hA).star

private theorem mul_inv_of_isUnit {I : Type*} [Fintype I] [DecidableEq I]
    {A : Matrix I I ℂ} (hA : IsUnit A) : A * A⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ (A.isUnit_iff_isUnit_det.mp hA)

private theorem inv_mul_of_isUnit {I : Type*} [Fintype I] [DecidableEq I]
    {A : Matrix I I ℂ} (hA : IsUnit A) : A⁻¹ * A = 1 :=
  Matrix.nonsing_inv_mul _ (A.isUnit_iff_isUnit_det.mp hA)

private theorem isUnit_inv_of_isUnit {I : Type*} [Fintype I] [DecidableEq I]
    {A : Matrix I I ℂ} (hA : IsUnit A) : IsUnit A⁻¹ :=
  isUnit_iff_exists_inv.mpr ⟨A, inv_mul_of_isUnit hA⟩

private theorem blockDiagonal'_mulVec_apply {KIdx : Type*} [Fintype KIdx] [DecidableEq KIdx]
    {I J : KIdx → Type*} [∀ k, Fintype (J k)]
    (M_k : ∀ k, Matrix (I k) (J k) ℂ) (v : (Σ k, J k) → ℂ) (k : KIdx) (i : I k) :
    (Matrix.blockDiagonal' M_k *ᵥ v) ⟨k, i⟩ = (M_k k *ᵥ fun j ↦ v ⟨k, j⟩) i := by
  simp only [mulVec, dotProduct, Fintype.sum_sigma]
  rw [Finset.sum_eq_single k]
  · exact Finset.sum_congr rfl fun j _ ↦ by rw [Matrix.blockDiagonal'_apply_eq]
  · intro k' _ hk'
    exact Finset.sum_eq_zero fun j _ ↦ by
      rw [Matrix.blockDiagonal'_apply_ne _ i j hk'.symm, zero_mul]
  · intro hk; exact absurd (Finset.mem_univ k) hk

end Helpers

/-! ### 1. Partitioned Multi-Source KKT System and Grid-Node Receiver Sparsity -/

section PartitionedMultiSource

/-- Block-diagonal decomposition of `weightedObsGram` across `KIdx` independent seismic sources. -/
theorem weightedObsGram_blockDiagonal' {KIdx : Type*} [Fintype KIdx] [DecidableEq KIdx]
    {U D : KIdx → Type*} [∀ k, Fintype (D k)]
    (Q_k : ∀ k, Matrix (D k) (U k) ℂ) (W_k : ∀ k, Matrix (D k) (D k) ℝ) :
    weightedObsGram (Matrix.blockDiagonal' Q_k) (Matrix.blockDiagonal' W_k) =
      Matrix.blockDiagonal' (fun k ↦ weightedObsGram (Q_k k) (W_k k)) := by
  rw [weightedObsGram_def, Matrix.blockDiagonal'_conjTranspose, Matrix.blockDiagonal'_transpose,
    Matrix.blockDiagonal'_map _ Complex.ofReal Complex.ofReal_zero,
    Matrix.blockDiagonal'_map _ Complex.ofReal Complex.ofReal_zero,
    ← Matrix.blockDiagonal'_mul, ← Matrix.blockDiagonal'_mul, ← Matrix.blockDiagonal'_mul]
  congr 1; funext k; rw [weightedObsGram_def]

/-- Source-partitioned KKT system equivalence (`\eqref{eq:partitioned_system_matrix}`):
decoupled per-source state/adjoint equations coupled through the summed control equation. -/
theorem partitionedKkt_mulVec_iff {KIdx SIdx : Type*} [Fintype KIdx] [DecidableEq KIdx]
    [Fintype SIdx] {U D : KIdx → Type*} [∀ k, Fintype (U k)] [∀ k, Fintype (D k)]
    (Q_k : ∀ k, Matrix (D k) (U k) ℂ) (W_k : ∀ k, Matrix (D k) (D k) ℝ)
    (L : Matrix SIdx SIdx ℂ) (A_k : ∀ k, Matrix (U k) (U k) ℂ)
    (P_k : ∀ k, Matrix (U k) SIdx ℂ) (r : (Σ k, D k) → ℂ) (s_n : SIdx → ℂ)
    (δu : (Σ k, U k) → ℂ) (δs : SIdx → ℂ) (lam : (Σ k, U k) → ℂ) :
    kktMatrix (weightedObsGram (Matrix.blockDiagonal' Q_k) (Matrix.blockDiagonal' W_k)) L
        (Matrix.blockDiagonal' A_k) (Matrix.of fun ku s ↦ P_k ku.1 ku.2 s) *ᵥ
      Matrix.vec3 δu δs lam =
        kktRhs (Matrix.blockDiagonal' Q_k) (Matrix.blockDiagonal' W_k) L r s_n ↔
      (∀ k : KIdx,
        weightedObsGram (Q_k k) (W_k k) *ᵥ (fun j ↦ δu ⟨k, j⟩) +
            (A_k k)ᴴ *ᵥ (fun j ↦ lam ⟨k, j⟩) =
          ((Q_k k)ᴴ * ((W_k k)ᵀ.map Complex.ofReal) * ((W_k k).map Complex.ofReal)) *ᵥ
            (fun j ↦ r ⟨k, j⟩)) ∧
        (L *ᵥ δs - ∑ k : KIdx, (P_k k)ᴴ *ᵥ (fun j ↦ lam ⟨k, j⟩) = -L *ᵥ s_n) ∧
        (∀ k : KIdx, (A_k k) *ᵥ (fun j ↦ δu ⟨k, j⟩) - (P_k k) *ᵥ δs = 0) := by
  rw [kktMatrix_mulVec_vec3, kktRhs_def, Matrix.vec3_ext_iff]
  refine and_congr ?_ (and_congr ?_ ?_)
  · have hQ : (Matrix.blockDiagonal' Q_k)ᴴ = Matrix.blockDiagonal' (fun k ↦ (Q_k k)ᴴ) := by
      ext ⟨k₁, i₁⟩ ⟨k₂, j₂⟩
      by_cases hk : k₁ = k₂
      · subst hk; simp [conjTranspose_apply]
      · simp [conjTranspose_apply, Matrix.blockDiagonal'_apply_ne _ _ _ hk,
          Matrix.blockDiagonal'_apply_ne _ _ _ (Ne.symm hk)]
    rw [weightedObsGram_blockDiagonal' Q_k W_k, hQ, Matrix.blockDiagonal'_conjTranspose,
      Matrix.blockDiagonal'_transpose,
      Matrix.blockDiagonal'_map _ Complex.ofReal Complex.ofReal_zero,
      Matrix.blockDiagonal'_map _ Complex.ofReal Complex.ofReal_zero]
    simp only [funext_iff, Sigma.forall, Pi.add_apply]
    refine forall₂_congr fun k i ↦ ?_
    rw [blockDiagonal'_mulVec_apply, blockDiagonal'_mulVec_apply, ← mulVec_mulVec,
      ← mulVec_mulVec]
    simp_rw [blockDiagonal'_mulVec_apply]; rw [mulVec_mulVec, mulVec_mulVec]
  · have hPsum : ((Matrix.of fun (ku : Σ k, U k) (s : SIdx) ↦ P_k ku.1 ku.2 s)ᴴ *ᵥ lam) =
        ∑ k : KIdx, (P_k k)ᴴ *ᵥ (fun j ↦ lam ⟨k, j⟩) := by
      ext s; simp only [mulVec, dotProduct, conjTranspose_apply, Matrix.of_apply, Finset.sum_apply,
        Fintype.sum_sigma]
    rw [hPsum]
  · simp only [funext_iff, Sigma.forall, Pi.sub_apply, Pi.zero_apply]
    refine forall₂_congr fun k i ↦ ?_
    rw [blockDiagonal'_mulVec_apply]
    have hProw : ((Matrix.of fun (ku : Σ k', U k') (s : SIdx) ↦ P_k ku.1 ku.2 s) *ᵥ δs) ⟨k, i⟩ =
        ((P_k k) *ᵥ δs) i := by simp only [mulVec, dotProduct, Matrix.of_apply]
    rw [hProw]

/-- Discrete receiver restriction matrix $Q$ for receivers at grid nodes `rec : DIdx → UIdx`. -/
def gridReceiverMatrix {DIdx UIdx : Type*} [DecidableEq UIdx] (rec : DIdx → UIdx) :
    Matrix DIdx UIdx ℂ := Matrix.of fun j x ↦ if x = rec j then 1 else 0

theorem gridReceiverMatrix_def {DIdx UIdx : Type*} [DecidableEq UIdx] (rec : DIdx → UIdx) :
    gridReceiverMatrix rec = Matrix.of fun j x ↦ if x = rec j then 1 else 0 := by rfl

@[simp, grind =]
theorem gridReceiverMatrix_apply {DIdx UIdx : Type*} [DecidableEq UIdx]
    (rec : DIdx → UIdx) (j : DIdx) (x : UIdx) :
    gridReceiverMatrix rec j x = if x = rec j then 1 else 0 := by rfl

/-- For grid-node receivers and diagonal weights $W = \mathrm{diag}(w)$,
$F = Q^* W^T W Q$ is diagonal with $(x, x)$-entry $\sum_{j : \mathrm{rec}(j) = x} w_j^2$. -/
theorem weightedObsGram_gridReceiverMatrix_eq_diagonal {DIdx UIdx : Type*}
    [Fintype DIdx] [DecidableEq DIdx] [DecidableEq UIdx] (rec : DIdx → UIdx) (w : DIdx → ℝ) :
    weightedObsGram (gridReceiverMatrix rec) (Matrix.diagonal w) =
      Matrix.diagonal fun x ↦ ∑ j : DIdx, if x = rec j then ((w j : ℂ) ^ 2) else 0 := by
  ext x y
  rw [weightedObsGram_def, Matrix.diagonal_transpose, Matrix.diagonal_map Complex.ofReal_zero,
    Matrix.mul_assoc (gridReceiverMatrix rec)ᴴ, Matrix.diagonal_mul_diagonal]
  simp only [Matrix.mul_apply, conjTranspose_apply, gridReceiverMatrix_apply,
    Matrix.diagonal_apply]
  by_cases hxy : x = y
  · subst hxy; simp only [↓reduceIte]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hx : x = rec j <;> simp [hx, sq]
  · simp only [hxy, ↓reduceIte]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases hx : x = rec j
    · subst hx; simp [Ne.symm hxy]
    · simp [hx]

/-- When `rec` is injective and `∀ j, w j ≠ 0`, the diagonal support of
`weightedObsGram (gridReceiverMatrix rec) (Matrix.diagonal w)` has cardinality
`Fintype.card DIdx`. -/
theorem card_support_diag_weightedObsGram_gridReceiverMatrix {DIdx UIdx : Type*}
    [Fintype DIdx] [DecidableEq DIdx] [Fintype UIdx] [DecidableEq UIdx]
    {rec : DIdx → UIdx} (hrec : Function.Injective rec) {w : DIdx → ℝ} (hw : ∀ j, w j ≠ 0) :
    Finset.card (Finset.univ.filter fun x ↦
      weightedObsGram (gridReceiverMatrix rec) (Matrix.diagonal w) x x ≠ 0) =
      Fintype.card DIdx := by
  have hsupp : (Finset.univ.filter fun x ↦
      weightedObsGram (gridReceiverMatrix rec) (Matrix.diagonal w) x x ≠ 0) =
      Finset.univ.image rec := by
    ext x
    simp only [weightedObsGram_gridReceiverMatrix_eq_diagonal rec w, Matrix.diagonal_apply_eq,
      Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and, ne_eq]
    refine ⟨fun hne ↦ ?_, ?_⟩
    · by_contra! hno
      exact hne (Finset.sum_eq_zero fun j _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h.symm (hno j))
    · rintro ⟨j, rfl⟩; rw [Finset.sum_eq_single j]
      · simp [Complex.ofReal_ne_zero.mpr (hw j)]
      · intro j' _ hj'; exact ite_eq_right_iff.mpr fun h ↦ absurd (hrec h).symm hj'
      · intro hj; exact absurd (Finset.mem_univ j) hj
  rw [hsupp, Finset.card_image_of_injective _ hrec, Finset.card_univ]

end PartitionedMultiSource

/-! ### 2. Permuted KKT Matrix and Exact Block-LU Factorization -/

section PermutedBlockLU

variable {UIdx SIdx : Type*}

/-- The `(3, 3)` block of the unpermuted KKT matrix `kktMatrix F L A P` vanishes, hence is
singular on any nonempty state space `UIdx`. -/
theorem not_isUnit_kktMatrix_block33 [Fintype UIdx] [DecidableEq UIdx] [Nonempty UIdx]
    (F : Matrix UIdx UIdx ℂ) (L : Matrix SIdx SIdx ℂ)
    (A : Matrix UIdx UIdx ℂ) (P : Matrix UIdx SIdx ℂ) :
    ¬ IsUnit ((kktMatrix F L A P).submatrix Sum.inr Sum.inr) := by
  have hzero : (kktMatrix F L A P).submatrix Sum.inr Sum.inr = 0 := by
    ext i j; simp [kktMatrix_def]
  rw [hzero]
  intro hunit
  have h10 : (1 : Matrix UIdx UIdx ℂ) = 0 := by
    calc (1 : Matrix UIdx UIdx ℂ) = (0 : Matrix UIdx UIdx ℂ) * (0 : Matrix UIdx UIdx ℂ)⁻¹ :=
          (mul_inv_of_isUnit hunit).symm
      _ = 0 := Matrix.zero_mul _
  have h := congrFun (congrFun h10 (Classical.arbitrary UIdx)) (Classical.arbitrary UIdx)
  simp at h

/-- When fewer observations than state variables are recorded (`Fintype.card DIdx <
Fintype.card UIdx`), the `(1, 1)` weighted observation Gram block `weightedObsGram Q W` is
singular. -/
theorem not_isUnit_weightedObsGram_of_card_lt {DIdx : Type*}
    [Fintype UIdx] [DecidableEq UIdx] [Fintype DIdx]
    (Q : Matrix DIdx UIdx ℂ) (W : Matrix DIdx DIdx ℝ)
    (hcard : Fintype.card DIdx < Fintype.card UIdx) :
    ¬ IsUnit (weightedObsGram Q W) := by
  intro hunit
  have hfin : Module.finrank ℂ (DIdx → ℂ) < Module.finrank ℂ (UIdx → ℂ) := by
    simpa [Module.finrank_pi] using hcard
  have hker : LinearMap.ker Q.mulVecLin ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt hfin
  obtain ⟨v, hvker, hvne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  have hQv : Q *ᵥ v = 0 := hvker
  have hFv : weightedObsGram Q W *ᵥ v = weightedObsGram Q W *ᵥ 0 := by
    rw [weightedObsGram_def, ← mulVec_mulVec, hQv, mulVec_zero, mulVec_zero]
  exact hvne ((Matrix.mulVec_injective_iff_isUnit.mpr hunit) hFv)

/-- Permuted $3 \times 3$ KKT matrix
$\widetilde{\mathcal{M}} = \begin{bmatrix} A & 0 & -P \\ F & A^* & 0 \\
0 & -P^* & L \end{bmatrix}$ from `\eqref{eq:permuted-block-LU}`. -/
def permutedKktMatrix (F : Matrix UIdx UIdx ℂ) (L : Matrix SIdx SIdx ℂ)
    (A : Matrix UIdx UIdx ℂ) (P : Matrix UIdx SIdx ℂ) :
    Matrix ((UIdx ⊕ UIdx) ⊕ SIdx) ((UIdx ⊕ UIdx) ⊕ SIdx) ℂ :=
  Matrix.fromBlocks3 A 0 (-P) F Aᴴ 0 0 (-Pᴴ) L

theorem permutedKktMatrix_def (F : Matrix UIdx UIdx ℂ) (L : Matrix SIdx SIdx ℂ)
    (A : Matrix UIdx UIdx ℂ) (P : Matrix UIdx SIdx ℂ) :
    permutedKktMatrix F L A P = Matrix.fromBlocks3 A 0 (-P) F Aᴴ 0 0 (-Pᴴ) L := by rfl

@[simp, grind =]
theorem permutedKktMatrix_mulVec_vec3 [Fintype UIdx] [Fintype SIdx]
    (F : Matrix UIdx UIdx ℂ) (L : Matrix SIdx SIdx ℂ) (A : Matrix UIdx UIdx ℂ)
    (P : Matrix UIdx SIdx ℂ) (δu lam : UIdx → ℂ) (δs : SIdx → ℂ) :
    permutedKktMatrix F L A P *ᵥ Matrix.vec3 δu lam δs =
      Matrix.vec3 (A *ᵥ δu - P *ᵥ δs) (F *ᵥ δu + Aᴴ *ᵥ lam) (-Pᴴ *ᵥ lam + L *ᵥ δs) := by
  rw [permutedKktMatrix_def, Matrix.fromBlocks3_mulVec_vec3]
  simp only [zero_mulVec, neg_mulVec, add_zero, zero_add, sub_eq_add_neg]

/-- Row block permutation `(UIdx ⊕ UIdx) ⊕ SIdx ≃ (UIdx ⊕ SIdx) ⊕ UIdx`. -/
def kktRowPerm : ((UIdx ⊕ UIdx) ⊕ SIdx) ≃ ((UIdx ⊕ SIdx) ⊕ UIdx) where
  toFun
    | Sum.inl (Sum.inl i) => Sum.inr i
    | Sum.inl (Sum.inr i) => Sum.inl (Sum.inl i)
    | Sum.inr j => Sum.inl (Sum.inr j)
  invFun
    | Sum.inl (Sum.inl i) => Sum.inl (Sum.inr i)
    | Sum.inl (Sum.inr j) => Sum.inr j
    | Sum.inr i => Sum.inl (Sum.inl i)
  left_inv := by rintro ((i | i) | j) <;> rfl
  right_inv := by rintro ((i | j) | i) <;> rfl

/-- Column block permutation `(UIdx ⊕ UIdx) ⊕ SIdx ≃ (UIdx ⊕ SIdx) ⊕ UIdx`. -/
def kktColPerm : ((UIdx ⊕ UIdx) ⊕ SIdx) ≃ ((UIdx ⊕ SIdx) ⊕ UIdx) where
  toFun
    | Sum.inl (Sum.inl i) => Sum.inl (Sum.inl i)
    | Sum.inl (Sum.inr i) => Sum.inr i
    | Sum.inr j => Sum.inl (Sum.inr j)
  invFun
    | Sum.inl (Sum.inl i) => Sum.inl (Sum.inl i)
    | Sum.inl (Sum.inr j) => Sum.inr j
    | Sum.inr i => Sum.inl (Sum.inr i)
  left_inv := by rintro ((i | i) | j) <;> rfl
  right_inv := by rintro ((i | j) | i) <;> rfl

/-- Reindexing `kktMatrix F L A P` by `kktRowPerm` and `kktColPerm` yields
`permutedKktMatrix F L A P` (`\eqref{eq:permuted-block-LU}`). -/
theorem kktMatrix_submatrix_kktRowPerm_kktColPerm
    (F : Matrix UIdx UIdx ℂ) (L : Matrix SIdx SIdx ℂ)
    (A : Matrix UIdx UIdx ℂ) (P : Matrix UIdx SIdx ℂ) :
    (kktMatrix F L A P).submatrix kktRowPerm kktColPerm = permutedKktMatrix F L A P := by
  ext ((i₁ | i₁) | j₁) ((i₂ | i₂) | j₂) <;>
    simp [kktRowPerm, kktColPerm, kktMatrix_def, permutedKktMatrix_def]

/-- Unit block lower-triangular factor $\widetilde{L}$ in `\eqref{eq:permuted-block-LU}`. -/
noncomputable def permutedKktLUnit [Fintype UIdx] [DecidableEq UIdx] [DecidableEq SIdx]
    (F : Matrix UIdx UIdx ℂ) (A : Matrix UIdx UIdx ℂ) (P : Matrix UIdx SIdx ℂ) :
    Matrix ((UIdx ⊕ UIdx) ⊕ SIdx) ((UIdx ⊕ UIdx) ⊕ SIdx) ℂ :=
  Matrix.fromBlocks3 1 0 0 (F * A⁻¹) 1 0 0 (-Pᴴ * (Aᴴ)⁻¹) 1

theorem permutedKktLUnit_def [Fintype UIdx] [DecidableEq UIdx] [DecidableEq SIdx]
    (F : Matrix UIdx UIdx ℂ) (A : Matrix UIdx UIdx ℂ) (P : Matrix UIdx SIdx ℂ) :
    permutedKktLUnit F A P = Matrix.fromBlocks3 1 0 0 (F * A⁻¹) 1 0 0 (-Pᴴ * (Aᴴ)⁻¹) 1 := by rfl

/-- Block upper-triangular factor $\widetilde{U}$ with Schur complement
$H = P^* (A^*)^{-1} F A^{-1} P + L$ in `\eqref{eq:permuted-block-LU}`. -/
noncomputable def permutedKktUBlock [Fintype UIdx] [DecidableEq UIdx]
    (F : Matrix UIdx UIdx ℂ) (L : Matrix SIdx SIdx ℂ)
    (A : Matrix UIdx UIdx ℂ) (P : Matrix UIdx SIdx ℂ) :
    Matrix ((UIdx ⊕ UIdx) ⊕ SIdx) ((UIdx ⊕ UIdx) ⊕ SIdx) ℂ :=
  Matrix.fromBlocks3 A 0 (-P) 0 Aᴴ (F * A⁻¹ * P) 0 0 (Pᴴ * (Aᴴ)⁻¹ * F * A⁻¹ * P + L)

theorem permutedKktUBlock_def [Fintype UIdx] [DecidableEq UIdx]
    (F : Matrix UIdx UIdx ℂ) (L : Matrix SIdx SIdx ℂ)
    (A : Matrix UIdx UIdx ℂ) (P : Matrix UIdx SIdx ℂ) :
    permutedKktUBlock F L A P =
      Matrix.fromBlocks3 A 0 (-P) 0 Aᴴ (F * A⁻¹ * P) 0 0
        (Pᴴ * (Aᴴ)⁻¹ * F * A⁻¹ * P + L) := by rfl

/-- Exact block-LU factorization `\eqref{eq:permuted-block-LU}`:
$\widetilde{\mathcal{M}} = \widetilde{L} \widetilde{U}$ when `A` is invertible. -/
theorem permutedKktMatrix_eq_lu [Fintype UIdx] [DecidableEq UIdx] [Fintype SIdx] [DecidableEq SIdx]
    (F : Matrix UIdx UIdx ℂ) (L : Matrix SIdx SIdx ℂ)
    {A : Matrix UIdx UIdx ℂ} (P : Matrix UIdx SIdx ℂ) (hA : IsUnit A) :
    permutedKktMatrix F L A P = permutedKktLUnit F A P * permutedKktUBlock F L A P := by
  have hAh : IsUnit Aᴴ := isUnit_conjTranspose_of_isUnit hA
  rw [permutedKktMatrix_def, permutedKktLUnit_def, permutedKktUBlock_def, Matrix.fromBlocks3_mul]
  simp only [Matrix.one_mul, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add]
  congr 1
  · rw [Matrix.mul_assoc, inv_mul_of_isUnit hA, Matrix.mul_one]
  · rw [Matrix.mul_neg, neg_add_cancel]
  · rw [Matrix.mul_assoc, inv_mul_of_isUnit hAh, Matrix.mul_one]
  · simp only [Matrix.neg_mul, Matrix.mul_assoc, neg_add_cancel_left]

/-- Unipotency of $\widetilde{L}$: $(\widetilde{L} - I)^3 = 0$. -/
theorem permutedKktLUnit_sub_one_pow_three [Fintype UIdx] [DecidableEq UIdx]
    [Fintype SIdx] [DecidableEq SIdx]
    (F : Matrix UIdx UIdx ℂ) (A : Matrix UIdx UIdx ℂ) (P : Matrix UIdx SIdx ℂ) :
    (permutedKktLUnit F A P - 1) ^ 3 = 0 := by
  have hsub : permutedKktLUnit F A P - 1 =
      Matrix.fromBlocks3 0 0 0 (F * A⁻¹) 0 0 0 (-Pᴴ * (Aᴴ)⁻¹) 0 := by
    rw [permutedKktLUnit_def, ← Matrix.fromBlocks3_one, Matrix.fromBlocks3_sub]; simp
  have hsq : (permutedKktLUnit F A P - 1) ^ 2 =
      Matrix.fromBlocks3 0 0 0 0 0 0 ((-Pᴴ * (Aᴴ)⁻¹) * (F * A⁻¹)) 0 0 := by
    rw [pow_two, hsub, Matrix.fromBlocks3_mul]; simp
  rw [pow_succ, hsq, hsub, Matrix.fromBlocks3_mul]; simp [Matrix.fromBlocks3_zero]

theorem isUnit_permutedKktLUnit [Fintype UIdx] [DecidableEq UIdx] [Fintype SIdx] [DecidableEq SIdx]
    (F : Matrix UIdx UIdx ℂ) (A : Matrix UIdx UIdx ℂ) (P : Matrix UIdx SIdx ℂ) :
    IsUnit (permutedKktLUnit F A P) := by
  rw [permutedKktLUnit_def, Matrix.isUnit_fromBlocks3_lowerTriangular_iff]
  exact ⟨isUnit_one, isUnit_one, isUnit_one⟩

/-- For invertible `A`, `permutedKktUBlock F L A P` is invertible iff the Schur complement
$H = P^* (A^*)^{-1} F A^{-1} P + L$ is invertible. -/
theorem isUnit_permutedKktUBlock_iff [Fintype UIdx] [DecidableEq UIdx]
    [Fintype SIdx] [DecidableEq SIdx]
    {F : Matrix UIdx UIdx ℂ} {L : Matrix SIdx SIdx ℂ}
    {A : Matrix UIdx UIdx ℂ} {P : Matrix UIdx SIdx ℂ} (hA : IsUnit A) :
    IsUnit (permutedKktUBlock F L A P) ↔ IsUnit (Pᴴ * (Aᴴ)⁻¹ * F * A⁻¹ * P + L) := by
  rw [permutedKktUBlock_def, Matrix.isUnit_fromBlocks3_upperTriangular_iff]
  exact ⟨fun h ↦ h.2.2, fun hH ↦ ⟨hA, isUnit_conjTranspose_of_isUnit hA, hH⟩⟩

/-- Right preconditioning $\widetilde{\mathcal{M}} \widetilde{U}^{-1} = \widetilde{L}$. -/
theorem permutedKktMatrix_mul_permutedKktUBlock_inv [Fintype UIdx] [DecidableEq UIdx]
    [Fintype SIdx] [DecidableEq SIdx]
    (F : Matrix UIdx UIdx ℂ) (L : Matrix SIdx SIdx ℂ)
    {A : Matrix UIdx UIdx ℂ} (P : Matrix UIdx SIdx ℂ) (hA : IsUnit A)
    (hH : IsUnit (Pᴴ * (Aᴴ)⁻¹ * F * A⁻¹ * P + L)) :
    permutedKktMatrix F L A P * (permutedKktUBlock F L A P)⁻¹ = permutedKktLUnit F A P := by
  have hU : IsUnit (permutedKktUBlock F L A P) := (isUnit_permutedKktUBlock_iff hA).mpr hH
  rw [permutedKktMatrix_eq_lu F L P hA, Matrix.mul_assoc, mul_inv_of_isUnit hU, Matrix.mul_one]

/-- Similarity $\widetilde{U}^{-1} \widetilde{\mathcal{M}} = \widetilde{U}^{-1} \widetilde{L}
\widetilde{U}$. -/
theorem permutedKktUBlock_inv_mul_permutedKktMatrix_eq_conj [Fintype UIdx] [DecidableEq UIdx]
    [Fintype SIdx] [DecidableEq SIdx]
    (F : Matrix UIdx UIdx ℂ) (L : Matrix SIdx SIdx ℂ)
    {A : Matrix UIdx UIdx ℂ} (P : Matrix UIdx SIdx ℂ) (hA : IsUnit A) :
    (permutedKktUBlock F L A P)⁻¹ * permutedKktMatrix F L A P =
      (permutedKktUBlock F L A P)⁻¹ * permutedKktLUnit F A P * permutedKktUBlock F L A P := by
  rw [permutedKktMatrix_eq_lu F L P hA, Matrix.mul_assoc]

/-- Unipotency $(\widetilde{U}^{-1} \widetilde{\mathcal{M}} - I)^3 = 0$. -/
theorem permutedKktUBlock_inv_mul_permutedKktMatrix_sub_one_pow_three
    [Fintype UIdx] [DecidableEq UIdx] [Fintype SIdx] [DecidableEq SIdx]
    (F : Matrix UIdx UIdx ℂ) (L : Matrix SIdx SIdx ℂ)
    {A : Matrix UIdx UIdx ℂ} (P : Matrix UIdx SIdx ℂ) (hA : IsUnit A)
    (hH : IsUnit (Pᴴ * (Aᴴ)⁻¹ * F * A⁻¹ * P + L)) :
    ((permutedKktUBlock F L A P)⁻¹ * permutedKktMatrix F L A P - 1) ^ 3 = 0 := by
  have hU : IsUnit (permutedKktUBlock F L A P) := (isUnit_permutedKktUBlock_iff hA).mpr hH
  set U := permutedKktUBlock F L A P
  set L₀ := permutedKktLUnit F A P
  have hconj : U⁻¹ * permutedKktMatrix F L A P - 1 = U⁻¹ * (L₀ - 1) * U := by
    rw [permutedKktUBlock_inv_mul_permutedKktMatrix_eq_conj F L P hA]
    calc
      U⁻¹ * L₀ * U - 1 = U⁻¹ * L₀ * U - U⁻¹ * 1 * U := by
        rw [Matrix.mul_one, inv_mul_of_isUnit hU]
      _ = (U⁻¹ * L₀ - U⁻¹ * 1) * U := (Matrix.sub_mul _ _ U).symm
      _ = U⁻¹ * (L₀ - 1) * U := by rw [← Matrix.mul_sub]
  have hpow : ∀ k : ℕ, (U⁻¹ * (L₀ - 1) * U) ^ k = U⁻¹ * (L₀ - 1) ^ k * U := by
    intro k; induction k with
    | zero => simp [inv_mul_of_isUnit hU]
    | succ k ih =>
      rw [pow_succ, ih, pow_succ]
      calc U⁻¹ * (L₀ - 1) ^ k * U * (U⁻¹ * (L₀ - 1) * U)
          = U⁻¹ * (L₀ - 1) ^ k * ((U * U⁻¹) * ((L₀ - 1) * U)) := by simp only [Matrix.mul_assoc]
        _ = U⁻¹ * ((L₀ - 1) ^ k * (L₀ - 1)) * U := by
          rw [mul_inv_of_isUnit hU, Matrix.one_mul]; simp only [Matrix.mul_assoc]
  rw [hconj, hpow 3, permutedKktLUnit_sub_one_pow_three, Matrix.mul_zero, Matrix.zero_mul]

/-- Every complex eigenvalue of $\widetilde{U}^{-1}\widetilde{\mathcal{M}}$ equals $1$. -/
theorem eigenvalue_eq_one_of_permutedKktUBlock_inv_mul [Fintype UIdx] [DecidableEq UIdx]
    [Fintype SIdx] [DecidableEq SIdx]
    {F : Matrix UIdx UIdx ℂ} {L : Matrix SIdx SIdx ℂ}
    {A : Matrix UIdx UIdx ℂ} {P : Matrix UIdx SIdx ℂ} (hA : IsUnit A)
    (hH : IsUnit (Pᴴ * (Aᴴ)⁻¹ * F * A⁻¹ * P + L))
    {μ : ℂ} {v : (UIdx ⊕ UIdx) ⊕ SIdx → ℂ} (hv : v ≠ 0)
    (heig : ((permutedKktUBlock F L A P)⁻¹ * permutedKktMatrix F L A P) *ᵥ v = μ • v) :
    μ = 1 := by
  set T := (permutedKktUBlock F L A P)⁻¹ * permutedKktMatrix F L A P
  have hsub : (T - 1) *ᵥ v = (μ - 1) • v := by
    rw [sub_mulVec, one_mulVec, heig, sub_smul, one_smul]
  have hsub2 : ((T - 1) ^ 2) *ᵥ v = ((μ - 1) ^ 2) • v := by
    rw [pow_two, ← mulVec_mulVec, hsub, mulVec_smul, hsub, smul_smul, pow_two]
  have hsub3 : ((T - 1) ^ 3) *ᵥ v = ((μ - 1) ^ 3) • v := by
    rw [pow_succ, ← mulVec_mulVec, hsub, mulVec_smul, hsub2, smul_smul, ← pow_succ']
  rw [permutedKktUBlock_inv_mul_permutedKktMatrix_sub_one_pow_three F L P hA hH,
    zero_mulVec] at hsub3
  rcases smul_eq_zero.mp hsub3.symm with hμ | hv0
  · exact sub_eq_zero.mp ((pow_eq_zero_iff (by decide : 3 ≠ 0)).mp hμ)
  · exact absurd hv0 hv

/-- On a nonempty index space,
`spectrum ℂ ((permutedKktUBlock F L A P)⁻¹ * permutedKktMatrix F L A P) = {1}`. -/
theorem spectrum_permutedKktUBlock_inv_mul_permutedKktMatrix
    [Fintype UIdx] [DecidableEq UIdx] [Fintype SIdx] [DecidableEq SIdx]
    [Nonempty ((UIdx ⊕ UIdx) ⊕ SIdx)]
    (F : Matrix UIdx UIdx ℂ) (L : Matrix SIdx SIdx ℂ)
    {A : Matrix UIdx UIdx ℂ} (P : Matrix UIdx SIdx ℂ) (hA : IsUnit A)
    (hH : IsUnit (Pᴴ * (Aᴴ)⁻¹ * F * A⁻¹ * P + L)) :
    spectrum ℂ ((permutedKktUBlock F L A P)⁻¹ * permutedKktMatrix F L A P) = {1} := by
  set T := (permutedKktUBlock F L A P)⁻¹ * permutedKktMatrix F L A P
  have hnil : (1 - T) ^ 3 = 0 := by
    have hneg : 1 - T = -(T - 1) := (neg_sub T 1).symm
    rw [hneg, Odd.neg_pow (by decide : Odd 3),
      permutedKktUBlock_inv_mul_permutedKktMatrix_sub_one_pow_three F L P hA hH, neg_zero]
  ext μ; rw [Set.mem_singleton_iff, spectrum.mem_iff, Algebra.algebraMap_eq_smul_one]
  refine ⟨fun hnotunit ↦ ?_, ?_⟩
  · by_contra! hne
    have hc : μ - 1 ≠ 0 := sub_ne_zero.mpr hne
    generalize hN : 1 - T = N at hnil ⊢
    let invCand := (μ - 1)⁻¹ • (1 - (μ - 1)⁻¹ • N + ((μ - 1)⁻¹ ^ 2) • N ^ 2)
    have hsplit : μ • (1 : Matrix ((UIdx ⊕ UIdx) ⊕ SIdx) ((UIdx ⊕ UIdx) ⊕ SIdx) ℂ) - T =
        (μ - 1) • 1 + N := by rw [← hN, sub_smul, one_smul]; abel
    have hinv : (μ • (1 : Matrix ((UIdx ⊕ UIdx) ⊕ SIdx) ((UIdx ⊕ UIdx) ⊕ SIdx) ℂ) - T) *
        invCand = 1 := by
      rw [hsplit]; dsimp only [invCand]
      rw [Matrix.mul_smul, Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul,
        Matrix.mul_add, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, Matrix.mul_smul,
        ← pow_two, ← pow_succ', hnil, smul_zero, add_zero, smul_add, smul_sub, smul_smul,
        inv_mul_cancel₀ hc, one_smul, smul_smul, ← pow_two]
      abel
    exact hnotunit (isUnit_iff_exists_inv.mpr ⟨invCand, hinv⟩)
  · rintro rfl hunit; rw [one_smul] at hunit
    have hcomm : Commute (1 - T) (1 - T)⁻¹ := by
      rw [Commute, SemiconjBy, mul_inv_of_isUnit hunit, inv_mul_of_isUnit hunit]
    have h1 : (1 : Matrix ((UIdx ⊕ UIdx) ⊕ SIdx) ((UIdx ⊕ UIdx) ⊕ SIdx) ℂ) = 0 := by
      calc (1 : Matrix ((UIdx ⊕ UIdx) ⊕ SIdx) ((UIdx ⊕ UIdx) ⊕ SIdx) ℂ)
          = ((1 - T) * (1 - T)⁻¹) ^ 3 := by rw [mul_inv_of_isUnit hunit, one_pow]
        _ = (1 - T) ^ 3 * ((1 - T)⁻¹) ^ 3 := hcomm.mul_pow 3
        _ = 0 := by rw [hnil, Matrix.zero_mul]
    have hentry := congrFun (congrFun h1 (Classical.arbitrary _)) (Classical.arbitrary _)
    simp at hentry

/-- Exact 3-step GMRES termination for $\widetilde{U}^{-1}\widetilde{\mathcal{M}}$. -/
theorem gmresIterate_three_permutedKktUBlock_inv_mul [Fintype UIdx] [DecidableEq UIdx]
    [Fintype SIdx] [DecidableEq SIdx]
    (F : Matrix UIdx UIdx ℂ) (L : Matrix SIdx SIdx ℂ)
    {A : Matrix UIdx UIdx ℂ} (P : Matrix UIdx SIdx ℂ) (hA : IsUnit A)
    (hH : IsUnit (Pᴴ * (Aᴴ)⁻¹ * F * A⁻¹ * P + L))
    (b x₀ : EuclideanSpace ℂ ((UIdx ⊕ UIdx) ⊕ SIdx)) :
    let T := (permutedKktUBlock F L A P)⁻¹ * permutedKktMatrix F L A P
    b - T.toEuclideanLin (T.gmresIterate b x₀ 3) = 0 ∧
      T.gmresIterate b x₀ 3 = T⁻¹.toEuclideanLin b := by
  intro T
  have hU : IsUnit (permutedKktUBlock F L A P) := (isUnit_permutedKktUBlock_iff hA).mpr hH
  have hM : IsUnit (permutedKktMatrix F L A P) := by
    rw [permutedKktMatrix_eq_lu F L P hA]; exact (isUnit_permutedKktLUnit F A P).mul hU
  have hT : IsUnit T := (isUnit_inv_of_isUnit hU).mul hM
  let p : ℂ[X] := (X - C 1) ^ 3
  have hdeg : p.natDegree ≤ 3 :=
    calc ((X - C (1 : ℂ)) ^ 3).natDegree ≤ 3 * (X - C (1 : ℂ)).natDegree := natDegree_pow_le
      _ = 3 := by rw [Polynomial.natDegree_X_sub_C]
  have hp0 : p.eval 0 ≠ 0 := by simp [p]
  have hann : aeval T p = 0 := by
    simp only [p, map_pow, map_sub, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one, one_smul]
    exact permutedKktUBlock_inv_mul_permutedKktMatrix_sub_one_pow_three F L P hA hH
  exact ⟨Matrix.sub_toEuclideanLin_gmresIterate_eq_zero_of_aeval_eq_zero hT hdeg hp0 hann b x₀,
    Matrix.gmresIterate_eq_inv_toEuclideanLin_of_aeval_eq_zero hT hdeg hp0 hann b x₀⟩

/-- Right-preconditioning companion: on a nonempty index space,
`spectrum ℂ (permutedKktMatrix F L A P * (permutedKktUBlock F L A P)⁻¹) = {1}`. -/
theorem spectrum_permutedKktMatrix_mul_permutedKktUBlock_inv
    [Fintype UIdx] [DecidableEq UIdx] [Fintype SIdx] [DecidableEq SIdx]
    [Nonempty ((UIdx ⊕ UIdx) ⊕ SIdx)]
    (F : Matrix UIdx UIdx ℂ) (L : Matrix SIdx SIdx ℂ)
    {A : Matrix UIdx UIdx ℂ} (P : Matrix UIdx SIdx ℂ) (hA : IsUnit A)
    (hH : IsUnit (Pᴴ * (Aᴴ)⁻¹ * F * A⁻¹ * P + L)) :
    spectrum ℂ (permutedKktMatrix F L A P * (permutedKktUBlock F L A P)⁻¹) = {1} := by
  have hU : IsUnit (permutedKktUBlock F L A P) := (isUnit_permutedKktUBlock_iff hA).mpr hH
  rw [← Matrix.spectrum_leftPrecond_eq_rightPrecond hU]
  exact spectrum_permutedKktUBlock_inv_mul_permutedKktMatrix F L P hA hH

/-- Exact 3-step GMRES termination for the right-preconditioned operator
$\widetilde{\mathcal{M}} \widetilde{U}^{-1} = \widetilde{L}$. -/
theorem gmresIterate_three_permutedKktMatrix_mul_permutedKktUBlock_inv
    [Fintype UIdx] [DecidableEq UIdx] [Fintype SIdx] [DecidableEq SIdx]
    (F : Matrix UIdx UIdx ℂ) (L : Matrix SIdx SIdx ℂ)
    {A : Matrix UIdx UIdx ℂ} (P : Matrix UIdx SIdx ℂ) (hA : IsUnit A)
    (hH : IsUnit (Pᴴ * (Aᴴ)⁻¹ * F * A⁻¹ * P + L))
    (b x₀ : EuclideanSpace ℂ ((UIdx ⊕ UIdx) ⊕ SIdx)) :
    let T := permutedKktMatrix F L A P * (permutedKktUBlock F L A P)⁻¹
    b - T.toEuclideanLin (T.gmresIterate b x₀ 3) = 0 ∧
      T.gmresIterate b x₀ 3 = T⁻¹.toEuclideanLin b := by
  intro T
  have hTeq : T = permutedKktLUnit F A P :=
    permutedKktMatrix_mul_permutedKktUBlock_inv F L P hA hH
  have hT : IsUnit T := hTeq ▸ isUnit_permutedKktLUnit F A P
  let p : ℂ[X] := (X - C 1) ^ 3
  have hdeg : p.natDegree ≤ 3 :=
    calc ((X - C (1 : ℂ)) ^ 3).natDegree ≤ 3 * (X - C (1 : ℂ)).natDegree := natDegree_pow_le
      _ = 3 := by rw [Polynomial.natDegree_X_sub_C]
  have hp0 : p.eval 0 ≠ 0 := by simp [p]
  have hann : aeval T p = 0 := by
    simp only [p, map_pow, map_sub, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one, one_smul,
      hTeq]
    exact permutedKktLUnit_sub_one_pow_three F A P
  exact ⟨Matrix.sub_toEuclideanLin_gmresIterate_eq_zero_of_aeval_eq_zero hT hdeg hp0 hann b x₀,
    Matrix.gmresIterate_eq_inv_toEuclideanLin_of_aeval_eq_zero hT hdeg hp0 hann b x₀⟩

end PermutedBlockLU

/-! ### 3. Exact KKT Preconditioner $\mathcal{P}$ and Spectral Properties -/

section ExactPreconditioner

variable {UIdx SIdx : Type*}

/-- Permuted block preconditioner `\eqref{eq:permuted-precond}` ($F \approx 0$, $H \approx L$). -/
def permutedKktPrecond (L : Matrix SIdx SIdx ℂ)
    (A : Matrix UIdx UIdx ℂ) (P : Matrix UIdx SIdx ℂ) :
    Matrix ((UIdx ⊕ UIdx) ⊕ SIdx) ((UIdx ⊕ UIdx) ⊕ SIdx) ℂ :=
  Matrix.fromBlocks3 A 0 (-P) 0 Aᴴ 0 0 (-Pᴴ) L

theorem permutedKktPrecond_def (L : Matrix SIdx SIdx ℂ)
    (A : Matrix UIdx UIdx ℂ) (P : Matrix UIdx SIdx ℂ) :
    permutedKktPrecond L A P = Matrix.fromBlocks3 A 0 (-P) 0 Aᴴ 0 0 (-Pᴴ) L := by rfl

/-- Exact block-LU factorization `\eqref{eq:permuted-precond}` of `permutedKktPrecond L A P`. -/
theorem permutedKktPrecond_eq_lu [Fintype UIdx] [DecidableEq UIdx] [Fintype SIdx] [DecidableEq SIdx]
    (L : Matrix SIdx SIdx ℂ) {A : Matrix UIdx UIdx ℂ} (P : Matrix UIdx SIdx ℂ) (hA : IsUnit A) :
    permutedKktPrecond L A P = permutedKktLUnit 0 A P * permutedKktUBlock 0 L A P := by
  have hAh : IsUnit Aᴴ := isUnit_conjTranspose_of_isUnit hA
  rw [permutedKktPrecond_def, permutedKktLUnit_def, permutedKktUBlock_def, Matrix.fromBlocks3_mul]
  simp only [Matrix.zero_mul, Matrix.mul_zero, Matrix.one_mul, add_zero, zero_add]
  congr 1; rw [Matrix.mul_assoc, inv_mul_of_isUnit hAh, Matrix.mul_one]

/-- Full-space KKT block preconditioner
$\mathcal{P} = \begin{bmatrix} 0 & 0 & A^* \\ 0 & L & -P^* \\ A & -P & 0 \end{bmatrix}$
from `\eqref{eq:precond}`. -/
def kktPrecond (L : Matrix SIdx SIdx ℂ) (A : Matrix UIdx UIdx ℂ) (P : Matrix UIdx SIdx ℂ) :
    Matrix ((UIdx ⊕ SIdx) ⊕ UIdx) ((UIdx ⊕ SIdx) ⊕ UIdx) ℂ :=
  kktMatrix 0 L A P

theorem kktPrecond_def (L : Matrix SIdx SIdx ℂ) (A : Matrix UIdx UIdx ℂ) (P : Matrix UIdx SIdx ℂ) :
    kktPrecond L A P = kktMatrix 0 L A P := by rfl

@[simp, grind =]
theorem kktPrecond_mulVec_vec3 [Fintype UIdx] [Fintype SIdx]
    (L : Matrix SIdx SIdx ℂ) (A : Matrix UIdx UIdx ℂ) (P : Matrix UIdx SIdx ℂ)
    (δu : UIdx → ℂ) (δs : SIdx → ℂ) (lam : UIdx → ℂ) :
    kktPrecond L A P *ᵥ Matrix.vec3 δu δs lam =
      Matrix.vec3 (Aᴴ *ᵥ lam) (L *ᵥ δs - Pᴴ *ᵥ lam) (A *ᵥ δu - P *ᵥ δs) := by
  rw [kktPrecond_def, kktMatrix_mulVec_vec3, zero_mulVec, zero_add]

theorem kktPrecond_submatrix_kktRowPerm_kktColPerm
    (L : Matrix SIdx SIdx ℂ) (A : Matrix UIdx UIdx ℂ) (P : Matrix UIdx SIdx ℂ) :
    (kktPrecond L A P).submatrix kktRowPerm kktColPerm = permutedKktPrecond L A P := by
  rw [kktPrecond_def, kktMatrix_submatrix_kktRowPerm_kktColPerm, permutedKktMatrix_def,
    permutedKktPrecond_def]

/-- For invertible `A`, `kktPrecond L A P` is invertible if and only if `L` is invertible. -/
theorem isUnit_kktPrecond_iff [Fintype UIdx] [DecidableEq UIdx] [Fintype SIdx] [DecidableEq SIdx]
    {L : Matrix SIdx SIdx ℂ} {A : Matrix UIdx UIdx ℂ} {P : Matrix UIdx SIdx ℂ} (hA : IsUnit A) :
    IsUnit (kktPrecond L A P) ↔ IsUnit L := by
  rw [kktPrecond_def, isUnit_kktMatrix_iff_schur hA]; simp

/-- Three-solve back-substitution equivalence for `kktPrecond L A P`. -/
theorem kktPrecond_mulVec_vec3_iff [Fintype UIdx] [DecidableEq UIdx]
    [Fintype SIdx] [DecidableEq SIdx]
    {L : Matrix SIdx SIdx ℂ} {A : Matrix UIdx UIdx ℂ} {P : Matrix UIdx SIdx ℂ}
    (hA : IsUnit A) (hL : IsUnit L)
    (δu : UIdx → ℂ) (δs : SIdx → ℂ) (lam : UIdx → ℂ)
    (y₁ : UIdx → ℂ) (y₂ : SIdx → ℂ) (y₃ : UIdx → ℂ) :
    kktPrecond L A P *ᵥ Matrix.vec3 δu δs lam = Matrix.vec3 y₁ y₂ y₃ ↔
      lam = (Aᴴ)⁻¹ *ᵥ y₁ ∧
        δs = L⁻¹ *ᵥ (y₂ + Pᴴ *ᵥ ((Aᴴ)⁻¹ *ᵥ y₁)) ∧
        δu = A⁻¹ *ᵥ (y₃ + P *ᵥ (L⁻¹ *ᵥ (y₂ + Pᴴ *ᵥ ((Aᴴ)⁻¹ *ᵥ y₁)))) := by
  have hAh : IsUnit Aᴴ := isUnit_conjTranspose_of_isUnit hA
  rw [kktPrecond_mulVec_vec3, Matrix.vec3_ext_iff]
  refine ⟨fun ⟨h1, h2, h3⟩ ↦ ?_, fun ⟨hlam, hδs, hδu⟩ ↦ ?_⟩
  · have hlam : lam = (Aᴴ)⁻¹ *ᵥ y₁ := (mulVec_eq_iff_eq_inv_mulVec hAh).mp h1
    have h2' : L *ᵥ δs = y₂ + Pᴴ *ᵥ ((Aᴴ)⁻¹ *ᵥ y₁) := by
      rw [← hlam]; exact sub_eq_iff_eq_add.mp h2
    have hδs : δs = L⁻¹ *ᵥ (y₂ + Pᴴ *ᵥ ((Aᴴ)⁻¹ *ᵥ y₁)) :=
      (mulVec_eq_iff_eq_inv_mulVec hL).mp h2'
    have h3' : A *ᵥ δu = y₃ + P *ᵥ (L⁻¹ *ᵥ (y₂ + Pᴴ *ᵥ ((Aᴴ)⁻¹ *ᵥ y₁))) := by
      rw [← hδs]; exact sub_eq_iff_eq_add.mp h3
    exact ⟨hlam, hδs, (mulVec_eq_iff_eq_inv_mulVec hA).mp h3'⟩
  · refine ⟨(mulVec_eq_iff_eq_inv_mulVec hAh).mpr hlam, ?_, ?_⟩
    · have h2' := (mulVec_eq_iff_eq_inv_mulVec hL).mpr hδs
      rw [hlam]; exact sub_eq_iff_eq_add.mpr h2'
    · have h3' := (mulVec_eq_iff_eq_inv_mulVec hA).mpr hδu
      rw [hδs]; exact sub_eq_iff_eq_add.mpr h3'

/-- Explicit three-solve inverse action `(kktPrecond L A P)⁻¹ *ᵥ Matrix.vec3 y₁ y₂ y₃`. -/
theorem kktPrecond_inv_mulVec_vec3 [Fintype UIdx] [DecidableEq UIdx]
    [Fintype SIdx] [DecidableEq SIdx]
    {L : Matrix SIdx SIdx ℂ} {A : Matrix UIdx UIdx ℂ} (P : Matrix UIdx SIdx ℂ)
    (hA : IsUnit A) (hL : IsUnit L)
    (y₁ : UIdx → ℂ) (y₂ : SIdx → ℂ) (y₃ : UIdx → ℂ) :
    (kktPrecond L A P)⁻¹ *ᵥ Matrix.vec3 y₁ y₂ y₃ =
      Matrix.vec3
        (A⁻¹ *ᵥ (y₃ + P *ᵥ (L⁻¹ *ᵥ (y₂ + Pᴴ *ᵥ ((Aᴴ)⁻¹ *ᵥ y₁)))))
        (L⁻¹ *ᵥ (y₂ + Pᴴ *ᵥ ((Aᴴ)⁻¹ *ᵥ y₁)))
        ((Aᴴ)⁻¹ *ᵥ y₁) := by
  have hP : IsUnit (kktPrecond L A P) := (isUnit_kktPrecond_iff hA).mpr hL
  symm; refine (mulVec_eq_iff_eq_inv_mulVec hP).mp ?_
  exact (kktPrecond_mulVec_vec3_iff hA hL _ _ _ _ _ _).mpr ⟨rfl, rfl, rfl⟩

/-- Parallel source decoupling of all three back-substitution stages for the preconditioner solve
across `KIdx` independent sources. -/
theorem kktPrecond_multiSource_solve_decouples {KIdx SIdx : Type*} [Fintype KIdx] [DecidableEq KIdx]
    [Fintype SIdx] [DecidableEq SIdx]
    {U : KIdx → Type*} [∀ k, Fintype (U k)] [∀ k, DecidableEq (U k)]
    {L : Matrix SIdx SIdx ℂ} {A_k : ∀ k, Matrix (U k) (U k) ℂ}
    (P_k : ∀ k, Matrix (U k) SIdx ℂ)
    (hA : ∀ k, IsUnit (A_k k)) (hL : IsUnit L)
    (δu : (Σ k, U k) → ℂ) (δs : SIdx → ℂ) (lam : (Σ k, U k) → ℂ)
    (y₁ : (Σ k, U k) → ℂ) (y₂ : SIdx → ℂ) (y₃ : (Σ k, U k) → ℂ)
    (hsolve :
      kktPrecond L (Matrix.blockDiagonal' A_k) (Matrix.of fun ku s ↦ P_k ku.1 ku.2 s) *ᵥ
        Matrix.vec3 δu δs lam = Matrix.vec3 y₁ y₂ y₃) :
    (∀ k : KIdx, (fun j ↦ lam ⟨k, j⟩) = ((A_k k)ᴴ)⁻¹ *ᵥ (fun j ↦ y₁ ⟨k, j⟩)) ∧
      (δs = L⁻¹ *ᵥ (y₂ + ∑ k : KIdx, (P_k k)ᴴ *ᵥ (((A_k k)ᴴ)⁻¹ *ᵥ (fun j ↦ y₁ ⟨k, j⟩)))) ∧
      (∀ k : KIdx,
        (fun j ↦ δu ⟨k, j⟩) = (A_k k)⁻¹ *ᵥ ((fun j ↦ y₃ ⟨k, j⟩) + (P_k k) *ᵥ δs)) := by
  rw [kktPrecond_mulVec_vec3, Matrix.vec3_ext_iff] at hsolve
  obtain ⟨h1, h2, h3⟩ := hsolve
  have hlam : ∀ k : KIdx, (fun j ↦ lam ⟨k, j⟩) = ((A_k k)ᴴ)⁻¹ *ᵥ (fun j ↦ y₁ ⟨k, j⟩) := by
    intro k
    refine (mulVec_eq_iff_eq_inv_mulVec (isUnit_conjTranspose_of_isUnit (hA k))).mp ?_
    ext j; have hj := congrFun h1 ⟨k, j⟩
    rwa [Matrix.blockDiagonal'_conjTranspose, blockDiagonal'_mulVec_apply] at hj
  have hδs :
      δs = L⁻¹ *ᵥ (y₂ + ∑ k : KIdx, (P_k k)ᴴ *ᵥ (((A_k k)ᴴ)⁻¹ *ᵥ (fun j ↦ y₁ ⟨k, j⟩))) := by
    refine (mulVec_eq_iff_eq_inv_mulVec hL).mp ?_
    have hPsum : ((Matrix.of fun (ku : Σ k, U k) (s : SIdx) ↦ P_k ku.1 ku.2 s)ᴴ *ᵥ lam) =
        ∑ k : KIdx, (P_k k)ᴴ *ᵥ (fun j ↦ lam ⟨k, j⟩) := by
      ext s; simp only [mulVec, dotProduct, conjTranspose_apply, Matrix.of_apply, Finset.sum_apply,
        Fintype.sum_sigma]
    rw [hPsum] at h2
    have h2' := sub_eq_iff_eq_add.mp h2
    simpa only [hlam] using h2'
  refine ⟨hlam, hδs, fun k ↦ ?_⟩
  refine (mulVec_eq_iff_eq_inv_mulVec (hA k)).mp ?_
  ext j; have hj := congrFun h3 ⟨k, j⟩
  simp only [Pi.sub_apply, Pi.add_apply, blockDiagonal'_mulVec_apply] at hj ⊢
  have hProw : ((Matrix.of fun (ku : Σ k', U k') (s : SIdx) ↦ P_k ku.1 ku.2 s) *ᵥ δs) ⟨k, j⟩ =
      ((P_k k) *ᵥ δs) j := by simp only [mulVec, dotProduct, Matrix.of_apply]
  rw [hProw] at hj; exact sub_eq_iff_eq_add.mp hj

/-- Exact block formula for the preconditioned KKT operator $\mathcal{P}^{-1} \mathcal{M}$. -/
theorem kktPrecond_inv_mul_kktMatrix [Fintype UIdx] [DecidableEq UIdx]
    [Fintype SIdx] [DecidableEq SIdx]
    (F : Matrix UIdx UIdx ℂ) {L : Matrix SIdx SIdx ℂ}
    {A : Matrix UIdx UIdx ℂ} (P : Matrix UIdx SIdx ℂ) (hA : IsUnit A) (hL : IsUnit L) :
    (kktPrecond L A P)⁻¹ * kktMatrix F L A P =
      Matrix.fromBlocks3
        (1 + A⁻¹ * P * L⁻¹ * Pᴴ * (Aᴴ)⁻¹ * F) 0 0
        (L⁻¹ * Pᴴ * (Aᴴ)⁻¹ * F) (1 : Matrix SIdx SIdx ℂ) 0
        ((Aᴴ)⁻¹ * F) 0 (1 : Matrix UIdx UIdx ℂ) := by
  have hP : IsUnit (kktPrecond L A P) := (isUnit_kktPrecond_iff hA).mpr hL
  have hAh : IsUnit Aᴴ := isUnit_conjTranspose_of_isUnit hA
  set B := Matrix.fromBlocks3 (1 + A⁻¹ * P * L⁻¹ * Pᴴ * (Aᴴ)⁻¹ * F) 0 0
    (L⁻¹ * Pᴴ * (Aᴴ)⁻¹ * F) (1 : Matrix SIdx SIdx ℂ) 0 ((Aᴴ)⁻¹ * F) 0 (1 : Matrix UIdx UIdx ℂ)
  have hPB : kktPrecond L A P * B = kktMatrix F L A P := by
    rw [kktPrecond_def, kktMatrix_def, kktMatrix_def]; dsimp only [B]
    rw [Matrix.fromBlocks3_mul]
    simp only [Matrix.zero_mul, Matrix.mul_zero, Matrix.mul_one, add_zero, zero_add]
    congr 1
    · rw [← Matrix.mul_assoc, mul_inv_of_isUnit hAh, Matrix.one_mul]
    · calc L * (L⁻¹ * Pᴴ * (Aᴴ)⁻¹ * F) + -Pᴴ * ((Aᴴ)⁻¹ * F)
          = ((L * L⁻¹) * Pᴴ * (Aᴴ)⁻¹ * F) - Pᴴ * ((Aᴴ)⁻¹ * F) := by
            simp only [Matrix.mul_assoc, Matrix.neg_mul, sub_eq_add_neg]
        _ = 0 := by
          rw [mul_inv_of_isUnit hL, Matrix.one_mul]; simp only [Matrix.mul_assoc, sub_self]
    · calc A * (1 + A⁻¹ * P * L⁻¹ * Pᴴ * (Aᴴ)⁻¹ * F) + -P * (L⁻¹ * Pᴴ * (Aᴴ)⁻¹ * F)
          = A + ((A * A⁻¹) * P * L⁻¹ * Pᴴ * (Aᴴ)⁻¹ * F - P * (L⁻¹ * Pᴴ * (Aᴴ)⁻¹ * F)) := by
            rw [Matrix.mul_add, Matrix.mul_one, Matrix.neg_mul]
            simp only [Matrix.mul_assoc, sub_eq_add_neg, add_assoc]
        _ = A := by
          rw [mul_inv_of_isUnit hA, Matrix.one_mul]
          simp only [Matrix.mul_assoc, sub_self, add_zero]
  calc (kktPrecond L A P)⁻¹ * kktMatrix F L A P
      = (kktPrecond L A P)⁻¹ * (kktPrecond L A P * B) := by rw [hPB]
    _ = ((kktPrecond L A P)⁻¹ * kktPrecond L A P) * B := by rw [Matrix.mul_assoc]
    _ = B := by rw [inv_mul_of_isUnit hP, Matrix.one_mul]

/-- Whenever `A` and `L` are invertible and $F \neq 0$, $\mathcal{P}^{-1}\mathcal{M}$ is
non-Hermitian. -/
theorem not_isHermitian_kktPrecond_inv_mul_kktMatrix [Fintype UIdx] [DecidableEq UIdx]
    [Fintype SIdx] [DecidableEq SIdx]
    {F : Matrix UIdx UIdx ℂ} {L : Matrix SIdx SIdx ℂ}
    {A : Matrix UIdx UIdx ℂ} (P : Matrix UIdx SIdx ℂ)
    (hA : IsUnit A) (hL : IsUnit L) (hF : F ≠ 0) :
    ¬ ((kktPrecond L A P)⁻¹ * kktMatrix F L A P).IsHermitian := by
  intro hherm; have hAh : IsUnit Aᴴ := isUnit_conjTranspose_of_isUnit hA
  have hblock := congrArg (fun M ↦ M.submatrix (fun i : UIdx ↦ Sum.inl (Sum.inl i))
    (fun j : UIdx ↦ Sum.inr j)) hherm.eq
  rw [kktPrecond_inv_mul_kktMatrix F P hA hL] at hblock
  have h31 : ((Aᴴ)⁻¹ * F)ᴴ = 0 := by
    ext i j; simpa [conjTranspose_apply] using congrFun (congrFun hblock i) j
  have h31' : (Aᴴ)⁻¹ * F = 0 := by
    rw [← conjTranspose_conjTranspose ((Aᴴ)⁻¹ * F), h31, conjTranspose_zero]
  exact hF <| by
    calc F = (Aᴴ * (Aᴴ)⁻¹) * F := by rw [mul_inv_of_isUnit hAh, Matrix.one_mul]
      _ = Aᴴ * ((Aᴴ)⁻¹ * F) := by rw [Matrix.mul_assoc]
      _ = 0 := by rw [h31', Matrix.mul_zero]

/-- Whenever `A` and `L` are invertible and $F \neq 0$, $\mathcal{P}^{-1}\mathcal{M}$ is also
non-symmetric under matrix transpose. -/
theorem not_isSymm_kktPrecond_inv_mul_kktMatrix [Fintype UIdx] [DecidableEq UIdx]
    [Fintype SIdx] [DecidableEq SIdx]
    {F : Matrix UIdx UIdx ℂ} {L : Matrix SIdx SIdx ℂ}
    {A : Matrix UIdx UIdx ℂ} (P : Matrix UIdx SIdx ℂ)
    (hA : IsUnit A) (hL : IsUnit L) (hF : F ≠ 0) :
    ¬ ((kktPrecond L A P)⁻¹ * kktMatrix F L A P).IsSymm := by
  intro hsymm; have hAh : IsUnit Aᴴ := isUnit_conjTranspose_of_isUnit hA
  have hblock := congrArg (fun M ↦ M.submatrix (fun i : UIdx ↦ Sum.inl (Sum.inl i))
    (fun j : UIdx ↦ Sum.inr j)) hsymm.eq
  rw [kktPrecond_inv_mul_kktMatrix F P hA hL] at hblock
  have h31 : ((Aᴴ)⁻¹ * F)ᵀ = 0 := by
    ext i j; simpa [transpose_apply] using congrFun (congrFun hblock i) j
  have h31' : (Aᴴ)⁻¹ * F = 0 := by
    rw [← transpose_transpose ((Aᴴ)⁻¹ * F), h31, transpose_zero]
  exact hF <| by
    calc F = (Aᴴ * (Aᴴ)⁻¹) * F := by rw [mul_inv_of_isUnit hAh, Matrix.one_mul]
      _ = Aᴴ * ((Aᴴ)⁻¹ * F) := by rw [Matrix.mul_assoc]
      _ = 0 := by rw [h31', Matrix.mul_zero]

/-- Every complex eigenvalue $\mu \neq 1$ of $\mathcal{P}^{-1}\mathcal{M}$ is an eigenvalue of
the preconditioned reduced Hessian $L^{-1} H = L^{-1} (P^* (A^*)^{-1} F A^{-1} P + L)$ (and
conversely). -/
theorem eigenvalue_kktPrecond_inv_mul_kktMatrix_iff [Fintype UIdx] [DecidableEq UIdx]
    [Fintype SIdx] [DecidableEq SIdx]
    {F : Matrix UIdx UIdx ℂ} {L : Matrix SIdx SIdx ℂ}
    {A : Matrix UIdx UIdx ℂ} {P : Matrix UIdx SIdx ℂ}
    (hA : IsUnit A) (hL : IsUnit L) {μ : ℂ} (hμ : μ ≠ 1) :
    (∃ ξ : (UIdx ⊕ SIdx) ⊕ UIdx → ℂ,
        ξ ≠ 0 ∧ ((kktPrecond L A P)⁻¹ * kktMatrix F L A P) *ᵥ ξ = μ • ξ) ↔
      (∃ v : SIdx → ℂ,
        v ≠ 0 ∧ (L⁻¹ * (Pᴴ * (Aᴴ)⁻¹ * F * A⁻¹ * P + L)) *ᵥ v = μ • v) := by
  have hμ1 : μ - 1 ≠ 0 := sub_ne_zero.mpr hμ
  rw [kktPrecond_inv_mul_kktMatrix F P hA hL]
  set M₁ : Matrix UIdx SIdx ℂ := A⁻¹ * P
  set M₂ : Matrix SIdx UIdx ℂ := L⁻¹ * Pᴴ * (Aᴴ)⁻¹ * F
  have h11 : 1 + A⁻¹ * P * L⁻¹ * Pᴴ * (Aᴴ)⁻¹ * F = 1 + M₁ * M₂ := by
    dsimp only [M₁, M₂]; simp only [Matrix.mul_assoc]
  have hLH : L⁻¹ * (Pᴴ * (Aᴴ)⁻¹ * F * A⁻¹ * P + L) = M₂ * M₁ + 1 := by
    dsimp only [M₁, M₂]; rw [Matrix.mul_add, inv_mul_of_isUnit hL]; simp only [Matrix.mul_assoc]
  rw [h11, hLH]
  refine ⟨fun ⟨ξ, hξ, heig⟩ ↦ ?_, fun ⟨v, hv, heig⟩ ↦ ?_⟩
  · let x : UIdx → ℂ := fun i ↦ ξ (Sum.inl (Sum.inl i))
    let y : SIdx → ℂ := fun j ↦ ξ (Sum.inl (Sum.inr j))
    let z : UIdx → ℂ := fun i ↦ ξ (Sum.inr i)
    have hξvec : Matrix.vec3 x y z = ξ := Matrix.vec3_surjective ξ
    rw [← hξvec, Matrix.fromBlocks3_mulVec_vec3, Matrix.vec3_smul, Matrix.vec3_ext_iff] at heig
    simp only [zero_mulVec, add_zero, one_mulVec] at heig
    obtain ⟨he1, he2, he3⟩ := heig
    let v : SIdx → ℂ := M₂ *ᵥ x
    have hv : v ≠ 0 := by
      intro hv0
      have hx1 : x = μ • x := by
        have h1' := he1; rw [add_mulVec, one_mulVec, ← mulVec_mulVec] at h1'
        change x + M₁ *ᵥ v = μ • x at h1'; rwa [hv0, mulVec_zero, add_zero] at h1'
      have hx0 : x = 0 := by
        have h1μ : (1 - μ) • x = 0 := by rw [sub_smul, one_smul]; exact sub_eq_zero.mpr hx1
        rcases smul_eq_zero.mp h1μ with hc | hx0
        · exact absurd hc (sub_ne_zero.mpr hμ.symm)
        · exact hx0
      have hy0 : y = 0 := by
        have hy' : (μ - 1) • y = 0 := by
          rw [sub_smul, one_smul, ← he2]; change v + y - y = 0; rw [hv0, zero_add, sub_self]
        rcases smul_eq_zero.mp hy' with hc | hy0
        · exact absurd hc hμ1
        · exact hy0
      have hz0 : z = 0 := by
        have hz' : (μ - 1) • z = 0 := by
          rw [sub_smul, one_smul, ← he3, hx0, mulVec_zero, zero_add, sub_self]
        rcases smul_eq_zero.mp hz' with hc | hz0
        · exact absurd hc hμ1
        · exact hz0
      apply hξ; rw [← hξvec, hx0, hy0, hz0, Matrix.vec3_zero]
    refine ⟨v, hv, ?_⟩
    dsimp only [v]
    generalize hM₁ : M₁ = N₁ at he1 ⊢
    generalize hM₂ : M₂ = N₂ at he1 ⊢
    calc (N₂ * N₁ + 1) *ᵥ (N₂ *ᵥ x) = N₂ *ᵥ (N₁ *ᵥ (N₂ *ᵥ x)) + N₂ *ᵥ x := by
          rw [add_mulVec, one_mulVec, ← mulVec_mulVec]
      _ = N₂ *ᵥ (N₁ *ᵥ (N₂ *ᵥ x) + x) := (mulVec_add _ _ _).symm
      _ = N₂ *ᵥ ((1 + N₁ * N₂) *ᵥ x) := by rw [add_comm, add_mulVec, one_mulVec, ← mulVec_mulVec]
      _ = N₂ *ᵥ (μ • x) := by rw [he1]
      _ = μ • (N₂ *ᵥ x) := mulVec_smul _ _ _
  · let x : UIdx → ℂ := M₁ *ᵥ v
    let z : UIdx → ℂ := (μ - 1)⁻¹ • (((Aᴴ)⁻¹ * F) *ᵥ x)
    refine ⟨Matrix.vec3 x v z, ?_, ?_⟩
    · intro h0; exact hv (Matrix.vec3_eq_zero_iff.mp h0).2.1
    · rw [Matrix.fromBlocks3_mulVec_vec3, Matrix.vec3_smul, Matrix.vec3_ext_iff]
      simp only [zero_mulVec, add_zero, one_mulVec]
      have hLv : M₂ *ᵥ x = (μ - 1) • v := by
        dsimp only [x]; rw [add_mulVec, one_mulVec] at heig
        rw [mulVec_mulVec, sub_smul, one_smul, ← heig, add_sub_cancel_right]
      have hsc : (1 + (μ - 1)⁻¹) = μ * (μ - 1)⁻¹ := by
        calc 1 + (μ - 1)⁻¹ = (μ - 1) * (μ - 1)⁻¹ + (μ - 1)⁻¹ := by rw [mul_inv_cancel₀ hμ1]
          _ = ((μ - 1) + 1) * (μ - 1)⁻¹ := by nth_rw 2 [← one_mul (μ - 1)⁻¹]; rw [← add_mul]
          _ = μ * (μ - 1)⁻¹ := by rw [sub_add_cancel]
      refine ⟨?_, ?_, ?_⟩
      · calc (1 + M₁ * M₂) *ᵥ x = x + M₁ *ᵥ (M₂ *ᵥ x) := by
              rw [add_mulVec, one_mulVec, ← mulVec_mulVec]
          _ = M₁ *ᵥ v + M₁ *ᵥ ((μ - 1) • v) := by rw [hLv]
          _ = M₁ *ᵥ (v + (μ - 1) • v) := (mulVec_add _ _ _).symm
          _ = M₁ *ᵥ (μ • v) := by rw [sub_smul, one_smul, add_sub_cancel]
          _ = μ • x := mulVec_smul _ _ _
      · rw [hLv, sub_smul, one_smul, sub_add_cancel]
      · dsimp only [z]
        calc ((Aᴴ)⁻¹ * F) *ᵥ x + (μ - 1)⁻¹ • (((Aᴴ)⁻¹ * F) *ᵥ x)
            = (1 + (μ - 1)⁻¹) • (((Aᴴ)⁻¹ * F) *ᵥ x) := by rw [add_smul, one_smul]
          _ = (μ * (μ - 1)⁻¹) • (((Aᴴ)⁻¹ * F) *ᵥ x) := by rw [hsc]
          _ = μ • ((μ - 1)⁻¹ • (((Aᴴ)⁻¹ * F) *ᵥ x)) := mul_smul _ _ _

/-- Exact finite termination of left-preconditioned GMRES for any invertible preconditioner `Pmat`
and invertible system matrix `M`: after at least `Fintype.card I` steps, the iterate solves the
unpreconditioned linear system `M x = b` exactly. -/
theorem gmresIterate_leftPreconditioned_eq_exact {I : Type*} [Fintype I] [DecidableEq I]
    {Pmat M : Matrix I I ℂ} (hP : IsUnit Pmat) (hM : IsUnit M)
    (b x₀ : EuclideanSpace ℂ I) {k : ℕ} (hk : Fintype.card I ≤ k) :
    let T := Pmat⁻¹ * M
    let b_pre := Pmat⁻¹.toEuclideanLin b
    b - M.toEuclideanLin (T.gmresIterate b_pre x₀ k) = 0 ∧
      T.gmresIterate b_pre x₀ k = M⁻¹.toEuclideanLin b := by
  intro T b_pre
  have hT : IsUnit T := (isUnit_inv_of_isUnit hP).mul hM
  have hres_pre : b_pre - T.toEuclideanLin (T.gmresIterate b_pre x₀ k) = 0 :=
    Matrix.sub_toEuclideanLin_gmresIterate_eq_zero_of_card_le hT b_pre x₀ hk
  have hTeq : T.toEuclideanLin (T.gmresIterate b_pre x₀ k) = b_pre :=
    (sub_eq_zero.mp hres_pre).symm
  have hMeq : M.toEuclideanLin (T.gmresIterate b_pre x₀ k) = b :=
    (Matrix.leftPrecond_toEuclideanLin_eq_iff hP b (T.gmresIterate b_pre x₀ k)).mp hTeq
  refine ⟨sub_eq_zero.mpr hMeq.symm, ?_⟩
  apply WithLp.ofLp_injective 2
  have hMmul : M *ᵥ (T.gmresIterate b_pre x₀ k).ofLp = b.ofLp := congrArg WithLp.ofLp hMeq
  exact (mulVec_eq_iff_eq_inv_mulVec hM).mp hMmul

/-- Exact finite termination of `FSGN-GMRes` with the exact block preconditioner
`kktPrecond L A P`. -/
theorem gmresIterate_kktPrecond_eq_exact [Fintype UIdx] [DecidableEq UIdx]
    [Fintype SIdx] [DecidableEq SIdx]
    (F : Matrix UIdx UIdx ℂ) {L : Matrix SIdx SIdx ℂ}
    {A : Matrix UIdx UIdx ℂ} (P : Matrix UIdx SIdx ℂ)
    (hA : IsUnit A) (hL : IsUnit L) (hH : IsUnit (Pᴴ * (Aᴴ)⁻¹ * F * A⁻¹ * P + L))
    (b x₀ : EuclideanSpace ℂ ((UIdx ⊕ SIdx) ⊕ UIdx)) {k : ℕ}
    (hk : Fintype.card ((UIdx ⊕ SIdx) ⊕ UIdx) ≤ k) :
    let Pmat := kktPrecond L A P
    let M := kktMatrix F L A P
    let T := Pmat⁻¹ * M
    let b_pre := Pmat⁻¹.toEuclideanLin b
    b - M.toEuclideanLin (T.gmresIterate b_pre x₀ k) = 0 ∧
      T.gmresIterate b_pre x₀ k = M⁻¹.toEuclideanLin b :=
  gmresIterate_leftPreconditioned_eq_exact
    ((isUnit_kktPrecond_iff hA).mpr hL) ((isUnit_kktMatrix_iff_schur hA).mpr hH) b x₀ hk

end ExactPreconditioner

/-! ### 4. Inexact Preconditioner $\tilde{\mathcal{P}}$ and No-Fill ILU Factorization -/

section InexactPreconditioner

variable {UIdx SIdx : Type*}

/-- Inexact KKT block preconditioner $\tilde{\mathcal{P}}$ from `\eqref{eq:precond_approx}`. -/
def approxKktPrecond (L : Matrix SIdx SIdx ℂ)
    (Atilde : Matrix UIdx UIdx ℂ) (P : Matrix UIdx SIdx ℂ) :
    Matrix ((UIdx ⊕ SIdx) ⊕ UIdx) ((UIdx ⊕ SIdx) ⊕ UIdx) ℂ :=
  kktMatrix 0 L Atilde P

theorem approxKktPrecond_def (L : Matrix SIdx SIdx ℂ)
    (Atilde : Matrix UIdx UIdx ℂ) (P : Matrix UIdx SIdx ℂ) :
    approxKktPrecond L Atilde P = kktMatrix 0 L Atilde P := by rfl

theorem approxKktPrecond_eq_kktPrecond (L : Matrix SIdx SIdx ℂ)
    (A : Matrix UIdx UIdx ℂ) (P : Matrix UIdx SIdx ℂ) :
    approxKktPrecond L A P = kktPrecond L A P := by rfl

theorem isUnit_approxKktPrecond_iff [Fintype UIdx] [DecidableEq UIdx]
    [Fintype SIdx] [DecidableEq SIdx]
    {L : Matrix SIdx SIdx ℂ} {Atilde : Matrix UIdx UIdx ℂ} {P : Matrix UIdx SIdx ℂ}
    (hAtilde : IsUnit Atilde) :
    IsUnit (approxKktPrecond L Atilde P) ↔ IsUnit L :=
  isUnit_kktPrecond_iff hAtilde

theorem approxKktPrecond_mulVec_vec3_iff [Fintype UIdx] [DecidableEq UIdx]
    [Fintype SIdx] [DecidableEq SIdx]
    {L : Matrix SIdx SIdx ℂ} {Atilde : Matrix UIdx UIdx ℂ} {P : Matrix UIdx SIdx ℂ}
    (hAtilde : IsUnit Atilde) (hL : IsUnit L)
    (δu : UIdx → ℂ) (δs : SIdx → ℂ) (lam : UIdx → ℂ)
    (y₁ : UIdx → ℂ) (y₂ : SIdx → ℂ) (y₃ : UIdx → ℂ) :
    approxKktPrecond L Atilde P *ᵥ Matrix.vec3 δu δs lam = Matrix.vec3 y₁ y₂ y₃ ↔
      lam = (Atildeᴴ)⁻¹ *ᵥ y₁ ∧
        δs = L⁻¹ *ᵥ (y₂ + Pᴴ *ᵥ ((Atildeᴴ)⁻¹ *ᵥ y₁)) ∧
        δu = Atilde⁻¹ *ᵥ (y₃ + P *ᵥ (L⁻¹ *ᵥ (y₂ + Pᴴ *ᵥ ((Atildeᴴ)⁻¹ *ᵥ y₁)))) :=
  kktPrecond_mulVec_vec3_iff hAtilde hL δu δs lam y₁ y₂ y₃

theorem approxKktPrecond_inv_mulVec_vec3 [Fintype UIdx] [DecidableEq UIdx]
    [Fintype SIdx] [DecidableEq SIdx]
    {L : Matrix SIdx SIdx ℂ} {Atilde : Matrix UIdx UIdx ℂ} (P : Matrix UIdx SIdx ℂ)
    (hAtilde : IsUnit Atilde) (hL : IsUnit L)
    (y₁ : UIdx → ℂ) (y₂ : SIdx → ℂ) (y₃ : UIdx → ℂ) :
    (approxKktPrecond L Atilde P)⁻¹ *ᵥ Matrix.vec3 y₁ y₂ y₃ =
      Matrix.vec3
        (Atilde⁻¹ *ᵥ (y₃ + P *ᵥ (L⁻¹ *ᵥ (y₂ + Pᴴ *ᵥ ((Atildeᴴ)⁻¹ *ᵥ y₁)))))
        (L⁻¹ *ᵥ (y₂ + Pᴴ *ᵥ ((Atildeᴴ)⁻¹ *ᵥ y₁)))
        ((Atildeᴴ)⁻¹ *ᵥ y₁) :=
  kktPrecond_inv_mulVec_vec3 P hAtilde hL y₁ y₂ y₃

/-- Exact finite termination of `FSGN-GMRes` with the inexact block preconditioner
`approxKktPrecond L Atilde P`. -/
theorem gmresIterate_approxKktPrecond_eq_exact [Fintype UIdx] [DecidableEq UIdx]
    [Fintype SIdx] [DecidableEq SIdx]
    (F : Matrix UIdx UIdx ℂ) {L : Matrix SIdx SIdx ℂ}
    {A Atilde : Matrix UIdx UIdx ℂ} (P : Matrix UIdx SIdx ℂ)
    (hA : IsUnit A) (hAtilde : IsUnit Atilde) (hL : IsUnit L)
    (hH : IsUnit (Pᴴ * (Aᴴ)⁻¹ * F * A⁻¹ * P + L))
    (b x₀ : EuclideanSpace ℂ ((UIdx ⊕ SIdx) ⊕ UIdx)) {k : ℕ}
    (hk : Fintype.card ((UIdx ⊕ SIdx) ⊕ UIdx) ≤ k) :
    let Pmat := approxKktPrecond L Atilde P
    let M := kktMatrix F L A P
    let T := Pmat⁻¹ * M
    let b_pre := Pmat⁻¹.toEuclideanLin b
    b - M.toEuclideanLin (T.gmresIterate b_pre x₀ k) = 0 ∧
      T.gmresIterate b_pre x₀ k = M⁻¹.toEuclideanLin b :=
  gmresIterate_leftPreconditioned_eq_exact
    ((isUnit_approxKktPrecond_iff hAtilde).mpr hL) ((isUnit_kktMatrix_iff_schur hA).mpr hH) b x₀ hk

/-- Nonsingularity of `Ltilde`, `Utilde`, and `Ltilde * Utilde` under canonical
`Matrix.IsNoFillILU` and nonzero diagonal pivots of `Utilde`. -/
theorem isUnit_of_isNoFillILU [LinearOrder UIdx] [Fintype UIdx] [DecidableEq UIdx]
    {A Ltilde Utilde : Matrix UIdx UIdx ℂ}
    (hilu : A.IsNoFillILU Ltilde Utilde) (hdiag : ∀ i : UIdx, Utilde i i ≠ 0) :
    IsUnit Ltilde ∧ IsUnit Utilde ∧ IsUnit (Ltilde * Utilde) := by
  obtain ⟨hLlow, hUup, hLdiag, _, _, _⟩ := Matrix.isNoFillILU_iff.mp hilu
  have hLdet : Ltilde.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular Ltilde hLlow]
    exact Finset.prod_eq_one fun i _ ↦ hLdiag i
  have hUdet : Utilde.det ≠ 0 := by
    rw [Matrix.det_of_isUpperTriangular hUup]
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ hdiag i
  have hLu : IsUnit Ltilde := Ltilde.isUnit_iff_isUnit_det.mpr (hLdet ▸ isUnit_one)
  have hUu : IsUnit Utilde := Utilde.isUnit_iff_isUnit_det.mpr (Ne.isUnit hUdet)
  have hLU : IsUnit (Ltilde * Utilde) := by
    convert hilu.isUnit_mul_iff.mpr fun i ↦ Ne.isUnit (hdiag i)
  exact ⟨hLu, hUu, hLU⟩

/-- Nonsingularity of the inexact KKT preconditioner built from an `ILU(0)` approximation
`Ltilde * Utilde` with nonzero pivots and invertible regularization block `L`. -/
theorem isUnit_approxKktPrecond_of_isNoFillILU [LinearOrder UIdx] [Fintype UIdx]
    [DecidableEq UIdx] [Fintype SIdx] [DecidableEq SIdx]
    {A Ltilde Utilde : Matrix UIdx UIdx ℂ} {L : Matrix SIdx SIdx ℂ}
    (P : Matrix UIdx SIdx ℂ)
    (hilu : A.IsNoFillILU Ltilde Utilde) (hdiag : ∀ i : UIdx, Utilde i i ≠ 0)
    (hL : IsUnit L) :
    IsUnit (approxKktPrecond L (Ltilde * Utilde) P) :=
  (isUnit_approxKktPrecond_iff (isUnit_of_isNoFillILU hilu hdiag).2.2).mpr hL

/-- Non-vacuity witness on `Fin 2` with complex non-Hermitian `A` and canonical
`Matrix.IsNoFillILU`. -/
theorem exists_isNoFillILU_fin_two :
    ∃ (A Ltilde Utilde : Matrix (Fin 2) (Fin 2) ℂ),
      IsUnit A ∧ A.IsNoFillILU Ltilde Utilde ∧ IsUnit (Ltilde * Utilde) ∧
        IsUnit (approxKktPrecond (regMatrix (Fin 2) 1) (Ltilde * Utilde) 1) := by
  let Ltilde : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; (1 / 2 : ℂ), 1]
  let Utilde : Matrix (Fin 2) (Fin 2) ℂ := !![2, Complex.I; 0, 2 - Complex.I / 2]
  let A : Matrix (Fin 2) (Fin 2) ℂ := Ltilde * Utilde
  have hAne : ∀ i j : Fin 2, A i j ≠ 0 := by
    intro i j h0
    have h0' : (Ltilde * Utilde) i j = 0 := h0
    fin_cases i <;> fin_cases j <;>
      simp only [Ltilde, Utilde, Matrix.mul_apply, Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one] at h0'
    · have hre := congrArg Complex.re h0'; norm_num at hre
    · have him := congrArg Complex.im h0'; norm_num at him
    · have hre := congrArg Complex.re h0'; norm_num at hre
    · have hre := congrArg Complex.re h0'; norm_num at hre
  have hilu : A.IsNoFillILU Ltilde Utilde := by
    refine Matrix.isNoFillILU_iff.mpr ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i j hij; change i < j at hij
      fin_cases i <;> fin_cases j <;> simp [Ltilde] at hij ⊢
    · intro i j hij; change j < i at hij
      fin_cases i <;> fin_cases j <;> simp [Utilde] at hij ⊢
    · intro i; fin_cases i <;> simp [Ltilde]
    · intro i j _ h0; exact absurd h0 (hAne i j)
    · intro i j _ h0; exact absurd h0 (hAne i j)
    · intro i j _; rfl
  have hdiag : ∀ i : Fin 2, Utilde i i ≠ 0 := by
    intro i; fin_cases i
    · norm_num [Utilde]
    · intro h0; have hre := congrArg Complex.re h0; norm_num [Utilde] at hre
  have hunit : IsUnit (Ltilde * Utilde) := (isUnit_of_isNoFillILU hilu hdiag).2.2
  exact ⟨A, Ltilde, Utilde, hunit, hilu, hunit,
    isUnit_approxKktPrecond_of_isNoFillILU 1 hilu hdiag (isUnit_regMatrix one_ne_zero)⟩

/-- Sparse tridiagonal `Fin 3` witness exercising the zero-fill-in clause at `(0, 2)` and
`(2, 0)`. -/
theorem exists_isNoFillILU_tridiagonal_fin_three :
    ∃ (A Ltilde Utilde : Matrix (Fin 3) (Fin 3) ℂ),
      A 0 2 = 0 ∧ A 2 0 = 0 ∧ IsUnit A ∧ A.IsNoFillILU Ltilde Utilde ∧
        IsUnit (Ltilde * Utilde) ∧
        IsUnit (approxKktPrecond (regMatrix (Fin 3) 1) (Ltilde * Utilde) 1) := by
  let Ltilde : Matrix (Fin 3) (Fin 3) ℂ := !![1, 0, 0; (1 / 2 : ℂ), 1, 0; 0, (1 / 2 : ℂ), 1]
  let Utilde : Matrix (Fin 3) (Fin 3) ℂ := !![2, 1, 0; 0, (3 / 2 : ℂ), 1; 0, 0, (4 / 3 : ℂ)]
  let A : Matrix (Fin 3) (Fin 3) ℂ := Ltilde * Utilde
  have h02 : A 0 2 = 0 := by simp [A, Ltilde, Utilde]
  have h20 : A 2 0 = 0 := by simp [A, Ltilde, Utilde]
  have hilu : A.IsNoFillILU Ltilde Utilde := by
    refine Matrix.isNoFillILU_iff.mpr ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i j hij; change i < j at hij
      fin_cases i <;> fin_cases j <;> simp [Ltilde] at hij ⊢
    · intro i j hij; change j < i at hij
      fin_cases i <;> fin_cases j <;> simp [Utilde] at hij ⊢
    · intro i; fin_cases i <;> simp [Ltilde]
    · intro i j _ h0
      fin_cases i <;> fin_cases j <;> simp [A, Ltilde, Utilde] at h0 ⊢ <;> norm_num at h0
    · intro i j _ h0
      fin_cases i <;> fin_cases j <;> simp [A, Ltilde, Utilde] at h0 ⊢ <;> norm_num at h0
    · intro i j _; rfl
  have hdiag : ∀ i : Fin 3, Utilde i i ≠ 0 := by
    intro i; fin_cases i <;> norm_num [Utilde]
  have hunit : IsUnit (Ltilde * Utilde) := (isUnit_of_isNoFillILU hilu hdiag).2.2
  exact ⟨A, Ltilde, Utilde, h02, h20, hunit, hilu, hunit,
    isUnit_approxKktPrecond_of_isNoFillILU 1 hilu hdiag (isUnit_regMatrix one_ne_zero)⟩

/-- Strictly inexact `ILU(0)` witness on `Fin 3` with genuine nonzero fill-in discrepancy
`Ltilde * Utilde ≠ A` and distinct inexact/exact KKT preconditioners. -/
theorem exists_strict_isNoFillILU_fin_three :
    ∃ (A Ltilde Utilde : Matrix (Fin 3) (Fin 3) ℂ),
      A 1 2 = 0 ∧ A 2 1 = 0 ∧ IsUnit A ∧ A.IsNoFillILU Ltilde Utilde ∧
        Ltilde * Utilde ≠ A ∧ IsUnit (Ltilde * Utilde) ∧
        approxKktPrecond (regMatrix (Fin 3) 1) (Ltilde * Utilde) 1 ≠
          kktPrecond (regMatrix (Fin 3) 1) A 1 ∧
        IsUnit (approxKktPrecond (regMatrix (Fin 3) 1) (Ltilde * Utilde) 1) := by
  let A : Matrix (Fin 3) (Fin 3) ℂ := !![(2 : ℂ), 1, 1; 1, 2, 0; 1, 0, 2]
  let Ltilde : Matrix (Fin 3) (Fin 3) ℂ := !![1, 0, 0; (1 / 2 : ℂ), 1, 0; (1 / 2 : ℂ), 0, 1]
  let Utilde : Matrix (Fin 3) (Fin 3) ℂ := !![2, 1, 1; 0, (3 / 2 : ℂ), 0; 0, 0, (3 / 2 : ℂ)]
  have h12 : A 1 2 = 0 := by simp [A]
  have h21 : A 2 1 = 0 := by simp [A]
  have hAunit : IsUnit A := by
    rw [A.isUnit_iff_isUnit_det, Matrix.det_fin_three]
    have hdet : A 0 0 * A 1 1 * A 2 2 - A 0 0 * A 1 2 * A 2 1 - A 0 1 * A 1 0 * A 2 2 +
        A 0 1 * A 1 2 * A 2 0 + A 0 2 * A 1 0 * A 2 1 - A 0 2 * A 1 1 * A 2 0 = (4 : ℂ) := by
      simp only [A, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
    rw [hdet]
    exact Ne.isUnit (by norm_num)
  have hilu : A.IsNoFillILU Ltilde Utilde := by
    refine Matrix.isNoFillILU_iff.mpr ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i j hij; change i < j at hij
      fin_cases i <;> fin_cases j <;> simp [Ltilde] at hij ⊢
    · intro i j hij; change j < i at hij
      fin_cases i <;> fin_cases j <;> simp [Utilde] at hij ⊢
    · intro i; fin_cases i <;> simp [Ltilde]
    · intro i j _ h0
      fin_cases i <;> fin_cases j <;> simp [A, Ltilde] at h0 ⊢
    · intro i j _ h0
      fin_cases i <;> fin_cases j <;> simp [A, Utilde] at h0 ⊢
    · intro i j hne
      fin_cases i <;> fin_cases j <;>
        simp [A, Ltilde, Utilde, Matrix.mul_apply, Fin.sum_univ_three] at hne ⊢ <;> norm_num
  have hdiag : ∀ i : Fin 3, Utilde i i ≠ 0 := by
    intro i; fin_cases i <;> norm_num [Utilde]
  have hLUunit : IsUnit (Ltilde * Utilde) := (isUnit_of_isNoFillILU hilu hdiag).2.2
  have hLU12 : (Ltilde * Utilde) 1 2 ≠ A 1 2 := by
    simp [A, Ltilde, Utilde, Matrix.mul_apply, Fin.sum_univ_three]
  have hne : Ltilde * Utilde ≠ A := fun h ↦ hLU12 (congrFun (congrFun h 1) 2)
  have hPne : approxKktPrecond (regMatrix (Fin 3) 1) (Ltilde * Utilde) 1 ≠
      kktPrecond (regMatrix (Fin 3) 1) A 1 := by
    intro h
    apply hLU12
    simpa [approxKktPrecond_def, kktPrecond_def, kktMatrix_def] using
      congrFun (congrFun h (Sum.inr 1)) (Sum.inl (Sum.inl 2))
  exact ⟨A, Ltilde, Utilde, h12, h21, hAunit, hilu, hne, hLUunit, hPne,
    isUnit_approxKktPrecond_of_isNoFillILU 1 hilu hdiag (isUnit_regMatrix one_ne_zero)⟩

end InexactPreconditioner

end Papers.arxiv_2204_06489
