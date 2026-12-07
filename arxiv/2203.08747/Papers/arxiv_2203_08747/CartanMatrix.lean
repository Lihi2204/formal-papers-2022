module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuanyang Hu, "Existence of solutions to
   relativistic non-Abelian Chern-Simons-Higgs vortex equations on graphs", arXiv:2203.08747,
   https://arxiv.org/abs/2203.08747. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Yuanyang Hu, "Existence of solutions to
relativistic non-Abelian Chern-Simons-Higgs vortex equations on graphs", arXiv:2203.08747 (v2),
https://arxiv.org/abs/2203.08747. Original paper copyright (c) 2022 Yuanyang Hu, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md.
-/

public import Mathlib.Analysis.Matrix.Spectrum

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.PosDef
import TauCeti.Topology.Instances.Matrix

/-!
# Cartan Matrix Decompositions and Auxiliary Matrices for Non-Abelian Vortex Equations

This module formalizes the matrix-theoretic algebraic and spectral infrastructure for systems of
relativistic non-Abelian Chern-Simons-Higgs vortex equations on finite graphs driven by a
generalized Cartan matrix `K` admitting a symmetrizer factorization `Kᵀ = diag(P) * S`.

## Main declarations

- **Symmetrizable Cartan matrix decomposition**:
  - `IsCartanDecomposition`, `isCartanDecomposition_def`, `isCartanDecomposition_iff`.
  - `IsCartanDecomposition.transpose_eq`, `IsCartanDecomposition.P_pos`,
    `IsCartanDecomposition.posDef_S`, `IsCartanDecomposition.diag_S_pos`,
    `IsCartanDecomposition.offDiag_S_nonpos`, `IsCartanDecomposition.inv_S_pos`,
    `IsCartanDecomposition.isSymm_S`, `IsCartanDecomposition.S_symm`,
    `IsCartanDecomposition.isUnit_det_S`, `IsCartanDecomposition.isUnit_det_KT`,
    `IsCartanDecomposition.isUnit_det_K`.
  - `inv_KT_eq`, `inv_K_apply`.
- **Sign-normalized symmetric entries**:
  - `sAlpha`, `sAlpha_def`, `sAlpha_diag`, `sAlpha_of_ne`, `S_apply_eq_sAlpha`.
  - `IsCartanDecomposition.sAlpha_diag_pos`, `IsCartanDecomposition.sAlpha_symm`,
    `IsCartanDecomposition.sAlpha_nonneg`.
- **Inverse-transpose row sums and rescaled Cartan matrix**:
  - `rowSumInvKT`, `rowSumInvKT_def`, `rowSumInvKT_pos`, `inv_KT_mulVec_one`,
    `KT_mulVec_rowSumInvKT`.
  - `tildeK`, `tildeK_def`, `tildeK_apply`, `tildeK_eq_mul`, `tildeK_mulVec_one`.
- **Quadratic-form matrices `A` and `Q`, vortex source vector `b`, and threshold constants**:
  - `matrixA`, `matrixA_def`, `matrixA_apply`, `matrixA_apply_eq_inv_P_mul_inv_K`,
    `IsCartanDecomposition.posDef_matrixA`, `IsCartanDecomposition.isSymm_matrixA`,
    `IsCartanDecomposition.matrixA_apply_pos`, `matrixA_mul_tildeK`, `diagonal_div_mul_tildeK`.
  - `matrixQ`, `matrixQ_def`, `matrixQ_apply`, `IsCartanDecomposition.posDef_matrixQ`,
    `IsCartanDecomposition.isSymm_matrixQ`, `IsCartanDecomposition.isUnit_det_matrixQ`,
    `inv_matrixQ_eq`, `inv_matrixQ_apply_pos`, `matrixQ_mulVec_one`, `inv_matrixQ_mulVec_div`,
    `one_dotProduct_matrixQ_one`.
  - `sourceVecB`, `sourceVecB_def`, `sourceVecB_apply`, `sourceVecB_nonneg`, `sourceVecB_pos`,
    `one_dotProduct_sourceVecB`.
  - `criticalThresholdDenom`, `criticalThresholdDenom_def`, `criticalThresholdNum`,
    `criticalThresholdNum_def`, `criticalThresholdDenom_pos`, `criticalThresholdNum_nonneg`,
    `criticalThresholdNum_pos`.
- **Weighted moment matrices `\tilde{S}` and `\tilde{Q}`**:
  - `tildeSMat`, `tildeSMat_def`, `tildeSMat_apply`, `tildeQMat`, `tildeQMat_def`,
    `tildeQMat_apply`, `tildeQMat_apply_diag`, `tildeQMat_apply_of_ne`.
  - `posDef_tildeSMat`, `posDef_tildeQMat`, `isUnit_det_tildeQMat`.
  - `tildeQMat_const`, `inv_tildeQMat_const`, `continuous_tildeQMat`,
    `continuousAt_inv_tildeQMat_const`, `eventually_inv_tildeQMat_lt_gt`.
- **Smallest eigenvalue coercivity bound for `A`**:
  - `minEigenvalueA`, `minEigenvalueA_def`, `minEigenvalueA_pos`,
    `minEigenvalueA_le_eigenvalues`, `exists_eigenvalues_eq_minEigenvalueA`,
    `isLeast_spectrum_minEigenvalueA`, `minEigenvalueA_mul_sum_sq_le`.
- **Concrete Lie-algebra Cartan matrix witnesses (`A₁` and non-symmetric `B₂`)**:
  - `cartanA1`, `cartanA1_def`, `isCartanDecomposition_cartanA1`.
  - `cartanB2`, `cartanB2_def`, `diagPB2`, `diagPB2_def`, `symSB2`, `symSB2_def`,
    `not_isSymm_cartanB2`, `isCartanDecomposition_cartanB2`.

## Source correspondence

- Section 1 (`Eqs. (1.2)–(1.8)`): `Matrix.IsCartanDecomposition`, `Matrix.sAlpha`,
  `Matrix.rowSumInvKT`, `Matrix.criticalThresholdDenom`, `Matrix.criticalThresholdNum`.
- Section 3 (`Eqs. (3.5), (3.8), (3.13), (3.14), (3.7)`):
  `Matrix.tildeK`, `Matrix.matrixA`, `Matrix.matrixQ`, `Matrix.sourceVecB`,
  `Matrix.inv_KT_mulVec_one`, `Matrix.one_dotProduct_matrixQ_one`,
  `Matrix.one_dotProduct_sourceVecB`.
- Section 4 (`Eqs. (4.7), (4.8), (4.25), (4.58), (4.60)`): `Matrix.tildeSMat`,
  `Matrix.tildeQMat`, `Matrix.posDef_tildeQMat`, `Matrix.inv_matrixQ_apply_pos`,
  `Matrix.inv_matrixQ_mulVec_div`, `Matrix.continuousAt_inv_tildeQMat_const`,
  `Matrix.minEigenvalueA`, `Matrix.minEigenvalueA_mul_sum_sq_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2203_08747

open Matrix
open scoped Matrix

/-! ### Symmetrizable Cartan matrix decomposition -/

/-- Structural decomposition `Kᵀ = \mathrm{diag}(P) S` of an `n × n` real Cartan-type matrix `K`
into a diagonal matrix with strictly positive entries `P` and a positive definite matrix `S` with
strictly positive diagonal entries, nonpositive off-diagonal entries, and entrywise strictly
positive inverse `S⁻¹`. -/
@[expose] def IsCartanDecomposition {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) (P : Fin n → ℝ)
    (S : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  Kᵀ = Matrix.diagonal P * S ∧
    (∀ i, 0 < P i) ∧
    S.PosDef ∧
    (∀ i, 0 < S i i) ∧
    (∀ i j, i ≠ j → S i j ≤ 0) ∧
    (∀ i j, 0 < S⁻¹ i j)

theorem isCartanDecomposition_def {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) (P : Fin n → ℝ)
    (S : Matrix (Fin n) (Fin n) ℝ) :
    IsCartanDecomposition K P S =
      (Kᵀ = Matrix.diagonal P * S ∧
        (∀ i, 0 < P i) ∧
        S.PosDef ∧
        (∀ i, 0 < S i i) ∧
        (∀ i j, i ≠ j → S i j ≤ 0) ∧
        (∀ i j, 0 < S⁻¹ i j)) :=
  rfl

@[simp, grind =]
theorem isCartanDecomposition_iff {n : ℕ} {K : Matrix (Fin n) (Fin n) ℝ} {P : Fin n → ℝ}
    {S : Matrix (Fin n) (Fin n) ℝ} :
    IsCartanDecomposition K P S ↔
      Kᵀ = Matrix.diagonal P * S ∧
        (∀ i, 0 < P i) ∧
        S.PosDef ∧
        (∀ i, 0 < S i i) ∧
        (∀ i j, i ≠ j → S i j ≤ 0) ∧
        (∀ i j, 0 < S⁻¹ i j) :=
  Iff.rfl

namespace IsCartanDecomposition

section Basic

variable {n : ℕ} {K : Matrix (Fin n) (Fin n) ℝ} {P : Fin n → ℝ} {S : Matrix (Fin n) (Fin n) ℝ}

/-- Factorization `Kᵀ = \mathrm{diag}(P) S` in a Cartan decomposition. -/
theorem transpose_eq (hK : IsCartanDecomposition K P S) : Kᵀ = Matrix.diagonal P * S := hK.1

/-- Strict positivity of the symmetrizing diagonal weights `P i`. -/
theorem P_pos (hK : IsCartanDecomposition K P S) (i : Fin n) : 0 < P i := hK.2.1 i

/-- Positive definiteness of the symmetric factor `S`. -/
theorem posDef_S (hK : IsCartanDecomposition K P S) : S.PosDef := hK.2.2.1

/-- Strict positivity of the diagonal entries of `S`. -/
theorem diag_S_pos (hK : IsCartanDecomposition K P S) (i : Fin n) : 0 < S i i := hK.2.2.2.1 i

/-- Nonpositivity of the off-diagonal entries of `S`. -/
theorem offDiag_S_nonpos (hK : IsCartanDecomposition K P S) (i j : Fin n) (hij : i ≠ j) :
    S i j ≤ 0 := hK.2.2.2.2.1 i j hij

/-- Entrywise strict positivity of the inverse matrix `S⁻¹`. -/
theorem inv_S_pos (hK : IsCartanDecomposition K P S) (i j : Fin n) : 0 < S⁻¹ i j :=
  hK.2.2.2.2.2 i j

/-- Symmetry `Sᵀ = S` of the real positive definite factor `S`. -/
theorem isSymm_S (hK : IsCartanDecomposition K P S) : S.IsSymm :=
  isHermitian_iff_isSymm.mp hK.posDef_S.isHermitian

/-- Entrywise symmetry `S i j = S j i` of `S`. -/
theorem S_symm (hK : IsCartanDecomposition K P S) (i j : Fin n) : S i j = S j i :=
  hK.isSymm_S.apply j i

/-- Invertibility of `det S` for a Cartan decomposition. -/
theorem isUnit_det_S (hK : IsCartanDecomposition K P S) : IsUnit S.det :=
  hK.posDef_S.det_pos.ne'.isUnit

/-- Invertibility of `det Kᵀ` for a Cartan decomposition. -/
theorem isUnit_det_KT (hK : IsCartanDecomposition K P S) : IsUnit Kᵀ.det := by
  rw [hK.transpose_eq, det_mul, det_diagonal, isUnit_iff_ne_zero]
  exact mul_ne_zero (Finset.prod_pos fun i _ ↦ hK.P_pos i).ne' hK.isUnit_det_S.ne_zero

/-- Invertibility of `det K` for a Cartan decomposition. -/
theorem isUnit_det_K (hK : IsCartanDecomposition K P S) : IsUnit K.det := by
  simpa only [det_transpose] using hK.isUnit_det_KT

end Basic

end IsCartanDecomposition

section InverseFormulas

variable {n : ℕ} {K : Matrix (Fin n) (Fin n) ℝ} {P : Fin n → ℝ} {S : Matrix (Fin n) (Fin n) ℝ}

private lemma diagonal_mul_inv_cancel {d : Fin n → ℝ} (hd : ∀ i, d i ≠ 0) :
    Matrix.diagonal d * Matrix.diagonal d⁻¹ = 1 := by
  rw [diagonal_mul_diagonal]
  convert diagonal_one (n := Fin n) (α := ℝ) with i
  exact mul_inv_cancel₀ (hd i)

private lemma inv_diagonal_mul_cancel {d : Fin n → ℝ} (hd : ∀ i, d i ≠ 0) :
    Matrix.diagonal d⁻¹ * Matrix.diagonal d = 1 := by
  rw [diagonal_mul_diagonal]
  convert diagonal_one (n := Fin n) (α := ℝ) with i
  exact inv_mul_cancel₀ (hd i)

private lemma isUnit_diagonal_of_pos {d : Fin n → ℝ} (hd : ∀ i, 0 < d i) :
    IsUnit (Matrix.diagonal d) := by
  rw [isUnit_iff_isUnit_det, det_diagonal]
  exact (Finset.prod_pos fun i _ ↦ hd i).ne'.isUnit

private lemma posDef_diagonal_mul_mul {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef)
    {d : Fin n → ℝ} (hd : ∀ i, 0 < d i) :
    (Matrix.diagonal d * M * Matrix.diagonal d).PosDef := by
  have hD : (Matrix.diagonal d)ᴴ = Matrix.diagonal d := by
    ext i j
    rcases eq_or_ne i j with rfl | hij
    · simp
    · simp [hij, hij.symm]
  have hpos :=
    hM.conjTranspose_mul_mul_same (mulVec_injective_of_isUnit (isUnit_diagonal_of_pos hd))
  rwa [hD] at hpos

/-- Factorization `(Kᵀ)⁻¹ = S⁻¹ \mathrm{diag}(P⁻¹)` of the inverse transpose of `K`. -/
theorem inv_KT_eq (hK : IsCartanDecomposition K P S) :
    (Kᵀ)⁻¹ = S⁻¹ * Matrix.diagonal P⁻¹ := by
  apply inv_eq_right_inv
  calc
    Kᵀ * (S⁻¹ * Matrix.diagonal P⁻¹)
      = Matrix.diagonal P * (S * S⁻¹) * Matrix.diagonal P⁻¹ := by
        rw [hK.transpose_eq]
        simp only [mul_assoc]
    _ = Matrix.diagonal P * Matrix.diagonal P⁻¹ := by
        rw [mul_nonsing_inv S hK.isUnit_det_S, mul_one]
    _ = 1 := diagonal_mul_inv_cancel fun i ↦ (hK.P_pos i).ne'

/-- Entrywise formula `(K⁻¹)_{j i} = (S⁻¹)_{i j} P_j⁻¹` for the inverse of `K`. -/
theorem inv_K_apply (hK : IsCartanDecomposition K P S) (i j : Fin n) :
    K⁻¹ j i = S⁻¹ i j * (P j)⁻¹ := by
  have hT : (Kᵀ)⁻¹ i j = K⁻¹ j i := by
    rw [← transpose_nonsing_inv, transpose_apply]
  rw [← hT, inv_KT_eq hK, mul_diagonal, Pi.inv_apply]

end InverseFormulas

/-! ### Sign-normalized entries `α_{ij}` of `S` -/

/-- Sign-normalized entry `α_{ij}` of `S`, equal to `S_{ii}` on the diagonal and `-S_{ij}` off the
diagonal so that `S` has diagonal `α_{ii}` and off-diagonal `-α_{ij}`. -/
@[expose] def sAlpha {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) : ℝ :=
  if i = j then S i i else -S i j

theorem sAlpha_def {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    sAlpha S i j = if i = j then S i i else -S i j :=
  rfl

@[simp, grind =]
theorem sAlpha_diag {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    sAlpha S i i = S i i := by
  simp [sAlpha_def]

/-- Off-diagonal evaluation `sAlpha S i j = -S i j` for `i ≠ j`. -/
theorem sAlpha_of_ne {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) {i j : Fin n} (hij : i ≠ j) :
    sAlpha S i j = -S i j := by
  simp [sAlpha_def, hij]

/-- Reconstruction of `S_{ij}` from its sign-normalized coefficients `sAlpha S`. -/
theorem S_apply_eq_sAlpha {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    S i j = if i = j then sAlpha S i i else -sAlpha S i j := by
  rcases eq_or_ne i j with rfl | hij <;> simp [sAlpha_def, *]

namespace IsCartanDecomposition

section SAlpha

variable {n : ℕ} {K : Matrix (Fin n) (Fin n) ℝ} {P : Fin n → ℝ} {S : Matrix (Fin n) (Fin n) ℝ}

/-- Strict positivity `α_{ii} > 0` of the diagonal coefficients of `S`. -/
theorem sAlpha_diag_pos (hK : IsCartanDecomposition K P S) (i : Fin n) :
    0 < sAlpha S i i := by
  simpa only [sAlpha_diag] using hK.diag_S_pos i

/-- Symmetry `α_{ij} = α_{ji}` of the sign-normalized coefficients of `S`. -/
theorem sAlpha_symm (hK : IsCartanDecomposition K P S) (i j : Fin n) :
    sAlpha S i j = sAlpha S j i := by
  rcases eq_or_ne i j with rfl | hij
  · rfl
  · rw [sAlpha_of_ne S hij, sAlpha_of_ne S hij.symm, hK.S_symm i j]

/-- Nonnegativity `α_{ij} ≥ 0` of all sign-normalized coefficients of `S`. -/
theorem sAlpha_nonneg (hK : IsCartanDecomposition K P S) (i j : Fin n) :
    0 ≤ sAlpha S i j := by
  rcases eq_or_ne i j with rfl | hij
  · exact (hK.sAlpha_diag_pos i).le
  · rw [sAlpha_of_ne S hij, neg_nonneg]
    exact hK.offDiag_S_nonpos i j hij

end SAlpha

end IsCartanDecomposition

/-! ### Row sums `R_i` of `(Kᵀ)⁻¹` and the rescaled matrix `\tilde{K}` -/

/-- Row sum `R_i = ∑_j ((Kᵀ)⁻¹)_{ij}` of the inverse transpose of `K`. -/
@[expose] noncomputable def rowSumInvKT {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) : ℝ :=
  ∑ j : Fin n, (Kᵀ)⁻¹ i j

theorem rowSumInvKT_def {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    rowSumInvKT K i = ∑ j : Fin n, (Kᵀ)⁻¹ i j :=
  rfl

/-- Strict positivity `R_i > 0` of every row sum of `(Kᵀ)⁻¹` in positive rank `n > 0`. -/
theorem rowSumInvKT_pos {n : ℕ} (hn : 0 < n) {K : Matrix (Fin n) (Fin n) ℝ} {P : Fin n → ℝ}
    {S : Matrix (Fin n) (Fin n) ℝ} (hK : IsCartanDecomposition K P S) (i : Fin n) :
    0 < rowSumInvKT K i := by
  rw [rowSumInvKT_def, inv_KT_eq hK]
  refine Finset.sum_pos (fun j _ ↦ ?_) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  rw [mul_diagonal, Pi.inv_apply]
  exact mul_pos (hK.inv_S_pos i j) (inv_pos.mpr (hK.P_pos j))

private lemma rowSumInvKT_pos_fin {n : ℕ} {K : Matrix (Fin n) (Fin n) ℝ} {P : Fin n → ℝ}
    {S : Matrix (Fin n) (Fin n) ℝ} (hK : IsCartanDecomposition K P S) (i : Fin n) :
    0 < rowSumInvKT K i :=
  rowSumInvKT_pos i.pos hK i

/-- Action `(Kᵀ)⁻¹ 1 = R` of `(Kᵀ)⁻¹` on the all-ones vector. -/
@[simp, grind =]
theorem inv_KT_mulVec_one {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) :
    (Kᵀ)⁻¹.mulVec 1 = rowSumInvKT K := by
  ext i
  simp [mulVec, dotProduct, rowSumInvKT_def]

/-- Linear relation `Kᵀ R = 1` characterizing the row-sum vector `R`. -/
theorem KT_mulVec_rowSumInvKT {n : ℕ} {K : Matrix (Fin n) (Fin n) ℝ} {P : Fin n → ℝ}
    {S : Matrix (Fin n) (Fin n) ℝ} (hK : IsCartanDecomposition K P S) :
    Kᵀ.mulVec (rowSumInvKT K) = 1 := by
  rw [← inv_KT_mulVec_one, mulVec_mulVec, mul_nonsing_inv _ hK.isUnit_det_KT, one_mulVec]

/-- Rescaled Cartan matrix `\tilde{K} = Kᵀ \mathrm{diag}(R)` obtained after translating the vortex
potentials by `\ln R_i`. -/
@[expose] noncomputable def tildeK {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Kᵀ * Matrix.diagonal (rowSumInvKT K)

theorem tildeK_def {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) :
    tildeK K = Kᵀ * Matrix.diagonal (rowSumInvKT K) :=
  rfl

@[simp, grind =]
theorem tildeK_apply {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    tildeK K i j = K j i * rowSumInvKT K j := by
  simp [tildeK_def, mul_diagonal]

/-- Factorization `\tilde{K} = \mathrm{diag}(P) S \mathrm{diag}(R)` under a Cartan decomposition. -/
theorem tildeK_eq_mul {n : ℕ} {K : Matrix (Fin n) (Fin n) ℝ} {P : Fin n → ℝ}
    {S : Matrix (Fin n) (Fin n) ℝ} (hK : IsCartanDecomposition K P S) :
    tildeK K = Matrix.diagonal P * S * Matrix.diagonal (rowSumInvKT K) := by
  rw [tildeK_def, hK.transpose_eq]

/-- Row-sum normalization `\tilde{K} 1 = 1` of the rescaled Cartan matrix. -/
theorem tildeK_mulVec_one {n : ℕ} {K : Matrix (Fin n) (Fin n) ℝ} {P : Fin n → ℝ}
    {S : Matrix (Fin n) (Fin n) ℝ} (hK : IsCartanDecomposition K P S) :
    (tildeK K).mulVec 1 = 1 := by
  have hR1 : (Matrix.diagonal (rowSumInvKT K)).mulVec 1 = rowSumInvKT K := by
    ext i
    simp [mulVec_diagonal]
  rw [tildeK_def, ← mulVec_mulVec, hR1, KT_mulVec_rowSumInvKT hK]

/-! ### Auxiliary symmetric positive-definite matrices `A` and `Q` -/

/-- Auxiliary matrix `A = \mathrm{diag}(P⁻¹) S⁻¹ \mathrm{diag}(P⁻¹)` weighting the Dirichlet energy
in the variational formulation. -/
@[expose] noncomputable def matrixA {n : ℕ} (P : Fin n → ℝ) (S : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal P⁻¹ * S⁻¹ * Matrix.diagonal P⁻¹

theorem matrixA_def {n : ℕ} (P : Fin n → ℝ) (S : Matrix (Fin n) (Fin n) ℝ) :
    matrixA P S = Matrix.diagonal P⁻¹ * S⁻¹ * Matrix.diagonal P⁻¹ :=
  rfl

@[simp, grind =]
theorem matrixA_apply {n : ℕ} (P : Fin n → ℝ) (S : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    matrixA P S i j = (P i)⁻¹ * S⁻¹ i j * (P j)⁻¹ := by
  simp [matrixA_def, diagonal_mul, mul_diagonal]

/-- Identification `A_{ij} = P_i⁻¹ (K⁻¹)_{ji}` relating `matrixA` to `K⁻¹`. -/
theorem matrixA_apply_eq_inv_P_mul_inv_K {n : ℕ} {K : Matrix (Fin n) (Fin n) ℝ} {P : Fin n → ℝ}
    {S : Matrix (Fin n) (Fin n) ℝ} (hK : IsCartanDecomposition K P S) (i j : Fin n) :
    matrixA P S i j = (P i)⁻¹ * K⁻¹ j i := by
  rw [matrixA_apply, inv_K_apply hK, mul_assoc]

namespace IsCartanDecomposition

section MatrixA

variable {n : ℕ} {K : Matrix (Fin n) (Fin n) ℝ} {P : Fin n → ℝ} {S : Matrix (Fin n) (Fin n) ℝ}

/-- Positive definiteness of `matrixA P S = \mathrm{diag}(P⁻¹) S⁻¹ \mathrm{diag}(P⁻¹)`. -/
theorem posDef_matrixA (hK : IsCartanDecomposition K P S) : (matrixA P S).PosDef :=
  posDef_diagonal_mul_mul hK.posDef_S.inv fun i ↦ inv_pos.mpr (hK.P_pos i)

/-- Symmetry `(matrixA P S)ᵀ = matrixA P S` of `matrixA P S`. -/
theorem isSymm_matrixA (hK : IsCartanDecomposition K P S) : (matrixA P S).IsSymm :=
  isHermitian_iff_isSymm.mp hK.posDef_matrixA.isHermitian

/-- Strict positivity of every entry of `matrixA P S`. -/
theorem matrixA_apply_pos (hK : IsCartanDecomposition K P S) (i j : Fin n) :
    0 < matrixA P S i j := by
  rw [matrixA_apply]
  exact mul_pos (mul_pos (inv_pos.mpr (hK.P_pos i)) (hK.inv_S_pos i j)) (inv_pos.mpr (hK.P_pos j))

end MatrixA

end IsCartanDecomposition

/-- Cancellation identity `A \tilde{K} = \mathrm{diag}(R_i / P_i)` converting the principal linear
part of the rescaled vortex system into diagonal form. -/
theorem matrixA_mul_tildeK {n : ℕ} {K : Matrix (Fin n) (Fin n) ℝ} {P : Fin n → ℝ}
    {S : Matrix (Fin n) (Fin n) ℝ} (hK : IsCartanDecomposition K P S) :
    matrixA P S * tildeK K = Matrix.diagonal (fun i ↦ rowSumInvKT K i / P i) := by
  have hP : Matrix.diagonal P⁻¹ * Matrix.diagonal P = 1 :=
    inv_diagonal_mul_cancel fun i ↦ (hK.P_pos i).ne'
  calc
    matrixA P S * tildeK K
      = Matrix.diagonal P⁻¹ * (S⁻¹ * ((Matrix.diagonal P⁻¹ * Matrix.diagonal P) * S)) *
          Matrix.diagonal (rowSumInvKT K) := by
        rw [matrixA_def, tildeK_eq_mul hK]
        simp only [mul_assoc]
    _ = Matrix.diagonal P⁻¹ * (S⁻¹ * S) * Matrix.diagonal (rowSumInvKT K) := by
        rw [hP, one_mul]
    _ = Matrix.diagonal P⁻¹ * Matrix.diagonal (rowSumInvKT K) := by
        rw [nonsing_inv_mul S hK.isUnit_det_S, mul_one]
    _ = Matrix.diagonal (fun i ↦ rowSumInvKT K i / P i) := by
        rw [diagonal_mul_diagonal]
        congr 1 with i
        rw [Pi.inv_apply, div_eq_mul_inv, mul_comm]

/-- Auxiliary matrix `Q = \mathrm{diag}(R) S \mathrm{diag}(R)` governing the nonlinear potential
term of the variational functional. -/
@[expose] noncomputable def matrixQ {n : ℕ} (K S : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal (rowSumInvKT K) * S * Matrix.diagonal (rowSumInvKT K)

theorem matrixQ_def {n : ℕ} (K S : Matrix (Fin n) (Fin n) ℝ) :
    matrixQ K S = Matrix.diagonal (rowSumInvKT K) * S * Matrix.diagonal (rowSumInvKT K) :=
  rfl

@[simp, grind =]
theorem matrixQ_apply {n : ℕ} (K S : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    matrixQ K S i j = rowSumInvKT K i * S i j * rowSumInvKT K j := by
  simp [matrixQ_def, diagonal_mul, mul_diagonal]

/-- Product identity `\mathrm{diag}(R_i / P_i) \tilde{K} = Q`. -/
theorem diagonal_div_mul_tildeK {n : ℕ} {K : Matrix (Fin n) (Fin n) ℝ} {P : Fin n → ℝ}
    {S : Matrix (Fin n) (Fin n) ℝ} (hK : IsCartanDecomposition K P S) :
    Matrix.diagonal (fun i ↦ rowSumInvKT K i / P i) * tildeK K = matrixQ K S := by
  rw [tildeK_eq_mul hK, matrixQ_def, ← mul_assoc, ← mul_assoc, diagonal_mul_diagonal]
  congr 2
  ext i j
  simp only [diagonal_apply]
  split_ifs with hij
  · rw [div_mul_cancel₀ _ (hK.P_pos i).ne']
  · rfl

namespace IsCartanDecomposition

section MatrixQ

variable {n : ℕ} {K : Matrix (Fin n) (Fin n) ℝ} {P : Fin n → ℝ} {S : Matrix (Fin n) (Fin n) ℝ}

private lemma posDef_matrixQ_all (hK : IsCartanDecomposition K P S) : (matrixQ K S).PosDef :=
  posDef_diagonal_mul_mul hK.posDef_S (rowSumInvKT_pos_fin hK)

/-- Positive definiteness of `matrixQ K S = \mathrm{diag}(R) S \mathrm{diag}(R)` for `0 < n`. -/
theorem posDef_matrixQ (hK : IsCartanDecomposition K P S) (hn : 0 < n) :
    (matrixQ K S).PosDef :=
  posDef_diagonal_mul_mul hK.posDef_S (rowSumInvKT_pos hn hK)

/-- Symmetry `(matrixQ K S)ᵀ = matrixQ K S` of `matrixQ K S`. -/
theorem isSymm_matrixQ (hK : IsCartanDecomposition K P S) : (matrixQ K S).IsSymm :=
  isHermitian_iff_isSymm.mp hK.posDef_matrixQ_all.isHermitian

/-- Invertibility of `det (matrixQ K S)` under a Cartan decomposition. -/
theorem isUnit_det_matrixQ (hK : IsCartanDecomposition K P S) : IsUnit (matrixQ K S).det :=
  hK.posDef_matrixQ_all.det_pos.ne'.isUnit

end MatrixQ

end IsCartanDecomposition

section MatrixQFormulas

variable {n : ℕ} {K : Matrix (Fin n) (Fin n) ℝ} {P : Fin n → ℝ} {S : Matrix (Fin n) (Fin n) ℝ}

/-- Inverse formula `Q⁻¹ = \mathrm{diag}(R⁻¹) S⁻¹ \mathrm{diag}(R⁻¹)` for `matrixQ K S`. -/
theorem inv_matrixQ_eq (hK : IsCartanDecomposition K P S) :
    (matrixQ K S)⁻¹ =
      Matrix.diagonal (rowSumInvKT K)⁻¹ * S⁻¹ * Matrix.diagonal (rowSumInvKT K)⁻¹ := by
  apply inv_eq_right_inv
  have hR : Matrix.diagonal (rowSumInvKT K) * Matrix.diagonal (rowSumInvKT K)⁻¹ = 1 :=
    diagonal_mul_inv_cancel fun i ↦ (rowSumInvKT_pos_fin hK i).ne'
  calc
    matrixQ K S * (Matrix.diagonal (rowSumInvKT K)⁻¹ * S⁻¹ * Matrix.diagonal (rowSumInvKT K)⁻¹)
      = Matrix.diagonal (rowSumInvKT K) *
          (S * ((Matrix.diagonal (rowSumInvKT K) * Matrix.diagonal (rowSumInvKT K)⁻¹) * S⁻¹)) *
          Matrix.diagonal (rowSumInvKT K)⁻¹ := by
        rw [matrixQ_def]
        simp only [mul_assoc]
    _ = Matrix.diagonal (rowSumInvKT K) * (S * S⁻¹) * Matrix.diagonal (rowSumInvKT K)⁻¹ := by
        rw [hR, one_mul]
    _ = Matrix.diagonal (rowSumInvKT K) * Matrix.diagonal (rowSumInvKT K)⁻¹ := by
        rw [mul_nonsing_inv S hK.isUnit_det_S, mul_one]
    _ = 1 := hR

/-- Entrywise strict positivity `(Q⁻¹)_{ij} > 0` of the inverse of `matrixQ K S`. -/
theorem inv_matrixQ_apply_pos (hK : IsCartanDecomposition K P S) (i j : Fin n) :
    0 < (matrixQ K S)⁻¹ i j := by
  rw [inv_matrixQ_eq hK, mul_diagonal, diagonal_mul, Pi.inv_apply, Pi.inv_apply]
  exact mul_pos
    (mul_pos (inv_pos.mpr (rowSumInvKT_pos_fin hK i)) (hK.inv_S_pos i j))
    (inv_pos.mpr (rowSumInvKT_pos_fin hK j))

/-- Action `Q 1 = (R_1 / P_1, …, R_n / P_n)ᵀ` of `matrixQ K S` on the all-ones vector. -/
theorem matrixQ_mulVec_one (hK : IsCartanDecomposition K P S) :
    (matrixQ K S).mulVec 1 = fun i ↦ rowSumInvKT K i / P i := by
  calc
    (matrixQ K S).mulVec 1
      = (Matrix.diagonal (fun i ↦ rowSumInvKT K i / P i) * tildeK K).mulVec 1 := by
        rw [diagonal_div_mul_tildeK hK]
    _ = (Matrix.diagonal (fun i ↦ rowSumInvKT K i / P i)).mulVec ((tildeK K).mulVec 1) := by
        rw [← mulVec_mulVec]
    _ = (Matrix.diagonal (fun i ↦ rowSumInvKT K i / P i)).mulVec 1 := by
        rw [tildeK_mulVec_one hK]
    _ = fun i ↦ rowSumInvKT K i / P i := by
        ext i
        simp [mulVec_diagonal]

/-- Action `Q⁻¹ (R_1 / P_1, …, R_n / P_n)ᵀ = 1` used in the a priori upper bound on constraint
roots. -/
theorem inv_matrixQ_mulVec_div (hK : IsCartanDecomposition K P S) :
    (matrixQ K S)⁻¹.mulVec (fun i ↦ rowSumInvKT K i / P i) = 1 := by
  rw [← matrixQ_mulVec_one hK, mulVec_mulVec, nonsing_inv_mul _ hK.isUnit_det_matrixQ, one_mulVec]

/-- Bilinear identity `1ᵀ Q 1 = ∑_i ∑_j P_i⁻¹ (K⁻¹)_{ji}` appearing in the necessary coupling
threshold calculation. -/
theorem one_dotProduct_matrixQ_one (hK : IsCartanDecomposition K P S) :
    dotProduct 1 ((matrixQ K S).mulVec 1) = ∑ i, ∑ j, (P i)⁻¹ * K⁻¹ j i := by
  rw [matrixQ_mulVec_one hK]
  simp only [dotProduct, Pi.one_apply, one_mul, rowSumInvKT_def, div_eq_inv_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← transpose_nonsing_inv, transpose_apply]

end MatrixQFormulas

/-! ### Vortex multiplicity vector `b` and critical coupling threshold constants -/

/-- Transformed vortex source vector `b = 4π A N` for componentwise vortex counts `N : Fin n → ℕ`.
-/
@[expose] noncomputable def sourceVecB {n : ℕ} (P : Fin n → ℝ) (S : Matrix (Fin n) (Fin n) ℝ)
    (N : Fin n → ℕ) : Fin n → ℝ :=
  (4 * Real.pi) • (matrixA P S).mulVec (fun j ↦ (N j : ℝ))

theorem sourceVecB_def {n : ℕ} (P : Fin n → ℝ) (S : Matrix (Fin n) (Fin n) ℝ) (N : Fin n → ℕ) :
    sourceVecB P S N = (4 * Real.pi) • (matrixA P S).mulVec (fun j ↦ (N j : ℝ)) :=
  rfl

@[simp, grind =]
theorem sourceVecB_apply {n : ℕ} (P : Fin n → ℝ) (S : Matrix (Fin n) (Fin n) ℝ) (N : Fin n → ℕ)
    (i : Fin n) :
    sourceVecB P S N i = 4 * Real.pi * ∑ j : Fin n, matrixA P S i j * (N j : ℝ) := by
  simp [sourceVecB_def, mulVec, dotProduct]

/-- Nonnegativity `b_i ≥ 0` of the transformed source vector for arbitrary vortex counts `N`. -/
theorem sourceVecB_nonneg {n : ℕ} {K : Matrix (Fin n) (Fin n) ℝ} {P : Fin n → ℝ}
    {S : Matrix (Fin n) (Fin n) ℝ} (hK : IsCartanDecomposition K P S) (N : Fin n → ℕ)
    (i : Fin n) :
    0 ≤ sourceVecB P S N i := by
  rw [sourceVecB_apply]
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ ↦ ?_)
  exact mul_nonneg (hK.matrixA_apply_pos i j).le (Nat.cast_nonneg (N j))

/-- Strict positivity `b_i > 0` of every component of `sourceVecB P S N` whenever at least one
vortex count `N j` is positive. -/
theorem sourceVecB_pos {n : ℕ} {K : Matrix (Fin n) (Fin n) ℝ} {P : Fin n → ℝ}
    {S : Matrix (Fin n) (Fin n) ℝ} (hK : IsCartanDecomposition K P S) {N : Fin n → ℕ}
    (hN : ∃ j, 0 < N j) (i : Fin n) :
    0 < sourceVecB P S N i := by
  obtain ⟨j₀, hj₀⟩ := hN
  rw [sourceVecB_apply]
  refine mul_pos (by positivity) (Finset.sum_pos' (fun j _ ↦ ?_) ⟨j₀, Finset.mem_univ j₀, ?_⟩)
  · exact mul_nonneg (hK.matrixA_apply_pos i j).le (Nat.cast_nonneg (N j))
  · exact mul_pos (hK.matrixA_apply_pos i j₀) (Nat.cast_pos.mpr hj₀)

/-- Sum identity `1ᵀ b = 4π ∑_i ∑_j P_i⁻¹ (K⁻¹)_{ji} N_j`. -/
theorem one_dotProduct_sourceVecB {n : ℕ} {K : Matrix (Fin n) (Fin n) ℝ} {P : Fin n → ℝ}
    {S : Matrix (Fin n) (Fin n) ℝ} (hK : IsCartanDecomposition K P S) (N : Fin n → ℕ) :
    dotProduct 1 (sourceVecB P S N) =
      4 * Real.pi * ∑ i, ∑ j, (P i)⁻¹ * K⁻¹ j i * (N j : ℝ) := by
  simp only [dotProduct, Pi.one_apply, one_mul, sourceVecB_apply, ← Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [matrixA_apply_eq_inv_P_mul_inv_K hK i j]

/-- Denominator `∑_i ∑_j P_i⁻¹ (K⁻¹)_{ji}` of the critical coupling threshold `λ₀`. -/
@[expose] noncomputable def criticalThresholdDenom {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ)
    (P : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, (P i)⁻¹ * K⁻¹ j i

theorem criticalThresholdDenom_def {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) (P : Fin n → ℝ) :
    criticalThresholdDenom K P = ∑ i : Fin n, ∑ j : Fin n, (P i)⁻¹ * K⁻¹ j i :=
  rfl

/-- Numerator `∑_i ∑_j P_i⁻¹ (K⁻¹)_{ji} N_j` of the critical coupling threshold `λ₀`. -/
@[expose] noncomputable def criticalThresholdNum {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ)
    (P : Fin n → ℝ) (N : Fin n → ℕ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, (P i)⁻¹ * K⁻¹ j i * (N j : ℝ)

theorem criticalThresholdNum_def {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) (P : Fin n → ℝ)
    (N : Fin n → ℕ) :
    criticalThresholdNum K P N = ∑ i : Fin n, ∑ j : Fin n, (P i)⁻¹ * K⁻¹ j i * (N j : ℝ) :=
  rfl

/-- Strict positivity of `criticalThresholdDenom K P` in positive rank `0 < n`. -/
theorem criticalThresholdDenom_pos {n : ℕ} (hn : 0 < n) {K : Matrix (Fin n) (Fin n) ℝ}
    {P : Fin n → ℝ} {S : Matrix (Fin n) (Fin n) ℝ} (hK : IsCartanDecomposition K P S) :
    0 < criticalThresholdDenom K P := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  rw [criticalThresholdDenom_def]
  refine Finset.sum_pos (fun i _ ↦ Finset.sum_pos (fun j _ ↦ ?_) hne) hne
  rw [← matrixA_apply_eq_inv_P_mul_inv_K hK i j]
  exact hK.matrixA_apply_pos i j

/-- Nonnegativity of `criticalThresholdNum K P N` for arbitrary vortex counts `N`. -/
theorem criticalThresholdNum_nonneg {n : ℕ} {K : Matrix (Fin n) (Fin n) ℝ} {P : Fin n → ℝ}
    {S : Matrix (Fin n) (Fin n) ℝ} (hK : IsCartanDecomposition K P S) (N : Fin n → ℕ) :
    0 ≤ criticalThresholdNum K P N := by
  rw [criticalThresholdNum_def]
  refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_
  rw [← matrixA_apply_eq_inv_P_mul_inv_K hK i j]
  exact mul_nonneg (hK.matrixA_apply_pos i j).le (Nat.cast_nonneg (N j))

/-- Strict positivity of `criticalThresholdNum K P N` when at least one vortex count `N j` is
positive. -/
theorem criticalThresholdNum_pos {n : ℕ} {K : Matrix (Fin n) (Fin n) ℝ} {P : Fin n → ℝ}
    {S : Matrix (Fin n) (Fin n) ℝ} (hK : IsCartanDecomposition K P S) {N : Fin n → ℕ}
    (hN : ∃ j, 0 < N j) :
    0 < criticalThresholdNum K P N := by
  obtain ⟨j₀, hj₀⟩ := hN
  rw [criticalThresholdNum_def]
  refine Finset.sum_pos'
    (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_)
    ⟨j₀, Finset.mem_univ j₀, Finset.sum_pos' (fun j _ ↦ ?_) ⟨j₀, Finset.mem_univ j₀, ?_⟩⟩
  · rw [← matrixA_apply_eq_inv_P_mul_inv_K hK i j]
    exact mul_nonneg (hK.matrixA_apply_pos i j).le (Nat.cast_nonneg (N j))
  · rw [← matrixA_apply_eq_inv_P_mul_inv_K hK j₀ j]
    exact mul_nonneg (hK.matrixA_apply_pos j₀ j).le (Nat.cast_nonneg (N j))
  · rw [← matrixA_apply_eq_inv_P_mul_inv_K hK j₀ j₀]
    exact mul_pos (hK.matrixA_apply_pos j₀ j₀) (Nat.cast_pos.mpr hj₀)

/-! ### Weighted moment matrices `\tilde{S}` and `\tilde{Q}` -/

/-- Entrywise (Hadamard) product `\tilde{S}_{ij} = S_{ij} a_{ij}` weighting `S` by a moment matrix
`a`. -/
@[expose] def tildeSMat {n : ℕ} (S a : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ S i j * a i j

theorem tildeSMat_def {n : ℕ} (S a : Matrix (Fin n) (Fin n) ℝ) :
    tildeSMat S a = Matrix.of fun i j ↦ S i j * a i j :=
  rfl

@[simp, grind =]
theorem tildeSMat_apply {n : ℕ} (S a : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    tildeSMat S a i j = S i j * a i j :=
  rfl

/-- Weighted quadratic matrix `\tilde{Q} = \mathrm{diag}(R) \tilde{S} \mathrm{diag}(R)` governing
the mean-zero / constant-mode decomposition of the constraint equations. -/
@[expose] noncomputable def tildeQMat {n : ℕ} (K S a : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal (rowSumInvKT K) * tildeSMat S a * Matrix.diagonal (rowSumInvKT K)

theorem tildeQMat_def {n : ℕ} (K S a : Matrix (Fin n) (Fin n) ℝ) :
    tildeQMat K S a =
      Matrix.diagonal (rowSumInvKT K) * tildeSMat S a * Matrix.diagonal (rowSumInvKT K) :=
  rfl

@[simp, grind =]
theorem tildeQMat_apply {n : ℕ} (K S a : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    tildeQMat K S a i j = rowSumInvKT K i * (S i j * a i j) * rowSumInvKT K j := by
  simp [tildeQMat_def, diagonal_mul, mul_diagonal]

/-- Diagonal evaluation `\tilde{Q}_{ii} = R_i^2 α_{ii} a_{ii}` in terms of `sAlpha`. -/
theorem tildeQMat_apply_diag {n : ℕ} (K S a : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    tildeQMat K S a i i = rowSumInvKT K i ^ 2 * sAlpha S i i * a i i := by
  rw [tildeQMat_apply, sAlpha_diag]
  ring

/-- Off-diagonal evaluation `\tilde{Q}_{ij} = -R_i R_j α_{ij} a_{ij}` for `i ≠ j` in terms of
`sAlpha`. -/
theorem tildeQMat_apply_of_ne {n : ℕ} (K S a : Matrix (Fin n) (Fin n) ℝ) {i j : Fin n}
    (hij : i ≠ j) :
    tildeQMat K S a i j = -(rowSumInvKT K i * rowSumInvKT K j * sAlpha S i j * a i j) := by
  rw [tildeQMat_apply, sAlpha_of_ne S hij]
  ring

/-- Positive definiteness of `\tilde{S} = S ⊙ a` for any positive definite `S` and strictly
positive finite-volume Gram moment matrix `a_{ij} = ∑_{x ∈ V} μ(x) ψ_i(x) ψ_j(x)`. -/
theorem posDef_tildeSMat {n : ℕ} {V : Type*} [Fintype V] [Nonempty V]
    {S a : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef)
    {μ : V → ℝ} (hμ : ∀ x, 0 < μ x)
    {ψ : Fin n → V → ℝ} (hψ : ∀ i x, 0 < ψ i x)
    (ha : ∀ i j, a i j = ∑ x : V, μ x * ψ i x * ψ j x) :
    (tildeSMat S a).PosDef := by
  have hdecomp : tildeSMat S a =
      ∑ x : V, μ x • (Matrix.diagonal (fun i ↦ ψ i x) * S * Matrix.diagonal (fun i ↦ ψ i x)) := by
    ext i j
    rw [tildeSMat_apply, ha i j, Matrix.sum_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp only [Matrix.smul_apply, mul_diagonal, diagonal_mul, smul_eq_mul]
    ring
  rw [hdecomp]
  exact posDef_sum Finset.univ_nonempty fun x _ ↦
    PosDef.smul (posDef_diagonal_mul_mul hS fun i ↦ hψ i x) (hμ x)

/-- Positive definiteness of `\tilde{Q} = \mathrm{diag}(R) \tilde{S} \mathrm{diag}(R)` for any
Gram-type moment matrix `a_{ij} = ∑_{x ∈ V} μ(x) ψ_i(x) ψ_j(x)` with strictly positive measure `μ`
and strictly positive weights `ψ`. -/
theorem posDef_tildeQMat {n : ℕ} {V : Type*} [Fintype V] [Nonempty V]
    {K : Matrix (Fin n) (Fin n) ℝ} {P : Fin n → ℝ} {S a : Matrix (Fin n) (Fin n) ℝ}
    (hK : IsCartanDecomposition K P S)
    {μ : V → ℝ} (hμ : ∀ x, 0 < μ x)
    {ψ : Fin n → V → ℝ} (hψ : ∀ i x, 0 < ψ i x)
    (ha : ∀ i j, a i j = ∑ x : V, μ x * ψ i x * ψ j x) :
    (tildeQMat K S a).PosDef :=
  posDef_diagonal_mul_mul (posDef_tildeSMat hK.posDef_S hμ hψ ha) (rowSumInvKT_pos_fin hK)

/-- Invertibility of `det (tildeQMat K S a)` for any strictly positive Gram-type moment matrix `a`.
-/
theorem isUnit_det_tildeQMat {n : ℕ} {V : Type*} [Fintype V] [Nonempty V]
    {K : Matrix (Fin n) (Fin n) ℝ} {P : Fin n → ℝ} {S a : Matrix (Fin n) (Fin n) ℝ}
    (hK : IsCartanDecomposition K P S)
    {μ : V → ℝ} (hμ : ∀ x, 0 < μ x)
    {ψ : Fin n → V → ℝ} (hψ : ∀ i x, 0 < ψ i x)
    (ha : ∀ i j, a i j = ∑ x : V, μ x * ψ i x * ψ j x) :
    IsUnit (tildeQMat K S a).det :=
  (posDef_tildeQMat hK hμ hψ ha).det_pos.ne'.isUnit

/-- Constant-moment evaluation `\tilde{Q}(c 1_{n×n}) = c Q`. -/
@[simp]
theorem tildeQMat_const {n : ℕ} (K S : Matrix (Fin n) (Fin n) ℝ) (c : ℝ) :
    tildeQMat K S (Matrix.of fun _ _ ↦ c) = c • matrixQ K S := by
  ext i j
  rw [tildeQMat_apply, of_apply, Matrix.smul_apply, matrixQ_apply, smul_eq_mul]
  ring

/-- Inverse evaluation `(\tilde{Q}(c 1_{n×n}))⁻¹ = c⁻¹ Q⁻¹` for `c > 0`. -/
theorem inv_tildeQMat_const {n : ℕ} {K : Matrix (Fin n) (Fin n) ℝ} {P : Fin n → ℝ}
    {S : Matrix (Fin n) (Fin n) ℝ} (hK : IsCartanDecomposition K P S) {c : ℝ} (hc : 0 < c) :
    (tildeQMat K S (Matrix.of fun _ _ ↦ c))⁻¹ = c⁻¹ • (matrixQ K S)⁻¹ := by
  rw [tildeQMat_const]
  apply inv_eq_right_inv
  rw [smul_mul_smul_comm, mul_inv_cancel₀ hc.ne', mul_nonsing_inv _ hK.isUnit_det_matrixQ,
    one_smul]

/-- Continuity of `a ↦ tildeQMat K S a` with respect to the entrywise matrix topology. -/
@[continuity, fun_prop]
theorem continuous_tildeQMat {n : ℕ} (K S : Matrix (Fin n) (Fin n) ℝ) :
    Continuous (fun a ↦ tildeQMat K S a) := by
  have hS : Continuous (fun a : Matrix (Fin n) (Fin n) ℝ ↦ tildeSMat S a) :=
    continuous_matrix fun i j ↦ continuous_const.mul (continuous_id.matrix_elem i j)
  exact (continuous_const.matrix_mul hS).matrix_mul continuous_const

/-- Continuity of `a ↦ (tildeQMat K S a)⁻¹` at any constant positive matrix `Matrix.of fun _ _ ↦ c`
(`c > 0`), where its value is `c⁻¹ • (matrixQ K S)⁻¹`. -/
theorem continuousAt_inv_tildeQMat_const {n : ℕ} {K : Matrix (Fin n) (Fin n) ℝ} {P : Fin n → ℝ}
    {S : Matrix (Fin n) (Fin n) ℝ} (hK : IsCartanDecomposition K P S) {c : ℝ} (hc : 0 < c) :
    ContinuousAt (fun a ↦ (tildeQMat K S a)⁻¹) (Matrix.of fun _ _ ↦ c) := by
  refine (continuous_tildeQMat K S).continuousAt.matrix_inv ?_
  rw [tildeQMat_const, det_smul, Fintype.card_fin]
  exact mul_ne_zero (pow_ne_zero n hc.ne') hK.isUnit_det_matrixQ.ne_zero

/-- Entrywise perturbation bounds `((1 - ε) / c) (Q⁻¹)_{ij} < (\tilde{Q}(a)⁻¹)_{ij} <
((1 + ε) / c) (Q⁻¹)_{ij}` for moment matrices `a` sufficiently close to the constant matrix `c > 0`.
-/
theorem eventually_inv_tildeQMat_lt_gt {n : ℕ} {K : Matrix (Fin n) (Fin n) ℝ} {P : Fin n → ℝ}
    {S : Matrix (Fin n) (Fin n) ℝ} (hK : IsCartanDecomposition K P S) {c ε : ℝ} (hc : 0 < c)
    (hε : 0 < ε) :
    ∀ᶠ a in nhds (Matrix.of fun _ _ ↦ c), ∀ i j : Fin n,
      (1 - ε) / c * (matrixQ K S)⁻¹ i j < (tildeQMat K S a)⁻¹ i j ∧
        (tildeQMat K S a)⁻¹ i j < (1 + ε) / c * (matrixQ K S)⁻¹ i j := by
  rw [Filter.eventually_all]
  intro i
  rw [Filter.eventually_all]
  intro j
  have hcont : ContinuousAt (fun a ↦ (tildeQMat K S a)⁻¹ i j) (Matrix.of fun _ _ ↦ c) :=
    (continuous_apply_apply i j).continuousAt.comp (continuousAt_inv_tildeQMat_const hK hc)
  have hval : (tildeQMat K S (Matrix.of fun _ _ ↦ c))⁻¹ i j = c⁻¹ * (matrixQ K S)⁻¹ i j := by
    rw [inv_tildeQMat_const hK hc, Matrix.smul_apply, smul_eq_mul]
  have hQpos : 0 < (matrixQ K S)⁻¹ i j := inv_matrixQ_apply_pos hK i j
  have hdiv : 0 < ε / c * (matrixQ K S)⁻¹ i j := by positivity
  have hlo : (1 - ε) / c * (matrixQ K S)⁻¹ i j < (tildeQMat K S (Matrix.of fun _ _ ↦ c))⁻¹ i j := by
    rw [hval]
    have hrewrite : (1 - ε) / c * (matrixQ K S)⁻¹ i j =
        c⁻¹ * (matrixQ K S)⁻¹ i j - ε / c * (matrixQ K S)⁻¹ i j := by ring
    linarith
  have hhi : (tildeQMat K S (Matrix.of fun _ _ ↦ c))⁻¹ i j < (1 + ε) / c * (matrixQ K S)⁻¹ i j := by
    rw [hval]
    have hrewrite : (1 + ε) / c * (matrixQ K S)⁻¹ i j =
        c⁻¹ * (matrixQ K S)⁻¹ i j + ε / c * (matrixQ K S)⁻¹ i j := by ring
    linarith
  exact hcont.eventually (Ioo_mem_nhds hlo hhi)

/-! ### Coercivity eigenvalue bound for `matrixA` -/

/-- Smallest eigenvalue `γ > 0` of the positive definite matrix `matrixA P S` for `0 < n`. -/
@[expose] noncomputable def minEigenvalueA {n : ℕ} (hn : 0 < n) {K : Matrix (Fin n) (Fin n) ℝ}
    {P : Fin n → ℝ} {S : Matrix (Fin n) (Fin n) ℝ} (hK : IsCartanDecomposition K P S) : ℝ :=
  Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩)
    hK.posDef_matrixA.isHermitian.eigenvalues

theorem minEigenvalueA_def {n : ℕ} (hn : 0 < n) {K : Matrix (Fin n) (Fin n) ℝ} {P : Fin n → ℝ}
    {S : Matrix (Fin n) (Fin n) ℝ} (hK : IsCartanDecomposition K P S) :
    minEigenvalueA hn hK =
      Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩)
        hK.posDef_matrixA.isHermitian.eigenvalues :=
  rfl

/-- Strict positivity `0 < minEigenvalueA hn hK` of the smallest eigenvalue of `matrixA P S`. -/
theorem minEigenvalueA_pos {n : ℕ} (hn : 0 < n) {K : Matrix (Fin n) (Fin n) ℝ} {P : Fin n → ℝ}
    {S : Matrix (Fin n) (Fin n) ℝ} (hK : IsCartanDecomposition K P S) :
    0 < minEigenvalueA hn hK :=
  (Finset.lt_inf'_iff _).mpr fun i _ ↦ hK.posDef_matrixA.eigenvalues_pos i

/-- Lower bound `minEigenvalueA hn hK ≤ λ_i(A)` for every indexed eigenvalue of `matrixA P S`. -/
theorem minEigenvalueA_le_eigenvalues {n : ℕ} (hn : 0 < n) {K : Matrix (Fin n) (Fin n) ℝ}
    {P : Fin n → ℝ} {S : Matrix (Fin n) (Fin n) ℝ} (hK : IsCartanDecomposition K P S)
    (i : Fin n) :
    minEigenvalueA hn hK ≤ hK.posDef_matrixA.isHermitian.eigenvalues i :=
  Finset.inf'_le _ (Finset.mem_univ i)

/-- Attainment of `minEigenvalueA hn hK` by an indexed eigenvalue of `matrixA P S`. -/
theorem exists_eigenvalues_eq_minEigenvalueA {n : ℕ} (hn : 0 < n) {K : Matrix (Fin n) (Fin n) ℝ}
    {P : Fin n → ℝ} {S : Matrix (Fin n) (Fin n) ℝ} (hK : IsCartanDecomposition K P S) :
    ∃ i : Fin n, hK.posDef_matrixA.isHermitian.eigenvalues i = minEigenvalueA hn hK := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩)
    hK.posDef_matrixA.isHermitian.eigenvalues
  exact ⟨i, hi.symm⟩

/-- Characterization of `minEigenvalueA hn hK` as the least element of the real spectrum of
`matrixA P S`. -/
theorem isLeast_spectrum_minEigenvalueA {n : ℕ} (hn : 0 < n) {K : Matrix (Fin n) (Fin n) ℝ}
    {P : Fin n → ℝ} {S : Matrix (Fin n) (Fin n) ℝ} (hK : IsCartanDecomposition K P S) :
    IsLeast (spectrum ℝ (matrixA P S)) (minEigenvalueA hn hK) := by
  rw [hK.posDef_matrixA.isHermitian.spectrum_real_eq_range_eigenvalues]
  refine ⟨?_, ?_⟩
  · obtain ⟨i, hi⟩ := exists_eigenvalues_eq_minEigenvalueA hn hK
    exact ⟨i, hi⟩
  · rintro _ ⟨i, rfl⟩
    exact minEigenvalueA_le_eigenvalues hn hK i

/-- Rayleigh-quotient coercivity inequality `γ ∑_i x_i² ≤ xᵀ A x` for the smallest eigenvalue
`γ = minEigenvalueA hn hK` of `matrixA P S`. -/
theorem minEigenvalueA_mul_sum_sq_le {n : ℕ} (hn : 0 < n) {K : Matrix (Fin n) (Fin n) ℝ}
    {P : Fin n → ℝ} {S : Matrix (Fin n) (Fin n) ℝ} (hK : IsCartanDecomposition K P S)
    (x : Fin n → ℝ) :
    minEigenvalueA hn hK * ∑ i, x i ^ 2 ≤ dotProduct x ((matrixA P S).mulVec x) := by
  let hA := hK.posDef_matrixA.isHermitian
  let U : Matrix (Fin n) (Fin n) ℝ := hA.eigenvectorUnitary
  let z : Fin n → ℝ := Uᵀ.mulVec x
  have hU_mul : U * Uᵀ = 1 := by
    simpa only [U, Unitary.coe_star, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_mul_star_self hA.eigenvectorUnitary
  have hz_eq : x ᵥ* U = z := by
    ext j
    simp [z, vecMul, mulVec, dotProduct_comm]
  have hnorm : ∑ i, x i ^ 2 = ∑ j, z j ^ 2 := by
    have hdot : dotProduct x x = dotProduct z z := by
      calc
        dotProduct x x = dotProduct x ((U * Uᵀ).mulVec x) := by rw [hU_mul, one_mulVec]
        _ = dotProduct (x ᵥ* U) (Uᵀ.mulVec x) := by rw [← mulVec_mulVec, dotProduct_mulVec]
        _ = dotProduct z z := by rw [hz_eq]
    simpa only [dotProduct, sq] using hdot
  have hquad : dotProduct x ((matrixA P S).mulVec x) = ∑ j, hA.eigenvalues j * z j ^ 2 := by
    have hspec : matrixA P S = U * Matrix.diagonal hA.eigenvalues * Uᵀ := by
      simpa only [U, Unitary.conjStarAlgAut_apply, Unitary.coe_star, RCLike.ofReal_real_eq_id,
        Function.id_comp, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
        hA.spectral_theorem
    have hstep1 : dotProduct x ((matrixA P S).mulVec x) =
        dotProduct x ((U * (Matrix.diagonal hA.eigenvalues * Uᵀ)).mulVec x) := by
      conv_lhs => rw [hspec]
      rw [mul_assoc]
    calc
      dotProduct x ((matrixA P S).mulVec x)
        = dotProduct x ((U * (Matrix.diagonal hA.eigenvalues * Uᵀ)).mulVec x) := hstep1
      _ = dotProduct (x ᵥ* U) ((Matrix.diagonal hA.eigenvalues).mulVec (Uᵀ.mulVec x)) := by
          rw [← mulVec_mulVec, dotProduct_mulVec, ← mulVec_mulVec]
      _ = dotProduct z ((Matrix.diagonal hA.eigenvalues).mulVec z) := by rw [hz_eq]
      _ = ∑ j, hA.eigenvalues j * z j ^ 2 := by
          simp only [dotProduct, mulVec_diagonal]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          ring
  rw [hnorm, hquad, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  exact mul_le_mul_of_nonneg_right (minEigenvalueA_le_eigenvalues hn hK j) (sq_nonneg (z j))

/-! ### Concrete Cartan matrix witnesses (`A₁` and non-symmetric `B₂`) -/

/-- Rank-1 Cartan matrix `(2)` of the simple Lie algebra `\mathfrak{sl}_2` (type `A₁`). -/
@[expose] def cartanA1 : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 2

theorem cartanA1_def : cartanA1 = Matrix.of fun _ _ ↦ 2 := rfl

/-- `cartanA1` satisfies `IsCartanDecomposition` with `P = (1)` and `S = cartanA1`. -/
theorem isCartanDecomposition_cartanA1 :
    IsCartanDecomposition cartanA1 (fun _ ↦ 1) cartanA1 := by
  have hdiag : cartanA1 = Matrix.diagonal (fun _ : Fin 1 ↦ (2 : ℝ)) := by
    ext i j; fin_cases i; fin_cases j; simp [cartanA1]
  have hinv : cartanA1⁻¹ = Matrix.of fun _ _ ↦ (2⁻¹ : ℝ) := by
    apply inv_eq_right_inv
    ext i j; fin_cases i; fin_cases j; norm_num [cartanA1, Matrix.mul_apply]
  refine ⟨?_, fun _ ↦ zero_lt_one, hdiag ▸ PosDef.diagonal fun _ ↦ by norm_num, ?_, ?_, ?_⟩
  · ext i j; fin_cases i; fin_cases j; simp [cartanA1]
  · intro i; fin_cases i; norm_num [cartanA1]
  · intro i j hij; exact absurd (Subsingleton.elim i j) hij
  · intro i j; rw [hinv]; norm_num

/-- Rank-2 non-symmetric Cartan matrix `[[2, -2], [-1, 2]]` of the simple Lie algebra
`\mathfrak{so}_5` (type `B₂`). -/
@[expose] def cartanB2 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, -2], ![-1, 2]]

theorem cartanB2_def : cartanB2 = Matrix.of ![![2, -2], ![-1, 2]] := rfl

/-- Diagonal symmetrizing weights `P = (1, 2)` for the non-symmetric Cartan matrix `cartanB2`. -/
@[expose] def diagPB2 : Fin 2 → ℝ := ![1, 2]

theorem diagPB2_def : diagPB2 = ![1, 2] := rfl

/-- Symmetric positive-definite factor `S = [[2, -1], [-1, 1]]` satisfying
`cartanB2ᵀ = \mathrm{diag}(diagPB2) * symSB2`. -/
@[expose] def symSB2 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, -1], ![-1, 1]]

theorem symSB2_def : symSB2 = Matrix.of ![![2, -1], ![-1, 1]] := rfl

/-- `cartanB2` is genuinely non-symmetric (`cartanB2 0 1 = -2 ≠ -1 = cartanB2 1 0`). -/
theorem not_isSymm_cartanB2 : ¬ cartanB2.IsSymm := by
  intro hsymm
  have h01 : cartanB2 1 0 = cartanB2 0 1 := hsymm.apply 0 1
  norm_num [cartanB2] at h01

/-- The rank-2 non-symmetric `B₂` Cartan matrix `cartanB2` satisfies `IsCartanDecomposition` with
`diagPB2 = (1, 2)` and `symSB2 = [[2, -1], [-1, 1]]`. -/
theorem isCartanDecomposition_cartanB2 :
    IsCartanDecomposition cartanB2 diagPB2 symSB2 := by
  have hinv : symSB2⁻¹ = Matrix.of ![![1, 1], ![1, 2]] := by
    apply inv_eq_right_inv
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [symSB2, Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [cartanB2, diagPB2, symSB2, diagonal_mul]
  · intro i; fin_cases i <;> norm_num [diagPB2]
  · refine PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
    · rw [isHermitian_iff_isSymm]
      ext i j; fin_cases i <;> fin_cases j <;> norm_num [symSB2]
    · have hform : star x ⬝ᵥ symSB2 *ᵥ x = x 0 ^ 2 + (x 0 - x 1) ^ 2 := by
        simp only [dotProduct, mulVec, Fin.sum_univ_two, Pi.star_apply, star_trivial, symSB2,
          of_apply, cons_val_zero, cons_val_one]
        ring
      rw [hform]
      by_cases hx0 : x 0 = 0
      · have hx1 : x 1 ≠ 0 := fun hx1 ↦ hx (by ext i; fin_cases i <;> assumption)
        have hsq : 0 < x 1 ^ 2 := sq_pos_of_ne_zero hx1
        nlinarith
      · have hsq : 0 < x 0 ^ 2 := sq_pos_of_ne_zero hx0
        nlinarith [sq_nonneg (x 0 - x 1)]
  · intro i; fin_cases i <;> norm_num [symSB2]
  · intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · norm_num [symSB2]
    · norm_num [symSB2]
    · exact absurd rfl hij
  · intro i j; rw [hinv]; fin_cases i <;> fin_cases j <;> norm_num

end arxiv_2203_08747

end Papers
