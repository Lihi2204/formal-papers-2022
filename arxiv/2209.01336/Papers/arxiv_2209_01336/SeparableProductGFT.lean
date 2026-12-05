module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cheng Cheng, Yang Chen, Jeon Yu Lee, Qiyu
   Sun, "Graph Fourier transforms on directed product graphs", arXiv:2209.01336 (v1),
   https://arxiv.org/abs/2209.01336. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_01336.Defs
public import Papers.arxiv_2209_01336.CartesianProductGFT

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import PaperLib.Combinatorics.Digraph.RootedForest

/-!
# Separable Kronecker-Product GFT $\mathcal{F}_\otimes$ on Directed Product Graphs

Formalizes the separable Kronecker-product graph Fourier transform theory and Appendix  of
Cheng, Chen, Lee, and Sun
(`arXiv:2209.01336v1`), including Kronecker orthogonality, exact inversion and Parseval identities
for $\mathcal{F}_\otimes$, mixed Kronecker matrix-vector formulas and directional algorithm
correctness, bandlimiting approximation bounds, and a concrete non-vacuity witness on the box
product of two
directed two-vertex paths.

## Main declarations

* `kronecker_transpose_mul_self`, `kronecker_mul_transpose_self`: Kronecker orthogonality.
* `invGftKron_gftKron`, `l2Norm_gftKron_sq`, `l2Norm_gftKron`, `l2Norm_gftKron_finAppend`: exact
  inversion and Parseval identities for $\mathcal{F}_\otimes$.
* `gftKron_vec`, `invGftKron_vec`, `algGftKron_spec`, `algInvGftKron_spec`, `lowFreqKron_vec`:
  mixed Kronecker matrix-vector representations, correctness of directional Algorithms
   and , and the matrix bandlimiting
  formula .
* `l2Norm_kronecker_one_mulVec_sq`, `l2Norm_transpose_kronecker_one_mulVec_sq`,
  `l2Norm_one_kronecker_mulVec_sq`, `l2Norm_one_kronecker_transpose_mulVec_sq`: Kronecker spectral
  norm-squared formulas (Appendix ).
* `kronFreqSum_le_of_notMem_kronLowFreqSet`, `kronLowFreqSet_full`, `lowFreqKron_univ`,
  `lowFreqKron_full`, `l2Norm_sub_lowFreqKron_le_of_bound_mul`, `l2Norm_sub_lowFreqKron_le_mul`,
  `l2Norm_sub_lowFreqKron_le`, `l2Norm_sub_lowFreqKron_le_digraph_mul`,
  `l2Norm_sub_lowFreqKron_le_digraph`, `l2Norm_sub_lowFreqKron_le_digraph_asc`: bandlimiting
  approximation bounds.
* `exists_nonvacuous_gft2approximation_witness`: non-vacuity witness on the directed path box
  product `(Digraph.orientedPath 2).boxProd (Digraph.orientedPath 2)`.

## Source correspondence

Formalizes  (Definitions ,
, eq. , Algorithms  and
, Theorem ), eq.
, and Appendix  of `arXiv:2209.01336v1`.

## Formalization notes

See `README.md` for formalization notes.
-/

public section

namespace Papers.arxiv_2209_01336

open scoped Kronecker Matrix

/-! ### 1. Kronecker Orthogonality, Inversion, and Parseval Identities -/

section OrthogonalityInversionParseval

/-- Kronecker product of matrices with orthonormal columns has orthonormal columns. -/
theorem kronecker_transpose_mul_self {V₁ V₂ ι₁ ι₂ R : Type*} [CommSemiring R]
    [Fintype V₁] [Fintype V₂] [DecidableEq ι₁] [DecidableEq ι₂]
    {Q₁ : Matrix V₁ ι₁ R} {Q₂ : Matrix V₂ ι₂ R}
    (hQ₁ : Q₁ᵀ * Q₁ = 1) (hQ₂ : Q₂ᵀ * Q₂ = 1) :
    (Q₁ ⊗ₖ Q₂)ᵀ * (Q₁ ⊗ₖ Q₂) = 1 := by
  rw [Matrix.transpose_kronecker, ← Matrix.mul_kronecker_mul, hQ₁, hQ₂, Matrix.one_kronecker_one]

/-- Kronecker product of matrices with orthonormal rows has orthonormal rows. -/
theorem kronecker_mul_transpose_self {V₁ V₂ ι₁ ι₂ R : Type*} [CommSemiring R]
    [Fintype ι₁] [Fintype ι₂] [DecidableEq V₁] [DecidableEq V₂]
    {Q₁ : Matrix V₁ ι₁ R} {Q₂ : Matrix V₂ ι₂ R}
    (hQ₁ : Q₁ * Q₁ᵀ = 1) (hQ₂ : Q₂ * Q₂ᵀ = 1) :
    (Q₁ ⊗ₖ Q₂) * (Q₁ ⊗ₖ Q₂)ᵀ = 1 := by
  rw [Matrix.transpose_kronecker, ← Matrix.mul_kronecker_mul, hQ₁, hQ₂, Matrix.one_kronecker_one]

/-- Exact inversion `invGftKron D₁ D₂ (gftKron D₁ D₂ x) = x` for $\mathcal{F}_\otimes$. -/
theorem invGftKron_gftKron {V₁ V₂ ι₁ ι₂ : Type*} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂] [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₁] [DecidableEq ι₂]
    {D₁ : MatrixSVD V₁ ι₁} {D₂ : MatrixSVD V₂ ι₂}
    {L₁ : Matrix V₁ V₁ ℝ} {L₂ : Matrix V₂ V₂ ℝ}
    (hD₁ : D₁.IsOrthoSVD L₁) (hD₂ : D₂.IsOrthoSVD L₂) (x : V₁ × V₂ → ℝ) :
    invGftKron D₁ D₂ (gftKron D₁ D₂ x) = x := by
  rw [MatrixSVD.isOrthoSVD_def] at hD₁ hD₂
  rw [invGftKron_def, gftKron_def]
  exact svdInvGFT_svdGFT
    (kronecker_mul_transpose_self hD₁.2.1 hD₂.2.1)
    (kronecker_mul_transpose_self hD₁.2.2.2.1 hD₂.2.2.2.1) x

/-- Parseval's identity in squared $\ell_2$-norm form for $\mathcal{F}_\otimes$. -/
theorem l2Norm_gftKron_sq {V₁ V₂ ι₁ ι₂ : Type*} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂] [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₁] [DecidableEq ι₂]
    {D₁ : MatrixSVD V₁ ι₁} {D₂ : MatrixSVD V₂ ι₂}
    {L₁ : Matrix V₁ V₁ ℝ} {L₂ : Matrix V₂ V₂ ℝ}
    (hD₁ : D₁.IsOrthoSVD L₁) (hD₂ : D₂.IsOrthoSVD L₂) (x : V₁ × V₂ → ℝ) :
    l2Norm (gftKron D₁ D₂ x).1 ^ 2 + l2Norm (gftKron D₁ D₂ x).2 ^ 2 = l2Norm x ^ 2 := by
  rw [MatrixSVD.isOrthoSVD_def] at hD₁ hD₂
  rw [gftKron_def]
  exact l2Norm_svdGFT_sq
    (kronecker_mul_transpose_self hD₁.2.1 hD₂.2.1)
    (kronecker_mul_transpose_self hD₁.2.2.2.1 hD₂.2.2.2.1) x

/-- Parseval's identity `‖gftKron D₁ D₂ x‖₂ = ‖x‖₂` for $\mathcal{F}_\otimes$. -/
theorem l2Norm_gftKron {V₁ V₂ ι₁ ι₂ : Type*} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂] [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₁] [DecidableEq ι₂]
    {D₁ : MatrixSVD V₁ ι₁} {D₂ : MatrixSVD V₂ ι₂}
    {L₁ : Matrix V₁ V₁ ℝ} {L₂ : Matrix V₂ V₂ ℝ}
    (hD₁ : D₁.IsOrthoSVD L₁) (hD₂ : D₂.IsOrthoSVD L₂) (x : V₁ × V₂ → ℝ) :
    l2Norm (Sum.elim (gftKron D₁ D₂ x).1 (gftKron D₁ D₂ x).2) = l2Norm x := by
  rw [MatrixSVD.isOrthoSVD_def] at hD₁ hD₂
  rw [gftKron_def]
  exact l2Norm_svdGFT
    (kronecker_mul_transpose_self hD₁.2.1 hD₂.2.1)
    (kronecker_mul_transpose_self hD₁.2.2.2.1 hD₂.2.2.2.1) x

/-- Stacked `Fin (N₁ * N₂ + N₁ * N₂) → ℝ` Parseval identity for $\mathcal{F}_\otimes$. -/
theorem l2Norm_gftKron_finAppend {V₁ V₂ : Type*} {N₁ N₂ : ℕ} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂] {D₁ : MatrixSVD V₁ (Fin N₁)}
    {D₂ : MatrixSVD V₂ (Fin N₂)} {L₁ : Matrix V₁ V₁ ℝ} {L₂ : Matrix V₂ V₂ ℝ}
    (hD₁ : D₁.IsOrthoSVD L₁) (hD₂ : D₂.IsOrthoSVD L₂) (x : V₁ × V₂ → ℝ) :
    l2Norm (Fin.append ((gftKron D₁ D₂ x).1 ∘ finProdFinEquiv.symm)
      ((gftKron D₁ D₂ x).2 ∘ finProdFinEquiv.symm)) = l2Norm x := by
  have h1 : l2Norm ((gftKron D₁ D₂ x).1 ∘ finProdFinEquiv.symm) ^ 2 =
      l2Norm (gftKron D₁ D₂ x).1 ^ 2 := by
    rw [l2Norm_sq, l2Norm_sq]
    exact Equiv.sum_comp finProdFinEquiv.symm (fun p ↦ (gftKron D₁ D₂ x).1 p ^ 2)
  have h2 : l2Norm ((gftKron D₁ D₂ x).2 ∘ finProdFinEquiv.symm) ^ 2 =
      l2Norm (gftKron D₁ D₂ x).2 ^ 2 := by
    rw [l2Norm_sq, l2Norm_sq]
    exact Equiv.sum_comp finProdFinEquiv.symm (fun p ↦ (gftKron D₁ D₂ x).2 p ^ 2)
  rw [l2Norm_finAppend, h1, h2, l2Norm_gftKron_sq hD₁ hD₂ x, Real.sqrt_sq (l2Norm_nonneg x)]

end OrthogonalityInversionParseval

/-! ### 2. Mixed Kronecker Formulas and Directional Algorithms -/

section VectorizedAlgorithms

private lemma vecMulVec_kronecker_mulVec_vec {V₁ V₂ ι₁ ι₂ : Type*} [Fintype V₁] [Fintype V₂]
    (Q₁ : Matrix V₁ ι₁ ℝ) (Q₂ : Matrix V₂ ι₂ ℝ) (p : ι₁ × ι₂) (X : Matrix V₂ V₁ ℝ) :
    Matrix.vecMulVec (fun uv : V₁ × V₂ ↦ (Q₁ ⊗ₖ Q₂) uv p)
        (fun uv : V₁ × V₂ ↦ (Q₁ ⊗ₖ Q₂) uv p) *ᵥ X.vec =
      (((fun j ↦ Q₂ j p.2) ⬝ᵥ (X *ᵥ fun i ↦ Q₁ i p.1)) •
        Matrix.vecMulVec (fun j ↦ Q₂ j p.2) (fun i ↦ Q₁ i p.1)).vec := by
  ext ⟨a, b⟩
  simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Matrix.kroneckerMap_apply,
    Matrix.vec, Matrix.smul_apply, smul_eq_mul, Fintype.sum_prod_type]
  conv_lhs => rw [Finset.sum_comm]
  simp only [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Mixed Kronecker matrix-vector formula for $\mathcal{F}_\otimes$ applied to `X.vec`. -/
theorem gftKron_vec {V₁ V₂ ι₁ ι₂ : Type*} [Fintype V₁] [Fintype V₂]
    (D₁ : MatrixSVD V₁ ι₁) (D₂ : MatrixSVD V₂ ι₂) (X : Matrix V₂ V₁ ℝ) :
    gftKron D₁ D₂ X.vec =
      (((1 / 2 : ℝ) • (D₂.Uᵀ * X * D₁.U + D₂.Vᵀ * X * D₁.V)).vec,
        ((1 / 2 : ℝ) • (D₂.Uᵀ * X * D₁.U - D₂.Vᵀ * X * D₁.V)).vec) := by
  rw [gftKron_def, svdGFT_def]
  have hU : (D₁.U ⊗ₖ D₂.U)ᵀ *ᵥ X.vec = (D₂.Uᵀ * X * D₁.U).vec := by
    rw [Matrix.transpose_kronecker, Matrix.kronecker_mulVec_vec, Matrix.transpose_transpose]
  have hV : (D₁.V ⊗ₖ D₂.V)ᵀ *ᵥ X.vec = (D₂.Vᵀ * X * D₁.V).vec := by
    rw [Matrix.transpose_kronecker, Matrix.kronecker_mulVec_vec, Matrix.transpose_transpose]
  ext p
  · simp only [Matrix.transpose_add, Matrix.add_mulVec, hU, hV, ← Matrix.vec_add,
      ← Matrix.vec_smul]
  · simp only [Matrix.transpose_sub, Matrix.sub_mulVec, hU, hV, ← Matrix.vec_sub,
      ← Matrix.vec_smul]

/-- Mixed Kronecker matrix-vector formula for $\mathcal{F}_\otimes^{-1}$ applied to vectorized
spectral coefficients `(Z₁.vec, Z₂.vec)`. -/
theorem invGftKron_vec {V₁ V₂ ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (D₁ : MatrixSVD V₁ ι₁) (D₂ : MatrixSVD V₂ ι₂) (Z₁ Z₂ : Matrix ι₂ ι₁ ℝ) :
    invGftKron D₁ D₂ (Z₁.vec, Z₂.vec) =
      ((1 / 2 : ℝ) • (D₂.U * (Z₁ + Z₂) * D₁.Uᵀ + D₂.V * (Z₁ - Z₂) * D₁.Vᵀ)).vec := by
  rw [invGftKron_def, svdInvGFT_def]
  dsimp only
  rw [← Matrix.vec_add, ← Matrix.vec_sub, Matrix.kronecker_mulVec_vec, Matrix.kronecker_mulVec_vec,
    ← Matrix.vec_add, ← Matrix.vec_smul]

/-- Correctness of the directional forward GFT algorithm `algGftKron`.
-/
theorem algGftKron_spec {V₁ V₂ ι₁ ι₂ : Type*} [Fintype V₁] [Fintype V₂]
    (D₁ : MatrixSVD V₁ ι₁) (D₂ : MatrixSVD V₂ ι₂) (X : Matrix V₂ V₁ ℝ) :
    ((algGftKron D₁ D₂ X).1.vec, (algGftKron D₁ D₂ X).2.vec) = gftKron D₁ D₂ X.vec := by
  rw [algGftKron_def, gftKron_vec]
  simp only [Matrix.mul_assoc]

/-- Correctness of the directional inverse GFT algorithm `algInvGftKron`. -/
theorem algInvGftKron_spec {V₁ V₂ ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (D₁ : MatrixSVD V₁ ι₁) (D₂ : MatrixSVD V₂ ι₂) (z : (ι₁ × ι₂ → ℝ) × (ι₁ × ι₂ → ℝ)) :
    (algInvGftKron D₁ D₂ z).vec = invGftKron D₁ D₂ z := by
  let Z₁ := (Matrix.vecLinearEquiv ℝ ι₂ ι₁).symm z.1
  let Z₂ := (Matrix.vecLinearEquiv ℝ ι₂ ι₁).symm z.2
  have h₁ : Z₁.vec = z.1 := by
    rw [← Matrix.coe_vecLinearEquiv (R := ℝ) (m := ι₂) (n := ι₁)]
    exact (Matrix.vecLinearEquiv ℝ ι₂ ι₁).apply_symm_apply z.1
  have h₂ : Z₂.vec = z.2 := by
    rw [← Matrix.coe_vecLinearEquiv (R := ℝ) (m := ι₂) (n := ι₁)]
    exact (Matrix.vecLinearEquiv ℝ ι₂ ι₁).apply_symm_apply z.2
  have hz : z = (Z₁.vec, Z₂.vec) := Prod.ext h₁.symm h₂.symm
  rw [algInvGftKron_def]
  dsimp only
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← invGftKron_vec, ← hz]

/-- Directional matrix formula for the low-frequency component $\mathbf{x}_{M,\otimes}$ applied to
a vectorized matrix signal `X.vec`. -/
theorem lowFreqKron_vec {V₁ V₂ ι₁ ι₂ : Type*} [Fintype V₁] [Fintype V₂]
    (D₁ : MatrixSVD V₁ ι₁) (D₂ : MatrixSVD V₂ ι₂) (S : Finset (ι₁ × ι₂))
    (X : Matrix V₂ V₁ ℝ) :
    lowFreqKron D₁ D₂ S X.vec =
      ((1 / 2 : ℝ) • ∑ p ∈ S,
        (((fun j ↦ D₂.U j p.2) ⬝ᵥ (X *ᵥ fun i ↦ D₁.U i p.1)) •
            Matrix.vecMulVec (fun j ↦ D₂.U j p.2) (fun i ↦ D₁.U i p.1) +
          ((fun j ↦ D₂.V j p.2) ⬝ᵥ (X *ᵥ fun i ↦ D₁.V i p.1)) •
            Matrix.vecMulVec (fun j ↦ D₂.V j p.2) (fun i ↦ D₁.V i p.1))).vec := by
  rw [lowFreqKron_def, Matrix.vec_smul, Matrix.vec_sum]
  refine congrArg ((1 / 2 : ℝ) • ·) (Finset.sum_congr rfl fun p _ ↦ ?_)
  rw [Matrix.vec_add, vecMulVec_kronecker_mulVec_vec, vecMulVec_kronecker_mulVec_vec]

end VectorizedAlgorithms

/-! ### 3. Kronecker Spectral Norm-Squared Identities and Theorem 3.2 (Appendix B) -/

section BandlimitingTheorem32

private lemma isOrthoSVD_transpose {V ι : Type*} [Fintype V] [DecidableEq V]
    [Fintype ι] [DecidableEq ι] {D : MatrixSVD V ι} {L : Matrix V V ℝ}
    (hD : D.IsOrthoSVD L) :
    (⟨D.V, D.s, D.U⟩ : MatrixSVD V ι).IsOrthoSVD Lᵀ := by
  rw [MatrixSVD.isOrthoSVD_def] at hD ⊢
  rcases hD with ⟨hUtU, hUUt, hVtV, hVVt, hs_nn, hL⟩
  refine ⟨hVtV, hVVt, hUtU, hUUt, hs_nn, ?_⟩
  rw [hL, MatrixSVD.eval_def, MatrixSVD.eval_def, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.diagonal_transpose, Matrix.mul_assoc]

private lemma isOrthoSVD_kronecker_one {V₁ V₂ ι₁ ι₂ : Type*}
    [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂]
    [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₁] [DecidableEq ι₂]
    {D₁ : MatrixSVD V₁ ι₁} {L₁ : Matrix V₁ V₁ ℝ} (hD₁ : D₁.IsOrthoSVD L₁)
    {Q₂ : Matrix V₂ ι₂ ℝ} (hQ₂t : Q₂ᵀ * Q₂ = 1) (hQ₂ : Q₂ * Q₂ᵀ = 1) :
    (⟨D₁.U ⊗ₖ Q₂, fun p ↦ D₁.s p.1, D₁.V ⊗ₖ Q₂⟩ : MatrixSVD (V₁ × V₂) (ι₁ × ι₂)).IsOrthoSVD
      (L₁ ⊗ₖ (1 : Matrix V₂ V₂ ℝ)) := by
  rw [MatrixSVD.isOrthoSVD_def] at hD₁ ⊢
  rcases hD₁ with ⟨hU₁t, hU₁, hV₁t, hV₁, hs₁, hL₁⟩
  refine ⟨kronecker_transpose_mul_self hU₁t hQ₂t, kronecker_mul_transpose_self hU₁ hQ₂,
    kronecker_transpose_mul_self hV₁t hQ₂t, kronecker_mul_transpose_self hV₁ hQ₂,
    fun p ↦ hs₁ p.1, ?_⟩
  have hdiag : Matrix.diagonal (fun p : ι₁ × ι₂ ↦ D₁.s p.1) =
      Matrix.diagonal D₁.s ⊗ₖ (1 : Matrix ι₂ ι₂ ℝ) := by
    ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
    simp only [Matrix.diagonal_apply, Matrix.kronecker_apply, Matrix.one_apply, Prod.mk.injEq]
    by_cases h₁ : a₁ = b₁ <;> by_cases h₂ : a₂ = b₂ <;> simp [h₁, h₂]
  rw [MatrixSVD.eval_def, hdiag, Matrix.transpose_kronecker, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul, Matrix.mul_one, hQ₂, ← MatrixSVD.eval_def, ← hL₁]

private lemma isOrthoSVD_one_kronecker {V₁ V₂ ι₁ ι₂ : Type*}
    [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂]
    [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₁] [DecidableEq ι₂]
    {Q₁ : Matrix V₁ ι₁ ℝ} (hQ₁t : Q₁ᵀ * Q₁ = 1) (hQ₁ : Q₁ * Q₁ᵀ = 1)
    {D₂ : MatrixSVD V₂ ι₂} {L₂ : Matrix V₂ V₂ ℝ} (hD₂ : D₂.IsOrthoSVD L₂) :
    (⟨Q₁ ⊗ₖ D₂.U, fun p ↦ D₂.s p.2, Q₁ ⊗ₖ D₂.V⟩ : MatrixSVD (V₁ × V₂) (ι₁ × ι₂)).IsOrthoSVD
      ((1 : Matrix V₁ V₁ ℝ) ⊗ₖ L₂) := by
  rw [MatrixSVD.isOrthoSVD_def] at hD₂ ⊢
  rcases hD₂ with ⟨hU₂t, hU₂, hV₂t, hV₂, hs₂, hL₂⟩
  refine ⟨kronecker_transpose_mul_self hQ₁t hU₂t, kronecker_mul_transpose_self hQ₁ hU₂,
    kronecker_transpose_mul_self hQ₁t hV₂t, kronecker_mul_transpose_self hQ₁ hV₂,
    fun p ↦ hs₂ p.2, ?_⟩
  have hdiag : Matrix.diagonal (fun p : ι₁ × ι₂ ↦ D₂.s p.2) =
      (1 : Matrix ι₁ ι₁ ℝ) ⊗ₖ Matrix.diagonal D₂.s := by
    ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
    simp only [Matrix.diagonal_apply, Matrix.kronecker_apply, Matrix.one_apply, Prod.mk.injEq]
    by_cases h₁ : a₁ = b₁ <;> by_cases h₂ : a₂ = b₂ <;> simp [h₁, h₂]
  rw [MatrixSVD.eval_def, hdiag, Matrix.transpose_kronecker, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul, Matrix.mul_one, hQ₁, ← MatrixSVD.eval_def, ← hL₂]

/-- Spectral norm-squared identity for `(L₁ ⊗ₖ 1) *ᵥ x` (Appendix ). -/
theorem l2Norm_kronecker_one_mulVec_sq {V₁ V₂ ι₁ ι₂ : Type*}
    [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂]
    [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₁] [DecidableEq ι₂]
    {D₁ : MatrixSVD V₁ ι₁} {D₂ : MatrixSVD V₂ ι₂}
    {L₁ : Matrix V₁ V₁ ℝ} {L₂ : Matrix V₂ V₂ ℝ}
    (hD₁ : D₁.IsOrthoSVD L₁) (hD₂ : D₂.IsOrthoSVD L₂) (x : V₁ × V₂ → ℝ) :
    l2Norm ((L₁ ⊗ₖ (1 : Matrix V₂ V₂ ℝ)) *ᵥ x) ^ 2 =
      ∑ p : ι₁ × ι₂, D₁.s p.1 ^ 2 * ((fun uv ↦ (D₁.V ⊗ₖ D₂.V) uv p) ⬝ᵥ x) ^ 2 := by
  have hD₂' := (MatrixSVD.isOrthoSVD_def D₂ L₂).mp hD₂
  exact (isOrthoSVD_kronecker_one hD₁ hD₂'.2.2.1 hD₂'.2.2.2.1).l2Norm_mulVec_sq x

/-- Spectral norm-squared identity for `(L₁ᵀ ⊗ₖ 1) *ᵥ x` (Appendix ). -/
theorem l2Norm_transpose_kronecker_one_mulVec_sq {V₁ V₂ ι₁ ι₂ : Type*}
    [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂]
    [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₁] [DecidableEq ι₂]
    {D₁ : MatrixSVD V₁ ι₁} {D₂ : MatrixSVD V₂ ι₂}
    {L₁ : Matrix V₁ V₁ ℝ} {L₂ : Matrix V₂ V₂ ℝ}
    (hD₁ : D₁.IsOrthoSVD L₁) (hD₂ : D₂.IsOrthoSVD L₂) (x : V₁ × V₂ → ℝ) :
    l2Norm ((L₁ᵀ ⊗ₖ (1 : Matrix V₂ V₂ ℝ)) *ᵥ x) ^ 2 =
      ∑ p : ι₁ × ι₂, D₁.s p.1 ^ 2 * ((fun uv ↦ (D₁.U ⊗ₖ D₂.U) uv p) ⬝ᵥ x) ^ 2 := by
  have hD₂' := (MatrixSVD.isOrthoSVD_def D₂ L₂).mp hD₂
  exact (isOrthoSVD_kronecker_one (isOrthoSVD_transpose hD₁) hD₂'.1 hD₂'.2.1).l2Norm_mulVec_sq x

/-- Spectral norm-squared identity for `(1 ⊗ₖ L₂) *ᵥ x` (Appendix ). -/
theorem l2Norm_one_kronecker_mulVec_sq {V₁ V₂ ι₁ ι₂ : Type*}
    [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂]
    [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₁] [DecidableEq ι₂]
    {D₁ : MatrixSVD V₁ ι₁} {D₂ : MatrixSVD V₂ ι₂}
    {L₁ : Matrix V₁ V₁ ℝ} {L₂ : Matrix V₂ V₂ ℝ}
    (hD₁ : D₁.IsOrthoSVD L₁) (hD₂ : D₂.IsOrthoSVD L₂) (x : V₁ × V₂ → ℝ) :
    l2Norm (((1 : Matrix V₁ V₁ ℝ) ⊗ₖ L₂) *ᵥ x) ^ 2 =
      ∑ p : ι₁ × ι₂, D₂.s p.2 ^ 2 * ((fun uv ↦ (D₁.V ⊗ₖ D₂.V) uv p) ⬝ᵥ x) ^ 2 := by
  have hD₁' := (MatrixSVD.isOrthoSVD_def D₁ L₁).mp hD₁
  exact (isOrthoSVD_one_kronecker hD₁'.2.2.1 hD₁'.2.2.2.1 hD₂).l2Norm_mulVec_sq x

/-- Spectral norm-squared identity for `(1 ⊗ₖ L₂ᵀ) *ᵥ x` (Appendix ). -/
theorem l2Norm_one_kronecker_transpose_mulVec_sq {V₁ V₂ ι₁ ι₂ : Type*}
    [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂]
    [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₁] [DecidableEq ι₂]
    {D₁ : MatrixSVD V₁ ι₁} {D₂ : MatrixSVD V₂ ι₂}
    {L₁ : Matrix V₁ V₁ ℝ} {L₂ : Matrix V₂ V₂ ℝ}
    (hD₁ : D₁.IsOrthoSVD L₁) (hD₂ : D₂.IsOrthoSVD L₂) (x : V₁ × V₂ → ℝ) :
    l2Norm (((1 : Matrix V₁ V₁ ℝ) ⊗ₖ L₂ᵀ) *ᵥ x) ^ 2 =
      ∑ p : ι₁ × ι₂, D₂.s p.2 ^ 2 * ((fun uv ↦ (D₁.U ⊗ₖ D₂.U) uv p) ⬝ᵥ x) ^ 2 := by
  have hD₁' := (MatrixSVD.isOrthoSVD_def D₁ L₁).mp hD₁
  exact (isOrthoSVD_one_kronecker hD₁'.1 hD₁'.2.1 (isOrthoSVD_transpose hD₂)).l2Norm_mulVec_sq x

/-- Any frequency pair `p ∉ kronLowFreqSet σ₁ σ₂ M` has frequency sum at least the cutoff
`kronFreqSum σ₁ σ₂ ⟨M - 1, _⟩`. -/
theorem kronFreqSum_le_of_notMem_kronLowFreqSet {N₁ N₂ : ℕ}
    {σ₁ : Fin N₁ → ℝ} {σ₂ : Fin N₂ → ℝ} {M : ℕ} (hM₁ : 1 ≤ M) (hMN : M ≤ N₁ * N₂)
    {p : Fin N₁ × Fin N₂} (hp : p ∉ kronLowFreqSet σ₁ σ₂ M) :
    kronFreqSum σ₁ σ₂ ⟨M - 1, by omega⟩ ≤ σ₁ p.1 + σ₂ p.2 := by
  let e := kronFreqSortEquiv σ₁ σ₂
  let k : Fin (N₁ * N₂) := e.symm p
  have hek : e k = p := e.apply_symm_apply p
  have hsum : kronFreqSum σ₁ σ₂ k = σ₁ p.1 + σ₂ p.2 := by
    rw [kronFreqSum_def]
    exact congrArg (fun q : Fin N₁ × Fin N₂ ↦ σ₁ q.1 + σ₂ q.2) hek
  have hk_ge : M ≤ k.1 := by
    by_contra hlt
    have hlt' : k.1 < M := Nat.lt_of_not_le hlt
    exact hp ((mem_kronLowFreqSet_iff σ₁ σ₂ M p).mpr ⟨k, hlt', hsum.symm⟩)
  have hle : (⟨M - 1, by omega⟩ : Fin (N₁ * N₂)) ≤ k :=
    Fin.le_iff_val_le_val.mpr (Nat.le_trans (Nat.sub_le M 1) hk_ge)
  exact (monotone_kronFreqSum σ₁ σ₂ hle).trans_eq hsum

private lemma sub_lowFreqKron_eq_compl_sum {V₁ V₂ ι₁ ι₂ : Type*}
    [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂]
    [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₁] [DecidableEq ι₂]
    {L₁ : Matrix V₁ V₁ ℝ} {L₂ : Matrix V₂ V₂ ℝ}
    {D₁ : MatrixSVD V₁ ι₁} {D₂ : MatrixSVD V₂ ι₂}
    (hD₁ : D₁.IsOrthoSVD L₁) (hD₂ : D₂.IsOrthoSVD L₂)
    (S : Finset (ι₁ × ι₂)) (x : V₁ × V₂ → ℝ) :
    x - lowFreqKron D₁ D₂ S x =
      (1 / 2 : ℝ) •
        ((∑ p ∈ Sᶜ, ((fun uv ↦ (D₁.U ⊗ₖ D₂.U) uv p) ⬝ᵥ x) •
            (fun uv ↦ (D₁.U ⊗ₖ D₂.U) uv p)) +
          ∑ p ∈ Sᶜ, ((fun uv ↦ (D₁.V ⊗ₖ D₂.V) uv p) ⬝ᵥ x) •
            (fun uv ↦ (D₁.V ⊗ₖ D₂.V) uv p)) := by
  have hD₁' := (MatrixSVD.isOrthoSVD_def D₁ L₁).mp hD₁
  have hD₂' := (MatrixSVD.isOrthoSVD_def D₂ L₂).mp hD₂
  let Dzero : MatrixSVD (V₁ × V₂) (ι₁ × ι₂) := ⟨D₁.U ⊗ₖ D₂.U, 0, D₁.V ⊗ₖ D₂.V⟩
  have hDzero : Dzero.IsOrthoSVD (0 : Matrix (V₁ × V₂) (V₁ × V₂) ℝ) := by
    rw [MatrixSVD.isOrthoSVD_def]
    refine ⟨kronecker_transpose_mul_self hD₁'.1 hD₂'.1,
      kronecker_mul_transpose_self hD₁'.2.1 hD₂'.2.1,
      kronecker_transpose_mul_self hD₁'.2.2.1 hD₂'.2.2.1,
      kronecker_mul_transpose_self hD₁'.2.2.2.1 hD₂'.2.2.2.1,
      fun _ ↦ le_rfl, ?_⟩
    rw [MatrixSVD.eval_def]
    simp [Dzero]
  have hxU : ∑ p : ι₁ × ι₂,
      ((fun uv ↦ (D₁.U ⊗ₖ D₂.U) uv p) ⬝ᵥ x) • (fun uv ↦ (D₁.U ⊗ₖ D₂.U) uv p) = x :=
    hDzero.sum_dotProduct_smul_U x
  have hxV : ∑ p : ι₁ × ι₂,
      ((fun uv ↦ (D₁.V ⊗ₖ D₂.V) uv p) ⬝ᵥ x) • (fun uv ↦ (D₁.V ⊗ₖ D₂.V) uv p) = x :=
    hDzero.sum_dotProduct_smul_V x
  have hx : x = (1 / 2 : ℝ) •
      ∑ p : ι₁ × ι₂,
        (((fun uv ↦ (D₁.U ⊗ₖ D₂.U) uv p) ⬝ᵥ x) • (fun uv ↦ (D₁.U ⊗ₖ D₂.U) uv p) +
          ((fun uv ↦ (D₁.V ⊗ₖ D₂.V) uv p) ⬝ᵥ x) • (fun uv ↦ (D₁.V ⊗ₖ D₂.V) uv p)) := by
    rw [Finset.sum_add_distrib, hxU, hxV, ← two_smul ℝ x, smul_smul]
    norm_num
  have hlow : lowFreqKron D₁ D₂ S x = (1 / 2 : ℝ) •
      ∑ p ∈ S,
        (((fun uv ↦ (D₁.U ⊗ₖ D₂.U) uv p) ⬝ᵥ x) • (fun uv ↦ (D₁.U ⊗ₖ D₂.U) uv p) +
          ((fun uv ↦ (D₁.V ⊗ₖ D₂.V) uv p) ⬝ᵥ x) • (fun uv ↦ (D₁.V ⊗ₖ D₂.V) uv p)) := by
    rw [lowFreqKron_def]
    congr 1
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [vecMulVec_mulVec_eq, vecMulVec_mulVec_eq]
  rw [hlow]
  conv_lhs => arg 1; rw [hx]
  rw [← smul_sub, ← Finset.sum_add_sum_compl S, add_sub_cancel_left, Finset.sum_add_distrib]

/-- Full-bandwidth frequency index set `kronLowFreqSet σ₁ σ₂ (N₁ * N₂)` equals `Finset.univ`. -/
@[simp]
theorem kronLowFreqSet_full {N₁ N₂ : ℕ} (σ₁ : Fin N₁ → ℝ) (σ₂ : Fin N₂ → ℝ) :
    kronLowFreqSet σ₁ σ₂ (N₁ * N₂) = Finset.univ := by
  ext p
  simp only [mem_kronLowFreqSet_iff, Finset.mem_univ, iff_true]
  refine ⟨(kronFreqSortEquiv σ₁ σ₂).symm p, Fin.isLt _, ?_⟩
  rw [kronFreqSum_def, (kronFreqSortEquiv σ₁ σ₂).apply_symm_apply]

/-- Low-frequency projection over `Finset.univ` equals the identity for any orthogonal SVDs
`D₁` and `D₂`. -/
theorem lowFreqKron_univ {V₁ V₂ ι₁ ι₂ : Type*} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂] [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₁]
    [DecidableEq ι₂] {L₁ : Matrix V₁ V₁ ℝ} {L₂ : Matrix V₂ V₂ ℝ}
    {D₁ : MatrixSVD V₁ ι₁} {D₂ : MatrixSVD V₂ ι₂}
    (hD₁ : D₁.IsOrthoSVD L₁) (hD₂ : D₂.IsOrthoSVD L₂) (x : V₁ × V₂ → ℝ) :
    lowFreqKron D₁ D₂ Finset.univ x = x := by
  have hsub := sub_lowFreqKron_eq_compl_sum hD₁ hD₂ Finset.univ x
  simp only [Finset.compl_univ, Finset.sum_empty, add_zero, smul_zero] at hsub
  exact (sub_eq_zero.mp hsub).symm

/-- Full-bandwidth projection equals the identity: `lowFreqKron D₁ D₂ (kronLowFreqSet D₁.s D₂.s
(N₁ * N₂)) x = x` for any orthogonal SVDs `D₁` and `D₂`. -/
theorem lowFreqKron_full {V₁ V₂ : Type*} {N₁ N₂ : ℕ} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂] {L₁ : Matrix V₁ V₁ ℝ} {L₂ : Matrix V₂ V₂ ℝ}
    {D₁ : MatrixSVD V₁ (Fin N₁)} {D₂ : MatrixSVD V₂ (Fin N₂)}
    (hD₁ : D₁.IsOrthoSVD L₁) (hD₂ : D₂.IsOrthoSVD L₂) (x : V₁ × V₂ → ℝ) :
    lowFreqKron D₁ D₂ (kronLowFreqSet D₁.s D₂.s (N₁ * N₂)) x = x := by
  rw [kronLowFreqSet_full, lowFreqKron_univ hD₁ hD₂]

private lemma bound_compl_sum_of_normSq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Finset ι) {μ : ℝ} (hμ : 0 ≤ μ) (s₁ s₂ c : ι → ℝ)
    (hbound : ∀ p ∉ S, μ ≤ s₁ p + s₂ p) (y : ℝ)
    (hy_sq : y ^ 2 = ∑ p ∈ Sᶜ, c p ^ 2)
    (n₁ n₂ : ℝ) (hn₁ : 0 ≤ n₁) (hn₂ : 0 ≤ n₂)
    (hn₁_sq : n₁ ^ 2 = ∑ p : ι, s₁ p ^ 2 * c p ^ 2)
    (hn₂_sq : n₂ ^ 2 = ∑ p : ι, s₂ p ^ 2 * c p ^ 2) :
    μ * y ≤ n₁ + n₂ := by
  let a : ι → ℝ := fun p ↦ s₁ p * c p
  let b : ι → ℝ := fun p ↦ s₂ p * c p
  have ha : l2Norm a = n₁ := by
    refine (sq_eq_sq₀ (l2Norm_nonneg a) hn₁).mp ?_
    rw [l2Norm_sq, hn₁_sq]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    dsimp [a]
    ring
  have hb : l2Norm b = n₂ := by
    refine (sq_eq_sq₀ (l2Norm_nonneg b) hn₂).mp ?_
    rw [l2Norm_sq, hn₂_sq]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    dsimp [b]
    ring
  have hab : l2Norm (a + b) ≤ n₁ + n₂ := by
    rw [← ha, ← hb]
    exact l2Norm_add_le a b
  have hsq : (μ * y) ^ 2 ≤ l2Norm (a + b) ^ 2 := by
    rw [mul_pow, hy_sq, l2Norm_sq, Finset.mul_sum]
    calc
      ∑ p ∈ Sᶜ, μ ^ 2 * c p ^ 2
          ≤ ∑ p ∈ Sᶜ, (s₁ p + s₂ p) ^ 2 * c p ^ 2 := by
            refine Finset.sum_le_sum fun p hp ↦ ?_
            have hp' : p ∉ S := Finset.mem_compl.mp hp
            exact mul_le_mul_of_nonneg_right
              (pow_le_pow_left₀ hμ (hbound p hp') 2) (sq_nonneg _)
      _ ≤ ∑ p : ι, (s₁ p + s₂ p) ^ 2 * c p ^ 2 :=
            Finset.sum_le_univ_sum_of_nonneg fun p ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)
      _ = ∑ p : ι, (a + b) p ^ 2 := by
            refine Finset.sum_congr rfl fun p _ ↦ ?_
            simp only [Pi.add_apply, a, b]
            ring
  have hle : μ * y ≤ l2Norm (a + b) := (abs_le_of_sq_le_sq' hsq (l2Norm_nonneg _)).2
  exact hle.trans hab

/-- General subset bandlimiting inequality for $\mathcal{F}_\otimes$: if `0 ≤ μ` and every
frequency pair `p ∉ S` satisfies `μ ≤ D₁.s p.1 + D₂.s p.2`, then `2 * μ * ‖x - x_{S,⊗}‖₂` is at
most `‖(L₁ ⊗ₖ 1) *ᵥ x‖₂ + ‖(L₁ᵀ ⊗ₖ 1) *ᵥ x‖₂ + ‖(1 ⊗ₖ L₂) *ᵥ x‖₂ + ‖(1 ⊗ₖ L₂ᵀ) *ᵥ x‖₂`. -/
theorem l2Norm_sub_lowFreqKron_le_of_bound_mul {V₁ V₂ ι₁ ι₂ : Type*}
    [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂]
    [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₁] [DecidableEq ι₂]
    {L₁ : Matrix V₁ V₁ ℝ} {L₂ : Matrix V₂ V₂ ℝ}
    {D₁ : MatrixSVD V₁ ι₁} {D₂ : MatrixSVD V₂ ι₂}
    (hD₁ : D₁.IsOrthoSVD L₁) (hD₂ : D₂.IsOrthoSVD L₂)
    (S : Finset (ι₁ × ι₂)) {μ : ℝ} (hμ : 0 ≤ μ)
    (hbound : ∀ p ∉ S, μ ≤ D₁.s p.1 + D₂.s p.2) (x : V₁ × V₂ → ℝ) :
    2 * μ * l2Norm (x - lowFreqKron D₁ D₂ S x) ≤
      l2Norm ((L₁ ⊗ₖ (1 : Matrix V₂ V₂ ℝ)) *ᵥ x) +
        l2Norm ((L₁ᵀ ⊗ₖ (1 : Matrix V₂ V₂ ℝ)) *ᵥ x) +
        l2Norm (((1 : Matrix V₁ V₁ ℝ) ⊗ₖ L₂) *ᵥ x) +
        l2Norm (((1 : Matrix V₁ V₁ ℝ) ⊗ₖ L₂ᵀ) *ᵥ x) := by
  have hD₁' := (MatrixSVD.isOrthoSVD_def D₁ L₁).mp hD₁
  have hD₂' := (MatrixSVD.isOrthoSVD_def D₂ L₂).mp hD₂
  let yU : V₁ × V₂ → ℝ :=
    ∑ p ∈ Sᶜ, ((fun uv ↦ (D₁.U ⊗ₖ D₂.U) uv p) ⬝ᵥ x) • (fun uv ↦ (D₁.U ⊗ₖ D₂.U) uv p)
  let yV : V₁ × V₂ → ℝ :=
    ∑ p ∈ Sᶜ, ((fun uv ↦ (D₁.V ⊗ₖ D₂.V) uv p) ⬝ᵥ x) • (fun uv ↦ (D₁.V ⊗ₖ D₂.V) uv p)
  have hdiff : l2Norm (x - lowFreqKron D₁ D₂ S x) ≤ (1 / 2 : ℝ) * (l2Norm yU + l2Norm yV) := by
    rw [sub_lowFreqKron_eq_compl_sum hD₁ hD₂ S x, l2Norm_smul]
    have habs : |(1 / 2 : ℝ)| = 1 / 2 := by norm_num
    rw [habs]
    exact mul_le_mul_of_nonneg_left (l2Norm_add_le yU yV) (by norm_num)
  have hyU_sq : l2Norm yU ^ 2 = ∑ p ∈ Sᶜ, ((fun uv ↦ (D₁.U ⊗ₖ D₂.U) uv p) ⬝ᵥ x) ^ 2 :=
    l2Norm_sum_col_smul_sq (kronecker_transpose_mul_self hD₁'.1 hD₂'.1) Sᶜ _
  have hyV_sq : l2Norm yV ^ 2 = ∑ p ∈ Sᶜ, ((fun uv ↦ (D₁.V ⊗ₖ D₂.V) uv p) ⬝ᵥ x) ^ 2 :=
    l2Norm_sum_col_smul_sq (kronecker_transpose_mul_self hD₁'.2.2.1 hD₂'.2.2.1) Sᶜ _
  have hboundU :
      μ * l2Norm yU ≤
        l2Norm ((L₁ᵀ ⊗ₖ (1 : Matrix V₂ V₂ ℝ)) *ᵥ x) +
          l2Norm (((1 : Matrix V₁ V₁ ℝ) ⊗ₖ L₂ᵀ) *ᵥ x) :=
    bound_compl_sum_of_normSq S hμ (fun p ↦ D₁.s p.1) (fun p ↦ D₂.s p.2)
      (fun p ↦ (fun uv ↦ (D₁.U ⊗ₖ D₂.U) uv p) ⬝ᵥ x) hbound (l2Norm yU)
      hyU_sq _ _ (l2Norm_nonneg _) (l2Norm_nonneg _)
      (l2Norm_transpose_kronecker_one_mulVec_sq hD₁ hD₂ x)
      (l2Norm_one_kronecker_transpose_mulVec_sq hD₁ hD₂ x)
  have hboundV :
      μ * l2Norm yV ≤
        l2Norm ((L₁ ⊗ₖ (1 : Matrix V₂ V₂ ℝ)) *ᵥ x) +
          l2Norm (((1 : Matrix V₁ V₁ ℝ) ⊗ₖ L₂) *ᵥ x) :=
    bound_compl_sum_of_normSq S hμ (fun p ↦ D₁.s p.1) (fun p ↦ D₂.s p.2)
      (fun p ↦ (fun uv ↦ (D₁.V ⊗ₖ D₂.V) uv p) ⬝ᵥ x) hbound (l2Norm yV)
      hyV_sq _ _ (l2Norm_nonneg _) (l2Norm_nonneg _)
      (l2Norm_kronecker_one_mulVec_sq hD₁ hD₂ x)
      (l2Norm_one_kronecker_mulVec_sq hD₁ hD₂ x)
  nlinarith

/-- Unconditional multiplicative form of Theorem  for all
`1 ≤ M ≤ N₁ * N₂`. -/
theorem l2Norm_sub_lowFreqKron_le_mul {V₁ V₂ : Type*} {N₁ N₂ : ℕ}
    [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂]
    {L₁ : Matrix V₁ V₁ ℝ} {L₂ : Matrix V₂ V₂ ℝ}
    {D₁ : MatrixSVD V₁ (Fin N₁)} {D₂ : MatrixSVD V₂ (Fin N₂)}
    (hD₁ : D₁.IsOrthoSVD L₁) (hD₂ : D₂.IsOrthoSVD L₂)
    {M : ℕ} (hM₁ : 1 ≤ M) (hMN : M ≤ N₁ * N₂) (x : V₁ × V₂ → ℝ) :
    2 * kronFreqSum D₁.s D₂.s ⟨M - 1, by omega⟩ *
        l2Norm (x - lowFreqKron D₁ D₂ (kronLowFreqSet D₁.s D₂.s M) x) ≤
      l2Norm ((L₁ ⊗ₖ (1 : Matrix V₂ V₂ ℝ)) *ᵥ x) +
        l2Norm ((L₁ᵀ ⊗ₖ (1 : Matrix V₂ V₂ ℝ)) *ᵥ x) +
        l2Norm (((1 : Matrix V₁ V₁ ℝ) ⊗ₖ L₂) *ᵥ x) +
        l2Norm (((1 : Matrix V₁ V₁ ℝ) ⊗ₖ L₂ᵀ) *ᵥ x) := by
  have hD₁' := (MatrixSVD.isOrthoSVD_def D₁ L₁).mp hD₁
  have hD₂' := (MatrixSVD.isOrthoSVD_def D₂ L₂).mp hD₂
  have hμ : 0 ≤ kronFreqSum D₁.s D₂.s ⟨M - 1, by omega⟩ := by
    rw [kronFreqSum_def]
    exact add_nonneg (hD₁'.2.2.2.2.1 _) (hD₂'.2.2.2.2.1 _)
  exact l2Norm_sub_lowFreqKron_le_of_bound_mul hD₁ hD₂ (kronLowFreqSet D₁.s D₂.s M) hμ
    (fun _ hp ↦ kronFreqSum_le_of_notMem_kronLowFreqSet hM₁ hMN hp) x

/-- Theorem : bandlimiting error estimate for $\mathcal{F}_\otimes$
when the cutoff frequency `kronFreqSum D₁.s D₂.s ⟨M - 1, _⟩` is strictly positive. -/
theorem l2Norm_sub_lowFreqKron_le {V₁ V₂ : Type*} {N₁ N₂ : ℕ}
    [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂]
    {L₁ : Matrix V₁ V₁ ℝ} {L₂ : Matrix V₂ V₂ ℝ}
    {D₁ : MatrixSVD V₁ (Fin N₁)} {D₂ : MatrixSVD V₂ (Fin N₂)}
    (hD₁ : D₁.IsOrthoSVD L₁) (hD₂ : D₂.IsOrthoSVD L₂)
    {M : ℕ} (hM₁ : 1 ≤ M) (hMN : M ≤ N₁ * N₂)
    (hμ : 0 < kronFreqSum D₁.s D₂.s ⟨M - 1, by omega⟩) (x : V₁ × V₂ → ℝ) :
    l2Norm (x - lowFreqKron D₁ D₂ (kronLowFreqSet D₁.s D₂.s M) x) ≤
      (1 / (2 * kronFreqSum D₁.s D₂.s ⟨M - 1, by omega⟩)) *
        (l2Norm ((L₁ ⊗ₖ (1 : Matrix V₂ V₂ ℝ)) *ᵥ x) +
          l2Norm ((L₁ᵀ ⊗ₖ (1 : Matrix V₂ V₂ ℝ)) *ᵥ x) +
          l2Norm (((1 : Matrix V₁ V₁ ℝ) ⊗ₖ L₂) *ᵥ x) +
          l2Norm (((1 : Matrix V₁ V₁ ℝ) ⊗ₖ L₂ᵀ) *ᵥ x)) := by
  have hmul := l2Norm_sub_lowFreqKron_le_mul hD₁ hD₂ hM₁ hMN x
  rw [one_div_mul_eq_div, le_div_iff₀ (by positivity)]
  linarith

/-- Unconditional multiplicative specialization of Theorem  to
factor digraph in-degree Laplacians `digraphInLaplacian`. -/
theorem l2Norm_sub_lowFreqKron_le_digraph_mul {V₁ V₂ : Type*} {N₁ N₂ : ℕ}
    [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂]
    {G₁ : Digraph V₁} {G₂ : Digraph V₂}
    {D₁ : MatrixSVD V₁ (Fin N₁)} {D₂ : MatrixSVD V₂ (Fin N₂)}
    (hD₁ : D₁.IsOrthoSVD (digraphInLaplacian G₁))
    (hD₂ : D₂.IsOrthoSVD (digraphInLaplacian G₂))
    {M : ℕ} (hM₁ : 1 ≤ M) (hMN : M ≤ N₁ * N₂) (x : V₁ × V₂ → ℝ) :
    let L₁ := digraphInLaplacian G₁
    let L₂ := digraphInLaplacian G₂
    2 * kronFreqSum D₁.s D₂.s ⟨M - 1, by omega⟩ *
        l2Norm (x - lowFreqKron D₁ D₂ (kronLowFreqSet D₁.s D₂.s M) x) ≤
      l2Norm ((L₁ ⊗ₖ (1 : Matrix V₂ V₂ ℝ)) *ᵥ x) +
        l2Norm ((L₁ᵀ ⊗ₖ (1 : Matrix V₂ V₂ ℝ)) *ᵥ x) +
        l2Norm (((1 : Matrix V₁ V₁ ℝ) ⊗ₖ L₂) *ᵥ x) +
        l2Norm (((1 : Matrix V₁ V₁ ℝ) ⊗ₖ L₂ᵀ) *ᵥ x) :=
  l2Norm_sub_lowFreqKron_le_mul hD₁ hD₂ hM₁ hMN x

/-- Specialization of Theorem  to factor digraph in-degree
Laplacians `digraphInLaplacian`, under `0 < kronFreqSum D₁.s D₂.s ⟨M - 1, _⟩`. -/
theorem l2Norm_sub_lowFreqKron_le_digraph {V₁ V₂ : Type*} {N₁ N₂ : ℕ}
    [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂]
    {G₁ : Digraph V₁} {G₂ : Digraph V₂}
    {D₁ : MatrixSVD V₁ (Fin N₁)} {D₂ : MatrixSVD V₂ (Fin N₂)}
    (hD₁ : D₁.IsOrthoSVD (digraphInLaplacian G₁))
    (hD₂ : D₂.IsOrthoSVD (digraphInLaplacian G₂))
    {M : ℕ} (hM₁ : 1 ≤ M) (hMN : M ≤ N₁ * N₂)
    (hμ : 0 < kronFreqSum D₁.s D₂.s ⟨M - 1, by omega⟩) (x : V₁ × V₂ → ℝ) :
    let L₁ := digraphInLaplacian G₁
    let L₂ := digraphInLaplacian G₂
    l2Norm (x - lowFreqKron D₁ D₂ (kronLowFreqSet D₁.s D₂.s M) x) ≤
      (1 / (2 * kronFreqSum D₁.s D₂.s ⟨M - 1, by omega⟩)) *
        (l2Norm ((L₁ ⊗ₖ (1 : Matrix V₂ V₂ ℝ)) *ᵥ x) +
          l2Norm ((L₁ᵀ ⊗ₖ (1 : Matrix V₂ V₂ ℝ)) *ᵥ x) +
          l2Norm (((1 : Matrix V₁ V₁ ℝ) ⊗ₖ L₂) *ᵥ x) +
          l2Norm (((1 : Matrix V₁ V₁ ℝ) ⊗ₖ L₂ᵀ) *ᵥ x)) :=
  l2Norm_sub_lowFreqKron_le hD₁ hD₂ hM₁ hMN hμ x

/-- Specialization of Theorem  to factor digraph in-degree
Laplacians `digraphInLaplacian` given ascending SVDs `D₁.IsAscSVD` and `D₂.IsAscSVD`, under
`0 < kronFreqSum D₁.s D₂.s ⟨M - 1, _⟩`. -/
theorem l2Norm_sub_lowFreqKron_le_digraph_asc {V₁ V₂ : Type*} {N₁ N₂ : ℕ}
    [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂]
    {G₁ : Digraph V₁} {G₂ : Digraph V₂}
    {D₁ : MatrixSVD V₁ (Fin N₁)} {D₂ : MatrixSVD V₂ (Fin N₂)}
    (hD₁ : D₁.IsAscSVD (digraphInLaplacian G₁))
    (hD₂ : D₂.IsAscSVD (digraphInLaplacian G₂))
    {M : ℕ} (hM₁ : 1 ≤ M) (hMN : M ≤ N₁ * N₂)
    (hμ : 0 < kronFreqSum D₁.s D₂.s ⟨M - 1, by omega⟩) (x : V₁ × V₂ → ℝ) :
    let L₁ := digraphInLaplacian G₁
    let L₂ := digraphInLaplacian G₂
    l2Norm (x - lowFreqKron D₁ D₂ (kronLowFreqSet D₁.s D₂.s M) x) ≤
      (1 / (2 * kronFreqSum D₁.s D₂.s ⟨M - 1, by omega⟩)) *
        (l2Norm ((L₁ ⊗ₖ (1 : Matrix V₂ V₂ ℝ)) *ᵥ x) +
          l2Norm ((L₁ᵀ ⊗ₖ (1 : Matrix V₂ V₂ ℝ)) *ᵥ x) +
          l2Norm (((1 : Matrix V₁ V₁ ℝ) ⊗ₖ L₂) *ᵥ x) +
          l2Norm (((1 : Matrix V₁ V₁ ℝ) ⊗ₖ L₂ᵀ) *ᵥ x)) :=
  l2Norm_sub_lowFreqKron_le_digraph
    ((MatrixSVD.isAscSVD_def _ _).mp hD₁).1 ((MatrixSVD.isAscSVD_def _ _).mp hD₂).1
    hM₁ hMN hμ x

end BandlimitingTheorem32

/-! ### 4. Concrete Non-Vacuity Witness on a Directed Path Box Product -/

section NonVacuityWitness

private noncomputable def orientedPath2SVD : MatrixSVD (Fin 2) (Fin 2) where
  U := !![1, 0; 0, -1]
  s := ![0, Real.sqrt 2]
  V := (1 / Real.sqrt 2) • !![1, 1; 1, -1]

private lemma inDegree_orientedPath_two (i : Fin 2) :
    (Digraph.orientedPath 2).inDegree i = if i = 0 then 0 else 1 := by
  classical
  rw [Digraph.inDegree_eq_card_filter]
  fin_cases i <;> dsimp
  · have hemp : Finset.univ.filter (fun u : Fin 2 ↦ (Digraph.orientedPath 2).Adj u 0) = ∅ := by
      ext u
      simp [Digraph.orientedPath_adj]
    rw [hemp]
    simp
  · have hsing : Finset.univ.filter (fun u : Fin 2 ↦ (Digraph.orientedPath 2).Adj u 1) = {0} := by
      ext u
      fin_cases u <;> simp [Digraph.orientedPath_adj]
    rw [hsing]
    simp

private lemma isAscSVD_orientedPath2SVD :
    orientedPath2SVD.IsAscSVD (digraphInLaplacian (Digraph.orientedPath 2)) := by
  have hsqrt_sq : Real.sqrt 2 ^ 2 = 2 := by norm_num
  have hsqrt_ne : Real.sqrt 2 ≠ 0 := by positivity
  rw [MatrixSVD.isAscSVD_def, MatrixSVD.isOrthoSVD_def]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · ext a b
    fin_cases a <;> fin_cases b <;>
      simp [orientedPath2SVD, Matrix.mul_apply, Fin.sum_univ_two]
  · ext a b
    fin_cases a <;> fin_cases b <;>
      simp [orientedPath2SVD, Matrix.mul_apply, Fin.sum_univ_two]
  · ext a b
    fin_cases a <;> fin_cases b <;>
      simp [orientedPath2SVD, Matrix.mul_apply, Fin.sum_univ_two] <;>
      field_simp [hsqrt_ne] <;> nlinarith [hsqrt_sq]
  · ext a b
    fin_cases a <;> fin_cases b <;>
      simp [orientedPath2SVD, Matrix.mul_apply, Fin.sum_univ_two] <;>
      field_simp [hsqrt_ne] <;> nlinarith [hsqrt_sq]
  · intro k
    fin_cases k <;> dsimp [orientedPath2SVD] <;> positivity
  · ext i j
    let _ : DecidableRel (Digraph.orientedPath 2).Adj :=
      fun a b ↦ inferInstanceAs (Decidable (a.val + 1 = b.val))
    rw [digraphInLaplacian_apply, inDegree_orientedPath_two, MatrixSVD.eval_apply,
      Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;>
      simp [orientedPath2SVD, Digraph.orientedPath_adj]
  · intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [orientedPath2SVD]

private lemma kronFreqSum_orientedPath2SVD_pos :
    0 < kronFreqSum orientedPath2SVD.s orientedPath2SVD.s ⟨2 - 1, by omega⟩ := by
  have hpos_ne : ∀ p : Fin 2 × Fin 2, p ≠ (0, 0) →
      0 < orientedPath2SVD.s p.1 + orientedPath2SVD.s p.2 := by
    intro p hp
    rcases p with ⟨a, b⟩
    fin_cases a <;> fin_cases b
    · exact (hp rfl).elim
    · simp [orientedPath2SVD]
    · simp [orientedPath2SVD]
    · simp [orientedPath2SVD]
  let e := kronFreqSortEquiv orientedPath2SVD.s orientedPath2SVD.s
  have hne : e ⟨0, by omega⟩ ≠ e ⟨1, by omega⟩ :=
    e.injective.ne (by decide)
  by_cases h1 : e ⟨1, by omega⟩ = (0, 0)
  · have h0 : e ⟨0, by omega⟩ ≠ (0, 0) := fun h ↦ hne (h.trans h1.symm)
    have hlt0 : 0 < kronFreqSum orientedPath2SVD.s orientedPath2SVD.s ⟨0, by omega⟩ := by
      rw [kronFreqSum_def]
      exact hpos_ne _ h0
    exact lt_of_lt_of_le hlt0
      (monotone_kronFreqSum orientedPath2SVD.s orientedPath2SVD.s (by decide))
  · rw [kronFreqSum_def]
    exact hpos_ne _ h1

/-- Non-vacuity witness for Theorem  on the directed Cartesian
box product of two two-vertex directed paths (`Digraph.orientedPath 2`), showing non-symmetry,
looplessness, existence of an arc, ascending SVDs of the factor in-degree Laplacians, strict
positivity of the cutoff frequency at `M = 2`, and the resulting bandlimiting inequality. -/
theorem exists_nonvacuous_gft2approximation_witness :
    ∃ (G₁ G₂ : Digraph (Fin 2)) (D₁ D₂ : MatrixSVD (Fin 2) (Fin 2)),
      (∀ i j, G₁.Adj i j ↔ i.val + 1 = j.val) ∧
      (∀ i j, G₂.Adj i j ↔ i.val + 1 = j.val) ∧
      ¬ (G₁.boxProd G₂).IsSymmetric ∧
      (G₁.boxProd G₂).IsLoopless ∧
      (G₁.boxProd G₂).Adj (0, 0) (1, 0) ∧
      D₁.IsAscSVD (digraphInLaplacian G₁) ∧
      D₂.IsAscSVD (digraphInLaplacian G₂) ∧
      0 < kronFreqSum D₁.s D₂.s ⟨2 - 1, by omega⟩ ∧
      ∀ x : Fin 2 × Fin 2 → ℝ,
        let L₁ := digraphInLaplacian G₁
        let L₂ := digraphInLaplacian G₂
        l2Norm (x - lowFreqKron D₁ D₂ (kronLowFreqSet D₁.s D₂.s 2) x) ≤
          (1 / (2 * kronFreqSum D₁.s D₂.s ⟨2 - 1, by omega⟩)) *
            (l2Norm ((L₁ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ)) *ᵥ x) +
              l2Norm ((L₁ᵀ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ)) *ᵥ x) +
              l2Norm (((1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ L₂) *ᵥ x) +
              l2Norm (((1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ L₂ᵀ) *ᵥ x)) := by
  let G := Digraph.orientedPath 2
  refine ⟨G, G, orientedPath2SVD, orientedPath2SVD,
    fun i j ↦ Digraph.orientedPath_adj 2 i j,
    fun i j ↦ Digraph.orientedPath_adj 2 i j, ?_, ?_, ?_,
    isAscSVD_orientedPath2SVD, isAscSVD_orientedPath2SVD,
    kronFreqSum_orientedPath2SVD_pos, ?_⟩
  · intro hsym
    have hadj : (G.boxProd G).Adj (0, 0) (1, 0) :=
      Or.inl ⟨by simp [G, Digraph.orientedPath_adj], rfl⟩
    have hrev := hsym hadj
    simp [G, Digraph.boxProd_adj, Digraph.orientedPath_adj] at hrev
  · exact (Digraph.isOriented_orientedPath 2).isLoopless.boxProd
      (Digraph.isOriented_orientedPath 2).isLoopless
  · exact Or.inl ⟨by simp [G, Digraph.orientedPath_adj], rfl⟩
  · intro x
    have hOrtho := (MatrixSVD.isAscSVD_def orientedPath2SVD (digraphInLaplacian G)).mp
      isAscSVD_orientedPath2SVD |>.1
    exact l2Norm_sub_lowFreqKron_le_digraph hOrtho hOrtho (by omega) (by omega)
      kronFreqSum_orientedPath2SVD_pos x

end NonVacuityWitness

end Papers.arxiv_2209_01336
