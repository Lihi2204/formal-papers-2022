module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph Hart, Bart van Bloemen Waanders,
   "Hyper-differential sensitivity analysis with respect to model discrepancy: Optimal solution
   updating", arXiv:2210.09044 (v1), https://arxiv.org/abs/2210.09044v1, DOI:
   https://doi.org/10.1016/j.cma.2023.116082. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Spectrum
public import Papers.arxiv_2210_09044.BayesianPosterior
public import Papers.arxiv_2210_09044.PriorCovariance

import PaperLib.LinearAlgebra.Matrix.Woodbury
import Mathlib.Analysis.Matrix.PosDef

/-!
# Kronecker Factorization, Generalized SVD, and Woodbury Posterior Covariance

This module formalizes Stages 1 ("Factorize `A`") and 2 ("Invert `Σ⁻¹`") of Section 4.3 of
`arXiv:2210.09044v1` under standard Lean axioms:
1. Controller sample matrix `Z` (`controllerDataMatrix`), centered matrix `Z - z̃ eᵀ`
   (`centeredControllerMatrix`), and Gram matrix `G` (`controllerGram`), with positive
   definiteness (`controllerGram_posDef`) under linear independence of `{z_ℓ}` (Assumption 1).
2. Exact Kronecker factorization `A M_θ⁻¹ Aᵀ = G ⊗ L⁻¹`
   (`obsMatrix_mul_priorPrecision_inv_mul_transpose`).
3. Eigenpairs `(λ_i, g_i)` of `G` and `(ρ_j, l_j)` of `L`, vectors `w_i` (`gsvdW`), scalars `s_i`
   (`gsvdS`), and GSVD `A = Ξ Φ Ψᵀ M_θ` (`obsMatrix_eq_gsvd`) with `Ξᵀ Ξ = I` and `Ψᵀ M_θ Ψ = I`.
4. Inner matrix `X = α I + Cᵀ Ψ Φ² Ψᵀ C` (`gsvdInnerMatrix`), Woodbury inverse
   `X⁻¹ = α⁻¹ (I - Cᵀ Ψ D Ψᵀ C)` (`gsvdInnerMatrix_inv_eq`), and `Σ = M_θ⁻¹ - Ψ D Ψᵀ`
   (`posteriorCovariance_eq_priorInv_sub_gsvd`).

## Main declarations

* `Papers.arxiv_2210_09044.controllerGram`, `Papers.arxiv_2210_09044.controllerGram_posDef`,
  `Papers.arxiv_2210_09044.obsMatrix_mul_priorPrecision_inv_mul_transpose`.
* `Papers.arxiv_2210_09044.gsvdLeft`, `Papers.arxiv_2210_09044.gsvdPhi`,
  `Papers.arxiv_2210_09044.gsvdRight`, `Papers.arxiv_2210_09044.obsMatrix_eq_gsvd`,
  `Papers.arxiv_2210_09044.gsvdInnerMatrix_inv_eq`,
  `Papers.arxiv_2210_09044.posteriorCovariance_eq_priorInv_sub_gsvd`.

## Source correspondence

* `main.tex` (`arXiv:2210.09044v1`): Section 4.3, lines 311–375.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2210_09044

open Matrix
open scoped Kronecker InnerProductSpace MatrixOrder

section ControllerDataAndGram

variable {ιn ιN : Type*}

/-- All-ones vector `e ∈ ℝ^N` on the sample index type `ιN`. -/
def onesVec (ιN : Type*) : ιN → ℝ := fun _ ↦ 1
theorem onesVec_def (ιN : Type*) : onesVec ιN = fun _ ↦ 1 := by rfl
@[simp, grind =] theorem onesVec_apply (ιN : Type*) (l : ιN) : onesVec ιN l = 1 := by rfl

/-- Controller sample matrix `Z = [z₁ … z_N] : Matrix ιn ιN ℝ` with columns `zData l`. -/
def controllerDataMatrix (zData : ιN → ιn → ℝ) : Matrix ιn ιN ℝ := Matrix.of fun j l ↦ zData l j
theorem controllerDataMatrix_def (zData : ιN → ιn → ℝ) :
    controllerDataMatrix zData = Matrix.of fun j l ↦ zData l j := by rfl
@[simp, grind =] theorem controllerDataMatrix_apply (zData : ιN → ιn → ℝ) (j : ιn) (l : ιN) :
    controllerDataMatrix zData j l = zData l j := by rfl

/-- Matrix-vector action `Z *ᵥ x = ∑ l, x l • zData l` of `controllerDataMatrix`. -/
theorem controllerDataMatrix_mulVec [Fintype ιN] (zData : ιN → ιn → ℝ) (x : ιN → ℝ) :
    controllerDataMatrix zData *ᵥ x = ∑ l : ιN, x l • zData l := by
  ext j; simp only [Matrix.mulVec, dotProduct, controllerDataMatrix_apply, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun l _ ↦ mul_comm (zData l j) (x l)

/-- Centered controller matrix `Z - z̃ eᵀ : Matrix ιn ιN ℝ` with columns `zData l - zTilde`. -/
def centeredControllerMatrix (zTilde : ιn → ℝ) (zData : ιN → ιn → ℝ) : Matrix ιn ιN ℝ :=
  controllerDataMatrix zData - Matrix.vecMulVec zTilde (onesVec ιN)
theorem centeredControllerMatrix_def (zTilde : ιn → ℝ) (zData : ιN → ιn → ℝ) :
    centeredControllerMatrix zTilde zData =
      controllerDataMatrix zData - Matrix.vecMulVec zTilde (onesVec ιN) := by rfl
@[simp, grind =] theorem centeredControllerMatrix_apply (zTilde : ιn → ℝ) (zData : ιN → ιn → ℝ)
    (j : ιn) (l : ιN) : centeredControllerMatrix zTilde zData j l = zData l j - zTilde j := by
  simp [centeredControllerMatrix, Matrix.vecMulVec_apply]

/-- Matrix-vector action `(Z - z̃ eᵀ) *ᵥ x = Z *ᵥ x - (e ⬝ᵥ x) • z̃`. -/
theorem centeredControllerMatrix_mulVec [Fintype ιN] (zTilde : ιn → ℝ) (zData : ιN → ιn → ℝ)
    (x : ιN → ℝ) : centeredControllerMatrix zTilde zData *ᵥ x =
      controllerDataMatrix zData *ᵥ x - (onesVec ιN ⬝ᵥ x) • zTilde := by
  ext j; simp only [Matrix.mulVec, dotProduct, centeredControllerMatrix_apply, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul, onesVec_apply, one_mul, sub_mul, Finset.sum_sub_distrib]
  rw [Finset.sum_mul]; congr 1; exact Finset.sum_congr rfl fun l _ ↦ mul_comm (zTilde j) (x l)

/-- Controller Gram matrix `G = e eᵀ + ζ⁻² (Z - z̃ eᵀ)ᵀ M_z (Z - z̃ eᵀ) : Matrix ιN ιN ℝ`. -/
noncomputable def controllerGram [Fintype ιn] (M_z : Matrix ιn ιn ℝ) (zTilde : ιn → ℝ)
    (zData : ιN → ιn → ℝ) (ζ : ℝ) : Matrix ιN ιN ℝ :=
  Matrix.vecMulVec (onesVec ιN) (onesVec ιN) +
    ζ⁻¹ ^ 2 • ((centeredControllerMatrix zTilde zData)ᵀ * M_z *
      centeredControllerMatrix zTilde zData)
theorem controllerGram_def [Fintype ιn] (M_z : Matrix ιn ιn ℝ) (zTilde : ιn → ℝ)
    (zData : ιN → ιn → ℝ) (ζ : ℝ) : controllerGram M_z zTilde zData ζ =
      Matrix.vecMulVec (onesVec ιN) (onesVec ιN) +
        ζ⁻¹ ^ 2 • ((centeredControllerMatrix zTilde zData)ᵀ * M_z *
          centeredControllerMatrix zTilde zData) := by rfl
@[simp, grind =] theorem controllerGram_apply [Fintype ιn] (M_z : Matrix ιn ιn ℝ)
    (zTilde : ιn → ℝ) (zData : ιN → ιn → ℝ) (ζ : ℝ) (l l' : ιN) :
    controllerGram M_z zTilde zData ζ l l' =
      1 + ζ⁻¹ ^ 2 * ((zData l - zTilde) ⬝ᵥ (M_z *ᵥ (zData l' - zTilde))) := by
  simp only [controllerGram, Matrix.add_apply, Matrix.vecMulVec_apply, onesVec_apply, mul_one,
    Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.transpose_apply,
    centeredControllerMatrix_apply, dotProduct, Pi.sub_apply, Matrix.mulVec]
  congr 2; trans ∑ j : ιn, ∑ k : ιn, (zData l k - zTilde k) * (M_z k j * (zData l' j - zTilde j))
  · exact Finset.sum_congr rfl fun j _ ↦ by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ ↦ mul_assoc _ _ _
  · rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun k _ ↦ (Finset.mul_sum _ _ _).symm

/-- Symmetry of `controllerGram` whenever `M_z` is symmetric. -/
theorem controllerGram_isSymm [Fintype ιn] {M_z : Matrix ιn ιn ℝ} (hMz : M_z.IsSymm)
    (zTilde : ιn → ℝ) (zData : ιN → ιn → ℝ) (ζ : ℝ) :
    (controllerGram M_z zTilde zData ζ).IsSymm := by
  rw [controllerGram_def, Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_smul,
    show (Matrix.vecMulVec (onesVec ιN) (onesVec ιN))ᵀ =
      Matrix.vecMulVec (onesVec ιN) (onesVec ιN) by ext; simp [Matrix.vecMulVec_apply]]
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hMz.eq, Matrix.mul_assoc]

/-- Under linear independence of `{z_ℓ}`, positive definiteness of `M_z`, and `ζ ≠ 0`, the
controller Gram matrix `controllerGram M_z zTilde zData ζ` is positive definite. -/
theorem controllerGram_posDef [Fintype ιn] [Finite ιN] {M_z : Matrix ιn ιn ℝ} (hMz : M_z.PosDef)
    (zTilde : ιn → ℝ) {zData : ιN → ιn → ℝ} (hz : LinearIndependent ℝ zData)
    {ζ : ℝ} (hζ : ζ ≠ 0) : (controllerGram M_z zTilde zData ζ).PosDef := by
  have := Fintype.ofFinite ιN
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (Matrix.isHermitian_iff_isSymm.mpr
    (controllerGram_isSymm hMz.isHermitian.isSymm zTilde zData ζ)) fun x hx ↦ ?_
  let W := centeredControllerMatrix zTilde zData
  have hquad : star x ⬝ᵥ (controllerGram M_z zTilde zData ζ *ᵥ x) =
      (onesVec ιN ⬝ᵥ x) ^ 2 + ζ⁻¹ ^ 2 * ((W *ᵥ x) ⬝ᵥ (M_z *ᵥ (W *ᵥ x))) := by
    rw [star_trivial, controllerGram_def, Matrix.add_mulVec, Matrix.smul_mulVec,
      dotProduct_add, dotProduct_smul, smul_eq_mul]; congr 1
    · simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, onesVec_apply, one_mul, sq]
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ ↦ by rw [mul_comm (x l), Finset.sum_mul]
    · congr 1; rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        Matrix.vecMul_transpose, ← Matrix.mulVec_mulVec]
  rw [hquad]
  have h1 : 0 ≤ (onesVec ιN ⬝ᵥ x) ^ 2 := sq_nonneg _
  have hζ_pos : 0 < ζ⁻¹ ^ 2 := sq_pos_of_ne_zero (inv_ne_zero hζ)
  have hWx_nn : 0 ≤ (W *ᵥ x) ⬝ᵥ (M_z *ᵥ (W *ᵥ x)) := by
    simpa using hMz.posSemidef.dotProduct_mulVec_nonneg (W *ᵥ x)
  have h2 : 0 ≤ ζ⁻¹ ^ 2 * ((W *ᵥ x) ⬝ᵥ (M_z *ᵥ (W *ᵥ x))) := mul_nonneg hζ_pos.le hWx_nn
  by_contra hnotpos
  have he0 : onesVec ιN ⬝ᵥ x = 0 := sq_eq_zero_iff.mp (le_antisymm (by linarith) h1)
  have hWx0 : W *ᵥ x = 0 := by
    have hM0 := (mul_eq_zero.mp (le_antisymm (by linarith) h2)).resolve_left hζ_pos.ne'
    by_contra hne
    linarith [show 0 < (W *ᵥ x) ⬝ᵥ (M_z *ᵥ (W *ᵥ x)) by simpa using hMz.dotProduct_mulVec_pos hne]
  have hZx0 : ∑ l : ιN, x l • zData l = 0 := by
    rw [← controllerDataMatrix_mulVec]
    have hW := centeredControllerMatrix_mulVec zTilde zData x
    rw [hWx0, he0, zero_smul, sub_zero] at hW; exact hW.symm
  exact hx (funext fun l ↦
    (linearIndependent_iff'.mp hz) Finset.univ x hZx0 l (Finset.mem_univ l))

end ControllerDataAndGram

section KroneckerObservationFactorization

variable {ιm ιn ιN : Type*} [Fintype ιm] [DecidableEq ιm] [Fintype ιn] [DecidableEq ιn]

private theorem inv_cfcSqrt_symm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Matrix ι ι ℝ) (i j : ι) : (CFC.sqrt S)⁻¹ i j = (CFC.sqrt S)⁻¹ j i := by
  have htr : (CFC.sqrt S)ᵀ = CFC.sqrt S := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
      (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg S)).isHermitian.eq]
  exact congrFun (congrFun (by rw [Matrix.transpose_nonsing_inv, htr] :
    ((CFC.sqrt S)⁻¹)ᵀ = (CFC.sqrt S)⁻¹) j) i

private theorem mul_self_inv_cfcSqrt {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosDef) : (CFC.sqrt S)⁻¹ * (CFC.sqrt S)⁻¹ = S⁻¹ := by
  symm; apply Matrix.inv_eq_right_inv
  have hSS : CFC.sqrt S * (CFC.sqrt S)⁻¹ = 1 := Matrix.mul_nonsing_inv _
    (Matrix.isUnit_iff_isUnit_det _ |>.mp (hS.isStrictlyPositive.isUnit_cfcSqrt S))
  calc S * ((CFC.sqrt S)⁻¹ * (CFC.sqrt S)⁻¹)
      = CFC.sqrt S * (CFC.sqrt S * (CFC.sqrt S)⁻¹) * (CFC.sqrt S)⁻¹ := by
        nth_rw 1 [← CFC.sqrt_mul_sqrt_self S hS.posSemidef.nonneg]; simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hSS, Matrix.mul_one, hSS]

private theorem obsMatrix_mul_transpose_priorFactorInv_inl (L : Matrix ιm ιm ℝ)
    (M_z : Matrix ιn ιn ℝ) (zTilde : ιn → ℝ) (zData : ιN → ιn → ℝ) (ζ : ℝ) (l : ιN) (r k : ιm) :
    (obsMatrix ιm M_z zData * (priorFactorInv L M_z zTilde ζ)ᵀ) (l, r) (Sum.inl k) =
      (CFC.sqrt L)⁻¹ r k := by
  simp only [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.transpose_apply, obsMatrix_inl,
    priorFactorInv_apply_inl_inl, priorFactorInv_apply_inl_inr, mul_zero, Finset.sum_const_zero,
    add_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  exact inv_cfcSqrt_symm L k r

private theorem obsMatrix_mul_transpose_priorFactorInv_inr (L : Matrix ιm ιm ℝ)
    {M_z : Matrix ιn ιn ℝ} (hMz : M_z.PosDef) (zTilde : ιn → ℝ) (zData : ιN → ιn → ℝ) (ζ : ℝ)
    (l : ιN) (r k : ιm) (s : ιn) :
    (obsMatrix ιm M_z zData * (priorFactorInv L M_z zTilde ζ)ᵀ) (l, r) (Sum.inr (k, s)) =
      (CFC.sqrt L)⁻¹ r k * (ζ⁻¹ * (CFC.sqrt M_z *ᵥ (zData l - zTilde)) s) := by
  have hMM : (CFC.sqrt M_z)⁻¹ * CFC.sqrt M_z = 1 := Matrix.nonsing_inv_mul _
    (Matrix.isUnit_iff_isUnit_det _ |>.mp (hMz.isStrictlyPositive.isUnit_cfcSqrt M_z))
  have hMz_vec : (CFC.sqrt M_z)⁻¹ *ᵥ (M_z *ᵥ zData l) = CFC.sqrt M_z *ᵥ zData l := by
    rw [show M_z *ᵥ zData l = CFC.sqrt M_z *ᵥ (CFC.sqrt M_z *ᵥ zData l) by
      rw [Matrix.mulVec_mulVec, CFC.sqrt_mul_sqrt_self M_z hMz.posSemidef.nonneg],
      Matrix.mulVec_mulVec, hMM, Matrix.one_mulVec]
  simp only [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_prod_type,
    Matrix.transpose_apply, obsMatrix_inl, obsMatrix_inr, priorFactorInv_apply_inr_inl,
    priorFactorInv_apply_inr_inr, ite_mul, one_mul, zero_mul, Finset.sum_ite_irrel,
    Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have hsum : ∑ t : ιn, (M_z *ᵥ zData l) t *
      ((CFC.sqrt L)⁻¹ k r * (ζ⁻¹ * (CFC.sqrt M_z)⁻¹ s t)) =
      (CFC.sqrt L)⁻¹ k r * (ζ⁻¹ * ((CFC.sqrt M_z)⁻¹ *ᵥ (M_z *ᵥ zData l)) s) := by
    simp only [Matrix.mulVec, dotProduct]; rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun t _ ↦ by ring
  rw [hsum, hMz_vec, inv_cfcSqrt_symm L k r, Matrix.mulVec_sub, Pi.sub_apply]; ring

/-- Exact Kronecker factorization `A * M_θ⁻¹ * Aᵀ = G ⊗ₖ L⁻¹`. -/
theorem obsMatrix_mul_priorPrecision_inv_mul_transpose {L : Matrix ιm ιm ℝ} {M_z : Matrix ιn ιn ℝ}
    (hL : L.PosDef) (hMz : M_z.PosDef) (zTilde : ιn → ℝ) (zData : ιN → ιn → ℝ) {ζ : ℝ}
    (hζ : ζ ≠ 0) :
    obsMatrix ιm M_z zData * (priorPrecision L M_z zTilde ζ)⁻¹ * (obsMatrix ιm M_z zData)ᵀ =
      controllerGram M_z zTilde zData ζ ⊗ₖ L⁻¹ := by
  rw [show obsMatrix ιm M_z zData * (priorPrecision L M_z zTilde ζ)⁻¹ *
      (obsMatrix ιm M_z zData)ᵀ = (obsMatrix ιm M_z zData * (priorFactorInv L M_z zTilde ζ)ᵀ) *
        (obsMatrix ιm M_z zData * (priorFactorInv L M_z zTilde ζ)ᵀ)ᵀ by
    rw [priorPrecision_inv_eq hL hMz zTilde hζ, Matrix.transpose_mul, Matrix.transpose_transpose]
    simp only [Matrix.mul_assoc]]
  have htrM : (CFC.sqrt M_z)ᵀ = CFC.sqrt M_z := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
      (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg M_z)).isHermitian.eq]
  ext ⟨l, r⟩ ⟨l', r'⟩; rw [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [Matrix.transpose_apply,
    obsMatrix_mul_transpose_priorFactorInv_inl L M_z zTilde zData ζ,
    obsMatrix_mul_transpose_priorFactorInv_inr L hMz zTilde zData ζ,
    Matrix.kroneckerMap_apply, controllerGram_apply]
  have hL_entry : ∑ k : ιm, (CFC.sqrt L)⁻¹ r k * (CFC.sqrt L)⁻¹ r' k = L⁻¹ r r' := by
    rw [← mul_self_inv_cfcSqrt hL, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [inv_cfcSqrt_symm L r' k]
  have hM_dot : ∑ s : ιn, (CFC.sqrt M_z *ᵥ (zData l - zTilde)) s *
      (CFC.sqrt M_z *ᵥ (zData l' - zTilde)) s =
      (zData l - zTilde) ⬝ᵥ (M_z *ᵥ (zData l' - zTilde)) := by
    change (CFC.sqrt M_z *ᵥ (zData l - zTilde)) ⬝ᵥ (CFC.sqrt M_z *ᵥ (zData l' - zTilde)) = _
    rw [← htrM, Matrix.mulVec_transpose, htrM, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
      ← Matrix.dotProduct_mulVec, CFC.sqrt_mul_sqrt_self M_z hMz.posSemidef.nonneg]
  have hfactor : ∑ k : ιm, ∑ s : ιn,
      ((CFC.sqrt L)⁻¹ r k * (ζ⁻¹ * (CFC.sqrt M_z *ᵥ (zData l - zTilde)) s)) *
        ((CFC.sqrt L)⁻¹ r' k * (ζ⁻¹ * (CFC.sqrt M_z *ᵥ (zData l' - zTilde)) s)) =
      L⁻¹ r r' * (ζ⁻¹ ^ 2 * ((zData l - zTilde) ⬝ᵥ (M_z *ᵥ (zData l' - zTilde)))) := by
    rw [← hL_entry, ← hM_dot, Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ ↦ by ring
  rw [hL_entry, hfactor]; ring

end KroneckerObservationFactorization

section GeneralizedSVD

variable {ιm ιn ιN : Type*} [Fintype ιm] [DecidableEq ιm] [Fintype ιn]
  [Fintype ιN] [DecidableEq ιN]
variable {L : Matrix ιm ιm ℝ} {M_z : Matrix ιn ιn ℝ} {zTilde : ιn → ℝ}
  {zData : ιN → ιn → ℝ} {ζ : ℝ}

/-- `i`-th eigenvalue `λ_i` of the symmetric positive definite controller Gram matrix `G`. -/
noncomputable def gramEigenval (hG : (controllerGram M_z zTilde zData ζ).PosDef) (i : ιN) : ℝ :=
  hG.isHermitian.eigenvalues i
theorem gramEigenval_def (hG : (controllerGram M_z zTilde zData ζ).PosDef) (i : ιN) :
    gramEigenval hG i = hG.isHermitian.eigenvalues i := by rfl
/-- Every eigenvalue `λ_i` of the positive definite Gram matrix `G` is strictly positive. -/
theorem gramEigenval_pos (hG : (controllerGram M_z zTilde zData ζ).PosDef) (i : ιN) :
    0 < gramEigenval hG i := by exact hG.eigenvalues_pos i

/-- `i`-th orthonormal eigenvector `g_i : ιN → ℝ` of the controller Gram matrix `G`. -/
noncomputable def gramEigenvec (hG : (controllerGram M_z zTilde zData ζ).PosDef)
    (i : ιN) : ιN → ℝ := fun l ↦ (hG.isHermitian.eigenvectorBasis i).ofLp l
theorem gramEigenvec_def (hG : (controllerGram M_z zTilde zData ζ).PosDef) (i : ιN) :
    gramEigenvec hG i = fun l ↦ (hG.isHermitian.eigenvectorBasis i).ofLp l := by rfl
theorem gramEigenvec_apply (hG : (controllerGram M_z zTilde zData ζ).PosDef) (i l : ιN) :
    gramEigenvec hG i l = (hG.isHermitian.eigenvectorBasis i).ofLp l := by rfl

/-- Eigenvalue equation `G *ᵥ g_i = λ_i • g_i` for the `i`-th Gram eigenpair. -/
theorem controllerGram_mulVec_gramEigenvec (hG : (controllerGram M_z zTilde zData ζ).PosDef)
    (i : ιN) : controllerGram M_z zTilde zData ζ *ᵥ gramEigenvec hG i =
      gramEigenval hG i • gramEigenvec hG i := by exact hG.isHermitian.mulVec_eigenvectorBasis i

/-- Orthonormality `g_i ⬝ᵥ g_{i'} = δ_{i,i'}` of the Gram eigenvectors. -/
theorem gramEigenvec_dotProduct (hG : (controllerGram M_z zTilde zData ζ).PosDef) (i i' : ιN) :
    gramEigenvec hG i ⬝ᵥ gramEigenvec hG i' = if i = i' then 1 else 0 := by
  simpa [Matrix.mul_apply, Matrix.one_apply, dotProduct, gramEigenvec_def] using
    congrFun (congrFun (Unitary.coe_star_mul_self hG.isHermitian.eigenvectorUnitary) i) i'

/-- Completeness `∑ i, g_i l * g_i l' = δ_{l,l'}` of the Gram eigenvector basis. -/
theorem sum_gramEigenvec_mul (hG : (controllerGram M_z zTilde zData ζ).PosDef) (l l' : ιN) :
    (∑ i : ιN, gramEigenvec hG i l * gramEigenvec hG i l') = if l = l' then 1 else 0 := by
  simpa [Matrix.mul_apply, Matrix.one_apply, gramEigenvec_def] using
    congrFun (congrFun (Unitary.coe_mul_star_self hG.isHermitian.eigenvectorUnitary) l) l'

/-- `j`-th eigenvalue `ρ_j` of the symmetric positive definite state weighting matrix `L`. -/
noncomputable def stateEigenval (hL : L.PosDef) (j : ιm) : ℝ := hL.isHermitian.eigenvalues j
theorem stateEigenval_def (hL : L.PosDef) (j : ιm) :
    stateEigenval hL j = hL.isHermitian.eigenvalues j := by rfl

/-- Every eigenvalue `ρ_j` of the positive definite state weighting matrix `L` is positive. -/
theorem stateEigenval_pos (hL : L.PosDef) (j : ιm) : 0 < stateEigenval hL j := by
  exact hL.eigenvalues_pos j

/-- `j`-th orthonormal eigenvector `l_j : ιm → ℝ` of the state weighting matrix `L`. -/
noncomputable def stateEigenvec (hL : L.PosDef) (j : ιm) : ιm → ℝ :=
  fun r ↦ (hL.isHermitian.eigenvectorBasis j).ofLp r
theorem stateEigenvec_def (hL : L.PosDef) (j : ιm) :
    stateEigenvec hL j = fun r ↦ (hL.isHermitian.eigenvectorBasis j).ofLp r := by rfl
theorem stateEigenvec_apply (hL : L.PosDef) (j r : ιm) :
    stateEigenvec hL j r = (hL.isHermitian.eigenvectorBasis j).ofLp r := by rfl

/-- Eigenvalue equation `L *ᵥ l_j = ρ_j • l_j` for the `j`-th state eigenpair. -/
theorem mulVec_stateEigenvec (hL : L.PosDef) (j : ιm) :
    L *ᵥ stateEigenvec hL j = stateEigenval hL j • stateEigenvec hL j := by
  exact hL.isHermitian.mulVec_eigenvectorBasis j

/-- Inverse eigenvalue equation `L⁻¹ *ᵥ l_j = ρ_j⁻¹ • l_j` for the `j`-th state eigenpair. -/
theorem inv_mulVec_stateEigenvec (hL : L.PosDef) (j : ιm) :
    L⁻¹ *ᵥ stateEigenvec hL j = (stateEigenval hL j)⁻¹ • stateEigenvec hL j := by
  nth_rw 1 [show stateEigenvec hL j = (stateEigenval hL j)⁻¹ • (L *ᵥ stateEigenvec hL j) by
    rw [mulVec_stateEigenvec, smul_smul, inv_mul_cancel₀ (stateEigenval_pos hL j).ne', one_smul]]
  rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ hL.det_pos.ne'.isUnit, Matrix.one_mulVec]

/-- Orthonormality `l_j ⬝ᵥ l_{j'} = δ_{j,j'}` of the state eigenvectors. -/
theorem stateEigenvec_dotProduct (hL : L.PosDef) (j j' : ιm) :
    stateEigenvec hL j ⬝ᵥ stateEigenvec hL j' = if j = j' then 1 else 0 := by
  simpa [Matrix.mul_apply, Matrix.one_apply, dotProduct, stateEigenvec_def] using
    congrFun (congrFun (Unitary.coe_star_mul_self hL.isHermitian.eigenvectorUnitary) j) j'

/-- Completeness `∑ j, l_j r * l_j r' = δ_{r,r'}` of the state eigenvector basis. -/
theorem sum_stateEigenvec_mul (hL : L.PosDef) (r r' : ιm) :
    (∑ j : ιm, stateEigenvec hL j r * stateEigenvec hL j r') = if r = r' then 1 else 0 := by
  simpa [Matrix.mul_apply, Matrix.one_apply, stateEigenvec_def] using
    congrFun (congrFun (Unitary.coe_mul_star_self hL.isHermitian.eigenvectorUnitary) r) r'

/-- Centered Gram-eigenmode controller vector `w_i = Z g_i - (eᵀ g_i) z̃`. -/
noncomputable def gsvdW (hG : (controllerGram M_z zTilde zData ζ).PosDef) (i : ιN) : ιn → ℝ :=
  controllerDataMatrix zData *ᵥ gramEigenvec hG i - (onesVec ιN ⬝ᵥ gramEigenvec hG i) • zTilde
theorem gsvdW_def (hG : (controllerGram M_z zTilde zData ζ).PosDef) (i : ιN) :
    gsvdW hG i = controllerDataMatrix zData *ᵥ gramEigenvec hG i -
      (onesVec ιN ⬝ᵥ gramEigenvec hG i) • zTilde := by rfl
@[simp, grind =] theorem gsvdW_apply (hG : (controllerGram M_z zTilde zData ζ).PosDef) (i : ιN)
    (k : ιn) : gsvdW hG i k = (controllerDataMatrix zData *ᵥ gramEigenvec hG i) k -
      (onesVec ιN ⬝ᵥ gramEigenvec hG i) * zTilde k := by rfl

/-- Applying the centered controller matrix `Z - z̃ eᵀ` to `g_i` gives `gsvdW hG i`. -/
theorem centeredControllerMatrix_mulVec_gramEigenvec
    (hG : (controllerGram M_z zTilde zData ζ).PosDef) (i : ιN) :
    centeredControllerMatrix zTilde zData *ᵥ gramEigenvec hG i = gsvdW hG i := by
  exact centeredControllerMatrix_mulVec zTilde zData (gramEigenvec hG i)

/-- Gram-eigenmode scalar weight `s_i = (eᵀ g_i) - ζ⁻² w_iᵀ M_z z̃`. -/
noncomputable def gsvdS (hG : (controllerGram M_z zTilde zData ζ).PosDef) : ιN → ℝ :=
  fun i ↦ onesVec ιN ⬝ᵥ gramEigenvec hG i - ζ⁻¹ ^ 2 * (gsvdW hG i ⬝ᵥ (M_z *ᵥ zTilde))
theorem gsvdS_def (hG : (controllerGram M_z zTilde zData ζ).PosDef) :
    gsvdS hG = fun i ↦ onesVec ιN ⬝ᵥ gramEigenvec hG i -
      ζ⁻¹ ^ 2 * (gsvdW hG i ⬝ᵥ (M_z *ᵥ zTilde)) := by rfl
@[simp, grind =] theorem gsvdS_apply (hG : (controllerGram M_z zTilde zData ζ).PosDef) (i : ιN) :
    gsvdS hG i = onesVec ιN ⬝ᵥ gramEigenvec hG i -
      ζ⁻¹ ^ 2 * (gsvdW hG i ⬝ᵥ (M_z *ᵥ zTilde)) := by rfl

/-- Left singular matrix `Ξ : Matrix (ιN × ιm) (ιN × ιm) ℝ` with columns `ξ_{i,j} = g_i ⊗ l_j`. -/
noncomputable def gsvdLeft (hG : (controllerGram M_z zTilde zData ζ).PosDef) (hL : L.PosDef) :
    Matrix (ιN × ιm) (ιN × ιm) ℝ :=
  Matrix.of fun lr ij ↦ gramEigenvec hG ij.1 lr.1 * stateEigenvec hL ij.2 lr.2
theorem gsvdLeft_def (hG : (controllerGram M_z zTilde zData ζ).PosDef) (hL : L.PosDef) :
    gsvdLeft hG hL =
      Matrix.of fun lr ij ↦ gramEigenvec hG ij.1 lr.1 * stateEigenvec hL ij.2 lr.2 := by rfl
@[simp, grind =] theorem gsvdLeft_apply (hG : (controllerGram M_z zTilde zData ζ).PosDef)
    (hL : L.PosDef) (lr ij : ιN × ιm) :
    gsvdLeft hG hL lr ij = gramEigenvec hG ij.1 lr.1 * stateEigenvec hL ij.2 lr.2 := by rfl

/-- Column orthonormality `Ξᵀ Ξ = I` of the left singular matrix `gsvdLeft`. -/
theorem gsvdLeft_transpose_mul_self (hG : (controllerGram M_z zTilde zData ζ).PosDef)
    (hL : L.PosDef) : (gsvdLeft hG hL)ᵀ * gsvdLeft hG hL = 1 := by
  ext ⟨i, j⟩ ⟨i', j'⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.transpose_apply, gsvdLeft_apply,
    Matrix.one_apply, Prod.mk.injEq]
  rw [show (∑ l : ιN, ∑ r : ιm, (gramEigenvec hG i l * stateEigenvec hL j r) *
      (gramEigenvec hG i' l * stateEigenvec hL j' r)) =
      (gramEigenvec hG i ⬝ᵥ gramEigenvec hG i') *
        (stateEigenvec hL j ⬝ᵥ stateEigenvec hL j') by
    simp only [dotProduct, Finset.sum_mul]; refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ ↦ by ring,
    gramEigenvec_dotProduct, stateEigenvec_dotProduct]
  by_cases hi : i = i' <;> by_cases hj : j = j' <;> simp [hi, hj]

/-- Row orthonormality `Ξ Ξᵀ = I` of the left singular matrix `gsvdLeft`. -/
theorem gsvdLeft_mul_transpose_self (hG : (controllerGram M_z zTilde zData ζ).PosDef)
    (hL : L.PosDef) : gsvdLeft hG hL * (gsvdLeft hG hL)ᵀ = 1 := by
  ext ⟨l, r⟩ ⟨l', r'⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.transpose_apply, gsvdLeft_apply,
    Matrix.one_apply, Prod.mk.injEq]
  rw [show (∑ i : ιN, ∑ j : ιm, (gramEigenvec hG i l * stateEigenvec hL j r) *
      (gramEigenvec hG i l' * stateEigenvec hL j r')) =
      (∑ i : ιN, gramEigenvec hG i l * gramEigenvec hG i l') *
        (∑ j : ιm, stateEigenvec hL j r * stateEigenvec hL j r') by
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring,
    sum_gramEigenvec_mul, sum_stateEigenvec_mul]
  by_cases hl : l = l' <;> by_cases hr : r = r' <;> simp [hl, hr]

/-- Diagonal generalized singular value matrix `Φ = diag(√(λ_i / ρ_j))`. -/
noncomputable def gsvdPhi (hG : (controllerGram M_z zTilde zData ζ).PosDef) (hL : L.PosDef) :
    Matrix (ιN × ιm) (ιN × ιm) ℝ :=
  Matrix.diagonal fun ij ↦ Real.sqrt (gramEigenval hG ij.1 / stateEigenval hL ij.2)
theorem gsvdPhi_def (hG : (controllerGram M_z zTilde zData ζ).PosDef) (hL : L.PosDef) :
    gsvdPhi hG hL =
      Matrix.diagonal fun ij ↦ Real.sqrt (gramEigenval hG ij.1 / stateEigenval hL ij.2) := by rfl
@[simp, grind =] theorem gsvdPhi_apply (hG : (controllerGram M_z zTilde zData ζ).PosDef)
    (hL : L.PosDef) (ij kl : ιN × ιm) : gsvdPhi hG hL ij kl =
      if ij = kl then Real.sqrt (gramEigenval hG ij.1 / stateEigenval hL ij.2) else 0 := by
  simp [gsvdPhi, Matrix.diagonal_apply]

private theorem gsvdPhi_sq_eq (hG : (controllerGram M_z zTilde zData ζ).PosDef) (hL : L.PosDef) :
    gsvdPhi hG hL ^ 2 =
      Matrix.diagonal fun ij : ιN × ιm ↦ gramEigenval hG ij.1 / stateEigenval hL ij.2 := by
  rw [sq, gsvdPhi_def, Matrix.diagonal_mul_diagonal]
  exact congrArg Matrix.diagonal (funext fun ij ↦ by
    rw [← sq, Real.sq_sqrt (div_nonneg (gramEigenval_pos hG ij.1).le
      (stateEigenval_pos hL ij.2).le)])

private theorem inv_gsvdPhi_sq (hG : (controllerGram M_z zTilde zData ζ).PosDef) (hL : L.PosDef) :
    (gsvdPhi hG hL ^ 2)⁻¹ =
      Matrix.diagonal fun ij : ιN × ιm ↦ stateEigenval hL ij.2 / gramEigenval hG ij.1 := by
  apply Matrix.inv_eq_right_inv
  rw [gsvdPhi_sq_eq, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  refine congrArg Matrix.diagonal (funext fun ij ↦ ?_)
  have hlam := (gramEigenval_pos hG ij.1).ne'; have hrho := (stateEigenval_pos hL ij.2).ne'
  field_simp [hlam, hrho]

/-- Squared singular value diagonalization `G ⊗ₖ L⁻¹ = Ξ * Φ² * Ξᵀ`. -/
theorem kronecker_controllerGram_inv_eq (hG : (controllerGram M_z zTilde zData ζ).PosDef)
    (hL : L.PosDef) : controllerGram M_z zTilde zData ζ ⊗ₖ L⁻¹ =
      gsvdLeft hG hL * (gsvdPhi hG hL ^ 2) * (gsvdLeft hG hL)ᵀ := by
  have hmul : (controllerGram M_z zTilde zData ζ ⊗ₖ L⁻¹) * gsvdLeft hG hL =
      gsvdLeft hG hL * (gsvdPhi hG hL ^ 2) := by
    rw [gsvdPhi_sq_eq]; ext ⟨l, r⟩ ⟨i, j⟩; rw [Matrix.mul_diagonal]
    have hGeig := congrFun (controllerGram_mulVec_gramEigenvec hG i) l
    have hLeig := congrFun (inv_mulVec_stateEigenvec hL j) r
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hGeig hLeig
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
      gsvdLeft_apply, div_eq_mul_inv]
    trans (∑ l' : ιN, controllerGram M_z zTilde zData ζ l l' * gramEigenvec hG i l') *
      (∑ r' : ιm, L⁻¹ r r' * stateEigenvec hL j r')
    · rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun l' _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r' _ ↦ by ring
    · rw [hGeig, hLeig]; ring
  rw [← Matrix.mul_one (controllerGram M_z zTilde zData ζ ⊗ₖ L⁻¹),
    ← gsvdLeft_mul_transpose_self hG hL, ← Matrix.mul_assoc, hmul]

/-- Right generalized singular matrix `Ψ : Matrix (ParamIdx ιm ιn) (ιN × ιm) ℝ` with columns
`ψ_{i,j} = (1 / √(λ_i ρ_j)) [s_i l_j ; l_j ⊗ ζ⁻² w_i]`. -/
noncomputable def gsvdRight (hG : (controllerGram M_z zTilde zData ζ).PosDef) (hL : L.PosDef) :
    Matrix (ParamIdx ιm ιn) (ιN × ιm) ℝ :=
  Matrix.of fun p ij ↦ (1 / Real.sqrt (gramEigenval hG ij.1 * stateEigenval hL ij.2)) *
    Sum.elim (fun r ↦ gsvdS hG ij.1 * stateEigenvec hL ij.2 r)
      (fun kr ↦ stateEigenvec hL ij.2 kr.1 * (ζ⁻¹ ^ 2 * gsvdW hG ij.1 kr.2)) p
theorem gsvdRight_def (hG : (controllerGram M_z zTilde zData ζ).PosDef) (hL : L.PosDef) :
    gsvdRight hG hL = Matrix.of fun p ij ↦
      (1 / Real.sqrt (gramEigenval hG ij.1 * stateEigenval hL ij.2)) *
        Sum.elim (fun r ↦ gsvdS hG ij.1 * stateEigenvec hL ij.2 r)
          (fun kr ↦ stateEigenvec hL ij.2 kr.1 * (ζ⁻¹ ^ 2 * gsvdW hG ij.1 kr.2)) p := by rfl
@[simp, grind =] theorem gsvdRight_apply_inl (hG : (controllerGram M_z zTilde zData ζ).PosDef)
    (hL : L.PosDef) (r : ιm) (ij : ιN × ιm) : gsvdRight hG hL (Sum.inl r) ij =
      (1 / Real.sqrt (gramEigenval hG ij.1 * stateEigenval hL ij.2)) *
        (gsvdS hG ij.1 * stateEigenvec hL ij.2 r) := by rfl
@[simp, grind =] theorem gsvdRight_apply_inr (hG : (controllerGram M_z zTilde zData ζ).PosDef)
    (hL : L.PosDef) (kr : ιm × ιn) (ij : ιN × ιm) : gsvdRight hG hL (Sum.inr kr) ij =
      (1 / Real.sqrt (gramEigenval hG ij.1 * stateEigenval hL ij.2)) *
        (stateEigenvec hL ij.2 kr.1 * (ζ⁻¹ ^ 2 * gsvdW hG ij.1 kr.2)) := by rfl

private theorem inv_sqrt_mul_self_right {lam rho : ℝ} (hlam : 0 < lam) (hrho : 0 < rho) :
    1 / Real.sqrt (lam * rho) * rho = Real.sqrt (rho / lam) := by
  rw [Real.sqrt_mul hlam.le, Real.sqrt_div hrho.le]; nth_rw 2 [← Real.mul_self_sqrt hrho.le]
  have hlam0 := (Real.sqrt_pos.mpr hlam).ne'; have hrho0 := (Real.sqrt_pos.mpr hrho).ne'
  field_simp [hlam0, hrho0]

/-- Adjoint GSVD relation `M_θ * Ψ = Aᵀ * Ξ * diag(√(ρ_j / λ_i))` linking `Ψ` to `Ξ`. -/
theorem priorPrecision_mul_gsvdRight (hG : (controllerGram M_z zTilde zData ζ).PosDef)
    (hL : L.PosDef) (hζ : ζ ≠ 0) : priorPrecision L M_z zTilde ζ * gsvdRight hG hL =
      (obsMatrix ιm M_z zData)ᵀ * gsvdLeft hG hL * Matrix.diagonal fun ij : ιN × ιm ↦
        Real.sqrt (stateEigenval hL ij.2 / gramEigenval hG ij.1) := by
  ext p ⟨i, j⟩; rw [Matrix.mul_diagonal]
  have hLeig : ∀ r : ιm, ∑ r' : ιm, L r r' * stateEigenvec hL j r' =
      stateEigenval hL j * stateEigenvec hL j r := fun r ↦ by
    simpa [Matrix.mulVec, dotProduct] using congrFun (mulVec_stateEigenvec hL j) r
  have hc_eq := inv_sqrt_mul_self_right (gramEigenval_pos hG i) (stateEigenval_pos hL j)
  rcases p with r | ⟨r, k⟩
  · simp only [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_prod_type,
      priorPrecision_apply_inl_inl, priorPrecision_apply_inl_inr, gsvdRight_apply_inl,
      gsvdRight_apply_inr, Matrix.transpose_apply, obsMatrix_inl, gsvdLeft_apply, ite_mul,
      one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [← Finset.sum_add_distrib]
    trans (∑ r' : ιm, L r r' * stateEigenvec hL j r') *
      (1 / Real.sqrt (gramEigenval hG i * stateEigenval hL j) *
        (gsvdS hG i + ζ⁻¹ ^ 2 * (gsvdW hG i ⬝ᵥ (M_z *ᵥ zTilde))))
    · rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun r' _ ↦ ?_
      have hsum : ∑ k' : ιn, L r r' * (M_z *ᵥ zTilde) k' *
          (1 / Real.sqrt (gramEigenval hG i * stateEigenval hL j) *
            (stateEigenvec hL j r' * (ζ⁻¹ ^ 2 * gsvdW hG i k'))) =
          L r r' * stateEigenvec hL j r' *
            (1 / Real.sqrt (gramEigenval hG i * stateEigenval hL j) *
              (ζ⁻¹ ^ 2 * (gsvdW hG i ⬝ᵥ (M_z *ᵥ zTilde)))) := by
        simp only [dotProduct]; rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hsum]; ring
    · have hcancel : gsvdS hG i + ζ⁻¹ ^ 2 * (gsvdW hG i ⬝ᵥ (M_z *ᵥ zTilde)) =
          ∑ l : ιN, gramEigenvec hG i l := by rw [gsvdS_apply]; simp [dotProduct]
      rw [hLeig r, hcancel, show stateEigenval hL j * stateEigenvec hL j r *
          (1 / Real.sqrt (gramEigenval hG i * stateEigenval hL j) *
            ∑ l : ιN, gramEigenvec hG i l) =
          (∑ l : ιN, gramEigenvec hG i l) * stateEigenvec hL j r *
            (1 / Real.sqrt (gramEigenval hG i * stateEigenval hL j) * stateEigenval hL j) by ring,
        hc_eq, Finset.sum_mul]
  · simp only [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_prod_type,
      priorPrecision_apply_inr_inl, priorPrecision_apply_inr_inr, gsvdRight_apply_inl,
      gsvdRight_apply_inr, Matrix.transpose_apply, obsMatrix_inr, gsvdLeft_apply, ite_mul,
      one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hζ2 : ζ ^ 2 * ζ⁻¹ ^ 2 = 1 := by rw [← mul_pow, mul_inv_cancel₀ hζ, one_pow]
    have hk_sum : ∑ k' : ιn, (ζ ^ 2 * M_z k k' + (M_z *ᵥ zTilde) k * (M_z *ᵥ zTilde) k') *
        (ζ⁻¹ ^ 2 * gsvdW hG i k') = (M_z *ᵥ gsvdW hG i) k +
          (M_z *ᵥ zTilde) k * (ζ⁻¹ ^ 2 * (gsvdW hG i ⬝ᵥ (M_z *ᵥ zTilde))) := by
      have hinner : ∀ k' : ιn, (ζ ^ 2 * M_z k k' + (M_z *ᵥ zTilde) k * (M_z *ᵥ zTilde) k') *
          (ζ⁻¹ ^ 2 * gsvdW hG i k') = M_z k k' * gsvdW hG i k' +
            (M_z *ᵥ zTilde) k * (ζ⁻¹ ^ 2 * (gsvdW hG i k' * (M_z *ᵥ zTilde) k')) := fun k' ↦ by
        rw [show (ζ ^ 2 * M_z k k' + (M_z *ᵥ zTilde) k * (M_z *ᵥ zTilde) k') *
          (ζ⁻¹ ^ 2 * gsvdW hG i k') = (ζ ^ 2 * ζ⁻¹ ^ 2) * (M_z k k' * gsvdW hG i k') +
            (M_z *ᵥ zTilde) k * (ζ⁻¹ ^ 2 * (gsvdW hG i k' * (M_z *ᵥ zTilde) k')) by ring,
          hζ2, one_mul]
      simp_rw [hinner]; rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; rfl
    rw [← Finset.sum_add_distrib]
    trans (∑ r' : ιm, L r r' * stateEigenvec hL j r') *
      (1 / Real.sqrt (gramEigenval hG i * stateEigenval hL j) *
        (gsvdS hG i * (M_z *ᵥ zTilde) k + ((M_z *ᵥ gsvdW hG i) k +
          (M_z *ᵥ zTilde) k * (ζ⁻¹ ^ 2 * (gsvdW hG i ⬝ᵥ (M_z *ᵥ zTilde))))))
    · rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun r' _ ↦ ?_
      have hsum : ∑ k' : ιn,
          L r r' * (ζ ^ 2 * M_z k k' + (M_z *ᵥ zTilde) k * (M_z *ᵥ zTilde) k') *
            (1 / Real.sqrt (gramEigenval hG i * stateEigenval hL j) *
              (stateEigenvec hL j r' * (ζ⁻¹ ^ 2 * gsvdW hG i k'))) =
          L r r' * stateEigenvec hL j r' *
            (1 / Real.sqrt (gramEigenval hG i * stateEigenval hL j) *
              ((M_z *ᵥ gsvdW hG i) k +
                (M_z *ᵥ zTilde) k * (ζ⁻¹ ^ 2 * (gsvdW hG i ⬝ᵥ (M_z *ᵥ zTilde))))) := by
        rw [← hk_sum, Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hsum]; ring
    · have hw : gsvdS hG i * (M_z *ᵥ zTilde) k + ((M_z *ᵥ gsvdW hG i) k +
          (M_z *ᵥ zTilde) k * (ζ⁻¹ ^ 2 * (gsvdW hG i ⬝ᵥ (M_z *ᵥ zTilde)))) =
          ∑ l : ιN, (M_z *ᵥ zData l) k * gramEigenvec hG i l := by
        have hZ : (M_z *ᵥ (controllerDataMatrix zData *ᵥ gramEigenvec hG i)) k =
            ∑ l : ιN, (M_z *ᵥ zData l) k * gramEigenvec hG i l := by
          rw [controllerDataMatrix_mulVec, Matrix.mulVec_sum, Finset.sum_apply]
          exact Finset.sum_congr rfl fun l _ ↦ by
            rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
        rw [← hZ, gsvdS_apply, gsvdW_def, Matrix.mulVec_sub, Matrix.mulVec_smul, Pi.sub_apply,
          Pi.smul_apply, smul_eq_mul]; ring
      rw [hLeig r, hw, show stateEigenval hL j * stateEigenvec hL j r *
          (1 / Real.sqrt (gramEigenval hG i * stateEigenval hL j) *
            ∑ l : ιN, (M_z *ᵥ zData l) k * gramEigenvec hG i l) =
          (∑ l : ιN, (M_z *ᵥ zData l) k * gramEigenvec hG i l) * stateEigenvec hL j r *
            (1 / Real.sqrt (gramEigenval hG i * stateEigenval hL j) * stateEigenval hL j) by ring,
        hc_eq, Finset.sum_mul]
      exact congrArg (· * _) (Finset.sum_congr rfl fun _ _ ↦ mul_assoc _ _ _)

private theorem gsvdPhi_mul_diag_inv (hG : (controllerGram M_z zTilde zData ζ).PosDef)
    (hL : L.PosDef) : gsvdPhi hG hL * Matrix.diagonal (fun ij : ιN × ιm ↦
      Real.sqrt (stateEigenval hL ij.2 / gramEigenval hG ij.1)) = 1 := by
  rw [gsvdPhi_def, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  refine congrArg Matrix.diagonal (funext fun ij ↦ ?_)
  have hlam := (gramEigenval_pos hG ij.1).ne'; have hrho := (stateEigenval_pos hL ij.2).ne'
  rw [← Real.sqrt_mul (div_nonneg (gramEigenval_pos hG ij.1).le (stateEigenval_pos hL ij.2).le),
    show gramEigenval hG ij.1 / stateEigenval hL ij.2 *
      (stateEigenval hL ij.2 / gramEigenval hG ij.1) = 1 by field_simp [hlam, hrho],
    Real.sqrt_one]

/-- `M_θ`-orthonormality `Ψᵀ * M_θ * Ψ = 1` of the right generalized singular vectors. -/
theorem gsvdRight_transpose_mul_priorPrecision_mul_self
    (hG : (controllerGram M_z zTilde zData ζ).PosDef) (hL : L.PosDef) (hMz : M_z.PosDef)
    (hζ : ζ ≠ 0) : (gsvdRight hG hL)ᵀ * priorPrecision L M_z zTilde ζ * gsvdRight hG hL = 1 := by
  classical
  let Mθ := priorPrecision L M_z zTilde ζ; let A := obsMatrix ιm M_z zData
  let Ξ := gsvdLeft hG hL; let Φ := gsvdPhi hG hL
  let Φi := Matrix.diagonal fun ij : ιN × ιm ↦
    Real.sqrt (stateEigenval hL ij.2 / gramEigenval hG ij.1)
  have hMθ_symm : (priorPrecision L M_z zTilde ζ)ᵀ = Mθ :=
    priorPrecision_isSymm hL.isHermitian.isSymm hMz.isHermitian.isSymm zTilde ζ
  have hR : Mθ * gsvdRight hG hL = Aᵀ * Ξ * Φi := priorPrecision_mul_gsvdRight hG hL hζ
  have hL_tr : (gsvdRight hG hL)ᵀ * Mθ = Φi * Ξᵀ * A := by
    simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, Φi, Matrix.diagonal_transpose,
      hMθ_symm, A, Ξ, Matrix.mul_assoc] using
      congrArg Matrix.transpose (priorPrecision_mul_gsvdRight hG hL hζ)
  have hΦiΦ : Φi * Φ = 1 := by
    dsimp only [Φ]; rw [← gsvdPhi_mul_diag_inv hG hL, gsvdPhi_def, Matrix.diagonal_mul_diagonal,
      Matrix.diagonal_mul_diagonal]
    exact congrArg Matrix.diagonal (funext fun _ ↦ mul_comm _ _)
  calc (gsvdRight hG hL)ᵀ * Mθ * gsvdRight hG hL
      = ((gsvdRight hG hL)ᵀ * Mθ) * (Mθ⁻¹ * (Mθ * gsvdRight hG hL)) := by
        rw [← Matrix.mul_assoc Mθ⁻¹, Matrix.nonsing_inv_mul _
          (priorPrecision_posDef hL hMz zTilde hζ).det_pos.ne'.isUnit, Matrix.one_mul]
    _ = Φi * (Ξᵀ * Ξ) * (Φ * Φ) * (Ξᵀ * Ξ) * Φi := by
        rw [hL_tr, hR]; simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc A, ← Matrix.mul_assoc (A * Mθ⁻¹),
          obsMatrix_mul_priorPrecision_inv_mul_transpose hL hMz zTilde zData hζ,
          kronecker_controllerGram_inv_eq hG hL, sq]; simp only [Ξ, Φ, Matrix.mul_assoc]
    _ = 1 := by
        rw [gsvdLeft_transpose_mul_self hG hL, Matrix.mul_one, Matrix.mul_one,
          ← Matrix.mul_assoc, hΦiΦ, Matrix.one_mul, gsvdPhi_mul_diag_inv hG hL]

/-- Generalized singular value decomposition `A = Ξ * Φ * Ψᵀ * M_θ` of `obsMatrix`. -/
theorem obsMatrix_eq_gsvd (hG : (controllerGram M_z zTilde zData ζ).PosDef)
    (hL : L.PosDef) (hMz : M_z.PosDef) (hζ : ζ ≠ 0) :
    obsMatrix ιm M_z zData =
      gsvdLeft hG hL * gsvdPhi hG hL * (gsvdRight hG hL)ᵀ * priorPrecision L M_z zTilde ζ := by
  let Φi := Matrix.diagonal fun ij : ιN × ιm ↦
    Real.sqrt (stateEigenval hL ij.2 / gramEigenval hG ij.1)
  have hL_tr : (gsvdRight hG hL)ᵀ * priorPrecision L M_z zTilde ζ =
      Φi * (gsvdLeft hG hL)ᵀ * obsMatrix ιm M_z zData := by
    simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, Φi, Matrix.diagonal_transpose,
      (priorPrecision_isSymm hL.isHermitian.isSymm hMz.isHermitian.isSymm zTilde ζ).eq,
      Matrix.mul_assoc] using congrArg Matrix.transpose (priorPrecision_mul_gsvdRight hG hL hζ)
  calc obsMatrix ιm M_z zData
      = gsvdLeft hG hL * (gsvdPhi hG hL * Φi) * (gsvdLeft hG hL)ᵀ * obsMatrix ιm M_z zData := by
        rw [gsvdPhi_mul_diag_inv hG hL, Matrix.mul_one, gsvdLeft_mul_transpose_self hG hL,
          Matrix.one_mul]
    _ = gsvdLeft hG hL * gsvdPhi hG hL * (gsvdRight hG hL)ᵀ * priorPrecision L M_z zTilde ζ := by
        simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Φi, ← hL_tr]

/-- Diagonal spectral shrinkage matrix `D = diag(λ_i / (λ_i + α ρ_j))`. -/
noncomputable def gsvdWeightDiag (hG : (controllerGram M_z zTilde zData ζ).PosDef)
    (hL : L.PosDef) (α : ℝ) : Matrix (ιN × ιm) (ιN × ιm) ℝ :=
  Matrix.diagonal fun ij ↦
    gramEigenval hG ij.1 / (gramEigenval hG ij.1 + α * stateEigenval hL ij.2)
theorem gsvdWeightDiag_def (hG : (controllerGram M_z zTilde zData ζ).PosDef) (hL : L.PosDef)
    (α : ℝ) : gsvdWeightDiag hG hL α = Matrix.diagonal fun ij ↦
      gramEigenval hG ij.1 / (gramEigenval hG ij.1 + α * stateEigenval hL ij.2) := by rfl
@[simp, grind =] theorem gsvdWeightDiag_apply (hG : (controllerGram M_z zTilde zData ζ).PosDef)
    (hL : L.PosDef) (α : ℝ) (ij kl : ιN × ιm) : gsvdWeightDiag hG hL α ij kl =
      if ij = kl then gramEigenval hG ij.1 / (gramEigenval hG ij.1 + α * stateEigenval hL ij.2)
      else 0 := by simp [gsvdWeightDiag, Matrix.diagonal_apply]

/-- Each diagonal entry `λ_i / (λ_i + α ρ_j)` of `gsvdWeightDiag` lies in `(0, 1)` for `0 < α`. -/
theorem gsvdWeightDiag_diag_mem_Ioo {α : ℝ} (hG : (controllerGram M_z zTilde zData ζ).PosDef)
    (hL : L.PosDef) (hα : 0 < α) (ij : ιN × ιm) :
    gsvdWeightDiag hG hL α ij ij ∈ Set.Ioo (0 : ℝ) 1 := by
  simp only [gsvdWeightDiag_apply, ↓reduceIte, Set.mem_Ioo]
  have hlam := gramEigenval_pos hG ij.1; have hrho := stateEigenval_pos hL ij.2
  have hden : 0 < gramEigenval hG ij.1 + α * stateEigenval hL ij.2 := by positivity
  exact ⟨div_pos hlam hden, (div_lt_one hden).mpr (lt_add_of_pos_right _ (mul_pos hα hrho))⟩

end GeneralizedSVD

section WoodburyPosteriorCovariance

variable {ιm ιn ιN : Type*} [Fintype ιm] [DecidableEq ιm] [Fintype ιn] [DecidableEq ιn]
  [Fintype ιN] [DecidableEq ιN]
variable {L : Matrix ιm ιm ℝ} {M_z : Matrix ιn ιn ℝ} {zTilde : ιn → ℝ}
  {zData : ιN → ιn → ℝ} {ζ : ℝ}

/-- Inner GSVD matrix `X = α I + Cᵀ Ψ Φ² Ψᵀ C`. -/
noncomputable def gsvdInnerMatrix (hG : (controllerGram M_z zTilde zData ζ).PosDef)
    (hL : L.PosDef) (α : ℝ) : Matrix (ParamIdx ιm ιn) (ParamIdx ιm ιn) ℝ :=
  α • 1 + (priorFactor L M_z zTilde ζ)ᵀ * gsvdRight hG hL * (gsvdPhi hG hL ^ 2) *
    (gsvdRight hG hL)ᵀ * priorFactor L M_z zTilde ζ
theorem gsvdInnerMatrix_def (hG : (controllerGram M_z zTilde zData ζ).PosDef) (hL : L.PosDef)
    (α : ℝ) : gsvdInnerMatrix hG hL α =
      α • 1 + (priorFactor L M_z zTilde ζ)ᵀ * gsvdRight hG hL * (gsvdPhi hG hL ^ 2) *
        (gsvdRight hG hL)ᵀ * priorFactor L M_z zTilde ζ := by rfl
@[simp, grind =] theorem gsvdInnerMatrix_apply (hG : (controllerGram M_z zTilde zData ζ).PosDef)
    (hL : L.PosDef) (α : ℝ) (p q : ParamIdx ιm ιn) : gsvdInnerMatrix hG hL α p q =
      (if p = q then α else 0) +
        (((priorFactor L M_z zTilde ζ)ᵀ * gsvdRight hG hL * (gsvdPhi hG hL ^ 2) *
          (gsvdRight hG hL)ᵀ * priorFactor L M_z zTilde ζ :
          Matrix (ParamIdx ιm ιn) (ParamIdx ιm ιn) ℝ) p q) := by
  simp [gsvdInnerMatrix, Matrix.one_apply]

/-- Factorization `Σ⁻¹ = α⁻¹ • (C * X * Cᵀ)` of the posterior precision matrix. -/
theorem posteriorPrecision_eq_priorFactor_gsvdInnerMatrix {α : ℝ}
    (hG : (controllerGram M_z zTilde zData ζ).PosDef) (hL : L.PosDef) (hMz : M_z.PosDef)
    (hζ : ζ ≠ 0) (hα : 0 < α) :
    posteriorPrecision (priorPrecision L M_z zTilde ζ) (obsMatrix ιm M_z zData) α =
      α⁻¹ • (priorFactor L M_z zTilde ζ * gsvdInnerMatrix hG hL α *
        (priorFactor L M_z zTilde ζ)ᵀ) := by
  let Mθ := priorPrecision L M_z zTilde ζ; let C := priorFactor L M_z zTilde ζ
  let Ξ := gsvdLeft hG hL; let Φ := gsvdPhi hG hL; let Ψ := gsvdRight hG hL
  have hCC : C * Cᵀ = Mθ := priorFactor_mul_transpose_eq_priorPrecision hL hMz zTilde ζ
  have hATA : (obsMatrix ιm M_z zData)ᵀ * obsMatrix ιm M_z zData =
      C * (Cᵀ * Ψ * (Φ ^ 2) * Ψᵀ * C) * Cᵀ := by
    calc (obsMatrix ιm M_z zData)ᵀ * obsMatrix ιm M_z zData
        = Mθ * Ψ * Φ * (Ξᵀ * Ξ) * Φ * Ψᵀ * Mθ := by
          rw [obsMatrix_eq_gsvd hG hL hMz hζ]
          simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Φ, gsvdPhi_def,
            Matrix.diagonal_transpose, (priorPrecision_isSymm hL.isHermitian.isSymm
              hMz.isHermitian.isSymm zTilde ζ).eq, Mθ, Ξ, Ψ, Matrix.mul_assoc]
      _ = C * (Cᵀ * Ψ * (Φ ^ 2) * Ψᵀ * C) * Cᵀ := by
          rw [gsvdLeft_transpose_mul_self hG hL, Matrix.mul_one, sq, ← hCC]
          simp only [Matrix.mul_assoc]
  rw [posteriorPrecision_def, hATA, gsvdInnerMatrix_def, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, smul_add, smul_smul,
    inv_mul_cancel₀ hα.ne', one_smul, hCC]

omit [DecidableEq ιn] in
private theorem gsvdPhi_sq_posDef (hG : (controllerGram M_z zTilde zData ζ).PosDef)
    (hL : L.PosDef) : (gsvdPhi hG hL ^ 2).PosDef := by
  rw [gsvdPhi_sq_eq, Matrix.posDef_diagonal_iff]
  exact fun ij ↦ div_pos (gramEigenval_pos hG ij.1) (stateEigenval_pos hL ij.2)

/-- Positive definiteness of `gsvdInnerMatrix hG hL α` for `0 < α`. -/
theorem gsvdInnerMatrix_posDef {α : ℝ} (hG : (controllerGram M_z zTilde zData ζ).PosDef)
    (hL : L.PosDef) (hα : 0 < α) : (gsvdInnerMatrix hG hL α).PosDef := by
  let U := (priorFactor L M_z zTilde ζ)ᵀ * gsvdRight hG hL
  rw [show gsvdInnerMatrix hG hL α = α • 1 + U * (gsvdPhi hG hL ^ 2) * Uᴴ by
    rw [gsvdInnerMatrix_def, Matrix.conjTranspose_eq_transpose_of_trivial]
    simp only [U, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]]
  exact (Matrix.PosDef.one.smul hα).add_mul_posSemidef_mul_conjTranspose
    (gsvdPhi_sq_posDef hG hL).posSemidef U

/-- Sherman–Morrison–Woodbury inverse `X⁻¹ = α⁻¹ • (1 - Cᵀ * Ψ * D * Ψᵀ * C)` for `0 < α`. -/
theorem gsvdInnerMatrix_inv_eq {α : ℝ} (hG : (controllerGram M_z zTilde zData ζ).PosDef)
    (hL : L.PosDef) (hMz : M_z.PosDef) (hζ : ζ ≠ 0) (hα : 0 < α) :
    (gsvdInnerMatrix hG hL α)⁻¹ =
      α⁻¹ • (1 - (priorFactor L M_z zTilde ζ)ᵀ * gsvdRight hG hL * gsvdWeightDiag hG hL α *
        (gsvdRight hG hL)ᵀ * priorFactor L M_z zTilde ζ) := by
  let U := (priorFactor L M_z zTilde ζ)ᵀ * gsvdRight hG hL
  have hUTU : Uᴴ * U = 1 := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial]
    calc ((priorFactor L M_z zTilde ζ)ᵀ * gsvdRight hG hL)ᵀ * U
        = (gsvdRight hG hL)ᵀ * (priorFactor L M_z zTilde ζ *
            (priorFactor L M_z zTilde ζ)ᵀ) * gsvdRight hG hL := by
          simp only [U, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      _ = 1 := by
          rw [priorFactor_mul_transpose_eq_priorPrecision hL hMz zTilde ζ,
            gsvdRight_transpose_mul_priorPrecision_mul_self hG hL hMz hζ]
  have hP_inv : (α • (1 : Matrix (ParamIdx ιm ιn) (ParamIdx ιm ιn) ℝ))⁻¹ = α⁻¹ • 1 :=
    Matrix.inv_eq_right_inv (by rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul,
      mul_inv_cancel₀ hα.ne', one_smul])
  have hU_term : Uᴴ * (α • (1 : Matrix (ParamIdx ιm ιn) (ParamIdx ιm ιn) ℝ))⁻¹ * U = α⁻¹ • 1 := by
    rw [hP_inv, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hUTU]
  have hcap_inv : ((gsvdPhi hG hL ^ 2)⁻¹ +
      Uᴴ * (α • (1 : Matrix (ParamIdx ιm ιn) (ParamIdx ιm ιn) ℝ))⁻¹ * U)⁻¹ =
      α • gsvdWeightDiag hG hL α := by
    apply Matrix.inv_eq_right_inv
    rw [hU_term, inv_gsvdPhi_sq, gsvdWeightDiag_def, Matrix.mul_smul, Matrix.add_mul,
      Matrix.diagonal_mul_diagonal, Matrix.smul_mul, Matrix.one_mul]
    ext ij kl; by_cases h : ij = kl
    · subst h; have hlam := (gramEigenval_pos hG ij.1).ne'; have hα_ne := hα.ne'
      have hden := (add_pos (gramEigenval_pos hG ij.1)
        (mul_pos hα (stateEigenval_pos hL ij.2))).ne'
      simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.diagonal_apply_eq,
        Matrix.one_apply_eq, smul_eq_mul]
      field_simp [hlam, hden, hα_ne]; ring
    · simp [h]
  rw [show gsvdInnerMatrix hG hL α = α • 1 + U * (gsvdPhi hG hL ^ 2) * Uᴴ by
      rw [gsvdInnerMatrix_def, Matrix.conjTranspose_eq_transpose_of_trivial]
      simp only [U, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc],
    Matrix.PosDef.woodbury_inv_eq_sub' (Matrix.PosDef.one.smul hα) (gsvdPhi_sq_posDef hG hL) U,
    hcap_inv, hP_inv, Matrix.conjTranspose_eq_transpose_of_trivial]
  simp only [U, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_smul, smul_sub]
  congr 1; rw [show α⁻¹ * (α * α⁻¹) = α⁻¹ by field_simp [hα.ne']]; simp only [Matrix.mul_assoc]

/-- Closed-form posterior covariance `posteriorCovariance M_θ A α = M_θ⁻¹ - Ψ * D * Ψᵀ`. -/
theorem posteriorCovariance_eq_priorInv_sub_gsvd {α : ℝ}
    (hG : (controllerGram M_z zTilde zData ζ).PosDef) (hL : L.PosDef) (hMz : M_z.PosDef)
    (hζ : ζ ≠ 0) (hα : 0 < α) :
    posteriorCovariance (priorPrecision L M_z zTilde ζ) (obsMatrix ιm M_z zData) α =
      (priorPrecision L M_z zTilde ζ)⁻¹ -
        gsvdRight hG hL * gsvdWeightDiag hG hL α * (gsvdRight hG hL)ᵀ := by
  let C := priorFactor L M_z zTilde ζ; let Ci := priorFactorInv L M_z zTilde ζ
  let X := gsvdInnerMatrix hG hL α; let Ψ := gsvdRight hG hL; let D := gsvdWeightDiag hG hL α
  have hCCi : C * Ci = 1 := priorFactor_mul_priorFactorInv hL hMz zTilde hζ
  have hC_tr : Cᵀ * Ciᵀ = 1 := by
    rw [← Matrix.transpose_mul, priorFactorInv_mul_priorFactor hL hMz zTilde hζ,
      Matrix.transpose_one]
  have hCi_tr : Ciᵀ * Cᵀ = 1 := by rw [← Matrix.transpose_mul, hCCi, Matrix.transpose_one]
  have hXXi : X * X⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ (gsvdInnerMatrix_posDef hG hL hα).det_pos.ne'.isUnit
  rw [show posteriorCovariance (priorPrecision L M_z zTilde ζ)
      (obsMatrix ιm M_z zData) α = α • (Ciᵀ * X⁻¹ * Ci) by
    rw [posteriorCovariance_def]; apply Matrix.inv_eq_right_inv
    rw [posteriorPrecision_eq_priorFactor_gsvdInnerMatrix hG hL hMz hζ hα,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hα.ne', one_smul]
    calc C * X * Cᵀ * (Ciᵀ * X⁻¹ * Ci)
        = C * (X * ((Cᵀ * Ciᵀ) * X⁻¹)) * Ci := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hC_tr, Matrix.one_mul, hXXi, Matrix.mul_one, hCCi],
    gsvdInnerMatrix_inv_eq hG hL hMz hζ hα]
  simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, mul_inv_cancel₀ hα.ne',
    one_smul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
  rw [← priorPrecision_inv_eq hL hMz zTilde hζ]; congr 1
  calc Ciᵀ * (Cᵀ * Ψ * D * Ψᵀ * C) * Ci = (Ciᵀ * Cᵀ) * Ψ * D * Ψᵀ * (C * Ci) := by
        simp only [Matrix.mul_assoc]
    _ = Ψ * D * Ψᵀ := by rw [hCi_tr, hCCi, Matrix.one_mul, Matrix.mul_one]

/-- Closed-form posterior covariance directly from `LinearIndependent ℝ zData`. -/
theorem posteriorCovariance_eq_priorInv_sub_gsvd_of_linearIndependent {α : ℝ}
    (hL : L.PosDef) (hMz : M_z.PosDef) (hz : LinearIndependent ℝ zData)
    (hζ : ζ ≠ 0) (hα : 0 < α) :
    let hG := controllerGram_posDef hMz zTilde hz hζ
    posteriorCovariance (priorPrecision L M_z zTilde ζ) (obsMatrix ιm M_z zData) α =
      (priorPrecision L M_z zTilde ζ)⁻¹ -
        gsvdRight hG hL * gsvdWeightDiag hG hL α * (gsvdRight hG hL)ᵀ := by
  exact posteriorCovariance_eq_priorInv_sub_gsvd (controllerGram_posDef hMz zTilde hz hζ)
    hL hMz hζ hα

end WoodburyPosteriorCovariance

end Papers.arxiv_2210_09044
