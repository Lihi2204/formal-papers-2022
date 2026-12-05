module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gilles Mordant, "About limiting spectral
   distributions of block-rescaled empirical covariance matrices", arXiv:2201.07621,
   https://arxiv.org/abs/2201.07621. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import TauCeti.Analysis.Matrix.SpectralMeasure.Basic
public import TauCeti.Analysis.Matrix.Sqrt
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Gaussian.Basic

/-!
# Core Matrix and Bures–Wasserstein Definitions for Block-Rescaled Covariance Matrices

This module defines the algebraic, spectral, and optimal-transport objects for Mordant's paper
`arXiv:2201.07621v1` (*About limiting spectral distributions of block-rescaled empirical
covariance matrices*):

1. **Block covariance and standardized correlation matrices**: `blockCov`, `blockDiagCov`,
   `UpsilonBlock`, `standardizedBlockCorr`, `offDiagCorrBlock`, `tildeSigma`, `tildeSigmaZero`,
   `tildeCorr`, `upperLeftSubmatrix`, `blockCorrSpectralMeasure`, and
   `sampleBlockCorrSpectralMeasure`, along with the adjusted RV trace identity, similarity/scale
   invariance, and characteristic-polynomial equivalence with `Σ * Σ₀⁻¹`.
2. **Bures–Wasserstein dependence coefficient**: `buresSqDist` (the factor-`1/2` normalization of
   `TauCeti.gaussianWassersteinSq` matching the Bures–Wasserstein convention), `GammaBures`, and
   `buresDependenceCoeff`.

## Source correspondence

* `LSD_blockCov.tex` (`arXiv:2201.07621v1`), Introduction (lines 68–92), §1 (lines 98–131),
  §1.1 (lines 147–159), and §1.3 equation `\eqref{eq: Decomp}` (lines 206–210).

## Source Notes

None in these definitions; the two finite-sample/parameter discrepancies elsewhere in the source are
recorded in `README.md` (`## Formalization Notes`).
-/

public section

noncomputable section

open MeasureTheory Real
open scoped Matrix MatrixOrder ComplexOrder ENNReal NNReal

namespace Papers.arxiv_2201_07621

/-! ### Part 1: Block covariance, standardized correlation, and sample matrices -/

section BlockMatrices

variable {α β γ : Type*}

/-- The `(α ⊕ β) × (α ⊕ β)` block covariance matrix `[[S₁, Ψ], [Ψᵀ, S₂]]`. -/
def blockCov (S₁ : Matrix α α ℝ) (Ψ : Matrix α β ℝ) (S₂ : Matrix β β ℝ) :
    Matrix (α ⊕ β) (α ⊕ β) ℝ :=
  Matrix.fromBlocks S₁ Ψ Ψᵀ S₂

/-- Definitional expansion of `blockCov`. -/
theorem blockCov_def (S₁ : Matrix α α ℝ) (Ψ : Matrix α β ℝ) (S₂ : Matrix β β ℝ) :
    blockCov S₁ Ψ S₂ = Matrix.fromBlocks S₁ Ψ Ψᵀ S₂ := by rfl

/-- Top-left block evaluation of `blockCov`. -/
@[simp]
theorem blockCov_apply_inl_inl (S₁ : Matrix α α ℝ) (Ψ : Matrix α β ℝ) (S₂ : Matrix β β ℝ)
    (i j : α) : blockCov S₁ Ψ S₂ (Sum.inl i) (Sum.inl j) = S₁ i j := by rfl

/-- Top-right block evaluation of `blockCov`. -/
@[simp]
theorem blockCov_apply_inl_inr (S₁ : Matrix α α ℝ) (Ψ : Matrix α β ℝ) (S₂ : Matrix β β ℝ)
    (i : α) (j : β) : blockCov S₁ Ψ S₂ (Sum.inl i) (Sum.inr j) = Ψ i j := by rfl

/-- Bottom-left block evaluation of `blockCov`. -/
@[simp]
theorem blockCov_apply_inr_inl (S₁ : Matrix α α ℝ) (Ψ : Matrix α β ℝ) (S₂ : Matrix β β ℝ)
    (i : β) (j : α) : blockCov S₁ Ψ S₂ (Sum.inr i) (Sum.inl j) = Ψ j i := by rfl

/-- Bottom-right block evaluation of `blockCov`. -/
@[simp]
theorem blockCov_apply_inr_inr (S₁ : Matrix α α ℝ) (Ψ : Matrix α β ℝ) (S₂ : Matrix β β ℝ)
    (i j : β) : blockCov S₁ Ψ S₂ (Sum.inr i) (Sum.inr j) = S₂ i j := by rfl

/-- `blockCov S₁ Ψ S₂` is Hermitian whenever its diagonal blocks are Hermitian. -/
theorem isHermitian_blockCov {S₁ : Matrix α α ℝ} {S₂ : Matrix β β ℝ}
    (h₁ : S₁.IsHermitian) (h₂ : S₂.IsHermitian) (Ψ : Matrix α β ℝ) :
    (blockCov S₁ Ψ S₂).IsHermitian := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;>
    simp only [Matrix.conjTranspose_apply, star_trivial, blockCov_apply_inl_inl,
      blockCov_apply_inl_inr, blockCov_apply_inr_inl, blockCov_apply_inr_inr]
  · simpa [Matrix.conjTranspose_apply, star_trivial] using congrFun (congrFun h₁.eq i) j
  · simpa [Matrix.conjTranspose_apply, star_trivial] using congrFun (congrFun h₂.eq i) j

/-- The block-diagonal covariance matrix `Σ₀ = [[S₁, 0], [0, S₂]]`. -/
def blockDiagCov (S₁ : Matrix α α ℝ) (S₂ : Matrix β β ℝ) :
    Matrix (α ⊕ β) (α ⊕ β) ℝ :=
  Matrix.fromBlocks S₁ 0 0 S₂

/-- Definitional expansion of `blockDiagCov`. -/
theorem blockDiagCov_def (S₁ : Matrix α α ℝ) (S₂ : Matrix β β ℝ) :
    blockDiagCov S₁ S₂ = Matrix.fromBlocks S₁ 0 0 S₂ := by rfl

/-- `blockDiagCov S₁ S₂` equals `blockCov S₁ 0 S₂`. -/
theorem blockDiagCov_eq_blockCov_zero (S₁ : Matrix α α ℝ) (S₂ : Matrix β β ℝ) :
    blockDiagCov S₁ S₂ = blockCov S₁ 0 S₂ := by
  simp [blockDiagCov_def, blockCov_def]

@[simp]
theorem blockDiagCov_apply_inl_inl (S₁ : Matrix α α ℝ) (S₂ : Matrix β β ℝ) (i j : α) :
    blockDiagCov S₁ S₂ (Sum.inl i) (Sum.inl j) = S₁ i j := by rfl

@[simp]
theorem blockDiagCov_apply_inl_inr (S₁ : Matrix α α ℝ) (S₂ : Matrix β β ℝ) (i : α) (j : β) :
    blockDiagCov S₁ S₂ (Sum.inl i) (Sum.inr j) = 0 := by rfl

@[simp]
theorem blockDiagCov_apply_inr_inl (S₁ : Matrix α α ℝ) (S₂ : Matrix β β ℝ) (i : β) (j : α) :
    blockDiagCov S₁ S₂ (Sum.inr i) (Sum.inl j) = 0 := by rfl

@[simp]
theorem blockDiagCov_apply_inr_inr (S₁ : Matrix α α ℝ) (S₂ : Matrix β β ℝ) (i j : β) :
    blockDiagCov S₁ S₂ (Sum.inr i) (Sum.inr j) = S₂ i j := by rfl

@[simp]
theorem blockDiagCov_one_one [DecidableEq α] [DecidableEq β] :
    blockDiagCov (1 : Matrix α α ℝ) (1 : Matrix β β ℝ) = 1 := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> simp [Matrix.one_apply]

/-- `blockDiagCov S₁ S₂` is Hermitian whenever `S₁` and `S₂` are Hermitian. -/
theorem isHermitian_blockDiagCov {S₁ : Matrix α α ℝ} {S₂ : Matrix β β ℝ}
    (h₁ : S₁.IsHermitian) (h₂ : S₂.IsHermitian) :
    (blockDiagCov S₁ S₂).IsHermitian := by
  rw [blockDiagCov_eq_blockCov_zero]
  exact isHermitian_blockCov h₁ h₂ 0

section FintypeBlocks

/-- `blockDiagCov S₁ S₂` is positive semidefinite when `S₁` and `S₂` are positive semidefinite. -/
theorem posSemidef_blockDiagCov [Finite α] [Finite β] {S₁ : Matrix α α ℝ} {S₂ : Matrix β β ℝ}
    (h₁ : S₁.PosSemidef) (h₂ : S₂.PosSemidef) :
    (blockDiagCov S₁ S₂).PosSemidef := by
  classical
  have := Fintype.ofFinite α
  have := Fintype.ofFinite β
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_blockDiagCov h₁.isHermitian h₂.isHermitian, fun x ↦ ?_⟩
  have hq : star x ⬝ᵥ (blockDiagCov S₁ S₂ *ᵥ x) =
      star (x ∘ Sum.inl) ⬝ᵥ (S₁ *ᵥ (x ∘ Sum.inl)) +
        star (x ∘ Sum.inr) ⬝ᵥ (S₂ *ᵥ (x ∘ Sum.inr)) := by
    simp [blockDiagCov_def, dotProduct, Matrix.mulVec, Fintype.sum_sum_type,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂, mul_add]
  rw [hq]
  exact add_nonneg ((Matrix.posSemidef_iff_dotProduct_mulVec.mp h₁).2 _)
    ((Matrix.posSemidef_iff_dotProduct_mulVec.mp h₂).2 _)

/-- `blockDiagCov S₁ S₂` is positive definite when `S₁` and `S₂` are positive definite. -/
theorem posDef_blockDiagCov [Finite α] [Finite β] {S₁ : Matrix α α ℝ} {S₂ : Matrix β β ℝ}
    (h₁ : S₁.PosDef) (h₂ : S₂.PosDef) :
    (blockDiagCov S₁ S₂).PosDef := by
  classical
  have := Fintype.ofFinite α
  have := Fintype.ofFinite β
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_blockDiagCov h₁.isHermitian h₂.isHermitian, fun x hx ↦ ?_⟩
  have hq : star x ⬝ᵥ (blockDiagCov S₁ S₂ *ᵥ x) =
      star (x ∘ Sum.inl) ⬝ᵥ (S₁ *ᵥ (x ∘ Sum.inl)) +
        star (x ∘ Sum.inr) ⬝ᵥ (S₂ *ᵥ (x ∘ Sum.inr)) := by
    simp [blockDiagCov_def, dotProduct, Matrix.mulVec, Fintype.sum_sum_type,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂, mul_add]
  rw [hq]
  have hne : x ∘ Sum.inl ≠ 0 ∨ x ∘ Sum.inr ≠ 0 := by
    by_contra h
    push Not at h
    apply hx
    ext i
    rcases i with i | i
    · exact congrFun h.1 i
    · exact congrFun h.2 i
  rcases hne with hl | hr
  · exact add_pos_of_pos_of_nonneg ((Matrix.posDef_iff_dotProduct_mulVec.mp h₁).2 hl)
      ((Matrix.posSemidef_iff_dotProduct_mulVec.mp h₂.posSemidef).2 _)
  · exact add_pos_of_nonneg_of_pos
      ((Matrix.posSemidef_iff_dotProduct_mulVec.mp h₁.posSemidef).2 _)
      ((Matrix.posDef_iff_dotProduct_mulVec.mp h₂).2 hr)

/-- Block multiplication rule for `blockDiagCov`. -/
@[simp]
theorem blockDiagCov_mul [Fintype α] [Fintype β] (A₁ B₁ : Matrix α α ℝ) (A₂ B₂ : Matrix β β ℝ) :
    blockDiagCov A₁ A₂ * blockDiagCov B₁ B₂ = blockDiagCov (A₁ * B₁) (A₂ * B₂) := by
  simp [blockDiagCov_def, Matrix.fromBlocks_multiply]

end FintypeBlocks

section TildeMatrices

variable [Fintype γ]

/-- The unnormalized sample block covariance matrix `\tilde{Σ}` built from `X : Matrix α γ ℝ`
and `Y : Matrix β γ ℝ` (`LSD_blockCov.tex` line 152). -/
def tildeSigma (X : Matrix α γ ℝ) (Y : Matrix β γ ℝ) :
    Matrix (α ⊕ β) (α ⊕ β) ℝ :=
  blockCov (X * Xᵀ) (X * Yᵀ) (Y * Yᵀ)

/-- Definitional expansion of `tildeSigma`. -/
theorem tildeSigma_def (X : Matrix α γ ℝ) (Y : Matrix β γ ℝ) :
    tildeSigma X Y = blockCov (X * Xᵀ) (X * Yᵀ) (Y * Yᵀ) := by rfl

/-- The block-diagonal counterpart `\tilde{Σ}₀` (`LSD_blockCov.tex` line 154). -/
def tildeSigmaZero (X : Matrix α γ ℝ) (Y : Matrix β γ ℝ) :
    Matrix (α ⊕ β) (α ⊕ β) ℝ :=
  blockDiagCov (X * Xᵀ) (Y * Yᵀ)

/-- Definitional expansion of `tildeSigmaZero`. -/
theorem tildeSigmaZero_def (X : Matrix α γ ℝ) (Y : Matrix β γ ℝ) :
    tildeSigmaZero X Y = blockDiagCov (X * Xᵀ) (Y * Yᵀ) := by rfl

/-- `tildeSigma X Y` is always positive semidefinite because it equals `Z * Zᴴ` for the vertically
stacked matrix `Z = [X; Y]`. -/
theorem posSemidef_tildeSigma [Finite α] [Finite β] (X : Matrix α γ ℝ) (Y : Matrix β γ ℝ) :
    (tildeSigma X Y).PosSemidef := by
  let Z : Matrix (α ⊕ β) γ ℝ := Matrix.of fun i k ↦
    match i with | Sum.inl r => X r k | Sum.inr r => Y r k
  have hZZ : Z * Zᴴ = tildeSigma X Y := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      simp only [Z, tildeSigma_def, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Matrix.of_apply, star_trivial, blockCov_apply_inl_inl, blockCov_apply_inl_inr,
        blockCov_apply_inr_inl, blockCov_apply_inr_inr, Matrix.transpose_apply]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  rw [← hZZ]
  exact Matrix.posSemidef_self_mul_conjTranspose Z

end TildeMatrices

/-- The CFC square root of `blockDiagCov S₁ S₂` is `blockDiagCov (CFC.sqrt S₁) (CFC.sqrt S₂)`. -/
theorem cfc_sqrt_blockDiagCov [Fintype α] [Fintype β]
    {S₁ : Matrix α α ℝ} {S₂ : Matrix β β ℝ}
    (h₁ : S₁.PosSemidef) (h₂ : S₂.PosSemidef) :
    let _ := Classical.decEq α
    let _ := Classical.decEq β
    CFC.sqrt (blockDiagCov S₁ S₂) = blockDiagCov (CFC.sqrt S₁) (CFC.sqrt S₂) := by
  classical
  have : Finite α := inferInstance
  have : Finite β := inferInstance
  have h1s : (CFC.sqrt S₁).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S₁)
  have h2s : (CFC.sqrt S₂).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S₂)
  rw [CFC.sqrt_eq_iff (blockDiagCov S₁ S₂) (blockDiagCov (CFC.sqrt S₁) (CFC.sqrt S₂))
    (posSemidef_blockDiagCov h₁ h₂).nonneg (posSemidef_blockDiagCov h1s h2s).nonneg,
    blockDiagCov_mul, CFC.sqrt_mul_sqrt_self S₁ h₁.nonneg,
    CFC.sqrt_mul_sqrt_self S₂ h₂.nonneg]

private theorem posDef_cfc_sqrt {S : Matrix γ γ ℝ} [Fintype γ] (hS : S.PosDef) :
    let _ := Classical.decEq γ
    (CFC.sqrt S).PosDef := by
  classical
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨(Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S)).isHermitian, fun x hx ↦ ?_⟩
  by_contra hle
  push Not at hle
  have hpos : (CFC.sqrt S).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S)
  have hnn := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hpos).2 x
  have h0 : star x ⬝ᵥ (CFC.sqrt S *ᵥ x) = 0 := le_antisymm hle hnn
  have hker : CFC.sqrt S *ᵥ x = 0 := hpos.dotProduct_mulVec_zero_iff.mp h0
  have hsq : (CFC.sqrt S * CFC.sqrt S) *ᵥ x = 0 := by
    rw [← Matrix.mulVec_mulVec, hker, Matrix.mulVec_zero]
  rw [CFC.sqrt_mul_sqrt_self S hS.posSemidef.nonneg] at hsq
  have hxpos := (Matrix.posDef_iff_dotProduct_mulVec.mp hS).2 hx
  rw [hsq, dotProduct_zero] at hxpos
  exact lt_irrefl 0 hxpos

section DecidableFintypeBlocks

variable [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

/-- Determinant of a block-diagonal covariance matrix. -/
theorem det_blockDiagCov (S₁ : Matrix α α ℝ) (S₂ : Matrix β β ℝ) :
    (blockDiagCov S₁ S₂).det = S₁.det * S₂.det := by
  rw [blockDiagCov_def, Matrix.det_fromBlocks_zero₁₂]

/-- The inverse of `blockDiagCov S₁ S₂` for positive-definite blocks is
`blockDiagCov S₁⁻¹ S₂⁻¹`. -/
theorem inv_blockDiagCov {S₁ : Matrix α α ℝ} {S₂ : Matrix β β ℝ}
    (h₁ : S₁.PosDef) (h₂ : S₂.PosDef) :
    (blockDiagCov S₁ S₂)⁻¹ = blockDiagCov S₁⁻¹ S₂⁻¹ := by
  have h₁_unit : IsUnit S₁.det := isUnit_iff_ne_zero.mpr h₁.det_pos.ne'
  have h₂_unit : IsUnit S₂.det := isUnit_iff_ne_zero.mpr h₂.det_pos.ne'
  refine Matrix.inv_eq_right_inv ?_
  rw [blockDiagCov_mul, Matrix.mul_nonsing_inv _ h₁_unit,
    Matrix.mul_nonsing_inv _ h₂_unit, blockDiagCov_one_one]

private theorem inv_cfc_sqrt_det_ne_zero {S : Matrix γ γ ℝ} [Fintype γ] [DecidableEq γ]
    (hS : S.PosDef) : (CFC.sqrt S).det ≠ 0 := by
  classical
  intro h0
  have hpos := hS.det_pos
  have hsq : CFC.sqrt S * CFC.sqrt S = S := CFC.sqrt_mul_sqrt_self S hS.posSemidef.nonneg
  rw [← hsq, Matrix.det_mul, h0, mul_zero] at hpos
  exact lt_irrefl 0 hpos

private theorem inv_cfc_sqrt_mul_inv_cfc_sqrt {S : Matrix γ γ ℝ} [Fintype γ] [DecidableEq γ]
    (hS : S.PosDef) : (CFC.sqrt S)⁻¹ * (CFC.sqrt S)⁻¹ = S⁻¹ := by
  classical
  have hsq : CFC.sqrt S * CFC.sqrt S = S := CFC.sqrt_mul_sqrt_self S hS.posSemidef.nonneg
  have _ : IsUnit (CFC.sqrt S).det := isUnit_iff_ne_zero.mpr (inv_cfc_sqrt_det_ne_zero hS)
  rw [← Matrix.mul_inv_rev, hsq]

private theorem inv_cfc_sqrt_transpose {S : Matrix γ γ ℝ} [Fintype γ] [DecidableEq γ] :
    ((CFC.sqrt S)⁻¹)ᵀ = (CFC.sqrt S)⁻¹ := by
  classical
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.conjTranspose_nonsing_inv,
    Matrix.conjTranspose_eq_transpose_of_trivial]
  have hh : (CFC.sqrt S).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S)).isHermitian
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at hh
  rw [hh]

/-- The off-diagonal standardized block `Υ = S₁⁻¹/² * Ψ * S₂⁻¹/²`. -/
def UpsilonBlock (S₁ : Matrix α α ℝ) (Ψ : Matrix α β ℝ) (S₂ : Matrix β β ℝ) :
    Matrix α β ℝ :=
  (CFC.sqrt S₁)⁻¹ * Ψ * (CFC.sqrt S₂)⁻¹

/-- Definitional expansion of `UpsilonBlock`. -/
theorem UpsilonBlock_def (S₁ : Matrix α α ℝ) (Ψ : Matrix α β ℝ) (S₂ : Matrix β β ℝ) :
    UpsilonBlock S₁ Ψ S₂ = (CFC.sqrt S₁)⁻¹ * Ψ * (CFC.sqrt S₂)⁻¹ := by rfl

/-- The standardized block correlation matrix `R = Σ₀⁻¹/² * Σ * Σ₀⁻¹/²`. -/
def standardizedBlockCorr (S₁ : Matrix α α ℝ) (Ψ : Matrix α β ℝ) (S₂ : Matrix β β ℝ) :
    Matrix (α ⊕ β) (α ⊕ β) ℝ :=
  (CFC.sqrt (blockDiagCov S₁ S₂))⁻¹ * blockCov S₁ Ψ S₂ * (CFC.sqrt (blockDiagCov S₁ S₂))⁻¹

/-- Definitional expansion of `standardizedBlockCorr`. -/
theorem standardizedBlockCorr_def (S₁ : Matrix α α ℝ) (Ψ : Matrix α β ℝ) (S₂ : Matrix β β ℝ) :
    standardizedBlockCorr S₁ Ψ S₂ =
      (CFC.sqrt (blockDiagCov S₁ S₂))⁻¹ * blockCov S₁ Ψ S₂ *
        (CFC.sqrt (blockDiagCov S₁ S₂))⁻¹ := by rfl

/-- `standardizedBlockCorr S₁ Ψ S₂` is Hermitian whenever `S₁` and `S₂` are Hermitian. -/
theorem isHermitian_standardizedBlockCorr {S₁ : Matrix α α ℝ} {S₂ : Matrix β β ℝ}
    (h₁ : S₁.IsHermitian) (h₂ : S₂.IsHermitian) (Ψ : Matrix α β ℝ) :
    (standardizedBlockCorr S₁ Ψ S₂).IsHermitian := by
  rw [standardizedBlockCorr_def]
  have hsym : ((CFC.sqrt (blockDiagCov S₁ S₂))⁻¹)ᴴ = (CFC.sqrt (blockDiagCov S₁ S₂))⁻¹ := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, inv_cfc_sqrt_transpose]
  nth_rewrite 1 [← hsym]
  exact Matrix.isHermitian_conjTranspose_mul_mul _ (isHermitian_blockCov h₁ h₂ Ψ)

/-- When `S₁` and `S₂` are positive definite, `standardizedBlockCorr S₁ Ψ S₂` equals
`blockCov 1 (UpsilonBlock S₁ Ψ S₂) 1 = [[I_p, Υ], [Υᵀ, I_q]]`. -/
theorem standardizedBlockCorr_eq_blockCov {S₁ : Matrix α α ℝ} {S₂ : Matrix β β ℝ}
    (h₁ : S₁.PosDef) (h₂ : S₂.PosDef) (Ψ : Matrix α β ℝ) :
    standardizedBlockCorr S₁ Ψ S₂ = blockCov 1 (UpsilonBlock S₁ Ψ S₂) 1 := by
  classical
  have h1s := posDef_cfc_sqrt h₁
  have h2s := posDef_cfc_sqrt h₂
  rw [standardizedBlockCorr_def, cfc_sqrt_blockDiagCov h₁.posSemidef h₂.posSemidef,
    inv_blockDiagCov h1s h2s, blockDiagCov_def, blockCov_def, blockCov_def,
    UpsilonBlock_def, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  have h1sq : (CFC.sqrt S₁)⁻¹ * S₁ * (CFC.sqrt S₁)⁻¹ = 1 := by
    have hsq : CFC.sqrt S₁ * CFC.sqrt S₁ = S₁ := CFC.sqrt_mul_sqrt_self S₁ h₁.posSemidef.nonneg
    have hunit : IsUnit (CFC.sqrt S₁).det := isUnit_iff_ne_zero.mpr (inv_cfc_sqrt_det_ne_zero h₁)
    calc
      (CFC.sqrt S₁)⁻¹ * S₁ * (CFC.sqrt S₁)⁻¹
          = (CFC.sqrt S₁)⁻¹ * (CFC.sqrt S₁ * CFC.sqrt S₁) * (CFC.sqrt S₁)⁻¹ := by
            nth_rewrite 2 [← hsq]; rfl
      _ = ((CFC.sqrt S₁)⁻¹ * CFC.sqrt S₁) * (CFC.sqrt S₁ * (CFC.sqrt S₁)⁻¹) := by
            simp only [Matrix.mul_assoc]
      _ = 1 * 1 := by rw [Matrix.nonsing_inv_mul _ hunit, Matrix.mul_nonsing_inv _ hunit]
      _ = 1 := Matrix.one_mul 1
  have h2sq : (CFC.sqrt S₂)⁻¹ * S₂ * (CFC.sqrt S₂)⁻¹ = 1 := by
    have hsq : CFC.sqrt S₂ * CFC.sqrt S₂ = S₂ := CFC.sqrt_mul_sqrt_self S₂ h₂.posSemidef.nonneg
    have hunit : IsUnit (CFC.sqrt S₂).det := isUnit_iff_ne_zero.mpr (inv_cfc_sqrt_det_ne_zero h₂)
    calc
      (CFC.sqrt S₂)⁻¹ * S₂ * (CFC.sqrt S₂)⁻¹
          = (CFC.sqrt S₂)⁻¹ * (CFC.sqrt S₂ * CFC.sqrt S₂) * (CFC.sqrt S₂)⁻¹ := by
            nth_rewrite 2 [← hsq]; rfl
      _ = ((CFC.sqrt S₂)⁻¹ * CFC.sqrt S₂) * (CFC.sqrt S₂ * (CFC.sqrt S₂)⁻¹) := by
            simp only [Matrix.mul_assoc]
      _ = 1 * 1 := by rw [Matrix.nonsing_inv_mul _ hunit, Matrix.mul_nonsing_inv _ hunit]
      _ = 1 := Matrix.one_mul 1
  congr 1 <;> simp [h1sq, h2sq, inv_cfc_sqrt_transpose, Matrix.mul_assoc]

/-- If `blockCov S₁ Ψ S₂` is positive semidefinite, so is `standardizedBlockCorr S₁ Ψ S₂`. -/
theorem posSemidef_standardizedBlockCorr {S₁ : Matrix α α ℝ} {S₂ : Matrix β β ℝ}
    {Ψ : Matrix α β ℝ} (hS : (blockCov S₁ Ψ S₂).PosSemidef) :
    (standardizedBlockCorr S₁ Ψ S₂).PosSemidef := by
  rw [standardizedBlockCorr_def]
  have hsym : ((CFC.sqrt (blockDiagCov S₁ S₂))⁻¹)ᴴ = (CFC.sqrt (blockDiagCov S₁ S₂))⁻¹ := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, inv_cfc_sqrt_transpose]
  nth_rewrite 1 [← hsym]
  exact hS.conjTranspose_mul_mul_same _

/-- **Adjusted RV trace identity** (`LSD_blockCov.tex` lines 82–84): for positive-definite `S₁`,
`S₂`, `(card α)⁻¹ * tr (Υ * Υᵀ) = (card α)⁻¹ * tr (Ψ * S₂⁻¹ * Ψᵀ * S₁⁻¹)`. -/
theorem trace_upsilonBlock_mul_transpose {S₁ : Matrix α α ℝ} {S₂ : Matrix β β ℝ}
    (h₁ : S₁.PosDef) (h₂ : S₂.PosDef) (Ψ : Matrix α β ℝ) :
    (Fintype.card α : ℝ)⁻¹ * (UpsilonBlock S₁ Ψ S₂ * (UpsilonBlock S₁ Ψ S₂)ᵀ).trace =
      (Fintype.card α : ℝ)⁻¹ * (Ψ * S₂⁻¹ * Ψᵀ * S₁⁻¹).trace := by
  congr 1
  rw [UpsilonBlock_def, Matrix.transpose_mul, Matrix.transpose_mul, inv_cfc_sqrt_transpose,
    inv_cfc_sqrt_transpose]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (CFC.sqrt S₂)⁻¹ (CFC.sqrt S₂)⁻¹ _, inv_cfc_sqrt_mul_inv_cfc_sqrt h₂]
  simp only [← Matrix.mul_assoc]
  rw [Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (CFC.sqrt S₁)⁻¹ (CFC.sqrt S₁)⁻¹ _, inv_cfc_sqrt_mul_inv_cfc_sqrt h₁,
    Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]

/-- The off-diagonal correlation matrix `C = [[0, Ψ * S₂⁻¹], [Ψᵀ * S₁⁻¹, 0]]`. -/
def offDiagCorrBlock (S₁ : Matrix α α ℝ) (Ψ : Matrix α β ℝ) (S₂ : Matrix β β ℝ) :
    Matrix (α ⊕ β) (α ⊕ β) ℝ :=
  Matrix.fromBlocks 0 (Ψ * S₂⁻¹) (Ψᵀ * S₁⁻¹) 0

/-- Definitional expansion of `offDiagCorrBlock`. -/
theorem offDiagCorrBlock_def (S₁ : Matrix α α ℝ) (Ψ : Matrix α β ℝ) (S₂ : Matrix β β ℝ) :
    offDiagCorrBlock S₁ Ψ S₂ = Matrix.fromBlocks 0 (Ψ * S₂⁻¹) (Ψᵀ * S₁⁻¹) 0 := by rfl

/-- Equation `\eqref{eq: Decomp}` (`LSD_blockCov.tex` lines 208–209):
`Σ * Σ₀⁻¹ = I + C`. -/
theorem blockCov_mul_inv_blockDiagCov_eq_one_add {S₁ : Matrix α α ℝ} {S₂ : Matrix β β ℝ}
    (h₁ : S₁.PosDef) (h₂ : S₂.PosDef) (Ψ : Matrix α β ℝ) :
    blockCov S₁ Ψ S₂ * (blockDiagCov S₁ S₂)⁻¹ = 1 + offDiagCorrBlock S₁ Ψ S₂ := by
  have h₁_unit : IsUnit S₁.det := isUnit_iff_ne_zero.mpr h₁.det_pos.ne'
  have h₂_unit : IsUnit S₂.det := isUnit_iff_ne_zero.mpr h₂.det_pos.ne'
  rw [inv_blockDiagCov h₁ h₂, blockCov_def, blockDiagCov_def, offDiagCorrBlock_def,
    Matrix.fromBlocks_multiply]
  simp [Matrix.mul_nonsing_inv _ h₁_unit, Matrix.mul_nonsing_inv _ h₂_unit,
    ← Matrix.fromBlocks_one, Matrix.fromBlocks_add]

/-- Matching characteristic polynomials (`LSD_blockCov.tex` lines 127 & 180):
`Σ * Σ₀⁻¹` and `standardizedBlockCorr S₁ Ψ S₂ = Σ₀⁻¹/² * Σ * Σ₀⁻¹/²` have the same
characteristic polynomial. -/
theorem charpoly_blockCov_mul_inv_eq_standardizedBlockCorr
    {S₁ : Matrix α α ℝ} {S₂ : Matrix β β ℝ} (h₁ : S₁.PosDef) (h₂ : S₂.PosDef)
    (Ψ : Matrix α β ℝ) :
    (blockCov S₁ Ψ S₂ * (blockDiagCov S₁ S₂)⁻¹).charpoly =
      (standardizedBlockCorr S₁ Ψ S₂).charpoly := by
  classical
  have hdiag : (blockDiagCov S₁ S₂).PosDef := posDef_blockDiagCov h₁ h₂
  have hinv_sq : (CFC.sqrt (blockDiagCov S₁ S₂))⁻¹ * (CFC.sqrt (blockDiagCov S₁ S₂))⁻¹ =
      (blockDiagCov S₁ S₂)⁻¹ := inv_cfc_sqrt_mul_inv_cfc_sqrt hdiag
  rw [← hinv_sq, ← Matrix.mul_assoc, Matrix.charpoly_mul_comm, standardizedBlockCorr_def,
    Matrix.mul_assoc]

/-- Congruence and scale invariance (`LSD_blockCov.tex` line 128): replacing `(S₁, Ψ, S₂)` by
`(A * S₁ * Aᵀ, A * Ψ * Bᵀ, B * S₂ * Bᵀ)` for invertible `A, B` preserves the characteristic
polynomial of `Σ * Σ₀⁻¹` (and in particular scaling by `S₁⁻¹/², S₂⁻¹/²` reduces general blocks to
identity-diagonal covariance blocks). -/
theorem charpoly_blockCov_mul_inv_congruence
    {S₁ : Matrix α α ℝ} {S₂ : Matrix β β ℝ} (_h₁ : S₁.PosDef) (_h₂ : S₂.PosDef)
    (Ψ : Matrix α β ℝ) {A : Matrix α α ℝ} {B : Matrix β β ℝ}
    (hA : A.det ≠ 0) (hB : B.det ≠ 0) :
    (blockCov (A * S₁ * Aᵀ) (A * Ψ * Bᵀ) (B * S₂ * Bᵀ) *
        (blockDiagCov (A * S₁ * Aᵀ) (B * S₂ * Bᵀ))⁻¹).charpoly =
      (blockCov S₁ Ψ S₂ * (blockDiagCov S₁ S₂)⁻¹).charpoly := by
  have huAB : IsUnit (blockDiagCov A B).det := by
    rw [det_blockDiagCov]; exact isUnit_iff_ne_zero.mpr (mul_ne_zero hA hB)
  have huABt : IsUnit (blockDiagCov Aᵀ Bᵀ).det := by
    rw [det_blockDiagCov, Matrix.det_transpose, Matrix.det_transpose]
    exact isUnit_iff_ne_zero.mpr (mul_ne_zero hA hB)
  have hcongr : blockCov (A * S₁ * Aᵀ) (A * Ψ * Bᵀ) (B * S₂ * Bᵀ) =
      blockDiagCov A B * blockCov S₁ Ψ S₂ * blockDiagCov Aᵀ Bᵀ := by
    simp only [blockCov_def, blockDiagCov_def, Matrix.fromBlocks_multiply,
      Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero, Matrix.mul_assoc,
      Matrix.transpose_mul, Matrix.transpose_transpose]
  have hdiag_congr : blockDiagCov (A * S₁ * Aᵀ) (B * S₂ * Bᵀ) =
      blockDiagCov A B * blockDiagCov S₁ S₂ * blockDiagCov Aᵀ Bᵀ := by
    simp [blockDiagCov_mul, Matrix.mul_assoc]
  have hdiag_inv : (blockDiagCov (A * S₁ * Aᵀ) (B * S₂ * Bᵀ))⁻¹ =
      (blockDiagCov Aᵀ Bᵀ)⁻¹ * (blockDiagCov S₁ S₂)⁻¹ * (blockDiagCov A B)⁻¹ := by
    rw [hdiag_congr, Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.mul_assoc]
  have hmid :
      blockCov (A * S₁ * Aᵀ) (A * Ψ * Bᵀ) (B * S₂ * Bᵀ) *
          (blockDiagCov (A * S₁ * Aᵀ) (B * S₂ * Bᵀ))⁻¹ =
        (blockDiagCov A B * (blockCov S₁ Ψ S₂ * (blockDiagCov S₁ S₂)⁻¹)) *
          (blockDiagCov A B)⁻¹ := by
    rw [hcongr, hdiag_inv]
    calc
      blockDiagCov A B * blockCov S₁ Ψ S₂ * blockDiagCov Aᵀ Bᵀ *
          ((blockDiagCov Aᵀ Bᵀ)⁻¹ * (blockDiagCov S₁ S₂)⁻¹ * (blockDiagCov A B)⁻¹)
          = blockDiagCov A B * blockCov S₁ Ψ S₂ *
              (blockDiagCov Aᵀ Bᵀ * (blockDiagCov Aᵀ Bᵀ)⁻¹) *
              (blockDiagCov S₁ S₂)⁻¹ * (blockDiagCov A B)⁻¹ := by
            simp only [Matrix.mul_assoc]
      _ = (blockDiagCov A B * (blockCov S₁ Ψ S₂ * (blockDiagCov S₁ S₂)⁻¹)) *
            (blockDiagCov A B)⁻¹ := by
          rw [Matrix.mul_nonsing_inv _ huABt, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
  rw [hmid, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ huAB,
    Matrix.one_mul]

private theorem cfc_sqrt_smul_pos {δ : Type*} [Fintype δ] {c : ℝ} (hc : 0 ≤ c)
    {S : Matrix δ δ ℝ} (hS : S.PosSemidef) :
    let _ := Classical.decEq δ
    CFC.sqrt (c • S) = Real.sqrt c • CFC.sqrt S := by
  classical
  have hsqrt_nn : (CFC.sqrt S).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S)
  rw [CFC.sqrt_eq_iff (c • S) (Real.sqrt c • CFC.sqrt S) (hS.smul hc).nonneg
    (hsqrt_nn.smul (Real.sqrt_nonneg c)).nonneg,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, Real.mul_self_sqrt hc,
    CFC.sqrt_mul_sqrt_self S hS.nonneg]

private theorem inv_smul_pos_def {δ : Type*} [Fintype δ] [DecidableEq δ] {a : ℝ} (ha : a ≠ 0)
    {S : Matrix δ δ ℝ} (hS : S.PosDef) : (a • S)⁻¹ = a⁻¹ • S⁻¹ := by
  refine Matrix.inv_eq_right_inv ?_
  have hunit : IsUnit S.det := isUnit_iff_ne_zero.mpr hS.det_pos.ne'
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ ha, one_smul,
    Matrix.mul_nonsing_inv _ hunit]

/-- Scalar rescaling invariance of `standardizedBlockCorr` (absorbing the `1/n` sample
normalization between `Σ_n` and `\tilde{Σ}_n`). -/
theorem standardizedBlockCorr_smul {c : ℝ} (hc : 0 < c) {S₁ : Matrix α α ℝ}
    {S₂ : Matrix β β ℝ} (h₁ : S₁.PosDef) (h₂ : S₂.PosDef) (Ψ : Matrix α β ℝ) :
    standardizedBlockCorr (c • S₁) (c • Ψ) (c • S₂) = standardizedBlockCorr S₁ Ψ S₂ := by
  classical
  have hc_nn : 0 ≤ c := hc.le
  have hsc_ne : Real.sqrt c ≠ 0 := Real.sqrt_ne_zero'.mpr hc
  rw [standardizedBlockCorr_eq_blockCov (h₁.smul hc) (h₂.smul hc),
    standardizedBlockCorr_eq_blockCov h₁ h₂]
  congr 1
  rw [UpsilonBlock_def, UpsilonBlock_def, cfc_sqrt_smul_pos hc_nn h₁.posSemidef,
    cfc_sqrt_smul_pos hc_nn h₂.posSemidef,
    inv_smul_pos_def hsc_ne (posDef_cfc_sqrt h₁),
    inv_smul_pos_def hsc_ne (posDef_cfc_sqrt h₂),
    Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul,
    smul_smul, smul_smul]
  have hsc : (Real.sqrt c)⁻¹ * (Real.sqrt c)⁻¹ * c = 1 := by
    calc
      (Real.sqrt c)⁻¹ * (Real.sqrt c)⁻¹ * c
          = (Real.sqrt c * Real.sqrt c)⁻¹ * c := by rw [mul_inv]
      _ = c⁻¹ * c := by rw [Real.mul_self_sqrt hc_nn]
      _ = 1 := inv_mul_cancel₀ hc.ne'
  rw [hsc, one_smul]

/-- The standardized sample block correlation matrix `\tilde{Σ}₀⁻¹/² \tilde{Σ} \tilde{Σ}₀⁻¹/²`. -/
def tildeCorr [Fintype γ] (X : Matrix α γ ℝ) (Y : Matrix β γ ℝ) :
    Matrix (α ⊕ β) (α ⊕ β) ℝ :=
  standardizedBlockCorr (X * Xᵀ) (X * Yᵀ) (Y * Yᵀ)

/-- Definitional expansion of `tildeCorr`. -/
theorem tildeCorr_def [Fintype γ] (X : Matrix α γ ℝ) (Y : Matrix β γ ℝ) :
    tildeCorr X Y = standardizedBlockCorr (X * Xᵀ) (X * Yᵀ) (Y * Yᵀ) := by rfl

/-- `tildeCorr X Y` is Hermitian for any `X` and `Y`. -/
theorem isHermitian_tildeCorr [Fintype γ] (X : Matrix α γ ℝ) (Y : Matrix β γ ℝ) :
    (tildeCorr X Y).IsHermitian := by
  rw [tildeCorr_def]
  exact isHermitian_standardizedBlockCorr
    (by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.isHermitian_mul_conjTranspose_self X)
    (by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.isHermitian_mul_conjTranspose_self Y) _

/-- `tildeCorr X Y` is positive semidefinite for any `X` and `Y`. -/
theorem posSemidef_tildeCorr [Fintype γ] (X : Matrix α γ ℝ) (Y : Matrix β γ ℝ) :
    (tildeCorr X Y).PosSemidef := by
  rw [tildeCorr_def]
  exact posSemidef_standardizedBlockCorr (posSemidef_tildeSigma X Y)

/-- Extracting the upper leftmost `p × m` submatrix from an infinite `ℕ × ℕ → ℝ` array
(`LSD_blockCov.tex` line 150). -/
def upperLeftSubmatrix (M : ℕ → ℕ → ℝ) (p m : ℕ) : Matrix (Fin p) (Fin m) ℝ :=
  Matrix.of fun (i : Fin p) (j : Fin m) ↦ M i.1 j.1

/-- Entrywise evaluation of `upperLeftSubmatrix`. -/
@[simp]
theorem upperLeftSubmatrix_apply (M : ℕ → ℕ → ℝ) (p m : ℕ) (i : Fin p) (j : Fin m) :
    upperLeftSubmatrix M p m i j = M i.1 j.1 := by rfl

/-- The empirical spectral measure of `standardizedBlockCorr S₁ Ψ S₂` when `α ⊕ β` is nonempty. -/
def blockCorrSpectralMeasure [Nonempty (α ⊕ β)] {S₁ : Matrix α α ℝ} {S₂ : Matrix β β ℝ}
    (h₁ : S₁.IsHermitian) (h₂ : S₂.IsHermitian) (Ψ : Matrix α β ℝ) :
    ProbabilityMeasure ℝ :=
  (standardizedBlockCorr S₁ Ψ S₂).spectralMeasure
    (isHermitian_standardizedBlockCorr h₁ h₂ Ψ)

/-- Definitional expansion of `blockCorrSpectralMeasure`. -/
theorem blockCorrSpectralMeasure_def [Nonempty (α ⊕ β)] {S₁ : Matrix α α ℝ} {S₂ : Matrix β β ℝ}
    (h₁ : S₁.IsHermitian) (h₂ : S₂.IsHermitian) (Ψ : Matrix α β ℝ) :
    blockCorrSpectralMeasure h₁ h₂ Ψ =
      (standardizedBlockCorr S₁ Ψ S₂).spectralMeasure
        (isHermitian_standardizedBlockCorr h₁ h₂ Ψ) := by rfl

end DecidableFintypeBlocks

private def diracOneProb : ProbabilityMeasure ℝ :=
  ⟨Measure.dirac 1, Measure.dirac.isProbabilityMeasure⟩

/-- The empirical spectral measure of the standardized sample block correlation matrix
`tildeCorr X Y`, defined on all `p, q : ℕ` (defaulting to `δ₁` when `p + q = 0` so asymptotic
sequences with small-`n` `p n = 0` remain totalized without vacuity). -/
def sampleBlockCorrSpectralMeasure {p q m : ℕ}
    (X : Matrix (Fin p) (Fin m) ℝ) (Y : Matrix (Fin q) (Fin m) ℝ) :
    ProbabilityMeasure ℝ :=
  if hpq : 0 < p + q then
    let _ : Nonempty (Fin p ⊕ Fin q) := by
      have hne : p ≠ 0 ∨ q ≠ 0 := by omega
      rcases hne with hp | hq
      · exact ⟨Sum.inl ⟨0, Nat.pos_of_ne_zero hp⟩⟩
      · exact ⟨Sum.inr ⟨0, Nat.pos_of_ne_zero hq⟩⟩
    (tildeCorr X Y).spectralMeasure (isHermitian_tildeCorr X Y)
  else
    diracOneProb

/-- On positive total dimension `0 < p + q`, `sampleBlockCorrSpectralMeasure X Y` is the spectral
measure of `tildeCorr X Y`. -/
theorem sampleBlockCorrSpectralMeasure_eq_of_pos {p q m : ℕ}
    (hpq : 0 < p + q) [Nonempty (Fin p ⊕ Fin q)]
    (X : Matrix (Fin p) (Fin m) ℝ) (Y : Matrix (Fin q) (Fin m) ℝ) :
    sampleBlockCorrSpectralMeasure X Y =
      (tildeCorr X Y).spectralMeasure (isHermitian_tildeCorr X Y) := by
  rw [sampleBlockCorrSpectralMeasure, dite_eq_left_of_eq_true (eq_true hpq)]

private theorem isHermitian_map_ofReal_gen {ι : Type*}
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) : (A.map Complex.ofReal).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, Matrix.map_apply, Complex.star_def, Complex.conj_ofReal]
  exact congrArg Complex.ofReal (by
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hA.eq i) j)

private theorem spectralMeasure_map_ofReal_gen {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {A : Matrix ι ι ℝ} (hA : A.IsHermitian) :
    (A.map Complex.ofReal).spectralMeasure (isHermitian_map_ofReal_gen hA) =
      A.spectralMeasure hA := by
  rw [Matrix.spectralMeasure_def, Matrix.spectralMeasure_def]
  apply TauCeti.Probability.empiricalMeasureOfFintype_eq_of_map_univ_val_eq
  have hAc := isHermitian_map_ofReal_gen hA
  apply Multiset.map_injective Complex.ofReal_injective
  have h1 : Multiset.map Complex.ofReal (Multiset.map hAc.eigenvalues Finset.univ.val) =
      (A.map Complex.ofReal).charpoly.roots := by
    have hr := hAc.roots_charpoly_eq_eigenvalues
    simpa [Multiset.map_map, Function.comp_def, RCLike.ofReal_eq_complex_ofReal] using hr.symm
  have h2 : Multiset.map Complex.ofReal (Multiset.map hA.eigenvalues Finset.univ.val) =
      (A.charpoly.map Complex.ofRealHom).roots := by
    rw [hA.charpoly_eq]
    simp only [Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
    change Multiset.map Complex.ofReal (Multiset.map hA.eigenvalues Finset.univ.val) =
      (∏ x : ι, (Polynomial.X - Polynomial.C (Complex.ofReal (hA.eigenvalues x)))).roots
    rw [Polynomial.roots_prod]
    · simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton, Multiset.map_map,
        Function.comp_def]
    · exact Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Polynomial.X_sub_C_ne_zero _
  rw [h1, h2]
  change (A.map ⇑Complex.ofRealHom).charpoly.roots = (A.charpoly.map Complex.ofRealHom).roots
  rw [Matrix.charpoly_map A Complex.ofRealHom]

/-- When `X * Xᵀ` and `Y * Yᵀ` are positive definite and `0 < p + q`, the pushforward of
`sampleBlockCorrSpectralMeasure X Y` to `ℂ` agrees with the complex eigenvalue measure of
`tildeSigma X Y * (tildeSigmaZero X Y)⁻¹`. -/
theorem map_ofReal_sampleBlockCorrSpectralMeasure_eq_eigenvalueMeasure {p q m : ℕ}
    (hpq : 0 < p + q) (X : Matrix (Fin p) (Fin m) ℝ) (Y : Matrix (Fin q) (Fin m) ℝ)
    (hX : (X * Xᵀ).PosDef) (hY : (Y * Yᵀ).PosDef) :
    let _ : Nonempty (Fin p ⊕ Fin q) := by
      have hne : p ≠ 0 ∨ q ≠ 0 := by omega
      rcases hne with hp | hq
      · exact ⟨Sum.inl ⟨0, Nat.pos_of_ne_zero hp⟩⟩
      · exact ⟨Sum.inr ⟨0, Nat.pos_of_ne_zero hq⟩⟩
    (sampleBlockCorrSpectralMeasure X Y).map Complex.ofReal =
      ((tildeSigma X Y * (tildeSigmaZero X Y)⁻¹).map Complex.ofReal).eigenvalueMeasure := by
  intro _
  rw [sampleBlockCorrSpectralMeasure_eq_of_pos hpq]
  have hcharR :
      (tildeSigma X Y * (tildeSigmaZero X Y)⁻¹).charpoly = (tildeCorr X Y).charpoly := by
    rw [tildeSigma_def, tildeSigmaZero_def, tildeCorr_def]
    exact charpoly_blockCov_mul_inv_eq_standardizedBlockCorr hX hY (X * Yᵀ)
  have hcharC :
      ((tildeSigma X Y * (tildeSigmaZero X Y)⁻¹).map Complex.ofReal).charpoly =
        ((tildeCorr X Y).map Complex.ofReal).charpoly := by
    change ((tildeSigma X Y * (tildeSigmaZero X Y)⁻¹).map ⇑Complex.ofRealHom).charpoly =
      ((tildeCorr X Y).map ⇑Complex.ofRealHom).charpoly
    rw [Matrix.charpoly_map, Matrix.charpoly_map, hcharR]
  have hhC := isHermitian_map_ofReal_gen (isHermitian_tildeCorr X Y)
  rw [← spectralMeasure_map_ofReal_gen (isHermitian_tildeCorr X Y),
    Matrix.map_spectralMeasure_ofReal _ hhC]
  apply ProbabilityMeasure.toMeasure_injective
  rw [Matrix.eigenvalueMeasure_toMeasure, Matrix.eigenvalueMeasure_toMeasure, hcharC]

end BlockMatrices

/-! ### Part 2: Bures–Wasserstein dependence coefficient -/

section BuresWasserstein

section BuresSqDist

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Squared Bures–Wasserstein distance `d_W²(A, B) = (1/2) W₂²(N(0, A), N(0, B))` matching the
normalization of Mordant–Segers (`LSD_blockCov.tex` lines 88–90). -/
def buresSqDist (A B : Matrix ι ι ℝ) : ℝ :=
  (1 / 2 : ℝ) * TauCeti.gaussianWassersteinSq 0 0 A B

/-- Definitional expansion of `buresSqDist`. -/
theorem buresSqDist_def (A B : Matrix ι ι ℝ) :
    buresSqDist A B = (1 / 2 : ℝ) * TauCeti.gaussianWassersteinSq 0 0 A B := by rfl

/-- Closed-form evaluation of `buresSqDist A 1` (`d_W²(A, I_d)`). -/
theorem buresSqDist_one_right (A : Matrix ι ι ℝ) :
    buresSqDist A 1 = (1 / 2 : ℝ) * (A.trace + Fintype.card ι - 2 * (CFC.sqrt A).trace) := by
  classical
  rw [buresSqDist_def, TauCeti.gaussianWassersteinSq_def]
  have h1psd : (1 : Matrix ι ι ℝ).PosSemidef := by
    simpa using Matrix.posSemidef_conjTranspose_mul_self (1 : Matrix ι ι ℝ)
  have h1s : CFC.sqrt (1 : Matrix ι ι ℝ) = 1 := by
    rw [CFC.sqrt_eq_iff (1 : Matrix ι ι ℝ) 1 h1psd.nonneg h1psd.nonneg, Matrix.one_mul]
  have hsq : CFC.sqrt (CFC.sqrt A * 1 * CFC.sqrt A) = CFC.sqrt A := by
    rw [Matrix.mul_one]
    have hnn : (CFC.sqrt A).PosSemidef :=
      Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)
    have hmul_nn : (CFC.sqrt A * CFC.sqrt A).PosSemidef := by
      have h := Matrix.posSemidef_conjTranspose_mul_self (CFC.sqrt A)
      rwa [Matrix.conjTranspose_eq_transpose_of_trivial,
        show (CFC.sqrt A)ᵀ = CFC.sqrt A from by
          simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hnn.isHermitian.eq] at h
    exact (CFC.sqrt_eq_iff (CFC.sqrt A * CFC.sqrt A) (CFC.sqrt A)
      hmul_nn.nonneg hnn.nonneg).mpr rfl
  rw [hsq]
  simp [Matrix.trace_one]

end BuresSqDist

/-- The set `Γ(I_α, I_β)` of positive-semidefinite `(α ⊕ β) × (α ⊕ β)` matrices whose diagonal
blocks are identity matrices (`LSD_blockCov.tex` lines 91–92). -/
def GammaBures (α β : Type*) [DecidableEq α] [DecidableEq β] :
    Set (Matrix (α ⊕ β) (α ⊕ β) ℝ) :=
  {T | T.PosSemidef ∧
    (∀ i j, T (Sum.inl i) (Sum.inl j) = (1 : Matrix α α ℝ) i j) ∧
    (∀ i j, T (Sum.inr i) (Sum.inr j) = (1 : Matrix β β ℝ) i j)}

section GammaBuresProps

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

/-- Characterization of `GammaBures`: positive-semidefinite block matrices `blockCov 1 U 1`. -/
theorem mem_GammaBures_iff (T : Matrix (α ⊕ β) (α ⊕ β) ℝ) :
    T ∈ GammaBures α β ↔ T.PosSemidef ∧ ∃ U : Matrix α β ℝ, T = blockCov 1 U 1 := by
  constructor
  · rintro ⟨hT, h11, h22⟩
    refine ⟨hT, Matrix.of fun i j ↦ T (Sum.inl i) (Sum.inr j), ?_⟩
    ext i j
    rcases i with i | i <;> rcases j with j | j
    · simpa using h11 i j
    · simp
    · have hsym := congrFun (congrFun hT.isHermitian.eq (Sum.inr i)) (Sum.inl j)
      simpa [Matrix.conjTranspose_apply, star_trivial] using hsym.symm
    · simpa using h22 i j
  · rintro ⟨hT, U, rfl⟩
    exact ⟨hT, fun i j ↦ rfl, fun i j ↦ rfl⟩

/-- The identity matrix lies in `GammaBures α β`. -/
theorem one_mem_GammaBures [Finite α] [Finite β] :
    (1 : Matrix (α ⊕ β) (α ⊕ β) ℝ) ∈ GammaBures α β := by
  have := Fintype.ofFinite α
  have := Fintype.ofFinite β
  have h1psd : (1 : Matrix (α ⊕ β) (α ⊕ β) ℝ).PosSemidef := by
    simpa using Matrix.posSemidef_conjTranspose_mul_self (1 : Matrix (α ⊕ β) (α ⊕ β) ℝ)
  refine ⟨h1psd, fun i j ↦ ?_, fun i j ↦ ?_⟩ <;> simp [Matrix.one_apply]

/-- For `T ∈ GammaBures α β`, `buresSqDist T 1 = card (α ⊕ β) - tr (CFC.sqrt T)`. -/
theorem buresSqDist_one_right_of_mem_GammaBures [Fintype α] [Fintype β]
    {T : Matrix (α ⊕ β) (α ⊕ β) ℝ} (hT : T ∈ GammaBures α β) :
    buresSqDist T 1 = (Fintype.card (α ⊕ β) : ℝ) - (CFC.sqrt T).trace := by
  obtain ⟨_, U, rfl⟩ := (mem_GammaBures_iff T).mp hT
  have htr : (blockCov (1 : Matrix α α ℝ) U (1 : Matrix β β ℝ)).trace =
      Fintype.card (α ⊕ β) := by
    simp [Matrix.trace, Fintype.sum_sum_type]
  rw [buresSqDist_one_right, htr]
  ring

/-- The Bures–Wasserstein dependence coefficient
`\mathfrak{D}(R) = d_W²(R, I_d) / sup_{T ∈ Γ(I_p, I_q)} d_W²(T, I_d)`
(`LSD_blockCov.tex` lines 86–92), totalized to `0` when either block is empty (`min p q = 0`). -/
def buresDependenceCoeff [Fintype α] [Fintype β] (R : Matrix (α ⊕ β) (α ⊕ β) ℝ) : ℝ :=
  if min (Fintype.card α) (Fintype.card β) = 0 then 0
  else buresSqDist R 1 / sSup ((fun T ↦ buresSqDist T 1) '' GammaBures α β)

/-- When both blocks are nonempty, `buresDependenceCoeff R` equals the ratio of `d_W²(R, I_d)`
to the supremum over `GammaBures α β`, which is identical to the `TauCeti.gaussianWassersteinSq`
ratio. -/
theorem buresDependenceCoeff_eq_ratio_of_pos [Fintype α] [Fintype β] (hα : 0 < Fintype.card α)
    (hβ : 0 < Fintype.card β) (R : Matrix (α ⊕ β) (α ⊕ β) ℝ) :
    buresDependenceCoeff R =
      buresSqDist R 1 / sSup ((fun T ↦ buresSqDist T 1) '' GammaBures α β) := by
  rw [buresDependenceCoeff, ite_eq_right_iff]
  intro h0
  omega

end GammaBuresProps

end BuresWasserstein

end Papers.arxiv_2201_07621

end
