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

public import PaperLib.Probability.Moments.CarlemanWeakConvergence
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Papers.arxiv_2201_07621.Defs
public import TauCeti.Analysis.Matrix.SpectralMeasure.Basic
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Gaussian.Basic

import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Spectral Bounds, Bures–Wasserstein Supremum, and Moment Reductions

This module establishes the spectral enclosure in `[0, 2]`, the closed-form Bures–Wasserstein
supremum over `GammaBures`, Bordenave's Hermitian moment-convergence criterion, and the binomial
and alternating block-power trace reductions for Mordant's paper `arXiv:2201.07621v1` (*About
limiting spectral distributions of block-rescaled empirical covariance matrices*):

1. **Block sign involution `J = diag(I_α, -I_β)`**: `blockSignMatrix`, self-inverse and Hermitian
   properties, sign-flip action `J * C * J = -C` on `offDiagCorrBlock`, and reflection identity
   `J * R * J = 2 • 1 - R` on `standardizedBlockCorr`.
2. **Spectral enclosure in `[0, 2]`**: `eigenvalues_standardizedBlockCorr_mem_Icc`,
   `spectrum_blockCov_mul_inv_subset_Icc`, `eigenvalues_tildeCorr_mem_Icc`,
   `ae_mem_Icc_sampleBlockCorrSpectralMeasure`, and
   `isMomentDeterminate_sampleBlockCorrSpectralMeasure`.
3. **Exact Bures–Wasserstein supremum**: `buresSqDist_one_right_le_of_mem_GammaBures`,
   `extremalGammaBures`, `extremalGammaBures_mem_GammaBures`,
   `buresSqDist_extremalGammaBures_one_right`, `sSup_buresSqDist_GammaBures`,
   `sSup_gaussianWassersteinSq_GammaBures`, and `buresDependenceCoeff_eq_closed_form`.
4. **Moment convergence for Hermitian spectral measures**:
   `tendsto_spectralMeasure_of_tendsto_trace_pow`.
5. **Trace binomial reduction and alternating block-power traces**: `trace_one_add_pow`,
   `offDiagCorrBlock_pow_two_mul`, `offDiagCorrBlock_pow_two_mul_add_one`,
   `trace_offDiagCorrBlock_pow_odd`, `trace_offDiagCorrBlock_pow_even_of_pos`,
   `trace_offDiagCorrBlock_pow_even`, `trace_blockCov_mul_inv_pow`, and
   `trace_standardizedBlockCorr_pow_eq_mul_inv`.

## Source correspondence

* `LSD_blockCov.tex` (`arXiv:2201.07621v1`), Introduction (lines 86–92) and §1.3 (lines 175–246).

## Source Notes

* In display `(eq: M)` (`LSD_blockCov.tex` line 245), the trailing factor
  `(\mathbb{Y}_{p,n} \mathbb{Y}_{p,n}^\top)^{-1}` is a typographical slip for
  `(\mathbb{X}_{p,n} \mathbb{X}_{p,n}^\top)^{-1} = \tilde{\Sigma}_{n,1}^{-1}`; see `README.md`
  (`## Formalization Notes`).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped Matrix MatrixOrder ComplexOrder ENNReal NNReal Topology InnerProductSpace

namespace Papers.arxiv_2201_07621

private theorem trace_fromBlocks_eq {α β : Type*} [Fintype α] [Fintype β]
    (A : Matrix α α ℝ) (B : Matrix α β ℝ) (C : Matrix β α ℝ) (D : Matrix β β ℝ) :
    (Matrix.fromBlocks A B C D).trace = A.trace + D.trace := by
  simp [Matrix.trace, Fintype.sum_sum_type]

/-! ### Part 1: Block sign involution `J = diag(1, -1)` -/

section BlockSignInvolution

variable {α β : Type*}

/-- The block sign involution matrix `J = [[1, 0], [0, -1]]` on `α ⊕ β`. -/
def blockSignMatrix (α β : Type*) [DecidableEq α] [DecidableEq β] :
    Matrix (α ⊕ β) (α ⊕ β) ℝ :=
  Matrix.fromBlocks (1 : Matrix α α ℝ) 0 0 (-1 : Matrix β β ℝ)

/-- Definitional expansion of `blockSignMatrix`. -/
theorem blockSignMatrix_def (α β : Type*) [DecidableEq α] [DecidableEq β] :
    blockSignMatrix α β = Matrix.fromBlocks 1 0 0 (-1) := by rfl

/-- Expression of `blockSignMatrix` as `blockDiagCov 1 (-1)`. -/
theorem blockSignMatrix_eq_blockDiagCov (α β : Type*) [DecidableEq α] [DecidableEq β] :
    blockSignMatrix α β = blockDiagCov 1 (-1) := by
  rw [blockSignMatrix_def, blockDiagCov_def]

@[simp]
theorem blockSignMatrix_apply_inl_inl [DecidableEq α] [DecidableEq β] (i j : α) :
    blockSignMatrix α β (Sum.inl i) (Sum.inl j) = (1 : Matrix α α ℝ) i j := by rfl

@[simp]
theorem blockSignMatrix_apply_inl_inr [DecidableEq α] [DecidableEq β] (i : α) (j : β) :
    blockSignMatrix α β (Sum.inl i) (Sum.inr j) = 0 := by rfl

@[simp]
theorem blockSignMatrix_apply_inr_inl [DecidableEq α] [DecidableEq β] (i : β) (j : α) :
    blockSignMatrix α β (Sum.inr i) (Sum.inl j) = 0 := by rfl

@[simp]
theorem blockSignMatrix_apply_inr_inr [DecidableEq α] [DecidableEq β] (i j : β) :
    blockSignMatrix α β (Sum.inr i) (Sum.inr j) = -(1 : Matrix β β ℝ) i j := by
  simp [blockSignMatrix_def]

/-- The block sign matrix `blockSignMatrix α β` is Hermitian. -/
theorem isHermitian_blockSignMatrix (α β : Type*) [DecidableEq α] [DecidableEq β] :
    (blockSignMatrix α β).IsHermitian := by
  rw [blockSignMatrix_eq_blockDiagCov]
  exact isHermitian_blockDiagCov Matrix.isHermitian_one Matrix.isHermitian_one.neg

theorem conjTranspose_blockSignMatrix (α β : Type*) [DecidableEq α] [DecidableEq β] :
    (blockSignMatrix α β)ᴴ = blockSignMatrix α β :=
  (isHermitian_blockSignMatrix α β).eq

@[simp]
theorem transpose_blockSignMatrix (α β : Type*) [DecidableEq α] [DecidableEq β] :
    (blockSignMatrix α β)ᵀ = blockSignMatrix α β := by
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using conjTranspose_blockSignMatrix α β

/-- The block sign matrix is an involution: `J * J = 1`. -/
@[simp]
theorem blockSignMatrix_mul_self (α β : Type*) [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] :
    blockSignMatrix α β * blockSignMatrix α β = 1 := by
  rw [blockSignMatrix_eq_blockDiagCov, blockDiagCov_mul, mul_one, neg_mul_neg, mul_one,
    blockDiagCov_one_one]

/-- Conjugating `blockCov S₁ Ψ S₂` by `blockSignMatrix α β` negates the off-diagonal block `Ψ`
while preserving the diagonal blocks `S₁` and `S₂`. -/
theorem blockSignMatrix_mul_blockCov_mul [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (S₁ : Matrix α α ℝ) (Ψ : Matrix α β ℝ) (S₂ : Matrix β β ℝ) :
    blockSignMatrix α β * blockCov S₁ Ψ S₂ * blockSignMatrix α β = blockCov S₁ (-Ψ) S₂ := by
  rw [blockSignMatrix_def, blockCov_def, blockCov_def, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_multiply]
  simp [Matrix.transpose_neg]

/-- Conjugating a unit-diagonal block matrix `blockCov 1 U 1` by `blockSignMatrix α β` yields
`(2 : ℝ) • 1 - blockCov 1 U 1`. -/
theorem blockSignMatrix_mul_blockCov_one_mul [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (U : Matrix α β ℝ) :
    blockSignMatrix α β * blockCov 1 U 1 * blockSignMatrix α β =
      (2 : ℝ) • 1 - blockCov 1 U 1 := by
  rw [blockSignMatrix_mul_blockCov_mul]
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> simp [Matrix.one_apply] <;>
    split_ifs <;> norm_num

/-- Conjugating `offDiagCorrBlock S₁ Ψ S₂` by `blockSignMatrix α β` negates it: `J * C * J = -C`. -/
theorem blockSignMatrix_mul_offDiagCorrBlock_mul [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (S₁ : Matrix α α ℝ) (Ψ : Matrix α β ℝ) (S₂ : Matrix β β ℝ) :
    blockSignMatrix α β * offDiagCorrBlock S₁ Ψ S₂ * blockSignMatrix α β =
      -offDiagCorrBlock S₁ Ψ S₂ := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;>
    simp [blockSignMatrix_def, offDiagCorrBlock_def, Matrix.fromBlocks_multiply]

/-- When `S₁` and `S₂` are positive definite, conjugating `standardizedBlockCorr S₁ Ψ S₂` by
`blockSignMatrix α β` yields `(2 : ℝ) • 1 - standardizedBlockCorr S₁ Ψ S₂`. -/
theorem blockSignMatrix_mul_standardizedBlockCorr_mul [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] {S₁ : Matrix α α ℝ} {S₂ : Matrix β β ℝ}
    (h₁ : S₁.PosDef) (h₂ : S₂.PosDef) (Ψ : Matrix α β ℝ) :
    blockSignMatrix α β * standardizedBlockCorr S₁ Ψ S₂ * blockSignMatrix α β =
      (2 : ℝ) • 1 - standardizedBlockCorr S₁ Ψ S₂ := by
  rw [standardizedBlockCorr_eq_blockCov h₁ h₂ Ψ, blockSignMatrix_mul_blockCov_one_mul]

end BlockSignInvolution

/-! ### Part 2: Spectral enclosure in `[0, 2]` -/

section SpectralBounds

private theorem eigenvalues_mem_Icc_zero_two_of_posSemidef_two_smul_one_sub
    {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ}
    (hA : A.IsHermitian) (hA_psd : A.PosSemidef)
    (h2A : ((2 : ℝ) • (1 : Matrix ι ι ℝ) - A).PosSemidef) (i : ι) :
    hA.eigenvalues i ∈ Set.Icc (0 : ℝ) 2 := by
  refine ⟨hA_psd.eigenvalues_nonneg i, ?_⟩
  let v : EuclideanSpace ℝ ι := hA.eigenvectorBasis i
  have hv_dot : star v.ofLp ⬝ᵥ v.ofLp = 1 := by
    have hinner : ⟪v, v⟫_ℝ = 1 := by
      rw [real_inner_self_eq_norm_sq, hA.eigenvectorBasis.orthonormal.1 i, one_pow]
    rwa [EuclideanSpace.inner_eq_star_dotProduct] at hinner
  have hmul : ((2 : ℝ) • (1 : Matrix ι ι ℝ) - A) *ᵥ v.ofLp =
      (2 - hA.eigenvalues i) • v.ofLp := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      hA.mulVec_eigenvectorBasis i, sub_smul]
  have hnn := (Matrix.posSemidef_iff_dotProduct_mulVec.mp h2A).2 v.ofLp
  rw [hmul, dotProduct_smul, smul_eq_mul, hv_dot, mul_one] at hnn
  linarith

private theorem posDef_of_posSemidef_of_det_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.PosSemidef) (hdet : M.det ≠ 0) : M.PosDef := by
  rw [hM.isHermitian.posDef_iff_eigenvalues_pos]
  intro i
  have hprod : ∏ j, hM.isHermitian.eigenvalues j ≠ 0 := by
    simpa [hM.isHermitian.det_eq_prod_eigenvalues] using hdet
  exact lt_of_le_of_ne (hM.eigenvalues_nonneg i)
    ((Finset.prod_ne_zero_iff.mp hprod) i (Finset.mem_univ i)).symm

private theorem ae_mem_Icc_spectralMeasure_of_eigenvalues_mem_Icc
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) {a b : ℝ}
    (heig : ∀ i, hA.eigenvalues i ∈ Set.Icc a b) :
    ∀ᵐ x ∂(A.spectralMeasure hA : Measure ℝ), x ∈ Set.Icc a b := by
  rw [ae_iff, show {x : ℝ | x ∉ Set.Icc a b} = (Set.Icc a b)ᶜ from rfl,
    A.spectralMeasure_apply hA measurableSet_Icc.compl]
  rw [Finset.sum_eq_zero fun i _ ↦ Set.indicator_of_notMem (not_not.mpr (heig i)) _, mul_zero]

/-- If a unit-diagonal block matrix `blockCov 1 U 1` is positive semidefinite, then
`(2 : ℝ) • 1 - blockCov 1 U 1` is also positive semidefinite. -/
theorem posSemidef_two_smul_one_sub_blockCov_one {α β : Type*} [Finite α] [DecidableEq α]
    [Finite β] [DecidableEq β] {U : Matrix α β ℝ}
    (hT : (blockCov 1 U 1).PosSemidef) :
    ((2 : ℝ) • (1 : Matrix (α ⊕ β) (α ⊕ β) ℝ) - blockCov 1 U 1).PosSemidef := by
  have := Fintype.ofFinite α
  have := Fintype.ofFinite β
  rw [← blockSignMatrix_mul_blockCov_one_mul U]
  nth_rewrite 1 [← conjTranspose_blockSignMatrix α β]
  exact hT.conjTranspose_mul_mul_same (blockSignMatrix α β)

section FintypeSpectralBounds

variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

/-- Every eigenvalue of a positive-semidefinite unit-diagonal block matrix `blockCov 1 U 1`
lies in `[0, 2]`. -/
theorem eigenvalues_blockCov_one_mem_Icc {U : Matrix α β ℝ}
    (hT : (blockCov 1 U 1).PosSemidef) (i : α ⊕ β) :
    hT.isHermitian.eigenvalues i ∈ Set.Icc (0 : ℝ) 2 :=
  eigenvalues_mem_Icc_zero_two_of_posSemidef_two_smul_one_sub hT.isHermitian hT
    (posSemidef_two_smul_one_sub_blockCov_one hT) i

/-- When `S₁` and `S₂` are positive definite and `blockCov S₁ Ψ S₂` is positive semidefinite,
`(2 : ℝ) • 1 - standardizedBlockCorr S₁ Ψ S₂` is positive semidefinite. -/
theorem posSemidef_two_smul_one_sub_standardizedBlockCorr
    {S₁ : Matrix α α ℝ} {S₂ : Matrix β β ℝ} (h₁ : S₁.PosDef) (h₂ : S₂.PosDef)
    {Ψ : Matrix α β ℝ} (hS : (blockCov S₁ Ψ S₂).PosSemidef) :
    ((2 : ℝ) • 1 - standardizedBlockCorr S₁ Ψ S₂).PosSemidef := by
  have hR := posSemidef_standardizedBlockCorr hS
  rw [standardizedBlockCorr_eq_blockCov h₁ h₂ Ψ] at hR ⊢
  exact posSemidef_two_smul_one_sub_blockCov_one hR

/-- Every eigenvalue of `standardizedBlockCorr S₁ Ψ S₂` lies in `[0, 2]` whenever `S₁` and `S₂`
are positive definite and `blockCov S₁ Ψ S₂` is positive semidefinite. -/
theorem eigenvalues_standardizedBlockCorr_mem_Icc
    {S₁ : Matrix α α ℝ} {S₂ : Matrix β β ℝ} (h₁ : S₁.PosDef) (h₂ : S₂.PosDef)
    {Ψ : Matrix α β ℝ} (hS : (blockCov S₁ Ψ S₂).PosSemidef) (i : α ⊕ β) :
    (isHermitian_standardizedBlockCorr h₁.isHermitian h₂.isHermitian Ψ).eigenvalues i ∈
      Set.Icc (0 : ℝ) 2 :=
  eigenvalues_mem_Icc_zero_two_of_posSemidef_two_smul_one_sub
    (isHermitian_standardizedBlockCorr h₁.isHermitian h₂.isHermitian Ψ)
    (posSemidef_standardizedBlockCorr hS)
    (posSemidef_two_smul_one_sub_standardizedBlockCorr h₁ h₂ hS) i

/-- **Lemma 1.1** (`lem: Spectrum`, `LSD_blockCov.tex` lines 175–182): the real spectrum of
`blockCov S₁ Ψ S₂ * (blockDiagCov S₁ S₂)⁻¹` is contained in `[0, 2]` whenever `S₁` and `S₂` are
positive definite and `blockCov S₁ Ψ S₂` is positive semidefinite, irrespective of the block
dimensions. -/
theorem spectrum_blockCov_mul_inv_subset_Icc
    {S₁ : Matrix α α ℝ} {S₂ : Matrix β β ℝ} (h₁ : S₁.PosDef) (h₂ : S₂.PosDef)
    {Ψ : Matrix α β ℝ} (hS : (blockCov S₁ Ψ S₂).PosSemidef) :
    spectrum ℝ (blockCov S₁ Ψ S₂ * (blockDiagCov S₁ S₂)⁻¹) ⊆ Set.Icc (0 : ℝ) 2 := by
  intro x hx
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly,
    charpoly_blockCov_mul_inv_eq_standardizedBlockCorr h₁ h₂ Ψ] at hx
  have hR := isHermitian_standardizedBlockCorr h₁.isHermitian h₂.isHermitian Ψ
  rw [hR.charpoly_eq, Polynomial.IsRoot.def, Polynomial.eval_prod] at hx
  obtain ⟨i, -, hi⟩ := Finset.prod_eq_zero_iff.mp hx
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hi
  exact hi ▸ eigenvalues_standardizedBlockCorr_mem_Icc h₁ h₂ hS i

/-- When `α ⊕ β` is nonempty, `S₁` and `S₂` are positive definite, and `blockCov S₁ Ψ S₂` is
positive semidefinite, `blockCorrSpectralMeasure` is concentrated on `[0, 2]`. -/
theorem ae_mem_Icc_blockCorrSpectralMeasure [Nonempty (α ⊕ β)]
    {S₁ : Matrix α α ℝ} {S₂ : Matrix β β ℝ} (h₁ : S₁.PosDef) (h₂ : S₂.PosDef)
    {Ψ : Matrix α β ℝ} (hS : (blockCov S₁ Ψ S₂).PosSemidef) :
    ∀ᵐ x ∂(blockCorrSpectralMeasure h₁.isHermitian h₂.isHermitian Ψ : Measure ℝ),
      x ∈ Set.Icc (0 : ℝ) 2 := by
  rw [blockCorrSpectralMeasure_def]
  exact ae_mem_Icc_spectralMeasure_of_eigenvalues_mem_Icc _
    (eigenvalues_standardizedBlockCorr_mem_Icc h₁ h₂ hS)

/-- Every eigenvalue of the standardized sample block correlation matrix `tildeCorr X Y` lies in
`[0, 2]` for arbitrary rectangular sample matrices `X` and `Y`. -/
theorem eigenvalues_tildeCorr_mem_Icc {γ : Type*} [Fintype γ]
    (X : Matrix α γ ℝ) (Y : Matrix β γ ℝ) (i : α ⊕ β) :
    (isHermitian_tildeCorr X Y).eigenvalues i ∈ Set.Icc (0 : ℝ) 2 := by
  refine eigenvalues_mem_Icc_zero_two_of_posSemidef_two_smul_one_sub
    (isHermitian_tildeCorr X Y) (posSemidef_tildeCorr X Y) ?_ i
  by_cases hpd : (X * Xᵀ).PosDef ∧ (Y * Yᵀ).PosDef
  · rw [tildeCorr_def]
    have hts := posSemidef_tildeSigma X Y
    rw [tildeSigma_def] at hts
    exact posSemidef_two_smul_one_sub_standardizedBlockCorr hpd.1 hpd.2 hts
  · have h1psd : (X * Xᵀ).PosSemidef := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.posSemidef_self_mul_conjTranspose X
    have h2psd : (Y * Yᵀ).PosSemidef := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.posSemidef_self_mul_conjTranspose Y
    have hdet0 : (CFC.sqrt (blockDiagCov (X * Xᵀ) (Y * Yᵀ))).det = 0 := by
      by_contra hne
      rw [cfc_sqrt_blockDiagCov h1psd h2psd, det_blockDiagCov] at hne
      have hd1 : (X * Xᵀ).det ≠ 0 := by
        rw [← CFC.sqrt_mul_sqrt_self (X * Xᵀ) h1psd.nonneg, Matrix.det_mul]
        exact mul_ne_zero (left_ne_zero_of_mul hne) (left_ne_zero_of_mul hne)
      have hd2 : (Y * Yᵀ).det ≠ 0 := by
        rw [← CFC.sqrt_mul_sqrt_self (Y * Yᵀ) h2psd.nonneg, Matrix.det_mul]
        exact mul_ne_zero (right_ne_zero_of_mul hne) (right_ne_zero_of_mul hne)
      exact hpd ⟨posDef_of_posSemidef_of_det_ne_zero h1psd hd1,
        posDef_of_posSemidef_of_det_ne_zero h2psd hd2⟩
    have hinv0 : (CFC.sqrt (blockDiagCov (X * Xᵀ) (Y * Yᵀ)))⁻¹ = 0 :=
      Matrix.nonsing_inv_apply_not_isUnit _ (by simp [hdet0])
    have hzero : tildeCorr X Y = 0 := by
      rw [tildeCorr_def, standardizedBlockCorr_def, hinv0, Matrix.zero_mul, Matrix.zero_mul]
    rw [hzero, sub_zero]
    exact Matrix.PosSemidef.one.smul (by norm_num)

/-- On nonempty total index type `α ⊕ β`, the spectral measure of `tildeCorr X Y` is concentrated
on `[0, 2]`. -/
theorem ae_mem_Icc_tildeCorr_spectralMeasure [Nonempty (α ⊕ β)] {γ : Type*} [Fintype γ]
    (X : Matrix α γ ℝ) (Y : Matrix β γ ℝ) :
    ∀ᵐ x ∂((tildeCorr X Y).spectralMeasure (isHermitian_tildeCorr X Y) : Measure ℝ),
      x ∈ Set.Icc (0 : ℝ) 2 :=
  ae_mem_Icc_spectralMeasure_of_eigenvalues_mem_Icc _ (eigenvalues_tildeCorr_mem_Icc X Y)

/-- On nonempty total index type `α ⊕ β`, the spectral measure of `tildeCorr X Y` is
moment-determinate. -/
theorem isMomentDeterminate_tildeCorr_spectralMeasure [Nonempty (α ⊕ β)] {γ : Type*} [Fintype γ]
    (X : Matrix α γ ℝ) (Y : Matrix β γ ℝ) :
    ProbabilityTheory.IsMomentDeterminate
      ((tildeCorr X Y).spectralMeasure (isHermitian_tildeCorr X Y)) :=
  ProbabilityTheory.isMomentDeterminate_of_isCompact_support isCompact_Icc
    (ae_iff.mp (ae_mem_Icc_tildeCorr_spectralMeasure X Y))

end FintypeSpectralBounds

/-- For positive total dimension `0 < p + q`, `sampleBlockCorrSpectralMeasure X Y` is concentrated
on `[0, 2]`. -/
theorem ae_mem_Icc_sampleBlockCorrSpectralMeasure {p q m : ℕ} (hpq : 0 < p + q)
    (X : Matrix (Fin p) (Fin m) ℝ) (Y : Matrix (Fin q) (Fin m) ℝ) :
    ∀ᵐ x ∂(sampleBlockCorrSpectralMeasure X Y : Measure ℝ), x ∈ Set.Icc (0 : ℝ) 2 := by
  have : Nonempty (Fin p ⊕ Fin q) := by
    rcases (show p ≠ 0 ∨ q ≠ 0 by omega) with hp | hq
    · exact ⟨Sum.inl ⟨0, Nat.pos_of_ne_zero hp⟩⟩
    · exact ⟨Sum.inr ⟨0, Nat.pos_of_ne_zero hq⟩⟩
  rw [sampleBlockCorrSpectralMeasure_eq_of_pos hpq]
  exact ae_mem_Icc_tildeCorr_spectralMeasure X Y

/-- For positive total dimension `0 < p + q`, `sampleBlockCorrSpectralMeasure X Y` is
moment-determinate. -/
theorem isMomentDeterminate_sampleBlockCorrSpectralMeasure {p q m : ℕ} (hpq : 0 < p + q)
    (X : Matrix (Fin p) (Fin m) ℝ) (Y : Matrix (Fin q) (Fin m) ℝ) :
    ProbabilityTheory.IsMomentDeterminate (sampleBlockCorrSpectralMeasure X Y) :=
  ProbabilityTheory.isMomentDeterminate_of_isCompact_support isCompact_Icc
    (ae_iff.mp (ae_mem_Icc_sampleBlockCorrSpectralMeasure hpq X Y))

end SpectralBounds

/-! ### Part 3: Exact Bures–Wasserstein supremum -/

section BuresSupremum

private theorem posSemidef_diagonal_of_nonneg {ι : Type*} [Finite ι] [DecidableEq ι]
    {d : ι → ℝ} (hd : ∀ i, 0 ≤ d i) :
    (Matrix.diagonal d).PosSemidef := by
  have := Fintype.ofFinite ι
  let s : Matrix ι ι ℝ := Matrix.diagonal fun i ↦ Real.sqrt (d i)
  have hst : sᴴ = s := by simp [s]
  have hs : sᴴ * s = Matrix.diagonal d := by
    rw [hst, Matrix.diagonal_mul_diagonal]
    ext i j; rcases eq_or_ne i j with rfl | h
    · simp [Real.mul_self_sqrt (hd _)]
    · simp [h]
  exact hs ▸ Matrix.posSemidef_conjTranspose_mul_self s

private theorem trace_cfc_sqrt_eq_sum_of_conjStarAlgAut {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.PosSemidef) (U : Matrix.unitaryGroup ι ℝ) {w : ι → ℝ}
    (hw : ∀ i, 0 ≤ w i)
    (hMU : M = Unitary.conjStarAlgAut ℝ (Matrix ι ι ℝ) U (Matrix.diagonal w)) :
    (CFC.sqrt M).trace = ∑ i, Real.sqrt (w i) := by
  let D : Matrix ι ι ℝ := Matrix.diagonal fun i ↦ Real.sqrt (w i)
  let S : Matrix ι ι ℝ := (U : Matrix ι ι ℝ) * D * star (U : Matrix ι ι ℝ)
  have hD_psd : D.PosSemidef := posSemidef_diagonal_of_nonneg fun _ ↦ Real.sqrt_nonneg _
  have hS_psd : S.PosSemidef := by
    have hU : (star (U : Matrix ι ι ℝ))ᴴ = (U : Matrix ι ι ℝ) := star_star _
    change ((U : Matrix ι ι ℝ) * D * star (U : Matrix ι ι ℝ)).PosSemidef
    rw [← hU]
    exact hD_psd.conjTranspose_mul_mul_same _
  have hUU : star (U : Matrix ι ι ℝ) * (U : Matrix ι ι ℝ) = 1 := Unitary.coe_star_mul_self U
  have hSS : S * S = M := by
    have hmul : S * S = (U : Matrix ι ι ℝ) * (D * D) * star (U : Matrix ι ι ℝ) := by
      calc
        S * S = (U : Matrix ι ι ℝ) * D * (star (U : Matrix ι ι ℝ) * (U : Matrix ι ι ℝ)) * D *
            star (U : Matrix ι ι ℝ) := by simp only [S, Matrix.mul_assoc]
        _ = (U : Matrix ι ι ℝ) * (D * D) * star (U : Matrix ι ι ℝ) := by
            rw [hUU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    have hDD : D * D = Matrix.diagonal w := by
      dsimp only [D]
      rw [Matrix.diagonal_mul_diagonal]
      congr 1; ext i; exact Real.mul_self_sqrt (hw i)
    rw [hmul, hDD, hMU, Unitary.conjStarAlgAut_apply]
  rw [(CFC.sqrt_eq_iff M S hM.nonneg hS_psd.nonneg).mpr hSS]
  dsimp only [S, D]
  rw [Matrix.trace_mul_cycle, hUU, Matrix.one_mul, Matrix.trace_diagonal]

private theorem sqrt_add_sqrt_two_sub_ge_sqrt_two {x : ℝ} (hx0 : 0 ≤ x) (hx2 : x ≤ 2) :
    Real.sqrt 2 ≤ Real.sqrt x + Real.sqrt (2 - x) := by
  rw [← Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg x) (Real.sqrt_nonneg (2 - x)))]
  refine Real.sqrt_le_sqrt ?_
  have hsq : (Real.sqrt x + Real.sqrt (2 - x)) ^ 2 =
      2 + 2 * (Real.sqrt x * Real.sqrt (2 - x)) := by
    calc
      (Real.sqrt x + Real.sqrt (2 - x)) ^ 2
          = Real.sqrt x ^ 2 + Real.sqrt (2 - x) ^ 2 +
              2 * (Real.sqrt x * Real.sqrt (2 - x)) := by ring
      _ = x + (2 - x) + 2 * (Real.sqrt x * Real.sqrt (2 - x)) := by
            rw [Real.sq_sqrt hx0, Real.sq_sqrt (sub_nonneg.mpr hx2)]
      _ = 2 + 2 * (Real.sqrt x * Real.sqrt (2 - x)) := by ring
  linarith [mul_nonneg (Real.sqrt_nonneg x) (Real.sqrt_nonneg (2 - x))]

private theorem rank_fromBlocks_offDiag_le {α β : Type*} [Fintype α] [Fintype β]
    (U : Matrix α β ℝ) :
    (Matrix.fromBlocks (0 : Matrix α α ℝ) U Uᵀ (0 : Matrix β β ℝ)).rank ≤
      2 * min (Fintype.card α) (Fintype.card β) := by
  classical
  let E₁ : Matrix (α ⊕ β) α ℝ := Matrix.of fun i a ↦ if Sum.inl a = i then 1 else 0
  let E₂ : Matrix β (α ⊕ β) ℝ := Matrix.of fun b j ↦ if Sum.inr b = j then 1 else 0
  let B₁ : Matrix (α ⊕ β) (α ⊕ β) ℝ := Matrix.fromBlocks 0 U 0 0
  let B₂ : Matrix (α ⊕ β) (α ⊕ β) ℝ := Matrix.fromBlocks 0 0 Uᵀ 0
  have hB₁_eq : E₁ * U * E₂ = B₁ := by
    ext i j
    rcases i with r | r <;> rcases j with c | c <;> simp [E₁, E₂, B₁, Matrix.mul_apply]
  have hU_le : U.rank ≤ min (Fintype.card α) (Fintype.card β) :=
    le_min U.rank_le_card_height U.rank_le_card_width
  have hB₁_le : B₁.rank ≤ min (Fintype.card α) (Fintype.card β) := by
    rw [← hB₁_eq]
    exact (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_mul_le_right _ _).trans hU_le)
  have hB₂_eq : B₁ᵀ = B₂ := by simp [B₁, B₂, Matrix.fromBlocks_transpose]
  have hB₂_le : B₂.rank ≤ min (Fintype.card α) (Fintype.card β) := by
    rw [← hB₂_eq, Matrix.rank_transpose]; exact hB₁_le
  have hsum : Matrix.fromBlocks (0 : Matrix α α ℝ) U Uᵀ (0 : Matrix β β ℝ) = B₁ + B₂ := by
    simp [B₁, B₂, Matrix.fromBlocks_add]
  have hadd := Matrix.rank_add_le B₁ B₂
  rw [hsum]; omega

private theorem pairedDiag_sq_add_mul {γ δ : Type*} [Fintype γ] [DecidableEq γ] [Fintype δ]
    (c : ℝ) :
    let r := min (Fintype.card γ) (Fintype.card δ)
    let eγ := Fintype.equivFin γ
    let eδ := Fintype.equivFin δ
    (Matrix.diagonal fun i ↦ if (eγ i : ℕ) < r then c else 1) *
        (Matrix.diagonal fun i ↦ if (eγ i : ℕ) < r then c else 1) +
      (Matrix.of fun i j ↦ if (eγ i : ℕ) = (eδ j : ℕ) then c else 0) *
        (Matrix.of fun j i ↦ if (eγ i : ℕ) = (eδ j : ℕ) then c else 0) =
      Matrix.diagonal fun i ↦ if (eγ i : ℕ) < r then 2 * c ^ 2 else 1 := by
  intro r eγ eδ
  rw [Matrix.diagonal_mul_diagonal]
  ext i j
  rw [Matrix.add_apply, Matrix.mul_apply]
  by_cases hij : i = j
  · subst hij
    rw [Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq]
    by_cases hir : (eγ i : ℕ) < min (Fintype.card γ) (Fintype.card δ)
    · have hlt : (eγ i : ℕ) < Fintype.card δ := lt_of_lt_of_le hir (min_le_right _ _)
      let b₀ : δ := eδ.symm ⟨(eγ i : ℕ), hlt⟩
      have hb₀ : (eγ i : ℕ) = (eδ b₀ : ℕ) := by simp [b₀]
      have hsum : (∑ b : δ,
          (Matrix.of fun a b ↦ if (eγ a : ℕ) = (eδ b : ℕ) then c else 0) i b *
            (Matrix.of fun b a ↦ if (eγ a : ℕ) = (eδ b : ℕ) then c else 0) b i) = c * c := by
        rw [Finset.sum_eq_single b₀]
        · simp [hb₀]
        · intro b _ hne
          have hval : (eγ i : ℕ) ≠ (eδ b : ℕ) := by
            rw [hb₀]; exact fun h ↦ hne (eδ.injective (Fin.ext h.symm))
          simp [hval]
        · intro h; exact absurd (Finset.mem_univ b₀) h
      rw [hsum]; simp only [r, hir, ↓reduceIte]; ring
    · have hsum : (∑ b : δ,
          (Matrix.of fun a b ↦ if (eγ a : ℕ) = (eδ b : ℕ) then c else 0) i b *
            (Matrix.of fun b a ↦ if (eγ a : ℕ) = (eδ b : ℕ) then c else 0) b i) = 0 := by
        refine Finset.sum_eq_zero fun b _ ↦ ?_
        have hne : (eγ i : ℕ) ≠ (eδ b : ℕ) := by
          have := (eγ i).isLt; have := (eδ b).isLt; omega
        simp [hne]
      rw [hsum]; simp only [r, hir, ↓reduceIte]; ring
  · rw [Matrix.diagonal_apply_ne _ hij, Matrix.diagonal_apply_ne _ hij, zero_add]
    refine Finset.sum_eq_zero fun b _ ↦ ?_
    by_cases h1 : (eγ i : ℕ) = (eδ b : ℕ)
    · have h2 : (eγ j : ℕ) ≠ (eδ b : ℕ) := fun h2 ↦
        hij (eγ.injective (Fin.ext (h1.trans h2.symm)))
      simp [h2]
    · simp [h1]

private theorem sum_equivFin_ite_lt {γ : Type*} [Fintype γ] {r : ℕ} (hr : r ≤ Fintype.card γ)
    (c : ℝ) :
    (∑ i : γ, if ((Fintype.equivFin γ i : Fin (Fintype.card γ)) : ℕ) < r then c else 1) =
      (r : ℝ) * c + ((Fintype.card γ - r : ℕ) : ℝ) := by
  let f : Fin (Fintype.card γ) → ℝ := fun k ↦ if (k : ℕ) < r then c else 1
  change (∑ i : γ, f (Fintype.equivFin γ i)) = _
  rw [(Fintype.equivFin γ).sum_comp f]; dsimp only [f]
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ if k < r then c else 1)]
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hr
  rw [hm, Nat.add_sub_cancel_left, Finset.sum_range_add]
  have h1 : (∑ k ∈ Finset.range r, if k < r then c else 1) = ∑ _ ∈ Finset.range r, c :=
    Finset.sum_congr rfl fun k hk ↦ by simp [Finset.mem_range.mp hk]
  have h2 : (∑ k ∈ Finset.range m, if r + k < r then c else 1) = ∑ _ ∈ Finset.range m, (1 : ℝ) :=
    Finset.sum_congr rfl fun _ _ ↦ by simp
  rw [h1, h2]; simp

private def pairedBlockMatrix (α β : Type*) [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (c : ℝ) : Matrix (α ⊕ β) (α ⊕ β) ℝ :=
  let r := min (Fintype.card α) (Fintype.card β)
  let eα := Fintype.equivFin α
  let eβ := Fintype.equivFin β
  Matrix.fromBlocks
    (Matrix.diagonal fun i ↦ if (eα i : ℕ) < r then c else 1)
    (Matrix.of fun i j ↦ if (eα i : ℕ) = (eβ j : ℕ) then c else 0)
    (Matrix.of fun j i ↦ if (eα i : ℕ) = (eβ j : ℕ) then c else 0)
    (Matrix.diagonal fun j ↦ if (eβ j : ℕ) < r then c else 1)

/-- Explicit extremal block correlation matrix in `GammaBures α β` attaining the maximum
Bures–Wasserstein distance `(2 - √2) * min (card α) (card β)` (`LSD_blockCov.tex` lines 88–92). -/
def extremalGammaBures (α β : Type*) [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] : Matrix (α ⊕ β) (α ⊕ β) ℝ :=
  blockCov 1 (Matrix.of fun i j ↦
    if ((Fintype.equivFin α i : Fin (Fintype.card α)) : ℕ) =
        ((Fintype.equivFin β j : Fin (Fintype.card β)) : ℕ) then 1 else 0) 1

section FintypeBures

variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

/-- Upper bound over `GammaBures α β` (`LSD_blockCov.tex` lines 88–92): every
`T ∈ GammaBures α β` satisfies `buresSqDist T 1 ≤ (2 - √2) * min (card α) (card β)`. -/
theorem buresSqDist_one_right_le_of_mem_GammaBures {T : Matrix (α ⊕ β) (α ⊕ β) ℝ}
    (hT : T ∈ GammaBures α β) :
    buresSqDist T 1 ≤ (2 - Real.sqrt 2) * (min (Fintype.card α) (Fintype.card β) : ℝ) := by
  have hdist := buresSqDist_one_right_of_mem_GammaBures hT
  obtain ⟨hT_psd, U, rfl⟩ := (mem_GammaBures_iff T).mp hT
  set T₀ : Matrix (α ⊕ β) (α ⊕ β) ℝ := blockCov 1 U 1
  have hTh : T₀.IsHermitian := hT_psd.isHermitian
  have h2T_psd : ((2 : ℝ) • (1 : Matrix (α ⊕ β) (α ⊕ β) ℝ) - T₀).PosSemidef :=
    posSemidef_two_smul_one_sub_blockCov_one hT_psd
  have hJ_sqrt : CFC.sqrt ((2 : ℝ) • (1 : Matrix (α ⊕ β) (α ⊕ β) ℝ) - T₀) =
      blockSignMatrix α β * CFC.sqrt T₀ * blockSignMatrix α β := by
    let M := blockSignMatrix α β * CFC.sqrt T₀ * blockSignMatrix α β
    have hsq_psd : (CFC.sqrt T₀).PosSemidef :=
      Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg T₀)
    have hM_psd : M.PosSemidef := by
      dsimp only [M]; nth_rewrite 1 [← conjTranspose_blockSignMatrix α β]
      exact hsq_psd.conjTranspose_mul_mul_same (blockSignMatrix α β)
    have hMM : M * M = (2 : ℝ) • 1 - T₀ := by
      calc
        M * M = blockSignMatrix α β * CFC.sqrt T₀ *
            (blockSignMatrix α β * blockSignMatrix α β) *
            CFC.sqrt T₀ * blockSignMatrix α β := by simp only [M, Matrix.mul_assoc]
        _ = blockSignMatrix α β * (CFC.sqrt T₀ * CFC.sqrt T₀) * blockSignMatrix α β := by
            rw [blockSignMatrix_mul_self, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = (2 : ℝ) • 1 - T₀ := by
            rw [CFC.sqrt_mul_sqrt_self T₀ hT_psd.nonneg]
            exact blockSignMatrix_mul_blockCov_one_mul U
    exact (CFC.sqrt_eq_iff _ M h2T_psd.nonneg hM_psd.nonneg).mpr hMM
  have htr_eq : (CFC.sqrt ((2 : ℝ) • (1 : Matrix (α ⊕ β) (α ⊕ β) ℝ) - T₀)).trace =
      (CFC.sqrt T₀).trace := by
    rw [hJ_sqrt, Matrix.trace_mul_cycle, blockSignMatrix_mul_self, Matrix.one_mul]
  have htr1 : (CFC.sqrt T₀).trace = ∑ i, Real.sqrt (hTh.eigenvalues i) :=
    trace_cfc_sqrt_eq_sum_of_conjStarAlgAut hT_psd hTh.eigenvectorUnitary
      hT_psd.eigenvalues_nonneg (by simpa using hTh.spectral_theorem)
  have htr2 : (CFC.sqrt ((2 : ℝ) • (1 : Matrix (α ⊕ β) (α ⊕ β) ℝ) - T₀)).trace =
      ∑ i, Real.sqrt (2 - hTh.eigenvalues i) := by
    refine trace_cfc_sqrt_eq_sum_of_conjStarAlgAut h2T_psd hTh.eigenvectorUnitary
      (fun i ↦ sub_nonneg.mpr (eigenvalues_blockCov_one_mem_Icc hT_psd i).2) ?_
    have hd : (Matrix.diagonal fun i ↦ 2 - hTh.eigenvalues i) =
        (2 : ℝ) • 1 - Matrix.diagonal (RCLike.ofReal ∘ hTh.eigenvalues) := by
      ext i j; rcases eq_or_ne i j with rfl | h; · simp
      · simp [h]
    rw [hd, map_sub, map_smul, map_one, ← hTh.spectral_theorem]
  have htr_avg : (CFC.sqrt T₀).trace =
      ∑ i, (Real.sqrt (hTh.eigenvalues i) + Real.sqrt (2 - hTh.eigenvalues i)) / 2 := by
    have h2 : 2 * (CFC.sqrt T₀).trace =
        ∑ i, (Real.sqrt (hTh.eigenvalues i) + Real.sqrt (2 - hTh.eigenvalues i)) := by
      rw [Finset.sum_add_distrib, ← htr1, ← htr2, htr_eq]; ring
    rw [← Finset.sum_div]; linarith
  let g : ℝ → ℝ := fun x ↦ 1 - (Real.sqrt x + Real.sqrt (2 - x)) / 2
  have hbures_sum : buresSqDist T₀ 1 = ∑ i : α ⊕ β, g (hTh.eigenvalues i) := by
    rw [hdist, htr_avg]; simp [g, Finset.sum_sub_distrib]
  let s : Finset (α ⊕ β) := Finset.univ.filter fun i ↦ 1 - hTh.eigenvalues i ≠ 0
  have hsum_filter : ∑ i : α ⊕ β, g (hTh.eigenvalues i) =
      ∑ i ∈ s, g (hTh.eigenvalues i) := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi ↦ ?_
    simp only [s, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi
    norm_num [g, show hTh.eigenvalues i = 1 by linarith]
  have hcard_s : s.card ≤ 2 * min (Fintype.card α) (Fintype.card β) := by
    have hC_eq : (1 : Matrix (α ⊕ β) (α ⊕ β) ℝ) - (1 : ℝ) • T₀ =
        -Matrix.fromBlocks (0 : Matrix α α ℝ) U Uᵀ 0 := by
      ext i j; rcases i with i | i <;> rcases j with j | j <;>
        simp [T₀, blockCov_def, Matrix.one_apply]
    have hconj := hTh.one_sub_smul_eq_conjStarAlgAut_diagonal 1
    let V : Matrix (α ⊕ β) (α ⊕ β) ℝ := hTh.eigenvectorUnitary
    let D₁ : Matrix (α ⊕ β) (α ⊕ β) ℝ := Matrix.diagonal fun j ↦ 1 - 1 * hTh.eigenvalues j
    have hVV : star V * V = 1 := Unitary.coe_star_mul_self hTh.eigenvectorUnitary
    have hD₁_eq : D₁ = star V * ((1 : Matrix (α ⊕ β) (α ⊕ β) ℝ) - (1 : ℝ) • T₀) * V := by
      rw [hconj, Unitary.conjStarAlgAut_apply]
      change D₁ = star V * (V * D₁ * star V) * V
      calc
        D₁ = (star V * V) * D₁ * (star V * V) := by rw [hVV, Matrix.one_mul, Matrix.mul_one]
        _ = star V * (V * D₁ * star V) * V := by simp only [Matrix.mul_assoc]
    have hD₁_rank : D₁.rank ≤ (Matrix.fromBlocks (0 : Matrix α α ℝ) U Uᵀ 0).rank := by
      calc
        D₁.rank ≤ (star V * ((1 : Matrix (α ⊕ β) (α ⊕ β) ℝ) - (1 : ℝ) • T₀)).rank := by
          rw [hD₁_eq]; exact Matrix.rank_mul_le_left _ _
        _ ≤ ((1 : Matrix (α ⊕ β) (α ⊕ β) ℝ) - (1 : ℝ) • T₀).rank := Matrix.rank_mul_le_right _ _
        _ = (Matrix.fromBlocks (0 : Matrix α α ℝ) U Uᵀ 0).rank := by rw [hC_eq, Matrix.rank_neg]
    have hD₁_card : D₁.rank = s.card := by
      dsimp only [D₁]; rw [Matrix.rank_diagonal]; simp [s, one_mul, Fintype.card_subtype]
    exact (hD₁_card ▸ hD₁_rank).trans (rank_fromBlocks_offDiag_le U)
  have hg_le : ∀ i ∈ s, g (hTh.eigenvalues i) ≤ (2 - Real.sqrt 2) / 2 := fun i _ ↦ by
    have hmem := eigenvalues_blockCov_one_mem_Icc hT_psd i
    have hge := sqrt_add_sqrt_two_sub_ge_sqrt_two hmem.1 hmem.2
    dsimp only [g]; linarith
  have h2_sqrt2_nn : 0 ≤ (2 - Real.sqrt 2) / 2 := by
    have : Real.sqrt 2 ≤ 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]; exact Real.sqrt_le_sqrt (by norm_num)
    linarith
  rw [hbures_sum, hsum_filter]
  calc
    ∑ i ∈ s, g (hTh.eigenvalues i)
        ≤ ∑ _ ∈ s, (2 - Real.sqrt 2) / 2 := Finset.sum_le_sum hg_le
    _ = (s.card : ℝ) * ((2 - Real.sqrt 2) / 2) := by simp
    _ ≤ ((2 * min (Fintype.card α) (Fintype.card β) : ℕ) : ℝ) * ((2 - Real.sqrt 2) / 2) :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard_s) h2_sqrt2_nn
    _ = (2 - Real.sqrt 2) * (min (Fintype.card α) (Fintype.card β) : ℝ) := by
        rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_min]; ring

private theorem conjTranspose_pairedBlockMatrix (c : ℝ) :
    (pairedBlockMatrix α β c)ᴴ = pairedBlockMatrix α β c := by
  dsimp only [pairedBlockMatrix]
  rw [Matrix.fromBlocks_conjTranspose]
  congr 1 <;> simp

private theorem pairedBlockMatrix_mul_self (c : ℝ) :
    pairedBlockMatrix α β c * pairedBlockMatrix α β c = pairedBlockMatrix α β (2 * c ^ 2) := by
  dsimp only [pairedBlockMatrix]
  rw [Matrix.fromBlocks_multiply]
  congr 1
  · exact pairedDiag_sq_add_mul c
  · ext i j
    simp only [Matrix.add_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.of_apply]
    have := (Fintype.equivFin α i).isLt; have := (Fintype.equivFin β j).isLt
    split_ifs <;> first | omega | ring
  · ext j i
    simp only [Matrix.add_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.of_apply]
    have := (Fintype.equivFin α i).isLt; have := (Fintype.equivFin β j).isLt
    split_ifs <;> first | omega | ring
  · rw [add_comm]
    have hswap := pairedDiag_sq_add_mul (γ := β) (δ := α) c
    dsimp only at hswap
    have hmin : min (Fintype.card β) (Fintype.card α) = min (Fintype.card α) (Fintype.card β) :=
      min_comm _ _
    have hP1 : (Matrix.of fun j i ↦ if (Fintype.equivFin β j : ℕ) =
          (Fintype.equivFin α i : ℕ) then c else 0) =
        (Matrix.of fun j i ↦ if (Fintype.equivFin α i : ℕ) =
          (Fintype.equivFin β j : ℕ) then c else 0) := by ext j i; simp [eq_comm]
    have hP2 : (Matrix.of fun i j ↦ if (Fintype.equivFin β j : ℕ) =
          (Fintype.equivFin α i : ℕ) then c else 0) =
        (Matrix.of fun i j ↦ if (Fintype.equivFin α i : ℕ) =
          (Fintype.equivFin β j : ℕ) then c else 0) := by ext i j; simp [eq_comm]
    rw [hmin, hP1, hP2] at hswap; exact hswap

private theorem posSemidef_pairedBlockMatrix {c : ℝ} (hc : 0 ≤ c) :
    (pairedBlockMatrix α β c).PosSemidef := by
  let d : ℝ := Real.sqrt (c / 2)
  have hd : 2 * d ^ 2 = c := by dsimp only [d]; rw [Real.sq_sqrt (by linarith)]; ring
  have heq : (pairedBlockMatrix α β d)ᴴ * pairedBlockMatrix α β d = pairedBlockMatrix α β c := by
    rw [conjTranspose_pairedBlockMatrix, pairedBlockMatrix_mul_self, hd]
  exact heq ▸ Matrix.posSemidef_conjTranspose_mul_self _

private theorem extremalGammaBures_eq_pairedBlockMatrix_one :
    extremalGammaBures α β = pairedBlockMatrix α β 1 := by
  simp [extremalGammaBures, pairedBlockMatrix, blockCov_def]

/-- `extremalGammaBures α β` belongs to `GammaBures α β`. -/
theorem extremalGammaBures_mem_GammaBures :
    extremalGammaBures α β ∈ GammaBures α β := by
  rw [mem_GammaBures_iff]
  refine ⟨?_, _, rfl⟩
  rw [extremalGammaBures_eq_pairedBlockMatrix_one]
  exact posSemidef_pairedBlockMatrix zero_le_one

/-- `extremalGammaBures α β` attains `(2 - √2) * min (card α) (card β)`. -/
theorem buresSqDist_extremalGammaBures_one_right :
    buresSqDist (extremalGammaBures α β) 1 =
      (2 - Real.sqrt 2) * (min (Fintype.card α) (Fintype.card β) : ℝ) := by
  rw [buresSqDist_one_right_of_mem_GammaBures extremalGammaBures_mem_GammaBures]
  let c : ℝ := Real.sqrt 2 / 2
  have hc_sq : 2 * c ^ 2 = 1 := by
    dsimp only [c]; nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hsqrt : CFC.sqrt (extremalGammaBures α β) = pairedBlockMatrix α β c := by
    rw [extremalGammaBures_eq_pairedBlockMatrix_one]
    exact (CFC.sqrt_eq_iff _ _ (posSemidef_pairedBlockMatrix zero_le_one).nonneg
      (posSemidef_pairedBlockMatrix (by positivity)).nonneg).mpr
      (by rw [pairedBlockMatrix_mul_self, hc_sq])
  rw [hsqrt]
  let r := min (Fintype.card α) (Fintype.card β)
  have hrα : r ≤ Fintype.card α := min_le_left _ _
  have hrβ : r ≤ Fintype.card β := min_le_right _ _
  have htr : (pairedBlockMatrix α β c).trace =
      ((r : ℝ) * c + ((Fintype.card α - r : ℕ) : ℝ)) +
        ((r : ℝ) * c + ((Fintype.card β - r : ℕ) : ℝ)) := by
    dsimp only [pairedBlockMatrix]
    rw [trace_fromBlocks_eq, Matrix.trace_diagonal, Matrix.trace_diagonal,
      sum_equivFin_ite_lt hrα c, sum_equivFin_ite_lt hrβ c]
  rw [htr, Fintype.card_sum, Nat.cast_add, Nat.cast_sub hrα, Nat.cast_sub hrβ]
  dsimp only [c, r]; rw [Nat.cast_min]; ring

/-- Closed-form supremum of `buresSqDist · 1` over `GammaBures α β` (`LSD_blockCov.tex`
lines 88–92). -/
theorem sSup_buresSqDist_GammaBures :
    sSup ((fun T ↦ buresSqDist T 1) '' GammaBures α β) =
      (2 - Real.sqrt 2) * (min (Fintype.card α) (Fintype.card β) : ℝ) := by
  refine IsGreatest.csSup_eq ⟨⟨extremalGammaBures α β, extremalGammaBures_mem_GammaBures,
    buresSqDist_extremalGammaBures_one_right⟩, ?_⟩
  rintro _ ⟨T, hT, rfl⟩
  exact buresSqDist_one_right_le_of_mem_GammaBures hT

/-- Closed-form supremum of `TauCeti.gaussianWassersteinSq 0 0 · 1` over `GammaBures α β`. -/
theorem sSup_gaussianWassersteinSq_GammaBures :
    sSup ((fun T ↦ TauCeti.gaussianWassersteinSq 0 0 T 1) '' GammaBures α β) =
      2 * (2 - Real.sqrt 2) * (min (Fintype.card α) (Fintype.card β) : ℝ) := by
  have h2 : ∀ T : Matrix (α ⊕ β) (α ⊕ β) ℝ,
      TauCeti.gaussianWassersteinSq 0 0 T 1 = 2 * buresSqDist T 1 := fun T ↦ by
    rw [buresSqDist_def]; ring
  refine IsGreatest.csSup_eq ⟨⟨extremalGammaBures α β, extremalGammaBures_mem_GammaBures, ?_⟩, ?_⟩
  · dsimp only; rw [h2, buresSqDist_extremalGammaBures_one_right]; ring
  · rintro _ ⟨T, hT, rfl⟩
    dsimp only; rw [h2, mul_assoc]
    exact mul_le_mul_of_nonneg_left (buresSqDist_one_right_le_of_mem_GammaBures hT) (by norm_num)

/-- Closed-form evaluation of `buresDependenceCoeff R` (`LSD_blockCov.tex` lines 87–90). -/
theorem buresDependenceCoeff_eq_closed_form (hα : 0 < Fintype.card α) (hβ : 0 < Fintype.card β)
    (R : Matrix (α ⊕ β) (α ⊕ β) ℝ) :
    buresDependenceCoeff R =
      buresSqDist R 1 / ((2 - Real.sqrt 2) * (min (Fintype.card α) (Fintype.card β) : ℝ)) := by
  rw [buresDependenceCoeff_eq_ratio_of_pos hα hβ, sSup_buresSqDist_GammaBures]

/-- Closed-form evaluation of `buresDependenceCoeff (standardizedBlockCorr S₁ Ψ S₂)`
(`LSD_blockCov.tex` lines 87–90). -/
theorem buresDependenceCoeff_standardizedBlockCorr (hα : 0 < Fintype.card α)
    (hβ : 0 < Fintype.card β) (S₁ : Matrix α α ℝ) (Ψ : Matrix α β ℝ) (S₂ : Matrix β β ℝ) :
    buresDependenceCoeff (standardizedBlockCorr S₁ Ψ S₂) =
      buresSqDist (standardizedBlockCorr S₁ Ψ S₂) 1 /
        ((2 - Real.sqrt 2) * (min (Fintype.card α) (Fintype.card β) : ℝ)) :=
  buresDependenceCoeff_eq_closed_form hα hβ (standardizedBlockCorr S₁ Ψ S₂)

end FintypeBures

end BuresSupremum

/-! ### Part 4: Moment convergence for Hermitian spectral measures -/

section HermitianMomentConvergence

/-- **Lemma 1.2** (`LSD_blockCov.tex` lines 188–199, citing Bordenave): if `μ` is a
moment-determinate probability measure on `ℝ` and `H n` is a sequence of nonempty finite-dimensional
Hermitian matrices whose normalized power traces `(card (ι n))⁻¹ * tr (H n ^ ℓ)` converge to the
moments `∫ x ^ ℓ dμ` for every `ℓ : ℕ`, then `(H n).spectralMeasure` converges weakly to `μ`. -/
theorem tendsto_spectralMeasure_of_tendsto_trace_pow
    {μ : ProbabilityMeasure ℝ} (hμ : ProbabilityTheory.IsMomentDeterminate μ)
    {ι : ℕ → Type*} [∀ n, Fintype (ι n)] [∀ n, DecidableEq (ι n)] [∀ n, Nonempty (ι n)]
    {H : ∀ n, Matrix (ι n) (ι n) ℝ} (hH : ∀ n, (H n).IsHermitian)
    (hmom : ∀ ℓ : ℕ, Tendsto (fun n ↦ (Fintype.card (ι n) : ℝ)⁻¹ * (H n ^ ℓ).trace) atTop
      (𝓝 (∫ x, x ^ ℓ ∂(μ : Measure ℝ)))) :
    Tendsto (fun n ↦ (H n).spectralMeasure (hH n)) atTop (𝓝 μ) := by
  refine ProbabilityTheory.tendsto_of_tendsto_integral_pow_of_isMomentDeterminate hμ
    (fun k ↦ Eventually.of_forall fun n ↦ ?_) (fun ℓ ↦ ?_)
  · let a : ℝ := Finset.univ.inf' Finset.univ_nonempty (hH n).eigenvalues
    let b : ℝ := Finset.univ.sup' Finset.univ_nonempty (hH n).eigenvalues
    have heig : ∀ i : ι n, (hH n).eigenvalues i ∈ Set.Icc a b := fun i ↦
      ⟨Finset.inf'_le _ (Finset.mem_univ i), Finset.le_sup' _ (Finset.mem_univ i)⟩
    have hae := ae_mem_Icc_spectralMeasure_of_eigenvalues_mem_Icc (hH n) heig
    refine (integrable_const (max |a| |b| ^ k)).mono' (continuous_id.pow k).aestronglyMeasurable
      (hae.mono fun x hx ↦ ?_)
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg x) (abs_le.mpr
      ⟨by linarith [hx.1, neg_abs_le a, le_max_left |a| |b|],
       by linarith [hx.2, le_abs_self b, le_max_right |a| |b|]⟩) k
  · have h_eq : (fun n ↦ ∫ x : ℝ, x ^ ℓ ∂((H n).spectralMeasure (hH n) : Measure ℝ)) =
        fun n ↦ (Fintype.card (ι n) : ℝ)⁻¹ * (H n ^ ℓ).trace := by
      ext n; simpa using Matrix.integral_pow_spectralMeasure (H n) (hH n) ℓ
    exact h_eq ▸ hmom ℓ

end HermitianMomentConvergence

/-! ### Part 5: Trace binomial reduction and alternating block-power traces -/

section TraceMoments

/-- Binomial expansion of `tr ((1 + C) ^ k)` (`eq: LinkMomDepRV`, `LSD_blockCov.tex`
lines 219–223). -/
theorem trace_one_add_pow {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C : Matrix ι ι ℝ) (k : ℕ) :
    ((1 + C) ^ k).trace = ∑ ℓ ∈ Finset.range (k + 1), (k.choose ℓ : ℝ) * (C ^ ℓ).trace := by
  rw [add_comm, (Commute.one_right C).add_pow]
  have htr_sum : ∀ (s : Finset ℕ) (f : ℕ → Matrix ι ι ℝ),
      (∑ ℓ ∈ s, f ℓ).trace = ∑ ℓ ∈ s, (f ℓ).trace := fun s f ↦
    map_sum (Matrix.traceLinearMap ι ℝ ℝ) f s
  have htr_nat : ∀ (A : Matrix ι ι ℝ) (m : ℕ), (A * (m : Matrix ι ι ℝ)).trace = (m : ℝ) * A.trace :=
    fun A m ↦ by
      induction m with
      | zero => simp
      | succ m ih => push_cast; rw [mul_add, mul_one, Matrix.trace_add, ih]; ring
  rw [htr_sum]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  simp only [one_pow, mul_one, htr_nat]

private theorem trace_mul_pow_comm_of_pos {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (A : Matrix α β ℝ) (B : Matrix β α ℝ) {k : ℕ} (hk : 1 ≤ k) :
    ((A * B) ^ k).trace = ((B * A) ^ k).trace := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hshift : ∀ r : ℕ, (A * B) ^ (r + 1) = A * ((B * A) ^ r * B) := fun r ↦ by
    induction r with
    | zero => simp
    | succ r ih => rw [pow_succ, ih]; simp only [Matrix.mul_assoc, pow_succ]
  rw [hshift m, Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc, ← pow_succ]

section BlockPowerTraces

variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

/-- Even powers of `offDiagCorrBlock S₁ Ψ S₂` are block-diagonal (`LSD_blockCov.tex`
lines 225–232). -/
theorem offDiagCorrBlock_pow_two_mul
    (S₁ : Matrix α α ℝ) (Ψ : Matrix α β ℝ) (S₂ : Matrix β β ℝ) (η : ℕ) :
    offDiagCorrBlock S₁ Ψ S₂ ^ (2 * η) =
      Matrix.fromBlocks ((Ψ * S₂⁻¹ * (Ψᵀ * S₁⁻¹)) ^ η) 0 0
        ((Ψᵀ * S₁⁻¹ * (Ψ * S₂⁻¹)) ^ η) := by
  induction η with
  | zero => simp [Matrix.fromBlocks_one]
  | succ η ih =>
    rw [Nat.mul_succ, pow_add, ih, sq, offDiagCorrBlock_def, Matrix.fromBlocks_multiply,
      Matrix.fromBlocks_multiply]
    simp [pow_succ, Matrix.mul_assoc]

/-- Odd powers of `offDiagCorrBlock S₁ Ψ S₂` are purely off-diagonal (`LSD_blockCov.tex`
lines 225–239). -/
theorem offDiagCorrBlock_pow_two_mul_add_one
    (S₁ : Matrix α α ℝ) (Ψ : Matrix α β ℝ) (S₂ : Matrix β β ℝ) (η : ℕ) :
    offDiagCorrBlock S₁ Ψ S₂ ^ (2 * η + 1) =
      Matrix.fromBlocks 0 ((Ψ * S₂⁻¹ * (Ψᵀ * S₁⁻¹)) ^ η * (Ψ * S₂⁻¹))
        ((Ψᵀ * S₁⁻¹ * (Ψ * S₂⁻¹)) ^ η * (Ψᵀ * S₁⁻¹)) 0 := by
  rw [pow_succ, offDiagCorrBlock_pow_two_mul, offDiagCorrBlock_def, Matrix.fromBlocks_multiply]
  simp

/-- Odd powers of `offDiagCorrBlock S₁ Ψ S₂` have trace zero (`eq: MomRel`, `LSD_blockCov.tex`
lines 235–239). -/
theorem trace_offDiagCorrBlock_pow_odd
    (S₁ : Matrix α α ℝ) (Ψ : Matrix α β ℝ) (S₂ : Matrix β β ℝ) (η : ℕ) :
    (offDiagCorrBlock S₁ Ψ S₂ ^ (2 * η + 1)).trace = 0 := by
  rw [offDiagCorrBlock_pow_two_mul_add_one, trace_fromBlocks_eq, Matrix.trace_zero,
    Matrix.trace_zero, add_zero]

/-- Positive even powers of `offDiagCorrBlock S₁ Ψ S₂` satisfy
`tr (C ^ (2 * η)) = 2 * tr ((Ψ * S₂⁻¹ * Ψᵀ * S₁⁻¹) ^ η)` for arbitrary block types `α, β`. -/
theorem trace_offDiagCorrBlock_pow_even_of_pos
    (S₁ : Matrix α α ℝ) (Ψ : Matrix α β ℝ) (S₂ : Matrix β β ℝ) {η : ℕ} (hη : 1 ≤ η) :
    (offDiagCorrBlock S₁ Ψ S₂ ^ (2 * η)).trace =
      2 * ((Ψ * S₂⁻¹ * Ψᵀ * S₁⁻¹) ^ η).trace := by
  rw [offDiagCorrBlock_pow_two_mul, trace_fromBlocks_eq,
    ← trace_mul_pow_comm_of_pos (Ψ * S₂⁻¹) (Ψᵀ * S₁⁻¹) hη]
  simp only [Matrix.mul_assoc]; ring

/-- Equal-block-size even-power trace identity (`eq: MomRel` and corrected `eq: M` / `eq: linkBPsi`,
`LSD_blockCov.tex` lines 235–257): when `card α = card β`, `tr (C ^ (2 * η))` equals
`2 * tr ((Ψ * S₂⁻¹ * Ψᵀ * S₁⁻¹) ^ η)` for every `η : ℕ` (including `η = 0`). -/
theorem trace_offDiagCorrBlock_pow_even (hcard : Fintype.card α = Fintype.card β)
    (S₁ : Matrix α α ℝ) (Ψ : Matrix α β ℝ) (S₂ : Matrix β β ℝ) (η : ℕ) :
    (offDiagCorrBlock S₁ Ψ S₂ ^ (2 * η)).trace =
      2 * ((Ψ * S₂⁻¹ * Ψᵀ * S₁⁻¹) ^ η).trace := by
  rcases eq_or_ne η 0 with rfl | hη
  · simp [Matrix.trace_one, Fintype.card_sum, hcard]; ring
  · exact trace_offDiagCorrBlock_pow_even_of_pos S₁ Ψ S₂ (Nat.one_le_iff_ne_zero.mpr hη)

/-- General-block binomial reduction of `tr ((Σ * Σ₀⁻¹) ^ k)` keeping only even powers of
`offDiagCorrBlock S₁ Ψ S₂`. -/
theorem trace_blockCov_mul_inv_pow_eq_sum_even
    {S₁ : Matrix α α ℝ} {S₂ : Matrix β β ℝ} (h₁ : S₁.PosDef) (h₂ : S₂.PosDef)
    (Ψ : Matrix α β ℝ) (k : ℕ) :
    ((blockCov S₁ Ψ S₂ * (blockDiagCov S₁ S₂)⁻¹) ^ k).trace =
      ∑ η ∈ Finset.range (k / 2 + 1),
        (k.choose (2 * η) : ℝ) * (offDiagCorrBlock S₁ Ψ S₂ ^ (2 * η)).trace := by
  rw [blockCov_mul_inv_blockDiagCov_eq_one_add h₁ h₂ Ψ, trace_one_add_pow]
  let f : ℕ → ℝ := fun ℓ ↦ (k.choose ℓ : ℝ) * (offDiagCorrBlock S₁ Ψ S₂ ^ ℓ).trace
  let E : Finset ℕ := (Finset.range (k / 2 + 1)).image (2 * ·)
  have hsub : E ⊆ Finset.range (k + 1) := fun ℓ hℓ ↦ by
    simp only [E, Finset.mem_image, Finset.mem_range] at hℓ ⊢
    obtain ⟨η, hη, rfl⟩ := hℓ; omega
  have hzero : ∀ ℓ ∈ Finset.range (k + 1), ℓ ∉ E → f ℓ = 0 := fun ℓ hℓ hnot ↦ by
    rcases Nat.even_or_odd' ℓ with ⟨η, rfl | rfl⟩
    · exfalso; apply hnot
      simp only [E, Finset.mem_image, Finset.mem_range] at hℓ ⊢
      exact ⟨η, by omega, rfl⟩
    · simp [f, trace_offDiagCorrBlock_pow_odd]
  change ∑ ℓ ∈ Finset.range (k + 1), f ℓ = ∑ η ∈ Finset.range (k / 2 + 1), f (2 * η)
  rw [← Finset.sum_subset hsub hzero, Finset.sum_image (fun _ _ _ _ h ↦ by omega)]

/-- Equal-block-size binomial-moment expansion (`eq: LinkMomDepRV` + `eq: MomRel` + `eq: linkBPsi`,
`LSD_blockCov.tex` lines 221–257): when `S₁, S₂` are positive definite and `card α = card β`,
`tr ((Σ * Σ₀⁻¹) ^ k)` expands as the sum over `0 ≤ η ≤ k / 2` of
`(k.choose (2 * η)) * (2 * tr ((Ψ * S₂⁻¹ * Ψᵀ * S₁⁻¹) ^ η))`. -/
theorem trace_blockCov_mul_inv_pow
    {S₁ : Matrix α α ℝ} {S₂ : Matrix β β ℝ} (h₁ : S₁.PosDef) (h₂ : S₂.PosDef)
    (hcard : Fintype.card α = Fintype.card β) (Ψ : Matrix α β ℝ) (k : ℕ) :
    ((blockCov S₁ Ψ S₂ * (blockDiagCov S₁ S₂)⁻¹) ^ k).trace =
      ∑ η ∈ Finset.range (k / 2 + 1),
        (k.choose (2 * η) : ℝ) * (2 * ((Ψ * S₂⁻¹ * Ψᵀ * S₁⁻¹) ^ η).trace) := by
  rw [trace_blockCov_mul_inv_pow_eq_sum_even h₁ h₂ Ψ k]
  exact Finset.sum_congr rfl fun η _ ↦ by rw [trace_offDiagCorrBlock_pow_even hcard]

/-- Power traces of `standardizedBlockCorr S₁ Ψ S₂` coincide with those of
`blockCov S₁ Ψ S₂ * (blockDiagCov S₁ S₂)⁻¹` whenever `S₁` and `S₂` are positive definite. -/
theorem trace_standardizedBlockCorr_pow_eq_mul_inv
    {S₁ : Matrix α α ℝ} {S₂ : Matrix β β ℝ} (h₁ : S₁.PosDef) (h₂ : S₂.PosDef)
    (Ψ : Matrix α β ℝ) (k : ℕ) :
    (standardizedBlockCorr S₁ Ψ S₂ ^ k).trace =
      ((blockCov S₁ Ψ S₂ * (blockDiagCov S₁ S₂)⁻¹) ^ k).trace := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · have hdiag : (blockDiagCov S₁ S₂).PosDef := posDef_blockDiagCov h₁ h₂
    have hinv_sq : (CFC.sqrt (blockDiagCov S₁ S₂))⁻¹ * (CFC.sqrt (blockDiagCov S₁ S₂))⁻¹ =
        (blockDiagCov S₁ S₂)⁻¹ := by
      rw [← Matrix.mul_inv_rev, CFC.sqrt_mul_sqrt_self _ hdiag.posSemidef.nonneg]
    rw [standardizedBlockCorr_def, ← hinv_sq,
      Matrix.mul_assoc (CFC.sqrt (blockDiagCov S₁ S₂))⁻¹ _ _,
      trace_mul_pow_comm_of_pos _ _ (Nat.one_le_iff_ne_zero.mpr hk), Matrix.mul_assoc]

end BlockPowerTraces

end TraceMoments

end Papers.arxiv_2201_07621

end
