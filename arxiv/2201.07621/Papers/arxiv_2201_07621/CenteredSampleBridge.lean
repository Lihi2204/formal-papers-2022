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

public import Mathlib.Probability.HasLaw
public import Papers.arxiv_2201_07621.CochranWishart
public import Papers.arxiv_2201_07621.Defs
public import TauCeti.Analysis.Matrix.SpectralMeasure.Basic
public import TauCeti.Probability.Distributions.Wishart.Basic

import Mathlib.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.MeasurableSpace
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.SpectralMeasure.Continuous
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Borel
import TauCeti.MeasureTheory.Measure.SymmetricMatrix.Congruence
import TauCeti.Probability.Distributions.MatrixNormal.Basic
import TauCeti.Probability.Distributions.Wishart.Agreement

/-!
# Centered Sample Covariance Bridge and Diagonal-Block Invariance

This module formalizes the centered Gaussian sample reduction in §1 of Mordant's paper
`arXiv:2201.07621v1` (*About limiting spectral distributions of block-rescaled empirical covariance
matrices*):

1. **Centered sample block covariance**: `centeredSampleBlockCov` and `centeredSampleBlockDiagCov`
   representing `Σ_n = n⁻¹ ∑_{k=1}^n (Z_k - Z̄)(Z_k - Z̄)ᵀ` and its block-diagonal counterpart
   `Σ_{n,0}` for `n` i.i.d. `N(μ, diag(S₁, S₂))` random vectors in `ℝ^(p + q)`.
2. **Eigenvalue–correlation equivalence (`LSD_blockCov.tex` line 127)**:
   `map_ofReal_blockCorrSpectralMeasure_eq_eigenvalueMeasure` showing that the spectral measure
   of `standardizedBlockCorr S₁ Ψ S₂` pushed forward to `ℂ` agrees with the complex eigenvalue
   measure of `blockCov S₁ Ψ S₂ * (blockDiagCov S₁ S₂)⁻¹`.
3. **Wishart and `(S₁, S₂)` invariance bridge (`LSD_blockCov.tex` lines 115–128)**:
   `hasLaw_centered_sample_blockCov`, `hasLaw_centered_sample_blockCorr_eigenvalueMeasure`, and
   `hasLaw_centered_sample_blockCorr_spectralMeasure`, proving that the spectral and complex
   eigenvalue laws of `Σ_n Σ_{n,0}⁻¹` are independent of `(μ, S₁, S₂)` and coincide with those of
   `tildeSigma X₀ Y₀ * (tildeSigmaZero X₀ Y₀)⁻¹` and `sampleBlockCorrSpectralMeasure X₀ Y₀` for
   independent `(p × (n - 1))` and `(q × (n - 1))` standard normal matrices `(X₀, Y₀)`.

## Source correspondence

* `LSD_blockCov.tex` (`arXiv:2201.07621v1`), §1 (lines 104–128).

## Source Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real
open scoped Matrix MatrixOrder ENNReal NNReal

namespace Papers.arxiv_2201_07621

/-! ### Part 1: Centered sample block covariance and spectral equivalence -/

section CenteredSampleDefs

/-- The `(Fin p ⊕ Fin q) × (Fin p ⊕ Fin q)` centered sample covariance matrix
`Σ_n = n⁻¹ ∑_{k=1}^n (Z_k - Z̄)(Z_k - Z̄)ᵀ` (`LSD_blockCov.tex` line 112). -/
def centeredSampleBlockCov (p q : ℕ) {n : ℕ}
    (Z : Fin n → EuclideanSpace ℝ (Fin (p + q))) :
    Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ :=
  ((n : ℝ)⁻¹ •
    (TauCeti.Probability.wishartGram (fun k ↦ Z k - (n : ℝ)⁻¹ • ∑ j : Fin n, Z j) :
      Matrix (Fin (p + q)) (Fin (p + q)) ℝ)).reindex
    finSumFinEquiv.symm finSumFinEquiv.symm

/-- Definitional expansion of `centeredSampleBlockCov`. -/
theorem centeredSampleBlockCov_def (p q : ℕ) {n : ℕ}
    (Z : Fin n → EuclideanSpace ℝ (Fin (p + q))) :
    centeredSampleBlockCov p q Z =
      ((n : ℝ)⁻¹ •
        (TauCeti.Probability.wishartGram (fun k ↦ Z k - (n : ℝ)⁻¹ • ∑ j : Fin n, Z j) :
          Matrix (Fin (p + q)) (Fin (p + q)) ℝ)).reindex
        finSumFinEquiv.symm finSumFinEquiv.symm := by rfl

/-- The block-diagonal counterpart `Σ_{n,0}` formed from the `p × p` and `q × q` diagonal
blocks of `centeredSampleBlockCov` (`LSD_blockCov.tex` line 115). -/
def centeredSampleBlockDiagCov (p q : ℕ) {n : ℕ}
    (Z : Fin n → EuclideanSpace ℝ (Fin (p + q))) :
    Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ :=
  blockDiagCov ((centeredSampleBlockCov p q Z).submatrix Sum.inl Sum.inl)
    ((centeredSampleBlockCov p q Z).submatrix Sum.inr Sum.inr)

/-- Definitional expansion of `centeredSampleBlockDiagCov`. -/
theorem centeredSampleBlockDiagCov_def (p q : ℕ) {n : ℕ}
    (Z : Fin n → EuclideanSpace ℝ (Fin (p + q))) :
    centeredSampleBlockDiagCov p q Z =
      blockDiagCov ((centeredSampleBlockCov p q Z).submatrix Sum.inl Sum.inl)
        ((centeredSampleBlockCov p q Z).submatrix Sum.inr Sum.inr) := by rfl

/-- Every `centeredSampleBlockCov` matrix is positive semidefinite. -/
theorem posSemidef_centeredSampleBlockCov (p q : ℕ) {n : ℕ}
    (Z : Fin n → EuclideanSpace ℝ (Fin (p + q))) :
    (centeredSampleBlockCov p q Z).PosSemidef := by
  rw [centeredSampleBlockCov_def]
  have hpsd :=
    (TauCeti.Probability.posSemidef_coe_wishartGram
      (fun k ↦ Z k - (n : ℝ)⁻¹ • ∑ j : Fin n, Z j)).smul
      (inv_nonneg.mpr (n.cast_nonneg : (0 : ℝ) ≤ (n : ℝ)))
  simpa only [Matrix.reindex_apply] using hpsd.submatrix (finSumFinEquiv.symm.symm : _)

/-- Both diagonal blocks of `centeredSampleBlockCov` are Hermitian. -/
theorem isHermitian_centeredSampleBlockCov_blocks (p q : ℕ) {n : ℕ}
    (Z : Fin n → EuclideanSpace ℝ (Fin (p + q))) :
    ((centeredSampleBlockCov p q Z).submatrix Sum.inl Sum.inl).IsHermitian ∧
      ((centeredSampleBlockCov p q Z).submatrix Sum.inr Sum.inr).IsHermitian := by
  have hpsd := posSemidef_centeredSampleBlockCov p q Z
  exact ⟨(hpsd.submatrix Sum.inl).isHermitian, (hpsd.submatrix Sum.inr).isHermitian⟩

/-- Decomposition of any Hermitian `(Fin p ⊕ Fin q)` matrix into `blockCov` of its subblocks. -/
theorem isHermitian_eq_blockCov {α β : Type*} {M : Matrix (α ⊕ β) (α ⊕ β) ℝ}
    (hM : M.IsHermitian) :
    M = blockCov (M.submatrix Sum.inl Sum.inl) (M.submatrix Sum.inl Sum.inr)
      (M.submatrix Sum.inr Sum.inr) := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> simp
  have h := congrFun (congrFun hM.eq (Sum.inr i)) (Sum.inl j)
  simpa [Matrix.conjTranspose_apply, star_trivial] using h.symm

private theorem isHermitian_map_ofReal_bridge {ι : Type*}
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) : (A.map Complex.ofReal).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, Matrix.map_apply, Complex.star_def, Complex.conj_ofReal]
  exact congrArg Complex.ofReal
    (by simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hA.eq i) j)

private theorem spectralMeasure_map_ofReal_bridge {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {A : Matrix ι ι ℝ} (hA : A.IsHermitian) :
    (A.map Complex.ofReal).spectralMeasure (isHermitian_map_ofReal_bridge hA) =
      A.spectralMeasure hA := by
  rw [Matrix.spectralMeasure_def, Matrix.spectralMeasure_def]
  apply TauCeti.Probability.empiricalMeasureOfFintype_eq_of_map_univ_val_eq
  have hAc := isHermitian_map_ofReal_bridge hA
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

/-- **Eigenvalue–correlation equivalence** (`LSD_blockCov.tex` line 127): for positive-definite
diagonal blocks `S₁, S₂`, pushing `blockCorrSpectralMeasure h₁.isHermitian h₂.isHermitian Ψ`
forward to `ℂ` yields the complex eigenvalue measure of
`blockCov S₁ Ψ S₂ * (blockDiagCov S₁ S₂)⁻¹`. -/
theorem map_ofReal_blockCorrSpectralMeasure_eq_eigenvalueMeasure {α β : Type*}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Nonempty (α ⊕ β)]
    {S₁ : Matrix α α ℝ} {S₂ : Matrix β β ℝ} (h₁ : S₁.PosDef) (h₂ : S₂.PosDef)
    (Ψ : Matrix α β ℝ) :
    (blockCorrSpectralMeasure h₁.isHermitian h₂.isHermitian Ψ).map Complex.ofReal =
      ((blockCov S₁ Ψ S₂ * (blockDiagCov S₁ S₂)⁻¹).map Complex.ofReal).eigenvalueMeasure := by
  rw [blockCorrSpectralMeasure_def]
  have hcharR := charpoly_blockCov_mul_inv_eq_standardizedBlockCorr h₁ h₂ Ψ
  have hcharC :
      ((blockCov S₁ Ψ S₂ * (blockDiagCov S₁ S₂)⁻¹).map Complex.ofReal).charpoly =
        ((standardizedBlockCorr S₁ Ψ S₂).map Complex.ofReal).charpoly := by
    change ((blockCov S₁ Ψ S₂ * (blockDiagCov S₁ S₂)⁻¹).map ⇑Complex.ofRealHom).charpoly =
      ((standardizedBlockCorr S₁ Ψ S₂).map ⇑Complex.ofRealHom).charpoly
    rw [Matrix.charpoly_map, Matrix.charpoly_map, hcharR]
  have hhR := isHermitian_standardizedBlockCorr h₁.isHermitian h₂.isHermitian Ψ
  have hhC := isHermitian_map_ofReal_bridge hhR
  rw [← spectralMeasure_map_ofReal_bridge hhR, Matrix.map_spectralMeasure_ofReal _ hhC]
  apply ProbabilityMeasure.toMeasure_injective
  rw [Matrix.eigenvalueMeasure_toMeasure, Matrix.eigenvalueMeasure_toMeasure, hcharC]

end CenteredSampleDefs

/-! ### Part 2: Matrix-normal stacking, Wishart bridge, and `(S₁, S₂)` invariance -/

section DistributionalBridge

private def stackRows {p q m : ℕ} (X : Matrix (Fin p) (Fin m) ℝ)
    (Y : Matrix (Fin q) (Fin m) ℝ) : Matrix (Fin (p + q)) (Fin m) ℝ :=
  (Matrix.of fun r c ↦
    match r with
    | Sum.inl i => X i c
    | Sum.inr j => Y j c).reindex finSumFinEquiv (Equiv.refl (Fin m))

private theorem measurable_stackRows {p q m : ℕ} :
    Measurable fun XY : Matrix (Fin p) (Fin m) ℝ × Matrix (Fin q) (Fin m) ℝ ↦
      stackRows XY.1 XY.2 := by
  rw [Matrix.measurable_iff]
  intro r c
  rcases h : finSumFinEquiv.symm r with i | j <;>
    simp only [stackRows, Matrix.reindex_apply, Equiv.refl_symm,
      Equiv.coe_refl, id_eq, Matrix.submatrix_apply, Matrix.of_apply, h]
  · exact (Matrix.measurable_apply (i := i) (j := c)).comp measurable_fst
  · exact (Matrix.measurable_apply (i := j) (j := c)).comp measurable_snd

private theorem matrixNormalMeasure_zero_one_one_eq_map_pi_bridge
    {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] :
    TauCeti.Probability.matrixNormalMeasure (0 : Matrix ι κ ℝ) 1 1 =
      (Measure.pi fun _ : κ × ι ↦ gaussianReal 0 1).map
        (fun z ↦ Matrix.of fun i j ↦ z (j, i)) := by
  rw [TauCeti.Probability.matrixNormalMeasure_of_posSemidef 0
      Matrix.PosSemidef.one Matrix.PosSemidef.one,
    Matrix.one_kronecker_one, Matrix.vec_zero, WithLp.toLp_zero,
    TauCeti.Probability.multivariateGaussian_one_eq_map_pi 0]
  simp_rw [WithLp.ofLp_zero, Pi.zero_apply]
  rw [Measure.map_map (MeasurableEquiv.measurable _) (by fun_prop)]
  congr 1; funext z
  exact TauCeti.matrixVecMeasurableEquiv_symm_apply 2 (WithLp.toLp 2 z)

private theorem map_stackRows_prod_matrixNormalMeasure (p q m : ℕ) :
    ((TauCeti.Probability.matrixNormalMeasure (0 : Matrix (Fin p) (Fin m) ℝ) 1 1).prod
      (TauCeti.Probability.matrixNormalMeasure (0 : Matrix (Fin q) (Fin m) ℝ) 1 1)).map
      (fun XY ↦ stackRows XY.1 XY.2) =
    TauCeti.Probability.matrixNormalMeasure (0 : Matrix (Fin (p + q)) (Fin m) ℝ) 1 1 := by
  have hm_pm : Measurable fun z : Fin m × Fin p → ℝ ↦ Matrix.of fun i j ↦ z (j, i) := by
    rw [Matrix.measurable_iff]; intro _ _; exact measurable_pi_apply _
  have hm_qm : Measurable fun z : Fin m × Fin q → ℝ ↦ Matrix.of fun i j ↦ z (j, i) := by
    rw [Matrix.measurable_iff]; intro _ _; exact measurable_pi_apply _
  have hm_pqm :
      Measurable fun z : Fin m × Fin (p + q) → ℝ ↦ Matrix.of fun i j ↦ z (j, i) := by
    rw [Matrix.measurable_iff]; intro _ _; exact measurable_pi_apply _
  let e : (Fin m × Fin p) ⊕ (Fin m × Fin q) ≃ Fin m × Fin (p + q) :=
    (Equiv.prodSumDistrib (Fin m) (Fin p) (Fin q)).symm.trans
      ((Equiv.refl (Fin m)).prodCongr finSumFinEquiv)
  have hcongr := (measurePreserving_piCongrLeft
    (fun _ : Fin m × Fin (p + q) ↦ (gaussianReal 0 1 : Measure ℝ)) e).map_eq
  have hsum := (measurePreserving_sumPiEquivProdPi
    (fun _ : (Fin m × Fin p) ⊕ (Fin m × Fin q) ↦ (gaussianReal 0 1 : Measure ℝ))).map_eq
  rw [matrixNormalMeasure_zero_one_one_eq_map_pi_bridge,
    matrixNormalMeasure_zero_one_one_eq_map_pi_bridge,
    matrixNormalMeasure_zero_one_one_eq_map_pi_bridge,
    Measure.map_prod_map _ _ hm_pm hm_qm,
    Measure.map_map measurable_stackRows (hm_pm.prodMap hm_qm),
    ← hcongr, ← hsum,
    Measure.map_map (measurable_stackRows.comp (hm_pm.prodMap hm_qm))
      (MeasurableEquiv.measurable _),
    Measure.map_map hm_pqm (MeasurableEquiv.measurable _)]
  congr 1; funext z
  ext r c
  obtain ⟨u, rfl⟩ := finSumFinEquiv.surjective r
  rcases u with i | j
  · have he : e.symm (c, Fin.castAdd q i) = Sum.inl (c, i) := by
      apply e.injective; simp [e]
    simp [stackRows, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply, he,
      MeasurableEquiv.coe_sumPiEquivProdPi]
  · have he : e.symm (c, Fin.natAdd p j) = Sum.inr (c, j) := by
      apply e.injective; simp [e]
    simp [stackRows, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply, he,
      MeasurableEquiv.coe_sumPiEquivProdPi]

private theorem reindex_matrixSelfAdjointGram_stackRows {p q m : ℕ}
    (X : Matrix (Fin p) (Fin m) ℝ) (Y : Matrix (Fin q) (Fin m) ℝ) :
    ((matrixSelfAdjointGram (stackRows X Y) :
        Matrix (Fin (p + q)) (Fin (p + q)) ℝ).reindex
        finSumFinEquiv.symm finSumFinEquiv.symm) = tildeSigma X Y := by
  ext u v
  rcases u with i | i <;> rcases v with j | j <;>
    simp only [coe_matrixSelfAdjointGram, Matrix.reindex_apply, Equiv.symm_symm,
      Matrix.submatrix_apply, tildeSigma_def, blockCov_apply_inl_inl, blockCov_apply_inl_inr,
      blockCov_apply_inr_inl, blockCov_apply_inr_inr, Matrix.mul_apply, stackRows,
      Equiv.refl_symm, Equiv.coe_refl, id_eq, Equiv.symm_apply_apply, Matrix.of_apply,
      Matrix.transpose_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

private theorem reindex_mul_self {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β)
    (A B : Matrix α α ℝ) :
    (A.reindex e e) * (B.reindex e e) = (A * B).reindex e e := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
  exact e.symm.sum_comp (fun a ↦ A (e.symm i) a * B a (e.symm j))

private theorem reindex_transpose {α β : Type*} (e : α ≃ β) (A : Matrix α α ℝ) :
    (A.reindex e e)ᵀ = Aᵀ.reindex e e := by
  ext i j; rfl

private theorem congruence_tildeSigma {p q m : ℕ}
    (A₁ : Matrix (Fin p) (Fin p) ℝ) (A₂ : Matrix (Fin q) (Fin q) ℝ)
    (X : Matrix (Fin p) (Fin m) ℝ) (Y : Matrix (Fin q) (Fin m) ℝ) :
    ((Matrix.symmetricCongruenceLinearMap
        ((blockDiagCov A₁ A₂).reindex finSumFinEquiv finSumFinEquiv)
        (matrixSelfAdjointGram (stackRows X Y)) :
        Matrix (Fin (p + q)) (Fin (p + q)) ℝ).reindex
        finSumFinEquiv.symm finSumFinEquiv.symm) =
      blockCov (A₁ * (X * Xᵀ) * A₁ᵀ) (A₁ * (X * Yᵀ) * A₂ᵀ) (A₂ * (Y * Yᵀ) * A₂ᵀ) := by
  rw [Matrix.coe_symmetricCongruenceLinearMap_apply, coe_matrixSelfAdjointGram]
  set M := (blockDiagCov A₁ A₂).reindex finSumFinEquiv finSumFinEquiv
  have hre : (M * (stackRows X Y * (stackRows X Y)ᵀ) * Mᵀ).reindex
      finSumFinEquiv.symm finSumFinEquiv.symm =
      (M.reindex finSumFinEquiv.symm finSumFinEquiv.symm) *
        ((matrixSelfAdjointGram (stackRows X Y) :
          Matrix (Fin (p + q)) (Fin (p + q)) ℝ).reindex
          finSumFinEquiv.symm finSumFinEquiv.symm) *
        (Mᵀ.reindex finSumFinEquiv.symm finSumFinEquiv.symm) := by
    rw [← reindex_mul_self, ← reindex_mul_self, coe_matrixSelfAdjointGram]
  rw [hre, reindex_matrixSelfAdjointGram_stackRows, tildeSigma_def]
  have hM : M.reindex finSumFinEquiv.symm finSumFinEquiv.symm = blockDiagCov A₁ A₂ := by
    ext i j; simp [M]
  have hMt : Mᵀ.reindex finSumFinEquiv.symm finSumFinEquiv.symm = blockDiagCov A₁ᵀ A₂ᵀ := by
    ext i j; rcases i with i | i <;> rcases j with j | j <;> simp [M]
  rw [hM, hMt]
  simp only [blockCov_def, blockDiagCov_def, Matrix.fromBlocks_multiply,
    Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero, Matrix.mul_assoc,
    Matrix.transpose_mul, Matrix.transpose_transpose]

private theorem symmetricCongruence_eq_blockDiag {p q : ℕ}
    {S₁ : Matrix (Fin p) (Fin p) ℝ} {S₂ : Matrix (Fin q) (Fin q) ℝ}
    (hS₁ : S₁.PosSemidef) (hS₂ : S₂.PosSemidef) :
    let M := (blockDiagCov (CFC.sqrt S₁) (CFC.sqrt S₂)).reindex finSumFinEquiv finSumFinEquiv
    M * 1 * Mᵀ = (blockDiagCov S₁ S₂).reindex finSumFinEquiv finSumFinEquiv := by
  intro M
  have h1 : CFC.sqrt S₁ * (CFC.sqrt S₁)ᵀ = S₁ := hS₁.sqrt_mul_transpose_sqrt
  have h2 : CFC.sqrt S₂ * (CFC.sqrt S₂)ᵀ = S₂ := hS₂.sqrt_mul_transpose_sqrt
  have hD : blockDiagCov (CFC.sqrt S₁) (CFC.sqrt S₂) *
      (blockDiagCov (CFC.sqrt S₁) (CFC.sqrt S₂))ᵀ = blockDiagCov S₁ S₂ := by
    have hDt : (blockDiagCov (CFC.sqrt S₁) (CFC.sqrt S₂))ᵀ =
        blockDiagCov (CFC.sqrt S₁)ᵀ (CFC.sqrt S₂)ᵀ := by
      ext i j; rcases i with i | i <;> rcases j with j | j <;> simp
    rw [hDt, blockDiagCov_mul, h1, h2]
  rw [Matrix.mul_one, reindex_transpose, reindex_mul_self, hD]

private theorem measurable_transpose {a b : ℕ} :
    Measurable (Matrix.transpose : Matrix (Fin a) (Fin b) ℝ → Matrix (Fin b) (Fin a) ℝ) := by
  rw [Matrix.measurable_iff]
  intro _ _
  exact Matrix.measurable_apply

private theorem measurable_centeredCov_from_wishart (p q n : ℕ) :
    Measurable fun A : selfAdjoint.submodule ℝ (Matrix (Fin (p + q)) (Fin (p + q)) ℝ) ↦
      ((n : ℝ)⁻¹ • (A : Matrix (Fin (p + q)) (Fin (p + q)) ℝ)).reindex
        finSumFinEquiv.symm finSumFinEquiv.symm := by
  have hsm : Measurable fun A : selfAdjoint.submodule ℝ (Matrix (Fin (p + q)) (Fin (p + q)) ℝ) ↦
      (n : ℝ)⁻¹ • (A : Matrix (Fin (p + q)) (Fin (p + q)) ℝ) :=
    continuous_subtype_val.const_smul (n : ℝ)⁻¹ |>.measurable
  rw [Matrix.measurable_iff]
  intro _ _
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply]
  exact Matrix.measurable_apply.comp hsm

private theorem measurable_blockRatioEigenvalueMeasure (p q : ℕ) [Nonempty (Fin p ⊕ Fin q)] :
    Measurable fun M : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ ↦
      ((M * (blockDiagCov (M.submatrix Sum.inl Sum.inl)
        (M.submatrix Sum.inr Sum.inr))⁻¹).map Complex.ofReal).eigenvalueMeasure := by
  have hsub1 : Measurable fun M : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ ↦
      M.submatrix Sum.inl Sum.inl := by
    rw [Matrix.measurable_iff]; intro _ _; exact Matrix.measurable_apply
  have hsub2 : Measurable fun M : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ ↦
      M.submatrix Sum.inr Sum.inr := by
    rw [Matrix.measurable_iff]; intro _ _; exact Matrix.measurable_apply
  have hdiag : Measurable fun M : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ ↦
      blockDiagCov (M.submatrix Sum.inl Sum.inl) (M.submatrix Sum.inr Sum.inr) := by
    rw [Matrix.measurable_iff]
    intro i j
    rcases i with i | i <;> rcases j with j | j <;>
      simp only [blockDiagCov_apply_inl_inl, blockDiagCov_apply_inl_inr,
        blockDiagCov_apply_inr_inl, blockDiagCov_apply_inr_inr]
    · exact Matrix.measurable_apply.comp hsub1
    · exact measurable_const
    · exact measurable_const
    · exact Matrix.measurable_apply.comp hsub2
  have hprod : Measurable fun M : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ ↦
      M * (blockDiagCov (M.submatrix Sum.inl Sum.inl) (M.submatrix Sum.inr Sum.inr))⁻¹ :=
    TauCeti.measurable_matrix_mul.comp
      (measurable_id.prodMk (TauCeti.measurable_matrix_inv.comp hdiag))
  have hmapC : Measurable fun M : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ ↦
      (M * (blockDiagCov (M.submatrix Sum.inl Sum.inl)
        (M.submatrix Sum.inr Sum.inr))⁻¹).map Complex.ofReal := by
    rw [Matrix.measurable_iff]
    intro _ _
    exact Complex.continuous_ofReal.measurable.comp (Matrix.measurable_apply.comp hprod)
  exact Matrix.measurable_eigenvalueMeasure.comp hmapC

/-- **Wishart representation of the centered sample covariance** (`LSD_blockCov.tex` lines
116–126): for `n ≥ 1` and `n` i.i.d. `N(μ, diag(S₁, S₂))` random vectors in `ℝ^(p + q)`,
`centeredSampleBlockCov p q Z` has the same distribution as `(n : ℝ)⁻¹` times the congruent block
Wishart matrix constructed from two independent standard matrix-normal matrices `(X₀, Y₀)` of
sizes `p × (n - 1)` and `q × (n - 1)` transformed by `(CFC.sqrt S₁, CFC.sqrt S₂)`. -/
theorem hasLaw_centered_sample_blockCov {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {p q n : ℕ} (hn : 1 ≤ n) {μ : EuclideanSpace ℝ (Fin (p + q))}
    {S₁ : Matrix (Fin p) (Fin p) ℝ} {S₂ : Matrix (Fin q) (Fin q) ℝ}
    (hS₁ : S₁.PosSemidef) (hS₂ : S₂.PosSemidef)
    {Z : Fin n → Ω → EuclideanSpace ℝ (Fin (p + q))}
    (hZ : ∀ k, HasLaw (Z k)
      (multivariateGaussian μ ((blockDiagCov S₁ S₂).reindex finSumFinEquiv finSumFinEquiv)) P)
    (hindep : iIndepFun Z P) :
    HasLaw (fun ω ↦ centeredSampleBlockCov p q (fun k ↦ Z k ω))
      (((TauCeti.Probability.matrixNormalMeasure (0 : Matrix (Fin p) (Fin (n - 1)) ℝ) 1 1).prod
        (TauCeti.Probability.matrixNormalMeasure (0 : Matrix (Fin q) (Fin (n - 1)) ℝ) 1 1)).map
        fun XY ↦
          (n : ℝ)⁻¹ •
            blockCov (CFC.sqrt S₁ * (XY.1 * XY.1ᵀ) * (CFC.sqrt S₁)ᵀ)
              (CFC.sqrt S₁ * (XY.1 * XY.2ᵀ) * (CFC.sqrt S₂)ᵀ)
              (CFC.sqrt S₂ * (XY.2 * XY.2ᵀ) * (CFC.sqrt S₂)ᵀ)) P := by
  let S := (blockDiagCov S₁ S₂).reindex finSumFinEquiv finSumFinEquiv
  have hS : S.PosSemidef := by
    simpa [S, Matrix.reindex_apply] using
      (posSemidef_blockDiagCov hS₁ hS₂).submatrix (finSumFinEquiv.symm : _)
  have hW := hasLaw_centered_sample_scatter_wishart hn hS hZ hindep
  let f : selfAdjoint.submodule ℝ (Matrix (Fin (p + q)) (Fin (p + q)) ℝ) →
      Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ := fun A ↦
    ((n : ℝ)⁻¹ • (A : Matrix (Fin (p + q)) (Fin (p + q)) ℝ)).reindex
      finSumFinEquiv.symm finSumFinEquiv.symm
  have hf : Measurable f := measurable_centeredCov_from_wishart p q n
  have hcomp := (HasLaw.mk hf.aemeasurable rfl).fun_comp hW
  have hcomp_eq : (fun ω ↦ f (TauCeti.Probability.wishartGram
      (fun k ↦ Z k ω - (n : ℝ)⁻¹ • ∑ j : Fin n, Z j ω))) =
      fun ω ↦ centeredSampleBlockCov p q (fun k ↦ Z k ω) := rfl
  rw [hcomp_eq] at hcomp
  let M := (blockDiagCov (CFC.sqrt S₁) (CFC.sqrt S₂)).reindex finSumFinEquiv finSumFinEquiv
  have hW_eq : TauCeti.Probability.wishartGramMeasure (n - 1) S =
      (TauCeti.Probability.wishartGramMeasure (n - 1) 1).map
        (Matrix.symmetricCongruenceLinearMap M) := by
    have hS_eq : S = M * 1 * Mᵀ := (symmetricCongruence_eq_blockDiag hS₁ hS₂).symm
    rw [hS_eq]
    exact (TauCeti.Probability.map_symmetricCongruenceLinearMap_wishartGramMeasure
      (n - 1) M Matrix.PosSemidef.one).symm
  have hgram_meas :
      Measurable (matrixSelfAdjointGram : Matrix (Fin (p + q)) (Fin (n - 1)) ℝ →
        selfAdjoint.submodule ℝ (Matrix (Fin (p + q)) (Fin (p + q)) ℝ)) := by
    have hval :
        Measurable fun A : Matrix (Fin (p + q)) (Fin (n - 1)) ℝ ↦
          (matrixSelfAdjointGram A : Matrix (Fin (p + q)) (Fin (p + q)) ℝ) := by
      simpa only [Function.comp_def, id_eq, coe_matrixSelfAdjointGram] using
        TauCeti.measurable_matrix_mul.comp (measurable_id.prodMk measurable_transpose)
    exact hval.subtype_mk
  have hcong_meas :
      Measurable (Matrix.symmetricCongruenceLinearMap M :
        selfAdjoint.submodule ℝ (Matrix (Fin (p + q)) (Fin (p + q)) ℝ) →
        selfAdjoint.submodule ℝ (Matrix (Fin (p + q)) (Fin (p + q)) ℝ)) :=
    (Matrix.symmetricCongruenceLinearMap M).continuous_of_finiteDimensional.measurable
  rw [hW_eq, ← map_gram_matrixNormalMeasure_eq_wishartGramMeasure Matrix.PosSemidef.one,
    ← map_stackRows_prod_matrixNormalMeasure p q (n - 1),
    Measure.map_map hcong_meas hgram_meas,
    Measure.map_map (hcong_meas.comp hgram_meas) measurable_stackRows,
    Measure.map_map hf ((hcong_meas.comp hgram_meas).comp measurable_stackRows)] at hcomp
  convert hcomp using 2
  funext XY
  dsimp only [Function.comp_def, f]
  have hre_smul :
      ((n : ℝ)⁻¹ •
        (Matrix.symmetricCongruenceLinearMap M
          (matrixSelfAdjointGram (stackRows XY.1 XY.2)) :
          Matrix (Fin (p + q)) (Fin (p + q)) ℝ)).reindex
          finSumFinEquiv.symm finSumFinEquiv.symm =
        (n : ℝ)⁻¹ •
          ((Matrix.symmetricCongruenceLinearMap M
            (matrixSelfAdjointGram (stackRows XY.1 XY.2)) :
            Matrix (Fin (p + q)) (Fin (p + q)) ℝ).reindex
            finSumFinEquiv.symm finSumFinEquiv.symm) := by
    ext i j; rfl
  rw [hre_smul, congruence_tildeSigma]

private theorem cfc_sqrt_det_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosDef) : (CFC.sqrt S).det ≠ 0 := by
  intro h0
  have hpos := hS.det_pos
  have hsq : CFC.sqrt S * CFC.sqrt S = S := CFC.sqrt_mul_sqrt_self S hS.posSemidef.nonneg
  rw [← hsq, Matrix.det_mul, h0, mul_zero] at hpos
  exact lt_irrefl 0 hpos

private theorem inv_smul_of_det_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {c : ℝ} (hc : c ≠ 0) {D : Matrix ι ι ℝ} (hD : D.det ≠ 0) :
    (c • D)⁻¹ = c⁻¹ • D⁻¹ := by
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc, one_smul,
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hD)]

private theorem ae_posDef_prod_matrixNormal {p q m : ℕ} (hp : p ≤ m) (hq : q ≤ m) :
    ∀ᵐ XY ∂((TauCeti.Probability.matrixNormalMeasure (0 : Matrix (Fin p) (Fin m) ℝ) 1 1).prod
        (TauCeti.Probability.matrixNormalMeasure (0 : Matrix (Fin q) (Fin m) ℝ) 1 1)),
      (XY.1 * XY.1ᵀ).PosDef ∧ (XY.2 * XY.2ᵀ).PosDef := by
  have h1 := ae_posDef_mul_transpose_of_matrixNormal hp
  have h2 := ae_posDef_mul_transpose_of_matrixNormal hq
  exact (Measure.quasiMeasurePreserving_fst.ae h1).and
    (Measure.quasiMeasurePreserving_snd.ae h2)


private theorem measurable_congruenceBlockCov (n : ℕ) {p q : ℕ}
    (A₁ : Matrix (Fin p) (Fin p) ℝ) (A₂ : Matrix (Fin q) (Fin q) ℝ) :
    Measurable fun XY : Matrix (Fin p) (Fin (n - 1)) ℝ × Matrix (Fin q) (Fin (n - 1)) ℝ ↦
      (n : ℝ)⁻¹ • blockCov (A₁ * (XY.1 * XY.1ᵀ) * A₁ᵀ)
        (A₁ * (XY.1 * XY.2ᵀ) * A₂ᵀ) (A₂ * (XY.2 * XY.2ᵀ) * A₂ᵀ) := by
  rw [Matrix.measurable_iff]
  intro i j
  have hX : Measurable fun XY : Matrix (Fin p) (Fin (n - 1)) ℝ × Matrix (Fin q) (Fin (n - 1)) ℝ ↦
      A₁ * (XY.1 * XY.1ᵀ) * A₁ᵀ :=
    TauCeti.measurable_matrix_mul.comp ((TauCeti.measurable_matrix_mul.comp
      (measurable_const.prodMk (TauCeti.measurable_matrix_mul.comp
        (measurable_fst.prodMk (measurable_transpose.comp measurable_fst))))).prodMk
      measurable_const)
  have hY : Measurable fun XY : Matrix (Fin p) (Fin (n - 1)) ℝ × Matrix (Fin q) (Fin (n - 1)) ℝ ↦
      A₂ * (XY.2 * XY.2ᵀ) * A₂ᵀ :=
    TauCeti.measurable_matrix_mul.comp ((TauCeti.measurable_matrix_mul.comp
      (measurable_const.prodMk (TauCeti.measurable_matrix_mul.comp
        (measurable_snd.prodMk (measurable_transpose.comp measurable_snd))))).prodMk
      measurable_const)
  have hXYm :
      Measurable fun XY : Matrix (Fin p) (Fin (n - 1)) ℝ × Matrix (Fin q) (Fin (n - 1)) ℝ ↦
        A₁ * (XY.1 * XY.2ᵀ) * A₂ᵀ :=
    TauCeti.measurable_matrix_mul.comp ((TauCeti.measurable_matrix_mul.comp
      (measurable_const.prodMk (TauCeti.measurable_matrix_mul.comp
        (measurable_fst.prodMk (measurable_transpose.comp measurable_snd))))).prodMk
      measurable_const)
  rcases i with i | i <;> rcases j with j | j <;>
    simp only [Matrix.smul_apply, smul_eq_mul, blockCov_apply_inl_inl, blockCov_apply_inl_inr,
      blockCov_apply_inr_inl, blockCov_apply_inr_inr]
  · exact measurable_const.mul (Matrix.measurable_apply.comp hX)
  · exact measurable_const.mul (Matrix.measurable_apply.comp hXYm)
  · exact measurable_const.mul (Matrix.measurable_apply.comp hXYm)
  · exact measurable_const.mul (Matrix.measurable_apply.comp hY)

private theorem measurable_tildeRatioEigenvalueMeasure (p q m : ℕ) [Nonempty (Fin p ⊕ Fin q)] :
    Measurable fun XY : Matrix (Fin p) (Fin m) ℝ × Matrix (Fin q) (Fin m) ℝ ↦
      ((tildeSigma XY.1 XY.2 * (tildeSigmaZero XY.1 XY.2)⁻¹).map
        Complex.ofReal).eigenvalueMeasure := by
  let eigMap : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ → ProbabilityMeasure ℂ := fun M ↦
    ((M * (blockDiagCov (M.submatrix Sum.inl Sum.inl)
      (M.submatrix Sum.inr Sum.inr))⁻¹).map Complex.ofReal).eigenvalueMeasure
  have heig_meas : Measurable eigMap := measurable_blockRatioEigenvalueMeasure p q
  let gT : Matrix (Fin p) (Fin m) ℝ × Matrix (Fin q) (Fin m) ℝ →
      Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ := fun XY ↦ tildeSigma XY.1 XY.2
  have hgT : Measurable gT := by
    rw [Matrix.measurable_iff]
    intro i j
    have hX : Measurable fun XY : Matrix (Fin p) (Fin m) ℝ × Matrix (Fin q) (Fin m) ℝ ↦
        XY.1 * XY.1ᵀ :=
      TauCeti.measurable_matrix_mul.comp
        (measurable_fst.prodMk (measurable_transpose.comp measurable_fst))
    have hY : Measurable fun XY : Matrix (Fin p) (Fin m) ℝ × Matrix (Fin q) (Fin m) ℝ ↦
        XY.2 * XY.2ᵀ :=
      TauCeti.measurable_matrix_mul.comp
        (measurable_snd.prodMk (measurable_transpose.comp measurable_snd))
    have hXYm : Measurable fun XY : Matrix (Fin p) (Fin m) ℝ × Matrix (Fin q) (Fin m) ℝ ↦
        XY.1 * XY.2ᵀ :=
      TauCeti.measurable_matrix_mul.comp
        (measurable_fst.prodMk (measurable_transpose.comp measurable_snd))
    rcases i with i | i <;> rcases j with j | j <;>
      simp only [gT, tildeSigma_def, blockCov_apply_inl_inl, blockCov_apply_inl_inr,
        blockCov_apply_inr_inl, blockCov_apply_inr_inr]
    · exact Matrix.measurable_apply.comp hX
    · exact Matrix.measurable_apply.comp hXYm
    · exact Matrix.measurable_apply.comp hXYm
    · exact Matrix.measurable_apply.comp hY
  have heq_fn : (fun XY ↦ eigMap (gT XY)) = fun XY ↦
      ((tildeSigma XY.1 XY.2 * (tildeSigmaZero XY.1 XY.2)⁻¹).map
        Complex.ofReal).eigenvalueMeasure := by
    funext XY
    have h1 : (tildeSigma XY.1 XY.2).submatrix Sum.inl Sum.inl = XY.1 * XY.1ᵀ := by
      ext i j; simp [tildeSigma_def]
    have h2 : (tildeSigma XY.1 XY.2).submatrix Sum.inr Sum.inr = XY.2 * XY.2ᵀ := by
      ext i j; simp [tildeSigma_def]
    dsimp only [eigMap, gT]
    rw [h1, h2, tildeSigmaZero_def]
  exact heq_fn ▸ heig_meas.comp hgT

/-- **Centering and `(S₁, S₂)` invariance of complex eigenvalues** (`LSD_blockCov.tex` lines
115–128): for `n ≥ 1`, `0 < p + q`, `p ≤ n - 1`, `q ≤ n - 1`, and `n` i.i.d.
`N(μ, diag(S₁, S₂))` vectors with `S₁, S₂` positive definite, the complex eigenvalue measure of
`Σ_n Σ_{n,0}⁻¹` has the exact same law as that of `tildeSigma X₀ Y₀ * (tildeSigmaZero X₀ Y₀)⁻¹`
for independent standard matrix-normal `(X₀, Y₀)` (and hence equals
`(sampleBlockCorrSpectralMeasure X₀ Y₀).map Complex.ofReal` in distribution), independently of
`(μ, S₁, S₂)`. -/
theorem hasLaw_centered_sample_blockCorr_eigenvalueMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {p q n : ℕ} (hn : 1 ≤ n) (hpq : 0 < p + q) (hp : p ≤ n - 1)
    (hq : q ≤ n - 1) {μ : EuclideanSpace ℝ (Fin (p + q))}
    {S₁ : Matrix (Fin p) (Fin p) ℝ} {S₂ : Matrix (Fin q) (Fin q) ℝ}
    (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef)
    {Z : Fin n → Ω → EuclideanSpace ℝ (Fin (p + q))}
    (hZ : ∀ k, HasLaw (Z k)
      (multivariateGaussian μ ((blockDiagCov S₁ S₂).reindex finSumFinEquiv finSumFinEquiv)) P)
    (hindep : iIndepFun Z P) :
    let _ : Nonempty (Fin p ⊕ Fin q) := by
      rcases (by omega : 0 < p ∨ 0 < q) with h | h
      · exact ⟨Sum.inl ⟨0, h⟩⟩
      · exact ⟨Sum.inr ⟨0, h⟩⟩
    HasLaw
      (fun ω ↦
        (((centeredSampleBlockCov p q (fun k ↦ Z k ω) *
          (centeredSampleBlockDiagCov p q (fun k ↦ Z k ω))⁻¹).map
          Complex.ofReal)).eigenvalueMeasure)
      (((TauCeti.Probability.matrixNormalMeasure (0 : Matrix (Fin p) (Fin (n - 1)) ℝ) 1 1).prod
        (TauCeti.Probability.matrixNormalMeasure (0 : Matrix (Fin q) (Fin (n - 1)) ℝ) 1 1)).map
        fun XY ↦ ((tildeSigma XY.1 XY.2 * (tildeSigmaZero XY.1 XY.2)⁻¹).map
          Complex.ofReal).eigenvalueMeasure) P := by
  intro _
  have hcov := hasLaw_centered_sample_blockCov hn hS₁.posSemidef hS₂.posSemidef hZ hindep
  let eigMap : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ → ProbabilityMeasure ℂ := fun M ↦
    ((M * (blockDiagCov (M.submatrix Sum.inl Sum.inl)
      (M.submatrix Sum.inr Sum.inr))⁻¹).map Complex.ofReal).eigenvalueMeasure
  have heig_meas : Measurable eigMap := measurable_blockRatioEigenvalueMeasure p q
  have hlaw := (HasLaw.mk heig_meas.aemeasurable rfl).fun_comp hcov
  let μUV :=
    (TauCeti.Probability.matrixNormalMeasure (0 : Matrix (Fin p) (Fin (n - 1)) ℝ) 1 1).prod
      (TauCeti.Probability.matrixNormalMeasure (0 : Matrix (Fin q) (Fin (n - 1)) ℝ) 1 1)
  let gCong : Matrix (Fin p) (Fin (n - 1)) ℝ × Matrix (Fin q) (Fin (n - 1)) ℝ →
      Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ := fun XY ↦
    (n : ℝ)⁻¹ •
      blockCov (CFC.sqrt S₁ * (XY.1 * XY.1ᵀ) * (CFC.sqrt S₁)ᵀ)
        (CFC.sqrt S₁ * (XY.1 * XY.2ᵀ) * (CFC.sqrt S₂)ᵀ)
        (CFC.sqrt S₂ * (XY.2 * XY.2ᵀ) * (CFC.sqrt S₂)ᵀ)
  have hg_meas : Measurable gCong :=
    measurable_congruenceBlockCov n (CFC.sqrt S₁) (CFC.sqrt S₂)
  have hmap_eq : (μUV.map gCong).map eigMap =
      μUV.map fun XY ↦ ((tildeSigma XY.1 XY.2 * (tildeSigmaZero XY.1 XY.2)⁻¹).map
        Complex.ofReal).eigenvalueMeasure := by
    rw [Measure.map_map heig_meas hg_meas]
    refine Measure.map_congr ?_
    have ha1 := cfc_sqrt_det_ne_zero hS₁
    have ha2 := cfc_sqrt_det_ne_zero hS₂
    have hn_ne : (n : ℝ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr (by omega))
    filter_upwards [ae_posDef_prod_matrixNormal hp hq] with XY hXY
    rcases hXY with ⟨hX_pd, hY_pd⟩
    let A₁ := CFC.sqrt S₁
    let A₂ := CFC.sqrt S₂
    let B₁ := XY.1 * XY.1ᵀ
    let B₂ := XY.2 * XY.2ᵀ
    let Ψ := XY.1 * XY.2ᵀ
    have hD_det : (blockDiagCov (A₁ * B₁ * A₁ᵀ) (A₂ * B₂ * A₂ᵀ)).det ≠ 0 := by
      rw [det_blockDiagCov, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
        Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero ha1 hX_pd.det_pos.ne') ha1)
        (mul_ne_zero (mul_ne_zero ha2 hY_pd.det_pos.ne') ha2)
    have hsub1 : (gCong XY).submatrix Sum.inl Sum.inl = (n : ℝ)⁻¹ • (A₁ * B₁ * A₁ᵀ) := by
      ext i j; simp [gCong, blockCov_apply_inl_inl, A₁, B₁]
    have hsub2 : (gCong XY).submatrix Sum.inr Sum.inr = (n : ℝ)⁻¹ • (A₂ * B₂ * A₂ᵀ) := by
      ext i j; simp [gCong, blockCov_apply_inr_inr, A₂, B₂]
    have hdiag_smul : blockDiagCov ((n : ℝ)⁻¹ • (A₁ * B₁ * A₁ᵀ)) ((n : ℝ)⁻¹ • (A₂ * B₂ * A₂ᵀ)) =
        (n : ℝ)⁻¹ • blockDiagCov (A₁ * B₁ * A₁ᵀ) (A₂ * B₂ * A₂ᵀ) := by
      ext i j; rcases i with i | i <;> rcases j with j | j <;> simp
    have hprod_eq : gCong XY *
        (blockDiagCov ((gCong XY).submatrix Sum.inl Sum.inl)
          ((gCong XY).submatrix Sum.inr Sum.inr))⁻¹ =
        blockCov (A₁ * B₁ * A₁ᵀ) (A₁ * Ψ * A₂ᵀ) (A₂ * B₂ * A₂ᵀ) *
          (blockDiagCov (A₁ * B₁ * A₁ᵀ) (A₂ * B₂ * A₂ᵀ))⁻¹ := by
      rw [hsub1, hsub2, hdiag_smul, inv_smul_of_det_ne_zero hn_ne hD_det]
      dsimp only [gCong, A₁, A₂, B₁, B₂, Ψ]
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hn_ne, one_smul]
    have hcharR := charpoly_blockCov_mul_inv_congruence hX_pd hY_pd Ψ ha1 ha2
    have hcharC :
        ((blockCov (A₁ * B₁ * A₁ᵀ) (A₁ * Ψ * A₂ᵀ) (A₂ * B₂ * A₂ᵀ) *
            (blockDiagCov (A₁ * B₁ * A₁ᵀ) (A₂ * B₂ * A₂ᵀ))⁻¹).map Complex.ofReal).charpoly =
          ((tildeSigma XY.1 XY.2 * (tildeSigmaZero XY.1 XY.2)⁻¹).map Complex.ofReal).charpoly := by
      change ((blockCov (A₁ * B₁ * A₁ᵀ) (A₁ * Ψ * A₂ᵀ) (A₂ * B₂ * A₂ᵀ) *
          (blockDiagCov (A₁ * B₁ * A₁ᵀ) (A₂ * B₂ * A₂ᵀ))⁻¹).map ⇑Complex.ofRealHom).charpoly =
        ((tildeSigma XY.1 XY.2 * (tildeSigmaZero XY.1 XY.2)⁻¹).map ⇑Complex.ofRealHom).charpoly
      rw [Matrix.charpoly_map, Matrix.charpoly_map, tildeSigma_def, tildeSigmaZero_def, hcharR]
    dsimp only [Function.comp_def, eigMap]
    rw [hprod_eq]
    apply ProbabilityMeasure.toMeasure_injective
    rw [Matrix.eigenvalueMeasure_toMeasure, Matrix.eigenvalueMeasure_toMeasure, hcharC]
  refine ⟨hlaw.aemeasurable, ?_⟩
  have hlaw_eq := hlaw.map_eq
  rw [hmap_eq] at hlaw_eq
  exact hlaw_eq

/-- Under the hypotheses of `hasLaw_centered_sample_blockCorr_eigenvalueMeasure`, the pushforward
law of the centered sample eigenvalues equals the law of
`(sampleBlockCorrSpectralMeasure X₀ Y₀).map Complex.ofReal` for independent standard normal
matrices `(X₀, Y₀)`. -/
theorem map_eigenvalueMeasure_tildeSigma_eq_map_sampleBlockCorrSpectralMeasure
    {p q m : ℕ} (hpq : 0 < p + q) (hp : p ≤ m) (hq : q ≤ m) :
    let _ : Nonempty (Fin p ⊕ Fin q) := by
      rcases (by omega : 0 < p ∨ 0 < q) with h | h
      · exact ⟨Sum.inl ⟨0, h⟩⟩
      · exact ⟨Sum.inr ⟨0, h⟩⟩
    ((TauCeti.Probability.matrixNormalMeasure (0 : Matrix (Fin p) (Fin m) ℝ) 1 1).prod
      (TauCeti.Probability.matrixNormalMeasure (0 : Matrix (Fin q) (Fin m) ℝ) 1 1)).map
      (fun XY ↦ ((tildeSigma XY.1 XY.2 * (tildeSigmaZero XY.1 XY.2)⁻¹).map
        Complex.ofReal).eigenvalueMeasure) =
    ((TauCeti.Probability.matrixNormalMeasure (0 : Matrix (Fin p) (Fin m) ℝ) 1 1).prod
      (TauCeti.Probability.matrixNormalMeasure (0 : Matrix (Fin q) (Fin m) ℝ) 1 1)).map
      (fun XY ↦ (sampleBlockCorrSpectralMeasure XY.1 XY.2).map Complex.ofReal) := by
  intro _
  refine Measure.map_congr ?_
  filter_upwards [ae_posDef_prod_matrixNormal hp hq] with XY hXY
  exact (map_ofReal_sampleBlockCorrSpectralMeasure_eq_eigenvalueMeasure hpq XY.1 XY.2
    hXY.1 hXY.2).symm

private theorem map_re_map_ofReal_probabilityMeasure (ν : ProbabilityMeasure ℝ) :
    (ν.map Complex.ofReal).map Complex.re = ν := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map,
    Measure.map_map Complex.continuous_re.measurable Complex.continuous_ofReal.measurable]
  simp [Function.comp_def]

private theorem vecMul_injective_of_det_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.det ≠ 0) : Function.Injective A.vecMul := by
  intro v w h
  have h1 := congrArg (fun u ↦ u ᵥ* A⁻¹) h
  simpa [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hA)] using h1

/-- **Real spectral measure bridge** (`LSD_blockCov.tex` lines 115–128): under `n ≥ 1`,
`0 < p + q`, `p ≤ n - 1`, `q ≤ n - 1`, and positive-definite `S₁, S₂`, the real empirical spectral
measure `blockCorrSpectralMeasure` of the centered sample covariance
`centeredSampleBlockCov p q Z` has the exact same distribution as
`sampleBlockCorrSpectralMeasure X₀ Y₀` for independent standard matrix-normal `(X₀, Y₀)`. -/
theorem hasLaw_centered_sample_blockCorr_spectralMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {p q n : ℕ} (hn : 1 ≤ n) (hpq : 0 < p + q) (hp : p ≤ n - 1)
    (hq : q ≤ n - 1) {μ : EuclideanSpace ℝ (Fin (p + q))}
    {S₁ : Matrix (Fin p) (Fin p) ℝ} {S₂ : Matrix (Fin q) (Fin q) ℝ}
    (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef)
    {Z : Fin n → Ω → EuclideanSpace ℝ (Fin (p + q))}
    (hZ : ∀ k, HasLaw (Z k)
      (multivariateGaussian μ ((blockDiagCov S₁ S₂).reindex finSumFinEquiv finSumFinEquiv)) P)
    (hindep : iIndepFun Z P) :
    let _ : Nonempty (Fin p ⊕ Fin q) := by
      rcases (by omega : 0 < p ∨ 0 < q) with h | h
      · exact ⟨Sum.inl ⟨0, h⟩⟩
      · exact ⟨Sum.inr ⟨0, h⟩⟩
    HasLaw
      (fun ω ↦
        blockCorrSpectralMeasure
          (isHermitian_centeredSampleBlockCov_blocks p q (fun k ↦ Z k ω)).1
          (isHermitian_centeredSampleBlockCov_blocks p q (fun k ↦ Z k ω)).2
          ((centeredSampleBlockCov p q (fun k ↦ Z k ω)).submatrix Sum.inl Sum.inr))
      (((TauCeti.Probability.matrixNormalMeasure (0 : Matrix (Fin p) (Fin (n - 1)) ℝ) 1 1).prod
        (TauCeti.Probability.matrixNormalMeasure (0 : Matrix (Fin q) (Fin (n - 1)) ℝ) 1 1)).map
        fun XY ↦ sampleBlockCorrSpectralMeasure XY.1 XY.2) P := by
  intro _
  have heig := hasLaw_centered_sample_blockCorr_eigenvalueMeasure hn hpq hp hq hS₁ hS₂ hZ hindep
  have hre_meas : Measurable (fun ν : ProbabilityMeasure ℂ ↦ ν.map Complex.re) :=
    ((Measure.measurable_map Complex.re Complex.continuous_re.measurable).comp
      measurable_subtype_coe).subtype_mk
  have hcomp_law := (HasLaw.mk hre_meas.aemeasurable rfl).fun_comp heig
  have hcov := hasLaw_centered_sample_blockCov hn hS₁.posSemidef hS₂.posSemidef hZ hindep
  have hae_pd : ∀ᵐ ω ∂P,
      ((centeredSampleBlockCov p q (fun k ↦ Z k ω)).submatrix Sum.inl Sum.inl).PosDef ∧
        ((centeredSampleBlockCov p q (fun k ↦ Z k ω)).submatrix Sum.inr Sum.inr).PosDef := by
    let S_pd : Set (Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ) :=
      {M | (M.submatrix Sum.inl Sum.inl).PosDef ∧ (M.submatrix Sum.inr Sum.inr).PosDef}
    have hsub1 : Measurable fun M : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ ↦
        M.submatrix Sum.inl Sum.inl := by
      rw [Matrix.measurable_iff]; intro _ _; exact Matrix.measurable_apply
    have hsub2 : Measurable fun M : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ ↦
        M.submatrix Sum.inr Sum.inr := by
      rw [Matrix.measurable_iff]; intro _ _; exact Matrix.measurable_apply
    have hS_meas : MeasurableSet S_pd :=
      (TauCeti.measurableSet_setOfPred_posDef.preimage hsub1).inter
        (TauCeti.measurableSet_setOfPred_posDef.preimage hsub2)
    have hg_meas : Measurable fun XY :
        Matrix (Fin p) (Fin (n - 1)) ℝ × Matrix (Fin q) (Fin (n - 1)) ℝ ↦
        (n : ℝ)⁻¹ • blockCov (CFC.sqrt S₁ * (XY.1 * XY.1ᵀ) * (CFC.sqrt S₁)ᵀ)
          (CFC.sqrt S₁ * (XY.1 * XY.2ᵀ) * (CFC.sqrt S₂)ᵀ)
          (CFC.sqrt S₂ * (XY.2 * XY.2ᵀ) * (CFC.sqrt S₂)ᵀ) :=
      measurable_congruenceBlockCov n (CFC.sqrt S₁) (CFC.sqrt S₂)
    have hae_cong : ∀ᵐ XY ∂((TauCeti.Probability.matrixNormalMeasure
        (0 : Matrix (Fin p) (Fin (n - 1)) ℝ) 1 1).prod
        (TauCeti.Probability.matrixNormalMeasure (0 : Matrix (Fin q) (Fin (n - 1)) ℝ) 1 1)),
        ((n : ℝ)⁻¹ • blockCov (CFC.sqrt S₁ * (XY.1 * XY.1ᵀ) * (CFC.sqrt S₁)ᵀ)
          (CFC.sqrt S₁ * (XY.1 * XY.2ᵀ) * (CFC.sqrt S₂)ᵀ)
          (CFC.sqrt S₂ * (XY.2 * XY.2ᵀ) * (CFC.sqrt S₂)ᵀ)) ∈ S_pd := by
      have hn_pos : (0 : ℝ) < (n : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr (by omega))
      have hinj1 := vecMul_injective_of_det_ne_zero (cfc_sqrt_det_ne_zero hS₁)
      have hinj2 := vecMul_injective_of_det_ne_zero (cfc_sqrt_det_ne_zero hS₂)
      filter_upwards [ae_posDef_prod_matrixNormal hp hq] with XY hXY
      have h1 : (CFC.sqrt S₁ * (XY.1 * XY.1ᵀ) * (CFC.sqrt S₁)ᵀ).PosDef := by
        simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
          hXY.1.mul_mul_conjTranspose_same hinj1
      have h2 : (CFC.sqrt S₂ * (XY.2 * XY.2ᵀ) * (CFC.sqrt S₂)ᵀ).PosDef := by
        simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
          hXY.2.mul_mul_conjTranspose_same hinj2
      have hsub_1 :
          ((n : ℝ)⁻¹ • blockCov (CFC.sqrt S₁ * (XY.1 * XY.1ᵀ) * (CFC.sqrt S₁)ᵀ)
              (CFC.sqrt S₁ * (XY.1 * XY.2ᵀ) * (CFC.sqrt S₂)ᵀ)
              (CFC.sqrt S₂ * (XY.2 * XY.2ᵀ) * (CFC.sqrt S₂)ᵀ)).submatrix Sum.inl Sum.inl =
            (n : ℝ)⁻¹ • (CFC.sqrt S₁ * (XY.1 * XY.1ᵀ) * (CFC.sqrt S₁)ᵀ) := by
        ext i j; simp [blockCov_apply_inl_inl]
      have hsub_2 :
          ((n : ℝ)⁻¹ • blockCov (CFC.sqrt S₁ * (XY.1 * XY.1ᵀ) * (CFC.sqrt S₁)ᵀ)
              (CFC.sqrt S₁ * (XY.1 * XY.2ᵀ) * (CFC.sqrt S₂)ᵀ)
              (CFC.sqrt S₂ * (XY.2 * XY.2ᵀ) * (CFC.sqrt S₂)ᵀ)).submatrix Sum.inr Sum.inr =
            (n : ℝ)⁻¹ • (CFC.sqrt S₂ * (XY.2 * XY.2ᵀ) * (CFC.sqrt S₂)ᵀ) := by
        ext i j; simp [blockCov_apply_inr_inr]
      exact ⟨by rw [hsub_1]; exact h1.smul hn_pos,
        by rw [hsub_2]; exact h2.smul hn_pos⟩
    have hmem : ∀ᵐ M ∂(P.map fun ω ↦ centeredSampleBlockCov p q (fun k ↦ Z k ω)), M ∈ S_pd := by
      rw [hcov.map_eq]
      exact (ae_map_iff hg_meas.aemeasurable hS_meas).mpr hae_cong
    exact (ae_map_iff hcov.aemeasurable hS_meas).mp hmem
  have hae_eq_P :
      (fun ω ↦
        blockCorrSpectralMeasure
          (isHermitian_centeredSampleBlockCov_blocks p q (fun k ↦ Z k ω)).1
          (isHermitian_centeredSampleBlockCov_blocks p q (fun k ↦ Z k ω)).2
          ((centeredSampleBlockCov p q (fun k ↦ Z k ω)).submatrix Sum.inl Sum.inr)) =ᵐ[P]
      (fun ω ↦
        ((((centeredSampleBlockCov p q (fun k ↦ Z k ω) *
          (centeredSampleBlockDiagCov p q (fun k ↦ Z k ω))⁻¹).map
          Complex.ofReal)).eigenvalueMeasure).map Complex.re) := by
    filter_upwards [hae_pd] with ω hω
    let M := centeredSampleBlockCov p q (fun k ↦ Z k ω)
    let S₁ω := M.submatrix Sum.inl Sum.inl
    let Ψω := M.submatrix Sum.inl Sum.inr
    let S₂ω := M.submatrix Sum.inr Sum.inr
    have hM_eq : M = blockCov S₁ω Ψω S₂ω :=
      isHermitian_eq_blockCov (posSemidef_centeredSampleBlockCov p q (fun k ↦ Z k ω)).isHermitian
    have heq := map_ofReal_blockCorrSpectralMeasure_eq_eigenvalueMeasure hω.1 hω.2 Ψω
    rw [← map_re_map_ofReal_probabilityMeasure
      (blockCorrSpectralMeasure hω.1.isHermitian hω.2.isHermitian Ψω), heq]
    have hmat_eq :
        blockCov S₁ω Ψω S₂ω * (blockDiagCov S₁ω S₂ω)⁻¹ =
          centeredSampleBlockCov p q (fun k ↦ Z k ω) *
            (centeredSampleBlockDiagCov p q (fun k ↦ Z k ω))⁻¹ := by
      rw [← hM_eq, centeredSampleBlockDiagCov_def]
    change (((blockCov S₁ω Ψω S₂ω * (blockDiagCov S₁ω S₂ω)⁻¹).map
        Complex.ofReal).eigenvalueMeasure).map Complex.re = _
    rw [hmat_eq]
  let μUV :=
    (TauCeti.Probability.matrixNormalMeasure (0 : Matrix (Fin p) (Fin (n - 1)) ℝ) 1 1).prod
      (TauCeti.Probability.matrixNormalMeasure (0 : Matrix (Fin q) (Fin (n - 1)) ℝ) 1 1)
  have hmap_rhs :
      (μUV.map fun XY ↦ ((tildeSigma XY.1 XY.2 * (tildeSigmaZero XY.1 XY.2)⁻¹).map
          Complex.ofReal).eigenvalueMeasure).map (fun ν : ProbabilityMeasure ℂ ↦ ν.map Complex.re) =
        μUV.map fun XY ↦ sampleBlockCorrSpectralMeasure XY.1 XY.2 := by
    rw [Measure.map_map hre_meas (measurable_tildeRatioEigenvalueMeasure p q (n - 1))]
    refine Measure.map_congr ?_
    filter_upwards [ae_posDef_prod_matrixNormal hp hq] with XY hXY
    dsimp only [Function.comp_def]
    rw [← map_ofReal_sampleBlockCorrSpectralMeasure_eq_eigenvalueMeasure hpq XY.1 XY.2 hXY.1 hXY.2,
      map_re_map_ofReal_probabilityMeasure]
  refine ⟨hcomp_law.aemeasurable.congr hae_eq_P.symm, ?_⟩
  rw [Measure.map_congr hae_eq_P, hcomp_law.map_eq, hmap_rhs]

end DistributionalBridge

end Papers.arxiv_2201_07621

end
