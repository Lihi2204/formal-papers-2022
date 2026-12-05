module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Randall Balestriero, Yann LeCun,
   "Contrastive and Non-Contrastive Self-Supervised Learning Recover Global and Local Spectral
   Embedding Methods", arXiv:2205.11508 (v1), https://arxiv.org/abs/2205.11508. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
public import Papers.arxiv_2205_11508.ContrastiveDefs
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.ConjSqrt
import Mathlib.Data.Fin.Tuple.Sort
import TauCeti.Analysis.InnerProductSpace.KyFan
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# BarlowTwins, Kernel CCA, Linear CCA, Weight Sharing, and Supervised LDA

This module formalizes the Kernel Canonical Correlation Analysis (KCCA) variational recovery of
BarlowTwins, its rank collapse, the linear-regime Canonical Correlation Analysis (CCA) eigenvector
characterization, weight-sharing sufficiency and counterexample, and the supervised CCA–LDA
generalized-eigenvalue equivalence from Randall Balestriero and Yann LeCun, *Contrastive and
Non-Contrastive Self-Supervised Learning Recover Global and Local Spectral Embedding Methods*
(`arXiv:2205.11508v1`). All declarations in this module are proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2205.11508».crossCorrNormalized_zero_eq_whitenedCrossCorr`,
  `Papers.«arxiv-2205.11508».crossCorrNormalized_zero_mul_diagonal_right`,
  `Papers.«arxiv-2205.11508».barlowTwinsLoss_one_eq_frobenius_norm_sq`: equivalence of normalized
  cross-correlation and whitened cross-covariance, scale invariance, and Frobenius-norm form of
  `barlowTwinsLoss` at unit trade-off.
* `Papers.«arxiv-2205.11508».ccaWhitenedOp`, `Papers.«arxiv-2205.11508».ccaOptimalWa`,
  `Papers.«arxiv-2205.11508».ccaOptimalWb`,
  `Papers.«arxiv-2205.11508».singularValues_ccaWhitenedOp_mem_Icc`,
  `Papers.«arxiv-2205.11508».isCCADiagFeasible_ccaOptimal`,
  `Papers.«arxiv-2205.11508».ccaTraceObjective_le_ccaOptimal`,
  `Papers.«arxiv-2205.11508».barlowTwinsLoss_ccaOptimal_le_of_diag`,
  `Papers.«arxiv-2205.11508».barlowTwinsLoss_ccaOptimal_le_of_one_le`,
  `Papers.«arxiv-2205.11508».rank_whitenedCrossCorr_ccaOptimal`: Kernel / Linear CCA variational
  optimality, BarlowTwins global minimization, and rank collapse.
* `Papers.«arxiv-2205.11508».barlowTwins_nonlinear_rank_gt_input_dim_counterexample`: genuine
  carrier witness showing a nonlinear featurizer $\phi : \mathbb{R}^1 \to \mathbb{R}^2$ produces
  cross-correlation rank $2 > D = 1$.
* `Papers.«arxiv-2205.11508».ccaOptimalWa_mul_eigenvalues`,
  `Papers.«arxiv-2205.11508».ccaUnscaledWb_eq_ccaOptimalWb_mul_diagonal`,
  `Papers.«arxiv-2205.11508».ccaSharedOptimalW`,
  `Papers.«arxiv-2205.11508».isCCADiagFeasible_ccaSharedOptimalW`,
  `Papers.«arxiv-2205.11508».barlowTwinsLoss_ccaSharedOptimalW_le_of_diag`,
  `Papers.«arxiv-2205.11508».barlowTwinsLoss_ccaSharedOptimalW_le_of_one_le`,
  `Papers.«arxiv-2205.11508».barlowTwins_weightSharing_counterexample`: linear CCA eigenvector
  recovery, positive-semidefinite weight sharing, and symmetric sign-flip counterexample.
* `Papers.«arxiv-2205.11508».betweenScatter_eq_normalizedSupervisedRelation`,
  `Papers.«arxiv-2205.11508».lda_iff_supervised_cca_eigenvec`,
  `Papers.«arxiv-2205.11508».lda_iff_supervised_cca_sq_eigenvec`,
  `Papers.«arxiv-2205.11508».strictMonoOn_ldaToCCA`: supervised CCA–LDA scatter decomposition and
  order-preserving generalized-eigenvalue bijection.

## Source correspondence

* `content/barlowtwins.tex`: `\label{eq:CCA}`, `\label{thm:BT}`, `\label{thm:BT_cca}`.
* `content/proof.tex`: `\label{proof:BT}`, `\label{proof:vicreg_lda}`, `\label{proof:BT_cca}`.
-/

public section

namespace Papers.arxiv_2205_11508

open Matrix BigOperators
open scoped Matrix.Norms.Frobenius InnerProductSpace MatrixOrder

/-! ### 1. Cross-Correlation Equivalence, Scale Invariance, and BarlowTwins Loss Identities -/

/-- When `0 < N` and both `Za` and `Zb` have whitened columns `(1 / N) Zaᵀ Za = I_K` and
`(1 / N) Zbᵀ Zb = I_K`, the zero-regularized cosine cross-correlation coincides with the sample
cross-covariance `(1 / N) Zaᵀ Zb`. -/
theorem crossCorrNormalized_zero_eq_whitenedCrossCorr {N K : ℕ} (hN : 0 < N)
    {Za Zb : Matrix (Fin N) (Fin K) ℝ}
    (hZa : (N : ℝ)⁻¹ • (Zaᵀ * Za) = 1) (hZb : (N : ℝ)⁻¹ • (Zbᵀ * Zb) = 1) :
    crossCorrNormalized 0 Za Zb = whitenedCrossCorr Za Zb := by
  have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hNnonneg : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  have hcol_sq : ∀ (Z : Matrix (Fin N) (Fin K) ℝ), (N : ℝ)⁻¹ • (Zᵀ * Z) = 1 →
      ∀ k : Fin K, ∑ n : Fin N, Z n k ^ 2 = (N : ℝ) := by
    intro Z hZ k
    have hk := congrArg (fun M : Matrix (Fin K) (Fin K) ℝ ↦ M k k) hZ
    simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply, smul_eq_mul,
      Matrix.one_apply_eq] at hk
    have hsq : ∑ x : Fin N, Z x k * Z x k = ∑ x : Fin N, Z x k ^ 2 :=
      Finset.sum_congr rfl fun x _ ↦ (sq (Z x k)).symm
    rw [hsq, inv_mul_eq_iff_eq_mul₀ hNr, mul_one] at hk
    exact hk
  ext k1 k2
  rw [crossCorrNormalized_apply, whitenedCrossCorr_def]
  simp only [add_zero, hcol_sq Za hZa k1, hcol_sq Zb hZb k2, Real.mul_self_sqrt hNnonneg,
    Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply, smul_eq_mul, div_eq_inv_mul]

/-- Right-multiplying `Zb` by a positive diagonal matrix leaves `crossCorrNormalized 0 Za Zb`
unchanged. -/
theorem crossCorrNormalized_zero_mul_diagonal_right {N K : ℕ}
    (Za Zb : Matrix (Fin N) (Fin K) ℝ) {s : Fin K → ℝ} (hs : ∀ k : Fin K, 0 < s k) :
    crossCorrNormalized 0 Za (Zb * Matrix.diagonal s) = crossCorrNormalized 0 Za Zb := by
  ext k1 k2
  rw [crossCorrNormalized_apply, crossCorrNormalized_apply]
  have hnum : ∑ n : Fin N, Za n k1 * (Zb * Matrix.diagonal s) n k2 =
      s k2 * ∑ n : Fin N, Za n k1 * Zb n k2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [Matrix.mul_diagonal]; ring
  have hden : Real.sqrt (∑ n : Fin N, (Zb * Matrix.diagonal s) n k2 ^ 2) =
      s k2 * Real.sqrt (∑ n : Fin N, Zb n k2 ^ 2) := by
    have hsum : ∑ n : Fin N, (Zb * Matrix.diagonal s) n k2 ^ 2 =
        s k2 ^ 2 * ∑ n : Fin N, Zb n k2 ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [Matrix.mul_diagonal]; ring
    rw [hsum, Real.sqrt_mul (sq_nonneg (s k2)), Real.sqrt_sq (hs k2).le]
  rw [hnum, hden, add_zero, add_zero]
  have hsk : s k2 ≠ 0 := (hs k2).ne'
  calc (s k2 * ∑ n : Fin N, Za n k1 * Zb n k2) /
        (Real.sqrt (∑ n : Fin N, Za n k1 ^ 2) * (s k2 * Real.sqrt (∑ n : Fin N, Zb n k2 ^ 2)))
      = (s k2 * ∑ n : Fin N, Za n k1 * Zb n k2) /
          (s k2 * (Real.sqrt (∑ n : Fin N, Za n k1 ^ 2) *
            Real.sqrt (∑ n : Fin N, Zb n k2 ^ 2))) := by ring_nf
    _ = (∑ n : Fin N, Za n k1 * Zb n k2) /
          (Real.sqrt (∑ n : Fin N, Za n k1 ^ 2) * Real.sqrt (∑ n : Fin N, Zb n k2 ^ 2)) :=
        mul_div_mul_left _ _ hsk

private lemma frobenius_norm_sq_real {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    ‖A‖ ^ 2 = ∑ i : Fin m, ∑ j : Fin n, A i j ^ 2 := by
  have h := Matrix.frobenius_real_inner_eq_sum_mul A A
  rw [real_inner_self_eq_norm_sq] at h
  simpa only [sq] using h

/-- At unit trade-off `α = 1`, `barlowTwinsLoss 1 C` equals the squared Frobenius distance
`‖C - 1‖ ^ 2`. -/
theorem barlowTwinsLoss_one_eq_frobenius_norm_sq {K : ℕ} (C : Matrix (Fin K) (Fin K) ℝ) :
    barlowTwinsLoss 1 C = ‖C - 1‖ ^ 2 := by
  rw [barlowTwinsLoss_def, one_mul, frobenius_norm_sq_real]
  have hsplit : ∀ k : Fin K, ∑ k' : Fin K, (C - 1) k k' ^ 2 =
      (C k k - 1) ^ 2 + ∑ k' ∈ Finset.univ.erase k, C k k' ^ 2 := by
    intro k
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
    congr 1
    · simp
    · refine Finset.sum_congr rfl fun k' hk' ↦ ?_
      have hne : k ≠ k' := (Finset.ne_of_mem_erase hk').symm
      simp [hne]
  simp_rw [hsplit, Finset.sum_add_distrib]

/-- Monotonicity of `barlowTwinsLoss α C` in the off-diagonal weight `α`. -/
theorem barlowTwinsLoss_mono {K : ℕ} {α₁ α₂ : ℝ} (hα : α₁ ≤ α₂)
    (C : Matrix (Fin K) (Fin K) ℝ) :
    barlowTwinsLoss α₁ C ≤ barlowTwinsLoss α₂ C := by
  rw [barlowTwinsLoss_def, barlowTwinsLoss_def]
  have hoff : 0 ≤ ∑ k : Fin K, ∑ k' ∈ Finset.univ.erase k, C k k' ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  linarith [mul_le_mul_of_nonneg_right hα hoff]

/-- Nonnegativity of `barlowTwinsLoss α C` for `0 ≤ α`. -/
theorem barlowTwinsLoss_nonneg {K : ℕ} {α : ℝ} (hα : 0 ≤ α) (C : Matrix (Fin K) (Fin K) ℝ) :
    0 ≤ barlowTwinsLoss α C := by
  rw [barlowTwinsLoss_def]; positivity

/-- On a diagonal cross-correlation matrix `C`, `barlowTwinsLoss α C` reduces to the diagonal sum
`∑ k, (C k k - 1) ^ 2` independently of `α`. -/
theorem barlowTwinsLoss_of_isDiag {K : ℕ} (α : ℝ) {C : Matrix (Fin K) (Fin K) ℝ}
    (hC : C.IsDiag) :
    barlowTwinsLoss α C = ∑ k : Fin K, (C k k - 1) ^ 2 := by
  rw [barlowTwinsLoss_def]
  have hoff : ∑ k : Fin K, ∑ k' ∈ Finset.univ.erase k, C k k' ^ 2 = 0 := by
    refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun k' hk' ↦ ?_
    rw [hC (Finset.ne_of_mem_erase hk').symm, sq, zero_mul]
  rw [hoff, mul_zero, add_zero]

/-- The identity cross-correlation achieves zero BarlowTwins loss for every `α`. -/
@[simp]
theorem barlowTwinsLoss_one_right {K : ℕ} (α : ℝ) :
    barlowTwinsLoss α (1 : Matrix (Fin K) (Fin K) ℝ) = 0 := by
  rw [barlowTwinsLoss_of_isDiag α Matrix.isDiag_one]
  simp

/-! ### 2. Positive-Definite Inverse Square-Root Helpers -/

private lemma sqrt_transpose {m : ℕ} (S : Matrix (Fin m) (Fin m) ℝ) :
    (CFC.sqrt S)ᵀ = CFC.sqrt S := by
  have hpsd : (CFC.sqrt S).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S)
  simpa using hpsd.isHermitian.eq

private lemma posDef_isUnit_sqrt {m : ℕ} {S : Matrix (Fin m) (Fin m) ℝ} (hS : S.PosDef) :
    IsUnit (CFC.sqrt S) := by
  have hsq : CFC.sqrt S * CFC.sqrt S = S := CFC.sqrt_mul_sqrt_self S hS.posSemidef.nonneg
  have hdet : (CFC.sqrt S).det ≠ 0 := fun h ↦ by
    have hpos := hS.det_pos
    rw [← hsq, Matrix.det_mul, h, mul_zero] at hpos
    exact lt_irrefl 0 hpos
  exact (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet)

private lemma posDef_sqrt_mul_inv {m : ℕ} {S : Matrix (Fin m) (Fin m) ℝ} (hS : S.PosDef) :
    CFC.sqrt S * (CFC.sqrt S)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (posDef_isUnit_sqrt hS))

private lemma posDef_inv_mul_sqrt {m : ℕ} {S : Matrix (Fin m) (Fin m) ℝ} (hS : S.PosDef) :
    (CFC.sqrt S)⁻¹ * CFC.sqrt S = 1 :=
  Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp (posDef_isUnit_sqrt hS))

private lemma inv_sqrt_transpose {m : ℕ} (S : Matrix (Fin m) (Fin m) ℝ) :
    ((CFC.sqrt S)⁻¹)ᵀ = (CFC.sqrt S)⁻¹ := by
  rw [Matrix.transpose_nonsing_inv, sqrt_transpose S]

private lemma posDef_inv_sqrt_sandwich {m : ℕ} {S : Matrix (Fin m) (Fin m) ℝ} (hS : S.PosDef) :
    (CFC.sqrt S)⁻¹ * S * (CFC.sqrt S)⁻¹ = 1 := by
  have hsq : CFC.sqrt S * CFC.sqrt S = S := CFC.sqrt_mul_sqrt_self S hS.posSemidef.nonneg
  calc (CFC.sqrt S)⁻¹ * S * (CFC.sqrt S)⁻¹
      = (CFC.sqrt S)⁻¹ * (CFC.sqrt S * CFC.sqrt S) * (CFC.sqrt S)⁻¹ := by rw [hsq]
    _ = ((CFC.sqrt S)⁻¹ * CFC.sqrt S) * (CFC.sqrt S * (CFC.sqrt S)⁻¹) := by
        simp only [Matrix.mul_assoc]
    _ = 1 := by rw [posDef_inv_mul_sqrt hS, posDef_sqrt_mul_inv hS, Matrix.mul_one]

private lemma posDef_inv_sqrt_mul_self {m : ℕ} {S : Matrix (Fin m) (Fin m) ℝ} (hS : S.PosDef) :
    (CFC.sqrt S)⁻¹ * (CFC.sqrt S)⁻¹ = S⁻¹ := by
  simpa using (hS.inv_sub_eq_conjugate 0).symm

/-! ### 3. Kernel CCA / Linear CCA Variational Theorem & BarlowTwins Optimality -/

/-- Whitened canonical correlation operator
`T = (CFC.sqrt (Φaᵀ * Φa))⁻¹ * (Φaᵀ * Φb) * (CFC.sqrt (Φbᵀ * Φb))⁻¹`. -/
noncomputable def ccaWhitenedOp {N Sa Sb : ℕ}
    (Φa : Matrix (Fin N) (Fin Sa) ℝ) (Φb : Matrix (Fin N) (Fin Sb) ℝ) :
    Matrix (Fin Sa) (Fin Sb) ℝ :=
  (CFC.sqrt (Φaᵀ * Φa))⁻¹ * (Φaᵀ * Φb) * (CFC.sqrt (Φbᵀ * Φb))⁻¹

theorem ccaWhitenedOp_def {N Sa Sb : ℕ}
    (Φa : Matrix (Fin N) (Fin Sa) ℝ) (Φb : Matrix (Fin N) (Fin Sb) ℝ) :
    ccaWhitenedOp Φa Φb =
      (CFC.sqrt (Φaᵀ * Φa))⁻¹ * (Φaᵀ * Φb) * (CFC.sqrt (Φbᵀ * Φb))⁻¹ := by rfl

/-- Optimal top-`K` left CCA projection matrix
`Wa_star = √N • (CFC.sqrt (Φaᵀ * Φa))⁻¹ * (canonicalFullSVD T).U_{:, 0..K-1}`. -/
noncomputable def ccaOptimalWa {N Sa Sb K : ℕ}
    (Φa : Matrix (Fin N) (Fin Sa) ℝ) (Φb : Matrix (Fin N) (Fin Sb) ℝ)
    (hK : K ≤ min Sa Sb) : Matrix (Fin Sa) (Fin K) ℝ :=
  Real.sqrt N • ((CFC.sqrt (Φaᵀ * Φa))⁻¹ *
    (Matrix.canonicalFullSVD (ccaWhitenedOp Φa Φb)).U.submatrix id
      (Fin.castLE (hK.trans (min_le_left Sa Sb))))

theorem ccaOptimalWa_def {N Sa Sb K : ℕ}
    (Φa : Matrix (Fin N) (Fin Sa) ℝ) (Φb : Matrix (Fin N) (Fin Sb) ℝ)
    (hK : K ≤ min Sa Sb) :
    ccaOptimalWa Φa Φb hK =
      Real.sqrt N • ((CFC.sqrt (Φaᵀ * Φa))⁻¹ *
        (Matrix.canonicalFullSVD (ccaWhitenedOp Φa Φb)).U.submatrix id
          (Fin.castLE (hK.trans (min_le_left Sa Sb)))) := by rfl

/-- Optimal top-`K` right CCA projection matrix
`Wb_star = √N • (CFC.sqrt (Φbᵀ * Φb))⁻¹ * (canonicalFullSVD T).V_{:, 0..K-1}`. -/
noncomputable def ccaOptimalWb {N Sa Sb K : ℕ}
    (Φa : Matrix (Fin N) (Fin Sa) ℝ) (Φb : Matrix (Fin N) (Fin Sb) ℝ)
    (hK : K ≤ min Sa Sb) : Matrix (Fin Sb) (Fin K) ℝ :=
  Real.sqrt N • ((CFC.sqrt (Φbᵀ * Φb))⁻¹ *
    (Matrix.canonicalFullSVD (ccaWhitenedOp Φa Φb)).V.submatrix id
      (Fin.castLE (hK.trans (min_le_right Sa Sb))))

theorem ccaOptimalWb_def {N Sa Sb K : ℕ}
    (Φa : Matrix (Fin N) (Fin Sa) ℝ) (Φb : Matrix (Fin N) (Fin Sb) ℝ)
    (hK : K ≤ min Sa Sb) :
    ccaOptimalWb Φa Φb hK =
      Real.sqrt N • ((CFC.sqrt (Φbᵀ * Φb))⁻¹ *
        (Matrix.canonicalFullSVD (ccaWhitenedOp Φa Φb)).V.submatrix id
          (Fin.castLE (hK.trans (min_le_right Sa Sb)))) := by rfl

private lemma isOrthonormalCols_whitened_features {N S : ℕ}
    {Φ : Matrix (Fin N) (Fin S) ℝ} (hC : (Φᵀ * Φ).PosDef) :
    (Φ * (CFC.sqrt (Φᵀ * Φ))⁻¹).IsOrthonormalCols := by
  rw [Matrix.isOrthonormalCols_iff, Matrix.transpose_mul, inv_sqrt_transpose]
  calc (CFC.sqrt (Φᵀ * Φ))⁻¹ * Φᵀ * (Φ * (CFC.sqrt (Φᵀ * Φ))⁻¹)
      = (CFC.sqrt (Φᵀ * Φ))⁻¹ * (Φᵀ * Φ) * (CFC.sqrt (Φᵀ * Φ))⁻¹ := by
        simp only [Matrix.mul_assoc]
    _ = 1 := posDef_inv_sqrt_sandwich hC

private lemma singularValues_mul_orthonormal_le {m n r s : ℕ}
    {Pa : Matrix (Fin m) (Fin r) ℝ} {Pb : Matrix (Fin n) (Fin s) ℝ}
    (hPa : Pa.IsOrthonormalCols) (hPb : Pb.IsOrthonormalCols)
    (M : Matrix (Fin m) (Fin n) ℝ) (k : ℕ) :
    ((Paᵀ * M * Pb).toEuclideanLin).singularValues k ≤ (M.toEuclideanLin).singularValues k := by
  have hPa_norm : ∀ y : EuclideanSpace ℝ (Fin m), ‖Paᵀ.toEuclideanLin y‖ ≤ 1 * ‖y‖ := fun y ↦
    (Matrix.norm_toEuclideanLin_le_spectralNorm Paᵀ y).trans
      (by rw [Matrix.spectralNorm_transpose]
          exact mul_le_mul_of_nonneg_right hPa.spectralNorm_le_one (norm_nonneg y))
  have hPb_norm : ∀ z : EuclideanSpace ℝ (Fin n), ‖Pbᵀ.toEuclideanLin z‖ ≤ 1 * ‖z‖ := fun z ↦
    (Matrix.norm_toEuclideanLin_le_spectralNorm Pbᵀ z).trans
      (by rw [Matrix.spectralNorm_transpose]
          exact mul_le_mul_of_nonneg_right hPb.spectralNorm_le_one (norm_nonneg z))
  have hcomp1 : (Paᵀ * (M * Pb)).toEuclideanLin = Paᵀ.toEuclideanLin ∘ₗ (M * Pb).toEuclideanLin :=
    by simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
  have hcomp2 : (Pbᵀ * Mᵀ).toEuclideanLin = Pbᵀ.toEuclideanLin ∘ₗ Mᵀ.toEuclideanLin := by
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
  calc ((Paᵀ * M * Pb).toEuclideanLin).singularValues k
      = ((Paᵀ.toEuclideanLin ∘ₗ (M * Pb).toEuclideanLin)).singularValues k := by
        rw [Matrix.mul_assoc, hcomp1]
    _ ≤ 1 * ((M * Pb).toEuclideanLin).singularValues k :=
        LinearMap.singularValues_comp_le _ _ hPa_norm k
    _ = ((Pbᵀ.toEuclideanLin ∘ₗ Mᵀ.toEuclideanLin)).singularValues k := by
        rw [one_mul, ← Matrix.singularValue_def, ← Matrix.singularValue_transpose,
          Matrix.transpose_mul, Matrix.singularValue_def, hcomp2]
    _ ≤ 1 * (Mᵀ.toEuclideanLin).singularValues k :=
        LinearMap.singularValues_comp_le _ _ hPb_norm k
    _ = (M.toEuclideanLin).singularValues k := by
        rw [one_mul, ← Matrix.singularValue_def, Matrix.singularValue_transpose,
          Matrix.singularValue_def]

/-- Every singular value of `ccaWhitenedOp Φa Φb` lies in `[0, 1]`. -/
theorem singularValues_ccaWhitenedOp_mem_Icc {N Sa Sb : ℕ}
    {Φa : Matrix (Fin N) (Fin Sa) ℝ} {Φb : Matrix (Fin N) (Fin Sb) ℝ}
    (hCa : (Φaᵀ * Φa).PosDef) (hCb : (Φbᵀ * Φb).PosDef) (k : ℕ) :
    0 ≤ (toEuclideanLin (ccaWhitenedOp Φa Φb)).singularValues k ∧
      (toEuclideanLin (ccaWhitenedOp Φa Φb)).singularValues k ≤ 1 := by
  refine ⟨LinearMap.singularValues_nonneg _ k, ?_⟩
  let Qa := Φa * (CFC.sqrt (Φaᵀ * Φa))⁻¹
  let Qb := Φb * (CFC.sqrt (Φbᵀ * Φb))⁻¹
  have hT : ccaWhitenedOp Φa Φb = Qaᵀ * (1 : Matrix (Fin N) (Fin N) ℝ) * Qb := by
    dsimp only [Qa, Qb]
    rw [Matrix.mul_one, Matrix.transpose_mul, inv_sqrt_transpose, ccaWhitenedOp_def]
    simp only [Matrix.mul_assoc]
  calc (toEuclideanLin (ccaWhitenedOp Φa Φb)).singularValues k
      ≤ (toEuclideanLin (1 : Matrix (Fin N) (Fin N) ℝ)).singularValues k := by
        rw [hT]
        exact singularValues_mul_orthonormal_le (isOrthonormalCols_whitened_features hCa)
          (isOrthonormalCols_whitened_features hCb) 1 k
    _ ≤ 1 := LinearMap.singularValues_le_of_norm_apply_le zero_le_one
        (fun x ↦ by simp [Matrix.toEuclideanLin]) k

private lemma fullSVD_submatrix_isOrthonormalCols {m K : ℕ}
    {Q : Matrix (Fin m) (Fin m) ℝ} (hQ : Q ∈ Matrix.orthogonalGroup (Fin m) ℝ) (hK : K ≤ m) :
    (Q.submatrix id (Fin.castLE hK)).IsOrthonormalCols := by
  rw [Matrix.isOrthonormalCols_iff]
  have hQTQ : Qᵀ * Q = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin m) ℝ).mp hQ
  ext k1 k2
  have h := congrFun (congrFun hQTQ (Fin.castLE hK k1)) (Fin.castLE hK k2)
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq,
    Matrix.one_apply] at h ⊢
  simpa only [(Fin.castLE_injective hK).eq_iff] using h

private lemma isCCADiagFeasible_of_fullSVD {N Sa Sb K : ℕ} (hN : 0 < N)
    {Φa : Matrix (Fin N) (Fin Sa) ℝ} {Φb : Matrix (Fin N) (Fin Sb) ℝ}
    (hCa : (Φaᵀ * Φa).PosDef) (hCb : (Φbᵀ * Φb).PosDef)
    {D_T : Matrix.FullSVD Sa Sb} (hDT : D_T.IsFullSVD (ccaWhitenedOp Φa Φb))
    (hK : K ≤ min Sa Sb) :
    let Wa := Real.sqrt N • ((CFC.sqrt (Φaᵀ * Φa))⁻¹ *
      D_T.U.submatrix id (Fin.castLE (hK.trans (min_le_left Sa Sb))))
    let Wb := Real.sqrt N • ((CFC.sqrt (Φbᵀ * Φb))⁻¹ *
      D_T.V.submatrix id (Fin.castLE (hK.trans (min_le_right Sa Sb))))
    IsCCADiagFeasible Φa Φb Wa Wb ∧
      whitenedCrossCorr (Φa * Wa) (Φb * Wb) =
        Matrix.diagonal (fun k : Fin K ↦ (toEuclideanLin (ccaWhitenedOp Φa Φb)).singularValues k) ∧
      ccaTraceObjective Φa Φb Wa Wb =
        ∑ k : Fin K, (toEuclideanLin (ccaWhitenedOp Φa Φb)).singularValues k := by
  intro Wa Wb
  have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hNsq : Real.sqrt N * Real.sqrt N = (N : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg N)
  rcases (Matrix.FullSVD.isFullSVD_iff D_T _).mp hDT with ⟨hU, hV, _, _, hTeq⟩
  let hKa := hK.trans (min_le_left Sa Sb)
  let hKb := hK.trans (min_le_right Sa Sb)
  let Ua := D_T.U.submatrix id (Fin.castLE hKa)
  let Vb := D_T.V.submatrix id (Fin.castLE hKb)
  have hUTU : D_T.Uᵀ * D_T.U = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin Sa) ℝ).mp hU
  have hVTV : D_T.Vᵀ * D_T.V = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin Sb) ℝ).mp hV
  have hUa : Uaᵀ * Ua = 1 :=
    Matrix.isOrthonormalCols_iff.mp (fullSVD_submatrix_isOrthonormalCols hU hKa)
  have hVb : Vbᵀ * Vb = 1 :=
    Matrix.isOrthonormalCols_iff.mp (fullSVD_submatrix_isOrthonormalCols hV hKb)
  have hWa_whiten : (N : ℝ)⁻¹ • (Waᵀ * (Φaᵀ * Φa) * Wa) = 1 := by
    change (N : ℝ)⁻¹ • ((Real.sqrt N • ((CFC.sqrt (Φaᵀ * Φa))⁻¹ * Ua))ᵀ * (Φaᵀ * Φa) *
      (Real.sqrt N • ((CFC.sqrt (Φaᵀ * Φa))⁻¹ * Ua))) = 1
    rw [Matrix.transpose_smul, Matrix.transpose_mul, inv_sqrt_transpose,
      Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul,
      mul_assoc, hNsq, inv_mul_cancel₀ hNr, one_smul]
    calc Uaᵀ * (CFC.sqrt (Φaᵀ * Φa))⁻¹ * (Φaᵀ * Φa) * ((CFC.sqrt (Φaᵀ * Φa))⁻¹ * Ua)
        = Uaᵀ * ((CFC.sqrt (Φaᵀ * Φa))⁻¹ * (Φaᵀ * Φa) * (CFC.sqrt (Φaᵀ * Φa))⁻¹) * Ua := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [posDef_inv_sqrt_sandwich hCa, Matrix.mul_one, hUa]
  have hWb_whiten : (N : ℝ)⁻¹ • (Wbᵀ * (Φbᵀ * Φb) * Wb) = 1 := by
    change (N : ℝ)⁻¹ • ((Real.sqrt N • ((CFC.sqrt (Φbᵀ * Φb))⁻¹ * Vb))ᵀ * (Φbᵀ * Φb) *
      (Real.sqrt N • ((CFC.sqrt (Φbᵀ * Φb))⁻¹ * Vb))) = 1
    rw [Matrix.transpose_smul, Matrix.transpose_mul, inv_sqrt_transpose,
      Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul,
      mul_assoc, hNsq, inv_mul_cancel₀ hNr, one_smul]
    calc Vbᵀ * (CFC.sqrt (Φbᵀ * Φb))⁻¹ * (Φbᵀ * Φb) * ((CFC.sqrt (Φbᵀ * Φb))⁻¹ * Vb)
        = Vbᵀ * ((CFC.sqrt (Φbᵀ * Φb))⁻¹ * (Φbᵀ * Φb) * (CFC.sqrt (Φbᵀ * Φb))⁻¹) * Vb := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [posDef_inv_sqrt_sandwich hCb, Matrix.mul_one, hVb]
  have hsandwich : Uaᵀ * ccaWhitenedOp Φa Φb * Vb =
      Matrix.diagonal
        (fun k : Fin K ↦ (toEuclideanLin (ccaWhitenedOp Φa Φb)).singularValues k) := by
    have hmid : D_T.Uᵀ * ccaWhitenedOp Φa Φb * D_T.V = D_T.sigmaMatrix := by
      rw [hTeq, Matrix.FullSVD.eval_def]
      calc D_T.Uᵀ * (D_T.U * D_T.sigmaMatrix * D_T.Vᵀ) * D_T.V
          = (D_T.Uᵀ * D_T.U) * D_T.sigmaMatrix * (D_T.Vᵀ * D_T.V) := by
            simp only [Matrix.mul_assoc]
        _ = D_T.sigmaMatrix := by rw [hUTU, hVTV, Matrix.one_mul, Matrix.mul_one]
    have hsub : Uaᵀ * ccaWhitenedOp Φa Φb * Vb =
        (D_T.Uᵀ * ccaWhitenedOp Φa Φb * D_T.V).submatrix (Fin.castLE hKa) (Fin.castLE hKb) := by
      ext k1 k2
      simp only [Ua, Vb, Matrix.submatrix_apply, Matrix.mul_apply, Matrix.transpose_apply, id_eq]
    rw [hsub, hmid]
    ext k1 k2
    rw [Matrix.submatrix_apply, Matrix.FullSVD.sigmaMatrix_apply, Matrix.diagonal_apply]
    by_cases hk : k1 = k2
    · subst hk
      simp only [Fin.val_castLE, ↓reduceDIte, ↓reduceIte]
      exact hDT.singularValues_eq ⟨k1.1, lt_of_lt_of_le k1.2 hK⟩
    · have hval : (k1 : ℕ) ≠ (k2 : ℕ) := fun h ↦ hk (Fin.ext h)
      simp [hk, hval]
  have hcross_raw : Waᵀ * (Φaᵀ * Φb) * Wb =
      (N : ℝ) • Matrix.diagonal
        (fun k : Fin K ↦ (toEuclideanLin (ccaWhitenedOp Φa Φb)).singularValues k) := by
    change (Real.sqrt N • ((CFC.sqrt (Φaᵀ * Φa))⁻¹ * Ua))ᵀ * (Φaᵀ * Φb) *
      (Real.sqrt N • ((CFC.sqrt (Φbᵀ * Φb))⁻¹ * Vb)) = _
    rw [Matrix.transpose_smul, Matrix.transpose_mul, inv_sqrt_transpose,
      Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hNsq]
    congr 1
    calc Uaᵀ * (CFC.sqrt (Φaᵀ * Φa))⁻¹ * (Φaᵀ * Φb) * ((CFC.sqrt (Φbᵀ * Φb))⁻¹ * Vb)
        = Uaᵀ * ccaWhitenedOp Φa Φb * Vb := by
          rw [ccaWhitenedOp_def]; simp only [Matrix.mul_assoc]
      _ = _ := hsandwich
  have hcross : whitenedCrossCorr (Φa * Wa) (Φb * Wb) =
      Matrix.diagonal (fun k : Fin K ↦ (toEuclideanLin (ccaWhitenedOp Φa Φb)).singularValues k) :=
    by
    rw [whitenedCrossCorr_def, Matrix.transpose_mul]
    have hassoc : Waᵀ * Φaᵀ * (Φb * Wb) = Waᵀ * (Φaᵀ * Φb) * Wb := by
      simp only [Matrix.mul_assoc]
    rw [hassoc, hcross_raw, smul_smul, inv_mul_cancel₀ hNr, one_smul]
  have hdiag : (Waᵀ * (Φaᵀ * Φb) * Wb).IsDiag := by
    rw [hcross_raw]; intro i j hij; simp [hij]
  have htrace : ccaTraceObjective Φa Φb Wa Wb =
      ∑ k : Fin K, (toEuclideanLin (ccaWhitenedOp Φa Φb)).singularValues k := by
    rw [ccaTraceObjective_def, hcross_raw, Matrix.trace_smul, Matrix.trace_diagonal, smul_eq_mul,
      ← mul_assoc, inv_mul_cancel₀ hNr, one_mul]
  exact ⟨(isCCADiagFeasible_iff Φa Φb Wa Wb).mpr
    ⟨(isCCAWhitened_iff Φa Φb Wa Wb).mpr ⟨hWa_whiten, hWb_whiten⟩, hdiag⟩, hcross, htrace⟩

/-- The top-`K` SVD weights `(ccaOptimalWa, ccaOptimalWb)` satisfy `IsCCADiagFeasible`, diagonalize
the whitened cross-correlation into the top-`K` singular values of `ccaWhitenedOp Φa Φb`, and
achieve CCA trace `∑ k : Fin K, σ_k(T)`. -/
theorem isCCADiagFeasible_ccaOptimal {N Sa Sb K : ℕ} (hN : 0 < N)
    {Φa : Matrix (Fin N) (Fin Sa) ℝ} {Φb : Matrix (Fin N) (Fin Sb) ℝ}
    (hCa : (Φaᵀ * Φa).PosDef) (hCb : (Φbᵀ * Φb).PosDef) (hK : K ≤ min Sa Sb) :
    IsCCADiagFeasible Φa Φb (ccaOptimalWa Φa Φb hK) (ccaOptimalWb Φa Φb hK) ∧
      whitenedCrossCorr (Φa * ccaOptimalWa Φa Φb hK) (Φb * ccaOptimalWb Φa Φb hK) =
        Matrix.diagonal
          (fun k : Fin K ↦ (toEuclideanLin (ccaWhitenedOp Φa Φb)).singularValues k) ∧
      ccaTraceObjective Φa Φb (ccaOptimalWa Φa Φb hK) (ccaOptimalWb Φa Φb hK) =
        ∑ k : Fin K, (toEuclideanLin (ccaWhitenedOp Φa Φb)).singularValues k := by
  rw [ccaOptimalWa_def, ccaOptimalWb_def]
  exact isCCADiagFeasible_of_fullSVD hN hCa hCb (Matrix.isFullSVD_canonicalFullSVD _) hK

private lemma whitenedCrossCorr_eq_orthonormal_sandwich {N Sa Sb K : ℕ} (hN : 0 < N)
    {Φa : Matrix (Fin N) (Fin Sa) ℝ} {Φb : Matrix (Fin N) (Fin Sb) ℝ}
    (hCa : (Φaᵀ * Φa).PosDef) (hCb : (Φbᵀ * Φb).PosDef)
    {Wa : Matrix (Fin Sa) (Fin K) ℝ} {Wb : Matrix (Fin Sb) (Fin K) ℝ}
    (hW : IsCCAWhitened Φa Φb Wa Wb) :
    ∃ (Pa : Matrix (Fin Sa) (Fin K) ℝ) (Pb : Matrix (Fin Sb) (Fin K) ℝ),
      Pa.IsOrthonormalCols ∧ Pb.IsOrthonormalCols ∧
        whitenedCrossCorr (Φa * Wa) (Φb * Wb) = Paᵀ * ccaWhitenedOp Φa Φb * Pb := by
  rcases (isCCAWhitened_iff Φa Φb Wa Wb).mp hW with ⟨hWa, hWb⟩
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hsq_inv : (Real.sqrt N)⁻¹ * (Real.sqrt N)⁻¹ = (N : ℝ)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt hNpos.le]
  let Pa : Matrix (Fin Sa) (Fin K) ℝ := (Real.sqrt N)⁻¹ • (CFC.sqrt (Φaᵀ * Φa) * Wa)
  let Pb : Matrix (Fin Sb) (Fin K) ℝ := (Real.sqrt N)⁻¹ • (CFC.sqrt (Φbᵀ * Φb) * Wb)
  have hPa : Pa.IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff]
    change ((Real.sqrt N)⁻¹ • (CFC.sqrt (Φaᵀ * Φa) * Wa))ᵀ *
      ((Real.sqrt N)⁻¹ • (CFC.sqrt (Φaᵀ * Φa) * Wa)) = 1
    rw [Matrix.transpose_smul, Matrix.transpose_mul, sqrt_transpose,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, hsq_inv]
    have hsq : CFC.sqrt (Φaᵀ * Φa) * CFC.sqrt (Φaᵀ * Φa) = Φaᵀ * Φa :=
      CFC.sqrt_mul_sqrt_self _ hCa.posSemidef.nonneg
    have hassoc : Waᵀ * CFC.sqrt (Φaᵀ * Φa) * (CFC.sqrt (Φaᵀ * Φa) * Wa) =
        Waᵀ * (Φaᵀ * Φa) * Wa := by
      calc Waᵀ * CFC.sqrt (Φaᵀ * Φa) * (CFC.sqrt (Φaᵀ * Φa) * Wa)
          = Waᵀ * (CFC.sqrt (Φaᵀ * Φa) * CFC.sqrt (Φaᵀ * Φa)) * Wa := by
            simp only [Matrix.mul_assoc]
        _ = Waᵀ * (Φaᵀ * Φa) * Wa := by rw [hsq]
    rw [hassoc, hWa]
  have hPb : Pb.IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff]
    change ((Real.sqrt N)⁻¹ • (CFC.sqrt (Φbᵀ * Φb) * Wb))ᵀ *
      ((Real.sqrt N)⁻¹ • (CFC.sqrt (Φbᵀ * Φb) * Wb)) = 1
    rw [Matrix.transpose_smul, Matrix.transpose_mul, sqrt_transpose,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, hsq_inv]
    have hsq : CFC.sqrt (Φbᵀ * Φb) * CFC.sqrt (Φbᵀ * Φb) = Φbᵀ * Φb :=
      CFC.sqrt_mul_sqrt_self _ hCb.posSemidef.nonneg
    have hassoc : Wbᵀ * CFC.sqrt (Φbᵀ * Φb) * (CFC.sqrt (Φbᵀ * Φb) * Wb) =
        Wbᵀ * (Φbᵀ * Φb) * Wb := by
      calc Wbᵀ * CFC.sqrt (Φbᵀ * Φb) * (CFC.sqrt (Φbᵀ * Φb) * Wb)
          = Wbᵀ * (CFC.sqrt (Φbᵀ * Φb) * CFC.sqrt (Φbᵀ * Φb)) * Wb := by
            simp only [Matrix.mul_assoc]
        _ = Wbᵀ * (Φbᵀ * Φb) * Wb := by rw [hsq]
    rw [hassoc, hWb]
  refine ⟨Pa, Pb, hPa, hPb, ?_⟩
  change whitenedCrossCorr (Φa * Wa) (Φb * Wb) =
    ((Real.sqrt N)⁻¹ • (CFC.sqrt (Φaᵀ * Φa) * Wa))ᵀ * ccaWhitenedOp Φa Φb *
      ((Real.sqrt N)⁻¹ • (CFC.sqrt (Φbᵀ * Φb) * Wb))
  rw [whitenedCrossCorr_def, ccaWhitenedOp_def, Matrix.transpose_mul, Matrix.transpose_smul,
    Matrix.transpose_mul, sqrt_transpose, Matrix.smul_mul, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, hsq_inv]
  congr 1
  symm
  calc Waᵀ * CFC.sqrt (Φaᵀ * Φa) *
        ((CFC.sqrt (Φaᵀ * Φa))⁻¹ * (Φaᵀ * Φb) * (CFC.sqrt (Φbᵀ * Φb))⁻¹) *
        (CFC.sqrt (Φbᵀ * Φb) * Wb)
      = Waᵀ * (CFC.sqrt (Φaᵀ * Φa) * (CFC.sqrt (Φaᵀ * Φa))⁻¹) * (Φaᵀ * Φb) *
          ((CFC.sqrt (Φbᵀ * Φb))⁻¹ * CFC.sqrt (Φbᵀ * Φb)) * Wb := by
        simp only [Matrix.mul_assoc]
    _ = Waᵀ * Φaᵀ * (Φb * Wb) := by
        rw [posDef_sqrt_mul_inv hCa, posDef_inv_mul_sqrt hCb]
        simp [Matrix.mul_assoc]

private lemma trace_le_sum_singularValues {K : ℕ} (C : Matrix (Fin K) (Fin K) ℝ) :
    C.trace ≤ ∑ k : Fin K, (toEuclideanLin C).singularValues k := by
  let b := EuclideanSpace.basisFun (Fin K) ℝ
  have htr : C.trace = ∑ k : Fin K, RCLike.re ⟪b k, C.toEuclideanLin (b k)⟫_ℝ := by
    rw [Matrix.trace]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [b, EuclideanSpace.basisFun_apply, Matrix.toEuclideanLin, PiLp.inner_apply,
      Matrix.mulVec, dotProduct, Pi.single_apply]
  rw [htr]
  have hky := LinearMap.sum_re_inner_apply_le_kyFanSum C.toEuclideanLin b b
    b.orthonormal b.orthonormal
  rw [Fintype.card_fin, LinearMap.kyFanSum_def, ← Fin.sum_univ_eq_sum_range] at hky
  exact hky

/-- **CCA Global Variational Maximization**: for every whitened projection pair `(Wa, Wb)`
satisfying `IsCCAWhitened Φa Φb Wa Wb`, the CCA trace objective is bounded above by the top-`K`
singular-value sum achieved at `(ccaOptimalWa, ccaOptimalWb)`. -/
theorem ccaTraceObjective_le_ccaOptimal {N Sa Sb K : ℕ} (hN : 0 < N)
    {Φa : Matrix (Fin N) (Fin Sa) ℝ} {Φb : Matrix (Fin N) (Fin Sb) ℝ}
    (hCa : (Φaᵀ * Φa).PosDef) (hCb : (Φbᵀ * Φb).PosDef) (hK : K ≤ min Sa Sb)
    {Wa : Matrix (Fin Sa) (Fin K) ℝ} {Wb : Matrix (Fin Sb) (Fin K) ℝ}
    (hW : IsCCAWhitened Φa Φb Wa Wb) :
    ccaTraceObjective Φa Φb Wa Wb ≤
      ccaTraceObjective Φa Φb (ccaOptimalWa Φa Φb hK) (ccaOptimalWb Φa Φb hK) := by
  obtain ⟨Pa, Pb, hPa, hPb, hCeq⟩ := whitenedCrossCorr_eq_orthonormal_sandwich hN hCa hCb hW
  have htr_eq : ccaTraceObjective Φa Φb Wa Wb =
      (whitenedCrossCorr (Φa * Wa) (Φb * Wb)).trace := by
    rw [ccaTraceObjective_def, whitenedCrossCorr_def, Matrix.trace_smul, smul_eq_mul,
      Matrix.transpose_mul]
    simp only [Matrix.mul_assoc]
  rw [htr_eq, (isCCADiagFeasible_ccaOptimal hN hCa hCb hK).2.2]
  calc (whitenedCrossCorr (Φa * Wa) (Φb * Wb)).trace
      ≤ ∑ k : Fin K, (toEuclideanLin (whitenedCrossCorr (Φa * Wa) (Φb * Wb))).singularValues k :=
        trace_le_sum_singularValues _
    _ ≤ ∑ k : Fin K, (toEuclideanLin (ccaWhitenedOp Φa Φb)).singularValues k := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        rw [hCeq]
        exact singularValues_mul_orthonormal_le hPa hPb (ccaWhitenedOp Φa Φb) k

private lemma diag_singularValues_perm {K : ℕ} {C : Matrix (Fin K) (Fin K) ℝ} (hC : C.IsDiag) :
    ∃ π : Equiv.Perm (Fin K),
      ∀ k : Fin K, |C (π k) (π k)| = (toEuclideanLin C).singularValues k := by
  let d : Fin K → ℝ := fun k ↦ C k k
  let π : Equiv.Perm (Fin K) := Tuple.sortDesc (fun k ↦ ‖d k‖)
  have hCD : C = Matrix.diagonal d := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [d]
    · rw [hC hij, Matrix.diagonal_apply_ne _ hij]
  refine ⟨π, fun k ↦ ?_⟩
  let b := EuclideanSpace.basisFun (Fin K) ℝ
  have hlin : C.toEuclideanLin = Matrix.toLin b.toBasis b.toBasis (Matrix.diagonal d) := by
    rw [hCD, Matrix.toEuclideanLin_eq_toLin_orthonormal]
  have hant : Antitone (fun j ↦ ‖d (π j)‖) := Tuple.antitone_sortDesc (fun j ↦ ‖d j‖)
  rw [hlin, Matrix.singularValues_toLin_diagonal b d π hant k, Real.norm_eq_abs]

/-- **BarlowTwins Global Minimization over Diagonal CCA-Feasible Weights**: for every `α : ℝ`
(in particular every `0 < α`) and every `(Wa, Wb)` satisfying `IsCCADiagFeasible Φa Φb Wa Wb`,
`(ccaOptimalWa, ccaOptimalWb)` achieves the global minimum of `barlowTwinsLoss α`. -/
theorem barlowTwinsLoss_ccaOptimal_le_of_diag {N Sa Sb K : ℕ} (hN : 0 < N)
    {Φa : Matrix (Fin N) (Fin Sa) ℝ} {Φb : Matrix (Fin N) (Fin Sb) ℝ}
    (hCa : (Φaᵀ * Φa).PosDef) (hCb : (Φbᵀ * Φb).PosDef) (hK : K ≤ min Sa Sb) (α : ℝ)
    {Wa : Matrix (Fin Sa) (Fin K) ℝ} {Wb : Matrix (Fin Sb) (Fin K) ℝ}
    (hW : IsCCADiagFeasible Φa Φb Wa Wb) :
    barlowTwinsLoss α
        (whitenedCrossCorr (Φa * ccaOptimalWa Φa Φb hK) (Φb * ccaOptimalWb Φa Φb hK)) ≤
      barlowTwinsLoss α (whitenedCrossCorr (Φa * Wa) (Φb * Wb)) := by
  rcases (isCCADiagFeasible_iff Φa Φb Wa Wb).mp hW with ⟨hWhiten, hDiagRaw⟩
  let C := whitenedCrossCorr (Φa * Wa) (Φb * Wb)
  have hCDiag : C.IsDiag := by
    intro i j hij
    dsimp only [C]
    rw [whitenedCrossCorr_def, Matrix.transpose_mul, Matrix.smul_apply, smul_eq_mul]
    have hassoc : Waᵀ * Φaᵀ * (Φb * Wb) = Waᵀ * (Φaᵀ * Φb) * Wb := by simp only [Matrix.mul_assoc]
    rw [hassoc, hDiagRaw hij, mul_zero]
  rw [(isCCADiagFeasible_ccaOptimal hN hCa hCb hK).2.1,
    barlowTwinsLoss_of_isDiag α (Matrix.isDiag_diagonal _)]
  change _ ≤ barlowTwinsLoss α C
  rw [barlowTwinsLoss_of_isDiag α hCDiag]
  obtain ⟨Pa, Pb, hPa, hPb, hCeq⟩ := whitenedCrossCorr_eq_orthonormal_sandwich hN hCa hCb hWhiten
  obtain ⟨π, hπ⟩ := diag_singularValues_perm hCDiag
  rw [← Equiv.sum_comp π (fun k ↦ (C k k - 1) ^ 2)]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  rw [Matrix.diagonal_apply_eq]
  have hT_le_one := (singularValues_ccaWhitenedOp_mem_Icc hCa hCb k).2
  have hC_le_T : (toEuclideanLin C).singularValues k ≤
      (toEuclideanLin (ccaWhitenedOp Φa Φb)).singularValues k := by
    dsimp only [C]; rw [hCeq]
    exact singularValues_mul_orthonormal_le hPa hPb (ccaWhitenedOp Φa Φb) k
  have h_entry_le : C (π k) (π k) ≤ |C (π k) (π k)| := le_abs_self _
  rw [hπ k] at h_entry_le
  nlinarith

/-- **Unconditional BarlowTwins Global Minimization for `1 ≤ α`**: over ALL whitened projections
`IsCCAWhitened Φa Φb Wa Wb` (without assuming diagonal cross-correlation!), `(ccaOptimalWa,
ccaOptimalWb)` globally minimizes `barlowTwinsLoss α` whenever `1 ≤ α`. -/
theorem barlowTwinsLoss_ccaOptimal_le_of_one_le {N Sa Sb K : ℕ} (hN : 0 < N)
    {Φa : Matrix (Fin N) (Fin Sa) ℝ} {Φb : Matrix (Fin N) (Fin Sb) ℝ}
    (hCa : (Φaᵀ * Φa).PosDef) (hCb : (Φbᵀ * Φb).PosDef) (hK : K ≤ min Sa Sb)
    {α : ℝ} (hα : 1 ≤ α)
    {Wa : Matrix (Fin Sa) (Fin K) ℝ} {Wb : Matrix (Fin Sb) (Fin K) ℝ}
    (hW : IsCCAWhitened Φa Φb Wa Wb) :
    barlowTwinsLoss α
        (whitenedCrossCorr (Φa * ccaOptimalWa Φa Φb hK) (Φb * ccaOptimalWb Φa Φb hK)) ≤
      barlowTwinsLoss α (whitenedCrossCorr (Φa * Wa) (Φb * Wb)) := by
  let C := whitenedCrossCorr (Φa * Wa) (Φb * Wb)
  obtain ⟨Pa, Pb, hPa, hPb, hCeq⟩ := whitenedCrossCorr_eq_orthonormal_sandwich hN hCa hCb hW
  have hC_frob : ∑ i : Fin K, ∑ j : Fin K, C i j ^ 2 =
      ∑ k : Fin K, (toEuclideanLin C).singularValues k ^ 2 := by
    have hthin := Matrix.isOrderedThinSVD_canonicalThinSVD C
    rw [← hthin.1.sum_sq_eq_sum_sq_entries]
    let e : Fin (min K K) ≃ Fin K := (Fin.castOrderIso (min_self K)).toEquiv
    rw [← Equiv.sum_comp e.symm (fun r ↦ (Matrix.canonicalThinSVD C).s r ^ 2)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hthin.singularValues_eq (e.symm k)]; rfl
  have h1_expand : ‖C - 1‖ ^ 2 =
      (∑ i : Fin K, ∑ j : Fin K, C i j ^ 2) - 2 * C.trace + (K : ℝ) := by
    rw [frobenius_norm_sq_real]
    have hrow : ∀ i : Fin K, ∑ j : Fin K, (C - 1) i j ^ 2 =
        (∑ j : Fin K, C i j ^ 2) - 2 * C i i + 1 := by
      intro i
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
        ← Finset.add_sum_erase _ (fun j ↦ C i j ^ 2) (Finset.mem_univ i)]
      have hoff : ∑ x ∈ Finset.univ.erase i, (C - 1) i x ^ 2 =
          ∑ x ∈ Finset.univ.erase i, C i x ^ 2 :=
        Finset.sum_congr rfl fun j hj ↦ by simp [(Finset.ne_of_mem_erase hj).symm]
      rw [hoff]; simp only [Matrix.sub_apply, Matrix.one_apply_eq]; ring
    simp_rw [hrow, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    simp [Matrix.trace]
  have htr_le : C.trace ≤ ∑ k : Fin K, (toEuclideanLin C).singularValues k :=
    trace_le_sum_singularValues C
  have hstar : barlowTwinsLoss α
      (whitenedCrossCorr (Φa * ccaOptimalWa Φa Φb hK) (Φb * ccaOptimalWb Φa Φb hK)) =
      ∑ k : Fin K, ((toEuclideanLin (ccaWhitenedOp Φa Φb)).singularValues k - 1) ^ 2 := by
    rw [(isCCADiagFeasible_ccaOptimal hN hCa hCb hK).2.1,
      barlowTwinsLoss_of_isDiag α (Matrix.isDiag_diagonal _)]
    simp
  calc barlowTwinsLoss α
        (whitenedCrossCorr (Φa * ccaOptimalWa Φa Φb hK) (Φb * ccaOptimalWb Φa Φb hK))
      = ∑ k : Fin K, ((toEuclideanLin (ccaWhitenedOp Φa Φb)).singularValues k - 1) ^ 2 := hstar
    _ ≤ ∑ k : Fin K, ((toEuclideanLin C).singularValues k - 1) ^ 2 := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        have hT_le_one := (singularValues_ccaWhitenedOp_mem_Icc hCa hCb k).2
        have hC_le_T : (toEuclideanLin C).singularValues k ≤
            (toEuclideanLin (ccaWhitenedOp Φa Φb)).singularValues k := by
          dsimp only [C]; rw [hCeq]
          exact singularValues_mul_orthonormal_le hPa hPb (ccaWhitenedOp Φa Φb) k
        nlinarith [LinearMap.singularValues_nonneg C.toEuclideanLin k]
    _ = (∑ k : Fin K, (toEuclideanLin C).singularValues k ^ 2) -
          2 * (∑ k : Fin K, (toEuclideanLin C).singularValues k) + (K : ℝ) := by
        have hterm : ∀ k : Fin K, ((toEuclideanLin C).singularValues k - 1) ^ 2 =
            (toEuclideanLin C).singularValues k ^ 2 -
              2 * (toEuclideanLin C).singularValues k + 1 := fun _ ↦ by ring
        simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
        simp
    _ ≤ (∑ i : Fin K, ∑ j : Fin K, C i j ^ 2) - 2 * C.trace + (K : ℝ) := by rw [hC_frob]; linarith
    _ = barlowTwinsLoss 1 C := by rw [← h1_expand, barlowTwinsLoss_one_eq_frobenius_norm_sq]
    _ ≤ barlowTwinsLoss α C := barlowTwinsLoss_mono hα C

/-- **Rank Collapse of Optimal BarlowTwins Cross-Correlation**: the optimal whitened
cross-correlation matrix has rank `min K (Φaᵀ * Φb).rank`. -/
theorem rank_whitenedCrossCorr_ccaOptimal {N Sa Sb K : ℕ} (hN : 0 < N)
    {Φa : Matrix (Fin N) (Fin Sa) ℝ} {Φb : Matrix (Fin N) (Fin Sb) ℝ}
    (hCa : (Φaᵀ * Φa).PosDef) (hCb : (Φbᵀ * Φb).PosDef) (hK : K ≤ min Sa Sb) :
    (whitenedCrossCorr (Φa * ccaOptimalWa Φa Φb hK) (Φb * ccaOptimalWb Φa Φb hK)).rank =
      min K (Φaᵀ * Φb).rank := by
  let T := ccaWhitenedOp Φa Φb
  rw [(isCCADiagFeasible_ccaOptimal hN hCa hCb hK).2.1, Matrix.rank_diagonal]
  have hTrank : T.rank = (Φaᵀ * Φb).rank := by
    dsimp only [T]
    rw [ccaWhitenedOp_def]
    apply le_antisymm
    · exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
    · have hrec : Φaᵀ * Φb =
          CFC.sqrt (Φaᵀ * Φa) * ((CFC.sqrt (Φaᵀ * Φa))⁻¹ * (Φaᵀ * Φb) *
            (CFC.sqrt (Φbᵀ * Φb))⁻¹) * CFC.sqrt (Φbᵀ * Φb) := by
        calc Φaᵀ * Φb
            = (1 : Matrix (Fin Sa) (Fin Sa) ℝ) * (Φaᵀ * Φb) *
                (1 : Matrix (Fin Sb) (Fin Sb) ℝ) := by simp
          _ = (CFC.sqrt (Φaᵀ * Φa) * (CFC.sqrt (Φaᵀ * Φa))⁻¹) * (Φaᵀ * Φb) *
                ((CFC.sqrt (Φbᵀ * Φb))⁻¹ * CFC.sqrt (Φbᵀ * Φb)) := by
              rw [posDef_sqrt_mul_inv hCa, posDef_inv_mul_sqrt hCb]
          _ = _ := by simp only [Matrix.mul_assoc]
      conv_lhs => rw [hrec]
      exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  have hcard : Fintype.card {k : Fin K // (toEuclideanLin T).singularValues k ≠ 0} =
      min K T.rank := by
    rw [Fintype.card_subtype]
    have hfilter : (Finset.univ.filter fun k : Fin K ↦ (toEuclideanLin T).singularValues k ≠ 0) =
        Finset.univ.filter fun k : Fin K ↦ (k : ℕ) < T.rank := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hnonneg : 0 ≤ (toEuclideanLin T).singularValues k :=
        LinearMap.singularValues_nonneg _ k
      have hpos_iff : (toEuclideanLin T).singularValues k ≠ 0 ↔
          0 < (toEuclideanLin T).singularValues k :=
        ⟨fun hne ↦ lt_of_le_of_ne hnonneg hne.symm, ne_of_gt⟩
      rw [hpos_iff, ← Matrix.singularValue_def, Matrix.singularValue_pos_iff]
    rw [hfilter, ← Finset.card_range (min K T.rank)]
    refine Finset.card_bij (fun (k : Fin K) _ ↦ (k : ℕ)) ?_ (fun _ _ _ _ h ↦ Fin.ext h) ?_
    · intro k hk
      exact Finset.mem_range.mpr (lt_min k.2 (Finset.mem_filter.mp hk).2)
    · intro m hm
      rcases lt_min_iff.mp (Finset.mem_range.mp hm) with ⟨hmK, hmR⟩
      exact ⟨⟨m, hmK⟩, by simp [hmR], rfl⟩
  rw [hcard, hTrank]

/-- In the linear regime where `Xa, X : Matrix (Fin N) (Fin D) ℝ` have input width `D` and
`Xb = G * X` is paired through a relation matrix `G`, the optimal cross-correlation rank satisfies
`rank ≤ min K (min D G.rank)`. -/
theorem rank_whitenedCrossCorr_linear_pair_le {N D K : ℕ} (hN : 0 < N)
    {Xa X : Matrix (Fin N) (Fin D) ℝ} {G : Matrix (Fin N) (Fin N) ℝ}
    (hCa : (Xaᵀ * Xa).PosDef) (hCb : ((G * X)ᵀ * (G * X)).PosDef) (hK : K ≤ min D D) :
    (whitenedCrossCorr (Xa * ccaOptimalWa Xa (G * X) hK)
      ((G * X) * ccaOptimalWb Xa (G * X) hK)).rank ≤ min K (min D G.rank) := by
  rw [rank_whitenedCrossCorr_ccaOptimal hN hCa hCb hK]
  refine min_le_min_left K (le_min ?_ ?_)
  · calc (Xaᵀ * (G * X)).rank ≤ Xaᵀ.rank := Matrix.rank_mul_le_left _ _
      _ = Xa.rank := Matrix.rank_transpose Xa
      _ ≤ D := by simpa using Matrix.rank_le_width Xa
  · exact (Matrix.rank_mul_le_right _ _).trans (Matrix.rank_mul_le_left _ _)

/-- **Nonlinear Featurizer Rank Counterexample (`N = 2, D = 1, S = 2, K = 2`)**: for `1`-dimensional
inputs `Xa = !![0; 1]` and positive-pair swap `G = !![0, 1; 1, 0]` (`IsSymmetricGraph G`,
`G.rank = 2`), the nonlinear feature map `φ(v) = ![1 - v_0, v_0]` produces `Φa = 1` and `Φb = G`
whose optimal BarlowTwins cross-correlation has rank `2 > 1 = min K (min D G.rank)`. -/
theorem barlowTwins_nonlinear_rank_gt_input_dim_counterexample :
    ∃ (Xa : Matrix (Fin 2) (Fin 1) ℝ) (G : Matrix (Fin 2) (Fin 2) ℝ)
      (φ : (Fin 1 → ℝ) → (Fin 2 → ℝ)),
      let Xb := G * Xa
      let Φa := Matrix.of fun i s ↦ φ (Xa i) s
      let Φb := Matrix.of fun i s ↦ φ (Xb i) s
      IsSymmetricGraph G ∧ (Φaᵀ * Φa).PosDef ∧ (Φbᵀ * Φb).PosDef ∧
        (whitenedCrossCorr (Φa * ccaOptimalWa Φa Φb le_rfl)
          (Φb * ccaOptimalWb Φa Φb le_rfl)).rank = 2 ∧
        min 2 (min 1 G.rank) = 1 := by
  let Xa : Matrix (Fin 2) (Fin 1) ℝ := !![0; 1]
  let G : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]
  let φ : (Fin 1 → ℝ) → (Fin 2 → ℝ) := fun v ↦ ![1 - v 0, v 0]
  refine ⟨Xa, G, φ, ?_⟩
  dsimp only
  let Φa : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i s ↦ φ (Xa i) s
  let Φb : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i s ↦ φ ((G * Xa) i) s
  have hΦa : Φa = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [Φa, Xa, φ]
  have hΦb : Φb = G := by ext i j; fin_cases i <;> fin_cases j <;> simp [Φb, Xa, G, φ]
  have hGSymm : IsSymmetricGraph G := by
    rw [isSymmetricGraph_iff, isZeroDiagNonneg_iff]
    exact ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [G],
      fun i ↦ by fin_cases i <;> simp [G],
      fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [G]⟩
  have hG2 : G * G = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [G, Matrix.mul_apply]
  have hGrank : G.rank = 2 := by
    have hinj : Function.Injective G.mulVec := fun u v huv ↦ by
      simpa [Matrix.mulVec_mulVec, hG2] using congrArg G.mulVec huv
    simpa using (Matrix.rank_eq_card_iff_mulVec_injective G).mpr hinj
  have hCa : (Φaᵀ * Φa).PosDef := by
    rw [hΦa, Matrix.transpose_one, Matrix.one_mul]; exact Matrix.PosDef.one
  have hCb : (Φbᵀ * Φb).PosDef := by
    rw [hΦb, ((isSymmetricGraph_iff G).mp hGSymm).1.eq, hG2]; exact Matrix.PosDef.one
  refine ⟨hGSymm, hCa, hCb, ?_, by omega⟩
  rw [rank_whitenedCrossCorr_ccaOptimal (by decide) hCa hCb le_rfl, hΦa, hΦb,
    Matrix.transpose_one, Matrix.one_mul, hGrank]
  decide

/-! ### 4. Linear CCA Eigenvectors, Weight Sharing, and Supervised LDA -/

/-- **Linear CCA Eigenvector Characterization**: the columns of `ccaOptimalWa Xa Xb hK` are
eigenvectors of `(Xaᵀ * Xa)⁻¹ * (Xaᵀ * Xb) * (Xbᵀ * Xb)⁻¹ * (Xbᵀ * Xa)` with eigenvalues equal
to the squared top-`K` canonical correlations `σ_k(T) ^ 2`. -/
theorem ccaOptimalWa_mul_eigenvalues {N Da Db K : ℕ}
    {Xa : Matrix (Fin N) (Fin Da) ℝ} {Xb : Matrix (Fin N) (Fin Db) ℝ}
    (hCa : (Xaᵀ * Xa).PosDef) (hCb : (Xbᵀ * Xb).PosDef) (hK : K ≤ min Da Db) :
    ((Xaᵀ * Xa)⁻¹ * (Xaᵀ * Xb) * (Xbᵀ * Xb)⁻¹ * (Xbᵀ * Xa)) * ccaOptimalWa Xa Xb hK =
      ccaOptimalWa Xa Xb hK *
        Matrix.diagonal
          (fun k : Fin K ↦ (toEuclideanLin (ccaWhitenedOp Xa Xb)).singularValues k ^ 2) := by
  let T := ccaWhitenedOp Xa Xb
  let D_T := Matrix.canonicalFullSVD T
  have hDT : D_T.IsFullSVD T := Matrix.isFullSVD_canonicalFullSVD T
  have hThin : D_T.toThin.IsOrderedThinSVD T := hDT.toOrderedThinSVD
  let hKa := hK.trans (min_le_left Da Db)
  let Ua := D_T.U.submatrix id (Fin.castLE hKa)
  have hTTT_Ua : T * Tᵀ * Ua =
      Ua * Matrix.diagonal (fun k : Fin K ↦ (toEuclideanLin T).singularValues k ^ 2) := by
    ext i k
    rw [Matrix.mul_diagonal]
    let k' : Fin (min Da Db) := Fin.castLE hK k
    have hcol := congrFun (hThin.1.mul_transpose_mulVec_col_U k') i
    have hUeq : (fun r ↦ D_T.toThin.U r k') = fun r ↦ Ua r k := by
      ext r; simp [Ua, Matrix.FullSVD.toThin_U, k']
    have hseq : D_T.toThin.s k' = (toEuclideanLin T).singularValues k := by
      simpa [Matrix.FullSVD.toThin_s, k'] using hDT.singularValues_eq k'
    rw [hUeq, hseq] at hcol
    simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Pi.smul_apply, smul_eq_mul] at hcol ⊢
    linarith
  have h_op : ((Xaᵀ * Xa)⁻¹ * (Xaᵀ * Xb) * (Xbᵀ * Xb)⁻¹ * (Xbᵀ * Xa)) *
      (CFC.sqrt (Xaᵀ * Xa))⁻¹ = (CFC.sqrt (Xaᵀ * Xa))⁻¹ * (T * Tᵀ) := by
    have hba : Xbᵀ * Xa = (Xaᵀ * Xb)ᵀ := by simp [Matrix.transpose_mul]
    rw [← posDef_inv_sqrt_mul_self hCa, ← posDef_inv_sqrt_mul_self hCb]
    dsimp only [T]
    rw [ccaWhitenedOp_def, Matrix.transpose_mul, Matrix.transpose_mul, inv_sqrt_transpose,
      inv_sqrt_transpose, hba]
    simp only [Matrix.mul_assoc]
  rw [ccaOptimalWa_def, Matrix.mul_smul, ← Matrix.mul_assoc, h_op, Matrix.mul_assoc, hTTT_Ua,
    ← Matrix.mul_assoc, ← Matrix.smul_mul]

/-- **Unscaled Right CCA Filter Proportionality**: the unnormalized linear filter
`(Xbᵀ * Xb)⁻¹ * (Xbᵀ * Xa) * ccaOptimalWa Xa Xb hK` scales each column `k` of
`ccaOptimalWb Xa Xb hK` by its canonical correlation `σ_k(T)`. -/
theorem ccaUnscaledWb_eq_ccaOptimalWb_mul_diagonal {N Da Db K : ℕ}
    {Xa : Matrix (Fin N) (Fin Da) ℝ} {Xb : Matrix (Fin N) (Fin Db) ℝ}
    (hCb : (Xbᵀ * Xb).PosDef) (hK : K ≤ min Da Db) :
    (Xbᵀ * Xb)⁻¹ * (Xbᵀ * Xa) * ccaOptimalWa Xa Xb hK =
      ccaOptimalWb Xa Xb hK *
        Matrix.diagonal (fun k : Fin K ↦ (toEuclideanLin (ccaWhitenedOp Xa Xb)).singularValues k) :=
  by
  let T := ccaWhitenedOp Xa Xb
  let D_T := Matrix.canonicalFullSVD T
  have hDT : D_T.IsFullSVD T := Matrix.isFullSVD_canonicalFullSVD T
  have hThin : D_T.toThin.IsOrderedThinSVD T := hDT.toOrderedThinSVD
  let hKa := hK.trans (min_le_left Da Db)
  let hKb := hK.trans (min_le_right Da Db)
  let Ua := D_T.U.submatrix id (Fin.castLE hKa)
  let Vb := D_T.V.submatrix id (Fin.castLE hKb)
  have hTT_Ua : Tᵀ * Ua =
      Vb * Matrix.diagonal (fun k : Fin K ↦ (toEuclideanLin T).singularValues k) := by
    ext j k
    rw [Matrix.mul_diagonal]
    let k' : Fin (min Da Db) := Fin.castLE hK k
    have hcol := congrFun (hThin.1.transpose_mulVec_col_U k') j
    have hUeq : (fun r ↦ D_T.toThin.U r k') = fun r ↦ Ua r k := by
      ext r; simp [Ua, Matrix.FullSVD.toThin_U, k']
    have hVeq : (fun r ↦ D_T.toThin.V r k') = fun r ↦ Vb r k := by
      ext r; simp [Vb, Matrix.FullSVD.toThin_V, k']
    have hseq : D_T.toThin.s k' = (toEuclideanLin T).singularValues k := by
      simpa [Matrix.FullSVD.toThin_s, k'] using hDT.singularValues_eq k'
    rw [hUeq, hVeq, hseq] at hcol
    simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Pi.smul_apply, smul_eq_mul] at hcol ⊢
    linarith
  rw [ccaOptimalWa_def, ccaOptimalWb_def, Matrix.mul_smul, ← posDef_inv_sqrt_mul_self hCb]
  have h_op : (CFC.sqrt (Xbᵀ * Xb))⁻¹ * (CFC.sqrt (Xbᵀ * Xb))⁻¹ * (Xbᵀ * Xa) *
      ((CFC.sqrt (Xaᵀ * Xa))⁻¹ * Ua) = (CFC.sqrt (Xbᵀ * Xb))⁻¹ * (Tᵀ * Ua) := by
    simp only [T, ccaWhitenedOp_def, Matrix.transpose_mul, Matrix.transpose_transpose,
      inv_sqrt_transpose, Matrix.mul_assoc]
  rw [h_op, hTT_Ua, ← Matrix.mul_assoc, ← Matrix.smul_mul]

/-- When all top-`K` canonical correlations are strictly positive, using the unscaled right filter
`Wb_unscaled = (Xbᵀ * Xb)⁻¹ * (Xbᵀ * Xa) * Wa_star` inside `crossCorrNormalized 0` yields the exact
same normalized cross-correlation and BarlowTwins loss as `(Wa_star, Wb_star)`. -/
theorem crossCorrNormalized_zero_ccaUnscaledWb_eq {N Da Db K : ℕ} (hN : 0 < N)
    {Xa : Matrix (Fin N) (Fin Da) ℝ} {Xb : Matrix (Fin N) (Fin Db) ℝ}
    (hCa : (Xaᵀ * Xa).PosDef) (hCb : (Xbᵀ * Xb).PosDef) (hK : K ≤ min Da Db)
    (hpos : ∀ k : Fin K, 0 < (toEuclideanLin (ccaWhitenedOp Xa Xb)).singularValues k) :
    crossCorrNormalized 0 (Xa * ccaOptimalWa Xa Xb hK)
        (Xb * ((Xbᵀ * Xb)⁻¹ * (Xbᵀ * Xa) * ccaOptimalWa Xa Xb hK)) =
      whitenedCrossCorr (Xa * ccaOptimalWa Xa Xb hK) (Xb * ccaOptimalWb Xa Xb hK) := by
  have hFeas := (isCCADiagFeasible_ccaOptimal hN hCa hCb hK).1
  rcases (isCCADiagFeasible_iff _ _ _ _).mp hFeas with ⟨hWhiten, _⟩
  rcases (isCCAWhitened_iff _ _ _ _).mp hWhiten with ⟨hWa, hWb⟩
  have hZa : (N : ℝ)⁻¹ • ((Xa * ccaOptimalWa Xa Xb hK)ᵀ * (Xa * ccaOptimalWa Xa Xb hK)) = 1 := by
    rw [Matrix.transpose_mul]; simpa only [Matrix.mul_assoc] using hWa
  have hZb : (N : ℝ)⁻¹ • ((Xb * ccaOptimalWb Xa Xb hK)ᵀ * (Xb * ccaOptimalWb Xa Xb hK)) = 1 := by
    rw [Matrix.transpose_mul]; simpa only [Matrix.mul_assoc] using hWb
  rw [ccaUnscaledWb_eq_ccaOptimalWb_mul_diagonal hCb hK, ← Matrix.mul_assoc,
    crossCorrNormalized_zero_mul_diagonal_right _ _ hpos,
    crossCorrNormalized_zero_eq_whitenedCrossCorr hN hZa hZb]

private noncomputable def posSemidefFullSVD {D : ℕ} {B : Matrix (Fin D) (Fin D) ℝ}
    (hB : B.PosSemidef) : Matrix.FullSVD D D :=
  let π := Tuple.sortDesc hB.isHermitian.eigenvalues
  let Q := (hB.isHermitian.eigenvectorUnitary : Matrix (Fin D) (Fin D) ℝ).submatrix id π
  ⟨Q, (hB.isHermitian.eigenvalues ∘ π) ∘ Fin.cast (min_self D), Q⟩

private lemma isFullSVD_posSemidefFullSVD {D : ℕ} {B : Matrix (Fin D) (Fin D) ℝ}
    (hB : B.PosSemidef) :
    (posSemidefFullSVD hB).IsFullSVD B := by
  let π := Tuple.sortDesc hB.isHermitian.eigenvalues
  let U0 : Matrix (Fin D) (Fin D) ℝ := hB.isHermitian.eigenvectorUnitary
  have hU0_1 : U0 * U0ᵀ = 1 :=
    (Matrix.mem_orthogonalGroup_iff (Fin D) ℝ).mp hB.isHermitian.eigenvectorUnitary.2
  let Q := U0.submatrix id π
  have hQ : Q ∈ Matrix.orthogonalGroup (Fin D) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff]
    ext i j
    calc (Q * Qᵀ) i j = ∑ k : Fin D, U0 i (π k) * U0 j (π k) := by simp [Q, Matrix.mul_apply]
      _ = ∑ k : Fin D, U0 i k * U0 j k := Equiv.sum_comp π (fun k ↦ U0 i k * U0 j k)
      _ = (U0 * U0ᵀ) i j := by simp [Matrix.mul_apply]
      _ = (1 : Matrix (Fin D) (Fin D) ℝ) i j := by rw [hU0_1]
  rw [Matrix.FullSVD.isFullSVD_iff]
  refine ⟨hQ, hQ, fun _ ↦ hB.eigenvalues_nonneg _,
    fun _ _ hij ↦ Tuple.antitone_sortDesc hB.isHermitian.eigenvalues hij, ?_⟩
  ext i j
  rw [Matrix.FullSVD.eval_def]
  have hsig : (posSemidefFullSVD hB).sigmaMatrix =
      Matrix.diagonal (hB.isHermitian.eigenvalues ∘ π) := by
    ext r c
    rw [Matrix.FullSVD.sigmaMatrix_apply, Matrix.diagonal_apply]
    by_cases hrc : r = c
    · subst hrc; simp [posSemidefFullSVD, π]
    · have hval : (r : ℕ) ≠ (c : ℕ) := fun h ↦ hrc (Fin.ext h)
      simp [hrc, hval]
  change B i j = (Q * (posSemidefFullSVD hB).sigmaMatrix * Qᵀ) i j
  rw [hsig, hB.isHermitian.apply_eq_sum_eigenvalues i j]
  calc (∑ k : Fin D, hB.isHermitian.eigenvalues k * U0 i k * star (U0 j k))
      = ∑ k : Fin D, hB.isHermitian.eigenvalues (π k) * Q i k * Q j k := by
        rw [← Equiv.sum_comp π]
        exact Finset.sum_congr rfl fun k _ ↦ by simp [Q, U0]
    _ = (Q * Matrix.diagonal (hB.isHermitian.eigenvalues ∘ π) * Qᵀ) i j := by
        rw [Matrix.mul_apply]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Matrix.mul_diagonal, Matrix.transpose_apply, Function.comp_apply]
        ring

private lemma whitened_psd_of_psd {N D : ℕ}
    {Xa Xb : Matrix (Fin N) (Fin D) ℝ} (hPsd : (Xaᵀ * Xb).PosSemidef) :
    ((CFC.sqrt (Xbᵀ * Xb))⁻¹ * (Xaᵀ * Xb) * (CFC.sqrt (Xbᵀ * Xb))⁻¹).PosSemidef := by
  have hconj : ((CFC.sqrt (Xbᵀ * Xb))⁻¹)ᴴ = (CFC.sqrt (Xbᵀ * Xb))⁻¹ := by
    simpa using inv_sqrt_transpose (Xbᵀ * Xb)
  simpa only [hconj] using hPsd.conjTranspose_mul_mul_same (CFC.sqrt (Xbᵀ * Xb))⁻¹

/-- Shared weight matrix `Wa = Wb = W_shared` constructed from the top-`K` eigenvectors of the
symmetric positive-semidefinite whitened cross-covariance `(CFC.sqrt Cbb)⁻¹ * Cba *
(CFC.sqrt Cbb)⁻¹` when `Caa = Cbb` is positive definite and `Cab` is positive semidefinite. -/
noncomputable def ccaSharedOptimalW {N D K : ℕ}
    (Xa Xb : Matrix (Fin N) (Fin D) ℝ)
    (_hCb : (Xbᵀ * Xb).PosDef) (hPsd : (Xaᵀ * Xb).PosSemidef) (hK : K ≤ D) :
    Matrix (Fin D) (Fin K) ℝ :=
  Real.sqrt N • ((CFC.sqrt (Xbᵀ * Xb))⁻¹ *
    (posSemidefFullSVD (whitened_psd_of_psd hPsd)).U.submatrix id (Fin.castLE hK))

private lemma ccaSharedOptimalW_props {N D K : ℕ} (hN : 0 < N)
    {Xa Xb : Matrix (Fin N) (Fin D) ℝ}
    (hEq : Xaᵀ * Xa = Xbᵀ * Xb) (hCb : (Xbᵀ * Xb).PosDef) (hPsd : (Xaᵀ * Xb).PosSemidef)
    (hK : K ≤ D) :
    let W := ccaSharedOptimalW Xa Xb hCb hPsd hK
    IsCCADiagFeasible Xa Xb W W ∧
      whitenedCrossCorr (Xa * W) (Xb * W) =
        Matrix.diagonal
          (fun k : Fin K ↦ (toEuclideanLin (ccaWhitenedOp Xa Xb)).singularValues k) ∧
      ccaTraceObjective Xa Xb W W =
        ∑ k : Fin K, (toEuclideanLin (ccaWhitenedOp Xa Xb)).singularValues k := by
  intro W
  have hCa : (Xaᵀ * Xa).PosDef := hEq ▸ hCb
  have hDT : (posSemidefFullSVD (whitened_psd_of_psd hPsd)).IsFullSVD (ccaWhitenedOp Xa Xb) := by
    rw [ccaWhitenedOp_def, hEq]; exact isFullSVD_posSemidefFullSVD _
  have hKmin : K ≤ min D D := by simpa using hK
  have hMain := isCCADiagFeasible_of_fullSVD hN hCa hCb hDT hKmin
  dsimp only at hMain
  have hWa_eq : Real.sqrt N • ((CFC.sqrt (Xaᵀ * Xa))⁻¹ *
      (posSemidefFullSVD (whitened_psd_of_psd hPsd)).U.submatrix id
        (Fin.castLE (hKmin.trans (min_le_left D D)))) = W := by
    simp [W, ccaSharedOptimalW, hEq]
  have hWb_eq : Real.sqrt N • ((CFC.sqrt (Xbᵀ * Xb))⁻¹ *
      (posSemidefFullSVD (whitened_psd_of_psd hPsd)).V.submatrix id
        (Fin.castLE (hKmin.trans (min_le_right D D)))) = W := by
    simp [W, ccaSharedOptimalW, posSemidefFullSVD]
  rwa [hWa_eq, hWb_eq] at hMain

/-- **Weight Sharing Sufficiency (`Wa = Wb`)**: when `Xa, Xb` have the same width `D`, equal
positive-definite auto-covariances `Xaᵀ * Xa = Xbᵀ * Xb`, and positive-semidefinite
cross-covariance `Xaᵀ * Xb` (hence symmetric `Xaᵀ * Xb = Xbᵀ * Xa`), the shared weight matrix
`W = ccaSharedOptimalW Xa Xb hCb hPsd hK` satisfies `IsCCADiagFeasible Xa Xb W W`, its columns are
eigenvectors of `(Xbᵀ * Xb)⁻¹ * (Xbᵀ * Xa)`, and `(W, W)` globally maximizes the CCA trace
objective! -/
theorem isCCADiagFeasible_ccaSharedOptimalW {N D K : ℕ} (hN : 0 < N)
    {Xa Xb : Matrix (Fin N) (Fin D) ℝ}
    (hEq : Xaᵀ * Xa = Xbᵀ * Xb) (hCb : (Xbᵀ * Xb).PosDef) (hPsd : (Xaᵀ * Xb).PosSemidef)
    (hK : K ≤ D) :
    let W := ccaSharedOptimalW Xa Xb hCb hPsd hK
    IsCCADiagFeasible Xa Xb W W ∧
      ((Xbᵀ * Xb)⁻¹ * (Xbᵀ * Xa)) * W =
        W * Matrix.diagonal
          (fun k : Fin K ↦ (toEuclideanLin (ccaWhitenedOp Xa Xb)).singularValues k) ∧
      (∀ (Wa Wb : Matrix (Fin D) (Fin K) ℝ), IsCCAWhitened Xa Xb Wa Wb →
        ccaTraceObjective Xa Xb Wa Wb ≤ ccaTraceObjective Xa Xb W W) := by
  intro W
  have hCa : (Xaᵀ * Xa).PosDef := hEq ▸ hCb
  have hProps := ccaSharedOptimalW_props hN hEq hCb hPsd hK
  have hKmin : K ≤ min D D := by simpa using hK
  refine ⟨hProps.1, ?_, fun Wa Wb hWhiten ↦ ?_⟩
  · have hDT : (posSemidefFullSVD (whitened_psd_of_psd hPsd)).IsFullSVD (ccaWhitenedOp Xa Xb) := by
      rw [ccaWhitenedOp_def, hEq]; exact isFullSVD_posSemidefFullSVD _
    have hThin := hDT.toOrderedThinSVD
    have hsymm_ab : Xbᵀ * Xa = Xaᵀ * Xb := by
      calc Xbᵀ * Xa = (Xaᵀ * Xb)ᵀ := by simp [Matrix.transpose_mul]
        _ = Xaᵀ * Xb := by simpa using hPsd.isHermitian.eq
    let QK := (posSemidefFullSVD (whitened_psd_of_psd hPsd)).U.submatrix id (Fin.castLE hK)
    have hT_QK : ccaWhitenedOp Xa Xb * QK =
        QK * Matrix.diagonal
          (fun k : Fin K ↦ (toEuclideanLin (ccaWhitenedOp Xa Xb)).singularValues k) := by
      ext i k
      rw [Matrix.mul_diagonal]
      let k' : Fin (min D D) := Fin.castLE hKmin k
      have hcol := congrFun (hThin.1.mulVec_col_V k') i
      have hVeq : (fun r ↦ (posSemidefFullSVD (whitened_psd_of_psd hPsd)).toThin.V r k') =
          fun r ↦ QK r k := by ext r; simp [QK, Matrix.FullSVD.toThin_V, posSemidefFullSVD, k']
      have hUeq : (fun r ↦ (posSemidefFullSVD (whitened_psd_of_psd hPsd)).toThin.U r k') =
          fun r ↦ QK r k := by ext r; simp [QK, Matrix.FullSVD.toThin_U, k']
      have hseq : (posSemidefFullSVD (whitened_psd_of_psd hPsd)).toThin.s k' =
          (toEuclideanLin (ccaWhitenedOp Xa Xb)).singularValues k := by
        simpa [Matrix.FullSVD.toThin_s, k'] using hDT.singularValues_eq k'
      rw [hVeq, hUeq, hseq] at hcol
      simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Pi.smul_apply, smul_eq_mul] at hcol ⊢
      linarith
    change ((Xbᵀ * Xb)⁻¹ * (Xbᵀ * Xa)) * (Real.sqrt N • ((CFC.sqrt (Xbᵀ * Xb))⁻¹ * QK)) =
      (Real.sqrt N • ((CFC.sqrt (Xbᵀ * Xb))⁻¹ * QK)) * _
    rw [Matrix.mul_smul, ← posDef_inv_sqrt_mul_self hCb, hsymm_ab]
    have hassoc : (CFC.sqrt (Xbᵀ * Xb))⁻¹ * (CFC.sqrt (Xbᵀ * Xb))⁻¹ * (Xaᵀ * Xb) *
        ((CFC.sqrt (Xbᵀ * Xb))⁻¹ * QK) =
        (CFC.sqrt (Xbᵀ * Xb))⁻¹ * (ccaWhitenedOp Xa Xb * QK) := by
      rw [ccaWhitenedOp_def, hEq]; simp only [Matrix.mul_assoc]
    rw [hassoc, hT_QK, ← Matrix.mul_assoc, ← Matrix.smul_mul]
  · rw [hProps.2.2, ← (isCCADiagFeasible_ccaOptimal hN hCa hCb hKmin).2.2]
    exact ccaTraceObjective_le_ccaOptimal hN hCa hCb hKmin hWhiten

/-- Shared weight `ccaSharedOptimalW` globally minimizes `barlowTwinsLoss α` over all
`IsCCADiagFeasible Xa Xb Wa Wb` for every `α : ℝ`. -/
theorem barlowTwinsLoss_ccaSharedOptimalW_le_of_diag {N D K : ℕ} (hN : 0 < N)
    {Xa Xb : Matrix (Fin N) (Fin D) ℝ}
    (hEq : Xaᵀ * Xa = Xbᵀ * Xb) (hCb : (Xbᵀ * Xb).PosDef) (hPsd : (Xaᵀ * Xb).PosSemidef)
    (hK : K ≤ D) (α : ℝ)
    {Wa Wb : Matrix (Fin D) (Fin K) ℝ} (hW : IsCCADiagFeasible Xa Xb Wa Wb) :
    let W := ccaSharedOptimalW Xa Xb hCb hPsd hK
    barlowTwinsLoss α (whitenedCrossCorr (Xa * W) (Xb * W)) ≤
      barlowTwinsLoss α (whitenedCrossCorr (Xa * Wa) (Xb * Wb)) := by
  intro W
  have hCa : (Xaᵀ * Xa).PosDef := hEq ▸ hCb
  have hKmin : K ≤ min D D := by simpa using hK
  rw [(ccaSharedOptimalW_props hN hEq hCb hPsd hK).2.1,
    ← (isCCADiagFeasible_ccaOptimal hN hCa hCb hKmin).2.1]
  exact barlowTwinsLoss_ccaOptimal_le_of_diag hN hCa hCb hKmin α hW

/-- Shared weight `ccaSharedOptimalW` globally minimizes `barlowTwinsLoss α` over ALL whitened
projections `IsCCAWhitened Xa Xb Wa Wb` whenever `1 ≤ α`. -/
theorem barlowTwinsLoss_ccaSharedOptimalW_le_of_one_le {N D K : ℕ} (hN : 0 < N)
    {Xa Xb : Matrix (Fin N) (Fin D) ℝ}
    (hEq : Xaᵀ * Xa = Xbᵀ * Xb) (hCb : (Xbᵀ * Xb).PosDef) (hPsd : (Xaᵀ * Xb).PosSemidef)
    (hK : K ≤ D) {α : ℝ} (hα : 1 ≤ α)
    {Wa Wb : Matrix (Fin D) (Fin K) ℝ} (hW : IsCCAWhitened Xa Xb Wa Wb) :
    let W := ccaSharedOptimalW Xa Xb hCb hPsd hK
    barlowTwinsLoss α (whitenedCrossCorr (Xa * W) (Xb * W)) ≤
      barlowTwinsLoss α (whitenedCrossCorr (Xa * Wa) (Xb * Wb)) := by
  intro W
  have hCa : (Xaᵀ * Xa).PosDef := hEq ▸ hCb
  have hKmin : K ≤ min D D := by simpa using hK
  rw [(ccaSharedOptimalW_props hN hEq hCb hPsd hK).2.1,
    ← (isCCADiagFeasible_ccaOptimal hN hCa hCb hKmin).2.1]
  exact barlowTwinsLoss_ccaOptimal_le_of_one_le hN hCa hCb hKmin hα hW

/-- **Weight-Sharing Failure Counterexample (`N = 2, D = 2, K = 2`)**: for the canonical symmetric
positive-pair graph `G = !![0, 1; 1, 0]` (`IsSymmetricGraph G`), `Xa = 1` and `Xb = G * Xa = G`
have `Xaᵀ * Xa = Xbᵀ * Xb = 1` (`PosDef`) and symmetric `Xaᵀ * Xb = G`. Unshared CCA-feasible
weights `Wa = √2 • 1, Wb = √2 • G` (and unscaled `1, G` in `crossCorrNormalized 0`) achieve zero
BarlowTwins loss, whereas EVERY whitened shared weight `W` (`IsCCAWhitened Xa Xb W W`) has
`barlowTwinsLoss α (whitenedCrossCorr (Xa * W) (Xb * W)) ≥ 2` for `0 ≤ α`, EVERY matrix `W`
whatsoever has `barlowTwinsLoss α (whitenedCrossCorr (Xa * W) (Xb * W)) ≥ 1` for `1 ≤ α`, and the
eigenvector basis `W_eig = !![1, 1; 1, -1]` of `(Xbᵀ * Xb)⁻¹ * (Xbᵀ * Xa) = G` incurs loss `4`. -/
theorem barlowTwins_weightSharing_counterexample :
    let Xa : Matrix (Fin 2) (Fin 2) ℝ := 1
    let G : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]
    let Xb : Matrix (Fin 2) (Fin 2) ℝ := G * Xa
    let Wa_opt : Matrix (Fin 2) (Fin 2) ℝ := Real.sqrt 2 • 1
    let Wb_opt : Matrix (Fin 2) (Fin 2) ℝ := Real.sqrt 2 • G
    let W_eig : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 1, -1]
    IsSymmetricGraph G ∧ Xaᵀ * Xa = 1 ∧ Xbᵀ * Xb = 1 ∧ Xaᵀ * Xb = G ∧ Xbᵀ * Xa = G ∧
      IsCCADiagFeasible Xa Xb Wa_opt Wb_opt ∧
      (∀ α : ℝ, barlowTwinsLoss α (whitenedCrossCorr (Xa * Wa_opt) (Xb * Wb_opt)) = 0) ∧
      (∀ α : ℝ, barlowTwinsLoss α (crossCorrNormalized 0 (Xa * 1) (Xb * G)) = 0) ∧
      (∀ (α : ℝ) (W : Matrix (Fin 2) (Fin 2) ℝ), 0 ≤ α → IsCCAWhitened Xa Xb W W →
        2 ≤ barlowTwinsLoss α (whitenedCrossCorr (Xa * W) (Xb * W))) ∧
      (∀ (α : ℝ) (W : Matrix (Fin 2) (Fin 2) ℝ), 1 ≤ α →
        1 ≤ barlowTwinsLoss α (whitenedCrossCorr (Xa * W) (Xb * W))) ∧
      IsCCADiagFeasible Xa Xb W_eig W_eig ∧
      (∀ α : ℝ, barlowTwinsLoss α (whitenedCrossCorr (Xa * W_eig) (Xb * W_eig)) = 4) := by
  intro Xa G Xb Wa_opt Wb_opt W_eig
  have hXb : Xb = G := Matrix.mul_one G
  have hG2 : G * G = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [G, Matrix.mul_apply]
  have hGT : Gᵀ = G := by ext i j; fin_cases i <;> fin_cases j <;> simp [G]
  have hGSymm : IsSymmetricGraph G := by
    rw [isSymmetricGraph_iff, isZeroDiagNonneg_iff]
    exact ⟨hGT, fun i ↦ by fin_cases i <;> simp [G],
      fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [G]⟩
  have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hOptFeas : IsCCADiagFeasible Xa Xb Wa_opt Wb_opt := by
    rw [isCCADiagFeasible_iff, isCCAWhitened_iff]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · simp [Xa, Wa_opt, Matrix.transpose_smul, smul_smul, hsq2]
    · simp [Xb, hXb, hGT, Wb_opt, Matrix.transpose_smul, hG2, smul_smul, hsq2]
    · have hprod : Wa_optᵀ * (Xaᵀ * Xb) * Wb_opt = (2 : ℝ) • 1 := by
        simp [Xa, Xb, hXb, Wa_opt, Wb_opt, Matrix.transpose_smul, hG2, smul_smul, hsq2]
      rw [hprod]; intro i j hij; simp [hij]
  have hOptZero : ∀ α : ℝ,
      barlowTwinsLoss α (whitenedCrossCorr (Xa * Wa_opt) (Xb * Wb_opt)) = 0 := fun α ↦ by
    have hC1 : whitenedCrossCorr (Xa * Wa_opt) (Xb * Wb_opt) = 1 := by
      rw [whitenedCrossCorr_def]
      simp [Xa, Xb, hXb, Wa_opt, Wb_opt, Matrix.transpose_smul, hG2, smul_smul, hsq2]
    rw [hC1, barlowTwinsLoss_one_right]
  have hNormZero : ∀ α : ℝ,
      barlowTwinsLoss α (crossCorrNormalized 0 (Xa * 1) (Xb * G)) = 0 := fun α ↦ by
    have hC1 : crossCorrNormalized 0 (Xa * 1) (Xb * G) = 1 := by
      simp only [Xa, Xb, hXb, hG2, Matrix.mul_one]
      ext i j; fin_cases i <;> fin_cases j <;> simp [crossCorrNormalized_apply, Fin.sum_univ_two]
    rw [hC1, barlowTwinsLoss_one_right]
  have hC_entries : ∀ W : Matrix (Fin 2) (Fin 2) ℝ,
      let C := whitenedCrossCorr (Xa * W) (Xb * W)
      C 0 0 = W 0 0 * W 1 0 ∧ C 1 1 = W 0 1 * W 1 1 ∧
        C 0 1 = (W 0 0 * W 1 1 + W 1 0 * W 0 1) / 2 ∧ C 1 0 = C 0 1 := by
    intro W C
    refine ⟨?_, ?_, ?_, ?_⟩
    all_goals
      simp only [C, whitenedCrossCorr_def, Xa, Xb, hXb, G, Matrix.one_mul, Matrix.smul_apply,
        Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, smul_eq_mul, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      ring
  have hSharedWhiten : ∀ (α : ℝ) (W : Matrix (Fin 2) (Fin 2) ℝ),
      0 ≤ α → IsCCAWhitened Xa Xb W W →
      2 ≤ barlowTwinsLoss α (whitenedCrossCorr (Xa * W) (Xb * W)) := by
    intro α W hα hWhiten
    rcases (isCCAWhitened_iff Xa Xb W W).mp hWhiten with ⟨hWW, _⟩
    simp only [Xa, Matrix.transpose_one, Matrix.mul_one] at hWW
    have h00 : (2 : ℝ)⁻¹ * (W 0 0 * W 0 0 + W 1 0 * W 1 0) = 1 := by
      simpa [Matrix.mul_apply, Fin.sum_univ_two] using
        congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) hWW
    have h11 : (2 : ℝ)⁻¹ * (W 0 1 * W 0 1 + W 1 1 * W 1 1) = 1 := by
      simpa [Matrix.mul_apply, Fin.sum_univ_two] using
        congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 1 1) hWW
    have h01 : (2 : ℝ)⁻¹ * (W 0 0 * W 0 1 + W 1 0 * W 1 1) = 0 := by
      simpa [Matrix.mul_apply, Fin.sum_univ_two] using
        congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 1) hWW
    rcases hC_entries W with ⟨hC00, hC11, _, _⟩
    let C := whitenedCrossCorr (Xa * W) (Xb * W)
    have ha : (W 0 0) ^ 2 + (W 1 0) ^ 2 = 2 := by nlinarith [h00]
    have hb : (W 0 1) ^ 2 + (W 1 1) ^ 2 = 2 := by nlinarith [h11]
    have hab : W 0 0 * W 0 1 + W 1 0 * W 1 1 = 0 := by linarith [h01]
    have htr0 : C 0 0 + C 1 1 = 0 := by
      change whitenedCrossCorr (Xa * W) (Xb * W) 0 0 +
        whitenedCrossCorr (Xa * W) (Xb * W) 1 1 = 0
      rw [hC00, hC11]
      have hdet : (W 0 0 * W 1 0 + W 0 1 * W 1 1) * ((W 0 0) ^ 2 + (W 1 0) ^ 2) = 0 := by
        calc (W 0 0 * W 1 0 + W 0 1 * W 1 1) * ((W 0 0) ^ 2 + (W 1 0) ^ 2)
            = W 0 0 * W 1 0 * ((W 0 0) ^ 2 + (W 1 0) ^ 2 - ((W 0 1) ^ 2 + (W 1 1) ^ 2)) +
                (W 0 0 * W 0 1 + W 1 0 * W 1 1) * (W 0 0 * W 1 1 + W 1 0 * W 0 1) := by ring
          _ = 0 := by rw [ha, hb, hab]; ring
      rw [ha] at hdet; linarith
    have hoff_nn : 0 ≤ α * ∑ k : Fin 2, ∑ k' ∈ Finset.univ.erase k, C k k' ^ 2 :=
      mul_nonneg hα (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    change 2 ≤ barlowTwinsLoss α C
    rw [barlowTwinsLoss_def, Fin.sum_univ_two]
    nlinarith [sq_nonneg (C 0 0)]
  have hSharedAll : ∀ (α : ℝ) (W : Matrix (Fin 2) (Fin 2) ℝ),
      1 ≤ α → 1 ≤ barlowTwinsLoss α (whitenedCrossCorr (Xa * W) (Xb * W)) := by
    intro α W hα
    rcases hC_entries W with ⟨hC00, hC11, hC01, hC10⟩
    let C := whitenedCrossCorr (Xa * W) (Xb * W)
    have h1 : 1 ≤ barlowTwinsLoss 1 C := by
      rw [barlowTwinsLoss_def, one_mul, Fin.sum_univ_two, Fin.sum_univ_two]
      have her0 : Finset.univ.erase (0 : Fin 2) = {1} := by decide
      have her1 : Finset.univ.erase (1 : Fin 2) = {0} := by decide
      rw [her0, her1, Finset.sum_singleton, Finset.sum_singleton]
      change 1 ≤ (whitenedCrossCorr (Xa * W) (Xb * W) 0 0 - 1) ^ 2 +
        (whitenedCrossCorr (Xa * W) (Xb * W) 1 1 - 1) ^ 2 +
        (whitenedCrossCorr (Xa * W) (Xb * W) 0 1 ^ 2 +
          whitenedCrossCorr (Xa * W) (Xb * W) 1 0 ^ 2)
      rw [hC10, hC00, hC11, hC01]
      nlinarith [sq_nonneg (W 0 0 * W 1 0 + W 0 1 * W 1 1 - 1),
        sq_nonneg ((W 0 0 * W 1 1 - W 1 0 * W 0 1) / 2)]
    exact h1.trans (barlowTwinsLoss_mono hα C)
  have hEigFeas : IsCCADiagFeasible Xa Xb W_eig W_eig := by
    rw [isCCADiagFeasible_iff, isCCAWhitened_iff]
    have hWW : (2 : ℝ)⁻¹ • (W_eigᵀ * W_eig) = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [W_eig, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
    refine ⟨⟨by simpa [Xa] using hWW, by simpa [Xb, hXb, hGT, hG2, Matrix.mul_assoc] using hWW⟩, ?_⟩
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      simp_all [Xa, Xb, hXb, W_eig, G, Matrix.mul_apply, Fin.sum_univ_two]
  have hEigLoss : ∀ α : ℝ,
      barlowTwinsLoss α (whitenedCrossCorr (Xa * W_eig) (Xb * W_eig)) = 4 := fun α ↦ by
    have hC_eig : whitenedCrossCorr (Xa * W_eig) (Xb * W_eig) = !![(1 : ℝ), 0; 0, -1] := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [whitenedCrossCorr_def, Xa, Xb, hXb, W_eig, G, Matrix.mul_apply,
          Fin.sum_univ_two] <;> norm_num
    have hdiag_eig : (!![(1 : ℝ), 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℝ).IsDiag := by
      intro i j hij; fin_cases i <;> fin_cases j <;> simp_all
    rw [hC_eig, barlowTwinsLoss_of_isDiag α hdiag_eig, Fin.sum_univ_two]
    norm_num
  exact ⟨hGSymm, by simp [Xa], by simp [Xb, hXb, hGT, hG2], by simp [Xa, Xb, hXb],
    by simp [Xa, Xb, hXb, hGT], hOptFeas, hOptZero, hNormZero, hSharedWhiten, hSharedAll,
    hEigFeas, hEigLoss⟩

/-! ### 5. Supervised CCA = LDA Scatter Identity & Generalized-Eigenvalue Bijection -/

/-- The normalized supervised cross-product `(1 / N) • (Xᵀ * normalizedSupervisedRelation y * X)`
coincides identically with `betweenScatter y X`. -/
theorem betweenScatter_eq_normalizedSupervisedRelation {N D C : ℕ}
    (y : Fin N → Fin C) (X : Matrix (Fin N) (Fin D) ℝ) :
    (N : ℝ)⁻¹ • (Xᵀ * normalizedSupervisedRelation y * X) = betweenScatter y X := by
  rw [betweenScatter_def]
  ext d1 d2
  simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply,
    normalizedSupervisedRelation_apply, smul_eq_mul, Matrix.sum_apply, Matrix.vecMulVec_apply,
    classMean_apply]
  have hsum_ij : (∑ j : Fin N, (∑ i : Fin N, X i d1 *
        (if y i = y j then (classCount y (y i) : ℝ)⁻¹ else 0)) * X j d2) =
      ∑ c : Fin C, (classCount y c : ℝ)⁻¹ *
        (∑ i ∈ Finset.univ.filter (fun i ↦ y i = c), X i d1) *
        (∑ j ∈ Finset.univ.filter (fun j ↦ y j = c), X j d2) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := y) (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    have hinner : ∀ j ∈ Finset.univ.filter (fun j ↦ y j = c),
        (∑ i : Fin N, X i d1 * (if y i = y j then (classCount y (y i) : ℝ)⁻¹ else 0)) * X j d2 =
          (classCount y c : ℝ)⁻¹ *
            (∑ i ∈ Finset.univ.filter (fun i ↦ y i = c), X i d1) * X j d2 := by
      intro j hj
      have hjc : y j = c := (Finset.mem_filter.mp hj).2
      congr 1
      rw [Finset.mul_sum, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ y i = c)]
      have hzero : ∑ i ∈ Finset.univ.filter (fun i ↦ ¬y i = c),
          X i d1 * (if y i = y j then (classCount y (y i) : ℝ)⁻¹ else 0) = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by simp [hjc, (Finset.mem_filter.mp hi).2]
      rw [hzero, add_zero]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hic : y i = c := (Finset.mem_filter.mp hi).2
      simp only [hic, hjc, ↓reduceIte]
      ring
    rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]
  rw [hsum_ij, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  by_cases hcr : (classCount y c : ℝ) = 0
  · simp [hcr]
  · field_simp [hcr]

/-- If `Sw` is positive definite and `Sb` is positive semidefinite, then `St = Sw + Sb` is positive
definite. -/
theorem posDef_within_add_between {D : ℕ}
    {Sw Sb : Matrix (Fin D) (Fin D) ℝ} (hSw : Sw.PosDef) (hSb : Sb.PosSemidef) :
    (Sw + Sb).PosDef := by
  rw [add_comm]
  exact Matrix.PosDef.posSemidef_add hSb hSw

/-- **Supervised CCA–LDA Generalized-Eigenvalue Equivalence**: for positive-definite within-class
scatter `Sw`, positive-semidefinite between-class scatter `Sb`, total scatter `St = Sw + Sb`, any
vector `u : Fin D → ℝ`, and any `lam > -1` (in particular `0 ≤ lam`), `u` solves the LDA
generalized eigenvalue equation `Sb *ᵥ u = lam • (Sw *ᵥ u)` if and only if `u` is an eigenvector of
`St⁻¹ * Sb` with eigenvalue `lam / (1 + lam)`. -/
theorem lda_iff_supervised_cca_eigenvec {D : ℕ}
    {Sw Sb : Matrix (Fin D) (Fin D) ℝ} (hSw : Sw.PosDef) (hSb : Sb.PosSemidef)
    (u : Fin D → ℝ) {lam : ℝ} (hlam : -1 < lam) :
    let St := Sw + Sb
    Sb *ᵥ u = lam • (Sw *ᵥ u) ↔ (St⁻¹ * Sb) *ᵥ u = (lam / (1 + lam)) • u := by
  intro St
  have hSt : St.PosDef := posDef_within_add_between hSw hSb
  have h1lam : 1 + lam ≠ 0 := by linarith
  have hdet : IsUnit St.det := isUnit_iff_ne_zero.mpr hSt.det_pos.ne'
  have hinv_mul : St⁻¹ * St = 1 := Matrix.nonsing_inv_mul St hdet
  have hmul_inv : St * St⁻¹ = 1 := Matrix.mul_nonsing_inv St hdet
  have hSw_eq : Sw = St - Sb := eq_sub_of_add_eq rfl
  constructor
  · intro hlda
    rw [hSw_eq, Matrix.sub_mulVec, smul_sub] at hlda
    have hsum : (1 + lam) • (Sb *ᵥ u) = lam • (St *ᵥ u) := by
      ext i
      have hi := congrFun hlda i
      simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at hi ⊢
      linarith
    have hdiv : Sb *ᵥ u = (lam / (1 + lam)) • (St *ᵥ u) := by
      calc Sb *ᵥ u = (1 + lam)⁻¹ • ((1 + lam) • (Sb *ᵥ u)) := by
            rw [smul_smul, inv_mul_cancel₀ h1lam, one_smul]
        _ = (lam / (1 + lam)) • (St *ᵥ u) := by rw [hsum, smul_smul, div_eq_inv_mul]
    calc (St⁻¹ * Sb) *ᵥ u = St⁻¹ *ᵥ (Sb *ᵥ u) := (Matrix.mulVec_mulVec u St⁻¹ Sb).symm
      _ = (lam / (1 + lam)) • ((St⁻¹ * St) *ᵥ u) := by
          rw [hdiv, Matrix.mulVec_smul, Matrix.mulVec_mulVec]
      _ = (lam / (1 + lam)) • u := by rw [hinv_mul, Matrix.one_mulVec]
  · intro hcca
    have hmul : Sb *ᵥ u = (lam / (1 + lam)) • (St *ᵥ u) := by
      calc Sb *ᵥ u = (St * (St⁻¹ * Sb)) *ᵥ u := by
            rw [← Matrix.mul_assoc, hmul_inv, Matrix.one_mul]
        _ = St *ᵥ ((St⁻¹ * Sb) *ᵥ u) := (Matrix.mulVec_mulVec u St (St⁻¹ * Sb)).symm
        _ = (lam / (1 + lam)) • (St *ᵥ u) := by rw [hcca, Matrix.mulVec_smul]
    have hsum : (1 + lam) • (Sb *ᵥ u) = lam • (St *ᵥ u) := by
      rw [hmul, smul_smul, mul_div_cancel₀ _ h1lam]
    rw [hSw_eq, Matrix.sub_mulVec, smul_sub]
    ext i
    have hi := congrFun hsum i
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at hi ⊢
    linarith

/-- **Squared Supervised CCA Equivalence**: for `0 ≤ lam`, `u` solves the LDA generalized
eigenvalue equation `Sb *ᵥ u = lam • (Sw *ᵥ u)` if and only if `u` solves the squared supervised
CCA eigenvalue equation `(St⁻¹ * Sb * St⁻¹ * Sb) *ᵥ u = (lam / (1 + lam)) ^ 2 • u`. -/
theorem lda_iff_supervised_cca_sq_eigenvec {D : ℕ}
    {Sw Sb : Matrix (Fin D) (Fin D) ℝ} (hSw : Sw.PosDef) (hSb : Sb.PosSemidef)
    (u : Fin D → ℝ) {lam : ℝ} (hlam : 0 ≤ lam) :
    let St := Sw + Sb
    Sb *ᵥ u = lam • (Sw *ᵥ u) ↔
      (St⁻¹ * Sb * St⁻¹ * Sb) *ᵥ u = ((lam / (1 + lam)) ^ 2) • u := by
  intro St
  have hSt : St.PosDef := posDef_within_add_between hSw hSb
  let μ : ℝ := lam / (1 + lam)
  have hμ : 0 ≤ μ := div_nonneg hlam (by linarith)
  have heig : Sb *ᵥ u = lam • (Sw *ᵥ u) ↔ (St⁻¹ * Sb) *ᵥ u = μ • u :=
    lda_iff_supervised_cca_eigenvec hSw hSb u (by linarith : -1 < lam)
  rw [heig]
  constructor
  · intro hcca
    calc (St⁻¹ * Sb * St⁻¹ * Sb) *ᵥ u
        = (St⁻¹ * Sb) *ᵥ ((St⁻¹ * Sb) *ᵥ u) := by simp [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = (μ ^ 2) • u := by rw [hcca, Matrix.mulVec_smul, hcca, smul_smul, sq]
  · intro hsq
    let S := CFC.sqrt St
    let A := S⁻¹ * Sb * S⁻¹
    have hApsd : A.PosSemidef := by
      have hconj : S⁻¹ᴴ = S⁻¹ := by simpa [S] using inv_sqrt_transpose St
      dsimp only [A]
      simpa only [hconj] using hSb.conjTranspose_mul_mul_same S⁻¹
    let v : Fin D → ℝ := S *ᵥ u
    have hrel : ∀ w : Fin D → ℝ, S *ᵥ ((St⁻¹ * Sb) *ᵥ w) = A *ᵥ (S *ᵥ w) := by
      intro w
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
      congr 1
      dsimp only [S, A]
      rw [← posDef_inv_sqrt_mul_self hSt]
      symm
      calc (CFC.sqrt St)⁻¹ * Sb * (CFC.sqrt St)⁻¹ * CFC.sqrt St
          = (CFC.sqrt St)⁻¹ * Sb * ((CFC.sqrt St)⁻¹ * CFC.sqrt St) := by
            simp only [Matrix.mul_assoc]
        _ = 1 * (CFC.sqrt St)⁻¹ * Sb := by
            rw [posDef_inv_mul_sqrt hSt, Matrix.mul_one, Matrix.one_mul]
        _ = CFC.sqrt St * ((CFC.sqrt St)⁻¹ * (CFC.sqrt St)⁻¹ * Sb) := by
            rw [← posDef_sqrt_mul_inv hSt]
            simp only [Matrix.mul_assoc]
    have hA2v : A *ᵥ (A *ᵥ v) = (μ ^ 2) • v := by
      have h1 := congrArg (S *ᵥ ·) hsq
      rw [Matrix.mulVec_smul] at h1
      have hassoc : (St⁻¹ * Sb * St⁻¹ * Sb) *ᵥ u = (St⁻¹ * Sb) *ᵥ ((St⁻¹ * Sb) *ᵥ u) := by
        simp [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      rwa [hassoc, hrel, hrel] at h1
    let y : Fin D → ℝ := A *ᵥ v - μ • v
    have hAy_add : (A *ᵥ y) + μ • y = 0 := by
      dsimp only [y]
      rw [Matrix.mulVec_sub, Matrix.mulVec_smul, hA2v, smul_sub, smul_smul, ← sq]
      abel
    have hdot_tr : ∀ (M : Matrix (Fin D) (Fin D) ℝ) (x z : Fin D → ℝ),
        dotProduct x (M *ᵥ z) = dotProduct (Mᵀ *ᵥ x) z := fun M x z ↦ by
      simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    have hquad_nn : 0 ≤ dotProduct y (A *ᵥ y) := by
      have hAsq : CFC.sqrt A * (CFC.sqrt A)ᵀ = A := hApsd.sqrt_mul_transpose_sqrt
      have hdot_eq : dotProduct y (A *ᵥ y) =
          dotProduct ((CFC.sqrt A)ᵀ *ᵥ y) ((CFC.sqrt A)ᵀ *ᵥ y) := by
        conv_lhs => rw [← hAsq, ← Matrix.mulVec_mulVec]
        exact hdot_tr (CFC.sqrt A) y ((CFC.sqrt A)ᵀ *ᵥ y)
      rw [hdot_eq]
      exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
    have hy0 : dotProduct y y = 0 := by
      have hdot : dotProduct y (A *ᵥ y + μ • y) = 0 := by rw [hAy_add, dotProduct_zero]
      rw [dotProduct_add, dotProduct_smul, smul_eq_mul] at hdot
      by_cases hμ0 : μ = 0
      · have hA2v0 : A *ᵥ (A *ᵥ v) = 0 := by
          rw [hA2v, hμ0, zero_pow (by decide : 2 ≠ 0), zero_smul]
        have hsymm : Aᵀ = A := by simpa using hApsd.isHermitian.eq
        have hnorm : dotProduct (A *ᵥ v) (A *ᵥ v) = 0 := by
          calc dotProduct (A *ᵥ v) (A *ᵥ v)
              = dotProduct (Aᵀ *ᵥ v) (A *ᵥ v) := by rw [hsymm]
            _ = dotProduct v (A *ᵥ (A *ᵥ v)) := (hdot_tr A v (A *ᵥ v)).symm
            _ = 0 := by rw [hA2v0, dotProduct_zero]
        have hy_eq : y = A *ᵥ v := by simp [y, hμ0]
        rwa [hy_eq]
      · have hμpos : 0 < μ := lt_of_le_of_ne hμ (Ne.symm hμ0)
        have hy_nn : 0 ≤ dotProduct y y := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (y i)
        nlinarith
    have hy_zero : y = 0 := by
      ext i
      exact mul_self_eq_zero.mp
        ((Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ mul_self_nonneg (y j)).mp hy0 i
          (Finset.mem_univ i))
    have hAv : A *ᵥ v = μ • v := sub_eq_zero.mp hy_zero
    have hfin := congrArg (S⁻¹ *ᵥ ·) ((hrel u).trans hAv)
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_smul] at hfin
    have hSinvS : S⁻¹ * S = 1 := posDef_inv_mul_sqrt hSt
    have hSinvSv : S⁻¹ *ᵥ v = u := by
      dsimp only [v]
      rw [Matrix.mulVec_mulVec, hSinvS, Matrix.one_mulVec]
    rwa [hSinvS, Matrix.one_mulVec, hSinvSv] at hfin

/-- The eigenvalue transfer function `x ↦ x / (1 + x)` from LDA generalized eigenvalues to
supervised CCA canonical correlations is strictly increasing on `[0, ∞)`, preserving the top-`K`
eigenvector ordering. -/
theorem strictMonoOn_ldaToCCA :
    StrictMonoOn (fun x : ℝ ↦ x / (1 + x)) (Set.Ici 0) := by
  intro x hx y hy hxy
  simp only [Set.mem_Ici] at hx hy
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  nlinarith

/-- Nonincreasing LDA generalized eigenvalues `lam : Fin D → ℝ` (`0 ≤ lam k`) map to nonincreasing
supervised CCA canonical correlations `lam k / (1 + lam k)` and squared correlations
`(lam k / (1 + lam k)) ^ 2`. -/
theorem antitone_ldaToCCA {D : ℕ} {lam : Fin D → ℝ}
    (hnonneg : ∀ k : Fin D, 0 ≤ lam k) (hant : Antitone lam) :
    Antitone (fun k : Fin D ↦ lam k / (1 + lam k)) ∧
      Antitone (fun k : Fin D ↦ (lam k / (1 + lam k)) ^ 2) := by
  have h1 : Antitone (fun k : Fin D ↦ lam k / (1 + lam k)) := by
    intro i j hij
    dsimp only
    rcases eq_or_lt_of_le (hant hij) with heq | hlt
    · rw [heq]
    · exact (strictMonoOn_ldaToCCA (hnonneg j) (hnonneg i) hlt).le
  refine ⟨h1, fun i j hij ↦ ?_⟩
  dsimp only
  have hj0 : 0 ≤ lam j / (1 + lam j) := div_nonneg (hnonneg j) (by linarith [hnonneg j])
  nlinarith [h1 hij]

end Papers.arxiv_2205_11508
