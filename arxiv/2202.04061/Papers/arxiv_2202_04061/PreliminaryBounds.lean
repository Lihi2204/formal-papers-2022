module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua Agterberg, Jeremias Sulam,
   "Entrywise Recovery Guarantees for Sparse PCA via Sparsistent Algorithms",
   arXiv:2202.04061v1 (v1), https://arxiv.org/abs/2202.04061. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2202_04061.OrliczConcentration
public import Papers.arxiv_2202_04061.SparsePCAModel

import TauCeti.Analysis.Matrix.Eigenvalues.Interlacing

/-!
# Setup, Assumptions, and Preliminary Bounds

Finite-sample and asymptotic model assumptions (Assumptions 1--5), error terms $\mathcal{E}_1$--
$\mathcal{E}_5$, and preliminary deterministic and high-probability concentration bounds:
principal submatrix spectral concentration (Lemma 1), eigengap separation (Lemma 2), and
Davis--Kahan spectral proximity (Proposition 1) for Joshua Agterberg and Jeremias Sulam,
*Entrywise Recovery Guarantees for Sparse PCA via Sparsistent Algorithms* (`arXiv:2202.04061v1`),
formalized in Lean under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2202_04061.obsMatrix`, `Papers.arxiv_2202_04061.sampleCov`,
  `Papers.arxiv_2202_04061.tildeUJ`, `Papers.arxiv_2202_04061.tildeU`,
  `Papers.arxiv_2202_04061.sigmaSubmatrixPerp`: observation matrix, sample covariance, debiased
  estimators, and orthogonal-complement principal-submatrix component $\Sigma_{JJ}^\perp$.
* `Papers.arxiv_2202_04061.AssumptionDimensions`,
  `Papers.arxiv_2202_04061.SeqAssumptionDimensions`,
  `Papers.arxiv_2202_04061.AssumptionSparsistency`,
  `Papers.arxiv_2202_04061.AssumptionRandomness`,
  `Papers.arxiv_2202_04061.AssumptionEigenvalues`,
  `Papers.arxiv_2202_04061.AssumptionClarity`: finite-sample and asymptotic model Assumptions
  1--5.
* `Papers.arxiv_2202_04061.errTerm1`, `Papers.arxiv_2202_04061.errTerm2`,
  `Papers.arxiv_2202_04061.errTerm3`, `Papers.arxiv_2202_04061.errTerm4`,
  `Papers.arxiv_2202_04061.errTerm5`: error terms $\mathcal{E}_1$--$\mathcal{E}_5$.
* `Papers.arxiv_2202_04061.lem_spectral_bound`, `Papers.arxiv_2202_04061.lem_eigengaps`,
  `Papers.arxiv_2202_04061.lem_dk`: finite-sample preliminary bounds (Lemma 1, Lemma 2, and
  Proposition 1).

## Source correspondence

* `main.tex`, lines 318--413, 505--537, 601--686, 1075--1203.

## Formalization Notes

* None in this module.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped Matrix MatrixOrder NNReal

namespace Papers.arxiv_2202_04061

/-! ### 1. Sample Covariance, Estimators, Model Assumptions, and Error Terms -/

section AssumptionsAndErrorTerms

variable {Ω : Type*}

/-- Observation matrix $X(\omega) = Y(\omega) \Sigma^{1/2} \in \mathbb{R}^{n \times p}$. -/
noncomputable def obsMatrix {n p : ℕ} (S : Matrix (Fin p) (Fin p) ℝ)
    (Y : Fin n → Fin p → Ω → ℝ) (ω : Ω) : Matrix (Fin n) (Fin p) ℝ :=
  Matrix.of (fun q j ↦ Y q j ω) * CFC.sqrt S

theorem obsMatrix_def {n p : ℕ} (S : Matrix (Fin p) (Fin p) ℝ)
    (Y : Fin n → Fin p → Ω → ℝ) (ω : Ω) :
    obsMatrix S Y ω = Matrix.of (fun q j ↦ Y q j ω) * CFC.sqrt S := rfl

/-- Sample covariance matrix $\hat\Sigma(\omega) = \frac{1}{n} X(\omega)^\top X(\omega)$
for observations $X(\omega) = Y(\omega) \Sigma^{1/2}$. -/
noncomputable def sampleCov {n p : ℕ} (S : Matrix (Fin p) (Fin p) ℝ)
    (Y : Fin n → Fin p → Ω → ℝ) (ω : Ω) : Matrix (Fin p) (Fin p) ℝ :=
  empiricalCov (obsMatrix S Y ω)

theorem sampleCov_def {n p : ℕ} (S : Matrix (Fin p) (Fin p) ℝ)
    (Y : Fin n → Fin p → Ω → ℝ) (ω : Ω) :
    sampleCov S Y ω = empiricalCov (obsMatrix S Y ω) := rfl

/-- `sampleCov S Y ω` equals $\Sigma^{1/2} (n^{-1} Y(\omega)^\top Y(\omega)) \Sigma^{1/2}$ by
symmetry of `CFC.sqrt S`. -/
theorem sampleCov_eq_sqrt_mul_noiseSampleGram {n p : ℕ} (S : Matrix (Fin p) (Fin p) ℝ)
    (Y : Fin n → Fin p → Ω → ℝ) (ω : Ω) :
    sampleCov S Y ω = CFC.sqrt S * noiseSampleGram Y ω * CFC.sqrt S := by
  have htr : (CFC.sqrt S)ᵀ = CFC.sqrt S := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S)).isHermitian.eq
  rw [sampleCov_def, empiricalCov_def, obsMatrix_def, Matrix.transpose_mul, htr,
    noiseSampleGram_def]
  simp only [Matrix.mul_assoc, Matrix.mul_smul, Matrix.smul_mul]

/-- Positive semidefiniteness of `sampleCov S Y ω`. -/
theorem sampleCov_posSemidef {n p : ℕ} (S : Matrix (Fin p) (Fin p) ℝ)
    (Y : Fin n → Fin p → Ω → ℝ) (ω : Ω) : (sampleCov S Y ω).PosSemidef :=
  empiricalCov_posSemidef (obsMatrix S Y ω)

/-- Symmetry (`IsHermitian`) of `sampleCov S Y ω`. -/
theorem sampleCov_isHermitian {n p : ℕ} (S : Matrix (Fin p) (Fin p) ℝ)
    (Y : Fin n → Fin p → Ω → ℝ) (ω : Ω) : (sampleCov S Y ω).IsHermitian :=
  (sampleCov_posSemidef S Y ω).isHermitian

/-- Exact covariance error factorization
$\hat\Sigma(\omega) - \Sigma = \Sigma^{1/2} (n^{-1} Y(\omega)^\top Y(\omega) - I_p) \Sigma^{1/2}$
for positive-semidefinite $\Sigma$. -/
theorem sampleCov_sub_eq_sqrt_mul_noiseSampleGram_sub_one {n p : ℕ}
    {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosSemidef) (Y : Fin n → Fin p → Ω → ℝ) (ω : Ω) :
    sampleCov S Y ω - S = CFC.sqrt S * (noiseSampleGram Y ω - 1) * CFC.sqrt S := by
  rw [sampleCov_eq_sqrt_mul_noiseSampleGram, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
    CFC.sqrt_mul_sqrt_self S hS.nonneg]

/-- Support-restricted leading $k$-eigenframe $\tilde U_J(\omega)$ of $\hat\Sigma_{JJ}(\omega)$. -/
noncomputable def tildeUJ {n p : ℕ} (S : Matrix (Fin p) (Fin p) ℝ)
    (Y : Fin n → Fin p → Ω → ℝ) (J : Finset (Fin p)) (k : ℕ) (ω : Ω) : Matrix J (Fin k) ℝ :=
  leadingEigenframe
    ((sampleCov S Y ω).submatrix (Subtype.val : J → Fin p) (Subtype.val : J → Fin p)) k

theorem tildeUJ_def {n p : ℕ} (S : Matrix (Fin p) (Fin p) ℝ) (Y : Fin n → Fin p → Ω → ℝ)
    (J : Finset (Fin p)) (k : ℕ) (ω : Ω) :
    tildeUJ S Y J k ω = leadingEigenframe
      ((sampleCov S Y ω).submatrix (Subtype.val : J → Fin p) (Subtype.val : J → Fin p)) k := rfl

/-- Debiased two-stage sparse PCA estimator $\tilde U(\omega) \in \mathbb{R}^{p \times k}$
produced by `spcaEstimator` applied to $\hat\Sigma(\omega)$. -/
noncomputable def tildeU {n p : ℕ} (sparsePCA : Matrix (Fin p) (Fin p) ℝ → Finset (Fin p))
    (S : Matrix (Fin p) (Fin p) ℝ) (Y : Fin n → Fin p → Ω → ℝ) (k : ℕ) (ω : Ω) :
    Matrix (Fin p) (Fin k) ℝ :=
  spcaEstimator sparsePCA (sampleCov S Y ω) k

theorem tildeU_def {n p : ℕ} (sparsePCA : Matrix (Fin p) (Fin p) ℝ → Finset (Fin p))
    (S : Matrix (Fin p) (Fin p) ℝ) (Y : Fin n → Fin p → Ω → ℝ) (k : ℕ) (ω : Ω) :
    tildeU sparsePCA S Y k ω = spcaEstimator sparsePCA (sampleCov S Y ω) k := rfl

/-- On the exact-support recovery event `sparsePCA (sampleCov S Y ω) = J`,
`tildeU sparsePCA S Y k ω` equals `embedRows J (tildeUJ S Y J k ω)`. -/
theorem tildeU_eq_embedRows_of_support_eq {n p : ℕ}
    (sparsePCA : Matrix (Fin p) (Fin p) ℝ → Finset (Fin p)) (S : Matrix (Fin p) (Fin p) ℝ)
    (Y : Fin n → Fin p → Ω → ℝ) {J : Finset (Fin p)} (k : ℕ) {ω : Ω}
    (hJ : sparsePCA (sampleCov S Y ω) = J) :
    tildeU sparsePCA S Y k ω = embedRows J (tildeUJ S Y J k ω) := by
  rw [tildeU_def, spcaEstimator_def, tildeUJ_def, hJ]

/-- Orthogonal-complement principal-submatrix component
$\Sigma_{JJ}^\perp = \Sigma_{JJ} - U_J \Lambda_k(\Sigma) U_J^\top \in \mathbb{R}^{J \times J}$. -/
noncomputable def sigmaSubmatrixPerp {p : ℕ} (S : Matrix (Fin p) (Fin p) ℝ) (J : Finset (Fin p))
    (k : ℕ) (U : Matrix (Fin p) (Fin k) ℝ) : Matrix J J ℝ :=
  S.submatrix (Subtype.val : J → Fin p) (Subtype.val : J → Fin p) -
    restrictRows J U * topEigenDiag S k * (restrictRows J U)ᵀ

theorem sigmaSubmatrixPerp_def {p : ℕ} (S : Matrix (Fin p) (Fin p) ℝ) (J : Finset (Fin p))
    (k : ℕ) (U : Matrix (Fin p) (Fin k) ℝ) :
    sigmaSubmatrixPerp S J k U =
      S.submatrix (Subtype.val : J → Fin p) (Subtype.val : J → Fin p) -
        restrictRows J U * topEigenDiag S k * (restrictRows J U)ᵀ := rfl

/-- Identification of `sigmaSubmatrixPerp S J k U` with $U_\perp \Lambda_\perp U_\perp^\top$ for
any spectral completion $\Sigma_{JJ} = U_J \Lambda_k(\Sigma) U_J^\top + U_\perp D U_\perp^\top$. -/
theorem sigmaSubmatrixPerp_eq_of_decomp {p : ℕ} {S : Matrix (Fin p) (Fin p) ℝ}
    {J : Finset (Fin p)} {k : ℕ} {U : Matrix (Fin p) (Fin k) ℝ} {r : Type*} [Fintype r]
    [DecidableEq r] {Uperp : Matrix J r ℝ} {d : r → ℝ}
    (hdec : S.submatrix (Subtype.val : J → Fin p) (Subtype.val : J → Fin p) =
      restrictRows J U * topEigenDiag S k * (restrictRows J U)ᵀ +
        Uperp * Matrix.diagonal d * Uperpᵀ) :
    sigmaSubmatrixPerp S J k U = Uperp * Matrix.diagonal d * Uperpᵀ := by
  rw [sigmaSubmatrixPerp_def, hdec, add_sub_cancel_left]

/-- Symmetry, leading-frame annihilation, and spectral-norm bound
$\|\Sigma_{JJ}^\perp\| \le \lambda_{k+1}(\Sigma)$ under `IsSparseLeadingEigenframe S J k U`. -/
theorem sigmaSubmatrixPerp_props {p : ℕ} {S : Matrix (Fin p) (Fin p) ℝ} {J : Finset (Fin p)}
    {k : ℕ} {U : Matrix (Fin p) (Fin k) ℝ} (hU : IsSparseLeadingEigenframe S J k U) :
    (sigmaSubmatrixPerp S J k U).IsHermitian ∧
      sigmaSubmatrixPerp S J k U * restrictRows J U = 0 ∧
      (restrictRows J U)ᵀ * sigmaSubmatrixPerp S J k U = 0 ∧
      Matrix.spectralNorm (sigmaSubmatrixPerp S J k U) ≤ eigenval S k := by
  obtain ⟨Uperp, d, hUp_orth, horth, _, hdec, _, hd_norm⟩ :=
    exists_submatrix_compl_spectral_decomp hU
  have heq := sigmaSubmatrixPerp_eq_of_decomp hdec
  have hherm : (sigmaSubmatrixPerp S J k U).IsHermitian := by
    rw [heq, Matrix.IsHermitian]
    ext i j
    simp [Matrix.mul_apply, Matrix.diagonal_apply, mul_comm, mul_left_comm]
  have hmulR : sigmaSubmatrixPerp S J k U * restrictRows J U = 0 := by
    have horthT : Uperpᵀ * restrictRows J U = 0 := by
      simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_zero] using
        congrArg Matrix.transpose horth
    rw [heq, Matrix.mul_assoc, horthT, Matrix.mul_zero]
  have hmulL : (restrictRows J U)ᵀ * sigmaSubmatrixPerp S J k U = 0 := by
    rw [heq, ← Matrix.mul_assoc (restrictRows J U)ᵀ, ← Matrix.mul_assoc (restrictRows J U)ᵀ,
      horth, Matrix.zero_mul, Matrix.zero_mul]
  have hnorm : Matrix.spectralNorm (sigmaSubmatrixPerp S J k U) ≤ eigenval S k := by
    rw [heq]
    calc Matrix.spectralNorm (Uperp * Matrix.diagonal d * Uperpᵀ)
        ≤ Matrix.spectralNorm (Uperp * Matrix.diagonal d) * Matrix.spectralNorm Uperpᵀ :=
          Matrix.spectralNorm_mul_le _ _
      _ ≤ Matrix.spectralNorm (Uperp * Matrix.diagonal d) * 1 := by
          rw [Matrix.spectralNorm_transpose]
          exact mul_le_mul_of_nonneg_left hUp_orth.spectralNorm_le_one
            (Matrix.spectralNorm_nonneg _)
      _ ≤ (1 * Matrix.spectralNorm (Matrix.diagonal d)) * 1 := by
          refine mul_le_mul_of_nonneg_right
            ((Matrix.spectralNorm_mul_le _ _).trans
              (mul_le_mul_of_nonneg_right hUp_orth.spectralNorm_le_one
                (Matrix.spectralNorm_nonneg _))) zero_le_one
      _ ≤ eigenval S k := by linarith [hd_norm]
  exact ⟨hherm, hmulR, hmulL, hnorm⟩

/-- Finite-sample sample-size and dimension regime:
$1 \le n$, $2 \le p$, $1 \le k \le s$, $s \le n$, and $4 \log p \le n$. -/
def AssumptionDimensions (n p k s : ℕ) : Prop :=
  1 ≤ n ∧ 2 ≤ p ∧ 1 ≤ k ∧ k ≤ s ∧ s ≤ n ∧ 4 * Real.log (p : ℝ) ≤ (n : ℝ)

theorem assumptionDimensions_def (n p k s : ℕ) :
    AssumptionDimensions n p k s ↔
      1 ≤ n ∧ 2 ≤ p ∧ 1 ≤ k ∧ k ≤ s ∧ s ≤ n ∧ 4 * Real.log (p : ℝ) ≤ (n : ℝ) := Iff.rfl

/-- Asymptotic sample-size and dimension scaling regime: $s_m \log(p_m) / n_m \to 0$ and
$k_m / s_m \to 0$ with $1 \le n_m$, $2 \le p_m$, $1 \le k_m \le s_m \le n_m$. -/
def SeqAssumptionDimensions (n p k s : ℕ → ℕ) : Prop :=
  (∀ m, 1 ≤ n m ∧ 2 ≤ p m ∧ 1 ≤ k m ∧ k m ≤ s m ∧ s m ≤ n m) ∧
    Tendsto (fun m ↦ (s m : ℝ) * Real.log (p m : ℝ) / (n m : ℝ)) atTop (𝓝 0) ∧
    Tendsto (fun m ↦ (k m : ℝ) / (s m : ℝ)) atTop (𝓝 0)

theorem seqAssumptionDimensions_def (n p k s : ℕ → ℕ) :
    SeqAssumptionDimensions n p k s ↔
      (∀ m, 1 ≤ n m ∧ 2 ≤ p m ∧ 1 ≤ k m ∧ k m ≤ s m ∧ s m ≤ n m) ∧
      Tendsto (fun m ↦ (s m : ℝ) * Real.log (p m : ℝ) / (n m : ℝ)) atTop (𝓝 0) ∧
      Tendsto (fun m ↦ (k m : ℝ) / (s m : ℝ)) atTop (𝓝 0) := Iff.rfl

/-- Sparsistency condition: the variable-selection procedure `sparsePCA` recovers the true support
$J$ from $\hat\Sigma(\omega)$ outside a measurable failure set of probability at most $\delta$. -/
def AssumptionSparsistency [MeasurableSpace Ω] (P : Measure Ω) {n p : ℕ}
    (sparsePCA : Matrix (Fin p) (Fin p) ℝ → Finset (Fin p)) (S : Matrix (Fin p) (Fin p) ℝ)
    (Y : Fin n → Fin p → Ω → ℝ) (J : Finset (Fin p)) (δ : ℝ) : Prop :=
  MeasurableSet {ω | sparsePCA (sampleCov S Y ω) ≠ J} ∧
    P.real {ω | sparsePCA (sampleCov S Y ω) ≠ J} ≤ δ

theorem assumptionSparsistency_def [MeasurableSpace Ω] (P : Measure Ω) {n p : ℕ}
    (sparsePCA : Matrix (Fin p) (Fin p) ℝ → Finset (Fin p)) (S : Matrix (Fin p) (Fin p) ℝ)
    (Y : Fin n → Fin p → Ω → ℝ) (J : Finset (Fin p)) (δ : ℝ) :
    AssumptionSparsistency P sparsePCA S Y J δ ↔
      MeasurableSet {ω | sparsePCA (sampleCov S Y ω) ≠ J} ∧
      P.real {ω | sparsePCA (sampleCov S Y ω) ≠ J} ≤ δ := Iff.rfl

/-- Sub-Gaussian observation-model randomness condition combining
`IsSparseLeadingEigenframe S J k U` and `IsSubgaussianNoiseMatrix P K Y`. -/
def AssumptionRandomness [MeasurableSpace Ω] (P : Measure Ω) (K : ℝ) {n p : ℕ}
    (S : Matrix (Fin p) (Fin p) ℝ) (J : Finset (Fin p)) (k : ℕ)
    (U : Matrix (Fin p) (Fin k) ℝ) (Y : Fin n → Fin p → Ω → ℝ) : Prop :=
  IsSparseLeadingEigenframe S J k U ∧ IsSubgaussianNoiseMatrix P K Y

theorem assumptionRandomness_def [MeasurableSpace Ω] (P : Measure Ω) (K : ℝ) {n p : ℕ}
    (S : Matrix (Fin p) (Fin p) ℝ) (J : Finset (Fin p)) (k : ℕ)
    (U : Matrix (Fin p) (Fin k) ℝ) (Y : Fin n → Fin p → Ω → ℝ) :
    AssumptionRandomness P K S J k U Y ↔
      IsSparseLeadingEigenframe S J k U ∧ IsSubgaussianNoiseMatrix P K Y := Iff.rfl

/-- Population eigenvalue-separation condition for spectral concentration threshold `η` and
relative gap parameter `ε > 1/64`:
$\eta + \frac{\lambda_{k+1}}{8} \le \frac{\lambda_k}{8}$ and
$2 \lambda_{k+1} < (1 - \varepsilon) \lambda_k$ with $\frac{1}{64} < \varepsilon$. -/
def AssumptionEigenvalues {p : ℕ} (S : Matrix (Fin p) (Fin p) ℝ) (k : ℕ) (η ε : ℝ) : Prop :=
  1 / 64 < ε ∧
    η + eigenval S k / 8 ≤ eigenval S (k - 1) / 8 ∧
    2 * eigenval S k < (1 - ε) * eigenval S (k - 1)

theorem assumptionEigenvalues_def {p : ℕ} (S : Matrix (Fin p) (Fin p) ℝ) (k : ℕ) (η ε : ℝ) :
    AssumptionEigenvalues S k η ε ↔
      1 / 64 < ε ∧
      η + eigenval S k / 8 ≤ eigenval S (k - 1) / 8 ∧
      2 * eigenval S k < (1 - ε) * eigenval S (k - 1) := Iff.rfl

/-- Subspace incoherence and reduced-conditioning condition with parameters `c_inc`, `lam`, `κ`:
$\|U\|_{2\to\infty} \le c_{\mathrm{inc}} \sqrt{k/s}$, $k \le c_{\mathrm{inc}} \sqrt{s}$, and
$\lambda_{k+1} \le \lambda / 2 < \lambda \le \lambda_k \le \lambda_1 \le \kappa \lambda$. -/
def AssumptionClarity {p : ℕ} (S : Matrix (Fin p) (Fin p) ℝ) (J : Finset (Fin p)) (k : ℕ)
    (U : Matrix (Fin p) (Fin k) ℝ) (c_inc lam κ : ℝ) : Prop :=
  0 < lam ∧ 0 < c_inc ∧
    U.maxRowEuclideanNorm ≤ c_inc * Real.sqrt ((k : ℝ) / (J.card : ℝ)) ∧
    (k : ℝ) ≤ c_inc * Real.sqrt (J.card : ℝ) ∧
    eigenval S k ≤ lam / 2 ∧
    lam ≤ eigenval S (k - 1) ∧
    eigenval S 0 ≤ κ * lam

theorem assumptionClarity_def {p : ℕ} (S : Matrix (Fin p) (Fin p) ℝ) (J : Finset (Fin p)) (k : ℕ)
    (U : Matrix (Fin p) (Fin k) ℝ) (c_inc lam κ : ℝ) :
    AssumptionClarity S J k U c_inc lam κ ↔
      0 < lam ∧ 0 < c_inc ∧
      U.maxRowEuclideanNorm ≤ c_inc * Real.sqrt ((k : ℝ) / (J.card : ℝ)) ∧
      (k : ℝ) ≤ c_inc * Real.sqrt (J.card : ℝ) ∧
      eigenval S k ≤ lam / 2 ∧
      lam ≤ eigenval S (k - 1) ∧
      eigenval S 0 ≤ κ * lam := Iff.rfl

/-- First $(2 \to \infty)$ subspace-perturbation error term $\mathcal{E}_1$. -/
noncomputable def errTerm1 {p : ℕ} (S : Matrix (Fin p) (Fin p) ℝ) (J : Finset (Fin p))
    (n k : ℕ) (U : Matrix (Fin p) (Fin k) ℝ) : ℝ :=
  (reducedCondNum S k * eigenval S 0 / (eigenval S (k - 1) - eigenval S k)) *
      ((J.card : ℝ) * Real.log (p : ℝ) / (n : ℝ)) * U.maxRowEuclideanNorm +
    reducedCondNum S k * (k : ℝ) * Real.sqrt (Real.log (p : ℝ) / (n : ℝ)) * U.maxRowEuclideanNorm

/-- Second $(2 \to \infty)$ subspace-perturbation error term $\mathcal{E}_2$. -/
noncomputable def errTerm2 {p : ℕ} (S : Matrix (Fin p) (Fin p) ℝ) (J : Finset (Fin p))
    (n k : ℕ) (U : Matrix (Fin p) (Fin k) ℝ) : ℝ :=
  (eigenval S 0 ^ 2 / (eigenval S (k - 1) - eigenval S k) ^ 2) *
    ((J.card : ℝ) * Real.log (p : ℝ) / (n : ℝ)) * U.maxRowEuclideanNorm

/-- Third $(2 \to \infty)$ subspace-perturbation error term $\mathcal{E}_3$. -/
noncomputable def errTerm3 {p : ℕ} (S : Matrix (Fin p) (Fin p) ℝ) (J : Finset (Fin p))
    (n k : ℕ) (U : Matrix (Fin p) (Fin k) ℝ) : ℝ :=
  Real.sqrt ((J.card : ℝ) * Real.log (p : ℝ) / (n : ℝ)) *
    (reducedCondNum S k * Real.sqrt (eigenval S 0) / (eigenval S (k - 1) - eigenval S k)) *
    min (Real.sqrt (maxEntryNorm S)) (Real.sqrt (eigenval S 0) * U.maxRowEuclideanNorm)

/-- Fourth $(2 \to \infty)$ subspace-perturbation error term $\mathcal{E}_4$. -/
noncomputable def errTerm4 {p : ℕ} (S : Matrix (Fin p) (Fin p) ℝ) (J : Finset (Fin p))
    (n k : ℕ) : ℝ :=
  (eigenval S k / eigenval S (k - 1)) * reducedCondNum S k ^ 2 *
      Real.sqrt ((k : ℝ) * Real.log (p : ℝ) / (n : ℝ)) +
    (eigenval S k / eigenval S (k - 1)) * reducedCondNum S k ^ 3 *
      ((J.card : ℝ) * Real.log (p : ℝ) / (n : ℝ))

/-- Fifth $(2 \to \infty)$ subspace-perturbation error term $\mathcal{E}_5$. -/
noncomputable def errTerm5 {p : ℕ} (S : Matrix (Fin p) (Fin p) ℝ) (J : Finset (Fin p))
    (n k : ℕ) : ℝ :=
  (reducedCondNum S k * eigenval S 0 / (eigenval S (k - 1) - eigenval S k)) *
      ((J.card : ℝ) * Real.log (p : ℝ) / (n : ℝ)) +
    reducedCondNum S k * Real.sqrt ((k : ℝ) * Real.log (p : ℝ) / (n : ℝ))

theorem errTerm1_def {p : ℕ} (S : Matrix (Fin p) (Fin p) ℝ) (J : Finset (Fin p))
    (n k : ℕ) (U : Matrix (Fin p) (Fin k) ℝ) :
    errTerm1 S J n k U =
      (reducedCondNum S k * eigenval S 0 / (eigenval S (k - 1) - eigenval S k)) *
          ((J.card : ℝ) * Real.log (p : ℝ) / (n : ℝ)) * U.maxRowEuclideanNorm +
        reducedCondNum S k * (k : ℝ) * Real.sqrt (Real.log (p : ℝ) / (n : ℝ)) *
          U.maxRowEuclideanNorm := rfl

theorem errTerm2_def {p : ℕ} (S : Matrix (Fin p) (Fin p) ℝ) (J : Finset (Fin p))
    (n k : ℕ) (U : Matrix (Fin p) (Fin k) ℝ) :
    errTerm2 S J n k U =
      (eigenval S 0 ^ 2 / (eigenval S (k - 1) - eigenval S k) ^ 2) *
        ((J.card : ℝ) * Real.log (p : ℝ) / (n : ℝ)) * U.maxRowEuclideanNorm := rfl

theorem errTerm3_def {p : ℕ} (S : Matrix (Fin p) (Fin p) ℝ) (J : Finset (Fin p))
    (n k : ℕ) (U : Matrix (Fin p) (Fin k) ℝ) :
    errTerm3 S J n k U =
      Real.sqrt ((J.card : ℝ) * Real.log (p : ℝ) / (n : ℝ)) *
        (reducedCondNum S k * Real.sqrt (eigenval S 0) / (eigenval S (k - 1) - eigenval S k)) *
        min (Real.sqrt (maxEntryNorm S))
          (Real.sqrt (eigenval S 0) * U.maxRowEuclideanNorm) := rfl

theorem errTerm4_def {p : ℕ} (S : Matrix (Fin p) (Fin p) ℝ) (J : Finset (Fin p)) (n k : ℕ) :
    errTerm4 S J n k =
      (eigenval S k / eigenval S (k - 1)) * reducedCondNum S k ^ 2 *
          Real.sqrt ((k : ℝ) * Real.log (p : ℝ) / (n : ℝ)) +
        (eigenval S k / eigenval S (k - 1)) * reducedCondNum S k ^ 3 *
          ((J.card : ℝ) * Real.log (p : ℝ) / (n : ℝ)) := rfl

theorem errTerm5_def {p : ℕ} (S : Matrix (Fin p) (Fin p) ℝ) (J : Finset (Fin p)) (n k : ℕ) :
    errTerm5 S J n k =
      (reducedCondNum S k * eigenval S 0 / (eigenval S (k - 1) - eigenval S k)) *
          ((J.card : ℝ) * Real.log (p : ℝ) / (n : ℝ)) +
        reducedCondNum S k * Real.sqrt ((k : ℝ) * Real.log (p : ℝ) / (n : ℝ)) := rfl

end AssumptionsAndErrorTerms

/-! ### 2. Dimension-Ratio Helpers and Preliminary Bounds (Lemma 1, Lemma 2, Proposition 1) -/

section PreliminaryBounds

private lemma exp_half_le_two_aux : Real.exp (1 / 2 : ℝ) ≤ 2 := by
  have := Real.add_one_le_exp (-1 / 2 : ℝ)
  have hmul := mul_le_mul_of_nonneg_right this (Real.exp_nonneg (1 / 2 : ℝ))
  rw [show (-1 / 2 : ℝ) + 1 = 1 / 2 by ring, ← Real.exp_add,
    show (-1 / 2 : ℝ) + 1 / 2 = 0 by ring, Real.exp_zero] at hmul
  linarith [Real.exp_pos (1 / 2 : ℝ)]

/-- Lower bound $\frac{1}{2} \le \log p$ whenever $2 \le p$. -/
theorem half_le_log_of_two_le {p : ℕ} (hp : 2 ≤ p) : (1 / 2 : ℝ) ≤ Real.log (p : ℝ) := by
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast lt_of_lt_of_le zero_lt_two hp
  exact (Real.le_log_iff_exp_le hp_pos).mpr (exp_half_le_two_aux.trans (by exact_mod_cast hp))

/-- Quadratic comparison $(\sqrt{s/n} + \sqrt{\log(p)/n})^2 \le 6 s \log(p)/n$ for $1 \le s$,
$2 \le p$, and $1 \le n$. -/
theorem sq_sqrt_div_add_sqrt_log_div_le {s p n : ℕ} (hs : 1 ≤ s) (hp : 2 ≤ p) (hn : 1 ≤ n) :
    (Real.sqrt ((s : ℝ) / (n : ℝ)) + Real.sqrt (Real.log (p : ℝ) / (n : ℝ))) ^ 2 ≤
      6 * ((s : ℝ) * Real.log (p : ℝ) / (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hs_ge1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hlog_ge : (1 / 2 : ℝ) ≤ Real.log (p : ℝ) := half_le_log_of_two_le hp
  have hlogp_nn : 0 ≤ Real.log (p : ℝ) := by linarith
  have ha : (s : ℝ) / (n : ℝ) ≤ 2 * ((s : ℝ) * Real.log (p : ℝ) / (n : ℝ)) := by
    rw [mul_div_assoc']; apply div_le_div_of_nonneg_right _ hn_pos.le
    nlinarith [Nat.cast_nonneg (α := ℝ) s]
  have hb : Real.log (p : ℝ) / (n : ℝ) ≤ (s : ℝ) * Real.log (p : ℝ) / (n : ℝ) :=
    div_le_div_of_nonneg_right (le_mul_of_one_le_left hlogp_nn hs_ge1) hn_pos.le
  have hab : 2 * Real.sqrt ((s : ℝ) / (n : ℝ)) * Real.sqrt (Real.log (p : ℝ) / (n : ℝ)) ≤
      (s : ℝ) / (n : ℝ) + Real.log (p : ℝ) / (n : ℝ) := by
    nlinarith [sq_nonneg (Real.sqrt ((s : ℝ) / (n : ℝ)) - Real.sqrt (Real.log (p : ℝ) / (n : ℝ))),
      Real.sq_sqrt (div_nonneg (Nat.cast_nonneg s) hn_pos.le),
      Real.sq_sqrt (div_nonneg hlogp_nn hn_pos.le)]
  rw [add_sq, Real.sq_sqrt (div_nonneg (Nat.cast_nonneg s) hn_pos.le),
    Real.sq_sqrt (div_nonneg hlogp_nn hn_pos.le)]
  linarith

/-- Linear root comparison $\sqrt{s/n} + \sqrt{\log(p)/n} \le 3 \sqrt{s \log(p)/n}$ for $1 \le s$,
$2 \le p$, and $1 \le n$. -/
theorem sqrt_div_add_sqrt_log_div_le_three_mul {s p n : ℕ} (hs : 1 ≤ s) (hp : 2 ≤ p)
    (hn : 1 ≤ n) :
    Real.sqrt ((s : ℝ) / (n : ℝ)) + Real.sqrt (Real.log (p : ℝ) / (n : ℝ)) ≤
      3 * Real.sqrt ((s : ℝ) * Real.log (p : ℝ) / (n : ℝ)) := by
  have hlog_ge : (1 / 2 : ℝ) ≤ Real.log (p : ℝ) := half_le_log_of_two_le hp
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hprod_nn : 0 ≤ (s : ℝ) * Real.log (p : ℝ) / (n : ℝ) :=
    div_nonneg (mul_nonneg (Nat.cast_nonneg s) (by linarith)) hn_pos.le
  refine (sq_le_sq₀ (by positivity) (by positivity)).mp ?_
  rw [mul_pow, Real.sq_sqrt hprod_nn]
  nlinarith [sq_sqrt_div_add_sqrt_log_div_le hs hp hn]

/-- Invertibility, spectral-norm upper bound, and diagonal inverse formula for
`topEigenDiag A k` whenever every top-$k$ diagonal entry is at least $c > 0$. -/
theorem topEigenDiag_inv_props {J : Type*} [Fintype J] [DecidableEq J] {k : ℕ}
    {A : Matrix J J ℝ} {c : ℝ} (hc : 0 < c) (hlb : ∀ j : Fin k, c ≤ eigenval A j.val) :
    IsUnit (topEigenDiag A k).det ∧
      Matrix.spectralNorm (topEigenDiag A k)⁻¹ ≤ c⁻¹ ∧
      (topEigenDiag A k)⁻¹ = Matrix.diagonal (fun j : Fin k ↦ (eigenval A j.val)⁻¹) := by
  have hpos : ∀ j : Fin k, 0 < eigenval A j.val := fun j ↦ lt_of_lt_of_le hc (hlb j)
  have hdet_ne : (topEigenDiag A k).det ≠ 0 := by
    rw [topEigenDiag_def, Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun j _ ↦ (hpos j).ne'
  have hinv_eq : (topEigenDiag A k)⁻¹ =
      Matrix.diagonal (fun j : Fin k ↦ (eigenval A j.val)⁻¹) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [topEigenDiag_def]
    exact diagonal_mul_diagonal_inv_eq_one hc hlb
  refine ⟨isUnit_iff_ne_zero.mpr hdet_ne, ?_, hinv_eq⟩
  rw [hinv_eq]
  exact spectralNorm_diagonal_inv_le hc hlb

variable {Ω : Type*}

/-- Principal submatrix spectral concentration threshold
$\eta = C_K \lambda_1(\Sigma) (\sqrt{|J|/n} + \sqrt{\log(p)/n})$. -/
noncomputable def spectralConcRadius {p : ℕ} (K : ℝ) (S : Matrix (Fin p) (Fin p) ℝ)
    (J : Finset (Fin p)) (n : ℕ) : ℝ :=
  specConcConst K * eigenval S 0 *
    (Real.sqrt ((J.card : ℝ) / (n : ℝ)) + Real.sqrt (Real.log (p : ℝ) / (n : ℝ)))

theorem spectralConcRadius_def {p : ℕ} (K : ℝ) (S : Matrix (Fin p) (Fin p) ℝ)
    (J : Finset (Fin p)) (n : ℕ) :
    spectralConcRadius K S J n =
      specConcConst K * eigenval S 0 *
        (Real.sqrt ((J.card : ℝ) / (n : ℝ)) + Real.sqrt (Real.log (p : ℝ) / (n : ℝ))) := rfl

/-- Failure event $\{\omega : \|\hat\Sigma_{JJ}(\omega) - \Sigma_{JJ}\| >
\mathrm{spectralConcRadius}\,K\,\Sigma\,J\,n\}$ for principal submatrix concentration. -/
def spectralBadEvent {n p : ℕ} (K : ℝ) (S : Matrix (Fin p) (Fin p) ℝ)
    (Y : Fin n → Fin p → Ω → ℝ) (J : Finset (Fin p)) : Set Ω :=
  {ω | spectralConcRadius K S J n <
    Matrix.spectralNorm
      ((sampleCov S Y ω - S).submatrix (Subtype.val : J → Fin p) (Subtype.val : J → Fin p))}

theorem spectralBadEvent_def {n p : ℕ} (K : ℝ) (S : Matrix (Fin p) (Fin p) ℝ)
    (Y : Fin n → Fin p → Ω → ℝ) (J : Finset (Fin p)) :
    spectralBadEvent K S Y J =
      {ω | spectralConcRadius K S J n <
        Matrix.spectralNorm ((sampleCov S Y ω - S).submatrix
          (Subtype.val : J → Fin p) (Subtype.val : J → Fin p))} := rfl

@[simp]
theorem notMem_spectralBadEvent_iff {n p : ℕ} {K : ℝ} {S : Matrix (Fin p) (Fin p) ℝ}
    {Y : Fin n → Fin p → Ω → ℝ} {J : Finset (Fin p)} {ω : Ω} :
    ω ∉ spectralBadEvent K S Y J ↔
      Matrix.spectralNorm
        ((sampleCov S Y ω - S).submatrix (Subtype.val : J → Fin p) (Subtype.val : J → Fin p)) ≤
        spectralConcRadius K S J n := by
  simp [spectralBadEvent_def]

variable [MeasurableSpace Ω]

/-- Principal submatrix spectral concentration: for $1 \le n$, $2 \le p$, positive-semidefinite
$\Sigma \in \mathbb{R}^{p \times p}$, `IsSubgaussianNoiseMatrix P K Y`, and any support
$J \subseteq \mathrm{Fin}\,p$ with $|J| \le n$ and $4 \log p \le n$, the principal submatrix
deviation event `spectralBadEvent K S Y J` is measurable and has probability at most
$2 p^{-4}$. -/
theorem lem_spectral_bound {P : Measure Ω} {n p : ℕ} (hn : 1 ≤ n) (hp : 2 ≤ p) {K : ℝ}
    {Y : Fin n → Fin p → Ω → ℝ} (hY : IsSubgaussianNoiseMatrix P K Y)
    {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosSemidef) {J : Finset (Fin p)}
    (hJn : J.card ≤ n) (hlogn : 4 * Real.log (p : ℝ) ≤ (n : ℝ)) :
    MeasurableSet (spectralBadEvent K S Y J) ∧
      P.real (spectralBadEvent K S Y J) ≤ 2 * ((p : ℝ) ^ 4)⁻¹ := by
  rw [spectralBadEvent_def, spectralConcRadius_def]
  have hnorm : Matrix.spectralNorm S = eigenval S 0 :=
    (eigenval_zero_eq_spectralNorm_of_posSemidef hS).symm
  have hhat : ∀ ω, (sampleCov S Y ω - S).submatrix (Subtype.val : J → Fin p)
      (Subtype.val : J → Fin p) =
      Matrix.submatrix (CFC.sqrt S * noiseSampleGram Y ω * CFC.sqrt S - S)
        (Subtype.val : J → Fin p) (Subtype.val : J → Fin p) :=
    fun ω ↦ by rw [sampleCov_eq_sqrt_mul_noiseSampleGram]
  simp_rw [hhat, ← hnorm]
  exact principal_submatrix_spectral_concentration hn hp hY hS hJn hlogn

/-- Deterministic eigenvalue-gap lemma on the principal submatrix $J$: whenever
$\|\hat\Sigma_{JJ} - \Sigma_{JJ}\| \le \eta$ and `AssumptionEigenvalues S k η ε` holds under
`IsSparseLeadingEigenframe S J k U`, the top $k$ eigenvalues of $\Sigma_{JJ}$ and
$\hat\Sigma_{JJ}$ are separated and $\tilde\lambda_k \ge \frac{7}{8}\lambda_k \ge \lambda_k / 4$. -/
theorem eigengaps_deterministic {p : ℕ} {S hatS : Matrix (Fin p) (Fin p) ℝ}
    {J : Finset (Fin p)} {k : ℕ} {U : Matrix (Fin p) (Fin k) ℝ} {η ε : ℝ}
    (hk1 : 1 ≤ k) (hU : IsSparseLeadingEigenframe S J k U) (hhatS : hatS.IsHermitian)
    (hconc : Matrix.spectralNorm
      ((hatS - S).submatrix (Subtype.val : J → Fin p) (Subtype.val : J → Fin p)) ≤ η)
    (heps : 1 / 64 < ε) (hgap_η : η + eigenval S k / 8 ≤ eigenval S (k - 1) / 8)
    (h2lam : 2 * eigenval S k < (1 - ε) * eigenval S (k - 1)) :
    let S_JJ := S.submatrix (Subtype.val : J → Fin p) (Subtype.val : J → Fin p)
    let hatS_JJ := hatS.submatrix (Subtype.val : J → Fin p) (Subtype.val : J → Fin p)
    (0 < eigenval S (k - 1) - eigenval S k) ∧
      (0 ≤ eigenval S k) ∧
      (0 < eigenval S (k - 1)) ∧
      (eigenval S (k - 1) - eigenval hatS_JJ k ≥ (eigenval S (k - 1) - eigenval S k) / 8) ∧
      (eigenval hatS_JJ (k - 1) - eigenval S k ≥ (eigenval S (k - 1) - eigenval S k) / 8) ∧
      (eigenval hatS_JJ (k - 1) ≥ eigenval S (k - 1) / 4) ∧
      (eigenval hatS_JJ (k - 1) ≥ (7 / 8 : ℝ) * eigenval S (k - 1)) ∧
      (|eigenval hatS_JJ (k - 1) - eigenval S (k - 1)| ≤ (eigenval S (k - 1) - eigenval S k) / 8) ∧
      (|eigenval hatS_JJ k - eigenval S_JJ k| ≤ (eigenval S (k - 1) - eigenval S k) / 8) ∧
      (η ≤ (eigenval S (k - 1) - eigenval S k) / 8) := by
  intro S_JJ hatS_JJ
  have hlamk_nn : 0 ≤ eigenval S k := eigenval_nonneg_of_posSemidef hU.1 k
  have hlamk_le : eigenval S k ≤ eigenval S (k - 1) :=
    eigenval_antitone hU.1 (Nat.sub_le k 1)
  have hlamkm1_pos : 0 < eigenval S (k - 1) := by nlinarith
  have hdiff_pos : 0 < eigenval S (k - 1) - eigenval S k := by nlinarith
  have hη_le : η ≤ (eigenval S (k - 1) - eigenval S k) / 8 := by linarith
  have hSJJ_herm : S_JJ.IsHermitian := hU.1.isHermitian.submatrix Subtype.val
  have hhatJJ_herm : hatS_JJ.IsHermitian := hhatS.submatrix Subtype.val
  have hsub_eq : hatS_JJ - S_JJ =
      (hatS - S).submatrix (Subtype.val : J → Fin p) (Subtype.val : J → Fin p) := by
    ext i j; simp [hatS_JJ, S_JJ]
  have hweyl_k : |eigenval hatS_JJ k - eigenval S_JJ k| ≤ η :=
    (abs_eigenval_sub_le_spectralNorm hhatJJ_herm hSJJ_herm k).trans (hsub_eq ▸ hconc)
  have hweyl_km1 : |eigenval hatS_JJ (k - 1) - eigenval S_JJ (k - 1)| ≤ η :=
    (abs_eigenval_sub_le_spectralNorm hhatJJ_herm hSJJ_herm (k - 1)).trans (hsub_eq ▸ hconc)
  have hSJJ_km1 : eigenval S_JJ (k - 1) = eigenval S (k - 1) :=
    eigenval_submatrix_eq_of_lt hU (by omega)
  have hSJJ_k_le : eigenval S_JJ k ≤ eigenval S k := eigenval_submatrix_le hU.1 J k
  rw [hSJJ_km1] at hweyl_km1
  have h1 : eigenval S (k - 1) - eigenval hatS_JJ k ≥ (eigenval S (k - 1) - eigenval S k) / 8 := by
    have := (abs_le.mp hweyl_k).2; linarith
  have h2 : eigenval hatS_JJ (k - 1) - eigenval S k ≥ (eigenval S (k - 1) - eigenval S k) / 8 := by
    have := (abs_le.mp hweyl_km1).1; linarith
  have h3 : eigenval hatS_JJ (k - 1) ≥ eigenval S (k - 1) / 4 := by
    have := (abs_le.mp hweyl_km1).1; linarith
  have h3_78 : eigenval hatS_JJ (k - 1) ≥ (7 / 8 : ℝ) * eigenval S (k - 1) := by
    have := (abs_le.mp hweyl_km1).1; linarith
  exact ⟨hdiff_pos, hlamk_nn, hlamkm1_pos, h1, h2, h3, h3_78, hweyl_km1.trans hη_le,
    hweyl_k.trans hη_le, hη_le⟩

/-- High-probability sample eigengap separation: under `AssumptionDimensions`,
`AssumptionRandomness`, and `AssumptionEigenvalues` (with
$\eta = \mathrm{spectralConcRadius}\,K\,\Sigma\,J\,n$), outside `spectralBadEvent K S Y J` of
probability at most $2 p^{-4}$, $\lambda_k - \tilde\lambda_{k+1} \ge
\frac{1}{8}(\lambda_k - \lambda_{k+1})$, $\tilde\lambda_k - \lambda_{k+1} \ge
\frac{1}{8}(\lambda_k - \lambda_{k+1})$, and $\tilde\lambda_k \ge \lambda_k / 4$. -/
theorem lem_eigengaps {P : Measure Ω} {n p k : ℕ} {S : Matrix (Fin p) (Fin p) ℝ}
    {J : Finset (Fin p)} {U : Matrix (Fin p) (Fin k) ℝ} {Y : Fin n → Fin p → Ω → ℝ} {K ε : ℝ}
    (hdim : AssumptionDimensions n p k J.card)
    (hrand : AssumptionRandomness P K S J k U Y)
    (heig : AssumptionEigenvalues S k (spectralConcRadius K S J n) ε) :
    MeasurableSet (spectralBadEvent K S Y J) ∧
      P.real (spectralBadEvent K S Y J) ≤ 2 * ((p : ℝ) ^ 4)⁻¹ ∧
      ∀ ω ∉ spectralBadEvent K S Y J,
        let hatS_JJ := (sampleCov S Y ω).submatrix (Subtype.val : J → Fin p)
          (Subtype.val : J → Fin p)
        eigenval S (k - 1) - eigenval hatS_JJ k ≥ (eigenval S (k - 1) - eigenval S k) / 8 ∧
          eigenval hatS_JJ (k - 1) - eigenval S k ≥ (eigenval S (k - 1) - eigenval S k) / 8 ∧
          eigenval hatS_JJ (k - 1) ≥ eigenval S (k - 1) / 4 := by
  obtain ⟨hn, hp, hk1, _, hJn, hlogn⟩ := hdim
  have hconc := lem_spectral_bound hn hp hrand.2 hrand.1.1 hJn hlogn
  refine ⟨hconc.1, hconc.2, fun ω hω ↦ ?_⟩
  have hdet := eigengaps_deterministic hk1 hrand.1 (sampleCov_isHermitian S Y ω)
    (notMem_spectralBadEvent_iff.mp hω) heig.1 heig.2.1 heig.2.2
  exact ⟨hdet.2.2.2.1, hdet.2.2.2.2.1, hdet.2.2.2.2.2.1⟩

private lemma proj_self_eq_one_of_card_eq {J : Type*} [Fintype J] [DecidableEq J] {k : ℕ}
    (hcard : Fintype.card J = k) {V : Matrix J (Fin k) ℝ} (hV : V.IsOrthonormalCols) :
    V * Vᵀ = 1 := by
  let e : Fin k ≃ J := (finCongr hcard.symm).trans (Fintype.equivFin J).symm
  have hcols := Matrix.isOrthonormalCols_iff.mp hV
  let M : Matrix J J ℝ := V.submatrix id e.symm
  have hM : Mᵀ * M = 1 := by
    ext i₁ i₂
    simpa [M, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using
      congrFun (congrFun hcols (e.symm i₁)) (e.symm i₂)
  have hM' := mul_eq_one_comm.mp hM
  ext i₁ i₂
  simpa [M, Matrix.mul_apply, Matrix.transpose_apply] using
    ((e.symm.sum_comp (fun j : Fin k ↦ V i₁ j * V i₂ j)).symm).trans
      (congrFun (congrFun hM' i₁) i₂)

/-- High-probability Davis--Kahan spectral projector proximity: under `AssumptionDimensions`,
`AssumptionRandomness`, and `AssumptionEigenvalues`, outside `spectralBadEvent K S Y J` of
probability at most $2 p^{-4}$,
$\|U_J U_J^\top - \tilde U_J \tilde U_J^\top\| \le
\frac{8 C_K \lambda_1}{\lambda_k - \lambda_{k+1}}(\sqrt{|J|/n} + \sqrt{\log(p)/n})$. -/
theorem lem_dk {P : Measure Ω} {n p k : ℕ} {S : Matrix (Fin p) (Fin p) ℝ}
    {J : Finset (Fin p)} {U : Matrix (Fin p) (Fin k) ℝ} {Y : Fin n → Fin p → Ω → ℝ} {K ε : ℝ}
    (hdim : AssumptionDimensions n p k J.card)
    (hrand : AssumptionRandomness P K S J k U Y)
    (heig : AssumptionEigenvalues S k (spectralConcRadius K S J n) ε) :
    MeasurableSet (spectralBadEvent K S Y J) ∧
      P.real (spectralBadEvent K S Y J) ≤ 2 * ((p : ℝ) ^ 4)⁻¹ ∧
      ∀ ω ∉ spectralBadEvent K S Y J,
        Matrix.spectralNorm (restrictRows J U * (restrictRows J U)ᵀ -
            tildeUJ S Y J k ω * (tildeUJ S Y J k ω)ᵀ) ≤
          8 * spectralConcRadius K S J n / (eigenval S (k - 1) - eigenval S k) := by
  obtain ⟨hn, hp, hk1, hks, hJn, hlogn⟩ := hdim
  have hconc := lem_spectral_bound hn hp hrand.2 hrand.1.1 hJn hlogn
  refine ⟨hconc.1, hconc.2, fun ω hω ↦ ?_⟩
  have hle := notMem_spectralBadEvent_iff.mp hω
  have hhat_herm := sampleCov_isHermitian S Y ω
  have hdet := eigengaps_deterministic hk1 hrand.1 hhat_herm hle heig.1 heig.2.1 heig.2.2
  rcases hks.lt_or_eq with hk_lt | hk_eq
  · have hhatJJ_herm : ((sampleCov S Y ω).submatrix (Subtype.val : J → Fin p)
        (Subtype.val : J → Fin p)).IsHermitian := hhat_herm.submatrix Subtype.val
    have hcard_lt : k < Fintype.card J := by rw [Fintype.card_coe]; exact hk_lt
    have hdk := davis_kahan_proj_bound (m := J) hk1 hcard_lt
      (isLeadingEigenframe_restrictRows hrand.1)
      (isLeadingEigenframe_leadingEigenframe hhatJJ_herm (by rw [Fintype.card_coe]; exact hks))
      (by
        rw [eigenval_submatrix_eq_of_lt hrand.1 (by omega)]
        linarith [hdet.2.2.2.1, hdet.1])
    rw [eigenval_submatrix_eq_of_lt hrand.1 (by omega)] at hdk
    have hgap_pos : 0 < (eigenval S (k - 1) - eigenval S k) / 8 := by linarith [hdet.1]
    have hsub_eq : (sampleCov S Y ω).submatrix (Subtype.val : J → Fin p)
          (Subtype.val : J → Fin p) -
        S.submatrix (Subtype.val : J → Fin p) (Subtype.val : J → Fin p) =
        (sampleCov S Y ω - S).submatrix (Subtype.val : J → Fin p)
          (Subtype.val : J → Fin p) := by ext i j; simp
    have h1 : Matrix.spectralNorm (restrictRows J U * (restrictRows J U)ᵀ -
          tildeUJ S Y J k ω * (tildeUJ S Y J k ω)ᵀ) ≤
        Matrix.spectralNorm
          ((sampleCov S Y ω - S).submatrix (Subtype.val : J → Fin p)
            (Subtype.val : J → Fin p)) /
          (eigenval S (k - 1) -
            eigenval ((sampleCov S Y ω).submatrix (Subtype.val : J → Fin p)
              (Subtype.val : J → Fin p)) k) := by
      simpa only [tildeUJ_def, hsub_eq] using hdk
    have hdiv := div_le_div₀ ((Matrix.spectralNorm_nonneg _).trans hle) hle hgap_pos hdet.2.2.2.1
    refine h1.trans (hdiv.trans_eq ?_)
    rw [div_div_eq_mul_div]; ring
  · have hcard : Fintype.card J = k := by rw [Fintype.card_coe]; exact hk_eq.symm
    have hU_orth := proj_self_eq_one_of_card_eq hcard (restrictRows_isOrthonormalCols hrand.1)
    have hUt_cols := (isLeadingEigenframe_leadingEigenframe (hhat_herm.submatrix Subtype.val)
      (by rw [hcard])).2.1
    rw [← tildeUJ_def] at hUt_cols
    have hUtilde_orth := proj_self_eq_one_of_card_eq hcard hUt_cols
    rw [hU_orth, hUtilde_orth, sub_self, Matrix.spectralNorm_zero, spectralConcRadius_def]
    have hK_nn : 0 ≤ specConcConst K := by rw [specConcConst_def]; positivity
    have hS0_nn : 0 ≤ eigenval S 0 := eigenval_nonneg_of_posSemidef hrand.1.1 0
    have hgap_nn : 0 ≤ eigenval S (k - 1) - eigenval S k := le_of_lt hdet.1
    positivity

/-- Multiplicative-root form of `lem_dk`: outside `spectralBadEvent K S Y J`,
$\|U_J U_J^\top - \tilde U_J \tilde U_J^\top\| \le
\frac{24 C_K \lambda_1}{\lambda_k - \lambda_{k+1}} \sqrt{|J| \log(p) / n}$. -/
theorem lem_dk_sqrt_mul {P : Measure Ω} {n p k : ℕ} {S : Matrix (Fin p) (Fin p) ℝ}
    {J : Finset (Fin p)} {U : Matrix (Fin p) (Fin k) ℝ} {Y : Fin n → Fin p → Ω → ℝ} {K ε : ℝ}
    (hdim : AssumptionDimensions n p k J.card)
    (hrand : AssumptionRandomness P K S J k U Y)
    (heig : AssumptionEigenvalues S k (spectralConcRadius K S J n) ε) :
    MeasurableSet (spectralBadEvent K S Y J) ∧
      P.real (spectralBadEvent K S Y J) ≤ 2 * ((p : ℝ) ^ 4)⁻¹ ∧
      ∀ ω ∉ spectralBadEvent K S Y J,
        Matrix.spectralNorm (restrictRows J U * (restrictRows J U)ᵀ -
            tildeUJ S Y J k ω * (tildeUJ S Y J k ω)ᵀ) ≤
          24 * specConcConst K * eigenval S 0 / (eigenval S (k - 1) - eigenval S k) *
            Real.sqrt ((J.card : ℝ) * Real.log (p : ℝ) / (n : ℝ)) := by
  have hdk := lem_dk hdim hrand heig
  refine ⟨hdk.1, hdk.2.1, fun ω hω ↦ (hdk.2.2 ω hω).trans ?_⟩
  obtain ⟨hn, hp, hk1, hks, _, _⟩ := hdim
  have hdet := eigengaps_deterministic hk1 hrand.1 (sampleCov_isHermitian S Y ω)
    (notMem_spectralBadEvent_iff.mp hω) heig.1 heig.2.1 heig.2.2
  have hK_nn : 0 ≤ specConcConst K := by rw [specConcConst_def]; positivity
  have hS0_nn : 0 ≤ eigenval S 0 := eigenval_nonneg_of_posSemidef hrand.1.1 0
  have hgap_nn : 0 ≤ eigenval S (k - 1) - eigenval S k := le_of_lt hdet.1
  have h3 := sqrt_div_add_sqrt_log_div_le_three_mul (hk1.trans hks) hp hn
  rw [spectralConcRadius_def]
  calc 8 * (specConcConst K * eigenval S 0 *
            (Real.sqrt ((J.card : ℝ) / (n : ℝ)) + Real.sqrt (Real.log (p : ℝ) / (n : ℝ)))) /
          (eigenval S (k - 1) - eigenval S k)
      = (8 * specConcConst K * eigenval S 0 / (eigenval S (k - 1) - eigenval S k)) *
          (Real.sqrt ((J.card : ℝ) / (n : ℝ)) + Real.sqrt (Real.log (p : ℝ) / (n : ℝ))) := by ring
    _ ≤ (8 * specConcConst K * eigenval S 0 / (eigenval S (k - 1) - eigenval S k)) *
          (3 * Real.sqrt ((J.card : ℝ) * Real.log (p : ℝ) / (n : ℝ))) :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = 24 * specConcConst K * eigenval S 0 / (eigenval S (k - 1) - eigenval S k) *
          Real.sqrt ((J.card : ℝ) * Real.log (p : ℝ) / (n : ℝ)) := by ring

end PreliminaryBounds

end Papers.arxiv_2202_04061

end
