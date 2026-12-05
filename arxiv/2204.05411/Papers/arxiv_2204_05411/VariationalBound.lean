module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jixiang Qing, Henry B. Moss, Tom Dhaene,
   Ivo Couckuyt, "$\{\text{PF}\}^2$ES: Parallel Feasible Pareto Frontier Entropy Search for
   Multi-Objective Bayesian Optimization", arXiv:2204.05411 (v1),
   https://arxiv.org/abs/2204.05411. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_05411.Defs
public import PaperLib.InformationTheory.KullbackLeibler.MutualInformation
public import PaperLib.Analysis.Matrix.SchurLoewner
public import PaperLib.LinearAlgebra.Matrix.BlockCholesky
public import TauCeti.InformationTheory.KullbackLeibler.ChainRule
public import Mathlib.Probability.ConditionalProbability

import Mathlib.Probability.Kernel.Disintegration.Unique

/-!
# Variational Mutual-Information Lower Bounds for `arxiv-2204.05411` ($\{\text{PF}\}^2$ES)

Formalizes the information-theoretic foundations and Gaussian-process posterior covariance
structure of $\{\text{PF}\}^2$ES (`arXiv:2204.05411v1`) under standard Lean axioms, built on
`InformationTheory.mutualInfo`, `TauCeti.klDiv_compProd_right`,
`TauCeti.klDiv_eq_klDiv_fst_add_lintegral_condKernel`,
`Matrix.posSemidef_schurComplement_of_fromBlocks`, `Matrix.posDef_schurComplement_of_fromBlocks`,
`TauCeti.cholesky`, and `ProbabilityTheory.cond`.

## Main declarations

- Section 2.2 Eq. (2) & Appendix C.2: `gpPosteriorCov`, `gpPosteriorCov_posSemidef`,
  `gpPosteriorCov_posDef`, `gpPosteriorCovCholesky`, `gpPosteriorCovCholesky_mul_transpose`,
  `gpPosteriorVar_nonneg`, `gpPosteriorVar_pos`.
- Section 3.1 Eq. (4): `mutualInfo_compProd_eq_lintegral`, `mutualInfo_eq_lintegral_condKernel`,
  `klDiv_eq_integral_llr_add_klDiv_variational`, `mutualInfo_eq_variational_add_klDiv`,
  `variational_lower_bound_of_mutualInfo`.
- Section 3.1 Eq. (5)–(6): `klDiv_eq_klDiv_cond_add_pf2esIntegrand`, `pf2esIntegrand_le_klDiv`,
  `pf2esExactENNReal_le_mutualInfo`, `toReal_mutualInfo_eq_pf2esExact_add_cond_klDiv`,
  `pf2esExact_le_toReal_mutualInfo`, `pf2esExact_eq_toReal_mutualInfo_iff_compProd`, plus MOO and
  CMOO specializations.

## Source correspondence

Formalized from `sample_paper.tex` (`arXiv:2204.05411v1`):
- Section 2.2 Eq. (2): GP posterior variance and covariance Schur complements.
- Section 3.1 Eq. (4): variational lower bound of
  mutual information with exact KL gap.
- Section 3.1 Eq. (5)–(6): truncated
  conditional distribution and exact $\{\text{PF}\}^2$ES lower bound.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2204_05411

open MeasureTheory InformationTheory ProbabilityTheory Set Real
open scoped NNReal ENNReal BigOperators Matrix

/-! ### Section 2.2 Eq. (2) & Appendix C.2: GP Posterior Covariance & Cholesky Factor -/

section GaussianProcessCovariance

/-- Gaussian Process batch posterior covariance matrix
`k(X, X) - k(X)ᵀ K⁻¹ k(X)` at `q` query points given `N` training points
(Section 2.2, Eq. 2 & Appendix C.2). -/
noncomputable def gpPosteriorCov {q N : ℕ} (K : Matrix (Fin N) (Fin N) ℝ)
    (Kxx : Matrix (Fin q) (Fin q) ℝ) (Kx : Matrix (Fin N) (Fin q) ℝ) :
    Matrix (Fin q) (Fin q) ℝ :=
  Kxx - Kxᵀ * K⁻¹ * Kx

/-- Definitional unfolding of `gpPosteriorCov`. -/
theorem gpPosteriorCov_def {q N : ℕ} (K : Matrix (Fin N) (Fin N) ℝ)
    (Kxx : Matrix (Fin q) (Fin q) ℝ) (Kx : Matrix (Fin N) (Fin q) ℝ) :
    gpPosteriorCov K Kxx Kx = Kxx - Kxᵀ * K⁻¹ * Kx := by rfl

/-- `gpPosteriorCov` equals the Schur complement `Matrix.schurComplement Kxx Kxᵀ K`. -/
theorem gpPosteriorCov_eq_schurComplement {q N : ℕ} (K : Matrix (Fin N) (Fin N) ℝ)
    (Kxx : Matrix (Fin q) (Fin q) ℝ) (Kx : Matrix (Fin N) (Fin q) ℝ) :
    gpPosteriorCov K Kxx Kx = Matrix.schurComplement Kxx Kxᵀ K := by
  rw [gpPosteriorCov_def, Matrix.schurComplement_eq_sub_transpose, Matrix.transpose_transpose]

private theorem fromBlocks_eq_conjTranspose_real {q N : ℕ} (K : Matrix (Fin N) (Fin N) ℝ)
    (Kxx : Matrix (Fin q) (Fin q) ℝ) (Kx : Matrix (Fin N) (Fin q) ℝ) :
    Matrix.fromBlocks Kxx Kxᵀ Kx K = Matrix.fromBlocks Kxx Kxᵀ (Kxᵀ)ᴴ K := by
  rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose]

/-- Batch GP posterior covariance matrix `Kxx - Kxᵀ K⁻¹ Kx` is positive semidefinite whenever the
joint block covariance matrix `fromBlocks Kxx Kxᵀ Kx K` is positive semidefinite and `K` is
positive definite (Section 2.2, Eq. 2). -/
theorem gpPosteriorCov_posSemidef {q N : ℕ} {K : Matrix (Fin N) (Fin N) ℝ}
    {Kxx : Matrix (Fin q) (Fin q) ℝ} {Kx : Matrix (Fin N) (Fin q) ℝ}
    (hjoint : (Matrix.fromBlocks Kxx Kxᵀ Kx K).PosSemidef) (hK : K.PosDef) :
    (gpPosteriorCov K Kxx Kx).PosSemidef := by
  rw [gpPosteriorCov_eq_schurComplement]
  rw [fromBlocks_eq_conjTranspose_real] at hjoint
  exact Matrix.posSemidef_schurComplement_of_fromBlocks hjoint hK

/-- Batch GP posterior covariance matrix `Kxx - Kxᵀ K⁻¹ Kx` is positive definite whenever the
joint block covariance matrix `fromBlocks Kxx Kxᵀ Kx K` is positive definite
(Section 2.2, Eq. 2 & Appendix C.2). -/
theorem gpPosteriorCov_posDef {q N : ℕ} {K : Matrix (Fin N) (Fin N) ℝ}
    {Kxx : Matrix (Fin q) (Fin q) ℝ} {Kx : Matrix (Fin N) (Fin q) ℝ}
    (hjoint : (Matrix.fromBlocks Kxx Kxᵀ Kx K).PosDef) :
    (gpPosteriorCov K Kxx Kx).PosDef := by
  rw [gpPosteriorCov_eq_schurComplement]
  rw [fromBlocks_eq_conjTranspose_real] at hjoint
  exact Matrix.posDef_schurComplement_of_fromBlocks hjoint

/-- The Cholesky factor `L_X` of a positive-definite GP posterior covariance matrix
(Appendix C.2), constructed via `TauCeti.cholesky`. -/
noncomputable def gpPosteriorCovCholesky {q N : ℕ} {K : Matrix (Fin N) (Fin N) ℝ}
    {Kxx : Matrix (Fin q) (Fin q) ℝ} {Kx : Matrix (Fin N) (Fin q) ℝ}
    (hCov : (gpPosteriorCov K Kxx Kx).PosDef) : Matrix (Fin q) (Fin q) ℝ :=
  (TauCeti.cholesky
    ⟨⟨gpPosteriorCov K Kxx Kx, Matrix.isHermitian_iff_isSelfAdjoint.mp hCov.isHermitian⟩,
      hCov⟩).1

/-- Definitional unfolding of `gpPosteriorCovCholesky`. -/
theorem gpPosteriorCovCholesky_def {q N : ℕ} {K : Matrix (Fin N) (Fin N) ℝ}
    {Kxx : Matrix (Fin q) (Fin q) ℝ} {Kx : Matrix (Fin N) (Fin q) ℝ}
    (hCov : (gpPosteriorCov K Kxx Kx).PosDef) :
    gpPosteriorCovCholesky hCov =
      (TauCeti.cholesky
        ⟨⟨gpPosteriorCov K Kxx Kx, Matrix.isHermitian_iff_isSelfAdjoint.mp hCov.isHermitian⟩,
          hCov⟩).1 := by
  rfl

/-- `gpPosteriorCovCholesky` is lower triangular with strictly positive diagonal entries. -/
theorem gpPosteriorCovCholesky_isPosDiagLowerTriangular {q N : ℕ}
    {K : Matrix (Fin N) (Fin N) ℝ} {Kxx : Matrix (Fin q) (Fin q) ℝ}
    {Kx : Matrix (Fin N) (Fin q) ℝ} (hCov : (gpPosteriorCov K Kxx Kx).PosDef) :
    (gpPosteriorCovCholesky hCov).IsPosDiagLowerTriangular := by
  rw [gpPosteriorCovCholesky_def]
  exact hCov.cholesky_isPosDiagLowerTriangular

/-- Cholesky factorization identity `L_X * L_Xᵀ = gpPosteriorCov K Kxx Kx` justifying the
reparameterization `h_X = m_X + L_X λ` (Appendix C.2). -/
theorem gpPosteriorCovCholesky_mul_transpose {q N : ℕ} {K : Matrix (Fin N) (Fin N) ℝ}
    {Kxx : Matrix (Fin q) (Fin q) ℝ} {Kx : Matrix (Fin N) (Fin q) ℝ}
    (hCov : (gpPosteriorCov K Kxx Kx).PosDef) :
    gpPosteriorCovCholesky hCov * (gpPosteriorCovCholesky hCov)ᵀ = gpPosteriorCov K Kxx Kx := by
  rw [gpPosteriorCovCholesky_def]
  exact hCov.cholesky_mul_transpose

/-- Single-point GP posterior variance `gpPosteriorVar K kxx kx` equals the `(0, 0)` entry of
the `1 × 1` Schur complement `Matrix.schurComplement`. -/
theorem gpPosteriorVar_eq_schurComplement_apply {N : ℕ} (K : Matrix (Fin N) (Fin N) ℝ)
    (kxx : ℝ) (kx : Fin N → ℝ) :
    gpPosteriorVar K kxx kx =
      (Matrix.schurComplement (Matrix.of fun _ _ : Fin 1 ↦ kxx)
        (Matrix.replicateRow (Fin 1) kx) K) 0 0 := by
  rw [gpPosteriorVar_def, Matrix.schurComplement_eq_sub_transpose, Matrix.sub_apply,
    Matrix.of_apply, Matrix.transpose_replicateRow]
  congr 1
  rw [Matrix.mul_assoc, Matrix.mul_apply, dotProduct]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.replicateRow_apply, Matrix.mul_apply, Matrix.mulVec]
  simp [Matrix.replicateCol_apply, dotProduct]

private theorem fromBlocks_single_eq_conjTranspose {N : ℕ} (K : Matrix (Fin N) (Fin N) ℝ)
    (kxx : ℝ) (kx : Fin N → ℝ) :
    Matrix.fromBlocks (Matrix.of fun _ _ : Fin 1 ↦ kxx)
      (Matrix.replicateRow (Fin 1) kx) (Matrix.replicateCol (Fin 1) kx) K =
      Matrix.fromBlocks (Matrix.of fun _ _ : Fin 1 ↦ kxx)
        (Matrix.replicateRow (Fin 1) kx) (Matrix.replicateRow (Fin 1) kx)ᴴ K := by
  rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_replicateRow]

/-- Nonnegativity of the GP posterior variance `0 ≤ V(x | D)` when the `(1 + N) × (1 + N)` joint
covariance matrix is positive semidefinite and `K` is positive definite (Section 2.2, Eq. 2). -/
theorem gpPosteriorVar_nonneg {N : ℕ} {K : Matrix (Fin N) (Fin N) ℝ} {kxx : ℝ} {kx : Fin N → ℝ}
    (hjoint : (Matrix.fromBlocks (Matrix.of fun _ _ : Fin 1 ↦ kxx)
      (Matrix.replicateRow (Fin 1) kx) (Matrix.replicateCol (Fin 1) kx) K).PosSemidef)
    (hK : K.PosDef) :
    0 ≤ gpPosteriorVar K kxx kx := by
  rw [fromBlocks_single_eq_conjTranspose] at hjoint
  rw [gpPosteriorVar_eq_schurComplement_apply]
  exact (Matrix.posSemidef_schurComplement_of_fromBlocks hjoint hK).diag_nonneg

/-- Strict positivity of the GP posterior variance `0 < V(x | D)` when the `(1 + N) × (1 + N)`
joint covariance matrix is positive definite (Section 2.2, Eq. 2). -/
theorem gpPosteriorVar_pos {N : ℕ} {K : Matrix (Fin N) (Fin N) ℝ} {kxx : ℝ} {kx : Fin N → ℝ}
    (hjoint : (Matrix.fromBlocks (Matrix.of fun _ _ : Fin 1 ↦ kxx)
      (Matrix.replicateRow (Fin 1) kx) (Matrix.replicateCol (Fin 1) kx) K).PosDef) :
    0 < gpPosteriorVar K kxx kx := by
  rw [fromBlocks_single_eq_conjTranspose] at hjoint
  rw [gpPosteriorVar_eq_schurComplement_apply]
  exact (Matrix.posDef_schurComplement_of_fromBlocks hjoint).diag_pos

end GaussianProcessCovariance

/-! ### Section 3.1 Eq. (4): General Variational Mutual-Information Lower Bound -/

section GeneralVariationalBound

/-- Exact decomposition of `∫⁻ F, klDiv (κ F) ν₀ ∂μ` into `mutualInfo (μ ⊗ₘ κ)` plus the
marginal mismatch `klDiv (μ ⊗ₘ κ).snd ν₀` (Section 3.1). -/
theorem lintegral_klDiv_eq_mutualInfo_add {ΩF H : Type*} [MeasurableSpace ΩF] [MeasurableSpace H]
    [MeasurableSpace.CountableOrCountablyGenerated ΩF H]
    (μ : Measure ΩF) (κ : Kernel ΩF H) [IsProbabilityMeasure μ] [IsMarkovKernel κ]
    (ν₀ : Measure H) [IsProbabilityMeasure ν₀] :
    ∫⁻ F, klDiv (κ F) ν₀ ∂μ = mutualInfo (μ ⊗ₘ κ) + klDiv (μ ⊗ₘ κ).snd ν₀ := by
  change ∫⁻ F, klDiv (κ F) (Kernel.const ΩF ν₀ F) ∂μ = _
  rw [← TauCeti.klDiv_compProd_right (μ := μ) (κ := κ) (η := Kernel.const ΩF ν₀),
    Measure.compProd_const]
  have hfst : (μ ⊗ₘ κ).fst = μ := Measure.fst_compProd μ κ
  nth_rw 2 [← hfst]
  exact klDiv_fst_prod_eq_mutualInfo_add (μ ⊗ₘ κ) ν₀

/-- `mutualInfo (μ ⊗ₘ κ)` is bounded above by `∫⁻ F, klDiv (κ F) ν₀ ∂μ` for any candidate
marginal probability measure `ν₀` on `H`. -/
theorem mutualInfo_compProd_le_lintegral {ΩF H : Type*} [MeasurableSpace ΩF] [MeasurableSpace H]
    [MeasurableSpace.CountableOrCountablyGenerated ΩF H]
    (μ : Measure ΩF) (κ : Kernel ΩF H) [IsProbabilityMeasure μ] [IsMarkovKernel κ]
    (ν₀ : Measure H) [IsProbabilityMeasure ν₀] :
    mutualInfo (μ ⊗ₘ κ) ≤ ∫⁻ F, klDiv (κ F) ν₀ ∂μ := by
  rw [lintegral_klDiv_eq_mutualInfo_add]
  exact le_self_add

/-- Disintegration of mutual information for a composition-product `μ ⊗ₘ κ`
(Section 3.1, Eq. 4). -/
theorem mutualInfo_compProd_eq_lintegral {ΩF H : Type*} [MeasurableSpace ΩF] [MeasurableSpace H]
    [MeasurableSpace.CountableOrCountablyGenerated ΩF H]
    (μ : Measure ΩF) (κ : Kernel ΩF H) [IsProbabilityMeasure μ] [IsMarkovKernel κ] :
    mutualInfo (μ ⊗ₘ κ) = ∫⁻ F, klDiv (κ F) ((μ ⊗ₘ κ).snd) ∂μ := by
  have h := lintegral_klDiv_eq_mutualInfo_add μ κ ((μ ⊗ₘ κ).snd)
  rw [klDiv_self, add_zero] at h
  exact h.symm

/-- Disintegration of mutual information for an arbitrary joint probability measure `ρ` on
`ΩF × H` with standard Borel second coordinate via `ρ.condKernel` (Section 3.1, Eq. 4). -/
theorem mutualInfo_eq_lintegral_condKernel {ΩF H : Type*} [MeasurableSpace ΩF]
    [MeasurableSpace H] [StandardBorelSpace H] [Nonempty H]
    (ρ : Measure (ΩF × H)) [IsProbabilityMeasure ρ] :
    mutualInfo ρ = ∫⁻ F, klDiv (ρ.condKernel F) ρ.snd ∂ρ.fst := by
  have h := mutualInfo_compProd_eq_lintegral ρ.fst ρ.condKernel
  rwa [ρ.disintegrate ρ.condKernel] at h

/-- Upper bound `mutualInfo ρ ≤ ∫⁻ F, klDiv (ρ.condKernel F) ν₀ ∂ρ.fst` for any candidate
marginal probability measure `ν₀` on `H`. -/
theorem mutualInfo_le_lintegral_condKernel {ΩF H : Type*} [MeasurableSpace ΩF]
    [MeasurableSpace H] [StandardBorelSpace H] [Nonempty H]
    (ρ : Measure (ΩF × H)) [IsProbabilityMeasure ρ] (ν₀ : Measure H) [IsProbabilityMeasure ν₀] :
    mutualInfo ρ ≤ ∫⁻ F, klDiv (ρ.condKernel F) ν₀ ∂ρ.fst := by
  have h := mutualInfo_compProd_le_lintegral ρ.fst ρ.condKernel ν₀
  rwa [ρ.disintegrate ρ.condKernel] at h

/-- Chain rule for log-likelihood ratios: if `p ≪ q` and `q ≪ ν`, then `p`-almost everywhere
`llr p ν = llr p q + llr q ν`. -/
theorem llr_add_llr_ae_eq {H : Type*} [MeasurableSpace H] {p q ν : Measure H}
    [SigmaFinite p] [SigmaFinite q] [SigmaFinite ν] (hpq : p ≪ q) (hqν : q ≪ ν) :
    llr p ν =ᵐ[p] fun h ↦ llr p q h + llr q ν h := by
  have hpν : p ≪ ν := hpq.trans hqν
  have hmul : p.rnDeriv q * q.rnDeriv ν =ᵐ[p] p.rnDeriv ν :=
    hpν.ae_le (Measure.rnDeriv_mul_rnDeriv hpq)
  filter_upwards [hmul, Measure.rnDeriv_pos hpq, hpq.ae_le (Measure.rnDeriv_pos hqν),
    hpq.ae_le (Measure.rnDeriv_lt_top p q), hpν.ae_le (Measure.rnDeriv_lt_top q ν)] with
    h hmul_h hpq_pos hqν_pos hpq_lt hqν_lt
  rw [llr_def, llr_def, llr_def]
  dsimp only
  have hmul' : (p.rnDeriv ν h).toReal = (p.rnDeriv q h).toReal * (q.rnDeriv ν h).toReal := by
    rw [← hmul_h, Pi.mul_apply, ENNReal.toReal_mul]
  rw [hmul', Real.log_mul (ENNReal.toReal_pos hpq_pos.ne' hpq_lt.ne).ne'
    (ENNReal.toReal_pos hqν_pos.ne' hqν_lt.ne).ne']

/-- Pointwise variational KL identity for probability measures `p ≪ q ≪ ν`:
`D_KL(p ‖ ν) = ∫ h, log(dq/dν)(h) dp + D_KL(p ‖ q)` (Section 3.1, Eq. 4). -/
theorem klDiv_eq_integral_llr_add_klDiv_variational {H : Type*} [MeasurableSpace H]
    {p q ν : Measure H} [IsProbabilityMeasure p] [IsProbabilityMeasure q]
    [IsProbabilityMeasure ν] (hpq : p ≪ q) (hqν : q ≪ ν)
    (hint_pν : Integrable (llr p ν) p) (hint_qν : Integrable (llr q ν) p) :
    (klDiv p ν).toReal = (∫ h, llr q ν h ∂p) + (klDiv p q).toReal := by
  have hllr : llr p ν =ᵐ[p] fun h ↦ llr p q h + llr q ν h := llr_add_llr_ae_eq hpq hqν
  have hsub : llr p q =ᵐ[p] fun h ↦ llr p ν h - llr q ν h :=
    hllr.mono fun _ hh ↦ by linarith
  have hint_pq : Integrable (llr p q) p := (hint_pν.sub hint_qν).congr hsub.symm
  rw [toReal_klDiv_of_measure_eq (hpq.trans hqν) (by simp),
    toReal_klDiv_of_measure_eq hpq (by simp), integral_congr_ae hllr,
    integral_add hint_pq hint_qν, add_comm]

/-- Pointwise variational lower bound `∫ h, llr q ν h ∂p ≤ (klDiv p ν).toReal`
(Section 3.1, Eq. 4). -/
theorem integral_llr_le_toReal_klDiv_variational {H : Type*} [MeasurableSpace H]
    {p q ν : Measure H} [IsProbabilityMeasure p] [IsProbabilityMeasure q]
    [IsProbabilityMeasure ν] (hpq : p ≪ q) (hqν : q ≪ ν)
    (hint_pν : Integrable (llr p ν) p) (hint_qν : Integrable (llr q ν) p) :
    ∫ h, llr q ν h ∂p ≤ (klDiv p ν).toReal := by
  rw [klDiv_eq_integral_llr_add_klDiv_variational hpq hqν hint_pν hint_qν]
  exact le_add_of_nonneg_right ENNReal.toReal_nonneg

private lemma klDiv_compProd_ae_lt_top_and_integrable {ΩF H : Type*} [MeasurableSpace ΩF]
    [MeasurableSpace H] [MeasurableSpace.CountableOrCountablyGenerated ΩF H]
    (μ : Measure ΩF) (κ : Kernel ΩF H) [IsProbabilityMeasure μ] [IsMarkovKernel κ]
    (hmi : mutualInfo (μ ⊗ₘ κ) ≠ ⊤) :
    (∀ᵐ F ∂μ, klDiv (κ F) ((μ ⊗ₘ κ).snd) < ⊤) ∧
      Integrable (fun F ↦ (klDiv (κ F) ((μ ⊗ₘ κ).snd)).toReal) μ ∧
      (mutualInfo (μ ⊗ₘ κ)).toReal = ∫ F, (klDiv (κ F) ((μ ⊗ₘ κ).snd)).toReal ∂μ := by
  let ν := (μ ⊗ₘ κ).snd
  have hmi_lin : ∫⁻ F, klDiv (κ F) ν ∂μ ≠ ⊤ := by rwa [← mutualInfo_compProd_eq_lintegral]
  have hmeas_kl : Measurable fun F ↦ klDiv (κ F) ν :=
    ProbabilityTheory.Kernel.measurable_klDiv κ (Kernel.const ΩF ν)
  have hlt_top : ∀ᵐ F ∂μ, klDiv (κ F) ν < ⊤ := ae_lt_top hmeas_kl hmi_lin
  have hint_mi : Integrable (fun F ↦ (klDiv (κ F) ν).toReal) μ := by
    rw [← lintegral_ofReal_ne_top_iff_integrable
      hmeas_kl.ennreal_toReal.aestronglyMeasurable (ae_of_all _ fun _ ↦ ENNReal.toReal_nonneg)]
    rwa [lintegral_congr_ae (hlt_top.mono fun F hF ↦ ENNReal.ofReal_toReal hF.ne)]
  exact ⟨hlt_top, hint_mi, by
    rw [mutualInfo_compProd_eq_lintegral, integral_toReal hmeas_kl.aemeasurable hlt_top]⟩

/-- Exact variational identity for `mutualInfo (μ ⊗ₘ κ)` (Section 3.1, Eq. 4):
`I(F; h) = 𝔼_F[∫ llr(q(·|F), ν) dκ(·|F)] + 𝔼_F[D_KL(κ(·|F) ‖ q(·|F))]`. -/
theorem mutualInfo_compProd_eq_variational_add_klDiv {ΩF H : Type*} [MeasurableSpace ΩF]
    [MeasurableSpace H] [MeasurableSpace.CountableOrCountablyGenerated ΩF H]
    (μ : Measure ΩF) (κ : Kernel ΩF H) [IsProbabilityMeasure μ] [IsMarkovKernel κ]
    (q : ΩF → Measure H) (hq_prob : ∀ᵐ F ∂μ, IsProbabilityMeasure (q F))
    (hpq : ∀ᵐ F ∂μ, κ F ≪ q F) (hqν : ∀ᵐ F ∂μ, q F ≪ (μ ⊗ₘ κ).snd)
    (hmi : mutualInfo (μ ⊗ₘ κ) ≠ ⊤)
    (hint_var : Integrable (fun F ↦ ∫ h, llr (q F) (μ ⊗ₘ κ).snd h ∂κ F) μ)
    (hint_qν : ∀ᵐ F ∂μ, Integrable (llr (q F) (μ ⊗ₘ κ).snd) (κ F)) :
    (mutualInfo (μ ⊗ₘ κ)).toReal =
      (∫ F, ∫ h, llr (q F) (μ ⊗ₘ κ).snd h ∂κ F ∂μ) +
        ∫ F, (klDiv (κ F) (q F)).toReal ∂μ := by
  let ν := (μ ⊗ₘ κ).snd
  rcases klDiv_compProd_ae_lt_top_and_integrable μ κ hmi with ⟨hlt_top, hint_mi, htoReal_mi⟩
  have hae_id : (fun F ↦ (klDiv (κ F) ν).toReal) =ᵐ[μ]
      fun F ↦ (∫ h, llr (q F) ν h ∂κ F) + (klDiv (κ F) (q F)).toReal := by
    filter_upwards [hq_prob, hpq, hqν, hlt_top, hint_qν] with F _ hpqF hqνF hfinF hintqF
    exact klDiv_eq_integral_llr_add_klDiv_variational hpqF hqνF
      (klDiv_ne_top_iff.mp hfinF.ne).2 hintqF
  have hint_gap : Integrable (fun F ↦ (klDiv (κ F) (q F)).toReal) μ := by
    refine (hint_mi.sub hint_var).congr ?_
    filter_upwards [hae_id] with F hF
    dsimp only [Pi.sub_apply, ν] at hF ⊢
    linarith
  rw [htoReal_mi, integral_congr_ae hae_id, integral_add hint_var hint_gap]

/-- General variational lower bound of mutual information for `μ ⊗ₘ κ`
(Section 3.1, Eq. 4): `𝔼_F[∫ llr(q(·|F), ν) dκ(·|F)] ≤ I(F; h)`. -/
theorem variational_lower_bound_compProd_of_mutualInfo {ΩF H : Type*} [MeasurableSpace ΩF]
    [MeasurableSpace H] [MeasurableSpace.CountableOrCountablyGenerated ΩF H]
    (μ : Measure ΩF) (κ : Kernel ΩF H) [IsProbabilityMeasure μ] [IsMarkovKernel κ]
    (q : ΩF → Measure H) (hq_prob : ∀ᵐ F ∂μ, IsProbabilityMeasure (q F))
    (hpq : ∀ᵐ F ∂μ, κ F ≪ q F) (hqν : ∀ᵐ F ∂μ, q F ≪ (μ ⊗ₘ κ).snd)
    (hmi : mutualInfo (μ ⊗ₘ κ) ≠ ⊤)
    (hint_var : Integrable (fun F ↦ ∫ h, llr (q F) (μ ⊗ₘ κ).snd h ∂κ F) μ)
    (hint_qν : ∀ᵐ F ∂μ, Integrable (llr (q F) (μ ⊗ₘ κ).snd) (κ F)) :
    ∫ F, ∫ h, llr (q F) (μ ⊗ₘ κ).snd h ∂κ F ∂μ ≤ (mutualInfo (μ ⊗ₘ κ)).toReal := by
  rw [mutualInfo_compProd_eq_variational_add_klDiv μ κ q hq_prob hpq hqν hmi hint_var hint_qν]
  exact le_add_of_nonneg_right (integral_nonneg fun _ ↦ ENNReal.toReal_nonneg)

/-- Exact variational identity for an arbitrary joint probability measure `ρ` on `ΩF × H` with
standard Borel `H` (Section 3.1, Eq. 4). -/
theorem mutualInfo_eq_variational_add_klDiv {ΩF H : Type*} [MeasurableSpace ΩF]
    [MeasurableSpace H] [StandardBorelSpace H] [Nonempty H]
    (ρ : Measure (ΩF × H)) [IsProbabilityMeasure ρ]
    (q : ΩF → Measure H) (hq_prob : ∀ᵐ F ∂ρ.fst, IsProbabilityMeasure (q F))
    (hpq : ∀ᵐ F ∂ρ.fst, ρ.condKernel F ≪ q F) (hqν : ∀ᵐ F ∂ρ.fst, q F ≪ ρ.snd)
    (hmi : mutualInfo ρ ≠ ⊤)
    (hint_var : Integrable (fun F ↦ ∫ h, llr (q F) ρ.snd h ∂ρ.condKernel F) ρ.fst)
    (hint_qν : ∀ᵐ F ∂ρ.fst, Integrable (llr (q F) ρ.snd) (ρ.condKernel F)) :
    (mutualInfo ρ).toReal =
      (∫ F, ∫ h, llr (q F) ρ.snd h ∂ρ.condKernel F ∂ρ.fst) +
        ∫ F, (klDiv (ρ.condKernel F) (q F)).toReal ∂ρ.fst := by
  have hsnd : (ρ.fst ⊗ₘ ρ.condKernel).snd = ρ.snd :=
    congrArg Measure.snd (ρ.disintegrate ρ.condKernel)
  have h := mutualInfo_compProd_eq_variational_add_klDiv ρ.fst ρ.condKernel q hq_prob hpq
    (by rwa [hsnd]) (by rwa [ρ.disintegrate ρ.condKernel]) (by rwa [hsnd]) (by rwa [hsnd])
  rwa [ρ.disintegrate ρ.condKernel] at h

/-- General variational lower bound of mutual information for an arbitrary joint probability
measure `ρ` on `ΩF × H` with standard Borel `H` (Section 3.1, Eq. 4). -/
theorem variational_lower_bound_of_mutualInfo {ΩF H : Type*} [MeasurableSpace ΩF]
    [MeasurableSpace H] [StandardBorelSpace H] [Nonempty H]
    (ρ : Measure (ΩF × H)) [IsProbabilityMeasure ρ]
    (q : ΩF → Measure H) (hq_prob : ∀ᵐ F ∂ρ.fst, IsProbabilityMeasure (q F))
    (hpq : ∀ᵐ F ∂ρ.fst, ρ.condKernel F ≪ q F) (hqν : ∀ᵐ F ∂ρ.fst, q F ≪ ρ.snd)
    (hmi : mutualInfo ρ ≠ ⊤)
    (hint_var : Integrable (fun F ↦ ∫ h, llr (q F) ρ.snd h ∂ρ.condKernel F) ρ.fst)
    (hint_qν : ∀ᵐ F ∂ρ.fst, Integrable (llr (q F) ρ.snd) (ρ.condKernel F)) :
    ∫ F, ∫ h, llr (q F) ρ.snd h ∂ρ.condKernel F ∂ρ.fst ≤ (mutualInfo ρ).toReal := by
  rw [mutualInfo_eq_variational_add_klDiv ρ q hq_prob hpq hqν hmi hint_var hint_qν]
  exact le_add_of_nonneg_right (integral_nonneg fun _ ↦ ENNReal.toReal_nonneg)

end GeneralVariationalBound

/-! ### Section 3.1 Eq. (5)–(6): Truncated Conditional & $\{\text{PF}\}^2$ES Bound -/

section TruncatedConditionalAndPF2ES

private lemma cond_eq_smul_restrict {H : Type*} [MeasurableSpace H]
    (ν : Measure H) {s : Set H} (hs : MeasurableSet s) :
    ν[|s] = (ν s)⁻¹ • ν.restrict s := by
  ext t _
  rw [ProbabilityTheory.cond_apply hs, smul_apply, Measure.restrict_apply' hs,
    Set.inter_comm, smul_eq_mul]

private lemma ac_restrict_of_null_compl {H : Type*} [MeasurableSpace H]
    {p ν : Measure H} {A : Set H} (hA : MeasurableSet A) (hpA : p A = 0) (hpν : p ≪ ν) :
    p ≪ ν.restrict Aᶜ := by
  intro t ht
  rw [Measure.restrict_apply' hA.compl] at ht
  have hsub : t ⊆ (t ∩ Aᶜ) ∪ A := fun x hx ↦ by
    by_cases hxA : x ∈ A
    · exact Or.inr hxA
    · exact Or.inl ⟨hx, hxA⟩
  exact measure_mono_null hsub (measure_union_null (hpν ht) hpA)

/-- When `p A = 0`, `p ≪ ν` if and only if `p ≪ ν[|Aᶜ]`. -/
theorem absolutelyContinuous_cond_compl_iff {H : Type*} [MeasurableSpace H]
    {p ν : Measure H} [IsFiniteMeasure ν] {A : Set H} (hA : MeasurableSet A)
    (hpA : p A = 0) :
    p ≪ ν ↔ p ≪ ν[|Aᶜ] := by
  refine ⟨fun hpν ↦ ?_, fun h ↦ h.trans cond_absolutelyContinuous⟩
  rw [cond_eq_smul_restrict ν hA.compl]
  exact (ac_restrict_of_null_compl hA hpA hpν).smul_right
    (ENNReal.inv_ne_zero.mpr (measure_ne_top ν Aᶜ))

/-- Under `p A = 0`, `ν Aᶜ ≠ 0`, and `p ≪ ν`, the log-likelihood ratio splits as
`llr p ν =ᵐ[p] llr p (ν[|Aᶜ]) + pf2esIntegrand (ν.real A)` (Section 3.1, Eq. 5–6). -/
theorem llr_cond_compl_ae_eq {H : Type*} [MeasurableSpace H] {p ν : Measure H}
    [IsProbabilityMeasure p] [IsProbabilityMeasure ν] {A : Set H}
    (hA : MeasurableSet A) (hpA : p A = 0) (hνc : ν Aᶜ ≠ 0) (hpν : p ≪ ν) :
    llr p ν =ᵐ[p] fun h ↦ llr p (ν[|Aᶜ]) h + pf2esIntegrand (ν.real A) := by
  have hp_rest : p ≪ ν.restrict Aᶜ := ac_restrict_of_null_compl hA hpA hpν
  have hrn_rest : p.rnDeriv (ν.restrict Aᶜ) =ᵐ[p] p.rnDeriv ν := by
    have hmul : p.rnDeriv (ν.restrict Aᶜ) * (ν.restrict Aᶜ).rnDeriv ν =ᵐ[p] p.rnDeriv ν :=
      hpν.ae_le (Measure.rnDeriv_mul_rnDeriv hp_rest)
    have hind : (ν.restrict Aᶜ).rnDeriv ν =ᵐ[p] Aᶜ.indicator 1 :=
      hpν.ae_le (Measure.rnDeriv_restrict_self ν hA.compl)
    have hae_compl : ∀ᵐ h ∂p, h ∈ Aᶜ := ae_iff.mpr (by simpa using hpA)
    filter_upwards [hmul, hind, hae_compl] with h hh hih hmem
    rw [← hh, Pi.mul_apply, hih, Set.indicator_of_mem hmem, Pi.one_apply, mul_one]
  have hllr_rest : llr p (ν.restrict Aᶜ) =ᵐ[p] llr p ν :=
    hrn_rest.mono fun _ hh ↦ by simp [llr_def, hh]
  let c : ℝ≥0 := (ν Aᶜ).toNNReal
  have hc_ne : c ≠ 0 := ENNReal.toNNReal_ne_zero.mpr ⟨hνc, measure_ne_top ν Aᶜ⟩
  have hcond_smul : ν[|Aᶜ] = (c⁻¹ : ℝ≥0) • ν.restrict Aᶜ := by
    rw [cond_eq_smul_restrict ν hA.compl, ← Measure.coe_nnreal_smul]
    congr 1
    rw [ENNReal.coe_inv hc_ne, ENNReal.coe_toNNReal (measure_ne_top ν Aᶜ)]
  have hllr_smul : llr p (ν[|Aᶜ]) =ᵐ[p] fun h ↦ llr p (ν.restrict Aᶜ) h - Real.log (c⁻¹ : ℝ≥0) :=
    hcond_smul ▸ llr_smul_nnreal_right hp_rest c⁻¹ (inv_ne_zero hc_ne)
  have hc_real : (c : ℝ) = 1 - ν.real A := by
    rw [← ENNReal.coe_toReal, ENNReal.coe_toNNReal (measure_ne_top ν Aᶜ),
      ← measureReal_def, measureReal_compl hA, probReal_univ]
  filter_upwards [hllr_smul, hllr_rest] with h hs hr
  rw [hs, hr, pf2esIntegrand_def, ← hc_real, NNReal.coe_inv, Real.log_inv]
  ring

/-- Pointwise KL identity for the Pareto-frontier truncated variational approximation `ν[|(A F)ᶜ]`
(Section 3.1, Eq. 5–6):
`klDiv p ν = klDiv p (ν[|Aᶜ]) + ENNReal.ofReal (pf2esIntegrand (ν.real A))`. -/
theorem klDiv_eq_klDiv_cond_add_pf2esIntegrand {H : Type*} [MeasurableSpace H]
    {p ν : Measure H} [IsProbabilityMeasure p] [IsProbabilityMeasure ν] {A : Set H}
    (hA : MeasurableSet A) (hpA : p A = 0) (hνc : ν Aᶜ ≠ 0) :
    klDiv p ν = klDiv p (ν[|Aᶜ]) + ENNReal.ofReal (pf2esIntegrand (ν.real A)) := by
  have hνc_pos : 0 < ν.real Aᶜ := ENNReal.toReal_pos hνc (measure_ne_top ν Aᶜ)
  have hνA_lt : ν.real A < 1 := by
    have hsum := measureReal_add_measureReal_compl (μ := ν) hA
    rw [probReal_univ] at hsum
    linarith
  have hpf_nonneg : 0 ≤ pf2esIntegrand (ν.real A) :=
    pf2esIntegrand_nonneg measureReal_nonneg hνA_lt
  by_cases hpν : p ≪ ν
  · have hp_cond : p ≪ ν[|Aᶜ] := (absolutelyContinuous_cond_compl_iff hA hpA).mp hpν
    have hcond_prob : IsProbabilityMeasure (ν[|Aᶜ]) := cond_isProbabilityMeasure hνc
    have hllr := llr_cond_compl_ae_eq hA hpA hνc hpν
    have hint_iff : Integrable (llr p ν) p ↔ Integrable (llr p (ν[|Aᶜ])) p := by
      rw [integrable_congr hllr]
      exact ⟨fun h ↦ (h.sub (integrable_const (pf2esIntegrand (ν.real A)))).congr
        (Filter.Eventually.of_forall fun _ ↦ by simp), fun h ↦ h.add (integrable_const _)⟩
    by_cases hint : Integrable (llr p ν) p
    · have hint_c : Integrable (llr p (ν[|Aᶜ])) p := hint_iff.mp hint
      have hkl_nonneg : 0 ≤ ∫ h, llr p (ν[|Aᶜ]) h ∂p := by
        simpa [probReal_univ] using integral_llr_add_sub_measure_univ_nonneg hp_cond hint_c
      have hp1 : p.real Set.univ = 1 := probReal_univ
      have hc1 : (ν[|Aᶜ]).real Set.univ = 1 := @probReal_univ _ _ _ hcond_prob
      rw [klDiv_of_ac_of_integrable hpν hint, klDiv_of_ac_of_integrable hp_cond hint_c,
        hp1, hc1, probReal_univ, add_sub_cancel_right, add_sub_cancel_right,
        integral_congr_ae hllr, integral_add hint_c (integrable_const _),
        integral_const, hp1, smul_eq_mul, one_mul, ENNReal.ofReal_add hkl_nonneg hpf_nonneg]
    · have hint_c : ¬ Integrable (llr p (ν[|Aᶜ])) p := by rwa [← hint_iff]
      rw [klDiv_of_not_integrable hint, klDiv_of_not_integrable hint_c, top_add]
  · have hp_cond : ¬ p ≪ ν[|Aᶜ] := by rwa [← absolutelyContinuous_cond_compl_iff hA hpA]
    rw [klDiv_of_not_ac hpν, klDiv_of_not_ac hp_cond, top_add]

/-- Pointwise $\{\text{PF}\}^2$ES lower bound
`ENNReal.ofReal (pf2esIntegrand (ν.real A)) ≤ klDiv p ν` under `p A = 0`, valid even when
`ν Aᶜ = 0`. -/
theorem pf2esIntegrand_le_klDiv {H : Type*} [MeasurableSpace H] {p ν : Measure H}
    [IsProbabilityMeasure p] [IsProbabilityMeasure ν] {A : Set H}
    (hA : MeasurableSet A) (hpA : p A = 0) :
    ENNReal.ofReal (pf2esIntegrand (ν.real A)) ≤ klDiv p ν := by
  by_cases hνc : ν Aᶜ = 0
  · have hpc : p Aᶜ ≠ 0 := fun hzero ↦ by
      have h1 : p Set.univ = 0 := by
        rw [← Set.union_compl_self A, measure_union disjoint_compl_right hA.compl, hpA, hzero,
          add_zero]
      simp at h1
    rw [klDiv_of_not_ac (fun h ↦ hpc (h hνc))]
    exact le_top
  · rw [klDiv_eq_klDiv_cond_add_pf2esIntegrand hA hpA hνc]
    exact le_add_self

/-- Extended-real $\{\text{PF}\}^2$ES lower bound on `mutualInfo (μ ⊗ₘ κ)` (Section 3.1, Eq. 6):
under the noiseless observation assumption `∀ᵐ F ∂μ, κ F (A F) = 0`,
`pf2esExactENNReal μ ((μ ⊗ₘ κ).snd) A ≤ mutualInfo (μ ⊗ₘ κ)`. -/
theorem pf2esExactENNReal_le_mutualInfo_compProd {ΩF H : Type*} [MeasurableSpace ΩF]
    [MeasurableSpace H] [MeasurableSpace.CountableOrCountablyGenerated ΩF H]
    (μ : Measure ΩF) (κ : Kernel ΩF H) [IsProbabilityMeasure μ] [IsMarkovKernel κ]
    (A : ΩF → Set H) (hAm : ∀ᵐ F ∂μ, MeasurableSet (A F))
    (hpA : ∀ᵐ F ∂μ, κ F (A F) = 0) :
    pf2esExactENNReal μ ((μ ⊗ₘ κ).snd) A ≤ mutualInfo (μ ⊗ₘ κ) := by
  rw [pf2esExactENNReal_def, mutualInfo_compProd_eq_lintegral]
  refine lintegral_mono_ae ?_
  filter_upwards [hAm, hpA] with F hAF hpAF
  exact pf2esIntegrand_le_klDiv hAF hpAF

/-- Extended-real $\{\text{PF}\}^2$ES lower bound on `mutualInfo ρ` for an arbitrary joint
probability measure `ρ` on `ΩF × H` with standard Borel `H` (Section 3.1, Eq. 6). -/
theorem pf2esExactENNReal_le_mutualInfo {ΩF H : Type*} [MeasurableSpace ΩF]
    [MeasurableSpace H] [StandardBorelSpace H] [Nonempty H]
    (ρ : Measure (ΩF × H)) [IsProbabilityMeasure ρ]
    (A : ΩF → Set H) (hAm : ∀ᵐ F ∂ρ.fst, MeasurableSet (A F))
    (hpA : ∀ᵐ F ∂ρ.fst, ρ.condKernel F (A F) = 0) :
    pf2esExactENNReal ρ.fst ρ.snd A ≤ mutualInfo ρ := by
  have h := pf2esExactENNReal_le_mutualInfo_compProd ρ.fst ρ.condKernel A hAm hpA
  rwa [ρ.disintegrate ρ.condKernel] at h

/-- When `mutualInfo (μ ⊗ₘ κ) ≠ ⊤` and `κ F (A F) = 0` `μ`-a.e., the marginal probability
`(μ ⊗ₘ κ).snd.real (A F)` is strictly less than `1` `μ`-almost everywhere. -/
theorem ae_measureReal_lt_one_of_mutualInfo_ne_top_compProd {ΩF H : Type*} [MeasurableSpace ΩF]
    [MeasurableSpace H] [MeasurableSpace.CountableOrCountablyGenerated ΩF H]
    (μ : Measure ΩF) (κ : Kernel ΩF H) [IsProbabilityMeasure μ] [IsMarkovKernel κ]
    (A : ΩF → Set H) (hAm : ∀ᵐ F ∂μ, MeasurableSet (A F))
    (hpA : ∀ᵐ F ∂μ, κ F (A F) = 0) (hmi : mutualInfo (μ ⊗ₘ κ) ≠ ⊤) :
    ∀ᵐ F ∂μ, (μ ⊗ₘ κ).snd.real (A F) < 1 := by
  let ν := (μ ⊗ₘ κ).snd
  have hlt_top := (klDiv_compProd_ae_lt_top_and_integrable μ κ hmi).1
  filter_upwards [hAm, hpA, hlt_top] with F hAF hpAF hfinF
  have hac : κ F ≪ ν := (klDiv_ne_top_iff.mp hfinF.ne).1
  have hνc : ν (A F)ᶜ ≠ 0 := fun hzero ↦ by
    have h1 : κ F Set.univ = 0 := by
      rw [← Set.union_compl_self (A F), measure_union disjoint_compl_right hAF.compl,
        hpAF, hac hzero, add_zero]
    simp at h1
  have hpos : 0 < ν.real (A F)ᶜ := ENNReal.toReal_pos hνc (measure_ne_top ν (A F)ᶜ)
  have hsum := measureReal_add_measureReal_compl (μ := ν) hAF
  rw [probReal_univ] at hsum
  linarith

/-- When `mutualInfo ρ ≠ ⊤` and `ρ.condKernel F (A F) = 0` `ρ.fst`-a.e., the marginal probability
`ρ.snd.real (A F)` is strictly less than `1` `ρ.fst`-almost everywhere. -/
theorem ae_measureReal_lt_one_of_mutualInfo_ne_top {ΩF H : Type*} [MeasurableSpace ΩF]
    [MeasurableSpace H] [StandardBorelSpace H] [Nonempty H]
    (ρ : Measure (ΩF × H)) [IsProbabilityMeasure ρ]
    (A : ΩF → Set H) (hAm : ∀ᵐ F ∂ρ.fst, MeasurableSet (A F))
    (hpA : ∀ᵐ F ∂ρ.fst, ρ.condKernel F (A F) = 0) (hmi : mutualInfo ρ ≠ ⊤) :
    ∀ᵐ F ∂ρ.fst, ρ.snd.real (A F) < 1 := by
  have hsnd : (ρ.fst ⊗ₘ ρ.condKernel).snd = ρ.snd :=
    congrArg Measure.snd (ρ.disintegrate ρ.condKernel)
  have h := ae_measureReal_lt_one_of_mutualInfo_ne_top_compProd ρ.fst ρ.condKernel A hAm hpA
    (by rwa [ρ.disintegrate ρ.condKernel])
  rwa [hsnd] at h

/-- When `mutualInfo (μ ⊗ₘ κ) ≠ ⊤`, `κ F (A F) = 0` `μ`-a.e., and
`F ↦ pf2esIntegrand (ν.real (A F))` is `AEStronglyMeasurable`, it is automatically `Integrable`
under `μ`. -/
theorem integrable_pf2esIntegrand_of_mutualInfo_ne_top_compProd {ΩF H : Type*}
    [MeasurableSpace ΩF] [MeasurableSpace H] [MeasurableSpace.CountableOrCountablyGenerated ΩF H]
    (μ : Measure ΩF) (κ : Kernel ΩF H) [IsProbabilityMeasure μ] [IsMarkovKernel κ]
    (A : ΩF → Set H) (hAm : ∀ᵐ F ∂μ, MeasurableSet (A F))
    (hpA : ∀ᵐ F ∂μ, κ F (A F) = 0) (hmi : mutualInfo (μ ⊗ₘ κ) ≠ ⊤)
    (hmeas : AEStronglyMeasurable (fun F ↦ pf2esIntegrand ((μ ⊗ₘ κ).snd.real (A F))) μ) :
    Integrable (fun F ↦ pf2esIntegrand ((μ ⊗ₘ κ).snd.real (A F))) μ := by
  have hlt := ae_measureReal_lt_one_of_mutualInfo_ne_top_compProd μ κ A hAm hpA hmi
  have hnn : 0 ≤ᵐ[μ] fun F ↦ pf2esIntegrand ((μ ⊗ₘ κ).snd.real (A F)) :=
    hlt.mono fun _ hF ↦ pf2esIntegrand_nonneg measureReal_nonneg hF
  rw [← lintegral_ofReal_ne_top_iff_integrable hmeas hnn]
  have hle := pf2esExactENNReal_le_mutualInfo_compProd μ κ A hAm hpA
  rw [pf2esExactENNReal_def] at hle
  exact (lt_of_le_of_lt hle (lt_top_iff_ne_top.mpr hmi)).ne

private lemma ae_klDiv_cond_compProd_data {ΩF H : Type*} [MeasurableSpace ΩF]
    [MeasurableSpace H] [MeasurableSpace.CountableOrCountablyGenerated ΩF H]
    (μ : Measure ΩF) (κ : Kernel ΩF H) [IsProbabilityMeasure μ] [IsMarkovKernel κ]
    (A : ΩF → Set H) (hAm : ∀ᵐ F ∂μ, MeasurableSet (A F))
    (hpA : ∀ᵐ F ∂μ, κ F (A F) = 0) (hmi : mutualInfo (μ ⊗ₘ κ) ≠ ⊤)
    (hmeas : AEStronglyMeasurable (fun F ↦ pf2esIntegrand ((μ ⊗ₘ κ).snd.real (A F))) μ)
    (hlt_top : ∀ᵐ F ∂μ, klDiv (κ F) ((μ ⊗ₘ κ).snd) < ⊤)
    (hint_mi : Integrable (fun F ↦ (klDiv (κ F) ((μ ⊗ₘ κ).snd)).toReal) μ) :
    ((fun F ↦ (klDiv (κ F) ((μ ⊗ₘ κ).snd)).toReal) =ᵐ[μ]
      fun F ↦ pf2esIntegrand ((μ ⊗ₘ κ).snd.real (A F)) +
        (klDiv (κ F) ((μ ⊗ₘ κ).snd[|(A F)ᶜ])).toReal) ∧
    Integrable (fun F ↦ pf2esIntegrand ((μ ⊗ₘ κ).snd.real (A F))) μ ∧
    Integrable (fun F ↦ (klDiv (κ F) ((μ ⊗ₘ κ).snd[|(A F)ᶜ])).toReal) μ ∧
    (∀ᵐ F ∂μ, klDiv (κ F) ((μ ⊗ₘ κ).snd[|(A F)ᶜ]) ≠ ⊤) ∧
    (∀ᵐ F ∂μ, IsProbabilityMeasure ((μ ⊗ₘ κ).snd[|(A F)ᶜ])) := by
  let ν := (μ ⊗ₘ κ).snd
  have hlt_one := ae_measureReal_lt_one_of_mutualInfo_ne_top_compProd μ κ A hAm hpA hmi
  have hint_pf := integrable_pf2esIntegrand_of_mutualInfo_ne_top_compProd μ κ A hAm hpA hmi hmeas
  have hpt : ∀ᵐ F ∂μ,
      ((klDiv (κ F) ν).toReal =
        pf2esIntegrand (ν.real (A F)) + (klDiv (κ F) (ν[|(A F)ᶜ])).toReal) ∧
      klDiv (κ F) (ν[|(A F)ᶜ]) ≠ ⊤ ∧ IsProbabilityMeasure (ν[|(A F)ᶜ]) := by
    filter_upwards [hAm, hpA, hlt_top, hlt_one] with F hAF hpAF hfinF hlt1F
    have hνc : ν (A F)ᶜ ≠ 0 := fun hz ↦ by
      have hcompl : ν.real (A F)ᶜ = 1 - ν.real (A F) := by
        rw [measureReal_compl hAF, probReal_univ]
      have hpos : 0 < ν.real (A F)ᶜ := by linarith
      simp [measureReal_def, hz] at hpos
    have heq := klDiv_eq_klDiv_cond_add_pf2esIntegrand (p := κ F) (ν := ν) hAF hpAF hνc
    have hfin_cond : klDiv (κ F) (ν[|(A F)ᶜ]) ≠ ⊤ := fun htop ↦ by
      rw [htop, top_add] at heq; exact hfinF.ne heq
    refine ⟨?_, hfin_cond, cond_isProbabilityMeasure hνc⟩
    rw [heq, ENNReal.toReal_add hfin_cond ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (pf2esIntegrand_nonneg measureReal_nonneg hlt1F), add_comm]
  have hae_kl := hpt.mono fun _ h ↦ h.1
  have hint_gap : Integrable (fun F ↦ (klDiv (κ F) (ν[|(A F)ᶜ])).toReal) μ :=
    (hint_mi.sub hint_pf).congr
      (hae_kl.mono fun _ hF ↦ by dsimp only [Pi.sub_apply] at hF ⊢; linarith)
  exact ⟨hae_kl, hint_pf, hint_gap, hpt.mono fun _ h ↦ h.2.1, hpt.mono fun _ h ↦ h.2.2⟩

/-- Exact $\{\text{PF}\}^2$ES variational gap decomposition for `μ ⊗ₘ κ` (Section 3.1, Eq. 6):
`(mutualInfo (μ ⊗ₘ κ)).toReal = pf2esExact μ ν A + ∫ F, (klDiv (κ F) (ν[|(A F)ᶜ])).toReal ∂μ`. -/
theorem toReal_mutualInfo_eq_pf2esExact_add_cond_klDiv_compProd {ΩF H : Type*}
    [MeasurableSpace ΩF] [MeasurableSpace H] [MeasurableSpace.CountableOrCountablyGenerated ΩF H]
    (μ : Measure ΩF) (κ : Kernel ΩF H) [IsProbabilityMeasure μ] [IsMarkovKernel κ]
    (A : ΩF → Set H) (hAm : ∀ᵐ F ∂μ, MeasurableSet (A F))
    (hpA : ∀ᵐ F ∂μ, κ F (A F) = 0) (hmi : mutualInfo (μ ⊗ₘ κ) ≠ ⊤)
    (hmeas : AEStronglyMeasurable (fun F ↦ pf2esIntegrand ((μ ⊗ₘ κ).snd.real (A F))) μ) :
    (mutualInfo (μ ⊗ₘ κ)).toReal =
      pf2esExact μ ((μ ⊗ₘ κ).snd) A +
        ∫ F, (klDiv (κ F) ((μ ⊗ₘ κ).snd[|(A F)ᶜ])).toReal ∂μ := by
  rcases klDiv_compProd_ae_lt_top_and_integrable μ κ hmi with ⟨hlt_top, hint_mi, htoReal_mi⟩
  rcases ae_klDiv_cond_compProd_data μ κ A hAm hpA hmi hmeas hlt_top hint_mi with
    ⟨hae_kl, hint_pf, hint_gap, _, _⟩
  rw [htoReal_mi, integral_congr_ae hae_kl, integral_add hint_pf hint_gap, pf2esExact_def]

/-- Exact $\{\text{PF}\}^2$ES lower bound on real-valued mutual information for `μ ⊗ₘ κ`
(Section 3.1, Eq. 6): `pf2esExact μ (μ ⊗ₘ κ).snd A ≤ (mutualInfo (μ ⊗ₘ κ)).toReal`. -/
theorem pf2esExact_le_toReal_mutualInfo_compProd {ΩF H : Type*} [MeasurableSpace ΩF]
    [MeasurableSpace H] [MeasurableSpace.CountableOrCountablyGenerated ΩF H]
    (μ : Measure ΩF) (κ : Kernel ΩF H) [IsProbabilityMeasure μ] [IsMarkovKernel κ]
    (A : ΩF → Set H) (hAm : ∀ᵐ F ∂μ, MeasurableSet (A F))
    (hpA : ∀ᵐ F ∂μ, κ F (A F) = 0) (hmi : mutualInfo (μ ⊗ₘ κ) ≠ ⊤)
    (hmeas : AEStronglyMeasurable (fun F ↦ pf2esIntegrand ((μ ⊗ₘ κ).snd.real (A F))) μ) :
    pf2esExact μ ((μ ⊗ₘ κ).snd) A ≤ (mutualInfo (μ ⊗ₘ κ)).toReal := by
  rw [toReal_mutualInfo_eq_pf2esExact_add_cond_klDiv_compProd μ κ A hAm hpA hmi hmeas]
  exact le_add_of_nonneg_right (integral_nonneg fun _ ↦ ENNReal.toReal_nonneg)

/-- Exact $\{\text{PF}\}^2$ES variational gap decomposition for an arbitrary joint probability
measure `ρ` on `ΩF × H` with standard Borel `H` (Section 3.1, Eq. 6). -/
theorem toReal_mutualInfo_eq_pf2esExact_add_cond_klDiv {ΩF H : Type*} [MeasurableSpace ΩF]
    [MeasurableSpace H] [StandardBorelSpace H] [Nonempty H]
    (ρ : Measure (ΩF × H)) [IsProbabilityMeasure ρ]
    (A : ΩF → Set H) (hAm : ∀ᵐ F ∂ρ.fst, MeasurableSet (A F))
    (hpA : ∀ᵐ F ∂ρ.fst, ρ.condKernel F (A F) = 0) (hmi : mutualInfo ρ ≠ ⊤)
    (hmeas : AEStronglyMeasurable (fun F ↦ pf2esIntegrand (ρ.snd.real (A F))) ρ.fst) :
    (mutualInfo ρ).toReal =
      pf2esExact ρ.fst ρ.snd A +
        ∫ F, (klDiv (ρ.condKernel F) (ρ.snd[|(A F)ᶜ])).toReal ∂ρ.fst := by
  have hsnd : (ρ.fst ⊗ₘ ρ.condKernel).snd = ρ.snd :=
    congrArg Measure.snd (ρ.disintegrate ρ.condKernel)
  have h := toReal_mutualInfo_eq_pf2esExact_add_cond_klDiv_compProd ρ.fst ρ.condKernel A hAm hpA
    (by rwa [ρ.disintegrate ρ.condKernel]) (by rwa [hsnd])
  rwa [ρ.disintegrate ρ.condKernel] at h

/-- Exact $\{\text{PF}\}^2$ES lower bound on real-valued mutual information for an arbitrary joint
probability measure `ρ` on `ΩF × H` with standard Borel `H` (Section 3.1, Eq. 6). -/
theorem pf2esExact_le_toReal_mutualInfo {ΩF H : Type*} [MeasurableSpace ΩF]
    [MeasurableSpace H] [StandardBorelSpace H] [Nonempty H]
    (ρ : Measure (ΩF × H)) [IsProbabilityMeasure ρ]
    (A : ΩF → Set H) (hAm : ∀ᵐ F ∂ρ.fst, MeasurableSet (A F))
    (hpA : ∀ᵐ F ∂ρ.fst, ρ.condKernel F (A F) = 0) (hmi : mutualInfo ρ ≠ ⊤)
    (hmeas : AEStronglyMeasurable (fun F ↦ pf2esIntegrand (ρ.snd.real (A F))) ρ.fst) :
    pf2esExact ρ.fst ρ.snd A ≤ (mutualInfo ρ).toReal := by
  rw [toReal_mutualInfo_eq_pf2esExact_add_cond_klDiv ρ A hAm hpA hmi hmeas]
  exact le_add_of_nonneg_right (integral_nonneg fun _ ↦ ENNReal.toReal_nonneg)

/-- Tightness characterization of the $\{\text{PF}\}^2$ES lower bound for `μ ⊗ₘ κ`: equality holds
iff `κ F = (μ ⊗ₘ κ).snd[|(A F)ᶜ]` `μ`-almost everywhere. -/
theorem pf2esExact_eq_toReal_mutualInfo_iff_compProd {ΩF H : Type*} [MeasurableSpace ΩF]
    [MeasurableSpace H] [MeasurableSpace.CountableOrCountablyGenerated ΩF H]
    (μ : Measure ΩF) (κ : Kernel ΩF H) [IsProbabilityMeasure μ] [IsMarkovKernel κ]
    (A : ΩF → Set H) (hAm : ∀ᵐ F ∂μ, MeasurableSet (A F))
    (hpA : ∀ᵐ F ∂μ, κ F (A F) = 0) (hmi : mutualInfo (μ ⊗ₘ κ) ≠ ⊤)
    (hmeas : AEStronglyMeasurable (fun F ↦ pf2esIntegrand ((μ ⊗ₘ κ).snd.real (A F))) μ) :
    pf2esExact μ ((μ ⊗ₘ κ).snd) A = (mutualInfo (μ ⊗ₘ κ)).toReal ↔
      ∀ᵐ F ∂μ, κ F = (μ ⊗ₘ κ).snd[|(A F)ᶜ] := by
  let ν := (μ ⊗ₘ κ).snd
  rcases klDiv_compProd_ae_lt_top_and_integrable μ κ hmi with ⟨hlt_top, hint_mi, _⟩
  rcases ae_klDiv_cond_compProd_data μ κ A hAm hpA hmi hmeas hlt_top hint_mi with
    ⟨_, _, hint_gap, hgap_ae_fin, hgap_prob⟩
  rw [toReal_mutualInfo_eq_pf2esExact_add_cond_klDiv_compProd μ κ A hAm hpA hmi hmeas,
    eq_comm, add_eq_left,
    integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ ↦ ENNReal.toReal_nonneg) hint_gap]
  constructor
  · intro hzero
    filter_upwards [hzero, hgap_ae_fin, hgap_prob] with F hFz hfinF _
    have hkl0 : klDiv (κ F) (ν[|(A F)ᶜ]) = 0 :=
      ((ENNReal.toReal_eq_zero_iff (klDiv (κ F) (ν[|(A F)ᶜ]))).mp hFz).resolve_right hfinF
    exact klDiv_eq_zero_iff.mp hkl0
  · intro hae
    filter_upwards [hae] with F hF
    rw [hF, klDiv_self, ENNReal.toReal_zero, Pi.zero_apply]

/-- Unconstrained MOO specialization (`unconstrainedNonDomRegion`) of the extended-real
$\{\text{PF}\}^2$ES lower bound (Section 3.1, Eq. 6). -/
theorem moo_pf2esExactENNReal_le_mutualInfo {ΩF : Type*} [MeasurableSpace ΩF] {M : ℕ}
    (ρ : Measure (ΩF × (Fin M → ℝ))) [IsProbabilityMeasure ρ]
    (frontier : ΩF → Finset (Fin M → ℝ))
    (hpA : ∀ᵐ F ∂ρ.fst,
      ρ.condKernel F (unconstrainedNonDomRegion (frontier F : Set (Fin M → ℝ))) = 0) :
    pf2esExactENNReal ρ.fst ρ.snd
        (fun F ↦ unconstrainedNonDomRegion (frontier F : Set (Fin M → ℝ))) ≤
      mutualInfo ρ :=
  pf2esExactENNReal_le_mutualInfo ρ
    (fun F ↦ unconstrainedNonDomRegion (frontier F : Set (Fin M → ℝ)))
    (ae_of_all _ fun F ↦ measurableSet_unconstrainedNonDomRegion_finset (frontier F)) hpA

/-- Unconstrained MOO specialization (`unconstrainedNonDomRegion`) of the real-valued
$\{\text{PF}\}^2$ES lower bound (Section 3.1, Eq. 6). -/
theorem moo_pf2esExact_le_toReal_mutualInfo {ΩF : Type*} [MeasurableSpace ΩF] {M : ℕ}
    (ρ : Measure (ΩF × (Fin M → ℝ))) [IsProbabilityMeasure ρ]
    (frontier : ΩF → Finset (Fin M → ℝ))
    (hpA : ∀ᵐ F ∂ρ.fst,
      ρ.condKernel F (unconstrainedNonDomRegion (frontier F : Set (Fin M → ℝ))) = 0)
    (hmi : mutualInfo ρ ≠ ⊤)
    (hmeas : AEStronglyMeasurable (fun F ↦ pf2esIntegrand
      (ρ.snd.real (unconstrainedNonDomRegion (frontier F : Set (Fin M → ℝ))))) ρ.fst) :
    pf2esExact ρ.fst ρ.snd (fun F ↦ unconstrainedNonDomRegion (frontier F : Set (Fin M → ℝ))) ≤
      (mutualInfo ρ).toReal :=
  pf2esExact_le_toReal_mutualInfo ρ
    (fun F ↦ unconstrainedNonDomRegion (frontier F : Set (Fin M → ℝ)))
    (ae_of_all _ fun F ↦ measurableSet_unconstrainedNonDomRegion_finset (frontier F))
    hpA hmi hmeas

/-- Constrained MOO specialization (`feasibleNonDomRegion`) of the extended-real
$\{\text{PF}\}^2$ES lower bound (Section 3.1, Eq. 6). -/
theorem cmoo_pf2esExactENNReal_le_mutualInfo {ΩF : Type*} [MeasurableSpace ΩF] {M C : ℕ}
    (ρ : Measure (ΩF × ((Fin M → ℝ) × (Fin C → ℝ)))) [IsProbabilityMeasure ρ]
    (frontier : ΩF → Finset (Fin M → ℝ))
    (hpA : ∀ᵐ F ∂ρ.fst,
      ρ.condKernel F (feasibleNonDomRegion (C := C) (frontier F : Set (Fin M → ℝ))) = 0) :
    pf2esExactENNReal ρ.fst ρ.snd
        (fun F ↦ feasibleNonDomRegion (C := C) (frontier F : Set (Fin M → ℝ))) ≤
      mutualInfo ρ :=
  pf2esExactENNReal_le_mutualInfo ρ
    (fun F ↦ feasibleNonDomRegion (C := C) (frontier F : Set (Fin M → ℝ)))
    (ae_of_all _ fun F ↦ measurableSet_feasibleNonDomRegion_finset (frontier F)) hpA

/-- Constrained MOO specialization (`feasibleNonDomRegion`) of the real-valued
$\{\text{PF}\}^2$ES lower bound (Section 3.1, Eq. 6). -/
theorem cmoo_pf2esExact_le_toReal_mutualInfo {ΩF : Type*} [MeasurableSpace ΩF] {M C : ℕ}
    (ρ : Measure (ΩF × ((Fin M → ℝ) × (Fin C → ℝ)))) [IsProbabilityMeasure ρ]
    (frontier : ΩF → Finset (Fin M → ℝ))
    (hpA : ∀ᵐ F ∂ρ.fst,
      ρ.condKernel F (feasibleNonDomRegion (C := C) (frontier F : Set (Fin M → ℝ))) = 0)
    (hmi : mutualInfo ρ ≠ ⊤)
    (hmeas : AEStronglyMeasurable (fun F ↦ pf2esIntegrand
      (ρ.snd.real (feasibleNonDomRegion (C := C) (frontier F : Set (Fin M → ℝ))))) ρ.fst) :
    pf2esExact ρ.fst ρ.snd
        (fun F ↦ feasibleNonDomRegion (C := C) (frontier F : Set (Fin M → ℝ))) ≤
      (mutualInfo ρ).toReal :=
  pf2esExact_le_toReal_mutualInfo ρ
    (fun F ↦ feasibleNonDomRegion (C := C) (frontier F : Set (Fin M → ℝ)))
    (ae_of_all _ fun F ↦ measurableSet_feasibleNonDomRegion_finset (frontier F))
    hpA hmi hmeas

end TruncatedConditionalAndPF2ES

end Papers.arxiv_2204_05411

end
