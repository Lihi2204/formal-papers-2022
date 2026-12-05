module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yinglin Chen, Tongyang Xu, Izzat Darwazeh,
   "Index Modulation Pattern Design for Non-Orthogonal Multicarrier Signal Waveforms",
   arXiv:2204.08213 (v1), https://arxiv.org/abs/2204.08213. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.LogLikelihoodRatio
public import Papers.arxiv_2204_08213.WaveformAndPapr
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.PDF

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FinCases

/-!
# Coded SEFDM-IM Receiver Model, Circular AWGN Likelihood, and Exact LLR Identities

This module formalizes under standard Lean axioms the matched-filtering receiver equations,
exact stochastic circularly symmetric complex Gaussian laws for matched filtering and subblock
marginalization, intra-subblock vs inter-subblock ICI decomposition, quadratic subblock metric `Ψ`,
exact multidimensional Gaussian likelihood connected to
`TauCeti.Probability.properComplexGaussianPDF`, joint discrete-continuous subblock probability
measure, measure-theoretic conditional laws connected to Mathlib's `MeasureTheory.llr`, Bayes
posterior bit probabilities, exact and max-log log-likelihood ratios (LLRs), and separate
index/data/average bit-error-rate decomposition.

## Main declarations

* `Papers.arxiv_2204_08213.awgnReceived`, `Papers.arxiv_2204_08213.matchedFilterDemod`,
  `Papers.arxiv_2204_08213.matchedFilterDemod_eq_correlation_add_noise`,
  `Papers.arxiv_2204_08213.matchedFilterDemod_law`, and
  `Papers.arxiv_2204_08213.splitSubblocks_matchedFilterDemod_law`: AWGN reception `Y = X + W`,
  matched filtering `Φᴴ *ᵥ Y = C *ᵥ S + Φᴴ *ᵥ W`, OFDM collapse at `α = 1`, exact
  `properComplexGaussianMeasure` output laws `CN(C S, N₀ C)` and subblock marginal law, and exact
  intra-subblock vs inter-subblock ICI decomposition on each subblock `g`.
* `Papers.arxiv_2204_08213.complexGaussianDensity`,
  `Papers.arxiv_2204_08213.subblockMetric`, `Papers.arxiv_2204_08213.subblockLikelihood`,
  `Papers.arxiv_2204_08213.subblockLikelihood_eq_properComplexGaussianPDFReal`, and
  `Papers.arxiv_2204_08213.paperOneDimLikelihood`: complex Gaussian density, Hermitian
  inner-product identity `Ψ = (1 / N₀) (R - C S)ᴴ (R - C S)`, identification with
  `TauCeti.Probability.properComplexGaussianPDFReal`, exact `K`-dimensional normalization
  `∫ R, subblockLikelihood N₀ C R S = 1`, and comparison against `paperOneDimLikelihood`.
* `Papers.arxiv_2204_08213.SubblockCodebook.psiEvalsPerCodedBit`,
  `Papers.arxiv_2204_08213.subblockJointMeasure`,
  `Papers.arxiv_2204_08213.indexBitCondMeasure`, `Papers.arxiv_2204_08213.dataBitCondMeasure`,
  `Papers.arxiv_2204_08213.llr_indexBitCondMeasure_ae_eq`,
  `Papers.arxiv_2204_08213.llr_dataBitCondMeasure_ae_eq`,
  `Papers.arxiv_2204_08213.indexBitPosterior`, `Papers.arxiv_2204_08213.dataBitPosterior`,
  `Papers.arxiv_2204_08213.indexBitLLR`, `Papers.arxiv_2204_08213.dataBitLLR`, and
  `Papers.arxiv_2204_08213.indexBitLLR_maxLog_bounds`: joint discrete-continuous probability
  measure on `(Fin U × Fin D) × (Fin K → ℂ)` built from `properComplexGaussianMeasure`, conditional
  bit likelihood measures matching `MeasureTheory.llr`, Bayes posteriors summing to `1`, exact
  normalization cancellation in LLRs, and max-log bounds within `± log (#terms)`.
* `Papers.arxiv_2204_08213.bitErrorRate`, `Papers.arxiv_2204_08213.indexBER`,
  `Papers.arxiv_2204_08213.dataBER`, `Papers.arxiv_2204_08213.averageBER`: separate index,
  data, and combined bit-error rates satisfying the exact convex combination law.

## Source correspondence

* Section II-B, Eqs. `(11)`–`(12)` (`\eqref{eq:received_signal}`–
  `\eqref{eq:matched_filtering}`, lines 203–215): `awgnReceived`, `matchedFilterDemod`,
  `matchedFilterNoise`, `matchedFilterDemod_eq_correlation_add_noise`, `matchedFilterDemod_ofdm`,
  `matchedFilterDemod_law`, `splitSubblocks_matchedFilterDemod_eq`.
* Section II-B, lines 228 & 244 (intra-subblock vs inter-subblock ICI):
  `splitSubblocks_matchedFilterDemod_eq`, `splitSubblocks_matchedFilterDemod_ici_split`.
* Section II-B, Eqs. `(14)`–`(20)` (`\eqref{eq:LLR_index_bits}`–`\eqref{eq:LLR_data_2}`, lines
  228–270): `subblockMetric`, `subblockLikelihood`, `paperOneDimLikelihood`,
  `subblockJointMeasure`, `indexBitCondMeasure`, `dataBitCondMeasure`,
  `llr_indexBitCondMeasure_ae_eq`, `llr_dataBitCondMeasure_ae_eq`, `indexBitPosterior`,
  `dataBitPosterior`, `indexBitLLR`, `dataBitLLR`, `indexBitLLR_eq_log_exp_neg`,
  `dataBitLLR_eq_log_exp_neg`, `indexBitLLR_maxLog_bounds`, `dataBitLLR_maxLog_bounds`.
* Section V, lines 465–466 (index BER, data BER, average BER): `bitErrorRate`, `indexBER`,
  `dataBER`, `averageBER`, `averageBER_eq_weighted_sum`.

## Normalization note for Eq. (16)

* In `arXiv:2204.08213v1`, Section II-B, Eq. `(16)` (`\eqref{eq:likelihood}`, lines 238–243)
  writes the normalization factor of the `K`-dimensional circularly symmetric complex Gaussian
  density on `R^g ∈ ℂ^K` as `(π N₀)⁻¹` instead of `(π N₀)^(-K)`. Lemma
  `integral_subblockLikelihood_eq_one` proves via
  `TauCeti.Probability.integral_properComplexGaussianPDFReal_eq_one` that `(π N₀)^(-K) exp(-Ψ)`
  integrates to `1` over `Fin K → ℂ` for every `N₀ > 0`, whereas
  `integral_paperOneDimLikelihood_ne_one` proves that the printed `(π N₀)⁻¹` normalization
  integrates to `(π N₀)^(K - 1) ≠ 1` whenever `K ≥ 2` and `π N₀ ≠ 1` (e.g. `K = 4, N₀ = 1`).
  Because `indexBitLLR` and `dataBitLLR` take ratios of sums of likelihoods over identical
  `(π N₀)^(-K)` normalizations, the factor cancels identically in Eqs. `(18)` and `(20)`
  (`\eqref{eq:LLR_index_3}` and `\eqref{eq:LLR_data_2}`).
-/

public section

open scoped BigOperators ComplexOrder Matrix ENNReal MeasureTheory

namespace Papers.arxiv_2204_08213

/-! ### AWGN channel, matched filtering, Gaussian output laws, and ICI decomposition -/

/-- Received discrete-time SEFDM signal `Y = X + W` over an additive noise vector `W`. -/
def awgnReceived {N : ℕ} (X W : Fin N → ℂ) : Fin N → ℂ := X + W

theorem awgnReceived_def {N : ℕ} (X W : Fin N → ℂ) : awgnReceived X W = X + W := by rfl

/-- Matched-filter demodulator projecting the received signal `Y` onto the conjugate of the
non-orthogonal carrier matrix `Φᴴ *ᵥ Y`. -/
noncomputable def matchedFilterDemod {N : ℕ} (α : ℝ) (Y : Fin N → ℂ) : Fin N → ℂ :=
  (sefdmCarrierMatrix N α).conjTranspose.mulVec Y

/-- Matched-filtered noise vector `W_{Φᴴ} = Φᴴ *ᵥ W`. -/
noncomputable def matchedFilterNoise {N : ℕ} (α : ℝ) (W : Fin N → ℂ) : Fin N → ℂ :=
  (sefdmCarrierMatrix N α).conjTranspose.mulVec W

theorem matchedFilterDemod_def {N : ℕ} (α : ℝ) (Y : Fin N → ℂ) :
    matchedFilterDemod α Y = (sefdmCarrierMatrix N α).conjTranspose.mulVec Y := by rfl

theorem matchedFilterNoise_def {N : ℕ} (α : ℝ) (W : Fin N → ℂ) :
    matchedFilterNoise α W = (sefdmCarrierMatrix N α).conjTranspose.mulVec W := by rfl

/-- Fundamental matched-filter equation: `Φᴴ *ᵥ (sefdmModulate α S + W) = C *ᵥ S + Φᴴ *ᵥ W`. -/
theorem matchedFilterDemod_eq_correlation_add_noise {N : ℕ} (α : ℝ) (S W : Fin N → ℂ) :
    matchedFilterDemod α (awgnReceived (sefdmModulate α S) W) =
      (sefdmCorrelationMatrix N α).mulVec S + matchedFilterNoise α W := by
  rw [matchedFilterDemod_def, awgnReceived_def, sefdmModulate_def, Matrix.mulVec_add,
    Matrix.mulVec_mulVec, ← sefdmCorrelationMatrix_def, matchedFilterNoise_def]

/-- In the orthogonal OFDM case (`α = 1`, `N > 0`), matched filtering yields `S + W_{Φᴴ}` without
inter-carrier interference. -/
theorem matchedFilterDemod_ofdm {N : ℕ} (hN : 0 < N) (S W : Fin N → ℂ) :
    matchedFilterDemod 1 (awgnReceived (sefdmModulate 1 S) W) =
      S + matchedFilterNoise 1 W := by
  rw [matchedFilterDemod_eq_correlation_add_noise, sefdmCorrelationMatrix_one hN, Matrix.one_mulVec]

private theorem posSemidef_noiseCovariance {ι : Type*} [DecidableEq ι]
    {N₀ : ℝ} (hN₀ : 0 ≤ N₀) :
    ((N₀ : ℂ) • (1 : Matrix ι ι ℂ)).PosSemidef :=
  Matrix.PosSemidef.one.smul (Complex.zero_le_real.mpr hN₀)

private theorem posDef_noiseCovariance {ι : Type*} [DecidableEq ι]
    {N₀ : ℝ} (hN₀ : 0 < N₀) :
    ((N₀ : ℂ) • (1 : Matrix ι ι ℂ)).PosDef :=
  Matrix.PosDef.one.smul (Complex.zero_lt_real.mpr hN₀)

/-- Under white circular complex Gaussian noise `W ~ CN(0, N₀ I_N)`, the received AWGN signal
`Y = X + W` has law `CN(X, N₀ I_N)`. -/
theorem awgnReceived_law {N : ℕ} {N₀ : ℝ} (hN₀ : 0 ≤ N₀) (X : Fin N → ℂ) :
    (TauCeti.Probability.properComplexGaussianMeasure 0 ((N₀ : ℂ) • 1)).map
        (fun W ↦ awgnReceived X W) =
      TauCeti.Probability.properComplexGaussianMeasure X ((N₀ : ℂ) • 1) := by
  have hfun : (fun W : Fin N → ℂ ↦ awgnReceived X W) =
      fun W ↦ (1 : Matrix (Fin N) (Fin N) ℂ) *ᵥ W + X := by
    ext W k
    simp [awgnReceived_def, add_comm]
  rw [hfun, TauCeti.Probability.map_affine_properComplexGaussianMeasure 0
    (posSemidef_noiseCovariance hN₀) 1 X]
  simp

/-- Matched-filtered noise law: under `W ~ CN(0, N₀ I_N)`, `W_{Φᴴ} = Φᴴ *ᵥ W` has proper
complex Gaussian law `CN(0, N₀ C)` where `C = Φᴴ * Φ`. -/
theorem matchedFilterNoise_law {N : ℕ} (α : ℝ) {N₀ : ℝ} (hN₀ : 0 ≤ N₀) :
    (TauCeti.Probability.properComplexGaussianMeasure 0 ((N₀ : ℂ) • 1)).map
        (fun W ↦ matchedFilterNoise α W) =
      TauCeti.Probability.properComplexGaussianMeasure 0
        ((N₀ : ℂ) • sefdmCorrelationMatrix N α) := by
  have hfun : (fun W : Fin N → ℂ ↦ matchedFilterNoise α W) =
      fun W ↦ (sefdmCarrierMatrix N α).conjTranspose *ᵥ W + 0 := by
    ext W k
    simp [matchedFilterNoise_def]
  have hcov : (sefdmCarrierMatrix N α)ᴴ * ((N₀ : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)) *
      ((sefdmCarrierMatrix N α)ᴴ)ᴴ = (N₀ : ℂ) • sefdmCorrelationMatrix N α := by
    rw [Matrix.conjTranspose_conjTranspose, Matrix.mul_smul, Matrix.mul_one,
      Matrix.smul_mul, ← sefdmCorrelationMatrix_def]
  rw [hfun, TauCeti.Probability.map_affine_properComplexGaussianMeasure 0
    (posSemidef_noiseCovariance hN₀) (sefdmCarrierMatrix N α).conjTranspose 0, hcov]
  simp

/-- Matched-filter receiver stochastic law (Section II-B, Eq. (12)): under `W ~ CN(0, N₀ I_N)`,
`R = Φᴴ *ᵥ (Φ *ᵥ S + W)` has proper complex Gaussian law `CN(C *ᵥ S, N₀ C)`. -/
theorem matchedFilterDemod_law {N : ℕ} (α : ℝ) {N₀ : ℝ} (hN₀ : 0 ≤ N₀) (S : Fin N → ℂ) :
    (TauCeti.Probability.properComplexGaussianMeasure 0 ((N₀ : ℂ) • 1)).map
        (fun W ↦ matchedFilterDemod α (awgnReceived (sefdmModulate α S) W)) =
      TauCeti.Probability.properComplexGaussianMeasure ((sefdmCorrelationMatrix N α).mulVec S)
        ((N₀ : ℂ) • sefdmCorrelationMatrix N α) := by
  have hfun : (fun W : Fin N → ℂ ↦ matchedFilterDemod α (awgnReceived (sefdmModulate α S) W)) =
      fun W ↦ (sefdmCarrierMatrix N α).conjTranspose *ᵥ W +
        (sefdmCorrelationMatrix N α).mulVec S := by
    ext W k
    rw [matchedFilterDemod_eq_correlation_add_noise, matchedFilterNoise_def, add_comm]
  have hcov : (sefdmCarrierMatrix N α)ᴴ * ((N₀ : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)) *
      ((sefdmCarrierMatrix N α)ᴴ)ᴴ = (N₀ : ℂ) • sefdmCorrelationMatrix N α := by
    rw [Matrix.conjTranspose_conjTranspose, Matrix.mul_smul, Matrix.mul_one,
      Matrix.smul_mul, ← sefdmCorrelationMatrix_def]
  rw [hfun, TauCeti.Probability.map_affine_properComplexGaussianMeasure 0
    (posSemidef_noiseCovariance hN₀) (sefdmCarrierMatrix N α).conjTranspose
    ((sefdmCorrelationMatrix N α).mulVec S), hcov]
  simp

/-- In the orthogonal OFDM case (`α = 1`, `N > 0`), matched-filter demodulation yields white
proper complex Gaussian law `CN(S, N₀ I_N)`. -/
theorem matchedFilterDemod_ofdm_law {N : ℕ} (hN : 0 < N) {N₀ : ℝ} (hN₀ : 0 ≤ N₀)
    (S : Fin N → ℂ) :
    (TauCeti.Probability.properComplexGaussianMeasure 0 ((N₀ : ℂ) • 1)).map
        (fun W ↦ matchedFilterDemod 1 (awgnReceived (sefdmModulate 1 S) W)) =
      TauCeti.Probability.properComplexGaussianMeasure S ((N₀ : ℂ) • 1) := by
  rw [matchedFilterDemod_law 1 hN₀ S, sefdmCorrelationMatrix_one hN, Matrix.one_mulVec]

/-- Marginal stochastic law of subblock `g`: projecting `R = matchedFilterDemod α (Φ *ᵥ S + W)`
onto subblock `g` yields `CN(splitSubblocks (C *ᵥ S) g, N₀ C^g)`. -/
theorem splitSubblocks_matchedFilterDemod_law {G K : ℕ} (α : ℝ) {N₀ : ℝ} (hN₀ : 0 ≤ N₀)
    (S : Fin (G * K) → ℂ) (g : Fin G) :
    (TauCeti.Probability.properComplexGaussianMeasure 0 ((N₀ : ℂ) • 1)).map
        (fun W ↦
          splitSubblocks (matchedFilterDemod α (awgnReceived (sefdmModulate α S) W)) g) =
      TauCeti.Probability.properComplexGaussianMeasure
        (splitSubblocks ((sefdmCorrelationMatrix (G * K) α).mulVec S) g)
        ((N₀ : ℂ) • sefdmSubblockCorrelationMatrix G K α) := by
  have hcomp : (fun W : Fin (G * K) → ℂ ↦
        splitSubblocks (matchedFilterDemod α (awgnReceived (sefdmModulate α S) W)) g) =
      (fun R : Fin (G * K) → ℂ ↦ R ∘ subblockIndex G K g) ∘
        (fun W ↦ matchedFilterDemod α (awgnReceived (sefdmModulate α S) W)) := by
    ext W ρ
    simp [splitSubblocks_apply]
  have hmeas_demod : Measurable (fun W : Fin (G * K) → ℂ ↦
      matchedFilterDemod α (awgnReceived (sefdmModulate α S) W)) := by
    have heq : (fun W : Fin (G * K) → ℂ ↦
          matchedFilterDemod α (awgnReceived (sefdmModulate α S) W)) =
        fun W ↦ (sefdmCarrierMatrix (G * K) α).conjTranspose *ᵥ W +
          (sefdmCorrelationMatrix (G * K) α).mulVec S := by
      ext W k
      rw [matchedFilterDemod_eq_correlation_add_noise, matchedFilterNoise_def, add_comm]
    rw [heq]
    fun_prop
  have hmeas_proj : Measurable (fun R : Fin (G * K) → ℂ ↦ R ∘ subblockIndex G K g) :=
    Measurable.of_eval fun ρ ↦ measurable_pi_apply (subblockIndex G K g ρ)
  have hcov_pos : ((N₀ : ℂ) • sefdmCorrelationMatrix (G * K) α).PosSemidef :=
    (posSemidef_sefdmCorrelationMatrix (G * K) α).smul (Complex.zero_le_real.mpr hN₀)
  have hsubmat : ((N₀ : ℂ) • sefdmCorrelationMatrix (G * K) α).submatrix
      (subblockIndex G K g) (subblockIndex G K g) =
      (N₀ : ℂ) • sefdmSubblockCorrelationMatrix G K α := by
    ext ρ₁ ρ₂
    rw [Matrix.submatrix_apply, Matrix.smul_apply, Matrix.smul_apply,
      ← correlationSubblock_diag_eq G K α g, correlationSubblock_apply]
  have hmean : ((sefdmCorrelationMatrix (G * K) α).mulVec S) ∘ subblockIndex G K g =
      splitSubblocks ((sefdmCorrelationMatrix (G * K) α).mulVec S) g := by
    ext ρ
    simp
  rw [hcomp, ← MeasureTheory.Measure.map_map hmeas_proj hmeas_demod,
    matchedFilterDemod_law α hN₀ S,
    TauCeti.Probability.map_comp_properComplexGaussianMeasure _ hcov_pos (subblockIndex G K g),
    hsubmat, hmean]

/-- Exact block-wise subblock decomposition of the matched-filter output: subblock `g` receives its
intra-subblock correlation term `C^g *ᵥ S g`, the sum of inter-subblock ICI contributions from all
other subblocks `g' ≠ g`, and matched-filtered noise `splitSubblocks (matchedFilterNoise α W) g`. -/
theorem splitSubblocks_matchedFilterDemod_eq {G K : ℕ} (α : ℝ)
    (S : Fin G → Fin K → ℂ) (W : Fin (G * K) → ℂ) (g : Fin G) :
    splitSubblocks (matchedFilterDemod α (awgnReceived (sefdmModulate α (concatSubblocks S)) W)) g =
      (sefdmSubblockCorrelationMatrix G K α).mulVec (S g) +
        (∑ g' ∈ Finset.univ.erase g, (correlationSubblock G K α g g').mulVec (S g')) +
        splitSubblocks (matchedFilterNoise α W) g := by
  ext ρ
  rw [splitSubblocks_apply, matchedFilterDemod_eq_correlation_add_noise]
  simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Finset.sum_apply, splitSubblocks_apply]
  have hsum : (∑ k : Fin (G * K),
        sefdmCorrelationMatrix (G * K) α (subblockIndex G K g ρ) k * concatSubblocks S k) =
      ∑ g' : Fin G, ∑ ρ' : Fin K,
        correlationSubblock G K α g g' ρ ρ' * S g' ρ' := by
    rw [← (subblockIndexEquiv G K).sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun g' _ ↦ Finset.sum_congr rfl fun ρ' _ ↦ ?_
    simp only [subblockIndexEquiv_apply, concatSubblocks_subblockIndex, correlationSubblock_apply]
  rw [hsum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ g),
    ← correlationSubblock_diag_eq G K α g, add_assoc]

/-- Refined intra- and inter-subblock ICI decomposition separating the desired signal `S g` from the
intra-subblock ICI `(C^g - 1) *ᵥ S g` and the inter-subblock ICI from `g' ≠ g`. -/
theorem splitSubblocks_matchedFilterDemod_ici_split {G K : ℕ} (α : ℝ)
    (S : Fin G → Fin K → ℂ) (W : Fin (G * K) → ℂ) (g : Fin G) :
    splitSubblocks (matchedFilterDemod α (awgnReceived (sefdmModulate α (concatSubblocks S)) W)) g =
      S g + (sefdmSubblockCorrelationMatrix G K α - 1).mulVec (S g) +
        (∑ g' ∈ Finset.univ.erase g, (correlationSubblock G K α g g').mulVec (S g')) +
        splitSubblocks (matchedFilterNoise α W) g := by
  rw [splitSubblocks_matchedFilterDemod_eq, Matrix.sub_mulVec, Matrix.one_mulVec]
  abel

/-! ### Complex circular Gaussian density, subblock metric, and likelihood normalization -/

/-- Circularly symmetric complex Gaussian `CN(0, N₀)` probability density
`(π N₀)⁻¹ exp(-‖z‖² / N₀)` on `ℂ` with respect to Lebesgue measure `Complex.volume`. -/
noncomputable def complexGaussianDensity (N₀ : ℝ) (z : ℂ) : ℝ :=
  (Real.pi * N₀)⁻¹ * Real.exp (-(‖z‖ ^ 2 / N₀))

theorem complexGaussianDensity_def (N₀ : ℝ) (z : ℂ) :
    complexGaussianDensity N₀ z = (Real.pi * N₀)⁻¹ * Real.exp (-(‖z‖ ^ 2 / N₀)) := by rfl

/-- Nonnegativity of `complexGaussianDensity N₀ z` whenever `0 ≤ N₀`. -/
theorem complexGaussianDensity_nonneg {N₀ : ℝ} (hN₀ : 0 ≤ N₀) (z : ℂ) :
    0 ≤ complexGaussianDensity N₀ z := by
  rw [complexGaussianDensity_def]
  exact mul_nonneg (inv_nonneg.mpr (mul_nonneg Real.pi_pos.le hN₀)) (Real.exp_pos _).le

/-- Euclidean subblock quadratic metric
`Ψ(R, C, S) = (1 / N₀) * ∑ ρ, ‖R ρ - (C *ᵥ S) ρ‖ ^ 2`. -/
noncomputable def subblockMetric {K : ℕ} (N₀ : ℝ) (C : Matrix (Fin K) (Fin K) ℂ)
    (R S : Fin K → ℂ) : ℝ :=
  (1 / N₀) * ∑ ρ : Fin K, ‖R ρ - (C.mulVec S) ρ‖ ^ 2

theorem subblockMetric_def {K : ℕ} (N₀ : ℝ) (C : Matrix (Fin K) (Fin K) ℂ)
    (R S : Fin K → ℂ) :
    subblockMetric N₀ C R S = (1 / N₀) * ∑ ρ : Fin K, ‖R ρ - (C.mulVec S) ρ‖ ^ 2 := by rfl

/-- Complex Hermitian inner-product identity for `subblockMetric`:
`((subblockMetric N₀ C R S : ℝ) : ℂ) = (1 / (N₀ : ℂ)) * (star (R - C *ᵥ S) ⬝ᵥ (R - C *ᵥ S))`. -/
theorem subblockMetric_ofReal_eq_dotProduct {K : ℕ} (N₀ : ℝ) (C : Matrix (Fin K) (Fin K) ℂ)
    (R S : Fin K → ℂ) :
    ((subblockMetric N₀ C R S : ℝ) : ℂ) =
      (1 / (N₀ : ℂ)) * (star (R - C.mulVec S) ⬝ᵥ (R - C.mulVec S)) := by
  rw [subblockMetric_def, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one,
    Complex.ofReal_sum, dotProduct]
  congr 1
  refine Finset.sum_congr rfl fun ρ _ ↦ ?_
  rw [Pi.star_apply, Pi.sub_apply, Complex.ofReal_pow, ← Complex.conj_mul', Complex.star_def]

/-- `subblockMetric N₀ C R S ≥ 0` whenever `0 ≤ N₀`. -/
theorem subblockMetric_nonneg {K : ℕ} {N₀ : ℝ} (hN₀ : 0 ≤ N₀)
    (C : Matrix (Fin K) (Fin K) ℂ) (R S : Fin K → ℂ) :
    0 ≤ subblockMetric N₀ C R S :=
  mul_nonneg (one_div_nonneg.mpr hN₀) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- For `N₀ > 0`, `subblockMetric N₀ C R S = 0` iff `R = C *ᵥ S`. -/
theorem subblockMetric_eq_zero_iff {K : ℕ} {N₀ : ℝ} (hN₀ : 0 < N₀)
    (C : Matrix (Fin K) (Fin K) ℂ) (R S : Fin K → ℂ) :
    subblockMetric N₀ C R S = 0 ↔ R = C.mulVec S := by
  rw [subblockMetric_def, mul_eq_zero, one_div, inv_eq_zero, or_iff_right hN₀.ne',
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  simp [sub_eq_zero, funext_iff]

/-- Exact `K`-dimensional circular complex Gaussian likelihood
`(π N₀) ^ (-K) * exp (-subblockMetric N₀ C R S)` for subblock observation `R : Fin K → ℂ`. -/
noncomputable def subblockLikelihood {K : ℕ} (N₀ : ℝ) (C : Matrix (Fin K) (Fin K) ℂ)
    (R S : Fin K → ℂ) : ℝ :=
  (Real.pi * N₀)⁻¹ ^ K * Real.exp (-subblockMetric N₀ C R S)

theorem subblockLikelihood_def {K : ℕ} (N₀ : ℝ) (C : Matrix (Fin K) (Fin K) ℂ)
    (R S : Fin K → ℂ) :
    subblockLikelihood N₀ C R S =
      (Real.pi * N₀)⁻¹ ^ K * Real.exp (-subblockMetric N₀ C R S) := by rfl

/-- Literally transcribed 1-dimensional likelihood normalization `(π N₀)⁻¹ * exp (-Ψ)`, isolated
for comparison against `subblockLikelihood`. -/
noncomputable def paperOneDimLikelihood {K : ℕ} (N₀ : ℝ) (C : Matrix (Fin K) (Fin K) ℂ)
    (R S : Fin K → ℂ) : ℝ :=
  (Real.pi * N₀)⁻¹ * Real.exp (-subblockMetric N₀ C R S)

theorem paperOneDimLikelihood_def {K : ℕ} (N₀ : ℝ) (C : Matrix (Fin K) (Fin K) ℂ)
    (R S : Fin K → ℂ) :
    paperOneDimLikelihood N₀ C R S =
      (Real.pi * N₀)⁻¹ * Real.exp (-subblockMetric N₀ C R S) := by rfl

/-- Relation between `paperOneDimLikelihood` and the properly normalized `subblockLikelihood`. -/
theorem paperOneDimLikelihood_eq_mul_subblockLikelihood {K : ℕ} (hK : 0 < K) {N₀ : ℝ}
    (hN₀ : 0 < N₀) (C : Matrix (Fin K) (Fin K) ℂ) (R S : Fin K → ℂ) :
    paperOneDimLikelihood N₀ C R S =
      (Real.pi * N₀) ^ (K - 1) * subblockLikelihood N₀ C R S := by
  have hpiN₀ : Real.pi * N₀ ≠ 0 := (mul_pos Real.pi_pos hN₀).ne'
  rw [paperOneDimLikelihood_def, subblockLikelihood_def, ← mul_assoc]
  congr 1
  rw [inv_pow, eq_comm, mul_inv_eq_iff_eq_mul₀ (pow_ne_zero K hpiN₀),
    ← Nat.sub_add_cancel hK, pow_add, pow_one, mul_left_comm, inv_mul_cancel₀ hpiN₀, mul_one]
  simp

/-- `subblockLikelihood` is strictly positive whenever `0 < N₀`. -/
theorem subblockLikelihood_pos {K : ℕ} {N₀ : ℝ} (hN₀ : 0 < N₀)
    (C : Matrix (Fin K) (Fin K) ℂ) (R S : Fin K → ℂ) :
    0 < subblockLikelihood N₀ C R S :=
  mul_pos (pow_pos (inv_pos.mpr (mul_pos Real.pi_pos hN₀)) K) (Real.exp_pos _)

/-- `subblockLikelihood` is nonnegative whenever `0 ≤ N₀`. -/
theorem subblockLikelihood_nonneg {K : ℕ} {N₀ : ℝ} (hN₀ : 0 ≤ N₀)
    (C : Matrix (Fin K) (Fin K) ℂ) (R S : Fin K → ℂ) :
    0 ≤ subblockLikelihood N₀ C R S :=
  mul_nonneg (pow_nonneg (inv_nonneg.mpr (mul_nonneg Real.pi_pos.le hN₀)) K) (Real.exp_pos _).le

private theorem inv_smul_one_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {N₀ : ℝ} (hN₀ : 0 < N₀) :
    ((N₀ : ℂ) • (1 : Matrix ι ι ℂ))⁻¹ = ((N₀⁻¹ : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) := by
  have hN₀C : (N₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hN₀.ne'
  let _ : Invertible (N₀ : ℂ) := invertibleOfNonzero hN₀C
  rw [Matrix.inv_smul (1 : Matrix ι ι ℂ) (N₀ : ℂ) (by simp), inv_one, invOf_eq_inv,
    Complex.ofReal_inv]

private theorem det_re_smul_one {ι : Type*} [Fintype ι] [DecidableEq ι] (N₀ : ℝ) :
    ((N₀ : ℂ) • (1 : Matrix ι ι ℂ)).det.re = N₀ ^ Fintype.card ι := by
  rw [Matrix.det_smul, Matrix.det_one, mul_one, ← Complex.ofReal_pow, Complex.ofReal_re]

/-- Exact identification of `subblockLikelihood` with
`TauCeti.Probability.properComplexGaussianPDFReal` for mean `C *ᵥ S` and white covariance
`N₀ • I_K` whenever `0 < N₀`. -/
theorem subblockLikelihood_eq_properComplexGaussianPDFReal {K : ℕ} {N₀ : ℝ} (hN₀ : 0 < N₀)
    (C : Matrix (Fin K) (Fin K) ℂ) (R S : Fin K → ℂ) :
    subblockLikelihood N₀ C R S =
      TauCeti.Probability.properComplexGaussianPDFReal (C.mulVec S) ((N₀ : ℂ) • 1) R := by
  have hC : ((N₀ : ℂ) • (1 : Matrix (Fin K) (Fin K) ℂ)).PosDef :=
    posDef_noiseCovariance hN₀
  rw [TauCeti.Probability.properComplexGaussianPDFReal_of_posDef (C.mulVec S) R hC,
    inv_smul_one_eq hN₀, det_re_smul_one, Fintype.card_fin, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_smul, smul_eq_mul, Complex.ofReal_inv, inv_eq_one_div,
    ← subblockMetric_ofReal_eq_dotProduct N₀ C R S, Complex.ofReal_re,
    subblockLikelihood_def, div_eq_inv_mul, mul_inv, mul_pow, inv_pow, inv_pow, ← mul_inv]

/-- Scalar complex Gaussian density `complexGaussianDensity N₀ z` agrees identically with
`TauCeti.Probability.properComplexGaussianPDFReal` on `Fin 1 → ℂ` whenever `0 < N₀`. -/
theorem complexGaussianDensity_eq_properComplexGaussianPDFReal {N₀ : ℝ} (hN₀ : 0 < N₀) (z : ℂ) :
    complexGaussianDensity N₀ z =
      TauCeti.Probability.properComplexGaussianPDFReal (0 : Fin 1 → ℂ) ((N₀ : ℂ) • 1)
        (fun _ ↦ z) := by
  have h1 : subblockLikelihood N₀ (0 : Matrix (Fin 1) (Fin 1) ℂ) (fun _ ↦ z) 0 =
      complexGaussianDensity N₀ z := by
    rw [subblockLikelihood_def, subblockMetric_def, complexGaussianDensity_def]
    simp [div_eq_inv_mul, mul_comm]
  rw [← h1, subblockLikelihood_eq_properComplexGaussianPDFReal hN₀]
  simp

/-- Continuity (hence measurability) of `R ↦ subblockLikelihood N₀ C R S` on `Fin K → ℂ`. -/
theorem continuous_subblockLikelihood {K : ℕ} (N₀ : ℝ)
    (C : Matrix (Fin K) (Fin K) ℂ) (S : Fin K → ℂ) :
    Continuous (fun R : Fin K → ℂ ↦ subblockLikelihood N₀ C R S) := by
  unfold subblockLikelihood subblockMetric
  fun_prop

/-- Exact integral normalization: for any `K`, `N₀ > 0`, `C`, and `S`, integrating
`subblockLikelihood N₀ C R S` over `R : Fin K → ℂ` yields `1`. -/
theorem integral_subblockLikelihood_eq_one {K : ℕ} {N₀ : ℝ} (hN₀ : 0 < N₀)
    (C : Matrix (Fin K) (Fin K) ℂ) (S : Fin K → ℂ) :
    (∫ R : Fin K → ℂ, subblockLikelihood N₀ C R S) = 1 := by
  have hfun : (fun R : Fin K → ℂ ↦ subblockLikelihood N₀ C R S) =
      TauCeti.Probability.properComplexGaussianPDFReal (C.mulVec S) ((N₀ : ℂ) • 1) :=
    funext fun R ↦ subblockLikelihood_eq_properComplexGaussianPDFReal hN₀ C R S
  rw [hfun]
  exact TauCeti.Probability.integral_properComplexGaussianPDFReal_eq_one
    (C.mulVec S) (posDef_noiseCovariance hN₀)

private theorem lintegral_subblockLikelihood_eq_one {K : ℕ} {N₀ : ℝ} (hN₀ : 0 < N₀)
    (C : Matrix (Fin K) (Fin K) ℂ) (S : Fin K → ℂ) :
    (∫⁻ R : Fin K → ℂ, ENNReal.ofReal (subblockLikelihood N₀ C R S)) = 1 := by
  have hfun : (fun R : Fin K → ℂ ↦ ENNReal.ofReal (subblockLikelihood N₀ C R S)) =
      TauCeti.Probability.properComplexGaussianPDF (C.mulVec S) ((N₀ : ℂ) • 1) :=
    funext fun R ↦ by
      rw [TauCeti.Probability.properComplexGaussianPDF_eq_ofReal,
        subblockLikelihood_eq_properComplexGaussianPDFReal hN₀ C R S]
  rw [hfun]
  exact TauCeti.Probability.lintegral_properComplexGaussianPDF_eq_one
    (C.mulVec S) (posDef_noiseCovariance hN₀)

/-- Total integral of the 1-dimensional formula `paperOneDimLikelihood` over `Fin K → ℂ`
equals `(π N₀) ^ (K - 1)`. -/
theorem integral_paperOneDimLikelihood_eq {K : ℕ} (hK : 0 < K) {N₀ : ℝ} (hN₀ : 0 < N₀)
    (C : Matrix (Fin K) (Fin K) ℂ) (S : Fin K → ℂ) :
    (∫ R : Fin K → ℂ, paperOneDimLikelihood N₀ C R S) = (Real.pi * N₀) ^ (K - 1) := by
  have hfun : (fun R : Fin K → ℂ ↦ paperOneDimLikelihood N₀ C R S) =
      fun R ↦ (Real.pi * N₀) ^ (K - 1) * subblockLikelihood N₀ C R S :=
    funext fun R ↦ paperOneDimLikelihood_eq_mul_subblockLikelihood hK hN₀ C R S
  rw [hfun, MeasureTheory.integral_const_mul, integral_subblockLikelihood_eq_one hN₀, mul_one]

/-- Counterexample showing `paperOneDimLikelihood` fails probability normalization at `K = 4`,
`N₀ = 1` over `Fin 4 → ℂ`. -/
theorem integral_paperOneDimLikelihood_ne_one (C : Matrix (Fin 4) (Fin 4) ℂ) (S : Fin 4 → ℂ) :
    (∫ R : Fin 4 → ℂ, paperOneDimLikelihood 1 C R S) ≠ 1 := by
  rw [integral_paperOneDimLikelihood_eq (by omega) one_pos C S, mul_one]
  have hpi_gt : (1 : ℝ) < Real.pi := by linarith [Real.pi_gt_three]
  exact (one_lt_pow₀ hpi_gt (by norm_num)).ne'

/-! ### Subblock complexity, joint probability measure, conditional laws, and Mathlib LLRs -/

/-- Total subblock evaluations per coded bit `(patternCount * dataCount) / (L₁ + L₂)` required by
a subblock LLR detector on `cb`. -/
noncomputable def SubblockCodebook.psiEvalsPerCodedBit {K L₁ L₂ : ℕ}
    (cb : SubblockCodebook K L₁ L₂) : ℝ :=
  (cb.patternCount * cb.dataCount : ℝ) / ((L₁ + L₂ : ℕ) : ℝ)

theorem SubblockCodebook.psiEvalsPerCodedBit_def {K L₁ L₂ : ℕ}
    (cb : SubblockCodebook K L₁ L₂) :
    cb.psiEvalsPerCodedBit = (cb.patternCount * cb.dataCount : ℝ) / ((L₁ + L₂ : ℕ) : ℝ) := by
  rfl

/-- Joint discrete-continuous probability measure over `((u, d), R)` modeling uniform prior
selection of `(u, d)` followed by circular complex Gaussian AWGN reception
`R | (u, d) ~ CN(C S(u, d), N₀ I)`. -/
noncomputable def subblockJointMeasure {K L₁ L₂ : ℕ} (cb : SubblockCodebook K L₁ L₂)
    (N₀ : ℝ) (C : Matrix (Fin K) (Fin K) ℂ) :
    MeasureTheory.Measure ((Fin cb.patternCount × Fin cb.dataCount) × (Fin K → ℂ)) :=
  MeasureTheory.Measure.sum fun p : Fin cb.patternCount × Fin cb.dataCount ↦
    ENNReal.ofReal ((cb.patternCount * cb.dataCount : ℝ)⁻¹) •
      (MeasureTheory.Measure.dirac p).prod
        (TauCeti.Probability.properComplexGaussianMeasure
          (C.mulVec (cb.subblockVector p.1 p.2)) ((N₀ : ℂ) • 1))

private theorem withDensity_subblockLikelihood_eq_properComplexGaussianMeasure {K : ℕ}
    {N₀ : ℝ} (hN₀ : 0 < N₀) (C : Matrix (Fin K) (Fin K) ℂ) (S : Fin K → ℂ) :
    (MeasureTheory.volume.withDensity
        fun R : Fin K → ℂ ↦ ENNReal.ofReal (subblockLikelihood N₀ C R S)) =
      TauCeti.Probability.properComplexGaussianMeasure (C.mulVec S) ((N₀ : ℂ) • 1) := by
  rw [TauCeti.Probability.properComplexGaussianMeasure_eq_withDensity
    (C.mulVec S) (posDef_noiseCovariance hN₀)]
  congr 1
  ext R
  rw [TauCeti.Probability.properComplexGaussianPDF_eq_ofReal,
    subblockLikelihood_eq_properComplexGaussianPDFReal hN₀ C R S]

/-- `subblockJointMeasure cb N₀ C` is a genuine probability measure on
`(Fin cb.patternCount × Fin cb.dataCount) × (Fin K → ℂ)` whenever `0 < N₀`
(indeed for all `N₀`, as `properComplexGaussianMeasure` is a Dirac mass for `N₀ ≤ 0`). -/
theorem isProbabilityMeasure_subblockJointMeasure {K L₁ L₂ : ℕ} (cb : SubblockCodebook K L₁ L₂)
    {N₀ : ℝ} (_hN₀ : 0 < N₀) (C : Matrix (Fin K) (Fin K) ℂ) :
    MeasureTheory.IsProbabilityMeasure (subblockJointMeasure cb N₀ C) := by
  refine ⟨?_⟩
  rw [subblockJointMeasure, MeasureTheory.Measure.sum_apply _ MeasurableSet.univ]
  have hterm : ∀ p : Fin cb.patternCount × Fin cb.dataCount,
      (ENNReal.ofReal ((cb.patternCount * cb.dataCount : ℝ)⁻¹) •
        (MeasureTheory.Measure.dirac p).prod
          (TauCeti.Probability.properComplexGaussianMeasure
            (C.mulVec (cb.subblockVector p.1 p.2)) ((N₀ : ℂ) • 1)))
        Set.univ =
        ENNReal.ofReal ((cb.patternCount * cb.dataCount : ℝ)⁻¹) := fun p ↦ by
    change ENNReal.ofReal ((cb.patternCount * cb.dataCount : ℝ)⁻¹) *
        ((MeasureTheory.Measure.dirac p).prod
          (TauCeti.Probability.properComplexGaussianMeasure
            (C.mulVec (cb.subblockVector p.1 p.2)) ((N₀ : ℂ) • 1)))
          Set.univ =
      ENNReal.ofReal ((cb.patternCount * cb.dataCount : ℝ)⁻¹)
    rw [← Set.univ_prod_univ,
      MeasureTheory.Measure.prod_prod, MeasureTheory.Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_of_mem (Set.mem_univ p), Pi.one_apply, one_mul,
      MeasureTheory.measure_univ, mul_one]
  simp_rw [hterm, tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin, nsmul_eq_mul]
  have hcard_pos : (0 : ℝ) < (cb.patternCount : ℝ) * (cb.dataCount : ℝ) :=
    mul_pos (Nat.cast_pos.mpr cb.patternCount_pos) (Nat.cast_pos.mpr cb.dataCount_pos)
  rw [← Nat.cast_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    Nat.cast_mul, mul_inv_cancel₀ hcard_pos.ne', ENNReal.ofReal_one]

/-- Conditional subblock observation measure given index bit `l` equals `b : ZMod 2`, defined
as the uniform mixture of `CN(C S(u, d), N₀ I_K)` over `u ∈ cb.indexPatternClass l b` and `d`. -/
noncomputable def indexBitCondMeasure {K L₁ L₂ : ℕ} (cb : SubblockCodebook K L₁ L₂)
    (N₀ : ℝ) (C : Matrix (Fin K) (Fin K) ℂ) (l : Fin L₁) (b : ZMod 2) :
    MeasureTheory.Measure (Fin K → ℂ) :=
  ENNReal.ofReal ((2 ^ (L₁ - 1) * cb.dataCount : ℝ)⁻¹) •
    ∑ u ∈ cb.indexPatternClass l b, ∑ d : Fin cb.dataCount,
      TauCeti.Probability.properComplexGaussianMeasure
        (C.mulVec (cb.subblockVector u d)) ((N₀ : ℂ) • 1)

/-- Conditional subblock observation measure given data bit `v` equals `b : ZMod 2`, defined
as the uniform mixture of `CN(C S(u, d), N₀ I_K)` over `u` and `d ∈ cb.dataSymbolClass v b`. -/
noncomputable def dataBitCondMeasure {K L₁ L₂ : ℕ} (cb : SubblockCodebook K L₁ L₂)
    (N₀ : ℝ) (C : Matrix (Fin K) (Fin K) ℂ) (v : Fin L₂) (b : ZMod 2) :
    MeasureTheory.Measure (Fin K → ℂ) :=
  ENNReal.ofReal ((cb.patternCount * 2 ^ (L₂ - 1) : ℝ)⁻¹) •
    ∑ u : Fin cb.patternCount, ∑ d ∈ cb.dataSymbolClass v b,
      TauCeti.Probability.properComplexGaussianMeasure
        (C.mulVec (cb.subblockVector u d)) ((N₀ : ℂ) • 1)

private theorem measure_finset_sum_apply {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → MeasureTheory.Measure α) (A : Set α) :
    (∑ i ∈ s, μ i) A = ∑ i ∈ s, μ i A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [ha, ih]

private theorem withDensity_finset_sum {α ι : Type*} [MeasurableSpace α]
    (ν : MeasureTheory.Measure α) (s : Finset ι) (f : ι → α → ℝ≥0∞)
    (hf : ∀ i ∈ s, Measurable (f i)) :
    ν.withDensity (fun x ↦ ∑ i ∈ s, f i x) = ∑ i ∈ s, ν.withDensity (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    have ha_meas : Measurable (f a) := hf a (Finset.mem_insert_self a s)
    have hs_meas : ∀ i ∈ s, Measurable (f i) := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    change ν.withDensity (f a + fun x ↦ ∑ i ∈ s, f i x) =
      ν.withDensity (f a) + ∑ i ∈ s, ν.withDensity (f i)
    rw [MeasureTheory.withDensity_add_left ha_meas, ih hs_meas]

/-- Conditional index-bit observation measure `indexBitCondMeasure` is a probability measure for
every `cb`, `N₀`, `C`, `l`, and `b`. -/
theorem isProbabilityMeasure_indexBitCondMeasure {K L₁ L₂ : ℕ} (cb : SubblockCodebook K L₁ L₂)
    (N₀ : ℝ) (C : Matrix (Fin K) (Fin K) ℂ) (l : Fin L₁) (b : ZMod 2) :
    MeasureTheory.IsProbabilityMeasure (indexBitCondMeasure cb N₀ C l b) := by
  refine ⟨?_⟩
  rw [indexBitCondMeasure, smul_apply, smul_eq_mul, measure_finset_sum_apply]
  simp_rw [measure_finset_sum_apply, MeasureTheory.measure_univ, Finset.sum_const, nsmul_eq_mul,
    mul_one, Finset.card_univ, Fintype.card_fin, cb.card_indexPatternClass l b]
  have hpos : (0 : ℝ) < (2 ^ (L₁ - 1) : ℝ) * (cb.dataCount : ℝ) :=
    mul_pos (by positivity) (Nat.cast_pos.mpr cb.dataCount_pos)
  rw [← Nat.cast_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr hpos.le)]
  push_cast
  rw [inv_mul_cancel₀ hpos.ne', ENNReal.ofReal_one]

/-- Conditional data-bit observation measure `dataBitCondMeasure` is a probability measure for
every `cb`, `N₀`, `C`, `v`, and `b`. -/
theorem isProbabilityMeasure_dataBitCondMeasure {K L₁ L₂ : ℕ} (cb : SubblockCodebook K L₁ L₂)
    (N₀ : ℝ) (C : Matrix (Fin K) (Fin K) ℂ) (v : Fin L₂) (b : ZMod 2) :
    MeasureTheory.IsProbabilityMeasure (dataBitCondMeasure cb N₀ C v b) := by
  refine ⟨?_⟩
  rw [dataBitCondMeasure, smul_apply, smul_eq_mul, measure_finset_sum_apply]
  simp_rw [measure_finset_sum_apply, MeasureTheory.measure_univ, Finset.sum_const, nsmul_eq_mul,
    mul_one, Finset.card_univ, Fintype.card_fin, cb.card_dataSymbolClass v b]
  have hpos : (0 : ℝ) < (cb.patternCount : ℝ) * (2 ^ (L₂ - 1) : ℝ) :=
    mul_pos (Nat.cast_pos.mpr cb.patternCount_pos) (by positivity)
  rw [← Nat.cast_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr hpos.le)]
  push_cast
  rw [inv_mul_cancel₀ hpos.ne', ENNReal.ofReal_one]

private theorem indexBitCondMeasure_eq_withDensity {K L₁ L₂ : ℕ} (cb : SubblockCodebook K L₁ L₂)
    {N₀ : ℝ} (hN₀ : 0 < N₀) (C : Matrix (Fin K) (Fin K) ℂ) (l : Fin L₁) (b : ZMod 2) :
    indexBitCondMeasure cb N₀ C l b =
      MeasureTheory.volume.withDensity fun R : Fin K → ℂ ↦
        ENNReal.ofReal
          (((2 ^ (L₁ - 1) * cb.dataCount : ℝ)⁻¹) *
            ∑ u ∈ cb.indexPatternClass l b, ∑ d : Fin cb.dataCount,
              subblockLikelihood N₀ C R (cb.subblockVector u d)) := by
  have hmeas_term : ∀ u : Fin cb.patternCount, ∀ d : Fin cb.dataCount,
      Measurable fun R : Fin K → ℂ ↦
        ENNReal.ofReal (subblockLikelihood N₀ C R (cb.subblockVector u d)) := fun u d ↦
    (continuous_subblockLikelihood N₀ C (cb.subblockVector u d)).measurable.ennreal_ofReal
  have hmeas_inner : ∀ u : Fin cb.patternCount,
      Measurable fun R : Fin K → ℂ ↦
        ∑ d : Fin cb.dataCount,
          ENNReal.ofReal (subblockLikelihood N₀ C R (cb.subblockVector u d)) := fun u ↦
    Finset.measurable_sum Finset.univ fun d _ ↦ hmeas_term u d
  have hmeas_sum : Measurable fun R : Fin K → ℂ ↦
      ∑ u ∈ cb.indexPatternClass l b, ∑ d : Fin cb.dataCount,
        ENNReal.ofReal (subblockLikelihood N₀ C R (cb.subblockVector u d)) :=
    Finset.measurable_sum _ fun u _ ↦ hmeas_inner u
  rw [indexBitCondMeasure]
  simp_rw [← withDensity_subblockLikelihood_eq_properComplexGaussianMeasure hN₀]
  have hinner : ∀ u : Fin cb.patternCount,
      (∑ d : Fin cb.dataCount,
        MeasureTheory.volume.withDensity fun R : Fin K → ℂ ↦
          ENNReal.ofReal (subblockLikelihood N₀ C R (cb.subblockVector u d))) =
      MeasureTheory.volume.withDensity fun R : Fin K → ℂ ↦
        ∑ d : Fin cb.dataCount,
          ENNReal.ofReal (subblockLikelihood N₀ C R (cb.subblockVector u d)) := fun u ↦
    (withDensity_finset_sum MeasureTheory.volume Finset.univ
      (fun d R ↦ ENNReal.ofReal (subblockLikelihood N₀ C R (cb.subblockVector u d)))
      fun d _ ↦ hmeas_term u d).symm
  simp_rw [hinner]
  rw [← withDensity_finset_sum MeasureTheory.volume (cb.indexPatternClass l b)
    (fun u R ↦ ∑ d : Fin cb.dataCount,
      ENNReal.ofReal (subblockLikelihood N₀ C R (cb.subblockVector u d)))
    fun u _ ↦ hmeas_inner u]
  rw [← MeasureTheory.withDensity_smul _ hmeas_sum]
  congr 1
  ext R
  simp only [Pi.smul_apply, smul_eq_mul]
  have hc : 0 ≤ ((2 ^ (L₁ - 1) * cb.dataCount : ℝ)⁻¹) := by positivity
  rw [ENNReal.ofReal_mul hc, ENNReal.ofReal_sum_of_nonneg (fun u _ ↦
    Finset.sum_nonneg fun d _ ↦ subblockLikelihood_nonneg hN₀.le C R _)]
  congr 1
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  exact (ENNReal.ofReal_sum_of_nonneg fun d _ ↦ subblockLikelihood_nonneg hN₀.le C R _).symm

private theorem dataBitCondMeasure_eq_withDensity {K L₁ L₂ : ℕ} (cb : SubblockCodebook K L₁ L₂)
    {N₀ : ℝ} (hN₀ : 0 < N₀) (C : Matrix (Fin K) (Fin K) ℂ) (v : Fin L₂) (b : ZMod 2) :
    dataBitCondMeasure cb N₀ C v b =
      MeasureTheory.volume.withDensity fun R : Fin K → ℂ ↦
        ENNReal.ofReal
          (((cb.patternCount * 2 ^ (L₂ - 1) : ℝ)⁻¹) *
            ∑ u : Fin cb.patternCount, ∑ d ∈ cb.dataSymbolClass v b,
              subblockLikelihood N₀ C R (cb.subblockVector u d)) := by
  have hmeas_term : ∀ u : Fin cb.patternCount, ∀ d : Fin cb.dataCount,
      Measurable fun R : Fin K → ℂ ↦
        ENNReal.ofReal (subblockLikelihood N₀ C R (cb.subblockVector u d)) := fun u d ↦
    (continuous_subblockLikelihood N₀ C (cb.subblockVector u d)).measurable.ennreal_ofReal
  have hmeas_inner : ∀ u : Fin cb.patternCount,
      Measurable fun R : Fin K → ℂ ↦
        ∑ d ∈ cb.dataSymbolClass v b,
          ENNReal.ofReal (subblockLikelihood N₀ C R (cb.subblockVector u d)) := fun u ↦
    Finset.measurable_sum _ fun d _ ↦ hmeas_term u d
  have hmeas_sum : Measurable fun R : Fin K → ℂ ↦
      ∑ u : Fin cb.patternCount, ∑ d ∈ cb.dataSymbolClass v b,
        ENNReal.ofReal (subblockLikelihood N₀ C R (cb.subblockVector u d)) :=
    Finset.measurable_sum Finset.univ fun u _ ↦ hmeas_inner u
  rw [dataBitCondMeasure]
  simp_rw [← withDensity_subblockLikelihood_eq_properComplexGaussianMeasure hN₀]
  have hinner : ∀ u : Fin cb.patternCount,
      (∑ d ∈ cb.dataSymbolClass v b,
        MeasureTheory.volume.withDensity fun R : Fin K → ℂ ↦
          ENNReal.ofReal (subblockLikelihood N₀ C R (cb.subblockVector u d))) =
      MeasureTheory.volume.withDensity fun R : Fin K → ℂ ↦
        ∑ d ∈ cb.dataSymbolClass v b,
          ENNReal.ofReal (subblockLikelihood N₀ C R (cb.subblockVector u d)) := fun u ↦
    (withDensity_finset_sum MeasureTheory.volume (cb.dataSymbolClass v b)
      (fun d R ↦ ENNReal.ofReal (subblockLikelihood N₀ C R (cb.subblockVector u d)))
      fun d _ ↦ hmeas_term u d).symm
  simp_rw [hinner]
  rw [← withDensity_finset_sum MeasureTheory.volume Finset.univ
    (fun u R ↦ ∑ d ∈ cb.dataSymbolClass v b,
      ENNReal.ofReal (subblockLikelihood N₀ C R (cb.subblockVector u d)))
    fun u _ ↦ hmeas_inner u]
  rw [← MeasureTheory.withDensity_smul _ hmeas_sum]
  congr 1
  ext R
  simp only [Pi.smul_apply, smul_eq_mul]
  have hc : 0 ≤ ((cb.patternCount * 2 ^ (L₂ - 1) : ℝ)⁻¹) := by positivity
  rw [ENNReal.ofReal_mul hc, ENNReal.ofReal_sum_of_nonneg (fun u _ ↦
    Finset.sum_nonneg fun d _ ↦ subblockLikelihood_nonneg hN₀.le C R _)]
  congr 1
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  exact (ENNReal.ofReal_sum_of_nonneg fun d _ ↦ subblockLikelihood_nonneg hN₀.le C R _).symm

/-- Bayes disintegration identity relating the joint probability measure `subblockJointMeasure`
on the event `{indexBit u l = b} ×ˢ A` to the conditional law `indexBitCondMeasure`. -/
theorem subblockJointMeasure_indexBit_event {K L₁ L₂ : ℕ} (cb : SubblockCodebook K L₁ L₂)
    (N₀ : ℝ) (C : Matrix (Fin K) (Fin K) ℂ) (l : Fin L₁) (b : ZMod 2) (hl : 0 < L₁)
    {A : Set (Fin K → ℂ)} (hA : MeasurableSet A) :
    subblockJointMeasure cb N₀ C
        ({p : Fin cb.patternCount × Fin cb.dataCount | cb.indexBit p.1 l = b} ×ˢ A) =
      ENNReal.ofReal (2⁻¹ : ℝ) * indexBitCondMeasure cb N₀ C l b A := by
  let S : Set (Fin cb.patternCount × Fin cb.dataCount) := {p | cb.indexBit p.1 l = b}
  have hS : MeasurableSet S := .of_discrete
  rw [subblockJointMeasure, MeasureTheory.Measure.sum_apply _ (hS.prod hA), tsum_fintype,
    Fintype.sum_prod_type]
  have hterm : ∀ u : Fin cb.patternCount, ∀ d : Fin cb.dataCount,
      (ENNReal.ofReal ((cb.patternCount * cb.dataCount : ℝ)⁻¹) •
        (MeasureTheory.Measure.dirac (u, d)).prod
          (TauCeti.Probability.properComplexGaussianMeasure
            (C.mulVec (cb.subblockVector u d)) ((N₀ : ℂ) • 1)))
        (S ×ˢ A) =
      if cb.indexBit u l = b then
        ENNReal.ofReal ((cb.patternCount * cb.dataCount : ℝ)⁻¹) *
          TauCeti.Probability.properComplexGaussianMeasure
            (C.mulVec (cb.subblockVector u d)) ((N₀ : ℂ) • 1) A
      else 0 := fun u d ↦ by
    rw [smul_apply, smul_eq_mul, MeasureTheory.Measure.prod_prod,
      MeasureTheory.Measure.dirac_apply' _ hS]
    by_cases hu : cb.indexBit u l = b
    · have hmem : (u, d) ∈ S := hu
      simp [hu, Set.indicator_of_mem hmem]
    · have hnmem : (u, d) ∉ S := hu
      simp [hu, Set.indicator_of_notMem hnmem]
  simp_rw [hterm]
  have hsum_filter :
      (∑ u : Fin cb.patternCount, ∑ d : Fin cb.dataCount,
        if cb.indexBit u l = b then
          ENNReal.ofReal ((cb.patternCount * cb.dataCount : ℝ)⁻¹) *
            TauCeti.Probability.properComplexGaussianMeasure
              (C.mulVec (cb.subblockVector u d)) ((N₀ : ℂ) • 1) A
        else 0) =
      ENNReal.ofReal ((cb.patternCount * cb.dataCount : ℝ)⁻¹) *
        ∑ u ∈ cb.indexPatternClass l b, ∑ d : Fin cb.dataCount,
          TauCeti.Probability.properComplexGaussianMeasure
            (C.mulVec (cb.subblockVector u d)) ((N₀ : ℂ) • 1) A := by
    have hinner_pull : ∀ u : Fin cb.patternCount,
        (∑ d : Fin cb.dataCount,
          if cb.indexBit u l = b then
            ENNReal.ofReal ((cb.patternCount * cb.dataCount : ℝ)⁻¹) *
              TauCeti.Probability.properComplexGaussianMeasure
                (C.mulVec (cb.subblockVector u d)) ((N₀ : ℂ) • 1) A
          else 0) =
        if cb.indexBit u l = b then
          ENNReal.ofReal ((cb.patternCount * cb.dataCount : ℝ)⁻¹) *
            ∑ d : Fin cb.dataCount,
              TauCeti.Probability.properComplexGaussianMeasure
                (C.mulVec (cb.subblockVector u d)) ((N₀ : ℂ) • 1) A
        else 0 := fun u ↦ by
      by_cases hu : cb.indexBit u l = b <;> simp [hu, Finset.mul_sum]
    simp_rw [hinner_pull]
    rw [SubblockCodebook.indexPatternClass_def, ← Finset.sum_filter, Finset.mul_sum]
  rw [hsum_filter, indexBitCondMeasure, smul_apply, smul_eq_mul, measure_finset_sum_apply]
  simp_rw [measure_finset_sum_apply]
  rw [← mul_assoc]
  congr 1
  have hpow : cb.patternCount = 2 * 2 ^ (L₁ - 1) := by
    rw [cb.patternCount_eq]
    conv_lhs => rw [← Nat.sub_add_cancel hl, pow_add, pow_one, mul_comm]
  rw [hpow, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  push_cast
  ring

/-- Bayes disintegration identity relating `subblockJointMeasure` on `{dataBit d v = b} ×ˢ A` to
the conditional law `dataBitCondMeasure`. -/
theorem subblockJointMeasure_dataBit_event {K L₁ L₂ : ℕ} (cb : SubblockCodebook K L₁ L₂)
    (N₀ : ℝ) (C : Matrix (Fin K) (Fin K) ℂ) (v : Fin L₂) (b : ZMod 2) (hv : 0 < L₂)
    {A : Set (Fin K → ℂ)} (hA : MeasurableSet A) :
    subblockJointMeasure cb N₀ C
        ({p : Fin cb.patternCount × Fin cb.dataCount | cb.dataBit p.2 v = b} ×ˢ A) =
      ENNReal.ofReal (2⁻¹ : ℝ) * dataBitCondMeasure cb N₀ C v b A := by
  let S : Set (Fin cb.patternCount × Fin cb.dataCount) := {p | cb.dataBit p.2 v = b}
  have hS : MeasurableSet S := .of_discrete
  rw [subblockJointMeasure, MeasureTheory.Measure.sum_apply _ (hS.prod hA), tsum_fintype,
    Fintype.sum_prod_type]
  have hterm : ∀ u : Fin cb.patternCount, ∀ d : Fin cb.dataCount,
      (ENNReal.ofReal ((cb.patternCount * cb.dataCount : ℝ)⁻¹) •
        (MeasureTheory.Measure.dirac (u, d)).prod
          (TauCeti.Probability.properComplexGaussianMeasure
            (C.mulVec (cb.subblockVector u d)) ((N₀ : ℂ) • 1)))
        (S ×ˢ A) =
      if cb.dataBit d v = b then
        ENNReal.ofReal ((cb.patternCount * cb.dataCount : ℝ)⁻¹) *
          TauCeti.Probability.properComplexGaussianMeasure
            (C.mulVec (cb.subblockVector u d)) ((N₀ : ℂ) • 1) A
      else 0 := fun u d ↦ by
    rw [smul_apply, smul_eq_mul, MeasureTheory.Measure.prod_prod,
      MeasureTheory.Measure.dirac_apply' _ hS]
    by_cases hd : cb.dataBit d v = b
    · have hmem : (u, d) ∈ S := hd
      simp [hd, Set.indicator_of_mem hmem]
    · have hnmem : (u, d) ∉ S := hd
      simp [hd, Set.indicator_of_notMem hnmem]
  simp_rw [hterm]
  have hsum_filter :
      (∑ u : Fin cb.patternCount, ∑ d : Fin cb.dataCount,
        if cb.dataBit d v = b then
          ENNReal.ofReal ((cb.patternCount * cb.dataCount : ℝ)⁻¹) *
            TauCeti.Probability.properComplexGaussianMeasure
              (C.mulVec (cb.subblockVector u d)) ((N₀ : ℂ) • 1) A
        else 0) =
      ENNReal.ofReal ((cb.patternCount * cb.dataCount : ℝ)⁻¹) *
        ∑ u : Fin cb.patternCount, ∑ d ∈ cb.dataSymbolClass v b,
          TauCeti.Probability.properComplexGaussianMeasure
            (C.mulVec (cb.subblockVector u d)) ((N₀ : ℂ) • 1) A := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [SubblockCodebook.dataSymbolClass_def, ← Finset.sum_filter, Finset.mul_sum]
  rw [hsum_filter, dataBitCondMeasure, smul_apply, smul_eq_mul, measure_finset_sum_apply]
  simp_rw [measure_finset_sum_apply]
  rw [← mul_assoc]
  congr 1
  have hpow : cb.dataCount = 2 * 2 ^ (L₂ - 1) := by
    rw [cb.dataCount_eq]
    conv_lhs => rw [← Nat.sub_add_cancel hv, pow_add, pow_one, mul_comm]
  rw [hpow, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  push_cast
  ring

/-- Marginal likelihood density `∑_{(u, d)} subblockLikelihood N₀ C R (S(u, d))` (up to the
uniform prior factor `(U * D)⁻¹`). -/
noncomputable def subblockMarginalDensity {K L₁ L₂ : ℕ} (cb : SubblockCodebook K L₁ L₂)
    (N₀ : ℝ) (C : Matrix (Fin K) (Fin K) ℂ) (R : Fin K → ℂ) : ℝ :=
  ∑ u : Fin cb.patternCount, ∑ d : Fin cb.dataCount,
    subblockLikelihood N₀ C R (cb.subblockVector u d)

/-- Strict positivity of `subblockMarginalDensity` whenever `0 < N₀`. -/
theorem subblockMarginalDensity_pos {K L₁ L₂ : ℕ} (cb : SubblockCodebook K L₁ L₂)
    {N₀ : ℝ} (hN₀ : 0 < N₀) (C : Matrix (Fin K) (Fin K) ℂ) (R : Fin K → ℂ) :
    0 < subblockMarginalDensity cb N₀ C R := by
  let u₀ : Fin cb.patternCount := ⟨0, cb.patternCount_pos⟩
  let d₀ : Fin cb.dataCount := ⟨0, cb.dataCount_pos⟩
  exact Finset.sum_pos' (fun u _ ↦ Finset.sum_nonneg fun d _ ↦
    (subblockLikelihood_pos hN₀ C R _).le) ⟨u₀, Finset.mem_univ _,
      Finset.sum_pos' (fun d _ ↦ (subblockLikelihood_pos hN₀ C R _).le)
        ⟨d₀, Finset.mem_univ _, subblockLikelihood_pos hN₀ C R _⟩⟩

/-- Bayes conditional posterior probability `Pr(C₁^g(l) = b | R^g)` for the `l`-th index bit
under uniform prior on `(u, d)`. -/
noncomputable def indexBitPosterior {K L₁ L₂ : ℕ} (cb : SubblockCodebook K L₁ L₂)
    (N₀ : ℝ) (C : Matrix (Fin K) (Fin K) ℂ) (R : Fin K → ℂ) (l : Fin L₁) (b : ZMod 2) : ℝ :=
  (∑ u ∈ cb.indexPatternClass l b, ∑ d : Fin cb.dataCount,
      subblockLikelihood N₀ C R (cb.subblockVector u d)) /
    subblockMarginalDensity cb N₀ C R

/-- Bayes conditional posterior probability `Pr(C₂^g(v) = b | R^g)` for the `v`-th data bit
under uniform prior on `(u, d)`. -/
noncomputable def dataBitPosterior {K L₁ L₂ : ℕ} (cb : SubblockCodebook K L₁ L₂)
    (N₀ : ℝ) (C : Matrix (Fin K) (Fin K) ℂ) (R : Fin K → ℂ) (v : Fin L₂) (b : ZMod 2) : ℝ :=
  (∑ u : Fin cb.patternCount, ∑ d ∈ cb.dataSymbolClass v b,
      subblockLikelihood N₀ C R (cb.subblockVector u d)) /
    subblockMarginalDensity cb N₀ C R

theorem indexBitPosterior_nonneg {K L₁ L₂ : ℕ} (cb : SubblockCodebook K L₁ L₂)
    {N₀ : ℝ} (hN₀ : 0 ≤ N₀) (C : Matrix (Fin K) (Fin K) ℂ) (R : Fin K → ℂ)
    (l : Fin L₁) (b : ZMod 2) :
    0 ≤ indexBitPosterior cb N₀ C R l b :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    subblockLikelihood_nonneg hN₀ C R _) (Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ subblockLikelihood_nonneg hN₀ C R _)

theorem dataBitPosterior_nonneg {K L₁ L₂ : ℕ} (cb : SubblockCodebook K L₁ L₂)
    {N₀ : ℝ} (hN₀ : 0 ≤ N₀) (C : Matrix (Fin K) (Fin K) ℂ) (R : Fin K → ℂ)
    (v : Fin L₂) (b : ZMod 2) :
    0 ≤ dataBitPosterior cb N₀ C R v b :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    subblockLikelihood_nonneg hN₀ C R _) (Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ subblockLikelihood_nonneg hN₀ C R _)

/-- Bayes posterior probabilities for index bit `0` and `1` sum to `1`. -/
theorem indexBitPosterior_add_eq_one {K L₁ L₂ : ℕ} (cb : SubblockCodebook K L₁ L₂)
    {N₀ : ℝ} (hN₀ : 0 < N₀) (C : Matrix (Fin K) (Fin K) ℂ) (R : Fin K → ℂ) (l : Fin L₁) :
    indexBitPosterior cb N₀ C R l 0 + indexBitPosterior cb N₀ C R l 1 = 1 := by
  have hm_pos : 0 < subblockMarginalDensity cb N₀ C R := subblockMarginalDensity_pos cb hN₀ C R
  rw [indexBitPosterior, indexBitPosterior, ← add_div]
  have hpart : (∑ u ∈ cb.indexPatternClass l 0, ∑ d : Fin cb.dataCount,
        subblockLikelihood N₀ C R (cb.subblockVector u d)) +
      (∑ u ∈ cb.indexPatternClass l 1, ∑ d : Fin cb.dataCount,
        subblockLikelihood N₀ C R (cb.subblockVector u d)) =
      subblockMarginalDensity cb N₀ C R := by
    have hcompl : cb.indexPatternClass l 1 = (cb.indexPatternClass l 0)ᶜ := by
      ext u; simp only [SubblockCodebook.mem_indexPatternClass, Finset.mem_compl]
      exact zmod_two_eq_one_iff_ne_zero (cb.indexBit u l)
    rw [hcompl, Finset.sum_add_sum_compl]; rfl
  rw [hpart, div_self hm_pos.ne']

/-- Bayes posterior probabilities for data bit `0` and `1` sum to `1`. -/
theorem dataBitPosterior_add_eq_one {K L₁ L₂ : ℕ} (cb : SubblockCodebook K L₁ L₂)
    {N₀ : ℝ} (hN₀ : 0 < N₀) (C : Matrix (Fin K) (Fin K) ℂ) (R : Fin K → ℂ) (v : Fin L₂) :
    dataBitPosterior cb N₀ C R v 0 + dataBitPosterior cb N₀ C R v 1 = 1 := by
  have hm_pos : 0 < subblockMarginalDensity cb N₀ C R := subblockMarginalDensity_pos cb hN₀ C R
  rw [dataBitPosterior, dataBitPosterior, ← add_div]
  have hpart : (∑ u : Fin cb.patternCount, ∑ d ∈ cb.dataSymbolClass v 0,
        subblockLikelihood N₀ C R (cb.subblockVector u d)) +
      (∑ u : Fin cb.patternCount, ∑ d ∈ cb.dataSymbolClass v 1,
        subblockLikelihood N₀ C R (cb.subblockVector u d)) =
      subblockMarginalDensity cb N₀ C R := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    have hcompl : cb.dataSymbolClass v 1 = (cb.dataSymbolClass v 0)ᶜ := by
      ext d; simp only [SubblockCodebook.mem_dataSymbolClass, Finset.mem_compl]
      exact zmod_two_eq_one_iff_ne_zero (cb.dataBit d v)
    rw [hcompl, Finset.sum_add_sum_compl]
  rw [hpart, div_self hm_pos.ne']

/-- Exact Bayes log-likelihood ratio `λ(C₁^g(l) | R^g)` for the `l`-th coded index bit under
uniform prior probabilities on patterns and data symbols. -/
noncomputable def indexBitLLR {K L₁ L₂ : ℕ} (cb : SubblockCodebook K L₁ L₂)
    (N₀ : ℝ) (C : Matrix (Fin K) (Fin K) ℂ) (R : Fin K → ℂ) (l : Fin L₁) : ℝ :=
  Real.log
    ((∑ u ∈ cb.indexPatternClass l 0, ∑ d : Fin cb.dataCount,
        subblockLikelihood N₀ C R (cb.subblockVector u d)) /
      (∑ u ∈ cb.indexPatternClass l 1, ∑ d : Fin cb.dataCount,
        subblockLikelihood N₀ C R (cb.subblockVector u d)))

/-- Exact Bayes log-likelihood ratio `λ(C₂^g(v) | R^g)` for the `v`-th coded data bit under
uniform prior probabilities on patterns and data symbols. -/
noncomputable def dataBitLLR {K L₁ L₂ : ℕ} (cb : SubblockCodebook K L₁ L₂)
    (N₀ : ℝ) (C : Matrix (Fin K) (Fin K) ℂ) (R : Fin K → ℂ) (v : Fin L₂) : ℝ :=
  Real.log
    ((∑ u : Fin cb.patternCount, ∑ d ∈ cb.dataSymbolClass v 0,
        subblockLikelihood N₀ C R (cb.subblockVector u d)) /
      (∑ u : Fin cb.patternCount, ∑ d ∈ cb.dataSymbolClass v 1,
        subblockLikelihood N₀ C R (cb.subblockVector u d)))

theorem indexBitLLR_def {K L₁ L₂ : ℕ} (cb : SubblockCodebook K L₁ L₂)
    (N₀ : ℝ) (C : Matrix (Fin K) (Fin K) ℂ) (R : Fin K → ℂ) (l : Fin L₁) :
    indexBitLLR cb N₀ C R l =
      Real.log
        ((∑ u ∈ cb.indexPatternClass l 0, ∑ d : Fin cb.dataCount,
            subblockLikelihood N₀ C R (cb.subblockVector u d)) /
          (∑ u ∈ cb.indexPatternClass l 1, ∑ d : Fin cb.dataCount,
            subblockLikelihood N₀ C R (cb.subblockVector u d))) := by rfl

theorem dataBitLLR_def {K L₁ L₂ : ℕ} (cb : SubblockCodebook K L₁ L₂)
    (N₀ : ℝ) (C : Matrix (Fin K) (Fin K) ℂ) (R : Fin K → ℂ) (v : Fin L₂) :
    dataBitLLR cb N₀ C R v =
      Real.log
        ((∑ u : Fin cb.patternCount, ∑ d ∈ cb.dataSymbolClass v 0,
            subblockLikelihood N₀ C R (cb.subblockVector u d)) /
          (∑ u : Fin cb.patternCount, ∑ d ∈ cb.dataSymbolClass v 1,
            subblockLikelihood N₀ C R (cb.subblockVector u d))) := by rfl

private theorem rnDeriv_withDensity_ratio {K : ℕ} {f₀ f₁ : (Fin K → ℂ) → ℝ}
    (hf₀_meas : Measurable f₀) (hf₁_meas : Measurable f₁)
    (hf₀_pos : ∀ R, 0 < f₀ R) (hf₁_pos : ∀ R, 0 < f₁ R) :
    (MeasureTheory.volume.withDensity (fun R ↦ ENNReal.ofReal (f₀ R))).rnDeriv
        (MeasureTheory.volume.withDensity (fun R ↦ ENNReal.ofReal (f₁ R))) =ᵐ[MeasureTheory.volume]
      fun R ↦ ENNReal.ofReal (f₀ R / f₁ R) := by
  have h1 := MeasureTheory.Measure.rnDeriv_withDensity_left (μ := MeasureTheory.volume)
    (ν := MeasureTheory.volume.withDensity fun R ↦ ENNReal.ofReal (f₁ R))
    (hf₀_meas.ennreal_ofReal.aemeasurable)
    (MeasureTheory.ae_of_all _ fun _ ↦ ENNReal.ofReal_ne_top)
  have h2 := MeasureTheory.Measure.rnDeriv_withDensity_right (MeasureTheory.volume)
    (MeasureTheory.volume) (hf₁_meas.ennreal_ofReal.aemeasurable)
    (MeasureTheory.ae_of_all _ fun R ↦ (ENNReal.ofReal_pos.mpr (hf₁_pos R)).ne')
    (MeasureTheory.ae_of_all _ fun _ ↦ ENNReal.ofReal_ne_top)
  have hself : (MeasureTheory.volume : MeasureTheory.Measure (Fin K → ℂ)).rnDeriv
      MeasureTheory.volume =ᵐ[MeasureTheory.volume] 1 :=
    MeasureTheory.Measure.rnDeriv_self MeasureTheory.volume
  have hac_wd : MeasureTheory.volume ≪
      (MeasureTheory.volume.withDensity (fun R ↦ ENNReal.ofReal (f₁ R))) :=
    MeasureTheory.withDensity_absolutelyContinuous' hf₁_meas.ennreal_ofReal.aemeasurable
      (MeasureTheory.ae_of_all _ fun R ↦ (ENNReal.ofReal_pos.mpr (hf₁_pos R)).ne')
  have h1_vol := hac_wd.ae_le h1
  filter_upwards [h1_vol, h2, hself] with R hR1 hR2 hRs
  rw [hR1, hR2, hRs, Pi.one_apply, mul_one, ← ENNReal.ofReal_inv_of_pos (hf₁_pos R),
    ← ENNReal.ofReal_mul (hf₀_pos R).le, div_eq_mul_inv]

/-- Measure-theoretic LLR equivalence: Mathlib's `MeasureTheory.llr` between the conditional
observation laws `indexBitCondMeasure ... l 0` and `indexBitCondMeasure ... l 1` equals
`indexBitLLR cb N₀ C R l` Lebesgue-almost everywhere on `Fin K → ℂ`. -/
theorem llr_indexBitCondMeasure_ae_eq {K L₁ L₂ : ℕ} (cb : SubblockCodebook K L₁ L₂)
    {N₀ : ℝ} (hN₀ : 0 < N₀) (C : Matrix (Fin K) (Fin K) ℂ) (l : Fin L₁) :
    MeasureTheory.llr (indexBitCondMeasure cb N₀ C l 0) (indexBitCondMeasure cb N₀ C l 1)
      =ᵐ[MeasureTheory.volume] fun R ↦ indexBitLLR cb N₀ C R l := by
  let c : ℝ := (2 ^ (L₁ - 1) * cb.dataCount : ℝ)⁻¹
  have hc_pos : 0 < c := by
    have : (0 : ℝ) < (cb.dataCount : ℝ) := Nat.cast_pos.mpr cb.dataCount_pos
    dsimp [c]; positivity
  let f (b : ZMod 2) (R : Fin K → ℂ) : ℝ :=
    c * ∑ u ∈ cb.indexPatternClass l b, ∑ d : Fin cb.dataCount,
      subblockLikelihood N₀ C R (cb.subblockVector u d)
  have hf_meas : ∀ b, Measurable (f b) := fun b ↦
    (Finset.measurable_sum _ fun u _ ↦
      Finset.measurable_sum Finset.univ fun d _ ↦
        (continuous_subblockLikelihood N₀ C (cb.subblockVector u d)).measurable).const_mul c
  have hf_pos : ∀ b R, 0 < f b R := fun b R ↦ by
    obtain ⟨u₀, hu₀⟩ := cb.indexPatternClass_nonempty l b
    let d₀ : Fin cb.dataCount := ⟨0, cb.dataCount_pos⟩
    refine mul_pos hc_pos (Finset.sum_pos' (fun u _ ↦ Finset.sum_nonneg fun d _ ↦
      subblockLikelihood_nonneg hN₀.le C R _) ⟨u₀, hu₀, Finset.sum_pos' (fun d _ ↦
        subblockLikelihood_nonneg hN₀.le C R _) ⟨d₀, Finset.mem_univ _,
          subblockLikelihood_pos hN₀ C R _⟩⟩)
  have hrn : (indexBitCondMeasure cb N₀ C l 0).rnDeriv (indexBitCondMeasure cb N₀ C l 1)
      =ᵐ[MeasureTheory.volume] fun R ↦ ENNReal.ofReal (f 0 R / f 1 R) := by
    rw [indexBitCondMeasure_eq_withDensity cb hN₀ C l 0,
      indexBitCondMeasure_eq_withDensity cb hN₀ C l 1]
    exact rnDeriv_withDensity_ratio (hf_meas 0) (hf_meas 1) (hf_pos 0) (hf_pos 1)
  filter_upwards [hrn] with R hR
  rw [MeasureTheory.llr, hR, ENNReal.toReal_ofReal (div_pos (hf_pos 0 R) (hf_pos 1 R)).le]
  dsimp [f]
  rw [mul_div_mul_left _ _ hc_pos.ne', indexBitLLR_def]

/-- Measure-theoretic LLR equivalence: Mathlib's `MeasureTheory.llr` between the conditional
observation laws `dataBitCondMeasure ... v 0` and `dataBitCondMeasure ... v 1` equals
`dataBitLLR cb N₀ C R v` Lebesgue-almost everywhere on `Fin K → ℂ`. -/
theorem llr_dataBitCondMeasure_ae_eq {K L₁ L₂ : ℕ} (cb : SubblockCodebook K L₁ L₂)
    {N₀ : ℝ} (hN₀ : 0 < N₀) (C : Matrix (Fin K) (Fin K) ℂ) (v : Fin L₂) :
    MeasureTheory.llr (dataBitCondMeasure cb N₀ C v 0) (dataBitCondMeasure cb N₀ C v 1)
      =ᵐ[MeasureTheory.volume] fun R ↦ dataBitLLR cb N₀ C R v := by
  let c : ℝ := (cb.patternCount * 2 ^ (L₂ - 1) : ℝ)⁻¹
  have hc_pos : 0 < c := by
    have : (0 : ℝ) < (cb.patternCount : ℝ) := Nat.cast_pos.mpr cb.patternCount_pos
    dsimp [c]; positivity
  let f (b : ZMod 2) (R : Fin K → ℂ) : ℝ :=
    c * ∑ u : Fin cb.patternCount, ∑ d ∈ cb.dataSymbolClass v b,
      subblockLikelihood N₀ C R (cb.subblockVector u d)
  have hf_meas : ∀ b, Measurable (f b) := fun b ↦
    (Finset.measurable_sum Finset.univ fun u _ ↦
      Finset.measurable_sum _ fun d _ ↦
        (continuous_subblockLikelihood N₀ C (cb.subblockVector u d)).measurable).const_mul c
  have hf_pos : ∀ b R, 0 < f b R := fun b R ↦ by
    let u₀ : Fin cb.patternCount := ⟨0, cb.patternCount_pos⟩
    obtain ⟨d₀, hd₀⟩ := cb.dataSymbolClass_nonempty v b
    refine mul_pos hc_pos (Finset.sum_pos' (fun u _ ↦ Finset.sum_nonneg fun d _ ↦
      subblockLikelihood_nonneg hN₀.le C R _) ⟨u₀, Finset.mem_univ _, Finset.sum_pos' (fun d _ ↦
        subblockLikelihood_nonneg hN₀.le C R _) ⟨d₀, hd₀, subblockLikelihood_pos hN₀ C R _⟩⟩)
  have hrn : (dataBitCondMeasure cb N₀ C v 0).rnDeriv (dataBitCondMeasure cb N₀ C v 1)
      =ᵐ[MeasureTheory.volume] fun R ↦ ENNReal.ofReal (f 0 R / f 1 R) := by
    rw [dataBitCondMeasure_eq_withDensity cb hN₀ C v 0,
      dataBitCondMeasure_eq_withDensity cb hN₀ C v 1]
    exact rnDeriv_withDensity_ratio (hf_meas 0) (hf_meas 1) (hf_pos 0) (hf_pos 1)
  filter_upwards [hrn] with R hR
  rw [MeasureTheory.llr, hR, ENNReal.toReal_ofReal (div_pos (hf_pos 0 R) (hf_pos 1 R)).le]
  dsimp [f]
  rw [mul_div_mul_left _ _ hc_pos.ne', dataBitLLR_def]

/-- Exact Bayes posterior-ratio representation of `indexBitLLR`:
`log (Pr(C₁^g(l) = 0 | R^g) / Pr(C₁^g(l) = 1 | R^g)) = indexBitLLR cb N₀ C R l`. -/
theorem indexBitLLR_eq_log_posterior_ratio {K L₁ L₂ : ℕ} (cb : SubblockCodebook K L₁ L₂)
    {N₀ : ℝ} (hN₀ : 0 < N₀) (C : Matrix (Fin K) (Fin K) ℂ) (R : Fin K → ℂ) (l : Fin L₁) :
    Real.log (indexBitPosterior cb N₀ C R l 0 / indexBitPosterior cb N₀ C R l 1) =
      indexBitLLR cb N₀ C R l := by
  have hm_ne : subblockMarginalDensity cb N₀ C R ≠ 0 :=
    (subblockMarginalDensity_pos cb hN₀ C R).ne'
  rw [indexBitPosterior, indexBitPosterior, div_div_div_cancel_right₀ hm_ne, indexBitLLR_def]

/-- Exact Bayes posterior-ratio representation of `dataBitLLR`:
`log (Pr(C₂^g(v) = 0 | R^g) / Pr(C₂^g(v) = 1 | R^g)) = dataBitLLR cb N₀ C R v`. -/
theorem dataBitLLR_eq_log_posterior_ratio {K L₁ L₂ : ℕ} (cb : SubblockCodebook K L₁ L₂)
    {N₀ : ℝ} (hN₀ : 0 < N₀) (C : Matrix (Fin K) (Fin K) ℂ) (R : Fin K → ℂ) (v : Fin L₂) :
    Real.log (dataBitPosterior cb N₀ C R v 0 / dataBitPosterior cb N₀ C R v 1) =
      dataBitLLR cb N₀ C R v := by
  have hm_ne : subblockMarginalDensity cb N₀ C R ≠ 0 :=
    (subblockMarginalDensity_pos cb hN₀ C R).ne'
  rw [dataBitPosterior, dataBitPosterior, div_div_div_cancel_right₀ hm_ne, dataBitLLR_def]

/-- Exact simplified index-bit LLR formula: the Gaussian normalization constant cancels identically
from numerator and denominator. -/
theorem indexBitLLR_eq_log_exp_neg {K L₁ L₂ : ℕ} (cb : SubblockCodebook K L₁ L₂)
    {N₀ : ℝ} (hN₀ : 0 < N₀) (C : Matrix (Fin K) (Fin K) ℂ) (R : Fin K → ℂ) (l : Fin L₁) :
    indexBitLLR cb N₀ C R l =
      Real.log
        ((∑ u ∈ cb.indexPatternClass l 0, ∑ d : Fin cb.dataCount,
            Real.exp (-subblockMetric N₀ C R (cb.subblockVector u d))) /
          (∑ u ∈ cb.indexPatternClass l 1, ∑ d : Fin cb.dataCount,
            Real.exp (-subblockMetric N₀ C R (cb.subblockVector u d)))) := by
  have hc : (Real.pi * N₀)⁻¹ ^ K ≠ 0 :=
    pow_ne_zero K (inv_ne_zero (mul_pos Real.pi_pos hN₀).ne')
  rw [indexBitLLR_def]
  simp only [subblockLikelihood_def, ← Finset.mul_sum]
  rw [mul_div_mul_left _ _ hc]

/-- Exact simplified data-bit LLR formula: the Gaussian normalization constant cancels identically
from numerator and denominator. -/
theorem dataBitLLR_eq_log_exp_neg {K L₁ L₂ : ℕ} (cb : SubblockCodebook K L₁ L₂)
    {N₀ : ℝ} (hN₀ : 0 < N₀) (C : Matrix (Fin K) (Fin K) ℂ) (R : Fin K → ℂ) (v : Fin L₂) :
    dataBitLLR cb N₀ C R v =
      Real.log
        ((∑ u : Fin cb.patternCount, ∑ d ∈ cb.dataSymbolClass v 0,
            Real.exp (-subblockMetric N₀ C R (cb.subblockVector u d))) /
          (∑ u : Fin cb.patternCount, ∑ d ∈ cb.dataSymbolClass v 1,
            Real.exp (-subblockMetric N₀ C R (cb.subblockVector u d)))) := by
  have hc : (Real.pi * N₀)⁻¹ ^ K ≠ 0 :=
    pow_ne_zero K (inv_ne_zero (mul_pos Real.pi_pos hN₀).ne')
  rw [dataBitLLR_def]
  simp only [subblockLikelihood_def, ← Finset.mul_sum]
  rw [mul_div_mul_left _ _ hc]

/-- Using the 1D likelihood normalization yields the exact same index-bit LLR values because the
constant cancels in ratios. -/
theorem indexBitLLR_paperOneDimLikelihood_eq {K L₁ L₂ : ℕ} (cb : SubblockCodebook K L₁ L₂)
    {N₀ : ℝ} (hN₀ : 0 < N₀) (C : Matrix (Fin K) (Fin K) ℂ) (R : Fin K → ℂ) (l : Fin L₁) :
    Real.log
      ((∑ u ∈ cb.indexPatternClass l 0, ∑ d : Fin cb.dataCount,
          paperOneDimLikelihood N₀ C R (cb.subblockVector u d)) /
        (∑ u ∈ cb.indexPatternClass l 1, ∑ d : Fin cb.dataCount,
          paperOneDimLikelihood N₀ C R (cb.subblockVector u d))) =
      indexBitLLR cb N₀ C R l := by
  have hc : (Real.pi * N₀)⁻¹ ≠ 0 := inv_ne_zero (mul_pos Real.pi_pos hN₀).ne'
  rw [indexBitLLR_eq_log_exp_neg cb hN₀]
  simp only [paperOneDimLikelihood_def, ← Finset.mul_sum]
  rw [mul_div_mul_left _ _ hc]

/-- Using the 1D likelihood normalization yields the exact same data-bit LLR values because the
constant cancels in ratios. -/
theorem dataBitLLR_paperOneDimLikelihood_eq {K L₁ L₂ : ℕ} (cb : SubblockCodebook K L₁ L₂)
    {N₀ : ℝ} (hN₀ : 0 < N₀) (C : Matrix (Fin K) (Fin K) ℂ) (R : Fin K → ℂ) (v : Fin L₂) :
    Real.log
      ((∑ u : Fin cb.patternCount, ∑ d ∈ cb.dataSymbolClass v 0,
          paperOneDimLikelihood N₀ C R (cb.subblockVector u d)) /
        (∑ u : Fin cb.patternCount, ∑ d ∈ cb.dataSymbolClass v 1,
          paperOneDimLikelihood N₀ C R (cb.subblockVector u d))) =
      dataBitLLR cb N₀ C R v := by
  have hc : (Real.pi * N₀)⁻¹ ≠ 0 := inv_ne_zero (mul_pos Real.pi_pos hN₀).ne'
  rw [dataBitLLR_eq_log_exp_neg cb hN₀]
  simp only [paperOneDimLikelihood_def, ← Finset.mul_sum]
  rw [mul_div_mul_left _ _ hc]

private theorem log_sum_exp_bounds {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (f : ι → ℝ) :
    s.sup' hs (fun i ↦ -f i) ≤ Real.log (∑ i ∈ s, Real.exp (-f i)) ∧
      Real.log (∑ i ∈ s, Real.exp (-f i)) ≤
        s.sup' hs (fun i ↦ -f i) + Real.log (s.card : ℝ) := by
  obtain ⟨i₀, hi₀, hmax⟩ := Finset.exists_mem_eq_sup' hs (fun i ↦ -f i)
  have hsum_pos : 0 < ∑ i ∈ s, Real.exp (-f i) :=
    Finset.sum_pos (fun i _ ↦ Real.exp_pos (-f i)) hs
  have hlo_exp : Real.exp (s.sup' hs (fun i ↦ -f i)) ≤ ∑ i ∈ s, Real.exp (-f i) := by
    rw [hmax]
    exact Finset.single_le_sum (fun i _ ↦ (Real.exp_pos (-f i)).le) hi₀
  have hhi_exp : (∑ i ∈ s, Real.exp (-f i)) ≤
      (s.card : ℝ) * Real.exp (s.sup' hs (fun i ↦ -f i)) := by
    calc (∑ i ∈ s, Real.exp (-f i))
      _ ≤ ∑ _i ∈ s, Real.exp (s.sup' hs (fun i ↦ -f i)) :=
          Finset.sum_le_sum fun i hi ↦ Real.exp_le_exp.mpr (Finset.le_sup' (fun j ↦ -f j) hi)
      _ = (s.card : ℝ) * Real.exp (s.sup' hs (fun i ↦ -f i)) := by
          simp [Finset.sum_const, nsmul_eq_mul]
  constructor
  · rw [← Real.log_exp (s.sup' hs (fun i ↦ -f i))]
    exact Real.log_le_log (Real.exp_pos _) hlo_exp
  · have hlog_le : Real.log (∑ i ∈ s, Real.exp (-f i)) ≤
        Real.log ((s.card : ℝ) * Real.exp (s.sup' hs (fun i ↦ -f i))) :=
      Real.log_le_log hsum_pos hhi_exp
    have hcard_pos : (0 : ℝ) < s.card := Nat.cast_pos.mpr hs.card_pos
    rw [Real.log_mul hcard_pos.ne' (Real.exp_pos _).ne', Real.log_exp, add_comm] at hlog_le
    exact hlog_le

/-- Max-log bounds on `indexBitLLR`: whenever both index-bit classes `b = 0` and `b = 1` are
nonempty, the exact LLR equals the difference of minimum quadratic metrics
`min_{u ∈ I_{l,1}, d} Ψ(u,d) - min_{u ∈ I_{l,0}, d} Ψ(u,d)` up to an additive logarithmic bias
bounded by `log (#I_{l,0} * dataCount)` and `log (#I_{l,1} * dataCount)`. -/
theorem indexBitLLR_maxLog_bounds {K L₁ L₂ : ℕ} (cb : SubblockCodebook K L₁ L₂)
    {N₀ : ℝ} (hN₀ : 0 < N₀) (C : Matrix (Fin K) (Fin K) ℂ) (R : Fin K → ℂ) (l : Fin L₁)
    (h0 : (cb.indexPatternClass l 0).Nonempty) (h1 : (cb.indexPatternClass l 1).Nonempty) :
    let s0 := cb.indexPatternClass l 0 ×ˢ (Finset.univ : Finset (Fin cb.dataCount))
    let s1 := cb.indexPatternClass l 1 ×ˢ (Finset.univ : Finset (Fin cb.dataCount))
    let d₀ : Fin cb.dataCount := ⟨0, cb.dataCount_pos⟩
    let hs0 : s0.Nonempty := h0.product ⟨d₀, Finset.mem_univ d₀⟩
    let hs1 : s1.Nonempty := h1.product ⟨d₀, Finset.mem_univ d₀⟩
    let m0 := s0.sup' hs0 (fun p ↦ -subblockMetric N₀ C R (cb.subblockVector p.1 p.2))
    let m1 := s1.sup' hs1 (fun p ↦ -subblockMetric N₀ C R (cb.subblockVector p.1 p.2))
    (m0 - m1) - Real.log (s1.card : ℝ) ≤ indexBitLLR cb N₀ C R l ∧
      indexBitLLR cb N₀ C R l ≤ (m0 - m1) + Real.log (s0.card : ℝ) := by
  intro s0 s1 d₀ hs0 hs1 m0 m1
  have hsum0_eq : (∑ u ∈ cb.indexPatternClass l 0, ∑ d : Fin cb.dataCount,
        Real.exp (-subblockMetric N₀ C R (cb.subblockVector u d))) =
      ∑ p ∈ s0, Real.exp (-subblockMetric N₀ C R (cb.subblockVector p.1 p.2)) := by
    rw [Finset.sum_product]
  have hsum1_eq : (∑ u ∈ cb.indexPatternClass l 1, ∑ d : Fin cb.dataCount,
        Real.exp (-subblockMetric N₀ C R (cb.subblockVector u d))) =
      ∑ p ∈ s1, Real.exp (-subblockMetric N₀ C R (cb.subblockVector p.1 p.2)) := by
    rw [Finset.sum_product]
  have hpos0 : 0 < ∑ p ∈ s0, Real.exp (-subblockMetric N₀ C R (cb.subblockVector p.1 p.2)) :=
    Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) hs0
  have hpos1 : 0 < ∑ p ∈ s1, Real.exp (-subblockMetric N₀ C R (cb.subblockVector p.1 p.2)) :=
    Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) hs1
  rw [indexBitLLR_eq_log_exp_neg cb hN₀, hsum0_eq, hsum1_eq,
    Real.log_div hpos0.ne' hpos1.ne']
  have hb0 := log_sum_exp_bounds s0 hs0 (fun p ↦ subblockMetric N₀ C R (cb.subblockVector p.1 p.2))
  have hb1 := log_sum_exp_bounds s1 hs1 (fun p ↦ subblockMetric N₀ C R (cb.subblockVector p.1 p.2))
  constructor <;> linarith

/-- Max-log bounds on `dataBitLLR`: whenever both data-bit classes `b = 0` and `b = 1` are
nonempty, the exact LLR lies within `± log (#class * patternCount)` of the difference of negated
minimum metrics. -/
theorem dataBitLLR_maxLog_bounds {K L₁ L₂ : ℕ} (cb : SubblockCodebook K L₁ L₂)
    {N₀ : ℝ} (hN₀ : 0 < N₀) (C : Matrix (Fin K) (Fin K) ℂ) (R : Fin K → ℂ) (v : Fin L₂)
    (h0 : (cb.dataSymbolClass v 0).Nonempty) (h1 : (cb.dataSymbolClass v 1).Nonempty) :
    let s0 := (Finset.univ : Finset (Fin cb.patternCount)) ×ˢ cb.dataSymbolClass v 0
    let s1 := (Finset.univ : Finset (Fin cb.patternCount)) ×ˢ cb.dataSymbolClass v 1
    let u₀ : Fin cb.patternCount := ⟨0, cb.patternCount_pos⟩
    let hs0 : s0.Nonempty := Finset.Nonempty.product ⟨u₀, Finset.mem_univ u₀⟩ h0
    let hs1 : s1.Nonempty := Finset.Nonempty.product ⟨u₀, Finset.mem_univ u₀⟩ h1
    let m0 := s0.sup' hs0 (fun p ↦ -subblockMetric N₀ C R (cb.subblockVector p.1 p.2))
    let m1 := s1.sup' hs1 (fun p ↦ -subblockMetric N₀ C R (cb.subblockVector p.1 p.2))
    (m0 - m1) - Real.log (s1.card : ℝ) ≤ dataBitLLR cb N₀ C R v ∧
      dataBitLLR cb N₀ C R v ≤ (m0 - m1) + Real.log (s0.card : ℝ) := by
  intro s0 s1 u₀ hs0 hs1 m0 m1
  have hsum0_eq : (∑ u : Fin cb.patternCount, ∑ d ∈ cb.dataSymbolClass v 0,
        Real.exp (-subblockMetric N₀ C R (cb.subblockVector u d))) =
      ∑ p ∈ s0, Real.exp (-subblockMetric N₀ C R (cb.subblockVector p.1 p.2)) := by
    rw [Finset.sum_product]
  have hsum1_eq : (∑ u : Fin cb.patternCount, ∑ d ∈ cb.dataSymbolClass v 1,
        Real.exp (-subblockMetric N₀ C R (cb.subblockVector u d))) =
      ∑ p ∈ s1, Real.exp (-subblockMetric N₀ C R (cb.subblockVector p.1 p.2)) := by
    rw [Finset.sum_product]
  have hpos0 : 0 < ∑ p ∈ s0, Real.exp (-subblockMetric N₀ C R (cb.subblockVector p.1 p.2)) :=
    Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) hs0
  have hpos1 : 0 < ∑ p ∈ s1, Real.exp (-subblockMetric N₀ C R (cb.subblockVector p.1 p.2)) :=
    Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) hs1
  rw [dataBitLLR_eq_log_exp_neg cb hN₀, hsum0_eq, hsum1_eq,
    Real.log_div hpos0.ne' hpos1.ne']
  have hb0 := log_sum_exp_bounds s0 hs0 (fun p ↦ subblockMetric N₀ C R (cb.subblockVector p.1 p.2))
  have hb1 := log_sum_exp_bounds s1 hs1 (fun p ↦ subblockMetric N₀ C R (cb.subblockVector p.1 p.2))
  constructor <;> linarith

/-! ### Index BER, data BER, and average BER -/

/-- Empirical bit error rate `(hammingDist b bHat : ℝ) / B` between transmitted and decoded bit
vectors of length `B`. -/
noncomputable def bitErrorRate {B : ℕ} (b bHat : Fin B → ZMod 2) : ℝ :=
  (hammingDist b bHat : ℝ) / (B : ℝ)

/-- Index-bit error rate comparing `B₁` transmitted index bits `b₁` against decoded bits `b₁Hat`. -/
noncomputable def indexBER {B₁ : ℕ} (b₁ b₁Hat : Fin B₁ → ZMod 2) : ℝ :=
  bitErrorRate b₁ b₁Hat

/-- Data-bit error rate comparing `B₂` transmitted data bits `b₂` against decoded bits `b₂Hat`. -/
noncomputable def dataBER {B₂ : ℕ} (b₂ b₂Hat : Fin B₂ → ZMod 2) : ℝ :=
  bitErrorRate b₂ b₂Hat

/-- Combined average bit error rate across `(B₁ + B₂)` recombined information bits. -/
noncomputable def averageBER {B₁ B₂ : ℕ} (b₁ b₁Hat : Fin B₁ → ZMod 2)
    (b₂ b₂Hat : Fin B₂ → ZMod 2) : ℝ :=
  bitErrorRate ((bitSplitEquiv B₁ B₂).symm (b₁, b₂)) ((bitSplitEquiv B₁ B₂).symm (b₁Hat, b₂Hat))

theorem bitErrorRate_def {B : ℕ} (b bHat : Fin B → ZMod 2) :
    bitErrorRate b bHat = (hammingDist b bHat : ℝ) / (B : ℝ) := by rfl

theorem indexBER_def {B₁ : ℕ} (b₁ b₁Hat : Fin B₁ → ZMod 2) :
    indexBER b₁ b₁Hat = bitErrorRate b₁ b₁Hat := by rfl

theorem dataBER_def {B₂ : ℕ} (b₂ b₂Hat : Fin B₂ → ZMod 2) :
    dataBER b₂ b₂Hat = bitErrorRate b₂ b₂Hat := by rfl

theorem averageBER_def {B₁ B₂ : ℕ} (b₁ b₁Hat : Fin B₁ → ZMod 2)
    (b₂ b₂Hat : Fin B₂ → ZMod 2) :
    averageBER b₁ b₁Hat b₂ b₂Hat =
      bitErrorRate ((bitSplitEquiv B₁ B₂).symm (b₁, b₂))
        ((bitSplitEquiv B₁ B₂).symm (b₁Hat, b₂Hat)) := by rfl

/-- Exact weighted-average identity relating combined average BER to `indexBER` and `dataBER`:
`averageBER = (B₁ / (B₁ + B₂)) * indexBER + (B₂ / (B₁ + B₂)) * dataBER` (`0 < B₁`, `0 < B₂`). -/
theorem averageBER_eq_weighted_sum {B₁ B₂ : ℕ} (hB₁ : 0 < B₁) (hB₂ : 0 < B₂)
    (b₁ b₁Hat : Fin B₁ → ZMod 2) (b₂ b₂Hat : Fin B₂ → ZMod 2) :
    averageBER b₁ b₁Hat b₂ b₂Hat =
      ((B₁ : ℝ) / ((B₁ + B₂ : ℕ) : ℝ)) * indexBER b₁ b₁Hat +
        ((B₂ : ℝ) / ((B₁ + B₂ : ℕ) : ℝ)) * dataBER b₂ b₂Hat := by
  have h1 : (B₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hB₁.ne'
  have h2 : (B₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hB₂.ne'
  rw [averageBER_def, indexBER_def, dataBER_def, bitErrorRate_def, bitErrorRate_def,
    bitErrorRate_def, hammingDist_bitSplitEquiv_symm, Nat.cast_add, Nat.cast_add, add_div]
  congr 1
  · field_simp [h1]
  · field_simp [h2]

/-- Equal-coding-rate reduction: when `B₁ = G * L₁` and `B₂ = G * L₂` (`0 < G`, `0 < L₁`,
`0 < L₂`), the combined average BER weights `indexBER` and `dataBER` by `L₁ / (L₁ + L₂)` and
`L₂ / (L₁ + L₂)`. -/
theorem averageBER_eq_subblock_weighted_sum {G L₁ L₂ : ℕ} (hG : 0 < G) (hL₁ : 0 < L₁)
    (hL₂ : 0 < L₂) (b₁ b₁Hat : Fin (G * L₁) → ZMod 2) (b₂ b₂Hat : Fin (G * L₂) → ZMod 2) :
    averageBER b₁ b₁Hat b₂ b₂Hat =
      ((L₁ : ℝ) / ((L₁ + L₂ : ℕ) : ℝ)) * indexBER b₁ b₁Hat +
        ((L₂ : ℝ) / ((L₁ + L₂ : ℕ) : ℝ)) * dataBER b₂ b₂Hat := by
  have hB₁ : 0 < G * L₁ := Nat.mul_pos hG hL₁
  have hB₂ : 0 < G * L₂ := Nat.mul_pos hG hL₂
  have hGR : (G : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hG.ne'
  rw [averageBER_eq_weighted_sum hB₁ hB₂]
  have hfac₁ : ((G * L₁ : ℕ) : ℝ) / (((G * L₁ + G * L₂ : ℕ) : ℝ)) =
      (L₁ : ℝ) / ((L₁ + L₂ : ℕ) : ℝ) := by
    push_cast; rw [← mul_add, mul_div_mul_left _ _ hGR]
  have hfac₂ : ((G * L₂ : ℕ) : ℝ) / (((G * L₁ + G * L₂ : ℕ) : ℝ)) =
      (L₂ : ℝ) / ((L₁ + L₂ : ℕ) : ℝ) := by
    push_cast; rw [← mul_add, mul_div_mul_left _ _ hGR]
  rw [hfac₁, hfac₂]

end Papers.arxiv_2204_08213
