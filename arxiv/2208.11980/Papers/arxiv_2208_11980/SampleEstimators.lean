module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucia Falconi, Augusto Ferrante, Mattia
   Zorzi, "Mean-square consistency of the $f$-truncated $\text{M}^2$-periodogram",
   arXiv:2208.11980, https://arxiv.org/abs/2208.11980. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/
public import Papers.arxiv_2208_11980.NoiseAndModels
public import Papers.arxiv_2208_11980.TruncationAndSets

/-!
# Process Autocovariances, Sample Autocovariances, and $f$-Truncated $\mathrm{M}^2$-Periodograms

Formalizes the process autocovariance matrices, unbiased and biased finite-sample autocovariance
estimators, real and complex $f$-truncated $\mathrm{M}^2$-periodogram estimators, Hermitian and
lag-negation symmetries, unwindowed 1D biased periodogram rank-one outer-product factorization and
determinant singularity, and the general uniform mean-square consistency reduction engine from
Lucia Falconi, Augusto Ferrante, and Mattia Zorzi, *Mean-square consistency of the $f$-truncated
$\mathrm{M}^2$-periodogram* (`arXiv:2208.11980`).

## Main declarations

- `Papers.«arxiv-2208.11980».realProcessCov`, `Papers.«arxiv-2208.11980».complexProcessCov`.
- `Papers.«arxiv-2208.11980».realUnbiasedSampleCov`,
  `Papers.«arxiv-2208.11980».realBiasedSampleCov`,
  `Papers.«arxiv-2208.11980».complexUnbiasedSampleCov`,
  `Papers.«arxiv-2208.11980».complexBiasedSampleCov`.
- `Papers.«arxiv-2208.11980».realUnbiasedPeriodogram`,
  `Papers.«arxiv-2208.11980».realBiasedPeriodogram`,
  `Papers.«arxiv-2208.11980».complexUnbiasedPeriodogram`,
  `Papers.«arxiv-2208.11980».complexBiasedPeriodogram`.
- `Papers.«arxiv-2208.11980».complexUnbiasedSampleCov_ofReal`,
  `Papers.«arxiv-2208.11980».complexBiasedSampleCov_ofReal`,
  `Papers.«arxiv-2208.11980».complexUnbiasedPeriodogram_ofReal`,
  `Papers.«arxiv-2208.11980».complexBiasedPeriodogram_ofReal`.
- `Papers.«arxiv-2208.11980».realUnbiasedSampleCov_neg`,
  `Papers.«arxiv-2208.11980».realBiasedSampleCov_neg`,
  `Papers.«arxiv-2208.11980».complexUnbiasedSampleCov_neg`,
  `Papers.«arxiv-2208.11980».complexBiasedSampleCov_neg`.
- `Papers.«arxiv-2208.11980».isHermitian_realUnbiasedPeriodogram`,
  `Papers.«arxiv-2208.11980».isHermitian_realBiasedPeriodogram`,
  `Papers.«arxiv-2208.11980».isHermitian_complexUnbiasedPeriodogram`,
  `Papers.«arxiv-2208.11980».isHermitian_complexBiasedPeriodogram`,
  `Papers.«arxiv-2208.11980».IsBIBOStable.isHermitian_realSpectrum`,
  `Papers.«arxiv-2208.11980».IsBIBOStable.isHermitian_complexSpectrum`.
- `Papers.«arxiv-2208.11980».complexSampleDFT`, `Papers.«arxiv-2208.11980».realSampleDFT`,
  `Papers.«arxiv-2208.11980».complexBiasedPeriodogram_sub_one_eq_outer`,
  `Papers.«arxiv-2208.11980».realBiasedPeriodogram_sub_one_eq_outer`,
  `Papers.«arxiv-2208.11980».det_complexBiasedPeriodogram_sub_one_eq_zero`,
  `Papers.«arxiv-2208.11980».det_realBiasedPeriodogram_sub_one_eq_zero`.
- `Papers.«arxiv-2208.11980».norm_spectrum_sub_truncated_le`,
  `Papers.«arxiv-2208.11980».tendstoUniformly_mse_of_envelope_tendsto`,
  `Papers.«arxiv-2208.11980».integral_unbiased_envelope_sq_le`,
  `Papers.«arxiv-2208.11980».tendsto_unbiased_envelope_sq_of_lag_bound`,
  `Papers.«arxiv-2208.11980».tendsto_unbiased_mse_of_lag_bound`,
  `Papers.«arxiv-2208.11980».integral_biased_envelope_sq_le`,
  `Papers.«arxiv-2208.11980».tendsto_biased_envelope_sq_of_lag_bound`,
  `Papers.«arxiv-2208.11980».tendsto_biased_mse_of_lag_bound`.

## Source correspondence

- `consistency.tex` (`arXiv:2208.11980`):
  - Section `\label{sec:1d}`, `\eqref{eq:spectrum_1d}`–`\eqref{eq:biasedACS}` and Section
    `\label{sec:multidim}`, `\eqref{eq:cov}`–`\eqref{eq:periodogram}`, `\eqref{eq:biasedACS_d}`,
    `\eqref{eq:unbACS_complex}` (`realProcessCov`, `complexProcessCov`, `realUnbiasedSampleCov`,
    `realBiasedSampleCov`, `complexUnbiasedSampleCov`, `complexBiasedSampleCov`,
    `realUnbiasedPeriodogram`, `realBiasedPeriodogram`, `complexUnbiasedPeriodogram`,
    `complexBiasedPeriodogram`, lag-negation and Hermitian symmetry lemmas).
  - Introduction (line 177) and Subsection `\label{sec:NET}` (line 375): unwindowed (`n = N - 1`)
    1D biased periodogram rank-one factorization (`complexBiasedPeriodogram_sub_one_eq_outer`,
    `realBiasedPeriodogram_sub_one_eq_outer`) and singularity for `2 ≤ m`
    (`det_complexBiasedPeriodogram_sub_one_eq_zero`, `det_realBiasedPeriodogram_sub_one_eq_zero`).
  - Proofs of Theorem 2 (`\label{th:cons_unbias}`, lines 574–593), Theorem 3
    (`\label{th:cons_bias}`, lines 643–666), and Theorem 4 (lines 669–688):
    `tendsto_unbiased_envelope_sq_of_lag_bound`, `tendsto_unbiased_mse_of_lag_bound`,
    `tendsto_biased_envelope_sq_of_lag_bound`, `tendsto_biased_mse_of_lag_bound`.
-/

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory
open scoped BigOperators ComplexConjugate ENNReal Matrix Matrix.Norms.Frobenius NNReal Topology

namespace Papers.arxiv_2208_11980

/-! ### 1. Process Autocovariance, Sample Autocovariance, and Periodogram Definitions -/

section ProcessCov
variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {d m : ℕ}

/-- Process autocovariance matrix of a real-valued random field `y` at base `t` and lag `k`. -/
noncomputable def realProcessCov (y : (Fin d → ℤ) → Ω → Fin m → ℝ) (t k : Fin d → ℤ) :
    Matrix (Fin m) (Fin m) ℝ := Matrix.of fun q z ↦ ∫ ω, y (t + k) ω q * y t ω z ∂P
theorem realProcessCov_def (y : (Fin d → ℤ) → Ω → Fin m → ℝ) (t k : Fin d → ℤ) :
    realProcessCov P y t k = Matrix.of fun q z ↦ ∫ ω, y (t + k) ω q * y t ω z ∂P := rfl
@[simp, grind =]
theorem realProcessCov_apply (y : (Fin d → ℤ) → Ω → Fin m → ℝ) (t k : Fin d → ℤ) (q z : Fin m) :
    realProcessCov P y t k q z = ∫ ω, y (t + k) ω q * y t ω z ∂P := rfl

/-- Process autocovariance matrix of a complex-valued random field `y` at base `t` and lag `k`. -/
noncomputable def complexProcessCov (y : (Fin d → ℤ) → Ω → Fin m → ℂ) (t k : Fin d → ℤ) :
    Matrix (Fin m) (Fin m) ℂ := Matrix.of fun q z ↦ ∫ ω, y (t + k) ω q * conj (y t ω z) ∂P
theorem complexProcessCov_def (y : (Fin d → ℤ) → Ω → Fin m → ℂ) (t k : Fin d → ℤ) :
    complexProcessCov P y t k = Matrix.of fun q z ↦ ∫ ω, y (t + k) ω q * conj (y t ω z) ∂P := rfl
@[simp, grind =]
theorem complexProcessCov_apply (y : (Fin d → ℤ) → Ω → Fin m → ℂ) (t k : Fin d → ℤ)
    (q z : Fin m) : complexProcessCov P y t k q z = ∫ ω, y (t + k) ω q * conj (y t ω z) ∂P := rfl

/-- Embedding a real-valued random field into `ℂ` commutes with process autocovariance. -/
@[simp]
theorem complexProcessCov_ofReal (y : (Fin d → ℤ) → Ω → Fin m → ℝ) (t k : Fin d → ℤ) :
    complexProcessCov P (fun s ω q ↦ (y s ω q : ℂ)) t k =
      (realProcessCov P y t k).map Complex.ofReal := by
  ext q z; simp only [complexProcessCov_apply, Complex.conj_ofReal, ← Complex.ofReal_mul,
    Matrix.map_apply, realProcessCov_apply]; exact integral_ofReal

end ProcessCov

section SampleDefinitions
variable {d m : ℕ} {Ω : Type*}

/-- Unbiased finite-sample autocovariance estimator of a real field `y` at `(N, k)`. -/
noncomputable def realUnbiasedSampleCov (y : (Fin d → ℤ) → Ω → Fin m → ℝ) (N : ℕ)
    (k : Fin d → ℤ) (ω : Ω) : Matrix (Fin m) (Fin m) ℝ :=
  (lagCount d N k : ℝ)⁻¹ • ∑ t ∈ xiSet d N k, Matrix.of fun q z ↦ y (t + k) ω q * y t ω z
theorem realUnbiasedSampleCov_def (y : (Fin d → ℤ) → Ω → Fin m → ℝ) (N : ℕ)
    (k : Fin d → ℤ) (ω : Ω) : realUnbiasedSampleCov y N k ω = (lagCount d N k : ℝ)⁻¹ •
      ∑ t ∈ xiSet d N k, Matrix.of fun q z ↦ y (t + k) ω q * y t ω z := rfl
@[simp, grind =]
theorem realUnbiasedSampleCov_apply (y : (Fin d → ℤ) → Ω → Fin m → ℝ) (N : ℕ)
    (k : Fin d → ℤ) (ω : Ω) (q z : Fin m) : realUnbiasedSampleCov y N k ω q z =
      (lagCount d N k : ℝ)⁻¹ * ∑ t ∈ xiSet d N k, y (t + k) ω q * y t ω z := by
  simp [realUnbiasedSampleCov_def, Matrix.sum_apply]

/-- Biased finite-sample autocovariance estimator of a real field `y` at `(N, k)`. -/
noncomputable def realBiasedSampleCov (y : (Fin d → ℤ) → Ω → Fin m → ℝ) (N : ℕ)
    (k : Fin d → ℤ) (ω : Ω) : Matrix (Fin m) (Fin m) ℝ :=
  ((N : ℝ) ^ d)⁻¹ • ∑ t ∈ xiSet d N k, Matrix.of fun q z ↦ y (t + k) ω q * y t ω z
theorem realBiasedSampleCov_def (y : (Fin d → ℤ) → Ω → Fin m → ℝ) (N : ℕ)
    (k : Fin d → ℤ) (ω : Ω) : realBiasedSampleCov y N k ω =
      ((N : ℝ) ^ d)⁻¹ • ∑ t ∈ xiSet d N k, Matrix.of fun q z ↦ y (t + k) ω q * y t ω z := rfl
@[simp, grind =]
theorem realBiasedSampleCov_apply (y : (Fin d → ℤ) → Ω → Fin m → ℝ) (N : ℕ)
    (k : Fin d → ℤ) (ω : Ω) (q z : Fin m) : realBiasedSampleCov y N k ω q z =
      ((N : ℝ) ^ d)⁻¹ * ∑ t ∈ xiSet d N k, y (t + k) ω q * y t ω z := by
  simp [realBiasedSampleCov_def, Matrix.sum_apply]

/-- Unbiased finite-sample autocovariance estimator of a complex field `y` at `(N, k)`. -/
noncomputable def complexUnbiasedSampleCov (y : (Fin d → ℤ) → Ω → Fin m → ℂ) (N : ℕ)
    (k : Fin d → ℤ) (ω : Ω) : Matrix (Fin m) (Fin m) ℂ := ((lagCount d N k : ℂ))⁻¹ •
  ∑ t ∈ xiSet d N k, Matrix.of fun q z ↦ y (t + k) ω q * conj (y t ω z)
theorem complexUnbiasedSampleCov_def (y : (Fin d → ℤ) → Ω → Fin m → ℂ) (N : ℕ)
    (k : Fin d → ℤ) (ω : Ω) : complexUnbiasedSampleCov y N k ω = ((lagCount d N k : ℂ))⁻¹ •
      ∑ t ∈ xiSet d N k, Matrix.of fun q z ↦ y (t + k) ω q * conj (y t ω z) := rfl
@[simp, grind =]
theorem complexUnbiasedSampleCov_apply (y : (Fin d → ℤ) → Ω → Fin m → ℂ) (N : ℕ)
    (k : Fin d → ℤ) (ω : Ω) (q z : Fin m) : complexUnbiasedSampleCov y N k ω q z =
      (lagCount d N k : ℂ)⁻¹ * ∑ t ∈ xiSet d N k, y (t + k) ω q * conj (y t ω z) := by
  simp [complexUnbiasedSampleCov_def, Matrix.sum_apply]

/-- Biased finite-sample autocovariance estimator of a complex field `y` at `(N, k)`. -/
noncomputable def complexBiasedSampleCov (y : (Fin d → ℤ) → Ω → Fin m → ℂ) (N : ℕ)
    (k : Fin d → ℤ) (ω : Ω) : Matrix (Fin m) (Fin m) ℂ := (((N : ℂ) ^ d))⁻¹ •
  ∑ t ∈ xiSet d N k, Matrix.of fun q z ↦ y (t + k) ω q * conj (y t ω z)
theorem complexBiasedSampleCov_def (y : (Fin d → ℤ) → Ω → Fin m → ℂ) (N : ℕ)
    (k : Fin d → ℤ) (ω : Ω) : complexBiasedSampleCov y N k ω = (((N : ℂ) ^ d))⁻¹ •
      ∑ t ∈ xiSet d N k, Matrix.of fun q z ↦ y (t + k) ω q * conj (y t ω z) := rfl
@[simp, grind =]
theorem complexBiasedSampleCov_apply (y : (Fin d → ℤ) → Ω → Fin m → ℂ) (N : ℕ)
    (k : Fin d → ℤ) (ω : Ω) (q z : Fin m) : complexBiasedSampleCov y N k ω q z =
      ((N : ℂ) ^ d)⁻¹ * ∑ t ∈ xiSet d N k, y (t + k) ω q * conj (y t ω z) := by
  simp [complexBiasedSampleCov_def, Matrix.sum_apply]

/-- Windowed (`\Lambda_n`) $\mathrm{M}^2$-periodogram from unbiased sample covariances of a real
field `y`. -/
noncomputable def realUnbiasedPeriodogram (y : (Fin d → ℤ) → Ω → Fin m → ℝ) (n N : ℕ)
    (θ : Fin d → ℝ) (ω : Ω) : Matrix (Fin m) (Fin m) ℂ := ∑ k ∈ lambdaBox d n,
  Complex.exp (-Complex.I * ((∑ j : Fin d, (k j : ℝ) * θ j : ℝ) : ℂ)) •
    (realUnbiasedSampleCov y N k ω).map Complex.ofReal
theorem realUnbiasedPeriodogram_def (y : (Fin d → ℤ) → Ω → Fin m → ℝ) (n N : ℕ)
    (θ : Fin d → ℝ) (ω : Ω) : realUnbiasedPeriodogram y n N θ ω = ∑ k ∈ lambdaBox d n,
      Complex.exp (-Complex.I * ((∑ j : Fin d, (k j : ℝ) * θ j : ℝ) : ℂ)) •
        (realUnbiasedSampleCov y N k ω).map Complex.ofReal := rfl
@[simp, grind =]
theorem realUnbiasedPeriodogram_apply (y : (Fin d → ℤ) → Ω → Fin m → ℝ) (n N : ℕ)
    (θ : Fin d → ℝ) (ω : Ω) (q z : Fin m) : realUnbiasedPeriodogram y n N θ ω q z =
      ∑ k ∈ lambdaBox d n, Complex.exp (-Complex.I * ((∑ j : Fin d, (k j : ℝ) * θ j : ℝ) : ℂ)) *
        (realUnbiasedSampleCov y N k ω q z : ℂ) := by
  simp [realUnbiasedPeriodogram_def, Matrix.sum_apply]

/-- Windowed (`\Lambda_n`) $\mathrm{M}^2$-periodogram from biased sample covariances of a real
field `y`. -/
noncomputable def realBiasedPeriodogram (y : (Fin d → ℤ) → Ω → Fin m → ℝ) (n N : ℕ)
    (θ : Fin d → ℝ) (ω : Ω) : Matrix (Fin m) (Fin m) ℂ := ∑ k ∈ lambdaBox d n,
  Complex.exp (-Complex.I * ((∑ j : Fin d, (k j : ℝ) * θ j : ℝ) : ℂ)) •
    (realBiasedSampleCov y N k ω).map Complex.ofReal
theorem realBiasedPeriodogram_def (y : (Fin d → ℤ) → Ω → Fin m → ℝ) (n N : ℕ)
    (θ : Fin d → ℝ) (ω : Ω) : realBiasedPeriodogram y n N θ ω = ∑ k ∈ lambdaBox d n,
      Complex.exp (-Complex.I * ((∑ j : Fin d, (k j : ℝ) * θ j : ℝ) : ℂ)) •
        (realBiasedSampleCov y N k ω).map Complex.ofReal := rfl
@[simp, grind =]
theorem realBiasedPeriodogram_apply (y : (Fin d → ℤ) → Ω → Fin m → ℝ) (n N : ℕ)
    (θ : Fin d → ℝ) (ω : Ω) (q z : Fin m) : realBiasedPeriodogram y n N θ ω q z =
      ∑ k ∈ lambdaBox d n, Complex.exp (-Complex.I * ((∑ j : Fin d, (k j : ℝ) * θ j : ℝ) : ℂ)) *
        (realBiasedSampleCov y N k ω q z : ℂ) := by
  simp [realBiasedPeriodogram_def, Matrix.sum_apply]

/-- Windowed (`\Lambda_n`) $\mathrm{M}^2$-periodogram from unbiased sample covariances of a complex
field `y`. -/
noncomputable def complexUnbiasedPeriodogram (y : (Fin d → ℤ) → Ω → Fin m → ℂ) (n N : ℕ)
    (θ : Fin d → ℝ) (ω : Ω) : Matrix (Fin m) (Fin m) ℂ := ∑ k ∈ lambdaBox d n,
  Complex.exp (-Complex.I * ((∑ j : Fin d, (k j : ℝ) * θ j : ℝ) : ℂ)) •
    complexUnbiasedSampleCov y N k ω
theorem complexUnbiasedPeriodogram_def (y : (Fin d → ℤ) → Ω → Fin m → ℂ) (n N : ℕ)
    (θ : Fin d → ℝ) (ω : Ω) : complexUnbiasedPeriodogram y n N θ ω = ∑ k ∈ lambdaBox d n,
      Complex.exp (-Complex.I * ((∑ j : Fin d, (k j : ℝ) * θ j : ℝ) : ℂ)) •
        complexUnbiasedSampleCov y N k ω := rfl
@[simp, grind =]
theorem complexUnbiasedPeriodogram_apply (y : (Fin d → ℤ) → Ω → Fin m → ℂ) (n N : ℕ)
    (θ : Fin d → ℝ) (ω : Ω) (q z : Fin m) : complexUnbiasedPeriodogram y n N θ ω q z =
      ∑ k ∈ lambdaBox d n, Complex.exp (-Complex.I * ((∑ j : Fin d, (k j : ℝ) * θ j : ℝ) : ℂ)) *
        complexUnbiasedSampleCov y N k ω q z := by
  simp [complexUnbiasedPeriodogram_def, Matrix.sum_apply]

/-- Windowed (`\Lambda_n`) $\mathrm{M}^2$-periodogram from biased sample covariances of a complex
field `y`. -/
noncomputable def complexBiasedPeriodogram (y : (Fin d → ℤ) → Ω → Fin m → ℂ) (n N : ℕ)
    (θ : Fin d → ℝ) (ω : Ω) : Matrix (Fin m) (Fin m) ℂ := ∑ k ∈ lambdaBox d n,
  Complex.exp (-Complex.I * ((∑ j : Fin d, (k j : ℝ) * θ j : ℝ) : ℂ)) •
    complexBiasedSampleCov y N k ω
theorem complexBiasedPeriodogram_def (y : (Fin d → ℤ) → Ω → Fin m → ℂ) (n N : ℕ)
    (θ : Fin d → ℝ) (ω : Ω) : complexBiasedPeriodogram y n N θ ω = ∑ k ∈ lambdaBox d n,
      Complex.exp (-Complex.I * ((∑ j : Fin d, (k j : ℝ) * θ j : ℝ) : ℂ)) •
        complexBiasedSampleCov y N k ω := rfl
@[simp, grind =]
theorem complexBiasedPeriodogram_apply (y : (Fin d → ℤ) → Ω → Fin m → ℂ) (n N : ℕ)
    (θ : Fin d → ℝ) (ω : Ω) (q z : Fin m) : complexBiasedPeriodogram y n N θ ω q z =
      ∑ k ∈ lambdaBox d n, Complex.exp (-Complex.I * ((∑ j : Fin d, (k j : ℝ) * θ j : ℝ) : ℂ)) *
        complexBiasedSampleCov y N k ω q z := by
  simp [complexBiasedPeriodogram_def, Matrix.sum_apply]

/-- Whenever `0 < lagCount d N k`, the real biased sample covariance equals
`(lagCount d N k / N ^ d)` times the real unbiased sample covariance. -/
theorem realBiasedSampleCov_eq_smul_unbiased (y : (Fin d → ℤ) → Ω → Fin m → ℝ) {N : ℕ}
    {k : Fin d → ℤ} (hk : 0 < lagCount d N k) (ω : Ω) :
    realBiasedSampleCov y N k ω =
      ((lagCount d N k : ℝ) / (N : ℝ) ^ d) • realUnbiasedSampleCov y N k ω := by
  have hne : (lagCount d N k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  rw [realBiasedSampleCov_def, realUnbiasedSampleCov_def, smul_smul]
  congr 1; field_simp [hne]

/-- Whenever `0 < lagCount d N k`, the complex biased sample covariance equals
`(lagCount d N k / N ^ d)` times the complex unbiased sample covariance. -/
theorem complexBiasedSampleCov_eq_smul_unbiased (y : (Fin d → ℤ) → Ω → Fin m → ℂ) {N : ℕ}
    {k : Fin d → ℤ} (hk : 0 < lagCount d N k) (ω : Ω) :
    complexBiasedSampleCov y N k ω =
      ((lagCount d N k : ℂ) / (N : ℂ) ^ d) • complexUnbiasedSampleCov y N k ω := by
  have hne : (lagCount d N k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  rw [complexBiasedSampleCov_def, complexUnbiasedSampleCov_def, smul_smul]
  congr 1; field_simp [hne]

end SampleDefinitions

/-! ### 2. Real-to-Complex Embedding, Lag-Negation Symmetry, and Hermitianness -/

section SymmetryHelpers

private noncomputable abbrev fourierPhase {d : ℕ} (k : Fin d → ℤ) (θ : Fin d → ℝ) : ℂ :=
  Complex.exp (-Complex.I * ((∑ j : Fin d, (k j : ℝ) * θ j : ℝ) : ℂ))

private lemma sum_xiSet_neg {d N : ℕ} {α : Type*} [AddCommMonoid α] (k : Fin d → ℤ)
    (g : (Fin d → ℤ) → (Fin d → ℤ) → α) :
    ∑ t ∈ xiSet d N (-k), g (t + -k) t = ∑ s ∈ xiSet d N k, g s (s + k) := by
  refine (Finset.sum_bij (fun s _ ↦ s + k) (fun s hs ↦ add_mem_xiSet_neg_iff.mpr hs)
    (fun _ _ _ _ h ↦ add_right_cancel h) (fun t ht ↦ ⟨t - k, ?_, sub_add_cancel t k⟩)
    (fun _ _ ↦ by rw [add_neg_cancel_right])).symm
  rwa [← add_mem_xiSet_neg_iff, sub_add_cancel]

private lemma conj_fourierPhase {d : ℕ} (k : Fin d → ℤ) (θ : Fin d → ℝ) :
    conj (fourierPhase k θ) = fourierPhase (-k) θ := by
  dsimp [fourierPhase]; rw [← Complex.exp_conj]; congr 1
  simp only [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, Int.cast_neg, neg_mul,
    Finset.sum_neg_distrib, Complex.ofReal_neg, mul_neg]

private lemma isHermitian_fourier_lambdaBox {d m n : ℕ}
    (A : (Fin d → ℤ) → Matrix (Fin m) (Fin m) ℂ) (hA : ∀ k, A (-k) = (A k)ᴴ) (θ : Fin d → ℝ) :
    (∑ k ∈ lambdaBox d n, fourierPhase k θ • A k).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
  have hterm (k : Fin d → ℤ) : (fourierPhase k θ • A k)ᴴ = fourierPhase (-k) θ • A (-k) := by
    rw [Matrix.conjTranspose_smul, Complex.star_def, conj_fourierPhase, ← hA k]
  simp_rw [hterm]
  exact Finset.sum_bij (fun k _ ↦ -k) (fun _ hk ↦ neg_mem_lambdaBox_iff.mpr hk)
    (fun _ _ _ _ h ↦ neg_inj.mp h) (fun k hk ↦ ⟨-k, neg_mem_lambdaBox_iff.mpr hk, neg_neg k⟩)
    (fun _ _ ↦ rfl)

private lemma conjTranspose_tsum_matrix {ι : Type*} {m : ℕ}
    {g : ι → Matrix (Fin m) (Fin m) ℂ} (hg : Summable g) : (∑' i, g i)ᴴ = ∑' i, (g i)ᴴ := by
  let L : Matrix (Fin m) (Fin m) ℂ →ₗ[ℝ] Matrix (Fin m) (Fin m) ℂ :=
    { toFun := Matrix.conjTranspose, map_add' := Matrix.conjTranspose_add
      map_smul' := fun r A ↦ by
        change ((r : ℂ) • A)ᴴ = (r : ℂ) • Aᴴ
        rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal] }
  refine (L.mkContinuous 1 fun A ↦ ?_).map_tsum hg
  change ‖Aᴴ‖ ≤ 1 * ‖A‖; rw [one_mul, frobenius_norm_conjTranspose]

end SymmetryHelpers

section SymmetryAndHermitian
variable {d m : ℕ} {Ω : Type*}

/-- Embedding a real field into `ℂ` sends `realUnbiasedSampleCov` to `complexUnbiasedSampleCov`. -/
@[simp]
theorem complexUnbiasedSampleCov_ofReal (y : (Fin d → ℤ) → Ω → Fin m → ℝ) (N : ℕ)
    (k : Fin d → ℤ) (ω : Ω) : complexUnbiasedSampleCov (fun t ω' q ↦ (y t ω' q : ℂ)) N k ω =
      (realUnbiasedSampleCov y N k ω).map Complex.ofReal := by ext q z; simp

/-- Embedding a real field into `ℂ` sends `realBiasedSampleCov` to `complexBiasedSampleCov`. -/
@[simp]
theorem complexBiasedSampleCov_ofReal (y : (Fin d → ℤ) → Ω → Fin m → ℝ) (N : ℕ)
    (k : Fin d → ℤ) (ω : Ω) : complexBiasedSampleCov (fun t ω' q ↦ (y t ω' q : ℂ)) N k ω =
      (realBiasedSampleCov y N k ω).map Complex.ofReal := by ext q z; simp

/-- Embedding a real field into `ℂ` identifies `complexUnbiasedPeriodogram` with
`realUnbiasedPeriodogram`. -/
@[simp]
theorem complexUnbiasedPeriodogram_ofReal (y : (Fin d → ℤ) → Ω → Fin m → ℝ) (n N : ℕ)
    (θ : Fin d → ℝ) (ω : Ω) : complexUnbiasedPeriodogram (fun t ω' q ↦ (y t ω' q : ℂ)) n N θ ω =
      realUnbiasedPeriodogram y n N θ ω := by
  simp [complexUnbiasedPeriodogram_def, realUnbiasedPeriodogram_def]

/-- Embedding a real field into `ℂ` identifies `complexBiasedPeriodogram` with
`realBiasedPeriodogram`. -/
@[simp]
theorem complexBiasedPeriodogram_ofReal (y : (Fin d → ℤ) → Ω → Fin m → ℝ) (n N : ℕ)
    (θ : Fin d → ℝ) (ω : Ω) : complexBiasedPeriodogram (fun t ω' q ↦ (y t ω' q : ℂ)) n N θ ω =
      realBiasedPeriodogram y n N θ ω := by
  simp [complexBiasedPeriodogram_def, realBiasedPeriodogram_def]

/-- Lag-negation transpose symmetry `realUnbiasedSampleCov y N (-k) ω = (⋯)ᵀ`. -/
theorem realUnbiasedSampleCov_neg (y : (Fin d → ℤ) → Ω → Fin m → ℝ) (N : ℕ)
    (k : Fin d → ℤ) (ω : Ω) :
    realUnbiasedSampleCov y N (-k) ω = (realUnbiasedSampleCov y N k ω)ᵀ := by
  ext q z; simp only [realUnbiasedSampleCov_apply, lagCount_neg, Matrix.transpose_apply]
  rw [sum_xiSet_neg k (fun a b ↦ y a ω q * y b ω z)]; simp only [mul_comm (y _ ω q)]

/-- Lag-negation transpose symmetry `realBiasedSampleCov y N (-k) ω = (⋯)ᵀ`. -/
theorem realBiasedSampleCov_neg (y : (Fin d → ℤ) → Ω → Fin m → ℝ) (N : ℕ)
    (k : Fin d → ℤ) (ω : Ω) : realBiasedSampleCov y N (-k) ω = (realBiasedSampleCov y N k ω)ᵀ := by
  ext q z; simp only [realBiasedSampleCov_apply, Matrix.transpose_apply]
  rw [sum_xiSet_neg k (fun a b ↦ y a ω q * y b ω z)]; simp only [mul_comm (y _ ω q)]

/-- Lag-negation Hermitian symmetry `complexUnbiasedSampleCov y N (-k) ω = (⋯)ᴴ`. -/
theorem complexUnbiasedSampleCov_neg (y : (Fin d → ℤ) → Ω → Fin m → ℂ) (N : ℕ)
    (k : Fin d → ℤ) (ω : Ω) :
    complexUnbiasedSampleCov y N (-k) ω = (complexUnbiasedSampleCov y N k ω)ᴴ := by
  ext q z
  simp only [complexUnbiasedSampleCov_apply, lagCount_neg, Matrix.conjTranspose_apply,
    Complex.star_def, map_mul, map_inv₀, Complex.conj_natCast, map_sum, starRingEnd_self_apply]
  rw [sum_xiSet_neg k (fun a b ↦ y a ω q * conj (y b ω z))]; simp only [mul_comm (y _ ω q)]

/-- Lag-negation Hermitian symmetry `complexBiasedSampleCov y N (-k) ω = (⋯)ᴴ`. -/
theorem complexBiasedSampleCov_neg (y : (Fin d → ℤ) → Ω → Fin m → ℂ) (N : ℕ)
    (k : Fin d → ℤ) (ω : Ω) :
    complexBiasedSampleCov y N (-k) ω = (complexBiasedSampleCov y N k ω)ᴴ := by
  ext q z
  simp only [complexBiasedSampleCov_apply, Matrix.conjTranspose_apply, Complex.star_def, map_mul,
    map_inv₀, map_pow, Complex.conj_natCast, map_sum, starRingEnd_self_apply]
  rw [sum_xiSet_neg k (fun a b ↦ y a ω q * conj (y b ω z))]; simp only [mul_comm (y _ ω q)]

/-- The complex unbiased $\mathrm{M}^2$-periodogram is Hermitian at every `(θ, ω)`. -/
theorem isHermitian_complexUnbiasedPeriodogram (y : (Fin d → ℤ) → Ω → Fin m → ℂ) (n N : ℕ)
    (θ : Fin d → ℝ) (ω : Ω) : (complexUnbiasedPeriodogram y n N θ ω).IsHermitian :=
  isHermitian_fourier_lambdaBox _ (fun k ↦ complexUnbiasedSampleCov_neg y N k ω) θ

/-- The complex biased $\mathrm{M}^2$-periodogram is Hermitian at every `(θ, ω)`. -/
theorem isHermitian_complexBiasedPeriodogram (y : (Fin d → ℤ) → Ω → Fin m → ℂ) (n N : ℕ)
    (θ : Fin d → ℝ) (ω : Ω) : (complexBiasedPeriodogram y n N θ ω).IsHermitian :=
  isHermitian_fourier_lambdaBox _ (fun k ↦ complexBiasedSampleCov_neg y N k ω) θ

/-- The real unbiased $\mathrm{M}^2$-periodogram is Hermitian at every `(θ, ω)`. -/
theorem isHermitian_realUnbiasedPeriodogram (y : (Fin d → ℤ) → Ω → Fin m → ℝ) (n N : ℕ)
    (θ : Fin d → ℝ) (ω : Ω) : (realUnbiasedPeriodogram y n N θ ω).IsHermitian := by
  rw [← complexUnbiasedPeriodogram_ofReal]; exact isHermitian_complexUnbiasedPeriodogram _ n N θ ω

/-- The real biased $\mathrm{M}^2$-periodogram is Hermitian at every `(θ, ω)`. -/
theorem isHermitian_realBiasedPeriodogram (y : (Fin d → ℤ) → Ω → Fin m → ℝ) (n N : ℕ)
    (θ : Fin d → ℝ) (ω : Ω) : (realBiasedPeriodogram y n N θ ω).IsHermitian := by
  rw [← complexBiasedPeriodogram_ofReal]; exact isHermitian_complexBiasedPeriodogram _ n N θ ω

end SymmetryAndHermitian

section SpectrumHermitian
variable {d m p : ℕ}

/-- Under BIBO stability of a complex filter `M`, the spectral density matrix
`complexSpectrum M θ` is Hermitian at every frequency `θ`. -/
theorem IsBIBOStable.isHermitian_complexSpectrum
    {M : (Fin d → ℤ) → Matrix (Fin m) (Fin p) ℂ} (hM : IsBIBOStable M) (θ : Fin d → ℝ) :
    (complexSpectrum M θ).IsHermitian := by
  rw [Matrix.IsHermitian, complexSpectrum_def,
    conjTranspose_tsum_matrix (hM.summable_complexSpectrum_term θ)]
  have hterm (k : Fin d → ℤ) :
      (fourierPhase k θ • complexCovLag M k)ᴴ = fourierPhase (-k) θ • complexCovLag M (-k) := by
    rw [Matrix.conjTranspose_smul, Complex.star_def, conj_fourierPhase,
      ← hM.isFiniteEnergy.complexCovLag_neg k]
  change (∑' k : Fin d → ℤ, (fourierPhase k θ • complexCovLag M k)ᴴ) =
    ∑' k : Fin d → ℤ, fourierPhase k θ • complexCovLag M k
  simp_rw [hterm]
  exact (Equiv.neg (Fin d → ℤ)).tsum_eq (fun k ↦ fourierPhase k θ • complexCovLag M k)

/-- Under BIBO stability of a real filter `M`, the spectral density matrix `realSpectrum M θ` is
Hermitian at every frequency `θ`. -/
theorem IsBIBOStable.isHermitian_realSpectrum
    {M : (Fin d → ℤ) → Matrix (Fin m) (Fin p) ℝ} (hM : IsBIBOStable M) (θ : Fin d → ℝ) :
    (realSpectrum M θ).IsHermitian := by
  let MC : (Fin d → ℤ) → Matrix (Fin m) (Fin p) ℂ := fun σ ↦ (M σ).map Complex.ofReal
  have hMC : IsBIBOStable MC := by
    rw [isBIBOStable_iff] at hM ⊢; simpa only [MC, frobenius_norm_map_ofReal] using hM
  have hcov (k : Fin d → ℤ) : complexCovLag MC k = (realCovLag M k).map Complex.ofReal := by
    ext q z; simp only [complexCovLag_apply, realCovLag_apply, Matrix.map_apply]
    have hpt (σ : Fin d → ℤ) : (MC (σ + k) * (MC σ)ᴴ) q z =
        Complex.ofRealCLM ((M (σ + k) * (M σ)ᵀ) q z) := by
      simp [MC, Matrix.mul_apply, Complex.ofRealCLM_apply]
    simp_rw [hpt]
    simpa only [Complex.ofRealCLM_apply] using
      (Complex.ofRealCLM.map_tsum (hM.isFiniteEnergy.summable_realCovLag_term k q z)).symm
  rw [show realSpectrum M θ = complexSpectrum MC θ by
    rw [realSpectrum_def, complexSpectrum_def]; simp_rw [hcov]]
  exact hMC.isHermitian_complexSpectrum θ

end SpectrumHermitian

/-! ### 3. Unwindowed (`n = N - 1`) 1D Biased Periodogram Factorization and Singularity -/

section Unwindowed1D
variable {m : ℕ} {Ω : Type*}

/-- Finite-sample DFT vector `q ↦ ∑_{t = 1}^N y_q(t) e^{-i t θ_0}` of a 1D complex signal `y`. -/
noncomputable def complexSampleDFT (y : (Fin 1 → ℤ) → Ω → Fin m → ℂ) (N : ℕ) (θ : Fin 1 → ℝ)
    (ω : Ω) : Fin m → ℂ := fun q ↦ ∑ t ∈ Finset.Icc (1 : ℤ) (N : ℤ),
      y (fun _ ↦ t) ω q * Complex.exp (-Complex.I * (((t : ℝ) * θ 0 : ℝ) : ℂ))
theorem complexSampleDFT_def (y : (Fin 1 → ℤ) → Ω → Fin m → ℂ) (N : ℕ) (θ : Fin 1 → ℝ) (ω : Ω) :
    complexSampleDFT y N θ ω = fun q ↦ ∑ t ∈ Finset.Icc (1 : ℤ) (N : ℤ),
      y (fun _ ↦ t) ω q * Complex.exp (-Complex.I * (((t : ℝ) * θ 0 : ℝ) : ℂ)) := rfl
@[simp, grind =]
theorem complexSampleDFT_apply (y : (Fin 1 → ℤ) → Ω → Fin m → ℂ) (N : ℕ) (θ : Fin 1 → ℝ) (ω : Ω)
    (q : Fin m) : complexSampleDFT y N θ ω q = ∑ t ∈ Finset.Icc (1 : ℤ) (N : ℤ),
      y (fun _ ↦ t) ω q * Complex.exp (-Complex.I * (((t : ℝ) * θ 0 : ℝ) : ℂ)) := rfl

/-- Finite-sample DFT vector `q ↦ ∑_{t = 1}^N y_q(t) e^{-i t θ_0}` of a 1D real signal `y`. -/
noncomputable def realSampleDFT (y : (Fin 1 → ℤ) → Ω → Fin m → ℝ) (N : ℕ) (θ : Fin 1 → ℝ)
    (ω : Ω) : Fin m → ℂ := fun q ↦ ∑ t ∈ Finset.Icc (1 : ℤ) (N : ℤ),
      (y (fun _ ↦ t) ω q : ℂ) * Complex.exp (-Complex.I * (((t : ℝ) * θ 0 : ℝ) : ℂ))
theorem realSampleDFT_def (y : (Fin 1 → ℤ) → Ω → Fin m → ℝ) (N : ℕ) (θ : Fin 1 → ℝ) (ω : Ω) :
    realSampleDFT y N θ ω = fun q ↦ ∑ t ∈ Finset.Icc (1 : ℤ) (N : ℤ),
      (y (fun _ ↦ t) ω q : ℂ) * Complex.exp (-Complex.I * (((t : ℝ) * θ 0 : ℝ) : ℂ)) := rfl
@[simp, grind =]
theorem realSampleDFT_apply (y : (Fin 1 → ℤ) → Ω → Fin m → ℝ) (N : ℕ) (θ : Fin 1 → ℝ) (ω : Ω)
    (q : Fin m) : realSampleDFT y N θ ω q = ∑ t ∈ Finset.Icc (1 : ℤ) (N : ℤ),
      (y (fun _ ↦ t) ω q : ℂ) * Complex.exp (-Complex.I * (((t : ℝ) * θ 0 : ℝ) : ℂ)) := rfl

/-- Embedding a 1D real signal into `ℂ` identifies `complexSampleDFT` with `realSampleDFT`. -/
@[simp]
theorem complexSampleDFT_ofReal (y : (Fin 1 → ℤ) → Ω → Fin m → ℝ) (N : ℕ) (θ : Fin 1 → ℝ)
    (ω : Ω) : complexSampleDFT (fun t ω' q ↦ (y t ω' q : ℂ)) N θ ω = realSampleDFT y N θ ω := rfl

/-- For `d = 1` and `1 ≤ N`, the unwindowed (`n = N - 1`) complex biased periodogram factors as
`N⁻¹` times the rank-one Hermitian outer product of `complexSampleDFT y N θ ω` with itself. -/
theorem complexBiasedPeriodogram_sub_one_eq_outer (y : (Fin 1 → ℤ) → Ω → Fin m → ℂ) {N : ℕ}
    (hN : 1 ≤ N) (θ : Fin 1 → ℝ) (ω : Ω) :
    complexBiasedPeriodogram y (N - 1) N θ ω = (N : ℂ)⁻¹ • Matrix.of fun q z ↦
      complexSampleDFT y N θ ω q * conj (complexSampleDFT y N θ ω z) := by
  ext q z
  simp only [complexBiasedPeriodogram_apply, complexBiasedSampleCov_apply, pow_one,
    Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, complexSampleDFT_apply]
  have hlhs : (∑ k ∈ lambdaBox 1 (N - 1), fourierPhase k θ *
        ((N : ℂ)⁻¹ * ∑ t ∈ xiSet 1 N k, y (t + k) ω q * conj (y t ω z))) =
      (N : ℂ)⁻¹ * ∑ p ∈ (lambdaBox 1 (N - 1)).sigma (xiSet 1 N),
        fourierPhase p.1 θ * (y (p.2 + p.1) ω q * conj (y p.2 ω z)) := by
    rw [Finset.sum_sigma, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by dsimp; rw [mul_left_comm, Finset.mul_sum]
  have hrhs : (∑ t ∈ Finset.Icc (1 : ℤ) (N : ℤ),
        y (fun _ ↦ t) ω q * Complex.exp (-Complex.I * (((t : ℝ) * θ 0 : ℝ) : ℂ))) *
      conj (∑ u ∈ Finset.Icc (1 : ℤ) (N : ℤ),
        y (fun _ ↦ u) ω z * Complex.exp (-Complex.I * (((u : ℝ) * θ 0 : ℝ) : ℂ))) =
      ∑ b ∈ Finset.Icc (1 : ℤ) (N : ℤ) ×ˢ Finset.Icc (1 : ℤ) (N : ℤ),
        (y (fun _ ↦ b.1) ω q * Complex.exp (-Complex.I * (((b.1 : ℝ) * θ 0 : ℝ) : ℂ))) *
          conj (y (fun _ ↦ b.2) ω z *
            Complex.exp (-Complex.I * (((b.2 : ℝ) * θ 0 : ℝ) : ℂ))) := by
    rw [map_sum, Finset.sum_mul_sum, Finset.sum_product]
  change (∑ k ∈ lambdaBox 1 (N - 1), fourierPhase k θ *
    ((N : ℂ)⁻¹ * ∑ t ∈ xiSet 1 N k, y (t + k) ω q * conj (y t ω z))) = _
  rw [hlhs, hrhs]; congr 1
  refine Finset.sum_bij (fun p _ ↦ (p.2 0 + p.1 0, p.2 0)) ?_ ?_ ?_ ?_
  · intro p hp
    rcases Finset.mem_sigma.mp hp with ⟨_, hs⟩
    rcases mem_xiSet_iff_both_in_box.mp hs with ⟨hs1, hs2⟩
    exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr (hs2 0), Finset.mem_Icc.mpr (hs1 0)⟩
  · rintro ⟨k₁, s₁⟩ _ ⟨k₂, s₂⟩ _ h
    dsimp at h; rcases Prod.mk.inj h with ⟨hadd, hs0⟩
    have hs : s₁ = s₂ := by ext i; rw [Subsingleton.elim i 0, hs0]
    have hk : k₁ = k₂ := by ext i; rw [Subsingleton.elim i 0]; omega
    subst hs hk; rfl
  · intro b hb
    rcases Finset.mem_product.mp hb with ⟨ht, hu⟩
    rcases Finset.mem_Icc.mp ht with ⟨ht1, ht2⟩
    rcases Finset.mem_Icc.mp hu with ⟨hu1, hu2⟩
    refine ⟨⟨fun _ ↦ b.1 - b.2, fun _ ↦ b.2⟩, Finset.mem_sigma.mpr ⟨?_, ?_⟩, ?_⟩
    · rw [mem_lambdaBox]; intro _; rw [Nat.cast_sub hN]; dsimp; omega
    · rw [mem_xiSet_iff_both_in_box]
      exact ⟨fun _ ↦ ⟨hu1, hu2⟩, fun _ ↦ by dsimp; omega⟩
    · exact Prod.ext (add_sub_cancel b.2 b.1) rfl
  · intro p _
    have hp2 : (fun _ : Fin 1 ↦ p.2 0) = p.2 := by ext i; rw [Subsingleton.elim i 0]
    have hp12 : (fun _ : Fin 1 ↦ p.2 0 + p.1 0) = p.2 + p.1 := by
      ext i; rw [Subsingleton.elim i 0, Pi.add_apply]
    dsimp [fourierPhase]; rw [hp2, hp12]
    simp only [Fin.sum_univ_one, map_mul, ← Complex.exp_conj, map_neg, Complex.conj_I,
      Complex.conj_ofReal]
    rw [mul_mul_mul_comm, ← Complex.exp_add]
    have hexp : -Complex.I * (((p.2 0 + p.1 0 : ℤ) : ℝ) * θ 0 : ℝ) +
        (- -Complex.I) * (((p.2 0 : ℝ) * θ 0 : ℝ) : ℂ) =
        -Complex.I * (((p.1 0 : ℝ) * θ 0 : ℝ) : ℂ) := by push_cast; ring
    rw [hexp]; ring

/-- For `d = 1` and `1 ≤ N`, the unwindowed (`n = N - 1`) real biased periodogram factors as
`N⁻¹` times the rank-one Hermitian outer product of `realSampleDFT y N θ ω` with itself. -/
theorem realBiasedPeriodogram_sub_one_eq_outer (y : (Fin 1 → ℤ) → Ω → Fin m → ℝ) {N : ℕ}
    (hN : 1 ≤ N) (θ : Fin 1 → ℝ) (ω : Ω) :
    realBiasedPeriodogram y (N - 1) N θ ω = (N : ℂ)⁻¹ • Matrix.of fun q z ↦
      realSampleDFT y N θ ω q * conj (realSampleDFT y N θ ω z) := by
  rw [← complexBiasedPeriodogram_ofReal, complexBiasedPeriodogram_sub_one_eq_outer _ hN θ ω,
    complexSampleDFT_ofReal]

private lemma det_smul_outer_eq_zero (hm : 2 ≤ m) (c : ℂ) (v w : Fin m → ℂ) :
    (c • Matrix.of fun q z ↦ v q * w z).det = 0 := by
  let M : Matrix (Fin m) (Fin m) ℂ := Matrix.of fun q z ↦ v q * w z
  change (c • M).det = 0; rw [Matrix.det_smul, Fintype.card_fin]
  suffices hM : M.det = 0 by rw [hM, mul_zero]
  let i₀ : Fin m := ⟨0, by omega⟩
  let i₁ : Fin m := ⟨1, by omega⟩
  by_cases hv0 : v i₀ = 0
  · exact Matrix.det_eq_zero_of_row_eq_zero i₀ fun z ↦ by simp [M, hv0]
  · rw [← Matrix.det_updateRow_add_smul_self M (by simp [i₀, i₁] : i₁ ≠ i₀) (-(v i₁ / v i₀))]
    refine Matrix.det_eq_zero_of_row_eq_zero i₁ fun z ↦ ?_
    simp only [Matrix.updateRow_self, Pi.add_apply, Pi.smul_apply, smul_eq_mul, M, Matrix.of_apply]
    field_simp [hv0]; ring

/-- Whenever `2 ≤ m` and `1 ≤ N`, the unwindowed (`n = N - 1`) 1D complex biased periodogram is
singular (`det = 0`) at every `(θ, ω)`. -/
theorem det_complexBiasedPeriodogram_sub_one_eq_zero (hm : 2 ≤ m)
    (y : (Fin 1 → ℤ) → Ω → Fin m → ℂ) {N : ℕ} (hN : 1 ≤ N) (θ : Fin 1 → ℝ) (ω : Ω) :
    (complexBiasedPeriodogram y (N - 1) N θ ω).det = 0 := by
  rw [complexBiasedPeriodogram_sub_one_eq_outer y hN θ ω]
  exact det_smul_outer_eq_zero hm _ _ _

/-- Whenever `2 ≤ m` and `1 ≤ N`, the unwindowed (`n = N - 1`) 1D real biased periodogram is
singular (`det = 0`) at every `(θ, ω)`. -/
theorem det_realBiasedPeriodogram_sub_one_eq_zero (hm : 2 ≤ m)
    (y : (Fin 1 → ℤ) → Ω → Fin m → ℝ) {N : ℕ} (hN : 1 ≤ N) (θ : Fin 1 → ℝ) (ω : Ω) :
    (realBiasedPeriodogram y (N - 1) N θ ω).det = 0 := by
  rw [← complexBiasedPeriodogram_ofReal]
  exact det_complexBiasedPeriodogram_sub_one_eq_zero hm _ hN θ ω

end Unwindowed1D

/-! ### 4. General Uniform Mean-Square Consistency Reduction Engine -/

section ConsistencyHelpers

private lemma norm_fourierPhase {d : ℕ} (k : Fin d → ℤ) (θ : Fin d → ℝ) :
    ‖fourierPhase k θ‖ = 1 := by
  dsimp [fourierPhase]
  rw [show -Complex.I * ((∑ j : Fin d, (k j : ℝ) * θ j : ℝ) : ℂ) =
      ((-(∑ j : Fin d, (k j : ℝ) * θ j) : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

/-- Frequency-independent radial error envelope upper bound for any `ℓ¹`-summable Fourier series
`∑' k, fourierPhase k θ • R k` and truncated approximation `∑ k ∈ lambdaBox d n, ... • A k`. -/
theorem norm_spectrum_sub_truncated_le {d m n : ℕ}
    {R : (Fin d → ℤ) → Matrix (Fin m) (Fin m) ℂ} (hR : Summable fun k ↦ ‖R k‖)
    (A : (Fin d → ℤ) → Matrix (Fin m) (Fin m) ℂ) (θ : Fin d → ℝ) :
    ‖(∑' k : Fin d → ℤ,
        Complex.exp (-Complex.I * ((∑ j : Fin d, (k j : ℝ) * θ j : ℝ) : ℂ)) • R k) -
      ∑ k ∈ lambdaBox d n,
        Complex.exp (-Complex.I * ((∑ j : Fin d, (k j : ℝ) * θ j : ℝ) : ℂ)) • A k‖ ≤
      (∑ k ∈ lambdaBox d n, ‖R k - A k‖) +
        ∑' k : Fin d → ℤ, if k ∈ lambdaBox d n then 0 else ‖R k‖ := by
  have hc_norm (k : Fin d → ℤ) : ‖fourierPhase k θ‖ = 1 := norm_fourierPhase k θ
  have hsum_cR : Summable fun k ↦ fourierPhase k θ • R k :=
    Summable.of_norm_bounded hR fun k ↦ by rw [norm_smul, hc_norm, one_mul]
  rw [(hsum_cR.sum_add_tsum_compl (s := lambdaBox d n)).symm, add_sub_right_comm,
    ← Finset.sum_sub_distrib,
    Finset.sum_congr rfl fun k _ ↦ (smul_sub (fourierPhase k θ) (R k) (A k)).symm]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ by rw [norm_smul, hc_norm, one_mul])
  · have hsub_sum : Summable fun k : ((lambdaBox d n : Set (Fin d → ℤ))ᶜ : Set (Fin d → ℤ)) ↦
        ‖fourierPhase k.1 θ • R k.1‖ := by
      simpa only [Function.comp_def, norm_smul, hc_norm, one_mul] using hR.subtype _
    refine (norm_tsum_le_tsum_norm hsub_sum).trans_eq ?_
    simp_rw [norm_smul, hc_norm, one_mul]
    rw [← tsum_subtype_eq_of_support_subset (s := ((lambdaBox d n : Set (Fin d → ℤ))ᶜ))]
    · exact tsum_congr fun k ↦ by have hnk : k.1 ∉ lambdaBox d n := k.2; simp [hnk]
    · intro k hk
      simp only [Function.mem_support, ne_eq, Set.mem_compl_iff, Finset.mem_coe] at hk ⊢
      exact fun hmem ↦ hk (by simp [hmem])

private lemma integral_le_of_nonneg_of_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {g H : Ω → ℝ} (hg0 : ∀ ω, 0 ≤ g ω) (hle : ∀ ω, g ω ≤ H ω) (hInt : Integrable H P) :
    ∫ ω, g ω ∂P ≤ ∫ ω, H ω ∂P := by
  by_cases hg : Integrable g P
  · exact integral_mono hg hInt hle
  · rw [integral_undef hg]; exact integral_nonneg fun ω ↦ (hg0 ω).trans (hle ω)

private lemma integral_sum_sq_le_sq_sum_sqrt {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {s : Finset ι} {Y : ι → Ω → ℝ} (hnn : ∀ k ∈ s, ∀ ω, 0 ≤ Y k ω)
    (hLp : ∀ k ∈ s, MemLp (Y k) 2 P) :
    ∫ ω, (∑ k ∈ s, Y k ω) ^ 2 ∂P ≤ (∑ k ∈ s, Real.sqrt (∫ ω, (Y k ω) ^ 2 ∂P)) ^ 2 := by
  simp_rw [show ∀ ω, (∑ k ∈ s, Y k ω) ^ 2 = ∑ k ∈ s, ∑ j ∈ s, Y k ω * Y j ω from
    fun _ ↦ by rw [sq, Finset.sum_mul_sum]]
  have hint_pair : ∀ k ∈ s, ∀ j ∈ s, Integrable (fun ω ↦ Y k ω * Y j ω) P :=
    fun k hk j hj ↦ (hLp k hk).integrable_mul (hLp j hj)
  rw [integral_finsetSum s (fun k hk ↦ integrable_finsetSum s fun j hj ↦ hint_pair k hk j hj),
    Finset.sum_congr rfl fun k hk ↦ integral_finsetSum s fun j hj ↦ hint_pair k hk j hj,
    sq, Finset.sum_mul_sum]
  refine Finset.sum_le_sum fun k hk ↦ Finset.sum_le_sum fun j hj ↦ ?_
  have hconj : Real.HolderConjugate 2 2 := by rw [Real.holderConjugate_iff]; norm_num
  have hof2 : ENNReal.ofReal 2 = (2 : ℝ≥0∞) := by norm_num
  have hcs := integral_mul_norm_le_Lp_mul_Lq hconj (hof2.symm ▸ hLp k hk) (hof2.symm ▸ hLp j hj)
  simp_rw [show ∀ ω, ‖Y k ω‖ * ‖Y j ω‖ = Y k ω * Y j ω from fun ω ↦ by
      rw [Real.norm_of_nonneg (hnn k hk ω), Real.norm_of_nonneg (hnn j hj ω)],
    show ∀ ω, ‖Y k ω‖ ^ (2 : ℝ) = (Y k ω) ^ 2 from fun ω ↦ by
      rw [Real.norm_of_nonneg (hnn k hk ω), Real.rpow_two],
    show ∀ ω, ‖Y j ω‖ ^ (2 : ℝ) = (Y j ω) ^ 2 from fun ω ↦ by
      rw [Real.norm_of_nonneg (hnn j hj ω), Real.rpow_two],
    ← Real.sqrt_eq_rpow] at hcs
  exact hcs

private lemma sqrt_sq_add_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a ^ 2 + b) ≤ a + Real.sqrt b :=
  Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [Real.sq_sqrt hb, Real.sqrt_nonneg b]⟩

end ConsistencyHelpers

section ConsistencyEngine
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {d m : ℕ}
  {f : ℕ → ℕ} {R : (Fin d → ℤ) → Matrix (Fin m) (Fin m) ℂ}
  {Rhat : ℕ → (Fin d → ℤ) → Ω → Matrix (Fin m) (Fin m) ℂ}

private lemma tendsto_envelope_sq_of_sum_sqrt_tendsto (hf : IsAdmissibleTruncation f)
    (hR : Summable fun k ↦ ‖R k‖)
    (hLp : ∀ N k, k ∈ lambdaBox d (f N) → MemLp (fun ω ↦ ‖R k - Rhat N k ω‖) 2 P)
    (hS : Tendsto (fun N ↦
      ∑ k ∈ lambdaBox d (f N), Real.sqrt (∫ ω, ‖R k - Rhat N k ω‖ ^ 2 ∂P)) atTop (𝓝 0)) :
    Tendsto (fun N ↦ ∫ ω,
      (∑ k ∈ lambdaBox d (f N), ‖R k - Rhat N k ω‖ +
        ∑' k : Fin d → ℤ, if k ∈ lambdaBox d (f N) then 0 else ‖R k‖) ^ 2 ∂P)
      atTop (𝓝 0) := by
  let b : ℕ → ℝ := fun N ↦ ∑' k : Fin d → ℤ, if k ∈ lambdaBox d (f N) then 0 else ‖R k‖
  have hb : Tendsto b atTop (𝓝 0) :=
    hf.tendsto_lambdaBox_sum_tail_zero (fun k ↦ norm_nonneg (R k)) hR
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using ((hS.pow 2).const_mul 2).add ((hb.pow 2).const_mul 2)) ?_ ?_
  · filter_upwards with N; exact integral_nonneg fun _ ↦ sq_nonneg _
  · filter_upwards with N
    let S1 : Ω → ℝ := fun ω ↦ ∑ k ∈ lambdaBox d (f N), ‖R k - Rhat N k ω‖
    have hS1Lp : MemLp S1 2 P := memLp_finsetSum (lambdaBox d (f N)) fun k hk ↦ hLp N k hk
    have hle1 : ∫ ω, (S1 ω + b N) ^ 2 ∂P ≤ 2 * ∫ ω, (S1 ω) ^ 2 ∂P + 2 * (b N) ^ 2 := by
      calc ∫ ω, (S1 ω + b N) ^ 2 ∂P
          ≤ ∫ ω, (2 * (S1 ω) ^ 2 + 2 * (b N) ^ 2) ∂P :=
            integral_mono (hS1Lp.add (memLp_const (b N))).integrable_sq
              ((hS1Lp.integrable_sq.const_mul 2).add (integrable_const _))
              fun ω ↦ by nlinarith [sq_nonneg (S1 ω - b N)]
        _ = 2 * ∫ ω, (S1 ω) ^ 2 ∂P + 2 * (b N) ^ 2 := by
            rw [integral_add (hS1Lp.integrable_sq.const_mul 2) (integrable_const _),
              integral_const_mul, integral_const, probReal_univ, one_smul]
    linarith [integral_sum_sq_le_sq_sum_sqrt (fun _ _ _ ↦ norm_nonneg _) (fun k hk ↦ hLp N k hk)]

/-- If the frequency-independent radial error envelope has mean square converging to `0` as
`N → ∞`, then the mean-square spectral error converges to `0` uniformly over all frequencies
`θ : Fin d → ℝ`. -/
theorem tendstoUniformly_mse_of_envelope_tendsto (hR : Summable fun k ↦ ‖R k‖)
    (hLp : ∀ N k, k ∈ lambdaBox d (f N) → MemLp (fun ω ↦ ‖R k - Rhat N k ω‖) 2 P)
    (henv : Tendsto (fun N ↦ ∫ ω,
      (∑ k ∈ lambdaBox d (f N), ‖R k - Rhat N k ω‖ +
        ∑' k : Fin d → ℤ, if k ∈ lambdaBox d (f N) then 0 else ‖R k‖) ^ 2 ∂P)
      atTop (𝓝 0)) :
    TendstoUniformly (fun N (θ : Fin d → ℝ) ↦ ∫ ω,
      ‖(∑' k : Fin d → ℤ,
          Complex.exp (-Complex.I * ((∑ j : Fin d, (k j : ℝ) * θ j : ℝ) : ℂ)) • R k) -
        ∑ k ∈ lambdaBox d (f N),
          Complex.exp (-Complex.I * ((∑ j : Fin d, (k j : ℝ) * θ j : ℝ) : ℂ)) • Rhat N k ω‖ ^ 2 ∂P)
      0 atTop := by
  rw [Metric.tendstoUniformly_iff]; intro ε hε
  filter_upwards [henv.eventually (gt_mem_nhds hε)] with N hN θ
  have hEnvLp : MemLp (fun ω ↦ ∑ k ∈ lambdaBox d (f N), ‖R k - Rhat N k ω‖ +
      ∑' k : Fin d → ℤ, if k ∈ lambdaBox d (f N) then 0 else ‖R k‖) 2 P :=
    (memLp_finsetSum (lambdaBox d (f N)) fun k hk ↦ hLp N k hk).add (memLp_const _)
  have hnn : 0 ≤ ∫ ω, ‖(∑' k, fourierPhase k θ • R k) -
      ∑ k ∈ lambdaBox d (f N), fourierPhase k θ • Rhat N k ω‖ ^ 2 ∂P :=
    integral_nonneg fun _ ↦ sq_nonneg _
  have hle := integral_le_of_nonneg_of_le (fun _ ↦ sq_nonneg _)
    (fun ω ↦ pow_le_pow_left₀ (norm_nonneg _)
      (norm_spectrum_sub_truncated_le hR (fun k ↦ Rhat N k ω) θ) 2) hEnvLp.integrable_sq
  change dist ((0 : (Fin d → ℝ) → ℝ) θ)
    (∫ ω, ‖(∑' k, fourierPhase k θ • R k) -
      ∑ k ∈ lambdaBox d (f N), fourierPhase k θ • Rhat N k ω‖ ^ 2 ∂P) < ε
  rw [Pi.zero_apply, Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg hnn]
  exact hle.trans_lt hN

/-- Under an unbiased-type lag error bound `𝔼‖R_k - Rhat_{N,k}‖² ≤ C / lagCount d N k` for
`k ∈ lambdaBox d (f N)` and `f N < N`, the mean square of the frequency-independent radial error
envelope converges to `0` as `N → ∞`. -/
theorem tendsto_unbiased_envelope_sq_of_lag_bound (hd : 0 < d) (hf : IsAdmissibleTruncation f)
    (hR : Summable fun k ↦ ‖R k‖)
    (hLp : ∀ N k, k ∈ lambdaBox d (f N) → MemLp (fun ω ↦ ‖R k - Rhat N k ω‖) 2 P)
    (hbound : ∃ C ≥ 0, ∀ N k, k ∈ lambdaBox d (f N) → f N < N →
      ∫ ω, ‖R k - Rhat N k ω‖ ^ 2 ∂P ≤ C / (lagCount d N k : ℝ)) :
    Tendsto (fun N ↦ ∫ ω,
      (∑ k ∈ lambdaBox d (f N), ‖R k - Rhat N k ω‖ +
        ∑' k : Fin d → ℤ, if k ∈ lambdaBox d (f N) then 0 else ‖R k‖) ^ 2 ∂P)
      atTop (𝓝 0) := by
  rcases hbound with ⟨C, hC0, hC⟩
  refine tendsto_envelope_sq_of_sum_sqrt_tendsto hf hR hLp ?_
  have hlim : Tendsto (fun N ↦
      Real.sqrt (C * (((2 * (f N : ℝ) + 1) ^ (2 * d)) / ((N : ℝ) - (f N : ℝ)) ^ d)))
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp
      (by simpa using (hf.tendsto_card_lambdaBox_sq_div_sub_pow hd).const_mul C)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · filter_upwards with N; exact Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _
  · filter_upwards [hf.eventually_lt] with N hlt
    have hsub_pos : (0 : ℝ) < (N : ℝ) - (f N : ℝ) := sub_pos.mpr (Nat.cast_lt.mpr hlt)
    have hterm : ∀ k ∈ lambdaBox d (f N),
        Real.sqrt (∫ ω, ‖R k - Rhat N k ω‖ ^ 2 ∂P) ≤
          Real.sqrt (C / ((N : ℝ) - (f N : ℝ)) ^ d) := fun k hk ↦ by
      refine Real.sqrt_le_sqrt ((hC N k hk hlt).trans ?_)
      have hcast : ((N - f N : ℕ) : ℝ) ^ d ≤ (lagCount d N k : ℝ) := by
        exact_mod_cast pow_sub_le_lagCount (N := N) hk
      rw [Nat.cast_sub hlt.le] at hcast
      exact div_le_div_of_nonneg_left hC0 (pow_pos hsub_pos d) hcast
    calc ∑ k ∈ lambdaBox d (f N), Real.sqrt (∫ ω, ‖R k - Rhat N k ω‖ ^ 2 ∂P)
        ≤ ∑ _k ∈ lambdaBox d (f N), Real.sqrt (C / ((N : ℝ) - (f N : ℝ)) ^ d) :=
          Finset.sum_le_sum hterm
      _ = ((2 * (f N : ℝ) + 1) ^ d) * Real.sqrt (C / ((N : ℝ) - (f N : ℝ)) ^ d) := by
          simp [card_lambdaBox]
      _ = Real.sqrt (C * (((2 * (f N : ℝ) + 1) ^ (2 * d)) / ((N : ℝ) - (f N : ℝ)) ^ d)) := by
          rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (2 * (f N : ℝ) + 1) ^ d),
            ← Real.sqrt_mul (sq_nonneg _), ← pow_mul, mul_comm d 2]
          congr 1; ring

/-- Under an unbiased-type lag error bound `𝔼‖R_k - Rhat_{N,k}‖² ≤ C / lagCount d N k`, the
mean-square spectral error converges to `0` uniformly on `torusCube d`. -/
theorem tendsto_unbiased_mse_of_lag_bound (hd : 0 < d) (hf : IsAdmissibleTruncation f)
    (hR : Summable fun k ↦ ‖R k‖)
    (hLp : ∀ N k, k ∈ lambdaBox d (f N) → MemLp (fun ω ↦ ‖R k - Rhat N k ω‖) 2 P)
    (hbound : ∃ C ≥ 0, ∀ N k, k ∈ lambdaBox d (f N) → f N < N →
      ∫ ω, ‖R k - Rhat N k ω‖ ^ 2 ∂P ≤ C / (lagCount d N k : ℝ)) :
    TendstoUniformlyOn (fun N θ ↦ ∫ ω,
      ‖(∑' k : Fin d → ℤ,
          Complex.exp (-Complex.I * ((∑ j : Fin d, (k j : ℝ) * θ j : ℝ) : ℂ)) • R k) -
        ∑ k ∈ lambdaBox d (f N),
          Complex.exp (-Complex.I * ((∑ j : Fin d, (k j : ℝ) * θ j : ℝ) : ℂ)) • Rhat N k ω‖ ^ 2 ∂P)
      0 atTop (torusCube d) :=
  (tendstoUniformly_mse_of_envelope_tendsto hR hLp
    (tendsto_unbiased_envelope_sq_of_lag_bound hd hf hR hLp hbound)).tendstoUniformlyOn

/-- Under a biased-type lag error bound
`𝔼‖R_k - Rhat_{N,k}‖² ≤ (1 - lagCount d N k / N ^ d)² * ‖R_k‖² + C / N ^ d` for `0 < N`,
`k ∈ lambdaBox d (f N)`, and `f N ≤ N`, the mean square of the frequency-independent radial error
envelope converges to `0` as `N → ∞`. -/
theorem tendsto_biased_envelope_sq_of_lag_bound (hd : 0 < d) (hf : IsAdmissibleTruncation f)
    (hR : Summable fun k ↦ ‖R k‖)
    (hLp : ∀ N k, k ∈ lambdaBox d (f N) → MemLp (fun ω ↦ ‖R k - Rhat N k ω‖) 2 P)
    (hbound : ∃ C ≥ 0, ∀ N k, 0 < N → k ∈ lambdaBox d (f N) → f N ≤ N →
      ∫ ω, ‖R k - Rhat N k ω‖ ^ 2 ∂P ≤
        (1 - (lagCount d N k : ℝ) / (N : ℝ) ^ d) ^ 2 * ‖R k‖ ^ 2 + C / (N : ℝ) ^ d) :
    Tendsto (fun N ↦ ∫ ω,
      (∑ k ∈ lambdaBox d (f N), ‖R k - Rhat N k ω‖ +
        ∑' k : Fin d → ℤ, if k ∈ lambdaBox d (f N) then 0 else ‖R k‖) ^ 2 ∂P)
      atTop (𝓝 0) := by
  rcases hbound with ⟨C, hC0, hC⟩
  refine tendsto_envelope_sq_of_sum_sqrt_tendsto hf hR hLp ?_
  let B : ℕ → ℝ := fun N ↦
    ∑ j ∈ Finset.Icc 1 d, (Nat.choose d j : ℝ) * ((f N : ℝ) / (N : ℝ)) ^ j
  have hbias_lim : Tendsto (fun N ↦ B N * ∑ k ∈ lambdaBox d (f N), ‖R k‖) atTop (𝓝 0) := by
    simpa only [zero_mul] using (tendsto_binomial_tail_zero d hf.tendsto_div_zero).mul
      (hf.tendsto_lambdaBox_sum (fun k ↦ norm_nonneg (R k)) hR)
  have hvar_lim : Tendsto (fun N ↦
      Real.sqrt (C * (((2 * (f N : ℝ) + 1) ^ (2 * d)) / (N : ℝ) ^ d))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp
      (by simpa using (hf.tendsto_card_lambdaBox_sq_div_pow hd).const_mul C)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using hbias_lim.add hvar_lim) ?_ ?_
  · filter_upwards with N; exact Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _
  · filter_upwards [hf.eventually_lt, eventually_gt_atTop 0] with N hlt hNpos
    have hterm : ∀ k ∈ lambdaBox d (f N),
        Real.sqrt (∫ ω, ‖R k - Rhat N k ω‖ ^ 2 ∂P) ≤
          B N * ‖R k‖ + Real.sqrt (C / (N : ℝ) ^ d) := fun k hk ↦ by
      have hlag_le : (lagCount d N k : ℝ) ≤ (N : ℝ) ^ d := by exact_mod_cast lagCount_le_pow d N k
      have h1_nonneg : 0 ≤ 1 - (lagCount d N k : ℝ) / (N : ℝ) ^ d :=
        sub_nonneg.mpr (div_le_one_of_le₀ hlag_le (by positivity))
      have h1_le_B := one_sub_lagCount_div_le_sum_choose hNpos hlt.le hk
      calc Real.sqrt (∫ ω, ‖R k - Rhat N k ω‖ ^ 2 ∂P)
          ≤ Real.sqrt (((1 - (lagCount d N k : ℝ) / (N : ℝ) ^ d) * ‖R k‖) ^ 2 +
              C / (N : ℝ) ^ d) :=
            Real.sqrt_le_sqrt ((hC N k hNpos hk hlt.le).trans_eq (by rw [mul_pow]))
        _ ≤ (1 - (lagCount d N k : ℝ) / (N : ℝ) ^ d) * ‖R k‖ + Real.sqrt (C / (N : ℝ) ^ d) :=
            sqrt_sq_add_le (mul_nonneg h1_nonneg (norm_nonneg _)) (by positivity)
        _ ≤ B N * ‖R k‖ + Real.sqrt (C / (N : ℝ) ^ d) := by
            linarith [mul_le_mul_of_nonneg_right h1_le_B (norm_nonneg (R k))]
    calc ∑ k ∈ lambdaBox d (f N), Real.sqrt (∫ ω, ‖R k - Rhat N k ω‖ ^ 2 ∂P)
        ≤ ∑ k ∈ lambdaBox d (f N), (B N * ‖R k‖ + Real.sqrt (C / (N : ℝ) ^ d)) :=
          Finset.sum_le_sum hterm
      _ = B N * (∑ k ∈ lambdaBox d (f N), ‖R k‖) +
            ((2 * (f N : ℝ) + 1) ^ d) * Real.sqrt (C / (N : ℝ) ^ d) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]; simp [card_lambdaBox]
      _ = B N * (∑ k ∈ lambdaBox d (f N), ‖R k‖) +
            Real.sqrt (C * (((2 * (f N : ℝ) + 1) ^ (2 * d)) / (N : ℝ) ^ d)) := by
          congr 1
          rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (2 * (f N : ℝ) + 1) ^ d),
            ← Real.sqrt_mul (sq_nonneg _), ← pow_mul, mul_comm d 2]
          congr 1; ring

/-- Under a biased-type lag error bound
`𝔼‖R_k - Rhat_{N,k}‖² ≤ (1 - lagCount d N k / N ^ d)² * ‖R_k‖² + C / N ^ d`, the mean-square
spectral error converges to `0` uniformly on `torusCube d`. -/
theorem tendsto_biased_mse_of_lag_bound (hd : 0 < d) (hf : IsAdmissibleTruncation f)
    (hR : Summable fun k ↦ ‖R k‖)
    (hLp : ∀ N k, k ∈ lambdaBox d (f N) → MemLp (fun ω ↦ ‖R k - Rhat N k ω‖) 2 P)
    (hbound : ∃ C ≥ 0, ∀ N k, 0 < N → k ∈ lambdaBox d (f N) → f N ≤ N →
      ∫ ω, ‖R k - Rhat N k ω‖ ^ 2 ∂P ≤
        (1 - (lagCount d N k : ℝ) / (N : ℝ) ^ d) ^ 2 * ‖R k‖ ^ 2 + C / (N : ℝ) ^ d) :
    TendstoUniformlyOn (fun N θ ↦ ∫ ω,
      ‖(∑' k : Fin d → ℤ,
          Complex.exp (-Complex.I * ((∑ j : Fin d, (k j : ℝ) * θ j : ℝ) : ℂ)) • R k) -
        ∑ k ∈ lambdaBox d (f N),
          Complex.exp (-Complex.I * ((∑ j : Fin d, (k j : ℝ) * θ j : ℝ) : ℂ)) • Rhat N k ω‖ ^ 2 ∂P)
      0 atTop (torusCube d) :=
  (tendstoUniformly_mse_of_envelope_tendsto hR hLp
    (tendsto_biased_envelope_sq_of_lag_bound hd hf hR hLp hbound)).tendstoUniformlyOn

/-- Quantitative finite-sample mean-square bound on the frequency-independent radial error envelope
under an unbiased-type lag error bound `𝔼‖R_k - A_k‖² ≤ C / lagCount d N k` (`n < N`). -/
theorem integral_unbiased_envelope_sq_le {n N : ℕ} {C : ℝ} (hC0 : 0 ≤ C) (hnN : n < N)
    {A : (Fin d → ℤ) → Ω → Matrix (Fin m) (Fin m) ℂ}
    (hLp : ∀ k ∈ lambdaBox d n, MemLp (fun ω ↦ ‖R k - A k ω‖) 2 P)
    (hbound : ∀ k ∈ lambdaBox d n,
      ∫ ω, ‖R k - A k ω‖ ^ 2 ∂P ≤ C / (lagCount d N k : ℝ)) :
    ∫ ω, (∑ k ∈ lambdaBox d n, ‖R k - A k ω‖ +
      ∑' k : Fin d → ℤ, if k ∈ lambdaBox d n then 0 else ‖R k‖) ^ 2 ∂P ≤
      2 * C * (((2 * (n : ℝ) + 1) ^ (2 * d)) / ((N : ℝ) - (n : ℝ)) ^ d) +
        2 * (∑' k : Fin d → ℤ, if k ∈ lambdaBox d n then 0 else ‖R k‖) ^ 2 := by
  let b : ℝ := ∑' k : Fin d → ℤ, if k ∈ lambdaBox d n then 0 else ‖R k‖
  let S1 : Ω → ℝ := fun ω ↦ ∑ k ∈ lambdaBox d n, ‖R k - A k ω‖
  have hS1Lp : MemLp S1 2 P := memLp_finsetSum (lambdaBox d n) hLp
  have hle1 : ∫ ω, (S1 ω + b) ^ 2 ∂P ≤ 2 * ∫ ω, (S1 ω) ^ 2 ∂P + 2 * b ^ 2 := by
    calc ∫ ω, (S1 ω + b) ^ 2 ∂P
        ≤ ∫ ω, (2 * (S1 ω) ^ 2 + 2 * b ^ 2) ∂P :=
          integral_mono (hS1Lp.add (memLp_const b)).integrable_sq
            ((hS1Lp.integrable_sq.const_mul 2).add (integrable_const _))
            fun ω ↦ by nlinarith [sq_nonneg (S1 ω - b)]
      _ = 2 * ∫ ω, (S1 ω) ^ 2 ∂P + 2 * b ^ 2 := by
          rw [integral_add (hS1Lp.integrable_sq.const_mul 2) (integrable_const _),
            integral_const_mul, integral_const, probReal_univ, one_smul]
  have hsub_pos : (0 : ℝ) < (N : ℝ) - (n : ℝ) := sub_pos.mpr (Nat.cast_lt.mpr hnN)
  have hsum_sqrt : ∑ k ∈ lambdaBox d n, Real.sqrt (∫ ω, ‖R k - A k ω‖ ^ 2 ∂P) ≤
      Real.sqrt (C * (((2 * (n : ℝ) + 1) ^ (2 * d)) / ((N : ℝ) - (n : ℝ)) ^ d)) := by
    have hterm : ∀ k ∈ lambdaBox d n,
        Real.sqrt (∫ ω, ‖R k - A k ω‖ ^ 2 ∂P) ≤
          Real.sqrt (C / ((N : ℝ) - (n : ℝ)) ^ d) := fun k hk ↦ by
      refine Real.sqrt_le_sqrt ((hbound k hk).trans ?_)
      have hcast : ((N - n : ℕ) : ℝ) ^ d ≤ (lagCount d N k : ℝ) := by
        exact_mod_cast pow_sub_le_lagCount (N := N) hk
      rw [Nat.cast_sub hnN.le] at hcast
      exact div_le_div_of_nonneg_left hC0 (pow_pos hsub_pos d) hcast
    calc ∑ k ∈ lambdaBox d n, Real.sqrt (∫ ω, ‖R k - A k ω‖ ^ 2 ∂P)
        ≤ ∑ _k ∈ lambdaBox d n, Real.sqrt (C / ((N : ℝ) - (n : ℝ)) ^ d) :=
          Finset.sum_le_sum hterm
      _ = ((2 * (n : ℝ) + 1) ^ d) * Real.sqrt (C / ((N : ℝ) - (n : ℝ)) ^ d) := by
          simp [card_lambdaBox]
      _ = Real.sqrt (C * (((2 * (n : ℝ) + 1) ^ (2 * d)) / ((N : ℝ) - (n : ℝ)) ^ d)) := by
          rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (2 * (n : ℝ) + 1) ^ d),
            ← Real.sqrt_mul (sq_nonneg _), ← pow_mul, mul_comm d 2]
          congr 1; ring
  have hS1_sq : ∫ ω, (S1 ω) ^ 2 ∂P ≤
      C * (((2 * (n : ℝ) + 1) ^ (2 * d)) / ((N : ℝ) - (n : ℝ)) ^ d) := by
    refine (integral_sum_sq_le_sq_sum_sqrt (fun _ _ _ ↦ norm_nonneg _) hLp).trans ?_
    refine (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _) hsum_sqrt 2).trans_eq
      ?_
    exact Real.sq_sqrt (by positivity)
  linarith

/-- Quantitative finite-sample mean-square bound on the frequency-independent radial error envelope
under a biased-type lag error bound
`𝔼‖R_k - A_k‖² ≤ (1 - lagCount d N k / N ^ d)² * ‖R_k‖² + C / N ^ d` (`0 < N`, `n ≤ N`). -/
theorem integral_biased_envelope_sq_le {n N : ℕ} {C : ℝ} (hC0 : 0 ≤ C)
    (hN : 0 < N) (hnN : n ≤ N)
    {A : (Fin d → ℤ) → Ω → Matrix (Fin m) (Fin m) ℂ}
    (hLp : ∀ k ∈ lambdaBox d n, MemLp (fun ω ↦ ‖R k - A k ω‖) 2 P)
    (hbound : ∀ k ∈ lambdaBox d n,
      ∫ ω, ‖R k - A k ω‖ ^ 2 ∂P ≤
        (1 - (lagCount d N k : ℝ) / (N : ℝ) ^ d) ^ 2 * ‖R k‖ ^ 2 + C / (N : ℝ) ^ d) :
    ∫ ω, (∑ k ∈ lambdaBox d n, ‖R k - A k ω‖ +
      ∑' k : Fin d → ℤ, if k ∈ lambdaBox d n then 0 else ‖R k‖) ^ 2 ∂P ≤
      4 * (∑ j ∈ Finset.Icc 1 d, (Nat.choose d j : ℝ) * ((n : ℝ) / (N : ℝ)) ^ j) ^ 2 *
          (∑ k ∈ lambdaBox d n, ‖R k‖) ^ 2 +
        4 * C * (((2 * (n : ℝ) + 1) ^ (2 * d)) / (N : ℝ) ^ d) +
        2 * (∑' k : Fin d → ℤ, if k ∈ lambdaBox d n then 0 else ‖R k‖) ^ 2 := by
  let b : ℝ := ∑' k : Fin d → ℤ, if k ∈ lambdaBox d n then 0 else ‖R k‖
  let B : ℝ := ∑ j ∈ Finset.Icc 1 d, (Nat.choose d j : ℝ) * ((n : ℝ) / (N : ℝ)) ^ j
  let S1 : Ω → ℝ := fun ω ↦ ∑ k ∈ lambdaBox d n, ‖R k - A k ω‖
  have hS1Lp : MemLp S1 2 P := memLp_finsetSum (lambdaBox d n) hLp
  have hle1 : ∫ ω, (S1 ω + b) ^ 2 ∂P ≤ 2 * ∫ ω, (S1 ω) ^ 2 ∂P + 2 * b ^ 2 := by
    calc ∫ ω, (S1 ω + b) ^ 2 ∂P
        ≤ ∫ ω, (2 * (S1 ω) ^ 2 + 2 * b ^ 2) ∂P :=
          integral_mono (hS1Lp.add (memLp_const b)).integrable_sq
            ((hS1Lp.integrable_sq.const_mul 2).add (integrable_const _))
            fun ω ↦ by nlinarith [sq_nonneg (S1 ω - b)]
      _ = 2 * ∫ ω, (S1 ω) ^ 2 ∂P + 2 * b ^ 2 := by
          rw [integral_add (hS1Lp.integrable_sq.const_mul 2) (integrable_const _),
            integral_const_mul, integral_const, probReal_univ, one_smul]
  have hsum_sqrt : ∑ k ∈ lambdaBox d n, Real.sqrt (∫ ω, ‖R k - A k ω‖ ^ 2 ∂P) ≤
      B * (∑ k ∈ lambdaBox d n, ‖R k‖) +
        Real.sqrt (C * (((2 * (n : ℝ) + 1) ^ (2 * d)) / (N : ℝ) ^ d)) := by
    have hterm : ∀ k ∈ lambdaBox d n,
        Real.sqrt (∫ ω, ‖R k - A k ω‖ ^ 2 ∂P) ≤
          B * ‖R k‖ + Real.sqrt (C / (N : ℝ) ^ d) := fun k hk ↦ by
      have hlag_le : (lagCount d N k : ℝ) ≤ (N : ℝ) ^ d := by exact_mod_cast lagCount_le_pow d N k
      have h1_nonneg : 0 ≤ 1 - (lagCount d N k : ℝ) / (N : ℝ) ^ d :=
        sub_nonneg.mpr (div_le_one_of_le₀ hlag_le (by positivity))
      have h1_le_B := one_sub_lagCount_div_le_sum_choose hN hnN hk
      calc Real.sqrt (∫ ω, ‖R k - A k ω‖ ^ 2 ∂P)
          ≤ Real.sqrt (((1 - (lagCount d N k : ℝ) / (N : ℝ) ^ d) * ‖R k‖) ^ 2 +
              C / (N : ℝ) ^ d) :=
            Real.sqrt_le_sqrt ((hbound k hk).trans_eq (by rw [mul_pow]))
        _ ≤ (1 - (lagCount d N k : ℝ) / (N : ℝ) ^ d) * ‖R k‖ + Real.sqrt (C / (N : ℝ) ^ d) :=
            sqrt_sq_add_le (mul_nonneg h1_nonneg (norm_nonneg _)) (by positivity)
        _ ≤ B * ‖R k‖ + Real.sqrt (C / (N : ℝ) ^ d) := by
            linarith [mul_le_mul_of_nonneg_right h1_le_B (norm_nonneg (R k))]
    calc ∑ k ∈ lambdaBox d n, Real.sqrt (∫ ω, ‖R k - A k ω‖ ^ 2 ∂P)
        ≤ ∑ k ∈ lambdaBox d n, (B * ‖R k‖ + Real.sqrt (C / (N : ℝ) ^ d)) :=
          Finset.sum_le_sum hterm
      _ = B * (∑ k ∈ lambdaBox d n, ‖R k‖) +
            ((2 * (n : ℝ) + 1) ^ d) * Real.sqrt (C / (N : ℝ) ^ d) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]; simp [card_lambdaBox]
      _ = B * (∑ k ∈ lambdaBox d n, ‖R k‖) +
            Real.sqrt (C * (((2 * (n : ℝ) + 1) ^ (2 * d)) / (N : ℝ) ^ d)) := by
          congr 1
          rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (2 * (n : ℝ) + 1) ^ d),
            ← Real.sqrt_mul (sq_nonneg _), ← pow_mul, mul_comm d 2]
          congr 1; ring
  have hS1_sq : ∫ ω, (S1 ω) ^ 2 ∂P ≤
      2 * B ^ 2 * (∑ k ∈ lambdaBox d n, ‖R k‖) ^ 2 +
        2 * C * (((2 * (n : ℝ) + 1) ^ (2 * d)) / (N : ℝ) ^ d) := by
    refine (integral_sum_sq_le_sq_sum_sqrt (fun _ _ _ ↦ norm_nonneg _) hLp).trans ?_
    refine (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _) hsum_sqrt 2).trans ?_
    set u := B * ∑ k ∈ lambdaBox d n, ‖R k‖
    set v := Real.sqrt (C * (((2 * (n : ℝ) + 1) ^ (2 * d)) / (N : ℝ) ^ d))
    have hv2 : v ^ 2 = C * (((2 * (n : ℝ) + 1) ^ (2 * d)) / (N : ℝ) ^ d) :=
      Real.sq_sqrt (by positivity)
    nlinarith [sq_nonneg (u - v), mul_pow B (∑ k ∈ lambdaBox d n, ‖R k‖) 2]
  linarith

end ConsistencyEngine

end Papers.arxiv_2208_11980
