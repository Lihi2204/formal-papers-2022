module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anastasios Papazafeiropoulos, Zaid Abdullah,
   Pandelis Kourtessis, Steven Kisseleff, and Ioannis Krikidis, "Coverage Probability of STAR-RIS
   assisted Massive MIMO systems with Correlation and Phase Errors", arXiv:2205.15710 (v1),
   https://arxiv.org/abs/2205.15710v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_15710.ChannelAndSNR
public import Papers.arxiv_2205_15710.UatFCapacity

import Mathlib.Algebra.Order.Chebyshev

/-!
# RIS--UE Channel Factorization, Gaussian Regimes, and Unconditional UatF Bounds

This module formalizes the RIS--UE channel factorization, exact Gaussian regimes, unconditional
UatF SNR upper bound, and mutual-information lower bound for Anastasios Papazafeiropoulos, Zaid
Abdullah, Pandelis Kourtessis, Steven Kisseleff, and Ioannis Krikidis, *"Coverage Probability of
STAR-RIS assisted Massive MIMO systems with Correlation and Phase Errors"* (`arXiv:2205.15710v1`):

1. **RIS--UE channel factorization and received-signal inner product (Eqs. (3), (5)--(6))**:
   `Papers.arxiv_2205_15710.risChannelVec` (`h_k = √(β_k) R^{1/2} z_k`, Eq. (3)),
   `Papers.arxiv_2205_15710.hasLaw_risChannelVec` (`h_k ~ CN(0, β_k R)`),
   `Papers.arxiv_2205_15710.cascadedChannelVec_eq_mulVec_risChannelVec` (`h̄_k = G Φ_k Φ̃_k h_k`),
   and `Papers.arxiv_2205_15710.cvecInner_risChannelVec_eq_cascadedChannelVec`
   (`h_kᴴ Φ̃_kᴴ Φ_kᴴ Gᴴ f_k = h̄_kᴴ f_k`, connecting Eq. (5) `\label{received}` to Eq. (6)
   `\label{received1}`).
2. **Exact cascaded channel Gaussianity under uncorrelated Rayleigh fading (`R = I_N`)**:
   `Papers.arxiv_2205_15710.hasLaw_cascadedChannelVec_of_eye` and
   `Papers.arxiv_2205_15710.uatfSNR_cascadedChannelVec_of_eye`,
   complementing `Papers.arxiv_2205_15710.hasLaw_cascadedChannelVec_zero_err` (ideal phase shifts
   `φ̃ = 0`) and `Papers.arxiv_2205_15710.uatfSNR_cascadedChannelVec_zero_err`.
3. **Unconditional UatF SNR and capacity bounds under general fading and phase errors
   (Eqs. (5)--(8), Appendix A Eqs. (18)--(20))**:
   `Papers.arxiv_2205_15710.integral_norm_sq_cascadedChannelVec` (`𝔼[‖h̄_k‖²] = tr(R̄_k)`),
   `Papers.arxiv_2205_15710.integral_norm_sq_mrtPrecoder` (`𝔼[‖f_k‖²] = 1`),
   `Papers.arxiv_2205_15710.mrt_signal_expectation_cascaded` (`|𝔼[h̄_kᴴ f_k]|² = tr(R̄_k)`,
   Eqs. (18)--(19)), `Papers.arxiv_2205_15710.mrt_total_power_expectation_cascaded_ge`
   (`𝔼[|h̄_kᴴ f_k|²] ≥ tr(R̄_k) + tr(R̄_k²) / tr(R̄_k)`, Eq. (20)),
   `Papers.arxiv_2205_15710.uatfSNR_cascadedChannelVec_le_closedFormSNR`
   (`γ_k^{UatF} ≤ γ_k(R̄_k, σ₀)`), and
   `Papers.arxiv_2205_15710.uatf_mutualInfo_lower_bound`
   (`log₂(1 + γ_k^{UatF}) ≤ I(q_k; y_k) / log 2`).

## Main declarations

* `Papers.arxiv_2205_15710.risChannelVec`, `Papers.arxiv_2205_15710.hasLaw_risChannelVec`,
  `Papers.arxiv_2205_15710.cascadedChannelVec_eq_mulVec_risChannelVec`,
  `Papers.arxiv_2205_15710.cvecInner_risChannelVec_eq_cascadedChannelVec`
* `Papers.arxiv_2205_15710.hasLaw_cascadedChannelVec_of_eye`,
  `Papers.arxiv_2205_15710.uatfSNR_cascadedChannelVec_of_eye`,
  `Papers.arxiv_2205_15710.uatfSNR_cascadedChannelVec_zero_err`
* `Papers.arxiv_2205_15710.integral_norm_sq_cascadedChannelVec`,
  `Papers.arxiv_2205_15710.integral_norm_sq_mrtPrecoder`,
  `Papers.arxiv_2205_15710.mrt_signal_expectation_cascaded`,
  `Papers.arxiv_2205_15710.mrt_total_power_expectation_cascaded_ge`,
  `Papers.arxiv_2205_15710.uatfSNR_cascadedChannelVec_le_closedFormSNR`,
  `Papers.arxiv_2205_15710.uatf_mutualInfo_lower_bound`

## Source correspondence

* Section II.B (Eq. (3) line 102, line 144) & Section III.A (Eqs. (5)--(6) `\label{received}`):
  `risChannelVec`, `hasLaw_risChannelVec`,
  `cascadedChannelVec_eq_mulVec_risChannelVec`, `cvecInner_risChannelVec_eq_cascadedChannelVec`,
  `hasLaw_cascadedChannelVec_of_eye`, `uatfSNR_cascadedChannelVec_of_eye`.
* Section III.A (Eqs. (5)--(8), line 172) & Appendix A (Eqs. (18)--(20)):
  `integral_norm_sq_cascadedChannelVec`, `integral_norm_sq_mrtPrecoder`,
  `mrt_signal_expectation_cascaded`, `mrt_total_power_expectation_cascaded_ge`,
  `uatfSNR_cascadedChannelVec_le_closedFormSNR`, `uatf_mutualInfo_lower_bound`.

## Formalization Notes

* For compiling counterexamples on genuine paper carriers for every mathematical discrepancy in
  `arXiv:2205.15710v1`, see `Papers/arxiv_2205_15710/ErrataWitnesses.lean` and
  `Papers/arxiv_2205_15710/README.md` (`## Formalization Notes`).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped BigOperators ComplexOrder ENNReal Matrix MatrixOrder NNReal Topology

namespace Papers.arxiv_2205_15710

/-! ### Section 1: RIS--UE Channel Factorization and Cascaded Channel Gaussianity -/

/-- RIS--UE fast-fading channel vector `h_k = √(β_k) R^{1/2} z_k` from Eq. (3) (line 102). -/
def risChannelVec {N : ℕ} (β_k : ℝ) (R : Matrix (Fin N) (Fin N) ℂ) (z : Fin N → ℂ) :
    Fin N → ℂ :=
  ((Real.sqrt β_k : ℂ) • CFC.sqrt R) *ᵥ z

lemma risChannelVec_def {N : ℕ} (β_k : ℝ) (R : Matrix (Fin N) (Fin N) ℂ) (z : Fin N → ℂ) :
    risChannelVec β_k R z = ((Real.sqrt β_k : ℂ) • CFC.sqrt R) *ᵥ z := rfl

/-- Exact proper complex Gaussian law `h_k ~ CN(0, β_k R)` of the RIS--UE channel vector `h_k`
(Section II.B, Eq. (3)). -/
theorem hasLaw_risChannelVec {N : ℕ} {β_k : ℝ} (hβ : 0 ≤ β_k)
    {R : Matrix (Fin N) (Fin N) ℂ} (hR : R.PosSemidef) :
    (TauCeti.Probability.properComplexGaussianMeasure 0 1).map (risChannelVec β_k R) =
      TauCeti.Probability.properComplexGaussianMeasure 0 ((β_k : ℂ) • R) := by
  let L := (Real.sqrt β_k : ℂ) • CFC.sqrt R
  have h1 : risChannelVec β_k R = fun z : Fin N → ℂ ↦ L *ᵥ z + 0 := by
    funext z; simp [risChannelVec_def, L]
  have hsqrt_sq : CFC.sqrt R * (CFC.sqrt R)ᴴ = R := by
    rw [(Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg R)).isHermitian.eq,
      CFC.sqrt_mul_sqrt_self R hR.nonneg]
  have hscale : (Real.sqrt β_k : ℂ) * star (Real.sqrt β_k : ℂ) = (β_k : ℂ) := by
    rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt hβ]
  have hcov : L * 1 * Lᴴ = (β_k : ℂ) • R := by
    rw [Matrix.mul_one]
    simp only [L, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [mul_comm (star (Real.sqrt β_k : ℂ)), hscale, hsqrt_sq]
  rw [h1, TauCeti.Probability.map_affine_properComplexGaussianMeasure 0 Matrix.PosSemidef.one L 0,
    Matrix.mulVec_zero, add_zero, hcov]

/-- Decomposition of the cascaded BS--RIS--UE channel vector as `h̄_k = G Φ_k Φ̃_k h_k`
(Section II.B, line 144). -/
theorem cascadedChannelVec_eq_mulVec_risChannelVec {M N : ℕ} (β_k : ℝ)
    (G : Matrix (Fin M) (Fin N) ℂ) (Φ_k : Matrix (Fin N) (Fin N) ℂ)
    (R : Matrix (Fin N) (Fin N) ℂ) (φ_err : Fin N → ℝ) (z : Fin N → ℂ) :
    cascadedChannelVec β_k G Φ_k R φ_err z =
      (G * Φ_k * phaseErrorMatrix φ_err) *ᵥ risChannelVec β_k R z := by
  rw [cascadedChannelVec_def, risChannelVec_def, Matrix.mulVec_mulVec, Matrix.mul_smul]

private lemma cvecInner_mulVec_left {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℂ)
    (x : Fin N → ℂ) (f : Fin M → ℂ) :
    cvecInner (A *ᵥ x) f = cvecInner x (Aᴴ *ᵥ f) := by
  simp only [cvecInner_def, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, star_sum,
    star_mul', Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
  ring

/-- Adjoint identity connecting the expanded received-signal inner product
`h_kᴴ Φ̃_kᴴ Φ_kᴴ Gᴴ f_k` (Section III.A, Eq. (5) `\label{received}`) to the cascaded channel
inner product `h̄_kᴴ f_k` (Eq. (6) `\label{received1}`). -/
theorem cvecInner_risChannelVec_eq_cascadedChannelVec {M N : ℕ} (β_k : ℝ)
    (G : Matrix (Fin M) (Fin N) ℂ) (Φ_k : Matrix (Fin N) (Fin N) ℂ)
    (R : Matrix (Fin N) (Fin N) ℂ) (φ_err : Fin N → ℝ) (z : Fin N → ℂ) (f : Fin M → ℂ) :
    cvecInner (risChannelVec β_k R z) ((phaseErrorMatrix φ_err)ᴴ *ᵥ Φ_kᴴ *ᵥ Gᴴ *ᵥ f) =
      cvecInner (cascadedChannelVec β_k G Φ_k R φ_err z) f := by
  have hadj :
      ((phaseErrorMatrix φ_err)ᴴ *ᵥ Φ_kᴴ *ᵥ Gᴴ *ᵥ f) =
        (G * Φ_k * phaseErrorMatrix φ_err)ᴴ *ᵥ f := by
    simp only [Matrix.conjTranspose_mul, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  rw [hadj, ← cvecInner_mulVec_left, ← cascadedChannelVec_eq_mulVec_risChannelVec]

private lemma continuous_cascadedChannelVec_apply {M N : ℕ} (β_k : ℝ)
    (G : Matrix (Fin M) (Fin N) ℂ) (Φ_k : Matrix (Fin N) (Fin N) ℂ)
    (R : Matrix (Fin N) (Fin N) ℂ) (i : Fin M) :
    Continuous (fun ω : (Fin N → ℝ) × (Fin N → ℂ) ↦
      cascadedChannelVec β_k G Φ_k R ω.1 ω.2 i) := by
  let A := (Real.sqrt β_k : ℂ) • (G * Φ_k)
  let B := CFC.sqrt R
  have hmat (φ_err : Fin N → ℝ) :
      (Real.sqrt β_k : ℂ) • (G * Φ_k * phaseErrorMatrix φ_err * CFC.sqrt R) =
        A * phaseErrorMatrix φ_err * B := by
    simp only [A, B, Matrix.smul_mul, Matrix.mul_assoc]
  have hexpr (ω : (Fin N → ℝ) × (Fin N → ℂ)) :
      cascadedChannelVec β_k G Φ_k R ω.1 ω.2 i =
        ∑ a : Fin N, ∑ n : Fin N,
          A i a * Complex.exp (Complex.I * (ω.1 a : ℂ)) * B a n * ω.2 n := by
    rw [cascadedChannelVec_def, hmat]
    simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, phaseErrorMatrix_apply,
      mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      Finset.sum_mul]
    rw [Finset.sum_comm]
  simp_rw [hexpr]
  fun_prop

private lemma continuous_cascadedChannelVec {M N : ℕ} (β_k : ℝ)
    (G : Matrix (Fin M) (Fin N) ℂ) (Φ_k : Matrix (Fin N) (Fin N) ℂ)
    (R : Matrix (Fin N) (Fin N) ℂ) :
    Continuous (fun ω : (Fin N → ℝ) × (Fin N → ℂ) ↦
      cascadedChannelVec β_k G Φ_k R ω.1 ω.2) :=
  continuous_pi fun i ↦ continuous_cascadedChannelVec_apply β_k G Φ_k R i

private lemma cond_law_cascadedChannelVec {M N : ℕ} (β_k : ℝ)
    (G : Matrix (Fin M) (Fin N) ℂ) (Φ_k : Matrix (Fin N) (Fin N) ℂ)
    (R : Matrix (Fin N) (Fin N) ℂ) (φ_err : Fin N → ℝ) :
    (TauCeti.Probability.properComplexGaussianMeasure 0 1).map
        (fun z : Fin N → ℂ ↦ cascadedChannelVec β_k G Φ_k R φ_err z) =
      TauCeti.Probability.properComplexGaussianMeasure 0
        (((Real.sqrt β_k : ℂ) • (G * Φ_k * phaseErrorMatrix φ_err * CFC.sqrt R)) *
          ((Real.sqrt β_k : ℂ) • (G * Φ_k * phaseErrorMatrix φ_err * CFC.sqrt R))ᴴ) := by
  let L := (Real.sqrt β_k : ℂ) • (G * Φ_k * phaseErrorMatrix φ_err * CFC.sqrt R)
  have h1 : (fun z : Fin N → ℂ ↦ cascadedChannelVec β_k G Φ_k R φ_err z) =
      fun z : Fin N → ℂ ↦ L *ᵥ z + 0 := by
    funext z
    rw [cascadedChannelVec_def]
    simp [L]
  rw [h1, TauCeti.Probability.map_affine_properComplexGaussianMeasure 0 Matrix.PosSemidef.one L 0]
  simp [L]

private lemma cond_cov_cascadedChannelVec {M N : ℕ} {β_k : ℝ} (hβ : 0 ≤ β_k)
    (G : Matrix (Fin M) (Fin N) ℂ) (Φ_k : Matrix (Fin N) (Fin N) ℂ)
    {R : Matrix (Fin N) (Fin N) ℂ} (hR : R.PosSemidef) (φ_err : Fin N → ℝ) :
    ((Real.sqrt β_k : ℂ) • (G * Φ_k * phaseErrorMatrix φ_err * CFC.sqrt R)) *
        ((Real.sqrt β_k : ℂ) • (G * Φ_k * phaseErrorMatrix φ_err * CFC.sqrt R))ᴴ =
      (β_k : ℂ) • (G * Φ_k * (phaseErrorMatrix φ_err * R * (phaseErrorMatrix φ_err)ᴴ) *
        Φ_kᴴ * Gᴴ) := by
  have hsqrt_herm : (CFC.sqrt R).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg R)).isHermitian
  have hsqrt_sq : CFC.sqrt R * (CFC.sqrt R)ᴴ = R := by
    rw [hsqrt_herm.eq, CFC.sqrt_mul_sqrt_self R hR.nonneg]
  have hscale : (Real.sqrt β_k : ℂ) * star (Real.sqrt β_k : ℂ) = (β_k : ℂ) := by
    rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt hβ]
  rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hscale]
  congr 1
  simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (CFC.sqrt R), hsqrt_sq]

/-- Under uncorrelated Rayleigh fading (`R = I_N`), the cascaded channel vector `h̄_k` has exact
proper complex Gaussian law `CN(0, β_k G Φ_k Φ_kᴴ Gᴴ)` for every symmetric phase-error law `ν`. -/
theorem hasLaw_cascadedChannelVec_of_eye {M N : ℕ} {β_k : ℝ} (hβ : 0 ≤ β_k)
    (G : Matrix (Fin M) (Fin N) ℂ) (Φ_k : Matrix (Fin N) (Fin N) ℂ)
    {ν : Measure ℝ} (hν : IsSymmetricPhaseErrorLaw ν) :
    (cascadedJointMeasure N ν).map
        (fun ω : (Fin N → ℝ) × (Fin N → ℂ) ↦ cascadedChannelVec β_k G Φ_k 1 ω.1 ω.2) =
      TauCeti.Probability.properComplexGaussianMeasure 0
        (cascadedCovariance β_k G Φ_k 1 (phaseErrorCF ν)) := by
  have hprob : IsProbabilityMeasure ν := hν.1
  let μ_φ := phaseErrorProductMeasure N ν
  let μ_z := TauCeti.Probability.properComplexGaussianMeasure (0 : Fin N → ℂ) 1
  let μ_t := TauCeti.Probability.properComplexGaussianMeasure (0 : Fin M → ℂ)
    (cascadedCovariance β_k G Φ_k 1 (phaseErrorCF ν))
  have hcond (φ_err : Fin N → ℝ) :
      μ_z.map (fun z : Fin N → ℂ ↦ cascadedChannelVec β_k G Φ_k 1 φ_err z) = μ_t := by
    dsimp only [μ_z, μ_t]
    rw [cond_law_cascadedChannelVec, cond_cov_cascadedChannelVec hβ G Φ_k Matrix.PosSemidef.one]
    rw [Matrix.mul_one, phaseErrorMatrix_mul_conjTranspose, Matrix.mul_one,
      cascadedCovariance_def, effectiveCorrelation_of_eye, Matrix.mul_one]
  have hmeas_pair :
      Measurable (fun ω : (Fin N → ℝ) × (Fin N → ℂ) ↦ cascadedChannelVec β_k G Φ_k 1 ω.1 ω.2) :=
    (continuous_cascadedChannelVec β_k G Φ_k 1).measurable
  ext s hs
  rw [cascadedJointMeasure_def, Measure.map_apply hmeas_pair hs]
  change (μ_φ.prod μ_z) ((fun ω : (Fin N → ℝ) × (Fin N → ℂ) ↦
    cascadedChannelVec β_k G Φ_k 1 ω.1 ω.2) ⁻¹' s) = μ_t s
  rw [Measure.prod_apply (hmeas_pair hs)]
  have hslice (φ_err : Fin N → ℝ) :
      μ_z (Prod.mk φ_err ⁻¹' ((fun ω : (Fin N → ℝ) × (Fin N → ℂ) ↦
        cascadedChannelVec β_k G Φ_k 1 ω.1 ω.2) ⁻¹' s)) = μ_t s := by
    have hmeas_z : Measurable (fun z : Fin N → ℂ ↦ cascadedChannelVec β_k G Φ_k 1 φ_err z) :=
      ((continuous_cascadedChannelVec β_k G Φ_k 1).comp
        (continuous_const.prodMk continuous_id)).measurable
    have hpre : (Prod.mk φ_err ⁻¹' ((fun ω : (Fin N → ℝ) × (Fin N → ℂ) ↦
        cascadedChannelVec β_k G Φ_k 1 ω.1 ω.2) ⁻¹' s)) =
        (fun z : Fin N → ℂ ↦ cascadedChannelVec β_k G Φ_k 1 φ_err z) ⁻¹' s := rfl
    rw [hpre, ← Measure.map_apply hmeas_z hs, hcond φ_err]
  simp_rw [hslice]
  simp [μ_φ]

/-- Under uncorrelated Rayleigh fading (`R = I_N`), the UatF SNR with MRT precoding equals the
closed-form SNR of Proposition 1 for any symmetric phase-error law `ν`. -/
theorem uatfSNR_cascadedChannelVec_of_eye {M N : ℕ} {β_k : ℝ} (hβ : 0 ≤ β_k)
    (G : Matrix (Fin M) (Fin N) ℂ) (Φ_k : Matrix (Fin N) (Fin N) ℂ)
    {ν : Measure ℝ} (hν : IsSymmetricPhaseErrorLaw ν)
    (htr : 0 < (cascadedCovariance β_k G Φ_k 1 (phaseErrorCF ν)).trace.re)
    {σ₀ : ℝ} (hσ : 0 ≤ σ₀) :
    let μ := (cascadedJointMeasure N ν).map
      (fun ω : (Fin N → ℝ) × (Fin N → ℂ) ↦ cascadedChannelVec β_k G Φ_k 1 ω.1 ω.2)
    uatfSNR μ (mrtPrecoder μ) σ₀ =
      closedFormSNR (cascadedCovariance β_k G Φ_k 1 (phaseErrorCF ν)) σ₀ := by
  dsimp only
  rw [hasLaw_cascadedChannelVec_of_eye hβ G Φ_k hν]
  exact proposition1_snr
    (posSemidef_cascadedCovariance hβ G Φ_k Matrix.PosSemidef.one hν.sq_phaseErrorCF_le_one)
    htr hσ

/-- Under ideal zero phase errors (`φ̃ = 0`), the UatF SNR with MRT precoding equals the closed-form
SNR of Proposition 1 for any positive-semidefinite correlation matrix `R`. -/
theorem uatfSNR_cascadedChannelVec_zero_err {M N : ℕ} {β_k : ℝ} (hβ : 0 ≤ β_k)
    (G : Matrix (Fin M) (Fin N) ℂ) (Φ_k : Matrix (Fin N) (Fin N) ℂ)
    {R : Matrix (Fin N) (Fin N) ℂ} (hR : R.PosSemidef)
    (htr : 0 < (cascadedCovariance β_k G Φ_k R 1).trace.re)
    {σ₀ : ℝ} (hσ : 0 ≤ σ₀) :
    let μ := (TauCeti.Probability.properComplexGaussianMeasure 0 1).map
      (fun z : Fin N → ℂ ↦ cascadedChannelVec β_k G Φ_k R 0 z)
    uatfSNR μ (mrtPrecoder μ) σ₀ = closedFormSNR (cascadedCovariance β_k G Φ_k R 1) σ₀ := by
  dsimp only
  rw [hasLaw_cascadedChannelVec_zero_err hβ G Φ_k hR]
  exact proposition1_snr
    (posSemidef_cascadedCovariance hβ G Φ_k hR (by norm_num)) htr hσ

/-! ### Section 2: Unconditional UatF SNR Bounds under Correlated Rayleigh Fading -/

private lemma norm_cascadedChannelVec_apply_le {M N : ℕ} (β_k : ℝ)
    (G : Matrix (Fin M) (Fin N) ℂ) (Φ_k : Matrix (Fin N) (Fin N) ℂ)
    (R : Matrix (Fin N) (Fin N) ℂ) (i : Fin M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (φ_err : Fin N → ℝ) (z : Fin N → ℂ),
      ‖cascadedChannelVec β_k G Φ_k R φ_err z i‖ ≤ C * ∑ n : Fin N, ‖z n‖ := by
  let A := (Real.sqrt β_k : ℂ) • (G * Φ_k)
  let B := CFC.sqrt R
  let C : ℝ := ∑ a : Fin N, ∑ n : Fin N, ‖A i a‖ * ‖B a n‖
  refine ⟨C, Finset.sum_nonneg fun a _ ↦ Finset.sum_nonneg fun n _ ↦
    mul_nonneg (norm_nonneg _) (norm_nonneg _), fun φ_err z ↦ ?_⟩
  have hmat : (Real.sqrt β_k : ℂ) • (G * Φ_k * phaseErrorMatrix φ_err * CFC.sqrt R) =
      A * phaseErrorMatrix φ_err * B := by
    simp only [A, B, Matrix.smul_mul, Matrix.mul_assoc]
  have hexpr : cascadedChannelVec β_k G Φ_k R φ_err z i =
      ∑ a : Fin N, ∑ n : Fin N,
        A i a * Complex.exp (Complex.I * (φ_err a : ℂ)) * B a n * z n := by
    rw [cascadedChannelVec_def, hmat]
    simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, phaseErrorMatrix_apply,
      mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      Finset.sum_mul]
    rw [Finset.sum_comm]
  rw [hexpr]
  calc
    ‖∑ a : Fin N, ∑ n : Fin N,
        A i a * Complex.exp (Complex.I * (φ_err a : ℂ)) * B a n * z n‖
      ≤ ∑ a : Fin N, ‖∑ n : Fin N,
          A i a * Complex.exp (Complex.I * (φ_err a : ℂ)) * B a n * z n‖ :=
        norm_sum_le _ _
    _ ≤ ∑ a : Fin N, ∑ n : Fin N,
          ‖A i a * Complex.exp (Complex.I * (φ_err a : ℂ)) * B a n * z n‖ :=
        Finset.sum_le_sum fun a _ ↦ norm_sum_le _ _
    _ = ∑ a : Fin N, ∑ n : Fin N, (‖A i a‖ * ‖B a n‖) * ‖z n‖ := by
        refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
        simp only [norm_mul, Complex.norm_exp_I_mul_ofReal, mul_one]
    _ ≤ ∑ a : Fin N, ∑ n : Fin N, (‖A i a‖ * ‖B a n‖) * (∑ m : Fin N, ‖z m‖) := by
        refine Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun n _ ↦ ?_
        refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        exact Finset.single_le_sum (fun m _ ↦ norm_nonneg (z m)) (Finset.mem_univ n)
    _ = C * ∑ m : Fin N, ‖z m‖ := by
        simp only [C, Finset.sum_mul]

private lemma integrable_sq_sum_norm_gaussian {N : ℕ} :
    Integrable (fun z : Fin N → ℂ ↦ (∑ n : Fin N, ‖z n‖) ^ 2)
      (TauCeti.Probability.properComplexGaussianMeasure 0 1) := by
  have hdom :
      Integrable (fun z : Fin N → ℂ ↦ (N : ℝ) * ∑ n : Fin N, ‖z n‖ ^ 2)
        (TauCeti.Probability.properComplexGaussianMeasure 0 1) := by
    refine Integrable.const_mul (integrable_finsetSum Finset.univ fun n _ ↦ ?_) (N : ℝ)
    simpa using TauCeti.Probability.integrable_norm_sq_sub_eval_properComplexGaussianMeasure
      (0 : Fin N → ℂ) 1 n
  refine hdom.mono'
    (by fun_prop : Continuous fun z : Fin N → ℂ ↦ (∑ n : Fin N, ‖z n‖) ^ 2).aestronglyMeasurable
    (ae_of_all _ fun z ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  simpa using sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun n : Fin N ↦ ‖z n‖)

private lemma integrable_pow4_sum_norm_gaussian {N : ℕ} :
    Integrable (fun z : Fin N → ℂ ↦ (∑ n : Fin N, ‖z n‖) ^ 4)
      (TauCeti.Probability.properComplexGaussianMeasure 0 1) := by
  have hnorm4 (n : Fin N) :
      Integrable (fun z : Fin N → ℂ ↦ ‖z n‖ ^ 4)
        (TauCeti.Probability.properComplexGaussianMeasure 0 1) := by
    have h4 := (integrable_mul_conj_mul_conj_properComplexGaussian
      (1 : Matrix (Fin N) (Fin N) ℂ) n n n n).norm
    refine h4.congr (ae_of_all _ fun z ↦ ?_)
    simp only [norm_mul, norm_star]
    ring
  have hdom :
      Integrable (fun z : Fin N → ℂ ↦ (N : ℝ) ^ 3 * ∑ n : Fin N, ‖z n‖ ^ 4)
        (TauCeti.Probability.properComplexGaussianMeasure 0 1) :=
    (integrable_finsetSum Finset.univ fun n _ ↦ hnorm4 n).const_mul ((N : ℝ) ^ 3)
  refine hdom.mono'
    (by fun_prop : Continuous fun z : Fin N → ℂ ↦ (∑ n : Fin N, ‖z n‖) ^ 4).aestronglyMeasurable
    (ae_of_all _ fun z ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  have h1 : (∑ n : Fin N, ‖z n‖) ^ 2 ≤ (N : ℝ) * ∑ n : Fin N, ‖z n‖ ^ 2 := by
    simpa using sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun n : Fin N ↦ ‖z n‖)
  have h2 : (∑ n : Fin N, ‖z n‖ ^ 2) ^ 2 ≤ (N : ℝ) * ∑ n : Fin N, (‖z n‖ ^ 2) ^ 2 := by
    simpa using sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun n : Fin N ↦ ‖z n‖ ^ 2)
  calc
    (∑ n : Fin N, ‖z n‖) ^ 4 = ((∑ n : Fin N, ‖z n‖) ^ 2) ^ 2 := by ring
    _ ≤ ((N : ℝ) * ∑ n : Fin N, ‖z n‖ ^ 2) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) h1 2
    _ = (N : ℝ) ^ 2 * (∑ n : Fin N, ‖z n‖ ^ 2) ^ 2 := by ring
    _ ≤ (N : ℝ) ^ 2 * ((N : ℝ) * ∑ n : Fin N, (‖z n‖ ^ 2) ^ 2) :=
        mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
    _ = (N : ℝ) ^ 3 * ∑ n : Fin N, ‖z n‖ ^ 4 := by
        simp only [← pow_mul]
        ring

private lemma integrable_cascadedChannelVec_norm_sq {M N : ℕ} (β_k : ℝ)
    (G : Matrix (Fin M) (Fin N) ℂ) (Φ_k : Matrix (Fin N) (Fin N) ℂ)
    (R : Matrix (Fin N) (Fin N) ℂ) {ν : Measure ℝ} [IsProbabilityMeasure ν] (i : Fin M) :
    Integrable (fun ω : (Fin N → ℝ) × (Fin N → ℂ) ↦
        ‖cascadedChannelVec β_k G Φ_k R ω.1 ω.2 i‖ ^ 2)
      (cascadedJointMeasure N ν) := by
  obtain ⟨C, hC0, hC⟩ := norm_cascadedChannelVec_apply_le β_k G Φ_k R i
  have hdom :
      Integrable (fun ω : (Fin N → ℝ) × (Fin N → ℂ) ↦ C ^ 2 * (∑ n : Fin N, ‖ω.2 n‖) ^ 2)
        (cascadedJointMeasure N ν) :=
    (integrable_sq_sum_norm_gaussian.const_mul (C ^ 2)).comp_snd (phaseErrorProductMeasure N ν)
  have hcont : Continuous (fun ω : (Fin N → ℝ) × (Fin N → ℂ) ↦
      ‖cascadedChannelVec β_k G Φ_k R ω.1 ω.2 i‖ ^ 2) :=
    ((continuous_cascadedChannelVec_apply β_k G Φ_k R i).norm).pow 2
  refine hdom.mono' hcont.aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have hle := pow_le_pow_left₀ (norm_nonneg _) (hC ω.1 ω.2) 2
  simpa [mul_pow] using hle

private lemma integrable_cascadedChannelVec_sq_sum_norm_sq {M N : ℕ} (β_k : ℝ)
    (G : Matrix (Fin M) (Fin N) ℂ) (Φ_k : Matrix (Fin N) (Fin N) ℂ)
    (R : Matrix (Fin N) (Fin N) ℂ) {ν : Measure ℝ} [IsProbabilityMeasure ν] :
    Integrable (fun ω : (Fin N → ℝ) × (Fin N → ℂ) ↦
        (∑ i : Fin M, ‖cascadedChannelVec β_k G Φ_k R ω.1 ω.2 i‖ ^ 2) ^ 2)
      (cascadedJointMeasure N ν) := by
  choose C hC0 hC using norm_cascadedChannelVec_apply_le β_k G Φ_k R
  let K : ℝ := ∑ i : Fin M, C i ^ 2
  have hdom :
      Integrable (fun ω : (Fin N → ℝ) × (Fin N → ℂ) ↦ K ^ 2 * (∑ n : Fin N, ‖ω.2 n‖) ^ 4)
        (cascadedJointMeasure N ν) :=
    (integrable_pow4_sum_norm_gaussian.const_mul (K ^ 2)).comp_snd (phaseErrorProductMeasure N ν)
  have hcont : Continuous (fun ω : (Fin N → ℝ) × (Fin N → ℂ) ↦
      (∑ i : Fin M, ‖cascadedChannelVec β_k G Φ_k R ω.1 ω.2 i‖ ^ 2) ^ 2) := by
    have hcomp (i : Fin M) :
        Continuous (fun ω : (Fin N → ℝ) × (Fin N → ℂ) ↦
          ‖cascadedChannelVec β_k G Φ_k R ω.1 ω.2 i‖ ^ 2) :=
      ((continuous_cascadedChannelVec_apply β_k G Φ_k R i).norm).pow 2
    fun_prop
  refine hdom.mono' hcont.aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have hsum : ∑ i : Fin M, ‖cascadedChannelVec β_k G Φ_k R ω.1 ω.2 i‖ ^ 2 ≤
      K * (∑ n : Fin N, ‖ω.2 n‖) ^ 2 := by
    calc
      ∑ i : Fin M, ‖cascadedChannelVec β_k G Φ_k R ω.1 ω.2 i‖ ^ 2
        ≤ ∑ i : Fin M, (C i * ∑ n : Fin N, ‖ω.2 n‖) ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hC i ω.1 ω.2) 2
      _ = K * (∑ n : Fin N, ‖ω.2 n‖) ^ 2 := by
          simp only [K, mul_pow, Finset.sum_mul]
  have hsum_nn : 0 ≤ ∑ i : Fin M, ‖cascadedChannelVec β_k G Φ_k R ω.1 ω.2 i‖ ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  calc
    (∑ i : Fin M, ‖cascadedChannelVec β_k G Φ_k R ω.1 ω.2 i‖ ^ 2) ^ 2
      ≤ (K * (∑ n : Fin N, ‖ω.2 n‖) ^ 2) ^ 2 := pow_le_pow_left₀ hsum_nn hsum 2
    _ = K ^ 2 * (∑ n : Fin N, ‖ω.2 n‖) ^ 4 := by ring

private lemma hermitian_trace_eq_re {M : ℕ} {A : Matrix (Fin M) (Fin M) ℂ}
    (hA : A.IsHermitian) :
    A.trace = (A.trace.re : ℂ) := by
  apply Complex.ext
  · simp
  · simp only [Complex.ofReal_im, Matrix.trace, Matrix.diag, Complex.im_sum]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have him := congrArg Complex.im (hA.apply i i)
    simp only [Complex.star_def, Complex.conj_im] at him
    linarith

private lemma hermitian_sq_trace_re_eq_sum_norm_sq {M : ℕ} {A : Matrix (Fin M) (Fin M) ℂ}
    (hA : A.IsHermitian) :
    (A ^ 2).trace.re = ∑ i : Fin M, ∑ j : Fin M, ‖A i j‖ ^ 2 := by
  rw [sq A]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  conv_lhs =>
    rw [← hA.apply j i, Complex.star_def, Complex.mul_conj,
      Complex.normSq_eq_norm_sq, Complex.ofReal_re]

private lemma hermitian_sq_trace_re_pos {M : ℕ} {A : Matrix (Fin M) (Fin M) ℂ}
    (hA : A.IsHermitian) (htr : 0 < A.trace.re) :
    0 < (A ^ 2).trace.re := by
  have hnn : 0 ≤ (A ^ 2).trace.re := by
    rw [hermitian_sq_trace_re_eq_sum_norm_sq hA]
    exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _
  rcases eq_or_lt_of_le hnn with heq | hpos
  · exfalso
    rw [hermitian_sq_trace_re_eq_sum_norm_sq hA] at heq
    have hzero_i : ∀ i ∈ Finset.univ, ∑ j : Fin M, ‖A i j‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
        Finset.sum_nonneg fun j _ ↦ sq_nonneg _).mp heq.symm
    have htr0 : A.trace.re = 0 := by
      simp only [Matrix.trace, Matrix.diag, Complex.re_sum]
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hzero_j : ∀ j ∈ Finset.univ, ‖A i j‖ ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg _).mp (hzero_i i hi)
      have hii0 : A i i = 0 :=
        norm_eq_zero.mp (sq_eq_zero_iff.mp (hzero_j i (Finset.mem_univ i)))
      simp [hii0]
    linarith
  · exact hpos

private lemma integral_sq_sum_norm_sq_properComplexGaussianMeasure {M : ℕ}
    {A : Matrix (Fin M) (Fin M) ℂ} (hA : A.PosSemidef) :
    (∫ h : Fin M → ℂ, (∑ i : Fin M, ‖h i‖ ^ 2) ^ 2
      ∂TauCeti.Probability.properComplexGaussianMeasure 0 A) =
      (A.trace.re) ^ 2 + (A ^ 2).trace.re := by
  let μ := TauCeti.Probability.properComplexGaussianMeasure (0 : Fin M → ℂ) A
  have hcast :
      ((∫ h : Fin M → ℂ, (∑ i : Fin M, ‖h i‖ ^ 2) ^ 2 ∂μ : ℝ) : ℂ) =
        ∫ h : Fin M → ℂ, (((∑ i : Fin M, ‖h i‖ ^ 2) ^ 2 : ℝ) : ℂ) ∂μ :=
    (_root_.integral_ofReal (μ := μ)
      (f := fun h : Fin M → ℂ ↦ (∑ i : Fin M, ‖h i‖ ^ 2) ^ 2)).symm
  have hexpand (h : Fin M → ℂ) :
      (((∑ i : Fin M, ‖h i‖ ^ 2) ^ 2 : ℝ) : ℂ) =
        ∑ i : Fin M, ∑ j : Fin M, (h i * star (h i) * h j * star (h j)) := by
    rw [sq, Complex.ofReal_mul, Complex.ofReal_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, ← Complex.star_def]
    ring
  have hint4 (i j : Fin M) :
      Integrable (fun h : Fin M → ℂ ↦ h i * star (h i) * h j * star (h j)) μ :=
    integrable_mul_conj_mul_conj_properComplexGaussian A i i j j
  have hval4 (i j : Fin M) :
      (∫ h : Fin M → ℂ, h i * star (h i) * h j * star (h j) ∂μ) =
        A i i * A j j + A i j * A j i :=
    integral_mul_conj_mul_conj_properComplexGaussian hA i i j j
  have hsum_split :
      (∑ i : Fin M, ∑ j : Fin M, (A i i * A j j + A i j * A j i)) =
        A.trace ^ 2 + (A ^ 2).trace := by
    simp_rw [Finset.sum_add_distrib]
    congr 1
    · simp only [Matrix.trace, Matrix.diag, sq, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
    · simp only [sq, Matrix.trace, Matrix.diag, Matrix.mul_apply]
  have hre := congrArg Complex.re
    (show ((∫ h : Fin M → ℂ, (∑ i : Fin M, ‖h i‖ ^ 2) ^ 2 ∂μ : ℝ) : ℂ) =
        ((A.trace.re : ℂ) ^ 2 + ((A ^ 2).trace.re : ℂ)) by
      rw [hcast]
      simp_rw [hexpand]
      rw [integral_finsetSum Finset.univ fun i _ ↦
        integrable_finsetSum Finset.univ fun j _ ↦ hint4 i j]
      simp_rw [fun i ↦ integral_finsetSum Finset.univ fun j _ ↦ hint4 i j, hval4]
      conv_lhs =>
        rw [hsum_split, hermitian_trace_eq_re hA.isHermitian,
          hermitian_trace_eq_re (hA.isHermitian.pow 2)])
  simpa [sq] using hre

private lemma sq_integral_le_integral_sq {α : Type*} [MeasurableSpace α]
    {P : Measure α} [IsProbabilityMeasure P] {f : α → ℝ}
    (hf : Integrable f P) (hf2 : Integrable (fun x ↦ f x ^ 2) P) :
    (∫ x, f x ∂P) ^ 2 ≤ ∫ x, f x ^ 2 ∂P := by
  set m := ∫ x, f x ∂P
  have hnn : 0 ≤ ∫ x, (f x - m) ^ 2 ∂P := integral_nonneg fun x ↦ sq_nonneg _
  have hexp : (fun x ↦ (f x - m) ^ 2) = fun x ↦ f x ^ 2 - (2 * m) * f x + m ^ 2 := by
    funext x
    ring
  have h1 : Integrable (fun x ↦ f x ^ 2 - (2 * m) * f x) P := hf2.sub (hf.const_mul (2 * m))
  rw [hexp, integral_add h1 (integrable_const _), integral_sub hf2 (hf.const_mul _),
    integral_const_mul, integral_const, probReal_univ, one_smul] at hnn
  linarith

private def condCascadedCov {M N : ℕ} (β_k : ℝ) (G : Matrix (Fin M) (Fin N) ℂ)
    (Φ_k : Matrix (Fin N) (Fin N) ℂ) (R : Matrix (Fin N) (Fin N) ℂ)
    (φ_err : Fin N → ℝ) : Matrix (Fin M) (Fin M) ℂ :=
  (β_k : ℂ) • (G * Φ_k * (phaseErrorMatrix φ_err * R * (phaseErrorMatrix φ_err)ᴴ) * Φ_kᴴ * Gᴴ)

private lemma condCascadedCov_posSemidef {M N : ℕ} {β_k : ℝ} (hβ : 0 ≤ β_k)
    (G : Matrix (Fin M) (Fin N) ℂ) (Φ_k : Matrix (Fin N) (Fin N) ℂ)
    {R : Matrix (Fin N) (Fin N) ℂ} (hR : R.PosSemidef) (φ_err : Fin N → ℝ) :
    (condCascadedCov β_k G Φ_k R φ_err).PosSemidef := by
  rw [condCascadedCov, ← cond_cov_cascadedChannelVec hβ G Φ_k hR φ_err]
  simpa using Matrix.PosSemidef.one.mul_mul_conjTranspose_same
    ((Real.sqrt β_k : ℂ) • (G * Φ_k * phaseErrorMatrix φ_err * CFC.sqrt R))

private lemma condCascadedCov_apply_continuous_and_bounded {M N : ℕ} (β_k : ℝ)
    (G : Matrix (Fin M) (Fin N) ℂ) (Φ_k : Matrix (Fin N) (Fin N) ℂ)
    (R : Matrix (Fin N) (Fin N) ℂ) (i j : Fin M) :
    Continuous (fun φ_err : Fin N → ℝ ↦ condCascadedCov β_k G Φ_k R φ_err i j) ∧
      ∃ B : ℝ, ∀ φ_err : Fin N → ℝ, ‖condCascadedCov β_k G Φ_k R φ_err i j‖ ≤ B := by
  let X := G * Φ_k
  let Y := Φ_kᴴ * Gᴴ
  have hmul3 (C : Matrix (Fin N) (Fin N) ℂ) :
      ((β_k : ℂ) • (X * C * Y)) i j =
        ∑ a : Fin N, ∑ b : Fin N, ((β_k : ℂ) * X i a * Y b j) * C a b := by
    simp only [Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    ring
  have hentry (φ_err : Fin N → ℝ) :
      condCascadedCov β_k G Φ_k R φ_err i j =
        ∑ a : Fin N, ∑ b : Fin N,
          ((β_k : ℂ) * X i a * Y b j) *
            (R a b * (Complex.exp (Complex.I * (φ_err a : ℂ)) *
              star (Complex.exp (Complex.I * (φ_err b : ℂ))))) := by
    have hassoc : condCascadedCov β_k G Φ_k R φ_err =
        (β_k : ℂ) • (X * (phaseErrorMatrix φ_err * R * (phaseErrorMatrix φ_err)ᴴ) * Y) := by
      simp only [condCascadedCov, X, Y, Matrix.mul_assoc]
    rw [hassoc, hmul3]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    congr 1
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, phaseErrorMatrix_apply, ite_mul,
      zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, apply_ite star, star_zero,
      mul_ite, mul_zero]
    ring
  constructor
  · simp_rw [hentry]
    fun_prop
  · refine ⟨∑ a : Fin N, ∑ b : Fin N, ‖(β_k : ℂ) * X i a * Y b j‖ * ‖R a b‖, fun φ_err ↦ ?_⟩
    rw [hentry]
    calc
      ‖∑ a : Fin N, ∑ b : Fin N,
          ((β_k : ℂ) * X i a * Y b j) *
            (R a b * (Complex.exp (Complex.I * (φ_err a : ℂ)) *
              star (Complex.exp (Complex.I * (φ_err b : ℂ)))))‖
        ≤ ∑ a : Fin N, ‖∑ b : Fin N,
            ((β_k : ℂ) * X i a * Y b j) *
              (R a b * (Complex.exp (Complex.I * (φ_err a : ℂ)) *
                star (Complex.exp (Complex.I * (φ_err b : ℂ)))))‖ :=
          norm_sum_le _ _
      _ ≤ ∑ a : Fin N, ∑ b : Fin N,
            ‖((β_k : ℂ) * X i a * Y b j) *
              (R a b * (Complex.exp (Complex.I * (φ_err a : ℂ)) *
                star (Complex.exp (Complex.I * (φ_err b : ℂ)))))‖ :=
          Finset.sum_le_sum fun a _ ↦ norm_sum_le _ _
      _ = ∑ a : Fin N, ∑ b : Fin N, ‖(β_k : ℂ) * X i a * Y b j‖ * ‖R a b‖ := by
          refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
          simp only [norm_mul, norm_star, Complex.norm_exp_I_mul_ofReal, mul_one]

private lemma integral_condCascadedCov_apply {M N : ℕ} (β_k : ℝ)
    (G : Matrix (Fin M) (Fin N) ℂ) (Φ_k : Matrix (Fin N) (Fin N) ℂ)
    {R : Matrix (Fin N) (Fin N) ℂ} (hdiag : ∀ n : Fin N, R n n = 1)
    {ν : Measure ℝ} (hν : IsSymmetricPhaseErrorLaw ν) (i j : Fin M) :
    (∫ φ_err : Fin N → ℝ, condCascadedCov β_k G Φ_k R φ_err i j
      ∂phaseErrorProductMeasure N ν) =
      cascadedCovariance β_k G Φ_k R (phaseErrorCF ν) i j := by
  have : IsProbabilityMeasure ν := hν.1
  have hint_mat (a b : Fin N) :
      Integrable (fun φ_err : Fin N → ℝ ↦
        (phaseErrorMatrix φ_err * R * (phaseErrorMatrix φ_err)ᴴ) a b)
        (phaseErrorProductMeasure N ν) := by
    have hentry (φ_err : Fin N → ℝ) :
        (phaseErrorMatrix φ_err * R * (phaseErrorMatrix φ_err)ᴴ) a b =
          R a b * (Complex.exp (Complex.I * (φ_err a : ℂ)) *
            star (Complex.exp (Complex.I * (φ_err b : ℂ)))) := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, phaseErrorMatrix_apply, ite_mul,
        zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, apply_ite star, star_zero,
        mul_ite, mul_zero]
      ring
    have hcont : Continuous (fun φ_err : Fin N → ℝ ↦
        (phaseErrorMatrix φ_err * R * (phaseErrorMatrix φ_err)ᴴ) a b) := by
      simp_rw [hentry]
      fun_prop
    refine Integrable.of_bound hcont.aestronglyMeasurable ‖R a b‖
      (ae_of_all _ fun φ_err ↦ ?_)
    rw [hentry, norm_mul, norm_mul, norm_star, Complex.norm_exp_I_mul_ofReal,
      Complex.norm_exp_I_mul_ofReal]
    simp
  let X := G * Φ_k
  let Y := Φ_kᴴ * Gᴴ
  have hassoc (C : Matrix (Fin N) (Fin N) ℂ) :
      (β_k : ℂ) • (G * Φ_k * C * Φ_kᴴ * Gᴴ) = (β_k : ℂ) • (X * C * Y) := by
    simp only [X, Y, Matrix.mul_assoc]
  have hmul3 (C : Matrix (Fin N) (Fin N) ℂ) :
      ((β_k : ℂ) • (X * C * Y)) i j =
        ∑ a : Fin N, ∑ b : Fin N, ((β_k : ℂ) * X i a * Y b j) * C a b := by
    simp only [Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    ring
  simp_rw [condCascadedCov, hassoc, hmul3]
  rw [cascadedCovariance_def, hassoc, hmul3]
  rw [integral_finsetSum Finset.univ fun a _ ↦
    integrable_finsetSum Finset.univ fun b _ ↦ (hint_mat a b).const_mul _]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [integral_finsetSum Finset.univ fun b _ ↦ (hint_mat a b).const_mul _]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [integral_const_mul, integral_phaseErrorMatrix_conj_mul_apply hν hdiag]

/-- Mean squared norm `𝔼[‖h̄_k‖²] = tr(R̄_k)` of the cascaded channel vector `h̄_k` under general
correlated Rayleigh fading with unit-diagonal `R` and i.i.d. symmetric phase errors `ν`. -/
theorem integral_norm_sq_cascadedChannelVec {M N : ℕ} {β_k : ℝ} (hβ : 0 ≤ β_k)
    (G : Matrix (Fin M) (Fin N) ℂ) (Φ_k : Matrix (Fin N) (Fin N) ℂ)
    {R : Matrix (Fin N) (Fin N) ℂ} (hR : R.PosSemidef) (hdiag : ∀ n : Fin N, R n n = 1)
    {ν : Measure ℝ} (hν : IsSymmetricPhaseErrorLaw ν) :
    let μ := (cascadedJointMeasure N ν).map
      (fun ω : (Fin N → ℝ) × (Fin N → ℂ) ↦ cascadedChannelVec β_k G Φ_k R ω.1 ω.2)
    (∫ h : Fin M → ℂ, ∑ i : Fin M, ‖h i‖ ^ 2 ∂μ) =
      (cascadedCovariance β_k G Φ_k R (phaseErrorCF ν)).trace.re := by
  dsimp only
  have : IsProbabilityMeasure ν := hν.1
  have hmeas_pair :
      AEMeasurable (fun ω : (Fin N → ℝ) × (Fin N → ℂ) ↦ cascadedChannelVec β_k G Φ_k R ω.1 ω.2)
        (cascadedJointMeasure N ν) :=
    (continuous_cascadedChannelVec β_k G Φ_k R).aemeasurable
  have hcont_sum : Continuous (fun h : Fin M → ℂ ↦ ∑ i : Fin M, ‖h i‖ ^ 2) := by
    fun_prop
  rw [integral_map hmeas_pair hcont_sum.aestronglyMeasurable,
    integral_finsetSum Finset.univ fun i _ ↦
      integrable_cascadedChannelVec_norm_sq β_k G Φ_k R i]
  simp only [Matrix.trace, Matrix.diag, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hcov := covariance_cascadedChannelVec hβ G Φ_k hR hdiag hν i i
  have hcast :
      ((∫ ω : (Fin N → ℝ) × (Fin N → ℂ),
          ‖cascadedChannelVec β_k G Φ_k R ω.1 ω.2 i‖ ^ 2 ∂cascadedJointMeasure N ν : ℝ) : ℂ) =
        ∫ ω : (Fin N → ℝ) × (Fin N → ℂ),
          cascadedChannelVec β_k G Φ_k R ω.1 ω.2 i *
            star (cascadedChannelVec β_k G Φ_k R ω.1 ω.2 i) ∂cascadedJointMeasure N ν := by
    have hofReal :
        ((∫ ω : (Fin N → ℝ) × (Fin N → ℂ),
            ‖cascadedChannelVec β_k G Φ_k R ω.1 ω.2 i‖ ^ 2 ∂cascadedJointMeasure N ν : ℝ) : ℂ) =
          ∫ ω : (Fin N → ℝ) × (Fin N → ℂ),
            ((‖cascadedChannelVec β_k G Φ_k R ω.1 ω.2 i‖ ^ 2 : ℝ) : ℂ)
          ∂cascadedJointMeasure N ν :=
      (_root_.integral_ofReal (μ := cascadedJointMeasure N ν)
        (f := fun ω : (Fin N → ℝ) × (Fin N → ℂ) ↦
          ‖cascadedChannelVec β_k G Φ_k R ω.1 ω.2 i‖ ^ 2)).symm
    rw [hofReal]
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    dsimp only
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simpa using congrArg Complex.re (hcast.trans hcov)

/-- Unit average transmit power normalization `𝔼[‖f_k‖²] = 1` of the MRT precoder `f_k`
(Section III.A, line 172). -/
theorem integral_norm_sq_mrtPrecoder {M : ℕ} {μ : Measure (Fin M → ℂ)}
    (hint : Integrable (fun h : Fin M → ℂ ↦ ∑ i : Fin M, ‖h i‖ ^ 2) μ)
    (htr : 0 < ∫ h : Fin M → ℂ, ∑ i : Fin M, ‖h i‖ ^ 2 ∂μ) :
    (∫ h : Fin M → ℂ, ∑ i : Fin M, ‖mrtPrecoder μ h i‖ ^ 2 ∂μ) = 1 := by
  let t : ℝ := ∫ h : Fin M → ℂ, ∑ i : Fin M, ‖h i‖ ^ 2 ∂μ
  have hint_i (i : Fin M) : Integrable (fun h : Fin M → ℂ ↦ ‖h i‖ ^ 2) μ := by
    have haes : AEStronglyMeasurable (fun h : Fin M → ℂ ↦ ‖h i‖ ^ 2) μ :=
      ((continuous_apply i).norm.pow 2).aestronglyMeasurable
    refine hint.mono' haes (ae_of_all _ fun h ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact Finset.single_le_sum (fun j _ ↦ sq_nonneg (‖h j‖)) (Finset.mem_univ i)
  have hpt : (fun h : Fin M → ℂ ↦ ∑ i : Fin M, ‖mrtPrecoder μ h i‖ ^ 2) =
      fun h : Fin M → ℂ ↦ ∑ i : Fin M, t⁻¹ * ‖h i‖ ^ 2 := by
    funext h
    simp only [mrtPrecoder_def, Pi.smul_apply, Complex.real_smul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), mul_pow, inv_pow,
      Real.sq_sqrt htr.le]
    rfl
  rw [hpt, integral_finsetSum Finset.univ fun i _ ↦ (hint_i i).const_mul t⁻¹]
  simp_rw [integral_const_mul]
  rw [← Finset.mul_sum, ← integral_finsetSum Finset.univ fun i _ ↦ hint_i i]
  exact inv_mul_cancel₀ htr.ne'

/-- Desired signal power `|𝔼[h̄_kᴴ f_k]|² = tr(R̄_k)` under MRT precoding for general correlated
Rayleigh fading with unit-diagonal `R` and i.i.d. symmetric phase errors `ν` (Appendix A,
Eqs. (18)--(19)). -/
theorem mrt_signal_expectation_cascaded {M N : ℕ} {β_k : ℝ} (hβ : 0 ≤ β_k)
    (G : Matrix (Fin M) (Fin N) ℂ) (Φ_k : Matrix (Fin N) (Fin N) ℂ)
    {R : Matrix (Fin N) (Fin N) ℂ} (hR : R.PosSemidef) (hdiag : ∀ n : Fin N, R n n = 1)
    {ν : Measure ℝ} (hν : IsSymmetricPhaseErrorLaw ν)
    (htr : 0 < (cascadedCovariance β_k G Φ_k R (phaseErrorCF ν)).trace.re) :
    let μ := (cascadedJointMeasure N ν).map
      (fun ω : (Fin N → ℝ) × (Fin N → ℂ) ↦ cascadedChannelVec β_k G Φ_k R ω.1 ω.2)
    ‖∫ h : Fin M → ℂ, cvecInner h (mrtPrecoder μ h) ∂μ‖ ^ 2 =
      (cascadedCovariance β_k G Φ_k R (phaseErrorCF ν)).trace.re := by
  dsimp only
  let μ := (cascadedJointMeasure N ν).map
    (fun ω : (Fin N → ℝ) × (Fin N → ℂ) ↦ cascadedChannelVec β_k G Φ_k R ω.1 ω.2)
  let R_bar := cascadedCovariance β_k G Φ_k R (phaseErrorCF ν)
  let c : ℝ := (Real.sqrt R_bar.trace.re)⁻¹
  have hnorm : (∫ h : Fin M → ℂ, ∑ i : Fin M, ‖h i‖ ^ 2 ∂μ) = R_bar.trace.re :=
    integral_norm_sq_cascadedChannelVec hβ G Φ_k hR hdiag hν
  have hinner (h : Fin M → ℂ) :
      cvecInner h (mrtPrecoder μ h) = (c : ℂ) * ((∑ i : Fin M, ‖h i‖ ^ 2 : ℝ) : ℂ) := by
    rw [mrtPrecoder_def, hnorm]
    have hsmul : cvecInner h (c • h) = (c : ℂ) * cvecInner h h := by
      simp only [cvecInner_def, Pi.smul_apply, Complex.real_smul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    rw [hsmul, cvecInner_self]
  have hint_eq :
      (∫ h : Fin M → ℂ, cvecInner h (mrtPrecoder μ h) ∂μ) = (c : ℂ) * (R_bar.trace.re : ℂ) := by
    simp_rw [hinner]
    have hofReal :
        (∫ h : Fin M → ℂ, ((∑ i : Fin M, ‖h i‖ ^ 2 : ℝ) : ℂ) ∂μ) =
          ((∫ h : Fin M → ℂ, ∑ i : Fin M, ‖h i‖ ^ 2 ∂μ : ℝ) : ℂ) :=
      _root_.integral_ofReal (μ := μ) (f := fun h : Fin M → ℂ ↦ ∑ i : Fin M, ‖h i‖ ^ 2)
    rw [integral_const_mul, hofReal, hnorm]
  rw [hint_eq, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), Real.norm_of_nonneg htr.le,
    mul_pow, inv_pow, Real.sq_sqrt htr.le]
  field_simp [htr.ne']

private lemma cond_fourth_moment_cascadedChannelVec {M N : ℕ} {β_k : ℝ} (hβ : 0 ≤ β_k)
    (G : Matrix (Fin M) (Fin N) ℂ) (Φ_k : Matrix (Fin N) (Fin N) ℂ)
    {R : Matrix (Fin N) (Fin N) ℂ} (hR : R.PosSemidef) (φ_err : Fin N → ℝ) :
    (∫ z : Fin N → ℂ,
        (∑ i : Fin M, ‖cascadedChannelVec β_k G Φ_k R φ_err z i‖ ^ 2) ^ 2
      ∂TauCeti.Probability.properComplexGaussianMeasure 0 1) =
      ((condCascadedCov β_k G Φ_k R φ_err).trace.re) ^ 2 +
        ∑ i : Fin M, ∑ j : Fin M,
          (((condCascadedCov β_k G Φ_k R φ_err i j).re) ^ 2 +
            ((condCascadedCov β_k G Φ_k R φ_err i j).im) ^ 2) := by
  have hcont_z : Continuous (fun z : Fin N → ℂ ↦ cascadedChannelVec β_k G Φ_k R φ_err z) := by
    refine continuous_pi fun i ↦ ?_
    simp only [cascadedChannelVec_def, Matrix.mulVec, dotProduct]
    fun_prop
  have hcont_fourth : Continuous (fun h : Fin M → ℂ ↦ (∑ i : Fin M, ‖h i‖ ^ 2) ^ 2) := by
    fun_prop
  have hmap_int :
      (∫ z : Fin N → ℂ,
          (∑ i : Fin M, ‖cascadedChannelVec β_k G Φ_k R φ_err z i‖ ^ 2) ^ 2
        ∂TauCeti.Probability.properComplexGaussianMeasure 0 1) =
        ∫ h : Fin M → ℂ, (∑ i : Fin M, ‖h i‖ ^ 2) ^ 2
          ∂((TauCeti.Probability.properComplexGaussianMeasure 0 1).map
            (fun z : Fin N → ℂ ↦ cascadedChannelVec β_k G Φ_k R φ_err z)) :=
    (integral_map hcont_z.aemeasurable hcont_fourth.aestronglyMeasurable).symm
  rw [hmap_int, cond_law_cascadedChannelVec, cond_cov_cascadedChannelVec hβ G Φ_k hR φ_err]
  change (∫ h : Fin M → ℂ, (∑ i : Fin M, ‖h i‖ ^ 2) ^ 2
      ∂TauCeti.Probability.properComplexGaussianMeasure 0 (condCascadedCov β_k G Φ_k R φ_err)) = _
  have hpos_φ := condCascadedCov_posSemidef hβ G Φ_k hR φ_err
  rw [integral_sq_sum_norm_sq_properComplexGaussianMeasure hpos_φ,
    hermitian_sq_trace_re_eq_sum_norm_sq hpos_φ.isHermitian]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  ring

private lemma integral_condCascadedCov_fourth_ge {M N : ℕ} {β_k : ℝ} (hβ : 0 ≤ β_k)
    (G : Matrix (Fin M) (Fin N) ℂ) (Φ_k : Matrix (Fin N) (Fin N) ℂ)
    {R : Matrix (Fin N) (Fin N) ℂ} (hR : R.PosSemidef) (hdiag : ∀ n : Fin N, R n n = 1)
    {ν : Measure ℝ} (hν : IsSymmetricPhaseErrorLaw ν) :
    let R_bar := cascadedCovariance β_k G Φ_k R (phaseErrorCF ν)
    R_bar.trace.re ^ 2 + (R_bar ^ 2).trace.re ≤
      ∫ φ_err : Fin N → ℝ,
        (((condCascadedCov β_k G Φ_k R φ_err).trace.re) ^ 2 +
          ∑ i : Fin M, ∑ j : Fin M,
            (((condCascadedCov β_k G Φ_k R φ_err i j).re) ^ 2 +
              ((condCascadedCov β_k G Φ_k R φ_err i j).im) ^ 2))
      ∂phaseErrorProductMeasure N ν := by
  dsimp only
  have : IsProbabilityMeasure ν := hν.1
  let μ_φ := phaseErrorProductMeasure N ν
  let R_bar := cascadedCovariance β_k G Φ_k R (phaseErrorCF ν)
  have hint_entry (i j : Fin M) :
      Integrable (fun φ_err : Fin N → ℝ ↦ condCascadedCov β_k G Φ_k R φ_err i j) μ_φ := by
    obtain ⟨hcont, B, hB⟩ := condCascadedCov_apply_continuous_and_bounded β_k G Φ_k R i j
    exact Integrable.of_bound hcont.aestronglyMeasurable B (ae_of_all _ hB)
  have hint_re (i j : Fin M) :
      Integrable (fun φ_err : Fin N → ℝ ↦ (condCascadedCov β_k G Φ_k R φ_err i j).re) μ_φ :=
    (hint_entry i j).re
  have hint_im (i j : Fin M) :
      Integrable (fun φ_err : Fin N → ℝ ↦ (condCascadedCov β_k G Φ_k R φ_err i j).im) μ_φ :=
    (hint_entry i j).im
  have hint_re_sq (i j : Fin M) :
      Integrable (fun φ_err : Fin N → ℝ ↦ ((condCascadedCov β_k G Φ_k R φ_err i j).re) ^ 2)
        μ_φ := by
    obtain ⟨hcont, B, hB⟩ := condCascadedCov_apply_continuous_and_bounded β_k G Φ_k R i j
    refine Integrable.of_bound ((Complex.continuous_re.comp hcont).pow 2).aestronglyMeasurable
      (B ^ 2) (ae_of_all _ fun φ_err ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    simpa [sq_abs] using
      pow_le_pow_left₀ (abs_nonneg _) ((Complex.abs_re_le_norm _).trans (hB φ_err)) 2
  have hint_im_sq (i j : Fin M) :
      Integrable (fun φ_err : Fin N → ℝ ↦ ((condCascadedCov β_k G Φ_k R φ_err i j).im) ^ 2)
        μ_φ := by
    obtain ⟨hcont, B, hB⟩ := condCascadedCov_apply_continuous_and_bounded β_k G Φ_k R i j
    refine Integrable.of_bound ((Complex.continuous_im.comp hcont).pow 2).aestronglyMeasurable
      (B ^ 2) (ae_of_all _ fun φ_err ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    simpa [sq_abs] using
      pow_le_pow_left₀ (abs_nonneg _) ((Complex.abs_im_le_norm _).trans (hB φ_err)) 2
  have hint_ij_sq (i j : Fin M) :
      Integrable (fun φ_err : Fin N → ℝ ↦
        ((condCascadedCov β_k G Φ_k R φ_err i j).re) ^ 2 +
          ((condCascadedCov β_k G Φ_k R φ_err i j).im) ^ 2) μ_φ :=
    (hint_re_sq i j).add (hint_im_sq i j)
  have hint_tr :
      Integrable (fun φ_err : Fin N → ℝ ↦ (condCascadedCov β_k G Φ_k R φ_err).trace.re) μ_φ := by
    have htr_fn : (fun φ_err : Fin N → ℝ ↦ (condCascadedCov β_k G Φ_k R φ_err).trace.re) =
        fun φ_err ↦ ∑ i : Fin M, (condCascadedCov β_k G Φ_k R φ_err i i).re := by
      funext φ_err
      simp [Matrix.trace, Matrix.diag, Complex.re_sum]
    rw [htr_fn]
    exact integrable_finsetSum Finset.univ fun i _ ↦ hint_re i i
  have hint_tr_sq :
      Integrable (fun φ_err : Fin N → ℝ ↦ ((condCascadedCov β_k G Φ_k R φ_err).trace.re) ^ 2)
        μ_φ := by
    choose hcont_d B hB using fun i : Fin M ↦
      condCascadedCov_apply_continuous_and_bounded β_k G Φ_k R i i
    have hcont_tr :
        Continuous (fun φ_err : Fin N → ℝ ↦ (condCascadedCov β_k G Φ_k R φ_err).trace.re) := by
      have htr_fn : (fun φ_err : Fin N → ℝ ↦ (condCascadedCov β_k G Φ_k R φ_err).trace.re) =
          fun φ_err ↦ ∑ i : Fin M, (condCascadedCov β_k G Φ_k R φ_err i i).re := by
        funext φ_err
        simp [Matrix.trace, Matrix.diag, Complex.re_sum]
      rw [htr_fn]
      have hcomp (i : Fin M) :
          Continuous (fun φ_err : Fin N → ℝ ↦ (condCascadedCov β_k G Φ_k R φ_err i i).re) :=
        Complex.continuous_re.comp (hcont_d i)
      fun_prop
    refine Integrable.of_bound (hcont_tr.pow 2).aestronglyMeasurable
      ((∑ i : Fin M, |B i|) ^ 2) (ae_of_all _ fun φ_err ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have habs : |(condCascadedCov β_k G Φ_k R φ_err).trace.re| ≤ ∑ i : Fin M, |B i| := by
      simp only [Matrix.trace, Matrix.diag, Complex.re_sum]
      calc
        |∑ i : Fin M, (condCascadedCov β_k G Φ_k R φ_err i i).re|
          ≤ ∑ i : Fin M, |(condCascadedCov β_k G Φ_k R φ_err i i).re| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin M, |B i| :=
            Finset.sum_le_sum fun i _ ↦
              ((Complex.abs_re_le_norm _).trans (hB i φ_err)).trans (le_abs_self _)
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) habs 2
  have hre_int (i j : Fin M) :
      (∫ φ_err : Fin N → ℝ, (condCascadedCov β_k G Φ_k R φ_err i j).re ∂μ_φ) =
        (R_bar i j).re := by
    have h1 :
        (∫ φ_err : Fin N → ℝ, (condCascadedCov β_k G Φ_k R φ_err i j).re ∂μ_φ) =
          (∫ φ_err : Fin N → ℝ, condCascadedCov β_k G Φ_k R φ_err i j ∂μ_φ).re :=
      _root_.integral_re (hint_entry i j)
    rw [h1, integral_condCascadedCov_apply β_k G Φ_k hdiag hν i j]
  have him_int (i j : Fin M) :
      (∫ φ_err : Fin N → ℝ, (condCascadedCov β_k G Φ_k R φ_err i j).im ∂μ_φ) =
        (R_bar i j).im := by
    have h1 :
        (∫ φ_err : Fin N → ℝ, (condCascadedCov β_k G Φ_k R φ_err i j).im ∂μ_φ) =
          (∫ φ_err : Fin N → ℝ, condCascadedCov β_k G Φ_k R φ_err i j ∂μ_φ).im :=
      _root_.integral_im (hint_entry i j)
    rw [h1, integral_condCascadedCov_apply β_k G Φ_k hdiag hν i j]
  have htr_int_eq :
      (∫ φ_err : Fin N → ℝ, (condCascadedCov β_k G Φ_k R φ_err).trace.re ∂μ_φ) =
        R_bar.trace.re := by
    simp only [Matrix.trace, Matrix.diag, Complex.re_sum]
    rw [integral_finsetSum Finset.univ fun i _ ↦ hint_re i i]
    refine Finset.sum_congr rfl fun i _ ↦ hre_int i i
  have htr_sq_le :
      R_bar.trace.re ^ 2 ≤
        ∫ φ_err : Fin N → ℝ, ((condCascadedCov β_k G Φ_k R φ_err).trace.re) ^ 2 ∂μ_φ := by
    rw [← htr_int_eq]
    exact sq_integral_le_integral_sq hint_tr hint_tr_sq
  have hentry_sq_le (i j : Fin M) :
      (R_bar i j).re ^ 2 + (R_bar i j).im ^ 2 ≤
        ∫ φ_err : Fin N → ℝ,
          (((condCascadedCov β_k G Φ_k R φ_err i j).re) ^ 2 +
            ((condCascadedCov β_k G Φ_k R φ_err i j).im) ^ 2) ∂μ_φ := by
    rw [integral_add (hint_re_sq i j) (hint_im_sq i j), ← hre_int i j, ← him_int i j]
    exact add_le_add
      (sq_integral_le_integral_sq (hint_re i j) (hint_re_sq i j))
      (sq_integral_le_integral_sq (hint_im i j) (hint_im_sq i j))
  have hR_bar_psd : R_bar.PosSemidef :=
    posSemidef_cascadedCovariance hβ G Φ_k hR hν.sq_phaseErrorCF_le_one
  have hint_sum_sq :
      Integrable (fun φ_err : Fin N → ℝ ↦
        ∑ i : Fin M, ∑ j : Fin M,
          (((condCascadedCov β_k G Φ_k R φ_err i j).re) ^ 2 +
            ((condCascadedCov β_k G Φ_k R φ_err i j).im) ^ 2)) μ_φ :=
    integrable_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ hint_ij_sq i j
  rw [integral_add hint_tr_sq hint_sum_sq,
    integral_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ hint_ij_sq i j]
  refine add_le_add htr_sq_le ?_
  rw [hermitian_sq_trace_re_eq_sum_norm_sq hR_bar_psd.isHermitian]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [integral_finsetSum Finset.univ fun j _ ↦ hint_ij_sq i j]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hnorm_ij : ‖R_bar i j‖ ^ 2 = (R_bar i j).re ^ 2 + (R_bar i j).im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  rw [hnorm_ij]
  exact hentry_sq_le i j

/-- Lower bound on the total received signal-plus-interference power
`𝔼[|h̄_kᴴ f_k|²] ≥ tr(R̄_k) + tr(R̄_k²) / tr(R̄_k)` under MRT precoding for general correlated
Rayleigh fading with unit-diagonal `R` and i.i.d. symmetric phase errors `ν` (Appendix A,
Eq. (20)). -/
theorem mrt_total_power_expectation_cascaded_ge {M N : ℕ} {β_k : ℝ} (hβ : 0 ≤ β_k)
    (G : Matrix (Fin M) (Fin N) ℂ) (Φ_k : Matrix (Fin N) (Fin N) ℂ)
    {R : Matrix (Fin N) (Fin N) ℂ} (hR : R.PosSemidef) (hdiag : ∀ n : Fin N, R n n = 1)
    {ν : Measure ℝ} (hν : IsSymmetricPhaseErrorLaw ν)
    (htr : 0 < (cascadedCovariance β_k G Φ_k R (phaseErrorCF ν)).trace.re) :
    let μ := (cascadedJointMeasure N ν).map
      (fun ω : (Fin N → ℝ) × (Fin N → ℂ) ↦ cascadedChannelVec β_k G Φ_k R ω.1 ω.2)
    let R_bar := cascadedCovariance β_k G Φ_k R (phaseErrorCF ν)
    R_bar.trace.re + (R_bar ^ 2).trace.re / R_bar.trace.re ≤
      ∫ h : Fin M → ℂ, ‖cvecInner h (mrtPrecoder μ h)‖ ^ 2 ∂μ := by
  dsimp only
  have : IsProbabilityMeasure ν := hν.1
  let μ := (cascadedJointMeasure N ν).map
    (fun ω : (Fin N → ℝ) × (Fin N → ℂ) ↦ cascadedChannelVec β_k G Φ_k R ω.1 ω.2)
  let R_bar := cascadedCovariance β_k G Φ_k R (phaseErrorCF ν)
  let c : ℝ := (Real.sqrt R_bar.trace.re)⁻¹
  have hnorm : (∫ h : Fin M → ℂ, ∑ i : Fin M, ‖h i‖ ^ 2 ∂μ) = R_bar.trace.re :=
    integral_norm_sq_cascadedChannelVec hβ G Φ_k hR hdiag hν
  have hnorm_sq_eq (h : Fin M → ℂ) :
      ‖cvecInner h (mrtPrecoder μ h)‖ ^ 2 =
        (R_bar.trace.re)⁻¹ * (∑ i : Fin M, ‖h i‖ ^ 2) ^ 2 := by
    rw [mrtPrecoder_def, hnorm]
    have hsmul : cvecInner h (c • h) = (c : ℂ) * ((∑ i : Fin M, ‖h i‖ ^ 2 : ℝ) : ℂ) := by
      have h1 : cvecInner h (c • h) = (c : ℂ) * cvecInner h h := by
        simp only [cvecInner_def, Pi.smul_apply, Complex.real_smul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        ring
      rw [h1, cvecInner_self]
    rw [hsmul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
      Real.norm_of_nonneg (Finset.sum_nonneg fun i _ ↦ sq_nonneg _),
      mul_pow, inv_pow, Real.sq_sqrt htr.le]
  have hmeas_pair :
      AEMeasurable (fun ω : (Fin N → ℝ) × (Fin N → ℂ) ↦ cascadedChannelVec β_k G Φ_k R ω.1 ω.2)
        (cascadedJointMeasure N ν) :=
    (continuous_cascadedChannelVec β_k G Φ_k R).aemeasurable
  have hcont_fourth : Continuous (fun h : Fin M → ℂ ↦ (∑ i : Fin M, ‖h i‖ ^ 2) ^ 2) := by
    fun_prop
  have hlhs_eq :
      (∫ h : Fin M → ℂ, ‖cvecInner h (mrtPrecoder μ h)‖ ^ 2 ∂μ) =
        (R_bar.trace.re)⁻¹ *
          ∫ ω : (Fin N → ℝ) × (Fin N → ℂ),
            (∑ i : Fin M, ‖cascadedChannelVec β_k G Φ_k R ω.1 ω.2 i‖ ^ 2) ^ 2
          ∂cascadedJointMeasure N ν := by
    simp_rw [hnorm_sq_eq]
    rw [integral_const_mul, integral_map hmeas_pair hcont_fourth.aestronglyMeasurable]
  have hfourth_le :
      R_bar.trace.re ^ 2 + (R_bar ^ 2).trace.re ≤
        ∫ ω : (Fin N → ℝ) × (Fin N → ℂ),
          (∑ i : Fin M, ‖cascadedChannelVec β_k G Φ_k R ω.1 ω.2 i‖ ^ 2) ^ 2
        ∂cascadedJointMeasure N ν := by
    rw [cascadedJointMeasure_def,
      integral_prod _ (integrable_cascadedChannelVec_sq_sum_norm_sq β_k G Φ_k R)]
    simp_rw [cond_fourth_moment_cascadedChannelVec hβ G Φ_k hR]
    exact integral_condCascadedCov_fourth_ge hβ G Φ_k hR hdiag hν
  rw [hlhs_eq]
  have hmul_le := mul_le_mul_of_nonneg_left hfourth_le (inv_nonneg.mpr htr.le)
  have hrew : R_bar.trace.re + (R_bar ^ 2).trace.re / R_bar.trace.re =
      (R_bar.trace.re)⁻¹ * (R_bar.trace.re ^ 2 + (R_bar ^ 2).trace.re) := by
    field_simp [htr.ne']
  rw [hrew]
  exact hmul_le

/-- Universal upper bound `γ_k^{UatF} ≤ γ_k(R̄_k, σ₀)` comparing the true UatF downlink SNR with
MRT precoding under general correlated Rayleigh fading and i.i.d. symmetric phase errors against
the closed-form Gaussian approximation of Proposition 1 (Section III.A, Eqs. (7)--(8)). -/
theorem uatfSNR_cascadedChannelVec_le_closedFormSNR {M N : ℕ} {β_k : ℝ} (hβ : 0 ≤ β_k)
    (G : Matrix (Fin M) (Fin N) ℂ) (Φ_k : Matrix (Fin N) (Fin N) ℂ)
    {R : Matrix (Fin N) (Fin N) ℂ} (hR : R.PosSemidef) (hdiag : ∀ n : Fin N, R n n = 1)
    {ν : Measure ℝ} (hν : IsSymmetricPhaseErrorLaw ν)
    (htr : 0 < (cascadedCovariance β_k G Φ_k R (phaseErrorCF ν)).trace.re)
    {σ₀ : ℝ} (hσ : 0 ≤ σ₀) :
    let μ := (cascadedJointMeasure N ν).map
      (fun ω : (Fin N → ℝ) × (Fin N → ℂ) ↦ cascadedChannelVec β_k G Φ_k R ω.1 ω.2)
    uatfSNR μ (mrtPrecoder μ) σ₀ ≤
      closedFormSNR (cascadedCovariance β_k G Φ_k R (phaseErrorCF ν)) σ₀ := by
  dsimp only
  let μ := (cascadedJointMeasure N ν).map
    (fun ω : (Fin N → ℝ) × (Fin N → ℂ) ↦ cascadedChannelVec β_k G Φ_k R ω.1 ω.2)
  let R_bar := cascadedCovariance β_k G Φ_k R (phaseErrorCF ν)
  have hsig :
      ‖∫ h : Fin M → ℂ, cvecInner h (mrtPrecoder μ h) ∂μ‖ ^ 2 = R_bar.trace.re :=
    mrt_signal_expectation_cascaded hβ G Φ_k hR hdiag hν htr
  have htot :
      R_bar.trace.re + (R_bar ^ 2).trace.re / R_bar.trace.re ≤
        ∫ h : Fin M → ℂ, ‖cvecInner h (mrtPrecoder μ h)‖ ^ 2 ∂μ :=
    mrt_total_power_expectation_cascaded_ge hβ G Φ_k hR hdiag hν htr
  have hR_bar_psd : R_bar.PosSemidef :=
    posSemidef_cascadedCovariance hβ G Φ_k hR hν.sq_phaseErrorCF_le_one
  have hsq_pos : 0 < (R_bar ^ 2).trace.re :=
    hermitian_sq_trace_re_pos hR_bar_psd.isHermitian htr
  have hden_pos : 0 < (R_bar ^ 2).trace.re / R_bar.trace.re + σ₀ :=
    add_pos_of_pos_of_nonneg (div_pos hsq_pos htr) hσ
  have hden_le :
      (R_bar ^ 2).trace.re / R_bar.trace.re + σ₀ ≤
        (∫ h : Fin M → ℂ, ‖cvecInner h (mrtPrecoder μ h)‖ ^ 2 ∂μ) - R_bar.trace.re + σ₀ := by
    linarith
  rw [uatfSNR_def, closedFormSNR_def, hsig]
  calc
    R_bar.trace.re /
        ((∫ h : Fin M → ℂ, ‖cvecInner h (mrtPrecoder μ h)‖ ^ 2 ∂μ) - R_bar.trace.re + σ₀)
      ≤ R_bar.trace.re / ((R_bar ^ 2).trace.re / R_bar.trace.re + σ₀) :=
        div_le_div_of_nonneg_left htr.le hden_pos hden_le
    _ = (R_bar.trace.re) ^ 2 / ((R_bar ^ 2).trace.re + σ₀ * R_bar.trace.re) := by
        have hden_ne : (R_bar ^ 2).trace.re + σ₀ * R_bar.trace.re ≠ 0 :=
          (add_pos_of_pos_of_nonneg hsq_pos (mul_nonneg hσ htr.le)).ne'
        have hsub :
            (R_bar ^ 2).trace.re / R_bar.trace.re + σ₀ =
              ((R_bar ^ 2).trace.re + σ₀ * R_bar.trace.re) / R_bar.trace.re := by
          rw [add_div, mul_div_cancel_right₀ _ htr.ne']
        rw [hsub]
        field_simp [htr.ne', hden_ne]

end Papers.arxiv_2205_15710
