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

public import Papers.arxiv_2205_15710.GradientAscent

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.SpecialFunctions.BesselI

/-!
# Formalization Notes Counterexamples on Genuine System Carriers

This module provides compiling Lean 4 counterexamples on genuine system carriers for every
mathematical discrepancy documented in `Papers/arxiv_2205_15710/README.md`
(`## Formalization Notes`) for Anastasios Papazafeiropoulos, Zaid Abdullah, Pandelis Kourtessis,
Steven Kisseleff, and Ioannis Krikidis, *"Coverage Probability of STAR-RIS assisted Massive MIMO
systems with Correlation and Phase Errors"* (`arXiv:2205.15710v1`):

1. **Cascaded channel non-Gaussianity and UatF SNR discrepancy (Section II.B & Eq. (8))**:
   `Papers.arxiv_2205_15710.erratum_cascadedChannelVec_not_gaussian`,
   `Papers.arxiv_2205_15710.erratum_uatfSNR_ne_closedFormSNR_correlated`, and the
   multi-antenna interior-ES von Mises standing-hypothesis refutation
   `Papers.arxiv_2205_15710.erratum_uatfSNR_ne_closedFormSNR_standing_witness`.
2. **Effective correlation unit-diagonal normalization (Section II.B vs. Eq. (4))**:
   `Papers.arxiv_2205_15710.erratum_phaseErrorMatrix_conj_mul_requires_unit_diag`.
3. **Missing summation index `n` in Proposition 2 (Eq. (9) & Eq. (23))**:
   `Papers.arxiv_2205_15710.erratum_coverage_missing_index_n`.
4. **Wirtinger gradient of `I_k` in Lemma 1 (Eq. (16) vs. Eq. (29))**:
   `Papers.arxiv_2205_15710.erratum_wirtingerGradInterf_factor_two` and
   `Papers.arxiv_2205_15710.erratum_wirtingerGradInterf_scalar_trace`.
5. **PGA projection amplitude factor (Eq. (12))**:
   `Papers.arxiv_2205_15710.erratum_pga_projection_amplitude`.
6. **Appendix A MRT intermediate step & Appendix B Gamma PDF constant**:
   `Papers.arxiv_2205_15710.erratum_mrt_signal_intermediate_step` and
   `Papers.arxiv_2205_15710.erratum_unitMeanGamma_pdf_constant`.

## Main declarations

* `Papers.arxiv_2205_15710.erratum_cascadedChannelVec_not_gaussian`
* `Papers.arxiv_2205_15710.erratum_uatfSNR_ne_closedFormSNR_correlated`
* `Papers.arxiv_2205_15710.erratum_uatfSNR_ne_closedFormSNR_standing_witness`
* `Papers.arxiv_2205_15710.erratum_phaseErrorMatrix_conj_mul_requires_unit_diag`
* `Papers.arxiv_2205_15710.erratum_coverage_missing_index_n`
* `Papers.arxiv_2205_15710.erratum_wirtingerGradInterf_factor_two`
* `Papers.arxiv_2205_15710.erratum_wirtingerGradInterf_scalar_trace`
* `Papers.arxiv_2205_15710.erratum_pga_projection_amplitude`
* `Papers.arxiv_2205_15710.erratum_mrt_signal_intermediate_step`
* `Papers.arxiv_2205_15710.erratum_unitMeanGamma_pdf_constant`

## Source correspondence

* Section II.B (line 144 & Eq. (4)), Section III.A (Eq. (8)), Appendix A (Eq. (18)):
  `erratum_cascadedChannelVec_not_gaussian`, `erratum_uatfSNR_ne_closedFormSNR_correlated`,
  `erratum_uatfSNR_ne_closedFormSNR_standing_witness`,
  `erratum_phaseErrorMatrix_conj_mul_requires_unit_diag`, `erratum_mrt_signal_intermediate_step`.
* Section III.B (Eq. (9)), Appendix B (Eq. (23) & line 344):
  `erratum_coverage_missing_index_n`, `erratum_unitMeanGamma_pdf_constant`.
* Section III.C (Eqs. (12), (16)), Appendix C (Eq. (29)):
  `erratum_wirtingerGradInterf_factor_two`, `erratum_wirtingerGradInterf_scalar_trace`,
  `erratum_pga_projection_amplitude`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped BigOperators ComplexOrder Matrix MatrixOrder NNReal Topology

namespace Papers.arxiv_2205_15710

/-! ### Section 1: Matrix & Trigonometric Helpers -/

private lemma diagonal_conj_apply {N : ℕ} (d : Fin N → ℂ)
    (M : Matrix (Fin N) (Fin N) ℂ) (a b : Fin N) :
    (Matrix.diagonal d * M * (Matrix.diagonal d)ᴴ) a b = d a * M a b * star (d b) := by
  rw [Matrix.diagonal_conjTranspose, Matrix.mul_diagonal, Matrix.diagonal_mul]
  rfl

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

private lemma integral_cexp_nat_mul_uniformPhaseError (n : ℕ) (hn : n ≠ 0) :
    (∫ θ : ℝ, Complex.exp (Complex.I * ((n : ℝ) * θ : ℂ)) ∂uniformPhaseErrorMeasure) = 0 := by
  have : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  have h1 := TauCeti.Probability.integral_fourier_vonMisesMeasure 0 le_rfl (n : ℤ)
  have hnat : ((n : ℤ).natAbs : ℝ) = (n : ℝ) := by simp
  have hn_real : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  rw [hnat, Real.besselI_zero, Real.besselI_zero, ite_eq_right hn_real, ite_eq_left rfl,
    zero_div, Complex.ofReal_zero, mul_zero] at h1
  have hmap :
      (∫ θ : ℝ, Complex.exp (Complex.I * ((n : ℝ) * θ : ℂ)) ∂uniformPhaseErrorMeasure) =
        ∫ x : AddCircle (2 * Real.pi), fourier (n : ℤ) x
          ∂TauCeti.Probability.vonMisesMeasure 0 0 := by
    rw [uniformPhaseErrorMeasure_def, vonMisesPhaseErrorMeasure_def,
      TauCeti.Probability.vonMisesAngleMeasure_def]
    have hm : Measurable (fun x : AddCircle (2 * Real.pi) ↦
        (AddCircle.equivIco (2 * Real.pi) (-Real.pi) x : ℝ)) :=
      measurable_subtype_coe.comp
        (AddCircle.measurableEquivIco (2 * Real.pi) (-Real.pi)).measurable
    rw [integral_map hm.aemeasurable (by fun_prop)]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    have hcoe : ((AddCircle.equivIco (2 * Real.pi) (-Real.pi) x : ℝ) : AddCircle (2 * Real.pi)) =
        x := (AddCircle.equivIco (2 * Real.pi) (-Real.pi)).symm_apply_apply x
    conv_rhs => rw [← hcoe]
    rw [fourier_coe_apply]
    refine congrArg Complex.exp ?_
    have hpi : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
    push_cast
    field_simp [hpi]
  rw [hmap, h1]

private lemma integral_cos_uniformPhaseError :
    (∫ θ : ℝ, Real.cos θ ∂uniformPhaseErrorMeasure) = 0 := by
  have h : (∫ θ : ℝ, Complex.exp (Complex.I * (θ : ℂ)) ∂uniformPhaseErrorMeasure) = 0 := by
    simpa using integral_cexp_nat_mul_uniformPhaseError 1 one_ne_zero
  have hint : Integrable (fun θ : ℝ ↦ Complex.exp (Complex.I * (θ : ℂ)))
      uniformPhaseErrorMeasure := by
    have : IsProbabilityMeasure uniformPhaseErrorMeasure := isSymmetricPhaseErrorLaw_uniform.1
    refine Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun θ ↦ ?_)
    rw [Complex.norm_exp_I_mul_ofReal]
  have hre := congrArg Complex.re h
  rw [← RCLike.re_eq_complex_re, ← integral_re hint, RCLike.re_eq_complex_re] at hre
  simpa [Complex.exp_re] using hre

private lemma integral_sin_uniformPhaseError :
    (∫ θ : ℝ, Real.sin θ ∂uniformPhaseErrorMeasure) = 0 := by
  have h : (∫ θ : ℝ, Complex.exp (Complex.I * (θ : ℂ)) ∂uniformPhaseErrorMeasure) = 0 := by
    simpa using integral_cexp_nat_mul_uniformPhaseError 1 one_ne_zero
  have hint : Integrable (fun θ : ℝ ↦ Complex.exp (Complex.I * (θ : ℂ)))
      uniformPhaseErrorMeasure := by
    have : IsProbabilityMeasure uniformPhaseErrorMeasure := isSymmetricPhaseErrorLaw_uniform.1
    refine Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun θ ↦ ?_)
    rw [Complex.norm_exp_I_mul_ofReal]
  have him := congrArg Complex.im h
  rw [← RCLike.im_eq_complex_im, ← integral_im hint, RCLike.im_eq_complex_im] at him
  simpa [Complex.exp_im] using him

private lemma integral_cos_two_mul_uniformPhaseError :
    (∫ θ : ℝ, Real.cos (2 * θ) ∂uniformPhaseErrorMeasure) = 0 := by
  have h :
      (∫ θ : ℝ, Complex.exp (Complex.I * ((2 * θ : ℝ) : ℂ)) ∂uniformPhaseErrorMeasure) = 0 := by
    simpa [Complex.ofReal_mul] using integral_cexp_nat_mul_uniformPhaseError 2 (by decide)
  have hint : Integrable (fun θ : ℝ ↦ Complex.exp (Complex.I * ((2 * θ : ℝ) : ℂ)))
      uniformPhaseErrorMeasure := by
    have : IsProbabilityMeasure uniformPhaseErrorMeasure := isSymmetricPhaseErrorLaw_uniform.1
    refine Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun θ ↦ ?_)
    rw [Complex.norm_exp_I_mul_ofReal]
  have hre := congrArg Complex.re h
  rw [← RCLike.re_eq_complex_re, ← integral_re hint, RCLike.re_eq_complex_re] at hre
  simpa [Complex.exp_re] using hre

private lemma integral_sin_two_mul_uniformPhaseError :
    (∫ θ : ℝ, Real.sin (2 * θ) ∂uniformPhaseErrorMeasure) = 0 := by
  have h :
      (∫ θ : ℝ, Complex.exp (Complex.I * ((2 * θ : ℝ) : ℂ)) ∂uniformPhaseErrorMeasure) = 0 := by
    simpa [Complex.ofReal_mul] using integral_cexp_nat_mul_uniformPhaseError 2 (by decide)
  have hint : Integrable (fun θ : ℝ ↦ Complex.exp (Complex.I * ((2 * θ : ℝ) : ℂ)))
      uniformPhaseErrorMeasure := by
    have : IsProbabilityMeasure uniformPhaseErrorMeasure := isSymmetricPhaseErrorLaw_uniform.1
    refine Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun θ ↦ ?_)
    rw [Complex.norm_exp_I_mul_ofReal]
  have him := congrArg Complex.im h
  rw [← RCLike.im_eq_complex_im, ← integral_im hint, RCLike.im_eq_complex_im] at him
  simpa [Complex.exp_im] using him

/-! ### Section 2: Compiling Counterexamples on Genuine Carriers -/

private def ex1G : Matrix (Fin 1) (Fin 2) ℂ :=
  losChannelMatrix 1 2 1 1 1 (1 / 4) 0 0 0 0

private def ex1R : Matrix (Fin 2) (Fin 2) ℂ :=
  normUpaCorrelationMatrix 2 2 (1 / 4) (1 / 4) 1

private def ex1Phi : Matrix (Fin 2) (Fin 2) ℂ :=
  pbmMatrix (fun _ : Fin 2 ↦ (1 : ℝ)) (fun _ : Fin 2 ↦ (0 : ℝ))

private def ex1Measure : Measure (Fin 1 → ℂ) :=
  (cascadedJointMeasure 2 uniformPhaseErrorMeasure).map
    (fun ω : (Fin 2 → ℝ) × (Fin 2 → ℂ) ↦ cascadedChannelVec 1 ex1G ex1Phi ex1R ω.1 ω.2)

private def ex1Cov : Matrix (Fin 1) (Fin 1) ℂ :=
  cascadedCovariance 1 ex1G ex1Phi ex1R (phaseErrorCF uniformPhaseErrorMeasure)

private lemma ex1G_apply (n : Fin 2) : ex1G 0 n = 1 := by
  simp [ex1G, losChannelMatrix_apply]

private lemma ex1Phi_eq_one : ex1Phi = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ex1Phi, pbmMatrix_apply, pbmDiag_apply]

private lemma ex1R_posSemidef : ex1R.PosSemidef :=
  posSemidef_normUpaCorrelationMatrix 2 2 (1 / 4) (1 / 4) 1

private lemma ex1R_diag (n : Fin 2) : ex1R n n = 1 :=
  normUpaCorrelationMatrix_diag 2 2 (1 / 4) (1 / 4) 1 n

private lemma ex1R_01 : ex1R 0 1 = ((2 / Real.pi : ℝ) : ℂ) := by
  rw [ex1R, normUpaCorrelationMatrix_def, sincDistMatrix_apply]
  simp only [Fin.val_zero, Fin.val_one]
  have hnorm : ‖upaElementPos 2 (1 / 4) (1 / 4) 0 - upaElementPos 2 (1 / 4) (1 / 4) 1‖ =
      1 / 4 := by
    rw [EuclideanSpace.norm_eq]
    simp only [Fin.sum_univ_three, PiLp.sub_apply, upaElementPos_apply_zero,
      upaElementPos_apply_one, upaElementPos_apply_two, Real.norm_eq_abs, sq_abs]
    rw [show (0 - 0) ^ 2 + (((0 % 2 : ℕ) : ℝ) * (1 / 4) - ((1 % 2 : ℕ) : ℝ) * (1 / 4)) ^ 2 +
      (((0 / 2 : ℕ) : ℝ) * (1 / 4) - ((1 / 2 : ℕ) : ℝ) * (1 / 4)) ^ 2 = (1 / 4) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  rw [hnorm]
  congr 1
  have harg : 2 * Real.pi / 1 * (1 / 4) = Real.pi / 2 := by ring
  rw [harg, Real.sinc_of_ne_zero (by positivity), Real.sin_pi_div_two]
  field_simp [Real.pi_ne_zero]

private lemma ex1R_10 : ex1R 1 0 = ((2 / Real.pi : ℝ) : ℂ) := by
  have h := (ex1R_posSemidef.isHermitian.apply 1 0).symm
  rw [h, ex1R_01, Complex.star_def, Complex.conj_ofReal]

private lemma ex1Cov_00 : ex1Cov 0 0 = 2 := by
  rw [ex1Cov, phaseErrorCF_uniform, cascadedCovariance_def, effectiveCorrelation_of_cf_zero,
    ex1Phi_eq_one, Matrix.conjTranspose_one, Matrix.mul_one, Matrix.mul_one,
    Matrix.smul_apply, smul_eq_mul, Complex.ofReal_one, one_mul,
    Matrix.mul_apply, Fin.sum_univ_two, Matrix.mul_apply, Matrix.mul_apply,
    Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [Matrix.conjTranspose_apply, Matrix.one_apply, zero_ne_one, one_ne_zero, ↓reduceIte,
    mul_zero, mul_one, ex1G_apply, star_one, add_zero, zero_add]
  norm_num

private lemma ex1Cov_posSemidef : ex1Cov.PosSemidef :=
  posSemidef_cascadedCovariance zero_le_one ex1G ex1Phi ex1R_posSemidef
    isSymmetricPhaseErrorLaw_uniform.sq_phaseErrorCF_le_one

private lemma ex1_fourth_moment_gaussian :
    (∫ h : Fin 1 → ℂ, ‖h 0‖ ^ 4
      ∂TauCeti.Probability.properComplexGaussianMeasure 0 ex1Cov) = 8 := by
  have h4 := integral_mul_conj_mul_conj_properComplexGaussian ex1Cov_posSemidef 0 0 0 0
  simp only [ex1Cov_00] at h4
  have hre := congrArg Complex.re h4
  have hint4 := integrable_mul_conj_mul_conj_properComplexGaussian ex1Cov 0 0 0 0
  rw [← RCLike.re_eq_complex_re, ← integral_re hint4, RCLike.re_eq_complex_re] at hre
  have heq4 (h : Fin 1 → ℂ) : (h 0 * star (h 0) * h 0 * star (h 0)).re = ‖h 0‖ ^ 4 := by
    have hm : h 0 * star (h 0) * h 0 * star (h 0) =
        ((Complex.normSq (h 0) ^ 2 : ℝ) : ℂ) := by
      have h1 : h 0 * star (h 0) = ((Complex.normSq (h 0) : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.mul_conj]
      calc
        h 0 * star (h 0) * h 0 * star (h 0)
          = (h 0 * star (h 0)) * (h 0 * star (h 0)) := by ring
        _ = ((Complex.normSq (h 0) : ℝ) : ℂ) * ((Complex.normSq (h 0) : ℝ) : ℂ) := by
            rw [h1]
        _ = ((Complex.normSq (h 0) ^ 2 : ℝ) : ℂ) := by push_cast; ring
    rw [hm, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    ring
  simp_rw [heq4] at hre
  norm_num at hre
  exact hre

private lemma ex1_integrable_fourth_moment :
    Integrable (fun ω : (Fin 2 → ℝ) × (Fin 2 → ℂ) ↦
      ‖cascadedChannelVec 1 ex1G ex1Phi ex1R ω.1 ω.2 0‖ ^ 4)
      (cascadedJointMeasure 2 uniformPhaseErrorMeasure) := by
  have hprob_u : IsProbabilityMeasure uniformPhaseErrorMeasure := isSymmetricPhaseErrorLaw_uniform.1
  let A := (Real.sqrt 1 : ℂ) • (ex1G * ex1Phi)
  let B := CFC.sqrt ex1R
  let C : ℝ := ∑ a : Fin 2, ∑ n : Fin 2, ‖A 0 a‖ * ‖B a n‖
  have hbound (ω : (Fin 2 → ℝ) × (Fin 2 → ℂ)) :
      ‖cascadedChannelVec 1 ex1G ex1Phi ex1R ω.1 ω.2 0‖ ≤ C * (‖ω.2 0‖ + ‖ω.2 1‖) := by
    have hmat :
        (Real.sqrt 1 : ℂ) • (ex1G * ex1Phi * phaseErrorMatrix ω.1 * B) =
          A * phaseErrorMatrix ω.1 * B := by
      simp only [A, B, Matrix.smul_mul, Matrix.mul_assoc]
    have hexpr : cascadedChannelVec 1 ex1G ex1Phi ex1R ω.1 ω.2 0 =
        ∑ a : Fin 2, ∑ n : Fin 2,
          A 0 a * Complex.exp (Complex.I * (ω.1 a : ℂ)) * B a n * ω.2 n := by
      rw [cascadedChannelVec_def, hmat]
      simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, phaseErrorMatrix_apply,
        mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_mul]
      rw [Finset.sum_comm]
    rw [hexpr]
    calc
      ‖∑ a : Fin 2, ∑ n : Fin 2,
          A 0 a * Complex.exp (Complex.I * (ω.1 a : ℂ)) * B a n * ω.2 n‖
        ≤ ∑ a : Fin 2, ‖∑ n : Fin 2,
            A 0 a * Complex.exp (Complex.I * (ω.1 a : ℂ)) * B a n * ω.2 n‖ :=
          norm_sum_le _ _
      _ ≤ ∑ a : Fin 2, ∑ n : Fin 2,
            ‖A 0 a * Complex.exp (Complex.I * (ω.1 a : ℂ)) * B a n * ω.2 n‖ :=
          Finset.sum_le_sum fun a _ ↦ norm_sum_le _ _
      _ = ∑ a : Fin 2, ∑ n : Fin 2, (‖A 0 a‖ * ‖B a n‖) * ‖ω.2 n‖ := by
          refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
          simp only [norm_mul, Complex.norm_exp_I_mul_ofReal, mul_one]
      _ ≤ ∑ a : Fin 2, ∑ n : Fin 2, (‖A 0 a‖ * ‖B a n‖) * (‖ω.2 0‖ + ‖ω.2 1‖) := by
          refine Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun n _ ↦ ?_
          refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
          fin_cases n
          · exact le_add_of_nonneg_right (norm_nonneg _)
          · exact le_add_of_nonneg_left (norm_nonneg _)
      _ = C * (‖ω.2 0‖ + ‖ω.2 1‖) := by simp only [C, Finset.sum_mul]
  have hdom_z :
      Integrable (fun z : Fin 2 → ℂ ↦ 8 * C ^ 4 * (‖z 0‖ ^ 4 + ‖z 1‖ ^ 4))
        (TauCeti.Probability.properComplexGaussianMeasure 0 1) := by
    have hz0 := (TauCeti.Probability.memLp_apply_properComplexGaussianMeasure
      (0 : Fin 2 → ℂ) 1 0 4 (by simp)).integrable_norm_pow (by simp)
    have hz1 := (TauCeti.Probability.memLp_apply_properComplexGaussianMeasure
      (0 : Fin 2 → ℂ) 1 1 4 (by simp)).integrable_norm_pow (by simp)
    exact (hz0.add hz1).const_mul (8 * C ^ 4)
  have hdom := hdom_z.comp_snd (phaseErrorProductMeasure 2 uniformPhaseErrorMeasure)
  have hcont : Continuous (fun ω : (Fin 2 → ℝ) × (Fin 2 → ℂ) ↦
      ‖cascadedChannelVec 1 ex1G ex1Phi ex1R ω.1 ω.2 0‖ ^ 4) :=
    (continuous_cascadedChannelVec_apply 1 ex1G ex1Phi ex1R 0).norm.pow 4
  refine hdom.mono' hcont.aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) 4)]
  have hC0 : 0 ≤ C := Finset.sum_nonneg fun a _ ↦ Finset.sum_nonneg fun n _ ↦
    mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have h1 := pow_le_pow_left₀ (norm_nonneg _) (hbound ω) 4
  have h2 : (‖ω.2 0‖ + ‖ω.2 1‖) ^ 4 ≤ 8 * (‖ω.2 0‖ ^ 4 + ‖ω.2 1‖ ^ 4) := by
    have ha : 0 ≤ ‖ω.2 0‖ := norm_nonneg _
    have hb : 0 ≤ ‖ω.2 1‖ := norm_nonneg _
    nlinarith [sq_nonneg (‖ω.2 0‖ - ‖ω.2 1‖), sq_nonneg (‖ω.2 0‖ ^ 2 - ‖ω.2 1‖ ^ 2)]
  calc
    ‖cascadedChannelVec 1 ex1G ex1Phi ex1R ω.1 ω.2 0‖ ^ 4
      ≤ (C * (‖ω.2 0‖ + ‖ω.2 1‖)) ^ 4 := h1
    _ = C ^ 4 * (‖ω.2 0‖ + ‖ω.2 1‖) ^ 4 := by ring
    _ ≤ C ^ 4 * (8 * (‖ω.2 0‖ ^ 4 + ‖ω.2 1‖ ^ 4)) :=
        mul_le_mul_of_nonneg_left h2 (pow_nonneg hC0 4)
    _ = 8 * C ^ 4 * (‖ω.2 0‖ ^ 4 + ‖ω.2 1‖ ^ 4) := by ring

private lemma ex1_cond_fourth_moment (φ_err : Fin 2 → ℝ) :
    (∫ z : Fin 2 → ℂ, ‖cascadedChannelVec 1 ex1G ex1Phi ex1R φ_err z 0‖ ^ 4
      ∂TauCeti.Probability.properComplexGaussianMeasure 0 1) =
      8 + 32 / Real.pi * Real.cos (φ_err 0 - φ_err 1) +
        32 / Real.pi ^ 2 * Real.cos (φ_err 0 - φ_err 1) ^ 2 := by
  let L_φ : Matrix (Fin 1) (Fin 2) ℂ :=
    (Real.sqrt 1 : ℂ) • (ex1G * ex1Phi * phaseErrorMatrix φ_err * CFC.sqrt ex1R)
  let C_φ : Matrix (Fin 1) (Fin 1) ℂ := L_φ * L_φᴴ
  have hC_eq : C_φ = (1 : ℂ) • (ex1G * ex1Phi * (phaseErrorMatrix φ_err * ex1R *
      (phaseErrorMatrix φ_err)ᴴ) * ex1Phiᴴ * ex1Gᴴ) :=
    cond_cov_cascadedChannelVec zero_le_one ex1G ex1Phi ex1R_posSemidef φ_err
  have hC_pos : C_φ.PosSemidef := by
    change (L_φ * L_φᴴ).PosSemidef
    simpa using Matrix.PosSemidef.one.mul_mul_conjTranspose_same L_φ
  have hC_00 : C_φ 0 0 =
      ((2 + 4 / Real.pi * Real.cos (φ_err 0 - φ_err 1) : ℝ) : ℂ) := by
    rw [hC_eq, ex1Phi_eq_one]
    simp only [one_smul, Matrix.conjTranspose_one, Matrix.mul_one]
    have hentry (a b : Fin 2) :
        (phaseErrorMatrix φ_err * ex1R * (phaseErrorMatrix φ_err)ᴴ) a b =
          ex1R a b * (Complex.exp (Complex.I * (φ_err a : ℂ)) *
            star (Complex.exp (Complex.I * (φ_err b : ℂ)))) := by
      rw [phaseErrorMatrix_def, diagonal_conj_apply]
      ring
    have hmul : (ex1G * (phaseErrorMatrix φ_err * ex1R * (phaseErrorMatrix φ_err)ᴴ) * ex1Gᴴ) 0 0 =
        ∑ a : Fin 2, ∑ b : Fin 2,
          (phaseErrorMatrix φ_err * ex1R * (phaseErrorMatrix φ_err)ᴴ) a b := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, ex1G_apply 0,
        ex1G_apply 1, star_one, one_mul, mul_one]
      ring
    rw [hmul]
    simp only [Fin.sum_univ_two, hentry, ex1R_diag 0, ex1R_diag 1, ex1R_01, ex1R_10]
    have hdiag (a : Fin 2) : Complex.exp (Complex.I * (φ_err a : ℂ)) *
        star (Complex.exp (Complex.I * (φ_err a : ℂ))) = 1 := by
      rw [Complex.star_def, ← Complex.exp_conj]
      simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul]
      rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    have hoff01 : Complex.exp (Complex.I * (φ_err 0 : ℂ)) *
        star (Complex.exp (Complex.I * (φ_err 1 : ℂ))) =
        Complex.exp (((φ_err 0 - φ_err 1 : ℝ) : ℂ) * Complex.I) := by
      rw [Complex.star_def, ← Complex.exp_conj]
      simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul]
      rw [← Complex.exp_add]
      congr 1; push_cast; ring
    have hoff10 : Complex.exp (Complex.I * (φ_err 1 : ℂ)) *
        star (Complex.exp (Complex.I * (φ_err 0 : ℂ))) =
        Complex.exp (-(((φ_err 0 - φ_err 1 : ℝ) : ℂ) * Complex.I)) := by
      rw [Complex.star_def, ← Complex.exp_conj]
      simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul]
      rw [← Complex.exp_add]
      congr 1; push_cast; ring
    rw [hdiag 0, hdiag 1, hoff01, hoff10, Complex.exp_mul_I, ← neg_mul, Complex.exp_mul_I]
    simp only [Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_cos]
    push_cast
    ring
  have hmap_z :
      (∫ z : Fin 2 → ℂ, ‖cascadedChannelVec 1 ex1G ex1Phi ex1R φ_err z 0‖ ^ 4
        ∂TauCeti.Probability.properComplexGaussianMeasure 0 1) =
        ∫ h : Fin 1 → ℂ, ‖h 0‖ ^ 4
          ∂TauCeti.Probability.properComplexGaussianMeasure 0 C_φ := by
    rw [← cond_law_cascadedChannelVec 1 ex1G ex1Phi ex1R φ_err]
    have hm_z : Measurable (fun z : Fin 2 → ℂ ↦ cascadedChannelVec 1 ex1G ex1Phi ex1R φ_err z) :=
      ((continuous_cascadedChannelVec 1 ex1G ex1Phi ex1R).comp
        (continuous_const.prodMk continuous_id)).measurable
    have hcont4 : Continuous (fun h : Fin 1 → ℂ ↦ ‖h 0‖ ^ 4) := by fun_prop
    rw [integral_map hm_z.aemeasurable hcont4.aestronglyMeasurable]
  rw [hmap_z]
  have h4 := integral_mul_conj_mul_conj_properComplexGaussian hC_pos 0 0 0 0
  simp only [hC_00] at h4
  have hre := congrArg Complex.re h4
  have hint4 := integrable_mul_conj_mul_conj_properComplexGaussian C_φ 0 0 0 0
  rw [← RCLike.re_eq_complex_re, ← integral_re hint4, RCLike.re_eq_complex_re] at hre
  have heq4 (h : Fin 1 → ℂ) : (h 0 * star (h 0) * h 0 * star (h 0)).re = ‖h 0‖ ^ 4 := by
    have hm : h 0 * star (h 0) * h 0 * star (h 0) =
        ((Complex.normSq (h 0) ^ 2 : ℝ) : ℂ) := by
      have h1 : h 0 * star (h 0) = ((Complex.normSq (h 0) : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.mul_conj]
      calc
        h 0 * star (h 0) * h 0 * star (h 0)
          = (h 0 * star (h 0)) * (h 0 * star (h 0)) := by ring
        _ = ((Complex.normSq (h 0) : ℝ) : ℂ) * ((Complex.normSq (h 0) : ℝ) : ℂ) := by
            rw [h1]
        _ = ((Complex.normSq (h 0) ^ 2 : ℝ) : ℂ) := by push_cast; ring
    rw [hm, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    ring
  simp_rw [heq4] at hre
  rw [hre]
  have hadd :
      ((2 + 4 / Real.pi * Real.cos (φ_err 0 - φ_err 1) : ℝ) : ℂ) *
          ((2 + 4 / Real.pi * Real.cos (φ_err 0 - φ_err 1) : ℝ) : ℂ) +
        ((2 + 4 / Real.pi * Real.cos (φ_err 0 - φ_err 1) : ℝ) : ℂ) *
          ((2 + 4 / Real.pi * Real.cos (φ_err 0 - φ_err 1) : ℝ) : ℂ) =
      ((2 * (2 + 4 / Real.pi * Real.cos (φ_err 0 - φ_err 1)) ^ 2 : ℝ) : ℂ) := by
    push_cast
    ring
  rw [hadd, Complex.ofReal_re]
  ring

private lemma ex1_fourth_moment_actual :
    (∫ h : Fin 1 → ℂ, ‖h 0‖ ^ 4 ∂ex1Measure) = 8 + 16 / Real.pi ^ 2 := by
  have hprob_u : IsProbabilityMeasure uniformPhaseErrorMeasure := isSymmetricPhaseErrorLaw_uniform.1
  have hmeas_vec :
      Measurable (fun ω : (Fin 2 → ℝ) × (Fin 2 → ℂ) ↦
        cascadedChannelVec 1 ex1G ex1Phi ex1R ω.1 ω.2) :=
    (continuous_cascadedChannelVec 1 ex1G ex1Phi ex1R).measurable
  have hcont4 : Continuous (fun h : Fin 1 → ℂ ↦ ‖h 0‖ ^ 4) := by fun_prop
  rw [ex1Measure, integral_map hmeas_vec.aemeasurable hcont4.aestronglyMeasurable,
    cascadedJointMeasure_def, integral_prod _ ex1_integrable_fourth_moment]
  simp_rw [ex1_cond_fourth_moment]
  let μ_φ := phaseErrorProductMeasure 2 uniformPhaseErrorMeasure
  have hprob_φ : IsProbabilityMeasure μ_φ :=
    instIsProbabilityMeasurePhaseErrorProductMeasure 2 uniformPhaseErrorMeasure
  have hind : ProbabilityTheory.iIndepFun (fun n (φ_err : Fin 2 → ℝ) ↦ φ_err n) μ_φ :=
    ProbabilityTheory.iIndepFun_pi fun _ ↦ measurable_id.aemeasurable
  have hind01 : (fun φ_err : Fin 2 → ℝ ↦ φ_err 0) ⟂ᵢ[μ_φ] (fun φ_err : Fin 2 → ℝ ↦ φ_err 1) :=
    hind.indepFun (by decide)
  have hev (n : Fin 2) : μ_φ.map (fun x : Fin 2 → ℝ ↦ x n) = uniformPhaseErrorMeasure :=
    (MeasureTheory.measurePreserving_eval (fun _ : Fin 2 ↦ uniformPhaseErrorMeasure) n).map_eq
  have hcos_id (n : Fin 2) : (∫ φ_err : Fin 2 → ℝ, Real.cos (φ_err n) ∂μ_φ) = 0 := by
    have hm := (integral_map (μ := μ_φ) (φ := fun x : Fin 2 → ℝ ↦ x n) (f := Real.cos)
      (measurable_pi_apply n).aemeasurable Real.continuous_cos.aestronglyMeasurable).symm
    rw [hm, hev n, integral_cos_uniformPhaseError]
  have hsin_id (n : Fin 2) : (∫ φ_err : Fin 2 → ℝ, Real.sin (φ_err n) ∂μ_φ) = 0 := by
    have hm := (integral_map (μ := μ_φ) (φ := fun x : Fin 2 → ℝ ↦ x n) (f := Real.sin)
      (measurable_pi_apply n).aemeasurable Real.continuous_sin.aestronglyMeasurable).symm
    rw [hm, hev n, integral_sin_uniformPhaseError]
  have hcos2 : Continuous fun t : ℝ ↦ Real.cos (2 * t) :=
    Real.continuous_cos.comp (continuous_const.mul continuous_id)
  have hsin2 : Continuous fun t : ℝ ↦ Real.sin (2 * t) :=
    Real.continuous_sin.comp (continuous_const.mul continuous_id)
  have hcos2_id (n : Fin 2) : (∫ φ_err : Fin 2 → ℝ, Real.cos (2 * φ_err n) ∂μ_φ) = 0 := by
    have hm := (integral_map (μ := μ_φ) (φ := fun x : Fin 2 → ℝ ↦ x n)
      (f := fun t : ℝ ↦ Real.cos (2 * t))
      (measurable_pi_apply n).aemeasurable hcos2.aestronglyMeasurable).symm
    rw [hm, hev n, integral_cos_two_mul_uniformPhaseError]
  have hsin2_id (n : Fin 2) : (∫ φ_err : Fin 2 → ℝ, Real.sin (2 * φ_err n) ∂μ_φ) = 0 := by
    have hm := (integral_map (μ := μ_φ) (φ := fun x : Fin 2 → ℝ ↦ x n)
      (f := fun t : ℝ ↦ Real.sin (2 * t))
      (measurable_pi_apply n).aemeasurable hsin2.aestronglyMeasurable).symm
    rw [hm, hev n, integral_sin_two_mul_uniformPhaseError]
  have hint_cos_diff : Integrable (fun φ_err : Fin 2 → ℝ ↦ Real.cos (φ_err 0 - φ_err 1)) μ_φ :=
    Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun _ ↦ Real.abs_cos_le_one _)
  have hint_cos_sq :
      Integrable (fun φ_err : Fin 2 → ℝ ↦ Real.cos (φ_err 0 - φ_err 1) ^ 2) μ_φ :=
    Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun x ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      nlinarith [Real.cos_sq_le_one (x 0 - x 1)])
  have hE_cos_diff : (∫ φ_err : Fin 2 → ℝ, Real.cos (φ_err 0 - φ_err 1) ∂μ_φ) = 0 := by
    have hexp (φ_err : Fin 2 → ℝ) :
        Real.cos (φ_err 0 - φ_err 1) =
          Real.cos (φ_err 0) * Real.cos (φ_err 1) + Real.sin (φ_err 0) * Real.sin (φ_err 1) :=
      Real.cos_sub _ _
    simp_rw [hexp]
    have hi1 : Integrable (fun φ_err : Fin 2 → ℝ ↦ Real.cos (φ_err 0) * Real.cos (φ_err 1)) μ_φ :=
      Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (Real.abs_cos_le_one _) (Real.abs_cos_le_one _)
          (abs_nonneg _) zero_le_one |>.trans_eq (one_mul 1))
    have hi2 : Integrable (fun φ_err : Fin 2 → ℝ ↦ Real.sin (φ_err 0) * Real.sin (φ_err 1)) μ_φ :=
      Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (Real.abs_sin_le_one _) (Real.abs_sin_le_one _)
          (abs_nonneg _) zero_le_one |>.trans_eq (one_mul 1))
    rw [integral_add hi1 hi2]
    have hp1 := hind01.integral_fun_comp_mul_comp
      (measurable_pi_apply 0).aemeasurable (measurable_pi_apply 1).aemeasurable
      Real.continuous_cos.aestronglyMeasurable Real.continuous_cos.aestronglyMeasurable
    have hp2 := hind01.integral_fun_comp_mul_comp
      (measurable_pi_apply 0).aemeasurable (measurable_pi_apply 1).aemeasurable
      Real.continuous_sin.aestronglyMeasurable Real.continuous_sin.aestronglyMeasurable
    change (∫ x, Real.cos (x 0) * Real.cos (x 1) ∂μ_φ) +
      (∫ x, Real.sin (x 0) * Real.sin (x 1) ∂μ_φ) = 0
    rw [hp1, hp2, hcos_id 0, hsin_id 0]
    simp
  have hE_cos_sq : (∫ φ_err : Fin 2 → ℝ, Real.cos (φ_err 0 - φ_err 1) ^ 2 ∂μ_φ) = 1 / 2 := by
    have hexp (φ_err : Fin 2 → ℝ) :
        Real.cos (φ_err 0 - φ_err 1) ^ 2 =
          1 / 2 + (Real.cos (2 * φ_err 0) * Real.cos (2 * φ_err 1) +
            Real.sin (2 * φ_err 0) * Real.sin (2 * φ_err 1)) / 2 := by
      have h1 : Real.cos (φ_err 0 - φ_err 1) ^ 2 =
          (1 + Real.cos (2 * φ_err 0 - 2 * φ_err 1)) / 2 := by
        have hc := Real.cos_two_mul (φ_err 0 - φ_err 1)
        have h2 : 2 * (φ_err 0 - φ_err 1) = 2 * φ_err 0 - 2 * φ_err 1 := by ring
        rw [h2] at hc
        linarith
      rw [h1, Real.cos_sub]
      ring
    simp_rw [hexp]
    have hi1 : Integrable (fun φ_err : Fin 2 → ℝ ↦
        Real.cos (2 * φ_err 0) * Real.cos (2 * φ_err 1)) μ_φ :=
      Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (Real.abs_cos_le_one _) (Real.abs_cos_le_one _)
          (abs_nonneg _) zero_le_one |>.trans_eq (one_mul 1))
    have hi2 : Integrable (fun φ_err : Fin 2 → ℝ ↦
        Real.sin (2 * φ_err 0) * Real.sin (2 * φ_err 1)) μ_φ :=
      Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (Real.abs_sin_le_one _) (Real.abs_sin_le_one _)
          (abs_nonneg _) zero_le_one |>.trans_eq (one_mul 1))
    rw [integral_add (f := fun _ : Fin 2 → ℝ ↦ (1 / 2 : ℝ))
      (g := fun φ_err : Fin 2 → ℝ ↦ (Real.cos (2 * φ_err 0) * Real.cos (2 * φ_err 1) +
        Real.sin (2 * φ_err 0) * Real.sin (2 * φ_err 1)) / 2)
      (integrable_const _) ((hi1.add hi2).div_const 2),
      integral_div (f := fun φ_err : Fin 2 → ℝ ↦ Real.cos (2 * φ_err 0) * Real.cos (2 * φ_err 1) +
        Real.sin (2 * φ_err 0) * Real.sin (2 * φ_err 1)),
      integral_add hi1 hi2]
    have hp1 := hind01.integral_fun_comp_mul_comp
      (measurable_pi_apply 0).aemeasurable (measurable_pi_apply 1).aemeasurable
      hcos2.aestronglyMeasurable hcos2.aestronglyMeasurable
    have hp2 := hind01.integral_fun_comp_mul_comp
      (measurable_pi_apply 0).aemeasurable (measurable_pi_apply 1).aemeasurable
      hsin2.aestronglyMeasurable hsin2.aestronglyMeasurable
    change (∫ _, (1 / 2 : ℝ) ∂μ_φ) + ((∫ x, Real.cos (2 * x 0) * Real.cos (2 * x 1) ∂μ_φ) +
      (∫ x, Real.sin (2 * x 0) * Real.sin (2 * x 1) ∂μ_φ)) / 2 = 1 / 2
    rw [hp1, hp2, hcos2_id 0, hsin2_id 0]
    simp
  rw [integral_add
      (f := fun φ_err : Fin 2 → ℝ ↦ 8 + 32 / Real.pi * Real.cos (φ_err 0 - φ_err 1))
      (g := fun φ_err : Fin 2 → ℝ ↦ 32 / Real.pi ^ 2 * Real.cos (φ_err 0 - φ_err 1) ^ 2)
      ((integrable_const (8 : ℝ)).add (hint_cos_diff.const_mul _)) (hint_cos_sq.const_mul _),
    integral_add (f := fun _ : Fin 2 → ℝ ↦ (8 : ℝ))
      (g := fun φ_err : Fin 2 → ℝ ↦ 32 / Real.pi * Real.cos (φ_err 0 - φ_err 1))
      (integrable_const (8 : ℝ)) (hint_cos_diff.const_mul _),
    integral_const_mul, integral_const_mul, hE_cos_diff, hE_cos_sq]
  simp
  ring

private lemma ex1_second_moment_actual :
    (∫ h : Fin 1 → ℂ, ∑ i : Fin 1, ‖h i‖ ^ 2 ∂ex1Measure) = 2 := by
  have hprob_u : IsProbabilityMeasure uniformPhaseErrorMeasure := isSymmetricPhaseErrorLaw_uniform.1
  have hmeas_vec :
      Measurable (fun ω : (Fin 2 → ℝ) × (Fin 2 → ℂ) ↦
        cascadedChannelVec 1 ex1G ex1Phi ex1R ω.1 ω.2) :=
    (continuous_cascadedChannelVec 1 ex1G ex1Phi ex1R).measurable
  have hcont2 : Continuous (fun h : Fin 1 → ℂ ↦ ‖h 0‖ ^ 2) := by fun_prop
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
  rw [ex1Measure, integral_map hmeas_vec.aemeasurable hcont2.aestronglyMeasurable]
  have hcov := covariance_cascadedChannelVec zero_le_one ex1G ex1Phi ex1R_posSemidef ex1R_diag
    isSymmetricPhaseErrorLaw_uniform 0 0
  have hre := congrArg Complex.re hcov
  have hint2 : Integrable (fun ω : (Fin 2 → ℝ) × (Fin 2 → ℂ) ↦
      cascadedChannelVec 1 ex1G ex1Phi ex1R ω.1 ω.2 0 *
        star (cascadedChannelVec 1 ex1G ex1Phi ex1R ω.1 ω.2 0))
      (cascadedJointMeasure 2 uniformPhaseErrorMeasure) := by
    have hcont : Continuous (fun ω : (Fin 2 → ℝ) × (Fin 2 → ℂ) ↦
        cascadedChannelVec 1 ex1G ex1Phi ex1R ω.1 ω.2 0 *
          star (cascadedChannelVec 1 ex1G ex1Phi ex1R ω.1 ω.2 0)) :=
      (continuous_cascadedChannelVec_apply 1 ex1G ex1Phi ex1R 0).mul
        (continuous_cascadedChannelVec_apply 1 ex1G ex1Phi ex1R 0).star
    refine (ex1_integrable_fourth_moment.add (integrable_const (1 : ℝ))).mono'
      hcont.aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
    rw [norm_mul, norm_star, ← sq, Pi.add_apply]
    nlinarith [sq_nonneg (‖cascadedChannelVec 1 ex1G ex1Phi ex1R ω.1 ω.2 0‖ ^ 2 - 1)]
  rw [← RCLike.re_eq_complex_re, ← integral_re hint2, RCLike.re_eq_complex_re] at hre
  have hnorm_eq (ω : (Fin 2 → ℝ) × (Fin 2 → ℂ)) :
      (cascadedChannelVec 1 ex1G ex1Phi ex1R ω.1 ω.2 0 *
        star (cascadedChannelVec 1 ex1G ex1Phi ex1R ω.1 ω.2 0)).re =
        ‖cascadedChannelVec 1 ex1G ex1Phi ex1R ω.1 ω.2 0‖ ^ 2 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  simp_rw [hnorm_eq] at hre
  change _ = (ex1Cov 0 0).re at hre
  rw [hre, ex1Cov_00]
  norm_num

/-- **Erratum 1a (Section II.B, line 144 — non-Gaussianity of `h̄_k`)**: On a correlated `N = 2`
UPA STAR-RIS (`d_H = d_V = λ / 4`, `r_{01} = normalizedSinc (1 / 2) = 2 / π ≠ 0`) with uniform
phase errors (`m = 0`), the fourth moment of `h̄_k` is `8 + 16 / π² > 8`, strictly exceeding the
fourth moment `8` of `CN(0, R̄_k)`. Hence `h̄_k` is not complex Gaussian `CN(0, R̄_k)`. -/
theorem erratum_cascadedChannelVec_not_gaussian :
    let G := losChannelMatrix 1 2 1 1 1 (1 / 4) 0 0 0 0
    let R := normUpaCorrelationMatrix 2 2 (1 / 4) (1 / 4) 1
    let Φ_k := pbmMatrix (fun _ : Fin 2 ↦ (1 : ℝ)) (fun _ : Fin 2 ↦ (0 : ℝ))
    let μ_actual := (cascadedJointMeasure 2 uniformPhaseErrorMeasure).map
      (fun ω : (Fin 2 → ℝ) × (Fin 2 → ℂ) ↦ cascadedChannelVec 1 G Φ_k R ω.1 ω.2)
    let R_bar := cascadedCovariance 1 G Φ_k R (phaseErrorCF uniformPhaseErrorMeasure)
    (∫ h : Fin 1 → ℂ, ‖h 0‖ ^ 4
      ∂TauCeti.Probability.properComplexGaussianMeasure 0 R_bar) = 8 ∧
    (∫ h : Fin 1 → ℂ, ‖h 0‖ ^ 4 ∂μ_actual) = 8 + 16 / Real.pi ^ 2 ∧
    μ_actual ≠ TauCeti.Probability.properComplexGaussianMeasure 0 R_bar := by
  change (∫ h : Fin 1 → ℂ, ‖h 0‖ ^ 4
      ∂TauCeti.Probability.properComplexGaussianMeasure 0 ex1Cov) = 8 ∧
    (∫ h : Fin 1 → ℂ, ‖h 0‖ ^ 4 ∂ex1Measure) = 8 + 16 / Real.pi ^ 2 ∧
    ex1Measure ≠ TauCeti.Probability.properComplexGaussianMeasure 0 ex1Cov
  refine ⟨ex1_fourth_moment_gaussian, ex1_fourth_moment_actual, fun heq ↦ ?_⟩
  have h1 := ex1_fourth_moment_actual
  rw [heq, ex1_fourth_moment_gaussian] at h1
  have hpos : 0 < 16 / Real.pi ^ 2 := by positivity
  linarith

/-- **Erratum 1b (Section II.B, line 144 & Section III.A, Eq. (8))**: Because the cascaded channel
`h̄_k` is not complex Gaussian when `R` is non-diagonal and `|m| < 1`, the actual UatF SNR with MRT
precoding (`2 / (3 + 8 / π²)`, where `normalizedSinc (1 / 2) = 2 / π`) strictly differs from
`closedFormSNR R̄_k σ₀ = 2 / 3`. -/
theorem erratum_uatfSNR_ne_closedFormSNR_correlated :
    let G := losChannelMatrix 1 2 1 1 1 (1 / 4) 0 0 0 0
    let R := normUpaCorrelationMatrix 2 2 (1 / 4) (1 / 4) 1
    let Φ_k := pbmMatrix (fun _ : Fin 2 ↦ (1 : ℝ)) (fun _ : Fin 2 ↦ (0 : ℝ))
    let μ_actual := (cascadedJointMeasure 2 uniformPhaseErrorMeasure).map
      (fun ω : (Fin 2 → ℝ) × (Fin 2 → ℂ) ↦ cascadedChannelVec 1 G Φ_k R ω.1 ω.2)
    let R_bar := cascadedCovariance 1 G Φ_k R (phaseErrorCF uniformPhaseErrorMeasure)
    closedFormSNR R_bar 1 = 2 / 3 ∧
      uatfSNR μ_actual (mrtPrecoder μ_actual) 1 = 2 / (3 + 8 / Real.pi ^ 2) ∧
      uatfSNR μ_actual (mrtPrecoder μ_actual) 1 ≠ closedFormSNR R_bar 1 := by
  change closedFormSNR ex1Cov 1 = 2 / 3 ∧
    uatfSNR ex1Measure (mrtPrecoder ex1Measure) 1 = 2 / (3 + 8 / Real.pi ^ 2) ∧
    uatfSNR ex1Measure (mrtPrecoder ex1Measure) 1 ≠ closedFormSNR ex1Cov 1
  have hclosed : closedFormSNR ex1Cov 1 = 2 / 3 := by
    have htr : ex1Cov.trace.re = 2 := by
      simp [Matrix.trace, Matrix.diag, ex1Cov_00]
    have htr2 : (ex1Cov ^ 2).trace.re = 4 := by
      simp only [sq, Matrix.trace, Matrix.diag, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton, Matrix.mul_apply, ex1Cov_00]
      norm_num
    rw [closedFormSNR_def, htr, htr2]
    norm_num
  have hmrt (h : Fin 1 → ℂ) :
      mrtPrecoder ex1Measure h = ((Real.sqrt 2)⁻¹ : ℝ) • h := by
    rw [mrtPrecoder_def, ex1_second_moment_actual]
  have hinner (h : Fin 1 → ℂ) :
      cvecInner h (mrtPrecoder ex1Measure h) = (((Real.sqrt 2)⁻¹ * ‖h 0‖ ^ 2 : ℝ) : ℂ) := by
    rw [hmrt h]
    simp only [cvecInner_def, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      Pi.smul_apply, Complex.real_smul, Complex.ofReal_inv]
    have hmul : star (h 0) * ((Real.sqrt 2 : ℂ)⁻¹ * h 0) =
        ((Real.sqrt 2 : ℂ)⁻¹) * (h 0 * star (h 0)) := by ring
    rw [hmul, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast
    ring
  have hsec0 : (∫ h : Fin 1 → ℂ, ‖h 0‖ ^ 2 ∂ex1Measure) = 2 := by
    simpa only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton] using
      ex1_second_moment_actual
  have hmean :
      (∫ h : Fin 1 → ℂ, cvecInner h (mrtPrecoder ex1Measure h) ∂ex1Measure) =
        (((Real.sqrt 2)⁻¹ * 2 : ℝ) : ℂ) := by
    simp_rw [hinner, ← Complex.coe_algebraMap]
    rw [_root_.integral_ofReal, Complex.coe_algebraMap, integral_const_mul, hsec0]
    rfl
  have hmean_norm_sq :
      ‖∫ h : Fin 1 → ℂ, cvecInner h (mrtPrecoder ex1Measure h) ∂ex1Measure‖ ^ 2 = 2 := by
    rw [hmean, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_pow, inv_pow,
      Real.sq_sqrt (by norm_num)]
    norm_num
  have hpow2 :
      (∫ h : Fin 1 → ℂ, ‖cvecInner h (mrtPrecoder ex1Measure h)‖ ^ 2 ∂ex1Measure) =
        4 + 8 / Real.pi ^ 2 := by
    have hpt (h : Fin 1 → ℂ) :
        ‖cvecInner h (mrtPrecoder ex1Measure h)‖ ^ 2 = (1 / 2 : ℝ) * ‖h 0‖ ^ 4 := by
      rw [hinner h, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_pow, inv_pow,
        Real.sq_sqrt (by norm_num)]
      ring
    simp_rw [hpt]
    rw [integral_const_mul, ex1_fourth_moment_actual]
    ring
  have huatf :
      uatfSNR ex1Measure (mrtPrecoder ex1Measure) 1 = 2 / (3 + 8 / Real.pi ^ 2) := by
    rw [uatfSNR_def, hmean_norm_sq, hpow2]
    ring_nf
  refine ⟨hclosed, huatf, ?_⟩
  rw [hclosed, huatf]
  have hpos : 0 < 8 / Real.pi ^ 2 := by positivity
  have hden_pos : 0 < 3 + 8 / Real.pi ^ 2 := by positivity
  intro heq
  rw [div_eq_div_iff hden_pos.ne' (by norm_num)] at heq
  linarith

/-- **Erratum 2 (Section II.B, line 144 vs. Eq. (4))**: The identity
`𝔼[Φ̃_k R_RIS Φ̃_kᴴ] = m² R_RIS + (1 - m²) I_N` requires unit diagonal `(R_RIS)_{ii} = 1` (and
uses the random phase-error matrix `Φ̃_k` rather than the deterministic PBM `Φ_k`). On the
unnormalized UPA correlation matrix `R_unnorm` of Eq. (4) with `d_H = d_V = 1/4` (`λ = 1`, where
`(R_unnorm)_{0,0} = 1/16 ≠ 1`) and uniform phase errors (`m = 0`), the `(0, 0)` entry of
`𝔼[Φ̃_k R_unnorm Φ̃_kᴴ]` is `1/16`, whereas `m² R_unnorm + (1 - m²) I_2` has `(0, 0)` entry `1`. -/
theorem erratum_phaseErrorMatrix_conj_mul_requires_unit_diag :
    let R_unnorm := upaCorrelationMatrix 2 2 (1 / 4) (1 / 4) 1
    (∫ φ_err : Fin 2 → ℝ,
      (phaseErrorMatrix φ_err * R_unnorm * (phaseErrorMatrix φ_err)ᴴ) 0 0
      ∂phaseErrorProductMeasure 2 uniformPhaseErrorMeasure) = (1 / 16 : ℂ) ∧
    effectiveCorrelation R_unnorm (phaseErrorCF uniformPhaseErrorMeasure) 0 0 = 1 ∧
    (∫ φ_err : Fin 2 → ℝ,
      (phaseErrorMatrix φ_err * R_unnorm * (phaseErrorMatrix φ_err)ᴴ) 0 0
      ∂phaseErrorProductMeasure 2 uniformPhaseErrorMeasure) ≠
      effectiveCorrelation R_unnorm (phaseErrorCF uniformPhaseErrorMeasure) 0 0 := by
  dsimp only
  let R_unnorm := upaCorrelationMatrix 2 2 (1 / 4) (1 / 4) 1
  have hprob_u : IsProbabilityMeasure uniformPhaseErrorMeasure := isSymmetricPhaseErrorLaw_uniform.1
  have hprob_p : IsProbabilityMeasure (phaseErrorProductMeasure 2 uniformPhaseErrorMeasure) :=
    instIsProbabilityMeasurePhaseErrorProductMeasure 2 uniformPhaseErrorMeasure
  have hR00 : R_unnorm 0 0 = (1 / 16 : ℂ) := by
    rw [show R_unnorm = upaCorrelationMatrix 2 2 (1 / 4) (1 / 4) 1 from rfl,
      upaCorrelationMatrix_apply]
    simp only [sub_self, norm_zero, mul_zero, zero_div, normalizedSinc_zero]
    norm_num
  have hconst (φ_err : Fin 2 → ℝ) :
      (phaseErrorMatrix φ_err * R_unnorm * (phaseErrorMatrix φ_err)ᴴ) 0 0 = (1 / 16 : ℂ) := by
    have hentry :
        (phaseErrorMatrix φ_err * R_unnorm * (phaseErrorMatrix φ_err)ᴴ) 0 0 =
          R_unnorm 0 0 * (Complex.exp (Complex.I * (φ_err 0 : ℂ)) *
            star (Complex.exp (Complex.I * (φ_err 0 : ℂ)))) := by
      rw [phaseErrorMatrix_def, diagonal_conj_apply]
      ring
    have hone : Complex.exp (Complex.I * (φ_err 0 : ℂ)) *
        star (Complex.exp (Complex.I * (φ_err 0 : ℂ))) = 1 := by
      rw [Complex.star_def, ← Complex.exp_conj]
      simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul]
      rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    rw [hentry, hone, mul_one, hR00]
  have hint :
      (∫ φ_err : Fin 2 → ℝ,
        (phaseErrorMatrix φ_err * R_unnorm * (phaseErrorMatrix φ_err)ᴴ) 0 0
        ∂phaseErrorProductMeasure 2 uniformPhaseErrorMeasure) = (1 / 16 : ℂ) := by
    simp_rw [hconst]
    simp
  have heff : effectiveCorrelation R_unnorm (phaseErrorCF uniformPhaseErrorMeasure) 0 0 = 1 := by
    rw [phaseErrorCF_uniform, effectiveCorrelation_of_cf_zero, Matrix.one_apply_eq]
  refine ⟨hint, heff, ?_⟩
  rw [hint, heff]
  norm_num

/-- **Erratum 3 (Proposition 2, Eq. (9) & Appendix B, Eq. (23))**: Omitting the summation index `n`
in the exponential `e^{-η T / γ_k}` causes the alternating binomial sum
`∑_{n=1}^L binom(L, n) (-1)^{n+1} e^{-η T / γ_k}` to collapse to `e^{-η T / γ_k}`, which is
strictly smaller than `1 - (1 - e^{-η T / γ_k})^L = coverageApprox L γ T` for all `L ≥ 2`, `γ > 0`,
`T > 0`. -/
theorem erratum_coverage_missing_index_n {L : ℕ} (hL : 2 ≤ L) {γ T : ℝ}
    (hγ : 0 < γ) (hT : 0 < T) :
    (∑ n ∈ Finset.Icc 1 L,
      (Nat.choose L n : ℝ) * (-1 : ℝ) ^ (n + 1) * Real.exp (-alzerEta L * T / γ)) =
        Real.exp (-alzerEta L * T / γ) ∧
      Real.exp (-alzerEta L * T / γ) < coverageApprox L γ T := by
  have hbinom := add_pow (-1 : ℝ) (1 : ℝ) L
  have hrange : Finset.range (L + 1) = insert 0 (Finset.Icc 1 L) := by
    ext n
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  rw [hrange, Finset.sum_insert (by simp)] at hbinom
  simp only [pow_zero, one_pow, mul_one, Nat.choose_zero_right, Nat.cast_one, neg_add_cancel,
    zero_pow (by omega : L ≠ 0)] at hbinom
  have hcoeff : (∑ n ∈ Finset.Icc 1 L, (Nat.choose L n : ℝ) * (-1 : ℝ) ^ (n + 1)) = 1 := by
    have hneg :
        (∑ n ∈ Finset.Icc 1 L, (Nat.choose L n : ℝ) * (-1 : ℝ) ^ (n + 1)) =
          -(∑ n ∈ Finset.Icc 1 L, (-1 : ℝ) ^ n * (Nat.choose L n : ℝ)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [pow_succ]
      ring
    rw [hneg]
    linarith
  have hsum :
      (∑ n ∈ Finset.Icc 1 L,
        (Nat.choose L n : ℝ) * (-1 : ℝ) ^ (n + 1) * Real.exp (-alzerEta L * T / γ)) =
          Real.exp (-alzerEta L * T / γ) := by
    rw [← Finset.sum_mul, hcoeff, one_mul]
  refine ⟨hsum, ?_⟩
  rw [coverageApprox_eq_one_sub_pow]
  have hη : 0 < alzerEta L := alzerEta_pos (by omega)
  have hexp_pos : 0 < Real.exp (-alzerEta L * T / γ) := Real.exp_pos _
  have hexp_lt : Real.exp (-alzerEta L * T / γ) < 1 := by
    rw [Real.exp_lt_one_iff]
    exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_neg_of_pos hη) hT) hγ
  have hb_pos : 0 < 1 - Real.exp (-alzerEta L * T / γ) := sub_pos.mpr hexp_lt
  have hb_lt : 1 - Real.exp (-alzerEta L * T / γ) < 1 := by linarith
  have hpow :
      (1 - Real.exp (-alzerEta L * T / γ)) ^ L < (1 - Real.exp (-alzerEta L * T / γ)) ^ 1 :=
    pow_lt_pow_right_of_lt_one₀ hb_pos hb_lt (by omega)
  rw [pow_one] at hpow
  linarith

/-- **Erratum 4a (Lemma 1, Eq. (16) vs. Appendix C, Eq. (29))**: Dropping the factor `2` on the
first term of `∂I_k / ∂s_{k,l}^*` in Eq. (16) yields an incorrect real Fréchet derivative for
`snrInterfTerm` on the correlated UPA LoS channel. -/
theorem erratum_wirtingerGradInterf_factor_two :
    let G := losChannelMatrix 1 2 1 1 1 (1 / 4) 0 0 0 0
    let R := normUpaCorrelationMatrix 2 2 (1 / 4) (1 / 4) 1
    let w : Fin 2 → ℂ := fun _ ↦ 1
    let v_no_two : Fin 2 → ℂ := fun n ↦
      (1 : ℂ) * (Gᴴ * cascadedCovariance 1 G (Matrix.diagonal w) R 0 * G *
        Matrix.diagonal w * effectiveCorrelation R 0) n n +
      (1 : ℂ) * (1 : ℂ) * (Gᴴ * G * Matrix.diagonal w * effectiveCorrelation R 0) n n
    ¬ HasFDerivAt (fun x : Fin 2 → ℂ ↦ snrInterfTerm 1 G x R 0 1)
      (wirtingerRealCLM v_no_two) w := by
  change let w : Fin 2 → ℂ := fun _ ↦ 1
    let v_no_two : Fin 2 → ℂ := fun n ↦
      (1 : ℂ) * (ex1Gᴴ * cascadedCovariance 1 ex1G (Matrix.diagonal w) ex1R 0 * ex1G *
        Matrix.diagonal w * effectiveCorrelation ex1R 0) n n +
      (1 : ℂ) * (1 : ℂ) * (ex1Gᴴ * ex1G * Matrix.diagonal w * effectiveCorrelation ex1R 0) n n
    ¬ HasFDerivAt (fun x : Fin 2 → ℂ ↦ snrInterfTerm 1 ex1G x ex1R 0 1)
      (wirtingerRealCLM v_no_two) w
  dsimp only
  intro hf
  have htrue := hasFDerivAt_snrInterfTerm 1 ex1G ex1R_posSemidef.isHermitian 0 1
    (fun _ : Fin 2 ↦ (1 : ℂ))
  have hclm := hf.unique htrue
  have hvec := wirtingerRealCLM_injective (fun v ↦ congrArg (fun f ↦ f v) hclm)
  have h0 := congrFun hvec 0
  rw [wirtingerGradInterf_def] at h0
  have hdiag_one : Matrix.diagonal (fun _ : Fin 2 ↦ (1 : ℂ)) = 1 := Matrix.diagonal_one
  have hcov_eq : cascadedCovariance 1 ex1G 1 ex1R 0 = ex1Cov := by
    rw [ex1Cov, phaseErrorCF_uniform, ex1Phi_eq_one]
  rw [hdiag_one, hcov_eq, effectiveCorrelation_of_cf_zero] at h0
  simp only [Matrix.mul_one, one_mul] at h0
  have hentry : (ex1Gᴴ * ex1Cov * ex1G) 0 0 = 2 := by
    rw [Matrix.mul_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      Matrix.mul_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
    simp only [Matrix.conjTranspose_apply, ex1G_apply, star_one, ex1Cov_00]
    norm_num
  rw [hentry] at h0
  norm_num at h0

/-- **Erratum 4b (Lemma 1, Eq. (16) — `\tr` vs. `\diag`)**: Eq. (16) prints scalar `\tr(...)`
expressions in place of `\diag(...)` for the `N`-vector `∂I_k / ∂s_{k,l}^*`. On `w = ![1, 2]`, the
two components of `wirtingerGradInterf` are distinct (`11 ≠ 22`), so the gradient cannot be a
scalar multiple of `(1, …, 1)`. -/
theorem erratum_wirtingerGradInterf_scalar_trace :
    let G := losChannelMatrix 1 2 1 1 1 (1 / 4) 0 0 0 0
    let R := normUpaCorrelationMatrix 2 2 (1 / 4) (1 / 4) 1
    wirtingerGradInterf 1 G ![1, 2] R 0 1 0 ≠
      wirtingerGradInterf 1 G ![1, 2] R 0 1 1 := by
  change wirtingerGradInterf 1 ex1G ![1, 2] ex1R 0 1 0 ≠
    wirtingerGradInterf 1 ex1G ![1, 2] ex1R 0 1 1
  let w : Fin 2 → ℂ := ![1, 2]
  have hw0 : w 0 = 1 := rfl
  have hw1 : w 1 = 2 := rfl
  have hcov00 : (cascadedCovariance 1 ex1G (Matrix.diagonal w) ex1R 0) 0 0 = 5 := by
    rw [cascadedCovariance_def, effectiveCorrelation_of_cf_zero, Matrix.mul_one,
      Matrix.smul_apply, smul_eq_mul, Complex.ofReal_one, one_mul]
    have hassoc :
        ex1G * Matrix.diagonal w * (Matrix.diagonal w)ᴴ * ex1Gᴴ =
          ex1G * (Matrix.diagonal w * (1 : Matrix (Fin 2) (Fin 2) ℂ) *
            (Matrix.diagonal w)ᴴ) * ex1Gᴴ := by
      simp only [Matrix.mul_one, Matrix.mul_assoc]
    have hD (a b : Fin 2) :
        (Matrix.diagonal w * (1 : Matrix (Fin 2) (Fin 2) ℂ) *
          (Matrix.diagonal w)ᴴ) a b =
          w a * (1 : Matrix (Fin 2) (Fin 2) ℂ) a b * star (w b) :=
      diagonal_conj_apply w 1 a b
    rw [hassoc, Matrix.mul_apply, Fin.sum_univ_two, Matrix.mul_apply, Matrix.mul_apply,
      Fin.sum_univ_two, Fin.sum_univ_two, hD, hD, hD, hD]
    simp only [Matrix.conjTranspose_apply, ex1G_apply, star_one, one_mul, mul_one,
      Matrix.one_apply, zero_ne_one, one_ne_zero, ↓reduceIte, mul_zero, add_zero,
      hw0, hw1]
    norm_num
  have hG2 (a b : Fin 2) : (ex1Gᴴ * ex1G) a b = 1 := by
    rw [Matrix.mul_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      Matrix.conjTranspose_apply, ex1G_apply a, ex1G_apply b]
    norm_num
  have hGRG (a b : Fin 2) :
      (ex1Gᴴ * cascadedCovariance 1 ex1G (Matrix.diagonal w) ex1R 0 * ex1G) a b = 5 := by
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      Matrix.conjTranspose_apply, ex1G_apply, hcov00]
    norm_num
  have hv0 : wirtingerGradInterf 1 ex1G w ex1R 0 1 0 = 11 := by
    rw [wirtingerGradInterf_def]
    dsimp only
    rw [effectiveCorrelation_of_cf_zero, Matrix.mul_one, Matrix.mul_one,
      Matrix.mul_diagonal, Matrix.mul_diagonal, hGRG 0 0, hG2 0 0, hw0]
    norm_num
  have hv1 : wirtingerGradInterf 1 ex1G w ex1R 0 1 1 = 22 := by
    rw [wirtingerGradInterf_def]
    dsimp only
    rw [effectiveCorrelation_of_cf_zero, Matrix.mul_one, Matrix.mul_one,
      Matrix.mul_diagonal, Matrix.mul_diagonal, hGRG 1 1, hG2 1 1, hw1]
    norm_num
  change wirtingerGradInterf 1 ex1G w ex1R 0 1 0 ≠ wirtingerGradInterf 1 ex1G w ex1R 0 1 1
  rw [hv0, hv1]
  norm_num

/-- **Erratum 5 (Section III.C, Eq. (12))**: Eq. (12) writes
`s_{k,l+1}^w = β_n^t exp(j arg(s̃_{k,l+1}))` with `β_n^t` instead of `√(β_n^k)`. Using Section IV's
power-splitting values `β_n^t = 2/5` and `β_n^r = 3/5`, the Eq. (12) expression has modulus
`2/5 ≠ √(2/5) = ‖projectComplexPBM ...‖`, and summing squared moduli across `t` and `r` gives
`(2/5)² + (3/5)² = 13/25 ≠ 1`. -/
theorem erratum_pga_projection_amplitude (z : Fin 2 → ℂ) :
    let β_t : Fin 2 → ℝ := fun _ ↦ 2 / 5
    let β_r : Fin 2 → ℝ := fun _ ↦ 3 / 5
    let w_paper_t : Fin 2 → ℂ :=
      fun n ↦ (β_t n : ℂ) * Complex.exp (Complex.I * (Complex.arg (z n) : ℂ))
    let w_paper_r : Fin 2 → ℂ :=
      fun n ↦ (β_r n : ℂ) * Complex.exp (Complex.I * (Complex.arg (z n) : ℂ))
    ‖w_paper_t 0‖ ≠ ‖projectComplexPBM β_t z 0‖ ∧
      ‖w_paper_t 0‖ ^ 2 + ‖w_paper_r 0‖ ^ 2 ≠ 1 := by
  dsimp only
  have hnorm_t :
      ‖((2 / 5 : ℝ) : ℂ) * Complex.exp (Complex.I * (Complex.arg (z 0) : ℂ))‖ = 2 / 5 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by norm_num),
      mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hnorm_r :
      ‖((3 / 5 : ℝ) : ℂ) * Complex.exp (Complex.I * (Complex.arg (z 0) : ℂ))‖ = 3 / 5 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by norm_num),
      mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]
  rw [hnorm_t, hnorm_r, norm_projectComplexPBM]
  refine ⟨fun h ↦ ?_, by norm_num⟩
  have hsq : (2 / 5 : ℝ) ^ 2 = (Real.sqrt (2 / 5)) ^ 2 := congrArg (fun x : ℝ ↦ x ^ 2) h
  rw [Real.sq_sqrt (by norm_num)] at hsq
  norm_num at hsq

/-- **Erratum 6 (Appendix A, Eq. (18))**: In the intermediate step of Eq. (18), omitting the
square root on `𝔼[‖h̄_k‖²] = tr(R̄_k)` yields `|tr(R̄_k / tr(R̄_k))|² = 1`, which disagrees with
`tr(R̄_k)` whenever `tr(R̄_k) ∉ {0, 1}` (for instance `tr(R̄_k) = 2` on the correlated `N = 2`
system, whereas `mrt_signal_expectation` proves `|𝔼[h̄_kᴴ f_k]|² = tr(R̄_k)`). -/
theorem erratum_mrt_signal_intermediate_step :
    let G := losChannelMatrix 1 2 1 1 1 (1 / 4) 0 0 0 0
    let R := normUpaCorrelationMatrix 2 2 (1 / 4) (1 / 4) 1
    let Φ_k := pbmMatrix (fun _ : Fin 2 ↦ (1 : ℝ)) (fun _ : Fin 2 ↦ (0 : ℝ))
    let R_bar := cascadedCovariance 1 G Φ_k R (phaseErrorCF uniformPhaseErrorMeasure)
    ‖((R_bar.trace.re : ℂ)⁻¹ • R_bar).trace‖ ^ 2 = 1 ∧
      R_bar.trace.re = 2 ∧
      ‖((R_bar.trace.re : ℂ)⁻¹ • R_bar).trace‖ ^ 2 ≠ R_bar.trace.re := by
  change ‖((ex1Cov.trace.re : ℂ)⁻¹ • ex1Cov).trace‖ ^ 2 = 1 ∧
    ex1Cov.trace.re = 2 ∧
    ‖((ex1Cov.trace.re : ℂ)⁻¹ • ex1Cov).trace‖ ^ 2 ≠ ex1Cov.trace.re
  have htr : ex1Cov.trace.re = 2 := by
    simp [Matrix.trace, Matrix.diag, ex1Cov_00]
  have htr_c : ex1Cov.trace = 2 := by
    simp [Matrix.trace, Matrix.diag, ex1Cov_00]
  have hdiv : ‖((ex1Cov.trace.re : ℂ)⁻¹ • ex1Cov).trace‖ ^ 2 = 1 := by
    rw [htr, Matrix.trace_smul, smul_eq_mul, htr_c]
    norm_num
  refine ⟨hdiv, htr, ?_⟩
  rw [hdiv, htr]
  norm_num

/-- **Erratum 7 (Appendix B, line 344)**: The unit-mean `Gamma(L, L)` density has normalizing
constant `L^L / Γ(L)` (`ProbabilityTheory.gammaPDFReal L L`), not `L^{-L} / Γ(L)`. Integrating
`(L^{-L} / Γ(L)) x^{L - 1} e^{-L x}` over `(0, ∞)` yields `L^{-2L} < 1` for every `L ≥ 2`. -/
theorem erratum_unitMeanGamma_pdf_constant {L : ℕ} (hL : 2 ≤ L) :
    (∫ x : ℝ in Set.Ioi (0 : ℝ),
      ((L : ℝ) ^ (-(L : ℝ)) / Real.Gamma (L : ℝ)) *
        x ^ ((L : ℝ) - 1) * Real.exp (-(L : ℝ) * x)) = (L : ℝ) ^ (-2 * (L : ℝ)) ∧
      (L : ℝ) ^ (-2 * (L : ℝ)) < 1 := by
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  have hL_gt_one : (1 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have hgamma_ne : Real.Gamma (L : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos hL_pos).ne'
  have hint_eq :
      (∫ x : ℝ in Set.Ioi (0 : ℝ),
        ((L : ℝ) ^ (-(L : ℝ)) / Real.Gamma (L : ℝ)) *
          x ^ ((L : ℝ) - 1) * Real.exp (-(L : ℝ) * x)) =
      ((L : ℝ) ^ (-(L : ℝ)) / Real.Gamma (L : ℝ)) *
        ∫ x : ℝ in Set.Ioi (0 : ℝ), x ^ ((L : ℝ) - 1) * Real.exp (-((L : ℝ) * x)) := by
    have hfun :
        (fun x : ℝ ↦ ((L : ℝ) ^ (-(L : ℝ)) / Real.Gamma (L : ℝ)) *
          x ^ ((L : ℝ) - 1) * Real.exp (-(L : ℝ) * x)) =
        fun x : ℝ ↦ ((L : ℝ) ^ (-(L : ℝ)) / Real.Gamma (L : ℝ)) *
          (x ^ ((L : ℝ) - 1) * Real.exp (-((L : ℝ) * x))) := by
      funext x
      ring_nf
    rw [hfun, integral_const_mul]
  rw [hint_eq, integral_rpow_mul_exp_neg_mul_Ioi hL_pos hL_pos]
  have hrpow : (1 / (L : ℝ)) ^ (L : ℝ) = (L : ℝ) ^ (-(L : ℝ)) := by
    rw [one_div, Real.inv_rpow hL_pos.le, Real.rpow_neg hL_pos.le]
  rw [hrpow]
  have hval :
      ((L : ℝ) ^ (-(L : ℝ)) / Real.Gamma (L : ℝ)) * ((L : ℝ) ^ (-(L : ℝ)) * Real.Gamma (L : ℝ)) =
        (L : ℝ) ^ (-2 * (L : ℝ)) := by
    have hmul :
        ((L : ℝ) ^ (-(L : ℝ)) / Real.Gamma (L : ℝ)) *
          ((L : ℝ) ^ (-(L : ℝ)) * Real.Gamma (L : ℝ)) =
        (L : ℝ) ^ (-(L : ℝ)) * (L : ℝ) ^ (-(L : ℝ)) := by
      field_simp [hgamma_ne]
    rw [hmul, ← Real.rpow_add hL_pos]
    congr 1
    ring
  refine ⟨hval, ?_⟩
  have hneg : -2 * (L : ℝ) = -(2 * (L : ℝ)) := by ring
  rw [hneg, Real.rpow_neg hL_pos.le]
  exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow hL_gt_one (by positivity))

/-! ### Section 3: Multi-Antenna Interior-ES von Mises Standing-Hypothesis Refutation -/

private def ex2Angle : Fin 2 → ℝ := fun n ↦ if n = 0 then 0 else Real.pi / 2

private def ex2G : Matrix (Fin 2) (Fin 2) ℂ :=
  losChannelMatrix 2 2 1 1 (1 / 2) (1 / 4) ex2Angle ex2Angle 0 0

private def ex2R : Matrix (Fin 2) (Fin 2) ℂ := normUpaCorrelationMatrix 2 2 (1 / 8) (1 / 8) 1

private def ex2Nu : Measure ℝ := vonMisesPhaseErrorMeasure 1

private def ex2Config : StarRISConfig 2 :=
  mkStarRISConfig (fun _ ↦ 2 / 5) ex2Angle 0 (fun _ ↦ by norm_num) (fun _ ↦ by norm_num)

private def ex2Phi : Matrix (Fin 2) (Fin 2) ℂ := ex2Config.pbm .transmit

private def ex2Measure : Measure (Fin 2 → ℂ) := (cascadedJointMeasure 2 ex2Nu).map
  (fun ω : (Fin 2 → ℝ) × (Fin 2 → ℂ) ↦ cascadedChannelVec (2 / 5) ex2G ex2Phi ex2R ω.1 ω.2)

private def ex2Cov : Matrix (Fin 2) (Fin 2) ℂ :=
  cascadedCovariance (2 / 5) ex2G ex2Phi ex2R (phaseErrorCF ex2Nu)

private def ex2CondCov (φ_err : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((2 / 5 : ℝ) : ℂ) •
    (ex2G * ex2Phi * (phaseErrorMatrix φ_err * ex2R * (phaseErrorMatrix φ_err)ᴴ) * ex2Phiᴴ * ex2Gᴴ)

private lemma ex2Sinc_pos : 0 < Real.sinc (Real.pi / 4) := by
  rw [Real.sinc_of_ne_zero (by positivity)]
  exact div_pos (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos]))
    (by positivity)

private lemma ex2G_apply (m n : Fin 2) : ex2G m n = if m = 1 ∧ n = 1 then -1 else 1 := by
  fin_cases m <;> fin_cases n
  · simp [ex2G, losChannelMatrix_apply, ex2Angle]
  · simp [ex2G, losChannelMatrix_apply, ex2Angle]
  · simp [ex2G, losChannelMatrix_apply, ex2Angle]
  · suffices Complex.exp (Complex.I * (2 * (Real.pi : ℂ) * 2⁻¹)) = -1 by
      simpa [ex2G, losChannelMatrix_apply, ex2Angle]
    rw [show (2 * (Real.pi : ℂ) * 2⁻¹ : ℂ) = Real.pi by ring, mul_comm Complex.I,
      Complex.exp_pi_mul_I]

private lemma ex2G_det_ne_zero : ex2G.det ≠ 0 := by
  rw [Matrix.det_fin_two, ex2G_apply, ex2G_apply, ex2G_apply, ex2G_apply]; norm_num

private lemma ex2G_conjTranspose_mul :
    ex2Gᴴ * ex2G = (2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext a b; fin_cases a <;> fin_cases b <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, ex2G_apply]; norm_num

private lemma ex2Config_props :
    ¬ ex2Config.IsModeSwitching ∧ (∀ k n, 0 < ex2Config.amp k n ∧ ex2Config.amp k n < 1) := by
  refine ⟨fun hms ↦ ?_, fun k n ↦ ?_⟩
  · have h : (2 / 5 : ℝ) = 0 ∨ (2 / 5 : ℝ) = 1 := hms .transmit 0
    norm_num at h
  · cases k with
    | transmit => change (0 : ℝ) < 2 / 5 ∧ (2 / 5 : ℝ) < 1; norm_num
    | reflect => change (0 : ℝ) < 1 - 2 / 5 ∧ (1 - 2 / 5 : ℝ) < 1; norm_num

private lemma ex2Phi_conjTranspose_mul :
    ex2Phiᴴ * ex2Phi = ((2 / 5 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  have hcomm : ex2Phiᴴ * ex2Phi = ex2Phi * ex2Phiᴴ := by
    rw [ex2Phi, StarRISConfig.pbm_def, pbmMatrix_def, Matrix.diagonal_conjTranspose,
      Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1; funext n; exact mul_comm _ _
  rw [hcomm, ex2Phi, ex2Config.pbm_mul_conjTranspose .transmit]
  change Matrix.diagonal (fun _ : Fin 2 ↦ ((2 / 5 : ℝ) : ℂ)) =
    ((2 / 5 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)
  ext a b; fin_cases a <;> fin_cases b <;> simp

private lemma ex2R_posSemidef : ex2R.PosSemidef :=
  posSemidef_normUpaCorrelationMatrix 2 2 (1 / 8) (1 / 8) 1

private lemma ex2R_diag (n : Fin 2) : ex2R n n = 1 :=
  normUpaCorrelationMatrix_diag 2 2 (1 / 8) (1 / 8) 1 n

private lemma ex2R_01 : ex2R 0 1 = (Real.sinc (Real.pi / 4) : ℂ) := by
  rw [ex2R, normUpaCorrelationMatrix_def, sincDistMatrix_apply, EuclideanSpace.norm_eq]
  simp only [Fin.val_zero, Fin.val_one, Fin.sum_univ_three, PiLp.sub_apply,
    upaElementPos_apply_zero, upaElementPos_apply_one, upaElementPos_apply_two,
    Real.norm_eq_abs, sq_abs]
  rw [show (0 - 0) ^ 2 + (((0 % 2 : ℕ) : ℝ) * (1 / 8) - ((1 % 2 : ℕ) : ℝ) * (1 / 8)) ^ 2 +
    (((0 / 2 : ℕ) : ℝ) * (1 / 8) - ((1 / 2 : ℕ) : ℝ) * (1 / 8)) ^ 2 = (1 / 8) ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)]
  congr 2; ring

private lemma ex2R_10 : ex2R 1 0 = (Real.sinc (Real.pi / 4) : ℂ) := by
  rw [(ex2R_posSemidef.isHermitian.apply 1 0).symm, ex2R_01, Complex.star_def, Complex.conj_ofReal]

private lemma ex2Nu_props :
    IsSymmetricPhaseErrorLaw ex2Nu ∧ 0 < phaseErrorCF ex2Nu ∧ phaseErrorCF ex2Nu < 1 := by
  refine ⟨isSymmetricPhaseErrorLaw_vonMises zero_le_one, ?_, ?_⟩
  · rw [ex2Nu, phaseErrorCF_vonMises zero_le_one]
    exact div_pos (Real.besselI_pos (by norm_num) zero_lt_one) (Real.besselI_zero_left_pos 1)
  · rw [ex2Nu, phaseErrorCF_vonMises zero_le_one, div_lt_one (Real.besselI_zero_left_pos 1)]
    have hrec := Real.besselI_sub_besselI 1 (one_ne_zero : (1 : ℝ) ≠ 0)
    have hI1 : 0 < Real.besselI 1 1 := Real.besselI_pos (by norm_num) zero_lt_one
    have hI2 : 0 < Real.besselI 2 1 := Real.besselI_pos (by norm_num) zero_lt_one
    norm_num only at hrec; linarith

private lemma ex2_sandwich_traces (A : Matrix (Fin 2) (Fin 2) ℂ) :
    (((2 / 5 : ℝ) : ℂ) • (ex2G * ex2Phi * A * ex2Phiᴴ * ex2Gᴴ)).trace =
        ((8 / 25 : ℝ) : ℂ) * A.trace ∧
      ((((2 / 5 : ℝ) : ℂ) • (ex2G * ex2Phi * A * ex2Phiᴴ * ex2Gᴴ)) ^ 2).trace =
        ((64 / 625 : ℝ) : ℂ) * (A ^ 2).trace := by
  let X := ex2G * ex2Phi
  have hXX : Xᴴ * X = ((4 / 5 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [show Xᴴ * X = ex2Phiᴴ * (ex2Gᴴ * ex2G) * ex2Phi by
        simp only [X, Matrix.conjTranspose_mul, Matrix.mul_assoc],
      ex2G_conjTranspose_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      ex2Phi_conjTranspose_mul, smul_smul]; congr 1; norm_num
  have hXA : ex2G * ex2Phi * A * ex2Phiᴴ * ex2Gᴴ = X * A * Xᴴ := by
    simp only [X, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  have htr (B : Matrix (Fin 2) (Fin 2) ℂ) : (X * B * Xᴴ).trace = ((4 / 5 : ℝ) : ℂ) * B.trace := by
    rw [Matrix.trace_mul_comm (X * B) Xᴴ, ← Matrix.mul_assoc, hXX, Matrix.smul_mul,
      Matrix.one_mul, Matrix.trace_smul, smul_eq_mul]
  rw [hXA]; refine ⟨?_, ?_⟩
  · rw [Matrix.trace_smul, smul_eq_mul, htr, ← mul_assoc]; congr 1; norm_num
  · have hmul : (X * A * Xᴴ) * (X * A * Xᴴ) = ((4 / 5 : ℝ) : ℂ) • (X * A ^ 2 * Xᴴ) := by
      rw [show (X * A * Xᴴ) * (X * A * Xᴴ) = X * A * (Xᴴ * X) * A * Xᴴ by
          simp only [Matrix.mul_assoc], hXX]
      simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, sq, Matrix.mul_assoc]
    rw [sq, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hmul, smul_smul,
      Matrix.trace_smul, smul_eq_mul, htr, ← mul_assoc]; congr 1; norm_num

private lemma ex2Cov_traces :
    ex2Cov.trace.re = 16 / 25 ∧
      (ex2Cov ^ 2).trace.re =
        64 / 625 * (2 + 2 * phaseErrorCF ex2Nu ^ 4 * Real.sinc (Real.pi / 4) ^ 2) := by
  let m := phaseErrorCF ex2Nu; let E := effectiveCorrelation ex2R m
  have hE (i j : Fin 2) : E i j =
      if i = j then 1 else ((m ^ 2 * Real.sinc (Real.pi / 4) : ℝ) : ℂ) := by
    fin_cases i <;> fin_cases j <;>
      simp [E, effectiveCorrelation_def, ex2R_diag, ex2R_01, ex2R_10]
  refine ⟨?_, ?_⟩
  · rw [ex2Cov, cascadedCovariance_def, (ex2_sandwich_traces E).1, show E.trace = 2 by
      simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two, hE, ↓reduceIte]; norm_num]
    norm_num
  · rw [ex2Cov, cascadedCovariance_def, (ex2_sandwich_traces E).2]
    have htr2 : (E ^ 2).trace = ((2 + 2 * m ^ 4 * Real.sinc (Real.pi / 4) ^ 2 : ℝ) : ℂ) := by
      simp only [sq, Matrix.trace, Matrix.diag, Fin.sum_univ_two, Matrix.mul_apply, hE]; norm_num
      ring
    change (((64 / 625 : ℝ) : ℂ) * (E ^ 2).trace).re = _
    rw [htr2, ← Complex.ofReal_mul, Complex.ofReal_re]

private lemma ex2CondCov_traces (φ_err : Fin 2 → ℝ) :
    (ex2CondCov φ_err).trace = ((16 / 25 : ℝ) : ℂ) ∧
      ((ex2CondCov φ_err) ^ 2).trace =
        ((64 / 625 * (2 + 2 * Real.sinc (Real.pi / 4) ^ 2) : ℝ) : ℂ) := by
  let U := phaseErrorMatrix φ_err
  have hU : Uᴴ * U = 1 := by
    rw [show Uᴴ * U = U * Uᴴ by
      rw [show U = phaseErrorMatrix φ_err from rfl, phaseErrorMatrix_def,
        Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
      congr 1; funext n; exact mul_comm _ _, phaseErrorMatrix_mul_conjTranspose]
  refine ⟨?_, ?_⟩
  · rw [ex2CondCov, (ex2_sandwich_traces _).1, Matrix.trace_mul_comm (U * ex2R) Uᴴ,
      ← Matrix.mul_assoc, hU, Matrix.one_mul, show ex2R.trace = 2 by
        simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two, ex2R_diag]; norm_num]
    norm_num
  · rw [ex2CondCov, (ex2_sandwich_traces _).2, show (U * ex2R * Uᴴ) ^ 2 = U * (ex2R ^ 2) * Uᴴ by
        rw [show (U * ex2R * Uᴴ) ^ 2 = U * ex2R * (Uᴴ * U) * ex2R * Uᴴ by
          simp only [sq, Matrix.mul_assoc], hU, Matrix.mul_one]; simp only [sq, Matrix.mul_assoc],
      Matrix.trace_mul_comm (U * ex2R ^ 2) Uᴴ, ← Matrix.mul_assoc, hU, Matrix.one_mul,
      show (ex2R ^ 2).trace = ((2 + 2 * Real.sinc (Real.pi / 4) ^ 2 : ℝ) : ℂ) by
        simp only [sq, Matrix.trace, Matrix.diag, Fin.sum_univ_two, Matrix.mul_apply,
          ex2R_diag, ex2R_01, ex2R_10]; push_cast; ring, ← Complex.ofReal_mul]

private lemma cascaded2_norm_bound (β_k : ℝ) (G Φ R : Matrix (Fin 2) (Fin 2) ℂ) (i : Fin 2) :
    ∃ C : ℝ, ∀ (ω : (Fin 2 → ℝ) × (Fin 2 → ℂ)),
      ‖cascadedChannelVec β_k G Φ R ω.1 ω.2 i‖ ≤ C * (‖ω.2 0‖ + ‖ω.2 1‖) := by
  let A := (Real.sqrt β_k : ℂ) • (G * Φ); let B := CFC.sqrt R
  refine ⟨∑ a : Fin 2, ∑ n : Fin 2, ‖A i a‖ * ‖B a n‖, fun ω ↦ ?_⟩
  have hexpr : cascadedChannelVec β_k G Φ R ω.1 ω.2 i =
      ∑ a : Fin 2, ∑ n : Fin 2, A i a * Complex.exp (Complex.I * (ω.1 a : ℂ)) * B a n * ω.2 n := by
    rw [cascadedChannelVec_def, show (Real.sqrt β_k : ℂ) • (G * Φ * phaseErrorMatrix ω.1 * B) =
      A * phaseErrorMatrix ω.1 * B by simp only [A, B, Matrix.smul_mul, Matrix.mul_assoc]]
    simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, phaseErrorMatrix_apply,
      mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_mul]
    rw [Finset.sum_comm]
  rw [hexpr, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ ↦ ?_)
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ ↦ ?_)
  simp only [norm_mul, Complex.norm_exp_I_mul_ofReal, mul_one]
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  fin_cases n <;> simp [norm_nonneg]

open TauCeti.Probability in
private lemma cascaded2_integrable_fourth_moment (β_k : ℝ) (G Φ R : Matrix (Fin 2) (Fin 2) ℂ)
    {ν : Measure ℝ} (hν : IsProbabilityMeasure ν) :
    Integrable (fun ω : (Fin 2 → ℝ) × (Fin 2 → ℂ) ↦
      (∑ i : Fin 2, ‖cascadedChannelVec β_k G Φ R ω.1 ω.2 i‖ ^ 2) ^ 2)
      (cascadedJointMeasure 2 ν) := by
  obtain ⟨C0, hb0⟩ := cascaded2_norm_bound β_k G Φ R 0
  obtain ⟨C1, hb1⟩ := cascaded2_norm_bound β_k G Φ R 1
  let K : ℝ := C0 ^ 2 + C1 ^ 2
  have hdom_z : Integrable (fun z : Fin 2 → ℂ ↦ 8 * K ^ 2 * (‖z 0‖ ^ 4 + ‖z 1‖ ^ 4))
      (properComplexGaussianMeasure 0 1) :=
    (((memLp_apply_properComplexGaussianMeasure (0 : Fin 2 → ℂ) 1 0 4 (by simp)).integrable_norm_pow
      (by simp)).add ((memLp_apply_properComplexGaussianMeasure (0 : Fin 2 → ℂ) 1 1 4
      (by simp)).integrable_norm_pow (by simp))).const_mul (8 * K ^ 2)
  have hc : Continuous fun ω : (Fin 2 → ℝ) × (Fin 2 → ℂ) ↦
      (∑ i : Fin 2, ‖cascadedChannelVec β_k G Φ R ω.1 ω.2 i‖ ^ 2) ^ 2 := by
    simp only [Fin.sum_univ_two]
    exact (((continuous_cascadedChannelVec_apply β_k G Φ R 0).norm.pow 2).add
      ((continuous_cascadedChannelVec_apply β_k G Φ R 1).norm.pow 2)).pow 2
  refine (hdom_z.comp_snd (phaseErrorProductMeasure 2 ν)).mono' hc.aestronglyMeasurable
    (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), Fin.sum_univ_two]
  have hs0 : ‖cascadedChannelVec β_k G Φ R ω.1 ω.2 0‖ ^ 2 ≤ C0 ^ 2 * (‖ω.2 0‖ + ‖ω.2 1‖) ^ 2 :=
    (pow_le_pow_left₀ (norm_nonneg _) (hb0 ω) 2).trans_eq (by ring)
  have hs1 : ‖cascadedChannelVec β_k G Φ R ω.1 ω.2 1‖ ^ 2 ≤ C1 ^ 2 * (‖ω.2 0‖ + ‖ω.2 1‖) ^ 2 :=
    (pow_le_pow_left₀ (norm_nonneg _) (hb1 ω) 2).trans_eq (by ring)
  have hsum := pow_le_pow_left₀ (add_nonneg (sq_nonneg _) (sq_nonneg _))
    (by nlinarith : ‖cascadedChannelVec β_k G Φ R ω.1 ω.2 0‖ ^ 2 +
      ‖cascadedChannelVec β_k G Φ R ω.1 ω.2 1‖ ^ 2 ≤ K * (‖ω.2 0‖ + ‖ω.2 1‖) ^ 2) 2
  have h2 : (‖ω.2 0‖ + ‖ω.2 1‖) ^ 4 ≤ 8 * (‖ω.2 0‖ ^ 4 + ‖ω.2 1‖ ^ 4) := by
    nlinarith [sq_nonneg (‖ω.2 0‖ - ‖ω.2 1‖), sq_nonneg (‖ω.2 0‖ ^ 2 - ‖ω.2 1‖ ^ 2)]
  exact hsum.trans (by nlinarith [sq_nonneg K])

open TauCeti.Probability in
private lemma ex2_moments_actual :
    (∫ h : Fin 2 → ℂ, ∑ i : Fin 2, ‖h i‖ ^ 2 ∂ex2Measure) = 16 / 25 ∧
      (∫ h : Fin 2 → ℂ, (∑ i : Fin 2, ‖h i‖ ^ 2) ^ 2 ∂ex2Measure) =
        (16 / 25 : ℝ) ^ 2 + 64 / 625 * (2 + 2 * Real.sinc (Real.pi / 4) ^ 2) := by
  have hprob_ν : IsProbabilityMeasure ex2Nu := ex2Nu_props.1.1
  have := instIsProbabilityMeasurePhaseErrorProductMeasure 2 ex2Nu
  have hmeas_vec : Measurable (fun ω : (Fin 2 → ℝ) × (Fin 2 → ℂ) ↦
      cascadedChannelVec (2 / 5) ex2G ex2Phi ex2R ω.1 ω.2) :=
    (continuous_cascadedChannelVec (2 / 5) ex2G ex2Phi ex2R).measurable
  have hint4 := cascaded2_integrable_fourth_moment (2 / 5) ex2G ex2Phi ex2R hprob_ν
  have hint2 : Integrable (fun ω : (Fin 2 → ℝ) × (Fin 2 → ℂ) ↦
      ∑ i : Fin 2, ‖cascadedChannelVec (2 / 5) ex2G ex2Phi ex2R ω.1 ω.2 i‖ ^ 2)
      (cascadedJointMeasure 2 ex2Nu) := by
    have hc2 : Continuous fun ω : (Fin 2 → ℝ) × (Fin 2 → ℂ) ↦
        ∑ i : Fin 2, ‖cascadedChannelVec (2 / 5) ex2G ex2Phi ex2R ω.1 ω.2 i‖ ^ 2 := by
      simp only [Fin.sum_univ_two]
      exact ((continuous_cascadedChannelVec_apply (2 / 5) ex2G ex2Phi ex2R 0).norm.pow 2).add
        ((continuous_cascadedChannelVec_apply (2 / 5) ex2G ex2Phi ex2R 1).norm.pow 2)
    refine (hint4.add (integrable_const (1 : ℝ))).mono' hc2.aestronglyMeasurable
      (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), Pi.add_apply]
    nlinarith [sq_nonneg (∑ j : Fin 2,
      ‖cascadedChannelVec (2 / 5) ex2G ex2Phi ex2R ω.1 ω.2 j‖ ^ 2 - 1)]
  have hcond (φ_err : Fin 2 → ℝ) :
      (∫ z : Fin 2 → ℂ, ∑ i : Fin 2, ‖cascadedChannelVec (2 / 5) ex2G ex2Phi ex2R φ_err z i‖ ^ 2
          ∂properComplexGaussianMeasure 0 1) = 16 / 25 ∧
        (∫ z : Fin 2 → ℂ,
            (∑ i : Fin 2, ‖cascadedChannelVec (2 / 5) ex2G ex2Phi ex2R φ_err z i‖ ^ 2) ^ 2
          ∂properComplexGaussianMeasure 0 1) =
          (16 / 25 : ℝ) ^ 2 + 64 / 625 * (2 + 2 * Real.sinc (Real.pi / 4) ^ 2) := by
    let L_φ : Matrix (Fin 2) (Fin 2) ℂ :=
      (Real.sqrt (2 / 5) : ℂ) • (ex2G * ex2Phi * phaseErrorMatrix φ_err * CFC.sqrt ex2R)
    let C_φ : Matrix (Fin 2) (Fin 2) ℂ := L_φ * L_φᴴ
    have hC_eq : C_φ = ex2CondCov φ_err :=
      cond_cov_cascadedChannelVec (by norm_num) ex2G ex2Phi ex2R_posSemidef φ_err
    have hC_pos : C_φ.PosSemidef := by
      simpa [C_φ] using Matrix.PosSemidef.one.mul_mul_conjTranspose_same L_φ
    have hm_z : Measurable (fun z : Fin 2 → ℂ ↦
        cascadedChannelVec (2 / 5) ex2G ex2Phi ex2R φ_err z) :=
      ((continuous_cascadedChannelVec (2 / 5) ex2G ex2Phi ex2R).comp
        (continuous_const.prodMk continuous_id)).measurable
    let μ := properComplexGaussianMeasure (0 : Fin 2 → ℂ) C_φ
    have hlaw := cond_law_cascadedChannelVec (2 / 5) ex2G ex2Phi ex2R φ_err
    constructor
    · rw [(integral_map (μ := properComplexGaussianMeasure (0 : Fin 2 → ℂ) 1) hm_z.aemeasurable
          (by fun_prop : Continuous fun h : Fin 2 → ℂ ↦
            ∑ i : Fin 2, ‖h i‖ ^ 2).aestronglyMeasurable).symm, hlaw,
        integral_norm_sq_properComplexGaussianMeasure hC_pos, hC_eq, (ex2CondCov_traces φ_err).1,
        Complex.ofReal_re]
    · rw [(integral_map (μ := properComplexGaussianMeasure (0 : Fin 2 → ℂ) 1) hm_z.aemeasurable
          (by fun_prop : Continuous fun h : Fin 2 → ℂ ↦
            (∑ i : Fin 2, ‖h i‖ ^ 2) ^ 2).aestronglyMeasurable).symm, hlaw]
      have hexpand (h : Fin 2 → ℂ) : (((∑ i : Fin 2, ‖h i‖ ^ 2) ^ 2 : ℝ) : ℂ) =
          ∑ i : Fin 2, ∑ j : Fin 2, (h i * star (h i) * h j * star (h j)) := by
        rw [sq, Complex.ofReal_mul, Complex.ofReal_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, ← Complex.star_def]; ring
      have hint_m (i j : Fin 2) :
          Integrable (fun z : Fin 2 → ℂ ↦ z i * star (z i) * z j * star (z j)) μ :=
        integrable_mul_conj_mul_conj_properComplexGaussian C_φ i i j j
      have hval_m (i j : Fin 2) :
          (∫ z : Fin 2 → ℂ, z i * star (z i) * z j * star (z j) ∂μ) =
            C_φ i i * C_φ j j + C_φ i j * C_φ j i :=
        integral_mul_conj_mul_conj_properComplexGaussian hC_pos i i j j
      have hsum_split : (∑ i : Fin 2, ∑ j : Fin 2, (C_φ i i * C_φ j j + C_φ i j * C_φ j i)) =
          C_φ.trace ^ 2 + (C_φ ^ 2).trace := by
        simp_rw [Finset.sum_add_distrib]; congr 1
        · simp only [Matrix.trace, Matrix.diag, sq, Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
        · simp only [sq, Matrix.trace, Matrix.diag, Matrix.mul_apply]
      have hint_c : (∫ h : Fin 2 → ℂ, (((∑ i : Fin 2, ‖h i‖ ^ 2) ^ 2 : ℝ) : ℂ) ∂μ) =
          (((16 / 25 : ℝ) ^ 2 + 64 / 625 * (2 + 2 * Real.sinc (Real.pi / 4) ^ 2) : ℝ) : ℂ) := by
        simp_rw [hexpand]
        rw [integral_finsetSum Finset.univ fun i _ ↦
          integrable_finsetSum Finset.univ fun j _ ↦ hint_m i j]
        simp_rw [fun i ↦ integral_finsetSum Finset.univ fun j _ ↦ hint_m i j, hval_m]
        rw [hsum_split, hC_eq, (ex2CondCov_traces φ_err).1, (ex2CondCov_traces φ_err).2]
        push_cast; ring
      have h1 : RCLike.re (@RCLike.ofReal ℂ _ (∫ h : Fin 2 → ℂ, (∑ i : Fin 2, ‖h i‖ ^ 2) ^ 2 ∂μ)) =
          Complex.re (((16 / 25 : ℝ) ^ 2 +
            64 / 625 * (2 + 2 * Real.sinc (Real.pi / 4) ^ 2) : ℝ) : ℂ) :=
        congrArg Complex.re ((_root_.integral_ofReal (𝕜 := ℂ) (μ := μ)
          (f := fun h : Fin 2 → ℂ ↦ (∑ i : Fin 2, ‖h i‖ ^ 2) ^ 2)).symm.trans hint_c)
      exact (RCLike.ofReal_re _).symm.trans (h1.trans (Complex.ofReal_re _))
  refine ⟨?_, ?_⟩
  · rw [ex2Measure, integral_map hmeas_vec.aemeasurable
      (by fun_prop : Continuous fun h : Fin 2 → ℂ ↦ ∑ i : Fin 2, ‖h i‖ ^ 2).aestronglyMeasurable,
      cascadedJointMeasure_def, integral_prod _ hint2]
    simp_rw [fun φ ↦ (hcond φ).1]; simp
  · rw [ex2Measure, integral_map hmeas_vec.aemeasurable (by fun_prop :
        Continuous fun h : Fin 2 → ℂ ↦ (∑ i : Fin 2, ‖h i‖ ^ 2) ^ 2).aestronglyMeasurable,
      cascadedJointMeasure_def, integral_prod _ hint4]
    simp_rw [fun φ ↦ (hcond φ).2]; simp

/-- **Erratum 1c (Full standing-hypothesis multi-antenna interior-ES von Mises refutation of
Proposition 1, Eq. (8))**: On the multi-antenna (`M = 2, N = 2, N_H = 2`) correlated UPA
(`d_H = d_V = 1/8, λ = 1`), interior Energy Splitting (`β^t = 2/5, β^r = 3/5`), smooth von Mises
phase noise (`κ = 1`, `0 < m < 1`), and full-rank LoS channel `G` (`det G ≠ 0`) configuration, all
standing hypotheses hold simultaneously, yet `uatfSNR < closedFormSNR` (in particular,
`uatfSNR ≠ closedFormSNR`) for `σ₀ = 1`. -/
theorem erratum_uatfSNR_ne_closedFormSNR_standing_witness :
    let φ_init : Fin 2 → ℝ := fun n ↦ if n = 0 then 0 else Real.pi / 2
    let G := losChannelMatrix 2 2 1 1 (1 / 2) (1 / 4) φ_init φ_init 0 0
    let R := normUpaCorrelationMatrix 2 2 (1 / 8) (1 / 8) 1
    let ν := vonMisesPhaseErrorMeasure 1
    let cfg := mkStarRISConfig (fun _ ↦ 2 / 5) φ_init 0
      (fun _ ↦ by norm_num) (fun _ ↦ by norm_num)
    let m := phaseErrorCF ν
    let Φ_k := cfg.pbm .transmit
    let μ_actual := (cascadedJointMeasure 2 ν).map
      (fun ω : (Fin 2 → ℝ) × (Fin 2 → ℂ) ↦ cascadedChannelVec (2 / 5) G Φ_k R ω.1 ω.2)
    let R_bar := cascadedCovariance (2 / 5) G Φ_k R m
    G.det ≠ 0 ∧
      ¬ cfg.IsModeSwitching ∧
      (∀ k n, 0 < cfg.amp k n ∧ cfg.amp k n < 1) ∧
      IsSymmetricPhaseErrorLaw ν ∧
      0 < m ∧ m < 1 ∧
      R.PosSemidef ∧ (∀ n, R n n = 1) ∧ R 0 1 ≠ 0 ∧
      0 < R_bar.trace.re ∧
      uatfSNR μ_actual (mrtPrecoder μ_actual) 1 < closedFormSNR R_bar 1 ∧
      uatfSNR μ_actual (mrtPrecoder μ_actual) 1 ≠ closedFormSNR R_bar 1 := by
  change let m := phaseErrorCF ex2Nu
    ex2G.det ≠ 0 ∧ ¬ ex2Config.IsModeSwitching ∧
      (∀ k n, 0 < ex2Config.amp k n ∧ ex2Config.amp k n < 1) ∧
      IsSymmetricPhaseErrorLaw ex2Nu ∧ 0 < m ∧ m < 1 ∧
      ex2R.PosSemidef ∧ (∀ n, ex2R n n = 1) ∧ ex2R 0 1 ≠ 0 ∧ 0 < ex2Cov.trace.re ∧
      uatfSNR ex2Measure (mrtPrecoder ex2Measure) 1 < closedFormSNR ex2Cov 1 ∧
      uatfSNR ex2Measure (mrtPrecoder ex2Measure) 1 ≠ closedFormSNR ex2Cov 1
  dsimp only
  let t : ℝ := 4 / 25 * (2 + 2 * Real.sinc (Real.pi / 4) ^ 2) + 1
  let u : ℝ := 4 / 25 * (2 + 2 * phaseErrorCF ex2Nu ^ 4 * Real.sinc (Real.pi / 4) ^ 2) + 1
  have hu_pos : 0 < u := by have := pow_nonneg ex2Nu_props.2.1.le 4; positivity
  have hclosed : closedFormSNR ex2Cov 1 = (16 / 25 : ℝ) / u := by
    rw [closedFormSNR_def, ex2Cov_traces.1, ex2Cov_traces.2,
      div_eq_div_iff (by have := pow_nonneg ex2Nu_props.2.1.le 4; positivity) hu_pos.ne']
    dsimp only [u]; ring
  have hinner (h : Fin 2 → ℂ) : cvecInner h (mrtPrecoder ex2Measure h) =
      (((Real.sqrt (16 / 25))⁻¹ * ∑ i : Fin 2, ‖h i‖ ^ 2 : ℝ) : ℂ) := by
    rw [mrtPrecoder_def, ex2_moments_actual.1, show cvecInner h (((Real.sqrt (16 / 25))⁻¹ : ℝ) • h)
        = (((Real.sqrt (16 / 25))⁻¹ : ℝ) : ℂ) * cvecInner h h by
      simp only [cvecInner_def, Pi.smul_apply, Complex.real_smul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun _ _ ↦ ?_; ring, cvecInner_self, ← Complex.ofReal_mul]
  have hmean_norm_sq :
      ‖∫ h : Fin 2 → ℂ, cvecInner h (mrtPrecoder ex2Measure h) ∂ex2Measure‖ ^ 2 = 16 / 25 := by
    rw [show (∫ h : Fin 2 → ℂ, cvecInner h (mrtPrecoder ex2Measure h) ∂ex2Measure) =
        (((Real.sqrt (16 / 25))⁻¹ * (16 / 25) : ℝ) : ℂ) by
      simp_rw [hinner]; exact (_root_.integral_ofReal (𝕜 := ℂ) (μ := ex2Measure)
        (f := fun h : Fin 2 → ℂ ↦ (Real.sqrt (16 / 25))⁻¹ * ∑ i : Fin 2, ‖h i‖ ^ 2)).trans
        (by rw [integral_const_mul, ex2_moments_actual.1]; rfl), Complex.norm_real,
      Real.norm_of_nonneg (by positivity), mul_pow, inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hpow2 : (∫ h : Fin 2 → ℂ, ‖cvecInner h (mrtPrecoder ex2Measure h)‖ ^ 2 ∂ex2Measure) =
      25 / 16 * ((16 / 25 : ℝ) ^ 2 + 64 / 625 * (2 + 2 * Real.sinc (Real.pi / 4) ^ 2)) := by
    simp_rw [show ∀ h : Fin 2 → ℂ, ‖cvecInner h (mrtPrecoder ex2Measure h)‖ ^ 2 =
        (25 / 16 : ℝ) * (∑ i : Fin 2, ‖h i‖ ^ 2) ^ 2 from fun h ↦ by
      rw [hinner h, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (by positivity)
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)), mul_pow, inv_pow, Real.sq_sqrt (by norm_num)]
      norm_num]; rw [integral_const_mul, ex2_moments_actual.2]
  have hlt : uatfSNR ex2Measure (mrtPrecoder ex2Measure) 1 < closedFormSNR ex2Cov 1 := by
    rw [show uatfSNR ex2Measure (mrtPrecoder ex2Measure) 1 = (16 / 25 : ℝ) / t by
      rw [uatfSNR_def, hmean_norm_sq, hpow2]; congr 1; dsimp only [t]; ring, hclosed]
    exact div_lt_div_of_pos_left (by norm_num) hu_pos (by
      have := pow_lt_one₀ ex2Nu_props.2.1.le ex2Nu_props.2.2 (by norm_num : 4 ≠ 0)
      have := sq_pos_of_pos ex2Sinc_pos; dsimp only [u, t]; nlinarith)
  exact ⟨ex2G_det_ne_zero, ex2Config_props.1, ex2Config_props.2, ex2Nu_props.1,
    ex2Nu_props.2.1, ex2Nu_props.2.2, ex2R_posSemidef, ex2R_diag,
    by rw [ex2R_01]; exact Complex.ofReal_ne_zero.mpr ex2Sinc_pos.ne',
    by rw [ex2Cov_traces.1]; norm_num, hlt, hlt.ne⟩

end Papers.arxiv_2205_15710
