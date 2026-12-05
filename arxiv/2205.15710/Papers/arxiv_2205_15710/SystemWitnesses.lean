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
import TauCeti.Analysis.SpecialFunctions.BesselI

/-!
# Concrete Intended-Domain Non-Vacuity Witnesses

This module provides concrete intended-domain non-vacuity witnesses for Anastasios
Papazafeiropoulos, Zaid Abdullah, Pandelis Kourtessis, Steven Kisseleff, and Ioannis Krikidis,
*"Coverage Probability of STAR-RIS assisted Massive MIMO systems with Correlation and Phase
Errors"* (`arXiv:2205.15710v1`), verifying joint satisfiability of the system, correlation, phase
noise, coverage, and Projected Gradient Ascent (PGA) hypotheses on non-degenerate STAR-RIS
configurations (using Section IV's UPA spacing `d_H = d_V = λ/8`, von Mises phase noise `κ = 1`,
and Energy Splitting power split `β^t = 2/5`, `β^r = 3/5`):

1. **Single-BS-antenna (`M = 1, N = 2`) ES STAR-RIS & PGA witness**:
   `Papers.arxiv_2205_15710.intended_domain_pga_hypotheses_jointly_satisfied`.
2. **Multi-antenna (`M = 2, N = 2`) full-rank LoS STAR-RIS witness**:
   `Papers.arxiv_2205_15710.intended_domain_multi_antenna_witness`.
3. **Multi-antenna (`M = 2, N = 2, N_H = 2`) Proposition 1 & end-to-end standing witness**:
   `Papers.arxiv_2205_15710.intended_domain_proposition1_standing_witness`.
4. **Conventional RIS & strict protocol-separation (`Conventional RIS < MS`) witness**:
   `Papers.arxiv_2205_15710.intended_domain_conventional_ris_and_strict_protocol_witness`.

## Main declarations

* `Papers.arxiv_2205_15710.intended_domain_pga_hypotheses_jointly_satisfied`
* `Papers.arxiv_2205_15710.intended_domain_multi_antenna_witness`
* `Papers.arxiv_2205_15710.intended_domain_proposition1_standing_witness`
* `Papers.arxiv_2205_15710.intended_domain_conventional_ris_and_strict_protocol_witness`

## Source correspondence

* Section II.A–B (Eqs. (1)–(4)), Section III.A–C (Proposition 1 `\label{proposition:SNR}` Eq. (8),
  Proposition 2 Eq. (9), Conventional RIS baseline, Lemma 1 Eqs. (13)–(17)), and Section IV
  (numerical parameters and protocol comparison):
  `intended_domain_pga_hypotheses_jointly_satisfied`, `intended_domain_multi_antenna_witness`,
  `intended_domain_proposition1_standing_witness`,
  `intended_domain_conventional_ris_and_strict_protocol_witness`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped BigOperators ComplexOrder Matrix MatrixOrder NNReal Topology

namespace Papers.arxiv_2205_15710

private lemma diagonal_conj_apply {N : ℕ} (d : Fin N → ℂ)
    (M : Matrix (Fin N) (Fin N) ℂ) (a b : Fin N) :
    (Matrix.diagonal d * M * (Matrix.diagonal d)ᴴ) a b = d a * M a b * star (d b) := by
  rw [Matrix.diagonal_conjTranspose, Matrix.mul_diagonal, Matrix.diagonal_mul]
  rfl

private def witG1 : Matrix (Fin 1) (Fin 2) ℂ :=
  losChannelMatrix 1 2 1 1 1 (1 / 4) 0 0 0 0

private def witAngle : Fin 2 → ℝ :=
  fun n ↦ if n = 0 then 0 else Real.pi / 2

private def witG2 : Matrix (Fin 2) (Fin 2) ℂ :=
  losChannelMatrix 2 2 1 1 (1 / 2) (1 / 4) witAngle witAngle (fun _ ↦ 0) (fun _ ↦ 0)

private def witR : Matrix (Fin 2) (Fin 2) ℂ :=
  normUpaCorrelationMatrix 2 2 (1 / 8) (1 / 8) 1

private def witMeasure : Measure ℝ :=
  vonMisesPhaseErrorMeasure 1

private def witConfig : StarRISConfig 2 :=
  mkStarRISConfig (fun _ ↦ 2 / 5) witAngle 0
    (fun _ ↦ by norm_num) (fun _ ↦ by norm_num)

private lemma witG1_apply (n : Fin 2) : witG1 0 n = 1 := by
  simp [witG1, losChannelMatrix_apply]

private lemma witSinc_pos : 0 < Real.sinc (Real.pi / 4) := by
  rw [Real.sinc_of_ne_zero (by positivity)]
  exact div_pos (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos]))
    (by positivity)

private lemma witR_posSemidef : witR.PosSemidef :=
  posSemidef_normUpaCorrelationMatrix 2 2 (1 / 8) (1 / 8) 1

private lemma witR_diag (n : Fin 2) : witR n n = 1 :=
  normUpaCorrelationMatrix_diag 2 2 (1 / 8) (1 / 8) 1 n

private lemma witR_01 : witR 0 1 = (Real.sinc (Real.pi / 4) : ℂ) := by
  rw [witR, normUpaCorrelationMatrix_def, sincDistMatrix_apply]
  simp only [Fin.val_zero, Fin.val_one]
  have hnorm : ‖upaElementPos 2 (1 / 8) (1 / 8) 0 - upaElementPos 2 (1 / 8) (1 / 8) 1‖ =
      1 / 8 := by
    rw [EuclideanSpace.norm_eq]
    simp only [Fin.sum_univ_three, PiLp.sub_apply, upaElementPos_apply_zero,
      upaElementPos_apply_one, upaElementPos_apply_two, Real.norm_eq_abs, sq_abs]
    rw [show (0 - 0) ^ 2 + (((0 % 2 : ℕ) : ℝ) * (1 / 8) - ((1 % 2 : ℕ) : ℝ) * (1 / 8)) ^ 2 +
      (((0 / 2 : ℕ) : ℝ) * (1 / 8) - ((1 / 2 : ℕ) : ℝ) * (1 / 8)) ^ 2 = (1 / 8) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  rw [hnorm]
  congr 2
  ring

private lemma witR_10 : witR 1 0 = (Real.sinc (Real.pi / 4) : ℂ) := by
  have h := (witR_posSemidef.isHermitian.apply 1 0).symm
  rw [h, witR_01, Complex.star_def, Complex.conj_ofReal]

private lemma witR_01_ne_zero : witR 0 1 ≠ 0 := by
  rw [witR_01]
  exact Complex.ofReal_ne_zero.mpr witSinc_pos.ne'

private lemma witMeasure_symm : IsSymmetricPhaseErrorLaw witMeasure :=
  isSymmetricPhaseErrorLaw_vonMises zero_le_one

private lemma witCF_pos : 0 < phaseErrorCF witMeasure := by
  rw [witMeasure, phaseErrorCF_vonMises zero_le_one]
  exact div_pos (Real.besselI_pos (by norm_num) zero_lt_one) (Real.besselI_zero_left_pos 1)

private lemma witCF_lt_one : phaseErrorCF witMeasure < 1 := by
  rw [witMeasure, phaseErrorCF_vonMises zero_le_one, div_lt_one (Real.besselI_zero_left_pos 1)]
  have hrec := Real.besselI_sub_besselI 1 (one_ne_zero : (1 : ℝ) ≠ 0)
  norm_num only at hrec
  have hI1 : 0 < Real.besselI 1 1 := Real.besselI_pos (by norm_num) zero_lt_one
  have hI2 : 0 < Real.besselI 2 1 := Real.besselI_pos (by norm_num) zero_lt_one
  linarith

private lemma witCF_sq_le_one : phaseErrorCF witMeasure ^ 2 ≤ 1 :=
  witMeasure_symm.sq_phaseErrorCF_le_one

private lemma witConfig_not_isModeSwitching : ¬ witConfig.IsModeSwitching := by
  intro hms
  rcases hms .transmit 0 with h0 | h1
  · change (2 / 5 : ℝ) = 0 at h0; norm_num at h0
  · change (2 / 5 : ℝ) = 1 at h1; norm_num at h1

private lemma witConfig_amp_mem_Ioo (k : UserRegion) (n : Fin 2) :
    0 < witConfig.amp k n ∧ witConfig.amp k n < 1 := by
  cases k
  · change (0 : ℝ) < 2 / 5 ∧ (2 / 5 : ℝ) < 1; norm_num
  · change (0 : ℝ) < 1 - 2 / 5 ∧ (1 - 2 / 5 : ℝ) < 1; norm_num

private lemma witConfig_phase_transmit (n : Fin 2) :
    witConfig.phase .transmit n = witAngle n := by
  change wrapPhase (witAngle n) = witAngle n
  fin_cases n
  · exact wrapPhase_eq_self ⟨le_rfl, Real.two_pi_pos⟩
  · change wrapPhase (Real.pi / 2) = Real.pi / 2
    exact wrapPhase_eq_self ⟨by positivity, by linarith [Real.pi_pos]⟩

private lemma witConfig_amp_transmit (n : Fin 2) :
    witConfig.amp .transmit n = 2 / 5 := rfl

private lemma witEff_00 (m : ℝ) : effectiveCorrelation witR m 0 0 = 1 := by
  rw [effectiveCorrelation_def]
  change ((m ^ 2 : ℝ) : ℂ) * witR 0 0 +
    ((1 - m ^ 2 : ℝ) : ℂ) * (1 : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = 1
  rw [witR_diag 0, Matrix.one_apply_eq]
  push_cast; ring

private lemma witEff_11 (m : ℝ) : effectiveCorrelation witR m 1 1 = 1 := by
  rw [effectiveCorrelation_def]
  change ((m ^ 2 : ℝ) : ℂ) * witR 1 1 +
    ((1 - m ^ 2 : ℝ) : ℂ) * (1 : Matrix (Fin 2) (Fin 2) ℂ) 1 1 = 1
  rw [witR_diag 1, Matrix.one_apply_eq]
  push_cast; ring

private lemma witEff_01 (m : ℝ) :
    effectiveCorrelation witR m 0 1 = ((m ^ 2 * Real.sinc (Real.pi / 4) : ℝ) : ℂ) := by
  rw [effectiveCorrelation_def]
  change ((m ^ 2 : ℝ) : ℂ) * witR 0 1 +
    ((1 - m ^ 2 : ℝ) : ℂ) * (1 : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = _
  rw [witR_01, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1)]
  push_cast; ring

private lemma witEff_10 (m : ℝ) :
    effectiveCorrelation witR m 1 0 = ((m ^ 2 * Real.sinc (Real.pi / 4) : ℝ) : ℂ) := by
  rw [effectiveCorrelation_def]
  change ((m ^ 2 : ℝ) : ℂ) * witR 1 0 +
    ((1 - m ^ 2 : ℝ) : ℂ) * (1 : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = _
  rw [witR_10, Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0)]
  push_cast; ring

/-- **Joint intended-domain non-vacuity witness for ES STAR-RIS and PGA**: on a non-degenerate
correlated UPA STAR-RIS (`M = 1, N = 2, N_H = 2, L = 2`, `d_H = d_V = λ/8`, von Mises phase noise
`κ = 1` with `0 < m < 1`, Energy Splitting power split `β^t = 2/5, β^r = 3/5` with
`¬ cfg.IsModeSwitching`, and non-trivial phases `φ^t = [0, π/2]`), all hypotheses of
`starRIS_end_to_end_system_performance`, `starRIS_global_optimum_and_protocol_ordering`,
`starRIS_alternating_pga_step_guarantee`, `exists_pgaPhaseStep_strict_increase`,
`exists_pgaComplexStep_strict_increase`, `hasFDerivAt_coverageApprox_pbm`, and
`hasFDerivAt_coverageApprox_phase` hold simultaneously, with strictly positive coverage in `(0, 1)`
and strictly positive phase gradient `realPhaseGradCoverage ... 0 > 0`. -/
theorem intended_domain_pga_hypotheses_jointly_satisfied :
    let G := losChannelMatrix 1 2 1 1 1 (1 / 4) 0 0 0 0
    let R := normUpaCorrelationMatrix 2 2 (1 / 8) (1 / 8) 1
    let ν := vonMisesPhaseErrorMeasure 1
    let φ_init : Fin 2 → ℝ := fun n ↦ if n = 0 then 0 else Real.pi / 2
    let cfg := mkStarRISConfig (fun _ ↦ 2 / 5) φ_init 0
      (fun _ ↦ by norm_num) (fun _ ↦ by norm_num)
    let m := phaseErrorCF ν
    let β_t := cfg.amp .transmit
    let φ_t := cfg.phase .transmit
    let R_bar := cascadedCovariance (2 / 5) G (cfg.pbm .transmit) R m
    ¬ cfg.IsModeSwitching ∧
      IsSymmetricPhaseErrorLaw ν ∧
      0 < m ∧ m ^ 2 ≤ 1 ∧
      R.PosSemidef ∧ (∀ n, R n n = 1) ∧ R 0 1 ≠ 0 ∧
      0 < R_bar.trace.re ∧
      0 < closedFormSNR R_bar 1 ∧
      0 < starRISCoverage 2 (2 / 5) G (cfg.pbm .transmit) R m 1 1 ∧
      starRISCoverage 2 (2 / 5) G (cfg.pbm .transmit) R m 1 1 < 1 ∧
      snrInterfTerm (2 / 5) G (pbmDiag β_t φ_t) R m 1 ≠ 0 ∧
      0 < realPhaseGradCoverage 2 (2 / 5) G β_t φ_t R m 1 1 0 := by
  change let m := phaseErrorCF witMeasure
    let β_t := witConfig.amp .transmit
    let φ_t := witConfig.phase .transmit
    let R_bar := cascadedCovariance (2 / 5) witG1 (witConfig.pbm .transmit) witR m
    ¬ witConfig.IsModeSwitching ∧
      IsSymmetricPhaseErrorLaw witMeasure ∧
      0 < m ∧ m ^ 2 ≤ 1 ∧
      witR.PosSemidef ∧ (∀ n, witR n n = 1) ∧ witR 0 1 ≠ 0 ∧
      0 < R_bar.trace.re ∧
      0 < closedFormSNR R_bar 1 ∧
      0 < starRISCoverage 2 (2 / 5) witG1 (witConfig.pbm .transmit) witR m 1 1 ∧
      starRISCoverage 2 (2 / 5) witG1 (witConfig.pbm .transmit) witR m 1 1 < 1 ∧
      snrInterfTerm (2 / 5) witG1 (pbmDiag β_t φ_t) witR m 1 ≠ 0 ∧
      0 < realPhaseGradCoverage 2 (2 / 5) witG1 β_t φ_t witR m 1 1 0
  dsimp only
  let m := phaseErrorCF witMeasure
  let β_t := witConfig.amp .transmit
  let φ_t := witConfig.phase .transmit
  let w := pbmDiag β_t φ_t
  let R_bar := cascadedCovariance (2 / 5) witG1 (witConfig.pbm .transmit) witR m
  have hnot_ms : ¬ witConfig.IsModeSwitching := witConfig_not_isModeSwitching
  have hR01_ne : witR 0 1 ≠ 0 := witR_01_ne_zero
  have hw0 : w 0 = (Real.sqrt (2 / 5) : ℂ) := by
    change pbmDiag (witConfig.amp .transmit) (witConfig.phase .transmit) 0 = _
    rw [pbmDiag_apply, witConfig_amp_transmit 0, witConfig_phase_transmit 0]
    simp [witAngle]
  have hw1 : w 1 = (Real.sqrt (2 / 5) : ℂ) * Complex.I := by
    change pbmDiag (witConfig.amp .transmit) (witConfig.phase .transmit) 1 = _
    rw [pbmDiag_apply, witConfig_amp_transmit 1, witConfig_phase_transmit 1]
    have hφ1 : witAngle 1 = Real.pi / 2 := rfl
    rw [hφ1, mul_comm Complex.I, Complex.exp_mul_I]
    simp only [Complex.ofReal_div, Complex.ofReal_ofNat, Complex.cos_pi_div_two,
      Complex.sin_pi_div_two, zero_add, one_mul]
  have hsqrt_sq : (Real.sqrt (2 / 5) : ℂ) * (Real.sqrt (2 / 5) : ℂ) = (2 / 5 : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have heff00 : effectiveCorrelation witR m 0 0 = 1 := witEff_00 m
  have heff11 : effectiveCorrelation witR m 1 1 = 1 := witEff_11 m
  have heff01 : effectiveCorrelation witR m 0 1 = ((m ^ 2 * Real.sinc (Real.pi / 4) : ℝ) : ℂ) :=
    witEff_01 m
  have heff10 : effectiveCorrelation witR m 1 0 = ((m ^ 2 * Real.sinc (Real.pi / 4) : ℝ) : ℂ) :=
    witEff_10 m
  have hRbar_00 : R_bar 0 0 = ((8 / 25 : ℝ) : ℂ) := by
    change (cascadedCovariance (2 / 5) witG1 (witConfig.pbm .transmit) witR m) 0 0 = _
    rw [StarRISConfig.pbm_def, pbmMatrix_def, cascadedCovariance_def, Matrix.smul_apply,
      smul_eq_mul]
    have hmid :
        (witG1 * Matrix.diagonal w * effectiveCorrelation witR m *
          (Matrix.diagonal w)ᴴ * witG1ᴴ) 0 0 =
        ∑ a : Fin 2, ∑ b : Fin 2,
          w a * effectiveCorrelation witR m a b * star (w b) := by
      have hassoc :
          witG1 * Matrix.diagonal w * effectiveCorrelation witR m *
            (Matrix.diagonal w)ᴴ * witG1ᴴ =
          witG1 * (Matrix.diagonal w * effectiveCorrelation witR m *
            (Matrix.diagonal w)ᴴ) * witG1ᴴ := by
        simp only [Matrix.mul_assoc]
      have hD (a b : Fin 2) :
          (Matrix.diagonal w * effectiveCorrelation witR m * (Matrix.diagonal w)ᴴ) a b =
            w a * effectiveCorrelation witR m a b * star (w b) :=
        diagonal_conj_apply w (effectiveCorrelation witR m) a b
      rw [hassoc, Matrix.mul_apply, Fin.sum_univ_two, Matrix.mul_apply, Matrix.mul_apply,
        Fin.sum_univ_two, Fin.sum_univ_two, hD, hD, hD, hD]
      simp only [Fin.sum_univ_two, Matrix.conjTranspose_apply, witG1_apply, star_one,
        one_mul, mul_one]
      ring
    change ((2 / 5 : ℝ) : ℂ) *
      (witG1 * Matrix.diagonal w * effectiveCorrelation witR m *
        (Matrix.diagonal w)ᴴ * witG1ᴴ) 0 0 = _
    rw [hmid]
    simp only [Fin.sum_univ_two, heff00, heff11, heff01, heff10, hw0, hw1, Complex.star_def,
      map_mul, Complex.conj_ofReal, Complex.conj_I]
    calc
      ((2 / 5 : ℝ) : ℂ) *
          ((Real.sqrt (2 / 5) : ℂ) * 1 * (Real.sqrt (2 / 5) : ℂ) +
            (Real.sqrt (2 / 5) : ℂ) * ↑(m ^ 2 * Real.sinc (Real.pi / 4)) *
              ((Real.sqrt (2 / 5) : ℂ) * -Complex.I) +
            ((Real.sqrt (2 / 5) : ℂ) * Complex.I * ↑(m ^ 2 * Real.sinc (Real.pi / 4)) *
              (Real.sqrt (2 / 5) : ℂ) +
              (Real.sqrt (2 / 5) : ℂ) * Complex.I * 1 * ((Real.sqrt (2 / 5) : ℂ) * -Complex.I)))
        = ((2 / 5 : ℝ) : ℂ) *
            (((Real.sqrt (2 / 5) : ℂ) * (Real.sqrt (2 / 5) : ℂ)) * (1 - Complex.I ^ 2)) := by
          ring
      _ = ((2 / 5 : ℝ) : ℂ) * ((2 / 5 : ℂ) * (1 - (-1))) := by rw [hsqrt_sq, Complex.I_sq]
      _ = ((8 / 25 : ℝ) : ℂ) := by push_cast; norm_num
  have htr : 0 < R_bar.trace.re := by
    simp only [Matrix.trace, Matrix.diag, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, hRbar_00, Complex.ofReal_re]
    norm_num
  have hRbar_pos : R_bar.PosSemidef :=
    posSemidef_cascadedCovariance (by norm_num) witG1 (witConfig.pbm .transmit)
      witR_posSemidef witCF_sq_le_one
  have hγ : 0 < closedFormSNR R_bar 1 := closedFormSNR_pos hRbar_pos.isHermitian htr zero_le_one
  have hcov_pos : 0 < starRISCoverage 2 (2 / 5) witG1 (witConfig.pbm .transmit) witR m 1 1 := by
    rw [starRISCoverage_def, coverageApprox_eq_one_sub_pow]
    have hη : 0 < alzerEta 2 := alzerEta_pos (by omega)
    have hexp_pos : 0 < Real.exp (-alzerEta 2 * 1 / closedFormSNR R_bar 1) := Real.exp_pos _
    have hexp_lt : Real.exp (-alzerEta 2 * 1 / closedFormSNR R_bar 1) < 1 := by
      rw [Real.exp_lt_one_iff]
      exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_neg_of_pos hη) zero_lt_one) hγ
    have hpow : (1 - Real.exp (-alzerEta 2 * 1 / closedFormSNR R_bar 1)) ^ 2 < 1 := by
      nlinarith
    linarith
  have hcov_lt_one : starRISCoverage 2 (2 / 5) witG1 (witConfig.pbm .transmit) witR m 1 1 < 1 := by
    rw [starRISCoverage_def, coverageApprox_eq_one_sub_pow]
    have hη : 0 < alzerEta 2 := alzerEta_pos (by omega)
    have hexp_pos : 0 < Real.exp (-alzerEta 2 * 1 / closedFormSNR R_bar 1) := Real.exp_pos _
    have hexp_lt : Real.exp (-alzerEta 2 * 1 / closedFormSNR R_bar 1) < 1 := by
      rw [Real.exp_lt_one_iff]
      exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_neg_of_pos hη) zero_lt_one) hγ
    have hpow : 0 < (1 - Real.exp (-alzerEta 2 * 1 / closedFormSNR R_bar 1)) ^ 2 :=
      pow_pos (sub_pos.mpr hexp_lt) 2
    linarith
  have hI_pos : 0 < snrInterfTerm (2 / 5) witG1 w witR m 1 := by
    have hpsd_w : (cascadedCovariance (2 / 5) witG1 (Matrix.diagonal w) witR m).PosSemidef := by
      have hp := hRbar_pos
      change (cascadedCovariance (2 / 5) witG1 (witConfig.pbm .transmit) witR m).PosSemidef at hp
      rw [StarRISConfig.pbm_def, pbmMatrix_def] at hp
      exact hp
    have htr_w : 0 < (cascadedCovariance (2 / 5) witG1 (Matrix.diagonal w) witR m).trace.re := by
      have ht := htr
      change 0 < (cascadedCovariance (2 / 5) witG1 (witConfig.pbm .transmit) witR m).trace.re at ht
      rw [StarRISConfig.pbm_def, pbmMatrix_def] at ht
      exact ht
    exact snrInterfTerm_pos_of_posSemidef (2 / 5) witG1 w witR m 1 hpsd_w htr_w zero_le_one
  have hgrad_pos : 0 < realPhaseGradCoverage 2 (2 / 5) witG1 β_t φ_t witR m 1 1 0 := by
    rw [realPhaseGradCoverage_def]
    change 0 < 2 * (star (w 0) * wirtingerGradCoverage 2 (2 / 5) witG1 w witR m 1 1 0).im
    let R_bar_w := cascadedCovariance (2 / 5) witG1 (Matrix.diagonal w) witR m
    have hRbar_w_00 : R_bar_w 0 0 = ((8 / 25 : ℝ) : ℂ) := by
      have hr := hRbar_00
      change (cascadedCovariance (2 / 5) witG1 (witConfig.pbm .transmit) witR m) 0 0 = _ at hr
      rw [StarRISConfig.pbm_def, pbmMatrix_def] at hr
      exact hr
    have hG2 (a b : Fin 2) : (witG1ᴴ * witG1) a b = 1 := by
      rw [Matrix.mul_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
        Matrix.conjTranspose_apply, witG1_apply a, witG1_apply b]
      norm_num
    have hGRG (a b : Fin 2) : (witG1ᴴ * R_bar_w * witG1) a b = ((8 / 25 : ℝ) : ℂ) := by
      rw [Matrix.mul_apply]
      simp only [Matrix.mul_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
        Matrix.conjTranspose_apply, witG1_apply, hRbar_w_00]
      norm_num
    let Z : ℂ := ((2 / 5 : ℝ) : ℂ) *
      (witG1ᴴ * witG1 * Matrix.diagonal w * effectiveCorrelation witR m) 0 0
    have hZ_eq :
        Z = ((2 / 5 : ℝ) : ℂ) *
          ((Real.sqrt (2 / 5) : ℂ) +
            (Real.sqrt (2 / 5) : ℂ) * Complex.I *
              ((m ^ 2 * Real.sinc (Real.pi / 4) : ℝ) : ℂ)) := by
      change ((2 / 5 : ℝ) : ℂ) *
        (witG1ᴴ * witG1 * Matrix.diagonal w * effectiveCorrelation witR m) 0 0 = _
      congr 1
      rw [Matrix.mul_apply, Fin.sum_univ_two]
      simp only [Matrix.mul_diagonal, hG2, hw0, hw1, heff00, heff10]
      ring
    have hSig0 :
        wirtingerGradSignal (2 / 5) witG1 w witR m 0 = ((16 / 25 : ℝ) : ℂ) * Z := by
      rw [wirtingerGradSignal_def]
      have htr_w : R_bar_w.trace.re = 8 / 25 := by
        simp [Matrix.trace, Matrix.diag, hRbar_w_00]
      change 2 * ((2 / 5 : ℝ) : ℂ) * (R_bar_w.trace.re : ℂ) *
        (witG1ᴴ * witG1 * Matrix.diagonal w * effectiveCorrelation witR m) 0 0 =
        ((16 / 25 : ℝ) : ℂ) * Z
      rw [htr_w]
      change 2 * ((2 / 5 : ℝ) : ℂ) * ((8 / 25 : ℝ) : ℂ) *
        (witG1ᴴ * witG1 * Matrix.diagonal w * effectiveCorrelation witR m) 0 0 =
        ((16 / 25 : ℝ) : ℂ) * (((2 / 5 : ℝ) : ℂ) *
          (witG1ᴴ * witG1 * Matrix.diagonal w * effectiveCorrelation witR m) 0 0)
      push_cast
      ring
    have hInt0 :
        wirtingerGradInterf (2 / 5) witG1 w witR m 1 0 = ((41 / 25 : ℝ) : ℂ) * Z := by
      rw [wirtingerGradInterf_def]
      have hterm1 :
          (witG1ᴴ * R_bar_w * witG1 * Matrix.diagonal w * effectiveCorrelation witR m) 0 0 =
            ((8 / 25 : ℝ) : ℂ) *
              (witG1ᴴ * witG1 * Matrix.diagonal w * effectiveCorrelation witR m) 0 0 := by
        rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two]
        simp only [Matrix.mul_apply, Fin.sum_univ_two, hGRG, hG2]
        ring
      change 2 * ((2 / 5 : ℝ) : ℂ) *
          (witG1ᴴ * R_bar_w * witG1 * Matrix.diagonal w * effectiveCorrelation witR m) 0 0 +
        (1 : ℂ) * ((2 / 5 : ℝ) : ℂ) *
          (witG1ᴴ * witG1 * Matrix.diagonal w * effectiveCorrelation witR m) 0 0 =
        ((41 / 25 : ℝ) : ℂ) * Z
      rw [hterm1]
      change 2 * ((2 / 5 : ℝ) : ℂ) * (((8 / 25 : ℝ) : ℂ) *
          (witG1ᴴ * witG1 * Matrix.diagonal w * effectiveCorrelation witR m) 0 0) +
        (1 : ℂ) * ((2 / 5 : ℝ) : ℂ) *
          (witG1ᴴ * witG1 * Matrix.diagonal w * effectiveCorrelation witR m) 0 0 =
        ((41 / 25 : ℝ) : ℂ) * (((2 / 5 : ℝ) : ℂ) *
          (witG1ᴴ * witG1 * Matrix.diagonal w * effectiveCorrelation witR m) 0 0)
      push_cast
      ring
    have hS_val : snrSignalTerm (2 / 5) witG1 w witR m = 64 / 625 := by
      rw [snrSignalTerm_def]
      have htr_w : R_bar_w.trace.re = 8 / 25 := by
        simp [Matrix.trace, Matrix.diag, hRbar_w_00]
      change R_bar_w.trace.re ^ 2 = 64 / 625
      rw [htr_w]
      norm_num
    have hI_val : snrInterfTerm (2 / 5) witG1 w witR m 1 = 264 / 625 := by
      rw [snrInterfTerm_def]
      have htr_w : R_bar_w.trace.re = 8 / 25 := by
        simp [Matrix.trace, Matrix.diag, hRbar_w_00]
      have htr2_w : (R_bar_w ^ 2).trace.re = 64 / 625 := by
        simp only [sq, Matrix.trace, Matrix.diag, Finset.univ_unique, Fin.default_eq_zero,
          Finset.sum_singleton, Matrix.mul_apply, hRbar_w_00]
        norm_num
      change (R_bar_w ^ 2).trace.re + 1 * R_bar_w.trace.re = 264 / 625
      rw [htr_w, htr2_w]
      norm_num
    have hSNR0 :
        wirtingerGradSNR (2 / 5) witG1 w witR m 1 0 = ((625 / 1089 : ℝ) : ℂ) * Z := by
      rw [wirtingerGradSNR_def]
      dsimp only
      rw [hSig0, hInt0, hS_val, hI_val]
      push_cast
      ring
    have hγ_w : 0 < closedFormSNR R_bar_w 1 := by
      have hg := hγ
      change 0 < closedFormSNR
        (cascadedCovariance (2 / 5) witG1 (witConfig.pbm .transmit) witR m) 1 at hg
      rw [StarRISConfig.pbm_def, pbmMatrix_def] at hg
      exact hg
    have hdcov : 0 < derivCoverageWRTSNR 2 (closedFormSNR R_bar_w 1) 1 :=
      derivCoverageWRTSNR_pos (by omega) hγ_w zero_lt_one
    have hCov0 :
        wirtingerGradCoverage 2 (2 / 5) witG1 w witR m 1 1 0 =
          ((derivCoverageWRTSNR 2 (closedFormSNR R_bar_w 1) 1 * (625 / 1089) : ℝ) : ℂ) * Z := by
      rw [wirtingerGradCoverage_def]
      change (derivCoverageWRTSNR 2 (closedFormSNR R_bar_w 1) 1 : ℂ) *
        wirtingerGradSNR (2 / 5) witG1 w witR m 1 0 = _
      rw [hSNR0]
      push_cast
      ring
    have hstarZ :
        star (w 0) * Z =
          ((4 / 25 : ℝ) : ℂ) +
            ((4 / 25 * (m ^ 2 * Real.sinc (Real.pi / 4)) : ℝ) : ℂ) * Complex.I := by
      rw [hZ_eq, hw0, Complex.star_def, Complex.conj_ofReal]
      calc
        (Real.sqrt (2 / 5) : ℂ) *
            (((2 / 5 : ℝ) : ℂ) *
              ((Real.sqrt (2 / 5) : ℂ) +
                (Real.sqrt (2 / 5) : ℂ) * Complex.I * ↑(m ^ 2 * Real.sinc (Real.pi / 4))))
          = ((2 / 5 : ℝ) : ℂ) * ((Real.sqrt (2 / 5) : ℂ) * (Real.sqrt (2 / 5) : ℂ)) +
              ((2 / 5 : ℝ) : ℂ) * ((Real.sqrt (2 / 5) : ℂ) * (Real.sqrt (2 / 5) : ℂ)) *
                ↑(m ^ 2 * Real.sinc (Real.pi / 4)) * Complex.I := by ring
        _ = ((4 / 25 : ℝ) : ℂ) +
              ((4 / 25 * (m ^ 2 * Real.sinc (Real.pi / 4)) : ℝ) : ℂ) * Complex.I := by
            rw [hsqrt_sq]
            push_cast
            ring
    rw [hCov0]
    have hprod :
        star (w 0) *
            (((derivCoverageWRTSNR 2 (closedFormSNR R_bar_w 1) 1 * (625 / 1089) : ℝ) : ℂ) * Z) =
          ((derivCoverageWRTSNR 2 (closedFormSNR R_bar_w 1) 1 * (625 / 1089) : ℝ) : ℂ) *
            (star (w 0) * Z) := by ring
    have hcoeff :
        (((derivCoverageWRTSNR 2 (closedFormSNR R_bar_w 1) 1 * (625 / 1089) : ℝ) : ℂ) *
            (star (w 0) * Z)).im =
          (derivCoverageWRTSNR 2 (closedFormSNR R_bar_w 1) 1 * (625 / 1089)) *
            (star (w 0) * Z).im := by
      rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    rw [hprod, hcoeff, hstarZ]
    simp only [Complex.add_im, Complex.ofReal_im, zero_add, Complex.mul_im, Complex.ofReal_re,
      Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero]
    have hm_pos : 0 < m := witCF_pos
    have hsinc_pos : 0 < Real.sinc (Real.pi / 4) := by
      rw [Real.sinc_of_ne_zero (by positivity), Real.sin_pi_div_four]
      positivity
    positivity
  exact ⟨hnot_ms, witMeasure_symm, witCF_pos, witCF_sq_le_one, witR_posSemidef, witR_diag,
    hR01_ne, htr, hγ, hcov_pos, hcov_lt_one, hI_pos.ne', hgrad_pos⟩

private lemma witG2_00 : witG2 0 0 = 1 := by
  rw [witG2, losChannelMatrix_apply]
  simp only [Fin.val_zero, Nat.cast_zero, zero_mul, Real.sin_zero, mul_zero, add_zero,
    Complex.ofReal_zero, Complex.exp_zero, mul_one, Real.sqrt_one, Complex.ofReal_one]

private lemma witG2_01 : witG2 0 1 = 1 := by
  rw [witG2, losChannelMatrix_apply]
  simp only [Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one, zero_mul, Real.sin_zero,
    mul_zero, add_zero, Complex.ofReal_zero, Complex.exp_zero, mul_one, Real.sqrt_one,
    Complex.ofReal_one]

private lemma witG2_10 : witG2 1 0 = 1 := by
  rw [witG2, losChannelMatrix_apply]
  simp only [witAngle, Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one, ↓reduceIte,
    Real.sin_zero, mul_zero, zero_add, Complex.ofReal_zero, Complex.exp_zero, mul_one,
    Real.sqrt_one, Complex.ofReal_one]

private lemma witG2_11 : witG2 1 1 = -1 := by
  rw [witG2, losChannelMatrix_apply]
  simp only [witAngle, Fin.val_one, Nat.cast_one, one_ne_zero, ↓reduceIte, Real.sin_pi_div_two,
    mul_one, Real.sin_zero, mul_zero, add_zero, div_one, Real.sqrt_one, Complex.ofReal_one,
    one_mul]
  have harg : (2 * Real.pi * (1 / 2) : ℝ) = Real.pi := by ring
  rw [harg, mul_comm Complex.I, Complex.exp_pi_mul_I]

private lemma witG2_det_ne_zero : witG2.det ≠ 0 := by
  rw [Matrix.det_fin_two, witG2_00, witG2_01, witG2_10, witG2_11]
  norm_num

private lemma witG2_conjTranspose_mul (a b : Fin 2) :
    (witG2ᴴ * witG2) a b = if a = b then 2 else 0 := by
  rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, Matrix.conjTranspose_apply]
  fin_cases a <;> fin_cases b <;> simp [witG2_00, witG2_01, witG2_10, witG2_11] <;> norm_num

private lemma witG2_cascadedCovariance_trace (β_k : ℝ) (Φ : Matrix (Fin 2) (Fin 2) ℂ) (m : ℝ) :
    (cascadedCovariance β_k witG2 Φ witR m).trace =
      (β_k : ℂ) * ∑ a : Fin 2, 2 * (Φ * effectiveCorrelation witR m * Φᴴ) a a := by
  rw [cascadedCovariance_def, Matrix.trace_smul, smul_eq_mul]
  congr 1
  let C := Φ * effectiveCorrelation witR m * Φᴴ
  have hassoc : witG2 * Φ * effectiveCorrelation witR m * Φᴴ * witG2ᴴ = witG2 * C * witG2ᴴ := by
    simp only [C, Matrix.mul_assoc]
  have hG2 : witG2ᴴ * witG2 = (2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext a b
    rw [witG2_conjTranspose_mul, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs <;> ring
  rw [hassoc, Matrix.trace_mul_comm (witG2 * C) witG2ᴴ, ← Matrix.mul_assoc witG2ᴴ witG2 C,
    hG2, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, smul_eq_mul]
  simp only [Matrix.trace, Matrix.diag, Finset.mul_sum, C]

private lemma witRbar2_transmit_trace_pos (m : ℝ) :
    0 < (cascadedCovariance (2 / 5) witG2 (witConfig.pbm .transmit) witR m).trace.re := by
  have ht := witG2_cascadedCovariance_trace (2 / 5) (witConfig.pbm .transmit) m
  have hdiag_t (a : Fin 2) :
      (witConfig.pbm .transmit * effectiveCorrelation witR m *
        (witConfig.pbm .transmit)ᴴ) a a = (2 / 5 : ℂ) := by
    rw [StarRISConfig.pbm_def, pbmMatrix_def, diagonal_conj_apply]
    have hp0 : pbmDiag (witConfig.amp .transmit) (witConfig.phase .transmit) 0 =
        (Real.sqrt (2 / 5) : ℂ) := by
      rw [pbmDiag_apply, witConfig_amp_transmit 0, witConfig_phase_transmit 0]
      simp [witAngle]
    have hp1 : pbmDiag (witConfig.amp .transmit) (witConfig.phase .transmit) 1 =
        (Real.sqrt (2 / 5) : ℂ) * Complex.I := by
      rw [pbmDiag_apply, witConfig_amp_transmit 1, witConfig_phase_transmit 1]
      have hφ1 : witAngle 1 = Real.pi / 2 := rfl
      rw [hφ1, mul_comm Complex.I, Complex.exp_mul_I]
      simp only [Complex.ofReal_div, Complex.ofReal_ofNat, Complex.cos_pi_div_two,
        Complex.sin_pi_div_two, zero_add, one_mul]
    have hsq : (Real.sqrt (2 / 5) : ℂ) * (Real.sqrt (2 / 5) : ℂ) = (2 / 5 : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
      norm_num
    fin_cases a <;> dsimp only
    · rw [show (⟨0, by decide⟩ : Fin 2) = 0 from rfl, hp0, witEff_00 m, Complex.star_def,
        Complex.conj_ofReal]
      calc
        (Real.sqrt (2 / 5) : ℂ) * 1 * (Real.sqrt (2 / 5) : ℂ)
          = (Real.sqrt (2 / 5) : ℂ) * (Real.sqrt (2 / 5) : ℂ) := by ring
        _ = (2 / 5 : ℂ) := hsq
    · rw [show (⟨1, by decide⟩ : Fin 2) = 1 from rfl, hp1, witEff_11 m, Complex.star_def,
        map_mul, Complex.conj_ofReal, Complex.conj_I]
      calc
        (Real.sqrt (2 / 5) : ℂ) * Complex.I * 1 * ((Real.sqrt (2 / 5) : ℂ) * -Complex.I)
          = ((Real.sqrt (2 / 5) : ℂ) * (Real.sqrt (2 / 5) : ℂ)) * (-Complex.I ^ 2) := by ring
        _ = (2 / 5 : ℂ) := by rw [hsq, Complex.I_sq]; norm_num
  simp only [Fin.sum_univ_two, hdiag_t 0, hdiag_t 1] at ht
  have hre := congrArg Complex.re ht
  rw [hre]
  norm_num

private lemma witRbar2_reflect_trace_pos (m : ℝ) :
    0 < (cascadedCovariance (3 / 5) witG2 (witConfig.pbm .reflect) witR m).trace.re := by
  have hr := witG2_cascadedCovariance_trace (3 / 5) (witConfig.pbm .reflect) m
  have hdiag_r (a : Fin 2) :
      (witConfig.pbm .reflect * effectiveCorrelation witR m *
        (witConfig.pbm .reflect)ᴴ) a a =
      ((3 / 5 : ℝ) : ℂ) * effectiveCorrelation witR m a a := by
    rw [StarRISConfig.pbm_def, pbmMatrix_def, diagonal_conj_apply]
    have hp (b : Fin 2) :
        pbmDiag (witConfig.amp .reflect) (witConfig.phase .reflect) b =
          (Real.sqrt (3 / 5) : ℂ) := by
      rw [pbmDiag_apply]
      have hβ : witConfig.amp .reflect b = 3 / 5 := by
        change 1 - (2 / 5 : ℝ) = 3 / 5; norm_num
      have hφ : witConfig.phase .reflect b = 0 := wrapPhase_eq_self ⟨le_rfl, Real.two_pi_pos⟩
      rw [hβ, hφ]
      simp
    have hsq : (Real.sqrt (3 / 5) : ℂ) * (Real.sqrt (3 / 5) : ℂ) = ((3 / 5 : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    rw [hp a, Complex.star_def, Complex.conj_ofReal]
    calc
      (Real.sqrt (3 / 5) : ℂ) * effectiveCorrelation witR m a a * (Real.sqrt (3 / 5) : ℂ)
        = ((Real.sqrt (3 / 5) : ℂ) * (Real.sqrt (3 / 5) : ℂ)) *
            effectiveCorrelation witR m a a := by ring
      _ = ((3 / 5 : ℝ) : ℂ) * effectiveCorrelation witR m a a := by rw [hsq]
  simp only [Fin.sum_univ_two, hdiag_r 0, hdiag_r 1, witEff_00 m, witEff_11 m] at hr
  have hre := congrArg Complex.re hr
  rw [hre]
  norm_num

private lemma witRbar2_transmit_posSemidef :
    (cascadedCovariance (2 / 5) witG2 (witConfig.pbm .transmit) witR
      (phaseErrorCF witMeasure)).PosSemidef :=
  posSemidef_cascadedCovariance (by norm_num) witG2 (witConfig.pbm .transmit)
    witR_posSemidef witCF_sq_le_one

private lemma witRbar2_reflect_posSemidef :
    (cascadedCovariance (3 / 5) witG2 (witConfig.pbm .reflect) witR
      (phaseErrorCF witMeasure)).PosSemidef :=
  posSemidef_cascadedCovariance (by norm_num) witG2 (witConfig.pbm .reflect)
    witR_posSemidef witCF_sq_le_one

/-- **Multi-antenna (`M = 2, N = 2`) intended-domain non-vacuity witness**: on a full-rank `2 × 2`
LoS BS--RIS channel `G` (`G_{0,0} = 1`, `G_{1,1} = -1`), correlated UPA `R`, von Mises phase
noise `ν` (`κ = 1`), and Energy Splitting configuration `cfg`, both `t` and `r` covariances have
positive trace and `totalStarRISCoverage > 0`. -/
theorem intended_domain_multi_antenna_witness :
    let φ_init : Fin 2 → ℝ := fun n ↦ if n = 0 then 0 else Real.pi / 2
    let G := losChannelMatrix 2 2 1 1 (1 / 2) (1 / 4) φ_init φ_init (fun _ ↦ 0) (fun _ ↦ 0)
    let R := normUpaCorrelationMatrix 2 2 (1 / 8) (1 / 8) 1
    let ν := vonMisesPhaseErrorMeasure 1
    let cfg := mkStarRISConfig (fun _ ↦ 2 / 5) φ_init 0
      (fun _ ↦ by norm_num) (fun _ ↦ by norm_num)
    let m := phaseErrorCF ν
    G 0 0 = 1 ∧ G 1 1 = -1 ∧
      0 < (cascadedCovariance (2 / 5) G (cfg.pbm .transmit) R m).trace.re ∧
      0 < (cascadedCovariance (3 / 5) G (cfg.pbm .reflect) R m).trace.re ∧
      0 < totalStarRISCoverage 2 (2 / 5) (3 / 5) G cfg R m 1 1 := by
  change let m := phaseErrorCF witMeasure
    witG2 0 0 = 1 ∧ witG2 1 1 = -1 ∧
      0 < (cascadedCovariance (2 / 5) witG2 (witConfig.pbm .transmit) witR m).trace.re ∧
      0 < (cascadedCovariance (3 / 5) witG2 (witConfig.pbm .reflect) witR m).trace.re ∧
      0 < totalStarRISCoverage 2 (2 / 5) (3 / 5) witG2 witConfig witR m 1 1
  dsimp only
  let m := phaseErrorCF witMeasure
  have htr_t :
      0 < (cascadedCovariance (2 / 5) witG2 (witConfig.pbm .transmit) witR m).trace.re :=
    witRbar2_transmit_trace_pos m
  have htr_r :
      0 < (cascadedCovariance (3 / 5) witG2 (witConfig.pbm .reflect) witR m).trace.re :=
    witRbar2_reflect_trace_pos m
  have hγ_t :
      0 < closedFormSNR (cascadedCovariance (2 / 5) witG2 (witConfig.pbm .transmit) witR m) 1 :=
    closedFormSNR_pos witRbar2_transmit_posSemidef.isHermitian htr_t zero_le_one
  have hγ_r :
      0 < closedFormSNR (cascadedCovariance (3 / 5) witG2 (witConfig.pbm .reflect) witR m) 1 :=
    closedFormSNR_pos witRbar2_reflect_posSemidef.isHermitian htr_r zero_le_one
  have hcov_pos_of_snr {γ : ℝ} (hγ : 0 < γ) : 0 < coverageApprox 2 γ 1 := by
    rw [coverageApprox_eq_one_sub_pow]
    have hη : 0 < alzerEta 2 := alzerEta_pos (by omega)
    have hexp_pos : 0 < Real.exp (-alzerEta 2 * 1 / γ) := Real.exp_pos _
    have hexp_lt : Real.exp (-alzerEta 2 * 1 / γ) < 1 := by
      rw [Real.exp_lt_one_iff]
      exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_neg_of_pos hη) zero_lt_one) hγ
    have hpow : (1 - Real.exp (-alzerEta 2 * 1 / γ)) ^ 2 < 1 := by nlinarith
    linarith
  have htot :
      0 < totalStarRISCoverage 2 (2 / 5) (3 / 5) witG2 witConfig witR m 1 1 := by
    rw [totalStarRISCoverage_def, starRISCoverage_def, starRISCoverage_def]
    exact add_pos (hcov_pos_of_snr hγ_t) (hcov_pos_of_snr hγ_r)
  exact ⟨witG2_00, witG2_11, htr_t, htr_r, htot⟩

/-- **Standing-hypothesis non-vacuity witness for Proposition 1 (`\label{proposition:SNR}`, Eq. (8))
and `starRIS_end_to_end_system_performance`**: on the multi-antenna (`M = 2, N = 2, N_H = 2`)
correlated UPA STAR-RIS (`d_H = d_V = λ/8`, von Mises phase noise `κ = 1`, interior Energy Splitting
amplitudes `β^t = 2/5, β^r = 3/5`, full-rank LoS BS--RIS channel `G`, `σ₀ = 1`), all standing
hypotheses are jointly inhabited for both transmission (`t`) and reflection (`r`) regions. -/
theorem intended_domain_proposition1_standing_witness :
    let φ_init : Fin 2 → ℝ := fun n ↦ if n = 0 then 0 else Real.pi / 2
    let G := losChannelMatrix 2 2 1 1 (1 / 2) (1 / 4) φ_init φ_init (fun _ ↦ 0) (fun _ ↦ 0)
    let R := normUpaCorrelationMatrix 2 2 (1 / 8) (1 / 8) 1
    let ν := vonMisesPhaseErrorMeasure 1
    let cfg := mkStarRISConfig (fun _ ↦ 2 / 5) φ_init 0
      (fun _ ↦ by norm_num) (fun _ ↦ by norm_num)
    let m := phaseErrorCF ν
    let β_reg : UserRegion → ℝ := fun k ↦ match k with | .transmit => 2 / 5 | .reflect => 3 / 5
    G.det ≠ 0 ∧
      ¬ cfg.IsModeSwitching ∧
      (∀ k n, 0 < cfg.amp k n ∧ cfg.amp k n < 1) ∧
      IsSymmetricPhaseErrorLaw ν ∧
      0 < m ∧ m < 1 ∧
      R.PosSemidef ∧ (∀ n, R n n = 1) ∧ R 0 1 ≠ 0 ∧
      (∀ k : UserRegion,
        let R_bar := cascadedCovariance (β_reg k) G (cfg.pbm k) R m
        R_bar.PosSemidef ∧ 0 < R_bar.trace.re ∧ 0 < closedFormSNR R_bar 1) := by
  change let m := phaseErrorCF witMeasure
    let β_reg : UserRegion → ℝ := fun k ↦ match k with | .transmit => 2 / 5 | .reflect => 3 / 5
    witG2.det ≠ 0 ∧
      ¬ witConfig.IsModeSwitching ∧
      (∀ k n, 0 < witConfig.amp k n ∧ witConfig.amp k n < 1) ∧
      IsSymmetricPhaseErrorLaw witMeasure ∧
      0 < m ∧ m < 1 ∧
      witR.PosSemidef ∧ (∀ n, witR n n = 1) ∧ witR 0 1 ≠ 0 ∧
      (∀ k : UserRegion,
        let R_bar := cascadedCovariance (β_reg k) witG2 (witConfig.pbm k) witR m
        R_bar.PosSemidef ∧ 0 < R_bar.trace.re ∧ 0 < closedFormSNR R_bar 1)
  dsimp only
  let m := phaseErrorCF witMeasure
  refine ⟨witG2_det_ne_zero, witConfig_not_isModeSwitching, witConfig_amp_mem_Ioo,
    witMeasure_symm, witCF_pos, witCF_lt_one, witR_posSemidef, witR_diag, witR_01_ne_zero,
    fun k ↦ ?_⟩
  cases k
  · dsimp only
    have htr_t := witRbar2_transmit_trace_pos m
    exact ⟨witRbar2_transmit_posSemidef, htr_t,
      closedFormSNR_pos witRbar2_transmit_posSemidef.isHermitian htr_t zero_le_one⟩
  · dsimp only
    have htr_r := witRbar2_reflect_trace_pos m
    exact ⟨witRbar2_reflect_posSemidef, htr_r,
      closedFormSNR_pos witRbar2_reflect_posSemidef.isHermitian htr_r zero_le_one⟩

private def witCfgConv : StarRISConfig 2 where
  amp k n := match k with
    | .transmit => if n = 0 then 1 else 0
    | .reflect => if n = 0 then 0 else 1
  phase _ _ := 0
  amp_nonneg k n := by cases k <;> split_ifs <;> norm_num
  amp_le_one k n := by cases k <;> split_ifs <;> norm_num
  energy_conservation n := by split_ifs <;> norm_num
  phase_mem_Ico _ _ := ⟨le_rfl, Real.two_pi_pos⟩

private def witCfgMS : StarRISConfig 2 where
  amp k _ := match k with
    | .transmit => 1
    | .reflect => 0
  phase _ _ := 0
  amp_nonneg k _ := by cases k <;> norm_num
  amp_le_one k _ := by cases k <;> norm_num
  energy_conservation _ := by norm_num
  phase_mem_Ico _ _ := ⟨le_rfl, Real.two_pi_pos⟩

private lemma witG1_cascadedCovariance_00 (β_k : ℝ) (β φ : Fin 2 → ℝ) (m : ℝ) :
    (cascadedCovariance β_k witG1 (pbmMatrix β φ) witR m) 0 0 =
      (β_k : ℂ) * ∑ a : Fin 2, ∑ b : Fin 2,
        pbmDiag β φ a * effectiveCorrelation witR m a b * star (pbmDiag β φ b) := by
  rw [cascadedCovariance_def, pbmMatrix_def, Matrix.smul_apply, smul_eq_mul]
  congr 1
  let w := pbmDiag β φ
  have hassoc :
      witG1 * Matrix.diagonal w * effectiveCorrelation witR m *
        (Matrix.diagonal w)ᴴ * witG1ᴴ =
      witG1 * (Matrix.diagonal w * effectiveCorrelation witR m *
        (Matrix.diagonal w)ᴴ) * witG1ᴴ := by
    simp only [Matrix.mul_assoc]
  have hD (a b : Fin 2) :
      (Matrix.diagonal w * effectiveCorrelation witR m * (Matrix.diagonal w)ᴴ) a b =
        w a * effectiveCorrelation witR m a b * star (w b) :=
    diagonal_conj_apply w (effectiveCorrelation witR m) a b
  rw [hassoc, Matrix.mul_apply, Fin.sum_univ_two, Matrix.mul_apply, Matrix.mul_apply,
    Fin.sum_univ_two, Fin.sum_univ_two, hD, hD, hD, hD]
  simp only [Fin.sum_univ_two, Matrix.conjTranspose_apply, witG1_apply, star_one,
    one_mul, mul_one]
  ring

private lemma pbmDiag_mul_conj_self {N : ℕ} {β : Fin N → ℝ} (hβ : ∀ n, 0 ≤ β n)
    (φ : Fin N → ℝ) (a : Fin N) :
    pbmDiag β φ a * star (pbmDiag β φ a) = (β a : ℂ) := by
  have h := congrArg (fun M : Matrix (Fin N) (Fin N) ℂ ↦ M a a)
    (pbmMatrix_mul_conjTranspose hβ φ)
  rw [pbmMatrix_def, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal] at h
  simpa only [Matrix.diagonal_apply_eq, Pi.star_apply] using h

private lemma witG1_cascadedCovariance_conv_00 (β_k : ℝ) {β : Fin 2 → ℝ} (hβ : ∀ n, 0 ≤ β n)
    (hsum : β 0 + β 1 = 1) (hmul : β 0 * β 1 = 0) (φ : Fin 2 → ℝ) (m : ℝ) :
    (cascadedCovariance β_k witG1 (pbmMatrix β φ) witR m) 0 0 = (β_k : ℂ) := by
  rw [witG1_cascadedCovariance_00]
  simp only [Fin.sum_univ_two, witEff_00 m, witEff_11 m]
  have h00 : pbmDiag β φ 0 * 1 * star (pbmDiag β φ 0) = (β 0 : ℂ) := by
    rw [mul_one, pbmDiag_mul_conj_self hβ φ 0]
  have h11 : pbmDiag β φ 1 * 1 * star (pbmDiag β φ 1) = (β 1 : ℂ) := by
    rw [mul_one, pbmDiag_mul_conj_self hβ φ 1]
  have hcross :
      pbmDiag β φ 0 * effectiveCorrelation witR m 0 1 * star (pbmDiag β φ 1) = 0 ∧
        pbmDiag β φ 1 * effectiveCorrelation witR m 1 0 * star (pbmDiag β φ 0) = 0 := by
    rcases mul_eq_zero.mp hmul with h0 | h1
    · have hw0 : pbmDiag β φ 0 = 0 := by
        rw [pbmDiag_apply, h0, Real.sqrt_zero, Complex.ofReal_zero, zero_mul]
      simp only [hw0, zero_mul, mul_zero, star_zero, and_self]
    · have hw1 : pbmDiag β φ 1 = 0 := by
        rw [pbmDiag_apply, h1, Real.sqrt_zero, Complex.ofReal_zero, zero_mul]
      simp only [hw1, zero_mul, mul_zero, star_zero, and_self]
  rw [h00, h11, hcross.1, hcross.2]
  have hone : (β 0 : ℂ) + (β 1 : ℂ) = 1 := by
    rw [← Complex.ofReal_add, hsum, Complex.ofReal_one]
  calc
    (β_k : ℂ) * ((β 0 : ℂ) + 0 + (0 + (β 1 : ℂ)))
      = (β_k : ℂ) * ((β 0 : ℂ) + (β 1 : ℂ)) := by ring
    _ = (β_k : ℂ) * 1 := by rw [hone]
    _ = (β_k : ℂ) := mul_one _

private lemma closedFormSNR_fin_one (A : Matrix (Fin 1) (Fin 1) ℂ) (t : ℝ)
    (hA : A 0 0 = (t : ℂ)) :
    closedFormSNR A 1 = t ^ 2 / (t ^ 2 + t) := by
  rw [closedFormSNR_def]
  have htr : A.trace.re = t := by
    simp [Matrix.trace, Matrix.diag, hA]
  have htr2 : (A ^ 2).trace.re = t ^ 2 := by
    simp [sq, Matrix.trace, Matrix.diag, Matrix.mul_apply, hA]
  rw [htr, htr2, one_mul]

private lemma isConventionalRIS_fin_two_amp {c : StarRISConfig 2} {S : Finset (Fin 2)}
    (hc : c.IsConventionalRIS S) (k : UserRegion) :
    c.amp k 0 + c.amp k 1 = 1 ∧ c.amp k 0 * c.amp k 1 = 0 := by
  have hcard : S.card = 1 := by linarith [hc.1]
  have hdisj : (0 ∈ S ∧ 1 ∉ S) ∨ (0 ∉ S ∧ 1 ∈ S) := by
    by_cases h0 : (0 : Fin 2) ∈ S
    · left
      refine ⟨h0, fun h1 ↦ ?_⟩
      have hsub : ({0, 1} : Finset (Fin 2)) ⊆ S := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      have hle := Finset.card_le_card hsub
      have h2 : ({0, 1} : Finset (Fin 2)).card = 2 := by decide
      omega
    · right
      refine ⟨h0, ?_⟩
      by_contra h1
      have hempty : S = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro x
        fin_cases x <;> assumption
      rw [hempty, Finset.card_empty] at hcard
      omega
  obtain ⟨ht0, hr0⟩ := hc.2 0
  obtain ⟨ht1, hr1⟩ := hc.2 1
  rcases hdisj with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> cases k
  · simp [ht0, ht1, h0, h1]
  · simp [hr0, hr1, h0, h1]
  · simp [ht0, ht1, h0, h1]
  · simp [hr0, hr1, h0, h1]

private lemma regularizedTotalCoverage_of_isConventionalRIS {S : Finset (Fin 2)}
    {c : StarRISConfig 2} (hc : c.IsConventionalRIS S) (m : ℝ) :
    regularizedTotalCoverage 2 1 (1 / 10) witG1 c witR m 1 10 =
      coverageApprox 2 (1 / 2) 10 + coverageApprox 2 (1 / 11) 10 := by
  rw [regularizedTotalCoverage_def, StarRISConfig.pbm_def, StarRISConfig.pbm_def]
  have ht := isConventionalRIS_fin_two_amp hc .transmit
  have hr := isConventionalRIS_fin_two_amp hc .reflect
  have hcov_t :
      (cascadedCovariance 1 witG1 (pbmMatrix (c.amp .transmit) (c.phase .transmit)) witR m) 0 0 =
        ((1 : ℝ) : ℂ) :=
    witG1_cascadedCovariance_conv_00 1 (c.amp_nonneg .transmit) ht.1 ht.2
      (c.phase .transmit) m
  have hcov_r :
      (cascadedCovariance (1 / 10) witG1
        (pbmMatrix (c.amp .reflect) (c.phase .reflect)) witR m) 0 0 = ((1 / 10 : ℝ) : ℂ) :=
    witG1_cascadedCovariance_conv_00 (1 / 10) (c.amp_nonneg .reflect) hr.1 hr.2
      (c.phase .reflect) m
  have hsnr_t :
      closedFormSNR
        (cascadedCovariance 1 witG1 (pbmMatrix (c.amp .transmit) (c.phase .transmit)) witR m) 1 =
        1 / 2 := by
    rw [closedFormSNR_fin_one _ 1 hcov_t]
    norm_num
  have hsnr_r :
      closedFormSNR
        (cascadedCovariance (1 / 10) witG1
          (pbmMatrix (c.amp .reflect) (c.phase .reflect)) witR m) 1 = 1 / 11 := by
    rw [closedFormSNR_fin_one _ (1 / 10) hcov_r]
    norm_num
  rw [regularizedStarRISCoverage_eq_of_snr_pos 2 1 witG1 _ witR m 1 10
      (hsnr_t ▸ (by norm_num)),
    regularizedStarRISCoverage_eq_of_snr_pos 2 (1 / 10) witG1 _ witR m 1 10
      (hsnr_r ▸ (by norm_num)),
    starRISCoverage_def, starRISCoverage_def, hsnr_t, hsnr_r]

private lemma witCfgMS_transmit_snr_gt :
    2 / 3 <
      closedFormSNR
        (cascadedCovariance 1 witG1 (witCfgMS.pbm .transmit) witR (phaseErrorCF witMeasure)) 1 := by
  let m := phaseErrorCF witMeasure
  have hpbm : witCfgMS.pbm .transmit = pbmMatrix (fun _ ↦ 1) (fun _ ↦ 0) := rfl
  have hw (a : Fin 2) : pbmDiag (fun _ ↦ 1) (fun _ ↦ 0) a = 1 := by
    simp [pbmDiag_apply]
  have hcov :
      (cascadedCovariance 1 witG1 (witCfgMS.pbm .transmit) witR m) 0 0 =
        ((2 + 2 * m ^ 2 * Real.sinc (Real.pi / 4) : ℝ) : ℂ) := by
    rw [hpbm, witG1_cascadedCovariance_00]
    simp only [Fin.sum_univ_two, hw, one_mul, star_one, mul_one,
      witEff_00 m, witEff_01 m, witEff_10 m, witEff_11 m]
    push_cast
    ring
  rw [closedFormSNR_fin_one _ (2 + 2 * m ^ 2 * Real.sinc (Real.pi / 4)) hcov]
  have hm_pos : 0 < m := witCF_pos
  have hsinc_pos : 0 < Real.sinc (Real.pi / 4) := witSinc_pos
  have ht_gt : 2 < 2 + 2 * m ^ 2 * Real.sinc (Real.pi / 4) := by
    nlinarith [sq_pos_of_pos hm_pos]
  rw [lt_div_iff₀ (by nlinarith)]
  nlinarith

private lemma witCfgMS_reflect_regularizedCoverage_eq_zero (m : ℝ) :
    regularizedStarRISCoverage 2 (1 / 10) witG1 (witCfgMS.pbm .reflect) witR m 1 10 = 0 := by
  rw [regularizedStarRISCoverage_def]
  have hpbm : witCfgMS.pbm .reflect = 0 := by
    ext i j
    rw [StarRISConfig.pbm_def, pbmMatrix_apply]
    have hamp : witCfgMS.amp .reflect i = 0 := rfl
    split_ifs <;> simp [pbmDiag_apply, hamp]
  have hcov : cascadedCovariance (1 / 10) witG1 (witCfgMS.pbm .reflect) witR m = 0 := by
    simp only [cascadedCovariance_def, hpbm, Matrix.mul_zero, Matrix.zero_mul, smul_zero]
  have hsnr :
      closedFormSNR (cascadedCovariance (1 / 10) witG1 (witCfgMS.pbm .reflect) witR m) 1 ≤ 0 := by
    rw [hcov, closedFormSNR_def]
    simp
  rw [regularizedCoverage_eq_of_nonpos 2 hsnr 10, ite_eq_right_iff.mpr (by norm_num)]

private lemma coverageApprox_two_conv_lt_ms {γ : ℝ} (hγ : 2 / 3 < γ) :
    coverageApprox 2 (1 / 2) 10 + coverageApprox 2 (1 / 11) 10 < coverageApprox 2 γ 10 := by
  let η := alzerEta 2
  have hη_pos : 0 < η := alzerEta_pos (by omega)
  have hη_sq : η ^ 2 = 2 := by
    have hdiv := alzerEta_div_pow (by omega : 1 ≤ 2)
    change (η / 2) ^ 2 = ((2 : ℕ).factorial : ℝ)⁻¹ at hdiv
    norm_num at hdiv
    linarith
  have hη_gt_one : 1 < η := by nlinarith
  have hup1 : coverageApprox 2 (1 / 2) 10 ≤ 2 * Real.exp (-20 * η) := by
    rw [coverageApprox_eq_one_sub_pow]
    have harg : -alzerEta 2 * 10 / (1 / 2) = -20 * η := by
      change -η * 10 / (1 / 2) = -20 * η
      ring
    rw [harg]
    nlinarith [sq_nonneg (Real.exp (-20 * η))]
  have hup2 : coverageApprox 2 (1 / 11) 10 ≤ 2 * Real.exp (-110 * η) := by
    rw [coverageApprox_eq_one_sub_pow]
    have harg : -alzerEta 2 * 10 / (1 / 11) = -110 * η := by
      change -η * 10 / (1 / 11) = -110 * η
      ring
    rw [harg]
    nlinarith [sq_nonneg (Real.exp (-110 * η))]
  have hexp_le : Real.exp (-110 * η) ≤ Real.exp (-20 * η) :=
    Real.exp_le_exp.mpr (by linarith)
  have hmono : coverageApprox 2 (2 / 3) 10 < coverageApprox 2 γ 10 :=
    coverageApprox_strictMono_snr (by omega) (by norm_num) (by norm_num) hγ
  have hlo : Real.exp (-15 * η) < coverageApprox 2 (2 / 3) 10 := by
    rw [coverageApprox_eq_one_sub_pow]
    have harg : -alzerEta 2 * 10 / (2 / 3) = -15 * η := by
      change -η * 10 / (2 / 3) = -15 * η
      ring
    rw [harg]
    have hy_pos : 0 < Real.exp (-15 * η) := Real.exp_pos _
    have hy_lt_one : Real.exp (-15 * η) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    nlinarith
  have hgap : 4 * Real.exp (-20 * η) < Real.exp (-15 * η) := by
    have hexp5 : (4 : ℝ) < Real.exp (5 * η) := by
      have h1 := Real.add_one_le_exp (5 * η)
      linarith
    have hpos20 : 0 < Real.exp (-20 * η) := Real.exp_pos _
    have hmul := mul_lt_mul_of_pos_right hexp5 hpos20
    have hadd : Real.exp (5 * η) * Real.exp (-20 * η) = Real.exp (-15 * η) := by
      rw [← Real.exp_add]
      congr 1
      ring
    linarith
  linarith

/-- **Conventional RIS non-vacuity and strict protocol-separation witness**: on the correlated
`M = 1, N = 2, N_H = 2` UPA STAR-RIS system (`d_H = d_V = λ/8`, von Mises phase noise `κ = 1`,
asymmetric path losses `β_t = 1`, `β_r = 1/10`, `L = 2`, `σ₀ = 1`, `T = 10`), the Conventional RIS
partition `S = {0}` (`cfg_conv`) achieves strictly positive coverage while the Mode Switching
configuration `cfg_ms` (`β_n^t = 1, β_n^r = 0`) strictly outperforms every Conventional RIS
configuration `c` (`regularizedTotalCoverage ... c < regularizedTotalCoverage ... cfg_ms`). -/
theorem intended_domain_conventional_ris_and_strict_protocol_witness :
    let G := losChannelMatrix 1 2 1 1 1 (1 / 4) 0 0 0 0
    let R := normUpaCorrelationMatrix 2 2 (1 / 8) (1 / 8) 1
    let ν := vonMisesPhaseErrorMeasure 1
    let m := phaseErrorCF ν
    let S : Finset (Fin 2) := {0}
    let cfg_conv : StarRISConfig 2 :=
      { amp := fun k n ↦ match k with
          | .transmit => if n = 0 then 1 else 0
          | .reflect => if n = 0 then 0 else 1
        phase := fun _ _ ↦ 0
        amp_nonneg := fun k n ↦ by cases k <;> split_ifs <;> norm_num
        amp_le_one := fun k n ↦ by cases k <;> split_ifs <;> norm_num
        energy_conservation := fun n ↦ by split_ifs <;> norm_num
        phase_mem_Ico := fun _ _ ↦ ⟨le_rfl, Real.two_pi_pos⟩ }
    let cfg_ms : StarRISConfig 2 :=
      { amp := fun k _ ↦ match k with
          | .transmit => 1
          | .reflect => 0
        phase := fun _ _ ↦ 0
        amp_nonneg := fun k _ ↦ by cases k <;> norm_num
        amp_le_one := fun k _ ↦ by cases k <;> norm_num
        energy_conservation := fun _ ↦ by norm_num
        phase_mem_Ico := fun _ _ ↦ ⟨le_rfl, Real.two_pi_pos⟩ }
    cfg_conv.IsConventionalRIS S ∧
      cfg_conv.IsModeSwitching ∧
      cfg_ms.IsFeasibleFor .modeSwitching ∧
      0 < regularizedTotalCoverage 2 1 (1 / 10) G cfg_conv R m 1 10 ∧
      ∀ (S' : Finset (Fin 2)) (c : StarRISConfig 2), c.IsConventionalRIS S' →
        regularizedTotalCoverage 2 1 (1 / 10) G c R m 1 10 <
          regularizedTotalCoverage 2 1 (1 / 10) G cfg_ms R m 1 10 := by
  change let m := phaseErrorCF witMeasure
    witCfgConv.IsConventionalRIS ({0} : Finset (Fin 2)) ∧
      witCfgConv.IsModeSwitching ∧
      witCfgMS.IsFeasibleFor .modeSwitching ∧
      0 < regularizedTotalCoverage 2 1 (1 / 10) witG1 witCfgConv witR m 1 10 ∧
      ∀ (S' : Finset (Fin 2)) (c : StarRISConfig 2), c.IsConventionalRIS S' →
        regularizedTotalCoverage 2 1 (1 / 10) witG1 c witR m 1 10 <
          regularizedTotalCoverage 2 1 (1 / 10) witG1 witCfgMS witR m 1 10
  dsimp only
  let m := phaseErrorCF witMeasure
  have hconv : witCfgConv.IsConventionalRIS ({0} : Finset (Fin 2)) := by
    rw [StarRISConfig.isConventionalRIS_def]
    refine ⟨by decide, fun n ↦ ?_⟩
    fin_cases n <;> simp [witCfgConv]
  have hconv_ms : witCfgConv.IsModeSwitching := hconv.isModeSwitching
  have hms_feas : witCfgMS.IsFeasibleFor .modeSwitching := by
    rw [StarRISConfig.isFeasibleFor_modeSwitching, StarRISConfig.isModeSwitching_def]
    intro k n
    cases k <;> simp [witCfgMS]
  have hconv_cov : 0 < regularizedTotalCoverage 2 1 (1 / 10) witG1 witCfgConv witR m 1 10 := by
    rw [regularizedTotalCoverage_of_isConventionalRIS hconv m]
    have h1 := coverageApprox_nonneg 2 (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) ≤ 10)
    have h2 : 0 < coverageApprox 2 (1 / 11) 10 := by
      rw [coverageApprox_eq_one_sub_pow]
      have hη : 0 < alzerEta 2 := alzerEta_pos (by omega)
      have hexp_pos : 0 < Real.exp (-alzerEta 2 * 10 / (1 / 11)) := Real.exp_pos _
      have hexp_lt : Real.exp (-alzerEta 2 * 10 / (1 / 11)) < 1 :=
        Real.exp_lt_one_iff.mpr (by linarith)
      nlinarith
    linarith
  have hsep : ∀ (S' : Finset (Fin 2)) (c : StarRISConfig 2), c.IsConventionalRIS S' →
      regularizedTotalCoverage 2 1 (1 / 10) witG1 c witR m 1 10 <
        regularizedTotalCoverage 2 1 (1 / 10) witG1 witCfgMS witR m 1 10 := by
    intro S' c hc
    rw [regularizedTotalCoverage_of_isConventionalRIS hc m, regularizedTotalCoverage_def]
    have hms_t :
        coverageApprox 2 (1 / 2) 10 + coverageApprox 2 (1 / 11) 10 <
          regularizedStarRISCoverage 2 1 witG1 (witCfgMS.pbm .transmit) witR m 1 10 := by
      rw [regularizedStarRISCoverage_eq_of_snr_pos 2 1 witG1 (witCfgMS.pbm .transmit) witR m 1 10
        (lt_trans (by norm_num : (0 : ℝ) < 2 / 3) witCfgMS_transmit_snr_gt), starRISCoverage_def]
      exact coverageApprox_two_conv_lt_ms witCfgMS_transmit_snr_gt
    have hms_r := witCfgMS_reflect_regularizedCoverage_eq_zero m
    linarith
  exact ⟨hconv, hconv_ms, hms_feas, hconv_cov, hsep⟩

end Papers.arxiv_2205_15710
