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

public import PaperLib.Analysis.Complex.WirtingerGradient
public import Papers.arxiv_2205_15710.Optimization
public import TauCeti.Analysis.Complex.Wirtinger.Basic

import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Star
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Wirtinger Gradients (Lemma 1) and Appendix C Derivatives

This module formalizes the Wirtinger and real-phase gradient formulas of Lemma 1 (Section III.C,
Eqs. (13)–(17)) and Appendix C (Eqs. (24)–(29)) for Anastasios Papazafeiropoulos, Zaid Abdullah,
Pandelis Kourtessis, Steven Kisseleff, and Ioannis Krikidis, *"Coverage Probability of STAR-RIS
assisted Massive MIMO systems with Correlation and Phase Errors"* (`arXiv:2205.15710v1`):

1. **Matrix trace expansions**: `Papers.arxiv_2205_15710.snrSignalTerm`
   (`S_k(w) = tr²(R̄_k(w))`, Eq. (13)) and `Papers.arxiv_2205_15710.snrInterfTerm`
   (`I_k(w) = tr(R̄_k(w)²) + σ₀ tr(R̄_k(w))`, Eq. (14)).
2. **Coverage derivative with respect to SNR**: `Papers.arxiv_2205_15710.derivCoverageWRTSNR`
   (Appendix C, Eq. (25)), closed-form identity
   `Papers.arxiv_2205_15710.derivCoverageWRTSNR_eq_closed_form`, positivity
   `Papers.arxiv_2205_15710.derivCoverageWRTSNR_pos`, and
   `Papers.arxiv_2205_15710.hasDerivAt_coverageApprox` (Appendix C, Eq. (25)).
3. **Exact Wirtinger gradients and real Fréchet derivatives**:
   `Papers.arxiv_2205_15710.wirtingerGradSignal` (Lemma 1, Eq. (15)),
   `Papers.arxiv_2205_15710.wirtingerGradInterf` (Lemma 1, Eq. (16) repaired via Appendix C,
   Eq. (29)), `Papers.arxiv_2205_15710.wirtingerGradSNR` (Appendix C, Eq. (26)),
   `Papers.arxiv_2205_15710.wirtingerGradCoverage` (Lemma 1, Eq. (17) and Appendix C, Eq. (24)),
   `Papers.arxiv_2205_15710.wirtingerGradCoverage_eq_paper_form`,
   `Papers.arxiv_2205_15710.wirtingerRealCLM`,
   `Papers.arxiv_2205_15710.wirtingerRealCLM_injective`,
   `Papers.arxiv_2205_15710.hasFDerivAt_closedFormSNR_pbm`, and
   `Papers.arxiv_2205_15710.hasFDerivAt_coverageApprox_pbm`.
4. **Canonical `TauCeti.conjWirtingerDeriv` and `Complex.conjWirtingerGrad`
   (`PaperLib.Analysis.Complex.WirtingerGradient`) bridges**:
   `Papers.arxiv_2205_15710.conjWirtingerDeriv_ofReal_eq_of_hasFDerivAt`,
   `Papers.arxiv_2205_15710.conjWirtingerDeriv_ofReal_single_eq`,
   `Papers.arxiv_2205_15710.conjWirtingerDeriv_snrSignalTerm`,
   `Papers.arxiv_2205_15710.conjWirtingerDeriv_snrInterfTerm`,
   `Papers.arxiv_2205_15710.conjWirtingerDeriv_closedFormSNR`,
   `Papers.arxiv_2205_15710.conjWirtingerDeriv_coverageApprox`, and the vector-level gradient
   bridges `Papers.arxiv_2205_15710.conjWirtingerGrad_ofReal_eq_of_hasFDerivAt`,
   `Papers.arxiv_2205_15710.conjWirtingerGrad_snrSignalTerm`,
   `Papers.arxiv_2205_15710.conjWirtingerGrad_snrInterfTerm`,
   `Papers.arxiv_2205_15710.conjWirtingerGrad_closedFormSNR`, and
   `Papers.arxiv_2205_15710.conjWirtingerGrad_coverageApprox`.
5. **Real-phase gradient**: `Papers.arxiv_2205_15710.realPhaseGradCoverage`,
   `Papers.arxiv_2205_15710.realLinearCLM`,
   `Papers.arxiv_2205_15710.hasFDerivAt_pbmDiag`, and
   `Papers.arxiv_2205_15710.hasFDerivAt_coverageApprox_phase`.

## Main declarations

* `Papers.arxiv_2205_15710.snrSignalTerm`, `Papers.arxiv_2205_15710.snrInterfTerm`,
  `Papers.arxiv_2205_15710.derivCoverageWRTSNR`
* `Papers.arxiv_2205_15710.wirtingerGradSignal`, `Papers.arxiv_2205_15710.wirtingerGradInterf`,
  `Papers.arxiv_2205_15710.wirtingerGradSNR`,
  `Papers.arxiv_2205_15710.wirtingerGradCoverage`,
  `Papers.arxiv_2205_15710.realPhaseGradCoverage`
* `Papers.arxiv_2205_15710.wirtingerRealCLM`,
  `Papers.arxiv_2205_15710.wirtingerRealCLM_injective`, `Papers.arxiv_2205_15710.realLinearCLM`
* `Papers.arxiv_2205_15710.hasFDerivAt_coverageApprox_pbm`,
  `Papers.arxiv_2205_15710.hasFDerivAt_coverageApprox_phase`
* `Papers.arxiv_2205_15710.conjWirtingerDeriv_ofReal_eq_of_hasFDerivAt`,
  `Papers.arxiv_2205_15710.conjWirtingerDeriv_snrSignalTerm`,
  `Papers.arxiv_2205_15710.conjWirtingerDeriv_snrInterfTerm`,
  `Papers.arxiv_2205_15710.conjWirtingerDeriv_closedFormSNR`,
  `Papers.arxiv_2205_15710.conjWirtingerDeriv_coverageApprox`
* `Papers.arxiv_2205_15710.conjWirtingerGrad_ofReal_eq_of_hasFDerivAt`,
  `Papers.arxiv_2205_15710.conjWirtingerGrad_snrSignalTerm`,
  `Papers.arxiv_2205_15710.conjWirtingerGrad_snrInterfTerm`,
  `Papers.arxiv_2205_15710.conjWirtingerGrad_closedFormSNR`,
  `Papers.arxiv_2205_15710.conjWirtingerGrad_coverageApprox`

## Source correspondence

* Section III.C (Lemma 1, Eqs. (13)–(17)) & Appendix C (Eqs. (24)–(29)):
  `snrSignalTerm`, `snrInterfTerm`, `derivCoverageWRTSNR`, `wirtingerGradSignal`,
  `wirtingerGradInterf`, `wirtingerGradSNR`, `wirtingerGradCoverage`,
  `hasFDerivAt_coverageApprox_pbm`, `conjWirtingerDeriv_snrSignalTerm`,
  `conjWirtingerDeriv_snrInterfTerm`, `conjWirtingerDeriv_closedFormSNR`,
  `conjWirtingerDeriv_coverageApprox`, `conjWirtingerGrad_snrSignalTerm`,
  `conjWirtingerGrad_snrInterfTerm`, `conjWirtingerGrad_closedFormSNR`,
  `conjWirtingerGrad_coverageApprox`, `realPhaseGradCoverage`,
  `hasFDerivAt_coverageApprox_phase`.

## Formalization Notes

* Eq. (16) prints scalar `\tr(...)` instead of vector `\diag(...)` on both terms and omits the
  factor of `2` on the first term (cf. Appendix C, Eq. (29):
  `2 \tr(\bar{R}_k' \bar{R}_k) + \sigma_0 \tr(\bar{R}_k')`); `wirtingerGradInterf` uses the exact
  vector gradient `2 β_k diag(Gᴴ R̄_k G Φ_k R̃_RIS) + σ₀ β_k diag(Gᴴ G Φ_k R̃_RIS)`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped BigOperators ComplexOrder Topology NNReal Matrix

namespace Papers.arxiv_2205_15710

/-! ### Section 1: Matrix Trace Expansions and Hermitian Helpers -/

private lemma effectiveCorrelation_isHermitian {N : ℕ} {R : Matrix (Fin N) (Fin N) ℂ}
    (hR : R.IsHermitian) (m : ℝ) : (effectiveCorrelation R m).IsHermitian := by
  rw [Matrix.IsHermitian, effectiveCorrelation_def, Matrix.conjTranspose_add,
    Matrix.conjTranspose_smul, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, hR.eq]
  simp only [Complex.star_def, Complex.conj_ofReal]

private lemma cascadedCovariance_diagonal_apply {M N : ℕ} (β_k : ℝ)
    (G : Matrix (Fin M) (Fin N) ℂ) (w : Fin N → ℂ) (R : Matrix (Fin N) (Fin N) ℂ)
    (m : ℝ) (i j : Fin M) :
    cascadedCovariance β_k G (Matrix.diagonal w) R m i j =
      (β_k : ℂ) * ∑ a : Fin N, ∑ b : Fin N,
        G i a * w a * effectiveCorrelation R m a b * star (w b) * star (G j b) := by
  rw [cascadedCovariance_def, Matrix.smul_apply, smul_eq_mul]
  congr 1
  have hassoc :
      G * Matrix.diagonal w * effectiveCorrelation R m * (Matrix.diagonal w)ᴴ * Gᴴ =
        ((G * Matrix.diagonal w) * effectiveCorrelation R m) * ((Matrix.diagonal w)ᴴ * Gᴴ) := by
    simp only [Matrix.mul_assoc]
  rw [hassoc, Matrix.mul_apply, Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Matrix.mul_apply, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul,
    Matrix.conjTranspose_apply, Pi.star_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Matrix.mul_diagonal]
  ring

private lemma trace_cascadedCovariance_diagonal {M N : ℕ} (β_k : ℝ)
    (G : Matrix (Fin M) (Fin N) ℂ) (w : Fin N → ℂ) (R : Matrix (Fin N) (Fin N) ℂ) (m : ℝ) :
    (cascadedCovariance β_k G (Matrix.diagonal w) R m).trace =
      ∑ a : Fin N, ∑ b : Fin N,
        (β_k : ℂ) * (Gᴴ * G) b a * effectiveCorrelation R m a b * (w a * star (w b)) := by
  change ∑ i : Fin M, cascadedCovariance β_k G (Matrix.diagonal w) R m i i = _
  have h1 :
      (∑ i : Fin M, cascadedCovariance β_k G (Matrix.diagonal w) R m i i) =
        ∑ i : Fin M, ∑ a : Fin N, ∑ b : Fin N,
          (β_k : ℂ) * (G i a * w a * effectiveCorrelation R m a b * star (w b) * star (G i b)) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [cascadedCovariance_diagonal_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.mul_sum _ _ _
  rw [h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.conjTranspose_apply]
  ring

private def gramEntry {M N : ℕ} (G : Matrix (Fin M) (Fin N) ℂ) (a b : Fin N) : ℂ :=
  (Gᴴ * G) a b

private lemma gramEntry_symm {M N : ℕ} (G : Matrix (Fin M) (Fin N) ℂ) (a b : Fin N) :
    star (gramEntry G b a) = gramEntry G a b := by
  have h := (Matrix.isHermitian_conjTranspose_mul_self G).apply a b
  simpa only [gramEntry, Complex.star_def] using h

private def effEntry {N : ℕ} (R : Matrix (Fin N) (Fin N) ℂ) (m : ℝ) (a b : Fin N) : ℂ :=
  effectiveCorrelation R m a b

private lemma effEntry_symm {N : ℕ} {R : Matrix (Fin N) (Fin N) ℂ}
    (hR : R.IsHermitian) (m : ℝ) (a b : Fin N) :
    star (effEntry R m b a) = effEntry R m a b := by
  have h := (effectiveCorrelation_isHermitian hR m).apply a b
  simpa only [effEntry, Complex.star_def] using h

private lemma block_entry_apply {M N : ℕ} (G : Matrix (Fin M) (Fin N) ℂ)
    (R : Matrix (Fin N) (Fin N) ℂ) (m : ℝ) (w : Fin N → ℂ) (x y : Fin N) :
    ((Gᴴ * G) * Matrix.diagonal w * effectiveCorrelation R m * (Matrix.diagonal w)ᴴ) x y =
      ∑ i : Fin N, gramEntry G x i * w i * effEntry R m i y * star (w y) := by
  rw [Matrix.diagonal_conjTranspose, Matrix.mul_diagonal, Pi.star_apply, Matrix.mul_apply,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.mul_diagonal]
  rfl

private lemma block_half_apply {M N : ℕ} (G : Matrix (Fin M) (Fin N) ℂ)
    (R : Matrix (Fin N) (Fin N) ℂ) (m : ℝ) (w : Fin N → ℂ) (x y : Fin N) :
    ((Gᴴ * G) * Matrix.diagonal w * effectiveCorrelation R m) x y =
      ∑ i : Fin N, gramEntry G x i * w i * effEntry R m i y := by
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.mul_diagonal]
  rfl

private lemma trace_sq_cascadedCovariance_diagonal {M N : ℕ} (β_k : ℝ)
    (G : Matrix (Fin M) (Fin N) ℂ) (w : Fin N → ℂ) (R : Matrix (Fin N) (Fin N) ℂ) (m : ℝ) :
    ((cascadedCovariance β_k G (Matrix.diagonal w) R m) ^ 2).trace =
      ∑ i₁ : Fin N, ∑ j₁ : Fin N, ∑ i₂ : Fin N, ∑ j₂ : Fin N,
        ((β_k ^ 2 : ℝ) : ℂ) * gramEntry G j₂ i₁ * effEntry R m i₁ j₁ *
          gramEntry G j₁ i₂ * effEntry R m i₂ j₂ *
          ((w i₁ * star (w j₁)) * (w i₂ * star (w j₂))) := by
  let D : Matrix (Fin N) (Fin N) ℂ := Matrix.diagonal w
  let Rt : Matrix (Fin N) (Fin N) ℂ := effectiveCorrelation R m
  let K : Matrix (Fin N) (Fin N) ℂ := Gᴴ * G
  let A : Matrix (Fin N) (Fin N) ℂ := K * D * Rt * Dᴴ
  have hsq :
      (cascadedCovariance β_k G D R m) ^ 2 =
        ((β_k ^ 2 : ℝ) : ℂ) • ((G * D * Rt * Dᴴ) * (A * Gᴴ)) := by
    rw [sq, cascadedCovariance_def, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    congr 1
    · push_cast; ring
    · simp only [A, K, Rt, Matrix.mul_assoc]
  have htr_id : ((G * D * Rt * Dᴴ) * (A * Gᴴ)).trace = (A * A).trace := by
    rw [Matrix.trace_mul_comm (G * D * Rt * Dᴴ)]
    congr 1
    simp only [A, K, Matrix.mul_assoc]
  rw [hsq, Matrix.trace_smul, smul_eq_mul, htr_id]
  have htr : ((β_k ^ 2 : ℝ) : ℂ) * (A * A).trace =
      ∑ j₁ : Fin N, ∑ j₂ : Fin N, ∑ i₂ : Fin N, ∑ i₁ : Fin N,
        ((β_k ^ 2 : ℝ) : ℂ) * (gramEntry G j₁ i₂ * w i₂ * effEntry R m i₂ j₂ * star (w j₂)) *
          (gramEntry G j₂ i₁ * w i₁ * effEntry R m i₁ j₁ * star (w j₁)) := by
    change ((β_k ^ 2 : ℝ) : ℂ) * ∑ j₁ : Fin N, (A * A) j₁ j₁ = _
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
    rw [Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j₂ _ ↦ ?_
    change ((β_k ^ 2 : ℝ) : ℂ) *
      (((Gᴴ * G) * Matrix.diagonal w * effectiveCorrelation R m * (Matrix.diagonal w)ᴴ) j₁ j₂ *
        ((Gᴴ * G) * Matrix.diagonal w * effectiveCorrelation R m * (Matrix.diagonal w)ᴴ) j₂ j₁) = _
    rw [block_entry_apply, block_entry_apply, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i₂ _ ↦ ?_
    rw [← mul_assoc, Finset.mul_sum]
  rw [htr]
  have hsw1 :
      (∑ j₁ : Fin N, ∑ j₂ : Fin N, ∑ i₂ : Fin N, ∑ i₁ : Fin N,
        ((β_k ^ 2 : ℝ) : ℂ) * (gramEntry G j₁ i₂ * w i₂ * effEntry R m i₂ j₂ * star (w j₂)) *
          (gramEntry G j₂ i₁ * w i₁ * effEntry R m i₁ j₁ * star (w j₁))) =
      ∑ j₁ : Fin N, ∑ j₂ : Fin N, ∑ i₁ : Fin N, ∑ i₂ : Fin N,
        ((β_k ^ 2 : ℝ) : ℂ) * (gramEntry G j₁ i₂ * w i₂ * effEntry R m i₂ j₂ * star (w j₂)) *
          (gramEntry G j₂ i₁ * w i₁ * effEntry R m i₁ j₁ * star (w j₁)) :=
    Finset.sum_congr rfl fun j₁ _ ↦ Finset.sum_congr rfl fun j₂ _ ↦ Finset.sum_comm
  have hsw2 :
      (∑ j₁ : Fin N, ∑ j₂ : Fin N, ∑ i₁ : Fin N, ∑ i₂ : Fin N,
        ((β_k ^ 2 : ℝ) : ℂ) * (gramEntry G j₁ i₂ * w i₂ * effEntry R m i₂ j₂ * star (w j₂)) *
          (gramEntry G j₂ i₁ * w i₁ * effEntry R m i₁ j₁ * star (w j₁))) =
      ∑ j₁ : Fin N, ∑ i₁ : Fin N, ∑ j₂ : Fin N, ∑ i₂ : Fin N,
        ((β_k ^ 2 : ℝ) : ℂ) * (gramEntry G j₁ i₂ * w i₂ * effEntry R m i₂ j₂ * star (w j₂)) *
          (gramEntry G j₂ i₁ * w i₁ * effEntry R m i₁ j₁ * star (w j₁)) :=
    Finset.sum_congr rfl fun j₁ _ ↦ Finset.sum_comm
  rw [hsw1, hsw2, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i₁ _ ↦ Finset.sum_congr rfl fun j₁ _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i₂ _ ↦ Finset.sum_congr rfl fun j₂ _ ↦ ?_
  ring

private lemma diag_G_conjTranspose_Rbar_G_diag_Rtilde {M N : ℕ} (β_k : ℝ)
    (G : Matrix (Fin M) (Fin N) ℂ) (w : Fin N → ℂ) (R : Matrix (Fin N) (Fin N) ℂ)
    (m : ℝ) (n : Fin N) :
    ((β_k : ℂ) • (Gᴴ * cascadedCovariance β_k G (Matrix.diagonal w) R m * G *
        Matrix.diagonal w * effectiveCorrelation R m)) n n =
      ∑ i₁ : Fin N, ∑ j₁ : Fin N, ∑ i₂ : Fin N,
        ((β_k ^ 2 : ℝ) : ℂ) * gramEntry G n i₁ * effEntry R m i₁ j₁ *
          gramEntry G j₁ i₂ * effEntry R m i₂ n *
          ((w i₁ * star (w j₁)) * w i₂) := by
  let D : Matrix (Fin N) (Fin N) ℂ := Matrix.diagonal w
  let Rt : Matrix (Fin N) (Fin N) ℂ := effectiveCorrelation R m
  let K : Matrix (Fin N) (Fin N) ℂ := Gᴴ * G
  let A : Matrix (Fin N) (Fin N) ℂ := K * D * Rt * Dᴴ
  have hmat :
      (β_k : ℂ) • (Gᴴ * cascadedCovariance β_k G D R m * G * D * Rt) =
        ((β_k ^ 2 : ℝ) : ℂ) • (A * (K * D * Rt)) := by
    simp only [cascadedCovariance_def, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
    congr 1
    · push_cast; ring
    · simp only [A, K, Rt, Matrix.mul_assoc]
  rw [hmat, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Finset.mul_sum]
  have hterm (j₁ : Fin N) :
      ((β_k ^ 2 : ℝ) : ℂ) * (A n j₁ * (K * D * Rt) j₁ n) =
        ∑ i₁ : Fin N, ∑ i₂ : Fin N,
          ((β_k ^ 2 : ℝ) : ℂ) * gramEntry G n i₁ * effEntry R m i₁ j₁ *
            gramEntry G j₁ i₂ * effEntry R m i₂ n *
            ((w i₁ * star (w j₁)) * w i₂) := by
    change ((β_k ^ 2 : ℝ) : ℂ) *
      (((Gᴴ * G) * Matrix.diagonal w * effectiveCorrelation R m * (Matrix.diagonal w)ᴴ) n j₁ *
        ((Gᴴ * G) * Matrix.diagonal w * effectiveCorrelation R m) j₁ n) = _
    rw [block_entry_apply, block_half_apply, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
    rw [← mul_assoc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i₂ _ ↦ ?_
    ring
  simp_rw [hterm]
  rw [Finset.sum_comm]

/-! ### Section 2: Lemma 1 and Appendix C — Wirtinger and Real-Phase Gradients -/

/-- SNR numerator `S_k(w) = tr²(R̄_k(w))` from Lemma 1 (Section III.C, Eq. (13)). -/
def snrSignalTerm {M N : ℕ} (β_k : ℝ) (G : Matrix (Fin M) (Fin N) ℂ)
    (w : Fin N → ℂ) (R : Matrix (Fin N) (Fin N) ℂ) (m : ℝ) : ℝ :=
  (cascadedCovariance β_k G (Matrix.diagonal w) R m).trace.re ^ 2

lemma snrSignalTerm_def {M N : ℕ} (β_k : ℝ) (G : Matrix (Fin M) (Fin N) ℂ)
    (w : Fin N → ℂ) (R : Matrix (Fin N) (Fin N) ℂ) (m : ℝ) :
    snrSignalTerm β_k G w R m =
      (cascadedCovariance β_k G (Matrix.diagonal w) R m).trace.re ^ 2 := rfl

/-- SNR denominator `I_k(w) = tr(R̄_k(w)²) + σ₀ tr(R̄_k(w))` from Lemma 1
(Section III.C, Eq. (14)). -/
def snrInterfTerm {M N : ℕ} (β_k : ℝ) (G : Matrix (Fin M) (Fin N) ℂ)
    (w : Fin N → ℂ) (R : Matrix (Fin N) (Fin N) ℂ) (m σ₀ : ℝ) : ℝ :=
  ((cascadedCovariance β_k G (Matrix.diagonal w) R m) ^ 2).trace.re +
    σ₀ * (cascadedCovariance β_k G (Matrix.diagonal w) R m).trace.re

lemma snrInterfTerm_def {M N : ℕ} (β_k : ℝ) (G : Matrix (Fin M) (Fin N) ℂ)
    (w : Fin N → ℂ) (R : Matrix (Fin N) (Fin N) ℂ) (m σ₀ : ℝ) :
    snrInterfTerm β_k G w R m σ₀ =
      ((cascadedCovariance β_k G (Matrix.diagonal w) R m) ^ 2).trace.re +
        σ₀ * (cascadedCovariance β_k G (Matrix.diagonal w) R m).trace.re := rfl

lemma closedFormSNR_diagonal_eq_div {M N : ℕ} (β_k : ℝ) (G : Matrix (Fin M) (Fin N) ℂ)
    (w : Fin N → ℂ) (R : Matrix (Fin N) (Fin N) ℂ) (m σ₀ : ℝ) :
    closedFormSNR (cascadedCovariance β_k G (Matrix.diagonal w) R m) σ₀ =
      snrSignalTerm β_k G w R m / snrInterfTerm β_k G w R m σ₀ := by
  rw [closedFormSNR_def, snrSignalTerm_def, snrInterfTerm_def]

/-- Scalar derivative `∂P_c^k / ∂γ_k` from Appendix C, Eq. (25) (used in Lemma 1, Eq. (17)). -/
def derivCoverageWRTSNR (L : ℕ) (γ T : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 L,
    (Nat.choose L n : ℝ) * ((-1 : ℝ) ^ (n + 1) * (n : ℝ) * alzerEta L * T / γ ^ 2) *
      Real.exp (-(n : ℝ) * alzerEta L * T / γ)

lemma derivCoverageWRTSNR_def (L : ℕ) (γ T : ℝ) :
    derivCoverageWRTSNR L γ T =
      ∑ n ∈ Finset.Icc 1 L,
        (Nat.choose L n : ℝ) * ((-1 : ℝ) ^ (n + 1) * (n : ℝ) * alzerEta L * T / γ ^ 2) *
          Real.exp (-(n : ℝ) * alzerEta L * T / γ) := rfl

/-- Closed-form identity
`derivCoverageWRTSNR L γ T = (L η T / γ²) e^{-η T / γ} (1 - e^{-η T / γ})^{L - 1}` for `L ≥ 1`. -/
theorem derivCoverageWRTSNR_eq_closed_form {L : ℕ} (hL : 1 ≤ L) (γ T : ℝ) :
    derivCoverageWRTSNR L γ T =
      ((L : ℝ) * alzerEta L * T / γ ^ 2) *
        Real.exp (-alzerEta L * T / γ) *
        (1 - Real.exp (-alzerEta L * T / γ)) ^ (L - 1) := by
  let x : ℝ := Real.exp (-alzerEta L * T / γ)
  have h1 : derivCoverageWRTSNR L γ T =
      (alzerEta L * T / γ ^ 2) *
        ∑ n ∈ Finset.Icc 1 L, (Nat.choose L n : ℝ) * (n : ℝ) * ((-1 : ℝ) ^ (n + 1) * x ^ n) := by
    rw [derivCoverageWRTSNR_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have hexp : Real.exp (-(n : ℝ) * alzerEta L * T / γ) = x ^ n := by
      dsimp [x]
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    rw [hexp]
    ring
  have h2 :
      (∑ n ∈ Finset.Icc 1 L, (Nat.choose L n : ℝ) * (n : ℝ) * ((-1 : ℝ) ^ (n + 1) * x ^ n)) =
        (L : ℝ) * x * (1 - x) ^ (L - 1) := by
    obtain ⟨K, rfl⟩ : ∃ K, L = K + 1 := ⟨L - 1, (Nat.sub_add_cancel hL).symm⟩
    simp only [Nat.add_sub_cancel]
    have hIcc : Finset.Icc 1 (K + 1) = (Finset.range (K + 1)).image (· + 1) := by
      ext m
      simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
      constructor
      · rintro ⟨hm1, hm2⟩
        exact ⟨m - 1, by omega, by omega⟩
      · rintro ⟨k, hk, rfl⟩
        exact ⟨by omega, by omega⟩
    rw [hIcc, Finset.sum_image (by intro a _ b _ h; exact Nat.add_right_cancel h)]
    have hbin : (-x + 1) ^ K =
        ∑ k ∈ Finset.range (K + 1), (-x) ^ k * (1 : ℝ) ^ (K - k) * (Nat.choose K k : ℝ) :=
      add_pow (-x) 1 K
    have hsub : (1 : ℝ) - x = -x + 1 := by ring
    rw [hsub, hbin, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hchoose : (Nat.choose (K + 1) (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) =
        ((K + 1 : ℕ) : ℝ) * (Nat.choose K k : ℝ) := by
      exact_mod_cast (Nat.add_one_mul_choose_eq K k).symm
    have hsign : (-1 : ℝ) ^ (k + 1 + 1) * x ^ (k + 1) = x * (-x) ^ k := by
      rw [pow_succ, pow_succ, neg_pow]
      ring
    calc
      (Nat.choose (K + 1) (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) *
          ((-1 : ℝ) ^ (k + 1 + 1) * x ^ (k + 1))
        = (((K + 1 : ℕ) : ℝ) * (Nat.choose K k : ℝ)) * (x * (-x) ^ k) := by
          rw [hchoose, hsign]
      _ = ((K + 1 : ℕ) : ℝ) * x * ((-x) ^ k * (1 : ℝ) ^ (K - k) * (Nat.choose K k : ℝ)) := by
          rw [one_pow]
          ring
  rw [h1, h2]
  dsimp [x]
  ring

theorem derivCoverageWRTSNR_pos {L : ℕ} (hL : 1 ≤ L) {γ T : ℝ} (hγ : 0 < γ) (hT : 0 < T) :
    0 < derivCoverageWRTSNR L γ T := by
  rw [derivCoverageWRTSNR_eq_closed_form hL]
  have hη : 0 < alzerEta L := alzerEta_pos hL
  have h1 : 0 < (L : ℝ) * alzerEta L * T / γ ^ 2 :=
    div_pos (mul_pos (mul_pos (Nat.cast_pos.mpr (by omega)) hη) hT) (sq_pos_of_pos hγ)
  have h2 : 0 < Real.exp (-alzerEta L * T / γ) := Real.exp_pos _
  have h3 : 0 < 1 - Real.exp (-alzerEta L * T / γ) := by
    have hexp_lt : Real.exp (-alzerEta L * T / γ) < 1 := by
      rw [Real.exp_lt_one_iff]
      exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hη) hT) hγ
    linarith
  exact mul_pos (mul_pos h1 h2) (pow_pos h3 (L - 1))

/-- Exact derivative of `γ ↦ coverageApprox L γ T` at any `γ ≠ 0` (Appendix C, Eq. (25)). -/
theorem hasDerivAt_coverageApprox {L : ℕ} (hL : 1 ≤ L) {γ : ℝ} (hγ : γ ≠ 0) (T : ℝ) :
    HasDerivAt (fun x : ℝ ↦ coverageApprox L x T) (derivCoverageWRTSNR L γ T) γ := by
  have heq : (fun x : ℝ ↦ coverageApprox L x T) =
      fun x : ℝ ↦ 1 - (1 - Real.exp (-alzerEta L * T / x)) ^ L := by
    funext x
    exact coverageApprox_eq_one_sub_pow L x T
  rw [heq, derivCoverageWRTSNR_eq_closed_form hL]
  have hdiv : HasDerivAt (fun x : ℝ ↦ (-alzerEta L * T) / x)
      (-((-alzerEta L * T) / γ ^ 2)) γ := by
    simpa [div_eq_mul_inv] using (hasDerivAt_inv hγ).const_mul (-alzerEta L * T)
  have hexp : HasDerivAt (fun x : ℝ ↦ Real.exp (-alzerEta L * T / x))
      (Real.exp (-alzerEta L * T / γ) * (-((-alzerEta L * T) / γ ^ 2))) γ :=
    Real.hasDerivAt_exp _ |>.comp γ hdiv
  have hsub : HasDerivAt (fun x : ℝ ↦ 1 - Real.exp (-alzerEta L * T / x))
      (-(Real.exp (-alzerEta L * T / γ) * (-((-alzerEta L * T) / γ ^ 2)))) γ :=
    hexp.const_sub 1
  have hpow : HasDerivAt (fun x : ℝ ↦ (1 - Real.exp (-alzerEta L * T / x)) ^ L)
      ((L : ℝ) * (1 - Real.exp (-alzerEta L * T / γ)) ^ (L - 1) *
        (-(Real.exp (-alzerEta L * T / γ) * (-((-alzerEta L * T) / γ ^ 2))))) γ :=
    hsub.fun_pow L
  convert hpow.const_sub 1 using 1
  ring

/-- Wirtinger gradient `∂S_k / ∂w* = 2 β_k tr(R̄_k) diag(Gᴴ G Φ_k R̃_RIS)` (Lemma 1, Eq. (15)). -/
def wirtingerGradSignal {M N : ℕ} (β_k : ℝ) (G : Matrix (Fin M) (Fin N) ℂ)
    (w : Fin N → ℂ) (R : Matrix (Fin N) (Fin N) ℂ) (m : ℝ) : Fin N → ℂ :=
  fun n ↦
    2 * (β_k : ℂ) * ((cascadedCovariance β_k G (Matrix.diagonal w) R m).trace.re : ℂ) *
      (Gᴴ * G * Matrix.diagonal w * effectiveCorrelation R m) n n

lemma wirtingerGradSignal_def {M N : ℕ} (β_k : ℝ) (G : Matrix (Fin M) (Fin N) ℂ)
    (w : Fin N → ℂ) (R : Matrix (Fin N) (Fin N) ℂ) (m : ℝ) :
    wirtingerGradSignal β_k G w R m = fun n ↦
      2 * (β_k : ℂ) * ((cascadedCovariance β_k G (Matrix.diagonal w) R m).trace.re : ℂ) *
        (Gᴴ * G * Matrix.diagonal w * effectiveCorrelation R m) n n := rfl

/-- Exact Wirtinger gradient
`∂I_k / ∂w* = 2 β_k diag(Gᴴ R̄_k G Φ_k R̃_RIS) + σ₀ β_k diag(Gᴴ G Φ_k R̃_RIS)`
(Lemma 1, Eq. (16) repaired via Appendix C, Eq. (29)). -/
def wirtingerGradInterf {M N : ℕ} (β_k : ℝ) (G : Matrix (Fin M) (Fin N) ℂ)
    (w : Fin N → ℂ) (R : Matrix (Fin N) (Fin N) ℂ) (m σ₀ : ℝ) : Fin N → ℂ :=
  fun n ↦
    2 * (β_k : ℂ) *
        (Gᴴ * cascadedCovariance β_k G (Matrix.diagonal w) R m * G *
          Matrix.diagonal w * effectiveCorrelation R m) n n +
      (σ₀ : ℂ) * (β_k : ℂ) *
        (Gᴴ * G * Matrix.diagonal w * effectiveCorrelation R m) n n

lemma wirtingerGradInterf_def {M N : ℕ} (β_k : ℝ) (G : Matrix (Fin M) (Fin N) ℂ)
    (w : Fin N → ℂ) (R : Matrix (Fin N) (Fin N) ℂ) (m σ₀ : ℝ) :
    wirtingerGradInterf β_k G w R m σ₀ = fun n ↦
      2 * (β_k : ℂ) *
          (Gᴴ * cascadedCovariance β_k G (Matrix.diagonal w) R m * G *
            Matrix.diagonal w * effectiveCorrelation R m) n n +
        (σ₀ : ℂ) * (β_k : ℂ) *
          (Gᴴ * G * Matrix.diagonal w * effectiveCorrelation R m) n n := rfl

/-- Wirtinger gradient of the closed-form SNR `∂γ_k / ∂w* = (I_k ∂S_k/∂w* - S_k ∂I_k/∂w*) / I_k²`
(Appendix C, Eq. (26)). -/
def wirtingerGradSNR {M N : ℕ} (β_k : ℝ) (G : Matrix (Fin M) (Fin N) ℂ)
    (w : Fin N → ℂ) (R : Matrix (Fin N) (Fin N) ℂ) (m σ₀ : ℝ) : Fin N → ℂ :=
  let S_k := snrSignalTerm β_k G w R m
  let I_k := snrInterfTerm β_k G w R m σ₀
  fun n ↦
    ((I_k : ℂ) * wirtingerGradSignal β_k G w R m n -
      (S_k : ℂ) * wirtingerGradInterf β_k G w R m σ₀ n) / ((I_k ^ 2 : ℝ) : ℂ)

lemma wirtingerGradSNR_def {M N : ℕ} (β_k : ℝ) (G : Matrix (Fin M) (Fin N) ℂ)
    (w : Fin N → ℂ) (R : Matrix (Fin N) (Fin N) ℂ) (m σ₀ : ℝ) :
    wirtingerGradSNR β_k G w R m σ₀ =
      let S_k := snrSignalTerm β_k G w R m
      let I_k := snrInterfTerm β_k G w R m σ₀
      fun n ↦
        ((I_k : ℂ) * wirtingerGradSignal β_k G w R m n -
          (S_k : ℂ) * wirtingerGradInterf β_k G w R m σ₀ n) / ((I_k ^ 2 : ℝ) : ℂ) := rfl

/-- Wirtinger gradient of the coverage probability `∂P_c^k / ∂w* = (∂P_c^k / ∂γ_k) (∂γ_k / ∂w*)`
(Lemma 1, Eq. (17) and Appendix C, Eq. (24)). -/
def wirtingerGradCoverage {M N : ℕ} (L : ℕ) (β_k : ℝ) (G : Matrix (Fin M) (Fin N) ℂ)
    (w : Fin N → ℂ) (R : Matrix (Fin N) (Fin N) ℂ) (m σ₀ T : ℝ) : Fin N → ℂ :=
  let γ_k := closedFormSNR (cascadedCovariance β_k G (Matrix.diagonal w) R m) σ₀
  fun n ↦ (derivCoverageWRTSNR L γ_k T : ℂ) * wirtingerGradSNR β_k G w R m σ₀ n

lemma wirtingerGradCoverage_def {M N : ℕ} (L : ℕ) (β_k : ℝ) (G : Matrix (Fin M) (Fin N) ℂ)
    (w : Fin N → ℂ) (R : Matrix (Fin N) (Fin N) ℂ) (m σ₀ T : ℝ) :
    wirtingerGradCoverage L β_k G w R m σ₀ T =
      let γ_k := closedFormSNR (cascadedCovariance β_k G (Matrix.diagonal w) R m) σ₀
      fun n ↦ (derivCoverageWRTSNR L γ_k T : ℂ) * wirtingerGradSNR β_k G w R m σ₀ n := rfl

/-- **Lemma 1 (Eq. (17)) and Appendix C (Eq. (24))**: Explicit factored form of
`wirtingerGradCoverage` matching Eq. (17) with the repaired vector gradient
`wirtingerGradInterf`. -/
theorem wirtingerGradCoverage_eq_paper_form {M N : ℕ} (L : ℕ) (β_k : ℝ)
    (G : Matrix (Fin M) (Fin N) ℂ) (w : Fin N → ℂ) (R : Matrix (Fin N) (Fin N) ℂ)
    (m σ₀ T : ℝ) (n : Fin N) :
    wirtingerGradCoverage L β_k G w R m σ₀ T n =
      (let S_k := snrSignalTerm β_k G w R m
       let I_k := snrInterfTerm β_k G w R m σ₀
       let γ_k := closedFormSNR (cascadedCovariance β_k G (Matrix.diagonal w) R m) σ₀
       ((wirtingerGradSignal β_k G w R m n * (I_k : ℂ) -
           (S_k : ℂ) * wirtingerGradInterf β_k G w R m σ₀ n) /
         ((γ_k ^ 2 * I_k ^ 2 : ℝ) : ℂ)) *
         ∑ k ∈ Finset.Icc 1 L,
           ((Nat.choose L k : ℝ) * ((-1 : ℝ) ^ (k + 1) * (k : ℝ) * alzerEta L * T) *
             Real.exp (-(k : ℝ) * alzerEta L * T / γ_k) : ℂ)) := by
  rw [wirtingerGradCoverage_def, wirtingerGradSNR_def]
  dsimp only
  rw [derivCoverageWRTSNR_def]
  push_cast
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- Real-linear functional `h ↦ 2 Re(∑_n star (h n) * g n)` associated with a Wirtinger gradient
`g : Fin N → ℂ`. -/
def wirtingerRealCLM {N : ℕ} (g : Fin N → ℂ) : (Fin N → ℂ) →L[ℝ] ℝ :=
  ∑ n : Fin N,
    (2 : ℝ) •
      (((g n).re • Complex.reCLM + (g n).im • Complex.imCLM).comp
        (ContinuousLinearMap.proj (R := ℝ) (ι := Fin N) (φ := fun _ ↦ ℂ) n))

@[simp]
lemma wirtingerRealCLM_apply {N : ℕ} (g h : Fin N → ℂ) :
    wirtingerRealCLM g h = 2 * ∑ n : Fin N, (star (h n) * g n).re := by
  rw [wirtingerRealCLM, FunLike.coe_sum, Finset.sum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.comp_apply,
    add_apply, Complex.reCLM_apply, Complex.imCLM_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul, Complex.mul_re, Complex.star_def,
    Complex.conj_re, Complex.conj_im]
  ring

/-- Two Wirtinger gradient vectors `g₁, g₂ : Fin N → ℂ` induce the same real-linear functional
`wirtingerRealCLM` if and only if `g₁ = g₂`. -/
theorem wirtingerRealCLM_injective {N : ℕ} {g₁ g₂ : Fin N → ℂ}
    (h : ∀ v : Fin N → ℂ, wirtingerRealCLM g₁ v = wirtingerRealCLM g₂ v) :
    g₁ = g₂ := by
  classical
  funext n
  apply Complex.ext
  · have hre := h (Pi.single (M := fun _ : Fin N ↦ ℂ) n (1 : ℂ))
    simp only [wirtingerRealCLM_apply] at hre
    have hsum (g : Fin N → ℂ) :
        (∑ m : Fin N, (star (Pi.single (M := fun _ : Fin N ↦ ℂ) n (1 : ℂ) m) * g m).re) =
          (g n).re := by
      rw [Finset.sum_eq_single n]
      · simp
      · intro m _ hm
        simp [Pi.single_eq_of_ne hm]
      · intro hn
        exact False.elim (hn (Finset.mem_univ n))
    rw [hsum g₁, hsum g₂] at hre
    linarith
  · have him := h (Pi.single (M := fun _ : Fin N ↦ ℂ) n Complex.I)
    simp only [wirtingerRealCLM_apply] at him
    have hsum (g : Fin N → ℂ) :
        (∑ m : Fin N, (star (Pi.single (M := fun _ : Fin N ↦ ℂ) n Complex.I m) * g m).re) =
          (g n).im := by
      rw [Finset.sum_eq_single n]
      · simp
      · intro m _ hm
        simp [Pi.single_eq_of_ne hm]
      · intro hn
        exact False.elim (hn (Finset.mem_univ n))
    rw [hsum g₁, hsum g₂] at him
    linarith

private lemma wirtingerRealCLM_smul {N : ℕ} (c : ℝ) (g : Fin N → ℂ) :
    c • wirtingerRealCLM g = wirtingerRealCLM (fun n ↦ (c : ℂ) * g n) := by
  ext h
  simp only [FunLike.coe_smul, Pi.smul_apply, wirtingerRealCLM_apply, smul_eq_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have hre : (star (h n) * ((c : ℂ) * g n)).re = c * (star (h n) * g n).re := by
    have hmul : star (h n) * ((c : ℂ) * g n) = (c : ℂ) * (star (h n) * g n) := by ring
    rw [hmul, Complex.re_ofReal_mul]
  rw [hre]
  ring

private lemma hasFDerivAt_proj_real {N : ℕ} (a : Fin N) (w : Fin N → ℂ) :
    HasFDerivAt (fun x : Fin N → ℂ ↦ x a)
      (ContinuousLinearMap.proj (R := ℝ) (ι := Fin N) (φ := fun _ ↦ ℂ) a) w :=
  ContinuousLinearMap.hasFDerivAt
    (ContinuousLinearMap.proj (R := ℝ) (ι := Fin N) (φ := fun _ ↦ ℂ) a)

private lemma hasFDerivAt_star_proj_real {N : ℕ} (b : Fin N) (w : Fin N → ℂ) :
    HasFDerivAt (fun x : Fin N → ℂ ↦ star (x b))
      (Complex.conjCLE.toContinuousLinearMap.comp
        (ContinuousLinearMap.proj (R := ℝ) (ι := Fin N) (φ := fun _ ↦ ℂ) b)) w :=
  Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp w (hasFDerivAt_proj_real b w)

private lemma hasFDerivAt_trace_cascadedCovariance_aux {M N : ℕ} (β_k : ℝ)
    (G : Matrix (Fin M) (Fin N) ℂ) {R : Matrix (Fin N) (Fin N) ℂ} (hR : R.IsHermitian)
    (m : ℝ) (w g : Fin N → ℂ)
    (hg : ∀ n, g n = (β_k : ℂ) * (Gᴴ * G * Matrix.diagonal w * effectiveCorrelation R m) n n) :
    HasFDerivAt
      (fun x : Fin N → ℂ ↦ (cascadedCovariance β_k G (Matrix.diagonal x) R m).trace.re)
      (wirtingerRealCLM g) w := by
  let M_mat : Fin N → Fin N → ℂ := fun b a ↦ (β_k : ℂ) * gramEntry G b a * effEntry R m a b
  have hM_herm (a b : Fin N) : star (M_mat b a) = M_mat a b := by
    dsimp only [M_mat]
    rw [star_mul, star_mul, gramEntry_symm G a b, effEntry_symm hR m b a]
    simp only [Complex.star_def, Complex.conj_ofReal]
    ring
  have heq :
      (fun x : Fin N → ℂ ↦ (cascadedCovariance β_k G (Matrix.diagonal x) R m).trace.re) =
        fun x : Fin N → ℂ ↦ ∑ a : Fin N, ∑ b : Fin N, (M_mat b a * (x a * star (x b))).re := by
    funext x
    rw [trace_cascadedCovariance_diagonal]
    simp only [Complex.re_sum, M_mat, gramEntry, effEntry]
  rw [heq]
  have hterm (a b : Fin N) :=
    Complex.reCLM.hasFDerivAt.comp w
      ((hasFDerivAt_const (M_mat b a) w).mul
        ((hasFDerivAt_proj_real a w).mul (hasFDerivAt_star_proj_real b w)))
  have hsum := HasFDerivAt.sum fun a (_ : a ∈ Finset.univ) ↦
    HasFDerivAt.sum fun b (_ : b ∈ Finset.univ) ↦ hterm a b
  have hfn :
      (∑ i : Fin N, ∑ j : Fin N,
        ⇑Complex.reCLM ∘ ((fun _ : Fin N → ℂ ↦ M_mat j i) *
          ((fun x : Fin N → ℂ ↦ x i) * fun x : Fin N → ℂ ↦ star (x j)))) =
      fun x : Fin N → ℂ ↦ ∑ a : Fin N, ∑ b : Fin N, (M_mat b a * (x a * star (x b))).re := by
    ext x
    simp
  rw [hfn] at hsum
  refine hsum.congr_fderiv ?_
  ext h
  rw [wirtingerRealCLM_apply]
  simp only [FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.comp_apply,
    add_apply, FunLike.coe_smul, Pi.smul_apply, zero_apply,
    ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, ContinuousLinearMap.proj_apply,
    Complex.reCLM_apply, smul_eq_mul, mul_zero, add_zero, ← Complex.star_def]
  have hsplit :
      (∑ x : Fin N, ∑ c : Fin N,
        (M_mat c x * (w x * star (h c) + star (w c) * h x)).re) =
      (∑ a : Fin N, ∑ b : Fin N, (M_mat b a * (h a * star (w b))).re) +
        (∑ a : Fin N, ∑ b : Fin N, (M_mat b a * (w a * star (h b))).re) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [mul_add, Complex.add_re, add_comm]
    congr 2
    ring
  have hconj :
      (∑ a : Fin N, ∑ b : Fin N, (M_mat b a * (h a * star (w b))).re) =
        ∑ a : Fin N, ∑ b : Fin N, (M_mat b a * (w a * star (h b))).re := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
    have hre_star (z : ℂ) : z.re = (star z).re := by
      rw [Complex.star_def, Complex.conj_re]
    rw [hre_star]
    congr 1
    simp only [star_mul, star_star, hM_herm a b]
    ring
  have hfactor :
      (∑ a : Fin N, ∑ b : Fin N, (M_mat b a * (w a * star (h b))).re) =
        ∑ n : Fin N, (star (h n) * ∑ a : Fin N, M_mat n a * w a).re := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [← Complex.re_sum]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    ring
  rw [hsplit, hconj, ← two_mul, hfactor]
  congr 1
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  congr 2
  rw [hg n, Matrix.mul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Matrix.mul_diagonal]
  dsimp [M_mat, gramEntry, effEntry]
  ring

/-- Exact real Fréchet derivative of `w ↦ tr(R̄_k(w))` (Appendix C, Eq. (28)). -/
theorem hasFDerivAt_trace_cascadedCovariance {M N : ℕ} (β_k : ℝ)
    (G : Matrix (Fin M) (Fin N) ℂ) {R : Matrix (Fin N) (Fin N) ℂ} (hR : R.IsHermitian)
    (m : ℝ) (w : Fin N → ℂ) :
    HasFDerivAt
      (fun x : Fin N → ℂ ↦ (cascadedCovariance β_k G (Matrix.diagonal x) R m).trace.re)
      (wirtingerRealCLM (fun n ↦ (β_k : ℂ) *
        (Gᴴ * G * Matrix.diagonal w * effectiveCorrelation R m) n n)) w :=
  hasFDerivAt_trace_cascadedCovariance_aux β_k G hR m w _ (fun _ ↦ rfl)

private lemma four_sum_symm {N : ℕ} (Q : Fin N → Fin N → Fin N → Fin N → ℂ) :
    (∑ i₁ : Fin N, ∑ j₁ : Fin N, ∑ i₂ : Fin N, ∑ j₂ : Fin N,
      ((Q j₂ i₂ j₁ i₁).re + (Q i₂ j₂ i₁ j₁).re + (Q j₁ i₁ j₂ i₂).re + (Q i₁ j₁ i₂ j₂).re)) =
    4 * ∑ i₁ : Fin N, ∑ j₁ : Fin N, ∑ i₂ : Fin N, ∑ j₂ : Fin N, (Q i₁ j₁ i₂ j₂).re := by
  have hs1 :
      (∑ i₁ : Fin N, ∑ j₁ : Fin N, ∑ i₂ : Fin N, ∑ j₂ : Fin N, (Q j₂ i₂ j₁ i₁).re) =
        ∑ i₁ : Fin N, ∑ j₁ : Fin N, ∑ i₂ : Fin N, ∑ j₂ : Fin N, (Q i₁ j₁ i₂ j₂).re := by
    have s1 :
        (∑ i₁ : Fin N, ∑ j₁ : Fin N, ∑ i₂ : Fin N, ∑ j₂ : Fin N, (Q j₂ i₂ j₁ i₁).re) =
          ∑ i₁ : Fin N, ∑ j₁ : Fin N, ∑ j₂ : Fin N, ∑ i₂ : Fin N, (Q j₂ i₂ j₁ i₁).re :=
      Finset.sum_congr rfl fun i₁ _ ↦ Finset.sum_congr rfl fun j₁ _ ↦ Finset.sum_comm
    have s2 :
        (∑ i₁ : Fin N, ∑ j₁ : Fin N, ∑ j₂ : Fin N, ∑ i₂ : Fin N, (Q j₂ i₂ j₁ i₁).re) =
          ∑ i₁ : Fin N, ∑ j₂ : Fin N, ∑ j₁ : Fin N, ∑ i₂ : Fin N, (Q j₂ i₂ j₁ i₁).re :=
      Finset.sum_congr rfl fun i₁ _ ↦ Finset.sum_comm
    have s3 :
        (∑ i₁ : Fin N, ∑ j₂ : Fin N, ∑ j₁ : Fin N, ∑ i₂ : Fin N, (Q j₂ i₂ j₁ i₁).re) =
          ∑ j₂ : Fin N, ∑ i₁ : Fin N, ∑ j₁ : Fin N, ∑ i₂ : Fin N, (Q j₂ i₂ j₁ i₁).re :=
      Finset.sum_comm
    have s4 :
        (∑ j₂ : Fin N, ∑ i₁ : Fin N, ∑ j₁ : Fin N, ∑ i₂ : Fin N, (Q j₂ i₂ j₁ i₁).re) =
          ∑ j₂ : Fin N, ∑ i₁ : Fin N, ∑ i₂ : Fin N, ∑ j₁ : Fin N, (Q j₂ i₂ j₁ i₁).re :=
      Finset.sum_congr rfl fun j₂ _ ↦ Finset.sum_congr rfl fun i₁ _ ↦ Finset.sum_comm
    have s5 :
        (∑ j₂ : Fin N, ∑ i₁ : Fin N, ∑ i₂ : Fin N, ∑ j₁ : Fin N, (Q j₂ i₂ j₁ i₁).re) =
          ∑ j₂ : Fin N, ∑ i₂ : Fin N, ∑ i₁ : Fin N, ∑ j₁ : Fin N, (Q j₂ i₂ j₁ i₁).re :=
      Finset.sum_congr rfl fun j₂ _ ↦ Finset.sum_comm
    have s6 :
        (∑ j₂ : Fin N, ∑ i₂ : Fin N, ∑ i₁ : Fin N, ∑ j₁ : Fin N, (Q j₂ i₂ j₁ i₁).re) =
          ∑ j₂ : Fin N, ∑ i₂ : Fin N, ∑ j₁ : Fin N, ∑ i₁ : Fin N, (Q j₂ i₂ j₁ i₁).re :=
      Finset.sum_congr rfl fun j₂ _ ↦ Finset.sum_congr rfl fun i₂ _ ↦ Finset.sum_comm
    exact s1.trans (s2.trans (s3.trans (s4.trans (s5.trans s6))))
  have hs2 :
      (∑ i₁ : Fin N, ∑ j₁ : Fin N, ∑ i₂ : Fin N, ∑ j₂ : Fin N, (Q i₂ j₂ i₁ j₁).re) =
        ∑ i₁ : Fin N, ∑ j₁ : Fin N, ∑ i₂ : Fin N, ∑ j₂ : Fin N, (Q i₁ j₁ i₂ j₂).re := by
    have s1 :
        (∑ i₁ : Fin N, ∑ j₁ : Fin N, ∑ i₂ : Fin N, ∑ j₂ : Fin N, (Q i₂ j₂ i₁ j₁).re) =
          ∑ i₁ : Fin N, ∑ i₂ : Fin N, ∑ j₁ : Fin N, ∑ j₂ : Fin N, (Q i₂ j₂ i₁ j₁).re :=
      Finset.sum_congr rfl fun i₁ _ ↦ Finset.sum_comm
    have s2 :
        (∑ i₁ : Fin N, ∑ i₂ : Fin N, ∑ j₁ : Fin N, ∑ j₂ : Fin N, (Q i₂ j₂ i₁ j₁).re) =
          ∑ i₂ : Fin N, ∑ i₁ : Fin N, ∑ j₁ : Fin N, ∑ j₂ : Fin N, (Q i₂ j₂ i₁ j₁).re :=
      Finset.sum_comm
    have s3 :
        (∑ i₂ : Fin N, ∑ i₁ : Fin N, ∑ j₁ : Fin N, ∑ j₂ : Fin N, (Q i₂ j₂ i₁ j₁).re) =
          ∑ i₂ : Fin N, ∑ i₁ : Fin N, ∑ j₂ : Fin N, ∑ j₁ : Fin N, (Q i₂ j₂ i₁ j₁).re :=
      Finset.sum_congr rfl fun i₂ _ ↦ Finset.sum_congr rfl fun i₁ _ ↦ Finset.sum_comm
    have s4 :
        (∑ i₂ : Fin N, ∑ i₁ : Fin N, ∑ j₂ : Fin N, ∑ j₁ : Fin N, (Q i₂ j₂ i₁ j₁).re) =
          ∑ i₂ : Fin N, ∑ j₂ : Fin N, ∑ i₁ : Fin N, ∑ j₁ : Fin N, (Q i₂ j₂ i₁ j₁).re :=
      Finset.sum_congr rfl fun i₂ _ ↦ Finset.sum_comm
    exact s1.trans (s2.trans (s3.trans s4))
  have hs3 :
      (∑ i₁ : Fin N, ∑ j₁ : Fin N, ∑ i₂ : Fin N, ∑ j₂ : Fin N, (Q j₁ i₁ j₂ i₂).re) =
        ∑ i₁ : Fin N, ∑ j₁ : Fin N, ∑ i₂ : Fin N, ∑ j₂ : Fin N, (Q i₁ j₁ i₂ j₂).re := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j₁ _ ↦ Finset.sum_congr rfl fun i₁ _ ↦ ?_
    rw [Finset.sum_comm]
  simp_rw [Finset.sum_add_distrib]
  rw [hs1, hs2, hs3]
  ring

private lemma hasFDerivAt_trace_sq_cascadedCovariance_aux {M N : ℕ} (β_k : ℝ)
    (G : Matrix (Fin M) (Fin N) ℂ) {R : Matrix (Fin N) (Fin N) ℂ} (hR : R.IsHermitian)
    (m : ℝ) (w g : Fin N → ℂ)
    (hg : ∀ n, g n = 2 * (β_k : ℂ) *
      (Gᴴ * cascadedCovariance β_k G (Matrix.diagonal w) R m * G *
        Matrix.diagonal w * effectiveCorrelation R m) n n) :
    HasFDerivAt
      (fun x : Fin N → ℂ ↦ ((cascadedCovariance β_k G (Matrix.diagonal x) R m) ^ 2).trace.re)
      (wirtingerRealCLM g) w := by
  let C : Fin N → Fin N → Fin N → Fin N → ℂ := fun i₁ j₁ i₂ j₂ ↦
    ((β_k ^ 2 : ℝ) : ℂ) * gramEntry G j₂ i₁ * effEntry R m i₁ j₁ *
      gramEntry G j₁ i₂ * effEntry R m i₂ j₂
  have hC_sym (i₁ j₁ i₂ j₂ : Fin N) : C i₂ j₂ i₁ j₁ = C i₁ j₁ i₂ j₂ := by
    dsimp [C]; ring
  have hC_herm (i₁ j₁ i₂ j₂ : Fin N) : star (C j₂ i₂ j₁ i₁) = C i₁ j₁ i₂ j₂ := by
    dsimp only [C]
    rw [star_mul, star_mul, star_mul, star_mul,
      gramEntry_symm G j₂ i₁, effEntry_symm hR m i₂ j₂,
      gramEntry_symm G j₁ i₂, effEntry_symm hR m i₁ j₁]
    simp only [Complex.star_def, Complex.conj_ofReal]
    ring
  have heq :
      (fun x : Fin N → ℂ ↦ ((cascadedCovariance β_k G (Matrix.diagonal x) R m) ^ 2).trace.re) =
        fun x : Fin N → ℂ ↦
          ∑ i₁ : Fin N, ∑ j₁ : Fin N, ∑ i₂ : Fin N, ∑ j₂ : Fin N,
            (C i₁ j₁ i₂ j₂ * ((x i₁ * star (x j₁)) * (x i₂ * star (x j₂)))).re := by
    funext x
    rw [trace_sq_cascadedCovariance_diagonal]
    simp only [Complex.re_sum, C]
  rw [heq]
  have hterm (i₁ j₁ i₂ j₂ : Fin N) :=
    Complex.reCLM.hasFDerivAt.comp w
      ((hasFDerivAt_const (C i₁ j₁ i₂ j₂) w).mul
        (((hasFDerivAt_proj_real i₁ w).mul (hasFDerivAt_star_proj_real j₁ w)).mul
          ((hasFDerivAt_proj_real i₂ w).mul (hasFDerivAt_star_proj_real j₂ w))))
  have hsum := HasFDerivAt.sum fun i₁ (_ : i₁ ∈ Finset.univ) ↦
    HasFDerivAt.sum fun j₁ (_ : j₁ ∈ Finset.univ) ↦
      HasFDerivAt.sum fun i₂ (_ : i₂ ∈ Finset.univ) ↦
        HasFDerivAt.sum fun j₂ (_ : j₂ ∈ Finset.univ) ↦ hterm i₁ j₁ i₂ j₂
  have hfn :
      (∑ i₁ : Fin N, ∑ j₁ : Fin N, ∑ i₂ : Fin N, ∑ j₂ : Fin N,
        ⇑Complex.reCLM ∘ ((fun _ : Fin N → ℂ ↦ C i₁ j₁ i₂ j₂) *
          (((fun x : Fin N → ℂ ↦ x i₁) * fun x : Fin N → ℂ ↦ star (x j₁)) *
            ((fun x : Fin N → ℂ ↦ x i₂) * fun x : Fin N → ℂ ↦ star (x j₂))))) =
      fun x : Fin N → ℂ ↦
        ∑ i₁ : Fin N, ∑ j₁ : Fin N, ∑ i₂ : Fin N, ∑ j₂ : Fin N,
          (C i₁ j₁ i₂ j₂ * ((x i₁ * star (x j₁)) * (x i₂ * star (x j₂)))).re := by
    ext x
    simp
  rw [hfn] at hsum
  refine hsum.congr_fderiv ?_
  ext h
  rw [wirtingerRealCLM_apply]
  simp only [FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.comp_apply,
    add_apply, FunLike.coe_smul, Pi.smul_apply, Pi.mul_apply, zero_apply,
    ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, ContinuousLinearMap.proj_apply,
    Complex.reCLM_apply, smul_eq_mul, mul_zero, add_zero, ← Complex.star_def]
  let Q : Fin N → Fin N → Fin N → Fin N → ℂ := fun i₁ j₁ i₂ j₂ ↦
    C i₁ j₁ i₂ j₂ * ((w i₁ * star (w j₁)) * w i₂ * star (h j₂))
  have hterm_eq (i₁ j₁ i₂ j₂ : Fin N) :
      (C i₁ j₁ i₂ j₂ *
        ((w i₁ * star (w j₁)) * (w i₂ * star (h j₂) + star (w j₂) * h i₂) +
          (w i₂ * star (w j₂)) * (w i₁ * star (h j₁) + star (w j₁) * h i₁))).re =
      (Q j₂ i₂ j₁ i₁).re + (Q i₂ j₂ i₁ j₁).re + (Q j₁ i₁ j₂ i₂).re + (Q i₁ j₁ i₂ j₂).re := by
    have hre_star (z : ℂ) : z.re = (star z).re := by rw [Complex.star_def, Complex.conj_re]
    have h1 : (C i₁ j₁ i₂ j₂ * (w i₂ * star (w j₂) * (h i₁ * star (w j₁)))).re =
        (Q j₂ i₂ j₁ i₁).re := by
      rw [hre_star]; congr 1
      have hst : star (C i₁ j₁ i₂ j₂ * (w i₂ * star (w j₂) * (h i₁ * star (w j₁)))) =
          star (C i₁ j₁ i₂ j₂) * (w j₂ * star (w i₂) * w j₁ * star (h i₁)) := by
        simp only [star_mul, star_star]
        ring
      rw [hst, hC_herm j₂ i₂ j₁ i₁]
    have h2 : (C i₁ j₁ i₂ j₂ * (w i₂ * star (w j₂) * (w i₁ * star (h j₁)))).re =
        (Q i₂ j₂ i₁ j₁).re := by
      congr 1; dsimp [Q]; rw [← hC_sym i₁ j₁ i₂ j₂]; ring
    have h3 : (C i₁ j₁ i₂ j₂ * (w i₁ * star (w j₁) * (h i₂ * star (w j₂)))).re =
        (Q j₁ i₁ j₂ i₂).re := by
      rw [hre_star]; congr 1
      have hst : star (C i₁ j₁ i₂ j₂ * (w i₁ * star (w j₁) * (h i₂ * star (w j₂)))) =
          star (C i₁ j₁ i₂ j₂) * (w j₁ * star (w i₁) * w j₂ * star (h i₂)) := by
        simp only [star_mul, star_star]
        ring
      rw [hst, ← hC_sym i₁ j₁ i₂ j₂, hC_herm j₁ i₁ j₂ i₂]
    have h4 : (C i₁ j₁ i₂ j₂ * (w i₁ * star (w j₁) * (w i₂ * star (h j₂)))).re =
        (Q i₁ j₁ i₂ j₂).re := by
      congr 1; dsimp [Q]; ring
    have hexp :
        C i₁ j₁ i₂ j₂ *
          ((w i₁ * star (w j₁)) * (w i₂ * star (h j₂) + star (w j₂) * h i₂) +
            (w i₂ * star (w j₂)) * (w i₁ * star (h j₁) + star (w j₁) * h i₁)) =
        C i₁ j₁ i₂ j₂ * (w i₂ * star (w j₂) * (h i₁ * star (w j₁))) +
          C i₁ j₁ i₂ j₂ * (w i₂ * star (w j₂) * (w i₁ * star (h j₁))) +
          C i₁ j₁ i₂ j₂ * (w i₁ * star (w j₁) * (h i₂ * star (w j₂))) +
          C i₁ j₁ i₂ j₂ * (w i₁ * star (w j₁) * (w i₂ * star (h j₂))) := by ring
    rw [hexp, Complex.add_re, Complex.add_re, Complex.add_re, h1, h2, h3, h4]
  have hsum_eq :
      (∑ i₁ : Fin N, ∑ j₁ : Fin N, ∑ i₂ : Fin N, ∑ j₂ : Fin N,
        (C i₁ j₁ i₂ j₂ *
          ((w i₁ * star (w j₁)) * (w i₂ * star (h j₂) + star (w j₂) * h i₂) +
            (w i₂ * star (w j₂)) * (w i₁ * star (h j₁) + star (w j₁) * h i₁))).re) =
      ∑ i₁ : Fin N, ∑ j₁ : Fin N, ∑ i₂ : Fin N, ∑ j₂ : Fin N,
        ((Q j₂ i₂ j₁ i₁).re + (Q i₂ j₂ i₁ j₁).re + (Q j₁ i₁ j₂ i₂).re + (Q i₁ j₁ i₂ j₂).re) :=
    Finset.sum_congr rfl fun i₁ _ ↦ Finset.sum_congr rfl fun j₁ _ ↦
      Finset.sum_congr rfl fun i₂ _ ↦ Finset.sum_congr rfl fun j₂ _ ↦ hterm_eq i₁ j₁ i₂ j₂
  rw [hsum_eq, four_sum_symm Q]
  have hQ_reorder :
      (∑ i₁ : Fin N, ∑ j₁ : Fin N, ∑ i₂ : Fin N, ∑ j₂ : Fin N, (Q i₁ j₁ i₂ j₂).re) =
        ∑ n : Fin N, (star (h n) *
          ∑ i₁ : Fin N, ∑ j₁ : Fin N, ∑ i₂ : Fin N,
            ((β_k ^ 2 : ℝ) : ℂ) * gramEntry G n i₁ * effEntry R m i₁ j₁ *
              gramEntry G j₁ i₂ * effEntry R m i₂ n *
              ((w i₁ * star (w j₁)) * w i₂)).re := by
    have hsw1 :
        (∑ i₁ : Fin N, ∑ j₁ : Fin N, ∑ i₂ : Fin N, ∑ j₂ : Fin N, (Q i₁ j₁ i₂ j₂).re) =
          ∑ i₁ : Fin N, ∑ j₁ : Fin N, ∑ j₂ : Fin N, ∑ i₂ : Fin N, (Q i₁ j₁ i₂ j₂).re :=
      Finset.sum_congr rfl fun i₁ _ ↦ Finset.sum_congr rfl fun j₁ _ ↦ Finset.sum_comm
    have hsw2 :
        (∑ i₁ : Fin N, ∑ j₁ : Fin N, ∑ j₂ : Fin N, ∑ i₂ : Fin N, (Q i₁ j₁ i₂ j₂).re) =
          ∑ i₁ : Fin N, ∑ j₂ : Fin N, ∑ j₁ : Fin N, ∑ i₂ : Fin N, (Q i₁ j₁ i₂ j₂).re :=
      Finset.sum_congr rfl fun i₁ _ ↦ Finset.sum_comm
    rw [hsw1, hsw2, Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    simp_rw [← Complex.re_sum]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i₂ _ ↦ ?_
    dsimp [Q, C]
    ring
  rw [hQ_reorder, show (4 : ℝ) = 2 * 2 by norm_num, mul_assoc, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [← diag_G_conjTranspose_Rbar_G_diag_Rtilde, hg n, Matrix.smul_apply, smul_eq_mul]
  have hmul : star (h n) * (2 * (β_k : ℂ) *
      (Gᴴ * cascadedCovariance β_k G (Matrix.diagonal w) R m * G *
        Matrix.diagonal w * effectiveCorrelation R m) n n) =
      ((2 : ℝ) : ℂ) * (star (h n) * ((β_k : ℂ) *
        (Gᴴ * cascadedCovariance β_k G (Matrix.diagonal w) R m * G *
          Matrix.diagonal w * effectiveCorrelation R m) n n)) := by
    push_cast; ring
  rw [hmul, Complex.re_ofReal_mul]

/-- Exact real Fréchet derivative of `w ↦ tr(R̄_k(w)²)` (Appendix C, Eq. (29)). -/
theorem hasFDerivAt_trace_sq_cascadedCovariance {M N : ℕ} (β_k : ℝ)
    (G : Matrix (Fin M) (Fin N) ℂ) {R : Matrix (Fin N) (Fin N) ℂ} (hR : R.IsHermitian)
    (m : ℝ) (w : Fin N → ℂ) :
    HasFDerivAt
      (fun x : Fin N → ℂ ↦ ((cascadedCovariance β_k G (Matrix.diagonal x) R m) ^ 2).trace.re)
      (wirtingerRealCLM (fun n ↦ 2 * (β_k : ℂ) *
        (Gᴴ * cascadedCovariance β_k G (Matrix.diagonal w) R m * G *
          Matrix.diagonal w * effectiveCorrelation R m) n n)) w :=
  hasFDerivAt_trace_sq_cascadedCovariance_aux β_k G hR m w _ (fun _ ↦ rfl)

/-- Exact real Fréchet derivative of `w ↦ S_k(w) = tr²(R̄_k(w))`
(Lemma 1, Eq. (15) and Appendix C, Eq. (27)). -/
theorem hasFDerivAt_snrSignalTerm {M N : ℕ} (β_k : ℝ) (G : Matrix (Fin M) (Fin N) ℂ)
    {R : Matrix (Fin N) (Fin N) ℂ} (hR : R.IsHermitian) (m : ℝ) (w : Fin N → ℂ) :
    HasFDerivAt (fun x : Fin N → ℂ ↦ snrSignalTerm β_k G x R m)
      (wirtingerRealCLM (wirtingerGradSignal β_k G w R m)) w := by
  have htr := hasFDerivAt_trace_cascadedCovariance β_k G hR m w
  have hsq :
      (fun x : Fin N → ℂ ↦ snrSignalTerm β_k G x R m) =
        fun x : Fin N → ℂ ↦
          (cascadedCovariance β_k G (Matrix.diagonal x) R m).trace.re *
            (cascadedCovariance β_k G (Matrix.diagonal x) R m).trace.re := by
    funext x
    rw [snrSignalTerm_def, sq]
  rw [hsq]
  have hmul := htr.mul htr
  refine hmul.congr_fderiv ?_
  ext h
  simp only [add_apply, FunLike.coe_smul, Pi.smul_apply,
    wirtingerRealCLM_apply, smul_eq_mul, wirtingerGradSignal_def, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have hm :
      star (h n) *
          (2 * (β_k : ℂ) *
            ((cascadedCovariance β_k G (Matrix.diagonal w) R m).trace.re : ℂ) *
            (Gᴴ * G * Matrix.diagonal w * effectiveCorrelation R m) n n) =
        ((2 * (cascadedCovariance β_k G (Matrix.diagonal w) R m).trace.re : ℝ) : ℂ) *
          (star (h n) *
            ((β_k : ℂ) * (Gᴴ * G * Matrix.diagonal w * effectiveCorrelation R m) n n)) := by
    push_cast; ring
  rw [hm, Complex.re_ofReal_mul]
  ring

/-- Exact real Fréchet derivative of `w ↦ I_k(w) = tr(R̄_k(w)²) + σ₀ tr(R̄_k(w))`
(Lemma 1, Eq. (16) repaired via Appendix C, Eq. (29)). -/
theorem hasFDerivAt_snrInterfTerm {M N : ℕ} (β_k : ℝ) (G : Matrix (Fin M) (Fin N) ℂ)
    {R : Matrix (Fin N) (Fin N) ℂ} (hR : R.IsHermitian) (m σ₀ : ℝ) (w : Fin N → ℂ) :
    HasFDerivAt (fun x : Fin N → ℂ ↦ snrInterfTerm β_k G x R m σ₀)
      (wirtingerRealCLM (wirtingerGradInterf β_k G w R m σ₀)) w := by
  have h1 := hasFDerivAt_trace_sq_cascadedCovariance β_k G hR m w
  have h2 := (hasFDerivAt_trace_cascadedCovariance β_k G hR m w).const_mul σ₀
  have hadd := h1.add h2
  have heq :
      ((fun x : Fin N → ℂ ↦ ((cascadedCovariance β_k G (Matrix.diagonal x) R m) ^ 2).trace.re) +
        fun y : Fin N → ℂ ↦ σ₀ * (cascadedCovariance β_k G (Matrix.diagonal y) R m).trace.re) =
      fun x : Fin N → ℂ ↦ snrInterfTerm β_k G x R m σ₀ := by
    funext x
    rw [Pi.add_apply, snrInterfTerm_def]
  rw [heq] at hadd
  refine hadd.congr_fderiv ?_
  ext h
  simp only [add_apply, FunLike.coe_smul, Pi.smul_apply,
    wirtingerRealCLM_apply, smul_eq_mul, wirtingerGradInterf_def, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have hm :
      star (h n) *
          (2 * (β_k : ℂ) *
            (Gᴴ * cascadedCovariance β_k G (Matrix.diagonal w) R m * G *
              Matrix.diagonal w * effectiveCorrelation R m) n n +
          (σ₀ : ℂ) * (β_k : ℂ) *
            (Gᴴ * G * Matrix.diagonal w * effectiveCorrelation R m) n n) =
        star (h n) *
          (2 * (β_k : ℂ) *
            (Gᴴ * cascadedCovariance β_k G (Matrix.diagonal w) R m * G *
              Matrix.diagonal w * effectiveCorrelation R m) n n) +
        (σ₀ : ℂ) * (star (h n) *
          ((β_k : ℂ) * (Gᴴ * G * Matrix.diagonal w * effectiveCorrelation R m) n n)) := by
    ring
  rw [hm, Complex.add_re, Complex.re_ofReal_mul]
  ring

/-- Exact real Fréchet derivative of `w ↦ γ_k(w)` (Appendix C, Eq. (26)). -/
theorem hasFDerivAt_closedFormSNR_pbm {M N : ℕ} (β_k : ℝ) (G : Matrix (Fin M) (Fin N) ℂ)
    {R : Matrix (Fin N) (Fin N) ℂ} (hR : R.IsHermitian) (m σ₀ : ℝ) (w : Fin N → ℂ)
    (hI : snrInterfTerm β_k G w R m σ₀ ≠ 0) :
    HasFDerivAt
      (fun x : Fin N → ℂ ↦
        closedFormSNR (cascadedCovariance β_k G (Matrix.diagonal x) R m) σ₀)
      (wirtingerRealCLM (wirtingerGradSNR β_k G w R m σ₀)) w := by
  have heq_fn :
      (fun x : Fin N → ℂ ↦
        closedFormSNR (cascadedCovariance β_k G (Matrix.diagonal x) R m) σ₀) =
      fun x : Fin N → ℂ ↦
        snrSignalTerm β_k G x R m * (snrInterfTerm β_k G x R m σ₀)⁻¹ := by
    funext x
    rw [closedFormSNR_diagonal_eq_div β_k G x R m σ₀, div_eq_mul_inv]
  rw [heq_fn]
  have hS := hasFDerivAt_snrSignalTerm β_k G hR m w
  have hI_deriv := hasFDerivAt_snrInterfTerm β_k G hR m σ₀ w
  have hinv : HasFDerivAt (fun x : Fin N → ℂ ↦ (snrInterfTerm β_k G x R m σ₀)⁻¹)
      ((-(snrInterfTerm β_k G w R m σ₀ ^ 2)⁻¹) •
        wirtingerRealCLM (wirtingerGradInterf β_k G w R m σ₀)) w :=
    (hasDerivAt_inv hI).comp_hasFDerivAt w hI_deriv
  have hmul := hS.mul hinv
  refine hmul.congr_fderiv ?_
  ext h
  simp only [add_apply, FunLike.coe_smul, Pi.smul_apply,
    wirtingerRealCLM_apply, smul_eq_mul, wirtingerGradSNR_def]
  have hdiv_re (n : Fin N) : (star (h n) *
      (((snrInterfTerm β_k G w R m σ₀ : ℂ) * wirtingerGradSignal β_k G w R m n -
        (snrSignalTerm β_k G w R m : ℂ) * wirtingerGradInterf β_k G w R m σ₀ n) /
        ((snrInterfTerm β_k G w R m σ₀ ^ 2 : ℝ) : ℂ))).re =
      (snrInterfTerm β_k G w R m σ₀ ^ 2)⁻¹ *
        (snrInterfTerm β_k G w R m σ₀ * (star (h n) * wirtingerGradSignal β_k G w R m n).re -
          snrSignalTerm β_k G w R m * (star (h n) * wirtingerGradInterf β_k G w R m σ₀ n).re) := by
    have hmul' : star (h n) *
        (((snrInterfTerm β_k G w R m σ₀ : ℂ) * wirtingerGradSignal β_k G w R m n -
          (snrSignalTerm β_k G w R m : ℂ) * wirtingerGradInterf β_k G w R m σ₀ n) /
          ((snrInterfTerm β_k G w R m σ₀ ^ 2 : ℝ) : ℂ)) =
        (((snrInterfTerm β_k G w R m σ₀ ^ 2)⁻¹ : ℝ) : ℂ) *
          (((snrInterfTerm β_k G w R m σ₀ : ℝ) : ℂ) *
              (star (h n) * wirtingerGradSignal β_k G w R m n) -
            ((snrSignalTerm β_k G w R m : ℝ) : ℂ) *
              (star (h n) * wirtingerGradInterf β_k G w R m σ₀ n)) := by
      rw [div_eq_mul_inv]
      push_cast
      ring
    rw [hmul', Complex.re_ofReal_mul, Complex.sub_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
  simp_rw [hdiv_re, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum]
  field_simp [hI]
  ring

/-- **Lemma 1 (Eq. (17)) and Appendix C (Eq. (24))**: Exact real Fréchet derivative of the coverage
probability `w ↦ P_c^k(w)` with respect to the complex PBM diagonal `w : Fin N → ℂ`. -/
theorem hasFDerivAt_coverageApprox_pbm {M N L : ℕ} (hL : 1 ≤ L) (β_k : ℝ)
    (G : Matrix (Fin M) (Fin N) ℂ) {R : Matrix (Fin N) (Fin N) ℂ} (hR : R.IsHermitian)
    (m σ₀ T : ℝ) (w : Fin N → ℂ)
    (hI : snrInterfTerm β_k G w R m σ₀ ≠ 0)
    (hγ : closedFormSNR (cascadedCovariance β_k G (Matrix.diagonal w) R m) σ₀ ≠ 0) :
    HasFDerivAt
      (fun x : Fin N → ℂ ↦
        coverageApprox L (closedFormSNR (cascadedCovariance β_k G (Matrix.diagonal x) R m) σ₀) T)
      (wirtingerRealCLM (wirtingerGradCoverage L β_k G w R m σ₀ T)) w := by
  have hc := (hasDerivAt_coverageApprox hL hγ T).comp_hasFDerivAt w
    (hasFDerivAt_closedFormSNR_pbm β_k G hR m σ₀ w hI)
  have heq :
      derivCoverageWRTSNR L
          (closedFormSNR (cascadedCovariance β_k G (Matrix.diagonal w) R m) σ₀) T •
        wirtingerRealCLM (wirtingerGradSNR β_k G w R m σ₀) =
      wirtingerRealCLM (wirtingerGradCoverage L β_k G w R m σ₀ T) := by
    rw [wirtingerRealCLM_smul]
    rfl
  simpa only [Function.comp_def, heq] using hc

/-! ### Section 3: Canonical Conjugate Wirtinger Derivative Bridges -/

/-- For any real-valued function `f : (Fin N → ℂ) → ℝ` with real Fréchet derivative
`wirtingerRealCLM g` at `w`, the canonical conjugate Wirtinger derivative
`TauCeti.conjWirtingerDeriv (fun x ↦ (f x : ℂ)) w h` equals `∑ n, star (h n) * g n`. -/
theorem conjWirtingerDeriv_ofReal_eq_of_hasFDerivAt {N : ℕ}
    {f : (Fin N → ℂ) → ℝ} {g w : Fin N → ℂ}
    (hf : HasFDerivAt f (wirtingerRealCLM g) w) (h : Fin N → ℂ) :
    TauCeti.conjWirtingerDeriv (fun x ↦ (f x : ℂ)) w h = ∑ n : Fin N, star (h n) * g n := by
  have hfc :
      HasFDerivAt (fun x : Fin N → ℂ ↦ (f x : ℂ))
        (Complex.ofRealCLM.comp (wirtingerRealCLM g)) w :=
    Complex.ofRealCLM.hasFDerivAt.comp w hf
  rw [TauCeti.conjWirtingerDeriv_apply, hfc.fderiv]
  simp only [ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, wirtingerRealCLM_apply,
    smul_eq_mul]
  have him (n : Fin N) : (star ((Complex.I • h) n) * g n).re = (star (h n) * g n).im := by
    have hmul : star ((Complex.I • h) n) * g n = -Complex.I * (star (h n) * g n) := by
      rw [Pi.smul_apply, smul_eq_mul, star_mul, Complex.star_def, Complex.conj_I]
      ring
    rw [hmul]
    simp only [Complex.mul_re, Complex.neg_re, Complex.I_re, neg_zero, zero_mul, Complex.neg_im,
      Complex.I_im]
    ring
  simp_rw [him]
  push_cast
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
  have hhalf : (2 : ℂ)⁻¹ * 2 = 1 := by norm_num
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  calc
    (2 : ℂ)⁻¹ *
        (2 * ((star (h n) * g n).re : ℂ) + Complex.I * (2 * ((star (h n) * g n).im : ℂ)))
      = ((2 : ℂ)⁻¹ * 2) *
          (((star (h n) * g n).re : ℂ) + ((star (h n) * g n).im : ℂ) * Complex.I) := by ring
    _ = ((star (h n) * g n).re : ℂ) + ((star (h n) * g n).im : ℂ) * Complex.I := by
      rw [hhalf, one_mul]
    _ = star (h n) * g n := Complex.re_add_im _

/-- Evaluating `TauCeti.conjWirtingerDeriv (fun x ↦ (f x : ℂ)) w` on the `n`-th standard basis
vector recovers the `n`-th component `g n` of the Wirtinger gradient `g`. -/
theorem conjWirtingerDeriv_ofReal_single_eq {N : ℕ}
    {f : (Fin N → ℂ) → ℝ} {g w : Fin N → ℂ}
    (hf : HasFDerivAt f (wirtingerRealCLM g) w) (n : Fin N) :
    TauCeti.conjWirtingerDeriv (fun x ↦ (f x : ℂ)) w
        (Pi.single (M := fun _ : Fin N ↦ ℂ) n (1 : ℂ)) =
      g n := by
  rw [conjWirtingerDeriv_ofReal_eq_of_hasFDerivAt hf, Finset.sum_eq_single n]
  · simp
  · intro m _ hm
    simp [Pi.single_eq_of_ne hm]
  · intro hn
    exact False.elim (hn (Finset.mem_univ n))

/-- **Lemma 1 (Eq. (15))**: The `n`-th coordinate of the canonical conjugate Wirtinger derivative
of `x ↦ (snrSignalTerm β_k G x R m : ℂ)` equals `wirtingerGradSignal β_k G w R m n`. -/
theorem conjWirtingerDeriv_snrSignalTerm {M N : ℕ} (β_k : ℝ) (G : Matrix (Fin M) (Fin N) ℂ)
    {R : Matrix (Fin N) (Fin N) ℂ} (hR : R.IsHermitian) (m : ℝ) (w : Fin N → ℂ) (n : Fin N) :
    TauCeti.conjWirtingerDeriv (fun x : Fin N → ℂ ↦ (snrSignalTerm β_k G x R m : ℂ)) w
        (Pi.single (M := fun _ : Fin N ↦ ℂ) n (1 : ℂ)) =
      wirtingerGradSignal β_k G w R m n :=
  conjWirtingerDeriv_ofReal_single_eq (hasFDerivAt_snrSignalTerm β_k G hR m w) n

/-- **Lemma 1 (Eq. (16) repaired via Appendix C, Eq. (29))**: The `n`-th coordinate of the
canonical conjugate Wirtinger derivative of `x ↦ (snrInterfTerm β_k G x R m σ₀ : ℂ)` equals
`wirtingerGradInterf β_k G w R m σ₀ n`. -/
theorem conjWirtingerDeriv_snrInterfTerm {M N : ℕ} (β_k : ℝ) (G : Matrix (Fin M) (Fin N) ℂ)
    {R : Matrix (Fin N) (Fin N) ℂ} (hR : R.IsHermitian) (m σ₀ : ℝ) (w : Fin N → ℂ)
    (n : Fin N) :
    TauCeti.conjWirtingerDeriv (fun x : Fin N → ℂ ↦ (snrInterfTerm β_k G x R m σ₀ : ℂ)) w
        (Pi.single (M := fun _ : Fin N ↦ ℂ) n (1 : ℂ)) =
      wirtingerGradInterf β_k G w R m σ₀ n :=
  conjWirtingerDeriv_ofReal_single_eq (hasFDerivAt_snrInterfTerm β_k G hR m σ₀ w) n

/-- **Appendix C (Eq. (26))**: The `n`-th coordinate of the canonical conjugate Wirtinger
derivative of `x ↦ (closedFormSNR (cascadedCovariance β_k G (Matrix.diagonal x) R m) σ₀ : ℂ)`
equals `wirtingerGradSNR β_k G w R m σ₀ n`. -/
theorem conjWirtingerDeriv_closedFormSNR {M N : ℕ} (β_k : ℝ) (G : Matrix (Fin M) (Fin N) ℂ)
    {R : Matrix (Fin N) (Fin N) ℂ} (hR : R.IsHermitian) (m σ₀ : ℝ) (w : Fin N → ℂ)
    (hI : snrInterfTerm β_k G w R m σ₀ ≠ 0) (n : Fin N) :
    TauCeti.conjWirtingerDeriv
        (fun x : Fin N → ℂ ↦
          (closedFormSNR (cascadedCovariance β_k G (Matrix.diagonal x) R m) σ₀ : ℂ))
        w (Pi.single (M := fun _ : Fin N ↦ ℂ) n (1 : ℂ)) =
      wirtingerGradSNR β_k G w R m σ₀ n :=
  conjWirtingerDeriv_ofReal_single_eq (hasFDerivAt_closedFormSNR_pbm β_k G hR m σ₀ w hI) n

/-- **Lemma 1 (Eq. (17)) and Appendix C (Eq. (24))**: The `n`-th coordinate of the canonical
conjugate Wirtinger derivative of the coverage probability
`x ↦ (coverageApprox L (closedFormSNR (cascadedCovariance β_k G (Matrix.diagonal x) R m) σ₀) T : ℂ)`
equals `wirtingerGradCoverage L β_k G w R m σ₀ T n`. -/
theorem conjWirtingerDeriv_coverageApprox {M N L : ℕ} (hL : 1 ≤ L) (β_k : ℝ)
    (G : Matrix (Fin M) (Fin N) ℂ) {R : Matrix (Fin N) (Fin N) ℂ} (hR : R.IsHermitian)
    (m σ₀ T : ℝ) (w : Fin N → ℂ)
    (hI : snrInterfTerm β_k G w R m σ₀ ≠ 0)
    (hγ : closedFormSNR (cascadedCovariance β_k G (Matrix.diagonal w) R m) σ₀ ≠ 0)
    (n : Fin N) :
    TauCeti.conjWirtingerDeriv
        (fun x : Fin N → ℂ ↦
          (coverageApprox L
            (closedFormSNR (cascadedCovariance β_k G (Matrix.diagonal x) R m) σ₀) T : ℂ))
        w (Pi.single (M := fun _ : Fin N ↦ ℂ) n (1 : ℂ)) =
      wirtingerGradCoverage L β_k G w R m σ₀ T n :=
  conjWirtingerDeriv_ofReal_single_eq (hasFDerivAt_coverageApprox_pbm hL β_k G hR m σ₀ T w hI hγ) n

/-- For any real-valued function `f : (Fin N → ℂ) → ℝ` with real Fréchet derivative
`wirtingerRealCLM g` at `w`, the canonical conjugate Wirtinger gradient
`Complex.conjWirtingerGrad (fun x ↦ (f x : ℂ)) w` equals `g`. -/
theorem conjWirtingerGrad_ofReal_eq_of_hasFDerivAt {N : ℕ}
    {f : (Fin N → ℂ) → ℝ} {g w : Fin N → ℂ}
    (hf : HasFDerivAt f (wirtingerRealCLM g) w) :
    Complex.conjWirtingerGrad (fun x ↦ (f x : ℂ)) w = g := by
  funext n
  rw [Complex.conjWirtingerGrad_apply, Complex.coordConjWirtingerDeriv_def]
  exact conjWirtingerDeriv_ofReal_single_eq hf n

/-- **Lemma 1 (Eq. (15))**: The canonical conjugate Wirtinger gradient of
`x ↦ (snrSignalTerm β_k G x R m : ℂ)` equals `wirtingerGradSignal β_k G w R m`. -/
theorem conjWirtingerGrad_snrSignalTerm {M N : ℕ} (β_k : ℝ) (G : Matrix (Fin M) (Fin N) ℂ)
    {R : Matrix (Fin N) (Fin N) ℂ} (hR : R.IsHermitian) (m : ℝ) (w : Fin N → ℂ) :
    Complex.conjWirtingerGrad (fun x : Fin N → ℂ ↦ (snrSignalTerm β_k G x R m : ℂ)) w =
      wirtingerGradSignal β_k G w R m :=
  conjWirtingerGrad_ofReal_eq_of_hasFDerivAt (hasFDerivAt_snrSignalTerm β_k G hR m w)

/-- **Lemma 1 (Eq. (16) repaired via Appendix C, Eq. (29))**: The canonical conjugate Wirtinger
gradient of `x ↦ (snrInterfTerm β_k G x R m σ₀ : ℂ)` equals `wirtingerGradInterf β_k G w R m σ₀`. -/
theorem conjWirtingerGrad_snrInterfTerm {M N : ℕ} (β_k : ℝ) (G : Matrix (Fin M) (Fin N) ℂ)
    {R : Matrix (Fin N) (Fin N) ℂ} (hR : R.IsHermitian) (m σ₀ : ℝ) (w : Fin N → ℂ) :
    Complex.conjWirtingerGrad (fun x : Fin N → ℂ ↦ (snrInterfTerm β_k G x R m σ₀ : ℂ)) w =
      wirtingerGradInterf β_k G w R m σ₀ :=
  conjWirtingerGrad_ofReal_eq_of_hasFDerivAt (hasFDerivAt_snrInterfTerm β_k G hR m σ₀ w)

/-- **Appendix C (Eq. (26))**: The canonical conjugate Wirtinger gradient of
`x ↦ (closedFormSNR (cascadedCovariance β_k G (Matrix.diagonal x) R m) σ₀ : ℂ)` equals
`wirtingerGradSNR β_k G w R m σ₀`. -/
theorem conjWirtingerGrad_closedFormSNR {M N : ℕ} (β_k : ℝ) (G : Matrix (Fin M) (Fin N) ℂ)
    {R : Matrix (Fin N) (Fin N) ℂ} (hR : R.IsHermitian) (m σ₀ : ℝ) (w : Fin N → ℂ)
    (hI : snrInterfTerm β_k G w R m σ₀ ≠ 0) :
    Complex.conjWirtingerGrad
        (fun x : Fin N → ℂ ↦
          (closedFormSNR (cascadedCovariance β_k G (Matrix.diagonal x) R m) σ₀ : ℂ)) w =
      wirtingerGradSNR β_k G w R m σ₀ :=
  conjWirtingerGrad_ofReal_eq_of_hasFDerivAt (hasFDerivAt_closedFormSNR_pbm β_k G hR m σ₀ w hI)

/-- **Lemma 1 (Eq. (17)) and Appendix C (Eq. (24))**: The canonical conjugate Wirtinger gradient
of the coverage probability
`x ↦ (coverageApprox L (closedFormSNR (cascadedCovariance β_k G (Matrix.diagonal x) R m) σ₀) T : ℂ)`
equals `wirtingerGradCoverage L β_k G w R m σ₀ T`. -/
theorem conjWirtingerGrad_coverageApprox {M N L : ℕ} (hL : 1 ≤ L) (β_k : ℝ)
    (G : Matrix (Fin M) (Fin N) ℂ) {R : Matrix (Fin N) (Fin N) ℂ} (hR : R.IsHermitian)
    (m σ₀ T : ℝ) (w : Fin N → ℂ)
    (hI : snrInterfTerm β_k G w R m σ₀ ≠ 0)
    (hγ : closedFormSNR (cascadedCovariance β_k G (Matrix.diagonal w) R m) σ₀ ≠ 0) :
    Complex.conjWirtingerGrad
        (fun x : Fin N → ℂ ↦
          (coverageApprox L
            (closedFormSNR (cascadedCovariance β_k G (Matrix.diagonal x) R m) σ₀) T : ℂ)) w =
      wirtingerGradCoverage L β_k G w R m σ₀ T :=
  conjWirtingerGrad_ofReal_eq_of_hasFDerivAt
    (hasFDerivAt_coverageApprox_pbm hL β_k G hR m σ₀ T w hI hγ)

/-- Real-phase gradient `∂P_c^k / ∂φ ∈ ℝ^N` of the coverage probability with respect to the phase
vector `φ : Fin N → ℝ`, obtained from the Wirtinger gradient via `2 Im(w_n^* (∂P_c^k / ∂w_n^*))`. -/
def realPhaseGradCoverage {M N : ℕ} (L : ℕ) (β_k : ℝ) (G : Matrix (Fin M) (Fin N) ℂ)
    (β φ : Fin N → ℝ) (R : Matrix (Fin N) (Fin N) ℂ) (m σ₀ T : ℝ) : Fin N → ℝ :=
  fun n ↦
    2 * (star (pbmDiag β φ n) * wirtingerGradCoverage L β_k G (pbmDiag β φ) R m σ₀ T n).im

lemma realPhaseGradCoverage_def {M N : ℕ} (L : ℕ) (β_k : ℝ) (G : Matrix (Fin M) (Fin N) ℂ)
    (β φ : Fin N → ℝ) (R : Matrix (Fin N) (Fin N) ℂ) (m σ₀ T : ℝ) :
    realPhaseGradCoverage L β_k G β φ R m σ₀ T = fun n ↦
      2 * (star (pbmDiag β φ n) * wirtingerGradCoverage L β_k G (pbmDiag β φ) R m σ₀ T n).im := rfl

/-- Real-linear functional `δ ↦ ∑_n d n * δ n` on `Fin N → ℝ`. -/
def realLinearCLM {N : ℕ} (d : Fin N → ℝ) : (Fin N → ℝ) →L[ℝ] ℝ :=
  ∑ n : Fin N,
    (d n) • ContinuousLinearMap.proj (R := ℝ) (ι := Fin N) (φ := fun _ ↦ ℝ) n

@[simp]
lemma realLinearCLM_apply {N : ℕ} (d δ : Fin N → ℝ) :
    realLinearCLM d δ = ∑ n : Fin N, d n * δ n := by
  rw [realLinearCLM, FunLike.coe_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  simp

/-- Exact Fréchet derivative of `φ ↦ pbmDiag β φ` with respect to real phases `φ : Fin N → ℝ`. -/
theorem hasFDerivAt_pbmDiag {N : ℕ} (β φ : Fin N → ℝ) :
    HasFDerivAt (fun ψ : Fin N → ℝ ↦ pbmDiag β ψ)
      (ContinuousLinearMap.pi fun n : Fin N ↦
        (Complex.I * pbmDiag β φ n) •
          Complex.ofRealCLM.comp
            (ContinuousLinearMap.proj (R := ℝ) (ι := Fin N) (φ := fun _ ↦ ℝ) n))
      φ := by
  rw [hasFDerivAt_pi]
  intro n
  have hproj_r : HasFDerivAt (fun ψ : Fin N → ℝ ↦ ψ n)
      (ContinuousLinearMap.proj (R := ℝ) (ι := Fin N) (φ := fun _ ↦ ℝ) n) φ :=
    ContinuousLinearMap.hasFDerivAt
      (ContinuousLinearMap.proj (R := ℝ) (ι := Fin N) (φ := fun _ ↦ ℝ) n)
  have hproj : HasFDerivAt (fun ψ : Fin N → ℝ ↦ (ψ n : ℂ))
      (Complex.ofRealCLM.comp
        (ContinuousLinearMap.proj (R := ℝ) (ι := Fin N) (φ := fun _ ↦ ℝ) n)) φ :=
    Complex.ofRealCLM.hasFDerivAt.comp φ hproj_r
  have hmulI : HasFDerivAt (fun ψ : Fin N → ℝ ↦ Complex.I * (ψ n : ℂ))
      (Complex.I • (Complex.ofRealCLM.comp
        (ContinuousLinearMap.proj (R := ℝ) (ι := Fin N) (φ := fun _ ↦ ℝ) n))) φ :=
    hproj.const_smul Complex.I
  have hexp : HasFDerivAt (fun ψ : Fin N → ℝ ↦ Complex.exp (Complex.I * (ψ n : ℂ)))
      (Complex.exp (Complex.I * (φ n : ℂ)) •
        (Complex.I • (Complex.ofRealCLM.comp
          (ContinuousLinearMap.proj (R := ℝ) (ι := Fin N) (φ := fun _ ↦ ℝ) n)))) φ :=
    (Complex.hasDerivAt_exp (Complex.I * (φ n : ℂ))).comp_hasFDerivAt φ hmulI
  have hfull := hexp.const_smul (Real.sqrt (β n) : ℂ)
  have heq_fn :
      ((Real.sqrt (β n) : ℂ) • fun ψ : Fin N → ℝ ↦ Complex.exp (Complex.I * (ψ n : ℂ))) =
        fun ψ : Fin N → ℝ ↦ pbmDiag β ψ n := by
    funext ψ
    rw [Pi.smul_apply, smul_eq_mul, pbmDiag_apply]
  rw [heq_fn] at hfull
  refine hfull.congr_fderiv ?_
  ext δ
  simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, Complex.ofRealCLM_apply, smul_eq_mul, pbmDiag_apply]
  ring

/-- Exact Fréchet derivative of `φ ↦ starRISCoverage L β_k G (pbmMatrix β φ) R m σ₀ T` with
respect to the real phase vector `φ : Fin N → ℝ`. -/
theorem hasFDerivAt_coverageApprox_phase {M N L : ℕ} (hL : 1 ≤ L) (β_k : ℝ)
    (G : Matrix (Fin M) (Fin N) ℂ) (β φ : Fin N → ℝ)
    {R : Matrix (Fin N) (Fin N) ℂ} (hR : R.IsHermitian) (m σ₀ T : ℝ)
    (hI : snrInterfTerm β_k G (pbmDiag β φ) R m σ₀ ≠ 0)
    (hγ : closedFormSNR (cascadedCovariance β_k G (pbmMatrix β φ) R m) σ₀ ≠ 0) :
    HasFDerivAt
      (fun ψ : Fin N → ℝ ↦
        starRISCoverage L β_k G (pbmMatrix β ψ) R m σ₀ T)
      (realLinearCLM (realPhaseGradCoverage L β_k G β φ R m σ₀ T)) φ := by
  have hγ' :
      closedFormSNR (cascadedCovariance β_k G (Matrix.diagonal (pbmDiag β φ)) R m) σ₀ ≠ 0 := by
    simpa only [pbmMatrix_def] using hγ
  have hw := hasFDerivAt_coverageApprox_pbm hL β_k G hR m σ₀ T (pbmDiag β φ) hI hγ'
  have hc := hw.comp φ (hasFDerivAt_pbmDiag β φ)
  have heq_fn :
      ((fun x : Fin N → ℂ ↦
          coverageApprox L
            (closedFormSNR (cascadedCovariance β_k G (Matrix.diagonal x) R m) σ₀) T) ∘
        fun ψ : Fin N → ℝ ↦ pbmDiag β ψ) =
      fun ψ : Fin N → ℝ ↦ starRISCoverage L β_k G (pbmMatrix β ψ) R m σ₀ T := by
    funext ψ
    rw [Function.comp_apply, starRISCoverage_def, pbmMatrix_def]
  rw [heq_fn] at hc
  refine hc.congr_fderiv ?_
  ext δ
  rw [realLinearCLM_apply, ContinuousLinearMap.comp_apply, wirtingerRealCLM_apply,
    realPhaseGradCoverage_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  simp only [ContinuousLinearMap.pi_apply, FunLike.coe_smul, Pi.smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, Complex.ofRealCLM_apply,
    smul_eq_mul]
  have him :
      (star (Complex.I * pbmDiag β φ n * (δ n : ℂ)) *
        wirtingerGradCoverage L β_k G (pbmDiag β φ) R m σ₀ T n).re =
      δ n * (star (pbmDiag β φ n) *
        wirtingerGradCoverage L β_k G (pbmDiag β φ) R m σ₀ T n).im := by
    have hmul : star (Complex.I * pbmDiag β φ n * (δ n : ℂ)) *
        wirtingerGradCoverage L β_k G (pbmDiag β φ) R m σ₀ T n =
        (δ n : ℂ) * (-Complex.I * (star (pbmDiag β φ n) *
          wirtingerGradCoverage L β_k G (pbmDiag β φ) R m σ₀ T n)) := by
      rw [star_mul, star_mul, Complex.star_def, Complex.conj_I, Complex.conj_ofReal]
      ring
    rw [hmul, Complex.re_ofReal_mul]
    simp only [Complex.mul_re, Complex.neg_re, Complex.I_re, neg_zero, zero_mul, Complex.neg_im,
      Complex.I_im]
    ring
  rw [him]
  ring

end Papers.arxiv_2205_15710
