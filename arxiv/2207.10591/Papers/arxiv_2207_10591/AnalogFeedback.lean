module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mahdi Barzegar Khalilsarai, Yi Song, Tianyu
   Yang, Giuseppe Caire, "FDD Massive MIMO Channel Training Optimal Rate Distortion Bounds and
   the Efficiency of one-shot Schemes", arXiv:2207.10591 (v1), https://arxiv.org/abs/2207.10591.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_10591.PilotObservability

import PaperLib.Analysis.Matrix.Loewner.Basic

/-!
# Analog Feedback Channel Estimation and Quality Scaling Exponent Dichotomy

This module formalizes the analog feedback (AF) uplink channel-estimation strategy and its
high-SNR quality scaling exponent (QSE) dichotomy under standard Lean axioms, together with
the linear MMSE QSE dichotomy under wideband isotropic and OFDM pilot ensembles.

## Main declarations

* **Analog feedback signal & MMSE distortion**: `afPilotAutocorr`, `afFeedbackCov`,
  `afEstimate`, `afDistortion`, `afDistortion_nonneg`, `afDistortion_le_trace`,
  `IsValidAFSpreading`, and `isValidAFSpreading_iff_diag`.
* **Woodbury spectral formula & MMSE dominance**: `afGramMatrix`, `afGramMatrix_posSemidef`,
  `afDistortion_eq_trace_diagonal_mul_inv`, `afDistortion_sandwich`,
  `afGramMatrix_le_mmseGramMatrix`, and `mmseDistortion_le_afDistortion`.
* **Rank-deficient converse & explicit spreading achievability**:
  `afDistortion_bounds_of_lt_min`, `afDistortion_scaling_of_lt_min`, `afDirectionMatrix`,
  `afSpreadingMatrix`, `isValidAFSpreading_afSpreadingMatrix`, and
  `afDistortion_scaling_of_posDef`.
* **QSE dichotomy theorems**: `afQSE`, `mmseQSE`, `thm_af_distortion_modified`,
  `thm_af_distortion_modified_ofdm`, `thm_mmse_qse_dichotomy`, and
  `thm_mmse_qse_dichotomy_ofdm`.

## Source correspondence

Formalizes Section `\label{sec:analog_feedback}` (equations `(29)`–`(34)` and
Theorem `\label{thm:af_distortion_modified}`) and Appendix `\label{app:af_thm_proof_modified}`
(equations `(51)`–`(60)`) in `main-one-col.tex`
(`arXiv:2207.10591v1`), as well as the linear MMSE QSE dichotomy from
Appendix `\label{app:rate_asymp_thm_proof}` (Part I).

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped Matrix ComplexOrder MatrixOrder ENNReal

namespace Papers.arxiv_2207_10591

/-! ### 1. Analog feedback autocorrelation, MMSE estimator, and power normalization -/

/-- Autocorrelation matrix
`R_{y^{tr}} = Xtrᴴ * (SigmaH + μ * μᴴ) * Xtr + 1` of the received downlink training vector. -/
@[expose]
def afPilotAutocorr {n β_tr : ℕ} (μ : Fin n → ℂ) (SigmaH : Matrix (Fin n) (Fin n) ℂ)
    (Xtr : Matrix (Fin n) (Fin β_tr) ℂ) : Matrix (Fin β_tr) (Fin β_tr) ℂ :=
  Xtrᴴ * (SigmaH + Matrix.vecMulVec μ (star μ)) * Xtr + 1

/-- Definitional expansion of `afPilotAutocorr`. -/
theorem afPilotAutocorr_def {n β_tr : ℕ} (μ : Fin n → ℂ) (SigmaH : Matrix (Fin n) (Fin n) ℂ)
    (Xtr : Matrix (Fin n) (Fin β_tr) ℂ) :
    afPilotAutocorr μ SigmaH Xtr = Xtrᴴ * (SigmaH + Matrix.vecMulVec μ (star μ)) * Xtr + 1 := rfl

/-- Covariance matrix
`Sigma_{y^{af}} = Psiᴴ * Xtrᴴ * SigmaH * Xtr * Psi + Psiᴴ * Psi + 1` of the received uplink
analog feedback vector `y^{af} = y^{tr} * Psi + z^{ul}`. -/
@[expose]
def afFeedbackCov {n β_tr β_fb : ℕ} (SigmaH : Matrix (Fin n) (Fin n) ℂ)
    (Xtr : Matrix (Fin n) (Fin β_tr) ℂ) (Psi : Matrix (Fin β_tr) (Fin β_fb) ℂ) :
    Matrix (Fin β_fb) (Fin β_fb) ℂ :=
  Psiᴴ * Xtrᴴ * SigmaH * Xtr * Psi + Psiᴴ * Psi + 1

/-- Definitional expansion of `afFeedbackCov`. -/
theorem afFeedbackCov_def {n β_tr β_fb : ℕ} (SigmaH : Matrix (Fin n) (Fin n) ℂ)
    (Xtr : Matrix (Fin n) (Fin β_tr) ℂ) (Psi : Matrix (Fin β_tr) (Fin β_fb) ℂ) :
    afFeedbackCov SigmaH Xtr Psi = Psiᴴ * Xtrᴴ * SigmaH * Xtr * Psi + Psiᴴ * Psi + 1 := rfl

/-- Linear MMSE channel estimator at the BS from the analog feedback vector `yaf`:
`μ + SigmaH * Xtr * Psi * (afFeedbackCov SigmaH Xtr Psi)⁻¹ *ᵥ (star yaf - Psiᴴ *ᵥ (Xtrᴴ *ᵥ μ))`.
-/
@[expose]
def afEstimate {n β_tr β_fb : ℕ} (μ : Fin n → ℂ) (SigmaH : Matrix (Fin n) (Fin n) ℂ)
    (Xtr : Matrix (Fin n) (Fin β_tr) ℂ) (Psi : Matrix (Fin β_tr) (Fin β_fb) ℂ)
    (yaf : Fin β_fb → ℂ) : Fin n → ℂ :=
  μ + (SigmaH * Xtr * Psi * (afFeedbackCov SigmaH Xtr Psi)⁻¹) *ᵥ
    (star yaf - Psiᴴ *ᵥ (Xtrᴴ *ᵥ μ))

/-- Definitional expansion of `afEstimate`. -/
theorem afEstimate_def {n β_tr β_fb : ℕ} (μ : Fin n → ℂ) (SigmaH : Matrix (Fin n) (Fin n) ℂ)
    (Xtr : Matrix (Fin n) (Fin β_tr) ℂ) (Psi : Matrix (Fin β_tr) (Fin β_fb) ℂ)
    (yaf : Fin β_fb → ℂ) :
    afEstimate μ SigmaH Xtr Psi yaf =
      μ + (SigmaH * Xtr * Psi * (afFeedbackCov SigmaH Xtr Psi)⁻¹) *ᵥ
        (star yaf - Psiᴴ *ᵥ (Xtrᴴ *ᵥ μ)) := rfl

/-- Mean-squared channel estimation error achieved by analog feedback:
`Tr (SigmaH - SigmaH * Xtr * Psi * (afFeedbackCov SigmaH Xtr Psi)⁻¹ * Psiᴴ * Xtrᴴ * SigmaH)`. -/
@[expose]
def afDistortion {n β_tr β_fb : ℕ} (SigmaH : Matrix (Fin n) (Fin n) ℂ)
    (Xtr : Matrix (Fin n) (Fin β_tr) ℂ) (Psi : Matrix (Fin β_tr) (Fin β_fb) ℂ) : ℝ :=
  (SigmaH - SigmaH * Xtr * Psi * (afFeedbackCov SigmaH Xtr Psi)⁻¹ * Psiᴴ * Xtrᴴ * SigmaH).trace.re

/-- Definitional expansion of `afDistortion`. -/
theorem afDistortion_def {n β_tr β_fb : ℕ} (SigmaH : Matrix (Fin n) (Fin n) ℂ)
    (Xtr : Matrix (Fin n) (Fin β_tr) ℂ) (Psi : Matrix (Fin β_tr) (Fin β_fb) ℂ) :
    afDistortion SigmaH Xtr Psi =
      (SigmaH -
        SigmaH * Xtr * Psi * (afFeedbackCov SigmaH Xtr Psi)⁻¹ * Psiᴴ * Xtrᴴ * SigmaH).trace.re :=
  rfl

/-- Per-channel-use uplink transmit power constraint on the analog feedback spreading matrix
`Psi : Matrix (Fin β_tr) (Fin β_fb) ℂ`: every column `ψ_j` satisfies
`ψ_jᴴ * R_{y^{tr}} * ψ_j = M * κ * snrDL`. -/
@[expose]
def IsValidAFSpreading {n β_tr β_fb : ℕ} (M : ℕ) (κ snrDL : ℝ) (μ : Fin n → ℂ)
    (SigmaH : Matrix (Fin n) (Fin n) ℂ) (Xtr : Matrix (Fin n) (Fin β_tr) ℂ)
    (Psi : Matrix (Fin β_tr) (Fin β_fb) ℂ) : Prop :=
  ∀ j : Fin β_fb,
    (star (Psi.col j) ⬝ᵥ afPilotAutocorr μ SigmaH Xtr *ᵥ Psi.col j).re = (M : ℝ) * κ * snrDL

/-- Definitional expansion of `IsValidAFSpreading`. -/
theorem isValidAFSpreading_def {n β_tr β_fb : ℕ} (M : ℕ) (κ snrDL : ℝ) (μ : Fin n → ℂ)
    (SigmaH : Matrix (Fin n) (Fin n) ℂ) (Xtr : Matrix (Fin n) (Fin β_tr) ℂ)
    (Psi : Matrix (Fin β_tr) (Fin β_fb) ℂ) :
    IsValidAFSpreading M κ snrDL μ SigmaH Xtr Psi ↔
      ∀ j : Fin β_fb,
        (star (Psi.col j) ⬝ᵥ afPilotAutocorr μ SigmaH Xtr *ᵥ Psi.col j).re =
          (M : ℝ) * κ * snrDL :=
  Iff.rfl

private lemma conjTranspose_mul_mul_diag {m k : ℕ} (A : Matrix (Fin m) (Fin k) ℂ)
    (R : Matrix (Fin m) (Fin m) ℂ) (j : Fin k) :
    (Aᴴ * R * A) j j = star (A.col j) ⬝ᵥ R *ᵥ A.col j := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, dotProduct, Matrix.mulVec,
    Matrix.col_apply, Pi.star_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  ring

/-- Diagonal matrix characterization of `IsValidAFSpreading`. -/
@[simp]
theorem isValidAFSpreading_iff_diag {n β_tr β_fb : ℕ} (M : ℕ) (κ snrDL : ℝ) (μ : Fin n → ℂ)
    (SigmaH : Matrix (Fin n) (Fin n) ℂ) (Xtr : Matrix (Fin n) (Fin β_tr) ℂ)
    (Psi : Matrix (Fin β_tr) (Fin β_fb) ℂ) :
    IsValidAFSpreading M κ snrDL μ SigmaH Xtr Psi ↔
      ∀ j : Fin β_fb,
        ((Psiᴴ * afPilotAutocorr μ SigmaH Xtr * Psi) j j).re = (M : ℝ) * κ * snrDL := by
  rw [isValidAFSpreading_def]
  refine forall_congr' fun j ↦ ?_
  rw [conjTranspose_mul_mul_diag]

private lemma posDef_conjTranspose_mul_self_add_one {m k : ℕ}
    (Psi : Matrix (Fin m) (Fin k) ℂ) :
    (Psiᴴ * Psi + (1 : Matrix (Fin k) (Fin k) ℂ)).PosDef := by
  rw [add_comm]
  exact (Matrix.PosDef.one (n := Fin k) (R := ℂ)).add_posSemidef
    (Matrix.posSemidef_conjTranspose_mul_self Psi)

/-- For any positive-semidefinite channel covariance `SigmaH`, the analog feedback covariance
matrix `afFeedbackCov SigmaH Xtr Psi` is positive definite. -/
theorem afFeedbackCov_posDef {n β_tr β_fb : ℕ} {SigmaH : Matrix (Fin n) (Fin n) ℂ}
    (hSigma : SigmaH.PosSemidef) (Xtr : Matrix (Fin n) (Fin β_tr) ℂ)
    (Psi : Matrix (Fin β_tr) (Fin β_fb) ℂ) :
    (afFeedbackCov SigmaH Xtr Psi).PosDef := by
  rw [afFeedbackCov_def, add_assoc]
  have h1 : (Psiᴴ * Xtrᴴ * SigmaH * Xtr * Psi).PosSemidef := by
    simpa only [Matrix.conjTranspose_mul, Matrix.mul_assoc] using
      hSigma.conjTranspose_mul_mul_same (Xtr * Psi)
  rw [add_comm]
  exact (posDef_conjTranspose_mul_self_add_one Psi).add_posSemidef h1

private lemma af_woodbury_inv {m r : ℕ} {Q : Matrix (Fin m) (Fin m) ℂ} (hQ : Q.PosDef)
    (A : Matrix (Fin m) (Fin r) ℂ) :
    (Q + A * Aᴴ)⁻¹ = Q⁻¹ - Q⁻¹ * A * (1 + Aᴴ * Q⁻¹ * A)⁻¹ * Aᴴ * Q⁻¹ := by
  let G := Aᴴ * Q⁻¹ * A
  have h1G : ((1 : Matrix (Fin r) (Fin r) ℂ) + G).PosDef :=
    (Matrix.PosDef.one (n := Fin r) (R := ℂ)).add_posSemidef
      (hQ.inv.posSemidef.conjTranspose_mul_mul_same A)
  refine Matrix.inv_eq_right_inv ?_
  let _ : Invertible Q := hQ.isUnit.invertible
  let _ : Invertible (1 + G) := h1G.isUnit.invertible
  have h1G_eq : (1 + G) * (1 + G)⁻¹ = 1 := Matrix.mul_inv_of_invertible (1 + G)
  have hG_mul : G * (1 + G)⁻¹ = 1 - (1 + G)⁻¹ := by
    rw [Matrix.add_mul, Matrix.one_mul, add_comm] at h1G_eq; exact eq_sub_of_add_eq h1G_eq
  calc
    (Q + A * Aᴴ) * (Q⁻¹ - Q⁻¹ * A * (1 + G)⁻¹ * Aᴴ * Q⁻¹)
        = Q * Q⁻¹ + A * Aᴴ * Q⁻¹ - Q * (Q⁻¹ * A * (1 + G)⁻¹ * Aᴴ * Q⁻¹) -
            A * Aᴴ * (Q⁻¹ * A * (1 + G)⁻¹ * Aᴴ * Q⁻¹) := by
            simp only [Matrix.mul_sub, Matrix.add_mul]; abel
    _ = 1 + A * Aᴴ * Q⁻¹ - A * (1 + G)⁻¹ * Aᴴ * Q⁻¹ - A * (G * (1 + G)⁻¹) * Aᴴ * Q⁻¹ := by
            rw [Matrix.mul_inv_of_invertible]
            have h1 : Q * (Q⁻¹ * A * (1 + G)⁻¹ * Aᴴ * Q⁻¹) = A * (1 + G)⁻¹ * Aᴴ * Q⁻¹ := by
              simp only [← Matrix.mul_assoc, Matrix.mul_inv_of_invertible, Matrix.one_mul]
            have h2 : A * Aᴴ * (Q⁻¹ * A * (1 + G)⁻¹ * Aᴴ * Q⁻¹) =
                A * (G * (1 + G)⁻¹) * Aᴴ * Q⁻¹ := by simp only [G, Matrix.mul_assoc]
            rw [h1, h2]
    _ = 1 := by rw [hG_mul, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, Matrix.sub_mul]; abel

private lemma af_woodbury_quad {m r : ℕ} {Q : Matrix (Fin m) (Fin m) ℂ} (hQ : Q.PosDef)
    (A : Matrix (Fin m) (Fin r) ℂ) :
    Aᴴ * (Q + A * Aᴴ)⁻¹ * A = 1 - (1 + Aᴴ * Q⁻¹ * A)⁻¹ := by
  let G := Aᴴ * Q⁻¹ * A
  have h1G : ((1 : Matrix (Fin r) (Fin r) ℂ) + G).PosDef :=
    (Matrix.PosDef.one (n := Fin r) (R := ℂ)).add_posSemidef
      (hQ.inv.posSemidef.conjTranspose_mul_mul_same A)
  let _ : Invertible (1 + G) := h1G.isUnit.invertible
  have hinvG : (1 + G)⁻¹ * G = 1 - (1 + G)⁻¹ := by
    have h := Matrix.inv_mul_of_invertible (1 + G)
    rw [Matrix.mul_add, Matrix.mul_one] at h; exact eq_sub_of_add_eq' h
  have hGinv : G * (1 + G)⁻¹ = 1 - (1 + G)⁻¹ := by
    have h := Matrix.mul_inv_of_invertible (1 + G)
    rw [Matrix.add_mul, Matrix.one_mul, add_comm] at h; exact eq_sub_of_add_eq h
  rw [af_woodbury_inv hQ A]
  calc
    Aᴴ * (Q⁻¹ - Q⁻¹ * A * (1 + G)⁻¹ * Aᴴ * Q⁻¹) * A
        = G - G * (1 + G)⁻¹ * G := by
            simp only [G, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    _ = (1 + G)⁻¹ * G := by rw [hGinv, Matrix.sub_mul, Matrix.one_mul, sub_sub_cancel]
    _ = 1 - (1 + G)⁻¹ := hinvG

private lemma diagonal_ofReal_conjTranspose' {r : ℕ} (f : Fin r → ℝ) :
    (Matrix.diagonal fun i ↦ (f i : ℂ))ᴴ = Matrix.diagonal fun i ↦ (f i : ℂ) := by
  rw [Matrix.diagonal_conjTranspose]; congr 1; funext i; exact Complex.conj_ofReal (f i)

private lemma exists_sqrt_factor_posSemidef {n : ℕ} {SigmaH : Matrix (Fin n) (Fin n) ℂ}
    (hSigma : SigmaH.PosSemidef) :
    ∃ B : Matrix (Fin n) (Fin n) ℂ, SigmaH = B * Bᴴ := by
  let U : Matrix (Fin n) (Fin n) ℂ :=
    (hSigma.isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ)
  let Dsqrt : Matrix (Fin n) (Fin n) ℂ :=
    Matrix.diagonal fun i ↦ (Real.sqrt (hSigma.isHermitian.eigenvalues i) : ℂ)
  refine ⟨U * Dsqrt, ?_⟩
  have hDsqrt_sq :
      Dsqrt * Dsqrt = Matrix.diagonal fun i ↦ (hSigma.isHermitian.eigenvalues i : ℂ) := by
    rw [Matrix.diagonal_mul_diagonal]; congr 1; funext i
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hSigma.eigenvalues_nonneg i)]
  calc
    SigmaH = U * Matrix.diagonal (fun i ↦ (hSigma.isHermitian.eigenvalues i : ℂ)) * Uᴴ :=
      hSigma.isHermitian.spectral_theorem
    _ = (U * Dsqrt) * (U * Dsqrt)ᴴ := by
          rw [← hDsqrt_sq, Matrix.conjTranspose_mul, diagonal_ofReal_conjTranspose']
          simp only [Dsqrt, Matrix.mul_assoc]

private lemma afDistortion_woodbury_factor {n m β_tr β_fb : ℕ}
    {SigmaH : Matrix (Fin n) (Fin n) ℂ} (B : Matrix (Fin n) (Fin m) ℂ) (hB : SigmaH = B * Bᴴ)
    (Xtr : Matrix (Fin n) (Fin β_tr) ℂ) (Psi : Matrix (Fin β_tr) (Fin β_fb) ℂ) :
    let Q : Matrix (Fin β_fb) (Fin β_fb) ℂ := Psiᴴ * Psi + 1
    let A : Matrix (Fin β_fb) (Fin m) ℂ := Psiᴴ * Xtrᴴ * B
    SigmaH - SigmaH * Xtr * Psi * (afFeedbackCov SigmaH Xtr Psi)⁻¹ * Psiᴴ * Xtrᴴ * SigmaH =
      B * (1 + Aᴴ * Q⁻¹ * A)⁻¹ * Bᴴ := by
  intro Q A
  have hQ : Q.PosDef := posDef_conjTranspose_mul_self_add_one Psi
  have hcov : afFeedbackCov SigmaH Xtr Psi = Q + A * Aᴴ := by
    rw [afFeedbackCov_def, hB, add_assoc]
    rw [add_comm (Psiᴴ * Xtrᴴ * (B * Bᴴ) * Xtr * Psi) (Psiᴴ * Psi + 1)]
    simp only [A, Q, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  have hmid :
      SigmaH * Xtr * Psi * (Q + A * Aᴴ)⁻¹ * Psiᴴ * Xtrᴴ * SigmaH =
        B * (Aᴴ * (Q + A * Aᴴ)⁻¹ * A) * Bᴴ := by
    rw [hB]
    simp only [A, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [hcov]
  calc
    SigmaH - SigmaH * Xtr * Psi * (Q + A * Aᴴ)⁻¹ * Psiᴴ * Xtrᴴ * SigmaH
        = B * Bᴴ - B * (Aᴴ * (Q + A * Aᴴ)⁻¹ * A) * Bᴴ := by rw [hmid]; nth_rw 1 [hB]
    _ = B * (1 - Aᴴ * (Q + A * Aᴴ)⁻¹ * A) * Bᴴ := by
          rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
    _ = B * (1 + Aᴴ * Q⁻¹ * A)⁻¹ * Bᴴ := by rw [af_woodbury_quad hQ A, sub_sub_cancel]

/-- Nonnegativity of `afDistortion` whenever `SigmaH.PosSemidef`. -/
theorem afDistortion_nonneg {n β_tr β_fb : ℕ} {SigmaH : Matrix (Fin n) (Fin n) ℂ}
    (hSigma : SigmaH.PosSemidef) (Xtr : Matrix (Fin n) (Fin β_tr) ℂ)
    (Psi : Matrix (Fin β_tr) (Fin β_fb) ℂ) :
    0 ≤ afDistortion SigmaH Xtr Psi := by
  obtain ⟨B, hB⟩ := exists_sqrt_factor_posSemidef hSigma
  have hQ := posDef_conjTranspose_mul_self_add_one Psi
  let A : Matrix (Fin β_fb) (Fin n) ℂ := Psiᴴ * Xtrᴴ * B
  have h1G : ((1 : Matrix (Fin n) (Fin n) ℂ) + Aᴴ * (Psiᴴ * Psi + 1)⁻¹ * A).PosDef :=
    (Matrix.PosDef.one (n := Fin n) (R := ℂ)).add_posSemidef
      (hQ.inv.posSemidef.conjTranspose_mul_mul_same A)
  rw [afDistortion_def, afDistortion_woodbury_factor B hB Xtr Psi]
  exact (Complex.nonneg_iff.mp (h1G.inv.posSemidef.mul_mul_conjTranspose_same B).trace_nonneg).1

/-- Upper bound `afDistortion SigmaH Xtr Psi ≤ SigmaH.trace.re` whenever `SigmaH.PosSemidef`. -/
theorem afDistortion_le_trace {n β_tr β_fb : ℕ} {SigmaH : Matrix (Fin n) (Fin n) ℂ}
    (hSigma : SigmaH.PosSemidef) (Xtr : Matrix (Fin n) (Fin β_tr) ℂ)
    (Psi : Matrix (Fin β_tr) (Fin β_fb) ℂ) :
    afDistortion SigmaH Xtr Psi ≤ SigmaH.trace.re := by
  have hSyaf_inv : (afFeedbackCov SigmaH Xtr Psi)⁻¹.PosSemidef :=
    (afFeedbackCov_posDef hSigma Xtr Psi).inv.posSemidef
  have hquad_eq :
      SigmaH * Xtr * Psi * (afFeedbackCov SigmaH Xtr Psi)⁻¹ * Psiᴴ * Xtrᴴ * SigmaH =
        (SigmaH * Xtr * Psi) * (afFeedbackCov SigmaH Xtr Psi)⁻¹ * (SigmaH * Xtr * Psi)ᴴ := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hSigma.isHermitian.eq]
    simp only [Matrix.mul_assoc]
  rw [afDistortion_def, hquad_eq, Matrix.trace_sub, Complex.sub_re, sub_le_self_iff]
  exact (Complex.nonneg_iff.mp
    (hSyaf_inv.mul_mul_conjTranspose_same (SigmaH * Xtr * Psi)).trace_nonneg).1

/-! ### 2. Woodbury spectral representation and MMSE dominance -/

/-- Effective whitened analog-feedback Gram matrix
`G_{af} = D^{1/2} * Uhᴴ * Xtr * Psi * (Psiᴴ * Psi + 1)⁻¹ * Psiᴴ * Xtrᴴ * Uh * D^{1/2}`. -/
@[expose]
def afGramMatrix {n r β_tr β_fb : ℕ} (lam : Fin r → ℝ) (Uh : Matrix (Fin n) (Fin r) ℂ)
    (Xtr : Matrix (Fin n) (Fin β_tr) ℂ) (Psi : Matrix (Fin β_tr) (Fin β_fb) ℂ) :
    Matrix (Fin r) (Fin r) ℂ :=
  let Dsqrt : Matrix (Fin r) (Fin r) ℂ := Matrix.diagonal fun i ↦ (Real.sqrt (lam i) : ℂ)
  Dsqrt * (Uhᴴ * Xtr * Psi * (Psiᴴ * Psi + 1)⁻¹ * Psiᴴ * Xtrᴴ * Uh) * Dsqrt

/-- Definitional expansion of `afGramMatrix`. -/
theorem afGramMatrix_def {n r β_tr β_fb : ℕ} (lam : Fin r → ℝ) (Uh : Matrix (Fin n) (Fin r) ℂ)
    (Xtr : Matrix (Fin n) (Fin β_tr) ℂ) (Psi : Matrix (Fin β_tr) (Fin β_fb) ℂ) :
    afGramMatrix lam Uh Xtr Psi =
      (Matrix.diagonal fun i ↦ (Real.sqrt (lam i) : ℂ)) *
        (Uhᴴ * Xtr * Psi * (Psiᴴ * Psi + 1)⁻¹ * Psiᴴ * Xtrᴴ * Uh) *
        (Matrix.diagonal fun i ↦ (Real.sqrt (lam i) : ℂ)) :=
  rfl

/-- `afGramMatrix lam Uh Xtr Psi` is always positive semidefinite. -/
theorem afGramMatrix_posSemidef {n r β_tr β_fb : ℕ} (lam : Fin r → ℝ)
    (Uh : Matrix (Fin n) (Fin r) ℂ) (Xtr : Matrix (Fin n) (Fin β_tr) ℂ)
    (Psi : Matrix (Fin β_tr) (Fin β_fb) ℂ) :
    (afGramMatrix lam Uh Xtr Psi).PosSemidef := by
  let Dsqrt : Matrix (Fin r) (Fin r) ℂ := Matrix.diagonal fun i ↦ (Real.sqrt (lam i) : ℂ)
  let A : Matrix (Fin β_fb) (Fin r) ℂ := Psiᴴ * Xtrᴴ * Uh * Dsqrt
  have hA : Aᴴ * (Psiᴴ * Psi + 1)⁻¹ * A = afGramMatrix lam Uh Xtr Psi := by
    rw [afGramMatrix_def]
    simp only [A, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      diagonal_ofReal_conjTranspose', Dsqrt, Matrix.mul_assoc]
  rw [← hA]
  exact (posDef_conjTranspose_mul_self_add_one Psi).inv.posSemidef.conjTranspose_mul_mul_same A

/-- Woodbury spectral representation of analog feedback distortion: when `Uhᴴ * Uh = 1`,
`∀ i, 0 < lam i`, and `SigmaH = Uh * diagonal lam * Uhᴴ`,
`afDistortion SigmaH Xtr Psi = (diagonal lam * (1 + afGramMatrix lam Uh Xtr Psi)⁻¹).trace.re`. -/
theorem afDistortion_eq_trace_diagonal_mul_inv {n r β_tr β_fb : ℕ} {lam : Fin r → ℝ}
    {Uh : Matrix (Fin n) (Fin r) ℂ} (hUh : Uhᴴ * Uh = 1) (hlam : ∀ i, 0 < lam i)
    {SigmaH : Matrix (Fin n) (Fin n) ℂ}
    (hSigma : SigmaH = Uh * Matrix.diagonal (fun i ↦ (lam i : ℂ)) * Uhᴴ)
    (Xtr : Matrix (Fin n) (Fin β_tr) ℂ) (Psi : Matrix (Fin β_tr) (Fin β_fb) ℂ) :
    afDistortion SigmaH Xtr Psi =
      (Matrix.diagonal (fun i ↦ (lam i : ℂ)) *
        (1 + afGramMatrix lam Uh Xtr Psi)⁻¹).trace.re := by
  let Dsqrt : Matrix (Fin r) (Fin r) ℂ := Matrix.diagonal fun i ↦ (Real.sqrt (lam i) : ℂ)
  let Ufull : Matrix (Fin n) (Fin r) ℂ := Uh * Dsqrt
  have hDsqrt_conj : Dsqrtᴴ = Dsqrt := diagonal_ofReal_conjTranspose' _
  have hDsqrt_sq : Dsqrt * Dsqrt = Matrix.diagonal fun i ↦ (lam i : ℂ) := by
    rw [Matrix.diagonal_mul_diagonal]; congr 1; funext i
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hlam i).le]
  have hSigma_eq : SigmaH = Ufull * Ufullᴴ := by
    rw [hSigma, ← hDsqrt_sq]
    simp only [Ufull, Matrix.conjTranspose_mul, hDsqrt_conj, Matrix.mul_assoc]
  have hAA : (Psiᴴ * Xtrᴴ * Ufull)ᴴ * (Psiᴴ * Psi + 1)⁻¹ * (Psiᴴ * Xtrᴴ * Ufull) =
      afGramMatrix lam Uh Xtr Psi := by
    rw [afGramMatrix_def]
    simp only [Ufull, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hDsqrt_conj, Dsqrt, Matrix.mul_assoc]
  rw [afDistortion_def, afDistortion_woodbury_factor Ufull hSigma_eq Xtr Psi, hAA]
  congr 1
  calc
    (Ufull * (1 + afGramMatrix lam Uh Xtr Psi)⁻¹ * Ufullᴴ).trace
        = (Ufullᴴ * (Ufull * (1 + afGramMatrix lam Uh Xtr Psi)⁻¹)).trace :=
            Matrix.trace_mul_comm _ Ufullᴴ
    _ = (Matrix.diagonal (fun i ↦ (lam i : ℂ)) * (1 + afGramMatrix lam Uh Xtr Psi)⁻¹).trace := by
          have hU : Ufullᴴ * Ufull = Matrix.diagonal fun i ↦ (lam i : ℂ) := by
            calc
              Ufullᴴ * Ufull = Dsqrt * (Uhᴴ * Uh) * Dsqrt := by
                  simp only [Ufull, Matrix.conjTranspose_mul, hDsqrt_conj, Matrix.mul_assoc]
              _ = Matrix.diagonal fun i ↦ (lam i : ℂ) := by rw [hUh, Matrix.mul_one, hDsqrt_sq]
          rw [← Matrix.mul_assoc, hU]

/-- Two-sided eigenvalue sandwich for analog feedback distortion when `0 < r`:
`lamMin * mmseUnitTrace (afGramMatrix lam Uh Xtr Psi) ≤ afDistortion SigmaH Xtr Psi` and
`afDistortion SigmaH Xtr Psi ≤ lamMax * mmseUnitTrace (afGramMatrix lam Uh Xtr Psi)`. -/
theorem afDistortion_sandwich {n r β_tr β_fb : ℕ} (hr : 0 < r) {lam : Fin r → ℝ}
    {Uh : Matrix (Fin n) (Fin r) ℂ} (hUh : Uhᴴ * Uh = 1) (hlam : ∀ i, 0 < lam i)
    {SigmaH : Matrix (Fin n) (Fin n) ℂ}
    (hSigma : SigmaH = Uh * Matrix.diagonal (fun i ↦ (lam i : ℂ)) * Uhᴴ)
    (Xtr : Matrix (Fin n) (Fin β_tr) ℂ) (Psi : Matrix (Fin β_tr) (Fin β_fb) ℂ) :
    let _ : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
    let lamMin := Finset.univ.inf' Finset.univ_nonempty lam
    let lamMax := Finset.univ.sup' Finset.univ_nonempty lam
    lamMin * mmseUnitTrace (afGramMatrix lam Uh Xtr Psi) ≤ afDistortion SigmaH Xtr Psi ∧
      afDistortion SigmaH Xtr Psi ≤ lamMax * mmseUnitTrace (afGramMatrix lam Uh Xtr Psi) := by
  let _ : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  dsimp only
  have h1G : ((1 : Matrix (Fin r) (Fin r) ℂ) + afGramMatrix lam Uh Xtr Psi).PosDef :=
    (Matrix.PosDef.one (n := Fin r) (R := ℂ)).add_posSemidef
      (afGramMatrix_posSemidef lam Uh Xtr Psi)
  have hdiag_nonneg : ∀ i : Fin r, 0 ≤ (((1 + afGramMatrix lam Uh Xtr Psi)⁻¹) i i).re :=
    fun i ↦ (Complex.nonneg_iff.mp h1G.inv.posSemidef.diag_nonneg).1
  rw [afDistortion_eq_trace_diagonal_mul_inv hUh hlam hSigma Xtr Psi,
    mmseUnitTrace_def, Matrix.trace, Complex.re_sum, Matrix.trace, Complex.re_sum,
    Finset.mul_sum, Finset.mul_sum]
  refine ⟨Finset.sum_le_sum fun i _ ↦ ?_, Finset.sum_le_sum fun i _ ↦ ?_⟩ <;>
    simp only [Matrix.diag_apply, Matrix.diagonal_mul, Complex.re_ofReal_mul]
  · exact mul_le_mul_of_nonneg_right (Finset.inf'_le lam (Finset.mem_univ i)) (hdiag_nonneg i)
  · exact mul_le_mul_of_nonneg_right (Finset.le_sup' lam (Finset.mem_univ i)) (hdiag_nonneg i)

private lemma one_sub_mul_inv_conjTranspose_eq_inv_one_add {m k : ℕ}
    (Psi : Matrix (Fin m) (Fin k) ℂ) :
    (1 : Matrix (Fin m) (Fin m) ℂ) - Psi * (Psiᴴ * Psi + 1)⁻¹ * Psiᴴ =
      (1 + Psi * Psiᴴ)⁻¹ := by
  have h1PP : ((1 : Matrix (Fin m) (Fin m) ℂ) + Psi * Psiᴴ).PosDef :=
    (Matrix.PosDef.one (n := Fin m) (R := ℂ)).add_posSemidef
      (Matrix.posSemidef_self_mul_conjTranspose Psi)
  let _ : Invertible (1 + Psi * Psiᴴ) := h1PP.isUnit.invertible
  let _ : Invertible (Psiᴴ * Psi + 1) :=
    (posDef_conjTranspose_mul_self_add_one Psi).isUnit.invertible
  symm
  refine Matrix.inv_eq_right_inv ?_
  calc
    (1 + Psi * Psiᴴ) * (1 - Psi * (Psiᴴ * Psi + 1)⁻¹ * Psiᴴ)
        = (1 + Psi * Psiᴴ) - (Psi * (Psiᴴ * Psi + 1)) * (Psiᴴ * Psi + 1)⁻¹ * Psiᴴ := by
            simp only [Matrix.mul_sub, Matrix.add_mul, Matrix.mul_add, Matrix.mul_one,
              Matrix.one_mul, Matrix.mul_assoc]
            abel
    _ = 1 := by
          simp only [Matrix.mul_assoc, Matrix.mul_inv_of_invertible, Matrix.mul_one,
            add_sub_cancel_right]

/-- Löwner order dominance: `afGramMatrix lam Uh Xtr Psi ≤ mmseGramMatrix lam Uh Xtr` for any
spreading matrix `Psi`. -/
theorem afGramMatrix_le_mmseGramMatrix {n r β_tr β_fb : ℕ} (lam : Fin r → ℝ)
    (Uh : Matrix (Fin n) (Fin r) ℂ) (Xtr : Matrix (Fin n) (Fin β_tr) ℂ)
    (Psi : Matrix (Fin β_tr) (Fin β_fb) ℂ) :
    afGramMatrix lam Uh Xtr Psi ≤ mmseGramMatrix lam Uh Xtr := by
  let Dsqrt : Matrix (Fin r) (Fin r) ℂ := Matrix.diagonal fun i ↦ (Real.sqrt (lam i) : ℂ)
  let W : Matrix (Fin β_tr) (Fin r) ℂ := Xtrᴴ * Uh * Dsqrt
  have h1PP : ((1 : Matrix (Fin β_tr) (Fin β_tr) ℂ) + Psi * Psiᴴ).PosDef :=
    (Matrix.PosDef.one (n := Fin β_tr) (R := ℂ)).add_posSemidef
      (Matrix.posSemidef_self_mul_conjTranspose Psi)
  have hdiff :
      mmseGramMatrix lam Uh Xtr - afGramMatrix lam Uh Xtr Psi =
        Wᴴ * (1 + Psi * Psiᴴ)⁻¹ * W := by
    calc
      mmseGramMatrix lam Uh Xtr - afGramMatrix lam Uh Xtr Psi
          = Wᴴ * (1 : Matrix (Fin β_tr) (Fin β_tr) ℂ) * W -
              Wᴴ * (Psi * (Psiᴴ * Psi + 1)⁻¹ * Psiᴴ) * W := by
              rw [mmseGramMatrix_def, afGramMatrix_def]
              dsimp only [W, Dsqrt]
              rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
                Matrix.conjTranspose_conjTranspose, diagonal_ofReal_conjTranspose']
              simp only [Matrix.mul_assoc, Matrix.mul_one]
      _ = Wᴴ * (1 - Psi * (Psiᴴ * Psi + 1)⁻¹ * Psiᴴ) * W := by rw [Matrix.mul_sub, Matrix.sub_mul]
      _ = Wᴴ * (1 + Psi * Psiᴴ)⁻¹ * W := by rw [one_sub_mul_inv_conjTranspose_eq_inv_one_add Psi]
  rw [Matrix.le_iff, hdiff]
  exact h1PP.inv.posSemidef.conjTranspose_mul_mul_same W

private lemma trace_diagonal_mul_mono {r : ℕ} (lam : Fin r → ℝ) (hlam : ∀ i, 0 < lam i)
    {A B : Matrix (Fin r) (Fin r) ℂ} (hab : A ≤ B) :
    (Matrix.diagonal (fun i ↦ (lam i : ℂ)) * A).trace.re ≤
      (Matrix.diagonal (fun i ↦ (lam i : ℂ)) * B).trace.re := by
  have hBA : (B - A).PosSemidef := Matrix.le_iff.mp hab
  rw [← sub_nonneg, ← Complex.sub_re, ← Matrix.trace_sub, ← Matrix.mul_sub,
    Matrix.trace, Complex.re_sum]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  simp only [Matrix.diag_apply, Matrix.diagonal_mul, Complex.re_ofReal_mul]
  exact mul_nonneg (hlam i).le (Complex.nonneg_iff.mp hBA.diag_nonneg).1

/-- **MMSE vs. analog feedback distortion inequality**: for any spreading matrix `Psi`, the
linear MMSE distortion is at most the analog feedback distortion:
`mmseDistortion SigmaH Xtr ≤ afDistortion SigmaH Xtr Psi`. -/
theorem mmseDistortion_le_afDistortion {n r β_tr β_fb : ℕ} {lam : Fin r → ℝ}
    {Uh : Matrix (Fin n) (Fin r) ℂ} (hUh : Uhᴴ * Uh = 1) (hlam : ∀ i, 0 < lam i)
    {SigmaH : Matrix (Fin n) (Fin n) ℂ}
    (hSigma : SigmaH = Uh * Matrix.diagonal (fun i ↦ (lam i : ℂ)) * Uhᴴ)
    (Xtr : Matrix (Fin n) (Fin β_tr) ℂ) (Psi : Matrix (Fin β_tr) (Fin β_fb) ℂ) :
    mmseDistortion SigmaH Xtr ≤ afDistortion SigmaH Xtr Psi := by
  obtain ⟨_, _, hmmse⟩ := mmseDistortion_eq_trace_diagonal_mul_inv hUh hlam hSigma Xtr
  have h1Gaf : ((1 : Matrix (Fin r) (Fin r) ℂ) + afGramMatrix lam Uh Xtr Psi).PosDef :=
    (Matrix.PosDef.one (n := Fin r) (R := ℂ)).add_posSemidef
      (afGramMatrix_posSemidef lam Uh Xtr Psi)
  have hle_sum : 1 + afGramMatrix lam Uh Xtr Psi ≤ 1 + mmseGramMatrix lam Uh Xtr := by
    rw [Matrix.le_iff]
    simpa only [add_sub_add_left_eq_sub] using
      Matrix.le_iff.mp (afGramMatrix_le_mmseGramMatrix lam Uh Xtr Psi)
  rw [hmmse, afDistortion_eq_trace_diagonal_mul_inv hUh hlam hSigma Xtr Psi]
  exact trace_diagonal_mul_mono lam hlam (h1Gaf.inv_le_inv hle_sum)

/-! ### 3. Rank-deficient converse and explicit spreading achievability -/

private lemma one_le_mmseUnitTrace_of_not_posDef {r : ℕ} {G : Matrix (Fin r) (Fin r) ℂ}
    (hG : G.PosSemidef) (hnot : ¬ G.PosDef) : 1 ≤ mmseUnitTrace G := by
  rw [mmseUnitTrace_eq_sum_inv_one_add hG]
  have hnot_pos : ¬ ∀ i : Fin r, 0 < hG.isHermitian.eigenvalues i :=
    fun h ↦ hnot (hG.isHermitian.posDef_iff_eigenvalues_pos.mpr h)
  push Not at hnot_pos
  obtain ⟨i₀, hi₀⟩ := hnot_pos
  have hi₀_eq : hG.isHermitian.eigenvalues i₀ = 0 := le_antisymm hi₀ (hG.eigenvalues_nonneg i₀)
  refine (show (1 : ℝ) ≤ (1 + hG.isHermitian.eigenvalues i₀)⁻¹ by
    rw [hi₀_eq, add_zero, inv_one]).trans
    (Finset.single_le_sum (f := fun i : Fin r ↦ (1 + hG.isHermitian.eigenvalues i)⁻¹)
      (fun i _ ↦ by have hnn := hG.eigenvalues_nonneg i; positivity) (Finset.mem_univ i₀))

/-- Uniform two-sided distortion bounds when `min β_tr β_fb < r`: for **every** training matrix
`Xtr` and **every** spreading matrix `Psi`,
`lamMin ≤ afDistortion SigmaH Xtr Psi ≤ SigmaH.trace.re`. -/
theorem afDistortion_bounds_of_lt_min {n r β_tr β_fb : ℕ} (hr : 0 < r)
    (hlt : min β_tr β_fb < r) {lam : Fin r → ℝ} {Uh : Matrix (Fin n) (Fin r) ℂ}
    (hUh : Uhᴴ * Uh = 1) (hlam : ∀ i, 0 < lam i)
    {SigmaH : Matrix (Fin n) (Fin n) ℂ}
    (hSigma : SigmaH = Uh * Matrix.diagonal (fun i ↦ (lam i : ℂ)) * Uhᴴ)
    (Xtr : Matrix (Fin n) (Fin β_tr) ℂ) (Psi : Matrix (Fin β_tr) (Fin β_fb) ℂ) :
    let _ : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
    let lamMin := Finset.univ.inf' Finset.univ_nonempty lam
    lamMin ≤ afDistortion SigmaH Xtr Psi ∧ afDistortion SigmaH Xtr Psi ≤ SigmaH.trace.re := by
  let _ : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  set lamMin := Finset.univ.inf' Finset.univ_nonempty lam
  have hlamMin_pos : 0 < lamMin := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hlam i
  let Dsqrt : Matrix (Fin r) (Fin r) ℂ := Matrix.diagonal fun i ↦ (Real.sqrt (lam i) : ℂ)
  let Q : Matrix (Fin β_fb) (Fin β_fb) ℂ := Psiᴴ * Psi + 1
  let A : Matrix (Fin β_fb) (Fin r) ℂ := Psiᴴ * Xtrᴴ * Uh * Dsqrt
  have hnot_pos : ¬ (afGramMatrix lam Uh Xtr Psi).PosDef := by
    intro hGpos
    have hex_ker : ∃ x : Fin r → ℂ, x ≠ 0 ∧ A *ᵥ x = 0 := by
      rcases min_lt_iff.mp hlt with htr | hfb
      · obtain ⟨x, hxker, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
          (LinearMap.ker_ne_bot_of_finrank_lt (by simpa [Module.finrank_fin_fun] using htr :
            Module.finrank ℂ (Fin β_tr → ℂ) < Module.finrank ℂ (Fin r → ℂ)))
        rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hxker
        refine ⟨x, hx0, ?_⟩
        rw [show A *ᵥ x = Psiᴴ *ᵥ ((Xtrᴴ * Uh * Dsqrt) *ᵥ x) by
          simp only [A, Matrix.mulVec_mulVec, Matrix.mul_assoc], hxker, Matrix.mulVec_zero]
      · obtain ⟨x, hxker, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
          (LinearMap.ker_ne_bot_of_finrank_lt (by simpa [Module.finrank_fin_fun] using hfb :
            Module.finrank ℂ (Fin β_fb → ℂ) < Module.finrank ℂ (Fin r → ℂ)))
        rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hxker
        exact ⟨x, hx0, hxker⟩
    obtain ⟨x, hx0, hAx⟩ := hex_ker
    have hG_eq : afGramMatrix lam Uh Xtr Psi = Aᴴ * Q⁻¹ * A := by
      rw [afGramMatrix_def]; simp only [A, Q, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, diagonal_ofReal_conjTranspose', Dsqrt, Matrix.mul_assoc]
    have hdot : star x ⬝ᵥ (afGramMatrix lam Uh Xtr Psi) *ᵥ x = 0 := by
      rw [hG_eq, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hAx, Matrix.mulVec_zero,
        Matrix.mulVec_zero, dotProduct_zero]
    have hpos := hGpos.re_dotProduct_pos hx0
    simp only [hdot, map_zero, lt_self_iff_false] at hpos
  have h1_le : 1 ≤ mmseUnitTrace (afGramMatrix lam Uh Xtr Psi) :=
    one_le_mmseUnitTrace_of_not_posDef (afGramMatrix_posSemidef lam Uh Xtr Psi) hnot_pos
  obtain ⟨hSigma_psd, _, _⟩ := mmseDistortion_eq_trace_diagonal_mul_inv hUh hlam hSigma Xtr
  obtain ⟨hlo, _⟩ := afDistortion_sandwich hr hUh hlam hSigma Xtr Psi
  exact ⟨(mul_one lamMin).symm.le.trans
    ((mul_le_mul_of_nonneg_left h1_le hlamMin_pos.le).trans hlo),
    afDistortion_le_trace hSigma_psd Xtr Psi⟩

/-- Universal converse of Theorem 2 (`thm:af_distortion_modified`): whenever `min β_tr β_fb < r`,
for **every** normalized pilot matrix `X₀` and **every** spreading matrix family `Psi`,
`afDistortion SigmaH ((Real.sqrt snrDL : ℂ) • X₀) (Psi snrDL) = Θ(1)` with quality scaling
exponent `0`. -/
theorem afDistortion_scaling_of_lt_min {n r β_tr β_fb : ℕ} (hr : 0 < r)
    (hlt : min β_tr β_fb < r) {lam : Fin r → ℝ} {Uh : Matrix (Fin n) (Fin r) ℂ}
    (hUh : Uhᴴ * Uh = 1) (hlam : ∀ i, 0 < lam i)
    {SigmaH : Matrix (Fin n) (Fin n) ℂ}
    (hSigma : SigmaH = Uh * Matrix.diagonal (fun i ↦ (lam i : ℂ)) * Uhᴴ)
    (X₀ : Matrix (Fin n) (Fin β_tr) ℂ) (Psi : ℝ → Matrix (Fin β_tr) (Fin β_fb) ℂ) :
    HasAsympScaling
      (fun snrDL ↦ afDistortion SigmaH ((Real.sqrt snrDL : ℂ) • X₀) (Psi snrDL))
      (fun _ ↦ 1) ∧
      HasQualityScalingExponent
        (fun snrDL ↦ afDistortion SigmaH ((Real.sqrt snrDL : ℂ) • X₀) (Psi snrDL)) 0 := by
  let _ : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  set lamMin := Finset.univ.inf' Finset.univ_nonempty lam
  have hlamMin_pos : 0 < lamMin :=
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hlam i
  have h0 := afDistortion_bounds_of_lt_min hr hlt hUh hlam hSigma X₀ (Psi 0)
  have htr_pos : 0 < SigmaH.trace.re := lt_of_lt_of_le hlamMin_pos (h0.1.trans h0.2)
  have hasymp :
      HasAsympScaling
        (fun snrDL ↦ afDistortion SigmaH ((Real.sqrt snrDL : ℂ) • X₀) (Psi snrDL))
        (fun _ ↦ 1) :=
    ⟨lamMin, SigmaH.trace.re, 1, hlamMin_pos, htr_pos, one_pos, fun snrDL _ ↦ by
      simpa only [mul_one] using afDistortion_bounds_of_lt_min hr hlt hUh hlam hSigma
        ((Real.sqrt snrDL : ℂ) • X₀) (Psi snrDL)⟩
  exact ⟨hasymp, hasQualityScalingExponent_of_hasAsympScaling
    (by simpa only [neg_zero, Real.rpow_zero] using hasymp)⟩

/-- Unit-norm spreading direction matrix `Phi : Matrix (Fin β_tr) (Fin β_fb) ℂ` constructed from
the normalized rows of `Uhᴴ * X₀` when `0 < r` and `r ≤ min β_tr β_fb` (and standard basis columns
when `min β_tr β_fb < r`). -/
@[expose]
def afDirectionMatrix {n r β_tr : ℕ} (β_fb : ℕ) (Uh : Matrix (Fin n) (Fin r) ℂ)
    (X₀ : Matrix (Fin n) (Fin β_tr) ℂ) : Matrix (Fin β_tr) (Fin β_fb) ℂ :=
  Matrix.of fun b j ↦
    if h : 0 < r ∧ r ≤ min β_tr β_fb then
      let i : Fin r := if hj : j.1 < r then ⟨j.1, hj⟩ else ⟨0, h.1⟩
      let H₀ : Matrix (Fin r) (Fin β_tr) ℂ := Uhᴴ * X₀
      let d_i : ℝ := ((H₀ * H₀ᴴ) i i).re
      ((Real.sqrt d_i)⁻¹ : ℂ) * star (H₀ i b)
    else
      if b.1 = 0 then 1 else 0

/-- Definitional expansion of `afDirectionMatrix`. -/
theorem afDirectionMatrix_def {n r β_tr : ℕ} (β_fb : ℕ) (Uh : Matrix (Fin n) (Fin r) ℂ)
    (X₀ : Matrix (Fin n) (Fin β_tr) ℂ) :
    afDirectionMatrix β_fb Uh X₀ = Matrix.of fun b j ↦
      if h : 0 < r ∧ r ≤ min β_tr β_fb then
        let i : Fin r := if hj : j.1 < r then ⟨j.1, hj⟩ else ⟨0, h.1⟩
        let H₀ : Matrix (Fin r) (Fin β_tr) ℂ := Uhᴴ * X₀
        let d_i : ℝ := ((H₀ * H₀ᴴ) i i).re
        ((Real.sqrt d_i)⁻¹ : ℂ) * star (H₀ i b)
      else
        if b.1 = 0 then 1 else 0 :=
  rfl

private lemma posDef_diag_pos {r : ℕ} {P : Matrix (Fin r) (Fin r) ℂ} (hP : P.PosDef)
    (i : Fin r) : 0 < (P i i).re := by
  have hei : (Pi.single i (1 : ℂ) : Fin r → ℂ) ≠ 0 :=
    fun h ↦ (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa using congrArg (fun f : Fin r → ℂ ↦ f i) h)
  have hpos := hP.re_dotProduct_pos hei
  rwa [show star (Pi.single i (1 : ℂ) : Fin r → ℂ) ⬝ᵥ P *ᵥ (Pi.single i (1 : ℂ)) = P i i by
    rw [Matrix.mulVec_single, MulOpposite.op_one, one_smul, ← Pi.single_star, single_dotProduct]
    simp] at hpos

private lemma isHermitian_diag_eq_re {r : ℕ} {P : Matrix (Fin r) (Fin r) ℂ}
    (hP : P.IsHermitian) (i : Fin r) : P i i = ((P i i).re : ℂ) := by
  have hconj : star (P i i) = P i i := by
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hP.eq i) i
  exact (Complex.conj_eq_iff_re.mp hconj).symm

private lemma afDirectionMatrix_col_dot_self {n r β_tr : ℕ} (β_fb : ℕ)
    (Uh : Matrix (Fin n) (Fin r) ℂ) (X₀ : Matrix (Fin n) (Fin β_tr) ℂ)
    (hcase : (0 < r ∧ r ≤ min β_tr β_fb → ((Uhᴴ * X₀) * (Uhᴴ * X₀)ᴴ).PosDef) ∧
      (¬ (0 < r ∧ r ≤ min β_tr β_fb) → 0 < β_tr))
    (j : Fin β_fb) :
    star ((afDirectionMatrix β_fb Uh X₀).col j) ⬝ᵥ (afDirectionMatrix β_fb Uh X₀).col j = 1 := by
  by_cases h : 0 < r ∧ r ≤ min β_tr β_fb
  · have hPos := hcase.1 h
    let H₀ : Matrix (Fin r) (Fin β_tr) ℂ := Uhᴴ * X₀
    let i : Fin r := if hj : j.1 < r then ⟨j.1, hj⟩ else ⟨0, h.1⟩
    let d_i : ℝ := ((H₀ * H₀ᴴ) i i).re
    have hdi_pos : 0 < d_i := posDef_diag_pos hPos i
    have hPii_eq : (H₀ * H₀ᴴ) i i = (d_i : ℂ) := isHermitian_diag_eq_re hPos.isHermitian i
    have hcol : ∀ b : Fin β_tr,
        afDirectionMatrix β_fb Uh X₀ b j = ((Real.sqrt d_i)⁻¹ : ℂ) * star (H₀ i b) := fun b ↦ by
      simp [afDirectionMatrix_def, h, i, H₀, d_i]
    calc
      star ((afDirectionMatrix β_fb Uh X₀).col j) ⬝ᵥ (afDirectionMatrix β_fb Uh X₀).col j
          = ∑ b : Fin β_tr,
              star (((Real.sqrt d_i)⁻¹ : ℂ) * star (H₀ i b)) *
                (((Real.sqrt d_i)⁻¹ : ℂ) * star (H₀ i b)) := by
              simp only [dotProduct, Matrix.col_apply, Pi.star_apply, hcol]
      _ = (((Real.sqrt d_i)⁻¹ * (Real.sqrt d_i)⁻¹ : ℝ) : ℂ) *
            ∑ b : Fin β_tr, H₀ i b * star (H₀ i b) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ ↦ ?_
            rw [star_mul, star_star]
            simp only [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_inv,
              Complex.ofReal_mul]
            ring
      _ = ((d_i⁻¹ : ℝ) : ℂ) * (H₀ * H₀ᴴ) i i := by
            rw [← mul_inv, Real.mul_self_sqrt hdi_pos.le, Complex.ofReal_inv]; congr 1
      _ = 1 := by
            rw [hPii_eq, ← Complex.ofReal_mul, inv_mul_cancel₀ hdi_pos.ne', Complex.ofReal_one]
  · have hβ : 0 < β_tr := hcase.2 h
    simp only [dotProduct, Matrix.col_apply, Pi.star_apply, afDirectionMatrix_def, h, ↓reduceDIte]
    rw [Finset.sum_eq_single ⟨0, hβ⟩
      (fun b _ hb ↦ by have hb0 : b.1 ≠ 0 := fun h0 ↦ hb (Fin.ext h0); simp [hb0]) (by simp)]
    simp

private lemma re_star_mul_self_eq_normSq (z : ℂ) : (star z * z).re = ‖z‖ ^ 2 := by
  rw [mul_comm, Complex.star_def, Complex.mul_conj, ← Complex.normSq_eq_norm_sq, Complex.ofReal_re]

private lemma posDef_mul_afDirectionMatrix {n r β_tr : ℕ} (β_fb : ℕ)
    (hr : 0 < r) (hle : r ≤ min β_tr β_fb)
    (Uh : Matrix (Fin n) (Fin r) ℂ) (X₀ : Matrix (Fin n) (Fin β_tr) ℂ)
    (hPos : ((Uhᴴ * X₀) * (Uhᴴ * X₀)ᴴ).PosDef) :
    (((Uhᴴ * X₀) * afDirectionMatrix β_fb Uh X₀) *
      ((Uhᴴ * X₀) * afDirectionMatrix β_fb Uh X₀)ᴴ).PosDef := by
  let H₀ : Matrix (Fin r) (Fin β_tr) ℂ := Uhᴴ * X₀
  let Phi := afDirectionMatrix β_fb Uh X₀
  let K : Matrix (Fin r) (Fin β_fb) ℂ := H₀ * Phi
  change (K * Kᴴ).PosDef
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨Matrix.isHermitian_mul_conjTranspose_self K, fun x hx ↦ ?_⟩
  have him : (star x ⬝ᵥ (K * Kᴴ) *ᵥ x).im = 0 :=
    (Matrix.isHermitian_mul_conjTranspose_self K).im_star_dotProduct_mulVec_self x
  have hre :
      (star x ⬝ᵥ (K * Kᴴ) *ᵥ x).re = ∑ j : Fin β_fb, Complex.normSq ((Kᴴ *ᵥ x) j) := by
    rw [show star x ⬝ᵥ (K * Kᴴ) *ᵥ x = star (Kᴴ *ᵥ x) ⬝ᵥ (Kᴴ *ᵥ x) by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.star_mulVec,
        Matrix.conjTranspose_conjTranspose], dotProduct]
    simp only [Pi.star_apply, Complex.re_sum, re_star_mul_self_eq_normSq, Complex.normSq_eq_norm_sq]
  have hPx_ne : (H₀ * H₀ᴴ) *ᵥ x ≠ 0 := by
    intro h0; have hdot := hPos.re_dotProduct_pos hx
    rw [h0, dotProduct_zero, map_zero] at hdot; exact lt_irrefl 0 hdot
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hPx_ne
  let j₀ : Fin β_fb := ⟨i₀.1, lt_of_lt_of_le i₀.2 (hle.trans (min_le_right _ _))⟩
  let d₀ : ℝ := ((H₀ * H₀ᴴ) i₀ i₀).re
  have hd₀_pos : 0 < d₀ := posDef_diag_pos hPos i₀
  have hKj₀ :
      (Kᴴ *ᵥ x) j₀ = ((Real.sqrt d₀)⁻¹ : ℂ) * ((H₀ * H₀ᴴ) *ᵥ x) i₀ := by
    have hcol : ∀ b : Fin β_tr,
        Phi b j₀ = ((Real.sqrt d₀)⁻¹ : ℂ) * star (H₀ i₀ b) := fun b ↦ by
      simp [Phi, afDirectionMatrix_def, hr, hle, j₀, i₀.2, Fin.eta, H₀, d₀]
    calc
      (Kᴴ *ᵥ x) j₀ = ∑ b : Fin β_tr, star (Phi b j₀) * (H₀ᴴ *ᵥ x) b := by
          simp only [K, Matrix.conjTranspose_mul, ← Matrix.mulVec_mulVec]
          simp [Matrix.mulVec, dotProduct]
      _ = ((Real.sqrt d₀)⁻¹ : ℂ) * ∑ b : Fin β_tr, H₀ i₀ b * (H₀ᴴ *ᵥ x) b := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ ↦ ?_
            rw [hcol b, star_mul, star_star]
            simp only [Complex.star_def, map_inv₀, Complex.conj_ofReal]; ring
      _ = ((Real.sqrt d₀)⁻¹ : ℂ) * ((H₀ * H₀ᴴ) *ᵥ x) i₀ := by
            congr 1; rw [← Matrix.mulVec_mulVec]; simp [Matrix.mulVec, dotProduct]
  have hKj₀_ne : (Kᴴ *ᵥ x) j₀ ≠ 0 := by
    rw [hKj₀]
    exact mul_ne_zero (inv_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hd₀_pos).ne'))
      hi₀
  refine Complex.pos_iff.mpr ⟨?_, him.symm⟩
  rw [hre]
  exact lt_of_lt_of_le (Complex.normSq_pos.mpr hKj₀_ne)
    (Finset.single_le_sum (fun j _ ↦ Complex.normSq_nonneg ((Kᴴ *ᵥ x) j)) (Finset.mem_univ j₀))

private lemma conjTranspose_mul_le_card_smul_one {m k : ℕ}
    (Phi : Matrix (Fin m) (Fin k) ℂ)
    (hcol : ∀ j : Fin k, star (Phi.col j) ⬝ᵥ Phi.col j = 1) :
    Phiᴴ * Phi ≤ (k : ℝ) • (1 : Matrix (Fin k) (Fin k) ℂ) := by
  rw [Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨((Matrix.PosDef.one (n := Fin k) (R := ℂ)).posSemidef.smul
      (Nat.cast_nonneg k)).isHermitian.sub
    (Matrix.posSemidef_conjTranspose_mul_self Phi).isHermitian, fun v ↦ ?_⟩
  have him :
      (star v ⬝ᵥ ((k : ℝ) • (1 : Matrix (Fin k) (Fin k) ℂ) - Phiᴴ * Phi) *ᵥ v).im = 0 :=
    (((Matrix.PosDef.one (n := Fin k) (R := ℂ)).posSemidef.smul
      (Nat.cast_nonneg k)).isHermitian.sub
      (Matrix.posSemidef_conjTranspose_mul_self Phi).isHermitian).im_star_dotProduct_mulVec_self v
  have h1 :
      (star v ⬝ᵥ (Phiᴴ * Phi) *ᵥ v).re = ∑ b : Fin m, ‖(Phi *ᵥ v) b‖ ^ 2 := by
    rw [show star v ⬝ᵥ (Phiᴴ * Phi) *ᵥ v = star (Phi *ᵥ v) ⬝ᵥ (Phi *ᵥ v) by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.star_mulVec], dotProduct]
    simp only [Pi.star_apply, Complex.re_sum, re_star_mul_self_eq_normSq]
  have hcol_norm : ∀ j : Fin k, ∑ b : Fin m, ‖Phi b j‖ ^ 2 = 1 := fun j ↦ by
    simpa only [dotProduct, Matrix.col_apply, Pi.star_apply, Complex.re_sum,
      re_star_mul_self_eq_normSq, Complex.one_re] using congrArg Complex.re (hcol j)
  have hle_cs :
      (star v ⬝ᵥ (Phiᴴ * Phi) *ᵥ v).re ≤ (k : ℝ) * ∑ j : Fin k, ‖v j‖ ^ 2 := by
    rw [h1]
    calc
      ∑ b : Fin m, ‖(Phi *ᵥ v) b‖ ^ 2
          ≤ ∑ b : Fin m, (∑ j : Fin k, ‖Phi b j‖ * ‖v j‖) ^ 2 := by
              refine Finset.sum_le_sum fun b _ ↦ ?_
              have hnn : 0 ≤ ∑ j : Fin k, ‖Phi b j‖ * ‖v j‖ :=
                Finset.sum_nonneg fun j _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)
              refine sq_le_sq' (by linarith [norm_nonneg ((Phi *ᵥ v) b)]) ?_
              simp only [Matrix.mulVec, dotProduct]
              exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ (norm_mul _ _).le)
      _ ≤ ∑ b : Fin m, (∑ j : Fin k, ‖Phi b j‖ ^ 2) * (∑ j : Fin k, ‖v j‖ ^ 2) :=
            Finset.sum_le_sum fun b _ ↦ Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
      _ = (∑ j : Fin k, ∑ b : Fin m, ‖Phi b j‖ ^ 2) * (∑ j : Fin k, ‖v j‖ ^ 2) := by
            rw [← Finset.sum_mul, Finset.sum_comm]
      _ = (k : ℝ) * ∑ j : Fin k, ‖v j‖ ^ 2 := by simp [hcol_norm]
  have h2 :
      (star v ⬝ᵥ ((k : ℝ) • (1 : Matrix (Fin k) (Fin k) ℂ)) *ᵥ v).re =
        (k : ℝ) * ∑ j : Fin k, ‖v j‖ ^ 2 := by
    have hdot :
        star v ⬝ᵥ ((k : ℝ) • (1 : Matrix (Fin k) (Fin k) ℂ)) *ᵥ v =
          ((k : ℝ) : ℂ) * (star v ⬝ᵥ v) := by
      rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, Complex.real_smul]
    rw [hdot, Complex.re_ofReal_mul, dotProduct]
    simp only [Pi.star_apply, Complex.re_sum, re_star_mul_self_eq_normSq]
  have hre_sub :
      (star v ⬝ᵥ ((k : ℝ) • (1 : Matrix (Fin k) (Fin k) ℂ) - Phiᴴ * Phi) *ᵥ v).re =
        (star v ⬝ᵥ ((k : ℝ) • (1 : Matrix (Fin k) (Fin k) ℂ)) *ᵥ v).re -
          (star v ⬝ᵥ (Phiᴴ * Phi) *ᵥ v).re := by
    rw [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re]
  rw [Complex.nonneg_iff, hre_sub, him]
  exact ⟨sub_nonneg.mpr (hle_cs.trans_eq h2.symm), rfl⟩

/-- Per-column uplink power normalization coefficient
`a_j(snrDL) = M * κ * snrDL / (c_j * snrDL + 1)` from Appendix `\label{app:af_thm_proof_modified}`
item (b), where `c_j = Re (φ_jᴴ * X₀ᴴ * (SigmaH + μ * μᴴ) * X₀ * φ_j)`. -/
@[expose]
def afSpreadingCoeff {n r β_tr : ℕ} (β_fb : ℕ) (M : ℕ) (κ snrDL : ℝ) (μ : Fin n → ℂ)
    (SigmaH : Matrix (Fin n) (Fin n) ℂ) (Uh : Matrix (Fin n) (Fin r) ℂ)
    (X₀ : Matrix (Fin n) (Fin β_tr) ℂ) (j : Fin β_fb) : ℝ :=
  let Phi := afDirectionMatrix β_fb Uh X₀
  let R₀ := X₀ᴴ * (SigmaH + Matrix.vecMulVec μ (star μ)) * X₀
  let c_j : ℝ := max 0 (star (Phi.col j) ⬝ᵥ R₀ *ᵥ Phi.col j).re
  (M : ℝ) * κ * snrDL / (c_j * snrDL + 1)

/-- Explicit power-normalized analog feedback spreading matrix
`Psi(snrDL) = Phi * diagonal (fun j ↦ √(a_j(snrDL)))` from
Appendix `\label{app:af_thm_proof_modified}` item (b). -/
@[expose]
def afSpreadingMatrix {n r β_tr : ℕ} (β_fb : ℕ) (M : ℕ) (κ : ℝ) (μ : Fin n → ℂ)
    (SigmaH : Matrix (Fin n) (Fin n) ℂ) (Uh : Matrix (Fin n) (Fin r) ℂ)
    (X₀ : Matrix (Fin n) (Fin β_tr) ℂ) (snrDL : ℝ) : Matrix (Fin β_tr) (Fin β_fb) ℂ :=
  afDirectionMatrix β_fb Uh X₀ *
    Matrix.diagonal fun j ↦ (Real.sqrt (afSpreadingCoeff β_fb M κ snrDL μ SigmaH Uh X₀ j) : ℂ)

/-- Definitional expansion of `afSpreadingMatrix`. -/
theorem afSpreadingMatrix_def {n r β_tr : ℕ} (β_fb : ℕ) (M : ℕ) (κ : ℝ) (μ : Fin n → ℂ)
    (SigmaH : Matrix (Fin n) (Fin n) ℂ) (Uh : Matrix (Fin n) (Fin r) ℂ)
    (X₀ : Matrix (Fin n) (Fin β_tr) ℂ) (snrDL : ℝ) :
    afSpreadingMatrix β_fb M κ μ SigmaH Uh X₀ snrDL =
      afDirectionMatrix β_fb Uh X₀ *
        Matrix.diagonal fun j ↦
          (Real.sqrt (afSpreadingCoeff β_fb M κ snrDL μ SigmaH Uh X₀ j) : ℂ) :=
  rfl

private lemma posSemidef_signalPlusMean {n : ℕ} (μ : Fin n → ℂ)
    {SigmaH : Matrix (Fin n) (Fin n) ℂ} (hSigma : SigmaH.PosSemidef) :
    (SigmaH + Matrix.vecMulVec μ (star μ)).PosSemidef := by
  let u : Matrix (Fin n) (Fin 1) ℂ := Matrix.of fun i _ ↦ μ i
  have hu : u * uᴴ = Matrix.vecMulVec μ (star μ) := by
    ext i j
    simp [u, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.vecMulVec_apply]
  rw [← hu]
  exact hSigma.add (Matrix.posSemidef_self_mul_conjTranspose u)

/-- Exact per-channel-use uplink power constraint verification: `afSpreadingMatrix` satisfies
`IsValidAFSpreading M κ snrDL μ SigmaH ((Real.sqrt snrDL : ℂ) • X₀) (afSpreadingMatrix ...)`
for all `snrDL ≥ 0` and `κ ≥ 0`. -/
theorem isValidAFSpreading_afSpreadingMatrix {n r β_tr : ℕ} (β_fb : ℕ) (M : ℕ) {κ snrDL : ℝ}
    (hκ : 0 ≤ κ) (hsnr : 0 ≤ snrDL) (μ : Fin n → ℂ)
    {SigmaH : Matrix (Fin n) (Fin n) ℂ} (hSigma : SigmaH.PosSemidef)
    (Uh : Matrix (Fin n) (Fin r) ℂ) (X₀ : Matrix (Fin n) (Fin β_tr) ℂ)
    (hcase : (0 < r ∧ r ≤ min β_tr β_fb → ((Uhᴴ * X₀) * (Uhᴴ * X₀)ᴴ).PosDef) ∧
      (¬ (0 < r ∧ r ≤ min β_tr β_fb) → 0 < β_tr)) :
    IsValidAFSpreading M κ snrDL μ SigmaH ((Real.sqrt snrDL : ℂ) • X₀)
      (afSpreadingMatrix β_fb M κ μ SigmaH Uh X₀ snrDL) := by
  rw [isValidAFSpreading_def]
  intro j
  let Phi := afDirectionMatrix β_fb Uh X₀
  let Psi := afSpreadingMatrix β_fb M κ μ SigmaH Uh X₀ snrDL
  let R₀ := X₀ᴴ * (SigmaH + Matrix.vecMulVec μ (star μ)) * X₀
  have hR₀_psd : R₀.PosSemidef :=
    (posSemidef_signalPlusMean μ hSigma).conjTranspose_mul_mul_same X₀
  have hc_nn : 0 ≤ (star (Phi.col j) ⬝ᵥ R₀ *ᵥ Phi.col j).re :=
    hR₀_psd.re_dotProduct_nonneg (Phi.col j)
  have hc_eq :
      max 0 (star (Phi.col j) ⬝ᵥ R₀ *ᵥ Phi.col j).re =
        (star (Phi.col j) ⬝ᵥ R₀ *ᵥ Phi.col j).re :=
    max_eq_right hc_nn
  let a_j := afSpreadingCoeff β_fb M κ snrDL μ SigmaH Uh X₀ j
  have ha_nn : 0 ≤ a_j := by dsimp only [a_j, afSpreadingCoeff]; positivity
  have hcol_psi : Psi.col j = ((Real.sqrt a_j : ℝ) : ℂ) • Phi.col j := by
    ext b; simp [Psi, afSpreadingMatrix_def, Phi, a_j, Matrix.mul_diagonal, mul_comm]
  have hsq_a : ((Real.sqrt a_j : ℝ) : ℂ) * ((Real.sqrt a_j : ℝ) : ℂ) = (a_j : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt ha_nn]
  have hsq_snr : ((Real.sqrt snrDL : ℝ) : ℂ) * ((Real.sqrt snrDL : ℝ) : ℂ) = (snrDL : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hsnr]
  have hR_eq :
      afPilotAutocorr μ SigmaH ((Real.sqrt snrDL : ℂ) • X₀) = (snrDL : ℂ) • R₀ + 1 := by
    rw [afPilotAutocorr_def]
    have hconj : ((Real.sqrt snrDL : ℂ) • X₀)ᴴ = (Real.sqrt snrDL : ℂ) • X₀ᴴ := by
      rw [Matrix.conjTranspose_smul]; simp
    rw [hconj]
    simp only [R₀, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hsq_snr, Matrix.mul_assoc]
  have hphi_dot : star (Phi.col j) ⬝ᵥ Phi.col j = 1 :=
    afDirectionMatrix_col_dot_self β_fb Uh X₀ hcase j
  have hstar_a : star (Real.sqrt a_j : ℂ) = (Real.sqrt a_j : ℂ) := Complex.conj_ofReal _
  have hdot_psi :
      star (Psi.col j) ⬝ᵥ afPilotAutocorr μ SigmaH ((Real.sqrt snrDL : ℂ) • X₀) *ᵥ Psi.col j =
        (a_j : ℂ) * ((snrDL : ℂ) * (star (Phi.col j) ⬝ᵥ R₀ *ᵥ Phi.col j) + 1) := by
    simp only [hcol_psi, hR_eq, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
      Matrix.mulVec_smul, dotProduct_add, dotProduct_smul, star_smul, smul_dotProduct, hphi_dot,
      smul_eq_mul, hstar_a]
    rw [← hsq_a]
    ring
  rw [hdot_psi]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Complex.add_re, Complex.one_re]
  have hden : 0 < (star (Phi.col j) ⬝ᵥ R₀ *ᵥ Phi.col j).re * snrDL + 1 :=
    add_pos_of_nonneg_of_pos (mul_nonneg hc_nn hsnr) zero_lt_one
  dsimp only [a_j, afSpreadingCoeff]
  rw [hc_eq, mul_comm snrDL _, div_mul_cancel₀ _ hden.ne']

/-- Achievability direction of Theorem 2 (`thm:af_distortion_modified`): when `0 < M`, `0 < r`,
`r ≤ min β_tr β_fb`, `0 < κ`, and `((Uhᴴ * X₀) * (Uhᴴ * X₀)ᴴ).PosDef`, the explicit spreading
matrix `afSpreadingMatrix` achieves `afDistortion = Θ(snrDL⁻¹)` with quality scaling exponent `1`.
-/
theorem afDistortion_scaling_of_posDef {n r β_tr : ℕ} (β_fb M : ℕ) (hM : 0 < M) (hr : 0 < r)
    (hle : r ≤ min β_tr β_fb) {κ : ℝ} (hκ : 0 < κ) (μ : Fin n → ℂ) {lam : Fin r → ℝ}
    {Uh : Matrix (Fin n) (Fin r) ℂ} (hUh : Uhᴴ * Uh = 1) (hlam : ∀ i, 0 < lam i)
    {SigmaH : Matrix (Fin n) (Fin n) ℂ}
    (hSigma : SigmaH = Uh * Matrix.diagonal (fun i ↦ (lam i : ℂ)) * Uhᴴ)
    (X₀ : Matrix (Fin n) (Fin β_tr) ℂ)
    (hPos : ((Uhᴴ * X₀) * (Uhᴴ * X₀)ᴴ).PosDef) :
    HasAsympScaling
      (fun snrDL ↦
        afDistortion SigmaH ((Real.sqrt snrDL : ℂ) • X₀)
          (afSpreadingMatrix β_fb M κ μ SigmaH Uh X₀ snrDL))
      (fun snrDL ↦ snrDL⁻¹) ∧
      HasQualityScalingExponent
        (fun snrDL ↦
          afDistortion SigmaH ((Real.sqrt snrDL : ℂ) • X₀)
            (afSpreadingMatrix β_fb M κ μ SigmaH Uh X₀ snrDL)) 1 := by
  let _ : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  have hfb_pos : 0 < β_fb := lt_of_lt_of_le hr (hle.trans (min_le_right _ _))
  let _ : Nonempty (Fin β_fb) := ⟨⟨0, hfb_pos⟩⟩
  obtain ⟨hSigma_psd, _, _⟩ := mmseDistortion_eq_trace_diagonal_mul_inv hUh hlam hSigma X₀
  have hcase : (0 < r ∧ r ≤ min β_tr β_fb → ((Uhᴴ * X₀) * (Uhᴴ * X₀)ᴴ).PosDef) ∧
      (¬ (0 < r ∧ r ≤ min β_tr β_fb) → 0 < β_tr) :=
    ⟨fun _ ↦ hPos, fun h ↦ absurd ⟨hr, hle⟩ h⟩
  let Phi := afDirectionMatrix β_fb Uh X₀
  have hPhi_le : Phiᴴ * Phi ≤ (β_fb : ℝ) • (1 : Matrix (Fin β_fb) (Fin β_fb) ℂ) :=
    conjTranspose_mul_le_card_smul_one Phi (afDirectionMatrix_col_dot_self β_fb Uh X₀ hcase)
  let R₀ := X₀ᴴ * (SigmaH + Matrix.vecMulVec μ (star μ)) * X₀
  have hR₀_psd : R₀.PosSemidef :=
    (posSemidef_signalPlusMean μ hSigma_psd).conjTranspose_mul_mul_same X₀
  let c : Fin β_fb → ℝ := fun j ↦ (star (Phi.col j) ⬝ᵥ R₀ *ᵥ Phi.col j).re
  have hc_nn : ∀ j, 0 ≤ c j := fun j ↦ hR₀_psd.re_dotProduct_nonneg (Phi.col j)
  let cMax : ℝ := Finset.univ.sup' Finset.univ_nonempty c
  have hcMax_nn : 0 ≤ cMax := le_trans (hc_nn ⟨0, hfb_pos⟩) (Finset.le_sup' c (Finset.mem_univ _))
  have hM' : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  let γ_lo : ℝ := (M : ℝ) * κ / ((β_fb : ℝ) * (M : ℝ) * κ + cMax + 1)
  have hγ_pos : 0 < γ_lo := by positivity
  let K : Matrix (Fin r) (Fin β_fb) ℂ := (Uhᴴ * X₀) * Phi
  have hKK_pos : (K * Kᴴ).PosDef := posDef_mul_afDirectionMatrix β_fb hr hle Uh X₀ hPos
  let Dsqrt : Matrix (Fin r) (Fin r) ℂ := Matrix.diagonal fun i ↦ (Real.sqrt (lam i) : ℂ)
  have hDsqrt_conj : Dsqrtᴴ = Dsqrt := diagonal_ofReal_conjTranspose' _
  let Dinv : Matrix (Fin r) (Fin r) ℂ := Matrix.diagonal fun i ↦ ((Real.sqrt (lam i))⁻¹ : ℂ)
  have hDsqrt_mul : Dsqrt * Dinv = 1 := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; funext i; exact_mod_cast mul_inv_cancel₀ (Real.sqrt_pos.mpr (hlam i)).ne'
  let G_lo : Matrix (Fin r) (Fin r) ℂ := γ_lo • (Dsqrt * (K * Kᴴ) * Dsqrtᴴ)
  have hGlo_pos : G_lo.PosDef := by
    have hDKKD : (Dsqrt * (K * Kᴴ) * Dsqrtᴴ).PosDef := by
      have h : ((Dsqrtᴴ)ᴴ * (K * Kᴴ) * Dsqrtᴴ).PosDef :=
        hKK_pos.conjTranspose_mul_mul_same fun x y hxy ↦ by
          have h1 := congrArg (Dinvᴴ *ᵥ ·) hxy
          have hinv_conj : Dinvᴴ * Dsqrtᴴ = 1 := by
            rw [← Matrix.conjTranspose_mul, hDsqrt_mul, Matrix.conjTranspose_one]
          simpa only [Matrix.mulVec_mulVec, hinv_conj, Matrix.one_mulVec] using h1
      simpa only [Matrix.conjTranspose_conjTranspose] using h
    exact hDKKD.smul hγ_pos
  have hG_lo_le : ∀ snrDL ≥ (1 : ℝ),
      (snrDL : ℂ) • G_lo ≤
        afGramMatrix lam Uh ((Real.sqrt snrDL : ℂ) • X₀)
          (afSpreadingMatrix β_fb M κ μ SigmaH Uh X₀ snrDL) := by
    intro snrDL hsnr
    let a : Fin β_fb → ℝ := fun j ↦ afSpreadingCoeff β_fb M κ snrDL μ SigmaH Uh X₀ j
    have ha_nn : ∀ j, 0 ≤ a j := fun j ↦ by
      dsimp only [a, afSpreadingCoeff]
      have h0 : 0 ≤ max 0 (star (Phi.col j) ⬝ᵥ R₀ *ᵥ Phi.col j).re := le_max_left _ _
      positivity
    let D_a : Matrix (Fin β_fb) (Fin β_fb) ℂ := Matrix.diagonal fun j ↦ (Real.sqrt (a j) : ℂ)
    have hDa_conj : D_aᴴ = D_a := diagonal_ofReal_conjTranspose' _
    let Psi := afSpreadingMatrix β_fb M κ μ SigmaH Uh X₀ snrDL
    have hPsi_eq : Psi = Phi * D_a := rfl
    have hPP_le :
        Psiᴴ * Psi + 1 ≤ Matrix.diagonal fun j ↦ (((β_fb : ℝ) * a j + 1 : ℝ) : ℂ) := by
      have hPsi_prod : Psiᴴ * Psi = D_a * (Phiᴴ * Phi) * D_a := by
        rw [hPsi_eq, Matrix.conjTranspose_mul, hDa_conj]; simp only [Matrix.mul_assoc]
      have hle_mul : D_a * (Phiᴴ * Phi) * D_a ≤ D_a * ((β_fb : ℝ) • (1 : Matrix (Fin β_fb)
          (Fin β_fb) ℂ)) * D_a := by
        rw [Matrix.le_iff, show D_a * ((β_fb : ℝ) • (1 : Matrix (Fin β_fb) (Fin β_fb) ℂ)) * D_a -
            D_a * (Phiᴴ * Phi) * D_a =
            D_aᴴ * ((β_fb : ℝ) • (1 : Matrix (Fin β_fb) (Fin β_fb) ℂ) - Phiᴴ * Phi) * D_a by
          rw [hDa_conj, Matrix.mul_sub, Matrix.sub_mul]]
        exact (Matrix.le_iff.mp hPhi_le).conjTranspose_mul_mul_same D_a
      have hdiag_eq :
          D_a * ((β_fb : ℝ) • (1 : Matrix (Fin β_fb) (Fin β_fb) ℂ)) * D_a + 1 =
            Matrix.diagonal fun j ↦ (((β_fb : ℝ) * a j + 1 : ℝ) : ℂ) := by
        ext j k; by_cases hjk : j = k
        · subst hjk
          have hsq : (Real.sqrt (a j) : ℂ) * (Real.sqrt (a j) : ℂ) = (a j : ℂ) := by
            rw [← Complex.ofReal_mul, Real.mul_self_sqrt (ha_nn j)]
          simp [D_a, hsq]
        · simp [D_a, hjk]
      rw [hPsi_prod, ← hdiag_eq, Matrix.le_iff]
      simpa only [add_sub_add_right_eq_sub] using Matrix.le_iff.mp hle_mul
    have hinv_le :
        (Matrix.diagonal fun j ↦ (((β_fb : ℝ) * a j + 1 : ℝ) : ℂ))⁻¹ ≤ (Psiᴴ * Psi + 1)⁻¹ :=
      (posDef_conjTranspose_mul_self_add_one Psi).inv_le_inv hPP_le
    have hinv_diag :
        (Matrix.diagonal fun j ↦ (((β_fb : ℝ) * a j + 1 : ℝ) : ℂ))⁻¹ =
          Matrix.diagonal fun j ↦ ((((β_fb : ℝ) * a j + 1)⁻¹ : ℝ) : ℂ) := by
      refine Matrix.inv_eq_right_inv ?_
      rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]; congr 1; funext j
      have hden : (0 : ℝ) < (β_fb : ℝ) * a j + 1 :=
        add_pos_of_nonneg_of_pos (mul_nonneg (Nat.cast_nonneg _) (ha_nn j)) zero_lt_one
      exact_mod_cast mul_inv_cancel₀ hden.ne'
    have hγ_le :
        (γ_lo : ℝ) • (1 : Matrix (Fin β_fb) (Fin β_fb) ℂ) ≤ D_a * (Psiᴴ * Psi + 1)⁻¹ * D_a := by
      have hstep1 :
          (γ_lo : ℝ) • (1 : Matrix (Fin β_fb) (Fin β_fb) ℂ) ≤
            D_a * (Matrix.diagonal fun j ↦ ((((β_fb : ℝ) * a j + 1)⁻¹ : ℝ) : ℂ)) * D_a := by
        have hdiag_prod :
            D_a * (Matrix.diagonal fun j ↦ ((((β_fb : ℝ) * a j + 1)⁻¹ : ℝ) : ℂ)) * D_a =
              Matrix.diagonal fun j ↦ ((a j / ((β_fb : ℝ) * a j + 1) : ℝ) : ℂ) := by
          rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]; congr 1; funext j
          have hsq : (Real.sqrt (a j) : ℂ) * (Real.sqrt (a j) : ℂ) = (a j : ℂ) := by
            rw [← Complex.ofReal_mul, Real.mul_self_sqrt (ha_nn j)]
          rw [mul_right_comm, hsq, div_eq_mul_inv, Complex.ofReal_mul]
        have hγ_diag :
            (γ_lo : ℝ) • (1 : Matrix (Fin β_fb) (Fin β_fb) ℂ) =
              Matrix.diagonal fun _ : Fin β_fb ↦ (γ_lo : ℂ) := by
          ext j k; by_cases hjk : j = k <;> simp [hjk]
        rw [hdiag_prod, hγ_diag, Matrix.le_iff]
        have hsub :
            (Matrix.diagonal fun j : Fin β_fb ↦ ((a j / ((β_fb : ℝ) * a j + 1) : ℝ) : ℂ)) -
              (Matrix.diagonal fun _ : Fin β_fb ↦ (γ_lo : ℂ)) =
              Matrix.diagonal fun j : Fin β_fb ↦
                (((a j / ((β_fb : ℝ) * a j + 1) - γ_lo : ℝ)) : ℂ) := by
          ext j k; by_cases hjk : j = k <;> simp [hjk]
        rw [hsub, Matrix.posSemidef_diagonal_iff]
        intro j; rw [Complex.nonneg_iff, Complex.ofReal_re, Complex.ofReal_im]
        refine ⟨sub_nonneg.mpr ?_, rfl⟩
        have hc_eq : max 0 (star (Phi.col j) ⬝ᵥ R₀ *ᵥ Phi.col j).re = c j := max_eq_right (hc_nn j)
        have hden1 : (0 : ℝ) < c j * snrDL + 1 :=
          add_pos_of_nonneg_of_pos (mul_nonneg (hc_nn j) (by linarith)) zero_lt_one
        have hden2 : (0 : ℝ) < ((β_fb : ℝ) * (M : ℝ) * κ + c j) * snrDL + 1 :=
          add_pos_of_nonneg_of_pos
            (mul_nonneg (add_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
              hκ.le) (hc_nn j)) (by linarith))
            zero_lt_one
        have hden3 : (0 : ℝ) < (β_fb : ℝ) * (M : ℝ) * κ + cMax + 1 := by positivity
        have ha_div :
            a j / ((β_fb : ℝ) * a j + 1) =
              (M : ℝ) * κ * snrDL / (((β_fb : ℝ) * (M : ℝ) * κ + c j) * snrDL + 1) := by
          dsimp only [a, afSpreadingCoeff]; rw [hc_eq]
          rw [div_div, mul_add, mul_one, mul_left_comm (c j * snrDL + 1) (β_fb : ℝ),
            mul_div_cancel₀ _ hden1.ne']
          congr 1; ring
        rw [ha_div, div_le_div_iff₀ hden3 hden2]
        have hcj_le : c j ≤ cMax := Finset.le_sup' c (Finset.mem_univ j)
        have hpos_diff : (0 : ℝ) ≤ (M : ℝ) * κ * ((cMax - c j) * snrDL + (snrDL - 1)) :=
          mul_nonneg (mul_pos hM' hκ).le
            (add_nonneg (mul_nonneg (sub_nonneg.mpr hcj_le) (by linarith)) (sub_nonneg.mpr hsnr))
        linarith
      have hstep2 :
          D_a * (Matrix.diagonal fun j ↦ ((((β_fb : ℝ) * a j + 1)⁻¹ : ℝ) : ℂ)) * D_a ≤
            D_a * (Psiᴴ * Psi + 1)⁻¹ * D_a := by
        rw [← hinv_diag, Matrix.le_iff, show D_a * (Psiᴴ * Psi + 1)⁻¹ * D_a -
            D_a * (Matrix.diagonal fun j ↦ (((β_fb : ℝ) * a j + 1 : ℝ) : ℂ))⁻¹ * D_a =
            D_aᴴ * ((Psiᴴ * Psi + 1)⁻¹ -
              (Matrix.diagonal fun j ↦ (((β_fb : ℝ) * a j + 1 : ℝ) : ℂ))⁻¹) * D_a by
          rw [hDa_conj, Matrix.mul_sub, Matrix.sub_mul]]
        exact (Matrix.le_iff.mp hinv_le).conjTranspose_mul_mul_same D_a
      exact hstep1.trans hstep2
    let Xtr := (Real.sqrt snrDL : ℂ) • X₀
    let W_af : Matrix (Fin r) (Fin β_fb) ℂ := Dsqrt * Uhᴴ * Xtr * Phi
    have hW_conj : W_afᴴ = Phiᴴ * Xtrᴴ * Uh * Dsqrt := by
      simp only [W_af, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        hDsqrt_conj, Dsqrt, Matrix.mul_assoc]
    have hW_smul : W_af = (Real.sqrt snrDL : ℂ) • (Dsqrt * K) := by
      simp only [W_af, Xtr, K, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
    have hGaf_eq :
        afGramMatrix lam Uh Xtr Psi = W_af * (D_a * (Psiᴴ * Psi + 1)⁻¹ * D_a) * W_afᴴ := by
      rw [afGramMatrix_def, hW_conj]
      simp only [Psi, hPsi_eq, W_af, Dsqrt, Matrix.conjTranspose_mul, hDa_conj, Matrix.mul_assoc]
    have hGlo_eq :
        (snrDL : ℂ) • G_lo =
          W_af * ((γ_lo : ℝ) • (1 : Matrix (Fin β_fb) (Fin β_fb) ℂ)) * W_afᴴ := by
      have hsq_s : (Real.sqrt snrDL : ℂ) * (Real.sqrt snrDL : ℂ) = (snrDL : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by linarith)]
      have hW_conj' : W_afᴴ = (Real.sqrt snrDL : ℂ) • (Kᴴ * Dsqrtᴴ) := by
        rw [hW_smul, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul]; simp
      have h_smul_eq : ∀ (x : ℝ) (M : Matrix (Fin r) (Fin r) ℂ), x • M = (x : ℂ) • M :=
        fun x M ↦ by ext i j; simp [Complex.real_smul]
      have hL :
          (snrDL : ℂ) • G_lo = ((snrDL : ℂ) * (γ_lo : ℂ)) • (Dsqrt * (K * Kᴴ) * Dsqrtᴴ) := by
        dsimp only [G_lo]; rw [h_smul_eq γ_lo, smul_smul]
      have hγ1 : (γ_lo : ℝ) • (1 : Matrix (Fin β_fb) (Fin β_fb) ℂ) = (γ_lo : ℂ) • 1 := by
        ext i j; simp [Matrix.one_apply, Complex.real_smul]
      have hR :
          W_af * ((γ_lo : ℝ) • (1 : Matrix (Fin β_fb) (Fin β_fb) ℂ)) * W_afᴴ =
            ((Real.sqrt snrDL : ℂ) * (γ_lo : ℂ) * (Real.sqrt snrDL : ℂ)) •
              (Dsqrt * (K * Kᴴ) * Dsqrtᴴ) := by
        rw [hW_conj', hW_smul, hγ1]
        simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul, Matrix.mul_assoc,
          mul_assoc]
      rw [hL, hR]; congr 1; rw [← hsq_s]; ring
    rw [hGaf_eq, hGlo_eq, Matrix.le_iff, show W_af * (D_a * (Psiᴴ * Psi + 1)⁻¹ * D_a) * W_afᴴ -
        W_af * ((γ_lo : ℝ) • (1 : Matrix (Fin β_fb) (Fin β_fb) ℂ)) * W_afᴴ =
        (W_afᴴ)ᴴ * (D_a * (Psiᴴ * Psi + 1)⁻¹ * D_a -
          (γ_lo : ℝ) • (1 : Matrix (Fin β_fb) (Fin β_fb) ℂ)) * W_afᴴ by
      rw [Matrix.conjTranspose_conjTranspose, Matrix.mul_sub, Matrix.sub_mul]]
    exact (Matrix.le_iff.mp hγ_le).conjTranspose_mul_mul_same W_afᴴ
  set lamMax := Finset.univ.sup' Finset.univ_nonempty lam
  have hlamMax_pos : 0 < lamMax :=
    lt_of_lt_of_le ((Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hlam i)
      ((Finset.inf'_le lam (Finset.mem_univ ⟨0, hr⟩)).trans
        (Finset.le_sup' lam (Finset.mem_univ ⟨0, hr⟩)))
  set μ_eig := hGlo_pos.isHermitian.eigenvalues
  set μMin := Finset.univ.inf' Finset.univ_nonempty μ_eig
  have hμMin_pos : 0 < μMin :=
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hGlo_pos.eigenvalues_pos i
  obtain ⟨c₁_mmse, _, x₀_mmse, hc₁_pos, _, _, hmmse_asymp⟩ :=
    (mmseDistortion_scaling_of_posDef hr hUh hlam hSigma X₀ hPos).1
  let c₂ : ℝ := lamMax * (r : ℝ) * μMin⁻¹
  have hc₂_pos : 0 < c₂ := by positivity
  have hasymp :
      HasAsympScaling
        (fun snrDL ↦
          afDistortion SigmaH ((Real.sqrt snrDL : ℂ) • X₀)
            (afSpreadingMatrix β_fb M κ μ SigmaH Uh X₀ snrDL))
        (fun snrDL ↦ snrDL⁻¹) := by
    refine ⟨c₁_mmse, c₂, max 1 x₀_mmse, hc₁_pos, hc₂_pos,
      lt_of_lt_of_le one_pos (le_max_left 1 x₀_mmse), fun snrDL hsnr ↦ ?_⟩
    have hsnr1 : (1 : ℝ) ≤ snrDL := le_trans (le_max_left 1 x₀_mmse) hsnr
    have hsnrx₀ : x₀_mmse ≤ snrDL := le_trans (le_max_right 1 x₀_mmse) hsnr
    have hlo : c₁_mmse * snrDL⁻¹ ≤
        afDistortion SigmaH ((Real.sqrt snrDL : ℂ) • X₀)
          (afSpreadingMatrix β_fb M κ μ SigmaH Uh X₀ snrDL) :=
      (hmmse_asymp snrDL hsnrx₀).1.trans (mmseDistortion_le_afDistortion hUh hlam hSigma _ _)
    have h1Glo_pos : ((1 : Matrix (Fin r) (Fin r) ℂ) + (snrDL : ℂ) • G_lo).PosDef := by
      have hsnrG_eq : (snrDL : ℂ) • G_lo = snrDL • G_lo := by
        ext i j; simp [Complex.real_smul]
      rw [hsnrG_eq]
      exact (Matrix.PosDef.one (n := Fin r) (R := ℂ)).add_posSemidef
        (hGlo_pos.posSemidef.smul (by linarith))
    have hle_sum :
        1 + (snrDL : ℂ) • G_lo ≤
          1 + afGramMatrix lam Uh ((Real.sqrt snrDL : ℂ) • X₀)
            (afSpreadingMatrix β_fb M κ μ SigmaH Uh X₀ snrDL) := by
      rw [Matrix.le_iff]
      simpa only [add_sub_add_left_eq_sub] using Matrix.le_iff.mp (hG_lo_le snrDL hsnr1)
    have htr_le :
        afDistortion SigmaH ((Real.sqrt snrDL : ℂ) • X₀)
            (afSpreadingMatrix β_fb M κ μ SigmaH Uh X₀ snrDL) ≤
          (Matrix.diagonal (fun i ↦ (lam i : ℂ)) * (1 + (snrDL : ℂ) • G_lo)⁻¹).trace.re := by
      rw [afDistortion_eq_trace_diagonal_mul_inv hUh hlam hSigma]
      exact trace_diagonal_mul_mono lam hlam (h1Glo_pos.inv_le_inv hle_sum)
    have htr_lamMax :
        (Matrix.diagonal (fun i ↦ (lam i : ℂ)) * (1 + (snrDL : ℂ) • G_lo)⁻¹).trace.re ≤
          lamMax * mmseUnitTrace ((snrDL : ℂ) • G_lo) := by
      rw [Matrix.trace, Complex.re_sum, mmseUnitTrace_def, Matrix.trace, Complex.re_sum,
        Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      simp only [Matrix.diag_apply, Matrix.diagonal_mul, Complex.re_ofReal_mul]
      exact mul_le_mul_of_nonneg_right (Finset.le_sup' lam (Finset.mem_univ i))
        (Complex.nonneg_iff.mp h1Glo_pos.inv.posSemidef.diag_nonneg).1
    have hutr_le : mmseUnitTrace ((snrDL : ℂ) • G_lo) ≤ (r : ℝ) * μMin⁻¹ * snrDL⁻¹ := by
      rw [mmseUnitTrace_smul_eq_sum_inv_one_add hGlo_pos.posSemidef (by linarith)]
      calc
        ∑ i : Fin r, (1 + snrDL * μ_eig i)⁻¹
            ≤ ∑ _i : Fin r, μMin⁻¹ * snrDL⁻¹ := by
                refine Finset.sum_le_sum fun i _ ↦ ?_
                have hle_i : μMin ≤ μ_eig i := Finset.inf'_le μ_eig (Finset.mem_univ i)
                have hprod : snrDL * μMin ≤ 1 + snrDL * μ_eig i := by nlinarith
                have hpos : 0 < snrDL * μMin := mul_pos (by linarith : 0 < snrDL) hμMin_pos
                exact (inv_anti₀ hpos hprod).trans_eq (by rw [mul_inv, mul_comm])
        _ = (r : ℝ) * μMin⁻¹ * snrDL⁻¹ := by simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
    have hhi :
        afDistortion SigmaH ((Real.sqrt snrDL : ℂ) • X₀)
            (afSpreadingMatrix β_fb M κ μ SigmaH Uh X₀ snrDL) ≤
          c₂ * snrDL⁻¹ :=
      (htr_le.trans htr_lamMax).trans
        ((mul_le_mul_of_nonneg_left hutr_le hlamMax_pos.le).trans_eq (by simp [c₂, mul_assoc]))
    exact ⟨hlo, hhi⟩
  refine ⟨hasymp, hasQualityScalingExponent_of_hasAsympScaling ?_⟩
  simpa only [Real.rpow_neg_one] using hasymp

/-! ### 4. Theorem 2 (`thm:af_distortion_modified`) and MMSE QSE dichotomy -/

/-- Analog feedback quality scaling exponent (QSE)
`α_{af}(r, β_tr, β_fb) = 1{min(β_tr, β_fb) ≥ r}` from equation `(34)`. -/
@[expose]
def afQSE (r β_tr β_fb : ℕ) : ℝ :=
  if r ≤ min β_tr β_fb then 1 else 0

/-- Definitional expansion of `afQSE`. -/
theorem afQSE_def (r β_tr β_fb : ℕ) :
    afQSE r β_tr β_fb = if r ≤ min β_tr β_fb then 1 else 0 :=
  rfl

/-- Linear MMSE quality scaling exponent `α_{mmse}(r, β_tr) = 1{β_tr ≥ r}`. -/
@[expose]
def mmseQSE (r β_tr : ℕ) : ℝ :=
  if r ≤ β_tr then 1 else 0

/-- Definitional expansion of `mmseQSE`. -/
theorem mmseQSE_def (r β_tr : ℕ) :
    mmseQSE r β_tr = if r ≤ β_tr then 1 else 0 :=
  rfl

/-- Canonical equivalence flattening `ChannelIndex M N` (`Fin N × Fin M`) to `Fin (M * N)`. -/
@[expose]
def channelIndexEquivFin (M N : ℕ) : ChannelIndex M N ≃ Fin (M * N) :=
  (Equiv.prodComm (Fin N) (Fin M)).trans finProdFinEquiv

/-- Canonical equivalence flattening `↥NpSet × Fin T_p` to `Fin (Fintype.card ↥NpSet * T_p)`. -/
@[expose]
def ofdmPilotEquivFin {N : ℕ} (NpSet : Finset (Fin N)) (T_p : ℕ) :
    (↥NpSet × Fin T_p) ≃ Fin (Fintype.card ↥NpSet * T_p) :=
  ((Fintype.equivFin ↥NpSet).prodCongr (Equiv.refl (Fin T_p))).trans finProdFinEquiv

private lemma conjTranspose_submatrix_eq {M N r β : ℕ}
    (Uh : Matrix (ChannelIndex M N) (Fin r) ℂ) (X : Matrix (ChannelIndex M N) (Fin β) ℂ) :
    (Uh.submatrix (channelIndexEquivFin M N).symm id)ᴴ *
        X.submatrix (channelIndexEquivFin M N).symm id =
      Uhᴴ * X := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply, id_eq]
  exact Fintype.sum_equiv (channelIndexEquivFin M N).symm _ _ fun _ ↦ rfl

private lemma ofdmTrainingMatrix_submatrix_gram {M N T_p r : ℕ} (NpSet : Finset (Fin N))
    (Uh : Matrix (ChannelIndex M N) (Fin r) ℂ)
    (Xsub : ↥NpSet → Matrix (Fin M) (Fin T_p) ℂ) :
    let Uh' := Uh.submatrix (channelIndexEquivFin M N).symm id
    let X₀ := (ofdmTrainingMatrix NpSet Xsub).submatrix
      (channelIndexEquivFin M N).symm (ofdmPilotEquivFin NpSet T_p).symm
    (Uh'ᴴ * X₀) * (Uh'ᴴ * X₀)ᴴ =
      (Uhᴴ * ofdmTrainingMatrix NpSet Xsub) * (Uhᴴ * ofdmTrainingMatrix NpSet Xsub)ᴴ := by
  intro Uh' X₀
  have hmul : Uh'ᴴ * X₀ =
      (Uhᴴ * ofdmTrainingMatrix NpSet Xsub).submatrix id (ofdmPilotEquivFin NpSet T_p).symm := by
    ext i j
    simp only [Uh', X₀, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply, id_eq]
    exact Fintype.sum_equiv (channelIndexEquivFin M N).symm _ _ fun _ ↦ rfl
  rw [hmul]
  ext i j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply, id_eq]
  exact Fintype.sum_equiv (ofdmPilotEquivFin NpSet T_p).symm _ _ fun _ ↦ rfl

private lemma af_qse_dichotomy_of_ae_posDef {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {n r β_tr : ℕ} (β_fb M : ℕ) (hM : 0 < M) (hr : 0 < r) (hβ : 0 < β_tr) {κ : ℝ} (hκ : 0 < κ)
    (μ : Fin n → ℂ) {lam : Fin r → ℝ} {Uh : Matrix (Fin n) (Fin r) ℂ} (hUh : Uhᴴ * Uh = 1)
    (hlam : ∀ i, 0 < lam i) (X₀ : Ω → Matrix (Fin n) (Fin β_tr) ℂ)
    (hAE : r ≤ min β_tr β_fb → ∀ᵐ ω ∂P, ((Uhᴴ * X₀ ω) * (Uhᴴ * X₀ ω)ᴴ).PosDef) :
    let SigmaH : Matrix (Fin n) (Fin n) ℂ :=
      Uh * Matrix.diagonal (fun i ↦ (lam i : ℂ)) * Uhᴴ
    (∃ Psi : Ω → ℝ → Matrix (Fin β_tr) (Fin β_fb) ℂ,
      ∀ᵐ ω ∂P,
        (∀ snrDL ≥ (0 : ℝ),
          IsValidAFSpreading M κ snrDL μ SigmaH
            ((Real.sqrt snrDL : ℂ) • X₀ ω) (Psi ω snrDL)) ∧
        HasAsympScaling
          (fun snrDL ↦
            afDistortion SigmaH ((Real.sqrt snrDL : ℂ) • X₀ ω) (Psi ω snrDL))
          (fun snrDL ↦ snrDL ^ (-afQSE r β_tr β_fb)) ∧
        HasQualityScalingExponent
          (fun snrDL ↦
            afDistortion SigmaH ((Real.sqrt snrDL : ℂ) • X₀ ω) (Psi ω snrDL))
          (afQSE r β_tr β_fb)) ∧
    (min β_tr β_fb < r →
      ∀ (ω : Ω) (Psi : ℝ → Matrix (Fin β_tr) (Fin β_fb) ℂ),
        HasAsympScaling
          (fun snrDL ↦
            afDistortion SigmaH ((Real.sqrt snrDL : ℂ) • X₀ ω) (Psi snrDL))
          (fun _ ↦ 1) ∧
        HasQualityScalingExponent
          (fun snrDL ↦
            afDistortion SigmaH ((Real.sqrt snrDL : ℂ) • X₀ ω) (Psi snrDL)) 0) := by
  intro SigmaH
  obtain ⟨hSigma_psd, _, _⟩ :=
    mmseDistortion_eq_trace_diagonal_mul_inv hUh hlam (rfl : SigmaH = _)
      (0 : Matrix (Fin n) (Fin β_tr) ℂ)
  refine ⟨⟨fun ω snrDL ↦ afSpreadingMatrix β_fb M κ μ SigmaH Uh (X₀ ω) snrDL, ?_⟩,
    fun hlt ω Psi ↦ afDistortion_scaling_of_lt_min hr hlt hUh hlam rfl (X₀ ω) Psi⟩
  by_cases hle : r ≤ min β_tr β_fb
  · filter_upwards [hAE hle] with ω hPos
    have hcase :
        (0 < r ∧ r ≤ min β_tr β_fb → ((Uhᴴ * X₀ ω) * (Uhᴴ * X₀ ω)ᴴ).PosDef) ∧
        (¬ (0 < r ∧ r ≤ min β_tr β_fb) → 0 < β_tr) := ⟨fun _ ↦ hPos, fun _ ↦ hβ⟩
    obtain ⟨hasymp, hqse⟩ :=
      @afDistortion_scaling_of_posDef n r β_tr β_fb M hM hr hle κ hκ μ lam Uh hUh hlam
        SigmaH rfl (X₀ ω) hPos
    refine ⟨fun snrDL hsnr ↦
        isValidAFSpreading_afSpreadingMatrix β_fb M hκ.le hsnr μ hSigma_psd Uh (X₀ ω) hcase,
      ?_, ?_⟩
    · simpa [afQSE_def, hle, Real.rpow_neg_one] using hasymp
    · simpa [afQSE_def, hle] using hqse
  · have hlt : min β_tr β_fb < r := Nat.lt_of_not_le hle
    refine ae_of_all _ fun ω ↦ ?_
    have hcase :
        (0 < r ∧ r ≤ min β_tr β_fb → ((Uhᴴ * X₀ ω) * (Uhᴴ * X₀ ω)ᴴ).PosDef) ∧
        (¬ (0 < r ∧ r ≤ min β_tr β_fb) → 0 < β_tr) := ⟨fun h ↦ absurd h.2 hle, fun _ ↦ hβ⟩
    obtain ⟨hasymp, hqse⟩ :=
      afDistortion_scaling_of_lt_min hr hlt hUh hlam rfl (X₀ ω)
        (fun snrDL ↦ afSpreadingMatrix β_fb M κ μ SigmaH Uh (X₀ ω) snrDL)
    refine ⟨fun snrDL hsnr ↦
        isValidAFSpreading_afSpreadingMatrix β_fb M hκ.le hsnr μ hSigma_psd Uh (X₀ ω) hcase,
      ?_, ?_⟩
    · simpa [afQSE_def, hle, neg_zero, Real.rpow_zero] using hasymp
    · simpa [afQSE_def, hle] using hqse

private lemma mmse_qse_dichotomy_of_ae_posDef {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {n r β_tr : ℕ} (hr : 0 < r) {lam : Fin r → ℝ} {Uh : Matrix (Fin n) (Fin r) ℂ}
    (hUh : Uhᴴ * Uh = 1) (hlam : ∀ i, 0 < lam i) (X₀ : Ω → Matrix (Fin n) (Fin β_tr) ℂ)
    (hAE : r ≤ β_tr → ∀ᵐ ω ∂P, ((Uhᴴ * X₀ ω) * (Uhᴴ * X₀ ω)ᴴ).PosDef) :
    let SigmaH : Matrix (Fin n) (Fin n) ℂ :=
      Uh * Matrix.diagonal (fun i ↦ (lam i : ℂ)) * Uhᴴ
    ∀ᵐ ω ∂P,
      HasAsympScaling
        (fun snrDL ↦ mmseDistortion SigmaH ((Real.sqrt snrDL : ℂ) • X₀ ω))
        (fun snrDL ↦ snrDL ^ (-mmseQSE r β_tr)) ∧
      HasQualityScalingExponent
        (fun snrDL ↦ mmseDistortion SigmaH ((Real.sqrt snrDL : ℂ) • X₀ ω))
        (mmseQSE r β_tr) := by
  intro SigmaH
  by_cases hle : r ≤ β_tr
  · filter_upwards [hAE hle] with ω hPos
    obtain ⟨hasymp, hqse⟩ := mmseDistortion_scaling_of_posDef hr hUh hlam rfl (X₀ ω) hPos
    exact ⟨by simpa [mmseQSE_def, hle, Real.rpow_neg_one] using hasymp,
      by simpa [mmseQSE_def, hle] using hqse⟩
  · refine ae_of_all _ fun ω ↦ ?_
    obtain ⟨hasymp, hqse⟩ :=
      mmseDistortion_scaling_of_lt hr (Nat.lt_of_not_le hle) hUh hlam rfl (X₀ ω)
    exact ⟨by simpa [mmseQSE_def, hle, neg_zero, Real.rpow_zero] using hasymp,
      by simpa [mmseQSE_def, hle] using hqse⟩

/-- **Theorem 2 (`\label{thm:af_distortion_modified}` — Analog Feedback QSE Dichotomy)**:
for a rank-`r` MIMO-OFDM channel `SigmaH = Uh * diagonal lam * Uhᴴ` with `0 < M`, `0 < r`,
`0 < β_tr`, `0 < κ`, and `Uhᴴ * Uh = 1`:
1. **Probability-one achievability**: there exists a power-normalized spreading strategy
   `Psi X₀ snrDL` such that for `a.e. X₀` under `isotropicPilotMeasure M N β_tr 1`,
   `IsValidAFSpreading M κ snrDL μ SigmaH ((Real.sqrt snrDL : ℂ) • X₀') (Psi X₀ snrDL)` holds
   for all `snrDL ≥ 0` (where `X₀'` is the flattened `Fin (M * N) × Fin β_tr` pilot matrix),
   and the AF estimation error scales as `Θ(snrDL ^ (-afQSE r β_tr β_fb))` with QSE
   `afQSE r β_tr β_fb = 1{min(β_tr, β_fb) ≥ r}`.
2. **Universal converse**: whenever `min β_tr β_fb < r`, for **every** pilot matrix `X₀` and
   **every** spreading matrix family `Psi : ℝ → Matrix (Fin β_tr) (Fin β_fb) ℂ`, the AF
   estimation error scales as `Θ(1)` with QSE `0`. -/
theorem thm_af_distortion_modified {M N r β_tr β_fb : ℕ} (hM : 0 < M) (hr : 0 < r)
    (hβ : 0 < β_tr) {κ : ℝ} (hκ : 0 < κ) (μ : Fin (M * N) → ℂ) {lam : Fin r → ℝ}
    {Uh : Matrix (ChannelIndex M N) (Fin r) ℂ} (hUh : Uhᴴ * Uh = 1) (hlam : ∀ i, 0 < lam i) :
    let e := channelIndexEquivFin M N
    let Uh' : Matrix (Fin (M * N)) (Fin r) ℂ := Uh.submatrix e.symm id
    let SigmaH : Matrix (Fin (M * N)) (Fin (M * N)) ℂ :=
      Uh' * Matrix.diagonal (fun i ↦ (lam i : ℂ)) * Uh'ᴴ
    (∃ Psi : Matrix (ChannelIndex M N) (Fin β_tr) ℂ → ℝ → Matrix (Fin β_tr) (Fin β_fb) ℂ,
      ∀ᵐ X₀ ∂isotropicPilotMeasure M N β_tr 1,
        (∀ snrDL ≥ (0 : ℝ),
          IsValidAFSpreading M κ snrDL μ SigmaH
            ((Real.sqrt snrDL : ℂ) • X₀.submatrix e.symm id) (Psi X₀ snrDL)) ∧
        HasAsympScaling
          (fun snrDL ↦
            afDistortion SigmaH ((Real.sqrt snrDL : ℂ) • X₀.submatrix e.symm id) (Psi X₀ snrDL))
          (fun snrDL ↦ snrDL ^ (-afQSE r β_tr β_fb)) ∧
        HasQualityScalingExponent
          (fun snrDL ↦
            afDistortion SigmaH ((Real.sqrt snrDL : ℂ) • X₀.submatrix e.symm id) (Psi X₀ snrDL))
          (afQSE r β_tr β_fb)) ∧
    (min β_tr β_fb < r →
      ∀ (X₀ : Matrix (ChannelIndex M N) (Fin β_tr) ℂ)
        (Psi : ℝ → Matrix (Fin β_tr) (Fin β_fb) ℂ),
        HasAsympScaling
          (fun snrDL ↦
            afDistortion SigmaH ((Real.sqrt snrDL : ℂ) • X₀.submatrix e.symm id) (Psi snrDL))
          (fun _ ↦ 1) ∧
        HasQualityScalingExponent
          (fun snrDL ↦
            afDistortion SigmaH ((Real.sqrt snrDL : ℂ) • X₀.submatrix e.symm id) (Psi snrDL))
          0) := by
  intro e Uh' SigmaH
  have hUh' : Uh'ᴴ * Uh' = 1 := by
    simpa only [Uh', e] using (conjTranspose_submatrix_eq Uh Uh).trans hUh
  refine af_qse_dichotomy_of_ae_posDef (isotropicPilotMeasure M N β_tr 1) β_fb M hM hr hβ hκ
    μ hUh' hlam (fun X₀ ↦ X₀.submatrix e.symm id) fun hle ↦ ?_
  have hUh_pos : (Uhᴴ * Uh).PosDef := by rw [hUh]; exact Matrix.PosDef.one
  filter_upwards [ae_posDef_isotropicPilotMeasure Uh hUh_pos (le_trans hle (min_le_left _ _))]
    with X₀ hPos
  simpa only [Uh', e, conjTranspose_submatrix_eq Uh X₀] using hPos

/-- **OFDM Analog Feedback QSE Dichotomy**: under `ofdmPilotMeasure M N T_p NpSet 1` with
`0 < M`, `0 < r`, `0 < T_p`, `NpSet.Nonempty`, `0 < κ`, `Uhᴴ * Uh = 1`, and multi-subcarrier
observability `r ≤ min (Fintype.card ↥NpSet * T_p) β_fb → HasOFDMPilotObservability NpSet T_p Uh`
(requiring only `r ≤ N_p * T_p` in the full-rank branch and NO rank restriction in the
`min(β_tr, β_fb) < r` converse branch), analog feedback with `β_tr := Fintype.card ↥NpSet * T_p`
pilots achieves QSE `afQSE r β_tr β_fb = 1{min(β_tr, β_fb) ≥ r}` almost surely, and QSE `0` for
every spreading matrix whenever `min(β_tr, β_fb) < r`. -/
theorem thm_af_distortion_modified_ofdm {M N T_p r β_fb : ℕ} (hM : 0 < M) (hr : 0 < r)
    (hTp : 0 < T_p) (NpSet : Finset (Fin N)) (hNp : NpSet.Nonempty) {κ : ℝ} (hκ : 0 < κ)
    (μ : Fin (M * N) → ℂ) {lam : Fin r → ℝ} {Uh : Matrix (ChannelIndex M N) (Fin r) ℂ}
    (hUh : Uhᴴ * Uh = 1) (hlam : ∀ i, 0 < lam i)
    (hObs : r ≤ min (Fintype.card ↥NpSet * T_p) β_fb → HasOFDMPilotObservability NpSet T_p Uh) :
    let β_tr := Fintype.card ↥NpSet * T_p
    let e := channelIndexEquivFin M N
    let eCol := ofdmPilotEquivFin NpSet T_p
    let Uh' : Matrix (Fin (M * N)) (Fin r) ℂ := Uh.submatrix e.symm id
    let SigmaH : Matrix (Fin (M * N)) (Fin (M * N)) ℂ :=
      Uh' * Matrix.diagonal (fun i ↦ (lam i : ℂ)) * Uh'ᴴ
    (∃ Psi : (↥NpSet → Matrix (Fin M) (Fin T_p) ℂ) → ℝ → Matrix (Fin β_tr) (Fin β_fb) ℂ,
      ∀ᵐ Xsub ∂ofdmPilotMeasure M N T_p NpSet 1,
        let X₀ : Matrix (Fin (M * N)) (Fin β_tr) ℂ :=
          (ofdmTrainingMatrix NpSet Xsub).submatrix e.symm eCol.symm
        (∀ snrDL ≥ (0 : ℝ),
          IsValidAFSpreading M κ snrDL μ SigmaH ((Real.sqrt snrDL : ℂ) • X₀) (Psi Xsub snrDL)) ∧
        HasAsympScaling
          (fun snrDL ↦
            afDistortion SigmaH ((Real.sqrt snrDL : ℂ) • X₀) (Psi Xsub snrDL))
          (fun snrDL ↦ snrDL ^ (-afQSE r β_tr β_fb)) ∧
        HasQualityScalingExponent
          (fun snrDL ↦
            afDistortion SigmaH ((Real.sqrt snrDL : ℂ) • X₀) (Psi Xsub snrDL))
          (afQSE r β_tr β_fb)) ∧
    (min β_tr β_fb < r →
      ∀ (Xsub : ↥NpSet → Matrix (Fin M) (Fin T_p) ℂ)
        (Psi : ℝ → Matrix (Fin β_tr) (Fin β_fb) ℂ),
        let X₀ : Matrix (Fin (M * N)) (Fin β_tr) ℂ :=
          (ofdmTrainingMatrix NpSet Xsub).submatrix e.symm eCol.symm
        HasAsympScaling
          (fun snrDL ↦ afDistortion SigmaH ((Real.sqrt snrDL : ℂ) • X₀) (Psi snrDL))
          (fun _ ↦ 1) ∧
        HasQualityScalingExponent
          (fun snrDL ↦ afDistortion SigmaH ((Real.sqrt snrDL : ℂ) • X₀) (Psi snrDL)) 0) := by
  intro β_tr e eCol Uh' SigmaH
  have hβ : 0 < β_tr := Nat.mul_pos (Fintype.card_coe NpSet ▸ hNp.card_pos) hTp
  have hUh' : Uh'ᴴ * Uh' = 1 := by
    simpa only [Uh', e] using (conjTranspose_submatrix_eq Uh Uh).trans hUh
  refine af_qse_dichotomy_of_ae_posDef (ofdmPilotMeasure M N T_p NpSet 1) β_fb M hM hr hβ hκ
    μ hUh' hlam (fun Xsub ↦ (ofdmTrainingMatrix NpSet Xsub).submatrix e.symm eCol.symm)
    fun hle ↦ ?_
  filter_upwards [ae_posDef_ofdmPilotMeasure NpSet Uh (hObs hle)] with Xsub hPos
  simpa only [Uh', e, eCol, ofdmTrainingMatrix_submatrix_gram NpSet Uh Xsub] using hPos

/-- **Linear MMSE QSE Dichotomy (Wideband Isotropic Pilots)**:
for `a.e. X₀` under `isotropicPilotMeasure M N β_tr 1`, the linear MMSE channel estimation
distortion scales as `Θ(snrDL ^ (-mmseQSE r β_tr))` with quality scaling exponent
`mmseQSE r β_tr = 1{β_tr ≥ r}`. -/
theorem thm_mmse_qse_dichotomy {M N r β_tr : ℕ} (hr : 0 < r) {lam : Fin r → ℝ}
    {Uh : Matrix (ChannelIndex M N) (Fin r) ℂ} (hUh : Uhᴴ * Uh = 1) (hlam : ∀ i, 0 < lam i) :
    let e := channelIndexEquivFin M N
    let Uh' : Matrix (Fin (M * N)) (Fin r) ℂ := Uh.submatrix e.symm id
    let SigmaH : Matrix (Fin (M * N)) (Fin (M * N)) ℂ :=
      Uh' * Matrix.diagonal (fun i ↦ (lam i : ℂ)) * Uh'ᴴ
    ∀ᵐ X₀ ∂isotropicPilotMeasure M N β_tr 1,
      HasAsympScaling
        (fun snrDL ↦ mmseDistortion SigmaH ((Real.sqrt snrDL : ℂ) • X₀.submatrix e.symm id))
        (fun snrDL ↦ snrDL ^ (-mmseQSE r β_tr)) ∧
      HasQualityScalingExponent
        (fun snrDL ↦ mmseDistortion SigmaH ((Real.sqrt snrDL : ℂ) • X₀.submatrix e.symm id))
        (mmseQSE r β_tr) := by
  intro e Uh' SigmaH
  have hUh' : Uh'ᴴ * Uh' = 1 := by
    simpa only [Uh', e] using (conjTranspose_submatrix_eq Uh Uh).trans hUh
  refine mmse_qse_dichotomy_of_ae_posDef (isotropicPilotMeasure M N β_tr 1) hr hUh' hlam
    (fun X₀ ↦ X₀.submatrix e.symm id) fun hle ↦ ?_
  have hUh_pos : (Uhᴴ * Uh).PosDef := by rw [hUh]; exact Matrix.PosDef.one
  filter_upwards [ae_posDef_isotropicPilotMeasure Uh hUh_pos hle] with X₀ hPos
  simpa only [Uh', e, conjTranspose_submatrix_eq Uh X₀] using hPos

/-- **Linear MMSE QSE Dichotomy (OFDM Pilots)**:
under `ofdmPilotMeasure M N T_p NpSet 1` with `0 < r`, `Uhᴴ * Uh = 1`, and multi-subcarrier
observability `r ≤ Fintype.card ↥NpSet * T_p → HasOFDMPilotObservability NpSet T_p Uh`, the linear
MMSE channel estimation distortion scales as
`Θ(snrDL ^ (-mmseQSE r (Fintype.card ↥NpSet * T_p)))` almost surely with QSE
`mmseQSE r (Fintype.card ↥NpSet * T_p) = 1{Fintype.card ↥NpSet * T_p ≥ r}`. -/
theorem thm_mmse_qse_dichotomy_ofdm {M N T_p r : ℕ} (hr : 0 < r)
    (NpSet : Finset (Fin N)) {lam : Fin r → ℝ}
    {Uh : Matrix (ChannelIndex M N) (Fin r) ℂ} (hUh : Uhᴴ * Uh = 1) (hlam : ∀ i, 0 < lam i)
    (hObs : r ≤ Fintype.card ↥NpSet * T_p → HasOFDMPilotObservability NpSet T_p Uh) :
    let β_tr := Fintype.card ↥NpSet * T_p
    let e := channelIndexEquivFin M N
    let eCol := ofdmPilotEquivFin NpSet T_p
    let Uh' : Matrix (Fin (M * N)) (Fin r) ℂ := Uh.submatrix e.symm id
    let SigmaH : Matrix (Fin (M * N)) (Fin (M * N)) ℂ :=
      Uh' * Matrix.diagonal (fun i ↦ (lam i : ℂ)) * Uh'ᴴ
    ∀ᵐ Xsub ∂ofdmPilotMeasure M N T_p NpSet 1,
      let X₀ : Matrix (Fin (M * N)) (Fin β_tr) ℂ :=
        (ofdmTrainingMatrix NpSet Xsub).submatrix e.symm eCol.symm
      HasAsympScaling
        (fun snrDL ↦ mmseDistortion SigmaH ((Real.sqrt snrDL : ℂ) • X₀))
        (fun snrDL ↦ snrDL ^ (-mmseQSE r β_tr)) ∧
      HasQualityScalingExponent
        (fun snrDL ↦ mmseDistortion SigmaH ((Real.sqrt snrDL : ℂ) • X₀))
        (mmseQSE r β_tr) := by
  intro β_tr e eCol Uh' SigmaH
  have hUh' : Uh'ᴴ * Uh' = 1 := by
    simpa only [Uh', e] using (conjTranspose_submatrix_eq Uh Uh).trans hUh
  refine mmse_qse_dichotomy_of_ae_posDef (ofdmPilotMeasure M N T_p NpSet 1) hr hUh' hlam
    (fun Xsub ↦ (ofdmTrainingMatrix NpSet Xsub).submatrix e.symm eCol.symm) fun hle ↦ ?_
  filter_upwards [ae_posDef_ofdmPilotMeasure NpSet Uh (hObs hle)] with Xsub hPos
  simpa only [Uh', e, eCol, ofdmTrainingMatrix_submatrix_gram NpSet Uh Xsub] using hPos

end Papers.arxiv_2207_10591

end
