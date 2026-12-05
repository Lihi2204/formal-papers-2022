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

public import Mathlib.Analysis.Matrix.Spectrum
public import Papers.arxiv_2207_10591.ChannelModel

import PaperLib.Analysis.Matrix.UnitarySVD
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Spectral MMSE Analysis and Woodbury Distortion Sandwich

This module formalizes the spectral and Sherman–Morrison–Woodbury MMSE distortion decomposition,
trace sandwich bounds, and deterministic high-SNR scaling laws under standard Lean axioms.

## Main declarations

* **Spectral & Woodbury MMSE decomposition**: `mmseGramMatrix`, `mmseUnitTrace`,
  `mmseGramMatrix_posSemidef`, `mmseGramMatrix_smul_sqrt`, `mmseUnitTrace_nonneg`,
  `mmseDistortion_eq_trace_diagonal_mul_inv`, `mmseDistortion_sandwich`,
  `mmseUnitTrace_smul_eq_sum_inv_one_add`, `mmseUnitTrace_eq_sum_inv_one_add`,
  `mmseDistortion_bounds_of_not_posDef`, `mmseDistortion_scaling_of_not_posDef`,
  `mmseDistortion_scaling_of_lt`, and `mmseDistortion_scaling_of_posDef`.

## Source correspondence

Formalizes Appendix `\label{app:rate_asymp_thm_proof}` (Part I, lines 827–866,
`\label{eq:Dmmse}`–`\label{eq:tr_expansion_0}`) in
`main-one-col.tex` (`arXiv:2207.10591v1`).

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped Matrix ComplexOrder MatrixOrder ENNReal

namespace Papers.arxiv_2207_10591

/-! ### 1. Spectral & Woodbury MMSE decomposition -/

/-- Effective whitened pilot Gram matrix
`G = D^(1/2) * Uhᴴ * Xtr * Xtrᴴ * Uh * D^(1/2)` associated with channel covariance eigenvalues
`lam`, eigenvector matrix `Uh`, and downlink training matrix `Xtr`. -/
@[expose]
def mmseGramMatrix {n r p : ℕ} (lam : Fin r → ℝ) (Uh : Matrix (Fin n) (Fin r) ℂ)
    (Xtr : Matrix (Fin n) (Fin p) ℂ) : Matrix (Fin r) (Fin r) ℂ :=
  let Dsqrt : Matrix (Fin r) (Fin r) ℂ := Matrix.diagonal fun i ↦ (Real.sqrt (lam i) : ℂ)
  Dsqrt * (Uhᴴ * Xtr * Xtrᴴ * Uh) * Dsqrt

/-- Definitional expansion of `mmseGramMatrix`. -/
theorem mmseGramMatrix_def {n r p : ℕ} (lam : Fin r → ℝ) (Uh : Matrix (Fin n) (Fin r) ℂ)
    (Xtr : Matrix (Fin n) (Fin p) ℂ) :
    mmseGramMatrix lam Uh Xtr =
      (Matrix.diagonal fun i ↦ (Real.sqrt (lam i) : ℂ)) * (Uhᴴ * Xtr * Xtrᴴ * Uh) *
        (Matrix.diagonal fun i ↦ (Real.sqrt (lam i) : ℂ)) := by
  rfl

/-- Normalized trace `Re (Tr ((1 + G)⁻¹))` governing the high-SNR decay of linear MMSE
channel estimation distortion. -/
@[expose]
def mmseUnitTrace {r : ℕ} (G : Matrix (Fin r) (Fin r) ℂ) : ℝ :=
  ((1 + G)⁻¹).trace.re

/-- Definitional expansion of `mmseUnitTrace`. -/
theorem mmseUnitTrace_def {r : ℕ} (G : Matrix (Fin r) (Fin r) ℂ) :
    mmseUnitTrace G = ((1 + G)⁻¹).trace.re := by
  rfl

private lemma diagonal_ofReal_conjTranspose {r : ℕ} (f : Fin r → ℝ) :
    (Matrix.diagonal fun i ↦ (f i : ℂ))ᴴ = Matrix.diagonal fun i ↦ (f i : ℂ) := by
  rw [Matrix.diagonal_conjTranspose]
  congr 1
  funext i
  exact Complex.conj_ofReal (f i)

private lemma diagonal_sqrt_mul_self {r : ℕ} {lam : Fin r → ℝ} (hlam : ∀ i, 0 ≤ lam i) :
    (Matrix.diagonal fun i ↦ (Real.sqrt (lam i) : ℂ)) *
        (Matrix.diagonal fun i ↦ (Real.sqrt (lam i) : ℂ)) =
      Matrix.diagonal fun i ↦ (lam i : ℂ) := by
  rw [Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hlam i)]

private lemma diagonal_sqrt_isUnit {r : ℕ} {lam : Fin r → ℝ} (hlam : ∀ i, 0 < lam i) :
    IsUnit (Matrix.diagonal fun i ↦ (Real.sqrt (lam i) : ℂ)) := by
  refine ⟨⟨Matrix.diagonal fun i ↦ (Real.sqrt (lam i) : ℂ),
    Matrix.diagonal fun i ↦ ((Real.sqrt (lam i))⁻¹ : ℂ), ?_, ?_⟩, rfl⟩
  · rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext i
    exact_mod_cast mul_inv_cancel₀ (Real.sqrt_pos.mpr (hlam i)).ne'
  · rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext i
    exact_mod_cast inv_mul_cancel₀ (Real.sqrt_pos.mpr (hlam i)).ne'

private lemma sub_mul_inv_one_add {r : ℕ} {G : Matrix (Fin r) (Fin r) ℂ} (hG : G.PosSemidef) :
    (1 : Matrix (Fin r) (Fin r) ℂ) - G * (1 + G)⁻¹ = (1 + G)⁻¹ := by
  have h1G : ((1 : Matrix (Fin r) (Fin r) ℂ) + G).PosDef :=
    (Matrix.PosDef.one (n := Fin r) (R := ℂ)).add_posSemidef hG
  have hdet : IsUnit ((1 : Matrix (Fin r) (Fin r) ℂ) + G).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp h1G.isUnit
  have hmul : ((1 : Matrix (Fin r) (Fin r) ℂ) + G) * (1 + G)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ hdet
  rw [Matrix.add_mul, Matrix.one_mul] at hmul
  exact (eq_sub_of_add_eq hmul).symm

private lemma mul_inv_one_add_mul_eq_sub {r : ℕ} {G : Matrix (Fin r) (Fin r) ℂ}
    (hG : G.PosSemidef) :
    G - G * (1 + G)⁻¹ * G = (1 : Matrix (Fin r) (Fin r) ℂ) - (1 + G)⁻¹ := by
  have h1G : ((1 : Matrix (Fin r) (Fin r) ℂ) + G).PosDef :=
    (Matrix.PosDef.one (n := Fin r) (R := ℂ)).add_posSemidef hG
  have hdet : IsUnit ((1 : Matrix (Fin r) (Fin r) ℂ) + G).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp h1G.isUnit
  have hmulL : (1 + G)⁻¹ * ((1 : Matrix (Fin r) (Fin r) ℂ) + G) = 1 :=
    Matrix.nonsing_inv_mul _ hdet
  rw [Matrix.mul_add, Matrix.mul_one] at hmulL
  have hleft : (1 + G)⁻¹ * G = 1 - (1 + G)⁻¹ := eq_sub_of_add_eq' hmulL
  have hright : G * (1 + G)⁻¹ = 1 - (1 + G)⁻¹ := by
    have hmulR : ((1 : Matrix (Fin r) (Fin r) ℂ) + G) * (1 + G)⁻¹ = 1 :=
      Matrix.mul_nonsing_inv _ hdet
    rw [Matrix.add_mul, Matrix.one_mul, add_comm] at hmulR
    exact eq_sub_of_add_eq hmulR
  calc
    G - G * (1 + G)⁻¹ * G
        = G - (1 - (1 + G)⁻¹) * G := by rw [hright]
    _ = G - (G - (1 + G)⁻¹ * G) := by rw [Matrix.sub_mul, Matrix.one_mul]
    _ = (1 + G)⁻¹ * G := sub_sub_cancel G _
    _ = 1 - (1 + G)⁻¹ := hleft

private lemma trace_diagonal_mul_posSemidef_sandwich {r : ℕ} (hr : 0 < r)
    (lam : Fin r → ℝ) {Q : Matrix (Fin r) (Fin r) ℂ} (hQ : Q.PosSemidef) :
    let hne : (Finset.univ : Finset (Fin r)).Nonempty :=
      ⟨(⟨0, hr⟩ : Fin r), Finset.mem_univ (⟨0, hr⟩ : Fin r)⟩
    Finset.univ.inf' hne lam * Q.trace.re ≤
        (Matrix.diagonal (fun i ↦ (lam i : ℂ)) * Q).trace.re ∧
      (Matrix.diagonal (fun i ↦ (lam i : ℂ)) * Q).trace.re ≤
        Finset.univ.sup' hne lam * Q.trace.re := by
  intro hne
  set lamMin := Finset.univ.inf' hne lam
  set lamMax := Finset.univ.sup' hne lam
  have hdiag_nonneg : ∀ i : Fin r, 0 ≤ (Q i i).re :=
    fun i ↦ (Complex.nonneg_iff.mp hQ.diag_nonneg).1
  have htr_eq :
      (Matrix.diagonal (fun i ↦ (lam i : ℂ)) * Q).trace.re =
        ∑ i : Fin r, lam i * (Q i i).re := by
    rw [Matrix.trace, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Matrix.diag_apply, Matrix.diagonal_mul]
  have hQtr_eq : Q.trace.re = ∑ i : Fin r, (Q i i).re := by
    rw [Matrix.trace, Complex.re_sum]
    rfl
  rw [htr_eq, hQtr_eq, Finset.mul_sum, Finset.mul_sum]
  refine ⟨Finset.sum_le_sum fun i _ ↦ ?_, Finset.sum_le_sum fun i _ ↦ ?_⟩
  · exact mul_le_mul_of_nonneg_right (Finset.inf'_le lam (Finset.mem_univ i)) (hdiag_nonneg i)
  · exact mul_le_mul_of_nonneg_right (Finset.le_sup' lam (Finset.mem_univ i)) (hdiag_nonneg i)

/-- The effective MMSE Gram matrix `mmseGramMatrix lam Uh Xtr` is always positive semidefinite. -/
theorem mmseGramMatrix_posSemidef {n r p : ℕ} (lam : Fin r → ℝ)
    (Uh : Matrix (Fin n) (Fin r) ℂ) (Xtr : Matrix (Fin n) (Fin p) ℂ) :
    (mmseGramMatrix lam Uh Xtr).PosSemidef := by
  let Dsqrt : Matrix (Fin r) (Fin r) ℂ := Matrix.diagonal fun i ↦ (Real.sqrt (lam i) : ℂ)
  let B : Matrix (Fin p) (Fin r) ℂ := Xtrᴴ * Uh * Dsqrt
  have hB : Bᴴ * B = mmseGramMatrix lam Uh Xtr := by
    rw [mmseGramMatrix_def]
    dsimp only [B]
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      diagonal_ofReal_conjTranspose (fun i ↦ Real.sqrt (lam i))]
    simp only [Dsqrt, Matrix.mul_assoc]
  rw [← hB]
  exact Matrix.posSemidef_conjTranspose_mul_self B

/-- Scaling `X₀` by `Real.sqrt snrDL` (`0 ≤ snrDL`) scales `mmseGramMatrix` by `snrDL`. -/
theorem mmseGramMatrix_smul_sqrt {n r p : ℕ} (lam : Fin r → ℝ)
    (Uh : Matrix (Fin n) (Fin r) ℂ) (X₀ : Matrix (Fin n) (Fin p) ℂ)
    {snrDL : ℝ} (hsnr : 0 ≤ snrDL) :
    mmseGramMatrix lam Uh ((Real.sqrt snrDL : ℂ) • X₀) =
      (snrDL : ℂ) • mmseGramMatrix lam Uh X₀ := by
  rw [mmseGramMatrix_def, mmseGramMatrix_def]
  have hconj : ((Real.sqrt snrDL : ℂ) • X₀)ᴴ = (Real.sqrt snrDL : ℂ) • X₀ᴴ := by
    rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal]
  have hsq : (Real.sqrt snrDL : ℂ) * (Real.sqrt snrDL : ℂ) = (snrDL : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hsnr]
  rw [hconj]
  simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, hsq]

/-- For any positive-semidefinite matrix `G`, `mmseUnitTrace G` is nonnegative. -/
theorem mmseUnitTrace_nonneg {r : ℕ} {G : Matrix (Fin r) (Fin r) ℂ} (hG : G.PosSemidef) :
    0 ≤ mmseUnitTrace G := by
  rw [mmseUnitTrace_def]
  have h1G : ((1 : Matrix (Fin r) (Fin r) ℂ) + G).PosDef :=
    (Matrix.PosDef.one (n := Fin r) (R := ℂ)).add_posSemidef hG
  exact (Complex.nonneg_iff.mp h1G.inv.posSemidef.trace_nonneg).1

/-- Woodbury spectral representation of linear MMSE distortion: when `Uhᴴ * Uh = 1`,
`∀ i, 0 < lam i`, and `SigmaH = Uh * diagonal lam * Uhᴴ`, both `SigmaH` and
`mmseGramMatrix lam Uh Xtr` are positive semidefinite and
`mmseDistortion SigmaH Xtr = (diagonal lam * (1 + mmseGramMatrix lam Uh Xtr)⁻¹).trace.re`. -/
theorem mmseDistortion_eq_trace_diagonal_mul_inv {n r p : ℕ} {lam : Fin r → ℝ}
    {Uh : Matrix (Fin n) (Fin r) ℂ} (hUh : Uhᴴ * Uh = 1) (hlam : ∀ i, 0 < lam i)
    {SigmaH : Matrix (Fin n) (Fin n) ℂ}
    (hSigma : SigmaH = Uh * Matrix.diagonal (fun i ↦ (lam i : ℂ)) * Uhᴴ)
    (Xtr : Matrix (Fin n) (Fin p) ℂ) :
    SigmaH.PosSemidef ∧ (mmseGramMatrix lam Uh Xtr).PosSemidef ∧
      mmseDistortion SigmaH Xtr =
        (Matrix.diagonal (fun i ↦ (lam i : ℂ)) * (1 + mmseGramMatrix lam Uh Xtr)⁻¹).trace.re := by
  let Dsqrt : Matrix (Fin r) (Fin r) ℂ := Matrix.diagonal fun i ↦ (Real.sqrt (lam i) : ℂ)
  let Ufull : Matrix (Fin n) (Fin r) ℂ := Uh * Dsqrt
  let G := mmseGramMatrix lam Uh Xtr
  have hG : G.PosSemidef := mmseGramMatrix_posSemidef lam Uh Xtr
  have hDsqrt_conj : Dsqrtᴴ = Dsqrt := diagonal_ofReal_conjTranspose _
  have hDsqrt_sq : Dsqrt * Dsqrt = Matrix.diagonal fun i ↦ (lam i : ℂ) :=
    diagonal_sqrt_mul_self fun i ↦ (hlam i).le
  have hSigma_eq : SigmaH = Ufull * Ufullᴴ := by
    rw [hSigma, ← hDsqrt_sq]
    simp only [Ufull, Matrix.conjTranspose_mul, hDsqrt_conj, Matrix.mul_assoc]
  have hSigma_psd : SigmaH.PosSemidef := by
    rw [hSigma_eq]
    exact Matrix.posSemidef_self_mul_conjTranspose Ufull
  refine ⟨hSigma_psd, hG, ?_⟩
  let W : Matrix (Fin p) (Fin r) ℂ := Xtrᴴ * Ufull
  have hWW : Wᴴ * W = G := by
    simp only [W, G, mmseGramMatrix_def, Ufull, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hDsqrt_conj, Dsqrt, Matrix.mul_assoc]
  have h1WW_pos : ((1 : Matrix (Fin p) (Fin p) ℂ) + W * Wᴴ).PosDef :=
    (Matrix.PosDef.one (n := Fin p) (R := ℂ)).add_posSemidef
      (Matrix.posSemidef_self_mul_conjTranspose W)
  have hpush : (1 + W * Wᴴ)⁻¹ * W = W * (1 + G)⁻¹ := by
    rw [← hWW]
    exact Matrix.one_add_mul_inv_mul_eq h1WW_pos.isUnit
  have hcov : mmseCovariance SigmaH Xtr = Ufull * (G * (1 + G)⁻¹) * Ufullᴴ := by
    have hXSX : Xtrᴴ * SigmaH * Xtr + 1 = 1 + W * Wᴴ := by
      rw [hSigma_eq, add_comm]
      simp only [W, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    have hSX : SigmaH * Xtr = Ufull * Wᴴ := by
      rw [hSigma_eq]
      simp only [W, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    have hXS : Xtrᴴ * SigmaH = W * Ufullᴴ := by
      rw [hSigma_eq]
      simp only [W, Matrix.mul_assoc]
    calc
      mmseCovariance SigmaH Xtr
          = (SigmaH * Xtr) * (Xtrᴴ * SigmaH * Xtr + 1)⁻¹ * (Xtrᴴ * SigmaH) := by
              rw [mmseCovariance_def]
              simp only [Matrix.mul_assoc]
      _ = (Ufull * Wᴴ) * (1 + W * Wᴴ)⁻¹ * (W * Ufullᴴ) := by
              rw [hSX, hXSX, hXS]
      _ = Ufull * (Wᴴ * ((1 + W * Wᴴ)⁻¹ * W)) * Ufullᴴ := by
              simp only [Matrix.mul_assoc]
      _ = Ufull * (G * (1 + G)⁻¹) * Ufullᴴ := by
              rw [hpush, ← Matrix.mul_assoc Wᴴ W _, hWW]
  have herr : SigmaH - mmseCovariance SigmaH Xtr = Uh * Dsqrt * (1 + G)⁻¹ * Dsqrt * Uhᴴ := by
    calc
      SigmaH - mmseCovariance SigmaH Xtr
          = Ufull * Ufullᴴ - Ufull * (G * (1 + G)⁻¹) * Ufullᴴ := by
              conv_lhs => enter [1]; rw [hSigma_eq]
              conv_lhs => enter [2]; rw [hcov]
      _ = Ufull * (1 - G * (1 + G)⁻¹) * Ufullᴴ := by
              rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
      _ = Ufull * (1 + G)⁻¹ * Ufullᴴ := by rw [sub_mul_inv_one_add hG]
      _ = Uh * Dsqrt * (1 + G)⁻¹ * Dsqrt * Uhᴴ := by
              simp only [Ufull, Matrix.conjTranspose_mul, hDsqrt_conj, Matrix.mul_assoc]
  rw [mmseDistortion_def, herr]
  congr 1
  calc
    (Uh * Dsqrt * (1 + G)⁻¹ * Dsqrt * Uhᴴ).trace
        = (Uhᴴ * (Uh * Dsqrt * (1 + G)⁻¹ * Dsqrt)).trace := Matrix.trace_mul_comm _ Uhᴴ
    _ = ((Uhᴴ * Uh) * Dsqrt * (1 + G)⁻¹ * Dsqrt).trace := by
          simp only [Matrix.mul_assoc]
    _ = (Dsqrt * (1 + G)⁻¹ * Dsqrt).trace := by
          rw [hUh, Matrix.one_mul]
    _ = (Dsqrt * (Dsqrt * (1 + G)⁻¹)).trace := by
          rw [Matrix.trace_mul_comm (Dsqrt * (1 + G)⁻¹) Dsqrt]
    _ = ((Dsqrt * Dsqrt) * (1 + G)⁻¹).trace := by
          rw [← Matrix.mul_assoc]
    _ = (Matrix.diagonal (fun i ↦ (lam i : ℂ)) * (1 + G)⁻¹).trace := by
          rw [hDsqrt_sq]

/-- Two-sided eigenvalue sandwich for linear MMSE distortion when `0 < r`:
`lamMin * mmseUnitTrace (mmseGramMatrix lam Uh Xtr) ≤ mmseDistortion SigmaH Xtr` and
`mmseDistortion SigmaH Xtr ≤ lamMax * mmseUnitTrace (mmseGramMatrix lam Uh Xtr)`. -/
theorem mmseDistortion_sandwich {n r p : ℕ} (hr : 0 < r) {lam : Fin r → ℝ}
    {Uh : Matrix (Fin n) (Fin r) ℂ} (hUh : Uhᴴ * Uh = 1) (hlam : ∀ i, 0 < lam i)
    {SigmaH : Matrix (Fin n) (Fin n) ℂ}
    (hSigma : SigmaH = Uh * Matrix.diagonal (fun i ↦ (lam i : ℂ)) * Uhᴴ)
    (Xtr : Matrix (Fin n) (Fin p) ℂ) :
    let _ : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
    let lamMin := Finset.univ.inf' Finset.univ_nonempty lam
    let lamMax := Finset.univ.sup' Finset.univ_nonempty lam
    lamMin * mmseUnitTrace (mmseGramMatrix lam Uh Xtr) ≤ mmseDistortion SigmaH Xtr ∧
      mmseDistortion SigmaH Xtr ≤ lamMax * mmseUnitTrace (mmseGramMatrix lam Uh Xtr) := by
  let _ : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  obtain ⟨_, hG, hdist⟩ := mmseDistortion_eq_trace_diagonal_mul_inv hUh hlam hSigma Xtr
  have h1G : ((1 : Matrix (Fin r) (Fin r) ℂ) + mmseGramMatrix lam Uh Xtr).PosDef :=
    (Matrix.PosDef.one (n := Fin r) (R := ℂ)).add_posSemidef hG
  rw [hdist, mmseUnitTrace_def]
  exact trace_diagonal_mul_posSemidef_sandwich hr lam h1G.inv.posSemidef

/-- Spectral expansion of `mmseUnitTrace ((snrDL : ℂ) • G)` for `0 ≤ snrDL` and
positive-semidefinite `G`. -/
theorem mmseUnitTrace_smul_eq_sum_inv_one_add {r : ℕ} {G : Matrix (Fin r) (Fin r) ℂ}
    (hG : G.PosSemidef) {snrDL : ℝ} (hsnr : 0 ≤ snrDL) :
    mmseUnitTrace ((snrDL : ℂ) • G) =
      ∑ i : Fin r, (1 + snrDL * hG.isHermitian.eigenvalues i)⁻¹ := by
  let U : Matrix.unitaryGroup (Fin r) ℂ := hG.isHermitian.eigenvectorUnitary
  let μ : Fin r → ℝ := hG.isHermitian.eigenvalues
  have hU_spec : G = (U : Matrix (Fin r) (Fin r) ℂ) *
      Matrix.diagonal (fun i ↦ (μ i : ℂ)) * (U : Matrix (Fin r) (Fin r) ℂ)ᴴ :=
    hG.isHermitian.spectral_theorem
  have hU_right : (U : Matrix (Fin r) (Fin r) ℂ) * (U : Matrix (Fin r) (Fin r) ℂ)ᴴ = 1 :=
    Matrix.mem_unitaryGroup_iff.mp U.property
  have hU_left : (U : Matrix (Fin r) (Fin r) ℂ)ᴴ * (U : Matrix (Fin r) (Fin r) ℂ) = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp U.property
  have hsmul_G : (snrDL : ℂ) • G = (U : Matrix (Fin r) (Fin r) ℂ) *
      Matrix.diagonal (fun i ↦ ((snrDL * μ i : ℝ) : ℂ)) *
        (U : Matrix (Fin r) (Fin r) ℂ)ᴴ := by
    rw [hU_spec, ← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.diagonal_smul]
    simp only [Complex.ofReal_mul]
    rfl
  have h1G : 1 + (snrDL : ℂ) • G = (U : Matrix (Fin r) (Fin r) ℂ) *
      Matrix.diagonal (fun i ↦ ((1 + snrDL * μ i : ℝ) : ℂ)) *
        (U : Matrix (Fin r) (Fin r) ℂ)ᴴ := by
    calc
      1 + (snrDL : ℂ) • G
          = (U : Matrix (Fin r) (Fin r) ℂ) * Matrix.diagonal (fun _ ↦ (1 : ℂ)) *
              (U : Matrix (Fin r) (Fin r) ℂ)ᴴ +
              (U : Matrix (Fin r) (Fin r) ℂ) *
                Matrix.diagonal (fun i ↦ ((snrDL * μ i : ℝ) : ℂ)) *
                (U : Matrix (Fin r) (Fin r) ℂ)ᴴ := by
              rw [Matrix.diagonal_one, Matrix.mul_one, hU_right, hsmul_G]
      _ = (U : Matrix (Fin r) (Fin r) ℂ) *
            (Matrix.diagonal (fun _ ↦ (1 : ℂ)) +
              Matrix.diagonal (fun i ↦ ((snrDL * μ i : ℝ) : ℂ))) *
            (U : Matrix (Fin r) (Fin r) ℂ)ᴴ := by
              rw [← Matrix.add_mul, ← Matrix.mul_add]
      _ = (U : Matrix (Fin r) (Fin r) ℂ) *
            Matrix.diagonal (fun i ↦ ((1 + snrDL * μ i : ℝ) : ℂ)) *
            (U : Matrix (Fin r) (Fin r) ℂ)ᴴ := by
              rw [Matrix.diagonal_add]
              simp only [Complex.ofReal_add, Complex.ofReal_one]
  have hne : ∀ i : Fin r, ((1 + snrDL * μ i : ℝ) : ℂ) ≠ 0 := fun i ↦ by
    have hpos : 0 < 1 + snrDL * μ i := by
      have hmul : 0 ≤ snrDL * μ i := mul_nonneg hsnr (hG.eigenvalues_nonneg i)
      linarith
    exact_mod_cast hpos.ne'
  have hinv : (1 + (snrDL : ℂ) • G)⁻¹ = (U : Matrix (Fin r) (Fin r) ℂ) *
      Matrix.diagonal (fun i ↦ (((1 + snrDL * μ i)⁻¹ : ℝ) : ℂ)) *
        (U : Matrix (Fin r) (Fin r) ℂ)ᴴ := by
    rw [h1G, Matrix.inv_unitary_mul_diagonal_mul_conjTranspose U hne]
    simp only [Complex.ofReal_inv]
  rw [mmseUnitTrace_def, hinv]
  calc
    ((U : Matrix (Fin r) (Fin r) ℂ) *
        Matrix.diagonal (fun i ↦ (((1 + snrDL * μ i)⁻¹ : ℝ) : ℂ)) *
          (U : Matrix (Fin r) (Fin r) ℂ)ᴴ).trace.re
        = ((U : Matrix (Fin r) (Fin r) ℂ)ᴴ *
            ((U : Matrix (Fin r) (Fin r) ℂ) *
              Matrix.diagonal (fun i ↦ (((1 + snrDL * μ i)⁻¹ : ℝ) : ℂ)))).trace.re := by
            rw [Matrix.trace_mul_comm _ (U : Matrix (Fin r) (Fin r) ℂ)ᴴ]
    _ = (Matrix.diagonal (fun i ↦ (((1 + snrDL * μ i)⁻¹ : ℝ) : ℂ))).trace.re := by
            rw [← Matrix.mul_assoc, hU_left, Matrix.one_mul]
    _ = ∑ i : Fin r, (1 + snrDL * μ i)⁻¹ := by
            simp only [Matrix.trace_diagonal, Complex.re_sum, Complex.ofReal_re]

/-- Spectral expansion of `mmseUnitTrace G` for any positive-semidefinite matrix `G`:
`mmseUnitTrace G = ∑ i : Fin r, (1 + hG.isHermitian.eigenvalues i)⁻¹`. -/
theorem mmseUnitTrace_eq_sum_inv_one_add {r : ℕ} {G : Matrix (Fin r) (Fin r) ℂ}
    (hG : G.PosSemidef) :
    mmseUnitTrace G = ∑ i : Fin r, (1 + hG.isHermitian.eigenvalues i)⁻¹ := by
  simpa only [Complex.ofReal_one, one_smul, one_mul] using
    mmseUnitTrace_smul_eq_sum_inv_one_add hG zero_le_one

private lemma posDef_conjTranspose_mul_posDef_mul_of_isUnit {n : Type*}
    [Fintype n] [DecidableEq n]
    {P D : Matrix n n ℂ} (hP : P.PosDef) (hD : IsUnit D) :
    (Dᴴ * P * D).PosDef := by
  refine hP.conjTranspose_mul_mul_same fun x y hxy ↦ ?_
  obtain ⟨D', hD'⟩ := hD.exists_left_inv
  have h := congrArg (D' *ᵥ ·) hxy
  simpa only [Matrix.mulVec_mulVec, hD', Matrix.one_mulVec] using h

private lemma posDef_mul_posDef_mul_conjTranspose_of_isUnit {n : Type*}
    [Fintype n] [DecidableEq n]
    {P D : Matrix n n ℂ} (hP : P.PosDef) (hD : IsUnit D) :
    (D * P * Dᴴ).PosDef := by
  obtain ⟨u, rfl⟩ := hD
  have hDh : IsUnit (u : Matrix n n ℂ)ᴴ :=
    ⟨⟨(u : Matrix n n ℂ)ᴴ, (↑(u⁻¹) : Matrix n n ℂ)ᴴ,
      by rw [← Matrix.conjTranspose_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one,
        Matrix.conjTranspose_one],
      by rw [← Matrix.conjTranspose_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one,
        Matrix.conjTranspose_one]⟩, rfl⟩
  simpa only [Matrix.conjTranspose_conjTranspose] using
    posDef_conjTranspose_mul_posDef_mul_of_isUnit hP hDh

private lemma not_posDef_mul_conjTranspose_of_lt {r p : ℕ} (hpr : p < r)
    (B : Matrix (Fin r) (Fin p) ℂ) : ¬ (B * Bᴴ).PosDef := by
  intro hPos
  have hfin : Module.finrank ℂ (Fin p → ℂ) < Module.finrank ℂ (Fin r → ℂ) := by
    simpa [Module.finrank_fin_fun] using hpr
  obtain ⟨x, hxker, hx0⟩ :=
    Submodule.exists_mem_ne_zero_of_ne_bot (LinearMap.ker_ne_bot_of_finrank_lt hfin)
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hxker
  have hdot : star x ⬝ᵥ (B * Bᴴ) *ᵥ x = 0 := by
    rw [← Matrix.mulVec_mulVec, hxker, Matrix.mulVec_zero, dotProduct_zero]
  have hpos := hPos.re_dotProduct_pos hx0
  simp only [hdot, map_zero, lt_self_iff_false] at hpos

private lemma one_le_mmseUnitTrace_smul_of_not_posDef {r : ℕ} {G : Matrix (Fin r) (Fin r) ℂ}
    (hG : G.PosSemidef) (hnot : ¬ G.PosDef) {snrDL : ℝ} (hsnr : 0 ≤ snrDL) :
    1 ≤ mmseUnitTrace ((snrDL : ℂ) • G) := by
  rw [mmseUnitTrace_smul_eq_sum_inv_one_add hG hsnr]
  have hnot_pos : ¬ ∀ i : Fin r, 0 < hG.isHermitian.eigenvalues i :=
    fun h ↦ hnot (hG.isHermitian.posDef_iff_eigenvalues_pos.mpr h)
  push Not at hnot_pos
  obtain ⟨i₀, hi₀⟩ := hnot_pos
  have hi₀_eq : hG.isHermitian.eigenvalues i₀ = 0 :=
    le_antisymm hi₀ (hG.eigenvalues_nonneg i₀)
  have hterm : (1 : ℝ) ≤ (1 + snrDL * hG.isHermitian.eigenvalues i₀)⁻¹ := by
    rw [hi₀_eq, mul_zero, add_zero, inv_one]
  refine hterm.trans
    (Finset.single_le_sum (f := fun i : Fin r ↦ (1 + snrDL * hG.isHermitian.eigenvalues i)⁻¹)
      (fun i _ ↦ ?_) (Finset.mem_univ i₀))
  have hmul : 0 ≤ snrDL * hG.isHermitian.eigenvalues i :=
    mul_nonneg hsnr (hG.eigenvalues_nonneg i)
  positivity

/-- Uniform two-sided distortion bounds for all `snrDL ≥ 0` when `(Uhᴴ * X₀) * (Uhᴴ * X₀)ᴴ`
is not positive definite (rank-deficient pilot projection). -/
theorem mmseDistortion_bounds_of_not_posDef {n r p : ℕ} (hr : 0 < r) {lam : Fin r → ℝ}
    {Uh : Matrix (Fin n) (Fin r) ℂ} (hUh : Uhᴴ * Uh = 1) (hlam : ∀ i, 0 < lam i)
    {SigmaH : Matrix (Fin n) (Fin n) ℂ}
    (hSigma : SigmaH = Uh * Matrix.diagonal (fun i ↦ (lam i : ℂ)) * Uhᴴ)
    (X₀ : Matrix (Fin n) (Fin p) ℂ)
    (hnot : ¬ ((Uhᴴ * X₀) * (Uhᴴ * X₀)ᴴ).PosDef)
    {snrDL : ℝ} (hsnr : 0 ≤ snrDL) :
    let _ : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
    let lamMin := Finset.univ.inf' Finset.univ_nonempty lam
    lamMin ≤ mmseDistortion SigmaH ((Real.sqrt snrDL : ℂ) • X₀) ∧
      mmseDistortion SigmaH ((Real.sqrt snrDL : ℂ) • X₀) ≤ SigmaH.trace.re := by
  let _ : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  set lamMin := Finset.univ.inf' Finset.univ_nonempty lam
  have hlamMin_pos : 0 < lamMin :=
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hlam i
  let Dsqrt : Matrix (Fin r) (Fin r) ℂ := Matrix.diagonal fun i ↦ (Real.sqrt (lam i) : ℂ)
  let Dinv : Matrix (Fin r) (Fin r) ℂ := Matrix.diagonal fun i ↦ ((Real.sqrt (lam i))⁻¹ : ℂ)
  have hDsqrt_conj : Dsqrtᴴ = Dsqrt := diagonal_ofReal_conjTranspose _
  have hDinv_conj : Dinvᴴ = Dinv := by
    simp [Dinv]
  have hDinv_mul : Dinv * Dsqrt = 1 := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext i
    exact_mod_cast inv_mul_cancel₀ (Real.sqrt_pos.mpr (hlam i)).ne'
  have hDsqrt_mul : Dsqrt * Dinv = 1 := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext i
    exact_mod_cast mul_inv_cancel₀ (Real.sqrt_pos.mpr (hlam i)).ne'
  have hG₀_eq :
      mmseGramMatrix lam Uh X₀ = Dsqrt * ((Uhᴴ * X₀) * (Uhᴴ * X₀)ᴴ) * Dsqrtᴴ := by
    rw [mmseGramMatrix_def, hDsqrt_conj]
    simp only [Dsqrt, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.mul_assoc]
  have hnot_G₀ : ¬ (mmseGramMatrix lam Uh X₀).PosDef := by
    intro hG₀
    apply hnot
    have hM_eq : (Uhᴴ * X₀) * (Uhᴴ * X₀)ᴴ = Dinv * mmseGramMatrix lam Uh X₀ * Dinvᴴ := by
      rw [hG₀_eq, hDsqrt_conj, hDinv_conj]
      symm
      calc
        Dinv * (Dsqrt * ((Uhᴴ * X₀) * (Uhᴴ * X₀)ᴴ) * Dsqrt) * Dinv
            = (Dinv * Dsqrt) * ((Uhᴴ * X₀) * (Uhᴴ * X₀)ᴴ) * (Dsqrt * Dinv) := by
                simp only [Matrix.mul_assoc]
        _ = (Uhᴴ * X₀) * (Uhᴴ * X₀)ᴴ := by
                rw [hDinv_mul, hDsqrt_mul, Matrix.one_mul, Matrix.mul_one]
    rw [hM_eq]
    exact posDef_mul_posDef_mul_conjTranspose_of_isUnit hG₀
      ⟨⟨Dinv, Dsqrt, hDinv_mul, hDsqrt_mul⟩, rfl⟩
  have h1_le : 1 ≤ mmseUnitTrace (mmseGramMatrix lam Uh ((Real.sqrt snrDL : ℂ) • X₀)) := by
    rw [mmseGramMatrix_smul_sqrt lam Uh X₀ hsnr]
    exact one_le_mmseUnitTrace_smul_of_not_posDef (mmseGramMatrix_posSemidef lam Uh X₀)
      hnot_G₀ hsnr
  obtain ⟨hSigma_psd, _, _⟩ :=
    mmseDistortion_eq_trace_diagonal_mul_inv hUh hlam hSigma ((Real.sqrt snrDL : ℂ) • X₀)
  obtain ⟨hlo, _⟩ :=
    mmseDistortion_sandwich hr hUh hlam hSigma ((Real.sqrt snrDL : ℂ) • X₀)
  refine ⟨?_, mmseDistortion_le_trace hSigma_psd _⟩
  calc
    lamMin = lamMin * 1 := (mul_one lamMin).symm
    _ ≤ lamMin * mmseUnitTrace (mmseGramMatrix lam Uh ((Real.sqrt snrDL : ℂ) • X₀)) :=
          mul_le_mul_of_nonneg_left h1_le hlamMin_pos.le
    _ ≤ mmseDistortion SigmaH ((Real.sqrt snrDL : ℂ) • X₀) := hlo

/-- High-SNR scaling in the rank-deficient pilot regime (`¬ ((Uhᴴ * X₀) * (Uhᴴ * X₀)ᴴ).PosDef`):
`mmseDistortion SigmaH ((Real.sqrt snrDL : ℂ) • X₀) = Θ(1)` with quality scaling exponent `0`. -/
theorem mmseDistortion_scaling_of_not_posDef {n r p : ℕ} (hr : 0 < r) {lam : Fin r → ℝ}
    {Uh : Matrix (Fin n) (Fin r) ℂ} (hUh : Uhᴴ * Uh = 1) (hlam : ∀ i, 0 < lam i)
    {SigmaH : Matrix (Fin n) (Fin n) ℂ}
    (hSigma : SigmaH = Uh * Matrix.diagonal (fun i ↦ (lam i : ℂ)) * Uhᴴ)
    (X₀ : Matrix (Fin n) (Fin p) ℂ)
    (hnot : ¬ ((Uhᴴ * X₀) * (Uhᴴ * X₀)ᴴ).PosDef) :
    HasAsympScaling
      (fun snrDL ↦ mmseDistortion SigmaH ((Real.sqrt snrDL : ℂ) • X₀)) (fun _ ↦ 1) ∧
      HasQualityScalingExponent
        (fun snrDL ↦ mmseDistortion SigmaH ((Real.sqrt snrDL : ℂ) • X₀)) 0 := by
  let _ : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  set lamMin := Finset.univ.inf' Finset.univ_nonempty lam
  have hlamMin_pos : 0 < lamMin :=
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hlam i
  have h0 := mmseDistortion_bounds_of_not_posDef hr hUh hlam hSigma X₀ hnot le_rfl
  have htr_pos : 0 < SigmaH.trace.re := lt_of_lt_of_le hlamMin_pos (h0.1.trans h0.2)
  have hasymp :
      HasAsympScaling
        (fun snrDL ↦ mmseDistortion SigmaH ((Real.sqrt snrDL : ℂ) • X₀)) (fun _ ↦ 1) := by
    refine ⟨lamMin, SigmaH.trace.re, 1, hlamMin_pos, htr_pos, one_pos, fun snrDL hsnr ↦ ?_⟩
    simpa only [mul_one] using
      mmseDistortion_bounds_of_not_posDef hr hUh hlam hSigma X₀ hnot (by linarith)
  refine ⟨hasymp, hasQualityScalingExponent_of_hasAsympScaling ?_⟩
  simpa only [neg_zero, Real.rpow_zero] using hasymp

/-- High-SNR scaling when `p < r` (insufficient pilot symbols): for every normalized pilot matrix
`X₀`, `mmseDistortion SigmaH ((Real.sqrt snrDL : ℂ) • X₀) = Θ(1)` with quality scaling exponent
`0`. -/
theorem mmseDistortion_scaling_of_lt {n r p : ℕ} (hr : 0 < r) (hpr : p < r) {lam : Fin r → ℝ}
    {Uh : Matrix (Fin n) (Fin r) ℂ} (hUh : Uhᴴ * Uh = 1) (hlam : ∀ i, 0 < lam i)
    {SigmaH : Matrix (Fin n) (Fin n) ℂ}
    (hSigma : SigmaH = Uh * Matrix.diagonal (fun i ↦ (lam i : ℂ)) * Uhᴴ)
    (X₀ : Matrix (Fin n) (Fin p) ℂ) :
    HasAsympScaling
      (fun snrDL ↦ mmseDistortion SigmaH ((Real.sqrt snrDL : ℂ) • X₀)) (fun _ ↦ 1) ∧
      HasQualityScalingExponent
        (fun snrDL ↦ mmseDistortion SigmaH ((Real.sqrt snrDL : ℂ) • X₀)) 0 :=
  mmseDistortion_scaling_of_not_posDef hr hUh hlam hSigma X₀
    (not_posDef_mul_conjTranspose_of_lt hpr (Uhᴴ * X₀))

private lemma mmseUnitTrace_smul_scaling_of_posDef {r : ℕ} (hr : 0 < r)
    {G : Matrix (Fin r) (Fin r) ℂ} (hG : G.PosDef) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ snrDL ≥ (1 : ℝ),
        c₁ * snrDL⁻¹ ≤ mmseUnitTrace ((snrDL : ℂ) • G) ∧
          mmseUnitTrace ((snrDL : ℂ) • G) ≤ c₂ * snrDL⁻¹ := by
  let _ : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  set μ := hG.isHermitian.eigenvalues
  set μMin := Finset.univ.inf' Finset.univ_nonempty μ
  set μMax := Finset.univ.sup' Finset.univ_nonempty μ
  have hμMin_pos : 0 < μMin :=
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hG.eigenvalues_pos i
  have hμMax_pos : 0 < μMax :=
    lt_of_lt_of_le hμMin_pos
      ((Finset.inf'_le μ (Finset.mem_univ ⟨0, hr⟩)).trans
        (Finset.le_sup' μ (Finset.mem_univ ⟨0, hr⟩)))
  refine ⟨(r : ℝ) * (1 + μMax)⁻¹, (r : ℝ) * μMin⁻¹, by positivity, by positivity,
    fun snrDL hsnr ↦ ?_⟩
  rw [mmseUnitTrace_smul_eq_sum_inv_one_add hG.posSemidef (by linarith)]
  have hterm_lo : ∀ i : Fin r, (1 + μMax)⁻¹ * snrDL⁻¹ ≤ (1 + snrDL * μ i)⁻¹ := fun i ↦ by
    have hi_le : μ i ≤ μMax := Finset.le_sup' μ (Finset.mem_univ i)
    have hprod : 1 + snrDL * μ i ≤ snrDL * (1 + μMax) := by nlinarith
    have hpos : 0 < 1 + snrDL * μ i := by
      have := mul_pos (by linarith : 0 < snrDL) (hG.eigenvalues_pos i)
      linarith
    calc
      (1 + μMax)⁻¹ * snrDL⁻¹ = (snrDL * (1 + μMax))⁻¹ := by rw [mul_inv, mul_comm]
      _ ≤ (1 + snrDL * μ i)⁻¹ := inv_anti₀ hpos hprod
  have hterm_hi : ∀ i : Fin r, (1 + snrDL * μ i)⁻¹ ≤ μMin⁻¹ * snrDL⁻¹ := fun i ↦ by
    have hle_i : μMin ≤ μ i := Finset.inf'_le μ (Finset.mem_univ i)
    have hprod : snrDL * μMin ≤ 1 + snrDL * μ i := by nlinarith
    have hpos : 0 < snrDL * μMin := mul_pos (by linarith : 0 < snrDL) hμMin_pos
    calc
      (1 + snrDL * μ i)⁻¹ ≤ (snrDL * μMin)⁻¹ := inv_anti₀ hpos hprod
      _ = μMin⁻¹ * snrDL⁻¹ := by rw [mul_inv, mul_comm]
  constructor
  · calc
      (r : ℝ) * (1 + μMax)⁻¹ * snrDL⁻¹
          = ∑ _i : Fin r, (1 + μMax)⁻¹ * snrDL⁻¹ := by
              simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
      _ ≤ ∑ i : Fin r, (1 + snrDL * μ i)⁻¹ := Finset.sum_le_sum fun i _ ↦ hterm_lo i
  · calc
      ∑ i : Fin r, (1 + snrDL * μ i)⁻¹
          ≤ ∑ _i : Fin r, μMin⁻¹ * snrDL⁻¹ := Finset.sum_le_sum fun i _ ↦ hterm_hi i
      _ = (r : ℝ) * μMin⁻¹ * snrDL⁻¹ := by
              simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]

/-- High-SNR scaling in the full-row-rank pilot regime (`((Uhᴴ * X₀) * (Uhᴴ * X₀)ᴴ).PosDef`):
`mmseDistortion SigmaH ((Real.sqrt snrDL : ℂ) • X₀) = Θ(snrDL⁻¹)` with quality scaling exponent
`1`. -/
theorem mmseDistortion_scaling_of_posDef {n r p : ℕ} (hr : 0 < r) {lam : Fin r → ℝ}
    {Uh : Matrix (Fin n) (Fin r) ℂ} (hUh : Uhᴴ * Uh = 1) (hlam : ∀ i, 0 < lam i)
    {SigmaH : Matrix (Fin n) (Fin n) ℂ}
    (hSigma : SigmaH = Uh * Matrix.diagonal (fun i ↦ (lam i : ℂ)) * Uhᴴ)
    (X₀ : Matrix (Fin n) (Fin p) ℂ)
    (hfull : ((Uhᴴ * X₀) * (Uhᴴ * X₀)ᴴ).PosDef) :
    HasAsympScaling
      (fun snrDL ↦ mmseDistortion SigmaH ((Real.sqrt snrDL : ℂ) • X₀)) (fun snrDL ↦ snrDL⁻¹) ∧
      HasQualityScalingExponent
        (fun snrDL ↦ mmseDistortion SigmaH ((Real.sqrt snrDL : ℂ) • X₀)) 1 := by
  let _ : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  set lamMin := Finset.univ.inf' Finset.univ_nonempty lam
  set lamMax := Finset.univ.sup' Finset.univ_nonempty lam
  have hlamMin_pos : 0 < lamMin :=
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hlam i
  have hlamMax_pos : 0 < lamMax :=
    lt_of_lt_of_le hlamMin_pos
      ((Finset.inf'_le lam (Finset.mem_univ ⟨0, hr⟩)).trans
        (Finset.le_sup' lam (Finset.mem_univ ⟨0, hr⟩)))
  let Dsqrt : Matrix (Fin r) (Fin r) ℂ := Matrix.diagonal fun i ↦ (Real.sqrt (lam i) : ℂ)
  have hDsqrt_conj : Dsqrtᴴ = Dsqrt := diagonal_ofReal_conjTranspose _
  have hG₀_eq :
      mmseGramMatrix lam Uh X₀ = Dsqrt * ((Uhᴴ * X₀) * (Uhᴴ * X₀)ᴴ) * Dsqrtᴴ := by
    rw [mmseGramMatrix_def, hDsqrt_conj]
    simp only [Dsqrt, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.mul_assoc]
  have hG₀_pos : (mmseGramMatrix lam Uh X₀).PosDef := by
    rw [hG₀_eq]
    exact posDef_mul_posDef_mul_conjTranspose_of_isUnit hfull (diagonal_sqrt_isUnit hlam)
  obtain ⟨c₁, c₂, hc₁, hc₂, hunit⟩ := mmseUnitTrace_smul_scaling_of_posDef hr hG₀_pos
  have hasymp :
      HasAsympScaling
        (fun snrDL ↦ mmseDistortion SigmaH ((Real.sqrt snrDL : ℂ) • X₀))
        (fun snrDL ↦ snrDL⁻¹) := by
    refine ⟨lamMin * c₁, lamMax * c₂, 1, mul_pos hlamMin_pos hc₁, mul_pos hlamMax_pos hc₂,
      one_pos, fun snrDL hsnr ↦ ?_⟩
    obtain ⟨hlo, hhi⟩ :=
      mmseDistortion_sandwich hr hUh hlam hSigma ((Real.sqrt snrDL : ℂ) • X₀)
    rw [mmseGramMatrix_smul_sqrt lam Uh X₀ (by linarith)] at hlo hhi
    obtain ⟨ulo, uhi⟩ := hunit snrDL hsnr
    constructor
    · calc
        lamMin * c₁ * snrDL⁻¹ = lamMin * (c₁ * snrDL⁻¹) := mul_assoc _ _ _
        _ ≤ lamMin * mmseUnitTrace ((snrDL : ℂ) • mmseGramMatrix lam Uh X₀) :=
              mul_le_mul_of_nonneg_left ulo hlamMin_pos.le
        _ ≤ mmseDistortion SigmaH ((Real.sqrt snrDL : ℂ) • X₀) := hlo
    · calc
        mmseDistortion SigmaH ((Real.sqrt snrDL : ℂ) • X₀)
            ≤ lamMax * mmseUnitTrace ((snrDL : ℂ) • mmseGramMatrix lam Uh X₀) := hhi
        _ ≤ lamMax * (c₂ * snrDL⁻¹) := mul_le_mul_of_nonneg_left uhi hlamMax_pos.le
        _ = lamMax * c₂ * snrDL⁻¹ := (mul_assoc _ _ _).symm
  refine ⟨hasymp, hasQualityScalingExponent_of_hasAsympScaling ?_⟩
  simpa only [Real.rpow_neg_one] using hasymp

end Papers.arxiv_2207_10591

end


