module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization)
from: Youssef Diouane, Selime Gürol, Alexandre Scotto Di Perrotolo, Xavier Vasseur,
"A general error analysis for randomized low-rank approximation methods",
arXiv:2206.08793 (2022-06-17 source), https://arxiv.org/abs/2206.08793v1.
Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2206_08793.ExpectationPropositions

import Mathlib.Analysis.Matrix.PosDef

/-!
# Improved Spectral Expectation Bound (Theorem 5) and Tightness Witness

Formalizes Theorem 5, the Remark comparing Theorem 5 with Theorem 4, and a
joint intended-domain non-vacuity witness for Proposition 2 and Theorems 3, 4, and 5 of Diouane,
Gürol, Scotto di Perrotolo, and Vasseur (`arXiv:2206.08793v1`).

## Main declarations

* `Papers.arxiv_2206_08793.svdSigmaHat_eq_cfcSqrt`: identity
  `svdSigmaHat D k hk = CFC.sqrt (svdSigmaTop D k hk ^ 2 - σ_{k+1}² I_k)`.
* `Papers.arxiv_2206_08793.thm_5_centered`: centered (`Zhat = 0`) improved spectral-norm
  expectation bound with shifted singular values `Σ̂_k`.
* `Papers.arxiv_2206_08793.thm_5`: Theorem 5 improved average spectral-norm
  bound.
* `Papers.arxiv_2206_08793.thm_5_tighter_than_thm_4`: Remark after Theorem 5 showing
  `ĉ_k ≤ c_k`, `d̂_k = d_k`, and `φ(d̂_k) ‖Σ̂_k‖₂ ≤ φ(d_k) ‖Σ_k‖₂`.
* `Papers.arxiv_2206_08793.exists_thm_3_4_5_intended_witness`: joint intended-domain
  non-vacuity witness (`4 × 3` rank-3 `A`, `Zhat ≠ 0`, `Cov_{⊥,k} ≠ 0`, `p = 3 < r = 4`)
  with strict improvement `ĉ_k < c_k`.

## Source correspondence

* `main.tex`, Section `\label{sec:2:sub:2:sub:2}`:
  `\label{thm:5}` and Remark after `\label{thm:5}`.

## Formalization Notes

* `\label{thm:5}` (`main.tex:800, 804`) states `p ≤ min(rank(A), rank(Cov(Z)))` while dividing
  by `r - p` (`r = rank(Cov(Z))`). When `p = r` and `Zhat ≠ 0`, `r - p = 0` invalidates the
  stated bound; `thm_5` requires `p < CovZ.rank` (while `thm_5_centered` holds without `p < r`).
  See `README.md#formalization-notes` and `Errata.lean`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Matrix Real TauCeti TauCeti.Probability
open scoped BigOperators MatrixOrder

namespace Papers.arxiv_2206_08793

/-! ### 1. Improved Spectral Bound (Theorem 5) and Tightness Comparison -/

section Theorem5

/-- `svdSigmaHat` coincides with the positive semidefinite matrix square root
`CFC.sqrt (svdSigmaTop D k hk ^ 2 - σ_{k+1}² • 1)`. -/
theorem svdSigmaHat_eq_cfcSqrt {n m k : ℕ} {A : Matrix (Fin n) (Fin m) ℝ} {D : FullSVD n m}
    (hD : D.IsFullSVD A) (hkm : k ≤ m) (hnm : m ≤ n) :
    let hk := le_min (hkm.trans hnm) hkm
    svdSigmaHat D k hk =
      CFC.sqrt
        (svdSigmaTop D k hk ^ 2 - A.singularValue k ^ 2 • (1 : Matrix (Fin k) (Fin k) ℝ)) := by
  intro hk
  have hpsd : (svdSigmaHat D k hk).PosSemidef := by
    rw [svdSigmaHat_def]
    exact Matrix.PosSemidef.diagonal fun _ ↦ Real.sqrt_nonneg _
  have h2 : 0 ≤ svdSigmaHat D k hk * svdSigmaHat D k hk := by
    rw [svdSigmaHat_def, Matrix.diagonal_mul_diagonal]
    exact (Matrix.PosSemidef.diagonal fun _ ↦ mul_self_nonneg _).nonneg
  rw [sq, ← svdSigmaHat_mul_self hD hkm hnm]
  exact ((CFC.sqrt_eq_iff _ _ h2 hpsd.nonneg).mpr rfl).symm

private lemma spectralNorm_complRangeProjector_sub_svdResidual {n m p k : ℕ}
    {A : Matrix (Fin n) (Fin m) ℝ} {D : FullSVD n m} (hD : D.IsFullSVD A) (hkm : k ≤ m)
    (hnm : m ≤ n) (Z : Matrix (Fin n) (Fin p) ℝ) :
    Matrix.spectralNorm (Z.complRangeProjector * A) -
      Matrix.spectralNorm (svdResidual D k hkm hnm) ≤
      Matrix.spectralNorm (Z.complRangeProjector * svdLeftTop D k (hkm.trans hnm) *
        svdSigmaHat D k (le_min (hkm.trans hnm) hkm)) := by
  let P := Z.complRangeProjector
  let U_k := svdLeftTop D k (hkm.trans hnm)
  let U_perp := svdLeftBot D k (hkm.trans hnm)
  let Sig_k := svdSigmaTop D k (le_min (hkm.trans hnm) hkm)
  let SigHat_k := svdSigmaHat D k (le_min (hkm.trans hnm) hkm)
  let σ_next := A.singularValue k
  have hUp_orth : U_perpᵀ * U_perp = 1 :=
    Matrix.isOrthonormalCols_iff.mp (isOrthonormalCols_svdLeftBot hD (hkm.trans hnm))
  have hVk_orth : (svdRightTop D k hkm)ᵀ * svdRightTop D k hkm = 1 :=
    Matrix.isOrthonormalCols_iff.mp (isOrthonormalCols_svdRightTop hD hkm)
  have hAk_gram : svdTrunc D k hkm hnm * (svdTrunc D k hkm hnm)ᵀ =
      U_k * (Sig_k * Sig_k) * U_kᵀ := by
    have hSig_symm : Sig_kᵀ = Sig_k := by
      rw [show Sig_k = svdSigmaTop D k (le_min (hkm.trans hnm) hkm) from rfl,
        svdSigmaTop_def, Matrix.diagonal_transpose]
    rw [svdTrunc_def, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose]
    calc (U_k * Sig_k * (svdRightTop D k hkm)ᵀ) * (svdRightTop D k hkm * (Sig_kᵀ * U_kᵀ))
        = U_k * Sig_k * ((svdRightTop D k hkm)ᵀ * svdRightTop D k hkm) * Sig_k * U_kᵀ := by
            rw [hSig_symm]; simp only [Matrix.mul_assoc]
      _ = U_k * (Sig_k * Sig_k) * U_kᵀ := by
            rw [hVk_orth, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  let P_perp := U_perp * U_perpᵀ
  have hP_symm_perp : P_perpᵀ = P_perp := by
    dsimp [P_perp]; rw [Matrix.transpose_mul, Matrix.transpose_transpose]
  have hP_sq_perp : P_perp * P_perp = P_perp := by
    dsimp [P_perp]
    calc (U_perp * U_perpᵀ) * (U_perp * U_perpᵀ)
        = U_perp * (U_perpᵀ * U_perp) * U_perpᵀ := by simp only [Matrix.mul_assoc]
      _ = U_perp * U_perpᵀ := by rw [hUp_orth, Matrix.mul_one]
  have hAperp_proj : P_perp * svdResidual D k hkm hnm = svdResidual D k hkm hnm := by
    dsimp [P_perp]; rw [svdResidual_def]
    calc (U_perp * U_perpᵀ) *
          (U_perp * svdSigmaBot D k (hkm.trans hnm) hkm * (svdRightBot D k hkm)ᵀ)
        = U_perp * (U_perpᵀ * U_perp) * svdSigmaBot D k (hkm.trans hnm) hkm *
            (svdRightBot D k hkm)ᵀ := by simp only [Matrix.mul_assoc]
      _ = U_perp * svdSigmaBot D k (hkm.trans hnm) hkm * (svdRightBot D k hkm)ᵀ := by
            rw [hUp_orth, Matrix.mul_one]
  have hAperp_psd : (σ_next ^ 2 • P_perp -
      svdResidual D k hkm hnm * (svdResidual D k hkm hnm)ᵀ).PosSemidef := by
    have hres_psd : (σ_next ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ) -
        svdResidual D k hkm hnm * (svdResidual D k hkm hnm)ᵀ).PosSemidef :=
      Matrix.le_iff.mp (svdResidual_mul_transpose_le hD hkm hnm)
    have hconj_psd := hres_psd.conjTranspose_mul_mul_same P_perp
    have htr_eq : P_perpᴴ = P_perp := by
      rw [Matrix.conjTranspose_eq_transpose_of_trivial, hP_symm_perp]
    have hdiff : P_perpᴴ * (σ_next ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ) -
          svdResidual D k hkm hnm * (svdResidual D k hkm hnm)ᵀ) * P_perp =
        σ_next ^ 2 • P_perp - svdResidual D k hkm hnm * (svdResidual D k hkm hnm)ᵀ := by
      rw [htr_eq, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_one, hP_sq_perp]
      congr 1
      calc P_perp * (svdResidual D k hkm hnm * (svdResidual D k hkm hnm)ᵀ) * P_perp
          = (P_perp * svdResidual D k hkm hnm) * (P_perp * svdResidual D k hkm hnm)ᵀ := by
              rw [Matrix.transpose_mul, hP_symm_perp]; simp only [Matrix.mul_assoc]
        _ = svdResidual D k hkm hnm * (svdResidual D k hkm hnm)ᵀ := by rw [hAperp_proj]
    rwa [hdiff] at hconj_psd
  have hAA := mul_transpose_eq_svdTrunc_add_svdResidual hD hkm hnm
  have hId := svdLeftTop_mul_transpose_add_svdLeftBot_mul_transpose hD (hkm.trans hnm)
  have hhat := svdSigmaHat_mul_self hD hkm hnm
  have hrhs_eq : U_k * (Sig_k * Sig_k) * U_kᵀ + σ_next ^ 2 • P_perp =
      U_k * (SigHat_k * SigHat_k) * U_kᵀ + σ_next ^ 2 • 1 := by
    have h1 : U_k * (Sig_k * Sig_k) * U_kᵀ =
        U_k * (SigHat_k * SigHat_k) * U_kᵀ + σ_next ^ 2 • (U_k * U_kᵀ) := by
      calc U_k * (Sig_k * Sig_k) * U_kᵀ
          = U_k * (SigHat_k * SigHat_k + σ_next ^ 2 • (1 : Matrix (Fin k) (Fin k) ℝ)) *
              U_kᵀ := by rw [hhat, sub_add_cancel]
        _ = U_k * (SigHat_k * SigHat_k) * U_kᵀ +
              U_k * (σ_next ^ 2 • (1 : Matrix (Fin k) (Fin k) ℝ)) * U_kᵀ := by
              rw [Matrix.mul_add, Matrix.add_mul]
        _ = U_k * (SigHat_k * SigHat_k) * U_kᵀ + σ_next ^ 2 • (U_k * U_kᵀ) := by
              rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
    calc U_k * (Sig_k * Sig_k) * U_kᵀ + σ_next ^ 2 • P_perp
        = U_k * (SigHat_k * SigHat_k) * U_kᵀ +
            (σ_next ^ 2 • (U_k * U_kᵀ) + σ_next ^ 2 • P_perp) := by rw [h1, add_assoc]
      _ = U_k * (SigHat_k * SigHat_k) * U_kᵀ + σ_next ^ 2 • (U_k * U_kᵀ + P_perp) := by
            rw [← smul_add]
      _ = U_k * (SigHat_k * SigHat_k) * U_kᵀ + σ_next ^ 2 • 1 := by rw [hId]
  have hAA_le : A * Aᵀ ≤ U_k * (SigHat_k * SigHat_k) * U_kᵀ + σ_next ^ 2 • 1 := by
    rw [Matrix.le_iff]
    change ((U_k * (SigHat_k * SigHat_k) * U_kᵀ + σ_next ^ 2 • 1) - A * Aᵀ).PosSemidef
    rw [← hrhs_eq, hAA, hAk_gram, add_sub_add_left_eq_sub]
    exact hAperp_psd
  have hP_symm : Pᵀ = P := Matrix.transpose_complRangeProjector Z
  have hP_sq : P * P = P := Matrix.complRangeProjector_mul_self Z
  have hP_le : P * (A * Aᵀ) * P ≤
      (P * U_k * SigHat_k) * (P * U_k * SigHat_k)ᵀ + σ_next ^ 2 • P := by
    have hconj : Pᴴ * (A * Aᵀ) * P ≤
        Pᴴ * (U_k * (SigHat_k * SigHat_k) * U_kᵀ + σ_next ^ 2 • 1) * P := by
      rw [Matrix.le_iff] at hAA_le ⊢
      have hdiff : Pᴴ * (U_k * (SigHat_k * SigHat_k) * U_kᵀ + σ_next ^ 2 • 1) * P -
            Pᴴ * (A * Aᵀ) * P =
          Pᴴ * (U_k * (SigHat_k * SigHat_k) * U_kᵀ + σ_next ^ 2 • 1 - A * Aᵀ) * P := by
        rw [Matrix.mul_sub, Matrix.sub_mul]
      rw [hdiff]
      exact hAA_le.conjTranspose_mul_mul_same P
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, hP_symm] at hconj
    have hrhs : P * (U_k * (SigHat_k * SigHat_k) * U_kᵀ + σ_next ^ 2 • 1) * P =
        (P * U_k * SigHat_k) * (P * U_k * SigHat_k)ᵀ + σ_next ^ 2 • P := by
      dsimp only [SigHat_k]
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hP_sq,
        Matrix.transpose_mul, Matrix.transpose_mul, hP_symm, svdSigmaHat_transpose k _]
      simp only [Matrix.mul_assoc]
    rwa [← hrhs]
  have hPAA_psd : (P * (A * Aᵀ) * P).PosSemidef := by
    have heq : P * (A * Aᵀ) * P = (P * A) * (P * A)ᵀ := by
      rw [Matrix.transpose_mul, hP_symm]; simp only [Matrix.mul_assoc]
    rw [heq]
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_self_mul_conjTranspose (P * A)
  have hU_psd : ((P * U_k * SigHat_k) * (P * U_k * SigHat_k)ᵀ).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_self_mul_conjTranspose (P * U_k * SigHat_k)
  have hRHS_psd : ((P * U_k * SigHat_k) * (P * U_k * SigHat_k)ᵀ + σ_next ^ 2 • P).PosSemidef :=
    hU_psd.add ((Matrix.posSemidef_complRangeProjector Z).smul (sq_nonneg _))
  have hmax := Matrix.IsSymm.maxEigenvalue_le_of_le
    hPAA_psd.isHermitian.isSymm hRHS_psd.isHermitian.isSymm hP_le
  rw [hPAA_psd.maxEigenvalue_eq_l2_opNorm, hRHS_psd.maxEigenvalue_eq_l2_opNorm,
    ← Matrix.spectralNorm_def, ← Matrix.spectralNorm_def] at hmax
  have hlhs_norm : Matrix.spectralNorm (P * (A * Aᵀ) * P) = Matrix.spectralNorm (P * A) ^ 2 := by
    have heq : P * (A * Aᵀ) * P = (P * A) * (P * A)ᵀ := by
      rw [Matrix.transpose_mul, hP_symm]; simp only [Matrix.mul_assoc]
    rw [heq, Matrix.spectralNorm_mul_transpose_self]
  have hrhs_le : Matrix.spectralNorm ((P * U_k * SigHat_k) * (P * U_k * SigHat_k)ᵀ +
        σ_next ^ 2 • P) ≤ Matrix.spectralNorm (P * U_k * SigHat_k) ^ 2 + σ_next ^ 2 := by
    calc Matrix.spectralNorm ((P * U_k * SigHat_k) * (P * U_k * SigHat_k)ᵀ + σ_next ^ 2 • P)
        ≤ Matrix.spectralNorm ((P * U_k * SigHat_k) * (P * U_k * SigHat_k)ᵀ) +
            Matrix.spectralNorm (σ_next ^ 2 • P) := Matrix.spectralNorm_add_le _ _
      _ = Matrix.spectralNorm (P * U_k * SigHat_k) ^ 2 + σ_next ^ 2 * Matrix.spectralNorm P := by
            rw [Matrix.spectralNorm_mul_transpose_self, Matrix.spectralNorm_smul,
              abs_of_nonneg (sq_nonneg _)]
      _ ≤ Matrix.spectralNorm (P * U_k * SigHat_k) ^ 2 + σ_next ^ 2 * 1 := by
            gcongr; exact spectralNorm_complRangeProjector_le_one Z
      _ = Matrix.spectralNorm (P * U_k * SigHat_k) ^ 2 + σ_next ^ 2 := by rw [mul_one]
  have hdiff_sq : Matrix.spectralNorm (P * A) ^ 2 -
      Matrix.spectralNorm (svdResidual D k hkm hnm) ^ 2 ≤
      Matrix.spectralNorm (P * U_k * SigHat_k) ^ 2 := by
    rw [spectralNorm_svdResidual hD hkm hnm]; linarith
  have hsq : Matrix.spectralNorm (P * A) ^ 2 ≤
      (Matrix.spectralNorm (svdResidual D k hkm hnm) +
        Matrix.spectralNorm (P * U_k * SigHat_k)) ^ 2 := by
    nlinarith [Matrix.spectralNorm_nonneg (svdResidual D k hkm hnm),
      Matrix.spectralNorm_nonneg (P * U_k * SigHat_k)]
  have hle := (sq_le_sq₀ (Matrix.spectralNorm_nonneg _)
    (add_nonneg (Matrix.spectralNorm_nonneg _) (Matrix.spectralNorm_nonneg _))).mp hsq
  linarith

/-- Centered improved spectral-norm bound (`Zhat = 0` specialization of Theorem 5). -/
theorem thm_5_centered {n m p k : ℕ} {A : Matrix (Fin n) (Fin m) ℝ} {D : FullSVD n m}
    (hD : D.IsFullSVD A) (hnm : m ≤ n) (hkm : k ≤ m) (hk1 : 1 ≤ k) (hkp : k + 1 < p)
    {CovZ : Matrix (Fin n) (Fin n) ℝ} (hCov : CovZ.PosSemidef)
    (hunit : IsUnit (projCovTop D k (hkm.trans hnm) CovZ)) :
    let μ := matrixNormalMeasure (0 : Matrix (Fin n) (Fin p) ℝ) CovZ 1
    let hkn := hkm.trans hnm
    let SigHat_k := svdSigmaHat D k (le_min hkn hkm)
    let A_perp := svdResidual D k hkm hnm
    let c_hat := cTotSp D hkn p CovZ SigHat_k
    let d_hat := cTotSp D hkn p CovZ 1
    (∫ Z, Matrix.spectralNorm (Z.complRangeProjector * svdLeftTop D k hkn * SigHat_k) ∂μ ≤
      min c_hat (phi d_hat * Matrix.spectralNorm SigHat_k)) ∧
    (∫ Z, Matrix.spectralNorm (Z.complRangeProjector * A) ∂μ - Matrix.spectralNorm A_perp ≤
      min c_hat (phi d_hat * Matrix.spectralNorm SigHat_k)) := by
  intro μ hkn SigHat_k A_perp c_hat d_hat
  have hae_om : ∀ᵐ Z ∂μ, ((svdLeftTop D k hkn)ᵀ * Z).rank = k := by
    simpa only [sub_zero] using
      ae_rank_svdLeftTop_mul_sub D hkn (0 : Matrix (Fin n) (Fin p) ℝ) hCov hunit (by omega)
  let T_k : Matrix (Fin n) (Fin p) ℝ → Matrix (Fin (n - k)) (Fin k) ℝ := fun Z ↦
    tangentMatrix ((svdLeftTop D k hkn)ᵀ * Z) ((svdLeftBot D k hkn)ᵀ * Z)
  let S_k : Matrix (Fin n) (Fin p) ℝ → Matrix (Fin (n - k)) (Fin k) ℝ := fun Z ↦
    sineMatrix (T_k Z)
  obtain ⟨hint_S, hS, -, -, -, -⟩ :=
    prop_1 D hkn hk1 hkp (0 : Matrix (Fin n) (Fin p) ℝ) hCov hunit
  simp only [sub_zero] at hint_S hS
  obtain ⟨hint_T, hT, -, -⟩ :=
    lemma_6 D hkn hkp (0 : Matrix (Fin n) (Fin p) ℝ) hCov hunit SigHat_k
  simp only [sub_zero] at hint_T hT
  have hint_sU : Integrable (fun Z ↦
      Matrix.spectralNorm (Z.complRangeProjector * svdLeftTop D k hkn * SigHat_k)) μ := by
    simpa only [Matrix.mul_assoc, sub_zero] using
      integrable_complRangeProjector_spectral μ 0 (svdLeftTop D k hkn * SigHat_k)
  have hint_sA := integrable_complRangeProjector_spectral μ 0 A
  simp only [sub_zero] at hint_sA
  have hU_bound : ∫ Z, Matrix.spectralNorm
      (Z.complRangeProjector * svdLeftTop D k hkn * SigHat_k) ∂μ ≤
      min c_hat (phi d_hat * Matrix.spectralNorm SigHat_k) := by
    have hae_le : ∀ᵐ Z ∂μ, Matrix.spectralNorm
        (Z.complRangeProjector * svdLeftTop D k hkn * SigHat_k) ≤
        min (Matrix.spectralNorm (S_k Z) * Matrix.spectralNorm SigHat_k)
          (Matrix.spectralNorm (T_k Z * SigHat_k)) := by
      filter_upwards [hae_om] with Z hOm
      exact (spectralNorm_complRangeProjector_svdLeftTop_mul_le hD hnm hkm Z hOm SigHat_k).2.2
    refine le_min ?_ ?_
    · calc ∫ Z, Matrix.spectralNorm
              (Z.complRangeProjector * svdLeftTop D k hkn * SigHat_k) ∂μ
          ≤ ∫ Z, Matrix.spectralNorm (T_k Z * SigHat_k) ∂μ :=
              integral_mono_ae hint_sU hint_T (hae_le.mono fun _ h ↦ h.trans (min_le_right _ _))
        _ ≤ c_hat := hT
    · calc ∫ Z, Matrix.spectralNorm
              (Z.complRangeProjector * svdLeftTop D k hkn * SigHat_k) ∂μ
          ≤ ∫ Z, Matrix.spectralNorm (S_k Z) * Matrix.spectralNorm SigHat_k ∂μ :=
              integral_mono_ae hint_sU (hint_S.mul_const _)
                (hae_le.mono fun _ h ↦ h.trans (min_le_left _ _))
        _ = (∫ Z, Matrix.spectralNorm (S_k Z) ∂μ) * Matrix.spectralNorm SigHat_k :=
              integral_mul_const _ _
        _ ≤ phi d_hat * Matrix.spectralNorm SigHat_k :=
              mul_le_mul_of_nonneg_right hS (Matrix.spectralNorm_nonneg _)
  have hA_bound : ∫ Z, Matrix.spectralNorm (Z.complRangeProjector * A) ∂μ -
      Matrix.spectralNorm A_perp ≤ min c_hat (phi d_hat * Matrix.spectralNorm SigHat_k) := by
    have h1 : ∫ Z, Matrix.spectralNorm (Z.complRangeProjector * A) ∂μ ≤
        Matrix.spectralNorm A_perp + ∫ Z, Matrix.spectralNorm
          (Z.complRangeProjector * svdLeftTop D k hkn * SigHat_k) ∂μ := by
      calc ∫ Z, Matrix.spectralNorm (Z.complRangeProjector * A) ∂μ
          ≤ ∫ Z, (Matrix.spectralNorm A_perp + Matrix.spectralNorm
              (Z.complRangeProjector * svdLeftTop D k hkn * SigHat_k)) ∂μ :=
              integral_mono hint_sA ((integrable_const _).add hint_sU) fun Z ↦ by
                linarith [spectralNorm_complRangeProjector_sub_svdResidual hD hkm hnm Z]
        _ = Matrix.spectralNorm A_perp + ∫ Z, Matrix.spectralNorm
              (Z.complRangeProjector * svdLeftTop D k hkn * SigHat_k) ∂μ := by
              rw [integral_add (integrable_const _) hint_sU, integral_const, probReal_univ,
                one_smul]
    linarith
  exact ⟨hU_bound, hA_bound⟩

/-- **Theorem 5** (`\label{thm:5}`, improved average spectral-norm error bound):
for `Z ~ N(Zhat, CovZ)` with `CovZ.PosSemidef`, `Cov_k` invertible, `1 ≤ k`,
`k + 1 < p < CovZ.rank`, and `k ≤ m ≤ n`:
`𝔼[‖(I - π(Z)) A‖₂] - ‖A_⊥‖₂ ≤`
`(e √r / (r - p)) (‖Zhat‖₂ / √λ_r) ‖A_k‖₂ + min ĉ_k (φ(d̂_k) ‖Σ̂_k‖₂)`. -/
theorem thm_5 {n m p k : ℕ} {A : Matrix (Fin n) (Fin m) ℝ} {D : FullSVD n m}
    (hD : D.IsFullSVD A) (hnm : m ≤ n) (hkm : k ≤ m) (hk1 : 1 ≤ k) (hkp : k + 1 < p)
    (Zhat : Matrix (Fin n) (Fin p) ℝ) {CovZ : Matrix (Fin n) (Fin n) ℝ} (hCov : CovZ.PosSemidef)
    (hpr : p < CovZ.rank) (hunit : IsUnit (projCovTop D k (hkm.trans hnm) CovZ)) :
    let μ := matrixNormalMeasure Zhat CovZ 1
    let hkn := hkm.trans hnm
    let SigHat_k := svdSigmaHat D k (le_min hkn hkm)
    let A_k := svdTrunc D k hkm hnm
    let A_perp := svdResidual D k hkm hnm
    let c_hat := cTotSp D hkn p CovZ SigHat_k
    let d_hat := cTotSp D hkn p CovZ 1
    let shift := (Real.exp 1 * Real.sqrt CovZ.rank / ((CovZ.rank : ℝ) - p)) *
      (Matrix.spectralNorm Zhat / Real.sqrt (covMinNonzeroEig CovZ hCov))
    ∫ Z, Matrix.spectralNorm (Z.complRangeProjector * A) ∂μ - Matrix.spectralNorm A_perp ≤
      shift * Matrix.spectralNorm A_k + min c_hat (phi d_hat * Matrix.spectralNorm SigHat_k) := by
  intro μ hkn SigHat_k A_k A_perp c_hat d_hat shift
  have hp1 : 1 ≤ p := by omega
  obtain ⟨hint_pinv, hpinv⟩ := integral_spectralNorm_pinv_sub_le hp1 Zhat hCov hpr
  have hae_Z : ∀ᵐ Z ∂μ, Z.rank = p := ae_rank_matrixNormalMeasure_of_posSemidef Zhat hCov hpr.le
  have hae_W : ∀ᵐ Z ∂μ, (Z - Zhat).rank = p :=
    ae_rank_sub_matrixNormalMeasure_of_posSemidef Zhat hCov hpr.le
  have hae_gap : ∀ᵐ Z ∂μ,
      Matrix.spectralNorm ((Z - Zhat).rangeProjector - Z.rangeProjector) ≤
        Matrix.spectralNorm Zhat * Matrix.spectralNorm (Z - Zhat).pinv := by
    filter_upwards [hae_Z, hae_W] with Z hZ hW
    have hgap := spectralNorm_rangeProjector_sub_le (hW.trans hZ.symm)
    have hdiff : (Z - Zhat) - Z = -Zhat := by abel
    rwa [hdiff, Matrix.spectralNorm_neg] at hgap
  have hint_sA := integrable_complRangeProjector_spectral μ 0 A
  simp only [sub_zero] at hint_sA
  have hint_sU : Integrable (fun Z ↦
      Matrix.spectralNorm ((Z - Zhat).complRangeProjector * svdLeftTop D k hkn * SigHat_k)) μ := by
    simpa only [Matrix.mul_assoc] using
      integrable_complRangeProjector_spectral μ Zhat (svdLeftTop D k hkn * SigHat_k)
  have hnorm_U : Matrix.spectralNorm (svdLeftTop D k hkn * SigHat_k) ≤ Matrix.spectralNorm A_k := by
    rw [(isOrthonormalCols_svdLeftTop hD hkn).spectralNorm_mul_left,
      spectralNorm_svdTrunc hD hkm hnm]
    exact spectralNorm_svdSigmaHat_le hD hkm hnm
  have hpt_ae : ∀ᵐ Z ∂μ, Matrix.spectralNorm (Z.complRangeProjector * A) -
      Matrix.spectralNorm A_perp ≤
      Matrix.spectralNorm ((Z - Zhat).complRangeProjector * svdLeftTop D k hkn * SigHat_k) +
        (Matrix.spectralNorm Zhat * Matrix.spectralNorm A_k) *
          Matrix.spectralNorm (Z - Zhat).pinv := by
    filter_upwards [hae_gap] with Z hgap
    have h1 := spectralNorm_complRangeProjector_sub_svdResidual hD hkm hnm Z
    have hdecomp : Z.complRangeProjector * svdLeftTop D k hkn * SigHat_k =
        (Z - Zhat).complRangeProjector * svdLeftTop D k hkn * SigHat_k +
          ((Z - Zhat).rangeProjector - Z.rangeProjector) * (svdLeftTop D k hkn * SigHat_k) := by
      rw [Matrix.complRangeProjector_eq_one_sub, Matrix.complRangeProjector_eq_one_sub]
      simp only [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc]; abel
    have htri : Matrix.spectralNorm (Z.complRangeProjector * svdLeftTop D k hkn * SigHat_k) ≤
        Matrix.spectralNorm ((Z - Zhat).complRangeProjector * svdLeftTop D k hkn * SigHat_k) +
          Matrix.spectralNorm ((Z - Zhat).rangeProjector - Z.rangeProjector) *
            Matrix.spectralNorm (svdLeftTop D k hkn * SigHat_k) := by
      rw [hdecomp]
      exact (Matrix.spectralNorm_add_le _ _).trans
        (add_le_add le_rfl (Matrix.spectralNorm_mul_le _ _))
    have hmul_le : Matrix.spectralNorm ((Z - Zhat).rangeProjector - Z.rangeProjector) *
        Matrix.spectralNorm (svdLeftTop D k hkn * SigHat_k) ≤
        (Matrix.spectralNorm Zhat * Matrix.spectralNorm A_k) *
          Matrix.spectralNorm (Z - Zhat).pinv := by
      calc Matrix.spectralNorm ((Z - Zhat).rangeProjector - Z.rangeProjector) *
            Matrix.spectralNorm (svdLeftTop D k hkn * SigHat_k)
          ≤ (Matrix.spectralNorm Zhat * Matrix.spectralNorm (Z - Zhat).pinv) *
              Matrix.spectralNorm A_k :=
              mul_le_mul hgap hnorm_U (Matrix.spectralNorm_nonneg _)
                (mul_nonneg (Matrix.spectralNorm_nonneg _) (Matrix.spectralNorm_nonneg _))
        _ = (Matrix.spectralNorm Zhat * Matrix.spectralNorm A_k) *
              Matrix.spectralNorm (Z - Zhat).pinv := by ring
    linarith
  have hmono : ∫ Z, (Matrix.spectralNorm (Z.complRangeProjector * A) -
        Matrix.spectralNorm A_perp) ∂μ ≤
      ∫ Z, (Matrix.spectralNorm ((Z - Zhat).complRangeProjector * svdLeftTop D k hkn * SigHat_k) +
        (Matrix.spectralNorm Zhat * Matrix.spectralNorm A_k) *
          Matrix.spectralNorm (Z - Zhat).pinv) ∂μ :=
    integral_mono_ae (hint_sA.sub (integrable_const _)) (hint_sU.add (hint_pinv.const_mul _))
      hpt_ae
  rw [integral_sub hint_sA (integrable_const _), integral_const, probReal_univ, one_smul,
    integral_add hint_sU (hint_pinv.const_mul _), integral_const_mul] at hmono
  have hint_eq : ∫ Z : Matrix (Fin n) (Fin p) ℝ, Matrix.spectralNorm
      ((Z - Zhat).complRangeProjector * svdLeftTop D k hkn * SigHat_k) ∂μ =
      ∫ W : Matrix (Fin n) (Fin p) ℝ,
        Matrix.spectralNorm (W.complRangeProjector * svdLeftTop D k hkn * SigHat_k)
          ∂(matrixNormalMeasure 0 CovZ 1) := by
    simpa only [Matrix.mul_assoc] using
      integral_sub_complRangeProjector_spectral Zhat hCov (svdLeftTop D k hkn * SigHat_k)
  have hthm5_0 := (thm_5_centered hD hnm hkm hk1 hkp hCov hunit).1
  have hmul : (Matrix.spectralNorm Zhat * Matrix.spectralNorm A_k) *
      ∫ Z, Matrix.spectralNorm (Z - Zhat).pinv ∂μ ≤ shift * Matrix.spectralNorm A_k := by
    have hnn : 0 ≤ Matrix.spectralNorm Zhat * Matrix.spectralNorm A_k :=
      mul_nonneg (Matrix.spectralNorm_nonneg _) (Matrix.spectralNorm_nonneg _)
    calc (Matrix.spectralNorm Zhat * Matrix.spectralNorm A_k) *
          ∫ Z, Matrix.spectralNorm (Z - Zhat).pinv ∂μ
        ≤ (Matrix.spectralNorm Zhat * Matrix.spectralNorm A_k) *
            ((Real.exp 1 * Real.sqrt CovZ.rank / ((CovZ.rank : ℝ) - p)) /
              Real.sqrt (covMinNonzeroEig CovZ hCov)) :=
            mul_le_mul_of_nonneg_left hpinv hnn
      _ = shift * Matrix.spectralNorm A_k := by dsimp [shift]; ring
  linarith [hmono, hint_eq, hthm5_0, hmul]

private lemma cTotSp_le_of_sq_le {n m k : ℕ} (D : FullSVD n m) (hkn : k ≤ n) (p : ℕ)
    (hkp : k < p) {CovZ : Matrix (Fin n) (Fin n) ℝ} (hCov : CovZ.PosSemidef)
    (hunit : IsUnit (projCovTop D k hkn CovZ)) {N₁ N₂ : Matrix (Fin k) (Fin k) ℝ}
    (hN₁ : N₁ᵀ = N₁) (hN₂ : N₂ᵀ = N₂) (hle : N₁ * N₁ ≤ N₂ * N₂) :
    cDepSp D hkn CovZ N₁ ≤ cDepSp D hkn CovZ N₂ ∧
      cSp D hkn p CovZ N₁ ≤ cSp D hkn p CovZ N₂ ∧
      cTotSp D hkn p CovZ N₁ ≤ cTotSp D hkn p CovZ N₂ := by
  have hpd := posDef_projCovTop D k hkn hCov hunit
  have hinv_psd : (projCovTop D k hkn CovZ)⁻¹.PosSemidef := hpd.inv.posSemidef
  have hconj_le : ∀ {r : ℕ} (L : Matrix (Fin r) (Fin k) ℝ),
      (L * N₁) * (L * N₁)ᵀ ≤ (L * N₂) * (L * N₂)ᵀ := by
    intro r L
    have hL1 : (L * N₁) * (L * N₁)ᵀ = L * (N₁ * N₁) * Lᵀ := by
      rw [Matrix.transpose_mul, hN₁]; simp only [Matrix.mul_assoc]
    have hL2 : (L * N₂) * (L * N₂)ᵀ = L * (N₂ * N₂) * Lᵀ := by
      rw [Matrix.transpose_mul, hN₂]; simp only [Matrix.mul_assoc]
    rw [hL1, hL2, Matrix.le_iff]
    have hdiff : L * (N₂ * N₂) * Lᵀ - L * (N₁ * N₁) * Lᵀ =
        (Lᵀ)ᴴ * (N₂ * N₂ - N₁ * N₁) * Lᵀ := by
      rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose,
        Matrix.mul_sub, Matrix.sub_mul]
    rw [hdiff]
    exact (Matrix.le_iff.mp hle).conjTranspose_mul_mul_same Lᵀ
  have h1 : cDepSp D hkn CovZ N₁ ≤ cDepSp D hkn CovZ N₂ := by
    rw [cDepSp_def, cDepSp_def]
    exact spectralNorm_le_of_mul_transpose_self_le (hconj_le _)
  let R := CFC.sqrt (projCovTop D k hkn CovZ)⁻¹
  have hR_symm : Rᵀ = R := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).isHermitian.eq
  have hRR : R * R = (projCovTop D k hkn CovZ)⁻¹ :=
    CFC.sqrt_mul_sqrt_self _ hinv_psd.nonneg
  have hgram_eq : ∀ N : Matrix (Fin k) (Fin k) ℝ,
      Nᵀ * (projCovTop D k hkn CovZ)⁻¹ * N = (R * N)ᵀ * (R * N) := fun N ↦ by
    rw [Matrix.transpose_mul, hR_symm, ← hRR]
    simp only [Matrix.mul_assoc]
  have hcfc_frob : ∀ N : Matrix (Fin k) (Fin k) ℝ,
      frobNorm (CFC.sqrt (Nᵀ * (projCovTop D k hkn CovZ)⁻¹ * N)) = frobNorm (R * N) := fun N ↦ by
    have hN_psd : (Nᵀ * (projCovTop D k hkn CovZ)⁻¹ * N).PosSemidef := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        hinv_psd.conjTranspose_mul_mul_same N
    have hsq : frobNorm (CFC.sqrt (Nᵀ * (projCovTop D k hkn CovZ)⁻¹ * N)) ^ 2 =
        frobNorm (R * N) ^ 2 := by
      have hH_symm : (CFC.sqrt (Nᵀ * (projCovTop D k hkn CovZ)⁻¹ * N))ᵀ =
          CFC.sqrt (Nᵀ * (projCovTop D k hkn CovZ)⁻¹ * N) := by
        rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
        exact (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).isHermitian.eq
      rw [frobNorm_sq_eq_trace_mul_transpose, hH_symm,
        CFC.sqrt_mul_sqrt_self _ hN_psd.nonneg, hgram_eq N, frobNorm_sq_eq_trace_transpose_mul]
    exact (sq_eq_sq₀ (frobNorm_nonneg _) (frobNorm_nonneg _)).mp hsq
  have hcfc_spec : ∀ N : Matrix (Fin k) (Fin k) ℝ,
      Matrix.spectralNorm (CFC.sqrt (Nᵀ * (projCovTop D k hkn CovZ)⁻¹ * N)) =
        Matrix.spectralNorm (R * N) := fun N ↦ by
    have hN_psd : (Nᵀ * (projCovTop D k hkn CovZ)⁻¹ * N).PosSemidef := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        hinv_psd.conjTranspose_mul_mul_same N
    have hsq : Matrix.spectralNorm (CFC.sqrt (Nᵀ * (projCovTop D k hkn CovZ)⁻¹ * N)) ^ 2 =
        Matrix.spectralNorm (R * N) ^ 2 := by
      have hH_symm : (CFC.sqrt (Nᵀ * (projCovTop D k hkn CovZ)⁻¹ * N))ᵀ =
          CFC.sqrt (Nᵀ * (projCovTop D k hkn CovZ)⁻¹ * N) := by
        rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
        exact (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).isHermitian.eq
      rw [← Matrix.spectralNorm_mul_transpose_self, hH_symm,
        CFC.sqrt_mul_sqrt_self _ hN_psd.nonneg, hgram_eq N, Matrix.spectralNorm_transpose_mul_self]
    exact (sq_eq_sq₀ (Matrix.spectralNorm_nonneg _) (Matrix.spectralNorm_nonneg _)).mp hsq
  have h2_frob : frobNorm (CFC.sqrt (N₁ᵀ * (projCovTop D k hkn CovZ)⁻¹ * N₁)) ≤
      frobNorm (CFC.sqrt (N₂ᵀ * (projCovTop D k hkn CovZ)⁻¹ * N₂)) := by
    rw [hcfc_frob N₁, hcfc_frob N₂]
    exact frobNorm_le_of_mul_transpose_self_le (hconj_le R)
  have h2_spec : Matrix.spectralNorm (CFC.sqrt (N₁ᵀ * (projCovTop D k hkn CovZ)⁻¹ * N₁)) ≤
      Matrix.spectralNorm (CFC.sqrt (N₂ᵀ * (projCovTop D k hkn CovZ)⁻¹ * N₂)) := by
    rw [hcfc_spec N₁, hcfc_spec N₂]
    exact spectralNorm_le_of_mul_transpose_self_le (hconj_le R)
  have h2 : cSp D hkn p CovZ N₁ ≤ cSp D hkn p CovZ N₂ := by
    rw [cSp_def, cSp_def]
    have hp_sub : (0 : ℝ) ≤ (p : ℝ) - k := by
      have : (k : ℝ) < p := by exact_mod_cast hkp
      linarith
    have hterm1 : Matrix.spectralNorm (CFC.sqrt (condCov D k hkn CovZ)) *
          frobNorm (CFC.sqrt (N₁ᵀ * (projCovTop D k hkn CovZ)⁻¹ * N₁)) /
          Real.sqrt ((p : ℝ) - k - 1) ≤
        Matrix.spectralNorm (CFC.sqrt (condCov D k hkn CovZ)) *
          frobNorm (CFC.sqrt (N₂ᵀ * (projCovTop D k hkn CovZ)⁻¹ * N₂)) /
          Real.sqrt ((p : ℝ) - k - 1) :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left h2_frob (Matrix.spectralNorm_nonneg _)) (Real.sqrt_nonneg _)
    have hterm2 : Real.exp 1 * Real.sqrt p / ((p : ℝ) - k) *
          frobNorm (CFC.sqrt (condCov D k hkn CovZ)) *
            Matrix.spectralNorm (CFC.sqrt (N₁ᵀ * (projCovTop D k hkn CovZ)⁻¹ * N₁)) ≤
        Real.exp 1 * Real.sqrt p / ((p : ℝ) - k) *
          frobNorm (CFC.sqrt (condCov D k hkn CovZ)) *
            Matrix.spectralNorm (CFC.sqrt (N₂ᵀ * (projCovTop D k hkn CovZ)⁻¹ * N₂)) := by
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left h2_spec (frobNorm_nonneg _))
        (div_nonneg (mul_nonneg (Real.exp_pos 1).le (Real.sqrt_nonneg _)) hp_sub)
    exact add_le_add hterm1 hterm2
  refine ⟨h1, h2, ?_⟩
  rw [cTotSp_def, cTotSp_def]
  exact add_le_add h1 h2

/-- **Remark after Theorem 5**: Theorem 5's bound is tighter than Theorem 4's bound:
`ĉ_k ≤ c_k`, `d̂_k = d_k`, and `φ(d̂_k) ‖Σ̂_k‖₂ ≤ φ(d_k) ‖Σ_k‖₂`. -/
theorem thm_5_tighter_than_thm_4 {n m k : ℕ} {A : Matrix (Fin n) (Fin m) ℝ} {D : FullSVD n m}
    (hD : D.IsFullSVD A) (hnm : m ≤ n) (hkm : k ≤ m) (p : ℕ) (hkp : k < p)
    {CovZ : Matrix (Fin n) (Fin n) ℝ} (hCov : CovZ.PosSemidef)
    (hunit : IsUnit (projCovTop D k (hkm.trans hnm) CovZ)) :
    let hkn := hkm.trans hnm
    let Sig_k := svdSigmaTop D k (le_min hkn hkm)
    let SigHat_k := svdSigmaHat D k (le_min hkn hkm)
    cTotSp D hkn p CovZ SigHat_k ≤ cTotSp D hkn p CovZ Sig_k ∧
      phi (cTotSp D hkn p CovZ 1) * Matrix.spectralNorm SigHat_k ≤
        phi (cTotSp D hkn p CovZ 1) * Matrix.spectralNorm Sig_k := by
  intro hkn Sig_k SigHat_k
  have hSig_sq_le : SigHat_k * SigHat_k ≤ Sig_k * Sig_k := by
    rw [svdSigmaHat_mul_self hD hkm hnm, Matrix.le_iff, sub_sub_cancel]
    exact Matrix.PosSemidef.smul Matrix.PosSemidef.one (sq_nonneg _)
  have hSig_symm : Sig_kᵀ = Sig_k := by
    dsimp [Sig_k]; rw [svdSigmaTop_def, Matrix.diagonal_transpose]
  have htot := (cTotSp_le_of_sq_le D hkn p hkp hCov hunit
    (svdSigmaHat_transpose k _) hSig_symm hSig_sq_le).2.2
  exact ⟨htot, mul_le_mul_of_nonneg_left (spectralNorm_svdSigmaHat_le hD hkm hnm)
    (phi_nonneg (cTotSp_nonneg D hkn p hkp.le CovZ 1))⟩

end Theorem5

/-! ### 2. Joint Intended-Domain Non-Vacuity Witness (`4 × 3`, `k = 1`, `p = 3 < r = 4`) -/

section Witness

private def witnessU : Matrix (Fin 4) (Fin 4) ℝ := 1
private def witnessV : Matrix (Fin 3) (Fin 3) ℝ := 1
private def witnessS : Fin 3 → ℝ := ![4, 2, 1]
private def witnessD : FullSVD 4 3 := ⟨witnessU, witnessS, witnessV⟩
private def witnessA : Matrix (Fin 4) (Fin 3) ℝ := witnessD.eval
private def witnessZhat : Matrix (Fin 4) (Fin 3) ℝ :=
  Matrix.of fun i _ ↦ if i = 0 then 1 else 0
private def witnessVec : Fin 4 → ℝ := ![1, 1, 0, 0]
private def witnessCovZ : Matrix (Fin 4) (Fin 4) ℝ :=
  1 + Matrix.vecMulVec witnessVec witnessVec

/-- Joint intended-domain non-vacuity check: on a concrete rank-3 `4 × 3` matrix `A`, nonzero mean
`Zhat ≠ 0`, and non-diagonal correlated full-rank covariance `CovZ` (`r = 4 > p = 3 > k + 1 = 2`,
`Cov_{⊥,k} ≠ 0`), all joint hypotheses of Proposition 2 and Theorems 3, 4, and 5 hold
simultaneously and produce a strictly tighter bound in Theorem 5. -/
theorem exists_thm_3_4_5_intended_witness :
    ∃ (A : Matrix (Fin 4) (Fin 3) ℝ) (D : FullSVD 4 3) (Zhat : Matrix (Fin 4) (Fin 3) ℝ)
      (CovZ : Matrix (Fin 4) (Fin 4) ℝ),
      D.IsFullSVD A ∧ 3 ≤ 4 ∧ 1 ≤ 3 ∧ 1 + 1 < 3 ∧
      CovZ.PosSemidef ∧ 3 < CovZ.rank ∧ IsUnit (projCovTop D 1 (by decide) CovZ) ∧
      Zhat ≠ 0 ∧ projCovCross D 1 (by decide) CovZ ≠ 0 ∧
      cTotSp D (by decide) 3 CovZ (svdSigmaHat D 1 (by decide)) <
        cTotSp D (by decide) 3 CovZ (svdSigmaTop D 1 (by decide)) := by
  have hD : witnessD.IsFullSVD witnessA := by
    refine ⟨OneMemClass.one_mem _, OneMemClass.one_mem _, ?_, ?_, rfl⟩
    · intro i; fin_cases i <;> dsimp [witnessD, witnessS] <;> norm_num
    · intro i j hij
      fin_cases i <;> fin_cases j <;>
        first
        | exact absurd hij (by decide)
        | (dsimp [witnessD, witnessS]; norm_num)
  have hcol_psd : (Matrix.vecMulVec witnessVec witnessVec).PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
    · ext i j; simp [Matrix.vecMulVec_apply, mul_comm]
    · simp only [star_trivial, dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply]
      have hsq : ∑ i : Fin 4, x i * ∑ j : Fin 4, witnessVec i * witnessVec j * x j =
          (∑ i : Fin 4, witnessVec i * x i) ^ 2 := by
        simp only [Fin.sum_univ_four]; ring
      rw [hsq]
      exact sq_nonneg _
  have hCov : witnessCovZ.PosSemidef := Matrix.PosSemidef.one.add hcol_psd
  have hCov_pd : witnessCovZ.PosDef := Matrix.PosSemidef.posDef_one_add hcol_psd
  have hrk : witnessCovZ.rank = 4 := by
    rw [Matrix.rank_of_isUnit witnessCovZ hCov_pd.isUnit, Fintype.card_fin]
  have htop : projCovTop witnessD 1 (by decide) witnessCovZ =
      Matrix.of ![![(2 : ℝ)]] := by
    ext i j; fin_cases i; fin_cases j
    simp only [projCovTop_def, svdLeftTop_def, witnessD, witnessU, witnessCovZ, witnessVec,
      Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, Matrix.one_apply,
      Matrix.add_apply, Matrix.vecMulVec_apply, Matrix.of_apply, Fin.sum_univ_four, Fin.isValue]
    norm_num
  have hunit : IsUnit (projCovTop witnessD 1 (by decide) witnessCovZ) := by
    rw [htop, Matrix.isUnit_iff_isUnit_det]
    norm_num
  have hZhat : witnessZhat ≠ 0 := by
    intro h
    have h0 := congrFun (congrFun h 0) 0
    simp [witnessZhat] at h0
  have hcross : projCovCross witnessD 1 (by decide) witnessCovZ ≠ 0 := by
    intro h
    have h0 := congrFun (congrFun h 0) 0
    simp only [projCovCross_def, svdLeftBot_def, svdLeftTop_def, witnessD, witnessU, witnessCovZ,
      witnessVec, Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply,
      Matrix.one_apply, Matrix.add_apply, Matrix.vecMulVec_apply, Matrix.zero_apply,
      Fin.sum_univ_four, Fin.isValue, Fin.castLE_zero] at h0
    norm_num at h0
  have hSig_sq_le : svdSigmaHat witnessD 1 (by decide) * svdSigmaHat witnessD 1 (by decide) ≤
      svdSigmaTop witnessD 1 (by decide) * svdSigmaTop witnessD 1 (by decide) := by
    rw [svdSigmaHat_mul_self hD (by decide) (by decide), Matrix.le_iff, sub_sub_cancel]
    exact Matrix.PosSemidef.smul Matrix.PosSemidef.one (sq_nonneg _)
  have hSig_symm : (svdSigmaTop witnessD 1 (by decide))ᵀ = svdSigmaTop witnessD 1 (by decide) := by
    rw [svdSigmaTop_def, Matrix.diagonal_transpose]
  have hsp_le := (cTotSp_le_of_sq_le witnessD (by decide) 3 (by decide) hCov hunit
    (svdSigmaHat_transpose 1 _) hSig_symm hSig_sq_le).2.1
  have hdep_lt : cDepSp witnessD (by decide) witnessCovZ (svdSigmaHat witnessD 1 (by decide)) <
      cDepSp witnessD (by decide) witnessCovZ (svdSigmaTop witnessD 1 (by decide)) := by
    have hinv_top : (projCovTop witnessD 1 (by decide) witnessCovZ)⁻¹ =
        Matrix.of ![![(1 / 2 : ℝ)]] := by
      rw [htop]; refine Matrix.inv_eq_right_inv ?_
      ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply]
    have hsig_top_0 : svdSigmaTop witnessD 1 (by decide) 0 0 = 4 := by
      simp [witnessD, witnessS]
    have hsig_hat_0 : svdSigmaHat witnessD 1 (by decide) 0 0 = Real.sqrt 12 := by
      simp [witnessD, witnessS]; norm_num
    have hvec_norm : ∀ a : ℝ,
        Matrix.spectralNorm (projCovCross witnessD 1 (by decide) witnessCovZ *
          (projCovTop witnessD 1 (by decide) witnessCovZ)⁻¹ * Matrix.of ![![a]]) = |a| / 2 := by
      intro a
      let M := projCovCross witnessD 1 (by decide) witnessCovZ *
        (projCovTop witnessD 1 (by decide) witnessCovZ)⁻¹ * Matrix.of ![![a]]
      have hM_sq : Mᵀ * M = Matrix.of ![![a ^ 2 / 4]] := by
        ext i j; fin_cases i; fin_cases j
        dsimp only [M]
        rw [hinv_top]
        simp only [projCovCross_def, svdLeftBot_def, svdLeftTop_def, witnessD, witnessU,
          witnessCovZ, witnessVec, Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply,
          Matrix.one_apply, Matrix.vecMulVec_apply, Matrix.add_apply, Matrix.of_apply,
          Fin.sum_univ_four]
        norm_num; ring
      have hnn : 0 ≤ a ^ 2 / 4 := by positivity
      have hsn : Matrix.spectralNorm M ^ 2 = a ^ 2 / 4 := by
        rw [← Matrix.spectralNorm_transpose_mul_self, hM_sq]
        have hdiag : (Matrix.of ![![a ^ 2 / 4]] : Matrix (Fin 1) (Fin 1) ℝ) =
            Matrix.diagonal fun _ ↦ a ^ 2 / 4 := by
          ext i j; fin_cases i; fin_cases j; simp
        rw [hdiag, spectralNorm_diagonal_eq_max (fun _ ↦ hnn) 0 (fun _ ↦ le_rfl)]
      have hsq_eq : Matrix.spectralNorm M ^ 2 = (|a| / 2) ^ 2 := by
        rw [hsn, div_pow, sq_abs]; norm_num
      exact (sq_eq_sq₀ (Matrix.spectralNorm_nonneg _) (by positivity)).mp hsq_eq
    have htop_mat : svdSigmaTop witnessD 1 (by decide) = Matrix.of ![![(4 : ℝ)]] := by
      ext i j; fin_cases i; fin_cases j; exact hsig_top_0
    have hhat_mat : svdSigmaHat witnessD 1 (by decide) = Matrix.of ![![Real.sqrt 12]] := by
      ext i j; fin_cases i; fin_cases j; exact hsig_hat_0
    rw [cDepSp_def, cDepSp_def, htop_mat, hhat_mat, hvec_norm _, hvec_norm _]
    have hlt_sqrt : Real.sqrt 12 < 4 := Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
    rw [abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (by norm_num)]
    linarith
  refine ⟨witnessA, witnessD, witnessZhat, witnessCovZ, hD, by decide, by decide, by decide,
    hCov, by omega, hunit, hZhat, hcross, ?_⟩
  rw [cTotSp_def, cTotSp_def]
  linarith

end Witness

end Papers.arxiv_2206_08793
