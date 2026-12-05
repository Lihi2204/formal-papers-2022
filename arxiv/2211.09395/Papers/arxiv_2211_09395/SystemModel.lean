module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Son T. Duong, Ha H. Nguyen, Ebrahim Bedeer,
   "Multi-level Design for Multiple-Symbol Non-Coherent Unitary Constellations for Massive SIMO
   Systems", arXiv:2211.09395 (v1), https://arxiv.org/abs/2211.09395. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Trace
import PaperLib.LinearAlgebra.Matrix.Woodbury
import Mathlib.Analysis.Real.Sqrt
import Mathlib.InformationTheory.KullbackLeibler.KLFun

/-!
# Non-Coherent SIMO System Model and KL Divergence

Formalizes Section II (`section:system_model`) of Son T. Duong, Ha H. Nguyen, and Ebrahim Bedeer,
*Multi-level Design for Multiple-Symbol Non-Coherent Unitary Constellations for Massive SIMO
Systems* (`arXiv:2211.09395v1`).

## Main declarations

- `Papers.arxiv_2211_09395.sqNorm`: Squared Euclidean norm `‖s‖²` of a complex transmit sequence.
- `Papers.arxiv_2211_09395.hermitianInner`: Hermitian inner product `s₁ᵀ s₂*`.
- `Papers.arxiv_2211_09395.averageSNR`: Average receive SNR `1 / (K * σ²)` per antenna.
- `Papers.arxiv_2211_09395.covMatrix`: Rank-1-plus-noise covariance `s* sᵀ + σ² I_K`.
- `Papers.arxiv_2211_09395.det_covMatrix`: Rank-1 determinant identity `(σ² + ‖s‖²) (σ²)^(K - 1)`.
- `Papers.arxiv_2211_09395.inv_covMatrix`: Sherman-Morrison inverse of `covMatrix`.
- `Papers.arxiv_2211_09395.condPdf` and `Papers.arxiv_2211_09395.condPdf_eq_simplified`:
  Conditional receive density `f(Y | s)` and its rank-1 closed form.
- `Papers.arxiv_2211_09395.paperMLScore` and `Papers.arxiv_2211_09395.exactLogLikelihoodScore`:
  Maximum-likelihood detection metrics and exact log-likelihood difference identity.
- `Papers.arxiv_2211_09395.gaussianKLPerAntenna` and
  `Papers.arxiv_2211_09395.gaussianKLPerAntenna_eq_closedForm`: Average Kullback-Leibler
  divergence per antenna between conditional receive distributions and its closed-form form.

## Source correspondence

- `main-Final.tex` (`section:system_model`, lines 120–148):
  - `averageSNR`: line 127 (`\text{SNR}=1/(K\sigma^2)`).
  - `condPdf`, `condPdf_eq_simplified`: `eqn:density_func` (lines 130–134).
  - `paperMLScore`, `exactLogLikelihoodScore`: `eqn:ML_detector` (lines 136–139).
  - `gaussianKLPerAntenna`, `gaussianKLPerAntenna_eq_closedForm`: `eq:KL_def` (lines 143–148).

## Formalization Notes

- In `eqn:ML_detector` (line 137), the penalty term `- M (\sigma^2 + \Vert s \Vert^2)` omits the
  logarithm `\ln` from `\ln f(Y | s)` (`- M \ln(\sigma^2 + \Vert s \Vert^2)`). Both metrics are
  defined here and compared in `log_condPdf_sub_eq` and `paperMLScore_le_iff_exact_of_sqNorm_eq`.
- In `eq:KL_def` (line 145), the integral display omits `\ln` inside `\mathbb{E}(f/f)`; the
  closed-form evaluation on lines 146–147 agrees with the true KL divergence.
-/

namespace Papers.arxiv_2211_09395

open scoped BigOperators Matrix ComplexConjugate

public section

/-- Squared Euclidean norm `‖s‖² = ∑ k, |s k|²` of a complex transmit vector `s ∈ ℂ^K`. -/
def sqNorm {K : ℕ} (s : Fin K → ℂ) : ℝ :=
  ∑ k, Complex.normSq (s k)

theorem sqNorm_def {K : ℕ} (s : Fin K → ℂ) :
    sqNorm s = ∑ k, Complex.normSq (s k) := by
  simp only [sqNorm]

@[simp]
theorem sqNorm_zero (K : ℕ) : sqNorm (0 : Fin K → ℂ) = 0 := by
  simp [sqNorm]

theorem sqNorm_nonneg {K : ℕ} (s : Fin K → ℂ) : 0 ≤ sqNorm s :=
  Finset.sum_nonneg fun k _ ↦ Complex.normSq_nonneg (s k)

theorem sqNorm_eq_zero_iff {K : ℕ} (s : Fin K → ℂ) : sqNorm s = 0 ↔ s = 0 := by
  rw [sqNorm_def, Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ Complex.normSq_nonneg (s k)]
  simp [funext_iff]

theorem sqNorm_smul {K : ℕ} (c : ℂ) (s : Fin K → ℂ) :
    sqNorm (c • s) = Complex.normSq c * sqNorm s := by
  simp [sqNorm, Finset.mul_sum]

theorem sqNorm_real_smul {K : ℕ} (a : ℝ) (s : Fin K → ℂ) :
    sqNorm ((a : ℂ) • s) = a ^ 2 * sqNorm s := by
  rw [sqNorm_smul, Complex.normSq_ofReal, sq]

/-- Hermitian bilinear pairing `s₁ᵀ s₂* = ∑ k, s₁ k * star (s₂ k)`. -/
def hermitianInner {K : ℕ} (s₁ s₂ : Fin K → ℂ) : ℂ :=
  ∑ k, s₁ k * star (s₂ k)

theorem hermitianInner_def {K : ℕ} (s₁ s₂ : Fin K → ℂ) :
    hermitianInner s₁ s₂ = ∑ k, s₁ k * star (s₂ k) := by
  simp only [hermitianInner]

@[simp]
theorem hermitianInner_self {K : ℕ} (s : Fin K → ℂ) :
    hermitianInner s s = (sqNorm s : ℂ) := by
  simp [hermitianInner, sqNorm, Complex.mul_conj', Complex.normSq_eq_norm_sq]

@[simp]
theorem hermitianInner_smul_left {K : ℕ} (c : ℂ) (s₁ s₂ : Fin K → ℂ) :
    hermitianInner (c • s₁) s₂ = c * hermitianInner s₁ s₂ := by
  simp [hermitianInner, Finset.mul_sum, mul_assoc]

@[simp]
theorem hermitianInner_smul_right {K : ℕ} (c : ℂ) (s₁ s₂ : Fin K → ℂ) :
    hermitianInner s₁ (c • s₂) = star c * hermitianInner s₁ s₂ := by
  simp only [hermitianInner, Pi.smul_apply, smul_eq_mul, star_mul', Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

theorem normSq_hermitianInner_le {K : ℕ} (s₁ s₂ : Fin K → ℂ) :
    Complex.normSq (hermitianInner s₁ s₂) ≤ sqNorm s₁ * sqNorm s₂ := by
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (Fin K))
    (fun k ↦ ‖s₁ k‖) (fun k ↦ ‖s₂ k‖)
  have hnorm : ‖hermitianInner s₁ s₂‖ ≤ ∑ k, ‖s₁ k‖ * ‖s₂ k‖ := by
    calc ‖∑ k, s₁ k * star (s₂ k)‖
      _ ≤ ∑ k, ‖s₁ k * star (s₂ k)‖ := norm_sum_le _ _
      _ = ∑ k, ‖s₁ k‖ * ‖s₂ k‖ := by simp
  have hnonneg : 0 ≤ ∑ k, ‖s₁ k‖ * ‖s₂ k‖ :=
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hsq1 : ∑ k : Fin K, ‖s₁ k‖ ^ 2 = sqNorm s₁ := by
    simp [sqNorm, Complex.normSq_eq_norm_sq]
  have hsq2 : ∑ k : Fin K, ‖s₂ k‖ ^ 2 = sqNorm s₂ := by
    simp [sqNorm, Complex.normSq_eq_norm_sq]
  rw [Complex.normSq_eq_norm_sq]
  calc ‖hermitianInner s₁ s₂‖ ^ 2
    _ ≤ (∑ k, ‖s₁ k‖ * ‖s₂ k‖) ^ 2 := by nlinarith [norm_nonneg (hermitianInner s₁ s₂)]
    _ ≤ (Real.sqrt (∑ k, ‖s₁ k‖ ^ 2) * Real.sqrt (∑ k, ‖s₂ k‖ ^ 2)) ^ 2 := by nlinarith
    _ = (∑ k, ‖s₁ k‖ ^ 2) * (∑ k, ‖s₂ k‖ ^ 2) := by
        rw [mul_pow, Real.sq_sqrt (hsq1 ▸ sqNorm_nonneg s₁),
          Real.sq_sqrt (hsq2 ▸ sqNorm_nonneg s₂)]
    _ = sqNorm s₁ * sqNorm s₂ := by rw [hsq1, hsq2]

/-- Average receive signal-to-noise ratio `SNR = 1 / (K * σ²)` per antenna (Section II). -/
noncomputable def averageSNR (K : ℕ) (σSq : ℝ) : ℝ :=
  1 / ((K : ℝ) * σSq)

theorem averageSNR_def (K : ℕ) (σSq : ℝ) :
    averageSNR K σSq = 1 / ((K : ℝ) * σSq) := by
  simp only [averageSNR]

/-- Temporal covariance matrix `Σ(s) = s* sᵀ + σ² I_K` of a transmit block `s`. -/
def covMatrix {K : ℕ} (σSq : ℝ) (s : Fin K → ℂ) : Matrix (Fin K) (Fin K) ℂ :=
  Matrix.vecMulVec (star s) s + (σSq : ℂ) • (1 : Matrix (Fin K) (Fin K) ℂ)

theorem covMatrix_def {K : ℕ} (σSq : ℝ) (s : Fin K → ℂ) :
    covMatrix σSq s = Matrix.vecMulVec (star s) s + (σSq : ℂ) • (1 : Matrix (Fin K) (Fin K) ℂ) := by
  simp only [covMatrix]

private lemma scalarMat_isUnit {K : ℕ} {c : ℂ} (hc : c ≠ 0) :
    IsUnit (c • (1 : Matrix (Fin K) (Fin K) ℂ)) := by
  refine ⟨⟨c • 1, c⁻¹ • 1, ?_, ?_⟩, rfl⟩
  · ext i j
    simp [Matrix.mul_apply, Matrix.one_apply, hc]
  · ext i j
    simp [Matrix.mul_apply, Matrix.one_apply, hc]

private lemma scalarMat_inv {K : ℕ} {c : ℂ} (hc : c ≠ 0) :
    (c • (1 : Matrix (Fin K) (Fin K) ℂ))⁻¹ = c⁻¹ • (1 : Matrix (Fin K) (Fin K) ℂ) := by
  apply Matrix.inv_eq_right_inv
  ext i j
  simp [Matrix.mul_apply, Matrix.one_apply, hc]

private lemma scalarMat_mulVec {K : ℕ} (c : ℂ) (x : Fin K → ℂ) :
    (c • (1 : Matrix (Fin K) (Fin K) ℂ)) *ᵥ x = c • x := by
  ext i
  simp [Matrix.mulVec, dotProduct, Matrix.one_apply]

private lemma vecMul_scalarMat {K : ℕ} (x : Fin K → ℂ) (c : ℂ) :
    x ᵥ* (c • (1 : Matrix (Fin K) (Fin K) ℂ)) = c • x := by
  ext j
  simp [Matrix.vecMul, dotProduct, Matrix.one_apply, eq_comm, mul_comm]

private lemma dotProduct_star_self {K : ℕ} (s : Fin K → ℂ) :
    s ⬝ᵥ star s = (sqNorm s : ℂ) := by
  simp [dotProduct, sqNorm, Complex.mul_conj', Complex.normSq_eq_norm_sq]

/-- Rank-1 matrix determinant identity `det(s* sᵀ + σ² I_K) = (σ² + ‖s‖²) (σ²)^(K - 1)` for `K ≥ 1`.
Matches the denominator factor in `eqn:density_func` with variance parameter `σSq = σ²`. -/
theorem det_covMatrix {K : ℕ} (hK : 1 ≤ K) {σSq : ℝ} (hσ : 0 < σSq) (s : Fin K → ℂ) :
    (covMatrix σSq s).det = (((σSq + sqNorm s) * σSq ^ (K - 1) : ℝ) : ℂ) := by
  have hσc : (σSq : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hσ.ne'
  rw [covMatrix_def, add_comm,
    Matrix.det_add_vecMulVec (scalarMat_isUnit (K := K) hσc) (star s) s]
  rw [Matrix.det_smul, Matrix.det_one, Fintype.card_fin, mul_one, scalarMat_inv hσc,
    scalarMat_mulVec, dotProduct_smul, smul_eq_mul, dotProduct_star_self]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hK
  simp only [Nat.add_sub_cancel_left]
  push_cast
  have hpow : (σSq : ℂ) ^ (1 + k) = (σSq : ℂ) * (σSq : ℂ) ^ k := by ring
  rw [hpow]
  field_simp [hσc]

theorem det_covMatrix_re_pos {K : ℕ} (hK : 1 ≤ K) {σSq : ℝ} (hσ : 0 < σSq) (s : Fin K → ℂ) :
    0 < (covMatrix σSq s).det.re := by
  rw [det_covMatrix hK hσ s, Complex.ofReal_re]
  exact mul_pos (add_pos_of_pos_of_nonneg hσ (sqNorm_nonneg s)) (pow_pos hσ _)

theorem isUnit_covMatrix {K : ℕ} {σSq : ℝ} (hσ : 0 < σSq) (s : Fin K → ℂ) :
    IsUnit (covMatrix σSq s) := by
  have hσc : (σSq : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hσ.ne'
  rw [covMatrix_def, add_comm,
    Matrix.sherman_morrison_isUnit_iff (scalarMat_isUnit (K := K) hσc) (star s) s,
    scalarMat_inv hσc, scalarMat_mulVec, dotProduct_smul, smul_eq_mul, dotProduct_star_self]
  intro hzero
  have hre := congrArg Complex.re hzero
  rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← Complex.ofReal_one, ← Complex.ofReal_add,
    Complex.ofReal_re, Complex.zero_re] at hre
  have hnonneg : 0 ≤ σSq⁻¹ * sqNorm s := mul_nonneg (inv_nonneg.mpr hσ.le) (sqNorm_nonneg s)
  linarith

/-- Sherman-Morrison rank-1 inverse `(s* sᵀ + σ² I_K)⁻¹ = σ⁻² I_K - (σ²(σ² + ‖s‖²))⁻¹ s* sᵀ`. -/
theorem inv_covMatrix {K : ℕ} {σSq : ℝ} (hσ : 0 < σSq) (s : Fin K → ℂ) :
    (covMatrix σSq s)⁻¹ =
      (σSq : ℂ)⁻¹ • (1 : Matrix (Fin K) (Fin K) ℂ) -
        (((σSq * (σSq + sqNorm s) : ℝ) : ℂ)⁻¹) • Matrix.vecMulVec (star s) s := by
  have hσc : (σSq : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hσ.ne'
  have hden_pos : 0 < σSq + sqNorm s := add_pos_of_pos_of_nonneg hσ (sqNorm_nonneg s)
  have hdenc : ((σSq + sqNorm s : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hden_pos.ne'
  have hinv_eq : (((σSq : ℂ) • (1 : Matrix (Fin K) (Fin K) ℂ))⁻¹) =
      (σSq : ℂ)⁻¹ • (1 : Matrix (Fin K) (Fin K) ℂ) := scalarMat_inv hσc
  have hd : 1 + s ⬝ᵥ (((σSq : ℂ) • (1 : Matrix (Fin K) (Fin K) ℂ))⁻¹ *ᵥ star s) ≠ 0 := by
    rw [hinv_eq, scalarMat_mulVec, dotProduct_smul, smul_eq_mul, dotProduct_star_self]
    intro hzero
    have hre := congrArg Complex.re hzero
    rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← Complex.ofReal_one, ← Complex.ofReal_add,
      Complex.ofReal_re, Complex.zero_re] at hre
    have hnonneg : 0 ≤ σSq⁻¹ * sqNorm s := mul_nonneg (inv_nonneg.mpr hσ.le) (sqNorm_nonneg s)
    linarith
  rw [covMatrix_def, add_comm,
    Matrix.sherman_morrison_inv (scalarMat_isUnit (K := K) hσc) hd, hinv_eq,
    scalarMat_mulVec, vecMul_scalarMat, dotProduct_smul, smul_eq_mul, dotProduct_star_self]
  have hvec : Matrix.vecMulVec ((σSq : ℂ)⁻¹ • star s) ((σSq : ℂ)⁻¹ • s) =
      ((σSq : ℂ)⁻¹ * (σSq : ℂ)⁻¹) • Matrix.vecMulVec (star s) s := by
    ext i j
    simp [Matrix.vecMulVec_apply]
    ring
  rw [hvec, smul_smul]
  congr 2
  push_cast
  field_simp [hσc, hdenc]

/-- Simplification of the exponent trace `tr(Yᴴ Y (s* sᵀ + σ² I_K)⁻¹)` in `eqn:density_func`. -/
theorem trace_gram_mul_inv_covMatrix {M K : ℕ} {σSq : ℝ} (hσ : 0 < σSq)
    (Y : Matrix (Fin M) (Fin K) ℂ) (s : Fin K → ℂ) :
    (Yᴴ * Y * (covMatrix σSq s)⁻¹).trace =
      (σSq : ℂ)⁻¹ * (Yᴴ * Y).trace -
        (((σSq * (σSq + sqNorm s) : ℝ) : ℂ)⁻¹) *
          (Yᴴ * Y * Matrix.vecMulVec (star s) s).trace := by
  rw [inv_covMatrix hσ s, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.mul_smul,
    Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul]

/-- Conditional probability density `f(Y | s)` of the received matrix `Y ∈ ℂ^{M × K}` given
transmit block `s ∈ ℂ^K` (`eqn:density_func`, first line). -/
noncomputable def condPdf (M K : ℕ) (σSq : ℝ) (s : Fin K → ℂ)
    (Y : Matrix (Fin M) (Fin K) ℂ) : ℝ :=
  Real.exp (-(Yᴴ * Y * (covMatrix σSq s)⁻¹).trace.re) /
    (Real.pi ^ (K * M) * ((covMatrix σSq s).det.re) ^ M)

theorem condPdf_def (M K : ℕ) (σSq : ℝ) (s : Fin K → ℂ) (Y : Matrix (Fin M) (Fin K) ℂ) :
    condPdf M K σSq s Y =
      Real.exp (-(Yᴴ * Y * (covMatrix σSq s)⁻¹).trace.re) /
        (Real.pi ^ (K * M) * ((covMatrix σSq s).det.re) ^ M) := by
  simp only [condPdf]

/-- Closed-form rank-1 simplification of the conditional receive density `f(Y | s)`
(`eqn:density_func`, second line). -/
theorem condPdf_eq_simplified {M K : ℕ} (hK : 1 ≤ K) {σSq : ℝ} (hσ : 0 < σSq)
    (s : Fin K → ℂ) (Y : Matrix (Fin M) (Fin K) ℂ) :
    condPdf M K σSq s Y =
      Real.exp (-(Yᴴ * Y).trace.re / σSq +
          (Yᴴ * Y * Matrix.vecMulVec (star s) s).trace.re / (σSq * (σSq + sqNorm s))) /
        (Real.pi ^ (K * M) * ((σSq + sqNorm s) * σSq ^ (K - 1)) ^ M) := by
  rw [condPdf_def, trace_gram_mul_inv_covMatrix hσ Y s, det_covMatrix hK hσ s, Complex.ofReal_re]
  congr 2
  rw [Complex.sub_re, ← Complex.ofReal_inv, ← Complex.ofReal_inv,
    Complex.re_ofReal_mul, Complex.re_ofReal_mul]
  ring

theorem condPdf_pos {M K : ℕ} (hK : 1 ≤ K) {σSq : ℝ} (hσ : 0 < σSq)
    (s : Fin K → ℂ) (Y : Matrix (Fin M) (Fin K) ℂ) :
    0 < condPdf M K σSq s Y := by
  rw [condPdf_def]
  exact div_pos (Real.exp_pos _)
    (mul_pos (pow_pos Real.pi_pos _) (pow_pos (det_covMatrix_re_pos hK hσ s) _))

/-- Quadratic matched-filter statistic `Re tr(Yᴴ Y s* sᵀ)`. -/
def signalQuadForm {M K : ℕ} (Y : Matrix (Fin M) (Fin K) ℂ) (s : Fin K → ℂ) : ℝ :=
  (Yᴴ * Y * Matrix.vecMulVec (star s) s).trace.re

theorem signalQuadForm_def {M K : ℕ} (Y : Matrix (Fin M) (Fin K) ℂ) (s : Fin K → ℂ) :
    signalQuadForm Y s = (Yᴴ * Y * Matrix.vecMulVec (star s) s).trace.re := by
  simp only [signalQuadForm]

/-- `Re tr(Yᴴ Y s* sᵀ) = ∑ m, |∑ k, Y m k * star (s k)|²`. -/
theorem signalQuadForm_eq_sum_normSq {M K : ℕ}
    (Y : Matrix (Fin M) (Fin K) ℂ) (s : Fin K → ℂ) :
    signalQuadForm Y s = ∑ m, Complex.normSq (∑ k, Y m k * star (s k)) := by
  have htr : (Yᴴ * Y * Matrix.vecMulVec (star s) s).trace =
      ∑ m : Fin M, (Complex.normSq (∑ k, Y m k * star (s k)) : ℂ) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.vecMulVec_apply, Pi.star_apply]
    calc ∑ i : Fin K, ∑ x : Fin K,
          (∑ x_1 : Fin M, star (Y x_1 i) * Y x_1 x) * (star (s x) * s i)
      _ = ∑ m : Fin M, ∑ i : Fin K, ∑ x : Fin K,
            star (Y m i) * Y m x * (star (s x) * s i) := by
          simp_rw [Finset.sum_mul]
          calc ∑ i : Fin K, ∑ x : Fin K, ∑ m : Fin M,
                star (Y m i) * Y m x * (star (s x) * s i)
            _ = ∑ i : Fin K, ∑ m : Fin M, ∑ x : Fin K,
                  star (Y m i) * Y m x * (star (s x) * s i) :=
                Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
            _ = ∑ m : Fin M, ∑ i : Fin K, ∑ x : Fin K,
                  star (Y m i) * Y m x * (star (s x) * s i) :=
                Finset.sum_comm
      _ = ∑ m : Fin M, (Complex.normSq (∑ k, Y m k * star (s k)) : ℂ) := by
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          have hsq : (∑ k, Y m k * star (s k)) * star (∑ k, Y m k * star (s k)) =
              (Complex.normSq (∑ k, Y m k * star (s k)) : ℂ) := by
            rw [Complex.star_def, Complex.mul_conj', Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
          rw [← hsq, star_sum, Finset.sum_mul_sum, Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
          simp only [star_mul', star_star]
          ring
  rw [signalQuadForm_def, htr, Complex.re_sum]
  simp only [Complex.ofReal_re]

theorem signalQuadForm_nonneg {M K : ℕ} (Y : Matrix (Fin M) (Fin K) ℂ) (s : Fin K → ℂ) :
    0 ≤ signalQuadForm Y s := by
  rw [signalQuadForm_eq_sum_normSq]
  exact Finset.sum_nonneg fun m _ ↦ Complex.normSq_nonneg _

theorem signalQuadForm_smul {M K : ℕ} (Y : Matrix (Fin M) (Fin K) ℂ) (c : ℂ) (s : Fin K → ℂ) :
    signalQuadForm Y (c • s) = Complex.normSq c * signalQuadForm Y s := by
  simp only [signalQuadForm_eq_sum_normSq, Pi.smul_apply, smul_eq_mul, star_mul',
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hsum : (∑ k, Y m k * (star c * star (s k))) = star c * ∑ k, Y m k * star (s k) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hsum, Complex.normSq_mul, Complex.star_def, Complex.normSq_conj]

/-- ML detection objective as written in `eqn:ML_detector` (line 137):
`Re tr(Yᴴ Y s* sᵀ) / (σ²(σ² + ‖s‖²)) - M (σ² + ‖s‖²)`. -/
noncomputable def paperMLScore {M K : ℕ} (σSq : ℝ) (Y : Matrix (Fin M) (Fin K) ℂ)
    (s : Fin K → ℂ) : ℝ :=
  signalQuadForm Y s / (σSq * (σSq + sqNorm s)) - (M : ℝ) * (σSq + sqNorm s)

theorem paperMLScore_def {M K : ℕ} (σSq : ℝ) (Y : Matrix (Fin M) (Fin K) ℂ) (s : Fin K → ℂ) :
    paperMLScore σSq Y s =
      signalQuadForm Y s / (σSq * (σSq + sqNorm s)) - (M : ℝ) * (σSq + sqNorm s) := by
  simp only [paperMLScore]

/-- Exact log-likelihood score derived from `ln f(Y | s)` in `eqn:density_func`:
`Re tr(Yᴴ Y s* sᵀ) / (σ²(σ² + ‖s‖²)) - M ln(σ² + ‖s‖²)`. -/
noncomputable def exactLogLikelihoodScore {M K : ℕ} (σSq : ℝ)
    (Y : Matrix (Fin M) (Fin K) ℂ) (s : Fin K → ℂ) : ℝ :=
  signalQuadForm Y s / (σSq * (σSq + sqNorm s)) - (M : ℝ) * Real.log (σSq + sqNorm s)

theorem exactLogLikelihoodScore_def {M K : ℕ} (σSq : ℝ)
    (Y : Matrix (Fin M) (Fin K) ℂ) (s : Fin K → ℂ) :
    exactLogLikelihoodScore σSq Y s =
      signalQuadForm Y s / (σSq * (σSq + sqNorm s)) - (M : ℝ) * Real.log (σSq + sqNorm s) := by
  simp only [exactLogLikelihoodScore]

/-- Exact log-likelihood difference `ln f(Y | s₁) - ln f(Y | s₂)` equals the difference of
`exactLogLikelihoodScore`. -/
theorem log_condPdf_sub_eq {M K : ℕ} (hK : 1 ≤ K) {σSq : ℝ} (hσ : 0 < σSq)
    (Y : Matrix (Fin M) (Fin K) ℂ) (s₁ s₂ : Fin K → ℂ) :
    Real.log (condPdf M K σSq s₁ Y) - Real.log (condPdf M K σSq s₂ Y) =
      exactLogLikelihoodScore σSq Y s₁ - exactLogLikelihoodScore σSq Y s₂ := by
  have log_one (s : Fin K → ℂ) :
      Real.log (condPdf M K σSq s Y) =
        -(Yᴴ * Y).trace.re / σSq + exactLogLikelihoodScore σSq Y s -
          ((K * M : ℕ) : ℝ) * Real.log Real.pi -
          (M : ℝ) * ((K - 1 : ℕ) : ℝ) * Real.log σSq := by
    rw [condPdf_eq_simplified hK hσ s Y,
      Real.log_div (Real.exp_pos _).ne'
        (mul_pos (pow_pos Real.pi_pos _)
          (pow_pos (mul_pos (add_pos_of_pos_of_nonneg hσ (sqNorm_nonneg s)) (pow_pos hσ _)) _)).ne',
      Real.log_exp, Real.log_mul (pow_pos Real.pi_pos _).ne'
        (pow_pos (mul_pos (add_pos_of_pos_of_nonneg hσ (sqNorm_nonneg s)) (pow_pos hσ _)) _).ne',
      Real.log_pow, Real.log_pow,
      Real.log_mul (add_pos_of_pos_of_nonneg hσ (sqNorm_nonneg s)).ne' (pow_pos hσ _).ne',
      Real.log_pow, exactLogLikelihoodScore_def, signalQuadForm_def]
    ring
  rw [log_one s₁, log_one s₂]
  ring

/-- True maximum-likelihood comparison `f(Y | s₁) ≤ f(Y | s₂)` is equivalent to comparing
`exactLogLikelihoodScore`. -/
theorem condPdf_le_iff_exactLogLikelihoodScore_le {M K : ℕ} (hK : 1 ≤ K) {σSq : ℝ} (hσ : 0 < σSq)
    (Y : Matrix (Fin M) (Fin K) ℂ) (s₁ s₂ : Fin K → ℂ) :
    condPdf M K σSq s₁ Y ≤ condPdf M K σSq s₂ Y ↔
      exactLogLikelihoodScore σSq Y s₁ ≤ exactLogLikelihoodScore σSq Y s₂ := by
  rw [← Real.log_le_log_iff (condPdf_pos hK hσ s₁ Y) (condPdf_pos hK hσ s₂ Y),
    ← sub_nonpos, ← sub_nonpos (a := exactLogLikelihoodScore σSq Y s₁),
    log_condPdf_sub_eq hK hσ Y s₁ s₂]

/-- For equal-energy constellations (`‖s₁‖² = ‖s₂‖²`), `paperMLScore` and
`exactLogLikelihoodScore` induce identical comparisons. -/
theorem paperMLScore_le_iff_exact_of_sqNorm_eq {M K : ℕ} (σSq : ℝ)
    (Y : Matrix (Fin M) (Fin K) ℂ) {s₁ s₂ : Fin K → ℂ} (hnorm : sqNorm s₁ = sqNorm s₂) :
    paperMLScore σSq Y s₁ ≤ paperMLScore σSq Y s₂ ↔
      exactLogLikelihoodScore σSq Y s₁ ≤ exactLogLikelihoodScore σSq Y s₂ := by
  simp [paperMLScore_def, exactLogLikelihoodScore_def, hnorm]

/-- Average Kullback-Leibler divergence per receive antenna between `f(Y | s_i)` and
`f(Y | s_k)` for zero-mean circularly symmetric complex Gaussian vectors (`eq:KL_def`). -/
noncomputable def gaussianKLPerAntenna {K : ℕ} (σSq : ℝ) (s_i s_k : Fin K → ℂ) : ℝ :=
  ((covMatrix σSq s_k)⁻¹ * covMatrix σSq s_i).trace.re -
    Real.log ((covMatrix σSq s_i).det.re / (covMatrix σSq s_k).det.re) - (K : ℝ)

theorem gaussianKLPerAntenna_def {K : ℕ} (σSq : ℝ) (s_i s_k : Fin K → ℂ) :
    gaussianKLPerAntenna σSq s_i s_k =
      ((covMatrix σSq s_k)⁻¹ * covMatrix σSq s_i).trace.re -
        Real.log ((covMatrix σSq s_i).det.re / (covMatrix σSq s_k).det.re) - (K : ℝ) := by
  simp only [gaussianKLPerAntenna]

private lemma trace_vecMulVec_self {K : ℕ} (s : Fin K → ℂ) :
    (Matrix.vecMulVec (star s) s).trace = (sqNorm s : ℂ) := by
  simp [Matrix.trace, Matrix.diag, Matrix.vecMulVec_apply, sqNorm, Complex.conj_mul',
    Complex.normSq_eq_norm_sq]

private lemma trace_vecMulVec_mul_vecMulVec {K : ℕ} (s_k s_i : Fin K → ℂ) :
    (Matrix.vecMulVec (star s_k) s_k * Matrix.vecMulVec (star s_i) s_i).trace =
      (Complex.normSq (hermitianInner s_k s_i) : ℂ) := by
  have htr : (Matrix.vecMulVec (star s_k) s_k * Matrix.vecMulVec (star s_i) s_i).trace =
      hermitianInner s_k s_i * star (hermitianInner s_k s_i) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.vecMulVec_apply,
      Pi.star_apply, hermitianInner, star_sum, star_mul', star_star]
    rw [Finset.sum_mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    ring
  rw [htr, Complex.star_def, Complex.mul_conj', Complex.normSq_eq_norm_sq, Complex.ofReal_pow]

/-- Closed-form KL divergence per antenna (`eq:KL_def`, lines 146–147):
`D_KL(s_i, s_k) = (‖s_k‖² ‖s_i‖² - |s_kᵀ s_i*|²) / (σ²(σ² + ‖s_k‖²))`
`+ ((σ² + ‖s_i‖²)/(σ² + ‖s_k‖²) - ln((σ² + ‖s_i‖²)/(σ² + ‖s_k‖²)) - 1)`. -/
theorem gaussianKLPerAntenna_eq_closedForm {K : ℕ} (hK : 1 ≤ K) {σSq : ℝ} (hσ : 0 < σSq)
    (s_i s_k : Fin K → ℂ) :
    gaussianKLPerAntenna σSq s_i s_k =
      (sqNorm s_k * sqNorm s_i - Complex.normSq (hermitianInner s_k s_i)) /
          (σSq * (σSq + sqNorm s_k)) +
        ((σSq + sqNorm s_i) / (σSq + sqNorm s_k) -
          Real.log ((σSq + sqNorm s_i) / (σSq + sqNorm s_k)) - 1) := by
  have hσne : σSq ≠ 0 := hσ.ne'
  have hden_k : σSq + sqNorm s_k ≠ 0 :=
    (add_pos_of_pos_of_nonneg hσ (sqNorm_nonneg s_k)).ne'
  have hdet_ratio :
      (covMatrix σSq s_i).det.re / (covMatrix σSq s_k).det.re =
        (σSq + sqNorm s_i) / (σSq + sqNorm s_k) := by
    rw [det_covMatrix hK hσ s_i, det_covMatrix hK hσ s_k, Complex.ofReal_re, Complex.ofReal_re]
    exact mul_div_mul_right _ _ (pow_pos hσ _).ne'
  have htr : ((covMatrix σSq s_k)⁻¹ * covMatrix σSq s_i).trace.re =
      (K : ℝ) + sqNorm s_i / σSq -
        Complex.normSq (hermitianInner s_k s_i) / (σSq * (σSq + sqNorm s_k)) -
        sqNorm s_k / (σSq + sqNorm s_k) := by
    rw [inv_covMatrix hσ s_k, covMatrix_def, Matrix.sub_mul, Matrix.mul_add, Matrix.mul_add,
      Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one, Matrix.mul_one, smul_smul,
      Matrix.trace_sub, Matrix.trace_add, Matrix.trace_add,
      Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul,
      Matrix.trace_smul, trace_vecMulVec_self, Matrix.trace_one, Fintype.card_fin,
      trace_vecMulVec_mul_vecMulVec, trace_vecMulVec_self]
    simp only [smul_eq_mul, Complex.sub_re, Complex.add_re]
    rw [← Complex.ofReal_inv, ← Complex.ofReal_inv, Complex.re_ofReal_mul, Complex.re_ofReal_mul,
      Complex.re_ofReal_mul, Complex.re_ofReal_mul]
    rw [← Complex.ofReal_natCast (K : ℕ)]
    simp only [← Complex.ofReal_mul, Complex.ofReal_re]
    field_simp [hσne, hden_k]
    ring
  rw [gaussianKLPerAntenna_def, hdet_ratio, htr]
  field_simp [hσne, hden_k]
  ring

/-- Non-negativity of the Gaussian KL divergence per antenna (`D_KL(s_i, s_k) ≥ 0`). -/
theorem gaussianKLPerAntenna_nonneg {K : ℕ} (hK : 1 ≤ K) {σSq : ℝ} (hσ : 0 < σSq)
    (s_i s_k : Fin K → ℂ) :
    0 ≤ gaussianKLPerAntenna σSq s_i s_k := by
  rw [gaussianKLPerAntenna_eq_closedForm hK hσ s_i s_k]
  have h1 : 0 ≤ (sqNorm s_k * sqNorm s_i - Complex.normSq (hermitianInner s_k s_i)) /
      (σSq * (σSq + sqNorm s_k)) :=
    div_nonneg (sub_nonneg.mpr (normSq_hermitianInner_le s_k s_i))
      (mul_pos hσ (add_pos_of_pos_of_nonneg hσ (sqNorm_nonneg s_k))).le
  set r := (σSq + sqNorm s_i) / (σSq + sqNorm s_k)
  have hr_pos : 0 < r := div_pos (add_pos_of_pos_of_nonneg hσ (sqNorm_nonneg s_i))
    (add_pos_of_pos_of_nonneg hσ (sqNorm_nonneg s_k))
  have hkl : 0 ≤ r * InformationTheory.klFun r⁻¹ :=
    mul_nonneg hr_pos.le (InformationTheory.klFun_nonneg (inv_nonneg.mpr hr_pos.le))
  have hkl_eq : r * InformationTheory.klFun r⁻¹ = r - Real.log r - 1 := by
    rw [InformationTheory.klFun_apply, Real.log_inv]
    field_simp [hr_pos.ne']
    ring
  linarith

end

end Papers.arxiv_2211_09395
