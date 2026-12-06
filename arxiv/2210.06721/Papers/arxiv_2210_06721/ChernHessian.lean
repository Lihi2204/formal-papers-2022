module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luis Daniel Abreu, "Local maxima of white
   noise spectrograms and Gaussian Entire Functions", arXiv:2210.06721v1,
   https://arxiv.org/abs/2210.06721, DOI: https://doi.org/10.1007/s00041-022-09979-7. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.CoronaCauchyBeltrami.WirtingerCalculus
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import PaperLib.Analysis.Calculus.SecondOrderTaylor
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Chern Connection Operators, Spectrogram Potentials, and Hessian Classification

This module formalizes the normalized planar measure `nuMeasure`, Bargmann–Fock Chern connection
operators (`chernRaise`, `chernLower`, `chernConn`), spectrogram potentials (`weightedModSq`,
`logSpectrogram`, `IsSaddlePoint`), critical-point and superharmonicity theorems, and the real vs.
complex Hessian determinant classification of local maxima and saddle points from Abreu
(arXiv:2210.06721v1). All proofs rely only on standard Lean axioms.
-/

public section
noncomputable section

open MeasureTheory Filter Topology
open scoped ComplexConjugate ENNReal

namespace Papers.arxiv_2210_06721

/-! ### 1. Normalized Planar Measure -/

/-- Normalized planar Lebesgue measure `dν(z) = π⁻¹ dz` on `ℂ`. -/
def nuMeasure : Measure ℂ := ENNReal.ofReal Real.pi⁻¹ • (volume : Measure ℂ)
/-- Unfolded definition of `nuMeasure`. -/
theorem nuMeasure_def : nuMeasure = ENNReal.ofReal Real.pi⁻¹ • (volume : Measure ℂ) := by rfl
/-- Evaluation of `nuMeasure` on a subset of `ℂ`. -/
@[simp, grind =] theorem nuMeasure_apply (s : Set ℂ) :
    nuMeasure s = ENNReal.ofReal Real.pi⁻¹ * volume s := by simp [nuMeasure_def]

/-- Real-valued measure evaluation of `nuMeasure` on a subset of `ℂ`. -/
theorem nuMeasure_real_apply (s : Set ℂ) :
    nuMeasure.real s = Real.pi⁻¹ * (volume : Measure ℂ).real s := by
  rw [Measure.real, Measure.real, nuMeasure_apply, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (inv_nonneg.mpr Real.pi_nonneg)]

/-- Lower Lebesgue integral with respect to `nuMeasure`. -/
theorem lintegral_nuMeasure (f : ℂ → ℝ≥0∞) :
    ∫⁻ z, f z ∂nuMeasure = ENNReal.ofReal Real.pi⁻¹ * ∫⁻ z, f z := by
  rw [nuMeasure_def, lintegral_smul_measure, smul_eq_mul]

/-- Bochner integral with respect to `nuMeasure`. -/
theorem integral_nuMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℂ → E) :
    ∫ z, f z ∂nuMeasure = Real.pi⁻¹ • ∫ z, f z := by
  rw [nuMeasure_def, integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr Real.pi_nonneg)]

/-- Volume of an open Euclidean disc of radius `R ≥ 0` under `nuMeasure` equals `R ^ 2`. -/
theorem nuMeasure_ball (z : ℂ) (R : ℝ) (hR : 0 ≤ R) :
    nuMeasure (Metric.ball z R) = ENNReal.ofReal (R ^ 2) := by
  rw [nuMeasure_apply, Complex.volume_ball, ← ENNReal.ofReal_pow hR, ← ENNReal.ofReal_coe_nnreal,
    NNReal.coe_real_pi, mul_comm (ENNReal.ofReal (R ^ 2)), ← mul_assoc,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr Real.pi_nonneg), inv_mul_cancel₀ Real.pi_ne_zero,
    ENNReal.ofReal_one, one_mul]

/-! ### 2. Chern Connection Operators and Spectrogram Potentials -/

/-- Holomorphic-direction Bargmann–Fock Chern operator `(∇'_z F)(z) = ∂_z F(z) - z̄ F(z)`. -/
def chernRaise (F : ℂ → ℂ) (z : ℂ) : ℂ := Complex.planarWirtingerDeriv F z - conj z * F z
/-- Unapplied definitional equality for `chernRaise`. -/
theorem chernRaise_def (F : ℂ → ℂ) :
    chernRaise F = fun z ↦ Complex.planarWirtingerDeriv F z - conj z * F z := by rfl
/-- Pointwise evaluation of `chernRaise`. -/
@[simp, grind =] theorem chernRaise_apply (F : ℂ → ℂ) (z : ℂ) :
    chernRaise F z = Complex.planarWirtingerDeriv F z - conj z * F z := by rfl

/-- Antiholomorphic-direction Bargmann–Fock Chern operator `(∇''_z F)(z) = ∂_{z̄} F(z)`. -/
def chernLower (F : ℂ → ℂ) (z : ℂ) : ℂ := Complex.planarWirtingerDerivBar F z
/-- Unapplied definitional equality for `chernLower`. -/
theorem chernLower_def (F : ℂ → ℂ) :
    chernLower F = fun z ↦ Complex.planarWirtingerDerivBar F z := by rfl
/-- Pointwise evaluation of `chernLower`. -/
@[simp, grind =] theorem chernLower_apply (F : ℂ → ℂ) (z : ℂ) :
    chernLower F z = Complex.planarWirtingerDerivBar F z := by rfl

/-- Full Bargmann–Fock Chern connection operator `(∇_z F)(z) = (∇'_z F)(z) + (∇''_z F)(z)`. -/
def chernConn (F : ℂ → ℂ) (z : ℂ) : ℂ := chernRaise F z + chernLower F z
/-- Unapplied definitional equality for `chernConn`. -/
theorem chernConn_def (F : ℂ → ℂ) : chernConn F = fun z ↦ chernRaise F z + chernLower F z := by rfl
/-- Pointwise evaluation of `chernConn`. -/
@[simp, grind =] theorem chernConn_apply (F : ℂ → ℂ) (z : ℂ) :
    chernConn F z = chernRaise F z + chernLower F z := by rfl

private lemma planarWirtingerDeriv_sub {f₁ f₂ : ℂ → ℂ} {z : ℂ}
    (h₁ : DifferentiableAt ℝ f₁ z) (h₂ : DifferentiableAt ℝ f₂ z) :
    Complex.planarWirtingerDeriv (fun w ↦ f₁ w - f₂ w) z =
      Complex.planarWirtingerDeriv f₁ z - Complex.planarWirtingerDeriv f₂ z := by
  change Complex.planarWirtingerDeriv (f₁ - f₂) z = _
  simp only [Complex.planarWirtingerDeriv_apply, TauCeti.wirtingerDeriv_sub h₁ h₂, sub_apply]
private lemma planarWirtingerDerivBar_sub {f₁ f₂ : ℂ → ℂ} {z : ℂ}
    (h₁ : DifferentiableAt ℝ f₁ z) (h₂ : DifferentiableAt ℝ f₂ z) :
    Complex.planarWirtingerDerivBar (fun w ↦ f₁ w - f₂ w) z =
      Complex.planarWirtingerDerivBar f₁ z - Complex.planarWirtingerDerivBar f₂ z := by
  change Complex.planarWirtingerDerivBar (f₁ - f₂) z = _
  simp only [Complex.planarWirtingerDerivBar_apply, TauCeti.conjWirtingerDeriv_sub h₁ h₂, sub_apply]
private lemma planarWirtingerDeriv_mul {f₁ f₂ : ℂ → ℂ} {z : ℂ}
    (h₁ : DifferentiableAt ℝ f₁ z) (h₂ : DifferentiableAt ℝ f₂ z) :
    Complex.planarWirtingerDeriv (fun w ↦ f₁ w * f₂ w) z =
      f₁ z * Complex.planarWirtingerDeriv f₂ z + Complex.planarWirtingerDeriv f₁ z * f₂ z := by
  simpa [Complex.planarWirtingerDeriv_apply, smul_eq_mul] using
    TauCeti.wirtingerDeriv_smul_apply h₁ h₂ (1 : ℂ)
private lemma planarWirtingerDerivBar_mul {f₁ f₂ : ℂ → ℂ} {z : ℂ}
    (h₁ : DifferentiableAt ℝ f₁ z) (h₂ : DifferentiableAt ℝ f₂ z) :
    Complex.planarWirtingerDerivBar (fun w ↦ f₁ w * f₂ w) z =
      f₁ z * Complex.planarWirtingerDerivBar f₂ z +
        Complex.planarWirtingerDerivBar f₁ z * f₂ z := by
  simpa [Complex.planarWirtingerDerivBar_apply, smul_eq_mul] using
    TauCeti.conjWirtingerDeriv_smul_apply h₁ h₂ (1 : ℂ)

/-- Vanishing of `chernLower` at a point of complex differentiability. -/
theorem chernLower_of_differentiableAt {F : ℂ → ℂ} {z : ℂ} (hF : DifferentiableAt ℂ F z) :
    chernLower F z = 0 := by
  rw [chernLower_apply, Complex.planarWirtingerDerivBar_of_differentiableAt hF]

/-- Simplification of `chernRaise` at a point of complex differentiability. -/
theorem chernRaise_of_differentiableAt {F : ℂ → ℂ} {z : ℂ} (hF : DifferentiableAt ℂ F z) :
    chernRaise F z = deriv F z - conj z * F z := by
  rw [chernRaise_apply, Complex.planarWirtingerDeriv_of_differentiableAt hF]

/-- Simplification of `chernConn` to `chernRaise` at a point of complex differentiability. -/
theorem chernConn_of_differentiableAt {F : ℂ → ℂ} {z : ℂ} (hF : DifferentiableAt ℂ F z) :
    chernConn F z = chernRaise F z := by
  rw [chernConn_apply, chernLower_of_differentiableAt hF, add_zero]

/-- Smoothness over `ℝ` of `chernRaise F` for an entire function `F`. -/
theorem contDiff_chernRaise {F : ℂ → ℂ} (hF : Differentiable ℂ F) :
    ContDiff ℝ (⊤ : ℕ∞) (chernRaise F) := by
  rw [show chernRaise F = fun z ↦ deriv F z - conj z * F z from
    funext fun z ↦ chernRaise_of_differentiableAt (hF z)]
  have hFs : ContDiff ℂ (⊤ : ℕ∞) F := hF.contDiff
  have hdFs : ContDiff ℂ (⊤ : ℕ∞) (deriv F) := hF.deriv.contDiff
  exact hdFs.restrict_scalars ℝ |>.sub (Complex.conjCLE.contDiff.mul (hFs.restrict_scalars ℝ))

/-- Commutation identity `∇''_z (∇'_z F)(z) = -F(z)` for an entire function `F`. -/
theorem chernLower_chernRaise_of_differentiable {F : ℂ → ℂ} (hF : Differentiable ℂ F) (z : ℂ) :
    chernLower (chernRaise F) z = -F z := by
  have hc : DifferentiableAt ℝ conj z := Complex.conjCLE.differentiableAt
  have hFz : DifferentiableAt ℝ F z := (hF z).restrictScalars ℝ
  rw [chernLower_apply, show chernRaise F = fun w ↦ deriv F w - conj w * F w from
      funext fun w ↦ chernRaise_of_differentiableAt (hF w),
    planarWirtingerDerivBar_sub ((hF.deriv z).restrictScalars ℝ) (hc.fun_mul hFz),
    Complex.planarWirtingerDerivBar_of_differentiableAt (hF.deriv z),
    planarWirtingerDerivBar_mul hc hFz, Complex.planarWirtingerDerivBar_of_differentiableAt (hF z),
    Complex.planarWirtingerDerivBar_conj]
  ring

/-- Iterated raising identity `(∇'_z ∇'_z F)(z) = F''(z) - 2 z̄ F'(z) + z̄² F(z)` for entire `F`. -/
theorem chernRaise_chernRaise_of_differentiable {F : ℂ → ℂ} (hF : Differentiable ℂ F) (z : ℂ) :
    chernRaise (chernRaise F) z =
      deriv (deriv F) z - 2 * conj z * deriv F z + conj z ^ 2 * F z := by
  have hc : DifferentiableAt ℝ conj z := Complex.conjCLE.differentiableAt
  have hFz : DifferentiableAt ℝ F z := (hF z).restrictScalars ℝ
  rw [chernRaise_apply, show chernRaise F = fun w ↦ deriv F w - conj w * F w from
      funext fun w ↦ chernRaise_of_differentiableAt (hF w),
    planarWirtingerDeriv_sub ((hF.deriv z).restrictScalars ℝ) (hc.fun_mul hFz),
    Complex.planarWirtingerDeriv_of_differentiableAt (hF.deriv z),
    planarWirtingerDeriv_mul hc hFz, Complex.planarWirtingerDeriv_of_differentiableAt (hF z),
    Complex.planarWirtingerDeriv_conj]
  ring

/-- Action of `chernRaise` on a complex monomial `w ↦ w ^ k`. -/
theorem chernRaise_pow (k : ℕ) (z : ℂ) :
    chernRaise (fun w ↦ w ^ k) z = (k : ℂ) * z ^ (k - 1) - conj z * z ^ k := by
  rw [chernRaise_apply, Complex.planarWirtingerDeriv_pow]

/-- Weighted modulus-squared spectrogram potential `H(z) = ‖F z‖ ^ 2 * exp (-‖z‖ ^ 2)`. -/
def weightedModSq (F : ℂ → ℂ) (z : ℂ) : ℝ := ‖F z‖ ^ 2 * Real.exp (-‖z‖ ^ 2)
/-- Unapplied definitional equality for `weightedModSq`. -/
theorem weightedModSq_def (F : ℂ → ℂ) :
    weightedModSq F = fun z ↦ ‖F z‖ ^ 2 * Real.exp (-‖z‖ ^ 2) := by rfl
/-- Pointwise evaluation of `weightedModSq`. -/
@[simp, grind =] theorem weightedModSq_apply (F : ℂ → ℂ) (z : ℂ) :
    weightedModSq F z = ‖F z‖ ^ 2 * Real.exp (-‖z‖ ^ 2) := by rfl

private lemma weightedModSq_nonneg (F : ℂ → ℂ) (z : ℂ) : 0 ≤ weightedModSq F z :=
  mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
private lemma weightedModSq_eq_zero_iff {F : ℂ → ℂ} {z : ℂ} : weightedModSq F z = 0 ↔ F z = 0 := by
  simp [weightedModSq_apply, Real.exp_ne_zero]
private lemma weightedModSq_pos_iff {F : ℂ → ℂ} {z : ℂ} : 0 < weightedModSq F z ↔ F z ≠ 0 := by
  simp [weightedModSq_apply, Real.exp_pos, sq_pos_iff]

/-- Log-spectrogram potential `U(z) = log ‖F z‖ - ‖z‖ ^ 2 / 2`. -/
def logSpectrogram (F : ℂ → ℂ) (z : ℂ) : ℝ := Real.log ‖F z‖ - ‖z‖ ^ 2 / 2
/-- Unapplied definitional equality for `logSpectrogram`. -/
theorem logSpectrogram_def (F : ℂ → ℂ) :
    logSpectrogram F = fun z ↦ Real.log ‖F z‖ - ‖z‖ ^ 2 / 2 := by rfl
/-- Pointwise evaluation of `logSpectrogram`. -/
@[simp, grind =] theorem logSpectrogram_apply (F : ℂ → ℂ) (z : ℂ) :
    logSpectrogram F z = Real.log ‖F z‖ - ‖z‖ ^ 2 / 2 := by rfl

/-- Exponential bridge `H(z) = exp (2 * U(z))` away from zeros of `F`. -/
theorem weightedModSq_eq_exp_two_mul_logSpectrogram {F : ℂ → ℂ} {z : ℂ} (hz : F z ≠ 0) :
    weightedModSq F z = Real.exp (2 * logSpectrogram F z) := by
  rw [weightedModSq_apply, logSpectrogram_apply, show 2 * (Real.log ‖F z‖ - ‖z‖ ^ 2 / 2) =
    (2 : ℕ) * Real.log ‖F z‖ + (-‖z‖ ^ 2) by push_cast; ring,
    Real.exp_add, Real.exp_nat_mul, Real.exp_log (norm_pos_iff.mpr hz)]
private lemma two_mul_logSpectrogram_eq_log_weightedModSq {F : ℂ → ℂ} {z : ℂ} (hz : F z ≠ 0) :
    2 * logSpectrogram F z = Real.log (weightedModSq F z) := by
  rw [weightedModSq_eq_exp_two_mul_logSpectrogram hz, Real.log_exp]

/-- Saddle point of a planar real-valued function: critical and neither local max nor local min. -/
def IsSaddlePoint (H : ℂ → ℝ) (z : ℂ) : Prop :=
  fderiv ℝ H z = 0 ∧ ¬ IsLocalMax H z ∧ ¬ IsLocalMin H z
/-- Unapplied definitional equality for `IsSaddlePoint`. -/
theorem isSaddlePoint_def (H : ℂ → ℝ) :
    IsSaddlePoint H = fun z ↦ fderiv ℝ H z = 0 ∧ ¬ IsLocalMax H z ∧ ¬ IsLocalMin H z := by rfl
/-- Characterization of `IsSaddlePoint`. -/
@[simp, grind =] theorem isSaddlePoint_iff {H : ℂ → ℝ} {z : ℂ} :
    IsSaddlePoint H z ↔ fderiv ℝ H z = 0 ∧ ¬ IsLocalMax H z ∧ ¬ IsLocalMin H z := by rfl

/-! ### 3. Critical Points and Superharmonicity of the Spectrogram Potentials -/

private def reMulCLM : ℂ →L[ℝ] (ℂ →L[ℝ] ℝ) :=
  (Complex.reCLM.compL ℝ ℂ ℂ ℝ).comp (ContinuousLinearMap.mul ℝ ℂ)
@[simp] private lemma reMulCLM_apply (c v : ℂ) : reMulCLM c v = (c * v).re := rfl
private lemma reMulCLM_eq_zero_iff {c : ℂ} : reMulCLM c = 0 ↔ c = 0 :=
  ⟨fun h ↦ by simpa only [reMulCLM_apply, zero_apply, Complex.mul_conj, Complex.ofReal_re,
    Complex.normSq_eq_zero] using DFunLike.congr_fun h (conj c), fun h ↦ by subst h; ext; simp⟩
private lemma re_mul_sub_conj_mul (c d : ℂ) :
    ((c * d - (Complex.conjCLE : ℂ →L[ℝ] ℂ) d) * d).re = (c * d ^ 2).re - ‖d‖ ^ 2 := by
  change ((c * d - conj d) * d).re = (c * d ^ 2).re - ‖d‖ ^ 2
  rw [show (c * d - conj d) * d = c * d ^ 2 - ((‖d‖ ^ 2 : ℝ) : ℂ) by
    rw [sub_mul, mul_assoc, ← sq d, Complex.conj_mul', Complex.ofReal_pow],
    Complex.sub_re, Complex.ofReal_re]
private lemma hasFDerivAt_real_of_hasDerivAt_complex {f : ℂ → ℂ} {f' z : ℂ}
    (hf : HasDerivAt f f' z) : HasFDerivAt f (ContinuousLinearMap.mul ℝ ℂ f') z :=
  (hf.hasFDerivAt.restrictScalars ℝ).congr_fderiv (by ext v; simp [mul_comm])
private lemma hasFDerivAt_norm_sq_of_differentiableAt {F : ℂ → ℂ} {z : ℂ}
    (hF : DifferentiableAt ℂ F z) :
    HasFDerivAt (fun w : ℂ ↦ ‖F w‖ ^ 2) ((2 : ℝ) • reMulCLM (conj (F z) * deriv F z)) z :=
  (hasFDerivAt_real_of_hasDerivAt_complex hF.hasDerivAt).norm_sq.congr_fderiv (by ext v; simp; ring)
private lemma contDiff_weightedModSq {F : ℂ → ℂ} (hF : Differentiable ℂ F) :
    ContDiff ℝ (⊤ : ℕ∞) (weightedModSq F) := by
  rw [weightedModSq_def]
  have hFs : ContDiff ℝ (⊤ : ℕ∞) F := (hF.contDiff (n := (⊤ : ℕ∞))).restrict_scalars ℝ
  exact (hFs.norm_sq ℝ).mul (Real.contDiff_exp.comp (contDiff_id.norm_sq ℝ).neg)
private lemma hasFDerivAt_weightedModSq_of_differentiableAt {F : ℂ → ℂ} {z : ℂ}
    (hF : DifferentiableAt ℂ F z) :
    HasFDerivAt (weightedModSq F)
      ((2 * Real.exp (-‖z‖ ^ 2)) • reMulCLM (conj (F z) * chernRaise F z)) z := by
  rw [weightedModSq_def]
  have hid : HasFDerivAt (fun w : ℂ ↦ ‖w‖ ^ 2) ((2 : ℝ) • reMulCLM (conj z)) z :=
    (hasFDerivAt_id z).norm_sq.congr_fderiv (by ext v; simp; ring)
  refine ((hasFDerivAt_norm_sq_of_differentiableAt hF).mul hid.fun_neg.exp).congr_fderiv ?_
  ext v
  have hFz : ‖F z‖ ^ 2 = (F z).re ^ 2 + (F z).im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  simp only [add_apply, smul_apply, neg_apply, reMulCLM_apply, smul_eq_mul,
    chernRaise_of_differentiableAt hF, hFz, Complex.mul_re, Complex.mul_im, Complex.sub_re,
    Complex.sub_im, Complex.conj_re, Complex.conj_im]
  ring

/-- Pointwise evaluation of the real Fréchet derivative of `weightedModSq F` for entire `F`. -/
theorem fderiv_weightedModSq_apply {F : ℂ → ℂ} (hF : Differentiable ℂ F) (z v : ℂ) :
    fderiv ℝ (weightedModSq F) z v =
      2 * Real.exp (-‖z‖ ^ 2) * (conj (F z) * chernRaise F z * v).re := by
  rw [(hasFDerivAt_weightedModSq_of_differentiableAt (hF z)).fderiv]; simp

/-- Nonzero critical points of `weightedModSq F` coincide with solutions of `chernRaise F z = 0`. -/
theorem fderiv_weightedModSq_eq_zero_iff {F : ℂ → ℂ} {z : ℂ}
    (hF : Differentiable ℂ F) (hz : F z ≠ 0) :
    fderiv ℝ (weightedModSq F) z = 0 ↔ chernRaise F z = 0 := by
  rw [(hasFDerivAt_weightedModSq_of_differentiableAt (hF z)).fderiv,
    smul_eq_zero_iff_right (mul_ne_zero two_ne_zero (Real.exp_ne_zero _)),
    reMulCLM_eq_zero_iff, mul_eq_zero, map_eq_zero]
  exact or_iff_right hz

private lemma hasFDerivAt_logSpectrogram_aux {F : ℂ → ℂ} {z : ℂ}
    (hF : Differentiable ℂ F) (hz : F z ≠ 0) :
    HasFDerivAt (logSpectrogram F) (reMulCLM (chernRaise F z / F z)) z := by
  have hev : logSpectrogram F =ᶠ[𝓝 z] fun w ↦ (1 / 2 : ℝ) * Real.log (weightedModSq F w) :=
    (hF.continuous.continuousAt.eventually_ne hz).mono fun w hw ↦ by
      linarith [two_mul_logSpectrogram_eq_log_weightedModSq hw]
  refine ((((hasFDerivAt_weightedModSq_of_differentiableAt (hF z)).log
    (weightedModSq_pos_iff.mpr hz).ne').const_mul (1 / 2 : ℝ)).congr_of_eventuallyEq
    hev).congr_fderiv ?_
  ext v
  simp only [smul_apply, reMulCLM_apply, smul_eq_mul, weightedModSq_apply]
  have hexp : Real.exp (-‖z‖ ^ 2) ≠ 0 := Real.exp_ne_zero _
  have hnorm : ‖F z‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hz)
  have hdiv : chernRaise F z / F z * v =
      (((‖F z‖ ^ 2)⁻¹ : ℝ) : ℂ) * (conj (F z) * chernRaise F z * v) :=
    mul_left_cancel₀ hz <| by
      rw [← mul_assoc, mul_div_cancel₀ _ hz, show F z * ((((‖F z‖ ^ 2)⁻¹ : ℝ) : ℂ) *
        (conj (F z) * chernRaise F z * v)) = (((‖F z‖ ^ 2)⁻¹ : ℝ) : ℂ) * (F z * conj (F z)) *
        (chernRaise F z * v) by ring, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        ← Complex.ofReal_mul, inv_mul_cancel₀ hnorm, Complex.ofReal_one, one_mul]
  rw [hdiv, Complex.re_ofReal_mul]; field_simp [hexp, hnorm]

/-- Pointwise evaluation of the real Fréchet derivative of `logSpectrogram F` when `F z ≠ 0`. -/
theorem fderiv_logSpectrogram_apply {F : ℂ → ℂ} {z : ℂ}
    (hF : Differentiable ℂ F) (hz : F z ≠ 0) (v : ℂ) :
    fderiv ℝ (logSpectrogram F) z v = (chernRaise F z / F z * v).re := by
  rw [(hasFDerivAt_logSpectrogram_aux hF hz).fderiv]; rfl

/-- Nonzero critical points of `logSpectrogram F` coincide with `chernRaise F z = 0`. -/
theorem fderiv_logSpectrogram_eq_zero_iff {F : ℂ → ℂ} {z : ℂ}
    (hF : Differentiable ℂ F) (hz : F z ≠ 0) :
    fderiv ℝ (logSpectrogram F) z = 0 ↔ chernRaise F z = 0 := by
  rw [(hasFDerivAt_logSpectrogram_aux hF hz).fderiv, reMulCLM_eq_zero_iff, div_eq_zero_iff]
  exact or_iff_left hz

/-- Away from zeros of `F`, `weightedModSq F` and `logSpectrogram F` have the same critical set. -/
theorem fderiv_weightedModSq_eq_zero_iff_logSpectrogram {F : ℂ → ℂ} {z : ℂ}
    (hF : Differentiable ℂ F) (hz : F z ≠ 0) :
    fderiv ℝ (weightedModSq F) z = 0 ↔ fderiv ℝ (logSpectrogram F) z = 0 := by
  rw [fderiv_weightedModSq_eq_zero_iff hF hz, fderiv_logSpectrogram_eq_zero_iff hF hz]

private lemma hasFDerivAt_fderiv_logSpectrogram {F : ℂ → ℂ} {z : ℂ}
    (hF : Differentiable ℂ F) (hz : F z ≠ 0) :
    HasFDerivAt (fderiv ℝ (logSpectrogram F))
      (reMulCLM.comp
        ((ContinuousLinearMap.mul ℝ ℂ ((deriv (deriv F) z * F z - deriv F z ^ 2) / F z ^ 2)) -
          (Complex.conjCLE : ℂ →L[ℝ] ℂ))) z := by
  have hev : fderiv ℝ (logSpectrogram F) =ᶠ[𝓝 z] fun w ↦ reMulCLM ((deriv F / F) w - conj w) :=
    (hF.continuous.continuousAt.eventually_ne hz).mono fun w hw ↦ by
      rw [(hasFDerivAt_logSpectrogram_aux hF hw).fderiv]; congr 1
      rw [Pi.div_apply, chernRaise_of_differentiableAt (hF w), sub_div, mul_div_cancel_right₀ _ hw]
  have hquot_c := (hF.deriv z).hasDerivAt.div (hF z).hasDerivAt hz
  rw [← sq (deriv F z)] at hquot_c
  have hsub := (hasFDerivAt_real_of_hasDerivAt_complex hquot_c).sub Complex.conjCLE.hasFDerivAt
  exact (reMulCLM.hasFDerivAt.comp z hsub).congr_of_eventuallyEq hev
private lemma tendsto_line_zero (z d : ℂ) : Tendsto (fun s : ℝ ↦ z + s • d) (𝓝 0) (𝓝 z) := by
  have hcont : ContinuousAt (fun s : ℝ ↦ z + s • d) 0 :=
    (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
  simpa using hcont.tendsto
private lemma deriv_deriv_line_eq {φ : ℂ → ℝ} {L : ℂ →L[ℝ] (ℂ →L[ℝ] ℝ)} {z : ℂ}
    (hφ₁ : ∀ᶠ w in 𝓝 z, DifferentiableAt ℝ φ w) (hφ₂ : HasFDerivAt (fderiv ℝ φ) L z) (d : ℂ) :
    deriv (deriv (fun s : ℝ ↦ φ (z + s • d))) 0 = L d d := by
  rw [← ContDiff.fderiv_two_eq_deriv_deriv_comp_line ((tendsto_line_zero z d).eventually hφ₁)
    (by simpa using hφ₂.differentiableAt), zero_smul, add_zero, hφ₂.fderiv]
private lemma line_diff_conditions {φ : ℂ → ℝ} {L : ℂ →L[ℝ] (ℂ →L[ℝ] ℝ)} {z : ℂ}
    (hφ₁ : ∀ᶠ w in 𝓝 z, DifferentiableAt ℝ φ w) (hφ₂ : HasFDerivAt (fderiv ℝ φ) L z) (d : ℂ) :
    (∀ᶠ s : ℝ in 𝓝 (0 : ℝ), DifferentiableAt ℝ (fun u : ℝ ↦ φ (z + u • d)) s) ∧
      DifferentiableAt ℝ (deriv (fun u : ℝ ↦ φ (z + u • d))) 0 := by
  have hnbhd := (tendsto_line_zero z d).eventually hφ₁
  have hinner : ∀ s : ℝ, HasDerivAt (fun u : ℝ ↦ z + u • d) d s := fun s ↦ by
    simpa using ((hasDerivAt_id s).smul_const d).const_add z
  refine ⟨hnbhd.mono fun s hs ↦ (hs.hasFDerivAt.comp_hasDerivAt s (hinner s)).differentiableAt, ?_⟩
  exact ((ContDiff.hasDerivAt_fderiv_comp_line (x₀ := z) (d := d) (t := 0)
    (by simpa using hφ₂.differentiableAt)).differentiableAt).congr_of_eventuallyEq
    (hnbhd.mono fun s hs ↦ (hs.hasFDerivAt.comp_hasDerivAt s (hinner s)).deriv)
private lemma nonneg_of_isLocalMin_of_hasFDerivAt_fderiv {φ : ℂ → ℝ} {L : ℂ →L[ℝ] (ℂ →L[ℝ] ℝ)}
    {z : ℂ} (hφ₁ : ∀ᶠ w in 𝓝 z, DifferentiableAt ℝ φ w) (hφ₂ : HasFDerivAt (fderiv ℝ φ) L z)
    (hmin : IsLocalMin φ z) (d : ℂ) : 0 ≤ L d d := by
  obtain ⟨hf₁, hf₂⟩ := line_diff_conditions hφ₁ hφ₂ d
  rw [← deriv_deriv_line_eq hφ₁ hφ₂ d]
  refine ContDiff.second_deriv_nonneg_of_isLocalMin hf₁ hf₂ ?_
  rw [IsLocalMin, IsMinFilter] at hmin ⊢
  filter_upwards [(tendsto_line_zero z d).eventually hmin] with s hs; simpa using hs
private lemma nonpos_of_isLocalMax_of_hasFDerivAt_fderiv {φ : ℂ → ℝ} {L : ℂ →L[ℝ] (ℂ →L[ℝ] ℝ)}
    {z : ℂ} (hφ₁ : ∀ᶠ w in 𝓝 z, DifferentiableAt ℝ φ w) (hφ₂ : HasFDerivAt (fderiv ℝ φ) L z)
    (hmax : IsLocalMax φ z) (d : ℂ) : L d d ≤ 0 := by
  obtain ⟨hf₁, hf₂⟩ := line_diff_conditions hφ₁ hφ₂ d
  rw [← deriv_deriv_line_eq hφ₁ hφ₂ d]
  refine ContDiff.second_deriv_nonpos_of_isLocalMax hf₁ hf₂ ?_
  rw [IsLocalMax, IsMaxFilter] at hmax ⊢
  filter_upwards [(tendsto_line_zero z d).eventually hmax] with s hs; simpa using hs

/-- Superharmonicity identity `ΔU(z) = -2` for `logSpectrogram F` away from zeros of entire `F`. -/
theorem laplacian_logSpectrogram {F : ℂ → ℂ} {z : ℂ}
    (hF : Differentiable ℂ F) (hz : F z ≠ 0) :
    deriv (fun t : ℝ ↦ deriv (fun s : ℝ ↦ logSpectrogram F (z + s)) t) 0 +
      deriv (fun t : ℝ ↦ deriv (fun s : ℝ ↦ logSpectrogram F (z + s * Complex.I)) t) 0 = -2 := by
  have hφ₁ : ∀ᶠ w in 𝓝 z, DifferentiableAt ℝ (logSpectrogram F) w :=
    (hF.continuous.continuousAt.eventually_ne hz).mono fun w hw ↦
      (hasFDerivAt_logSpectrogram_aux hF hw).differentiableAt
  have hφ₂ := hasFDerivAt_fderiv_logSpectrogram hF hz
  have hx := deriv_deriv_line_eq hφ₁ hφ₂ 1
  have hy := deriv_deriv_line_eq hφ₁ hφ₂ Complex.I
  rw [show (fun s : ℝ ↦ logSpectrogram F (z + s • (1 : ℂ))) =
      fun s : ℝ ↦ logSpectrogram F (z + s) by funext s; simp [Complex.real_smul]] at hx
  rw [show (fun s : ℝ ↦ logSpectrogram F (z + s • Complex.I)) =
      fun s : ℝ ↦ logSpectrogram F (z + s * Complex.I) by funext s; simp [Complex.real_smul]] at hy
  change deriv (deriv (fun s : ℝ ↦ logSpectrogram F (z + s))) 0 +
    deriv (deriv (fun s : ℝ ↦ logSpectrogram F (z + s * Complex.I))) 0 = -2
  rw [hx, hy]
  simp only [ContinuousLinearMap.comp_apply, sub_apply, ContinuousLinearMap.mul_apply',
    reMulCLM_apply, re_mul_sub_conj_mul]
  simp only [one_pow, mul_one, norm_one, Complex.I_sq, mul_neg, Complex.neg_re, Complex.norm_I]
  ring

/-- Away from zeros of an entire function `F`, `logSpectrogram F` has no local minima. -/
theorem not_isLocalMin_logSpectrogram_of_ne_zero {F : ℂ → ℂ} {z : ℂ}
    (hF : Differentiable ℂ F) (hz : F z ≠ 0) : ¬ IsLocalMin (logSpectrogram F) z := by
  intro hmin
  have hφ₁ : ∀ᶠ w in 𝓝 z, DifferentiableAt ℝ (logSpectrogram F) w :=
    (hF.continuous.continuousAt.eventually_ne hz).mono fun w hw ↦
      (hasFDerivAt_logSpectrogram_aux hF hw).differentiableAt
  have hφ₂ := hasFDerivAt_fderiv_logSpectrogram hF hz
  have hx := nonneg_of_isLocalMin_of_hasFDerivAt_fderiv hφ₁ hφ₂ hmin 1
  have hy := nonneg_of_isLocalMin_of_hasFDerivAt_fderiv hφ₁ hφ₂ hmin Complex.I
  simp only [ContinuousLinearMap.comp_apply, sub_apply, ContinuousLinearMap.mul_apply',
    reMulCLM_apply, re_mul_sub_conj_mul] at hx hy
  simp only [one_pow, mul_one, norm_one, Complex.I_sq, mul_neg, Complex.neg_re,
    Complex.norm_I] at hx hy
  linarith

/-- Every local minimum of `weightedModSq F` for entire `F` is a zero of `F`. -/
theorem eq_zero_of_isLocalMin_weightedModSq {F : ℂ → ℂ} {z : ℂ}
    (hF : Differentiable ℂ F) (hmin : IsLocalMin (weightedModSq F) z) : F z = 0 := by
  by_contra hz
  apply not_isLocalMin_logSpectrogram_of_ne_zero hF hz
  rw [IsLocalMin, IsMinFilter] at hmin ⊢
  filter_upwards [hmin, hF.continuous.continuousAt.eventually_ne hz] with w hw hFw
  linarith [two_mul_logSpectrogram_eq_log_weightedModSq hz,
    two_mul_logSpectrogram_eq_log_weightedModSq hFw,
    Real.log_le_log (weightedModSq_pos_iff.mpr hz) hw]

/-- Any nonzero local extremum of `weightedModSq F` for entire `F` is a local maximum. -/
theorem isLocalMax_of_isLocalExtr_weightedModSq_of_ne_zero {F : ℂ → ℂ} {z : ℂ}
    (hF : Differentiable ℂ F) (hz : F z ≠ 0) (hextr : IsLocalExtr (weightedModSq F) z) :
    IsLocalMax (weightedModSq F) z :=
  hextr.resolve_left fun hmin ↦ hz (eq_zero_of_isLocalMin_weightedModSq hF hmin)

/-- Any nonzero local extremum of `logSpectrogram F` for entire `F` is a local maximum. -/
theorem isLocalMax_of_isLocalExtr_logSpectrogram_of_ne_zero {F : ℂ → ℂ} {z : ℂ}
    (hF : Differentiable ℂ F) (hz : F z ≠ 0) (hextr : IsLocalExtr (logSpectrogram F) z) :
    IsLocalMax (logSpectrogram F) z :=
  hextr.resolve_left (not_isLocalMin_logSpectrogram_of_ne_zero hF hz)

/-- Exact characterization of local minima of `weightedModSq F` as the zero set of `F`. -/
theorem isLocalMin_weightedModSq_iff_eq_zero {F : ℂ → ℂ} (hF : Differentiable ℂ F) (z : ℂ) :
    IsLocalMin (weightedModSq F) z ↔ F z = 0 :=
  ⟨eq_zero_of_isLocalMin_weightedModSq hF, fun hz ↦ Filter.Eventually.of_forall fun w ↦ by
    rw [weightedModSq_eq_zero_iff.mpr hz]; exact weightedModSq_nonneg F w⟩

/-- Under simple zeros of `F`, no local minimum of `weightedModSq F` solves `chernRaise F z = 0`. -/
theorem chernRaise_ne_zero_of_isLocalMin_weightedModSq {F : ℂ → ℂ} {z : ℂ}
    (hF : Differentiable ℂ F) (hsimp : ∀ w : ℂ, F w = 0 → deriv F w ≠ 0)
    (hmin : IsLocalMin (weightedModSq F) z) : chernRaise F z ≠ 0 := by
  have hz : F z = 0 := eq_zero_of_isLocalMin_weightedModSq hF hmin
  rw [chernRaise_of_differentiableAt (hF z), hz, mul_zero, sub_zero]
  exact hsimp z hz

/-- Under simple zeros of `F`, non-minimal critical points of `weightedModSq F` coincide with
`chernRaise F z = 0`. -/
theorem fderiv_weightedModSq_eq_zero_and_not_isLocalMin_iff {F : ℂ → ℂ}
    (hF : Differentiable ℂ F) (hsimp : ∀ w : ℂ, F w = 0 → deriv F w ≠ 0) (z : ℂ) :
    (fderiv ℝ (weightedModSq F) z = 0 ∧ ¬ IsLocalMin (weightedModSq F) z) ↔
      chernRaise F z = 0 := by
  rw [isLocalMin_weightedModSq_iff_eq_zero hF]
  refine ⟨fun ⟨hcrit, hz⟩ ↦ (fderiv_weightedModSq_eq_zero_iff hF hz).mp hcrit, fun hc ↦ ?_⟩
  have hz : F z ≠ 0 := fun hz0 ↦ hsimp z hz0
    (by rwa [chernRaise_of_differentiableAt (hF z), hz0, mul_zero, sub_zero] at hc)
  exact ⟨(fderiv_weightedModSq_eq_zero_iff hF hz).mpr hc, hz⟩

/-! ### 4. Hessian Determinant Bridge and Second-Derivative Classification -/

/-- Chern Hessian determinant `det D(F)(z) = ‖∇''_z ∇'_z F(z)‖ ^ 2 - ‖∇'_z ∇'_z F(z)‖ ^ 2`. -/
def chernHessianDet (F : ℂ → ℂ) (z : ℂ) : ℝ :=
  ‖chernLower (chernRaise F) z‖ ^ 2 - ‖chernRaise (chernRaise F) z‖ ^ 2
/-- Unapplied definitional equality for `chernHessianDet`. -/
theorem chernHessianDet_def (F : ℂ → ℂ) : chernHessianDet F =
    fun z ↦ ‖chernLower (chernRaise F) z‖ ^ 2 - ‖chernRaise (chernRaise F) z‖ ^ 2 := by rfl
/-- Pointwise evaluation of `chernHessianDet`. -/
@[simp, grind =] theorem chernHessianDet_apply (F : ℂ → ℂ) (z : ℂ) : chernHessianDet F z =
    ‖chernLower (chernRaise F) z‖ ^ 2 - ‖chernRaise (chernRaise F) z‖ ^ 2 := by rfl

/-- Simplification `det D(F)(z) = ‖F z‖ ^ 2 - ‖∇'_z ∇'_z F(z)‖ ^ 2` for entire `F`. -/
theorem chernHessianDet_of_differentiable {F : ℂ → ℂ} (hF : Differentiable ℂ F) (z : ℂ) :
    chernHessianDet F z = ‖F z‖ ^ 2 - ‖chernRaise (chernRaise F) z‖ ^ 2 := by
  rw [chernHessianDet_apply, chernLower_chernRaise_of_differentiable hF z, norm_neg]
private lemma ne_zero_of_chernHessianDet_pos {F : ℂ → ℂ} {z : ℂ}
    (hF : Differentiable ℂ F) (hpos : 0 < chernHessianDet F z) : F z ≠ 0 := fun hz0 ↦ by
  rw [chernHessianDet_of_differentiable hF z, hz0, norm_zero, zero_pow two_ne_zero,
    zero_sub] at hpos
  linarith [sq_nonneg ‖chernRaise (chernRaise F) z‖]

/-- At a Chern critical point `chernRaise F z = 0`, `complexJacobian (chernRaise F) z` equals
`-chernHessianDet F z`. -/
theorem complexJacobian_chernRaise_at_crit {F : ℂ → ℂ} {z : ℂ} (hc : chernRaise F z = 0) :
    Complex.complexJacobian (chernRaise F) z = -chernHessianDet F z := by
  rw [Complex.complexJacobian_apply, chernHessianDet_apply, chernLower_apply,
    show Complex.planarWirtingerDeriv (chernRaise F) z = chernRaise (chernRaise F) z by
      rw [chernRaise_apply, hc, mul_zero, sub_zero]]
  ring

/-- Equality of absolute values between `complexJacobian (chernRaise F) z` and `chernHessianDet F z`
at a Chern critical point. -/
theorem abs_complexJacobian_chernRaise_at_crit {F : ℂ → ℂ} {z : ℂ} (hc : chernRaise F z = 0) :
    |Complex.complexJacobian (chernRaise F) z| = |chernHessianDet F z| := by
  rw [complexJacobian_chernRaise_at_crit hc, abs_neg]

/-- Explicit complex Jacobian formula `‖∇'_z ∇'_z F(z)‖ ^ 2 - ‖F z‖ ^ 2` for entire `F` at a
Chern critical point. -/
theorem complexJacobian_chernRaise_of_differentiable_at_crit {F : ℂ → ℂ} {z : ℂ}
    (hF : Differentiable ℂ F) (hc : chernRaise F z = 0) :
    Complex.complexJacobian (chernRaise F) z = ‖chernRaise (chernRaise F) z‖ ^ 2 - ‖F z‖ ^ 2 := by
  rw [complexJacobian_chernRaise_at_crit hc, chernHessianDet_of_differentiable hF z]; ring

/-- Real `2 × 2` Hessian matrix of `2 * logSpectrogram F` at `z` in the basis `(1, i)` of `ℂ`. -/
def realHessianTwoLogSpec (F : ℂ → ℂ) (z : ℂ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦
    fderiv ℝ (fderiv ℝ (fun w ↦ 2 * logSpectrogram F w)) z (![1, Complex.I] i) (![1, Complex.I] j)
/-- Unapplied definitional equality for `realHessianTwoLogSpec`. -/
theorem realHessianTwoLogSpec_def (F : ℂ → ℂ) :
    realHessianTwoLogSpec F = fun z ↦ Matrix.of fun i j : Fin 2 ↦
      fderiv ℝ (fderiv ℝ (fun w ↦ 2 * logSpectrogram F w)) z
        (![1, Complex.I] i) (![1, Complex.I] j) := by rfl
/-- Entrywise evaluation of `realHessianTwoLogSpec`. -/
@[simp, grind =] theorem realHessianTwoLogSpec_apply (F : ℂ → ℂ) (z : ℂ) (i j : Fin 2) :
    realHessianTwoLogSpec F z i j =
      fderiv ℝ (fderiv ℝ (fun w ↦ 2 * logSpectrogram F w)) z
        (![1, Complex.I] i) (![1, Complex.I] j) := by rfl

private lemma hasFDerivAt_fderiv_logSpectrogram_at_crit {F : ℂ → ℂ} {z : ℂ}
    (hF : Differentiable ℂ F) (hz : F z ≠ 0) (hc : chernRaise F z = 0) :
    HasFDerivAt (fderiv ℝ (logSpectrogram F))
      (reMulCLM.comp ((ContinuousLinearMap.mul ℝ ℂ (chernRaise (chernRaise F) z / F z)) -
        (Complex.conjCLE : ℂ →L[ℝ] ℂ))) z := by
  have hd1 : deriv F z = conj z * F z :=
    sub_eq_zero.mp (by rwa [chernRaise_of_differentiableAt (hF z)] at hc)
  have hβ : (deriv (deriv F) z * F z - deriv F z ^ 2) / F z ^ 2 =
      chernRaise (chernRaise F) z / F z := by
    rw [chernRaise_chernRaise_of_differentiable hF z, hd1]; field_simp [hz]; ring
  have h2 := hasFDerivAt_fderiv_logSpectrogram hF hz
  rwa [hβ] at h2
private lemma hasFDerivAt_fderiv_two_mul_logSpectrogram_at_crit {F : ℂ → ℂ} {z : ℂ}
    (hF : Differentiable ℂ F) (hz : F z ≠ 0) (hc : chernRaise F z = 0) :
    HasFDerivAt (fderiv ℝ (fun w ↦ 2 * logSpectrogram F w))
      ((2 : ℝ) • reMulCLM.comp ((ContinuousLinearMap.mul ℝ ℂ (chernRaise (chernRaise F) z / F z)) -
        (Complex.conjCLE : ℂ →L[ℝ] ℂ))) z :=
  ((hasFDerivAt_fderiv_logSpectrogram_at_crit hF hz hc).const_smul (2 : ℝ)).congr_of_eventuallyEq
    ((hF.continuous.continuousAt.eventually_ne hz).mono fun _ hw ↦
      fderiv_const_mul (hasFDerivAt_logSpectrogram_aux hF hw).differentiableAt 2)

/-- Proportionality identity `‖F z‖ ^ 2 * ((1 / 4) * det Hess_ℝ(2 U)(z)) = det D(F)(z)` at a
nonzero Chern critical point of an entire function `F`. -/
theorem det_realHessianTwoLogSpec_at_crit {F : ℂ → ℂ} {z : ℂ}
    (hF : Differentiable ℂ F) (hz : F z ≠ 0) (hc : chernRaise F z = 0) :
    ‖F z‖ ^ 2 * ((1 / 4 : ℝ) * (realHessianTwoLogSpec F z).det) = chernHessianDet F z := by
  have hH := (hasFDerivAt_fderiv_two_mul_logSpectrogram_at_crit hF hz hc).fderiv
  set α : ℂ := chernRaise (chernRaise F) z / F z
  have h00 := re_mul_sub_conj_mul α 1
  have h11 := re_mul_sub_conj_mul α Complex.I
  simp only [mul_one, one_pow, norm_one, Complex.I_sq, mul_neg, Complex.neg_re,
    Complex.norm_I] at h00 h11
  have h01 : ((α - (Complex.conjCLE : ℂ →L[ℝ] ℂ) 1) * Complex.I).re = -α.im := by
    change ((α - conj (1 : ℂ)) * Complex.I).re = -α.im; simp [sub_mul]
  have h10 : (α * Complex.I - (Complex.conjCLE : ℂ →L[ℝ] ℂ) Complex.I).re = -α.im := by
    change (α * Complex.I - conj Complex.I).re = -α.im; simp
  rw [Matrix.det_fin_two]
  simp only [realHessianTwoLogSpec_apply, hH, Matrix.cons_val_zero, Matrix.cons_val_one,
    smul_apply, ContinuousLinearMap.comp_apply, sub_apply, ContinuousLinearMap.mul_apply',
    reMulCLM_apply, smul_eq_mul, mul_one, h00, h01, h10, h11]
  have hnorm_α : α.re ^ 2 + α.im ^ 2 = ‖chernRaise (chernRaise F) z‖ ^ 2 / ‖F z‖ ^ 2 := by
    rw [sq, sq, ← Complex.normSq_apply, Complex.normSq_eq_norm_sq, norm_div, div_pow]
  rw [show (1 / 4 : ℝ) * (2 * (α.re - 1) * (2 * (-α.re - 1)) - 2 * -α.im * (2 * -α.im)) =
      1 - (α.re ^ 2 + α.im ^ 2) by ring, hnorm_α, chernHessianDet_of_differentiable hF z,
    mul_sub, mul_one, mul_div_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hz))]

/-- If `chernRaise F z = 0` and `0 < chernHessianDet F z`, then `z` is a local maximum of
`logSpectrogram F`. -/
theorem isLocalMax_logSpectrogram_of_chernHessianDet_pos {F : ℂ → ℂ} {z : ℂ}
    (hF : Differentiable ℂ F) (hc : chernRaise F z = 0) (hpos : 0 < chernHessianDet F z) :
    IsLocalMax (logSpectrogram F) z := by
  have hz : F z ≠ 0 := ne_zero_of_chernHessianDet_pos hF hpos
  let φ : ℂ → ℝ := fun w ↦ 2 * logSpectrogram F w
  set α : ℂ := chernRaise (chernRaise F) z / F z
  have hα_lt : ‖α‖ < 1 := by
    have hsq : ‖α‖ ^ 2 < 1 := by
      rw [norm_div, div_pow, div_lt_one (sq_pos_of_pos (norm_pos_iff.mpr hz))]
      linarith [chernHessianDet_of_differentiable hF z]
    nlinarith [norm_nonneg α]
  obtain ⟨r, hr_pos, hr_ne⟩ := Metric.eventually_nhds_iff.mp
    (hF.continuous.continuousAt.eventually_ne hz)
  have hφ_smooth : ContDiffOn ℝ 2 φ (Metric.ball z r) :=
    (ContDiffOn.log (((contDiff_weightedModSq hF).of_le (by norm_num)).contDiffOn)
      fun w hw ↦ (weightedModSq_pos_iff.mpr (hr_ne hw)).ne').congr fun w hw ↦
        two_mul_logSpectrogram_eq_log_weightedModSq (hr_ne hw)
  have hH_cont : ContinuousAt (fderiv ℝ (fderiv ℝ φ)) z :=
    (((hφ_smooth.contDiffAt (Metric.isOpen_ball.mem_nhds
      (Metric.mem_ball_self hr_pos))).fderiv_right (m := 1) (by norm_num)).fderiv_right
      (m := 0) (by norm_num)).continuousAt
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousAt_iff.mp hH_cont (1 - ‖α‖) (sub_pos.mpr hα_lt)
  have hf1 : fderiv ℝ φ z = 0 := by
    rw [fderiv_const_mul (hasFDerivAt_logSpectrogram_aux hF hz).differentiableAt 2,
      (fderiv_logSpectrogram_eq_zero_iff hF hz).mpr hc, smul_zero]
  have hf2 := (hasFDerivAt_fderiv_two_mul_logSpectrogram_at_crit hF hz hc).fderiv
  rw [IsLocalMax, IsMaxFilter]
  filter_upwards [Metric.ball_mem_nhds z (lt_min (half_pos hr_pos) hδ₁_pos)] with w hw
  let h : ℂ := w - z
  have hh_lt : ‖h‖ < min (r / 2) δ₁ := by rwa [Metric.mem_ball, dist_eq_norm] at hw
  have hseg : segment ℝ z (z + h) ⊆ Metric.ball z r :=
    (convex_ball z r).segment_subset (Metric.mem_ball_self hr_pos) (by
      rw [add_sub_cancel z w, Metric.mem_ball]
      exact hw.trans_le ((min_le_left _ _).trans (half_le_self hr_pos.le)))
  have hM : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖fderiv ℝ (fderiv ℝ φ) (z + t • h) - fderiv ℝ (fderiv ℝ φ) z‖ ≤ 1 - ‖α‖ := fun t ht ↦ by
    rw [← dist_eq_norm]
    refine (hδ₁ ?_).le
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1]
    nlinarith [ht.2, norm_nonneg h, lt_of_lt_of_le hh_lt (min_le_right _ _)]
  have hrem := ContDiff.norm_taylorRemainder2_le_of_contDiffOn Metric.isOpen_ball hφ_smooth hseg hM
  have htaylor := ContDiff.eq_add_fderiv_add_half_fderiv_two_add_taylorRemainder2_real φ z h
  have hquad : (1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ φ) z h h ≤ (‖α‖ - 1) * ‖h‖ ^ 2 := by
    rw [hf2]
    simp only [smul_apply, ContinuousLinearMap.comp_apply, sub_apply,
      ContinuousLinearMap.mul_apply', reMulCLM_apply, smul_eq_mul, re_mul_sub_conj_mul]
    linarith [(Complex.re_le_norm (α * h ^ 2)).trans_eq (by rw [norm_mul, norm_pow])]
  have hrem_le : ContDiff.taylorRemainder2 φ z h ≤ (1 / 2 : ℝ) * (1 - ‖α‖) * ‖h‖ ^ 2 :=
    (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hrem)
  rw [add_sub_cancel z w, hf1, zero_apply, add_zero] at htaylor
  have hφ_le : φ w ≤ φ z := by nlinarith [sq_nonneg ‖h‖, sub_pos.mpr hα_lt]
  dsimp only [φ] at hφ_le; linarith

/-- If `chernRaise F z = 0` and `0 < chernHessianDet F z`, then `z` is a local maximum of
`weightedModSq F`. -/
theorem isLocalMax_weightedModSq_of_chernHessianDet_pos {F : ℂ → ℂ} {z : ℂ}
    (hF : Differentiable ℂ F) (hc : chernRaise F z = 0) (hpos : 0 < chernHessianDet F z) :
    IsLocalMax (weightedModSq F) z := by
  have hz : F z ≠ 0 := ne_zero_of_chernHessianDet_pos hF hpos
  have hU := isLocalMax_logSpectrogram_of_chernHessianDet_pos hF hc hpos
  rw [IsLocalMax, IsMaxFilter] at hU ⊢
  filter_upwards [hU, hF.continuous.continuousAt.eventually_ne hz] with w hw hFw
  rw [weightedModSq_eq_exp_two_mul_logSpectrogram hFw,
    weightedModSq_eq_exp_two_mul_logSpectrogram hz]
  exact Real.exp_le_exp.mpr (by linarith)

private lemma exists_ne_zero_re_mul_sq_eq_norm_mul_norm_sq (γ : ℂ) :
    ∃ d : ℂ, d ≠ 0 ∧ (γ * d ^ 2).re = ‖γ‖ * ‖d‖ ^ 2 := by
  have hsq : γ.re ^ 2 + γ.im ^ 2 = ‖γ‖ ^ 2 := by
    rw [sq, sq, ← Complex.normSq_apply, Complex.normSq_eq_norm_sq]
  by_cases hre : γ.re + ‖γ‖ = 0
  · refine ⟨Complex.I, Complex.I_ne_zero, ?_⟩
    have hre' : γ.re = -‖γ‖ := eq_neg_of_add_eq_zero_left hre
    have him : γ.im = 0 := by rw [hre'] at hsq; nlinarith
    rw [show γ = (-‖γ‖ : ℝ) from Complex.ext (by simp [hre']) (by simp [him]),
      Complex.norm_I, one_pow, mul_one, Complex.I_sq]; simp
  · refine ⟨conj γ + ‖γ‖, fun hd0 ↦ hre (by simpa using congr_arg Complex.re hd0), ?_⟩
    have hnorm_d : ‖conj γ + (‖γ‖ : ℂ)‖ ^ 2 = 2 * ‖γ‖ * (γ.re + ‖γ‖) := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; nlinarith
    have h1 : (conj γ + (‖γ‖ : ℂ)) ^ 2 = 2 * (γ.re + ‖γ‖ : ℝ) * conj γ := by
      apply Complex.ext <;> simp [sq] <;> nlinarith
    have h2 : γ * (conj γ + (‖γ‖ : ℂ)) ^ 2 = ((2 * ‖γ‖ ^ 2 * (γ.re + ‖γ‖) : ℝ) : ℂ) := by
      rw [h1, show γ * (2 * (γ.re + ‖γ‖ : ℝ) * conj γ) =
        2 * (γ.re + ‖γ‖ : ℝ) * (γ * conj γ) by ring, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      push_cast; ring
    rw [h2, Complex.ofReal_re, hnorm_d]; ring

/-- If `F z ≠ 0`, `chernRaise F z = 0`, and `chernHessianDet F z < 0`, then `z` is a saddle point
of `logSpectrogram F`. -/
theorem isSaddlePoint_logSpectrogram_of_chernHessianDet_neg {F : ℂ → ℂ} {z : ℂ}
    (hF : Differentiable ℂ F) (hz : F z ≠ 0) (hc : chernRaise F z = 0)
    (hneg : chernHessianDet F z < 0) :
    IsSaddlePoint (logSpectrogram F) z := by
  refine ⟨(fderiv_logSpectrogram_eq_zero_iff hF hz).mpr hc, fun hmax ↦ ?_,
    not_isLocalMin_logSpectrogram_of_ne_zero hF hz⟩
  set α : ℂ := chernRaise (chernRaise F) z / F z
  have hα_gt : 1 < ‖α‖ := by
    have hsq : 1 < ‖α‖ ^ 2 := by
      rw [norm_div, div_pow, one_lt_div (sq_pos_of_pos (norm_pos_iff.mpr hz))]
      linarith [chernHessianDet_of_differentiable hF z]
    by_contra hle; push Not at hle; nlinarith [norm_nonneg α]
  obtain ⟨d, hd_ne, hd_eq⟩ := exists_ne_zero_re_mul_sq_eq_norm_mul_norm_sq α
  have hφ₁ : ∀ᶠ w in 𝓝 z, DifferentiableAt ℝ (logSpectrogram F) w :=
    (hF.continuous.continuousAt.eventually_ne hz).mono fun w hw ↦
      (hasFDerivAt_logSpectrogram_aux hF hw).differentiableAt
  have hle := nonpos_of_isLocalMax_of_hasFDerivAt_fderiv hφ₁
    (hasFDerivAt_fderiv_logSpectrogram_at_crit hF hz hc) hmax d
  simp only [ContinuousLinearMap.comp_apply, sub_apply, ContinuousLinearMap.mul_apply',
    reMulCLM_apply, re_mul_sub_conj_mul] at hle
  nlinarith [sq_pos_of_pos (norm_pos_iff.mpr hd_ne)]

/-- If `F z ≠ 0`, `chernRaise F z = 0`, and `chernHessianDet F z < 0`, then `z` is a saddle point
of `weightedModSq F`. -/
theorem isSaddlePoint_weightedModSq_of_chernHessianDet_neg {F : ℂ → ℂ} {z : ℂ}
    (hF : Differentiable ℂ F) (hz : F z ≠ 0) (hc : chernRaise F z = 0)
    (hneg : chernHessianDet F z < 0) :
    IsSaddlePoint (weightedModSq F) z := by
  have hU := isSaddlePoint_logSpectrogram_of_chernHessianDet_neg hF hz hc hneg
  refine ⟨(fderiv_weightedModSq_eq_zero_iff hF hz).mpr hc, fun hmax ↦ hU.2.1 ?_,
    (isLocalMin_weightedModSq_iff_eq_zero hF z).not.mpr hz⟩
  rw [IsLocalMax, IsMaxFilter] at hmax ⊢
  filter_upwards [hmax, hF.continuous.continuousAt.eventually_ne hz] with w hw hFw
  linarith [two_mul_logSpectrogram_eq_log_weightedModSq hz,
    two_mul_logSpectrogram_eq_log_weightedModSq hFw,
    Real.log_le_log (weightedModSq_pos_iff.mpr hFw) hw]

/-- Nondegenerate holomorphic critical points of an entire function `F` where `F z ≠ 0` are saddle
points of `w ↦ ‖F w‖ ^ 2`. -/
theorem isSaddlePoint_norm_sq_of_deriv_eq_zero {F : ℂ → ℂ} {z : ℂ}
    (hF : Differentiable ℂ F) (hz : F z ≠ 0) (hd1 : deriv F z = 0)
    (hd2 : deriv (deriv F) z ≠ 0) :
    IsSaddlePoint (fun w ↦ ‖F w‖ ^ 2) z := by
  let N : ℂ → ℝ := fun w ↦ ‖F w‖ ^ 2
  have hfderiv_all : ∀ w : ℂ, fderiv ℝ N w = (2 : ℝ) • reMulCLM (conj (F w) * deriv F w) :=
    fun w ↦ (hasFDerivAt_norm_sq_of_differentiableAt (hF w)).fderiv
  have hcrit : fderiv ℝ N z = 0 := by rw [hfderiv_all z, hd1, mul_zero, map_zero, smul_zero]
  have hN₁ : ∀ᶠ w in 𝓝 z, DifferentiableAt ℝ N w :=
    Filter.Eventually.of_forall fun w ↦
      (hasFDerivAt_norm_sq_of_differentiableAt (hF w)).differentiableAt
  let γ : ℂ := conj (F z) * deriv (deriv F) z
  have hN₂ : HasFDerivAt (fderiv ℝ N)
      ((2 : ℝ) • reMulCLM.comp (ContinuousLinearMap.mul ℝ ℂ γ)) z := by
    have hconjF := Complex.conjCLE.hasFDerivAt.comp z
      (hasFDerivAt_real_of_hasDerivAt_complex (hF z).hasDerivAt)
    have hprod' : HasFDerivAt (fun w ↦ conj (F w) * deriv F w)
        (ContinuousLinearMap.mul ℝ ℂ γ) z :=
      (hconjF.mul (hasFDerivAt_real_of_hasDerivAt_complex (hF.deriv z).hasDerivAt)).congr_fderiv
        (by ext u; simp [γ, hd1, mul_assoc])
    exact ((reMulCLM.hasFDerivAt.comp z hprod').const_smul (2 : ℝ)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall hfderiv_all)
  obtain ⟨d, hd_ne, hd_eq⟩ := exists_ne_zero_re_mul_sq_eq_norm_mul_norm_sq γ
  have hd_pos : 0 < (γ * d ^ 2).re := hd_eq.symm ▸ mul_pos
    (norm_pos_iff.mpr (mul_ne_zero (star_ne_zero.mpr hz) hd2))
    (sq_pos_of_pos (norm_pos_iff.mpr hd_ne))
  refine ⟨hcrit, fun hmax ↦ ?_, fun hmin ↦ ?_⟩
  · have hle := nonpos_of_isLocalMax_of_hasFDerivAt_fderiv hN₁ hN₂ hmax d
    simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_apply',
      reMulCLM_apply, smul_eq_mul, mul_assoc, ← sq d] at hle
    linarith
  · have hge := nonneg_of_isLocalMin_of_hasFDerivAt_fderiv hN₁ hN₂ hmin (Complex.I * d)
    simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_apply',
      reMulCLM_apply, smul_eq_mul] at hge
    rw [show γ * (Complex.I * d) * (Complex.I * d) = -(γ * d ^ 2) by
      calc γ * (Complex.I * d) * (Complex.I * d) = γ * Complex.I ^ 2 * d ^ 2 := by ring
        _ = -(γ * d ^ 2) := by rw [Complex.I_sq]; ring, Complex.neg_re] at hge
    linarith

end Papers.arxiv_2210_06721
