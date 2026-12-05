module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aaditya V. Rangan, Leslie Greengard,
   "Robust ab initio solution of the cryo-EM reconstruction problem at low resolution with small
   data sets", arXiv:2209.06420, https://arxiv.org/abs/2209.06420. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_06420.Defs
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.Covariance

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Independence.Integration

/-!
# Radial Principal-Mode Whitening and Rayleigh–Ritz Optimization Theory

This module formalizes the radial principal-mode noise whitening and Rayleigh–Ritz eigenvalue
optimization theory of Rangan and Greengard (`arXiv:2209.06420v2`) on canonical `Mathlib`,
`TauCeti`, and `PaperLib` carriers, proved under standard Lean axioms:

* **Image noise conjugacy, polar quadrature scaling, and Gaussian variance whitening**:
  Hermitian symmetry `fourierPhys2D_real_conj_neg`, polar quadrature rescaling
  `sum_norm_sq_rescaled_polar_grid`, measure-theoretic expectation, covariance, and unit-norm
  variance equalization of `projNoise`, and joint Gaussian independence of orthonormal projections
  under `ringGaussianMeasure`.
* **Principal-mode cost functional, positive-semidefinite kernel, and Rayleigh–Ritz optimization**:
  quadratic representation `principalModeCost_eq_quadForm` via `principalModeKernel`, covariance
  kernel decomposition `principalModeKernel_apply_eq_cov`, symmetry, positive-semidefiniteness,
  directional Hessian identity `deriv_deriv_quadForm_eq_two_mul`, Rayleigh–Ritz dominant
  eigenvector maximization `exists_unit_eigenvector_rayleigh_sSup`, multi-mode Rayleigh trace,
  tolerance truncation bounds, and multi-mode Fourier–Bessel and spherical-harmonic projections.

## Main declarations

* `Papers.arxiv_2209_06420.fourierPhys2D_real_conj_neg`,
  `Papers.arxiv_2209_06420.sum_norm_sq_rescaled_polar_grid`
* `Papers.arxiv_2209_06420.projNoise`, `Papers.arxiv_2209_06420.ringGaussianMeasure`,
  `Papers.arxiv_2209_06420.variance_projNoise_of_unit`,
  `Papers.arxiv_2209_06420.indepFun_projNoise_ringGaussianMeasure`,
  `Papers.arxiv_2209_06420.map_pair_projNoise_ringGaussianMeasure`
* `Papers.arxiv_2209_06420.principalModeCost_eq_quadForm`,
  `Papers.arxiv_2209_06420.posSemidef_principalModeKernel`,
  `Papers.arxiv_2209_06420.exists_unit_eigenvector_rayleigh_sSup`
* `Papers.arxiv_2209_06420.principalImageModes_fourier_eq`,
  `Papers.arxiv_2209_06420.principalVolumeModes_sphericalHarmonic_eq`

## Source correspondence

* `main.tex` (`arXiv:2209.06420v2`), Appendix A.9–A.13 and A.16:
  - `\ref{sec_Image_noise_model}` and `\ref{sec_Variance_Scaling}` (lines 1477–1551):
    `fourierPhys2D_real_conj_neg` (line 1512), `sum_norm_sq_rescaled_polar_grid` (1538–1542).
  - `\ref{sec_Principal_image_rings}` (lines 1576–1605): `projNoise`, `integral_projNoise_eq_zero`,
    `covariance_projNoise_eq`, `variance_projNoise_of_unit`, `ringGaussianMeasure`,
    `map_projNoise_ringGaussianMeasure`, `map_pair_projNoise_ringGaussianMeasure`,
    `indepFun_projNoise_ringGaussianMeasure` (lines 1590–1595).
  - `\ref{sec_Choice_of_principal_modes}` and multiple principal modes (`\label{eq_Ccost}`,
    lines 1606–1647, 1723–1752):
    `principalModeCost_eq_quadForm`, `deriv_deriv_quadForm_eq_two_mul`,
    `exists_unit_eigenvector_rayleigh_sSup`, `sum_rayleigh_orthonormal_eigenvectors`,
    `abs_quadForm_le_of_tail_eigenvalues`, `principalImageModes_fourier_eq`,
    `principalVolumeModes_sphericalHarmonic_eq`.
-/

public section

noncomputable section

namespace Papers.arxiv_2209_06420

open MeasureTheory Metric Set ProbabilityTheory PaperLib
open scoped ComplexConjugate InnerProductSpace Real ENNReal NNReal Matrix

/-! ### Section 1: Image Noise Conjugacy, Polar Quadrature Scaling, and Gaussian Whitening -/

/-- Hermitian conjugacy symmetry `fη(k) = conj(fη(-k))` of the 2D physical Fourier transform of
any real-valued spatial noise field `η : ℝ² → ℝ`. -/
theorem fourierPhys2D_real_conj_neg (η : EuclideanSpace ℝ (Fin 2) → ℝ)
    (k : EuclideanSpace ℝ (Fin 2)) :
    fourierPhys2D (fun x ↦ (η x : ℂ)) k =
      star (fourierPhys2D (fun x ↦ (η x : ℂ)) (-k)) := by
  rw [MeasureTheory.fourierPhys2D_conj_neg]; simp

/-- Polar quadrature $L^2$ rescaling identity equating the squared norm sum of quadrature-weighted
polar ring samples `fA(k_r, q Δψ) √(w_r Δψ)` with the radially and angularly weighted sum. -/
theorem sum_norm_sq_rescaled_polar_grid {R Q : ℕ} (w kNodes : Fin R → ℝ)
    (hw : ∀ r, 0 ≤ w r) (dpsi : ℝ) (hdpsi : 0 ≤ dpsi) (fA : EuclideanSpace ℝ (Fin 2) → ℂ) :
    ∑ r : Fin R, ∑ q : Fin Q,
        ‖fA (polarVec2D (kNodes r) ((q.val : ℝ) * dpsi)) *
          ((Real.sqrt (w r * dpsi) : ℝ) : ℂ)‖ ^ 2 =
      ∑ r : Fin R,
        w r * (dpsi * ∑ q : Fin Q, ‖fA (polarVec2D (kNodes r) ((q.val : ℝ) * dpsi))‖ ^ 2) := by
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
    Real.sq_sqrt (mul_nonneg (hw r) hdpsi)]
  ring

/-- Whitened principal-ring noise `∑_{r=1}^R u_r √(w_r Δψ) N_r(ω)` along radial mode `u`. -/
def projNoise {R : ℕ} {Ω : Type*} (w u : Fin R → ℝ) (dpsi : ℝ)
    (N : Fin R → Ω → ℝ) (ω : Ω) : ℝ :=
  ∑ r : Fin R, u r * Real.sqrt (w r * dpsi) * N r ω

/-- Unapplied function-level expansion of `projNoise`. -/
theorem projNoise_def {R : ℕ} {Ω : Type*} (w u : Fin R → ℝ) (dpsi : ℝ) (N : Fin R → Ω → ℝ) :
    projNoise w u dpsi N = fun ω ↦ ∑ r : Fin R, u r * Real.sqrt (w r * dpsi) * N r ω := by rfl

/-- Pointwise evaluation of `projNoise`. -/
@[simp, grind =]
theorem projNoise_apply {R : ℕ} {Ω : Type*} (w u : Fin R → ℝ) (dpsi : ℝ)
    (N : Fin R → Ω → ℝ) (ω : Ω) :
    projNoise w u dpsi N ω = ∑ r : Fin R, u r * Real.sqrt (w r * dpsi) * N r ω := by rfl

/-- Zero-mean property of `projNoise` when each ring-noise variable `N r` has mean zero. -/
theorem integral_projNoise_eq_zero {R : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (w u : Fin R → ℝ) (dpsi : ℝ) (N : Fin R → Ω → ℝ)
    (hInt : ∀ r, Integrable (N r) P) (hMean : ∀ r, ∫ ω, N r ω ∂P = 0) :
    ∫ ω, projNoise w u dpsi N ω ∂P = 0 := by
  simp_rw [projNoise_apply]
  rw [integral_finsetSum _ fun r _ ↦ (hInt r).const_mul _]
  exact Finset.sum_eq_zero fun r _ ↦ by rw [integral_const_mul, hMean r, mul_zero]

/-- Second-moment bilinear law for whitened principal-ring noise projections of pairwise
independent zero-mean ring noise with variance `fsigma² / (w_r Δψ)`. -/
theorem integral_projNoise_mul_eq {R : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (w u₁ u₂ : Fin R → ℝ) (dpsi fsigma : ℝ)
    (N : Fin R → Ω → ℝ) (hL2 : ∀ r, MemLp (N r) 2 P)
    (hIndep : Pairwise fun r r' ↦ IndepFun (N r) (N r') P)
    (hMean : ∀ r, ∫ ω, N r ω ∂P = 0) (hw : ∀ r, 0 < w r) (hdpsi : 0 < dpsi)
    (hVar : ∀ r, ∫ ω, (N r ω) ^ 2 ∂P = fsigma ^ 2 / (w r * dpsi)) :
    ∫ ω, projNoise w u₁ dpsi N ω * projNoise w u₂ dpsi N ω ∂P =
      (∑ r : Fin R, u₁ r * u₂ r) * fsigma ^ 2 := by
  have hpi : ∀ r r' : Fin R, Integrable (fun ω ↦
      (u₁ r * Real.sqrt (w r * dpsi) * N r ω) * (u₂ r' * Real.sqrt (w r' * dpsi) * N r' ω)) P :=
    fun r r' ↦ (((hL2 r).integrable_mul (hL2 r')).const_mul
      (u₁ r * Real.sqrt (w r * dpsi) * (u₂ r' * Real.sqrt (w r' * dpsi)))).congr
      (Filter.Eventually.of_forall fun ω ↦ by dsimp; ring)
  have hexp : (fun ω ↦ projNoise w u₁ dpsi N ω * projNoise w u₂ dpsi N ω) =
      fun ω ↦ ∑ r : Fin R, ∑ r' : Fin R,
        (u₁ r * Real.sqrt (w r * dpsi) * N r ω) * (u₂ r' * Real.sqrt (w r' * dpsi) * N r' ω) := by
    ext ω; simp [projNoise_apply, Finset.sum_mul_sum]
  rw [hexp, integral_finsetSum _ fun r _ ↦ integrable_finsetSum _ fun r' _ ↦ hpi r r',
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [integral_finsetSum _ fun r' _ ↦ hpi r r', Finset.sum_eq_single r]
  · have hpos : 0 < w r * dpsi := mul_pos (hw r) hdpsi
    have hrew : (fun ω ↦ (u₁ r * Real.sqrt (w r * dpsi) * N r ω) *
        (u₂ r * Real.sqrt (w r * dpsi) * N r ω)) =
        fun ω ↦ (u₁ r * u₂ r * (Real.sqrt (w r * dpsi)) ^ 2) * (N r ω) ^ 2 := by ext ω; ring
    rw [hrew, integral_const_mul, Real.sq_sqrt hpos.le, hVar r]
    have hw_ne : w r ≠ 0 := (hw r).ne'
    have hd_ne : dpsi ≠ 0 := hdpsi.ne'
    field_simp
  · intro r' _ hne
    have hrew : (fun ω ↦ (u₁ r * Real.sqrt (w r * dpsi) * N r ω) *
        (u₂ r' * Real.sqrt (w r' * dpsi) * N r' ω)) =
        fun ω ↦ (u₁ r * Real.sqrt (w r * dpsi) * (u₂ r' * Real.sqrt (w r' * dpsi))) *
          ((N r * N r') ω) := by ext ω; simp [Pi.mul_apply]; ring
    rw [hrew, integral_const_mul,
      (hIndep hne.symm).integral_mul_eq_mul_integral
        (hL2 r).aestronglyMeasurable (hL2 r').aestronglyMeasurable,
      hMean r, zero_mul, mul_zero]
  · intro hr; exact absurd (Finset.mem_univ r) hr

/-- Exact measure-theoretic covariance law `cov[projNoise u₁, projNoise u₂; P] = (u₁ ⬝ᵥ u₂) σ̂²`. -/
theorem covariance_projNoise_eq {R : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] (w u₁ u₂ : Fin R → ℝ) (dpsi fsigma : ℝ)
    (N : Fin R → Ω → ℝ) (hL2 : ∀ r, MemLp (N r) 2 P)
    (hIndep : Pairwise fun r r' ↦ IndepFun (N r) (N r') P)
    (hMean : ∀ r, ∫ ω, N r ω ∂P = 0) (hw : ∀ r, 0 < w r) (hdpsi : 0 < dpsi)
    (hVar : ∀ r, ∫ ω, (N r ω) ^ 2 ∂P = fsigma ^ 2 / (w r * dpsi)) :
    covariance (projNoise w u₁ dpsi N) (projNoise w u₂ dpsi N) P =
      (∑ r : Fin R, u₁ r * u₂ r) * fsigma ^ 2 := by
  have hInt : ∀ r, Integrable (N r) P := fun r ↦ (hL2 r).integrable one_le_two
  rw [covariance, integral_projNoise_eq_zero P w u₁ dpsi N hInt hMean,
    integral_projNoise_eq_zero P w u₂ dpsi N hInt hMean]
  simp only [sub_zero]
  exact integral_projNoise_mul_eq P w u₁ u₂ dpsi fsigma N hL2 hIndep hMean hw hdpsi hVar

/-- Unit-norm variance equalization: for `∑ r, u_r² = 1`, `∫ (projNoise u)² dP = fsigma²`. -/
theorem integral_projNoise_sq_of_unit {R : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (w u : Fin R → ℝ) (dpsi fsigma : ℝ)
    (N : Fin R → Ω → ℝ) (hL2 : ∀ r, MemLp (N r) 2 P)
    (hIndep : Pairwise fun r r' ↦ IndepFun (N r) (N r') P)
    (hMean : ∀ r, ∫ ω, N r ω ∂P = 0) (hw : ∀ r, 0 < w r) (hdpsi : 0 < dpsi)
    (hVar : ∀ r, ∫ ω, (N r ω) ^ 2 ∂P = fsigma ^ 2 / (w r * dpsi))
    (hu : ∑ r : Fin R, (u r) ^ 2 = 1) :
    ∫ ω, (projNoise w u dpsi N ω) ^ 2 ∂P = fsigma ^ 2 := by
  have hsq : (fun ω ↦ (projNoise w u dpsi N ω) ^ 2) =
      fun ω ↦ projNoise w u dpsi N ω * projNoise w u dpsi N ω := by ext ω; ring
  have hu' : ∑ r : Fin R, u r * u r = 1 := by simpa [sq] using hu
  rw [hsq, integral_projNoise_mul_eq P w u u dpsi fsigma N hL2 hIndep hMean hw hdpsi hVar,
    hu', one_mul]

/-- Genuine measure-theoretic variance equalization `Var[projNoise u; P] = fsigma²` for unit `u`. -/
theorem variance_projNoise_of_unit {R : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] (w u : Fin R → ℝ) (dpsi fsigma : ℝ)
    (N : Fin R → Ω → ℝ) (hL2 : ∀ r, MemLp (N r) 2 P)
    (hIndep : Pairwise fun r r' ↦ IndepFun (N r) (N r') P)
    (hMean : ∀ r, ∫ ω, N r ω ∂P = 0) (hw : ∀ r, 0 < w r) (hdpsi : 0 < dpsi)
    (hVar : ∀ r, ∫ ω, (N r ω) ^ 2 ∂P = fsigma ^ 2 / (w r * dpsi))
    (hu : ∑ r : Fin R, (u r) ^ 2 = 1) :
    variance (projNoise w u dpsi N) P = fsigma ^ 2 := by
  have hL2p : MemLp (projNoise w u dpsi N) 2 P := by
    rw [projNoise_def]; exact memLp_finsetSum _ fun r _ ↦ (hL2 r).const_mul _
  have hu' : ∑ r : Fin R, u r * u r = 1 := by simpa [sq] using hu
  rw [← covariance_self hL2p.aemeasurable,
    covariance_projNoise_eq P w u u dpsi fsigma N hL2 hIndep hMean hw hdpsi hVar, hu', one_mul]

/-- Orthogonal vectors `u₁, u₂` yield uncorrelated principal-ring noise projections. -/
theorem covariance_projNoise_eq_zero_of_ortho {R : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] (w u₁ u₂ : Fin R → ℝ) (dpsi fsigma : ℝ)
    (N : Fin R → Ω → ℝ) (hL2 : ∀ r, MemLp (N r) 2 P)
    (hIndep : Pairwise fun r r' ↦ IndepFun (N r) (N r') P)
    (hMean : ∀ r, ∫ ω, N r ω ∂P = 0) (hw : ∀ r, 0 < w r) (hdpsi : 0 < dpsi)
    (hVar : ∀ r, ∫ ω, (N r ω) ^ 2 ∂P = fsigma ^ 2 / (w r * dpsi))
    (hortho : ∑ r : Fin R, u₁ r * u₂ r = 0) :
    covariance (projNoise w u₁ dpsi N) (projNoise w u₂ dpsi N) P = 0 := by
  rw [covariance_projNoise_eq P w u₁ u₂ dpsi fsigma N hL2 hIndep hMean hw hdpsi hVar,
    hortho, zero_mul]

/-- Canonical product Gaussian probability measure `⨂_{r=1}^R 𝒩(0, σ̂² / (w_r Δψ))` on
`Fin R → ℝ`. -/
def ringGaussianMeasure {R : ℕ} (w : Fin R → ℝ) (dpsi fsigma : ℝ) : Measure (Fin R → ℝ) :=
  Measure.pi fun r : Fin R ↦ gaussianReal 0 (fsigma ^ 2 / (w r * dpsi)).toNNReal

/-- Definitional expansion of `ringGaussianMeasure`. -/
theorem ringGaussianMeasure_def {R : ℕ} (w : Fin R → ℝ) (dpsi fsigma : ℝ) :
    ringGaussianMeasure w dpsi fsigma =
      Measure.pi fun r : Fin R ↦ gaussianReal 0 (fsigma ^ 2 / (w r * dpsi)).toNNReal := by rfl

/-- `ringGaussianMeasure` is a probability measure on `Fin R → ℝ`. -/
instance instIsProbabilityMeasureRingGaussianMeasure {R : ℕ} (w : Fin R → ℝ) (dpsi fsigma : ℝ) :
    IsProbabilityMeasure (ringGaussianMeasure w dpsi fsigma) := by
  rw [ringGaussianMeasure_def]; infer_instance

private lemma ringGaussianMeasure_coord_props {R : ℕ} (w : Fin R → ℝ)
    (hw : ∀ r, 0 < w r) (dpsi : ℝ) (hdpsi : 0 < dpsi) (fsigma : ℝ) :
    (∀ r : Fin R, MemLp (fun x : Fin R → ℝ ↦ x r) 2 (ringGaussianMeasure w dpsi fsigma)) ∧
      (Pairwise fun r r' : Fin R ↦
        IndepFun (fun x : Fin R → ℝ ↦ x r) (fun x : Fin R → ℝ ↦ x r')
          (ringGaussianMeasure w dpsi fsigma)) ∧
      (∀ r : Fin R, ∫ x, x r ∂ringGaussianMeasure w dpsi fsigma = 0) ∧
      (∀ r : Fin R, ∫ x, (x r) ^ 2 ∂ringGaussianMeasure w dpsi fsigma =
        fsigma ^ 2 / (w r * dpsi)) ∧
      iIndepFun (fun r (x : Fin R → ℝ) ↦ x r) (ringGaussianMeasure w dpsi fsigma) ∧
      (∀ r : Fin R, HasGaussianLaw (fun x : Fin R → ℝ ↦ x r)
        (ringGaussianMeasure w dpsi fsigma)) := by
  let μ : Fin R → Measure ℝ := fun r ↦ gaussianReal 0 (fsigma ^ 2 / (w r * dpsi)).toNNReal
  have hmp : ∀ r : Fin R, MeasurePreserving (Function.eval r) (Measure.pi μ) (μ r) :=
    fun r ↦ measurePreserving_eval (μ := μ) r
  have hind : iIndepFun (fun r (x : Fin R → ℝ) ↦ x r) (Measure.pi μ) := by
    simpa using iIndepFun_pi (μ := μ) (X := fun _ (y : ℝ) ↦ y) (fun _ ↦ aemeasurable_id)
  have hgauss : ∀ r : Fin R, HasGaussianLaw (fun x : Fin R → ℝ ↦ x r) (Measure.pi μ) := fun r ↦
    (⟨(measurable_pi_apply r).aemeasurable, (hmp r).map_eq⟩ :
      HasLaw (Function.eval r) (μ r) (Measure.pi μ)).hasGaussianLaw
  refine ⟨fun r ↦ (memLp_id_gaussianReal 2).comp_measurePreserving (hmp r),
    fun _ _ hne ↦ hind.indepFun hne, fun r ↦ ?_, fun r ↦ ?_, hind, hgauss⟩
  · have h := integral_map (μ := Measure.pi μ) (φ := fun x : Fin R → ℝ ↦ x r) (f := fun y : ℝ ↦ y)
      (measurable_pi_apply r).aemeasurable aestronglyMeasurable_id
    dsimp only [μ] at h
    rw [(hmp r).map_eq, integral_id_gaussianReal] at h
    simpa [ringGaussianMeasure_def, μ] using h.symm
  · have hpos : 0 ≤ fsigma ^ 2 / (w r * dpsi) :=
      div_nonneg (sq_nonneg fsigma) (mul_pos (hw r) hdpsi).le
    have h := integral_map (μ := Measure.pi μ) (φ := fun x : Fin R → ℝ ↦ x r)
      (f := fun y : ℝ ↦ y ^ 2) (measurable_pi_apply r).aemeasurable
      (continuous_pow 2).aestronglyMeasurable
    have hsq : ∫ y : ℝ, y ^ 2 ∂(μ r) = fsigma ^ 2 / (w r * dpsi) := by
      have hv : Var[id; μ r] = fsigma ^ 2 / (w r * dpsi) := by simp [μ, Real.coe_toNNReal _ hpos]
      rw [variance_eq_integral aemeasurable_id] at hv
      simpa [μ, integral_id_gaussianReal] using hv
    rw [(hmp r).map_eq, hsq] at h
    simpa [ringGaussianMeasure_def, μ] using h.symm

private lemma hasGaussianLaw_pair_projNoise {R : ℕ} (w u₁ u₂ : Fin R → ℝ)
    (hw : ∀ r, 0 < w r) (dpsi : ℝ) (hdpsi : 0 < dpsi) (fsigma : ℝ) :
    HasGaussianLaw (fun x : Fin R → ℝ ↦
        (projNoise w u₁ dpsi (fun r y ↦ y r) x, projNoise w u₂ dpsi (fun r y ↦ y r) x))
      (ringGaussianMeasure w dpsi fsigma) := by
  obtain ⟨_, _, _, _, hind, hgauss⟩ := ringGaussianMeasure_coord_props w hw dpsi hdpsi fsigma
  let L : Fin R → ℝ →L[ℝ] ℝ × ℝ := fun r ↦
    (ContinuousLinearMap.id ℝ ℝ).smulRight
      (u₁ r * Real.sqrt (w r * dpsi), u₂ r * Real.sqrt (w r * dpsi))
  have hsum :=
    (hind.comp (fun r ↦ L r) (fun r ↦ (L r).continuous.measurable)).hasGaussianLaw_fun_sum
      (fun r ↦ (hgauss r).map_fun (L r))
  have heq : (fun x : Fin R → ℝ ↦ ∑ r : Fin R, L r (x r)) = fun x : Fin R → ℝ ↦
      (projNoise w u₁ dpsi (fun r y ↦ y r) x, projNoise w u₂ dpsi (fun r y ↦ y r) x) := by
    ext x
    · rw [Prod.fst_sum]; simp [L, projNoise_apply, mul_comm]
    · rw [Prod.snd_sum]; simp [L, projNoise_apply, mul_comm]
  rwa [heq] at hsum

/-- Under `ringGaussianMeasure`, any unit vector `u` pushes `projNoise` forward to
`gaussianReal 0 ⟨fsigma², _⟩`. -/
theorem map_projNoise_ringGaussianMeasure {R : ℕ} (w u : Fin R → ℝ)
    (hw : ∀ r, 0 < w r) (dpsi : ℝ) (hdpsi : 0 < dpsi) (fsigma : ℝ)
    (hu : ∑ r : Fin R, (u r) ^ 2 = 1) :
    (ringGaussianMeasure w dpsi fsigma).map
        (projNoise w u dpsi (fun r (x : Fin R → ℝ) ↦ x r)) =
      gaussianReal 0 ⟨fsigma ^ 2, sq_nonneg fsigma⟩ := by
  obtain ⟨hL2, hIndep, hMean, hVar, _, _⟩ := ringGaussianMeasure_coord_props w hw dpsi hdpsi fsigma
  have hGL := (hasGaussianLaw_pair_projNoise w u u hw dpsi hdpsi fsigma).fst
  rw [hGL.map_eq_gaussianReal,
    integral_projNoise_eq_zero _ w u dpsi _ (fun r ↦ (hL2 r).integrable one_le_two) hMean,
    variance_projNoise_of_unit _ w u dpsi fsigma _ hL2 hIndep hMean hw hdpsi hVar hu]
  congr 1; ext; exact Real.coe_toNNReal (fsigma ^ 2) (sq_nonneg fsigma)

/-- Orthonormal vectors `u₁, u₂` yield genuinely independent Gaussian principal-ring noise
projections under `ringGaussianMeasure`. -/
theorem indepFun_projNoise_ringGaussianMeasure {R : ℕ} (w u₁ u₂ : Fin R → ℝ)
    (hw : ∀ r, 0 < w r) (dpsi : ℝ) (hdpsi : 0 < dpsi) (fsigma : ℝ)
    (hortho : ∑ r : Fin R, u₁ r * u₂ r = 0) :
    IndepFun (projNoise w u₁ dpsi (fun r (x : Fin R → ℝ) ↦ x r))
      (projNoise w u₂ dpsi (fun r (x : Fin R → ℝ) ↦ x r))
      (ringGaussianMeasure w dpsi fsigma) := by
  obtain ⟨hL2, hIndep, hMean, hVar, _, _⟩ := ringGaussianMeasure_coord_props w hw dpsi hdpsi fsigma
  exact (hasGaussianLaw_pair_projNoise w u₁ u₂ hw dpsi hdpsi fsigma).indepFun_of_covariance_eq_zero
    (covariance_projNoise_eq_zero_of_ortho _ w u₁ u₂ dpsi fsigma _
      hL2 hIndep hMean hw hdpsi hVar hortho)

/-- Joint pushforward law of two orthonormal principal-ring noise projections equals the product
measure `𝒩(0, σ̂²) ⊗ 𝒩(0, σ̂²)`. -/
theorem map_pair_projNoise_ringGaussianMeasure {R : ℕ} (w u₁ u₂ : Fin R → ℝ)
    (hw : ∀ r, 0 < w r) (dpsi : ℝ) (hdpsi : 0 < dpsi) (fsigma : ℝ)
    (hu₁ : ∑ r : Fin R, (u₁ r) ^ 2 = 1) (hu₂ : ∑ r : Fin R, (u₂ r) ^ 2 = 1)
    (hortho : ∑ r : Fin R, u₁ r * u₂ r = 0) :
    (ringGaussianMeasure w dpsi fsigma).map (fun x : Fin R → ℝ ↦
        (projNoise w u₁ dpsi (fun r y ↦ y r) x, projNoise w u₂ dpsi (fun r y ↦ y r) x)) =
      (gaussianReal 0 ⟨fsigma ^ 2, sq_nonneg fsigma⟩).prod
        (gaussianReal 0 ⟨fsigma ^ 2, sq_nonneg fsigma⟩) := by
  have hm₁ : Measurable (projNoise w u₁ dpsi (fun r (y : Fin R → ℝ) ↦ y r)) := by
    rw [projNoise_def]; fun_prop
  have hm₂ : Measurable (projNoise w u₂ dpsi (fun r (y : Fin R → ℝ) ↦ y r)) := by
    rw [projNoise_def]; fun_prop
  rw [(indepFun_iff_map_prod_eq_prod_map_map hm₁.aemeasurable hm₂.aemeasurable).mp
      (indepFun_projNoise_ringGaussianMeasure w u₁ u₂ hw dpsi hdpsi fsigma hortho),
    map_projNoise_ringGaussianMeasure w u₁ hw dpsi hdpsi fsigma hu₁,
    map_projNoise_ringGaussianMeasure w u₂ hw dpsi hdpsi fsigma hu₂]

/-! ### Section 2: Principal-Mode Objective Functional, PSD Kernel, and Rayleigh–Ritz Theory -/

/-- Nonnegativity of `principalModeCost`. -/
theorem principalModeCost_nonneg {R : ℕ} {Θ : Type*} [MeasurableSpace Θ]
    (w kNodes : Fin R → ℝ) (dpsi : ℝ) (ν : Measure Θ)
    (S : Θ → EuclideanSpace ℝ (Fin 2) → ℂ) (u : Fin R → ℝ) :
    0 ≤ principalModeCost w kNodes dpsi ν S u := by
  rw [principalModeCost_apply]
  exact integral_nonneg fun _ ↦
    intervalIntegral.integral_nonneg (by positivity) fun _ _ ↦ sq_nonneg _

/-- Symmetry of `principalModeKernel`. -/
theorem isSymm_principalModeKernel {R : ℕ} {Θ : Type*} [MeasurableSpace Θ]
    (w kNodes : Fin R → ℝ) (dpsi : ℝ) (ν : Measure Θ)
    (S : Θ → EuclideanSpace ℝ (Fin 2) → ℂ) :
    (principalModeKernel w kNodes dpsi ν S).IsSymm := by
  ext r r'
  simp only [Matrix.transpose_apply, principalModeKernel_apply]
  rw [mul_comm (Real.sqrt (w r' * dpsi)) (Real.sqrt (w r * dpsi))]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦
    intervalIntegral.integral_congr fun ψ _ ↦ ?_)
  have hs : star (star (S p.1 (polarVec2D (kNodes r) ψ) - S p.2 (polarVec2D (kNodes r) ψ)) *
      (S p.1 (polarVec2D (kNodes r') ψ) - S p.2 (polarVec2D (kNodes r') ψ))) =
      star (S p.1 (polarVec2D (kNodes r') ψ) - S p.2 (polarVec2D (kNodes r') ψ)) *
        (S p.1 (polarVec2D (kNodes r) ψ) - S p.2 (polarVec2D (kNodes r) ψ)) := by
    rw [star_mul', star_star, mul_comm]
  rw [← hs, Complex.star_def, Complex.conj_re]

/-- Hermitian symmetry of `principalModeKernel` over `ℝ`. -/
theorem isHermitian_principalModeKernel {R : ℕ} {Θ : Type*} [MeasurableSpace Θ]
    (w kNodes : Fin R → ℝ) (dpsi : ℝ) (ν : Measure Θ)
    (S : Θ → EuclideanSpace ℝ (Fin 2) → ℂ) :
    (principalModeKernel w kNodes dpsi ν S).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_principalModeKernel w kNodes dpsi ν S)

private lemma norm_sq_sum_real_mul_complex {R : ℕ} (c : Fin R → ℝ) (z : Fin R → ℂ) :
    ‖∑ r : Fin R, (c r : ℂ) * z r‖ ^ 2 =
      ∑ r : Fin R, ∑ r' : Fin R, c r * c r' * (star (z r) * z r').re := by
  have hns : ‖∑ r : Fin R, (c r : ℂ) * z r‖ ^ 2 =
      (star (∑ r : Fin R, (c r : ℂ) * z r) * ∑ r' : Fin R, (c r' : ℂ) * z r').re := by
    have h := congrArg Complex.re
      (Complex.mul_conj (∑ r : Fin R, (c r : ℂ) * z r))
    rw [Complex.ofReal_re, Complex.normSq_eq_norm_sq, mul_comm] at h
    simpa [Complex.star_def] using h.symm
  rw [hns, star_sum, Finset.sum_mul, Complex.re_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Finset.mul_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun r' _ ↦ ?_
  have hrew : star ((c r : ℂ) * z r) * ((c r' : ℂ) * z r') =
      ((c r * c r' : ℝ) : ℂ) * (star (z r) * z r') := by
    simp only [star_mul', Complex.star_def, Complex.conj_ofReal]; push_cast; ring
  rw [hrew, Complex.re_ofReal_mul]

private lemma integrable_principalMode_pair {R : ℕ} {Θ : Type*} [MeasurableSpace Θ]
    (kNodes : Fin R → ℝ) (ν : Measure Θ) [IsProbabilityMeasure ν]
    (S : Θ → EuclideanSpace ℝ (Fin 2) → ℂ)
    (hL2 : ∀ r : Fin R, MemLp (fun q : Θ × ℝ ↦ S q.1 (polarVec2D (kNodes r) q.2)) 2
      (ν.prod (volume.restrict (Ioc 0 (2 * π))))) (r r' : Fin R) :
    Integrable (fun q : (Θ × Θ) × ℝ ↦
      (star (S q.1.1 (polarVec2D (kNodes r) q.2) - S q.1.2 (polarVec2D (kNodes r) q.2)) *
        (S q.1.1 (polarVec2D (kNodes r') q.2) - S q.1.2 (polarVec2D (kNodes r') q.2))).re)
      ((ν.prod ν).prod (volume.restrict (Ioc 0 (2 * π)))) := by
  let μψ : Measure ℝ := volume.restrict (Ioc 0 (2 * π))
  have hmp₁ := (measurePreserving_fst (μ := ν) (ν := ν)).prod (MeasurePreserving.id μψ)
  have hmp₂ := (measurePreserving_snd (μ := ν) (ν := ν)).prod (MeasurePreserving.id μψ)
  exact Complex.reCLM.integrable_comp
    ((((hL2 r).comp_measurePreserving hmp₁).sub ((hL2 r).comp_measurePreserving hmp₂)).star
      |>.integrable_mul
      (((hL2 r').comp_measurePreserving hmp₁).sub ((hL2 r').comp_measurePreserving hmp₂)))

/-- Quadratic-form identity `principalModeCost(u) = uᵀ C u` for square-integrable template rings. -/
theorem principalModeCost_eq_quadForm {R : ℕ} {Θ : Type*} [MeasurableSpace Θ]
    (w kNodes : Fin R → ℝ) (dpsi : ℝ) (ν : Measure Θ) [IsProbabilityMeasure ν]
    (S : Θ → EuclideanSpace ℝ (Fin 2) → ℂ)
    (hL2 : ∀ r : Fin R, MemLp (fun q : Θ × ℝ ↦ S q.1 (polarVec2D (kNodes r) q.2)) 2
      (ν.prod (volume.restrict (Ioc 0 (2 * π))))) (u : Fin R → ℝ) :
    principalModeCost w kNodes dpsi ν S u =
      dotProduct u (principalModeKernel w kNodes dpsi ν S *ᵥ u) := by
  let Δ : Fin R → (Θ × Θ) × ℝ → ℂ := fun r q ↦
    S q.1.1 (polarVec2D (kNodes r) q.2) - S q.1.2 (polarVec2D (kNodes r) q.2)
  have hint := integrable_principalMode_pair kNodes ν S hL2
  have hae : ∀ᵐ p : Θ × Θ ∂(ν.prod ν), ∀ r r' : Fin R,
      IntervalIntegrable (fun ψ : ℝ ↦ (star (Δ r (p, ψ)) * Δ r' (p, ψ)).re) volume 0 (2 * π) := by
    rw [Filter.eventually_all]; intro r; rw [Filter.eventually_all]; intro r'
    filter_upwards [(hint r r').prod_right_ae] with p hp
    rwa [intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity)]
  have hp_int : ∀ r r' : Fin R, Integrable (fun p : Θ × Θ ↦
      ∫ ψ in (0 : ℝ)..(2 * π), (star (Δ r (p, ψ)) * Δ r' (p, ψ)).re) (ν.prod ν) := fun r r' ↦ by
    simp only [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * π)]
    exact (hint r r').integral_prod_left
  rw [principalModeCost_apply]
  have hcongr : (fun p : Θ × Θ ↦ ∫ ψ in (0 : ℝ)..(2 * π),
        ‖principalImageRing w kNodes u dpsi (S p.1) ψ -
          principalImageRing w kNodes u dpsi (S p.2) ψ‖ ^ 2) =ᵐ[ν.prod ν]
      fun p : Θ × Θ ↦ ∑ r : Fin R, ∑ r' : Fin R,
        (u r * Real.sqrt (w r * dpsi)) * (u r' * Real.sqrt (w r' * dpsi)) *
          ∫ ψ in (0 : ℝ)..(2 * π), (star (Δ r (p, ψ)) * Δ r' (p, ψ)).re := by
    filter_upwards [hae] with p hp
    have hpt : ∀ ψ : ℝ, ‖principalImageRing w kNodes u dpsi (S p.1) ψ -
          principalImageRing w kNodes u dpsi (S p.2) ψ‖ ^ 2 =
        ∑ r : Fin R, ∑ r' : Fin R, (u r * Real.sqrt (w r * dpsi)) *
          (u r' * Real.sqrt (w r' * dpsi)) * (star (Δ r (p, ψ)) * Δ r' (p, ψ)).re := fun ψ ↦ by
      have hsub : principalImageRing w kNodes u dpsi (S p.1) ψ -
          principalImageRing w kNodes u dpsi (S p.2) ψ =
          ∑ r : Fin R, ((u r * Real.sqrt (w r * dpsi) : ℝ) : ℂ) * Δ r (p, ψ) := by
        simp only [principalImageRing_apply, ← Finset.sum_sub_distrib, ← mul_sub, Δ]
      rw [hsub, norm_sq_sum_real_mul_complex]
    simp_rw [hpt]
    have hsum_int : ∀ r : Fin R, IntervalIntegrable (fun ψ : ℝ ↦ ∑ r' : Fin R,
        (u r * Real.sqrt (w r * dpsi)) * (u r' * Real.sqrt (w r' * dpsi)) *
          (star (Δ r (p, ψ)) * Δ r' (p, ψ)).re) volume 0 (2 * π) := fun r ↦ by
      have hs := IntervalIntegrable.sum Finset.univ fun r' _ ↦
        (hp r r').const_mul ((u r * Real.sqrt (w r * dpsi)) * (u r' * Real.sqrt (w r' * dpsi)))
      rwa [show (∑ r' ∈ (Finset.univ : Finset (Fin R)), fun ψ : ℝ ↦
          (u r * Real.sqrt (w r * dpsi)) * (u r' * Real.sqrt (w r' * dpsi)) *
            (star (Δ r (p, ψ)) * Δ r' (p, ψ)).re) =
          fun ψ : ℝ ↦ ∑ r' : Fin R,
            (u r * Real.sqrt (w r * dpsi)) * (u r' * Real.sqrt (w r' * dpsi)) *
              (star (Δ r (p, ψ)) * Δ r' (p, ψ)).re by ext ψ; simp] at hs
    rw [intervalIntegral.integral_finsetSum fun r _ ↦ hsum_int r]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [intervalIntegral.integral_finsetSum fun r' _ ↦ (hp r r').const_mul _]
    exact Finset.sum_congr rfl fun r' _ ↦ intervalIntegral.integral_const_mul _ _
  rw [integral_congr_ae hcongr,
    integral_finsetSum _ fun r _ ↦ integrable_finsetSum _ fun r' _ ↦ (hp_int r r').const_mul _]
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [integral_finsetSum _ fun r' _ ↦ (hp_int r r').const_mul _]
  refine Finset.sum_congr rfl fun r' _ ↦ ?_
  rw [integral_const_mul, principalModeKernel_apply]; ring

/-- Positive-semidefiniteness of `principalModeKernel` under square-integrability of template
rings. -/
theorem posSemidef_principalModeKernel {R : ℕ} {Θ : Type*} [MeasurableSpace Θ]
    (w kNodes : Fin R → ℝ) (dpsi : ℝ) (ν : Measure Θ) [IsProbabilityMeasure ν]
    (S : Θ → EuclideanSpace ℝ (Fin 2) → ℂ)
    (hL2 : ∀ r : Fin R, MemLp (fun q : Θ × ℝ ↦ S q.1 (polarVec2D (kNodes r) q.2)) 2
      (ν.prod (volume.restrict (Ioc 0 (2 * π))))) :
    (principalModeKernel w kNodes dpsi ν S).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (isHermitian_principalModeKernel w kNodes dpsi ν S) fun u ↦ ?_
  rw [star_trivial, ← principalModeCost_eq_quadForm w kNodes dpsi ν S hL2 u]
  exact principalModeCost_nonneg w kNodes dpsi ν S u

private lemma integral_prod_star_sub_mul_sub {Θ : Type*} [MeasurableSpace Θ]
    (ν : Measure Θ) [IsProbabilityMeasure ν] {Z₁ Z₂ : Θ → ℂ}
    (h₁ : MemLp Z₁ 2 ν) (h₂ : MemLp Z₂ 2 ν) :
    ∫ p : Θ × Θ, (star (Z₁ p.1 - Z₁ p.2) * (Z₂ p.1 - Z₂ p.2)).re ∂(ν.prod ν) =
      2 * (∫ θ, star (Z₁ θ) * Z₂ θ ∂ν - star (∫ θ, Z₁ θ ∂ν) * ∫ θ, Z₂ θ ∂ν).re := by
  have hi₁s := h₁.star.integrable one_le_two; have hi₂ := h₂.integrable one_le_two
  have hi₁₂ := h₁.star.integrable_mul h₂
  have ht1 : Integrable (fun p : Θ × Θ ↦ star (Z₁ p.1) * Z₂ p.1 * (1 : ℂ)) (ν.prod ν) :=
    hi₁₂.mul_prod (integrable_const (μ := ν) (1 : ℂ))
  have ht2 : Integrable (fun p : Θ × Θ ↦ (1 : ℂ) * (star (Z₁ p.2) * Z₂ p.2)) (ν.prod ν) :=
    (integrable_const (μ := ν) (1 : ℂ)).mul_prod hi₁₂
  have ht3 : Integrable (fun p : Θ × Θ ↦ star (Z₁ p.1) * Z₂ p.2) (ν.prod ν) := hi₁s.mul_prod hi₂
  have ht4 : Integrable (fun p : Θ × Θ ↦ Z₂ p.1 * star (Z₁ p.2)) (ν.prod ν) := hi₂.mul_prod hi₁s
  have ht12 : Integrable (fun p : Θ × Θ ↦
      star (Z₁ p.1) * Z₂ p.1 * (1 : ℂ) + (1 : ℂ) * (star (Z₁ p.2) * Z₂ p.2)) (ν.prod ν) :=
    ht1.add ht2
  have ht34 : Integrable (fun p : Θ × Θ ↦
      star (Z₁ p.1) * Z₂ p.2 + Z₂ p.1 * star (Z₁ p.2)) (ν.prod ν) := ht3.add ht4
  have htot : Integrable (fun p : Θ × Θ ↦ star (Z₁ p.1 - Z₁ p.2) * (Z₂ p.1 - Z₂ p.2))
      (ν.prod ν) := (ht12.sub ht34).congr
    (Filter.Eventually.of_forall fun p ↦ by dsimp; rw [map_sub]; ring)
  change ∫ p : Θ × Θ, Complex.reCLM (star (Z₁ p.1 - Z₁ p.2) * (Z₂ p.1 - Z₂ p.2)) ∂(ν.prod ν) = _
  rw [Complex.reCLM.integral_comp_comm htot]
  have hexp : (fun p : Θ × Θ ↦ star (Z₁ p.1 - Z₁ p.2) * (Z₂ p.1 - Z₂ p.2)) =
      fun p : Θ × Θ ↦ (star (Z₁ p.1) * Z₂ p.1 * (1 : ℂ) + (1 : ℂ) * (star (Z₁ p.2) * Z₂ p.2)) -
        (star (Z₁ p.1) * Z₂ p.2 + Z₂ p.1 * star (Z₁ p.2)) := by ext p; rw [star_sub]; ring
  change (∫ p : Θ × Θ, star (Z₁ p.1 - Z₁ p.2) * (Z₂ p.1 - Z₂ p.2) ∂(ν.prod ν)).re = _
  rw [hexp, integral_sub ht12 ht34, integral_add ht1 ht2, integral_add ht3 ht4,
    integral_prod_mul (fun θ ↦ star (Z₁ θ) * Z₂ θ) (fun _ : Θ ↦ (1 : ℂ)),
    integral_prod_mul (fun _ : Θ ↦ (1 : ℂ)) (fun θ ↦ star (Z₁ θ) * Z₂ θ),
    integral_prod_mul (fun θ ↦ star (Z₁ θ)) Z₂, integral_prod_mul Z₂ (fun θ ↦ star (Z₁ θ))]
  simp only [integral_const, probReal_univ, one_smul, Complex.star_def, integral_conj]
  set A : ℂ := ∫ x, (starRingEnd ℂ) (Z₁ x) * Z₂ x ∂ν
  set B : ℂ := (starRingEnd ℂ) (∫ x, Z₁ x ∂ν) * ∫ y, Z₂ y ∂ν
  rw [show A * 1 + 1 * A - (B + (∫ y, Z₂ y ∂ν) * (starRingEnd ℂ) (∫ x, Z₁ x ∂ν)) =
      ((2 : ℝ) : ℂ) * (A - B) by dsimp [B]; norm_cast; ring,
    Complex.re_ofReal_mul]

/-- Angular covariance decomposition of `principalModeKernel` separating the diagonal-draw second
moment from the squared mean over `ν`. -/
theorem principalModeKernel_apply_eq_cov {R : ℕ} {Θ : Type*} [MeasurableSpace Θ]
    (w kNodes : Fin R → ℝ) (dpsi : ℝ) (ν : Measure Θ) [IsProbabilityMeasure ν]
    (S : Θ → EuclideanSpace ℝ (Fin 2) → ℂ)
    (hL2 : ∀ r : Fin R, MemLp (fun q : Θ × ℝ ↦ S q.1 (polarVec2D (kNodes r) q.2)) 2
      (ν.prod (volume.restrict (Ioc 0 (2 * π)))))
    (hL2_ψ : ∀ (r : Fin R) (ψ : ℝ), MemLp (fun θ : Θ ↦ S θ (polarVec2D (kNodes r) ψ)) 2 ν)
    (r r' : Fin R) :
    principalModeKernel w kNodes dpsi ν S r r' =
      Real.sqrt (w r * dpsi) * Real.sqrt (w r' * dpsi) *
        ∫ ψ in (0 : ℝ)..(2 * π), 2 * (∫ θ, star (S θ (polarVec2D (kNodes r) ψ)) *
            S θ (polarVec2D (kNodes r') ψ) ∂ν -
          star (∫ θ, S θ (polarVec2D (kNodes r) ψ) ∂ν) *
            ∫ θ, S θ (polarVec2D (kNodes r') ψ) ∂ν).re := by
  rw [principalModeKernel_apply]; congr 1
  simp_rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * π)]
  rw [MeasureTheory.integral_integral_swap (integrable_principalMode_pair kNodes ν S hL2 r r')]
  exact integral_congr_ae (Filter.Eventually.of_forall fun ψ ↦
    integral_prod_star_sub_mul_sub ν (hL2_ψ r ψ) (hL2_ψ r' ψ))

/-- Exact mixed directional second-derivative (Hessian) identity for a symmetric quadratic form
`u ↦ uᵀ C u`: the mixed second derivative along `(v₁, v₂)` equals `2 (v₁ᵀ C v₂)`. -/
theorem deriv_deriv_quadForm_eq_two_mul {R : ℕ} (C : Matrix (Fin R) (Fin R) ℝ)
    (hC : C.IsSymm) (u v₁ v₂ : Fin R → ℝ) :
    deriv (fun s : ℝ ↦ deriv (fun t : ℝ ↦
        dotProduct (u + s • v₁ + t • v₂) (C *ᵥ (u + s • v₁ + t • v₂))) 0) 0 =
      2 * dotProduct v₁ (C *ᵥ v₂) := by
  have hsymm : ∀ x y : Fin R → ℝ, dotProduct x (C *ᵥ y) = dotProduct y (C *ᵥ x) := fun x y ↦ by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hC.eq, dotProduct_comm]
  have hexp : ∀ s t : ℝ,
      dotProduct (u + s • v₁ + t • v₂) (C *ᵥ (u + s • v₁ + t • v₂)) =
        dotProduct (u + s • v₁) (C *ᵥ (u + s • v₁)) +
          t * (2 * dotProduct (u + s • v₁) (C *ᵥ v₂)) + t ^ 2 * dotProduct v₂ (C *ᵥ v₂) :=
    fun s t ↦ by
      simp only [Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add,
        smul_dotProduct, dotProduct_smul, smul_eq_mul]
      rw [hsymm v₂ u, hsymm v₂ v₁]; ring
  have hinner : ∀ s : ℝ, deriv (fun t : ℝ ↦
      dotProduct (u + s • v₁ + t • v₂) (C *ᵥ (u + s • v₁ + t • v₂))) 0 =
      2 * dotProduct u (C *ᵥ v₂) + s * (2 * dotProduct v₁ (C *ᵥ v₂)) := fun s ↦ by
    simp_rw [hexp s]
    let c₀ : ℝ := dotProduct (u + s • v₁) (C *ᵥ (u + s • v₁))
    let c₁ : ℝ := 2 * dotProduct (u + s • v₁) (C *ᵥ v₂)
    let c₂ : ℝ := dotProduct v₂ (C *ᵥ v₂)
    have hd : HasDerivAt (fun t : ℝ ↦ c₀ + t * c₁ + t ^ 2 * c₂)
        (0 + 1 * c₁ + ((2 : ℕ) : ℝ) * (0 : ℝ) ^ (2 - 1) * c₂) 0 :=
      ((hasDerivAt_const (0 : ℝ) c₀).add ((hasDerivAt_id (0 : ℝ)).mul_const c₁)).add
        ((hasDerivAt_pow 2 (0 : ℝ)).mul_const c₂)
    refine hd.deriv.trans ?_
    dsimp only [c₁]
    simp only [add_dotProduct, smul_dotProduct, smul_eq_mul]
    ring
  simp_rw [hinner]
  let d₀ : ℝ := 2 * dotProduct u (C *ᵥ v₂)
  let d₁ : ℝ := 2 * dotProduct v₁ (C *ᵥ v₂)
  have hd2 : HasDerivAt (fun s : ℝ ↦ d₀ + s * d₁) (0 + 1 * d₁) 0 :=
    (hasDerivAt_const (0 : ℝ) d₀).add ((hasDerivAt_id (0 : ℝ)).mul_const d₁)
  refine hd2.deriv.trans ?_
  dsimp only [d₁]; ring

private lemma quadForm_eq_sum_eigenvalues_mul_sq {R : ℕ} {C : Matrix (Fin R) (Fin R) ℝ}
    (hC : C.IsHermitian) (v : EuclideanSpace ℝ (Fin R)) :
    dotProduct v.ofLp (C *ᵥ v.ofLp) =
      ∑ i : Fin R, hC.eigenvalues i * ⟪hC.eigenvectorBasis i, v⟫_ℝ ^ 2 := by
  let b := hC.eigenvectorBasis
  have hv_ofLp : v.ofLp = ∑ i : Fin R, ⟪b i, v⟫_ℝ • (b i).ofLp := by
    ext r
    simpa using congrArg (fun x : EuclideanSpace ℝ (Fin R) ↦ x.ofLp r) (b.sum_repr' v).symm
  have hCv : C *ᵥ v.ofLp = ∑ j : Fin R, (hC.eigenvalues j * ⟪b j, v⟫_ℝ) • (b j).ofLp := by
    rw [hv_ofLp, Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.mulVec_smul, hC.mulVec_eigenvectorBasis j, smul_smul, mul_comm]
  rw [hCv, hv_ofLp, sum_dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [dotProduct_sum, Finset.sum_eq_single i]
  · rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    have hnorm : dotProduct (b i).ofLp (b i).ofLp = 1 := by
      have h := real_inner_self_eq_norm_sq (b i)
      rw [b.orthonormal.1 i, one_pow, PiLp.inner_apply] at h
      simpa only [dotProduct, RCLike.inner_apply, conj_trivial, mul_comm] using h
    rw [hnorm]; ring
  · intro j _ hji
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    have horth : dotProduct (b i).ofLp (b j).ofLp = 0 := by
      simpa [PiLp.inner_apply, dotProduct, mul_comm] using b.orthonormal.2 (Ne.symm hji)
    rw [horth]; ring
  · intro hi; exact absurd (Finset.mem_univ i) hi

private lemma sum_sq_inner_eigenvectorBasis {R : ℕ} {C : Matrix (Fin R) (Fin R) ℝ}
    (hC : C.IsHermitian) (v : EuclideanSpace ℝ (Fin R)) :
    ∑ i : Fin R, ⟪hC.eigenvectorBasis i, v⟫_ℝ ^ 2 = ‖v‖ ^ 2 := by
  let b := hC.eigenvectorBasis
  calc
    ∑ i : Fin R, ⟪b i, v⟫_ℝ ^ 2 = ⟪∑ i : Fin R, ⟪b i, v⟫_ℝ • b i, v⟫_ℝ := by
      rw [sum_inner]; exact Finset.sum_congr rfl fun i _ ↦ by rw [real_inner_smul_left, sq]
    _ = ⟪v, v⟫_ℝ := by rw [b.sum_repr' v]
    _ = ‖v‖ ^ 2 := real_inner_self_eq_norm_sq v

/-- Rayleigh–Ritz dominant eigenvector theorem: for `R ≥ 1` and real symmetric `C`, there exists
a unit eigenvector `u_max` whose eigenvalue `lam_max` equals `u_maxᵀ C u_max` and the unit-sphere
Rayleigh supremum. -/
theorem exists_unit_eigenvector_rayleigh_sSup {R : ℕ} [NeZero R]
    (C : Matrix (Fin R) (Fin R) ℝ) (hC : C.IsHermitian) :
    ∃ (u_max : EuclideanSpace ℝ (Fin R)) (lam_max : ℝ),
      ‖u_max‖ = 1 ∧ C *ᵥ u_max.ofLp = lam_max • u_max.ofLp ∧
        dotProduct u_max.ofLp (C *ᵥ u_max.ofLp) = lam_max ∧
        sSup { dotProduct u.ofLp (C *ᵥ u.ofLp) |
          (u : EuclideanSpace ℝ (Fin R)) (_ : ‖u‖ = 1) } = lam_max := by
  obtain ⟨i_max, _, hi_max⟩ :=
    Finset.exists_max_image Finset.univ hC.eigenvalues Finset.univ_nonempty
  refine ⟨hC.eigenvectorBasis i_max, hC.eigenvalues i_max,
    hC.eigenvectorBasis.orthonormal.1 i_max, hC.mulVec_eigenvectorBasis i_max,
    by simpa using (hC.eigenvalues_eq i_max).symm, ?_⟩
  refine IsGreatest.csSup_eq ⟨⟨hC.eigenvectorBasis i_max, hC.eigenvectorBasis.orthonormal.1 i_max,
      by simpa using (hC.eigenvalues_eq i_max).symm⟩, ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  rw [quadForm_eq_sum_eigenvalues_mul_sq hC u]
  calc
    ∑ i : Fin R, hC.eigenvalues i * ⟪hC.eigenvectorBasis i, u⟫_ℝ ^ 2 ≤
        ∑ i : Fin R, hC.eigenvalues i_max * ⟪hC.eigenvectorBasis i, u⟫_ℝ ^ 2 :=
      Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_right (hi_max i (Finset.mem_univ i)) (sq_nonneg _)
    _ = hC.eigenvalues i_max * ∑ i : Fin R, ⟪hC.eigenvectorBasis i, u⟫_ℝ ^ 2 :=
      (Finset.mul_sum _ _ _).symm
    _ = hC.eigenvalues i_max := by rw [sum_sq_inner_eigenvectorBasis hC u, hu, one_pow, mul_one]

/-- Multi-mode Rayleigh sum: for `H` unit eigenvectors of `C` arranged as columns of `U`, the sum
of column Rayleigh objectives equals the sum of their eigenvalues. -/
theorem sum_rayleigh_orthonormal_eigenvectors {R H : ℕ} (C : Matrix (Fin R) (Fin R) ℝ)
    (U : Matrix (Fin R) (Fin H) ℝ) (eig : Fin H → ℝ)
    (hunit : ∀ h : Fin H, dotProduct (fun r ↦ U r h) (fun r ↦ U r h) = 1)
    (heig : ∀ h : Fin H, C *ᵥ (fun r ↦ U r h) = eig h • (fun r ↦ U r h)) :
    ∑ h : Fin H, dotProduct (fun r ↦ U r h) (C *ᵥ (fun r ↦ U r h)) = ∑ h : Fin H, eig h :=
  Finset.sum_congr rfl fun h _ ↦ by rw [heig h, dotProduct_smul, hunit h, smul_eq_mul, mul_one]

/-- Tolerance truncation bound: if every eigenvalue outside a retained set `S` satisfies
`|λ_i| ≤ ε_tol * lam₀`, then on the orthogonal complement of `S` the residual Rayleigh energy is
bounded by `ε_tol * lam₀ * ‖v‖²`. -/
theorem abs_quadForm_le_of_tail_eigenvalues {R : ℕ} (C : Matrix (Fin R) (Fin R) ℝ)
    (hC : C.IsHermitian) (S : Finset (Fin R)) (ε_tol lam₀ : ℝ)
    (htail : ∀ i : Fin R, i ∉ S → |hC.eigenvalues i| ≤ ε_tol * lam₀)
    (v : EuclideanSpace ℝ (Fin R)) (horth : ∀ i ∈ S, ⟪hC.eigenvectorBasis i, v⟫_ℝ = 0) :
    |dotProduct v.ofLp (C *ᵥ v.ofLp)| ≤ ε_tol * lam₀ * ‖v‖ ^ 2 := by
  rw [quadForm_eq_sum_eigenvalues_mul_sq hC v]
  calc
    |∑ i : Fin R, hC.eigenvalues i * ⟪hC.eigenvectorBasis i, v⟫_ℝ ^ 2| ≤
        ∑ i : Fin R, |hC.eigenvalues i * ⟪hC.eigenvectorBasis i, v⟫_ℝ ^ 2| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin R, (ε_tol * lam₀) * ⟪hC.eigenvectorBasis i, v⟫_ℝ ^ 2 := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      by_cases hi : i ∈ S
      · simp [horth i hi]
      · rw [abs_mul, abs_of_nonneg (sq_nonneg ⟪hC.eigenvectorBasis i, v⟫_ℝ)]
        exact mul_le_mul_of_nonneg_right (htail i hi) (sq_nonneg _)
    _ = ε_tol * lam₀ * ‖v‖ ^ 2 := by
      rw [← Finset.mul_sum, sum_sq_inner_eigenvectorBasis hC v]

/-- Fourier–Bessel representation `[Uᵀ bA](h, q)` of `principalImageModes`. -/
theorem principalImageModes_fourier_eq {R H : ℕ} (w kNodes : Fin R → ℝ) (dpsi : ℝ)
    (U : Matrix (Fin R) (Fin H) ℝ) (fA : EuclideanSpace ℝ (Fin 2) → ℂ)
    (hfA : ∀ r : Fin R, Continuous fun ψ : ℝ ↦ fA (polarVec2D (kNodes r) ψ))
    (h : Fin H) (q : ℤ) :
    (2 * (π : ℂ))⁻¹ * ∫ ψ in (0 : ℝ)..(2 * π),
        principalImageModes w kNodes dpsi U fA h ψ *
          Complex.exp (-Complex.I * (q : ℂ) * (ψ : ℂ)) =
      ∑ r : Fin R, ((U r h * Real.sqrt (w r * dpsi) : ℝ) : ℂ) * fbCoeff2D fA q (kNodes r) := by
  have hint : ∀ r : Fin R, IntervalIntegrable (fun ψ : ℝ ↦
      (((U r h * Real.sqrt (w r * dpsi) : ℝ) : ℂ) * fA (polarVec2D (kNodes r) ψ)) *
        Complex.exp (-Complex.I * (q : ℂ) * (ψ : ℂ))) volume 0 (2 * π) := fun r ↦
    ((continuous_const.mul (hfA r)).mul
      (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal))).intervalIntegrable 0 (2 * π)
  simp_rw [principalImageModes_apply, principalImageRing_apply, Finset.sum_mul]
  rw [intervalIntegral.integral_finsetSum fun r _ ↦ hint r, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hpull : (fun ψ : ℝ ↦
      (((U r h * Real.sqrt (w r * dpsi) : ℝ) : ℂ) * fA (polarVec2D (kNodes r) ψ)) *
        Complex.exp (-Complex.I * (q : ℂ) * (ψ : ℂ))) =
      fun ψ : ℝ ↦ ((U r h * Real.sqrt (w r * dpsi) : ℝ) : ℂ) *
        (fA (polarVec2D (kNodes r) ψ) * Complex.exp (-Complex.I * (q : ℂ) * (ψ : ℂ))) := by
    ext ψ; ring
  rw [hpull, intervalIntegral.integral_const_mul, MeasureTheory.fbCoeff2D_def]; ring

/-- Joint continuity of `SphericalHarmonic.sphericalHarmonic l m` in `(φ, θ) : ℝ × ℝ`. -/
theorem continuous_sphericalHarmonic_pair (l : ℕ) (m : ℤ) :
    Continuous fun p : ℝ × ℝ ↦ SphericalHarmonic.sphericalHarmonic l m p.1 p.2 := by
  have hfac : ∀ p : ℝ × ℝ, SphericalHarmonic.sphericalHarmonic l m p.1 p.2 =
      SphericalHarmonic.sphericalHarmonic l m 0 p.2 *
        Complex.exp (Complex.I * (m : ℂ) * (p.1 : ℂ)) := fun p ↦ by
    rw [SphericalHarmonic.sphericalHarmonic_def l m p.1 p.2,
      SphericalHarmonic.sphericalHarmonic_def l m 0 p.2]; simp
  rw [funext hfac]
  exact ((SphericalHarmonic.continuous_sphericalHarmonic_phi l m 0).comp continuous_snd).mul
    (Complex.continuous_exp.comp
      (continuous_const.mul (Complex.continuous_ofReal.comp continuous_fst)))

private lemma intervalIntegrable_sum_fn {ι E : Type*} [NormedAddCommGroup E]
    (s : Finset ι) {f : ι → ℝ → E} {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun x : ℝ ↦ ∑ i ∈ s, f i x) volume a b := by
  have hs := IntervalIntegrable.sum s hf
  rwa [show (∑ i ∈ s, f i) = fun x : ℝ ↦ ∑ i ∈ s, f i x by ext x; simp] at hs

/-- Sesquilinearity of `SphericalHarmonic.sphericalInner` over finite linear combinations of
jointly continuous angular functions. -/
theorem sphericalInner_sum_sum {ι κ : Type*} (s : Finset ι) (t : Finset κ)
    (a : ι → ℂ) (b : κ → ℂ) (u : ι → ℝ → ℝ → ℂ) (v : κ → ℝ → ℝ → ℂ)
    (hu : ∀ i ∈ s, Continuous fun p : ℝ × ℝ ↦ u i p.1 p.2)
    (hv : ∀ j ∈ t, Continuous fun p : ℝ × ℝ ↦ v j p.1 p.2) :
    SphericalHarmonic.sphericalInner
        (fun φ θ ↦ ∑ i ∈ s, a i * u i φ θ) (fun φ θ ↦ ∑ j ∈ t, b j * v j φ θ) =
      ∑ i ∈ s, ∑ j ∈ t, a i * star (b j) * SphericalHarmonic.sphericalInner (u i) (v j) := by
  have hprod : ∀ i ∈ s, ∀ j ∈ t, Continuous fun p : ℝ × ℝ ↦
      a i * star (b j) * (u i p.1 p.2 * star (v j p.1 p.2)) := fun i hi j hj ↦
    continuous_const.mul ((hu i hi).mul (hv j hj).star)
  have hθ : ∀ i ∈ s, ∀ j ∈ t, Continuous fun θ : ℝ ↦
      ∫ φ in (0 : ℝ)..(2 * π), a i * star (b j) * (u i φ θ * star (v j φ θ)) := fun i hi j hj ↦
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun θ φ ↦ a i * star (b j) * (u i φ θ * star (v j φ θ)))
      ((hprod i hi j hj).comp (continuous_snd.prodMk continuous_fst)) 0 (2 * π)
  rw [SphericalHarmonic.sphericalInner_def]
  have hinner : ∀ θ : ℝ,
      (∫ φ in (0 : ℝ)..(2 * π), (∑ i ∈ s, a i * u i φ θ) * star (∑ j ∈ t, b j * v j φ θ)) *
          (Real.sin θ : ℂ) =
        ∑ i ∈ s, ∑ j ∈ t, (∫ φ in (0 : ℝ)..(2 * π),
            a i * star (b j) * (u i φ θ * star (v j φ θ))) * (Real.sin θ : ℂ) := fun θ ↦ by
    have hexp : ∀ φ : ℝ, (∑ i ∈ s, a i * u i φ θ) * star (∑ j ∈ t, b j * v j φ θ) =
        ∑ i ∈ s, ∑ j ∈ t, a i * star (b j) * (u i φ θ * star (v j φ θ)) := fun φ ↦ by
      rw [star_sum, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [star_mul']; ring
    have hi_int : ∀ i ∈ s, ∀ j ∈ t, IntervalIntegrable
        (fun φ : ℝ ↦ a i * star (b j) * (u i φ θ * star (v j φ θ))) volume 0 (2 * π) :=
      fun i hi j hj ↦
        (show Continuous fun φ : ℝ ↦ a i * star (b j) * (u i φ θ * star (v j φ θ)) from
          (hprod i hi j hj).comp (continuous_id.prodMk continuous_const)).intervalIntegrable
          0 (2 * π)
    simp_rw [hexp]
    rw [intervalIntegral.integral_finsetSum fun i hi ↦
        intervalIntegrable_sum_fn t fun j hj ↦ hi_int i hi j hj, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [intervalIntegral.integral_finsetSum fun j hj ↦ hi_int i hi j hj, Finset.sum_mul]
  have ho_int : ∀ i ∈ s, ∀ j ∈ t, IntervalIntegrable
      (fun θ : ℝ ↦ (∫ φ in (0 : ℝ)..(2 * π),
        a i * star (b j) * (u i φ θ * star (v j φ θ))) * (Real.sin θ : ℂ)) volume 0 π :=
    fun i hi j hj ↦
      (show Continuous fun θ : ℝ ↦ (∫ φ in (0 : ℝ)..(2 * π),
          a i * star (b j) * (u i φ θ * star (v j φ θ))) * (Real.sin θ : ℂ) from
        (hθ i hi j hj).mul
          (Complex.continuous_ofReal.comp Real.continuous_sin)).intervalIntegrable 0 π
  simp_rw [hinner]
  rw [intervalIntegral.integral_finsetSum fun i hi ↦
      intervalIntegrable_sum_fn t fun j hj ↦ ho_int i hi j hj]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [intervalIntegral.integral_finsetSum fun j hj ↦ ho_int i hi j hj]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp_rw [intervalIntegral.integral_const_mul, mul_assoc, intervalIntegral.integral_const_mul,
    SphericalHarmonic.sphericalInner_def]

/-- Spherical-harmonic representation `[Uᵀ sF](h; l, m)` of `principalVolumeModes`. -/
theorem principalVolumeModes_sphericalHarmonic_eq {R H : ℕ} (w kNodes : Fin R → ℝ) (dpsi : ℝ)
    (U : Matrix (Fin R) (Fin H) ℝ) (fF : EuclideanSpace ℝ (Fin 3) → ℂ)
    (hfF : Continuous fF) (h : Fin H) (l : ℕ) (m : ℤ) :
    SphericalHarmonic.sphericalInner
        (fun φ θ ↦ principalVolumeModes w kNodes dpsi U fF h
          (SphericalHarmonic.sphereParamSphere φ (π / 2 - θ)))
        (SphericalHarmonic.sphericalHarmonic l m) =
      ∑ r : Fin R, ((U r h * Real.sqrt (w r * dpsi) : ℝ) : ℂ) *
        SphericalHarmonic.sphericalInner
          (fun φ θ ↦ fF (kNodes r • SphericalHarmonic.sphereParam φ (π / 2 - θ)))
          (SphericalHarmonic.sphericalHarmonic l m) := by
  have hcolat : ∀ r : Fin R, Continuous fun p : ℝ × ℝ ↦
      fF (kNodes r • SphericalHarmonic.sphereParam p.1 (π / 2 - p.2)) := fun r ↦ by
    have hsm : Continuous fun x : EuclideanSpace ℝ (Fin 3) ↦ kNodes r • x :=
      (continuous_const : Continuous fun _ : EuclideanSpace ℝ (Fin 3) ↦ kNodes r).smul continuous_id
    exact hfF.comp (hsm.comp (SphericalHarmonic.continuous_sphereParam.comp
      (continuous_fst.prodMk (continuous_const.sub continuous_snd))))
  have heq := sphericalInner_sum_sum (s := (Finset.univ : Finset (Fin R)))
    (t := ({()} : Finset Unit))
    (a := fun r ↦ ((U r h * Real.sqrt (w r * dpsi) : ℝ) : ℂ)) (b := fun _ ↦ (1 : ℂ))
    (u := fun r φ θ ↦ fF (kNodes r • SphericalHarmonic.sphereParam φ (π / 2 - θ)))
    (v := fun _ ↦ SphericalHarmonic.sphericalHarmonic l m)
    (fun r _ ↦ hcolat r) (fun _ _ ↦ continuous_sphericalHarmonic_pair l m)
  simpa [principalVolumeModes_apply, principalVolumeShell_apply,
    SphericalHarmonic.coe_sphereParamSphere] using heq

/-- Uniform probability measure `(N_A)⁻¹ • Measure.count` on `Fin N_A` for `N_A ≥ 1`. -/
theorem isProbabilityMeasure_uniformFin (NA : ℕ) [NeZero NA] :
    IsProbabilityMeasure (((NA : ℝ≥0∞)⁻¹ • Measure.count : Measure (Fin NA))) := by
  refine ⟨?_⟩
  rw [smul_apply, smul_eq_mul, Measure.count_univ, ENat.card_eq_coe_fintype_card, Fintype.card_fin]
  change (NA : ℝ≥0∞)⁻¹ * (NA : ℝ≥0∞) = 1
  exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr (NeZero.ne NA)) (ENNReal.natCast_ne_top NA)

/-- Bochner integral over `(N_A)⁻¹ • Measure.count` on `Fin N_A` equals the empirical average. -/
theorem integral_uniformFin {NA : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (g : Fin NA → E) :
    ∫ j : Fin NA, g j ∂((NA : ℝ≥0∞)⁻¹ • Measure.count) = (NA : ℝ)⁻¹ • ∑ j : Fin NA, g j := by
  rw [integral_smul_measure, MeasureTheory.integral_count, ENNReal.toReal_inv,
    ENNReal.toReal_natCast]

end Papers.arxiv_2209_06420
