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

public import Papers.arxiv_2209_06420.PrincipalModeTheory
public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Connection

import Mathlib.MeasureTheory.Group.Integral
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Estimated Principal-Mode Analytical Kernel and Heterogeneous-CTF Refinement

This module formalizes the analytical estimated principal-mode kernel (Appendix A.15, Eqs. 44–47)
of Rangan and Greengard (`arXiv:2209.06420v2`) on canonical `Mathlib`, `TauCeti`, and
`PaperLib` carriers, proved under standard Lean axioms:

* **Modified Bessel $I_{\pm 1/2}$ simplification and Gaussian displacement expectations**:
  closed-form reduction `transFactorMinusBessel_eq_exp` of `transFactorMinusBessel` via
  `Real.besselI_neg_one_half` and `Real.besselI_one_half`, and 2D isotropic Gaussian characteristic
  expectations `integral_fourierShiftPhase_polarVec2D_isotropicShiftMeasure` and
  `integral_exp_neg_inner_sub_polarVec2D_isotropicShiftMeasure` on `isotropicShiftMeasure`.
* **Exact $SO(3)$ Haar + Gaussian + empirical-CTF evaluation and heterogeneous-CTF
  counterexamples**: exact evaluation `principalModeCost_estimated_eq_quadForm_exact` via
  `estimatedPrincipalKernelExact`, homogeneous-CTF reduction
  `estimatedPrincipalKernelExact_eq_dpsi_smul_eq44_of_uniform_ctf` to
  `estimatedPrincipalKernelEq44`, and genuine-carrier counterexamples for heterogeneous micrograph
  CTFs (`eq44_heterogeneous_ctf_counterexample`, `eq44_opposite_ctf_pos_shift_counterexample`).

## Main declarations

* `Papers.arxiv_2209_06420.transFactorPlus`, `Papers.arxiv_2209_06420.transFactorMinusBessel`,
  `Papers.arxiv_2209_06420.transFactorMinusBessel_eq_exp`
* `Papers.arxiv_2209_06420.isotropicShiftMeasure`,
  `Papers.arxiv_2209_06420.estimatedParamMeasure`
* `Papers.arxiv_2209_06420.estimatedPrincipalKernelExact`,
  `Papers.arxiv_2209_06420.estimatedPrincipalKernelEq44`,
  `Papers.arxiv_2209_06420.principalModeCost_estimated_eq_quadForm_exact`,
  `Papers.arxiv_2209_06420.estimatedPrincipalKernelExact_eq_dpsi_smul_eq44_of_uniform_ctf`
* `Papers.arxiv_2209_06420.eq44_heterogeneous_ctf_counterexample`,
  `Papers.arxiv_2209_06420.eq44_opposite_ctf_pos_shift_counterexample`

## Source correspondence

* `main.tex` (`arXiv:2209.06420v2`), Appendix A.15
  (`\label{eq_template_cost_with_translations}`, Eqs. 44–47, lines 1682–1722):
  `transFactorPlus`, `transFactorMinusBessel`, `transFactorMinus`,
  `transFactorMinusBessel_eq_exp`, `isotropicShiftMeasure`,
  `integral_fourierShiftPhase_polarVec2D_isotropicShiftMeasure`,
  `integral_exp_neg_inner_sub_polarVec2D_isotropicShiftMeasure`, `empiricalCtfWeight`,
  `estimatedParamMeasure`, `estimatedPrincipalKernelExact`, `estimatedPrincipalKernelEq44`,
  `principalModeCost_estimated_eq_quadForm_exact`,
  `estimatedPrincipalKernelExact_eq_dpsi_smul_eq44_of_uniform_ctf`.

## Formalization notes

* In `arXiv:2209.06420v2`, Appendix A.15 (`\label{eq_template_cost_with_translations}`,
  lines 1689–1712), the first term of the estimated principal-mode kernel uses the squared mean
  CTF weight $\sqrt{W_r W_{r'}}$ with
  $\sqrt{W_r} = \frac{\sqrt{w_r}}{N_A}\sum_j \mathrm{CTF}_j(k_r)$ rather than the empirical
  second moment $\frac{\sqrt{w_r w_{r'}}}{N_A}\sum_j \mathrm{CTF}_j(k_r)\mathrm{CTF}_j(k_{r'})$.
  For heterogeneous micrograph CTFs, `eq44_heterogeneous_ctf_counterexample` and
  `eq44_opposite_ctf_pos_shift_counterexample` refute proportionality to
  `estimatedPrincipalKernelEq44`, `principalModeCost_estimated_eq_quadForm_exact` gives the exact
  formula, and `estimatedPrincipalKernelExact_eq_dpsi_smul_eq44_of_uniform_ctf` recovers the
  homogeneous-CTF reduction.
-/

public section

noncomputable section

namespace Papers.arxiv_2209_06420

open MeasureTheory Metric Set ProbabilityTheory PaperLib
open scoped ComplexConjugate InnerProductSpace Real ENNReal NNReal Matrix

/-- Positive-sign displacement attenuation factor
`E⁺(k₁, k₂) = exp(-(σ_δ² / 2)(k₁² + k₂²)) exp(k₁ k₂ σ_δ²)`. -/
def transFactorPlus (σδ k₁ k₂ : ℝ) : ℝ :=
  Real.exp (-(σδ ^ 2 / 2) * (k₁ ^ 2 + k₂ ^ 2)) * Real.exp (k₁ * k₂ * σδ ^ 2)

/-- Unapplied function-level expansion of `transFactorPlus`. -/
theorem transFactorPlus_def (σδ : ℝ) :
    transFactorPlus σδ = fun k₁ k₂ ↦
      Real.exp (-(σδ ^ 2 / 2) * (k₁ ^ 2 + k₂ ^ 2)) * Real.exp (k₁ * k₂ * σδ ^ 2) := by rfl

/-- Pointwise evaluation of `transFactorPlus`. -/
@[simp, grind =]
theorem transFactorPlus_apply (σδ k₁ k₂ : ℝ) :
    transFactorPlus σδ k₁ k₂ =
      Real.exp (-(σδ ^ 2 / 2) * (k₁ ^ 2 + k₂ ^ 2)) * Real.exp (k₁ * k₂ * σδ ^ 2) := by rfl

/-- Gaussian difference-square completion `E⁺(k₁, k₂) = exp(-(σ_δ² / 2)(k₁ - k₂)²)`. -/
theorem transFactorPlus_eq_exp_sub_sq (σδ k₁ k₂ : ℝ) :
    transFactorPlus σδ k₁ k₂ = Real.exp (-(σδ ^ 2 / 2) * (k₁ - k₂) ^ 2) := by
  rw [transFactorPlus_apply, ← Real.exp_add]; congr 1; ring

/-- Modified-Bessel expression `E⁻(k) = k̃ √(π/2) exp(-k̃²)(I_{-1/2}(k̃²) - I_{1/2}(k̃²))` with
`k̃ = k σ_δ / 2`. -/
def transFactorMinusBessel (σδ k : ℝ) : ℝ :=
  let kt := k * σδ / 2
  kt * Real.sqrt (π / 2) * Real.exp (-(kt ^ 2)) *
    (Real.besselI (-1 / 2) (kt ^ 2) - Real.besselI (1 / 2) (kt ^ 2))

/-- Unapplied function-level expansion of `transFactorMinusBessel`. -/
theorem transFactorMinusBessel_def (σδ : ℝ) :
    transFactorMinusBessel σδ = fun k ↦
      let kt := k * σδ / 2
      kt * Real.sqrt (π / 2) * Real.exp (-(kt ^ 2)) *
        (Real.besselI (-1 / 2) (kt ^ 2) - Real.besselI (1 / 2) (kt ^ 2)) := by rfl

/-- Pointwise evaluation of `transFactorMinusBessel`. -/
@[simp, grind =]
theorem transFactorMinusBessel_apply (σδ k : ℝ) :
    transFactorMinusBessel σδ k =
      (k * σδ / 2) * Real.sqrt (π / 2) * Real.exp (-((k * σδ / 2) ^ 2)) *
        (Real.besselI (-1 / 2) ((k * σδ / 2) ^ 2) -
          Real.besselI (1 / 2) ((k * σδ / 2) ^ 2)) := by rfl

/-- Smooth Gaussian characteristic factor `exp(-(σ_δ² k²) / 2)` extending `transFactorMinusBessel`
across `k σ_δ = 0`. -/
def transFactorMinus (σδ k : ℝ) : ℝ :=
  Real.exp (-(σδ ^ 2 * k ^ 2) / 2)

/-- Unapplied function-level expansion of `transFactorMinus`. -/
theorem transFactorMinus_def (σδ : ℝ) :
    transFactorMinus σδ = fun k ↦ Real.exp (-(σδ ^ 2 * k ^ 2) / 2) := by rfl

/-- Pointwise evaluation of `transFactorMinus`. -/
@[simp, grind =]
theorem transFactorMinus_apply (σδ k : ℝ) :
    transFactorMinus σδ k = Real.exp (-(σδ ^ 2 * k ^ 2) / 2) := by rfl

/-- Exact simplification of `transFactorMinusBessel σδ k` to `exp(-(σ_δ² k²) / 2)` for
`0 < k * σδ`. -/
theorem transFactorMinusBessel_eq_exp {σδ k : ℝ} (hk : 0 < k * σδ) :
    transFactorMinusBessel σδ k = Real.exp (-(σδ ^ 2 * k ^ 2) / 2) := by
  let kt := k * σδ / 2
  have hkt : 0 < kt := by dsimp [kt]; linarith
  have hx : 0 < kt ^ 2 := sq_pos_of_pos hkt
  rw [transFactorMinusBessel_apply]
  change kt * Real.sqrt (π / 2) * Real.exp (-(kt ^ 2)) *
      (Real.besselI (-1 / 2) (kt ^ 2) - Real.besselI (1 / 2) (kt ^ 2)) = _
  rw [Real.besselI_neg_one_half hx, Real.besselI_one_half hx, ← mul_sub]
  have hcs : Real.cosh (kt ^ 2) - Real.sinh (kt ^ 2) = Real.exp (-(kt ^ 2)) := by
    rw [Real.cosh_eq, Real.sinh_eq]; ring
  have hrad : kt * Real.sqrt (π / 2) * Real.sqrt (2 / (π * kt ^ 2)) = 1 := by
    nth_rw 1 [(Real.sqrt_sq hkt.le).symm]
    rw [← Real.sqrt_mul (sq_nonneg kt),
      ← Real.sqrt_mul (mul_nonneg (sq_nonneg kt) (by positivity))]
    have hne : π * kt ^ 2 ≠ 0 := mul_ne_zero Real.pi_ne_zero hx.ne'
    have hprod : kt ^ 2 * (π / 2) * (2 / (π * kt ^ 2)) = 1 := by field_simp [hne]
    rw [hprod, Real.sqrt_one]
  calc
    kt * Real.sqrt (π / 2) * Real.exp (-(kt ^ 2)) *
        (Real.sqrt (2 / (π * kt ^ 2)) * (Real.cosh (kt ^ 2) - Real.sinh (kt ^ 2))) =
        (kt * Real.sqrt (π / 2) * Real.sqrt (2 / (π * kt ^ 2))) *
          (Real.exp (-(kt ^ 2)) * (Real.cosh (kt ^ 2) - Real.sinh (kt ^ 2))) := by ring
    _ = Real.exp (-(σδ ^ 2 * k ^ 2) / 2) := by
      rw [hrad, hcs, one_mul, ← Real.exp_add]; congr 1; dsimp [kt]; ring

/-- Isotropic 2D Gaussian displacement probability measure `𝒩(0, σ_δ²) ⊗ 𝒩(0, σ_δ²)` on
`ℝ × ℝ`. -/
def isotropicShiftMeasure (σδ : ℝ) : Measure (ℝ × ℝ) :=
  (gaussianReal 0 ⟨σδ ^ 2, sq_nonneg σδ⟩).prod (gaussianReal 0 ⟨σδ ^ 2, sq_nonneg σδ⟩)

/-- Definitional expansion of `isotropicShiftMeasure`. -/
theorem isotropicShiftMeasure_def (σδ : ℝ) :
    isotropicShiftMeasure σδ =
      (gaussianReal 0 ⟨σδ ^ 2, sq_nonneg σδ⟩).prod
        (gaussianReal 0 ⟨σδ ^ 2, sq_nonneg σδ⟩) := by rfl

/-- `isotropicShiftMeasure` is a probability measure on `ℝ × ℝ`. -/
instance instIsProbabilityMeasureIsotropicShiftMeasure (σδ : ℝ) :
    IsProbabilityMeasure (isotropicShiftMeasure σδ) := by
  let _ := instIsProbabilityMeasureGaussianReal 0 ⟨σδ ^ 2, sq_nonneg σδ⟩
  rw [isotropicShiftMeasure_def]; infer_instance

/-- Characteristic-function expectation `∫ exp(i ⟨δ, v⟩) dμ_δ = exp(-(σ_δ² / 2) ‖v‖²)`. -/
theorem integral_exp_inner_isotropicShiftMeasure (σδ : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    ∫ d : ℝ × ℝ, Complex.exp (Complex.I * (⟪WithLp.toLp 2 ![d.1, d.2], v⟫_ℝ : ℂ))
        ∂isotropicShiftMeasure σδ =
      ((Real.exp (-(σδ ^ 2 / 2) * ‖v‖ ^ 2) : ℝ) : ℂ) := by
  let _ := instIsProbabilityMeasureGaussianReal 0 ⟨σδ ^ 2, sq_nonneg σδ⟩
  have h1D : ∀ t : ℝ, ∫ x : ℝ, Complex.exp (((x * t : ℝ) : ℂ) * Complex.I)
        ∂gaussianReal 0 ⟨σδ ^ 2, sq_nonneg σδ⟩ =
        Complex.exp (-((σδ : ℂ) ^ 2 * (t : ℂ) ^ 2 / 2)) := fun t ↦ by
    have hcf := charFun_gaussianReal (μ := 0) (v := ⟨σδ ^ 2, sq_nonneg σδ⟩) t
    rw [MeasureTheory.charFun_apply_real] at hcf
    rw [show (fun x : ℝ ↦ Complex.exp (((x * t : ℝ) : ℂ) * Complex.I)) =
        fun x : ℝ ↦ Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I) by ext x; push_cast; ring_nf]
    refine hcf.trans ?_; congr 1
    change (t : ℂ) * (0 : ℂ) * Complex.I - ((σδ ^ 2 : ℝ) : ℂ) * (t : ℂ) ^ 2 / 2 = _
    push_cast; ring
  have hsplit : (fun d : ℝ × ℝ ↦
      Complex.exp (Complex.I * (⟪WithLp.toLp 2 ![d.1, d.2], v⟫_ℝ : ℂ))) =
      fun d : ℝ × ℝ ↦ Complex.exp (((d.1 * v 0 : ℝ) : ℂ) * Complex.I) *
        Complex.exp (((d.2 * v 1 : ℝ) : ℂ) * Complex.I) := by
    ext d
    have hinner : ⟪WithLp.toLp 2 ![d.1, d.2], v⟫_ℝ = d.1 * v 0 + d.2 * v 1 := by
      simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]
    rw [hinner, ← Complex.exp_add]; congr 1; push_cast; ring
  rw [isotropicShiftMeasure_def, hsplit,
    integral_prod_mul (fun x : ℝ ↦ Complex.exp (((x * v 0 : ℝ) : ℂ) * Complex.I))
      (fun y : ℝ ↦ Complex.exp (((y * v 1 : ℝ) : ℂ) * Complex.I)),
    h1D (v 0), h1D (v 1), ← Complex.exp_add]
  have hnorm : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      Fin.sum_univ_two]
    simp [Real.norm_eq_abs, sq_abs]
  rw [hnorm, Complex.ofReal_exp]; congr 1; push_cast; ring

/-- Single-ring Gaussian shift expectation
`∫ exp(i ⟨δ, polarVec2D k ψ⟩) dμ_δ = exp(-σ_δ² k² / 2)`. -/
theorem integral_fourierShiftPhase_polarVec2D_isotropicShiftMeasure (σδ k ψ : ℝ) :
    ∫ d : ℝ × ℝ, Complex.exp (Complex.I * (⟪WithLp.toLp 2 ![d.1, d.2], polarVec2D k ψ⟫_ℝ : ℂ))
        ∂isotropicShiftMeasure σδ =
      ((Real.exp (-(σδ ^ 2 * k ^ 2) / 2) : ℝ) : ℂ) := by
  rw [integral_exp_inner_isotropicShiftMeasure, MeasureTheory.norm_polarVec2D, sq_abs]
  congr 2; ring

/-- Two-ring Gaussian shift expectation
`∫ exp(-i ⟨δ, polarVec2D k₁ ψ - polarVec2D k₂ ψ⟩) dμ_δ = E⁺(k₁, k₂)`. -/
theorem integral_exp_neg_inner_sub_polarVec2D_isotropicShiftMeasure (σδ k₁ k₂ ψ : ℝ) :
    ∫ d : ℝ × ℝ, Complex.exp (-Complex.I *
          (⟪WithLp.toLp 2 ![d.1, d.2], polarVec2D k₁ ψ - polarVec2D k₂ ψ⟫_ℝ : ℂ))
        ∂isotropicShiftMeasure σδ =
      (transFactorPlus σδ k₁ k₂ : ℂ) := by
  have hrew : (fun d : ℝ × ℝ ↦ Complex.exp (-Complex.I *
        (⟪WithLp.toLp 2 ![d.1, d.2], polarVec2D k₁ ψ - polarVec2D k₂ ψ⟫_ℝ : ℂ))) =
      fun d : ℝ × ℝ ↦ Complex.exp (Complex.I *
        (⟪WithLp.toLp 2 ![d.1, d.2], -(polarVec2D k₁ ψ - polarVec2D k₂ ψ)⟫_ℝ : ℂ)) := by
    ext d; rw [inner_neg_right]; push_cast; ring_nf
  have hsub : polarVec2D k₁ ψ - polarVec2D k₂ ψ = (k₁ - k₂) • polarVec2D 1 ψ := by
    ext i; fin_cases i <;>
      simp [MeasureTheory.polarVec2D_apply_zero, MeasureTheory.polarVec2D_apply_one] <;> ring
  have hnorm : ‖-(polarVec2D k₁ ψ - polarVec2D k₂ ψ)‖ ^ 2 = (k₁ - k₂) ^ 2 := by
    rw [norm_neg, hsub, norm_smul, MeasureTheory.norm_polarVec2D, abs_one, mul_one,
      Real.norm_eq_abs, sq_abs]
  rw [hrew, integral_exp_inner_isotropicShiftMeasure, hnorm, ← transFactorPlus_eq_exp_sub_sq]

/-- Empirical mean CTF weight `(√w_r / N_A) ∑_j CTF_j(k_r)` at radial node `r`. -/
def empiricalCtfWeight {NA R : ℕ} (w : Fin R → ℝ)
    (ctf_rad : Fin NA → Fin R → ℝ) (r : Fin R) : ℝ :=
  Real.sqrt (w r) * (NA : ℝ)⁻¹ * ∑ j : Fin NA, ctf_rad j r

/-- Unapplied function-level expansion of `empiricalCtfWeight`. -/
theorem empiricalCtfWeight_def {NA R : ℕ} (w : Fin R → ℝ) (ctf_rad : Fin NA → Fin R → ℝ) :
    empiricalCtfWeight w ctf_rad =
      fun r ↦ Real.sqrt (w r) * (NA : ℝ)⁻¹ * ∑ j : Fin NA, ctf_rad j r := by rfl

/-- Pointwise evaluation of `empiricalCtfWeight`. -/
@[simp, grind =]
theorem empiricalCtfWeight_apply {NA R : ℕ} (w : Fin R → ℝ)
    (ctf_rad : Fin NA → Fin R → ℝ) (r : Fin R) :
    empiricalCtfWeight w ctf_rad r =
      Real.sqrt (w r) * (NA : ℝ)⁻¹ * ∑ j : Fin NA, ctf_rad j r := by rfl

/-- Joint parameter probability measure `μ_{SO(3)} ⊗ μ_δ ⊗ Unif(Fin N_A)` for the estimated
principal-mode model. -/
def estimatedParamMeasure (NA : ℕ) (σδ : ℝ) :
    Measure ((Matrix.specialOrthogonalGroup (Fin 3) ℝ × (ℝ × ℝ)) × Fin NA) :=
  ((Matrix.SpecialOrthogonalGroup.haarProbMeasure 3).prod (isotropicShiftMeasure σδ)).prod
    ((NA : ℝ≥0∞)⁻¹ • Measure.count)

/-- Definitional expansion of `estimatedParamMeasure`. -/
theorem estimatedParamMeasure_def (NA : ℕ) (σδ : ℝ) :
    estimatedParamMeasure NA σδ =
      ((Matrix.SpecialOrthogonalGroup.haarProbMeasure 3).prod (isotropicShiftMeasure σδ)).prod
        ((NA : ℝ≥0∞)⁻¹ • Measure.count) := by rfl

/-- `estimatedParamMeasure NA σδ` is a probability measure whenever `N_A ≥ 1`. -/
instance instIsProbabilityMeasureEstimatedParamMeasure (NA : ℕ) [NeZero NA] (σδ : ℝ) :
    IsProbabilityMeasure (estimatedParamMeasure NA σδ) := by
  let _ := isProbabilityMeasure_uniformFin NA
  rw [estimatedParamMeasure_def]; infer_instance

/-- Published estimated principal-mode kernel expression using `empiricalCtfWeight` in both
terms. -/
def estimatedPrincipalKernelEq44 {NA R : ℕ} (w kNodes : Fin R → ℝ) (σδ : ℝ)
    (ctf_rad : Fin NA → Fin R → ℝ) (L : ℕ) (sF : Fin R → ℕ → ℤ → ℂ) :
    Matrix (Fin R) (Fin R) ℝ :=
  Matrix.of fun r r' ↦
    empiricalCtfWeight w ctf_rad r * empiricalCtfWeight w ctf_rad r' *
        (∑ l ∈ Finset.range (L + 1), ∑ m ∈ Finset.Icc (-(l : ℤ)) (l : ℤ),
          star (sF r l m) * sF r' l m).re * transFactorPlus σδ (kNodes r) (kNodes r') -
      empiricalCtfWeight w ctf_rad r * empiricalCtfWeight w ctf_rad r' *
        (star (sF r 0 0) * sF r' 0 0).re *
        transFactorMinus σδ (kNodes r) * transFactorMinus σδ (kNodes r')

/-- Entrywise evaluation of `estimatedPrincipalKernelEq44`. -/
@[simp, grind =]
theorem estimatedPrincipalKernelEq44_apply {NA R : ℕ} (w kNodes : Fin R → ℝ) (σδ : ℝ)
    (ctf_rad : Fin NA → Fin R → ℝ) (L : ℕ) (sF : Fin R → ℕ → ℤ → ℂ) (r r' : Fin R) :
    estimatedPrincipalKernelEq44 w kNodes σδ ctf_rad L sF r r' =
      empiricalCtfWeight w ctf_rad r * empiricalCtfWeight w ctf_rad r' *
          (∑ l ∈ Finset.range (L + 1), ∑ m ∈ Finset.Icc (-(l : ℤ)) (l : ℤ),
            star (sF r l m) * sF r' l m).re * transFactorPlus σδ (kNodes r) (kNodes r') -
        empiricalCtfWeight w ctf_rad r * empiricalCtfWeight w ctf_rad r' *
          (star (sF r 0 0) * sF r' 0 0).re *
          transFactorMinus σδ (kNodes r) * transFactorMinus σδ (kNodes r') := by rfl

/-- Exact estimated principal-mode kernel matrix retaining the empirical second-moment CTF weight
`(√(w_r w_{r'}) / N_A) ∑_j CTF_j(k_r) CTF_j(k_{r'})` in the diagonal-draw term. -/
def estimatedPrincipalKernelExact {NA R : ℕ} (w kNodes : Fin R → ℝ) (dpsi σδ : ℝ)
    (ctf_rad : Fin NA → Fin R → ℝ) (L : ℕ) (sF : Fin R → ℕ → ℤ → ℂ) :
    Matrix (Fin R) (Fin R) ℝ :=
  Matrix.of fun r r' ↦
    dpsi * (Real.sqrt (w r * w r') *
          ((NA : ℝ)⁻¹ * ∑ j : Fin NA, ctf_rad j r * ctf_rad j r') *
          (∑ l ∈ Finset.range (L + 1), ∑ m ∈ Finset.Icc (-(l : ℤ)) (l : ℤ),
            star (sF r l m) * sF r' l m).re * transFactorPlus σδ (kNodes r) (kNodes r') -
        empiricalCtfWeight w ctf_rad r * empiricalCtfWeight w ctf_rad r' *
          (star (sF r 0 0) * sF r' 0 0).re *
          transFactorMinus σδ (kNodes r) * transFactorMinus σδ (kNodes r'))

/-- Entrywise evaluation of `estimatedPrincipalKernelExact`. -/
@[simp, grind =]
theorem estimatedPrincipalKernelExact_apply {NA R : ℕ} (w kNodes : Fin R → ℝ) (dpsi σδ : ℝ)
    (ctf_rad : Fin NA → Fin R → ℝ) (L : ℕ) (sF : Fin R → ℕ → ℤ → ℂ) (r r' : Fin R) :
    estimatedPrincipalKernelExact w kNodes dpsi σδ ctf_rad L sF r r' =
      dpsi * (Real.sqrt (w r * w r') *
            ((NA : ℝ)⁻¹ * ∑ j : Fin NA, ctf_rad j r * ctf_rad j r') *
            (∑ l ∈ Finset.range (L + 1), ∑ m ∈ Finset.Icc (-(l : ℤ)) (l : ℤ),
              star (sF r l m) * sF r' l m).re * transFactorPlus σδ (kNodes r) (kNodes r') -
          empiricalCtfWeight w ctf_rad r * empiricalCtfWeight w ctf_rad r' *
            (star (sF r 0 0) * sF r' 0 0).re *
            transFactorMinus σδ (kNodes r) * transFactorMinus σδ (kNodes r')) := by rfl

private lemma integral_haarSO3_actSphere_inv
    (e : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    {g : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℂ} (hg : Continuous g) :
    ∫ R, g (Matrix.SpecialOrthogonalGroup.actSphere R⁻¹ e)
        ∂Matrix.SpecialOrthogonalGroup.haarProbMeasure 3 =
      ((4 * π)⁻¹ : ℝ) • ∫ η : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        g η ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere := by
  let R₀ := Matrix.SpecialOrthogonalGroup.sphereSection 3 (by norm_num) e
  have h1 : ∫ R, g (Matrix.SpecialOrthogonalGroup.actSphere R⁻¹ e)
      ∂Matrix.SpecialOrthogonalGroup.haarProbMeasure 3 =
      ∫ R, g (Matrix.SpecialOrthogonalGroup.actSphere R e)
        ∂Matrix.SpecialOrthogonalGroup.haarProbMeasure 3 :=
    integral_inv_eq_self (fun R ↦ g (Matrix.SpecialOrthogonalGroup.actSphere R e)) _
  have h2 : ∫ R, g (Matrix.SpecialOrthogonalGroup.actSphere R e)
      ∂Matrix.SpecialOrthogonalGroup.haarProbMeasure 3 =
      ∫ R, g (Matrix.SpecialOrthogonalGroup.actSphere R
        (Matrix.SpecialOrthogonalGroup.northPole 3))
        ∂Matrix.SpecialOrthogonalGroup.haarProbMeasure 3 := by
    have hrew : (fun R ↦ g (Matrix.SpecialOrthogonalGroup.actSphere R e)) =
        fun R ↦ g (Matrix.SpecialOrthogonalGroup.actSphere (R * R₀)
          (Matrix.SpecialOrthogonalGroup.northPole 3)) := by
      ext R
      rw [Matrix.SpecialOrthogonalGroup.actSphere_mul,
        Matrix.SpecialOrthogonalGroup.actSphere_sphereSection_northPole]
    rw [hrew]
    exact integral_mul_right_eq_self
      (fun R ↦ g (Matrix.SpecialOrthogonalGroup.actSphere R
        (Matrix.SpecialOrthogonalGroup.northPole 3))) R₀
  have hc_north : Continuous (fun R ↦ g (Matrix.SpecialOrthogonalGroup.actSphere R
      (Matrix.SpecialOrthogonalGroup.northPole 3))) :=
    hg.comp (Matrix.SpecialOrthogonalGroup.continuous_actSphere_left _)
  have hint : Integrable (fun R ↦ g (Matrix.SpecialOrthogonalGroup.actSphere R
      (Matrix.SpecialOrthogonalGroup.northPole 3)))
      (Matrix.SpecialOrthogonalGroup.haarProbMeasure 3) :=
    hc_north.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [h1, h2, Matrix.SpecialOrthogonalGroup.integral_haarProbMeasure_eq_sphere_stabilizer
    (d := 3) (by norm_num) hint]
  simp only [Matrix.SpecialOrthogonalGroup.actSphere_mul,
    Matrix.SpecialOrthogonalGroup.stabilizerEmb_actSphere_northPole (by norm_num : 3 - 1 < 3),
    Matrix.SpecialOrthogonalGroup.actSphere_sphereSection_northPole, integral_const,
    probReal_univ, one_smul]
  rw [TauCeti.Probability.uniformSphereMeasure_def, integral_smul_measure,
    SphericalHarmonic.toSphere_volume_fin_three_univ, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal (by positivity)]

private lemma spherical_expansion_integrals {L : ℕ}
    {f₁ f₂ : EuclideanSpace ℝ (Fin 3) → ℂ} (hf₁ : Continuous f₁) (hf₂ : Continuous f₂)
    {c₁ c₂ : ℕ → ℤ → ℂ}
    (hc₁ : ∀ φ θ, f₁ (SphericalHarmonic.sphereParam φ (π / 2 - θ)) =
      ∑ l ∈ Finset.range (L + 1), ∑ m ∈ Finset.Icc (-(l : ℤ)) (l : ℤ),
        c₁ l m * SphericalHarmonic.sphericalHarmonic l m φ θ)
    (hc₂ : ∀ φ θ, f₂ (SphericalHarmonic.sphereParam φ (π / 2 - θ)) =
      ∑ l ∈ Finset.range (L + 1), ∑ m ∈ Finset.Icc (-(l : ℤ)) (l : ℤ),
        c₂ l m * SphericalHarmonic.sphericalHarmonic l m φ θ) :
    (∫ η : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        star (f₁ (η : EuclideanSpace ℝ (Fin 3))) * f₂ (η : EuclideanSpace ℝ (Fin 3))
          ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere =
      ∑ l ∈ Finset.range (L + 1), ∑ m ∈ Finset.Icc (-(l : ℤ)) (l : ℤ),
        star (c₁ l m) * c₂ l m) ∧
    (∫ η : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        f₁ (η : EuclideanSpace ℝ (Fin 3))
          ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere =
      ((Real.sqrt (4 * π) : ℝ) : ℂ) * c₁ 0 0) := by
  let S : Finset (Σ _ : ℕ, ℤ) :=
    (Finset.range (L + 1)).sigma fun l ↦ Finset.Icc (-(l : ℤ)) (l : ℤ)
  have hS_abs : ∀ p ∈ S, |p.2| ≤ (p.1 : ℤ) := fun p hp ↦ by
    have hm := (Finset.mem_sigma.mp hp).2
    rw [Finset.mem_Icc] at hm; exact abs_le.mpr hm
  have hsum_eq : ∀ (f : EuclideanSpace ℝ (Fin 3) → ℂ) (c : ℕ → ℤ → ℂ),
      (∀ φ θ, f (SphericalHarmonic.sphereParam φ (π / 2 - θ)) =
        ∑ l ∈ Finset.range (L + 1), ∑ m ∈ Finset.Icc (-(l : ℤ)) (l : ℤ),
          c l m * SphericalHarmonic.sphericalHarmonic l m φ θ) →
      (fun φ θ ↦ f (SphericalHarmonic.sphereParam φ (π / 2 - θ))) =
        fun φ θ ↦ ∑ p ∈ S, c p.1 p.2 * SphericalHarmonic.sphericalHarmonic p.1 p.2 φ θ :=
    fun f c hc ↦ funext fun φ ↦ funext fun θ ↦ by rw [hc φ θ, Finset.sum_sigma']
  constructor
  · have hcomm : (fun η : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
        star (f₁ (η : EuclideanSpace ℝ (Fin 3))) * f₂ (η : EuclideanSpace ℝ (Fin 3))) =
        fun η : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
          f₂ (η : EuclideanSpace ℝ (Fin 3)) * star (f₁ (η : EuclideanSpace ℝ (Fin 3))) := by
      ext η; ring
    rw [hcomm, SphericalHarmonic.integral_toSphere_fin_three_mul_star_eq_sphericalInner hf₂ hf₁,
      hsum_eq f₂ c₂ hc₂, hsum_eq f₁ c₁ hc₁,
      sphericalInner_sum_sum S S (fun p ↦ c₂ p.1 p.2) (fun p ↦ c₁ p.1 p.2)
        (fun p ↦ SphericalHarmonic.sphericalHarmonic p.1 p.2)
        (fun p ↦ SphericalHarmonic.sphericalHarmonic p.1 p.2)
        (fun p _ ↦ continuous_sphericalHarmonic_pair p.1 p.2)
        (fun p _ ↦ continuous_sphericalHarmonic_pair p.1 p.2),
      show (∑ l ∈ Finset.range (L + 1), ∑ m ∈ Finset.Icc (-(l : ℤ)) (l : ℤ),
          star (c₁ l m) * c₂ l m) = ∑ p ∈ S, star (c₁ p.1 p.2) * c₂ p.1 p.2 by
        dsimp [S]; rw [Finset.sum_sigma']]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [Finset.sum_eq_single p]
    · rw [SphericalHarmonic.sphericalInner_sphericalHarmonic (hS_abs p hp) (hS_abs p hp)]
      simp [mul_comm]
    · intro q hq hne
      have hpq : (p.1, p.2) ≠ (q.1, q.2) := fun h ↦ hne (Sigma.ext (Prod.mk.inj h).1.symm
        (heq_of_eq (Prod.mk.inj h).2.symm))
      rw [SphericalHarmonic.sphericalInner_sphericalHarmonic (hS_abs p hp) (hS_abs q hq)]
      simp [hpq]
    · intro hnp; exact absurd hp hnp
  · let y₀ : ℂ := ((Real.sqrt (1 / (4 * π)) : ℝ) : ℂ)
    have hY00 : ∀ φ θ, SphericalHarmonic.sphericalHarmonic 0 0 φ θ = y₀ := fun φ θ ↦ by
      simp [y₀, Polynomial.legendre_zero]
    have hmul1 : ((Real.sqrt (4 * π) : ℝ) : ℂ) * star y₀ = 1 := by
      rw [show star y₀ = y₀ by simp [y₀], ← Complex.ofReal_mul, ← Real.sqrt_mul (by positivity)]
      have hne : (4 * π : ℝ) ≠ 0 := by positivity
      rw [mul_one_div_cancel hne, Real.sqrt_one, Complex.ofReal_one]
    have hrew : (fun η : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
        f₁ (η : EuclideanSpace ℝ (Fin 3))) =
        fun η : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
          ((Real.sqrt (4 * π) : ℝ) : ℂ) *
            (f₁ (η : EuclideanSpace ℝ (Fin 3)) *
              star ((fun _ : EuclideanSpace ℝ (Fin 3) ↦ y₀) (η : EuclideanSpace ℝ (Fin 3)))) :=
      funext fun η ↦ by rw [mul_left_comm, hmul1, mul_one]
    rw [hrew, integral_const_mul,
      SphericalHarmonic.integral_toSphere_fin_three_mul_star_eq_sphericalInner hf₁
        continuous_const]
    congr 1
    rw [hsum_eq f₁ c₁ hc₁, show (fun _ _ : ℝ ↦ y₀) =
        fun φ θ ↦ ∑ _ ∈ ({()} : Finset Unit),
          (1 : ℂ) * SphericalHarmonic.sphericalHarmonic 0 0 φ θ
      by ext φ θ; simp [hY00],
      sphericalInner_sum_sum S ({()} : Finset Unit) (fun p ↦ c₁ p.1 p.2) (fun _ ↦ (1 : ℂ))
        (fun p ↦ SphericalHarmonic.sphericalHarmonic p.1 p.2)
        (fun _ ↦ SphericalHarmonic.sphericalHarmonic 0 0)
        (fun p _ ↦ continuous_sphericalHarmonic_pair p.1 p.2)
        (fun _ _ ↦ continuous_sphericalHarmonic_pair 0 0)]
    have h0mem : (⟨0, (0 : ℤ)⟩ : Σ _ : ℕ, ℤ) ∈ S :=
      Finset.mem_sigma.mpr
        ⟨Finset.mem_range.mpr (Nat.zero_lt_succ L), Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩⟩
    rw [Finset.sum_eq_single ⟨0, 0⟩]
    · simp [SphericalHarmonic.sphericalInner_sphericalHarmonic]
    · intro p hp hne
      have hp0 : (p.1, p.2) ≠ (0, (0 : ℤ)) := fun h ↦ hne (Sigma.ext (Prod.mk.inj h).1
        (heq_of_eq (Prod.mk.inj h).2))
      simp [SphericalHarmonic.sphericalInner_sphericalHarmonic (hS_abs p hp), hp0]
    · intro hnot; exact absurd h0mem hnot

/-- Exact $SO(3)$ Haar + isotropic Gaussian + empirical-CTF evaluation of `principalModeCost`
yielding `estimatedPrincipalKernelExact`. -/
theorem principalModeCost_estimated_eq_quadForm_exact {NA R : ℕ} [NeZero NA]
    (w kNodes : Fin R → ℝ) (hw : ∀ r, 0 ≤ w r) (dpsi : ℝ) (hdpsi : 0 ≤ dpsi) (σδ : ℝ)
    (ctf : Fin NA → EuclideanSpace ℝ (Fin 2) → ℝ) (ctf_rad : Fin NA → Fin R → ℝ)
    (hctf : ∀ j r ψ, ctf j (polarVec2D (kNodes r) ψ) = ctf_rad j r)
    (fF : EuclideanSpace ℝ (Fin 3) → ℂ) (hfF : Continuous fF)
    (L : ℕ) (sF : Fin R → ℕ → ℤ → ℂ)
    (hsF : ∀ r φ θ, fF (kNodes r • SphericalHarmonic.sphereParam φ (π / 2 - θ)) =
      ∑ l ∈ Finset.range (L + 1), ∑ m ∈ Finset.Icc (-(l : ℤ)) (l : ℤ),
        sF r l m * SphericalHarmonic.sphericalHarmonic l m φ θ)
    (u : Fin R → ℝ) :
    principalModeCost w kNodes dpsi (estimatedParamMeasure NA σδ)
        (fun p ↦ shiftedCtfTemplate p.1.1 (WithLp.toLp 2 ![p.1.2.1, p.1.2.2]) (ctf p.2) fF) u =
      dotProduct u (estimatedPrincipalKernelExact w kNodes dpsi σδ ctf_rad L sF *ᵥ u) := by
  let _ := isProbabilityMeasure_uniformFin NA
  let ν := estimatedParamMeasure NA σδ
  let S := fun p : (Matrix.specialOrthogonalGroup (Fin 3) ℝ × (ℝ × ℝ)) × Fin NA ↦
    shiftedCtfTemplate p.1.1 (WithLp.toLp 2 ![p.1.2.1, p.1.2.2]) (ctf p.2) fF
  let e_unit : ℝ → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := fun ψ ↦
    ⟨equatorialEmbed (polarVec2D 1 ψ), by
      rw [mem_sphere_zero_iff_norm, LinearIsometry.norm_map,
        MeasureTheory.norm_polarVec2D, abs_one]⟩
  have heval : ∀ (p : (Matrix.specialOrthogonalGroup (Fin 3) ℝ × (ℝ × ℝ)) × Fin NA)
      (r : Fin R) (ψ : ℝ),
      S p (polarVec2D (kNodes r) ψ) =
        Complex.exp (Complex.I *
            (⟪WithLp.toLp 2 ![p.1.2.1, p.1.2.2], polarVec2D (kNodes r) ψ⟫_ℝ : ℂ)) *
          (ctf_rad p.2 r : ℂ) *
          fF (kNodes r • (Matrix.SpecialOrthogonalGroup.actSphere p.1.1⁻¹ (e_unit ψ) :
            EuclideanSpace ℝ (Fin 3))) := fun p r ψ ↦ by
    simp only [S, shiftedCtfTemplate_apply, fourierShiftPhase_apply, ctfTemplate_apply, hctf,
      fourierSlice2D_apply, rotateVolume3D_apply, Matrix.SpecialOrthogonalGroup.coe_actSphere,
      e_unit]
    have hsm : equatorialEmbed (polarVec2D (kNodes r) ψ) =
        kNodes r • equatorialEmbed (polarVec2D 1 ψ) := by
      rw [← map_smul, MeasureTheory.smul_polarVec2D, mul_one]
    rw [hsm, map_smul, mul_assoc]
  have hsmul_cont : ∀ c : ℝ, Continuous fun x : EuclideanSpace ℝ (Fin 3) ↦ c • x := fun c ↦
    (continuous_const : Continuous fun _ : EuclideanSpace ℝ (Fin 3) ↦ c).smul continuous_id
  have hbound : ∀ r : Fin R, ∃ C : ℝ, ∀ p ψ, ‖S p (polarVec2D (kNodes r) ψ)‖ ≤ C := fun r ↦ by
    obtain ⟨M_F, hMF⟩ := IsCompact.exists_bound_of_continuousOn
      (isCompact_sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
      (hfF.comp (hsmul_cont (kNodes r))).continuousOn
    let M_c : ℝ := Finset.univ.sup' Finset.univ_nonempty fun j : Fin NA ↦ |ctf_rad j r|
    refine ⟨max M_c 0 * max M_F 0, fun p ψ ↦ ?_⟩
    rw [heval, norm_mul, norm_mul,
      show Complex.I * (⟪WithLp.toLp 2 ![p.1.2.1, p.1.2.2], polarVec2D (kNodes r) ψ⟫_ℝ : ℂ) =
        ((⟪WithLp.toLp 2 ![p.1.2.1, p.1.2.2], polarVec2D (kNodes r) ψ⟫_ℝ : ℝ) : ℂ) * Complex.I
        by ring,
      Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    have h1 : |ctf_rad p.2 r| ≤ max M_c 0 :=
      (Finset.le_sup' (fun j : Fin NA ↦ |ctf_rad j r|)
        (Finset.mem_univ p.2)).trans (le_max_left _ _)
    have h2 : ‖fF (kNodes r • (Matrix.SpecialOrthogonalGroup.actSphere p.1.1⁻¹ (e_unit ψ) :
        EuclideanSpace ℝ (Fin 3)))‖ ≤ max M_F 0 :=
      (hMF _ (Matrix.SpecialOrthogonalGroup.actSphere p.1.1⁻¹ (e_unit ψ)).2).trans
        (le_max_left _ _)
    exact mul_le_mul h1 h2 (norm_nonneg _) (le_max_right _ _)
  have hmeas_q : ∀ r : Fin R, Measurable fun q :
      (((Matrix.specialOrthogonalGroup (Fin 3) ℝ × (ℝ × ℝ)) × Fin NA) × ℝ) ↦
      S q.1 (polarVec2D (kNodes r) q.2) := fun r ↦ by
    have hc_e : Continuous e_unit :=
      (MeasureTheory.continuous_equatorialEmbed.comp
        (MeasureTheory.continuous_polarVec2D_right 1)).subtype_mk _
    have hrew : (fun q : (((Matrix.specialOrthogonalGroup (Fin 3) ℝ × (ℝ × ℝ)) × Fin NA) × ℝ) ↦
        S q.1 (polarVec2D (kNodes r) q.2)) = fun q ↦
        Complex.exp (Complex.I * (⟪WithLp.toLp 2 ![q.1.1.2.1, q.1.1.2.2],
            polarVec2D (kNodes r) q.2⟫_ℝ : ℂ)) *
          (ctf_rad q.1.2 r : ℂ) *
          fF (kNodes r • (Matrix.SpecialOrthogonalGroup.actSphere q.1.1.1⁻¹ (e_unit q.2) :
            EuclideanSpace ℝ (Fin 3))) := funext fun q ↦ heval q.1 r q.2
    rw [hrew]
    have hc1 : Continuous fun q :
        (((Matrix.specialOrthogonalGroup (Fin 3) ℝ × (ℝ × ℝ)) × Fin NA) × ℝ) ↦
        Complex.exp (Complex.I * (⟪WithLp.toLp 2 ![q.1.1.2.1, q.1.1.2.2],
          polarVec2D (kNodes r) q.2⟫_ℝ : ℂ)) := by
      refine Complex.continuous_exp.comp
        (continuous_const.mul (Complex.continuous_ofReal.comp ?_))
      have hlp : Continuous fun d : ℝ × ℝ ↦
          (WithLp.toLp 2 ![d.1, d.2] : EuclideanSpace ℝ (Fin 2)) :=
        (PiLp.continuous_toLp 2 fun _ : Fin 2 ↦ ℝ).comp
          (continuous_pi fun i ↦ by fin_cases i <;> [exact continuous_fst; exact continuous_snd])
      exact Continuous.inner (hlp.comp (continuous_fst.fst.snd))
        ((MeasureTheory.continuous_polarVec2D_right (kNodes r)).comp continuous_snd)
    have hm2 : Measurable fun q :
        (((Matrix.specialOrthogonalGroup (Fin 3) ℝ × (ℝ × ℝ)) × Fin NA) × ℝ) ↦
        (ctf_rad q.1.2 r : ℂ) :=
      (measurable_of_countable (fun j : Fin NA ↦ (ctf_rad j r : ℂ))).comp measurable_fst.snd
    have hc3 : Continuous fun q :
        (((Matrix.specialOrthogonalGroup (Fin 3) ℝ × (ℝ × ℝ)) × Fin NA) × ℝ) ↦
        fF (kNodes r • (Matrix.SpecialOrthogonalGroup.actSphere q.1.1.1⁻¹ (e_unit q.2) :
          EuclideanSpace ℝ (Fin 3))) :=
      hfF.comp ((hsmul_cont (kNodes r)).comp (continuous_subtype_val.comp
        (Matrix.SpecialOrthogonalGroup.continuous_actSphere.comp
          ((continuous_inv.comp continuous_fst.fst.fst).prodMk (hc_e.comp continuous_snd)))))
    exact (hc1.measurable.mul hm2).mul hc3.measurable
  have hL2 : ∀ r : Fin R, MemLp (fun q ↦ S q.1 (polarVec2D (kNodes r) q.2)) 2
      (ν.prod (volume.restrict (Ioc 0 (2 * π)))) := fun r ↦ by
    obtain ⟨C, hC⟩ := hbound r
    exact MemLp.of_bound (hmeas_q r).aestronglyMeasurable C
      (Filter.Eventually.of_forall fun q ↦ hC q.1 q.2)
  have hL2_ψ : ∀ r ψ, MemLp (fun p ↦ S p (polarVec2D (kNodes r) ψ)) 2 ν := fun r ψ ↦ by
    obtain ⟨C, hC⟩ := hbound r
    have hm_p : Measurable fun p ↦ S p (polarVec2D (kNodes r) ψ) :=
      (hmeas_q r).comp (measurable_id.prodMk measurable_const)
    exact MemLp.of_bound hm_p.aestronglyMeasurable C
      (Filter.Eventually.of_forall fun p ↦ hC p ψ)
  rw [principalModeCost_eq_quadForm w kNodes dpsi ν S hL2 u]
  congr 1; congr 1
  ext r r'
  rw [principalModeKernel_apply_eq_cov w kNodes dpsi ν S hL2 hL2_ψ r r',
    estimatedPrincipalKernelExact_apply]
  have hsh := spherical_expansion_integrals
    (hfF.comp (hsmul_cont (kNodes r))) (hfF.comp (hsmul_cont (kNodes r'))) (hsF r) (hsF r')
  have hT1 : ∀ ψ : ℝ, ∫ p, star (S p (polarVec2D (kNodes r) ψ)) *
        S p (polarVec2D (kNodes r') ψ) ∂ν =
      (((4 * π)⁻¹ * ((NA : ℝ)⁻¹ * ∑ j : Fin NA, ctf_rad j r * ctf_rad j r') *
        transFactorPlus σδ (kNodes r) (kNodes r') : ℝ) : ℂ) *
        ∑ l ∈ Finset.range (L + 1), ∑ m ∈ Finset.Icc (-(l : ℤ)) (l : ℤ),
          star (sF r l m) * sF r' l m := fun ψ ↦ by
    let fSO3 : Matrix.specialOrthogonalGroup (Fin 3) ℝ → ℂ := fun R ↦
      star (fF (kNodes r • (Matrix.SpecialOrthogonalGroup.actSphere R⁻¹ (e_unit ψ) :
          EuclideanSpace ℝ (Fin 3)))) *
        fF (kNodes r' • (Matrix.SpecialOrthogonalGroup.actSphere R⁻¹ (e_unit ψ) :
          EuclideanSpace ℝ (Fin 3)))
    let fShift : ℝ × ℝ → ℂ := fun d ↦
      Complex.exp (-Complex.I * (⟪WithLp.toLp 2 ![d.1, d.2],
        polarVec2D (kNodes r) ψ - polarVec2D (kNodes r') ψ⟫_ℝ : ℂ))
    let fPair : Matrix.specialOrthogonalGroup (Fin 3) ℝ × (ℝ × ℝ) → ℂ :=
      fun p₁ ↦ fSO3 p₁.1 * fShift p₁.2
    let fCTF : Fin NA → ℂ := fun j ↦ ((ctf_rad j r * ctf_rad j r' : ℝ) : ℂ)
    have hsep : (fun p : (Matrix.specialOrthogonalGroup (Fin 3) ℝ × (ℝ × ℝ)) × Fin NA ↦
        star (S p (polarVec2D (kNodes r) ψ)) * S p (polarVec2D (kNodes r') ψ)) =
        fun p ↦ fPair p.1 * fCTF p.2 := by
      ext p
      rw [heval p r ψ, heval p r' ψ]
      have hconj_exp : star (Complex.exp (Complex.I *
          (⟪WithLp.toLp 2 ![p.1.2.1, p.1.2.2], polarVec2D (kNodes r) ψ⟫_ℝ : ℂ))) *
          Complex.exp (Complex.I *
            (⟪WithLp.toLp 2 ![p.1.2.1, p.1.2.2], polarVec2D (kNodes r') ψ⟫_ℝ : ℂ)) =
          fShift p.1.2 := by
        rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
        congr 1; simp [inner_sub_right]; ring
      have hc_r : star (ctf_rad p.2 r : ℂ) = (ctf_rad p.2 r : ℂ) := Complex.conj_ofReal _
      have hreord :
          star (Complex.exp (Complex.I *
              (⟪WithLp.toLp 2 ![p.1.2.1, p.1.2.2], polarVec2D (kNodes r) ψ⟫_ℝ : ℂ))) *
            (ctf_rad p.2 r : ℂ) *
            star (fF (kNodes r • (Matrix.SpecialOrthogonalGroup.actSphere p.1.1⁻¹ (e_unit ψ) :
              EuclideanSpace ℝ (Fin 3)))) *
            (Complex.exp (Complex.I *
                (⟪WithLp.toLp 2 ![p.1.2.1, p.1.2.2], polarVec2D (kNodes r') ψ⟫_ℝ : ℂ)) *
              (ctf_rad p.2 r' : ℂ) *
              fF (kNodes r' • (Matrix.SpecialOrthogonalGroup.actSphere p.1.1⁻¹ (e_unit ψ) :
                EuclideanSpace ℝ (Fin 3)))) =
            (star (fF (kNodes r • (Matrix.SpecialOrthogonalGroup.actSphere p.1.1⁻¹ (e_unit ψ) :
                EuclideanSpace ℝ (Fin 3)))) *
              fF (kNodes r' • (Matrix.SpecialOrthogonalGroup.actSphere p.1.1⁻¹ (e_unit ψ) :
                EuclideanSpace ℝ (Fin 3)))) *
            (star (Complex.exp (Complex.I *
                (⟪WithLp.toLp 2 ![p.1.2.1, p.1.2.2], polarVec2D (kNodes r) ψ⟫_ℝ : ℂ))) *
              Complex.exp (Complex.I *
                (⟪WithLp.toLp 2 ![p.1.2.1, p.1.2.2], polarVec2D (kNodes r') ψ⟫_ℝ : ℂ))) *
            ((ctf_rad p.2 r : ℂ) * (ctf_rad p.2 r' : ℂ)) := by ring
      rw [star_mul', star_mul', hc_r, hreord, hconj_exp, ← Complex.ofReal_mul]
    have houter := integral_prod_mul fPair fCTF
      (μ := (Matrix.SpecialOrthogonalGroup.haarProbMeasure 3).prod (isotropicShiftMeasure σδ))
      (ν := ((NA : ℝ≥0∞)⁻¹ • Measure.count : Measure (Fin NA)))
    have hinner := integral_prod_mul fSO3 fShift
      (μ := Matrix.SpecialOrthogonalGroup.haarProbMeasure 3) (ν := isotropicShiftMeasure σδ)
    change ∫ p, star (S p (polarVec2D (kNodes r) ψ)) * S p (polarVec2D (kNodes r') ψ)
        ∂(((Matrix.SpecialOrthogonalGroup.haarProbMeasure 3).prod (isotropicShiftMeasure σδ)).prod
          ((NA : ℝ≥0∞)⁻¹ • Measure.count)) = _
    rw [hsep, houter, hinner]
    have hSO3 : ∫ R : Matrix.specialOrthogonalGroup (Fin 3) ℝ, fSO3 R
          ∂Matrix.SpecialOrthogonalGroup.haarProbMeasure 3 =
        ((4 * π)⁻¹ : ℝ) • ∫ η : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
          star ((fF ∘ fun x ↦ kNodes r • x) (η : EuclideanSpace ℝ (Fin 3))) *
            (fF ∘ fun x ↦ kNodes r' • x) (η : EuclideanSpace ℝ (Fin 3))
            ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere := by
      simpa [fSO3] using integral_haarSO3_actSphere_inv (e_unit ψ)
        (((hfF.comp ((hsmul_cont (kNodes r)).comp continuous_subtype_val)).star).mul
          (hfF.comp ((hsmul_cont (kNodes r')).comp continuous_subtype_val)))
    rw [hSO3]
    dsimp only [fShift, fCTF]
    rw [hsh.1, integral_exp_neg_inner_sub_polarVec2D_isotropicShiftMeasure,
      integral_uniformFin, Complex.real_smul, Complex.real_smul]
    push_cast; ring
  have hT2 : ∀ (r₀ : Fin R) (ψ : ℝ),
      ∫ p, S p (polarVec2D (kNodes r₀) ψ) ∂ν =
        (((4 * π)⁻¹ * Real.sqrt (4 * π) * ((NA : ℝ)⁻¹ * ∑ j : Fin NA, ctf_rad j r₀) *
          transFactorMinus σδ (kNodes r₀) : ℝ) : ℂ) * sF r₀ 0 0 := fun r₀ ψ ↦ by
    let fSO3 : Matrix.specialOrthogonalGroup (Fin 3) ℝ → ℂ := fun R ↦
      fF (kNodes r₀ • (Matrix.SpecialOrthogonalGroup.actSphere R⁻¹ (e_unit ψ) :
        EuclideanSpace ℝ (Fin 3)))
    let fShift : ℝ × ℝ → ℂ := fun d ↦
      Complex.exp (Complex.I * (⟪WithLp.toLp 2 ![d.1, d.2],
        polarVec2D (kNodes r₀) ψ⟫_ℝ : ℂ))
    let fPair : Matrix.specialOrthogonalGroup (Fin 3) ℝ × (ℝ × ℝ) → ℂ :=
      fun p₁ ↦ fSO3 p₁.1 * fShift p₁.2
    let fCTF : Fin NA → ℂ := fun j ↦ (ctf_rad j r₀ : ℂ)
    have hsep : (fun p : (Matrix.specialOrthogonalGroup (Fin 3) ℝ × (ℝ × ℝ)) × Fin NA ↦
        S p (polarVec2D (kNodes r₀) ψ)) = fun p ↦ fPair p.1 * fCTF p.2 := by
      ext p; rw [heval p r₀ ψ]; dsimp only [fPair, fSO3, fShift, fCTF]; ring
    have h0 := (spherical_expansion_integrals
      (hfF.comp (hsmul_cont (kNodes r₀))) (hfF.comp (hsmul_cont (kNodes r₀)))
      (hsF r₀) (hsF r₀)).2
    have houter := integral_prod_mul fPair fCTF
      (μ := (Matrix.SpecialOrthogonalGroup.haarProbMeasure 3).prod (isotropicShiftMeasure σδ))
      (ν := ((NA : ℝ≥0∞)⁻¹ • Measure.count : Measure (Fin NA)))
    have hinner := integral_prod_mul fSO3 fShift
      (μ := Matrix.SpecialOrthogonalGroup.haarProbMeasure 3) (ν := isotropicShiftMeasure σδ)
    change ∫ p, S p (polarVec2D (kNodes r₀) ψ)
        ∂(((Matrix.SpecialOrthogonalGroup.haarProbMeasure 3).prod (isotropicShiftMeasure σδ)).prod
          ((NA : ℝ≥0∞)⁻¹ • Measure.count)) = _
    rw [hsep, houter, hinner]
    have hSO3 : ∫ R : Matrix.specialOrthogonalGroup (Fin 3) ℝ, fSO3 R
          ∂Matrix.SpecialOrthogonalGroup.haarProbMeasure 3 =
        ((4 * π)⁻¹ : ℝ) • ∫ η : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
          (fF ∘ fun x ↦ kNodes r₀ • x) (η : EuclideanSpace ℝ (Fin 3))
            ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere := by
      simpa [fSO3] using integral_haarSO3_actSphere_inv (e_unit ψ)
        (hfF.comp ((hsmul_cont (kNodes r₀)).comp continuous_subtype_val))
    rw [hSO3]
    dsimp only [fShift, fCTF]
    rw [h0, integral_fourierShiftPhase_polarVec2D_isotropicShiftMeasure,
      integral_uniformFin, Complex.real_smul, Complex.real_smul, transFactorMinus_apply]
    push_cast; ring
  simp_rw [hT1, hT2, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  have hpi : (4 * π : ℝ) ≠ 0 := by positivity
  have hre : ((((4 * π)⁻¹ * ((NA : ℝ)⁻¹ * ∑ j : Fin NA, ctf_rad j r * ctf_rad j r') *
        transFactorPlus σδ (kNodes r) (kNodes r') : ℝ) : ℂ) *
        (∑ l ∈ Finset.range (L + 1), ∑ m ∈ Finset.Icc (-(l : ℤ)) (l : ℤ),
          star (sF r l m) * sF r' l m) -
      star ((((4 * π)⁻¹ * Real.sqrt (4 * π) * ((NA : ℝ)⁻¹ * ∑ j : Fin NA, ctf_rad j r) *
          transFactorMinus σδ (kNodes r) : ℝ) : ℂ) * sF r 0 0) *
        ((((4 * π)⁻¹ * Real.sqrt (4 * π) * ((NA : ℝ)⁻¹ * ∑ j : Fin NA, ctf_rad j r') *
          transFactorMinus σδ (kNodes r') : ℝ) : ℂ) * sF r' 0 0)).re =
      (4 * π)⁻¹ * (((NA : ℝ)⁻¹ * ∑ j : Fin NA, ctf_rad j r * ctf_rad j r') *
          (∑ l ∈ Finset.range (L + 1), ∑ m ∈ Finset.Icc (-(l : ℤ)) (l : ℤ),
            star (sF r l m) * sF r' l m).re * transFactorPlus σδ (kNodes r) (kNodes r') -
        ((NA : ℝ)⁻¹ * ∑ j : Fin NA, ctf_rad j r) * ((NA : ℝ)⁻¹ * ∑ j : Fin NA, ctf_rad j r') *
          (star (sF r 0 0) * sF r' 0 0).re *
          transFactorMinus σδ (kNodes r) * transFactorMinus σδ (kNodes r')) := by
    have h2 : star ((((4 * π)⁻¹ * Real.sqrt (4 * π) * ((NA : ℝ)⁻¹ * ∑ j : Fin NA, ctf_rad j r) *
          transFactorMinus σδ (kNodes r) : ℝ) : ℂ) * sF r 0 0) *
        ((((4 * π)⁻¹ * Real.sqrt (4 * π) * ((NA : ℝ)⁻¹ * ∑ j : Fin NA, ctf_rad j r') *
          transFactorMinus σδ (kNodes r') : ℝ) : ℂ) * sF r' 0 0) =
        (((4 * π)⁻¹ * ((NA : ℝ)⁻¹ * ∑ j : Fin NA, ctf_rad j r) *
          ((NA : ℝ)⁻¹ * ∑ j : Fin NA, ctf_rad j r') *
          transFactorMinus σδ (kNodes r) * transFactorMinus σδ (kNodes r') : ℝ) : ℂ) *
          (star (sF r 0 0) * sF r' 0 0) := by
      simp only [star_mul', Complex.star_def, Complex.conj_ofReal]
      have hsc : ((4 * π)⁻¹ * Real.sqrt (4 * π) * ((NA : ℝ)⁻¹ * ∑ j : Fin NA, ctf_rad j r) *
          transFactorMinus σδ (kNodes r)) *
          ((4 * π)⁻¹ * Real.sqrt (4 * π) * ((NA : ℝ)⁻¹ * ∑ j : Fin NA, ctf_rad j r') *
            transFactorMinus σδ (kNodes r')) =
          (4 * π)⁻¹ * ((NA : ℝ)⁻¹ * ∑ j : Fin NA, ctf_rad j r) *
            ((NA : ℝ)⁻¹ * ∑ j : Fin NA, ctf_rad j r') *
            transFactorMinus σδ (kNodes r) * transFactorMinus σδ (kNodes r') := by
        have hsq : Real.sqrt (4 * π) * Real.sqrt (4 * π) = 4 * π :=
          Real.mul_self_sqrt (by positivity)
        have hsq' : (Real.sqrt (4 * π)) ^ 2 = 4 * π := by simpa [sq] using hsq
        rw [show ((4 * π)⁻¹ * Real.sqrt (4 * π) * ((NA : ℝ)⁻¹ * ∑ j : Fin NA, ctf_rad j r) *
            transFactorMinus σδ (kNodes r)) *
            ((4 * π)⁻¹ * Real.sqrt (4 * π) * ((NA : ℝ)⁻¹ * ∑ j : Fin NA, ctf_rad j r') *
              transFactorMinus σδ (kNodes r')) =
            ((4 * π)⁻¹ * ((4 * π)⁻¹ * (Real.sqrt (4 * π)) ^ 2)) *
              ((NA : ℝ)⁻¹ * ∑ j : Fin NA, ctf_rad j r) *
              ((NA : ℝ)⁻¹ * ∑ j : Fin NA, ctf_rad j r') *
              transFactorMinus σδ (kNodes r) * transFactorMinus σδ (kNodes r') by ring,
          hsq', inv_mul_cancel₀ hpi, mul_one]
      rw [← hsc]; push_cast; ring
    rw [Complex.sub_re, h2, Complex.re_ofReal_mul, Complex.re_ofReal_mul]; ring
  rw [hre, Real.sqrt_mul (hw r), Real.sqrt_mul (hw r'), Real.sqrt_mul (hw r),
    empiricalCtfWeight_apply, empiricalCtfWeight_apply]
  have hd : Real.sqrt dpsi * Real.sqrt dpsi = dpsi := Real.mul_self_sqrt hdpsi
  have hfac : Real.sqrt (w r) * Real.sqrt dpsi * (Real.sqrt (w r') * Real.sqrt dpsi) *
      (2 * π * (2 * (4 * π)⁻¹)) = dpsi * (Real.sqrt (w r) * Real.sqrt (w r')) := by
    have h4pi : 2 * π * (2 * (4 * π)⁻¹) = 1 := by field_simp [hpi]; ring
    rw [h4pi, mul_one]; linear_combination (Real.sqrt (w r) * Real.sqrt (w r')) * hd
  calc
    Real.sqrt (w r) * Real.sqrt dpsi * (Real.sqrt (w r') * Real.sqrt dpsi) *
        (2 * π * (2 * ((4 * π)⁻¹ * (((NA : ℝ)⁻¹ * ∑ j, ctf_rad j r * ctf_rad j r') *
            (∑ l ∈ Finset.range (L + 1), ∑ m ∈ Finset.Icc (-(l : ℤ)) (l : ℤ),
              star (sF r l m) * sF r' l m).re * transFactorPlus σδ (kNodes r) (kNodes r') -
          ((NA : ℝ)⁻¹ * ∑ j, ctf_rad j r) * ((NA : ℝ)⁻¹ * ∑ j, ctf_rad j r') *
            (star (sF r 0 0) * sF r' 0 0).re *
            transFactorMinus σδ (kNodes r) * transFactorMinus σδ (kNodes r'))))) =
        (Real.sqrt (w r) * Real.sqrt dpsi * (Real.sqrt (w r') * Real.sqrt dpsi) *
          (2 * π * (2 * (4 * π)⁻¹))) *
          (((NA : ℝ)⁻¹ * ∑ j, ctf_rad j r * ctf_rad j r') *
              (∑ l ∈ Finset.range (L + 1), ∑ m ∈ Finset.Icc (-(l : ℤ)) (l : ℤ),
                star (sF r l m) * sF r' l m).re * transFactorPlus σδ (kNodes r) (kNodes r') -
            ((NA : ℝ)⁻¹ * ∑ j, ctf_rad j r) * ((NA : ℝ)⁻¹ * ∑ j, ctf_rad j r') *
              (star (sF r 0 0) * sF r' 0 0).re *
              transFactorMinus σδ (kNodes r) * transFactorMinus σδ (kNodes r')) := by ring
    _ = _ := by rw [hfac]; ring

/-- When all micrographs share a common radial CTF `ctf₀`, `estimatedPrincipalKernelExact`
reduces to `dpsi • estimatedPrincipalKernelEq44`. -/
theorem estimatedPrincipalKernelExact_eq_dpsi_smul_eq44_of_uniform_ctf {NA R : ℕ} [NeZero NA]
    (w kNodes : Fin R → ℝ) (hw : ∀ r, 0 ≤ w r) (dpsi σδ : ℝ)
    (ctf_rad : Fin NA → Fin R → ℝ) (ctf₀ : Fin R → ℝ) (hunif : ∀ j : Fin NA, ctf_rad j = ctf₀)
    (L : ℕ) (sF : Fin R → ℕ → ℤ → ℂ) :
    estimatedPrincipalKernelExact w kNodes dpsi σδ ctf_rad L sF =
      dpsi • estimatedPrincipalKernelEq44 w kNodes σδ ctf_rad L sF := by
  have hNA : (NA : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne NA)
  ext r r'
  simp only [Matrix.smul_apply, smul_eq_mul, estimatedPrincipalKernelExact_apply,
    estimatedPrincipalKernelEq44_apply, empiricalCtfWeight_apply, hunif, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [Real.sqrt_mul (hw r)]; field_simp [hNA]

private lemma gaussian_vol_props :
    let fF : EuclideanSpace ℝ (Fin 3) → ℂ := fun k ↦ ((Real.exp (-‖k‖ ^ 2) : ℝ) : ℂ)
    Continuous fF ∧ Integrable fF volume ∧ MemLp fF 2 volume ∧ ∀ k, fF (-k) = star (fF k) := by
  let fF : EuclideanSpace ℝ (Fin 3) → ℂ := fun k ↦ ((Real.exp (-‖k‖ ^ 2) : ℝ) : ℂ)
  have hcont : Continuous fF :=
    Complex.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_norm.pow 2).neg)
  have hbound : ∀ k : EuclideanSpace ℝ (Fin 3), ‖fF k‖ ≤ Real.exp 1 * Real.exp (-‖k‖) := fun k ↦ by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (‖k‖ - 1)])
  have hdom : Integrable (fun k : EuclideanSpace ℝ (Fin 3) ↦ Real.exp (-‖k‖)) volume := by
    simpa [one_mul] using TauCeti.integrable_exp_neg_mul_norm
      (volume : Measure (EuclideanSpace ℝ (Fin 3))) zero_lt_one
  refine ⟨hcont, (hdom.const_mul (Real.exp 1)).mono' hcont.aestronglyMeasurable
      (Filter.Eventually.of_forall hbound),
    (memLp_two_iff_integrable_sq_norm hcont.aestronglyMeasurable).mpr ?_,
    fun k ↦ by simp only [norm_neg, Complex.star_def, Complex.conj_ofReal]⟩
  refine (hdom.const_mul (Real.exp 1 ^ 2)).mono' (hcont.norm.pow 2).aestronglyMeasurable
    (Filter.Eventually.of_forall fun k ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have hexp_le : Real.exp (-‖k‖) ^ 2 ≤ Real.exp (-‖k‖) := by
    rw [← Real.exp_nat_mul]; exact Real.exp_le_exp.mpr (by push_cast; linarith [norm_nonneg k])
  exact le_trans (pow_le_pow_left₀ (norm_nonneg _) (hbound k) 2)
    (by rw [mul_pow]; exact mul_le_mul_of_nonneg_left hexp_le (sq_nonneg _))

private lemma gaussian_vol_shell_expansion (r : Fin 1) (φ θ : ℝ) :
    ((Real.exp (-‖(![1] r : ℝ) •
        SphericalHarmonic.sphereParam φ (π / 2 - θ)‖ ^ 2) : ℝ) : ℂ) =
      ∑ l ∈ Finset.range 1, ∑ m ∈ Finset.Icc (-(l : ℤ)) (l : ℤ),
        ((Real.sqrt (4 * π) * Real.exp (-1) : ℝ) : ℂ) *
          SphericalHarmonic.sphericalHarmonic l m φ θ := by
  have hr : (![1] r : ℝ) = 1 := by fin_cases r; rfl
  have hnorm : ‖(![1] r : ℝ) • SphericalHarmonic.sphereParam φ (π / 2 - θ)‖ = 1 := by
    rw [hr, one_smul]
    simp
  rw [hnorm, one_pow]
  simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, neg_zero, Finset.Icc_self,
    SphericalHarmonic.sphericalHarmonic_zero_right, Polynomial.legendre_zero, Polynomial.eval_one,
    mul_one, ← Complex.ofReal_mul]
  have hne : (4 * π : ℝ) ≠ 0 := by positivity
  have hsqrt : Real.sqrt (4 * π) * Real.exp (-1) * Real.sqrt ((2 * (0 : ℝ) + 1) / (4 * π)) =
      Real.exp (-1) := by
    rw [mul_right_comm, ← Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 4 * π),
      show 4 * π * ((2 * (0 : ℝ) + 1) / (4 * π)) = 1 by field_simp [hne]; norm_num,
      Real.sqrt_one, one_mul]
  rw [hsqrt]

/-- Genuine-carrier counterexample refuting proportionality of `principalModeCost` to
`estimatedPrincipalKernelEq44` for heterogeneous 2-micrograph CTFs (`ctf = ![1, 0]`, `σδ = 0`,
Hermitian-symmetric Gaussian $L^1 \cap L^2$ volume `fF(k) = exp(-‖k‖²)`):
`principalModeCost = π * exp (-2) > 0` while the published kernel evaluates to `0`. -/
theorem eq44_heterogeneous_ctf_counterexample :
    let w : Fin 1 → ℝ := ![1]
    let kNodes : Fin 1 → ℝ := ![1]
    let ctf_rad : Fin 2 → Fin 1 → ℝ := ![![1], ![0]]
    let ctf : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ := fun j _ ↦ ctf_rad j 0
    let fF : EuclideanSpace ℝ (Fin 3) → ℂ := fun k ↦ ((Real.exp (-‖k‖ ^ 2) : ℝ) : ℂ)
    let sF : Fin 1 → ℕ → ℤ → ℂ := fun _ _ _ ↦ ((Real.sqrt (4 * π) * Real.exp (-1) : ℝ) : ℂ)
    let u : Fin 1 → ℝ := ![1]
    (Continuous fF ∧ Integrable fF volume ∧ MemLp fF 2 volume ∧ ∀ k, fF (-k) = star (fF k)) ∧
      principalModeCost w kNodes 1 (estimatedParamMeasure 2 0)
          (fun p ↦ shiftedCtfTemplate p.1.1 (WithLp.toLp 2 ![p.1.2.1, p.1.2.2]) (ctf p.2) fF) u =
        π * Real.exp (-2) ∧
      dotProduct u (estimatedPrincipalKernelEq44 w kNodes 0 ctf_rad 0 sF *ᵥ u) = 0 ∧
      ∀ c : ℝ, principalModeCost w kNodes 1 (estimatedParamMeasure 2 0)
          (fun p ↦ shiftedCtfTemplate p.1.1 (WithLp.toLp 2 ![p.1.2.1, p.1.2.2]) (ctf p.2) fF) u ≠
        c * dotProduct u (estimatedPrincipalKernelEq44 w kNodes 0 ctf_rad 0 sF *ᵥ u) := by
  dsimp only
  have heval := principalModeCost_estimated_eq_quadForm_exact (NA := 2) (R := 1)
    ![1] ![1] (fun r ↦ by fin_cases r; norm_num) 1 zero_le_one 0
    (fun j _ ↦ (![![1], ![0]] : Fin 2 → Fin 1 → ℝ) j 0) ![![1], ![0]]
    (fun j r ψ ↦ by fin_cases r; rfl) (fun k ↦ ((Real.exp (-‖k‖ ^ 2) : ℝ) : ℂ))
    gaussian_vol_props.1 0 (fun _ _ _ ↦ ((Real.sqrt (4 * π) * Real.exp (-1) : ℝ) : ℂ))
    gaussian_vol_shell_expansion ![1]
  have hcost : principalModeCost ![1] ![1] 1 (estimatedParamMeasure 2 0)
      (fun p ↦ shiftedCtfTemplate p.1.1 (WithLp.toLp 2 ![p.1.2.1, p.1.2.2])
        (fun _ ↦ (![![1], ![0]] : Fin 2 → Fin 1 → ℝ) p.2 0)
        (fun k ↦ ((Real.exp (-‖k‖ ^ 2) : ℝ) : ℂ))) ![1] = π * Real.exp (-2) := by
    rw [heval]
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_one, Fin.sum_univ_two,
      estimatedPrincipalKernelExact_apply, empiricalCtfWeight_apply, transFactorPlus_apply,
      transFactorMinus_apply, zero_add, Finset.range_one, Finset.sum_singleton, Nat.cast_zero,
      neg_zero, Finset.Icc_self, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.star_def,
      Complex.conj_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re]
    have h4pi : Real.sqrt (4 * π) * Real.exp (-1) * (Real.sqrt (4 * π) * Real.exp (-1)) =
        4 * π * Real.exp (-2) := by
      have hexp : Real.exp (-1) * Real.exp (-1) = Real.exp (-2) := by
        rw [← Real.exp_add]; congr 1; norm_num
      calc Real.sqrt (4 * π) * Real.exp (-1) * (Real.sqrt (4 * π) * Real.exp (-1))
          = (Real.sqrt (4 * π) * Real.sqrt (4 * π)) * (Real.exp (-1) * Real.exp (-1)) := by ring
        _ = 4 * π * Real.exp (-2) := by
          rw [Real.mul_self_sqrt (by positivity : (0 : ℝ) ≤ 4 * π), hexp]
    rw [h4pi]
    norm_num
    ring
  have heq44 : dotProduct (![1] : Fin 1 → ℝ)
      (estimatedPrincipalKernelEq44 ![1] ![1] 0 ![![1], ![0]] 0
        (fun _ _ _ ↦ ((Real.sqrt (4 * π) * Real.exp (-1) : ℝ) : ℂ)) *ᵥ ![1]) = 0 := by
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_one, Fin.sum_univ_two,
      estimatedPrincipalKernelEq44_apply, empiricalCtfWeight_apply, transFactorPlus_apply,
      transFactorMinus_apply, zero_add, Finset.range_one, Finset.sum_singleton, Nat.cast_zero,
      neg_zero, Finset.Icc_self, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  refine ⟨gaussian_vol_props, hcost, heq44, fun c ↦ ?_⟩
  rw [hcost, heq44, mul_zero]; positivity

/-- Positive-shift opposite-defocus counterexample (`ctf = ![1, -1]`, `σδ = 1`, `k = 1`,
Hermitian-symmetric Gaussian $L^1 \cap L^2$ volume `fF(k) = exp(-‖k‖²)`) where
`transFactorMinusBessel 1 1 = transFactorMinus 1 1`:
`principalModeCost = 4 * π * exp (-2) > 0` while `estimatedPrincipalKernelEq44` vanishes
identically. -/
theorem eq44_opposite_ctf_pos_shift_counterexample :
    let w : Fin 1 → ℝ := ![1]
    let kNodes : Fin 1 → ℝ := ![1]
    let ctf_rad : Fin 2 → Fin 1 → ℝ := ![![1], ![-1]]
    let ctf : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ := fun j _ ↦ ctf_rad j 0
    let fF : EuclideanSpace ℝ (Fin 3) → ℂ := fun k ↦ ((Real.exp (-‖k‖ ^ 2) : ℝ) : ℂ)
    let sF : Fin 1 → ℕ → ℤ → ℂ := fun _ _ _ ↦ ((Real.sqrt (4 * π) * Real.exp (-1) : ℝ) : ℂ)
    let u : Fin 1 → ℝ := ![1]
    (Continuous fF ∧ Integrable fF volume ∧ MemLp fF 2 volume ∧ ∀ k, fF (-k) = star (fF k)) ∧
      transFactorMinusBessel 1 (kNodes 0) = transFactorMinus 1 (kNodes 0) ∧
      principalModeCost w kNodes 1 (estimatedParamMeasure 2 1)
          (fun p ↦ shiftedCtfTemplate p.1.1 (WithLp.toLp 2 ![p.1.2.1, p.1.2.2]) (ctf p.2) fF) u =
        4 * π * Real.exp (-2) ∧
      dotProduct u (estimatedPrincipalKernelEq44 w kNodes 1 ctf_rad 0 sF *ᵥ u) = 0 ∧
      ∀ c : ℝ, principalModeCost w kNodes 1 (estimatedParamMeasure 2 1)
          (fun p ↦ shiftedCtfTemplate p.1.1 (WithLp.toLp 2 ![p.1.2.1, p.1.2.2]) (ctf p.2) fF) u ≠
        c * dotProduct u (estimatedPrincipalKernelEq44 w kNodes 1 ctf_rad 0 sF *ᵥ u) := by
  dsimp only
  have heval := principalModeCost_estimated_eq_quadForm_exact (NA := 2) (R := 1)
    ![1] ![1] (fun r ↦ by fin_cases r; norm_num) 1 zero_le_one 1
    (fun j _ ↦ (![![1], ![-1]] : Fin 2 → Fin 1 → ℝ) j 0) ![![1], ![-1]]
    (fun j r ψ ↦ by fin_cases r; rfl) (fun k ↦ ((Real.exp (-‖k‖ ^ 2) : ℝ) : ℂ))
    gaussian_vol_props.1 0 (fun _ _ _ ↦ ((Real.sqrt (4 * π) * Real.exp (-1) : ℝ) : ℂ))
    gaussian_vol_shell_expansion ![1]
  have hcost : principalModeCost ![1] ![1] 1 (estimatedParamMeasure 2 1)
      (fun p ↦ shiftedCtfTemplate p.1.1 (WithLp.toLp 2 ![p.1.2.1, p.1.2.2])
        (fun _ ↦ (![![1], ![-1]] : Fin 2 → Fin 1 → ℝ) p.2 0)
        (fun k ↦ ((Real.exp (-‖k‖ ^ 2) : ℝ) : ℂ))) ![1] = 4 * π * Real.exp (-2) := by
    rw [heval]
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_one, Fin.sum_univ_two,
      estimatedPrincipalKernelExact_apply, empiricalCtfWeight_apply, transFactorPlus_apply,
      transFactorMinus_apply, zero_add, Finset.range_one, Finset.sum_singleton, Nat.cast_zero,
      neg_zero, Finset.Icc_self, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.star_def,
      Complex.conj_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re]
    have h4pi : Real.sqrt (4 * π) * Real.exp (-1) * (Real.sqrt (4 * π) * Real.exp (-1)) =
        4 * π * Real.exp (-2) := by
      have hexp : Real.exp (-1) * Real.exp (-1) = Real.exp (-2) := by
        rw [← Real.exp_add]; congr 1; norm_num
      calc Real.sqrt (4 * π) * Real.exp (-1) * (Real.sqrt (4 * π) * Real.exp (-1))
          = (Real.sqrt (4 * π) * Real.sqrt (4 * π)) * (Real.exp (-1) * Real.exp (-1)) := by ring
        _ = 4 * π * Real.exp (-2) := by
          rw [Real.mul_self_sqrt (by positivity : (0 : ℝ) ≤ 4 * π), hexp]
    rw [h4pi, ← Real.exp_add]
    norm_num
  have heq44 : dotProduct (![1] : Fin 1 → ℝ)
      (estimatedPrincipalKernelEq44 ![1] ![1] 1 ![![1], ![-1]] 0
        (fun _ _ _ ↦ ((Real.sqrt (4 * π) * Real.exp (-1) : ℝ) : ℂ)) *ᵥ ![1]) = 0 := by
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_one, Fin.sum_univ_two,
      estimatedPrincipalKernelEq44_apply, empiricalCtfWeight_apply, zero_add, Finset.range_one,
      Finset.sum_singleton, Nat.cast_zero, neg_zero, Finset.Icc_self, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    norm_num
  refine ⟨gaussian_vol_props, transFactorMinusBessel_eq_exp (by norm_num), hcost, heq44, fun c ↦ ?_⟩
  rw [hcost, heq44, mul_zero]; positivity

end Papers.arxiv_2209_06420
