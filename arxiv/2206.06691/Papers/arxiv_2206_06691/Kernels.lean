module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mrinal Kanti Pal, Swarup Poria, "Effect of
   Non-local Grazing on Dry-land Vegetation Dynamics", arXiv:2206.06691 (v1),
   https://arxiv.org/abs/2206.06691. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Mehler
public import Mathlib.Analysis.Complex.Exponential
public import Papers.arxiv_2206_06691.Model
public import TauCeti.Analysis.SpecialFunctions.Erf.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Spatial Averaging Kernels and Fourier Transforms

Formalizes the spatial averaging kernels $\rho_1$ (cut-off Gaussian) and $\rho_2$ (uniform
boxcar), their Fourier transforms $\hat{\rho}_1(k)$ and $\hat{\rho}_2(k)$, the spatial
convolution identity on Fourier modes, and the broad-kernel convergence $\rho_1 \to \rho_2$ and
$\hat{\rho}_1(k) \to \hat{\rho}_2(k)$ as $\sigma \to +\infty$ from Sections II.B.2, III, and IV of
Pal and Poria (`arXiv:2206.06691v1`).

## Main declarations

- `kernelFourier`: Fourier transform $\hat{\rho}(k) = \int_{\mathbb{R}} e^{ikx} \rho(|x|)\,dx$ of
  a symmetric spatial averaging kernel.
- `kernelFourier_zero`, `kernelFourier_im_eq_zero`, `norm_kernelFourier_le_one`, and
  `abs_re_kernelFourier_le_one`: basic normalization, reality, and unit-bound properties of
  $\hat{\rho}(k)$.
- `nonlocalWeightedDensity_fourier_mode`: convolution eigenvalue identity
  $\int_{\mathbb{R}} \rho(|x - x'|) e^{ikx'}\,dx' = \hat{\rho}(k) e^{ikx}$.
- `cutoffGaussianKernel`, `isNormalizedKernel_cutoffGaussian`, and `cutoffGaussianKernel_fourier`:
  cut-off Gaussian kernel $\rho_1$ and its closed-form Fourier transform in terms of `Complex.erf`.
- `uniformBoxKernel`, `isNormalizedKernel_uniformBox`, and `uniformBoxKernel_fourier`: uniform
  boxcar kernel $\rho_2$ and its $\sin(kw)/(kw)$ Fourier transform.
- `tendsto_cutoffGaussianKernel_atTop` and `tendsto_cutoffGaussianKernel_fourier_atTop`:
  pointwise and Fourier-space convergence of $\rho_1$ to $\rho_2$ as $\sigma \to +\infty$.

## Source correspondence

- `Vegetation_PRE_Revision.tex` (Section II.B.2, , , and broad-kernel comparison in Sections
  III–IV).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2206_06691

open MeasureTheory Filter Topology

/-! ### Fourier transform of normalized symmetric kernels -/

/-- Fourier transform $\hat{\rho}(k) = \int_{\mathbb{R}} e^{ikx} \rho(|x|)\,dx$ of a spatial
averaging kernel $\rho$. -/
noncomputable def kernelFourier (ρ : ℝ → ℝ) (k : ℝ) : ℂ :=
  ∫ x : ℝ, Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) * (ρ |x| : ℂ)

/-- Definitional expansion of `kernelFourier`. -/
theorem kernelFourier_def (ρ : ℝ → ℝ) (k : ℝ) :
    kernelFourier ρ k =
      ∫ x : ℝ, Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) * (ρ |x| : ℂ) := by
  unfold kernelFourier; rfl

private lemma norm_exp_I_mul (k x : ℝ) :
    ‖Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))‖ = 1 := by
  have h : Complex.I * (k : ℂ) * (x : ℂ) = ((k * x : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

private lemma integrable_kernelFourier_integrand {ρ : ℝ → ℝ} (hρ : IsNormalizedKernel ρ)
    (k : ℝ) :
    Integrable (fun x : ℝ ↦ Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) * (ρ |x| : ℂ)) := by
  rw [isNormalizedKernel_iff] at hρ
  have hmeas_exp :
      AEStronglyMeasurable (fun x : ℝ ↦ Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))) volume :=
    (by fun_prop :
      Continuous (fun x : ℝ ↦ Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)))).aestronglyMeasurable
  have hmeas_rho : AEStronglyMeasurable (fun x : ℝ ↦ (ρ |x| : ℂ)) volume :=
    Complex.continuous_ofReal.comp_aestronglyMeasurable hρ.2.1.aestronglyMeasurable
  refine hρ.2.1.mono' (hmeas_exp.mul hmeas_rho) (Eventually.of_forall fun x ↦ ?_)
  rw [norm_mul, norm_exp_I_mul, one_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (hρ.1 x)]

/-- At wavenumber $k = 0$, the Fourier transform of a normalized kernel equals $1$. -/
theorem kernelFourier_zero {ρ : ℝ → ℝ} (hρ : IsNormalizedKernel ρ) :
    kernelFourier ρ 0 = 1 := by
  rw [isNormalizedKernel_iff] at hρ
  rw [kernelFourier_def]
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, one_mul]
  change (∫ x : ℝ, (RCLike.ofReal (ρ |x|) : ℂ)) = 1
  rw [integral_ofReal, hρ.2.2]
  simp

/-- Because $x \mapsto \rho(|x|)$ is even and integrable, $\hat{\rho}(k)$ is purely real:
$\mathrm{Im}(\hat{\rho}(k)) = 0$ for all $k \in \mathbb{R}$. -/
theorem kernelFourier_im_eq_zero {ρ : ℝ → ℝ} (hρ : IsNormalizedKernel ρ) (k : ℝ) :
    (kernelFourier ρ k).im = 0 := by
  have hint := integrable_kernelFourier_integrand hρ k
  rw [kernelFourier_def]
  change RCLike.im (∫ x : ℝ, Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) * (ρ |x| : ℂ)) = 0
  rw [← integral_im (𝕜 := ℂ) hint]
  have him :
      (fun x : ℝ ↦ RCLike.im (Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) * (ρ |x| : ℂ))) =
        fun x : ℝ ↦ Real.sin (k * x) * ρ |x| := by
    ext x
    have h : Complex.I * (k : ℂ) * (x : ℂ) = ((k * x : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [h, Complex.exp_ofReal_mul_I]
    change (((Real.cos (k * x) : ℂ) + (Real.sin (k * x) : ℂ) * Complex.I) * (ρ |x| : ℂ)).im =
      Real.sin (k * x) * ρ |x|
    simp only [Complex.mul_im, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, zero_mul, one_mul, add_zero, zero_add, mul_comm]
  rw [him]
  have hodd :
      (∫ x : ℝ, Real.sin (k * x) * ρ |x|) = -(∫ x : ℝ, Real.sin (k * x) * ρ |x|) := by
    have hneg :
        (∫ x : ℝ, Real.sin (k * (-1 * x)) * ρ |-1 * x|) =
          ∫ x : ℝ, Real.sin (k * x) * ρ |x| := by
      simpa using
        (Measure.integral_comp_mul_left (fun x : ℝ ↦ Real.sin (k * x) * ρ |x|) (-1))
    have heq : (fun x : ℝ ↦ Real.sin (k * (-1 * x)) * ρ |-1 * x|) =
        fun x : ℝ ↦ -(Real.sin (k * x) * ρ |x|) := by
      ext x
      have habs : |-1 * x| = |x| := by simp
      rw [habs]
      have harg : k * (-1 * x) = -(k * x) := by ring
      rw [harg, Real.sin_neg]
      ring
    rw [heq, integral_neg] at hneg
    exact hneg.symm
  linarith

/-- For any normalized kernel $\rho$ and wavenumber $k \in \mathbb{R}$,
$\|\hat{\rho}(k)\| \le 1$. -/
theorem norm_kernelFourier_le_one {ρ : ℝ → ℝ} (hρ : IsNormalizedKernel ρ) (k : ℝ) :
    ‖kernelFourier ρ k‖ ≤ 1 := by
  have hρ' := hρ
  rw [isNormalizedKernel_iff] at hρ'
  rw [kernelFourier_def]
  calc
    ‖∫ x : ℝ, Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) * (ρ |x| : ℂ)‖
        ≤ ∫ x : ℝ, ‖Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) * (ρ |x| : ℂ)‖ :=
          norm_integral_le_integral_norm _
    _ = ∫ x : ℝ, ρ |x| := by
          congr 1; ext x
          rw [norm_mul, norm_exp_I_mul, one_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (hρ'.1 x)]
    _ = 1 := hρ'.2.2

/-- For any normalized kernel $\rho$ and wavenumber $k \in \mathbb{R}$,
$|\mathrm{Re}(\hat{\rho}(k))| \le 1$. -/
theorem abs_re_kernelFourier_le_one {ρ : ℝ → ℝ} (hρ : IsNormalizedKernel ρ) (k : ℝ) :
    |(kernelFourier ρ k).re| ≤ 1 :=
  (Complex.abs_re_le_norm (kernelFourier ρ k)).trans (norm_kernelFourier_le_one hρ k)

/-- Spatial convolution action of a symmetric kernel on a Fourier mode $x' \mapsto e^{ikx'}$:
$\int_{\mathbb{R}} \rho(|x - x'|) e^{ikx'}\,dx' = \hat{\rho}(k) e^{ikx}$. -/
theorem nonlocalWeightedDensity_fourier_mode (ρ : ℝ → ℝ) (x k : ℝ) :
    (∫ x' : ℝ, (ρ |x - x'| : ℂ) * Complex.exp (Complex.I * (k : ℂ) * (x' : ℂ))) =
      kernelFourier ρ k * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) := by
  have hrew :
      (fun x' : ℝ ↦ (ρ |x - x'| : ℂ) * Complex.exp (Complex.I * (k : ℂ) * (x' : ℂ))) =
        fun x' : ℝ ↦
          ((ρ |x' - x| : ℂ) * Complex.exp (Complex.I * (k : ℂ) * ((x' - x : ℝ) : ℂ))) *
            Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) := by
    ext x'
    rw [abs_sub_comm]
    have hexp : Complex.I * (k : ℂ) * (x' : ℂ) =
        Complex.I * (k : ℂ) * ((x' - x : ℝ) : ℂ) + Complex.I * (k : ℂ) * (x : ℂ) := by
      push_cast; ring
    rw [hexp, Complex.exp_add]
    ring
  rw [hrew, integral_mul_const,
    integral_sub_right_eq_self
      (fun y : ℝ ↦ (ρ |y| : ℂ) * Complex.exp (Complex.I * (k : ℂ) * (y : ℂ))) x,
    kernelFourier_def]
  refine congrArg (· * _) ?_
  congr 1; ext y; ring

/-! ### Cut-off Gaussian kernel $\rho_1$ -/

/-- Cut-off Gaussian averaging kernel $\rho_1(x)$ with width $\sigma > 0$ and cut-off radius
$w > 0$: $\rho_1(x) = \frac{1}{\sigma \sqrt{\pi} \mathrm{erf}(w/\sigma)}
\exp(-x^2/\sigma^2)$ for $|x| \le w$ and $0$ otherwise. -/
noncomputable def cutoffGaussianKernel (σ w x : ℝ) : ℝ :=
  if |x| ≤ w then
    Real.exp (-(x ^ 2 / σ ^ 2)) / (σ * Real.sqrt Real.pi * TauCeti.Real.erf (w / σ))
  else 0

/-- Definitional equation for `cutoffGaussianKernel`. -/
theorem cutoffGaussianKernel_def (σ w x : ℝ) :
    cutoffGaussianKernel σ w x =
      if |x| ≤ w then
        Real.exp (-(x ^ 2 / σ ^ 2)) / (σ * Real.sqrt Real.pi * TauCeti.Real.erf (w / σ))
      else 0 := by
  unfold cutoffGaussianKernel; rfl

/-- Evaluation of `cutoffGaussianKernel` inside the cut-off support $|x| \le w$. -/
@[simp]
theorem cutoffGaussianKernel_of_abs_le {σ w x : ℝ} (hx : |x| ≤ w) :
    cutoffGaussianKernel σ w x =
      Real.exp (-(x ^ 2 / σ ^ 2)) / (σ * Real.sqrt Real.pi * TauCeti.Real.erf (w / σ)) := by
  rw [cutoffGaussianKernel_def]
  exact ite_eq_left_iff.mpr fun h ↦ False.elim (h hx)

/-- Evaluation of `cutoffGaussianKernel` outside the cut-off support $w < |x|$. -/
@[simp]
theorem cutoffGaussianKernel_of_lt_abs {σ w x : ℝ} (hx : w < |x|) :
    cutoffGaussianKernel σ w x = 0 := by
  rw [cutoffGaussianKernel_def]
  exact ite_eq_right_iff.mpr fun h ↦ False.elim (not_le.mpr hx h)

private lemma cutoffGaussian_denom_pos {σ w : ℝ} (hσ : 0 < σ) (hw : 0 < w) :
    0 < σ * Real.sqrt Real.pi * TauCeti.Real.erf (w / σ) :=
  mul_pos (mul_pos hσ (Real.sqrt_pos.mpr Real.pi_pos))
    (TauCeti.Real.erf_pos (div_pos hw hσ))

private lemma cutoffGaussianKernel_eq_indicator (σ w : ℝ) :
    (fun y : ℝ ↦ cutoffGaussianKernel σ w |y|) =
      (Set.Icc (-w) w).indicator
        (fun y : ℝ ↦
          Real.exp (-(y ^ 2 / σ ^ 2)) / (σ * Real.sqrt Real.pi * TauCeti.Real.erf (w / σ))) := by
  ext y
  simp only [cutoffGaussianKernel_def, abs_abs, sq_abs, Set.indicator, Set.mem_Icc, abs_le]

/-- For any $\sigma > 0$ and $w > 0$, the cut-off Gaussian kernel $\rho_1$ is non-negative,
integrable, and normalized to unit integral on $\mathbb{R}$. -/
theorem isNormalizedKernel_cutoffGaussian {σ w : ℝ} (hσ : 0 < σ) (hw : 0 < w) :
    IsNormalizedKernel (cutoffGaussianKernel σ w) := by
  rw [isNormalizedKernel_iff]
  have hden : 0 < σ * Real.sqrt Real.pi * TauCeti.Real.erf (w / σ) :=
    cutoffGaussian_denom_pos hσ hw
  have hcont : Continuous
      (fun y : ℝ ↦
        Real.exp (-(y ^ 2 / σ ^ 2)) / (σ * Real.sqrt Real.pi * TauCeti.Real.erf (w / σ))) := by
    fun_prop
  refine ⟨fun y ↦ ?_, ?_, ?_⟩
  · by_cases hy : |y| ≤ w
    · rw [cutoffGaussianKernel_of_abs_le (by simpa only [abs_abs] using hy)]
      exact div_nonneg (Real.exp_nonneg _) (le_of_lt hden)
    · rw [cutoffGaussianKernel_of_lt_abs (by simpa only [abs_abs] using not_le.mp hy)]
  · rw [cutoffGaussianKernel_eq_indicator]
    exact hcont.continuousOn.integrableOn_Icc.integrable_indicator measurableSet_Icc
  · rw [cutoffGaussianKernel_eq_indicator, integral_indicator measurableSet_Icc,
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith : -w ≤ w)]
    let F : ℝ → ℝ := fun y ↦ TauCeti.Real.erf (y / σ) / (2 * TauCeti.Real.erf (w / σ))
    have herf_ne : TauCeti.Real.erf (w / σ) ≠ 0 :=
      ne_of_gt (TauCeti.Real.erf_pos (div_pos hw hσ))
    have hπ_ne : Real.sqrt Real.pi ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr Real.pi_pos)
    have hσ_ne : σ ≠ 0 := ne_of_gt hσ
    have hderiv : ∀ y ∈ Set.uIcc (-w) w, HasDerivAt F
        (Real.exp (-(y ^ 2 / σ ^ 2)) / (σ * Real.sqrt Real.pi * TauCeti.Real.erf (w / σ))) y := by
      intro y _
      have hy : HasDerivAt (fun t : ℝ ↦ t / σ) (1 / σ) y := by
        simpa using (hasDerivAt_id y).div_const σ
      have herf : HasDerivAt (fun t : ℝ ↦ TauCeti.Real.erf (t / σ))
          ((2 / Real.sqrt Real.pi * Real.exp (-(y / σ) ^ 2)) * (1 / σ)) y :=
        (TauCeti.Real.hasDerivAt_erf (y / σ)).comp y hy
      convert herf.div_const (2 * TauCeti.Real.erf (w / σ)) using 1
      rw [div_pow]
      field_simp [hπ_ne, hσ_ne, herf_ne]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable (-w) w)]
    dsimp [F]
    rw [neg_div, TauCeti.Real.erf_neg]
    field_simp [herf_ne]
    ring

/-- Closed-form Fourier transform $\hat{\rho}_1(k)$ of the cut-off Gaussian kernel for
$\sigma > 0$, $w > 0$, and $k \in \mathbb{R}$:
$$\hat{\rho}_1(k) = \frac{\exp(-(\sigma k / 2)^2)}{2 \mathrm{erf}(w/\sigma)}
\left[\mathrm{erf}\!\left(\frac{w}{\sigma} + \frac{i k \sigma}{2}\right) +
\mathrm{erf}\!\left(\frac{w}{\sigma} - \frac{i k \sigma}{2}\right)\right].$$ -/
theorem cutoffGaussianKernel_fourier {σ w : ℝ} (hσ : 0 < σ) (hw : 0 < w) (k : ℝ) :
    kernelFourier (cutoffGaussianKernel σ w) k =
      (Complex.exp (-((σ * k / 2 : ℂ) ^ 2)) / (2 * (TauCeti.Real.erf (w / σ) : ℂ))) *
        (Complex.erf ((w / σ : ℂ) + Complex.I * (k : ℂ) * (σ : ℂ) / 2) +
          Complex.erf ((w / σ : ℂ) - Complex.I * (k : ℂ) * (σ : ℂ) / 2)) := by
  have herf_ne : (TauCeti.Real.erf (w / σ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt (TauCeti.Real.erf_pos (div_pos hw hσ)))
  have hπ_ne : (Real.sqrt Real.pi : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr Real.pi_pos))
  have hσ_ne : (σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hσ)
  let g : ℝ → ℂ := fun x ↦
    Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) *
      ((Real.exp (-(x ^ 2 / σ ^ 2)) / (σ * Real.sqrt Real.pi * TauCeti.Real.erf (w / σ)) : ℝ) : ℂ)
  have hg_ind :
      (fun x : ℝ ↦
        Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) * (cutoffGaussianKernel σ w |x| : ℂ)) =
        (Set.Icc (-w) w).indicator g := by
    ext x
    simp only [cutoffGaussianKernel_def, abs_abs, sq_abs, Set.indicator, Set.mem_Icc, abs_le, g]
    split_ifs <;> simp
  rw [kernelFourier_def, hg_ind, integral_indicator measurableSet_Icc,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith : -w ≤ w)]
  let C0 : ℂ := Complex.exp (-(((σ : ℂ) * (k : ℂ) / 2) ^ 2)) / (2 * (TauCeti.Real.erf (w / σ) : ℂ))
  let z : ℝ → ℂ := fun x ↦ (x : ℂ) / (σ : ℂ) - Complex.I * (k : ℂ) * (σ : ℂ) / 2
  let G : ℝ → ℂ := fun x ↦ C0 * Complex.erf (z x)
  have hderiv : ∀ x ∈ Set.uIcc (-w) w, HasDerivAt G (g x) x := by
    intro x _
    have hx : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 x := Complex.ofRealCLM.hasDerivAt
    have hz : HasDerivAt z ((σ : ℂ)⁻¹) x := by
      simpa [z, div_eq_mul_inv] using (hx.mul_const ((σ : ℂ)⁻¹)).sub_const
        (Complex.I * (k : ℂ) * (σ : ℂ) / 2)
    have herf : HasDerivAt (fun t : ℝ ↦ Complex.erf (z t))
        (((2 / Real.sqrt Real.pi : ℂ) * Complex.exp (-(z x) ^ 2)) * (σ : ℂ)⁻¹) x :=
      (Complex.hasDerivAt_erf (z x)).comp x hz
    convert herf.const_mul C0 using 1
    simp only [C0, g, z]
    have hexp_alg :
        -(((σ : ℂ) * (k : ℂ) / 2) ^ 2) +
          -(((x : ℂ) / (σ : ℂ) - Complex.I * (k : ℂ) * (σ : ℂ) / 2) ^ 2) =
          Complex.I * (k : ℂ) * (x : ℂ) + -(((x : ℂ) ^ 2 / (σ : ℂ) ^ 2)) := by
      have hi : Complex.I ^ 2 = -1 := Complex.I_sq
      calc
        -(((σ : ℂ) * (k : ℂ) / 2) ^ 2) +
            -(((x : ℂ) / (σ : ℂ) - Complex.I * (k : ℂ) * (σ : ℂ) / 2) ^ 2)
            = -((σ : ℂ) ^ 2 * (k : ℂ) ^ 2 / 4) -
                ((x : ℂ) ^ 2 / (σ : ℂ) ^ 2 - Complex.I * (k : ℂ) * (x : ℂ) +
                  Complex.I ^ 2 * (k : ℂ) ^ 2 * (σ : ℂ) ^ 2 / 4) := by
              field_simp [hσ_ne]; ring
        _ = -((σ : ℂ) ^ 2 * (k : ℂ) ^ 2 / 4) -
              ((x : ℂ) ^ 2 / (σ : ℂ) ^ 2 - Complex.I * (k : ℂ) * (x : ℂ) +
                (-1) * (k : ℂ) ^ 2 * (σ : ℂ) ^ 2 / 4) := by rw [hi]
        _ = Complex.I * (k : ℂ) * (x : ℂ) + -(((x : ℂ) ^ 2 / (σ : ℂ) ^ 2)) := by ring
    have hreal_exp :
        ((Real.exp (-(x ^ 2 / σ ^ 2)) : ℝ) : ℂ) = Complex.exp (-(((x : ℂ) ^ 2 / (σ : ℂ) ^ 2))) := by
      rw [Complex.ofReal_exp]
      push_cast
      rfl
    rw [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_mul, hreal_exp]
    refine Eq.symm ?_
    calc
      Complex.exp (-(((σ : ℂ) * (k : ℂ) / 2) ^ 2)) / (2 * (TauCeti.Real.erf (w / σ) : ℂ)) *
          ((2 / (Real.sqrt Real.pi : ℂ) *
            Complex.exp (-(((x : ℂ) / (σ : ℂ) - Complex.I * (k : ℂ) * (σ : ℂ) / 2) ^ 2))) *
            (σ : ℂ)⁻¹)
          = (Complex.exp (-(((σ : ℂ) * (k : ℂ) / 2) ^ 2)) *
              Complex.exp (-(((x : ℂ) / (σ : ℂ) - Complex.I * (k : ℂ) * (σ : ℂ) / 2) ^ 2))) /
              ((σ : ℂ) * (Real.sqrt Real.pi : ℂ) * (TauCeti.Real.erf (w / σ) : ℂ)) := by
            field_simp [hπ_ne, hσ_ne, herf_ne]
      _ = Complex.exp (-(((σ : ℂ) * (k : ℂ) / 2) ^ 2) +
            -(((x : ℂ) / (σ : ℂ) - Complex.I * (k : ℂ) * (σ : ℂ) / 2) ^ 2)) /
            ((σ : ℂ) * (Real.sqrt Real.pi : ℂ) * (TauCeti.Real.erf (w / σ) : ℂ)) := by
          rw [← Complex.exp_add]
      _ = Complex.exp (Complex.I * (k : ℂ) * (x : ℂ) + -(((x : ℂ) ^ 2 / (σ : ℂ) ^ 2))) /
            ((σ : ℂ) * (Real.sqrt Real.pi : ℂ) * (TauCeti.Real.erf (w / σ) : ℂ)) := by
          rw [hexp_alg]
      _ = Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) *
            (Complex.exp (-(((x : ℂ) ^ 2 / (σ : ℂ) ^ 2))) /
              ((σ : ℂ) * (Real.sqrt Real.pi : ℂ) * (TauCeti.Real.erf (w / σ) : ℂ))) := by
          rw [Complex.exp_add, mul_div_assoc]
  have hcont : Continuous g := by dsimp [g]; fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable (-w) w)]
  dsimp [G, C0, z]
  have hz_neg :
      ((-w : ℝ) : ℂ) / (σ : ℂ) - Complex.I * (k : ℂ) * (σ : ℂ) / 2 =
        -((w / σ : ℂ) + Complex.I * (k : ℂ) * (σ : ℂ) / 2) := by
    push_cast; ring
  rw [hz_neg, Complex.erf_neg]
  ring

/-! ### Uniform boxcar kernel $\rho_2$ -/

/-- Uniform boxcar averaging kernel $\rho_2(x) = \frac{1}{2w}$ for $|x| \le w$ and $0$
otherwise. -/
noncomputable def uniformBoxKernel (w x : ℝ) : ℝ :=
  if |x| ≤ w then 1 / (2 * w) else 0

/-- Definitional equation for `uniformBoxKernel`. -/
theorem uniformBoxKernel_def (w x : ℝ) :
    uniformBoxKernel w x = if |x| ≤ w then 1 / (2 * w) else 0 := by
  unfold uniformBoxKernel; rfl

/-- Evaluation of `uniformBoxKernel` inside $|x| \le w$. -/
@[simp]
theorem uniformBoxKernel_of_abs_le {w x : ℝ} (hx : |x| ≤ w) :
    uniformBoxKernel w x = 1 / (2 * w) := by
  rw [uniformBoxKernel_def]
  exact ite_eq_left_iff.mpr fun h ↦ False.elim (h hx)

/-- Evaluation of `uniformBoxKernel` outside $w < |x|$. -/
@[simp]
theorem uniformBoxKernel_of_lt_abs {w x : ℝ} (hx : w < |x|) :
    uniformBoxKernel w x = 0 := by
  rw [uniformBoxKernel_def]
  exact ite_eq_right_iff.mpr fun h ↦ False.elim (not_le.mpr hx h)

private lemma uniformBoxKernel_eq_indicator (w : ℝ) :
    (fun y : ℝ ↦ uniformBoxKernel w |y|) =
      (Set.Icc (-w) w).indicator (fun _ : ℝ ↦ 1 / (2 * w)) := by
  ext y
  simp only [uniformBoxKernel_def, abs_abs, Set.indicator, Set.mem_Icc, abs_le]

/-- For any $w > 0$, the uniform boxcar kernel $\rho_2$ is non-negative, integrable, and
normalized to unit integral on $\mathbb{R}$. -/
theorem isNormalizedKernel_uniformBox {w : ℝ} (hw : 0 < w) :
    IsNormalizedKernel (uniformBoxKernel w) := by
  rw [isNormalizedKernel_iff]
  refine ⟨fun y ↦ ?_, ?_, ?_⟩
  · by_cases hy : |y| ≤ w
    · rw [uniformBoxKernel_of_abs_le (by simpa only [abs_abs] using hy)]
      positivity
    · rw [uniformBoxKernel_of_lt_abs (by simpa only [abs_abs] using not_le.mp hy)]
  · rw [uniformBoxKernel_eq_indicator]
    exact continuousOn_const.integrableOn_Icc.integrable_indicator measurableSet_Icc
  · rw [uniformBoxKernel_eq_indicator, integral_indicator measurableSet_Icc,
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith : -w ≤ w),
      intervalIntegral.integral_const, smul_eq_mul]
    have hw_ne : w ≠ 0 := ne_of_gt hw
    field_simp [hw_ne]
    ring

/-- Closed-form Fourier transform $\hat{\rho}_2(k) = \frac{\sin(kw)}{kw}$ of the uniform boxcar
kernel for $w > 0$ and $k \ne 0$. -/
theorem uniformBoxKernel_fourier {w : ℝ} (hw : 0 < w) {k : ℝ} (hk : k ≠ 0) :
    kernelFourier (uniformBoxKernel w) k = (Real.sin (k * w) / (k * w) : ℂ) := by
  have hk_ne : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk
  have hw_ne : (w : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hw)
  have hi_ne : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
  let g : ℝ → ℂ := fun x ↦
    Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) * ((1 / (2 * w) : ℝ) : ℂ)
  have hg_ind :
      (fun x : ℝ ↦
        Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) * (uniformBoxKernel w |x| : ℂ)) =
        (Set.Icc (-w) w).indicator g := by
    ext x
    simp only [uniformBoxKernel_def, abs_abs, Set.indicator, Set.mem_Icc, abs_le, g]
    split_ifs <;> simp
  rw [kernelFourier_def, hg_ind, integral_indicator measurableSet_Icc,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith : -w ≤ w)]
  let H : ℝ → ℂ := fun x ↦
    Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) / (Complex.I * (k : ℂ) * (2 * (w : ℂ)))
  have hderiv : ∀ x ∈ Set.uIcc (-w) w, HasDerivAt H (g x) x := by
    intro x _
    have hx : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 x := Complex.ofRealCLM.hasDerivAt
    have hlin : HasDerivAt (fun t : ℝ ↦ Complex.I * (k : ℂ) * (t : ℂ)) (Complex.I * (k : ℂ)) x := by
      simpa using hx.const_mul (Complex.I * (k : ℂ))
    have hexp := (Complex.hasDerivAt_exp (Complex.I * (k : ℂ) * (x : ℂ))).comp x hlin
    have hH : H = fun t : ℝ ↦
        (Complex.exp ∘ fun s : ℝ ↦ Complex.I * (k : ℂ) * (s : ℂ)) t /
          (Complex.I * (k : ℂ) * (2 * (w : ℂ))) := rfl
    rw [hH]
    convert hexp.div_const (Complex.I * (k : ℂ) * (2 * (w : ℂ))) using 1
    dsimp [g]
    push_cast
    field_simp [hi_ne, hk_ne, hw_ne]
  have hg_cont : Continuous g := by dsimp [g]; fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hg_cont.intervalIntegrable (-w) w)]
  dsimp [H]
  have hp : Complex.I * (k : ℂ) * (w : ℂ) = ((k * w : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  have hm : Complex.I * (k : ℂ) * ((-w : ℝ) : ℂ) = ((-(k * w) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [hp, hm, Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
  push_cast
  field_simp [hi_ne, hk_ne, hw_ne]
  ring

/-! ### Broad-kernel convergence as $\sigma \to +\infty$ -/

/-- Pointwise convergence of the cut-off Gaussian kernel $\rho_1$ to the uniform boxcar kernel
$\rho_2$ as the Gaussian width $\sigma \to +\infty$. -/
theorem tendsto_cutoffGaussianKernel_atTop {w : ℝ} (hw : 0 < w) (x : ℝ) :
    Tendsto (fun σ : ℝ ↦ cutoffGaussianKernel σ w x) atTop (nhds (uniformBoxKernel w x)) := by
  by_cases hx : |x| ≤ w
  · simp only [cutoffGaussianKernel_of_abs_le hx, uniformBoxKernel_of_abs_le hx]
    have hnum : Tendsto (fun σ : ℝ ↦ Real.exp (-(x ^ 2 / σ ^ 2))) atTop (nhds 1) := by
      have harg : Tendsto (fun σ : ℝ ↦ -(x ^ 2 / σ ^ 2)) atTop (nhds 0) := by
        have hsq : Tendsto (fun σ : ℝ ↦ σ ^ 2) atTop atTop :=
          tendsto_pow_atTop (by norm_num : 2 ≠ 0)
        simpa using (tendsto_const_nhds.div_atTop hsq).neg
      have hcomp : Tendsto (Real.exp ∘ fun σ : ℝ ↦ -(x ^ 2 / σ ^ 2)) atTop (nhds (Real.exp 0)) :=
        (Real.continuous_exp.tendsto 0).comp harg
      simpa [Function.comp_def] using hcomp
    have hratio_arg : Tendsto (fun σ : ℝ ↦ w / σ) atTop (nhdsWithin 0 {0}ᶜ) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨tendsto_const_nhds.div_atTop tendsto_id, ?_⟩
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with σ hσ
      exact Set.mem_compl_singleton_iff.mpr (ne_of_gt (div_pos hw hσ))
    have herf_slope :
        Tendsto (fun t : ℝ ↦ TauCeti.Real.erf t / t) (nhdsWithin 0 {0}ᶜ)
          (nhds (2 / Real.sqrt Real.pi)) := by
      have hd := (TauCeti.Real.hasDerivAt_erf 0).tendsto_slope_zero
      simp only [TauCeti.Real.erf_zero, sub_zero, zero_add, zero_pow (by norm_num : 2 ≠ 0),
        neg_zero, Real.exp_zero, mul_one, smul_eq_mul, inv_mul_eq_div] at hd
      exact hd
    have herf_lim :
        Tendsto (fun σ : ℝ ↦ TauCeti.Real.erf (w / σ) / (w / σ)) atTop
          (nhds (2 / Real.sqrt Real.pi)) :=
      herf_slope.comp hratio_arg
    have hπ_ne : Real.sqrt Real.pi ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr Real.pi_pos)
    have hden :
        Tendsto (fun σ : ℝ ↦ σ * Real.sqrt Real.pi * TauCeti.Real.erf (w / σ)) atTop
          (nhds (2 * w)) := by
      have heq :
          (fun σ : ℝ ↦ σ * Real.sqrt Real.pi * TauCeti.Real.erf (w / σ)) =ᶠ[atTop]
            fun σ : ℝ ↦
              (2 * w) * ((Real.sqrt Real.pi / 2) * (TauCeti.Real.erf (w / σ) / (w / σ))) := by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with σ hσ
        have hσ_ne : σ ≠ 0 := ne_of_gt hσ
        field_simp [hσ_ne]
      refine Tendsto.congr' heq.symm ?_
      have hlim :
          Tendsto
            (fun σ : ℝ ↦
              (2 * w) * ((Real.sqrt Real.pi / 2) * (TauCeti.Real.erf (w / σ) / (w / σ))))
            atTop (nhds ((2 * w) * ((Real.sqrt Real.pi / 2) * (2 / Real.sqrt Real.pi)))) :=
        tendsto_const_nhds.mul (tendsto_const_nhds.mul herf_lim)
      convert hlim using 1
      field_simp [hπ_ne]
    exact hnum.div hden (by linarith)
  · have hlt : w < |x| := not_le.mp hx
    simp only [cutoffGaussianKernel_of_lt_abs hlt, uniformBoxKernel_of_lt_abs hlt]
    exact tendsto_const_nhds

private lemma cutoffGaussianKernel_le_bound {σ w x : ℝ} (hσ : 1 ≤ σ) (hw : 0 < w) :
    cutoffGaussianKernel σ w |x| ≤ if |x| ≤ w then Real.exp (w ^ 2) / (2 * w) else 0 := by
  by_cases hx : |x| ≤ w
  · rw [cutoffGaussianKernel_of_abs_le (by simpa only [abs_abs] using hx),
      ite_eq_left_iff.mpr (fun h ↦ False.elim (h hx)), sq_abs]
    have hσ_pos : 0 < σ := by linarith
    have hwσ_nonneg : 0 ≤ w / σ := div_nonneg (le_of_lt hw) (le_of_lt hσ_pos)
    have hπ_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
    have hmono : (w / σ) * Real.exp (-w ^ 2) ≤ ∫ t in (0 : ℝ)..(w / σ), Real.exp (-t ^ 2) := by
      have hconst :
          (∫ _t in (0 : ℝ)..(w / σ), Real.exp (-w ^ 2)) = (w / σ) * Real.exp (-w ^ 2) := by
        simp
      rw [← hconst]
      refine intervalIntegral.integral_mono_on hwσ_nonneg intervalIntegrable_const
        ((by fun_prop : Continuous (fun t : ℝ ↦ Real.exp (-t ^ 2))).intervalIntegrable 0 (w / σ))
        (fun t ht ↦ ?_)
      rw [Real.exp_le_exp]
      have ht_le_w : t ≤ w := by
        calc
          t ≤ w / σ := ht.2
          _ ≤ w / 1 := div_le_div_of_nonneg_left (le_of_lt hw) zero_lt_one hσ
          _ = w := div_one w
      nlinarith [ht.1]
    have herf_lb :
        2 * w * Real.exp (-w ^ 2) ≤ σ * Real.sqrt Real.pi * TauCeti.Real.erf (w / σ) := by
      rw [TauCeti.Real.erf_def]
      have hmul := mul_le_mul_of_nonneg_left hmono
        (show (0 : ℝ) ≤ σ * Real.sqrt Real.pi * (2 / Real.sqrt Real.pi) by positivity)
      have hπ_ne : Real.sqrt Real.pi ≠ 0 := ne_of_gt hπ_pos
      have hσ_ne : σ ≠ 0 := ne_of_gt hσ_pos
      have hlhs :
          σ * Real.sqrt Real.pi * (2 / Real.sqrt Real.pi) * ((w / σ) * Real.exp (-w ^ 2)) =
            2 * w * Real.exp (-w ^ 2) := by
        field_simp [hπ_ne, hσ_ne]
      linarith
    have hnum_le : Real.exp (-(x ^ 2 / σ ^ 2)) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have : 0 ≤ x ^ 2 / σ ^ 2 := by positivity
      linarith
    have hlb_pos : 0 < 2 * w * Real.exp (-w ^ 2) := by positivity
    calc
      Real.exp (-(x ^ 2 / σ ^ 2)) / (σ * Real.sqrt Real.pi * TauCeti.Real.erf (w / σ))
          ≤ 1 / (2 * w * Real.exp (-w ^ 2)) :=
            div_le_div₀ zero_le_one hnum_le hlb_pos herf_lb
      _ = Real.exp (w ^ 2) / (2 * w) := by
            rw [Real.exp_neg]
            field_simp [ne_of_gt hw, Real.exp_ne_zero (w ^ 2)]
  · have hlt : w < |x| := not_le.mp hx
    rw [cutoffGaussianKernel_of_lt_abs (by simpa only [abs_abs] using hlt),
      ite_eq_right_iff.mpr (fun h ↦ False.elim (hx h))]

/-- Convergence of the Fourier transform $\hat{\rho}_1(k) \to \hat{\rho}_2(k)$ for every
wavenumber $k \in \mathbb{R}$ as the cut-off Gaussian width $\sigma \to +\infty$. -/
theorem tendsto_cutoffGaussianKernel_fourier_atTop {w : ℝ} (hw : 0 < w) (k : ℝ) :
    Tendsto (fun σ : ℝ ↦ kernelFourier (cutoffGaussianKernel σ w) k) atTop
      (nhds (kernelFourier (uniformBoxKernel w) k)) := by
  simp only [kernelFourier_def]
  let bound : ℝ → ℝ := fun x ↦ if |x| ≤ w then Real.exp (w ^ 2) / (2 * w) else 0
  have hbound_int : Integrable bound := by
    have heq : bound = (Set.Icc (-w) w).indicator (fun _ : ℝ ↦ Real.exp (w ^ 2) / (2 * w)) := by
      ext x
      simp only [bound, Set.indicator, Set.mem_Icc, abs_le]
    rw [heq]
    exact continuousOn_const.integrableOn_Icc.integrable_indicator measurableSet_Icc
  refine tendsto_integral_filter_of_dominated_convergence bound ?_ ?_ hbound_int ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with σ hσ
    exact (integrable_kernelFourier_integrand
      (isNormalizedKernel_cutoffGaussian hσ hw) k).aestronglyMeasurable
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with σ hσ
    refine Eventually.of_forall fun x ↦ ?_
    have hσ_pos : 0 < σ := by linarith
    have hρ_nonneg : 0 ≤ cutoffGaussianKernel σ w |x| :=
      (isNormalizedKernel_iff (cutoffGaussianKernel σ w)).mp
        (isNormalizedKernel_cutoffGaussian hσ_pos hw) |>.1 x
    rw [norm_mul, norm_exp_I_mul, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hρ_nonneg]
    exact cutoffGaussianKernel_le_bound hσ hw
  · refine Eventually.of_forall fun x ↦ ?_
    exact tendsto_const_nhds.mul
      ((Complex.continuous_ofReal.tendsto (uniformBoxKernel w |x|)).comp
        (tendsto_cutoffGaussianKernel_atTop hw |x|))

end Papers.arxiv_2206_06691
