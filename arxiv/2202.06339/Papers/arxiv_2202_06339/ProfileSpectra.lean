module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. Douglas Wright, "A simple model of
   radiating solitary waves", arXiv:2202.06339, https://arxiv.org/abs/2202.06339. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.InghamInequality.Upper
public import PaperLib.Analysis.Sobolev.WeightedExponential.Basic
public import PaperLib.Analysis.SpecialFunctions.HyperbolicSecant
public import Papers.arxiv_2202_06339.Model

import PaperLib.Analysis.Sobolev.WeightedExponential.Correlations
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import TauCeti.Analysis.Fourier.ExpNegAbs
public import PaperLib.Analysis.Fourier.HyperbolicSecantExt

/-!
# A Simple Model of Radiating Solitary Waves: Canonical Profile Spectra

This module formalizes the four canonical solitary-wave profiles analyzed in Subsections 5.1–5.4
of J. Douglas Wright's model of radiating solitary waves (`arXiv:2202.06339v1`), establishing their
exponentially weighted `W^{1,\infty}` regularity (`MeasureTheory.MemExpW1Infty`), exact Fourier
transforms under the paper's `(2π)⁻¹` normalization (`Papers.arxiv_2202_06339.paperFourierReal`),
leading asymptotic radiation-damping rates `2 π² ‖paperFourierReal q ω‖²`, and spectral positivity
or resonance-vanishing behavior:

1. **Hyperbolic secant profile** `q = Real.sech` (`Real.sech x = (cosh x)⁻¹`): belongs to
   `MemExpW1Infty 1` (and hence `MemExpW1Infty ρ` for every `ρ ≤ 1`), satisfies
   `paperFourierReal Real.sech ω = (2 cosh(π ω / 2))⁻¹`, and has strictly positive leading damping
   rate `(π² / 2) (cosh(π ω / 2))⁻¹²` at all frequencies `ω : ℝ`.
2. **Gaussian profile** `q(x) = exp(-x²)`: belongs to `MemExpW1Infty ρ` for every `ρ : ℝ`,
   satisfies `paperFourierReal gaussianProfile ω = (√π / (2π)) exp(-ω² / 4)`, and has strictly
   positive super-exponentially small leading damping rate `(π / 2) exp(-ω² / 2)` at all `ω : ℝ`.
3. **Peakon profile** `q(x) = exp(-|x|)`: belongs to `MemExpW1Infty 1` (and hence `MemExpW1Infty ρ`
   for every `ρ ≤ 1`), satisfies `paperFourierReal peakonProfile ω = 1 / (π (1 + ω²))`, and has
   strictly positive algebraically decaying leading rate `2 / (1 + ω²)²` at all `ω : ℝ`.
4. **Unit tent profile** `q = Fourier.tentKernel` (`Fourier.tentKernel x = max (1 - |x|) 0`):
   compactly supported, so it belongs to `MemExpW1Infty ρ` for every `ρ : ℝ`, with
   `paperFourierReal Fourier.tentKernel ω = (2π)⁻¹ sinc(ω / 2)²` and leading rate
   `(1 / 2) sinc(ω / 2)⁴`, which vanishes at every nonzero even multiple `ω = 2π k` (`k ≠ 0`) and
   is strictly positive at every odd multiple `ω = (2k + 1) π` (`k : ℤ`).

## Main declarations

- **Hyperbolic secant profile (`Real.sech`)**:
  `Papers.arxiv_2202_06339.memExpW1Infty_sech`,
  `Papers.arxiv_2202_06339.memExpW1Infty_sech_of_le`,
  `Papers.arxiv_2202_06339.paperFourierReal_sech`,
  `Papers.arxiv_2202_06339.two_pi_sq_norm_paperFourierReal_sech`,
  `Papers.arxiv_2202_06339.two_pi_sq_norm_paperFourierReal_sech_pos`.
- **Gaussian profile**: `Papers.arxiv_2202_06339.gaussianProfile`,
  `Papers.arxiv_2202_06339.gaussianProfile_def`, `Papers.arxiv_2202_06339.gaussianProfile_zero`,
  `Papers.arxiv_2202_06339.gaussianProfile_neg`,
  `Papers.arxiv_2202_06339.continuous_gaussianProfile`,
  `Papers.arxiv_2202_06339.gaussianProfile_pos`,
  `Papers.arxiv_2202_06339.memExpW1Infty_gaussianProfile`,
  `Papers.arxiv_2202_06339.paperFourierReal_gaussianProfile`,
  `Papers.arxiv_2202_06339.two_pi_sq_norm_paperFourierReal_gaussianProfile`,
  `Papers.arxiv_2202_06339.two_pi_sq_norm_paperFourierReal_gaussianProfile_pos`.
- **Peakon profile**: `Papers.arxiv_2202_06339.peakonProfile`,
  `Papers.arxiv_2202_06339.peakonProfile_def`, `Papers.arxiv_2202_06339.peakonProfile_zero`,
  `Papers.arxiv_2202_06339.peakonProfile_neg`,
  `Papers.arxiv_2202_06339.continuous_peakonProfile`,
  `Papers.arxiv_2202_06339.peakonProfile_pos`,
  `Papers.arxiv_2202_06339.memExpW1Infty_peakonProfile`,
  `Papers.arxiv_2202_06339.memExpW1Infty_peakonProfile_of_le`,
  `Papers.arxiv_2202_06339.paperFourierReal_peakonProfile`,
  `Papers.arxiv_2202_06339.two_pi_sq_norm_paperFourierReal_peakonProfile`,
  `Papers.arxiv_2202_06339.two_pi_sq_norm_paperFourierReal_peakonProfile_pos`.
- **Unit tent profile (`Fourier.tentKernel`)**:
  `Papers.arxiv_2202_06339.memExpW1Infty_tentKernel`,
  `Papers.arxiv_2202_06339.paperFourierReal_tentKernel`,
  `Papers.arxiv_2202_06339.two_pi_sq_norm_paperFourierReal_tentKernel`,
  `Papers.arxiv_2202_06339.paperFourierReal_tentKernel_two_pi_mul`,
  `Papers.arxiv_2202_06339.two_pi_sq_norm_paperFourierReal_tentKernel_two_pi_mul`,
  `Papers.arxiv_2202_06339.two_pi_sq_norm_paperFourierReal_tentKernel_odd_pi_pos`.

## Source correspondence

- Specification file: `simplestmodel.tex`:
  - Section 5.1 (`lines 780–786`), `q(x) = sech(x)`: `memExpW1Infty_sech`,
    `memExpW1Infty_sech_of_le`, `paperFourierReal_sech`, `two_pi_sq_norm_paperFourierReal_sech`,
    `two_pi_sq_norm_paperFourierReal_sech_pos`.
  - Section 5.2 (`lines 790–796`), `q(x) = exp(-x²)`: `gaussianProfile`,
    `memExpW1Infty_gaussianProfile`, `paperFourierReal_gaussianProfile`,
    `two_pi_sq_norm_paperFourierReal_gaussianProfile`,
    `two_pi_sq_norm_paperFourierReal_gaussianProfile_pos`.
  - Section 5.3 (`lines 799–806`), `q(x) = exp(-|x|)`: `peakonProfile`,
    `memExpW1Infty_peakonProfile`, `memExpW1Infty_peakonProfile_of_le`,
    `paperFourierReal_peakonProfile`, `two_pi_sq_norm_paperFourierReal_peakonProfile`,
    `two_pi_sq_norm_paperFourierReal_peakonProfile_pos`.
  - Section 5.4 (`lines 809–816`), `q(x) = (1 - |x|)_+`: `memExpW1Infty_tentKernel`,
    `paperFourierReal_tentKernel`, `two_pi_sq_norm_paperFourierReal_tentKernel`,
    `paperFourierReal_tentKernel_two_pi_mul`,
    `two_pi_sq_norm_paperFourierReal_tentKernel_two_pi_mul`,
    `two_pi_sq_norm_paperFourierReal_tentKernel_odd_pi_pos`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory

namespace Papers.arxiv_2202_06339

private lemma two_pi_sq_norm_of_eq_ofReal {q : ℝ → ℝ} {ω c : ℝ}
    (h : paperFourierReal q ω = (c : ℂ)) :
    2 * Real.pi ^ 2 * ‖paperFourierReal q ω‖ ^ 2 = 2 * Real.pi ^ 2 * c ^ 2 := by
  rw [h, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-! ### 1. Hyperbolic Secant Profile (`q(x) = Real.sech x = (cosh x)⁻¹`) -/

/-- The hyperbolic secant profile `Real.sech` belongs to the exponentially weighted Sobolev space
`MemExpW1Infty 1`. -/
theorem memExpW1Infty_sech : MeasureTheory.MemExpW1Infty 1 Real.sech := by
  have hfun : Real.sech = fun x : ℝ ↦ (Real.cosh x)⁻¹ := funext Real.sech_def
  have hexp_inv (x : ℝ) : Real.exp |x| * (Real.cosh x)⁻¹ ≤ 2 := by
    have hcosh : Real.exp |x| ≤ 2 * Real.cosh x := by
      rw [← Real.cosh_abs, Real.cosh_eq]
      linarith [Real.exp_pos (-|x|)]
    calc Real.exp |x| * (Real.cosh x)⁻¹
        ≤ (2 * Real.cosh x) * (Real.cosh x)⁻¹ :=
          mul_le_mul_of_nonneg_right hcosh (inv_nonneg.mpr (Real.cosh_pos x).le)
      _ = 2 := mul_inv_cancel_right₀ (Real.cosh_pos x).ne' 2
  refine MeasureTheory.memExpW1Infty_of_contDiff Real.contDiff_sech ⟨2, fun x ↦ ?_⟩ ⟨2, fun x ↦ ?_⟩
  · rw [one_mul, Real.sech_def, abs_of_pos (inv_pos.mpr (Real.cosh_pos x))]
    exact hexp_inv x
  · have hd : HasDerivAt Real.sech (-Real.sinh x / Real.cosh x ^ 2) x := by
      rw [hfun]
      exact (Real.hasDerivAt_cosh x).inv (Real.cosh_pos x).ne'
    have hsinh_le : |Real.sinh x| ≤ Real.cosh x := by
      rw [Real.abs_sinh, ← Real.cosh_abs x]
      exact (Real.sinh_lt_cosh |x|).le
    have hderiv_le : |deriv Real.sech x| ≤ (Real.cosh x)⁻¹ := by
      rw [hd.deriv, abs_div, abs_neg, abs_of_pos (pow_pos (Real.cosh_pos x) 2)]
      calc |Real.sinh x| / Real.cosh x ^ 2
          ≤ Real.cosh x / Real.cosh x ^ 2 :=
            div_le_div_of_nonneg_right hsinh_le (sq_nonneg _)
        _ = (Real.cosh x)⁻¹ := by
            rw [sq, div_mul_eq_div_div, div_self (Real.cosh_pos x).ne', one_div]
    rw [one_mul]
    exact (mul_le_mul_of_nonneg_left hderiv_le (Real.exp_pos |x|).le).trans (hexp_inv x)

/-- The hyperbolic secant profile `Real.sech` belongs to `MemExpW1Infty ρ` for every exponential
weight `ρ ≤ 1`. -/
theorem memExpW1Infty_sech_of_le {ρ : ℝ} (hρ : ρ ≤ 1) :
    MeasureTheory.MemExpW1Infty ρ Real.sech :=
  memExpW1Infty_sech.mono hρ

/-- Exact Fourier transform of `Real.sech` in the paper's `(2π)⁻¹` normalization:
`paperFourierReal Real.sech ω = (2 * cosh (π * ω / 2))⁻¹`. -/
theorem paperFourierReal_sech (ω : ℝ) :
    paperFourierReal Real.sech ω = (((2 * Real.cosh (Real.pi * ω / 2))⁻¹ : ℝ) : ℂ) := by
  rw [paperFourierReal_def, paperFourier_def]
  have hint : (∫ x : ℝ, Complex.exp (-Complex.I * (ω : ℂ) * (x : ℂ)) * (Real.sech x : ℂ)) =
      ∫ x : ℝ, Complex.exp (-Complex.I * (ω : ℂ) * (x : ℂ)) / Complex.cosh (x : ℂ) := by
    congr 1; ext x
    rw [Real.sech_def, Complex.ofReal_inv, Complex.ofReal_cosh, div_eq_mul_inv]
  rw [hint, Real.integral_cexp_neg_I_mul_div_cosh_one ω]
  have hpi : (Real.pi : ℝ) ≠ 0 := Real.pi_pos.ne'
  have hcosh : Real.cosh (Real.pi * ω / 2) ≠ 0 := (Real.cosh_pos _).ne'
  rw [show (2 * (Real.pi : ℂ))⁻¹ = (((2 * Real.pi)⁻¹ : ℝ) : ℂ) by push_cast; rfl,
    ← Complex.ofReal_mul]
  congr 1
  field_simp

/-- Leading radiation-damping rate `2 * π ^ 2 * ‖paperFourierReal Real.sech ω‖ ^ 2` for the
hyperbolic secant profile: `(π ^ 2 / 2) * (cosh (π * ω / 2))⁻¹ ^ 2`. -/
theorem two_pi_sq_norm_paperFourierReal_sech (ω : ℝ) :
    2 * Real.pi ^ 2 * ‖paperFourierReal Real.sech ω‖ ^ 2 =
      (Real.pi ^ 2 / 2) * (Real.cosh (Real.pi * ω / 2))⁻¹ ^ 2 := by
  rw [two_pi_sq_norm_of_eq_ofReal (paperFourierReal_sech ω), mul_inv]
  ring

/-- Strict positivity of `2 * π ^ 2 * ‖paperFourierReal Real.sech ω‖ ^ 2` for every frequency
`ω : ℝ`. -/
theorem two_pi_sq_norm_paperFourierReal_sech_pos (ω : ℝ) :
    0 < 2 * Real.pi ^ 2 * ‖paperFourierReal Real.sech ω‖ ^ 2 := by
  rw [two_pi_sq_norm_paperFourierReal_sech]
  have hcosh : 0 < (Real.cosh (Real.pi * ω / 2))⁻¹ := inv_pos.mpr (Real.cosh_pos _)
  positivity

/-! ### 2. Gaussian Profile (`q(x) = exp (-x²)`) -/

/-- Canonical Gaussian solitary-wave profile `q(x) = exp (-(x ^ 2))`. -/
def gaussianProfile (x : ℝ) : ℝ :=
  Real.exp (-(x ^ 2))

/-- Defining formula for `Papers.arxiv_2202_06339.gaussianProfile`. -/
theorem gaussianProfile_def (x : ℝ) : gaussianProfile x = Real.exp (-(x ^ 2)) :=
  rfl

@[simp, grind =]
theorem gaussianProfile_zero : gaussianProfile 0 = 1 := by
  rw [gaussianProfile_def]
  simp

@[simp, grind =]
theorem gaussianProfile_neg (x : ℝ) : gaussianProfile (-x) = gaussianProfile x := by
  rw [gaussianProfile_def, gaussianProfile_def, neg_sq]

/-- Continuity of `Papers.arxiv_2202_06339.gaussianProfile` on `ℝ`. -/
@[continuity, fun_prop]
theorem continuous_gaussianProfile : Continuous gaussianProfile := by
  rw [show gaussianProfile = fun x : ℝ ↦ Real.exp (-(x ^ 2)) from funext gaussianProfile_def]
  fun_prop

/-- Strict positivity of `Papers.arxiv_2202_06339.gaussianProfile` at every `x : ℝ`. -/
theorem gaussianProfile_pos (x : ℝ) : 0 < gaussianProfile x := by
  rw [gaussianProfile_def]
  exact Real.exp_pos _

/-- The Gaussian profile `gaussianProfile` belongs to `MemExpW1Infty ρ` for every exponential
weight `ρ : ℝ`. -/
theorem memExpW1Infty_gaussianProfile (ρ : ℝ) :
    MeasureTheory.MemExpW1Infty ρ gaussianProfile := by
  rw [show gaussianProfile = fun x : ℝ ↦ Real.exp (-(x ^ 2)) from funext gaussianProfile_def]
  exact MeasureTheory.memExpW1Infty_gaussian ρ

/-- Exact Fourier transform of `gaussianProfile` in the paper's `(2π)⁻¹` normalization:
`paperFourierReal gaussianProfile ω = (√π / (2π)) * exp (-(ω ^ 2) / 4)`. -/
theorem paperFourierReal_gaussianProfile (ω : ℝ) :
    paperFourierReal gaussianProfile ω =
      (((Real.sqrt Real.pi / (2 * Real.pi)) * Real.exp (-(ω ^ 2) / 4) : ℝ) : ℂ) := by
  rw [paperFourierReal_def, paperFourier_def]
  have hint : (∫ x : ℝ, Complex.exp (-Complex.I * (ω : ℂ) * (x : ℂ)) * (gaussianProfile x : ℂ)) =
      ∫ x : ℝ, Complex.exp (Complex.I * -(ω : ℂ) * (x : ℂ)) *
        Complex.exp (-(1 : ℂ) * (x : ℂ) ^ 2) := by
    congr 1; ext x
    rw [gaussianProfile_def, Complex.ofReal_exp]
    congr 1 <;> congr 1
    · ring
    · push_cast; ring
  have hgauss := fourierIntegral_gaussian (b := (1 : ℂ)) (by simp) (-(ω : ℂ))
  have hsqrt : ((Real.pi : ℂ) / 1) ^ (1 / 2 : ℂ) = (Real.sqrt Real.pi : ℂ) := by
    rw [div_one, Real.sqrt_eq_rpow, Complex.ofReal_cpow Real.pi_pos.le]
    push_cast
    rfl
  have hexp : Complex.exp (-(-(ω : ℂ)) ^ 2 / (4 * 1)) = (Real.exp (-(ω ^ 2) / 4) : ℂ) := by
    rw [Complex.ofReal_exp]
    congr 1
    push_cast
    ring
  rw [hint, hgauss, hsqrt, hexp,
    show (2 * (Real.pi : ℂ))⁻¹ = (((2 * Real.pi)⁻¹ : ℝ) : ℂ) by push_cast; rfl,
    ← Complex.ofReal_mul, ← Complex.ofReal_mul]
  congr 1
  ring

/-- Leading radiation-damping rate `2 * π ^ 2 * ‖paperFourierReal gaussianProfile ω‖ ^ 2` for the
Gaussian profile: `(π / 2) * exp (-(ω ^ 2) / 2)`. -/
theorem two_pi_sq_norm_paperFourierReal_gaussianProfile (ω : ℝ) :
    2 * Real.pi ^ 2 * ‖paperFourierReal gaussianProfile ω‖ ^ 2 =
      (Real.pi / 2) * Real.exp (-(ω ^ 2) / 2) := by
  rw [two_pi_sq_norm_of_eq_ofReal (paperFourierReal_gaussianProfile ω), mul_pow, div_pow,
    Real.sq_sqrt Real.pi_pos.le, sq (Real.exp _), ← Real.exp_add]
  have hpi : (Real.pi : ℝ) ≠ 0 := Real.pi_pos.ne'
  have hexp : -(ω ^ 2) / 4 + -(ω ^ 2) / 4 = -(ω ^ 2) / 2 := by ring
  rw [hexp]
  field_simp

/-- Strict positivity of `2 * π ^ 2 * ‖paperFourierReal gaussianProfile ω‖ ^ 2` for every frequency
`ω : ℝ`. -/
theorem two_pi_sq_norm_paperFourierReal_gaussianProfile_pos (ω : ℝ) :
    0 < 2 * Real.pi ^ 2 * ‖paperFourierReal gaussianProfile ω‖ ^ 2 := by
  rw [two_pi_sq_norm_paperFourierReal_gaussianProfile]
  positivity

/-! ### 3. Peakon Profile (`q(x) = exp (-|x|)`) -/

/-- Canonical non-analytic peakon profile `q(x) = exp (-|x|)`. -/
def peakonProfile (x : ℝ) : ℝ :=
  Real.exp (-|x|)

/-- Defining formula for `Papers.arxiv_2202_06339.peakonProfile`. -/
theorem peakonProfile_def (x : ℝ) : peakonProfile x = Real.exp (-|x|) :=
  rfl

@[simp, grind =]
theorem peakonProfile_zero : peakonProfile 0 = 1 := by
  rw [peakonProfile_def]
  simp

@[simp, grind =]
theorem peakonProfile_neg (x : ℝ) : peakonProfile (-x) = peakonProfile x := by
  rw [peakonProfile_def, peakonProfile_def, abs_neg]

/-- Continuity of `Papers.arxiv_2202_06339.peakonProfile` on `ℝ`. -/
@[continuity, fun_prop]
theorem continuous_peakonProfile : Continuous peakonProfile := by
  rw [show peakonProfile = fun x : ℝ ↦ Real.exp (-|x|) from funext peakonProfile_def]
  fun_prop

/-- Strict positivity of `Papers.arxiv_2202_06339.peakonProfile` at every `x : ℝ`. -/
theorem peakonProfile_pos (x : ℝ) : 0 < peakonProfile x := by
  rw [peakonProfile_def]
  exact Real.exp_pos _

/-- The peakon profile `peakonProfile` belongs to the exponentially weighted Sobolev space
`MemExpW1Infty 1`. -/
theorem memExpW1Infty_peakonProfile : MeasureTheory.MemExpW1Infty 1 peakonProfile := by
  rw [show peakonProfile = fun x : ℝ ↦ Real.exp (-|x|) from funext peakonProfile_def]
  exact MeasureTheory.memExpW1Infty_exp_neg_abs

/-- The peakon profile `peakonProfile` belongs to `MemExpW1Infty ρ` for every exponential weight
`ρ ≤ 1`. -/
theorem memExpW1Infty_peakonProfile_of_le {ρ : ℝ} (hρ : ρ ≤ 1) :
    MeasureTheory.MemExpW1Infty ρ peakonProfile :=
  memExpW1Infty_peakonProfile.mono hρ

/-- Exact Fourier transform of `peakonProfile` in the paper's `(2π)⁻¹` normalization:
`paperFourierReal peakonProfile ω = 1 / (π * (1 + ω ^ 2))`. -/
theorem paperFourierReal_peakonProfile (ω : ℝ) :
    paperFourierReal peakonProfile ω = ((1 / (Real.pi * (1 + ω ^ 2)) : ℝ) : ℂ) := by
  rw [paperFourierReal_def, paperFourier_def]
  have hint : (∫ x : ℝ, Complex.exp (-Complex.I * (ω : ℂ) * (x : ℂ)) * (peakonProfile x : ℂ)) =
      ∫ x : ℝ, Complex.exp (((-ω : ℝ) : ℂ) * (x : ℂ) * Complex.I) *
        (Real.exp (-(1 * |x|)) : ℂ) := by
    congr 1; ext x
    rw [peakonProfile_def, one_mul, Complex.ofReal_neg]
    congr 2
    ring
  rw [hint, TauCeti.integral_exp_mul_I_mul_exp_neg_mul_abs one_pos (-ω),
    show (2 * (Real.pi : ℂ))⁻¹ = (((2 * Real.pi)⁻¹ : ℝ) : ℂ) by push_cast; rfl,
    ← Complex.ofReal_mul]
  congr 1
  have hpi : (Real.pi : ℝ) ≠ 0 := Real.pi_pos.ne'
  have hden : 1 + ω ^ 2 ≠ 0 := by positivity
  field_simp

/-- Leading radiation-damping rate `2 * π ^ 2 * ‖paperFourierReal peakonProfile ω‖ ^ 2` for the
peakon profile: `2 / (1 + ω ^ 2) ^ 2`. -/
theorem two_pi_sq_norm_paperFourierReal_peakonProfile (ω : ℝ) :
    2 * Real.pi ^ 2 * ‖paperFourierReal peakonProfile ω‖ ^ 2 = 2 / (1 + ω ^ 2) ^ 2 := by
  rw [two_pi_sq_norm_of_eq_ofReal (paperFourierReal_peakonProfile ω)]
  have hpi : (Real.pi : ℝ) ≠ 0 := Real.pi_pos.ne'
  have hden : 1 + ω ^ 2 ≠ 0 := by positivity
  field_simp

/-- Strict positivity of `2 * π ^ 2 * ‖paperFourierReal peakonProfile ω‖ ^ 2` for every frequency
`ω : ℝ`. -/
theorem two_pi_sq_norm_paperFourierReal_peakonProfile_pos (ω : ℝ) :
    0 < 2 * Real.pi ^ 2 * ‖paperFourierReal peakonProfile ω‖ ^ 2 := by
  rw [two_pi_sq_norm_paperFourierReal_peakonProfile]
  positivity

/-! ### 4. Unit Tent Profile (`q(x) = Fourier.tentKernel x = max (1 - |x|) 0`) -/

/-- The compactly supported unit tent profile `Fourier.tentKernel` belongs to `MemExpW1Infty ρ` for
every exponential weight `ρ : ℝ`. -/
theorem memExpW1Infty_tentKernel (ρ : ℝ) :
    MeasureTheory.MemExpW1Infty ρ Fourier.tentKernel := by
  have hfun : Fourier.tentKernel = fun x : ℝ ↦ max (1 - |x|) 0 :=
    funext Fourier.tentKernel_def
  rw [hfun]
  exact MeasureTheory.memExpW1Infty_tent ρ

/-- Exact Fourier transform of `Fourier.tentKernel` in the paper's `(2π)⁻¹` normalization:
`paperFourierReal Fourier.tentKernel ω = (2π)⁻¹ * sinc (ω / 2) ^ 2`. -/
theorem paperFourierReal_tentKernel (ω : ℝ) :
    paperFourierReal Fourier.tentKernel ω =
      (((2 * Real.pi)⁻¹ * Real.sinc (ω / 2) ^ 2 : ℝ) : ℂ) := by
  rw [paperFourierReal_def, paperFourier_eq_fourier,
    Fourier.fourier_tentKernel_eq (ω / (2 * Real.pi)),
    show Real.pi * (ω / (2 * Real.pi)) = ω / 2 by field_simp [Real.pi_pos.ne'],
    show (2 * (Real.pi : ℂ))⁻¹ = (((2 * Real.pi)⁻¹ : ℝ) : ℂ) by push_cast; rfl,
    ← Complex.ofReal_mul]

/-- Leading radiation-damping rate `2 * π ^ 2 * ‖paperFourierReal Fourier.tentKernel ω‖ ^ 2` for
the unit tent profile: `(1 / 2) * sinc (ω / 2) ^ 4`. -/
theorem two_pi_sq_norm_paperFourierReal_tentKernel (ω : ℝ) :
    2 * Real.pi ^ 2 * ‖paperFourierReal Fourier.tentKernel ω‖ ^ 2 =
      (1 / 2) * Real.sinc (ω / 2) ^ 4 := by
  rw [two_pi_sq_norm_of_eq_ofReal (paperFourierReal_tentKernel ω)]
  have hpi : (Real.pi : ℝ) ≠ 0 := Real.pi_pos.ne'
  field_simp

/-- Resonance-vanishing of the Fourier transform of the unit tent profile at every nonzero even
multiple of `π`: for `k : ℤ` with `k ≠ 0`,
`paperFourierReal Fourier.tentKernel (2 * π * k) = 0`. -/
theorem paperFourierReal_tentKernel_two_pi_mul {k : ℤ} (hk : k ≠ 0) :
    paperFourierReal Fourier.tentKernel (2 * Real.pi * (k : ℝ)) = 0 := by
  rw [paperFourierReal_tentKernel,
    show 2 * Real.pi * (k : ℝ) / 2 = (k : ℝ) * Real.pi by ring,
    Real.sinc_of_ne_zero (mul_ne_zero (Int.cast_ne_zero.mpr hk) Real.pi_pos.ne'),
    Real.sin_int_mul_pi, zero_div]
  simp

/-- Vanishing of the leading radiation-damping rate `2 * π ^ 2 * ‖paperFourierReal q ω‖ ^ 2` of the
unit tent profile at every nonzero even multiple `ω = 2 * π * k` (`k ≠ 0`). -/
theorem two_pi_sq_norm_paperFourierReal_tentKernel_two_pi_mul {k : ℤ} (hk : k ≠ 0) :
    2 * Real.pi ^ 2 * ‖paperFourierReal Fourier.tentKernel (2 * Real.pi * (k : ℝ))‖ ^ 2 = 0 := by
  rw [paperFourierReal_tentKernel_two_pi_mul hk]
  simp

/-- Non-vanishing (strict positivity) of the leading radiation-damping rate of the unit tent
profile at every odd multiple `ω = (2 * k + 1) * π` (`k : ℤ`). -/
theorem two_pi_sq_norm_paperFourierReal_tentKernel_odd_pi_pos (k : ℤ) :
    0 < 2 * Real.pi ^ 2 *
      ‖paperFourierReal Fourier.tentKernel ((2 * (k : ℝ) + 1) * Real.pi)‖ ^ 2 := by
  rw [two_pi_sq_norm_paperFourierReal_tentKernel]
  set x : ℝ := (2 * (k : ℝ) + 1) * Real.pi / 2
  have hodd_ne : (2 * (k : ℝ) + 1 : ℝ) ≠ 0 := by
    intro h0
    have hz : (2 * k + 1 : ℤ) = 0 := by exact_mod_cast h0
    omega
  have hx_ne : x ≠ 0 := div_ne_zero (mul_ne_zero hodd_ne Real.pi_pos.ne') two_ne_zero
  have hsin_sq : Real.sin x ^ 2 = 1 := by
    have hx_eq : x = (k : ℝ) * Real.pi + Real.pi / 2 := by dsimp only [x]; ring
    rw [hx_eq, Real.sin_add, Real.sin_int_mul_pi, Real.cos_pi_div_two, Real.sin_pi_div_two,
      mul_zero, zero_add, mul_one]
    have hsq := Real.sin_sq_add_cos_sq ((k : ℝ) * Real.pi)
    rw [Real.sin_int_mul_pi] at hsq
    linarith
  have hsin_ne : Real.sin x ≠ 0 := fun h0 ↦ by simp [h0] at hsin_sq
  have hsinc_ne : Real.sinc x ≠ 0 := by
    rw [Real.sinc_of_ne_zero hx_ne]
    exact div_ne_zero hsin_ne hx_ne
  have hsinc_pos : 0 < Real.sinc x ^ 4 := by positivity
  linarith

end Papers.arxiv_2202_06339
