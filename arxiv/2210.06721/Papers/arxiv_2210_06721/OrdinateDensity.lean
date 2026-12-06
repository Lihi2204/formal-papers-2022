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

public import Papers.arxiv_2210_06721.ChernKacRice

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Ordinate Value Densities for Planar Gaussian Entire Functions and Spectrograms

This module formalizes Theorem 2 and Section 4.3 from Luis Daniel Abreu, *Local maxima of white
noise spectrograms and Gaussian Entire Functions* (`arXiv:2210.06721v1`), under standard Lean axioms
only: radial and planar ordinate densities (`D^{\max}`, `D^{sadd}`, `D^{crit}` and `D^\wedge`),
polar integration, exact total masses (`1/3`, `4/3`, `5/3`), weak planar and radial `ENNReal`
identities, and Bochner-integral Theorem 2 formulations for `weightedModSq (gef a)` and
`whiteNoiseSpectrogram (hermiteFunLp 0) a`.

## Source correspondence

* Section 3.2, Theorem 2 (`21136FIN.tex:640-688`): `ordinateDensityMax`, `ordinateDensitySadd`,
  `ordinateDensityCrit`, `integral_ordinate_{max,sadd,crit}`,
  `integral_spectrogram_ordinate_{max,sadd,crit}`, `theorem2_ordinate_densities`,
  `theorem2_spectrogram_ordinate_densities`.
* Section 4.3 (`21136FIN.tex:1076-1236`): `planarOrdinateDensity{Max,Sadd,Crit}`,
  `setLIntegral_planarOrdinateDensity{Max,Sadd,Crit}_polar`,
  `setIntegral_planarOrdinateDensity{Max,Sadd,Crit}_polar`,
  `lintegral_planar_ordinate_{max,sadd,crit}`, `lintegral_ordinate_{max,sadd,crit}`.
-/

public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ComplexConjugate ENNReal NNReal BigOperators

namespace Papers.arxiv_2210_06721

/-! ### 1. Radial and Planar Ordinate Densities, Positivity, and Polar Integration -/

/-- Radial ordinate density `D^{\max}(x) = 2x(x^2 - 2 + 2 e^{-x^2/2}) e^{-x^2}` for local maxima
of `weightedModSq (gef a)`. -/
def ordinateDensityMax (x : ℝ) : ℝ :=
  2 * x * (x ^ 2 - 2 + 2 * Real.exp (-(x ^ 2 / 2))) * Real.exp (-(x ^ 2))

/-- Unapplied definitional unfolding of `ordinateDensityMax`. -/
theorem ordinateDensityMax_def : ordinateDensityMax = fun x ↦
    2 * x * (x ^ 2 - 2 + 2 * Real.exp (-(x ^ 2 / 2))) * Real.exp (-(x ^ 2)) := by rfl

/-- Pointwise evaluation of `ordinateDensityMax`. -/
@[simp, grind =]
theorem ordinateDensityMax_apply (x : ℝ) : ordinateDensityMax x =
    2 * x * (x ^ 2 - 2 + 2 * Real.exp (-(x ^ 2 / 2))) * Real.exp (-(x ^ 2)) := by rfl

/-- Radial ordinate density `D^{sadd}(x) = 4x e^{-3x^2/2}` for saddle points of
`weightedModSq (gef a)`. -/
def ordinateDensitySadd (x : ℝ) : ℝ := 4 * x * Real.exp (-(3 / 2 * x ^ 2))

/-- Unapplied definitional unfolding of `ordinateDensitySadd`. -/
theorem ordinateDensitySadd_def :
    ordinateDensitySadd = fun x ↦ 4 * x * Real.exp (-(3 / 2 * x ^ 2)) := by rfl

/-- Pointwise evaluation of `ordinateDensitySadd`. -/
@[simp, grind =]
theorem ordinateDensitySadd_apply (x : ℝ) :
    ordinateDensitySadd x = 4 * x * Real.exp (-(3 / 2 * x ^ 2)) := by rfl

/-- Radial ordinate density `D^{crit}(x) = 2x(x^2 - 2 + 4 e^{-x^2/2}) e^{-x^2}` for all Chern
critical points of `weightedModSq (gef a)`. -/
def ordinateDensityCrit (x : ℝ) : ℝ :=
  2 * x * (x ^ 2 - 2 + 4 * Real.exp (-(x ^ 2 / 2))) * Real.exp (-(x ^ 2))

/-- Unapplied definitional unfolding of `ordinateDensityCrit`. -/
theorem ordinateDensityCrit_def : ordinateDensityCrit = fun x ↦
    2 * x * (x ^ 2 - 2 + 4 * Real.exp (-(x ^ 2 / 2))) * Real.exp (-(x ^ 2)) := by rfl

/-- Pointwise evaluation of `ordinateDensityCrit`. -/
@[simp, grind =]
theorem ordinateDensityCrit_apply (x : ℝ) : ordinateDensityCrit x =
    2 * x * (x ^ 2 - 2 + 4 * Real.exp (-(x ^ 2 / 2))) * Real.exp (-(x ^ 2)) := by rfl

/-- Planar `u`-density `D^{\max,\wedge}(u) = π⁻¹(‖u‖^2 - 2 + 2 e^{-‖u‖^2/2}) e^{-‖u‖^2}` for
normalized local-maximum values. -/
def planarOrdinateDensityMax (u : ℂ) : ℝ :=
  Real.pi⁻¹ * (‖u‖ ^ 2 - 2 + 2 * Real.exp (-(‖u‖ ^ 2 / 2))) * Real.exp (-(‖u‖ ^ 2))

/-- Unapplied definitional unfolding of `planarOrdinateDensityMax`. -/
theorem planarOrdinateDensityMax_def : planarOrdinateDensityMax = fun u ↦
    Real.pi⁻¹ * (‖u‖ ^ 2 - 2 + 2 * Real.exp (-(‖u‖ ^ 2 / 2))) * Real.exp (-(‖u‖ ^ 2)) := by rfl

/-- Pointwise evaluation of `planarOrdinateDensityMax`. -/
@[simp, grind =]
theorem planarOrdinateDensityMax_apply (u : ℂ) : planarOrdinateDensityMax u =
    Real.pi⁻¹ * (‖u‖ ^ 2 - 2 + 2 * Real.exp (-(‖u‖ ^ 2 / 2))) * Real.exp (-(‖u‖ ^ 2)) := by rfl

/-- Planar `u`-density `D^{sadd,\wedge}(u) = 2π⁻¹ e^{-3‖u‖^2/2}` for normalized saddle-point
values. -/
def planarOrdinateDensitySadd (u : ℂ) : ℝ := 2 * Real.pi⁻¹ * Real.exp (-(3 / 2 * ‖u‖ ^ 2))

/-- Unapplied definitional unfolding of `planarOrdinateDensitySadd`. -/
theorem planarOrdinateDensitySadd_def :
    planarOrdinateDensitySadd = fun u ↦ 2 * Real.pi⁻¹ * Real.exp (-(3 / 2 * ‖u‖ ^ 2)) := by rfl

/-- Pointwise evaluation of `planarOrdinateDensitySadd`. -/
@[simp, grind =]
theorem planarOrdinateDensitySadd_apply (u : ℂ) :
    planarOrdinateDensitySadd u = 2 * Real.pi⁻¹ * Real.exp (-(3 / 2 * ‖u‖ ^ 2)) := by rfl

/-- Planar `u`-density `D^{crit,\wedge}(u) = π⁻¹(‖u‖^2 - 2 + 4 e^{-‖u‖^2/2}) e^{-‖u‖^2}` for
normalized Chern critical values. -/
def planarOrdinateDensityCrit (u : ℂ) : ℝ :=
  Real.pi⁻¹ * (‖u‖ ^ 2 - 2 + 4 * Real.exp (-(‖u‖ ^ 2 / 2))) * Real.exp (-(‖u‖ ^ 2))

/-- Unapplied definitional unfolding of `planarOrdinateDensityCrit`. -/
theorem planarOrdinateDensityCrit_def : planarOrdinateDensityCrit = fun u ↦
    Real.pi⁻¹ * (‖u‖ ^ 2 - 2 + 4 * Real.exp (-(‖u‖ ^ 2 / 2))) * Real.exp (-(‖u‖ ^ 2)) := by rfl

/-- Pointwise evaluation of `planarOrdinateDensityCrit`. -/
@[simp, grind =]
theorem planarOrdinateDensityCrit_apply (u : ℂ) : planarOrdinateDensityCrit u =
    Real.pi⁻¹ * (‖u‖ ^ 2 - 2 + 4 * Real.exp (-(‖u‖ ^ 2 / 2))) * Real.exp (-(‖u‖ ^ 2)) := by rfl

private lemma exp_neg_three_halves_eq (t : ℝ) :
    Real.exp (-(3 / 2 * t)) = Real.exp (-(t / 2)) * Real.exp (-t) := by
  rw [← Real.exp_add]; congr 1; ring

/-- Decomposition `D^{crit}(x) = D^{sadd}(x) + D^{\max}(x)` for the radial ordinate densities. -/
theorem ordinateDensityCrit_eq_sadd_add_max (x : ℝ) :
    ordinateDensityCrit x = ordinateDensitySadd x + ordinateDensityMax x := by
  simp only [ordinateDensityCrit_apply, ordinateDensitySadd_apply, ordinateDensityMax_apply,
    exp_neg_three_halves_eq]; ring

/-- Decomposition `D^{crit,\wedge}(u) = D^{sadd,\wedge}(u) + D^{\max,\wedge}(u)` for the planar
ordinate densities. -/
theorem planarOrdinateDensityCrit_eq_sadd_add_max (u : ℂ) :
    planarOrdinateDensityCrit u = planarOrdinateDensitySadd u + planarOrdinateDensityMax u := by
  simp only [planarOrdinateDensityCrit_apply, planarOrdinateDensitySadd_apply,
    planarOrdinateDensityMax_apply, exp_neg_three_halves_eq]; ring

private lemma sub_two_add_two_exp_nonneg (t : ℝ) : 0 ≤ t - 2 + 2 * Real.exp (-(t / 2)) := by
  linarith [Real.add_one_le_exp (-(t / 2))]

/-- Nonnegativity of `ordinateDensityMax x` for `0 ≤ x`. -/
theorem ordinateDensityMax_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ ordinateDensityMax x :=
  mul_nonneg (mul_nonneg (mul_nonneg two_pos.le hx) (sub_two_add_two_exp_nonneg (x ^ 2)))
    (Real.exp_pos _).le

/-- Nonnegativity of `ordinateDensitySadd x` for `0 ≤ x`. -/
theorem ordinateDensitySadd_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ ordinateDensitySadd x :=
  mul_nonneg (mul_nonneg (by norm_num) hx) (Real.exp_pos _).le

/-- Nonnegativity of `ordinateDensityCrit x` for `0 ≤ x`. -/
theorem ordinateDensityCrit_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ ordinateDensityCrit x := by
  rw [ordinateDensityCrit_eq_sadd_add_max]
  exact add_nonneg (ordinateDensitySadd_nonneg hx) (ordinateDensityMax_nonneg hx)

/-- Nonnegativity of `planarOrdinateDensityMax u` on `ℂ`. -/
theorem planarOrdinateDensityMax_nonneg (u : ℂ) : 0 ≤ planarOrdinateDensityMax u :=
  mul_nonneg
    (mul_nonneg (inv_nonneg.mpr Real.pi_nonneg) (sub_two_add_two_exp_nonneg (‖u‖ ^ 2)))
    (Real.exp_pos _).le

/-- Nonnegativity of `planarOrdinateDensitySadd u` on `ℂ`. -/
theorem planarOrdinateDensitySadd_nonneg (u : ℂ) : 0 ≤ planarOrdinateDensitySadd u :=
  mul_nonneg (mul_nonneg two_pos.le (inv_nonneg.mpr Real.pi_nonneg)) (Real.exp_pos _).le

/-- Nonnegativity of `planarOrdinateDensityCrit u` on `ℂ`. -/
theorem planarOrdinateDensityCrit_nonneg (u : ℂ) : 0 ≤ planarOrdinateDensityCrit u := by
  rw [planarOrdinateDensityCrit_eq_sadd_add_max]
  exact add_nonneg (planarOrdinateDensitySadd_nonneg u) (planarOrdinateDensityMax_nonneg u)

private lemma measurable_ordinateDensityMax : Measurable ordinateDensityMax := by
  rw [ordinateDensityMax_def]; fun_prop

private lemma measurable_ordinateDensitySadd : Measurable ordinateDensitySadd := by
  rw [ordinateDensitySadd_def]; fun_prop

private lemma measurable_ordinateDensityCrit : Measurable ordinateDensityCrit := by
  rw [ordinateDensityCrit_def]; fun_prop

private lemma norm_ofReal_mul_exp_I_mul {x : ℝ} (hx : 0 ≤ x) (θ : ℝ) :
    ‖(x : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖ = x := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hx, mul_comm Complex.I,
    Complex.norm_exp_ofReal_mul_I, mul_one]

private lemma setLIntegral_radial_polar {f : ℂ → ℝ} {x c : ℝ}
    (hf : ∀ θ : ℝ, f ((x : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) = c) :
    ∫⁻ θ in Set.Ioo (0 : ℝ) (2 * Real.pi),
        ENNReal.ofReal (f ((x : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) * x) ∂volume =
      ENNReal.ofReal (2 * Real.pi * (c * x)) := by
  simp_rw [hf]
  rw [setLIntegral_const, Real.volume_Ioo, sub_zero, mul_comm (ENNReal.ofReal (c * x)),
    ← ENNReal.ofReal_mul (by positivity)]

private lemma setIntegral_radial_polar {f : ℂ → ℝ} {x c : ℝ}
    (hf : ∀ θ : ℝ, f ((x : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) = c) :
    ∫ θ in Set.Ioo (0 : ℝ) (2 * Real.pi),
        f ((x : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) * x ∂volume =
      2 * Real.pi * (c * x) := by
  simp_rw [hf]
  rw [setIntegral_const, Measure.real, Real.volume_Ioo, sub_zero,
    ENNReal.toReal_ofReal (by positivity), smul_eq_mul]

/-- Polar `lintegral` bridge for `planarOrdinateDensityMax`: integrating over `θ ∈ (0, 2π)` with
Jacobian `x` recovers `ordinateDensityMax x`. -/
theorem setLIntegral_planarOrdinateDensityMax_polar {x : ℝ} (hx : 0 ≤ x) :
    ∫⁻ θ in Set.Ioo (0 : ℝ) (2 * Real.pi),
        ENNReal.ofReal (planarOrdinateDensityMax
          ((x : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) * x) ∂volume =
      ENNReal.ofReal (ordinateDensityMax x) := by
  rw [setLIntegral_radial_polar (fun θ ↦ by
      rw [planarOrdinateDensityMax_apply, norm_ofReal_mul_exp_I_mul hx θ]),
    ordinateDensityMax_apply]
  congr 1; have hpi : Real.pi ≠ 0 := Real.pi_ne_zero; field_simp

/-- Polar `lintegral` bridge for `planarOrdinateDensitySadd`: integrating over `θ ∈ (0, 2π)` with
Jacobian `x` recovers `ordinateDensitySadd x`. -/
theorem setLIntegral_planarOrdinateDensitySadd_polar {x : ℝ} (hx : 0 ≤ x) :
    ∫⁻ θ in Set.Ioo (0 : ℝ) (2 * Real.pi),
        ENNReal.ofReal (planarOrdinateDensitySadd
          ((x : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) * x) ∂volume =
      ENNReal.ofReal (ordinateDensitySadd x) := by
  rw [setLIntegral_radial_polar (fun θ ↦ by
      rw [planarOrdinateDensitySadd_apply, norm_ofReal_mul_exp_I_mul hx θ]),
    ordinateDensitySadd_apply]
  congr 1; have hpi : Real.pi ≠ 0 := Real.pi_ne_zero; field_simp; ring

/-- Polar `lintegral` bridge for `planarOrdinateDensityCrit`: integrating over `θ ∈ (0, 2π)` with
Jacobian `x` recovers `ordinateDensityCrit x`. -/
theorem setLIntegral_planarOrdinateDensityCrit_polar {x : ℝ} (hx : 0 ≤ x) :
    ∫⁻ θ in Set.Ioo (0 : ℝ) (2 * Real.pi),
        ENNReal.ofReal (planarOrdinateDensityCrit
          ((x : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) * x) ∂volume =
      ENNReal.ofReal (ordinateDensityCrit x) := by
  rw [setLIntegral_radial_polar (fun θ ↦ by
      rw [planarOrdinateDensityCrit_apply, norm_ofReal_mul_exp_I_mul hx θ]),
    ordinateDensityCrit_apply]
  congr 1; have hpi : Real.pi ≠ 0 := Real.pi_ne_zero; field_simp

/-- Polar Bochner-integral bridge `D^{\max}(x) = ∫_0^{2π} D^{\max,\wedge}(x e^{iθ}) x dθ` for
`0 ≤ x`. -/
theorem setIntegral_planarOrdinateDensityMax_polar {x : ℝ} (hx : 0 ≤ x) :
    ∫ θ in Set.Ioo (0 : ℝ) (2 * Real.pi),
        planarOrdinateDensityMax ((x : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) * x ∂volume =
      ordinateDensityMax x := by
  rw [setIntegral_radial_polar (fun θ ↦ by
      rw [planarOrdinateDensityMax_apply, norm_ofReal_mul_exp_I_mul hx θ]),
    ordinateDensityMax_apply]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero; field_simp

/-- Polar Bochner-integral bridge `D^{sadd}(x) = ∫_0^{2π} D^{sadd,\wedge}(x e^{iθ}) x dθ` for
`0 ≤ x`. -/
theorem setIntegral_planarOrdinateDensitySadd_polar {x : ℝ} (hx : 0 ≤ x) :
    ∫ θ in Set.Ioo (0 : ℝ) (2 * Real.pi),
        planarOrdinateDensitySadd ((x : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) * x ∂volume =
      ordinateDensitySadd x := by
  rw [setIntegral_radial_polar (fun θ ↦ by
      rw [planarOrdinateDensitySadd_apply, norm_ofReal_mul_exp_I_mul hx θ]),
    ordinateDensitySadd_apply]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero; field_simp; ring

/-- Polar Bochner-integral bridge `D^{crit}(x) = ∫_0^{2π} D^{crit,\wedge}(x e^{iθ}) x dθ` for
`0 ≤ x`. -/
theorem setIntegral_planarOrdinateDensityCrit_polar {x : ℝ} (hx : 0 ≤ x) :
    ∫ θ in Set.Ioo (0 : ℝ) (2 * Real.pi),
        planarOrdinateDensityCrit ((x : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) * x ∂volume =
      ordinateDensityCrit x := by
  rw [setIntegral_radial_polar (fun θ ↦ by
      rw [planarOrdinateDensityCrit_apply, norm_ofReal_mul_exp_I_mul hx θ]),
    ordinateDensityCrit_apply]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero; field_simp

/-! ### 2. Radial Change of Variables (`r = x²`) and Total Masses (`1/3`, `4/3`, `5/3`) -/

/-- Change of variables `r = x ^ 2` on `(0, ∞)` for `lintegral`:
`∫⁻ r in (0, ∞), f r = ∫⁻ x in (0, ∞), 2 * x * f (x ^ 2)`. -/
theorem lintegral_Ioi_sq (f : ℝ → ℝ≥0∞) :
    ∫⁻ r in Set.Ioi (0 : ℝ), f r ∂volume =
      ∫⁻ x in Set.Ioi (0 : ℝ), ENNReal.ofReal (2 * x) * f (x ^ 2) ∂volume := by
  have himg : (fun x : ℝ ↦ x ^ 2) '' Set.Ioi (0 : ℝ) = Set.Ioi (0 : ℝ) := by
    ext y; exact ⟨fun ⟨x, hx, h⟩ ↦ h ▸ sq_pos_of_pos hx,
      fun hy ↦ ⟨Real.sqrt y, Real.sqrt_pos.mpr hy, Real.sq_sqrt hy.le⟩⟩
  have hderiv : ∀ x ∈ Set.Ioi (0 : ℝ),
      HasDerivWithinAt (fun t : ℝ ↦ t ^ 2) (2 * x) (Set.Ioi (0 : ℝ)) x := fun x _ ↦ by
    simpa using (hasDerivAt_pow 2 x).hasDerivWithinAt
  have hinj : InjOn (fun x : ℝ ↦ x ^ 2) (Set.Ioi (0 : ℝ)) := fun x hx y hy hxy ↦ by
    nlinarith [Set.mem_Ioi.mp hx, Set.mem_Ioi.mp hy]
  have hjac := MeasureTheory.lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi
    hderiv hinj f
  rw [himg] at hjac
  rw [hjac]
  exact setLIntegral_congr_fun measurableSet_Ioi fun x hx ↦ by
    rw [abs_of_pos (mul_pos two_pos (Set.mem_Ioi.mp hx))]

private lemma lintegral_Ioi_sub_exp_lt {t : ℝ} (ht : 0 ≤ t) :
    ∫⁻ r in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (Real.exp (-(r / 2))) *
          (ENNReal.ofReal |r - t| * Set.indicator {p : ℝ × ℝ | p.1 < p.2} 1 (r, t)) ∂volume =
      ENNReal.ofReal (2 * (t - 2 + 2 * Real.exp (-(t / 2)))) := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · have hzero : ∀ r ∈ Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-(r / 2))) *
        (ENNReal.ofReal |r - 0| * Set.indicator {p : ℝ × ℝ | p.1 < p.2} 1 (r, 0)) = 0 :=
      fun r hr ↦ by
        rw [Set.indicator_of_notMem (show (r, (0 : ℝ)) ∉ {p : ℝ × ℝ | p.1 < p.2} from
          not_lt.mpr (Set.mem_Ioi.mp hr).le), mul_zero, mul_zero]
    rw [setLIntegral_congr_fun measurableSet_Ioi hzero, lintegral_zero]; simp
  · have hrew : ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-(r / 2))) *
          (ENNReal.ofReal |r - t| * Set.indicator {p : ℝ × ℝ | p.1 < p.2} 1 (r, t)) ∂volume =
        ∫⁻ r in Set.Ioo (0 : ℝ) t, ENNReal.ofReal ((t - r) * Real.exp (-(r / 2))) ∂volume := by
      rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioo]
      refine lintegral_congr fun r ↦ ?_
      rcases le_or_gt r 0 with hr0 | hr0
      · rw [Set.indicator_of_notMem (show r ∉ Set.Ioi (0 : ℝ) from not_lt.mpr hr0),
          Set.indicator_of_notMem (show r ∉ Set.Ioo (0 : ℝ) t from fun h ↦ hr0.not_gt h.1)]
      · by_cases hrt : r < t
        · rw [Set.indicator_of_mem (Set.mem_Ioi.mpr hr0),
            Set.indicator_of_mem (show r ∈ Set.Ioo (0 : ℝ) t from ⟨hr0, hrt⟩),
            Set.indicator_of_mem (show (r, t) ∈ {p : ℝ × ℝ | p.1 < p.2} from hrt),
            Pi.one_apply, mul_one, abs_of_neg (sub_neg.mpr hrt), neg_sub,
            ← ENNReal.ofReal_mul (Real.exp_pos _).le, mul_comm]
        · rw [Set.indicator_of_mem (Set.mem_Ioi.mpr hr0),
            Set.indicator_of_notMem (show r ∉ Set.Ioo (0 : ℝ) t from fun h ↦ hrt h.2),
            Set.indicator_of_notMem (show (r, t) ∉ {p : ℝ × ℝ | p.1 < p.2} from hrt),
            mul_zero, mul_zero]
    let G : ℝ → ℝ := fun r ↦ (-2 * t + 2 * r + 4) * Real.exp (-(r / 2))
    have hG_deriv : ∀ r ∈ Set.uIcc (0 : ℝ) t,
        HasDerivAt G ((t - r) * Real.exp (-(r / 2))) r := fun r _ ↦ by
      have h1 : HasDerivAt (fun s : ℝ ↦ -2 * t + 2 * s + 4) 2 r := by
        simpa using (((hasDerivAt_id r).const_mul 2).const_add (-2 * t)).add_const 4
      have h2 : HasDerivAt (fun s : ℝ ↦ Real.exp (-(s / 2)))
          (Real.exp (-(r / 2)) * -(1 / 2 : ℝ)) r := by
        simpa using ((hasDerivAt_id r).div_const 2).neg.exp
      refine (h1.mul h2).congr_deriv ?_; ring
    rw [hrew, Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← ofReal_integral_eq_lintegral_ofReal
      ((Continuous.continuousOn (by fun_prop)).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
      ((ae_restrict_mem measurableSet_Ioc).mono fun _ hr ↦
        mul_nonneg (sub_nonneg.mpr hr.2) (Real.exp_pos _).le),
      ← intervalIntegral.integral_of_le ht_pos.le,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hG_deriv
        ((Continuous.continuousOn (by fun_prop)).intervalIntegrable)]
    congr 1; simp only [G, neg_zero, zero_div, Real.exp_zero, mul_one, mul_zero, add_zero]; ring

private lemma lintegral_Ioi_sub_exp_gt {t : ℝ} (ht : 0 ≤ t) :
    ∫⁻ r in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (Real.exp (-(r / 2))) *
          (ENNReal.ofReal |r - t| * Set.indicator {p : ℝ × ℝ | p.2 < p.1} 1 (r, t)) ∂volume =
      ENNReal.ofReal (4 * Real.exp (-(t / 2))) := by
  have hsplit : ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-(r / 2))) *
          (ENNReal.ofReal |r - t| * Set.indicator {p : ℝ × ℝ | p.2 < p.1} 1 (r, t)) ∂volume =
      ∫⁻ r in Set.Ioi t, ENNReal.ofReal ((r - t) * Real.exp (-(r / 2))) ∂volume := by
    rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioi]
    refine lintegral_congr fun r ↦ ?_
    by_cases hrt : t < r
    · rw [Set.indicator_of_mem (Set.mem_Ioi.mpr (ht.trans_lt hrt)),
        Set.indicator_of_mem (Set.mem_Ioi.mpr hrt),
        Set.indicator_of_mem (show (r, t) ∈ _ from hrt), Pi.one_apply, mul_one,
        abs_of_pos (sub_pos.mpr hrt), ← ENNReal.ofReal_mul (Real.exp_pos _).le, mul_comm]
    · by_cases hr0 : 0 < r
      · rw [Set.indicator_of_mem (Set.mem_Ioi.mpr hr0),
          Set.indicator_of_notMem (show r ∉ Set.Ioi t from hrt),
          Set.indicator_of_notMem (show (r, t) ∉ _ from hrt), mul_zero, mul_zero]
      · rw [Set.indicator_of_notMem (show r ∉ Set.Ioi (0 : ℝ) from hr0),
          Set.indicator_of_notMem (show r ∉ Set.Ioi t from hrt)]
  have htr := (measurePreserving_add_left (volume : Measure ℝ) t).setLIntegral_comp_preimage_emb
    (measurableEmbedding_addLeft t)
    (fun r : ℝ ↦ ENNReal.ofReal ((r - t) * Real.exp (-(r / 2)))) (Set.Ioi t)
  rw [show (fun s : ℝ ↦ t + s) ⁻¹' Set.Ioi t = Set.Ioi (0 : ℝ) from by ext s; simp] at htr
  have hpull : ∫⁻ s in Set.Ioi (0 : ℝ),
        ENNReal.ofReal ((t + s - t) * Real.exp (-((t + s) / 2))) ∂volume =
      ENNReal.ofReal (Real.exp (-(t / 2))) *
        ∫⁻ s in Set.Ioi (0 : ℝ), ENNReal.ofReal (s * Real.exp (-((1 / 2 : ℝ) * s))) ∂volume := by
    rw [← lintegral_const_mul _ (by fun_prop)]
    refine setLIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, add_sub_cancel_left]
    congr 1; rw [show -((t + s) / 2) = -(t / 2) + -((1 / 2 : ℝ) * s) by ring, Real.exp_add]; ring
  rw [hsplit, ← htr, hpull, lintegral_Ioi_mul_exp_neg_mul (by norm_num : (0 : ℝ) < 1 / 2),
    ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  congr 1; norm_num; ring

/-- Total mass of `ordinateDensitySadd` on `(0, ∞)` equals `4 / 3`. -/
theorem lintegral_Ioi_ordinateDensitySadd :
    ∫⁻ x in Set.Ioi (0 : ℝ), ENNReal.ofReal (ordinateDensitySadd x) ∂volume = (4 / 3 : ℝ≥0∞) := by
  have hrew : ∫⁻ x in Set.Ioi (0 : ℝ), ENNReal.ofReal (ordinateDensitySadd x) ∂volume =
      ∫⁻ x in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (2 * x) * ENNReal.ofReal (2 * Real.exp (-(3 / 2 * x ^ 2))) ∂volume := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    rw [← ENNReal.ofReal_mul (by linarith [Set.mem_Ioi.mp hx]), ordinateDensitySadd_apply]
    congr 1; ring
  have hpull : ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (2 * Real.exp (-(3 / 2 * r))) ∂volume =
      ENNReal.ofReal 2 *
        ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-(3 / 2 * r))) ∂volume := by
    rw [← lintegral_const_mul _ (by fun_prop)]
    exact setLIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ENNReal.ofReal_mul zero_le_two
  rw [hrew, ← lintegral_Ioi_sq (fun r ↦ ENNReal.ofReal (2 * Real.exp (-(3 / 2 * r)))), hpull,
    lintegral_Ioi_exp_neg_mul (by norm_num : (0 : ℝ) < 3 / 2), ← ENNReal.ofReal_mul zero_le_two,
    show (2 : ℝ) * (3 / 2 : ℝ)⁻¹ = 4 / 3 by norm_num,
    ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 3)]
  norm_num

/-- Total mass of `ordinateDensityMax` on `(0, ∞)` equals `1 / 3`. -/
theorem lintegral_Ioi_ordinateDensityMax :
    ∫⁻ x in Set.Ioi (0 : ℝ), ENNReal.ofReal (ordinateDensityMax x) ∂volume = (1 / 3 : ℝ≥0∞) := by
  have hrew : ∫⁻ x in Set.Ioi (0 : ℝ), ENNReal.ofReal (ordinateDensityMax x) ∂volume =
      ∫⁻ x in Set.Ioi (0 : ℝ), ENNReal.ofReal (2 * x) *
        ENNReal.ofReal ((x ^ 2 - 2 + 2 * Real.exp (-(x ^ 2 / 2))) *
          Real.exp (-(x ^ 2))) ∂volume := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    rw [← ENNReal.ofReal_mul (by linarith [Set.mem_Ioi.mp hx]), ordinateDensityMax_apply]
    congr 1; ring
  rw [hrew, ← lintegral_Ioi_sq (fun t ↦
    ENNReal.ofReal ((t - 2 + 2 * Real.exp (-(t / 2))) * Real.exp (-t)))]
  have hind_m : Measurable (fun q : ℝ × ℝ ↦
      ENNReal.ofReal (Real.exp (-((1 / 2 : ℝ) * q.2 + 1 * q.1))) * (ENNReal.ofReal |q.2 - q.1| *
        Set.indicator {p : ℝ × ℝ | p.1 < p.2} (1 : ℝ × ℝ → ℝ≥0∞) (q.2, q.1))) :=
    (by fun_prop : Continuous fun q : ℝ × ℝ ↦
      Real.exp (-((1 / 2 : ℝ) * q.2 + 1 * q.1))).measurable.ennreal_ofReal.mul
      (((by fun_prop : Continuous fun q : ℝ × ℝ ↦ |q.2 - q.1|).measurable.ennreal_ofReal).mul
        ((measurable_const.indicator
          (isOpen_lt continuous_fst continuous_snd).measurableSet).comp
          (measurable_snd.prodMk measurable_fst)))
  have hlt : ∀ t ∈ Set.Ioi (0 : ℝ),
      ENNReal.ofReal ((t - 2 + 2 * Real.exp (-(t / 2))) * Real.exp (-t)) =
      ENNReal.ofReal (1 / 2 : ℝ) * ∫⁻ r in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (Real.exp (-((1 / 2 : ℝ) * r + 1 * t))) * (ENNReal.ofReal |r - t| *
          Set.indicator {p : ℝ × ℝ | p.1 < p.2} 1 (r, t)) ∂volume := fun t ht ↦ by
    have hker_t : Measurable (fun r : ℝ ↦ ENNReal.ofReal (Real.exp (-(r / 2))) *
        (ENNReal.ofReal |r - t| * Set.indicator {p : ℝ × ℝ | p.1 < p.2} 1 (r, t))) :=
      (by fun_prop : Continuous fun r : ℝ ↦ Real.exp (-(r / 2))).measurable.ennreal_ofReal.mul
        (((by fun_prop : Continuous fun r : ℝ ↦ |r - t|).measurable.ennreal_ofReal).mul
          ((measurable_const.indicator
            (isOpen_lt continuous_fst continuous_snd).measurableSet).comp
            (measurable_id.prodMk measurable_const)))
    have hpull : ∫⁻ r in Set.Ioi (0 : ℝ),
          ENNReal.ofReal (Real.exp (-((1 / 2 : ℝ) * r + 1 * t))) * (ENNReal.ofReal |r - t| *
            Set.indicator {p : ℝ × ℝ | p.1 < p.2} 1 (r, t)) ∂volume =
        ENNReal.ofReal (Real.exp (-t)) * ∫⁻ r in Set.Ioi (0 : ℝ),
          ENNReal.ofReal (Real.exp (-(r / 2))) * (ENNReal.ofReal |r - t| *
            Set.indicator {p : ℝ × ℝ | p.1 < p.2} 1 (r, t)) ∂volume := by
      rw [← lintegral_const_mul _ hker_t]
      refine setLIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
      rw [← mul_assoc (ENNReal.ofReal (Real.exp (-t))), ← ENNReal.ofReal_mul (Real.exp_pos _).le,
        ← Real.exp_add, show -t + -(r / 2) = -((1 / 2 : ℝ) * r + 1 * t) by ring]
    rw [hpull, lintegral_Ioi_sub_exp_lt (Set.mem_Ioi.mp ht).le,
      ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (by norm_num)]
    congr 1; ring
  rw [setLIntegral_congr_fun measurableSet_Ioi hlt,
    lintegral_const_mul _ hind_m.lintegral_prod_right',
    lintegral_lintegral_swap hind_m.aemeasurable,
    lintegral_Ioi_Ioi_sub_exp (by norm_num : (0 : ℝ) < 1 / 2) one_pos,
    ← ENNReal.ofReal_mul (by norm_num),
    show (1 / 2 : ℝ) * ((1 : ℝ) ^ 2 * (1 / 2 + 1))⁻¹ = 1 / 3 by norm_num,
    ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 3)]
  norm_num

/-- Total mass of `ordinateDensityCrit` on `(0, ∞)` equals `5 / 3`. -/
theorem lintegral_Ioi_ordinateDensityCrit :
    ∫⁻ x in Set.Ioi (0 : ℝ), ENNReal.ofReal (ordinateDensityCrit x) ∂volume = (5 / 3 : ℝ≥0∞) := by
  have hsum : ∀ x ∈ Set.Ioi (0 : ℝ), ENNReal.ofReal (ordinateDensityCrit x) =
      ENNReal.ofReal (ordinateDensitySadd x) + ENNReal.ofReal (ordinateDensityMax x) := fun x hx ↦
    by rw [ordinateDensityCrit_eq_sadd_add_max,
      ENNReal.ofReal_add (ordinateDensitySadd_nonneg (Set.mem_Ioi.mp hx).le)
        (ordinateDensityMax_nonneg (Set.mem_Ioi.mp hx).le)]
  rw [setLIntegral_congr_fun measurableSet_Ioi hsum,
    lintegral_add_left measurable_ordinateDensitySadd.ennreal_ofReal,
    lintegral_Ioi_ordinateDensitySadd, lintegral_Ioi_ordinateDensityMax, ← ENNReal.add_div]
  norm_num

private lemma integrableOn_and_integral_Ioi {f : ℝ → ℝ} (hf_m : Measurable f)
    (hf_nn : ∀ x ∈ Set.Ioi (0 : ℝ), 0 ≤ f x) {c : ℝ} (hc : 0 ≤ c)
    (hf_val : ∫⁻ x in Set.Ioi (0 : ℝ), ENNReal.ofReal (f x) ∂volume = ENNReal.ofReal c) :
    IntegrableOn f (Set.Ioi (0 : ℝ)) volume ∧ ∫ x in Set.Ioi (0 : ℝ), f x ∂volume = c := by
  have hint : IntegrableOn f (Set.Ioi (0 : ℝ)) volume := by
    refine ⟨hf_m.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm, lintegral_congr_ae ((ae_restrict_mem measurableSet_Ioi).mono
      fun x hx ↦ Real.eNorm_of_nonneg (hf_nn x hx)), hf_val]
    exact ENNReal.ofReal_lt_top
  refine ⟨hint,
    (ENNReal.ofReal_eq_ofReal_iff (setIntegral_nonneg measurableSet_Ioi hf_nn) hc).mp ?_⟩
  have hof := ofReal_integral_eq_lintegral_ofReal hint
    ((ae_restrict_mem measurableSet_Ioi).mono hf_nn)
  rwa [hf_val] at hof

/-- Integrability of `ordinateDensityMax` on `(0, ∞)`. -/
theorem integrableOn_Ioi_ordinateDensityMax :
    IntegrableOn ordinateDensityMax (Set.Ioi (0 : ℝ)) volume :=
  (integrableOn_and_integral_Ioi (c := 1 / 3) measurable_ordinateDensityMax
    (fun _ hx ↦ ordinateDensityMax_nonneg (Set.mem_Ioi.mp hx).le) (by norm_num)
    (by rw [lintegral_Ioi_ordinateDensityMax, ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num)).1

/-- Integrability of `ordinateDensitySadd` on `(0, ∞)`. -/
theorem integrableOn_Ioi_ordinateDensitySadd :
    IntegrableOn ordinateDensitySadd (Set.Ioi (0 : ℝ)) volume :=
  (integrableOn_and_integral_Ioi (c := 4 / 3) measurable_ordinateDensitySadd
    (fun _ hx ↦ ordinateDensitySadd_nonneg (Set.mem_Ioi.mp hx).le) (by norm_num)
    (by
      rw [lintegral_Ioi_ordinateDensitySadd, ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num)).1

/-- Integrability of `ordinateDensityCrit` on `(0, ∞)`. -/
theorem integrableOn_Ioi_ordinateDensityCrit :
    IntegrableOn ordinateDensityCrit (Set.Ioi (0 : ℝ)) volume :=
  (integrableOn_and_integral_Ioi (c := 5 / 3) measurable_ordinateDensityCrit
    (fun _ hx ↦ ordinateDensityCrit_nonneg (Set.mem_Ioi.mp hx).le) (by norm_num)
    (by
      rw [lintegral_Ioi_ordinateDensityCrit, ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num)).1

/-- Total Bochner integral of `ordinateDensityMax` on `(0, ∞)` equals `1 / 3`. -/
theorem integral_Ioi_ordinateDensityMax :
    ∫ x in Set.Ioi (0 : ℝ), ordinateDensityMax x ∂volume = 1 / 3 :=
  (integrableOn_and_integral_Ioi measurable_ordinateDensityMax
    (fun _ hx ↦ ordinateDensityMax_nonneg (Set.mem_Ioi.mp hx).le) (by norm_num)
    (by rw [lintegral_Ioi_ordinateDensityMax, ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num)).2

/-- Total Bochner integral of `ordinateDensitySadd` on `(0, ∞)` equals `4 / 3`. -/
theorem integral_Ioi_ordinateDensitySadd :
    ∫ x in Set.Ioi (0 : ℝ), ordinateDensitySadd x ∂volume = 4 / 3 :=
  (integrableOn_and_integral_Ioi measurable_ordinateDensitySadd
    (fun _ hx ↦ ordinateDensitySadd_nonneg (Set.mem_Ioi.mp hx).le) (by norm_num)
    (by
      rw [lintegral_Ioi_ordinateDensitySadd, ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num)).2

/-- Total Bochner integral of `ordinateDensityCrit` on `(0, ∞)` equals `5 / 3`. -/
theorem integral_Ioi_ordinateDensityCrit :
    ∫ x in Set.Ioi (0 : ℝ), ordinateDensityCrit x ∂volume = 5 / 3 :=
  (integrableOn_and_integral_Ioi measurable_ordinateDensityCrit
    (fun _ hx ↦ ordinateDensityCrit_nonneg (Set.mem_Ioi.mp hx).le) (by norm_num)
    (by
      rw [lintegral_Ioi_ordinateDensityCrit, ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num)).2

/-! ### 3. Planar `u`-Density Weak Identities -/

private lemma norm_exp_neg_half_sq' (z : ℂ) :
    ‖((Real.exp (-(‖z‖ ^ 2 / 2)) : ℝ) : ℂ)‖ ^ 2 = Real.exp (-‖z‖ ^ 2) := by
  rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_nat_mul]
  congr 1; push_cast; ring

private lemma tsum_set_eq {X Y : Set ℂ} {φ : ℂ → ℝ≥0∞} (h : X = Y) :
    (∑' z : ↑X, φ z.1) = ∑' z : ↑Y, φ z.1 := by subst h; rfl

private lemma tsum_indicator_coe {A B : Set ℂ} (f : ℂ → ℝ≥0∞) :
    (∑' z : ↑(A ∩ B), f z.1) = ∑' z : ↑A, B.indicator f z.1 := by
  classical
  rw [tsum_subtype (A ∩ B) f, tsum_subtype A (B.indicator f)]
  refine tsum_congr fun z ↦ ?_
  by_cases hA : z ∈ A <;> by_cases hB : z ∈ B <;> simp [Set.indicator, hA, hB]

private lemma nuMeasure_mul_inv_two_pi_sq (S : Set ℂ) :
    volume S * ENNReal.ofReal (2 * Real.pi ^ 2)⁻¹ =
      nuMeasure S * ENNReal.ofReal (2 * Real.pi)⁻¹ := by
  rw [nuMeasure_apply, mul_comm (volume S), mul_comm (ENNReal.ofReal Real.pi⁻¹ * volume S),
    ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  congr 2; have hpi : Real.pi ≠ 0 := Real.pi_ne_zero; field_simp

private lemma chernHessianDet_pos_iff_fin2 {a : ℕ → ℂ} (ha : IsTemperedSeq a) (z : ℂ) :
    0 < chernHessianDet (gef a) z ↔
      ![((Real.exp (-(‖z‖ ^ 2 / 2)) : ℝ) : ℂ) * chernRaise (chernRaise (gef a)) z,
        ((Real.exp (-(‖z‖ ^ 2 / 2)) : ℝ) : ℂ) * (-gef a z)] ∈
        {y : Fin 2 → ℂ | ‖y 0‖ ^ 2 < ‖y 1‖ ^ 2} := by
  simp only [mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    norm_mul, mul_pow, norm_neg, norm_exp_neg_half_sq',
    chernHessianDet_of_differentiable (differentiable_gef ha) z, sub_pos]
  exact (mul_lt_mul_iff_right₀ (Real.exp_pos (-‖z‖ ^ 2))).symm

private lemma chernHessianDet_neg_iff_fin2 {a : ℕ → ℂ} (ha : IsTemperedSeq a) (z : ℂ) :
    chernHessianDet (gef a) z < 0 ↔
      ![((Real.exp (-(‖z‖ ^ 2 / 2)) : ℝ) : ℂ) * chernRaise (chernRaise (gef a)) z,
        ((Real.exp (-(‖z‖ ^ 2 / 2)) : ℝ) : ℂ) * (-gef a z)] ∈
        {y : Fin 2 → ℂ | ‖y 1‖ ^ 2 < ‖y 0‖ ^ 2} := by
  simp only [mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    norm_mul, mul_pow, norm_neg, norm_exp_neg_half_sq',
    chernHessianDet_of_differentiable (differentiable_gef ha) z, sub_neg]
  exact (mul_lt_mul_iff_right₀ (Real.exp_pos (-‖z‖ ^ 2))).symm

private lemma lintegral_planar_ordinate_of_cond {S : Set ℂ} (hS : MeasurableSet S)
    {Φ : ℂ → ℝ≥0∞} (hΦ : Measurable Φ) {B : Set (Fin 2 → ℂ)} (hB : MeasurableSet B)
    {cond : ℝ → ℝ → ℝ≥0∞} (hcond : Measurable (Function.uncurry cond))
    (hB_cond : ∀ y : Fin 2 → ℂ,
      B.indicator (1 : (Fin 2 → ℂ) → ℝ≥0∞) y = cond (‖y 0‖ ^ 2) (‖y 1‖ ^ 2))
    {A : (ℕ → ℂ) → Set ℂ}
    (hae_A : ∀ᵐ a ∂whiteNoiseMeasure,
      S ∩ A a = (S ∩ {z : ℂ | chernRaise (gef a) z = 0}) ∩
        {z : ℂ | ![((Real.exp (-(‖z‖ ^ 2 / 2)) : ℝ) : ℂ) * chernRaise (chernRaise (gef a)) z,
                   ((Real.exp (-(‖z‖ ^ 2 / 2)) : ℝ) : ℂ) * (-gef a z)] ∈ B})
    {D : ℂ → ℝ}
    (hD_eq : ∀ u : ℂ, ENNReal.ofReal (2 * Real.pi)⁻¹ *
      (ENNReal.ofReal (Real.exp (-‖u‖ ^ 2)) *
        ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-(r / 2))) *
          (ENNReal.ofReal |r - ‖u‖ ^ 2| * cond r (‖u‖ ^ 2)) ∂volume) =
      ENNReal.ofReal (D u)) :
    ∫⁻ a : ℕ → ℂ,
        (∑' z : ↑(S ∩ A a),
          Φ (((Real.exp (-(‖(z : ℂ)‖ ^ 2 / 2)) : ℝ) : ℂ) * gef a z)) ∂whiteNoiseMeasure =
      nuMeasure S * ∫⁻ u : ℂ, Φ u * ENNReal.ofReal (D u) ∂volume := by
  classical
  let Φ_y : (Fin 2 → ℂ) → ℝ≥0∞ := B.indicator (fun w ↦ Φ (-w 1))
  let Φ_kr : ℂ → (Fin 2 → ℂ) → ℝ≥0∞ := fun _ ↦ Φ_y
  have hΦ_kr : Measurable (Function.uncurry Φ_kr) :=
    ((hΦ.comp (measurable_neg.comp (measurable_pi_apply 1))).indicator hB).comp measurable_snd
  have hae : ∀ᵐ a ∂whiteNoiseMeasure,
      (∑' z : ↑(S ∩ A a), Φ (((Real.exp (-(‖(z : ℂ)‖ ^ 2 / 2)) : ℝ) : ℂ) * gef a z)) =
      ∑' z : ↑(S ∩ {z : ℂ | chernRaise (gef a) z = 0}),
        Φ_kr z ![((Real.exp (-(‖(z : ℂ)‖ ^ 2 / 2)) : ℝ) : ℂ) * chernRaise (chernRaise (gef a)) z,
          ((Real.exp (-(‖(z : ℂ)‖ ^ 2 / 2)) : ℝ) : ℂ) * (-gef a z)] := by
    filter_upwards [hae_A] with a hset
    rw [tsum_set_eq (φ := fun w : ℂ ↦ Φ (((Real.exp (-(‖w‖ ^ 2 / 2)) : ℝ) : ℂ) * gef a w)) hset,
      tsum_indicator_coe (fun w : ℂ ↦ Φ (((Real.exp (-(‖w‖ ^ 2 / 2)) : ℝ) : ℂ) * gef a w))]
    refine tsum_congr fun z ↦ ?_
    let yz : Fin 2 → ℂ :=
      ![((Real.exp (-(‖z.1‖ ^ 2 / 2)) : ℝ) : ℂ) * chernRaise (chernRaise (gef a)) z.1,
        ((Real.exp (-(‖z.1‖ ^ 2 / 2)) : ℝ) : ℂ) * (-gef a z.1)]
    have hneg_y : -yz 1 = ((Real.exp (-(‖z.1‖ ^ 2 / 2)) : ℝ) : ℂ) * gef a z.1 := by
      dsimp only [yz]; simp [mul_neg]
    dsimp only [Φ_kr, Φ_y]
    by_cases h : yz ∈ B
    · rw [Set.indicator_of_mem (show z.1 ∈ _ from h), Set.indicator_of_mem h, hneg_y]
    · rw [Set.indicator_of_notMem (show z.1 ∉ _ from h), Set.indicator_of_notMem h]
  rw [lintegral_congr_ae hae, lintegral_tsum_chernCrit_eq hS hΦ_kr]
  let g : ℂ → ℂ → ℝ≥0∞ := fun v u ↦
    ENNReal.ofReal ((2 * Real.pi ^ 3)⁻¹ * Real.exp (-(‖v‖ ^ 2 / 2 + ‖u‖ ^ 2))) *
      (ENNReal.ofReal |‖v‖ ^ 2 - ‖u‖ ^ 2| * (Φ (-u) * cond (‖v‖ ^ 2) (‖u‖ ^ 2)))
  have hg_m : Measurable (Function.uncurry g) :=
    ((by fun_prop : Continuous fun p : ℂ × ℂ ↦
      (2 * Real.pi ^ 3)⁻¹ * Real.exp (-(‖p.1‖ ^ 2 / 2 + ‖p.2‖ ^ 2))).measurable.ennreal_ofReal).mul
      (((by fun_prop : Continuous fun p : ℂ × ℂ ↦
        |‖p.1‖ ^ 2 - ‖p.2‖ ^ 2|).measurable.ennreal_ofReal).mul
        ((hΦ.comp (measurable_neg.comp measurable_snd)).mul (hcond.comp
          (((continuous_norm.measurable.comp measurable_fst).pow_const 2).prodMk
            ((continuous_norm.measurable.comp measurable_snd).pow_const 2)))))
  let e := MeasurableEquiv.finTwoArrow (α := ℂ)
  have hcomp := (volume_preserving_finTwoArrow ℂ).lintegral_comp_emb e.measurableEmbedding
    (fun p : ℂ × ℂ ↦ g p.1 p.2)
  have hk_m : Measurable (Function.uncurry fun u : ℂ ↦ fun r : ℝ ↦
      ENNReal.ofReal (Real.exp (-(r / 2))) * (ENNReal.ofReal |r - ‖u‖ ^ 2| * cond r (‖u‖ ^ 2))) :=
    (by fun_prop : Continuous fun q : ℂ × ℝ ↦ Real.exp (-(q.2 / 2))).measurable.ennreal_ofReal.mul
      (((by fun_prop : Continuous fun q : ℂ × ℝ ↦ |q.2 - ‖q.1‖ ^ 2|).measurable.ennreal_ofReal).mul
        (hcond.comp (measurable_snd.prodMk
          ((continuous_norm.measurable.comp measurable_fst).pow_const 2))))
  have hout_m : Measurable (fun u : ℂ ↦ Φ u * (ENNReal.ofReal (Real.exp (-‖u‖ ^ 2)) *
      ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-(r / 2))) *
        (ENNReal.ofReal |r - ‖u‖ ^ 2| * cond r (‖u‖ ^ 2)) ∂volume)) :=
    hΦ.mul ((by fun_prop : Continuous fun u : ℂ ↦
      Real.exp (-‖u‖ ^ 2)).measurable.ennreal_ofReal.mul hk_m.lintegral_prod_right')
  have hrew : ∀ y : Fin 2 → ℂ,
      ENNReal.ofReal ((2 * Real.pi ^ 3)⁻¹ * Real.exp (-(‖y 0‖ ^ 2 / 2 + ‖y 1‖ ^ 2))) *
        (ENNReal.ofReal |‖y 0‖ ^ 2 - ‖y 1‖ ^ 2| * Φ_y y) = g (y 0) (y 1) := fun y ↦ by
    dsimp only [g, Φ_y]; have h1 := hB_cond y
    by_cases hy : y ∈ B
    · rw [Set.indicator_of_mem hy, Pi.one_apply] at h1; rw [Set.indicator_of_mem hy, ← h1, mul_one]
    · rw [Set.indicator_of_notMem hy] at h1; rw [Set.indicator_of_notMem hy, ← h1]; simp [mul_zero]
  have hstep1 : ∫⁻ y : Fin 2 → ℂ, g (y 0) (y 1) ∂volume =
      ∫⁻ u : ℂ, ∫⁻ v : ℂ, g v u ∂volume ∂volume := by
    change ∫⁻ a : Fin 2 → ℂ, g (e a).1 (e a).2 ∂volume = _; rw [hcomp]
    change ∫⁻ b : ℂ × ℂ, Function.uncurry g b ∂volume = _
    rw [Measure.volume_eq_prod, lintegral_prod_symm _ hg_m.aemeasurable]; rfl
  have hneg : ∫⁻ u : ℂ, ∫⁻ v : ℂ, g v u ∂volume ∂volume =
      ∫⁻ u : ℂ, ∫⁻ v : ℂ, g v (-u) ∂volume ∂volume :=
    ((Measure.measurePreserving_neg (volume : Measure ℂ)).lintegral_comp_emb
      (MeasurableEquiv.neg ℂ).measurableEmbedding (fun u : ℂ ↦ ∫⁻ v : ℂ, g v u ∂volume)).symm
  have hrad : ∀ u : ℂ, ∫⁻ v : ℂ, g v (-u) ∂volume =
      ENNReal.ofReal (2 * Real.pi ^ 2)⁻¹ * (Φ u * (ENNReal.ofReal (Real.exp (-‖u‖ ^ 2)) *
        ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-(r / 2))) *
          (ENNReal.ofReal |r - ‖u‖ ^ 2| * cond r (‖u‖ ^ 2)) ∂volume)) := fun u ↦ by
    let h : ℝ → ℝ≥0∞ := fun r ↦
      ENNReal.ofReal (Real.exp (-(r / 2))) * (ENNReal.ofReal |r - ‖u‖ ^ 2| * cond r (‖u‖ ^ 2))
    have hh_m : Measurable h := hk_m.comp (measurable_const.prodMk measurable_id)
    let C : ℝ≥0∞ :=
      ENNReal.ofReal (2 * Real.pi ^ 3)⁻¹ * (Φ u * ENNReal.ofReal (Real.exp (-‖u‖ ^ 2)))
    have hrv : ∀ v : ℂ, g v (-u) = C * h (‖v‖ ^ 2) := fun v ↦ by
      dsimp only [g, C, h]
      rw [norm_neg, neg_neg, ENNReal.ofReal_mul (by positivity),
        show -(‖v‖ ^ 2 / 2 + ‖u‖ ^ 2) = -(‖v‖ ^ 2 / 2) + -‖u‖ ^ 2 by ring,
        Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]; ring
    simp_rw [hrv]
    rw [lintegral_const_mul C (f := fun v : ℂ ↦ h (‖v‖ ^ 2))
        (hh_m.comp (continuous_norm.measurable.pow_const 2)), lintegral_complex_radial hh_m]
    have hpi : ENNReal.ofReal (2 * Real.pi ^ 3)⁻¹ * ENNReal.ofReal Real.pi =
        ENNReal.ofReal (2 * Real.pi ^ 2)⁻¹ := by
      rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; have hp := Real.pi_ne_zero; field_simp
    calc C * (ENNReal.ofReal Real.pi * ∫⁻ r in Set.Ioi (0 : ℝ), h r ∂volume)
        = (ENNReal.ofReal (2 * Real.pi ^ 3)⁻¹ * ENNReal.ofReal Real.pi) *
            (Φ u * (ENNReal.ofReal (Real.exp (-‖u‖ ^ 2)) *
              ∫⁻ r in Set.Ioi (0 : ℝ), h r ∂volume)) := by dsimp only [C]; ring
      _ = _ := by rw [hpi]
  have hinner_eval : ∀ z : ℂ, ∫⁻ y : Fin 2 → ℂ,
        ENNReal.ofReal ((2 * Real.pi ^ 3)⁻¹ * Real.exp (-(‖y 0‖ ^ 2 / 2 + ‖y 1‖ ^ 2))) *
          (ENNReal.ofReal |‖y 0‖ ^ 2 - ‖y 1‖ ^ 2| * Φ_kr z y) ∂volume =
      ENNReal.ofReal (2 * Real.pi ^ 2)⁻¹ * ∫⁻ u : ℂ, Φ u * (ENNReal.ofReal (Real.exp (-‖u‖ ^ 2)) *
        ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-(r / 2))) *
          (ENNReal.ofReal |r - ‖u‖ ^ 2| * cond r (‖u‖ ^ 2)) ∂volume) ∂volume := fun _ ↦ by
    change ∫⁻ y : Fin 2 → ℂ, _ * (_ * Φ_y y) ∂volume = _
    simp_rw [hrew]; rw [hstep1, hneg]; simp_rw [hrad]; rw [lintegral_const_mul _ hout_m]
  simp_rw [hinner_eval]
  rw [setLIntegral_const, mul_comm _ (volume S), ← mul_assoc, nuMeasure_mul_inv_two_pi_sq,
    mul_assoc, ← lintegral_const_mul _ hout_m]
  congr 1
  exact lintegral_congr fun u ↦ by
    rw [mul_left_comm (ENNReal.ofReal (2 * Real.pi)⁻¹) (Φ u), hD_eq u]

/-- Planar `u`-density weak identity for local maxima of `weightedModSq (gef a)`. -/
theorem lintegral_planar_ordinate_max {S : Set ℂ} (hS : MeasurableSet S)
    {Φ : ℂ → ℝ≥0∞} (hΦ : Measurable Φ) :
    ∫⁻ a : ℕ → ℂ,
        (∑' z : ↑(S ∩ {z : ℂ | IsLocalMax (weightedModSq (gef a)) z}),
          Φ (((Real.exp (-(‖(z : ℂ)‖ ^ 2 / 2)) : ℝ) : ℂ) * gef a z)) ∂whiteNoiseMeasure =
      nuMeasure S * ∫⁻ u : ℂ, Φ u * ENNReal.ofReal (planarOrdinateDensityMax u) ∂volume := by
  let B : Set (Fin 2 → ℂ) := {y : Fin 2 → ℂ | ‖y 0‖ ^ 2 < ‖y 1‖ ^ 2}
  let cond : ℝ → ℝ → ℝ≥0∞ := fun r t ↦ Set.indicator {p : ℝ × ℝ | p.1 < p.2} 1 (r, t)
  have hB : MeasurableSet B :=
    (isOpen_lt ((continuous_norm.comp (continuous_apply 0)).pow 2)
      ((continuous_norm.comp (continuous_apply 1)).pow 2)).measurableSet
  have hcond : Measurable (Function.uncurry cond) :=
    measurable_const.indicator (isOpen_lt continuous_fst continuous_snd).measurableSet
  refine lintegral_planar_ordinate_of_cond hS hΦ hB hcond
    (fun y ↦ by simp [Set.indicator, B, cond]) ?_ fun u ↦ ?_
  · filter_upwards [ae_isTemperedSeq_whiteNoiseMeasure, ae_proposition1_gef] with a ha hprop
    ext z; simp only [mem_inter_iff, mem_ofPred_eq, (hprop z).2.2.2.1]
    exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨⟨h1, h2⟩, (chernHessianDet_pos_iff_fin2 ha z).mp h3⟩,
      fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨h1, h2, (chernHessianDet_pos_iff_fin2 ha z).mpr h3⟩⟩
  · rw [lintegral_Ioi_sub_exp_lt (sq_nonneg ‖u‖),
      ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (by positivity),
      planarOrdinateDensityMax_apply]
    congr 1; have hpi : Real.pi ≠ 0 := Real.pi_ne_zero; field_simp

/-- Planar `u`-density weak identity for saddle points of `weightedModSq (gef a)`. -/
theorem lintegral_planar_ordinate_sadd {S : Set ℂ} (hS : MeasurableSet S)
    {Φ : ℂ → ℝ≥0∞} (hΦ : Measurable Φ) :
    ∫⁻ a : ℕ → ℂ,
        (∑' z : ↑(S ∩ {z : ℂ | IsSaddlePoint (weightedModSq (gef a)) z}),
          Φ (((Real.exp (-(‖(z : ℂ)‖ ^ 2 / 2)) : ℝ) : ℂ) * gef a z)) ∂whiteNoiseMeasure =
      nuMeasure S * ∫⁻ u : ℂ, Φ u * ENNReal.ofReal (planarOrdinateDensitySadd u) ∂volume := by
  let B : Set (Fin 2 → ℂ) := {y : Fin 2 → ℂ | ‖y 1‖ ^ 2 < ‖y 0‖ ^ 2}
  let cond : ℝ → ℝ → ℝ≥0∞ := fun r t ↦ Set.indicator {p : ℝ × ℝ | p.2 < p.1} 1 (r, t)
  have hB : MeasurableSet B :=
    (isOpen_lt ((continuous_norm.comp (continuous_apply 1)).pow 2)
      ((continuous_norm.comp (continuous_apply 0)).pow 2)).measurableSet
  have hcond : Measurable (Function.uncurry cond) :=
    measurable_const.indicator (isOpen_lt continuous_snd continuous_fst).measurableSet
  refine lintegral_planar_ordinate_of_cond hS hΦ hB hcond
    (fun y ↦ by simp [Set.indicator, B, cond]) ?_ fun u ↦ ?_
  · filter_upwards [ae_isTemperedSeq_whiteNoiseMeasure, ae_proposition1_gef] with a ha hprop
    ext z; simp only [mem_inter_iff, mem_ofPred_eq, (hprop z).2.2.2.2]
    exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨⟨h1, h2⟩, (chernHessianDet_neg_iff_fin2 ha z).mp h3⟩,
      fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨h1, h2, (chernHessianDet_neg_iff_fin2 ha z).mpr h3⟩⟩
  · rw [lintegral_Ioi_sub_exp_gt (sq_nonneg ‖u‖),
      ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (by positivity),
      planarOrdinateDensitySadd_apply]
    congr 1
    rw [show (2 * Real.pi)⁻¹ * (Real.exp (-‖u‖ ^ 2) * (4 * Real.exp (-(‖u‖ ^ 2 / 2)))) =
        2 * Real.pi⁻¹ * (Real.exp (-(‖u‖ ^ 2 / 2)) * Real.exp (-‖u‖ ^ 2)) by ring,
      ← exp_neg_three_halves_eq]

/-- Planar `u`-density weak identity for all Chern critical points `chernRaise (gef a) z = 0`. -/
theorem lintegral_planar_ordinate_crit {S : Set ℂ} (hS : MeasurableSet S)
    {Φ : ℂ → ℝ≥0∞} (hΦ : Measurable Φ) :
    ∫⁻ a : ℕ → ℂ,
        (∑' z : ↑(S ∩ {z : ℂ | chernRaise (gef a) z = 0}),
          Φ (((Real.exp (-(‖(z : ℂ)‖ ^ 2 / 2)) : ℝ) : ℂ) * gef a z)) ∂whiteNoiseMeasure =
      nuMeasure S * ∫⁻ u : ℂ, Φ u * ENNReal.ofReal (planarOrdinateDensityCrit u) ∂volume := by
  let cond : ℝ → ℝ → ℝ≥0∞ := fun _ _ ↦ 1
  have hcond : Measurable (Function.uncurry cond) := measurable_const
  refine lintegral_planar_ordinate_of_cond hS hΦ MeasurableSet.univ hcond
    (fun _ ↦ by simp [cond]) (Filter.Eventually.of_forall fun a ↦ by ext z; simp) fun u ↦ ?_
  have hsplit : ∀ r : ℝ,
      ENNReal.ofReal (Real.exp (-(r / 2))) * (ENNReal.ofReal |r - ‖u‖ ^ 2| * cond r (‖u‖ ^ 2)) =
      ENNReal.ofReal (Real.exp (-(r / 2))) *
        (ENNReal.ofReal |r - ‖u‖ ^ 2| * Set.indicator {p : ℝ × ℝ | p.1 < p.2} 1 (r, ‖u‖ ^ 2)) +
      ENNReal.ofReal (Real.exp (-(r / 2))) *
        (ENNReal.ofReal |r - ‖u‖ ^ 2| * Set.indicator {p : ℝ × ℝ | p.2 < p.1} 1 (r, ‖u‖ ^ 2)) :=
    fun r ↦ by
      dsimp only [cond]; rcases lt_trichotomy r (‖u‖ ^ 2) with h | h | h
      · simp [Set.indicator, h, not_lt.mpr h.le]
      · simp [h]
      · simp [Set.indicator, h, not_lt.mpr h.le]
  have hm_lt : Measurable (fun r : ℝ ↦
      ENNReal.ofReal (Real.exp (-(r / 2))) * (ENNReal.ofReal |r - ‖u‖ ^ 2| *
        Set.indicator {p : ℝ × ℝ | p.1 < p.2} 1 (r, ‖u‖ ^ 2))) :=
    (by fun_prop : Continuous fun r : ℝ ↦ Real.exp (-(r / 2))).measurable.ennreal_ofReal.mul
      (((by fun_prop : Continuous fun r : ℝ ↦ |r - ‖u‖ ^ 2|).measurable.ennreal_ofReal).mul
        ((measurable_const.indicator
          (isOpen_lt continuous_fst continuous_snd).measurableSet).comp
          (measurable_id.prodMk measurable_const)))
  simp_rw [hsplit]
  rw [lintegral_add_left hm_lt, lintegral_Ioi_sub_exp_lt (sq_nonneg ‖u‖),
    lintegral_Ioi_sub_exp_gt (sq_nonneg ‖u‖),
    ← ENNReal.ofReal_add (by linarith [sub_two_add_two_exp_nonneg (‖u‖ ^ 2)]) (by positivity),
    ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (by positivity),
    planarOrdinateDensityCrit_apply]
  congr 1; have hpi : Real.pi ≠ 0 := Real.pi_ne_zero; field_simp; ring

/-! ### 4. Weak `ENNReal` Ordinate Density Identities -/

private lemma sqrt_weightedModSq_eq (F : ℂ → ℂ) (z : ℂ) :
    Real.sqrt (weightedModSq F z) =
      ‖((Real.exp (-(‖z‖ ^ 2 / 2)) : ℝ) : ℂ) * F z‖ := by
  have hexp : Real.sqrt (Real.exp (-‖z‖ ^ 2)) = Real.exp (-(‖z‖ ^ 2 / 2)) := by
    rw [← Real.sqrt_sq (Real.exp_pos (-(‖z‖ ^ 2 / 2))).le, ← Real.exp_nat_mul]
    congr 2; push_cast; ring
  rw [weightedModSq_apply, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _), hexp,
    norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, mul_comm]

private lemma lintegral_radial_planar_ordinate {ψ : ℝ → ℝ≥0∞} (hψ : Measurable ψ)
    {g : ℝ → ℝ} (hg_m : Measurable g)
    {D : ℝ → ℝ} (hD : ∀ x : ℝ, 0 ≤ x → D x = 2 * x * Real.pi * g (x ^ 2)) :
    ∫⁻ u : ℂ, ψ ‖u‖ * ENNReal.ofReal (g (‖u‖ ^ 2)) ∂volume =
      ∫⁻ x in Set.Ioi (0 : ℝ), ψ x * ENNReal.ofReal (D x) ∂volume := by
  have hf_m : Measurable (fun r : ℝ ↦ ψ (Real.sqrt r) * ENNReal.ofReal (g r)) :=
    (hψ.comp Real.continuous_sqrt.measurable).mul hg_m.ennreal_ofReal
  have h1 : ∀ u : ℂ, ψ ‖u‖ * ENNReal.ofReal (g (‖u‖ ^ 2)) =
      (fun r : ℝ ↦ ψ (Real.sqrt r) * ENNReal.ofReal (g r)) (‖u‖ ^ 2) := fun u ↦ by
    dsimp only; rw [Real.sqrt_sq (norm_nonneg u)]
  have hmul_m : Measurable (fun x : ℝ ↦
      ENNReal.ofReal (2 * x) * (ψ (Real.sqrt (x ^ 2)) * ENNReal.ofReal (g (x ^ 2)))) :=
    (by fun_prop : Continuous fun x : ℝ ↦ 2 * x).measurable.ennreal_ofReal.mul
      (hf_m.comp (continuous_pow 2).measurable)
  simp_rw [h1]
  rw [lintegral_complex_radial hf_m, lintegral_Ioi_sq, ← lintegral_const_mul _ hmul_m]
  refine setLIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
  have hx_pos : 0 < x := Set.mem_Ioi.mp hx
  rw [Real.sqrt_sq hx_pos.le, mul_left_comm (ENNReal.ofReal Real.pi) (ENNReal.ofReal (2 * x)) _,
    ← mul_assoc, mul_left_comm _ (ψ x) _,
    ← ENNReal.ofReal_mul (mul_nonneg two_pos.le hx_pos.le),
    ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg two_pos.le hx_pos.le) Real.pi_nonneg),
    hD x hx_pos.le]

private lemma lintegral_ordinate_of_planar {P : (ℕ → ℂ) → Set ℂ} {S : Set ℂ}
    {ψ : ℝ → ℝ≥0∞} (hψ : Measurable ψ) {g : ℝ → ℝ} (hg_m : Measurable g)
    {D : ℝ → ℝ} (hD : ∀ x : ℝ, 0 ≤ x → D x = 2 * x * Real.pi * g (x ^ 2))
    (hplanar : ∫⁻ a : ℕ → ℂ, (∑' z : ↑(S ∩ P a),
        ψ ‖((Real.exp (-(‖(z : ℂ)‖ ^ 2 / 2)) : ℝ) : ℂ) * gef a z‖) ∂whiteNoiseMeasure =
      nuMeasure S * ∫⁻ u : ℂ, ψ ‖u‖ * ENNReal.ofReal (g (‖u‖ ^ 2)) ∂volume) :
    ∫⁻ a : ℕ → ℂ, (∑' z : ↑(S ∩ P a), ψ (Real.sqrt (weightedModSq (gef a) z)))
        ∂whiteNoiseMeasure =
      nuMeasure S * ∫⁻ x in Set.Ioi (0 : ℝ), ψ x * ENNReal.ofReal (D x) ∂volume := by
  have hrew : ∀ a : ℕ → ℂ, (∑' z : ↑(S ∩ P a), ψ (Real.sqrt (weightedModSq (gef a) z))) =
      ∑' z : ↑(S ∩ P a),
        ψ ‖((Real.exp (-(‖(z : ℂ)‖ ^ 2 / 2)) : ℝ) : ℂ) * gef a z‖ :=
    fun a ↦ tsum_congr fun z ↦ by rw [sqrt_weightedModSq_eq]
  simp_rw [hrew]
  rw [hplanar, lintegral_radial_planar_ordinate hψ hg_m hD]

/-- Weak `ENNReal` ordinate density identity for local maxima of `weightedModSq (gef a)`. -/
theorem lintegral_ordinate_max {S : Set ℂ} (hS : MeasurableSet S)
    {ψ : ℝ → ℝ≥0∞} (hψ : Measurable ψ) :
    ∫⁻ a : ℕ → ℂ,
        (∑' z : ↑(S ∩ {z : ℂ | IsLocalMax (weightedModSq (gef a)) z}),
          ψ (Real.sqrt (weightedModSq (gef a) z))) ∂whiteNoiseMeasure =
      nuMeasure S *
        ∫⁻ x in Set.Ioi (0 : ℝ), ψ x * ENNReal.ofReal (ordinateDensityMax x) ∂volume :=
  lintegral_ordinate_of_planar hψ
    (g := fun r ↦ Real.pi⁻¹ * (r - 2 + 2 * Real.exp (-(r / 2))) * Real.exp (-r)) (by fun_prop)
    (fun x _ ↦ by
      rw [ordinateDensityMax_apply]; have hpi : Real.pi ≠ 0 := Real.pi_ne_zero; field_simp)
    (by simpa only [planarOrdinateDensityMax_apply, Function.comp_apply] using
      lintegral_planar_ordinate_max hS (hψ.comp continuous_norm.measurable))

/-- Weak `ENNReal` ordinate density identity for saddle points of `weightedModSq (gef a)`. -/
theorem lintegral_ordinate_sadd {S : Set ℂ} (hS : MeasurableSet S)
    {ψ : ℝ → ℝ≥0∞} (hψ : Measurable ψ) :
    ∫⁻ a : ℕ → ℂ,
        (∑' z : ↑(S ∩ {z : ℂ | IsSaddlePoint (weightedModSq (gef a)) z}),
          ψ (Real.sqrt (weightedModSq (gef a) z))) ∂whiteNoiseMeasure =
      nuMeasure S *
        ∫⁻ x in Set.Ioi (0 : ℝ), ψ x * ENNReal.ofReal (ordinateDensitySadd x) ∂volume :=
  lintegral_ordinate_of_planar hψ
    (g := fun r ↦ 2 * Real.pi⁻¹ * Real.exp (-(3 / 2 * r))) (by fun_prop)
    (fun x _ ↦ by
      rw [ordinateDensitySadd_apply]; have hpi : Real.pi ≠ 0 := Real.pi_ne_zero; field_simp; ring)
    (by simpa only [planarOrdinateDensitySadd_apply, Function.comp_apply] using
      lintegral_planar_ordinate_sadd hS (hψ.comp continuous_norm.measurable))

/-- Weak `ENNReal` ordinate density identity for Chern critical points
`chernRaise (gef a) z = 0`. -/
theorem lintegral_ordinate_crit {S : Set ℂ} (hS : MeasurableSet S)
    {ψ : ℝ → ℝ≥0∞} (hψ : Measurable ψ) :
    ∫⁻ a : ℕ → ℂ,
        (∑' z : ↑(S ∩ {z : ℂ | chernRaise (gef a) z = 0}),
          ψ (Real.sqrt (weightedModSq (gef a) z))) ∂whiteNoiseMeasure =
      nuMeasure S *
        ∫⁻ x in Set.Ioi (0 : ℝ), ψ x * ENNReal.ofReal (ordinateDensityCrit x) ∂volume :=
  lintegral_ordinate_of_planar hψ
    (g := fun r ↦ Real.pi⁻¹ * (r - 2 + 4 * Real.exp (-(r / 2))) * Real.exp (-r)) (by fun_prop)
    (fun x _ ↦ by
      rw [ordinateDensityCrit_apply]; have hpi : Real.pi ≠ 0 := Real.pi_ne_zero; field_simp)
    (by simpa only [planarOrdinateDensityCrit_apply, Function.comp_apply] using
      lintegral_planar_ordinate_crit hS (hψ.comp continuous_norm.measurable))

/-! ### 5. `AEMeasurable` Critical Sums and Real Bochner-Integral Theorem 2 Formulations -/

private def truncHO (H : (ℕ → ℂ) → ℂ → ℂ) (υ : ℕ → ℂ) (z : ℂ) : ℂ :=
  @ite _ (IsTemperedSeq υ) (Classical.propDecidable _) (H υ z) 0

private lemma truncHO_of_pos {H : (ℕ → ℂ) → ℂ → ℂ} {υ : ℕ → ℂ} (hυ : IsTemperedSeq υ) :
    truncHO H υ = H υ := funext fun _ ↦ by
  classical
  exact ite_eq_left_iff.mpr fun h ↦ absurd hυ h

private lemma contDiffOn_truncHO {H : (ℕ → ℂ) → ℂ → ℂ} {U : Set ℂ}
    (hH_sm : ∀ υ, IsTemperedSeq υ → ContDiffOn ℝ 1 (H υ) U) (υ : ℕ → ℂ) :
    ContDiffOn ℝ 1 (truncHO H υ) U := by
  by_cases hυ : IsTemperedSeq υ
  · rw [truncHO_of_pos hυ]; exact hH_sm υ hυ
  · have hzero : truncHO H υ = fun _ ↦ 0 := funext fun _ ↦ by
      classical
      dsimp only [truncHO]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hυ
    rw [hzero]; exact contDiffOn_const

private lemma tsum_union_disjoint_coe' {A B : Set ℂ} (hdisj : Disjoint A B) (f : ℂ → ℝ≥0∞) :
    (∑' z : ↑(A ∪ B), f z.1) = (∑' z : ↑A, f z.1) + (∑' z : ↑B, f z.1) := by
  classical
  rw [tsum_subtype (A ∪ B) f, tsum_subtype A f, tsum_subtype B f, ← tsum_add]
  refine tsum_congr fun z ↦ ?_
  by_cases hA : z ∈ A
  · simp [Set.indicator, hA, Set.disjoint_left.mp hdisj hA]
  · by_cases hB : z ∈ B <;> simp [Set.indicator, hA, hB]

private lemma measurable_tsum_complex'' {α : Type*} [MeasurableSpace α] {u : ℕ → α → ℂ}
    (hu : ∀ k : ℕ, Measurable (u k)) :
    Measurable (fun x : α ↦ ∑' k : ℕ, u k x) := by
  classical
  let S : Set α := {x : α | Summable (fun k : ℕ ↦ u k x)}
  have hS : MeasurableSet S := by
    have heq : S =
        ⋃ M : ℕ, ⋂ N : ℕ, {x : α | ∑ k ∈ Finset.range N, ‖u k x‖ ≤ (M : ℝ)} := by
      ext x; simp only [S, mem_ofPred_eq, mem_iUnion, mem_iInter]; rw [← summable_norm_iff]
      exact ⟨fun hx ↦ let ⟨M, hM⟩ := exists_nat_ge (∑' k : ℕ, ‖u k x‖)
        ⟨M, fun N ↦ (hx.sum_le_tsum (Finset.range N) (fun _ _ ↦ norm_nonneg _)).trans hM⟩,
        fun ⟨_, hM⟩ ↦ summable_of_sum_range_le (fun _ ↦ norm_nonneg _) hM⟩
    rw [heq]
    exact MeasurableSet.iUnion fun M ↦ MeasurableSet.iInter fun N ↦
      (Finset.measurable_sum _ fun k _ ↦ continuous_norm.measurable.comp (hu k))
        isClosed_Iic.measurableSet
  let s : ℕ → α → ℂ := fun N x ↦ if x ∈ S then ∑ k ∈ Finset.range N, u k x else 0
  have hs_meas : ∀ N : ℕ, Measurable (s N) := fun N ↦
    Measurable.ite hS (Finset.measurable_sum _ fun k _ ↦ hu k) measurable_const
  refine measurable_of_tendsto_metrizable hs_meas (tendsto_pi_nhds.mpr fun x ↦ ?_)
  by_cases hx : x ∈ S
  · simpa only [s, hx, ite_true] using hx.hasSum.tendsto_sum_nat
  · have hfx : (fun N ↦ s N x) = fun _ ↦ 0 :=
      funext fun _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hx
    rw [hfx, tsum_eq_zero_of_not_summable hx]; exact tendsto_const_nhds

private lemma measurable_derivSeries_prod :
    Measurable (fun p : (ℕ → ℂ) × ℂ ↦
      ∑' k : ℕ, p.1 k * ((k : ℂ) * p.2 ^ (k - 1) /
        ((Real.sqrt (k.factorial : ℝ) : ℝ) : ℂ))) :=
  measurable_tsum_complex'' fun k ↦
    ((measurable_pi_apply k).comp measurable_fst).mul
      ((measurable_const.mul (measurable_snd.pow_const (k - 1))).div measurable_const)

private lemma measurable_deriv2Series_prod :
    Measurable (fun p : (ℕ → ℂ) × ℂ ↦
      ∑' k : ℕ, p.1 k * ((k : ℂ) * ((k : ℂ) - 1) * p.2 ^ (k - 2) /
        ((Real.sqrt (k.factorial : ℝ) : ℝ) : ℂ))) :=
  measurable_tsum_complex'' fun k ↦
    ((measurable_pi_apply k).comp measurable_fst).mul
      ((measurable_const.mul (measurable_snd.pow_const (k - 2))).div measurable_const)

private lemma ofReal_exp_neg_half_sq_ne_zero' (z : ℂ) :
    ((Real.exp (-(‖z‖ ^ 2 / 2)) : ℝ) : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'

private lemma aemeasurable_tsum_chernCrit_piece {U S : Set ℂ} {j : ℕ} {ψ : ℂ → ℂ}
    {H : (ℕ → ℂ) → ℂ → ℂ} (hU : IsOpen U) (hS : MeasurableSet S) (hSU : S ⊆ U)
    (hψ_ne : ∀ z ∈ U, ψ z ≠ 0) (hH_prod : Measurable (fun q : (ℕ → ℂ) × ℂ ↦ H q.1 q.2))
    (hH_sm : ∀ υ, IsTemperedSeq υ → ContDiffOn ℝ 1 (H υ) U)
    (hsplit : ∀ {a : ℕ → ℂ}, IsTemperedSeq a → ∀ {z : ℂ}, z ∈ U →
      chernRaise (gef a) z = ψ z * (a j - H (dropCoord j a) z))
    {Φ : ℂ → (Fin 2 → ℂ) → ℝ≥0∞} (hΦ : Measurable (Function.uncurry Φ)) :
    AEMeasurable (fun a : ℕ → ℂ ↦
      ∑' z : ↑(S ∩ {z : ℂ | chernRaise (gef a) z = 0}),
        Φ z ![((Real.exp (-(‖(z : ℂ)‖ ^ 2 / 2)) : ℝ) : ℂ) * chernRaise (chernRaise (gef a)) z,
              ((Real.exp (-(‖(z : ℂ)‖ ^ 2 / 2)) : ℝ) : ℂ) * (-gef a z)]) whiteNoiseMeasure := by
  classical
  let w : ℂ → ℂ := fun z ↦ ((Real.exp (-(‖z‖ ^ 2 / 2)) : ℝ) : ℂ)
  let ψ' : ℂ → ℂ := fun z ↦ w z * ψ z
  let Ht : (ℕ → ℂ) → ℂ → ℂ := truncHO H
  have hH_meas : ∀ z, Measurable (fun υ ↦ Ht υ z) := fun z ↦
    Measurable.ite measurableSet_isTemperedSeq
      (hH_prod.comp (measurable_id.prodMk measurable_const)) measurable_const
  have hHt_prod : Measurable (fun q : (ℕ → ℂ) × ℂ ↦ Ht q.1 q.2) :=
    Measurable.ite (measurableSet_isTemperedSeq.preimage measurable_fst) hH_prod measurable_const
  have hψ'_ne : ∀ z ∈ S, ψ' z ≠ 0 := fun z hz ↦
    mul_ne_zero (ofReal_exp_neg_half_sq_ne_zero' z) (hψ_ne z (hSU hz))
  let ins : (ℕ → ℂ) → ℂ → (ℕ → ℂ) := fun υ z ↦ insertCoord j (Ht υ z) υ
  have hins_m : Measurable (fun q : (ℕ → ℂ) × ℂ ↦ ins q.1 q.2) :=
    Measurable.of_eval fun k ↦ by
      simp only [ins, insertCoord_apply]
      split_ifs
      · exact (measurable_pi_apply k).comp measurable_fst
      · exact hHt_prod
      · exact (measurable_pi_apply (k - 1)).comp measurable_fst
  let c2 : (ℕ → ℂ) → ℂ → ℂ := fun b z ↦
    (∑' k : ℕ, b k * ((k : ℂ) * ((k : ℂ) - 1) * z ^ (k - 2) /
      ((Real.sqrt (k.factorial : ℝ) : ℝ) : ℂ))) - 2 * conj z * (∑' k : ℕ, b k *
      ((k : ℂ) * z ^ (k - 1) / ((Real.sqrt (k.factorial : ℝ) : ℝ) : ℂ))) +
    conj z ^ 2 * gef b z
  have hc2_m : Measurable (fun p : (ℕ → ℂ) × ℂ ↦ c2 p.1 p.2) :=
    (measurable_deriv2Series_prod.sub
      ((measurable_const.mul (Complex.continuous_conj.measurable.comp measurable_snd)).mul
        measurable_derivSeries_prod)).add
      (((Complex.continuous_conj.measurable.comp measurable_snd).pow_const 2).mul
        measurable_gef_prod)
  let g : (ℕ → ℂ) → ℂ → ℝ≥0∞ := fun υ z ↦
    U.indicator (fun ζ ↦ Φ ζ ![w ζ * c2 (ins υ ζ) ζ, w ζ * (-gef (ins υ ζ) ζ)]) z
  have hg_m : Measurable (Function.uncurry g) := by
    have hin_m := hins_m.prodMk measurable_snd
    have hvec_m : Measurable (fun q : (ℕ → ℂ) × ℂ ↦
        ![w q.2 * c2 (ins q.1 q.2) q.2, w q.2 * (-gef (ins q.1 q.2) q.2)]) :=
      Measurable.of_eval fun i ↦ by
        fin_cases i
        · exact Measurable.mul (by dsimp only [w]; fun_prop) (hc2_m.comp hin_m)
        · exact Measurable.mul (by dsimp only [w]; fun_prop) (measurable_gef_prod.comp hin_m).neg
    rw [show Function.uncurry g = ((Set.univ : Set (ℕ → ℂ)) ×ˢ U).indicator (fun q ↦
        Φ q.2 ![w q.2 * c2 (ins q.1 q.2) q.2, w q.2 * (-gef (ins q.1 q.2) q.2)]) from
      funext fun ⟨υ, z⟩ ↦ by by_cases hz : z ∈ U <;> simp [g, Set.indicator, hz]]
    exact (hΦ.comp (measurable_snd.prodMk hvec_m)).indicator
      (MeasurableSet.univ.prod hU.measurableSet)
  refine (aemeasurable_tsum_zeros_of_shift (P := whiteNoiseMeasure)
    (X := fun a : ℕ → ℂ ↦ a j) (T := dropCoord j)
    (measurable_pi_apply j).aemeasurable (measurable_dropCoord j).aemeasurable
    (indepFun_eval_dropCoord j)
    ((hasLaw_eval_whiteNoiseMeasure j).map_eq ▸ stdComplexGaussianMeasure_ac_volume)
    hU hS hSU hψ'_ne hH_meas (contDiffOn_truncHO hH_sm) hg_m).congr ?_
  filter_upwards [ae_isTemperedSeq_whiteNoiseMeasure] with a ha
  have hset : S ∩ (shiftField ψ' (fun b : ℕ → ℂ ↦ b j) Ht (dropCoord j) a) ⁻¹' {0} =
      S ∩ {z : ℂ | chernRaise (gef a) z = 0} := by
    ext z; simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, mem_ofPred_eq,
      shiftField_apply, ψ']
    refine and_congr_right fun hz ↦ ?_; dsimp only [Ht]
    rw [truncHO_of_pos (isTemperedSeq_dropCoord (j := j) ha), mul_assoc, ← hsplit ha (hSU hz),
      mul_eq_zero, or_iff_right (ofReal_exp_neg_half_sq_ne_zero' z)]
  rw [hset]
  refine tsum_congr fun z ↦ ?_
  have haj : a j = Ht (dropCoord j a) z.1 := by
    have hsp := hsplit ha (hSU z.2.1); rw [z.2.2, eq_comm, mul_eq_zero] at hsp
    dsimp only [Ht]
    rw [truncHO_of_pos (isTemperedSeq_dropCoord (j := j) ha),
      sub_eq_zero.mp (hsp.resolve_left (hψ_ne z.1 (hSU z.2.1)))]
  have hc2_eq : c2 a z.1 = chernRaise (chernRaise (gef a)) z.1 := by
    dsimp only [c2]
    rw [chernRaise_chernRaise_of_differentiable (differentiable_gef ha) z.1,
      deriv_deriv_gef ha z.1, deriv_gef ha z.1]
  dsimp only [g]
  rw [Set.indicator_of_mem (hSU z.2.1), show ins (dropCoord j a) z.1 = a from by
    dsimp only [ins]; rw [← haj, insertCoord_dropCoord], hc2_eq]

private lemma aemeasurable_tsum_chernCrit {S : Set ℂ} (hS : MeasurableSet S)
    {Φ : ℂ → (Fin 2 → ℂ) → ℝ≥0∞} (hΦ : Measurable (Function.uncurry Φ)) :
    AEMeasurable (fun a : ℕ → ℂ ↦
      ∑' z : ↑(S ∩ {z : ℂ | chernRaise (gef a) z = 0}),
        Φ z ![((Real.exp (-(‖(z : ℂ)‖ ^ 2 / 2)) : ℝ) : ℂ) * chernRaise (chernRaise (gef a)) z,
              ((Real.exp (-(‖(z : ℂ)‖ ^ 2 / 2)) : ℝ) : ℂ) * (-gef a z)]) whiteNoiseMeasure := by
  let U₁ : Set ℂ := Metric.ball (0 : ℂ) (3 / 4)
  let S₁ : Set ℂ := S ∩ U₁
  let S₀ : Set ℂ := S \ U₁
  have hS₀U₀ : S₀ ⊆ {w : ℂ | (1 : ℝ) / 2 < ‖w‖} := fun z hz ↦ by
    change (1 : ℝ) / 2 < ‖z‖; linarith [not_lt.mp (by simpa [U₁, Metric.mem_ball] using hz.2)]
  have hψ₀_ne : ∀ z ∈ {w : ℂ | (1 : ℝ) / 2 < ‖w‖}, -conj z ≠ 0 := fun z hz ↦ by
    have hz0 : z ≠ 0 := fun h ↦ by
      change (1 : ℝ) / 2 < ‖z‖ at hz; rw [h, norm_zero] at hz; norm_num at hz
    exact neg_ne_zero.mpr (by simpa using hz0)
  have hH1_prod : Measurable (fun q : (ℕ → ℂ) × ℂ ↦ chernSplitH1 q.1 q.2) := by
    simp_rw [chernSplitH1_apply]
    exact (measurable_chernCritFun_prod.comp (((measurable_insertCoord 1 0).comp
      measurable_fst).prodMk measurable_snd)).neg.div (by fun_prop)
  have hH0_prod : Measurable (fun q : (ℕ → ℂ) × ℂ ↦ chernSplitH0 q.1 q.2) := by
    simp_rw [chernSplitH0_apply]
    exact (measurable_chernCritFun_prod.comp (((measurable_insertCoord 0 0).comp
      measurable_fst).prodMk measurable_snd)).neg.div (by fun_prop)
  have haem1 := aemeasurable_tsum_chernCrit_piece Metric.isOpen_ball
    (hS.inter Metric.isOpen_ball.measurableSet) inter_subset_right
    (fun z hz ↦ one_sub_norm_sq_ne_zero_of_mem_ball hz) hH1_prod
    (fun _ hυ ↦ contDiffOn_chernSplitH1 hυ) (fun {_} ha {_} hz ↦ chernRaise_gef_split_one ha hz) hΦ
  have haem0 := aemeasurable_tsum_chernCrit_piece (isOpen_lt continuous_const continuous_norm)
    (hS.diff Metric.isOpen_ball.measurableSet) hS₀U₀ hψ₀_ne hH0_prod
    (fun _ hυ ↦ contDiffOn_chernSplitH0 hυ) (fun {_} ha {_} hz ↦ chernRaise_gef_split_zero ha hz) hΦ
  have hSdisj : Disjoint S₁ S₀ := disjoint_sdiff_self_right.mono_left inter_subset_right
  refine (haem1.add haem0).congr (Filter.Eventually.of_forall fun a ↦ ?_)
  dsimp only [Pi.add_apply]
  let φa : ℂ → ℝ≥0∞ := fun w ↦ Φ w ![
    ((Real.exp (-(‖w‖ ^ 2 / 2)) : ℝ) : ℂ) * chernRaise (chernRaise (gef a)) w,
    ((Real.exp (-(‖w‖ ^ 2 / 2)) : ℝ) : ℂ) * (-gef a w)]
  rw [← tsum_union_disjoint_coe' (hSdisj.mono inter_subset_left inter_subset_left) φa]
  exact tsum_set_eq (φ := φa) (by rw [← Set.union_inter_distrib_right, Set.inter_union_sdiff])

private lemma aemeasurable_ordinate_of_cond {S : Set ℂ} (hS : MeasurableSet S)
    {φ : ℝ → ℝ≥0∞} (hφ : Measurable φ) {B : Set (Fin 2 → ℂ)} (hB : MeasurableSet B)
    {A : (ℕ → ℂ) → Set ℂ}
    (hae_A : ∀ᵐ a ∂whiteNoiseMeasure,
      S ∩ A a = (S ∩ {z : ℂ | chernRaise (gef a) z = 0}) ∩
        {z : ℂ | ![((Real.exp (-(‖z‖ ^ 2 / 2)) : ℝ) : ℂ) * chernRaise (chernRaise (gef a)) z,
                   ((Real.exp (-(‖z‖ ^ 2 / 2)) : ℝ) : ℂ) * (-gef a z)] ∈ B}) :
    AEMeasurable (fun a : ℕ → ℂ ↦
      ∑' z : ↑(S ∩ A a), φ (Real.sqrt (weightedModSq (gef a) z))) whiteNoiseMeasure := by
  classical
  let Φ : ℂ → (Fin 2 → ℂ) → ℝ≥0∞ := fun _ y ↦ B.indicator (fun w ↦ φ ‖w 1‖) y
  have hΦ : Measurable (Function.uncurry Φ) :=
    ((hφ.comp (continuous_norm.measurable.comp (measurable_pi_apply 1))).indicator hB).comp
      measurable_snd
  refine (aemeasurable_tsum_chernCrit hS hΦ).congr ?_
  filter_upwards [hae_A] with a hset
  rw [tsum_set_eq (φ := fun w : ℂ ↦ φ (Real.sqrt (weightedModSq (gef a) w))) hset,
    tsum_indicator_coe (fun w : ℂ ↦ φ (Real.sqrt (weightedModSq (gef a) w)))]
  refine tsum_congr fun z ↦ ?_
  let yz : Fin 2 → ℂ :=
    ![((Real.exp (-(‖z.1‖ ^ 2 / 2)) : ℝ) : ℂ) * chernRaise (chernRaise (gef a)) z.1,
      ((Real.exp (-(‖z.1‖ ^ 2 / 2)) : ℝ) : ℂ) * (-gef a z.1)]
  have hnorm_y : ‖yz 1‖ = Real.sqrt (weightedModSq (gef a) z.1) := by
    dsimp only [yz]
    rw [Matrix.cons_val_one, Matrix.cons_val_fin_one, sqrt_weightedModSq_eq, mul_neg, norm_neg]
  dsimp only [Φ]
  by_cases h : yz ∈ B
  · rw [Set.indicator_of_mem h, Set.indicator_of_mem (show z.1 ∈ _ from h), hnorm_y]
  · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (show z.1 ∉ _ from h)]

private lemma aemeasurable_ordinate_max {S : Set ℂ} (hS : MeasurableSet S)
    {φ : ℝ → ℝ≥0∞} (hφ : Measurable φ) :
    AEMeasurable (fun a : ℕ → ℂ ↦
      ∑' z : ↑(S ∩ {z : ℂ | IsLocalMax (weightedModSq (gef a)) z}),
        φ (Real.sqrt (weightedModSq (gef a) z))) whiteNoiseMeasure := by
  have hB : MeasurableSet {y : Fin 2 → ℂ | ‖y 0‖ ^ 2 < ‖y 1‖ ^ 2} :=
    (isOpen_lt ((continuous_norm.comp (continuous_apply 0)).pow 2)
      ((continuous_norm.comp (continuous_apply 1)).pow 2)).measurableSet
  refine aemeasurable_ordinate_of_cond hS hφ hB ?_
  filter_upwards [ae_isTemperedSeq_whiteNoiseMeasure, ae_proposition1_gef] with a ha hprop
  ext z; simp only [mem_inter_iff, mem_ofPred_eq, (hprop z).2.2.2.1]
  exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨⟨h1, h2⟩, (chernHessianDet_pos_iff_fin2 ha z).mp h3⟩,
    fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨h1, h2, (chernHessianDet_pos_iff_fin2 ha z).mpr h3⟩⟩

private lemma aemeasurable_ordinate_sadd {S : Set ℂ} (hS : MeasurableSet S)
    {φ : ℝ → ℝ≥0∞} (hφ : Measurable φ) :
    AEMeasurable (fun a : ℕ → ℂ ↦
      ∑' z : ↑(S ∩ {z : ℂ | IsSaddlePoint (weightedModSq (gef a)) z}),
        φ (Real.sqrt (weightedModSq (gef a) z))) whiteNoiseMeasure := by
  have hB : MeasurableSet {y : Fin 2 → ℂ | ‖y 1‖ ^ 2 < ‖y 0‖ ^ 2} :=
    (isOpen_lt ((continuous_norm.comp (continuous_apply 1)).pow 2)
      ((continuous_norm.comp (continuous_apply 0)).pow 2)).measurableSet
  refine aemeasurable_ordinate_of_cond hS hφ hB ?_
  filter_upwards [ae_isTemperedSeq_whiteNoiseMeasure, ae_proposition1_gef] with a ha hprop
  ext z; simp only [mem_inter_iff, mem_ofPred_eq, (hprop z).2.2.2.2]
  exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨⟨h1, h2⟩, (chernHessianDet_neg_iff_fin2 ha z).mp h3⟩,
    fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨h1, h2, (chernHessianDet_neg_iff_fin2 ha z).mpr h3⟩⟩

private lemma aemeasurable_ordinate_crit {S : Set ℂ} (hS : MeasurableSet S)
    {φ : ℝ → ℝ≥0∞} (hφ : Measurable φ) :
    AEMeasurable (fun a : ℕ → ℂ ↦
      ∑' z : ↑(S ∩ {z : ℂ | chernRaise (gef a) z = 0}),
        φ (Real.sqrt (weightedModSq (gef a) z))) whiteNoiseMeasure :=
  (aemeasurable_tsum_chernCrit hS (Φ := fun _ y ↦ φ ‖y 1‖)
    ((hφ.comp (continuous_norm.measurable.comp (measurable_pi_apply 1))).comp
      measurable_snd)).congr (Filter.Eventually.of_forall fun _ ↦ tsum_congr fun _ ↦ by
    rw [Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_neg, norm_neg, sqrt_weightedModSq_eq])

private lemma nuMeasure_lt_top_of_isCompact {Ω : Set ℂ} (hΩ_comp : IsCompact Ω) :
    nuMeasure Ω < ⊤ := by
  rw [nuMeasure_apply]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hΩ_comp.measure_lt_top

private lemma integrableOn_Ioi_mul_of_le {ψ D : ℝ → ℝ} (hψ_m : Measurable ψ)
    (hψ_nn : ∀ x : ℝ, 0 ≤ ψ x) {C : ℝ} (hψ_le : ∀ x : ℝ, ψ x ≤ C) (hD_m : Measurable D)
    (hD_nn : ∀ x : ℝ, 0 ≤ x → 0 ≤ D x) (hD_int : IntegrableOn D (Set.Ioi (0 : ℝ)) volume) :
    IntegrableOn (fun x : ℝ ↦ ψ x * D x) (Set.Ioi (0 : ℝ)) volume :=
  (hD_int.const_mul C).mono' (hψ_m.mul hD_m).aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Ioi).mono fun x hx ↦ by
      rw [Real.norm_of_nonneg (mul_nonneg (hψ_nn x) (hD_nn x (Set.mem_Ioi.mp hx).le))]
      exact mul_le_mul_of_nonneg_right (hψ_le x) (hD_nn x (Set.mem_Ioi.mp hx).le))

private lemma integral_ordinate_nonneg_part {Ω : Set ℂ} (hΩ_comp : IsCompact Ω)
    {A : (ℕ → ℂ) → Set ℂ} {D : ℝ → ℝ}
    (hA_fin : ∀ᵐ a ∂whiteNoiseMeasure, (Ω ∩ A a).Finite)
    (hD_m : Measurable D) (hD_nn : ∀ x : ℝ, 0 ≤ x → 0 ≤ D x)
    (hD_int : IntegrableOn D (Set.Ioi (0 : ℝ)) volume)
    (h_lint : ∀ {φ : ℝ → ℝ≥0∞}, Measurable φ →
      ∫⁻ a : ℕ → ℂ, (∑' z : ↑(Ω ∩ A a), φ (Real.sqrt (weightedModSq (gef a) z)))
          ∂whiteNoiseMeasure =
        nuMeasure Ω * ∫⁻ x in Set.Ioi (0 : ℝ), φ x * ENNReal.ofReal (D x) ∂volume)
    (h_aem : ∀ {φ : ℝ → ℝ≥0∞}, Measurable φ →
      AEMeasurable (fun a : ℕ → ℂ ↦
        ∑' z : ↑(Ω ∩ A a), φ (Real.sqrt (weightedModSq (gef a) z))) whiteNoiseMeasure)
    {ψ : ℝ → ℝ} (hψ_m : Measurable ψ) (hψ_nn : ∀ x : ℝ, 0 ≤ ψ x)
    {C : ℝ} (hC_nn : 0 ≤ C) (hψ_le : ∀ x : ℝ, ψ x ≤ C) :
    Integrable (fun a : ℕ → ℂ ↦
      ∑' z : ↑(Ω ∩ A a), ψ (Real.sqrt (weightedModSq (gef a) z))) whiteNoiseMeasure ∧
    ∫ a : ℕ → ℂ, (∑' z : ↑(Ω ∩ A a), ψ (Real.sqrt (weightedModSq (gef a) z))) ∂whiteNoiseMeasure =
      nuMeasure.real Ω * ∫ x in Set.Ioi (0 : ℝ), ψ x * D x ∂volume := by
  classical
  let F : (ℕ → ℂ) → ℝ := fun a ↦ ∑' z : ↑(Ω ∩ A a), ψ (Real.sqrt (weightedModSq (gef a) z))
  let G : (ℕ → ℂ) → ℝ≥0∞ := fun a ↦
    ∑' z : ↑(Ω ∩ A a), ENNReal.ofReal (ψ (Real.sqrt (weightedModSq (gef a) z)))
  have hae_fg : ∀ᵐ a ∂whiteNoiseMeasure, F a = (G a).toReal ∧ ENNReal.ofReal (F a) = G a := by
    filter_upwards [hA_fin] with a hfin
    have : Fintype ↑(Ω ∩ A a) := hfin.fintype
    have hsum : G a = ENNReal.ofReal (F a) := by
      dsimp only [F, G]
      rw [tsum_fintype, tsum_fintype,
        ← ENNReal.ofReal_sum_of_nonneg fun z _ ↦ hψ_nn (Real.sqrt (weightedModSq (gef a) z.1))]
    exact ⟨by rw [hsum, ENNReal.toReal_ofReal (tsum_nonneg fun _ ↦ hψ_nn _)], hsum.symm⟩
  have hF_aesm : AEStronglyMeasurable F whiteNoiseMeasure :=
    ((h_aem hψ_m.ennreal_ofReal).ennreal_toReal.congr
      (hae_fg.mono fun _ h ↦ h.1.symm)).aestronglyMeasurable
  have hD_lt : ∫⁻ x in Set.Ioi (0 : ℝ), ENNReal.ofReal (D x) ∂volume < ⊤ := by
    rw [lintegral_congr_ae ((ae_restrict_mem measurableSet_Ioi).mono fun x hx ↦
        (Real.eNorm_of_nonneg (hD_nn x (Set.mem_Ioi.mp hx).le)).symm),
      ← hasFiniteIntegral_iff_eNorm]; exact hD_int.hasFiniteIntegral
  have hnu_lt : nuMeasure Ω < ⊤ := nuMeasure_lt_top_of_isCompact hΩ_comp
  have hlin_eq : ∫⁻ a : ℕ → ℂ, ENNReal.ofReal (F a) ∂whiteNoiseMeasure =
      nuMeasure Ω * ∫⁻ x in Set.Ioi (0 : ℝ), ENNReal.ofReal (ψ x * D x) ∂volume := by
    rw [lintegral_congr_ae (hae_fg.mono fun _ h ↦ h.2), h_lint hψ_m.ennreal_ofReal]
    congr 1
    exact setLIntegral_congr_fun measurableSet_Ioi fun x _ ↦ (ENNReal.ofReal_mul (hψ_nn x)).symm
  have hlin_lt : ∫⁻ a : ℕ → ℂ, ‖F a‖ₑ ∂whiteNoiseMeasure < ⊤ := by
    rw [show (fun a : ℕ → ℂ ↦ ‖F a‖ₑ) = fun a ↦ ENNReal.ofReal (F a) from
        funext fun a ↦ Real.eNorm_of_nonneg (tsum_nonneg fun _ ↦ hψ_nn _), hlin_eq]
    have hle : ∫⁻ x in Set.Ioi (0 : ℝ), ENNReal.ofReal (ψ x * D x) ∂volume ≤
        ENNReal.ofReal C * ∫⁻ x in Set.Ioi (0 : ℝ), ENNReal.ofReal (D x) ∂volume := by
      rw [← lintegral_const_mul _ hD_m.ennreal_ofReal]
      refine lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioi).mono fun x hx ↦ ?_)
      rw [← ENNReal.ofReal_mul hC_nn]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (hψ_le _)
        (hD_nn x (Set.mem_Ioi.mp hx).le))
    exact ENNReal.mul_lt_top hnu_lt (hle.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hD_lt))
  have hF_int : Integrable F whiteNoiseMeasure := ⟨hF_aesm, hlin_lt⟩
  refine ⟨hF_int, ?_⟩
  have hprod_eq : ENNReal.ofReal (∫ a : ℕ → ℂ, F a ∂whiteNoiseMeasure) =
      ENNReal.ofReal (nuMeasure.real Ω * ∫ x in Set.Ioi (0 : ℝ), ψ x * D x ∂volume) := by
    rw [ofReal_integral_eq_lintegral_ofReal hF_int
        (Filter.Eventually.of_forall fun _ ↦ tsum_nonneg fun _ ↦ hψ_nn _),
      hlin_eq, ← ofReal_integral_eq_lintegral_ofReal
        (integrableOn_Ioi_mul_of_le hψ_m hψ_nn hψ_le hD_m hD_nn hD_int)
        ((ae_restrict_mem measurableSet_Ioi).mono fun x hx ↦
          mul_nonneg (hψ_nn x) (hD_nn x (Set.mem_Ioi.mp hx).le)),
      Measure.real_def, ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hnu_lt.ne]
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _ ↦ tsum_nonneg fun _ ↦ hψ_nn _)
    (mul_nonneg ENNReal.toReal_nonneg (setIntegral_nonneg measurableSet_Ioi fun x hx ↦
      mul_nonneg (hψ_nn x) (hD_nn x (Set.mem_Ioi.mp hx).le)))).mp hprod_eq

private lemma integral_ordinate_of_lintegral {Ω : Set ℂ} (hΩ_comp : IsCompact Ω)
    (hΩ : 0 < nuMeasure Ω) {A : (ℕ → ℂ) → Set ℂ} {D : ℝ → ℝ}
    (hA_fin : ∀ᵐ a ∂whiteNoiseMeasure, (Ω ∩ A a).Finite)
    (hD_m : Measurable D) (hD_nn : ∀ x : ℝ, 0 ≤ x → 0 ≤ D x)
    (hD_int : IntegrableOn D (Set.Ioi (0 : ℝ)) volume)
    (h_lint : ∀ {φ : ℝ → ℝ≥0∞}, Measurable φ →
      ∫⁻ a : ℕ → ℂ, (∑' z : ↑(Ω ∩ A a), φ (Real.sqrt (weightedModSq (gef a) z)))
          ∂whiteNoiseMeasure =
        nuMeasure Ω * ∫⁻ x in Set.Ioi (0 : ℝ), φ x * ENNReal.ofReal (D x) ∂volume)
    (h_aem : ∀ {φ : ℝ → ℝ≥0∞}, Measurable φ →
      AEMeasurable (fun a : ℕ → ℂ ↦
        ∑' z : ↑(Ω ∩ A a), φ (Real.sqrt (weightedModSq (gef a) z))) whiteNoiseMeasure)
    {ψ : ℝ → ℝ} (hψ_m : Measurable ψ) (hψ_b : ∃ C : ℝ, ∀ x : ℝ, |ψ x| ≤ C) :
    (nuMeasure.real Ω)⁻¹ * ∫ a : ℕ → ℂ,
        (∑' z : ↑(Ω ∩ A a), ψ (Real.sqrt (weightedModSq (gef a) z))) ∂whiteNoiseMeasure =
      ∫ x in Set.Ioi (0 : ℝ), ψ x * D x ∂volume := by
  classical
  rcases hψ_b with ⟨C, hC⟩
  let C₀ : ℝ := max C 0
  let ψ_pos : ℝ → ℝ := fun x ↦ max (ψ x) 0
  let ψ_neg : ℝ → ℝ := fun x ↦ max (-ψ x) 0
  have hpos_m : Measurable ψ_pos := hψ_m.max measurable_const
  have hneg_m : Measurable ψ_neg := hψ_m.neg.max measurable_const
  have hpos_le : ∀ x : ℝ, ψ_pos x ≤ C₀ := fun x ↦
    max_le ((le_abs_self _).trans ((hC x).trans (le_max_left C 0))) (le_max_right C 0)
  have hneg_le : ∀ x : ℝ, ψ_neg x ≤ C₀ := fun x ↦
    max_le ((neg_le_abs _).trans ((hC x).trans (le_max_left C 0))) (le_max_right C 0)
  have hψ_split : ∀ x : ℝ, ψ x = ψ_pos x - ψ_neg x := fun x ↦ by
    dsimp only [ψ_pos, ψ_neg]; rcases le_total 0 (ψ x) with h | h <;> simp [h]
  obtain ⟨hInt_pos, hEq_pos⟩ := integral_ordinate_nonneg_part hΩ_comp hA_fin hD_m hD_nn hD_int
    h_lint h_aem hpos_m (fun _ ↦ le_max_right _ _) (le_max_right C 0) hpos_le
  obtain ⟨hInt_neg, hEq_neg⟩ := integral_ordinate_nonneg_part hΩ_comp hA_fin hD_m hD_nn hD_int
    h_lint h_aem hneg_m (fun _ ↦ le_max_right _ _) (le_max_right C 0) hneg_le
  have hae_sub : (fun a : ℕ → ℂ ↦
      ∑' z : ↑(Ω ∩ A a), ψ (Real.sqrt (weightedModSq (gef a) z))) =ᵐ[whiteNoiseMeasure]
      fun a ↦ (∑' z : ↑(Ω ∩ A a), ψ_pos (Real.sqrt (weightedModSq (gef a) z))) -
        (∑' z : ↑(Ω ∩ A a), ψ_neg (Real.sqrt (weightedModSq (gef a) z))) :=
    hA_fin.mono fun a hfin ↦ by
      have : Fintype ↑(Ω ∩ A a) := hfin.fintype
      simp_rw [tsum_fintype, hψ_split, Finset.sum_sub_distrib]
  have hnu_real_pos : 0 < nuMeasure.real Ω :=
    ENNReal.toReal_pos hΩ.ne' (nuMeasure_lt_top_of_isCompact hΩ_comp).ne
  rw [integral_congr_ae hae_sub, integral_sub hInt_pos hInt_neg, hEq_pos, hEq_neg, ← mul_sub,
    inv_mul_cancel_left₀ hnu_real_pos.ne',
    ← integral_sub (integrableOn_Ioi_mul_of_le hpos_m (fun _ ↦ le_max_right _ _) hpos_le
        hD_m hD_nn hD_int)
      (integrableOn_Ioi_mul_of_le hneg_m (fun _ ↦ le_max_right _ _) hneg_le hD_m hD_nn hD_int)]
  exact setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by rw [hψ_split x]; ring

private lemma ae_finite_localMax_of_isCompact {Ω : Set ℂ} (hΩ_comp : IsCompact Ω) :
    ∀ᵐ a ∂whiteNoiseMeasure, (Ω ∩ {z : ℂ | IsLocalMax (weightedModSq (gef a)) z}).Finite :=
  (ae_finite_chernCrit_of_isCompact hΩ_comp).mp (ae_proposition1_gef.mono fun _ hp hf ↦
    hf.subset fun z ⟨hzΩ, hmax⟩ ↦ ⟨hzΩ, ((hp z).2.2.2.1.mp hmax).1⟩)

private lemma ae_finite_sadd_of_isCompact {Ω : Set ℂ} (hΩ_comp : IsCompact Ω) :
    ∀ᵐ a ∂whiteNoiseMeasure, (Ω ∩ {z : ℂ | IsSaddlePoint (weightedModSq (gef a)) z}).Finite :=
  (ae_finite_chernCrit_of_isCompact hΩ_comp).mp (ae_proposition1_gef.mono fun _ hp hf ↦
    hf.subset fun z ⟨hzΩ, hs⟩ ↦ ⟨hzΩ, ((hp z).2.2.2.2.mp hs).1⟩)

/-- Real Bochner-integral weak ordinate density identity for local maxima of
`weightedModSq (gef a)` on any compact set `Ω` with `0 < nuMeasure Ω`. -/
theorem integral_ordinate_max {Ω : Set ℂ} (hΩ_comp : IsCompact Ω) (hΩ : 0 < nuMeasure Ω)
    {ψ : ℝ → ℝ} (hψ_m : Measurable ψ) (hψ_b : ∃ C : ℝ, ∀ x : ℝ, |ψ x| ≤ C) :
    (nuMeasure.real Ω)⁻¹ * ∫ a : ℕ → ℂ,
        (∑' z : ↑(Ω ∩ {z : ℂ | IsLocalMax (weightedModSq (gef a)) z}),
          ψ (Real.sqrt (weightedModSq (gef a) z))) ∂whiteNoiseMeasure =
      ∫ x in Set.Ioi (0 : ℝ), ψ x * ordinateDensityMax x ∂volume :=
  integral_ordinate_of_lintegral hΩ_comp hΩ (ae_finite_localMax_of_isCompact hΩ_comp)
    measurable_ordinateDensityMax (fun _ hx ↦ ordinateDensityMax_nonneg hx)
    integrableOn_Ioi_ordinateDensityMax
    (fun hφ ↦ lintegral_ordinate_max hΩ_comp.isClosed.measurableSet hφ)
    (fun hφ ↦ aemeasurable_ordinate_max hΩ_comp.isClosed.measurableSet hφ) hψ_m hψ_b

/-- Real Bochner-integral weak ordinate density identity for saddle points of
`weightedModSq (gef a)` on any compact set `Ω` with `0 < nuMeasure Ω`. -/
theorem integral_ordinate_sadd {Ω : Set ℂ} (hΩ_comp : IsCompact Ω) (hΩ : 0 < nuMeasure Ω)
    {ψ : ℝ → ℝ} (hψ_m : Measurable ψ) (hψ_b : ∃ C : ℝ, ∀ x : ℝ, |ψ x| ≤ C) :
    (nuMeasure.real Ω)⁻¹ * ∫ a : ℕ → ℂ,
        (∑' z : ↑(Ω ∩ {z : ℂ | IsSaddlePoint (weightedModSq (gef a)) z}),
          ψ (Real.sqrt (weightedModSq (gef a) z))) ∂whiteNoiseMeasure =
      ∫ x in Set.Ioi (0 : ℝ), ψ x * ordinateDensitySadd x ∂volume :=
  integral_ordinate_of_lintegral hΩ_comp hΩ (ae_finite_sadd_of_isCompact hΩ_comp)
    measurable_ordinateDensitySadd (fun _ hx ↦ ordinateDensitySadd_nonneg hx)
    integrableOn_Ioi_ordinateDensitySadd
    (fun hφ ↦ lintegral_ordinate_sadd hΩ_comp.isClosed.measurableSet hφ)
    (fun hφ ↦ aemeasurable_ordinate_sadd hΩ_comp.isClosed.measurableSet hφ) hψ_m hψ_b

/-- Real Bochner-integral weak ordinate density identity for Chern critical points
`chernRaise (gef a) z = 0` on any compact set `Ω` with `0 < nuMeasure Ω`. -/
theorem integral_ordinate_crit {Ω : Set ℂ} (hΩ_comp : IsCompact Ω) (hΩ : 0 < nuMeasure Ω)
    {ψ : ℝ → ℝ} (hψ_m : Measurable ψ) (hψ_b : ∃ C : ℝ, ∀ x : ℝ, |ψ x| ≤ C) :
    (nuMeasure.real Ω)⁻¹ * ∫ a : ℕ → ℂ,
        (∑' z : ↑(Ω ∩ {z : ℂ | chernRaise (gef a) z = 0}),
          ψ (Real.sqrt (weightedModSq (gef a) z))) ∂whiteNoiseMeasure =
      ∫ x in Set.Ioi (0 : ℝ), ψ x * ordinateDensityCrit x ∂volume :=
  integral_ordinate_of_lintegral hΩ_comp hΩ (ae_finite_chernCrit_of_isCompact hΩ_comp)
    measurable_ordinateDensityCrit (fun _ hx ↦ ordinateDensityCrit_nonneg hx)
    integrableOn_Ioi_ordinateDensityCrit
    (fun hφ ↦ lintegral_ordinate_crit hΩ_comp.isClosed.measurableSet hφ)
    (fun hφ ↦ aemeasurable_ordinate_crit hΩ_comp.isClosed.measurableSet hφ) hψ_m hψ_b

private lemma tsum_sqrt_fun_eq {Ω : Set ℂ} {ψ : ℝ → ℝ} {P : (ℂ → ℝ) → Set ℂ}
    {F₁ F₂ : ℂ → ℝ} (h : F₁ = F₂) :
    (∑' z : ↑(Ω ∩ P F₁), ψ (Real.sqrt (F₁ z.1))) =
      ∑' z : ↑(Ω ∩ P F₂), ψ (Real.sqrt (F₂ z.1)) := by subst h; rfl

private lemma tsum_real_set_eq {S T : Set ℂ} {φ : ℂ → ℝ} (h : S = T) :
    (∑' z : ↑S, φ z.1) = ∑' z : ↑T, φ z.1 := by subst h; rfl

/-- Spectrogram weak ordinate density identity for local maxima of the Gaussian white-noise
spectrogram `whiteNoiseSpectrogram (hermiteFunLp 0) a`. -/
theorem integral_spectrogram_ordinate_max {Ω : Set ℂ} (hΩ_comp : IsCompact Ω)
    (hΩ : 0 < nuMeasure Ω) {ψ : ℝ → ℝ} (hψ_m : Measurable ψ)
    (hψ_b : ∃ C : ℝ, ∀ x : ℝ, |ψ x| ≤ C) :
    (nuMeasure.real Ω)⁻¹ * ∫ a : ℕ → ℂ,
        (∑' z : ↑(Ω ∩ {z : ℂ | IsLocalMax (whiteNoiseSpectrogram (hermiteFunLp 0) a) z}),
          ψ (Real.sqrt (whiteNoiseSpectrogram (hermiteFunLp 0) a z))) ∂whiteNoiseMeasure =
      ∫ x in Set.Ioi (0 : ℝ), ψ x * ordinateDensityMax x ∂volume := by
  rw [integral_congr_ae (ae_isTemperedSeq_whiteNoiseMeasure.mono fun _ ha ↦
      tsum_sqrt_fun_eq (P := fun F ↦ {z : ℂ | IsLocalMax F z})
        (funext (whiteNoiseSpectrogram_hermiteFunZero_eq ha))),
    integral_ordinate_max hΩ_comp hΩ hψ_m hψ_b]

/-- Spectrogram weak ordinate density identity for saddle points of the Gaussian white-noise
spectrogram `whiteNoiseSpectrogram (hermiteFunLp 0) a`. -/
theorem integral_spectrogram_ordinate_sadd {Ω : Set ℂ} (hΩ_comp : IsCompact Ω)
    (hΩ : 0 < nuMeasure Ω) {ψ : ℝ → ℝ} (hψ_m : Measurable ψ)
    (hψ_b : ∃ C : ℝ, ∀ x : ℝ, |ψ x| ≤ C) :
    (nuMeasure.real Ω)⁻¹ * ∫ a : ℕ → ℂ,
        (∑' z : ↑(Ω ∩ {z : ℂ | IsSaddlePoint (whiteNoiseSpectrogram (hermiteFunLp 0) a) z}),
          ψ (Real.sqrt (whiteNoiseSpectrogram (hermiteFunLp 0) a z))) ∂whiteNoiseMeasure =
      ∫ x in Set.Ioi (0 : ℝ), ψ x * ordinateDensitySadd x ∂volume := by
  rw [integral_congr_ae (ae_isTemperedSeq_whiteNoiseMeasure.mono fun _ ha ↦
      tsum_sqrt_fun_eq (P := fun F ↦ {z : ℂ | IsSaddlePoint F z})
        (funext (whiteNoiseSpectrogram_hermiteFunZero_eq ha))),
    integral_ordinate_sadd hΩ_comp hΩ hψ_m hψ_b]

/-- Spectrogram weak ordinate density identity for non-minimal critical points of the Gaussian
white-noise spectrogram `whiteNoiseSpectrogram (hermiteFunLp 0) a`. -/
theorem integral_spectrogram_ordinate_crit {Ω : Set ℂ} (hΩ_comp : IsCompact Ω)
    (hΩ : 0 < nuMeasure Ω) {ψ : ℝ → ℝ} (hψ_m : Measurable ψ)
    (hψ_b : ∃ C : ℝ, ∀ x : ℝ, |ψ x| ≤ C) :
    (nuMeasure.real Ω)⁻¹ * ∫ a : ℕ → ℂ,
        (∑' z : ↑(Ω ∩ {z : ℂ |
            fderiv ℝ (whiteNoiseSpectrogram (hermiteFunLp 0) a) z = 0 ∧
              ¬ IsLocalMin (whiteNoiseSpectrogram (hermiteFunLp 0) a) z}),
          ψ (Real.sqrt (whiteNoiseSpectrogram (hermiteFunLp 0) a z))) ∂whiteNoiseMeasure =
      ∫ x in Set.Ioi (0 : ℝ), ψ x * ordinateDensityCrit x ∂volume := by
  have hae : (fun a : ℕ → ℂ ↦
      ∑' z : ↑(Ω ∩ {z : ℂ |
          fderiv ℝ (whiteNoiseSpectrogram (hermiteFunLp 0) a) z = 0 ∧
            ¬ IsLocalMin (whiteNoiseSpectrogram (hermiteFunLp 0) a) z}),
        ψ (Real.sqrt (whiteNoiseSpectrogram (hermiteFunLp 0) a z))) =ᵐ[whiteNoiseMeasure]
      fun a ↦ ∑' z : ↑(Ω ∩ {z : ℂ | chernRaise (gef a) z = 0}),
        ψ (Real.sqrt (weightedModSq (gef a) z)) := by
    filter_upwards [ae_isTemperedSeq_whiteNoiseMeasure, ae_proposition1_gef] with a ha hprop
    have h1 := tsum_sqrt_fun_eq (Ω := Ω) (ψ := ψ)
      (P := fun F ↦ {z : ℂ | fderiv ℝ F z = 0 ∧ ¬ IsLocalMin F z})
      (funext (whiteNoiseSpectrogram_hermiteFunZero_eq ha))
    have hset : Ω ∩ {z : ℂ | fderiv ℝ (weightedModSq (gef a)) z = 0 ∧
        ¬ IsLocalMin (weightedModSq (gef a)) z} =
        Ω ∩ {z : ℂ | chernRaise (gef a) z = 0} := by
      ext z; simp only [mem_inter_iff, mem_ofPred_eq, (hprop z).2.2.1]
    exact h1.trans (tsum_real_set_eq (φ := fun z ↦ ψ (Real.sqrt (weightedModSq (gef a) z))) hset)
  rw [integral_congr_ae hae, integral_ordinate_crit hΩ_comp hΩ hψ_m hψ_b]

/-- Theorem 2 (Abreu, `arXiv:2210.06721v1`) for `weightedModSq (gef a)`: weak ordinate-value
densities `D^{\max}`, `D^{sadd}`, and `D^{crit} = D^{sadd} + D^{\max}` for local maxima, saddle
points, and Chern critical points, together with their exact total masses `1/3`, `4/3`, and `5/3`.
-/
theorem theorem2_ordinate_densities :
    (∀ {Ω : Set ℂ}, IsCompact Ω → 0 < nuMeasure Ω → ∀ {ψ : ℝ → ℝ}, Measurable ψ →
      (∃ C : ℝ, ∀ x : ℝ, |ψ x| ≤ C) →
      (nuMeasure.real Ω)⁻¹ * ∫ a : ℕ → ℂ,
          (∑' z : ↑(Ω ∩ {z : ℂ | IsLocalMax (weightedModSq (gef a)) z}),
            ψ (Real.sqrt (weightedModSq (gef a) z))) ∂whiteNoiseMeasure =
        ∫ x in Set.Ioi (0 : ℝ), ψ x * ordinateDensityMax x ∂volume) ∧
    (∀ {Ω : Set ℂ}, IsCompact Ω → 0 < nuMeasure Ω → ∀ {ψ : ℝ → ℝ}, Measurable ψ →
      (∃ C : ℝ, ∀ x : ℝ, |ψ x| ≤ C) →
      (nuMeasure.real Ω)⁻¹ * ∫ a : ℕ → ℂ,
          (∑' z : ↑(Ω ∩ {z : ℂ | IsSaddlePoint (weightedModSq (gef a)) z}),
            ψ (Real.sqrt (weightedModSq (gef a) z))) ∂whiteNoiseMeasure =
        ∫ x in Set.Ioi (0 : ℝ), ψ x * ordinateDensitySadd x ∂volume) ∧
    (∀ {Ω : Set ℂ}, IsCompact Ω → 0 < nuMeasure Ω → ∀ {ψ : ℝ → ℝ}, Measurable ψ →
      (∃ C : ℝ, ∀ x : ℝ, |ψ x| ≤ C) →
      (nuMeasure.real Ω)⁻¹ * ∫ a : ℕ → ℂ,
          (∑' z : ↑(Ω ∩ {z : ℂ | chernRaise (gef a) z = 0}),
            ψ (Real.sqrt (weightedModSq (gef a) z))) ∂whiteNoiseMeasure =
        ∫ x in Set.Ioi (0 : ℝ), ψ x * ordinateDensityCrit x ∂volume) ∧
    (∀ x : ℝ, ordinateDensityCrit x = ordinateDensitySadd x + ordinateDensityMax x) ∧
    (∫ x in Set.Ioi (0 : ℝ), ordinateDensityMax x ∂volume = 1 / 3 ∧
      ∫ x in Set.Ioi (0 : ℝ), ordinateDensitySadd x ∂volume = 4 / 3 ∧
      ∫ x in Set.Ioi (0 : ℝ), ordinateDensityCrit x ∂volume = 5 / 3) :=
  ⟨fun {_} hΩc hΩ {_} hψm hψb ↦ integral_ordinate_max hΩc hΩ hψm hψb,
    fun {_} hΩc hΩ {_} hψm hψb ↦ integral_ordinate_sadd hΩc hΩ hψm hψb,
    fun {_} hΩc hΩ {_} hψm hψb ↦ integral_ordinate_crit hΩc hΩ hψm hψb,
    ordinateDensityCrit_eq_sadd_add_max,
    ⟨integral_Ioi_ordinateDensityMax, integral_Ioi_ordinateDensitySadd,
      integral_Ioi_ordinateDensityCrit⟩⟩

/-- Theorem 2 (Abreu, `arXiv:2210.06721v1`) for the Gaussian white-noise spectrogram
`(whiteNoiseSpectrogram (hermiteFunLp 0) a)^{1/2}`: weak ordinate-value densities `D^{\max}`,
`D^{sadd}`, and `D^{crit} = D^{sadd} + D^{\max}`, together with their total masses. -/
theorem theorem2_spectrogram_ordinate_densities :
    (∀ {Ω : Set ℂ}, IsCompact Ω → 0 < nuMeasure Ω → ∀ {ψ : ℝ → ℝ}, Measurable ψ →
      (∃ C : ℝ, ∀ x : ℝ, |ψ x| ≤ C) →
      (nuMeasure.real Ω)⁻¹ * ∫ a : ℕ → ℂ,
          (∑' z : ↑(Ω ∩ {z : ℂ | IsLocalMax (whiteNoiseSpectrogram (hermiteFunLp 0) a) z}),
            ψ (Real.sqrt (whiteNoiseSpectrogram (hermiteFunLp 0) a z))) ∂whiteNoiseMeasure =
        ∫ x in Set.Ioi (0 : ℝ), ψ x * ordinateDensityMax x ∂volume) ∧
    (∀ {Ω : Set ℂ}, IsCompact Ω → 0 < nuMeasure Ω → ∀ {ψ : ℝ → ℝ}, Measurable ψ →
      (∃ C : ℝ, ∀ x : ℝ, |ψ x| ≤ C) →
      (nuMeasure.real Ω)⁻¹ * ∫ a : ℕ → ℂ,
          (∑' z : ↑(Ω ∩ {z : ℂ | IsSaddlePoint (whiteNoiseSpectrogram (hermiteFunLp 0) a) z}),
            ψ (Real.sqrt (whiteNoiseSpectrogram (hermiteFunLp 0) a z))) ∂whiteNoiseMeasure =
        ∫ x in Set.Ioi (0 : ℝ), ψ x * ordinateDensitySadd x ∂volume) ∧
    (∀ {Ω : Set ℂ}, IsCompact Ω → 0 < nuMeasure Ω → ∀ {ψ : ℝ → ℝ}, Measurable ψ →
      (∃ C : ℝ, ∀ x : ℝ, |ψ x| ≤ C) →
      (nuMeasure.real Ω)⁻¹ * ∫ a : ℕ → ℂ,
          (∑' z : ↑(Ω ∩ {z : ℂ |
              fderiv ℝ (whiteNoiseSpectrogram (hermiteFunLp 0) a) z = 0 ∧
                ¬ IsLocalMin (whiteNoiseSpectrogram (hermiteFunLp 0) a) z}),
            ψ (Real.sqrt (whiteNoiseSpectrogram (hermiteFunLp 0) a z))) ∂whiteNoiseMeasure =
        ∫ x in Set.Ioi (0 : ℝ), ψ x * ordinateDensityCrit x ∂volume) ∧
    (∀ x : ℝ, ordinateDensityCrit x = ordinateDensitySadd x + ordinateDensityMax x) ∧
    (∫ x in Set.Ioi (0 : ℝ), ordinateDensityMax x ∂volume = 1 / 3 ∧
      ∫ x in Set.Ioi (0 : ℝ), ordinateDensitySadd x ∂volume = 4 / 3 ∧
      ∫ x in Set.Ioi (0 : ℝ), ordinateDensityCrit x ∂volume = 5 / 3) :=
  ⟨fun {_} hΩc hΩ {_} hψm hψb ↦ integral_spectrogram_ordinate_max hΩc hΩ hψm hψb,
    fun {_} hΩc hΩ {_} hψm hψb ↦ integral_spectrogram_ordinate_sadd hΩc hΩ hψm hψb,
    fun {_} hΩc hΩ {_} hψm hψb ↦ integral_spectrogram_ordinate_crit hΩc hΩ hψm hψb,
    ordinateDensityCrit_eq_sadd_add_max,
    ⟨integral_Ioi_ordinateDensityMax, integral_Ioi_ordinateDensitySadd,
      integral_Ioi_ordinateDensityCrit⟩⟩

end Papers.arxiv_2210_06721
