module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laurent Duchemin, Jens Eggers, "MARS : a
   Method for the Adaptive Removal of Stiffness in PDEs", arXiv:2207.10646,
   https://arxiv.org/abs/2207.10646, DOI: https://doi.org/10.1016/j.jcp.2022.111624. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Quadrature.AlternatePointCotangent
public import Papers.arxiv_2207_10646.AdaptiveNoise
public import Papers.arxiv_2207_10646.EinScheme
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Hele--Shaw Interface Dynamics and Adaptive EIN Stabilization

Formalization of Section 5 of Duchemin and Eggers, *MARS: a Method for the
Adaptive Removal of Stiffness in PDEs* (`arXiv:2207.10646`), proved under standard Lean axioms:
interface curve geometry, curvature linearization, Birkhoff--Rott principal-value integral and
alternate-point quadrature, exact discrete capillary dispersion derivation on a flat interface,
coupled two-component Fourier EIN time-stepping with spectral noise filtering, and
discrete/continuum capillary dispersion and unconditional Richardson stability analysis.

## Main declarations

- `hsArcLengthSpeed`, `hsUnitTangent`, `hsUnitNormal`, `hsUnitTangent_norm_sq`,
  `hsUnitNormal_norm_sq`, `hsUnitTangent_dot_normal`, `hs_velocity_normal_tangent_decomp`:
  arc-length speed `s_α`, unit tangent and normal frame `(s, n)`, orthonormality, and normal-tangent
  velocity decomposition.
- `hsCurvature`, `hsVortexStrength`, `hsCurvature_flat_pert_deriv`, `hsVortexStrength_flat`:
  interface mean curvature `κ`, vortex-sheet strength `γ = S κ_α - R y_α`, and linearization of `κ`
  around a flat interface.
- `birkhoffRottKernel_periodic`, `birkhoffRottPvApprox`, `birkhoffRottAltQuadPeriod`,
  `birkhoffRottAltQuad`, `birkhoffRottAltQuad_prefactor`: periodicity of the Birkhoff--Rott
  `Complex.cot` kernel, symmetric principal-value velocity integral approximation, and spectrally
  accurate alternate-point quadrature.
- `hsEinStepFourier`, `hsEinStepFourier_zero_lam`, `hsEinStepFourier_iff_implicit`,
  `hsNoiseMeasure`, `hsNoiseMeasure_le_iff`, `hsNoiseMeasure_dft_smooth1DTwo`: coupled
  two-component Fourier EIN update and componentwise maximum Richardson noise measure `ε(k)`.
- `hsDimlessDispersion`, `hsEigenvalue`, `hsEigenvalueAsymptote`, `hsExplicitCutoff`,
  `hsCriticalDamping`, `hsBirkhoffRott_flat_cos_mode`, `hsBirkhoffRott_flat_cos_mode_vel_im`,
  `hsBirkhoffRott_flat_sin_mode`, `hsBirkhoffRott_flat_sin_mode_vel_im`,
  `hsBirkhoffRott_unit_period_flat_cos_mode`, `hsDimlessDispersion_nonneg`,
  `hsDimlessDispersion_le_cube`, `hsEigenvalue_nonneg`, `hsEigenvalue_le_asymptote`,
  `tendsto_hsEigenvalue_div_asymptote`, `hsEigenvalueAsymptote_cutoff_eq`,
  `hsEigenvalue_lt_explicit_cutoff`, `hs_explicit_stable_below_cutoff`, `hsCriticalDamping_eq`,
  `hsCriticalDamping_ge_two_thirds`, `hs_unconditional_richardson_stable`: discrete capillary
  dispersion relation `e(k)` derived from the alternate-point Birkhoff--Rott operator, continuum
  small-wavenumber asymptote, explicit stability boundary `k_e`, critical damping spectrum `λ_c(k)`,
  and unconditional second-order Richardson EIN stability.

## Source correspondence

- Equations `advection`, `gamma`, `kappa` (`Stiff.tex`, lines 920–953): `hsArcLengthSpeed`,
  `hsUnitTangent`, `hsUnitNormal`, `hsUnitTangent_norm_sq`, `hsUnitNormal_norm_sq`,
  `hsUnitTangent_dot_normal`, `hs_velocity_normal_tangent_decomp`, `hsCurvature`,
  `hsVortexStrength`, `hsCurvature_flat_pert_deriv`.
- Equations `BR` and `comp_vel` (`Stiff.tex`, lines 935–963): `birkhoffRottKernel_periodic`,
  `birkhoffRottPvApprox`, `birkhoffRottAltQuadPeriod`, `birkhoffRottAltQuad`,
  `birkhoffRottAltQuad_prefactor`.
- Equations `xy_equ` and `errorHS` (`Stiff.tex`, lines 977–985, 1047–1051): `hsEinStepFourier`,
  `hsEinStepFourier_iff_implicit`, `hsNoiseMeasure`, `hsNoiseMeasure_le_iff`,
  `hsNoiseMeasure_dft_smooth1DTwo`.
- Equations `growth_HS`, `a_power`, `k_expl`, `theor_stab` (`Stiff.tex`, lines 995–1036):
  `hsDimlessDispersion`, `hsEigenvalue`, `hsEigenvalueAsymptote`, `hsExplicitCutoff`,
  `hsCriticalDamping`, `hsBirkhoffRott_flat_cos_mode`, `hsBirkhoffRott_flat_cos_mode_vel_im`,
  `hsBirkhoffRott_flat_sin_mode`, `hsBirkhoffRott_flat_sin_mode_vel_im`,
  `hsBirkhoffRott_unit_period_flat_cos_mode`, `hsDimlessDispersion_nonneg`,
  `hsDimlessDispersion_le_cube`, `hsEigenvalue_nonneg`, `hsEigenvalue_le_asymptote`,
  `tendsto_hsEigenvalue_div_asymptote`, `hsEigenvalueAsymptote_cutoff_eq`,
  `hsEigenvalue_lt_explicit_cutoff`, `hsCriticalDamping_eq`, `hsCriticalDamping_ge_two_thirds`,
  `hs_unconditional_richardson_stable`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2207_10646

section InterfaceGeometry

/-- Arc-length parameterization speed `s_α = (x_α^2 + y_α^2)^(1/2)` along a planar interface
`(x(α), y(α))`. -/
noncomputable def hsArcLengthSpeed (x y : ℝ → ℝ) (alpha : ℝ) : ℝ :=
  Real.sqrt (deriv x alpha ^ 2 + deriv y alpha ^ 2)

@[simp]
theorem hsArcLengthSpeed_apply (x y : ℝ → ℝ) (alpha : ℝ) :
    hsArcLengthSpeed x y alpha = Real.sqrt (deriv x alpha ^ 2 + deriv y alpha ^ 2) := by
  unfold hsArcLengthSpeed
  rfl

/-- Arc-length speed is always non-negative. -/
theorem hsArcLengthSpeed_nonneg (x y : ℝ → ℝ) (alpha : ℝ) :
    0 ≤ hsArcLengthSpeed x y alpha :=
  Real.sqrt_nonneg _

/-- Square of the arc-length speed equals `x_α^2 + y_α^2`. -/
theorem hsArcLengthSpeed_sq (x y : ℝ → ℝ) (alpha : ℝ) :
    hsArcLengthSpeed x y alpha ^ 2 = deriv x alpha ^ 2 + deriv y alpha ^ 2 :=
  Real.sq_sqrt (by positivity)

/-- Unit tangent vector `s = (x_α / s_α, y_α / s_α)` along the interface. -/
noncomputable def hsUnitTangent (x y : ℝ → ℝ) (alpha : ℝ) : ℝ × ℝ :=
  (deriv x alpha / hsArcLengthSpeed x y alpha, deriv y alpha / hsArcLengthSpeed x y alpha)

@[simp]
theorem hsUnitTangent_apply (x y : ℝ → ℝ) (alpha : ℝ) :
    hsUnitTangent x y alpha =
      (deriv x alpha / hsArcLengthSpeed x y alpha, deriv y alpha / hsArcLengthSpeed x y alpha) := by
  unfold hsUnitTangent
  rfl

/-- Unit normal vector `n = (-y_α / s_α, x_α / s_α)` to the interface. -/
noncomputable def hsUnitNormal (x y : ℝ → ℝ) (alpha : ℝ) : ℝ × ℝ :=
  (-deriv y alpha / hsArcLengthSpeed x y alpha, deriv x alpha / hsArcLengthSpeed x y alpha)

@[simp]
theorem hsUnitNormal_apply (x y : ℝ → ℝ) (alpha : ℝ) :
    hsUnitNormal x y alpha =
      (-deriv y alpha / hsArcLengthSpeed x y alpha,
        deriv x alpha / hsArcLengthSpeed x y alpha) := by
  unfold hsUnitNormal
  rfl

/-- At regular interface points (`0 < s_α`), the unit tangent vector has Euclidean norm squared `1`.
-/
theorem hsUnitTangent_norm_sq {x y : ℝ → ℝ} {alpha : ℝ} (hs : 0 < hsArcLengthSpeed x y alpha) :
    (hsUnitTangent x y alpha).1 ^ 2 + (hsUnitTangent x y alpha).2 ^ 2 = 1 := by
  have hs0 : hsArcLengthSpeed x y alpha ≠ 0 := hs.ne'
  have hsq : hsArcLengthSpeed x y alpha ^ 2 = deriv x alpha ^ 2 + deriv y alpha ^ 2 :=
    hsArcLengthSpeed_sq x y alpha
  simp only [hsUnitTangent_apply]
  calc
    (deriv x alpha / hsArcLengthSpeed x y alpha) ^ 2 +
        (deriv y alpha / hsArcLengthSpeed x y alpha) ^ 2
        = (deriv x alpha ^ 2 + deriv y alpha ^ 2) / hsArcLengthSpeed x y alpha ^ 2 := by
          field_simp [hs0]
    _ = hsArcLengthSpeed x y alpha ^ 2 / hsArcLengthSpeed x y alpha ^ 2 := by rw [← hsq]
    _ = 1 := div_self (pow_ne_zero 2 hs0)

/-- At regular interface points (`0 < s_α`), the unit normal vector has Euclidean norm squared `1`.
-/
theorem hsUnitNormal_norm_sq {x y : ℝ → ℝ} {alpha : ℝ} (hs : 0 < hsArcLengthSpeed x y alpha) :
    (hsUnitNormal x y alpha).1 ^ 2 + (hsUnitNormal x y alpha).2 ^ 2 = 1 := by
  have hs0 : hsArcLengthSpeed x y alpha ≠ 0 := hs.ne'
  have hsq : hsArcLengthSpeed x y alpha ^ 2 = deriv x alpha ^ 2 + deriv y alpha ^ 2 :=
    hsArcLengthSpeed_sq x y alpha
  simp only [hsUnitNormal_apply]
  calc
    (-deriv y alpha / hsArcLengthSpeed x y alpha) ^ 2 +
        (deriv x alpha / hsArcLengthSpeed x y alpha) ^ 2
        = (deriv x alpha ^ 2 + deriv y alpha ^ 2) / hsArcLengthSpeed x y alpha ^ 2 := by
          field_simp [hs0]
          ring
    _ = hsArcLengthSpeed x y alpha ^ 2 / hsArcLengthSpeed x y alpha ^ 2 := by rw [← hsq]
    _ = 1 := div_self (pow_ne_zero 2 hs0)

/-- The unit tangent and unit normal vectors are orthogonal. -/
theorem hsUnitTangent_dot_normal (x y : ℝ → ℝ) (alpha : ℝ) :
    (hsUnitTangent x y alpha).1 * (hsUnitNormal x y alpha).1 +
      (hsUnitTangent x y alpha).2 * (hsUnitNormal x y alpha).2 = 0 := by
  simp only [hsUnitTangent_apply, hsUnitNormal_apply]
  ring

/-- Decomposition of a Cartesian interface velocity `(u, v)` into normal velocity
`U = (u, v) · n` and tangential velocity `T = (u, v) · s` reconstructs `(u, v) = U n + T s` at
regular points `0 < s_α`. -/
theorem hs_velocity_normal_tangent_decomp {x y : ℝ → ℝ} {alpha : ℝ}
    (hs : 0 < hsArcLengthSpeed x y alpha) (vel : ℝ × ℝ) :
    let t := hsUnitTangent x y alpha
    let n := hsUnitNormal x y alpha
    let U := vel.1 * n.1 + vel.2 * n.2
    let T := vel.1 * t.1 + vel.2 * t.2
    U * n.1 + T * t.1 = vel.1 ∧ U * n.2 + T * t.2 = vel.2 := by
  intro t n U T
  have hs0 : hsArcLengthSpeed x y alpha ≠ 0 := hs.ne'
  have hsq : hsArcLengthSpeed x y alpha ^ 2 = deriv x alpha ^ 2 + deriv y alpha ^ 2 :=
    hsArcLengthSpeed_sq x y alpha
  have hn1t1 : n.1 ^ 2 + t.1 ^ 2 = 1 := by
    dsimp [n, t]
    simp only [hsUnitNormal_apply, hsUnitTangent_apply]
    calc
      (-deriv y alpha / hsArcLengthSpeed x y alpha) ^ 2 +
          (deriv x alpha / hsArcLengthSpeed x y alpha) ^ 2
          = (deriv x alpha ^ 2 + deriv y alpha ^ 2) / hsArcLengthSpeed x y alpha ^ 2 := by
            field_simp [hs0]
            ring
      _ = hsArcLengthSpeed x y alpha ^ 2 / hsArcLengthSpeed x y alpha ^ 2 := by rw [← hsq]
      _ = 1 := div_self (pow_ne_zero 2 hs0)
  have hn2t2 : n.2 ^ 2 + t.2 ^ 2 = 1 := by
    dsimp [n, t]
    simp only [hsUnitNormal_apply, hsUnitTangent_apply]
    calc
      (deriv x alpha / hsArcLengthSpeed x y alpha) ^ 2 +
          (deriv y alpha / hsArcLengthSpeed x y alpha) ^ 2
          = (deriv x alpha ^ 2 + deriv y alpha ^ 2) / hsArcLengthSpeed x y alpha ^ 2 := by
            field_simp [hs0]
      _ = hsArcLengthSpeed x y alpha ^ 2 / hsArcLengthSpeed x y alpha ^ 2 := by rw [← hsq]
      _ = 1 := div_self (pow_ne_zero 2 hs0)
  have hcross : n.1 * n.2 + t.1 * t.2 = 0 := by
    dsimp [n, t]
    simp only [hsUnitNormal_apply, hsUnitTangent_apply]
    ring
  constructor
  · calc
      U * n.1 + T * t.1 = vel.1 * (n.1 ^ 2 + t.1 ^ 2) + vel.2 * (n.1 * n.2 + t.1 * t.2) := by
        dsimp [U, T]
        ring
      _ = vel.1 * 1 + vel.2 * 0 := by rw [hn1t1, hcross]
      _ = vel.1 := by ring
  · calc
      U * n.2 + T * t.2 = vel.1 * (n.1 * n.2 + t.1 * t.2) + vel.2 * (n.2 ^ 2 + t.2 ^ 2) := by
        dsimp [U, T]
        ring
      _ = vel.1 * 0 + vel.2 * 1 := by rw [hcross, hn2t2]
      _ = vel.2 := by ring

/-- Signed mean curvature `κ(α) = (x_α y_{αα} - y_α x_{αα}) / s_α^3` of the interface. -/
noncomputable def hsCurvature (x y : ℝ → ℝ) (alpha : ℝ) : ℝ :=
  (deriv x alpha * deriv (deriv y) alpha - deriv y alpha * deriv (deriv x) alpha) /
    hsArcLengthSpeed x y alpha ^ 3

@[simp]
theorem hsCurvature_apply (x y : ℝ → ℝ) (alpha : ℝ) :
    hsCurvature x y alpha =
      (deriv x alpha * deriv (deriv y) alpha - deriv y alpha * deriv (deriv x) alpha) /
        hsArcLengthSpeed x y alpha ^ 3 := by
  unfold hsCurvature
  rfl

/-- Vortex-sheet strength `γ(α) = S κ_α(α) - R y_α(α)` for equal-viscosity Hele--Shaw flow with
non-dimensional surface tension `S` and gravity parameter `R`. -/
noncomputable def hsVortexStrength (S R : ℝ) (x y : ℝ → ℝ) (alpha : ℝ) : ℝ :=
  S * deriv (hsCurvature x y) alpha - R * deriv y alpha

@[simp]
theorem hsVortexStrength_apply (S R : ℝ) (x y : ℝ → ℝ) (alpha : ℝ) :
    hsVortexStrength S R x y alpha = S * deriv (hsCurvature x y) alpha - R * deriv y alpha := by
  unfold hsVortexStrength
  rfl

/-- A flat horizontal interface `x(α) = (L / (2π)) α`, `y(α) = 0` has identically zero vortex-sheet
strength. -/
theorem hsVortexStrength_flat (S R L alpha : ℝ) :
    hsVortexStrength S R (fun a ↦ (L / (2 * Real.pi)) * a) (fun _ ↦ 0) alpha = 0 := by
  have hcurv : hsCurvature (fun a ↦ (L / (2 * Real.pi)) * a) (fun _ ↦ 0) = fun _ ↦ 0 := by
    ext a
    simp [hsCurvature_apply]
  simp [hsVortexStrength_apply, hcurv]

private lemma deriv_linear_param (c a : ℝ) :
    deriv (fun t : ℝ ↦ c * t) a = c := by
  have hd : HasDerivAt (fun t : ℝ ↦ c * t) c a := by
    simpa using (hasDerivAt_id a).const_mul c
  exact hd.deriv

/-- Linearization of interface curvature around a flat horizontal interface `x(α) = (L / (2π)) α`
under a vertical perturbation `y(α) = ε η(α)` yields `(2π / L)^2 η_{αα}(α)` at `ε = 0`. -/
theorem hsCurvature_flat_pert_deriv {L alpha : ℝ} (hL : 0 < L) {eta : ℝ → ℝ}
    (heta : ContDiff ℝ 2 eta) :
    deriv (fun eps ↦ hsCurvature (fun a ↦ (L / (2 * Real.pi)) * a) (fun a ↦ eps * eta a) alpha) 0 =
      (2 * Real.pi / L) ^ 2 * deriv (deriv eta) alpha := by
  set c : ℝ := L / (2 * Real.pi)
  have hc : 0 < c := div_pos hL (mul_pos two_pos Real.pi_pos)
  have hc0 : c ≠ 0 := hc.ne'
  have heta1 : ContDiff ℝ 1 eta := heta.of_le (by norm_num)
  have heta_diff : Differentiable ℝ eta := heta1.differentiable one_ne_zero
  have hdeta1 : ContDiff ℝ 1 (deriv eta) := (contDiff_succ_iff_deriv.mp heta).2.2
  have hdeta_diff : Differentiable ℝ (deriv eta) := hdeta1.differentiable one_ne_zero
  have hx1 : ∀ a, deriv (fun t : ℝ ↦ c * t) a = c := deriv_linear_param c
  have hx2 : deriv (deriv (fun t : ℝ ↦ c * t)) alpha = 0 := by
    have hfun : deriv (fun t : ℝ ↦ c * t) = fun _ ↦ c := funext hx1
    rw [hfun]
    exact deriv_const alpha c
  have hy1 : ∀ eps a, deriv (fun t : ℝ ↦ eps * eta t) a = eps * deriv eta a := fun eps a ↦
    deriv_const_mul eps (heta_diff a)
  have hy2 : ∀ eps, deriv (deriv (fun t : ℝ ↦ eps * eta t)) alpha =
      eps * deriv (deriv eta) alpha := by
    intro eps
    have hfun : deriv (fun t : ℝ ↦ eps * eta t) = fun a ↦ eps * deriv eta a := funext (hy1 eps)
    rw [hfun]
    exact deriv_const_mul eps (hdeta_diff alpha)
  let denom : ℝ → ℝ := fun eps ↦ Real.sqrt (c ^ 2 + (eps * deriv eta alpha) ^ 2) ^ 3
  let g : ℝ → ℝ := fun eps ↦ (c * deriv (deriv eta) alpha) / denom eps
  have hcurv_eq :
      (fun eps ↦ hsCurvature (fun a ↦ c * a) (fun a ↦ eps * eta a) alpha) =
        fun eps ↦ eps * g eps := by
    ext eps
    simp only [hsCurvature_apply, hsArcLengthSpeed_apply, hx1, hx2, hy1, hy2, g, denom]
    ring
  have hpos_rad : ∀ eps : ℝ, 0 < c ^ 2 + (eps * deriv eta alpha) ^ 2 := fun eps ↦ by positivity
  have hrad_diff : DifferentiableAt ℝ (fun eps : ℝ ↦ c ^ 2 + (eps * deriv eta alpha) ^ 2) 0 := by
    fun_prop
  have hsqrt_diff :
      DifferentiableAt ℝ (fun eps : ℝ ↦ Real.sqrt (c ^ 2 + (eps * deriv eta alpha) ^ 2)) 0 :=
    DifferentiableAt.sqrt hrad_diff (hpos_rad 0).ne'
  have hdenom_diff : DifferentiableAt ℝ denom 0 := hsqrt_diff.pow 3
  have hdenom0 : denom 0 ≠ 0 := by
    dsimp [denom]
    positivity
  have hg_diff : DifferentiableAt ℝ g 0 :=
    (differentiableAt_const (c * deriv (deriv eta) alpha)).div hdenom_diff hdenom0
  have hmul_deriv : HasDerivAt (fun eps : ℝ ↦ eps * g eps) (1 * g 0 + 0 * deriv g 0) 0 :=
    (hasDerivAt_id (0 : ℝ)).mul hg_diff.hasDerivAt
  rw [hcurv_eq, hmul_deriv.deriv]
  have hdenom_val : denom 0 = c ^ 3 := by
    dsimp [denom]
    simp [Real.sqrt_sq hc.le]
  have hg0 : g 0 = (2 * Real.pi / L) ^ 2 * deriv (deriv eta) alpha := by
    dsimp [g]
    rw [hdenom_val]
    dsimp [c]
    field_simp [hc0, hL.ne', Real.pi_ne_zero]
  linarith

end InterfaceGeometry

section BirkhoffRott

private lemma complex_cot_sub_pi (z : ℂ) : Complex.cot (z - Real.pi) = Complex.cot z := by
  simp only [Complex.cot, Complex.cos_sub_pi, Complex.sin_sub_pi, neg_div_neg_eq]

/-- Periodicity of the Birkhoff--Rott kernel `cot(π (z(α) - z(α')))` under the spatial periodicity
condition `z(α' + 2π) = z(α') + 1`. -/
theorem birkhoffRottKernel_periodic {z : ℝ → ℂ} {alpha alpha' : ℝ}
    (hz : z (alpha' + 2 * Real.pi) = z alpha' + 1) :
    Complex.cot ((Real.pi : ℂ) * (z alpha - z (alpha' + 2 * Real.pi))) =
      Complex.cot ((Real.pi : ℂ) * (z alpha - z alpha')) := by
  have harg : (Real.pi : ℂ) * (z alpha - z (alpha' + 2 * Real.pi)) =
      (Real.pi : ℂ) * (z alpha - z alpha') - Real.pi := by
    rw [hz]
    ring
  rw [harg, complex_cot_sub_pi]

/-- Symmetric `ε`-excised principal-value integral approximation to the complex Birkhoff--Rott
velocity `(1 / (2i)) PV ∫_0^{2π} γ(α') cot(π (z(α) - z(α'))) dα'`. -/
noncomputable def birkhoffRottPvApprox (gamma : ℝ → ℝ) (z : ℝ → ℂ) (alpha eps : ℝ) : ℂ :=
  (1 / (2 * Complex.I)) *
    ((∫ a in (0 : ℝ)..(alpha - eps),
        (gamma a : ℂ) * Complex.cot ((Real.pi : ℂ) * (z alpha - z a))) +
      (∫ a in (alpha + eps)..(2 * Real.pi),
        (gamma a : ℂ) * Complex.cot ((Real.pi : ℂ) * (z alpha - z a))))

@[simp]
theorem birkhoffRottPvApprox_apply (gamma : ℝ → ℝ) (z : ℝ → ℂ) (alpha eps : ℝ) :
    birkhoffRottPvApprox gamma z alpha eps =
      (1 / (2 * Complex.I)) *
        ((∫ a in (0 : ℝ)..(alpha - eps),
            (gamma a : ℂ) * Complex.cot ((Real.pi : ℂ) * (z alpha - z a))) +
          (∫ a in (alpha + eps)..(2 * Real.pi),
            (gamma a : ℂ) * Complex.cot ((Real.pi : ℂ) * (z alpha - z a)))) := by
  unfold birkhoffRottPvApprox
  rfl

/-- Periodic alternate-point quadrature discretization of the Birkhoff--Rott principal-value
integral on `ZMod N` with spatial period `L`. -/
public noncomputable abbrev birkhoffRottAltQuadPeriod {N : ℕ} [NeZero N] (L : ℝ)
    (gamma : ZMod N → ℝ) (z : ZMod N → ℂ) (j : ZMod N) : ℂ :=
  Quadrature.birkhoffRottAltQuadPeriod N L gamma z j

/-- Spectrally accurate alternate-point quadrature discretization of the Birkhoff--Rott
principal-value integral at node `j` on an `N`-point periodic grid `ZMod N`. -/
public noncomputable abbrev birkhoffRottAltQuad {N : ℕ} [NeZero N] (gamma : ZMod N → ℝ)
    (z : ZMod N → ℂ) (j : ZMod N) : ℂ :=
  Quadrature.birkhoffRottAltQuad N gamma z j

theorem birkhoffRottAltQuad_apply {N : ℕ} [NeZero N] (gamma : ZMod N → ℝ) (z : ZMod N → ℂ)
    (j : ZMod N) :
    birkhoffRottAltQuad gamma z j =
      -(2 * (Real.pi : ℂ) * Complex.I / (N : ℂ)) *
        ∑ l : ZMod N with Odd (j.val + l.val),
          (gamma l : ℂ) * Complex.cot ((Real.pi : ℂ) * (z j - z l)) := by
  simp [birkhoffRottAltQuad, Quadrature.birkhoffRottAltQuad_apply,
    Quadrature.birkhoffRottAltQuadPeriod_apply]

/-- The alternate-point quadrature prefactor `-2π i / N` equals the Birkhoff--Rott prefactor
`1 / (2i)` multiplied by the doubled grid spacing `2 * (2π / N)`. -/
theorem birkhoffRottAltQuad_prefactor {N : ℕ} (hN : (N : ℂ) ≠ 0) :
    -(2 * (Real.pi : ℂ) * Complex.I / (N : ℂ)) =
      (1 / (2 * Complex.I)) * (2 * (2 * (Real.pi : ℂ) / (N : ℂ))) := by
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  field_simp [hN, hI]
  rw [Complex.I_sq]
  ring

end BirkhoffRott

section CoupledEinStep

/-- Coupled two-component Fourier-space EIN time step for the interface coordinates `(x, y)` with
velocity Fourier modes `(uHat, vHat)` and stabilization spectrum `lam`. -/
noncomputable def hsEinStepFourier {N : ℕ} (dt : ℝ) (lam : ZMod N → ℝ)
    (xHat yHat uHat vHat : ZMod N → ℂ) (k : ZMod N) : ℂ × ℂ :=
  (einStepFourier dt lam xHat uHat k, einStepFourier dt lam yHat vHat k)

@[simp]
theorem hsEinStepFourier_apply {N : ℕ} (dt : ℝ) (lam : ZMod N → ℝ)
    (xHat yHat uHat vHat : ZMod N → ℂ) (k : ZMod N) :
    hsEinStepFourier dt lam xHat yHat uHat vHat k =
      (einStepFourier dt lam xHat uHat k, einStepFourier dt lam yHat vHat k) := by
  unfold hsEinStepFourier
  rfl

/-- With zero damping (`lam = 0`), the coupled two-component Fourier EIN step reduces to forward
Euler in both coordinates. -/
theorem hsEinStepFourier_zero_lam {N : ℕ} (dt : ℝ)
    (xHat yHat uHat vHat : ZMod N → ℂ) (k : ZMod N) :
    hsEinStepFourier dt 0 xHat yHat uHat vHat k =
      (xHat k + (dt : ℂ) * uHat k, yHat k + (dt : ℂ) * vHat k) := by
  simp only [hsEinStepFourier_apply, einStepFourier_zero_lam]

/-- Equivalence between the explicit two-component Fourier EIN step and its coupled implicit
finite-difference equations for `0 < dt` and `0 ≤ lam k`. -/
theorem hsEinStepFourier_iff_implicit {N : ℕ} {dt : ℝ} (hdt : 0 < dt) {lam : ZMod N → ℝ}
    {k : ZMod N} (hlam : 0 ≤ lam k) {xHat yHat uHat vHat : ZMod N → ℂ} {xNext yNext : ℂ} :
    (xNext, yNext) = hsEinStepFourier dt lam xHat yHat uHat vHat k ↔
      (xNext - xHat k) / (dt : ℂ) =
        uHat k + (lam k : ℂ) * xHat k - (lam k : ℂ) * xNext ∧
      (yNext - yHat k) / (dt : ℂ) =
        vHat k + (lam k : ℂ) * yHat k - (lam k : ℂ) * yNext := by
  simp only [hsEinStepFourier_apply, Prod.mk.injEq, einStepFourier_iff_implicit hdt hlam]

/-- Two-component spectral Richardson error measure `ε(k) = max(ε_x(k), ε_y(k))` used to adapt the
stabilization spectrum `λ(k)` against the tolerance threshold `ε_u`. -/
def hsNoiseMeasure {N : ℕ} (errDiffX errDiffY : ZMod N → ℝ) (k : ZMod N) : ℝ :=
  max (errDiffX k) (errDiffY k)

@[simp]
theorem hsNoiseMeasure_apply {N : ℕ} (errDiffX errDiffY : ZMod N → ℝ) (k : ZMod N) :
    hsNoiseMeasure errDiffX errDiffY k = max (errDiffX k) (errDiffY k) := by
  unfold hsNoiseMeasure
  rfl

/-- Characterization of the noise tolerance bound `ε(k) ≤ ε_u` in terms of the individual `x` and
`y` error components. -/
theorem hsNoiseMeasure_le_iff {N : ℕ} (errDiffX errDiffY : ZMod N → ℝ) (k : ZMod N) (epsU : ℝ) :
    hsNoiseMeasure errDiffX errDiffY k ≤ epsU ↔ errDiffX k ≤ epsU ∧ errDiffY k ≤ epsU :=
  max_le_iff

/-- Strict noise tolerance bound `ε(k) < ε_u` in terms of the individual `x` and `y` components. -/
theorem hsNoiseMeasure_lt_iff {N : ℕ} (errDiffX errDiffY : ZMod N → ℝ) (k : ZMod N) (epsU : ℝ) :
    hsNoiseMeasure errDiffX errDiffY k < epsU ↔ errDiffX k < epsU ∧ errDiffY k < epsU :=
  max_lt_iff

/-- Componentwise spectral noise measure `ε(k)` computed from the 4-point symmetric Lagrange
smoother `smooth1DTwoComplex` on `(E^x, E^y)` equals the maximum of the DFT magnitudes of the
fourth-difference residuals. -/
theorem hsNoiseMeasure_dft_smooth1DTwo {N : ℕ} [NeZero N] (EX EY : ZMod N → ℂ) (k : ZMod N) :
    hsNoiseMeasure
        (fun m ↦ ‖noiseMeasure1D EX (smooth1DTwoComplex EX) m‖)
        (fun m ↦ ‖noiseMeasure1D EY (smooth1DTwoComplex EY) m‖) k =
      max ‖ZMod.dft (EX - smooth1DTwoComplex EX) k‖
        ‖ZMod.dft (EY - smooth1DTwoComplex EY) k‖ := by
  simp only [hsNoiseMeasure_apply, noiseMeasure1D_eq_dft_sub]

/-- Tolerance criterion `ε(k) ≤ ε_u` for the 4-point Lagrange-filtered two-component spectral
noise measure. -/
theorem hsNoiseMeasure_dft_smooth1DTwo_le_iff {N : ℕ} [NeZero N] (EX EY : ZMod N → ℂ)
    (k : ZMod N) (epsU : ℝ) :
    hsNoiseMeasure
        (fun m ↦ ‖noiseMeasure1D EX (smooth1DTwoComplex EX) m‖)
        (fun m ↦ ‖noiseMeasure1D EY (smooth1DTwoComplex EY) m‖) k ≤ epsU ↔
      ‖ZMod.dft (EX - smooth1DTwoComplex EX) k‖ ≤ epsU ∧
        ‖ZMod.dft (EY - smooth1DTwoComplex EY) k‖ ≤ epsU := by
  rw [hsNoiseMeasure_dft_smooth1DTwo, max_le_iff]

end CoupledEinStep

section DispersionAndStability

/-- Dimensionless discrete Hele--Shaw capillary dispersion factor `ẽ(x) = (1 - cos x) sin x`. -/
noncomputable def hsDimlessDispersion (x : ℝ) : ℝ :=
  (1 - Real.cos x) * Real.sin x

@[simp]
theorem hsDimlessDispersion_apply (x : ℝ) :
    hsDimlessDispersion x = (1 - Real.cos x) * Real.sin x := by
  unfold hsDimlessDispersion
  rfl

/-- Discrete capillary growth/decay eigenvalue `e(k) = (S N^3 / L^3) (1 - cos(2πk/N)) sin(2πk/N)`
obtained by linearizing the alternate-point Birkhoff--Rott operator about a flat interface of
length `L`. -/
noncomputable def hsEigenvalue (S L : ℝ) (N : ℕ) (k : ℝ) : ℝ :=
  (S * (N : ℝ) ^ 3 / L ^ 3) * hsDimlessDispersion (2 * Real.pi * k / (N : ℝ))

@[simp]
theorem hsEigenvalue_apply (S L : ℝ) (N : ℕ) (k : ℝ) :
    hsEigenvalue S L N k =
      (S * (N : ℝ) ^ 3 / L ^ 3) * hsDimlessDispersion (2 * Real.pi * k / (N : ℝ)) := by
  unfold hsEigenvalue
  rfl

/-- Long-wavelength continuum capillary asymptote `e_s(k) = (S / (2 L^3)) (2π k)^3`. -/
noncomputable def hsEigenvalueAsymptote (S L k : ℝ) : ℝ :=
  (S / (2 * L ^ 3)) * (2 * Real.pi * k) ^ 3

@[simp]
theorem hsEigenvalueAsymptote_apply (S L k : ℝ) :
    hsEigenvalueAsymptote S L k = (S / (2 * L ^ 3)) * (2 * Real.pi * k) ^ 3 := by
  unfold hsEigenvalueAsymptote
  rfl

/-- Explicit stability cutoff wavenumber `k_e = (L / (2π)) (4 / (S δt))^(1/3)` below which no
stabilization (`λ(k) = 0`) is required. -/
noncomputable def hsExplicitCutoff (S L dt : ℝ) : ℝ :=
  (L / (2 * Real.pi)) * (4 / (S * dt)) ^ ((1 : ℝ) / 3)

@[simp]
theorem hsExplicitCutoff_apply (S L dt : ℝ) :
    hsExplicitCutoff S L dt = (L / (2 * Real.pi)) * (4 / (S * dt)) ^ ((1 : ℝ) / 3) := by
  unfold hsExplicitCutoff
  rfl

/-- Continuum critical damping spectrum `λ_c(k) = (S / 3) (2π k / L)^3` guaranteeing unconditional
second-order Richardson stability across all wavenumbers and time steps. -/
noncomputable def hsCriticalDamping (S L k : ℝ) : ℝ :=
  (S / 3) * (2 * Real.pi * k / L) ^ 3

@[simp]
theorem hsCriticalDamping_apply (S L k : ℝ) :
    hsCriticalDamping S L k = (S / 3) * (2 * Real.pi * k / L) ^ 3 := by
  unfold hsCriticalDamping
  rfl

/-- Discrete Hele--Shaw dispersion relation on a cosine standing mode
`y_i = cos(k i Δα)` (`0 ≤ k ≤ M`, `N = 2M`): evaluating the alternate-point Birkhoff--Rott
quadrature operator at the centered-difference vortex-sheet strength `γ = S κ_α` around a flat
interface `z₀(i) = i Δs` yields `i e(k) y_j`. -/
theorem hsBirkhoffRott_flat_cos_mode {M : ℕ} (hM : 1 ≤ M) {L : ℝ} (hL : 0 < L) (S : ℝ)
    {k : ℕ} (hk : k ≤ M) (j : ZMod (2 * M)) :
    have _ : NeZero (2 * M) := ⟨by omega⟩
    let N : ℕ := 2 * M
    let dAlpha : ℝ := 2 * Real.pi / (N : ℝ)
    let ds : ℝ := L / (N : ℝ)
    let y : ZMod N → ℝ := fun i ↦ Real.cos ((k : ℝ) * (i.val : ℝ) * dAlpha)
    let kappa : ZMod N → ℝ := fun i ↦ (y (i + 1) - 2 * y i + y (i - 1)) / ds ^ 2
    let gamma : ZMod N → ℝ := fun i ↦ S * ((kappa (i + 1) - kappa (i - 1)) / (2 * dAlpha))
    let z₀ : ZMod N → ℂ := fun i ↦ (((i.val : ℝ) * ds : ℝ) : ℂ)
    birkhoffRottAltQuadPeriod L gamma z₀ j =
      Complex.I * (hsEigenvalue S L N (k : ℝ) : ℂ) * (y j : ℂ) := by
  intro _ N dAlpha ds y kappa gamma z₀
  rw [birkhoffRottAltQuadPeriod,
    Quadrature.birkhoffRottAltQuadPeriod_flat_cos_mode hM hL S hk j,
    hsEigenvalue_apply, hsDimlessDispersion_apply]
  congr 2
  dsimp only [N, dAlpha]
  push_cast
  ring

/-- Vertical interface velocity `v_j = -Im(u_j - i v_j)` for a cosine perturbation around a flat
interface equals `-e(k) y_j`. -/
theorem hsBirkhoffRott_flat_cos_mode_vel_im {M : ℕ} (hM : 1 ≤ M) {L : ℝ} (hL : 0 < L) (S : ℝ)
    {k : ℕ} (hk : k ≤ M) (j : ZMod (2 * M)) :
    have _ : NeZero (2 * M) := ⟨by omega⟩
    let N : ℕ := 2 * M
    let dAlpha : ℝ := 2 * Real.pi / (N : ℝ)
    let ds : ℝ := L / (N : ℝ)
    let y : ZMod N → ℝ := fun i ↦ Real.cos ((k : ℝ) * (i.val : ℝ) * dAlpha)
    let kappa : ZMod N → ℝ := fun i ↦ (y (i + 1) - 2 * y i + y (i - 1)) / ds ^ 2
    let gamma : ZMod N → ℝ := fun i ↦ S * ((kappa (i + 1) - kappa (i - 1)) / (2 * dAlpha))
    let z₀ : ZMod N → ℂ := fun i ↦ (((i.val : ℝ) * ds : ℝ) : ℂ);
    -(birkhoffRottAltQuadPeriod L gamma z₀ j).im = -hsEigenvalue S L N (k : ℝ) * y j := by
  intro _ N dAlpha ds y kappa gamma z₀
  have h := hsBirkhoffRott_flat_cos_mode hM hL S hk j
  dsimp only [N, dAlpha, ds, y, kappa, gamma, z₀] at h ⊢
  rw [h, mul_assoc, ← Complex.ofReal_mul, Complex.I_mul_im, Complex.ofReal_re, neg_mul]

/-- Discrete Hele--Shaw dispersion relation on a sine standing mode
`y_i = sin(k i Δα)` (`0 ≤ k ≤ M`, `N = 2M`): evaluating the alternate-point Birkhoff--Rott
quadrature operator at the centered-difference vortex-sheet strength `γ = S κ_α` around a flat
interface `z₀(i) = i Δs` yields `i e(k) y_j`. -/
theorem hsBirkhoffRott_flat_sin_mode {M : ℕ} (hM : 1 ≤ M) {L : ℝ} (hL : 0 < L) (S : ℝ)
    {k : ℕ} (hk : k ≤ M) (j : ZMod (2 * M)) :
    have _ : NeZero (2 * M) := ⟨by omega⟩
    let N : ℕ := 2 * M
    let dAlpha : ℝ := 2 * Real.pi / (N : ℝ)
    let ds : ℝ := L / (N : ℝ)
    let y : ZMod N → ℝ := fun i ↦ Real.sin ((k : ℝ) * (i.val : ℝ) * dAlpha)
    let kappa : ZMod N → ℝ := fun i ↦ (y (i + 1) - 2 * y i + y (i - 1)) / ds ^ 2
    let gamma : ZMod N → ℝ := fun i ↦ S * ((kappa (i + 1) - kappa (i - 1)) / (2 * dAlpha))
    let z₀ : ZMod N → ℂ := fun i ↦ (((i.val : ℝ) * ds : ℝ) : ℂ)
    birkhoffRottAltQuadPeriod L gamma z₀ j =
      Complex.I * (hsEigenvalue S L N (k : ℝ) : ℂ) * (y j : ℂ) := by
  intro _ N dAlpha ds y kappa gamma z₀
  rw [birkhoffRottAltQuadPeriod,
    Quadrature.birkhoffRottAltQuadPeriod_flat_sin_mode hM hL S hk j,
    hsEigenvalue_apply, hsDimlessDispersion_apply]
  congr 2
  dsimp only [N, dAlpha]
  push_cast
  ring

/-- Vertical interface velocity `v_j = -Im(u_j - i v_j)` for a sine perturbation around a flat
interface equals `-e(k) y_j`. -/
theorem hsBirkhoffRott_flat_sin_mode_vel_im {M : ℕ} (hM : 1 ≤ M) {L : ℝ} (hL : 0 < L) (S : ℝ)
    {k : ℕ} (hk : k ≤ M) (j : ZMod (2 * M)) :
    have _ : NeZero (2 * M) := ⟨by omega⟩
    let N : ℕ := 2 * M
    let dAlpha : ℝ := 2 * Real.pi / (N : ℝ)
    let ds : ℝ := L / (N : ℝ)
    let y : ZMod N → ℝ := fun i ↦ Real.sin ((k : ℝ) * (i.val : ℝ) * dAlpha)
    let kappa : ZMod N → ℝ := fun i ↦ (y (i + 1) - 2 * y i + y (i - 1)) / ds ^ 2
    let gamma : ZMod N → ℝ := fun i ↦ S * ((kappa (i + 1) - kappa (i - 1)) / (2 * dAlpha))
    let z₀ : ZMod N → ℂ := fun i ↦ (((i.val : ℝ) * ds : ℝ) : ℂ);
    -(birkhoffRottAltQuadPeriod L gamma z₀ j).im = -hsEigenvalue S L N (k : ℝ) * y j := by
  intro _ N dAlpha ds y kappa gamma z₀
  have h := hsBirkhoffRott_flat_sin_mode hM hL S hk j
  dsimp only [N, dAlpha, ds, y, kappa, gamma, z₀] at h ⊢
  rw [h, mul_assoc, ← Complex.ofReal_mul, Complex.I_mul_im, Complex.ofReal_re, neg_mul]

/-- Unit-period (`L = 1`) discrete Hele--Shaw dispersion relation for `birkhoffRottAltQuad` on a
cosine standing mode. -/
theorem hsBirkhoffRott_unit_period_flat_cos_mode {M : ℕ} (hM : 1 ≤ M) (S : ℝ) {k : ℕ}
    (hk : k ≤ M) (j : ZMod (2 * M)) :
    have _ : NeZero (2 * M) := ⟨by omega⟩
    let N : ℕ := 2 * M
    let dAlpha : ℝ := 2 * Real.pi / (N : ℝ)
    let ds : ℝ := 1 / (N : ℝ)
    let y : ZMod N → ℝ := fun i ↦ Real.cos ((k : ℝ) * (i.val : ℝ) * dAlpha)
    let kappa : ZMod N → ℝ := fun i ↦ (y (i + 1) - 2 * y i + y (i - 1)) / ds ^ 2
    let gamma : ZMod N → ℝ := fun i ↦ S * ((kappa (i + 1) - kappa (i - 1)) / (2 * dAlpha))
    let z₀ : ZMod N → ℂ := fun i ↦ (((i.val : ℝ) * ds : ℝ) : ℂ)
    birkhoffRottAltQuad gamma z₀ j =
      Complex.I * (hsEigenvalue S 1 N (k : ℝ) : ℂ) * (y j : ℂ) := by
  intro _ N dAlpha ds y kappa gamma z₀
  exact hsBirkhoffRott_flat_cos_mode hM zero_lt_one S hk j

private lemma one_sub_cos_eq_two_sin_sq_half (x : ℝ) :
    1 - Real.cos x = 2 * Real.sin (x / 2) ^ 2 := by
  have hx : Real.cos x = Real.cos (2 * (x / 2)) := by ring_nf
  have hcos : Real.cos (2 * (x / 2)) = Real.cos (x / 2) ^ 2 - Real.sin (x / 2) ^ 2 :=
    Real.cos_two_mul' (x / 2)
  have hpyth : Real.cos (x / 2) ^ 2 + Real.sin (x / 2) ^ 2 = 1 :=
    Real.cos_sq_add_sin_sq (x / 2)
  linarith

/-- The dimensionless dispersion factor `(1 - cos x) sin x` is non-negative on `[0, π]`. -/
theorem hsDimlessDispersion_nonneg {x : ℝ} (hx0 : 0 ≤ x) (hxpi : x ≤ Real.pi) :
    0 ≤ hsDimlessDispersion x := by
  have h1 : 0 ≤ 1 - Real.cos x := sub_nonneg.mpr (Real.cos_le_one x)
  have h2 : 0 ≤ Real.sin x := Real.sin_nonneg_of_nonneg_of_le_pi hx0 hxpi
  rw [hsDimlessDispersion_apply]
  exact mul_nonneg h1 h2

/-- The dimensionless dispersion factor `(1 - cos x) sin x` is strictly positive on `(0, π)`. -/
theorem hsDimlessDispersion_pos {x : ℝ} (hx0 : 0 < x) (hxpi : x < Real.pi) :
    0 < hsDimlessDispersion x := by
  have hsin_half : Real.sin (x / 2) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (half_pos hx0) (by linarith)).ne'
  have h1 : 0 < 1 - Real.cos x := by
    rw [one_sub_cos_eq_two_sin_sq_half]
    positivity
  have h2 : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi hx0 hxpi
  rw [hsDimlessDispersion_apply]
  exact mul_pos h1 h2

/-- Global small-argument upper bound `(1 - cos x) sin x ≤ x^3 / 2` for all `0 ≤ x`. -/
theorem hsDimlessDispersion_le_cube {x : ℝ} (hx0 : 0 ≤ x) :
    hsDimlessDispersion x ≤ x ^ 3 / 2 := by
  have habs_sin : |Real.sin (x / 2)| ≤ |x / 2| := Real.abs_sin_le_abs
  have hsq_sin : Real.sin (x / 2) ^ 2 ≤ (x / 2) ^ 2 := by
    nlinarith [abs_nonneg (Real.sin (x / 2)), abs_nonneg (x / 2),
      sq_abs (Real.sin (x / 2)), sq_abs (x / 2)]
  have h1 : 0 ≤ 1 - Real.cos x := sub_nonneg.mpr (Real.cos_le_one x)
  have h1_le : 1 - Real.cos x ≤ x ^ 2 / 2 := by
    rw [one_sub_cos_eq_two_sin_sq_half]
    linarith
  rw [hsDimlessDispersion_apply]
  by_cases hsin : 0 ≤ Real.sin x
  · have hsin_le : Real.sin x ≤ x := Real.sin_le hx0
    calc
      (1 - Real.cos x) * Real.sin x ≤ (x ^ 2 / 2) * x :=
        mul_le_mul h1_le hsin_le hsin (by positivity)
      _ = x ^ 3 / 2 := by ring
  · push Not at hsin
    have hneg : (1 - Real.cos x) * Real.sin x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h1 hsin.le
    have hcube : 0 ≤ x ^ 3 / 2 := by positivity
    linarith

/-- Non-negativity of the discrete Hele--Shaw eigenvalue `e(k)` for `0 ≤ S`, `0 < L`, `0 < N`,
and `0 ≤ k ≤ N / 2`. -/
theorem hsEigenvalue_nonneg {S L k : ℝ} {N : ℕ} (hS : 0 ≤ S) (hL : 0 < L) (hN : 0 < N)
    (hk0 : 0 ≤ k) (hkN : k ≤ (N : ℝ) / 2) :
    0 ≤ hsEigenvalue S L N k := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hpre : 0 ≤ S * (N : ℝ) ^ 3 / L ^ 3 := by positivity
  have hx0 : 0 ≤ 2 * Real.pi * k / (N : ℝ) := by positivity
  have hxpi : 2 * Real.pi * k / (N : ℝ) ≤ Real.pi := by
    rw [div_le_iff₀ hNpos]
    nlinarith [Real.pi_pos]
  rw [hsEigenvalue_apply]
  exact mul_nonneg hpre (hsDimlessDispersion_nonneg hx0 hxpi)

/-- Strict positivity of the discrete Hele--Shaw eigenvalue `e(k)` on the interior resolved band
`0 < k < N / 2` for `0 < S`, `0 < L`, `0 < N`. -/
theorem hsEigenvalue_pos {S L k : ℝ} {N : ℕ} (hS : 0 < S) (hL : 0 < L) (hN : 0 < N)
    (hk0 : 0 < k) (hkN : k < (N : ℝ) / 2) :
    0 < hsEigenvalue S L N k := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hpre : 0 < S * (N : ℝ) ^ 3 / L ^ 3 := by positivity
  have hx0 : 0 < 2 * Real.pi * k / (N : ℝ) := by positivity
  have hxpi : 2 * Real.pi * k / (N : ℝ) < Real.pi := by
    rw [div_lt_iff₀ hNpos]
    nlinarith [Real.pi_pos]
  rw [hsEigenvalue_apply]
  exact mul_pos hpre (hsDimlessDispersion_pos hx0 hxpi)

/-- The continuum small-wavenumber asymptote `(S / (2 L^3)) (2π k)^3` uniformly majorizes the
discrete Hele--Shaw eigenvalue `e(k)` for all `0 ≤ S`, `0 < L`, `0 < N`, and `0 ≤ k`. -/
theorem hsEigenvalue_le_asymptote {S L k : ℝ} {N : ℕ} (hS : 0 ≤ S) (hL : 0 < L) (hN : 0 < N)
    (hk0 : 0 ≤ k) :
    hsEigenvalue S L N k ≤ hsEigenvalueAsymptote S L k := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hN0 : (N : ℝ) ≠ 0 := hNpos.ne'
  have hL0 : L ≠ 0 := hL.ne'
  have hpre : 0 ≤ S * (N : ℝ) ^ 3 / L ^ 3 := by positivity
  have hx0 : 0 ≤ 2 * Real.pi * k / (N : ℝ) := by positivity
  calc
    hsEigenvalue S L N k
        = (S * (N : ℝ) ^ 3 / L ^ 3) * hsDimlessDispersion (2 * Real.pi * k / (N : ℝ)) :=
          hsEigenvalue_apply S L N k
    _ ≤ (S * (N : ℝ) ^ 3 / L ^ 3) * ((2 * Real.pi * k / (N : ℝ)) ^ 3 / 2) :=
        mul_le_mul_of_nonneg_left (hsDimlessDispersion_le_cube hx0) hpre
    _ = hsEigenvalueAsymptote S L k := by
        rw [hsEigenvalueAsymptote_apply]
        field_simp [hN0, hL0]

private lemma tendsto_sin_div_self :
    Filter.Tendsto (fun x : ℝ ↦ Real.sin x / x) (nhdsWithin 0 {0}ᶜ) (nhds 1) := by
  have h := (Real.hasDerivAt_sin 0).tendsto_slope_zero
  simp only [zero_add, Real.sin_zero, sub_zero, Real.cos_zero, smul_eq_mul, inv_mul_eq_div] at h
  exact h

/-- Long-wavelength continuum limit: the ratio `e(k) / e_s(k)` between the discrete Hele--Shaw
dispersion relation and its cubic asymptote `e_s(k) = (S / (2 L^3)) (2π k)^3` converges to `1` as
`k → 0` (`k ≠ 0`). -/
theorem tendsto_hsEigenvalue_div_asymptote {S L : ℝ} (hS : 0 < S) (hL : 0 < L) {N : ℕ}
    (hN : 0 < N) :
    Filter.Tendsto (fun k : ℝ ↦ hsEigenvalue S L N k / hsEigenvalueAsymptote S L k)
      (nhdsWithin 0 {0}ᶜ) (nhds 1) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hN0 : (N : ℝ) ≠ 0 := hNpos.ne'
  set c : ℝ := 2 * Real.pi / (N : ℝ)
  have hc : 0 < c := div_pos (mul_pos two_pos Real.pi_pos) hNpos
  let g1 : ℝ → ℝ := fun k ↦ c * k / 2
  let g2 : ℝ → ℝ := fun k ↦ c * k
  have hg1 : Filter.Tendsto g1 (nhdsWithin 0 {0}ᶜ) (nhdsWithin 0 {0}ᶜ) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hc1 : ContinuousAt g1 0 := by fun_prop
      have ht1 : Filter.Tendsto g1 (nhds 0) (nhds 0) := by
        simpa [g1] using hc1.tendsto
      exact ht1.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with k hk
      exact div_ne_zero (mul_ne_zero hc.ne' hk) two_ne_zero
  have hg2 : Filter.Tendsto g2 (nhdsWithin 0 {0}ᶜ) (nhdsWithin 0 {0}ᶜ) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hc2 : ContinuousAt g2 0 := by fun_prop
      have ht2 : Filter.Tendsto g2 (nhds 0) (nhds 0) := by
        simpa [g2] using hc2.tendsto
      exact ht2.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with k hk
      exact mul_ne_zero hc.ne' hk
  have ht1 : Filter.Tendsto (fun k ↦ (Real.sin (g1 k) / g1 k) ^ 2)
      (nhdsWithin 0 {0}ᶜ) (nhds ((1 : ℝ) ^ 2)) :=
    (tendsto_sin_div_self.comp hg1).pow 2
  have ht2 : Filter.Tendsto (fun k ↦ Real.sin (g2 k) / g2 k)
      (nhdsWithin 0 {0}ᶜ) (nhds 1) :=
    tendsto_sin_div_self.comp hg2
  have ht : Filter.Tendsto
      (fun k ↦ (Real.sin (c * k / 2) / (c * k / 2)) ^ 2 * (Real.sin (c * k) / (c * k)))
      (nhdsWithin 0 {0}ᶜ) (nhds 1) := by
    simpa [g1, g2] using ht1.mul ht2
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with k hk
  have hk0 : k ≠ 0 := hk
  have harg : 2 * Real.pi * k / (N : ℝ) = c * k := by
    dsimp [c]
    ring
  rw [hsEigenvalue_apply, hsEigenvalueAsymptote_apply, hsDimlessDispersion_apply, harg,
    one_sub_cos_eq_two_sin_sq_half]
  dsimp [c]
  field_simp [hS.ne', hL.ne', hN0, Real.pi_ne_zero, hk0]

/-- At the explicit stability cutoff `k_e = (L / (2π)) (4 / (S δt))^(1/3)`, the continuum
capillary asymptote satisfies `e_s(k_e) = 2 / δt`. -/
theorem hsEigenvalueAsymptote_cutoff_eq {S L dt : ℝ} (hS : 0 < S) (hL : 0 < L) (hdt : 0 < dt) :
    hsEigenvalueAsymptote S L (hsExplicitCutoff S L dt) = 2 / dt := by
  have hbase_nonneg : 0 ≤ 4 / (S * dt) := by positivity
  have hcut_cube : hsExplicitCutoff S L dt ^ 3 = (L / (2 * Real.pi)) ^ 3 * (4 / (S * dt)) := by
    simp only [hsExplicitCutoff_apply, mul_pow]
    have hrpow : ((4 / (S * dt)) ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) = 4 / (S * dt) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hbase_nonneg]
      norm_num
    rw [hrpow]
  calc
    hsEigenvalueAsymptote S L (hsExplicitCutoff S L dt)
        = ((S / (2 * L ^ 3)) * (2 * Real.pi) ^ 3) * hsExplicitCutoff S L dt ^ 3 := by
          simp only [hsEigenvalueAsymptote_apply]
          ring
    _ = ((S / (2 * L ^ 3)) * (2 * Real.pi) ^ 3) *
          ((L / (2 * Real.pi)) ^ 3 * (4 / (S * dt))) := by
        rw [hcut_cube]
    _ = 2 / dt := by
        field_simp [hS.ne', hL.ne', hdt.ne', Real.pi_ne_zero]
        norm_num

/-- Below the explicit cutoff wavenumber `k < k_e = (L / (2π)) (4 / (S δt))^(1/3)`, the discrete
Hele--Shaw eigenvalue satisfies `e(k) < 2 / δt`. -/
theorem hsEigenvalue_lt_explicit_cutoff {S L dt k : ℝ} {N : ℕ} (hS : 0 < S) (hL : 0 < L)
    (hdt : 0 < dt) (hN : 0 < N) (hk0 : 0 ≤ k) (hk_lt : k < hsExplicitCutoff S L dt) :
    hsEigenvalue S L N k < 2 / dt := by
  have hle : hsEigenvalue S L N k ≤ hsEigenvalueAsymptote S L k :=
    hsEigenvalue_le_asymptote hS.le hL hN hk0
  have hpow : k ^ 3 < hsExplicitCutoff S L dt ^ 3 :=
    pow_lt_pow_left₀ hk_lt hk0 (by norm_num)
  have hpref_pos : 0 < (S / (2 * L ^ 3)) * (2 * Real.pi) ^ 3 := by positivity
  have hasymp_lt : hsEigenvalueAsymptote S L k < hsEigenvalueAsymptote S L (hsExplicitCutoff S L dt)
    := by
    calc
      hsEigenvalueAsymptote S L k = ((S / (2 * L ^ 3)) * (2 * Real.pi) ^ 3) * k ^ 3 := by
        simp only [hsEigenvalueAsymptote_apply]
        ring
      _ < ((S / (2 * L ^ 3)) * (2 * Real.pi) ^ 3) * hsExplicitCutoff S L dt ^ 3 :=
          mul_lt_mul_of_pos_left hpow hpref_pos
      _ = hsEigenvalueAsymptote S L (hsExplicitCutoff S L dt) := by
          simp only [hsEigenvalueAsymptote_apply]
          ring
  rw [hsEigenvalueAsymptote_cutoff_eq hS hL hdt] at hasymp_lt
  exact lt_of_le_of_lt hle hasymp_lt

/-- Unstabilized (`λ = 0`) second-order Richardson EIN is linearly stable (`|G_R| < 1`) on all
interior resolved modes `0 < k < min(N / 2, k_e)`. -/
theorem hs_explicit_stable_below_cutoff {S L dt k : ℝ} {N : ℕ} (hS : 0 < S) (hL : 0 < L)
    (hdt : 0 < dt) (hN : 0 < N) (hk0 : 0 < k) (hkN : k < (N : ℝ) / 2)
    (hk_lt : k < hsExplicitCutoff S L dt) :
    |einAmpRichardson dt (hsEigenvalue S L N k) 0| < 1 :=
  (abs_einAmpRichardson_zero_lt_one_iff hdt (hsEigenvalue_pos hS hL hN hk0 hkN)).mpr
    (hsEigenvalue_lt_explicit_cutoff hS hL hdt hN hk0.le hk_lt)

/-- The continuum critical damping spectrum `λ_c(k) = (S / 3) (2π k / L)^3` equals `(2 / 3)` of
the continuum capillary asymptote `e_s(k)`. -/
theorem hsCriticalDamping_eq {S L k : ℝ} (hL : L ≠ 0) :
    hsCriticalDamping S L k = (2 / 3 : ℝ) * hsEigenvalueAsymptote S L k := by
  simp only [hsCriticalDamping_apply, hsEigenvalueAsymptote_apply]
  field_simp [hL]

/-- Because the continuum asymptote overpredicts the discrete dispersion relation, the continuum
critical damping spectrum satisfies `λ_c(k) ≥ (2 / 3) e(k)` for all `0 ≤ S`, `0 < L`, `0 < N`,
and `0 ≤ k`. -/
theorem hsCriticalDamping_ge_two_thirds {S L k : ℝ} {N : ℕ} (hS : 0 ≤ S) (hL : 0 < L) (hN : 0 < N)
    (hk0 : 0 ≤ k) :
    (2 / 3 : ℝ) * hsEigenvalue S L N k ≤ hsCriticalDamping S L k := by
  calc
    (2 / 3 : ℝ) * hsEigenvalue S L N k ≤ (2 / 3 : ℝ) * hsEigenvalueAsymptote S L k :=
      mul_le_mul_of_nonneg_left (hsEigenvalue_le_asymptote hS hL hN hk0) (by norm_num)
    _ = hsCriticalDamping S L k := (hsCriticalDamping_eq hL.ne').symm

/-- Unconditional stability of second-order Richardson EIN under the continuum critical damping
spectrum `λ_c(k) = (S / 3) (2π k / L)^3`: for all `0 < S`, `0 < L`, `0 < N`, `0 < dt`, and
`0 < k < N / 2`, the Richardson amplification factor satisfies `|G_R(δt, e(k), λ_c(k))| < 1`. -/
theorem hs_unconditional_richardson_stable {S L dt k : ℝ} {N : ℕ} (hS : 0 < S) (hL : 0 < L)
    (hN : 0 < N) (hdt : 0 < dt) (hk0 : 0 < k) (hkN : k < (N : ℝ) / 2) :
    |einAmpRichardson dt (hsEigenvalue S L N k) (hsCriticalDamping S L k)| < 1 :=
  abs_einAmpRichardson_lt_one_of_ge hdt (hsEigenvalue_pos hS hL hN hk0 hkN)
    (hsCriticalDamping_ge_two_thirds hS.le hL hN hk0.le)

end DispersionAndStability

end Papers.arxiv_2207_10646
