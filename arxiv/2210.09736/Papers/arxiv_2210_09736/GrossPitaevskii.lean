module

public import Papers.arxiv_2210_09736.DiscreteHankel
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TauCeti.Analysis.InnerProductSpace.NormPow
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Quantum Vortices in a 2-D Bose–Einstein Condensate

Formalization of Section 3.3 (`\label{sec:BEC}`) of Rundong Zhou and Nicolas Grisouard,
*Spectral solver for Cauchy problems in polar coordinates using discrete Hankel transforms*
(`arXiv:2210.09736v4`).

## Main declarations

* `healingLength`, `healingLength_pos`, `gpeRHS`, `gpeRHS_stationary_iff`: nondimensional
  healing length `\xi = \hbar / (R \sqrt{2 m U_0 n_0})` and right-hand side of the 2-D
  time-dependent Gross–Pitaevskii equation (`\label{eq:GPENdim}`).
* `vortexWavefn`, `becBackground`, `becInitialWavefn`, `becBackground_one`,
  `becInitialWavefn_one`, `vortexWavefn_core`, `normSq_vortexWavefn_lt_one`,
  `straightWallSoliton`, `straightWallSoliton_zero`, `straightWallSoliton_solves_1d_gpe`:
  quantized point-vortex wave function `\psi_{\mathrm{v}}^{\{r_0;\theta_0;p\}}`, hyperbolic
  tangent wall profile `\psi_{\mathrm{bg}}`, composite initial state (`\label{eq:background}`),
  Dirichlet boundary vanishing at `r = 1`, vortex-core vanishing, sub-unit density bound, and the
  exact 1-D stationary Gross–Pitaevskii dark-soliton profile `\tanh(x / (\sqrt{2}\xi))`.
* `vortexCirculation`, `virtualWallRadius`, `vortexLoopTime`, `vortexLoopTime_pos`,
  `vortexLoopTime_virtualWall`, `vortexLoopTime_strictAntiOn`, `vortexLoopTime_neg_outside`:
  quantized vortex circulation `\Gamma = 2\pi p`, virtual free-slip wall radius
  `r_{\mathrm{wall}} = 1 - \sqrt{2}\xi`, and method-of-images loop time `\tau_{\mathrm{loop}}`
  (`\label{eq:theoretical_looptime}`).
* `gpeNonlinearStep`, `normSq_gpeNonlinearStep`, `hasDerivAt_gpeNonlinearStep`,
  `hasDerivAt_gpeNonlinearStep_zero`, `gpeNonlinearStep_add`: exact analytical phase-rotation
  integrator for the nonlinear operator-splitting substep.
* `becMass`, `becAngularMomentum`, `becEnergy`, `becEnergyPaper`, `becMass_nonneg`,
  `becMass_gpeNonlinearStep`, `becEnergy_nonneg`, `becEnergyPaper_sub_becEnergy`,
  `fderiv_radial_mul_pow_I_mul`, `becAngularMomentum_azimuthalMode`: conserved invariants on the
  unit disk (`\label{eq:energy}`), exact mass conservation under the nonlinear substep, exact
  mass-proportional shift between `becEnergyPaper` and `becEnergy`, and quantized angular momentum
  `L = n \, n_{\mathrm{tot}}` for radial-azimuthal eigenstates.

## Source correspondence

* `sections/example.tex` (`\label{sec:BEC}`, `\label{eq:GPENdim}`,
  `\label{eq:background}`, `\label{eq:theoretical_looptime}`, `\label{eq:energy}`).

## Axioms

All declarations are proved from standard Lean axioms.
-/

public section
noncomputable section

open Filter Set MeasureTheory
open scoped Real Topology Laplacian

namespace Papers.arxiv_2210_09736

/-! ### 1. Nondimensional Healing Length and Gross–Pitaevskii Equation -/

/-- The nondimensional healing length `\xi = \hbar / (R \sqrt{2 m U_0 n_0})` of a 2-D
Bose–Einstein condensate confined in a circular potential well of radius `R`
(`\label{eq:GPENdim}`). -/
@[expose] def healingLength (hbar R m U₀ n₀ : ℝ) : ℝ :=
  hbar / (R * Real.sqrt (2 * m * U₀ * n₀))

/-- Unapplied definition of `healingLength`. -/
theorem healingLength_def :
    healingLength = fun (hbar R m U₀ n₀ : ℝ) ↦ hbar / (R * Real.sqrt (2 * m * U₀ * n₀)) :=
  rfl

/-- Evaluation of `healingLength`. -/
@[simp]
theorem healingLength_apply (hbar R m U₀ n₀ : ℝ) :
    healingLength hbar R m U₀ n₀ = hbar / (R * Real.sqrt (2 * m * U₀ * n₀)) :=
  rfl

/-- Positivity of the nondimensional healing length `\xi` for positive physical parameters. -/
theorem healingLength_pos {hbar R m U₀ n₀ : ℝ}
    (hh : 0 < hbar) (hR : 0 < R) (hm : 0 < m) (hU : 0 < U₀) (hn : 0 < n₀) :
    0 < healingLength hbar R m U₀ n₀ := by
  rw [healingLength_apply]
  exact div_pos hh (mul_pos hR (Real.sqrt_pos.mpr (by positivity)))

/-- The right-hand side `(i / 2) \nabla^2 \psi + (i / (2 \xi^2)) (1 - |\psi|^2) \psi` of the
nondimensional 2-D time-dependent Gross–Pitaevskii equation (`\label{eq:GPENdim}`). -/
@[expose] def gpeRHS (ξ : ℝ) (ψ : ℂ → ℂ) (z : ℂ) : ℂ :=
  (Complex.I / 2) * Δ ψ z +
    (Complex.I / (2 * (ξ : ℂ) ^ 2)) * ((1 - Complex.normSq (ψ z) : ℝ) : ℂ) * ψ z

/-- Unapplied definition of `gpeRHS`. -/
theorem gpeRHS_def :
    gpeRHS = fun (ξ : ℝ) (ψ : ℂ → ℂ) (z : ℂ) ↦
      (Complex.I / 2) * Δ ψ z +
        (Complex.I / (2 * (ξ : ℂ) ^ 2)) * ((1 - Complex.normSq (ψ z) : ℝ) : ℂ) * ψ z :=
  rfl

/-- Evaluation of `gpeRHS`. -/
@[simp]
theorem gpeRHS_apply (ξ : ℝ) (ψ : ℂ → ℂ) (z : ℂ) :
    gpeRHS ξ ψ z =
      (Complex.I / 2) * Δ ψ z +
        (Complex.I / (2 * (ξ : ℂ) ^ 2)) * ((1 - Complex.normSq (ψ z) : ℝ) : ℂ) * ψ z :=
  rfl

/-- Stationary Gross–Pitaevskii equilibrium `gpeRHS \xi \psi z = 0` is equivalent to
`\nabla^2 \psi + \xi^{-2}(1 - |\psi|^2)\psi = 0`. -/
theorem gpeRHS_stationary_iff {ξ : ℝ} (hξ : ξ ≠ 0) (ψ : ℂ → ℂ) (z : ℂ) :
    gpeRHS ξ ψ z = 0 ↔
      Δ ψ z + ((1 / (ξ : ℂ) ^ 2) * ((1 - Complex.normSq (ψ z) : ℝ) : ℂ)) * ψ z = 0 := by
  have hξc : (ξ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hξ
  have hfactor : gpeRHS ξ ψ z =
      (Complex.I / 2) *
        (Δ ψ z + ((1 / (ξ : ℂ) ^ 2) * ((1 - Complex.normSq (ψ z) : ℝ) : ℂ)) * ψ z) := by
    rw [gpeRHS_apply]
    field_simp [hξc]
  rw [hfactor, mul_eq_zero]
  have hI2 : (Complex.I / 2 : ℂ) ≠ 0 := div_ne_zero Complex.I_ne_zero two_ne_zero
  simp [hI2]

/-! ### 2. Point-Vortex Wave Function and Hyperbolic-Tangent Wall Background -/

/-- The quantized point-vortex wave function
`\psi_{\mathrm{v}}^{\{r_0;\theta_0;p\}}(r,\theta)` centered at `(r_0, \theta_0)` with integer
winding `p`. -/
@[expose] def vortexWavefn (ξ r₀ θ₀ : ℝ) (p : ℤ) (r θ : ℝ) : ℂ :=
  let w := (r : ℂ) * Complex.exp (Complex.I * (p : ℂ) * (θ : ℂ)) -
    (r₀ : ℂ) * Complex.exp (Complex.I * (p : ℂ) * (θ₀ : ℂ))
  w / (Real.sqrt (ξ ^ 2 + Complex.normSq w) : ℂ)

/-- Unapplied definition of `vortexWavefn`. -/
theorem vortexWavefn_def :
    vortexWavefn = fun (ξ r₀ θ₀ : ℝ) (p : ℤ) (r θ : ℝ) ↦
      let w := (r : ℂ) * Complex.exp (Complex.I * (p : ℂ) * (θ : ℂ)) -
        (r₀ : ℂ) * Complex.exp (Complex.I * (p : ℂ) * (θ₀ : ℂ))
      w / (Real.sqrt (ξ ^ 2 + Complex.normSq w) : ℂ) :=
  rfl

/-- Evaluation of `vortexWavefn`. -/
@[simp]
theorem vortexWavefn_apply (ξ r₀ θ₀ : ℝ) (p : ℤ) (r θ : ℝ) :
    vortexWavefn ξ r₀ θ₀ p r θ =
      ((r : ℂ) * Complex.exp (Complex.I * (p : ℂ) * (θ : ℂ)) -
        (r₀ : ℂ) * Complex.exp (Complex.I * (p : ℂ) * (θ₀ : ℂ))) /
      (Real.sqrt (ξ ^ 2 + Complex.normSq
        ((r : ℂ) * Complex.exp (Complex.I * (p : ℂ) * (θ : ℂ)) -
          (r₀ : ℂ) * Complex.exp (Complex.I * (p : ℂ) * (θ₀ : ℂ)))) : ℂ) :=
  rfl

/-- The hyperbolic-tangent radial wall background profile
`\psi_{\mathrm{bg}}(r) = \tanh((1 - r) / (\sqrt{2}\xi))` (`\label{eq:background}`). -/
@[expose] def becBackground (ξ r : ℝ) : ℝ :=
  Real.tanh ((1 - r) / (Real.sqrt 2 * ξ))

/-- Unapplied definition of `becBackground`. -/
theorem becBackground_def :
    becBackground = fun (ξ r : ℝ) ↦ Real.tanh ((1 - r) / (Real.sqrt 2 * ξ)) :=
  rfl

/-- Evaluation of `becBackground`. -/
@[simp]
theorem becBackground_apply (ξ r : ℝ) :
    becBackground ξ r = Real.tanh ((1 - r) / (Real.sqrt 2 * ξ)) :=
  rfl

/-- The composite initial condensate wave function
`\psi(t=0) = \psi_{\mathrm{bg}}(r) \, \psi_{\mathrm{v}}^{\{r_0;\theta_0;p\}}(r,\theta)`
(`\label{eq:background}`). -/
@[expose] def becInitialWavefn (ξ r₀ θ₀ : ℝ) (p : ℤ) (r θ : ℝ) : ℂ :=
  (becBackground ξ r : ℂ) * vortexWavefn ξ r₀ θ₀ p r θ

/-- Unapplied definition of `becInitialWavefn`. -/
theorem becInitialWavefn_def :
    becInitialWavefn = fun (ξ r₀ θ₀ : ℝ) (p : ℤ) (r θ : ℝ) ↦
      (becBackground ξ r : ℂ) * vortexWavefn ξ r₀ θ₀ p r θ :=
  rfl

/-- Evaluation of `becInitialWavefn`. -/
@[simp]
theorem becInitialWavefn_apply (ξ r₀ θ₀ : ℝ) (p : ℤ) (r θ : ℝ) :
    becInitialWavefn ξ r₀ θ₀ p r θ = (becBackground ξ r : ℂ) * vortexWavefn ξ r₀ θ₀ p r θ :=
  rfl

/-- The background profile vanishes on the unit circle boundary `r = 1`. -/
theorem becBackground_one (ξ : ℝ) : becBackground ξ 1 = 0 := by
  simp [becBackground]

/-- The initial wave function satisfies the homogeneous Dirichlet boundary condition at `r = 1`. -/
theorem becInitialWavefn_one (ξ r₀ θ₀ : ℝ) (p : ℤ) (θ : ℝ) :
    becInitialWavefn ξ r₀ θ₀ p 1 θ = 0 := by
  simp

/-- The point-vortex wave function vanishes at the vortex core `(r, \theta) = (r_0, \theta_0)`. -/
theorem vortexWavefn_core (ξ r₀ θ₀ : ℝ) (p : ℤ) :
    vortexWavefn ξ r₀ θ₀ p r₀ θ₀ = 0 := by
  simp [vortexWavefn]

/-- The composite initial wave function vanishes at the vortex core `(r_0, \theta_0)`. -/
theorem becInitialWavefn_core (ξ r₀ θ₀ : ℝ) (p : ℤ) :
    becInitialWavefn ξ r₀ θ₀ p r₀ θ₀ = 0 := by
  simp

/-- For nonzero healing length `\xi`, the point-vortex probability density satisfies
`|\psi_{\mathrm{v}}|^2 < 1` everywhere. -/
theorem normSq_vortexWavefn_lt_one {ξ : ℝ} (hξ : ξ ≠ 0) (r₀ θ₀ : ℝ) (p : ℤ) (r θ : ℝ) :
    Complex.normSq (vortexWavefn ξ r₀ θ₀ p r θ) < 1 := by
  rw [vortexWavefn_apply]
  set w : ℂ := (r : ℂ) * Complex.exp (Complex.I * (p : ℂ) * (θ : ℂ)) -
    (r₀ : ℂ) * Complex.exp (Complex.I * (p : ℂ) * (θ₀ : ℂ))
  have hξ2 : 0 < ξ ^ 2 := sq_pos_of_ne_zero hξ
  have hw : 0 ≤ Complex.normSq w := Complex.normSq_nonneg w
  have hsum : 0 < ξ ^ 2 + Complex.normSq w := add_pos_of_pos_of_nonneg hξ2 hw
  rw [map_div₀, Complex.normSq_ofReal, Real.mul_self_sqrt hsum.le]
  exact (div_lt_one hsum).mpr (lt_add_of_pos_left (Complex.normSq w) hξ2)

/-- For nonzero healing length `\xi`, the initial condensate probability density satisfies
`|\psi(t=0)|^2 < 1` everywhere. -/
theorem normSq_becInitialWavefn_lt_one {ξ : ℝ} (hξ : ξ ≠ 0) (r₀ θ₀ : ℝ) (p : ℤ) (r θ : ℝ) :
    Complex.normSq (becInitialWavefn ξ r₀ θ₀ p r θ) < 1 := by
  rw [becInitialWavefn_apply, Complex.normSq_mul, Complex.normSq_ofReal]
  have h1 : 0 ≤ becBackground ξ r ^ 2 := sq_nonneg _
  have h2 : becBackground ξ r ^ 2 < 1 := Real.tanh_sq_lt_one _
  have h3 : 0 ≤ Complex.normSq (vortexWavefn ξ r₀ θ₀ p r θ) := Complex.normSq_nonneg _
  have h4 : Complex.normSq (vortexWavefn ξ r₀ θ₀ p r θ) < 1 :=
    normSq_vortexWavefn_lt_one hξ r₀ θ₀ p r θ
  nlinarith

/-- The 1-D straight-wall dark-soliton stationary solution
`\psi_\infty(x) = \tanh(x / (\sqrt{2}\xi))` of the Gross–Pitaevskii equation. -/
@[expose] def straightWallSoliton (ξ x : ℝ) : ℝ :=
  Real.tanh (x / (Real.sqrt 2 * ξ))

/-- Unapplied definition of `straightWallSoliton`. -/
theorem straightWallSoliton_def :
    straightWallSoliton = fun (ξ x : ℝ) ↦ Real.tanh (x / (Real.sqrt 2 * ξ)) :=
  rfl

/-- Evaluation of `straightWallSoliton`. -/
@[simp]
theorem straightWallSoliton_apply (ξ x : ℝ) :
    straightWallSoliton ξ x = Real.tanh (x / (Real.sqrt 2 * ξ)) :=
  rfl

/-- The straight-wall soliton vanishes at the wall `x = 0`. -/
theorem straightWallSoliton_zero (ξ : ℝ) : straightWallSoliton ξ 0 = 0 := by
  simp [straightWallSoliton]

private theorem hasDerivAt_straightWallSoliton (ξ x : ℝ) :
    HasDerivAt (straightWallSoliton ξ)
      ((1 - Real.tanh (x / (Real.sqrt 2 * ξ)) ^ 2) * (1 / (Real.sqrt 2 * ξ))) x := by
  have hlin : HasDerivAt (fun y : ℝ ↦ y / (Real.sqrt 2 * ξ)) (1 / (Real.sqrt 2 * ξ)) x := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id x).mul_const ((Real.sqrt 2 * ξ)⁻¹)
  have hcomp := (Real.hasDerivAt_tanh (x / (Real.sqrt 2 * ξ))).comp x hlin
  rw [← Real.one_sub_tanh_sq] at hcomp
  exact hcomp

private theorem deriv_straightWallSoliton_eq (ξ : ℝ) :
    deriv (straightWallSoliton ξ) = fun x : ℝ ↦
      (1 - Real.tanh (x / (Real.sqrt 2 * ξ)) ^ 2) * (1 / (Real.sqrt 2 * ξ)) := by
  ext x
  exact (hasDerivAt_straightWallSoliton ξ x).deriv

/-- For `\xi \neq 0`, `\psi_\infty(x) = \tanh(x / (\sqrt{2}\xi))` solves the exact 1-D stationary
Gross–Pitaevskii equation
`-(1/2)\psi_\infty''(x) + (1/(2\xi^2))(\psi_\infty(x)^2 - 1)\psi_\infty(x) = 0`. -/
theorem straightWallSoliton_solves_1d_gpe {ξ : ℝ} (hξ : ξ ≠ 0) (x : ℝ) :
    -(1 / 2) * deriv (deriv (straightWallSoliton ξ)) x +
      (1 / (2 * ξ ^ 2)) * (straightWallSoliton ξ x ^ 2 - 1) * straightWallSoliton ξ x = 0 := by
  set c : ℝ := 1 / (Real.sqrt 2 * ξ)
  set u : ℝ := x / (Real.sqrt 2 * ξ)
  have h1 : HasDerivAt (fun y : ℝ ↦ Real.tanh (y / (Real.sqrt 2 * ξ)))
      ((1 - Real.tanh u ^ 2) * c) x :=
    hasDerivAt_straightWallSoliton ξ x
  have hsq : HasDerivAt (fun y : ℝ ↦ Real.tanh (y / (Real.sqrt 2 * ξ)) ^ 2)
      ((2 : ℝ) * Real.tanh u ^ (2 - 1) * ((1 - Real.tanh u ^ 2) * c)) x :=
    h1.pow 2
  have h2 : HasDerivAt (fun y : ℝ ↦ (1 - Real.tanh (y / (Real.sqrt 2 * ξ)) ^ 2) * c)
      ((0 - (2 : ℝ) * Real.tanh u ^ (2 - 1) * ((1 - Real.tanh u ^ 2) * c)) * c) x :=
    ((hasDerivAt_const x (1 : ℝ)).sub hsq).mul_const c
  rw [deriv_straightWallSoliton_eq ξ, h2.deriv, straightWallSoliton_apply]
  have hc2 : c ^ 2 = 1 / (2 * ξ ^ 2) := by
    dsimp [c]
    rw [div_pow, one_pow, mul_pow, Real.sq_sqrt (by positivity)]
  have hsq_alg :
      (0 - (2 : ℝ) * Real.tanh u ^ (2 - 1) * ((1 - Real.tanh u ^ 2) * c)) * c =
        c ^ 2 * (2 * (Real.tanh u ^ 2 - 1) * Real.tanh u) := by
    norm_num
    ring
  rw [hsq_alg, hc2]
  dsimp [u]
  field_simp [hξ]
  ring

/-! ### 3. Quantized Circulation and Method-of-Images Loop Time -/

/-- Quantized vortex circulation `\Gamma = 2 \pi p` for integer winding number
`p \in \mathbb{Z}`. -/
@[expose] def vortexCirculation (p : ℤ) : ℝ :=
  2 * Real.pi * (p : ℝ)

/-- Unapplied definition of `vortexCirculation`. -/
theorem vortexCirculation_def :
    vortexCirculation = fun (p : ℤ) ↦ 2 * Real.pi * (p : ℝ) :=
  rfl

/-- Evaluation of `vortexCirculation`. -/
@[simp]
theorem vortexCirculation_apply (p : ℤ) :
    vortexCirculation p = 2 * Real.pi * (p : ℝ) :=
  rfl

/-- Positive integer winding `p > 0` yields strictly positive vortex circulation `\Gamma > 0`. -/
theorem vortexCirculation_pos {p : ℤ} (hp : 0 < p) : 0 < vortexCirculation p := by
  rw [vortexCirculation_apply]
  have hp' : (0 : ℝ) < (p : ℝ) := Int.cast_pos.mpr hp
  positivity

/-- The effective free-slip virtual wall radius `r_{\mathrm{wall}} = 1 - \sqrt{2}\xi` displaced
inward by the boundary layer thickness `\sqrt{2}\xi` from the circular potential wall at `r = 1`. -/
@[expose] def virtualWallRadius (ξ : ℝ) : ℝ :=
  1 - Real.sqrt 2 * ξ

/-- Unapplied definition of `virtualWallRadius`. -/
theorem virtualWallRadius_def :
    virtualWallRadius = fun (ξ : ℝ) ↦ 1 - Real.sqrt 2 * ξ :=
  rfl

/-- Evaluation of `virtualWallRadius`. -/
@[simp]
theorem virtualWallRadius_apply (ξ : ℝ) :
    virtualWallRadius ξ = 1 - Real.sqrt 2 * ξ :=
  rfl

/-- The method-of-images theoretical orbital loop time
`\tau_{\mathrm{loop}} = 4 \pi^2 [(1 - \sqrt{2}\xi)^2 - r_0^2] / \Gamma`
(`\label{eq:theoretical_looptime}`). -/
@[expose] def vortexLoopTime (ξ r₀ : ℝ) (p : ℤ) : ℝ :=
  4 * Real.pi ^ 2 * (virtualWallRadius ξ ^ 2 - r₀ ^ 2) / vortexCirculation p

/-- Unapplied definition of `vortexLoopTime`. -/
theorem vortexLoopTime_def :
    vortexLoopTime = fun (ξ r₀ : ℝ) (p : ℤ) ↦
      4 * Real.pi ^ 2 * (virtualWallRadius ξ ^ 2 - r₀ ^ 2) / vortexCirculation p :=
  rfl

/-- Evaluation of `vortexLoopTime`. -/
@[simp]
theorem vortexLoopTime_apply (ξ r₀ : ℝ) (p : ℤ) :
    vortexLoopTime ξ r₀ p =
      4 * Real.pi ^ 2 * (virtualWallRadius ξ ^ 2 - r₀ ^ 2) / vortexCirculation p :=
  rfl

/-- The theoretical vortex loop time is strictly positive for a positively charged vortex
(`p > 0`) located strictly inside the virtual free-slip wall (`0 \le r_0 < 1 - \sqrt{2}\xi`). -/
theorem vortexLoopTime_pos {ξ r₀ : ℝ} {p : ℤ}
    (hp : 0 < p) (hr₀ : 0 ≤ r₀) (hr : r₀ < virtualWallRadius ξ) :
    0 < vortexLoopTime ξ r₀ p := by
  rw [vortexLoopTime_apply]
  have hΓ : 0 < vortexCirculation p := vortexCirculation_pos hp
  have hsq : r₀ ^ 2 < virtualWallRadius ξ ^ 2 := by nlinarith
  exact div_pos (mul_pos (by positivity) (sub_pos.mpr hsq)) hΓ

/-- The theoretical vortex loop time vanishes when the vortex core lies on the virtual wall
`r_0 = 1 - \sqrt{2}\xi`. -/
theorem vortexLoopTime_virtualWall (ξ : ℝ) (p : ℤ) :
    vortexLoopTime ξ (virtualWallRadius ξ) p = 0 := by
  simp [vortexLoopTime]

/-- For positive circulation (`p > 0`), the theoretical loop time `\tau_{\mathrm{loop}}` is
strictly decreasing in the initial radial position `r_0 \ge 0`. -/
theorem vortexLoopTime_strictAntiOn {ξ : ℝ} {p : ℤ} (hp : 0 < p) :
    StrictAntiOn (fun r₀ ↦ vortexLoopTime ξ r₀ p) (Set.Ici 0) := by
  intro r₁ hr₁ r₂ hr₂ hlt
  simp only [Set.mem_Ici] at hr₁ hr₂
  dsimp only
  rw [vortexLoopTime_apply, vortexLoopTime_apply]
  have hΓ : 0 < vortexCirculation p := vortexCirculation_pos hp
  have hsq : r₁ ^ 2 < r₂ ^ 2 := by nlinarith
  have hnum : 4 * Real.pi ^ 2 * (virtualWallRadius ξ ^ 2 - r₂ ^ 2) <
      4 * Real.pi ^ 2 * (virtualWallRadius ξ ^ 2 - r₁ ^ 2) := by
    have hpi : 0 < 4 * Real.pi ^ 2 := by positivity
    nlinarith
  exact div_lt_div_of_pos_right hnum hΓ

/-- Outside the virtual wall (`0 \le 1 - \sqrt{2}\xi < r_0`), the image-method formula
`\tau_{\mathrm{loop}}` becomes strictly negative for `p > 0`. -/
theorem vortexLoopTime_neg_outside {ξ r₀ : ℝ} {p : ℤ}
    (hp : 0 < p) (hw : 0 ≤ virtualWallRadius ξ) (hr : virtualWallRadius ξ < r₀) :
    vortexLoopTime ξ r₀ p < 0 := by
  rw [vortexLoopTime_apply]
  have hΓ : 0 < vortexCirculation p := vortexCirculation_pos hp
  have hsq : virtualWallRadius ξ ^ 2 < r₀ ^ 2 := by nlinarith
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity) (sub_neg.mpr hsq)) hΓ

/-! ### 4. Exact Nonlinear Phase-Rotation Substep -/

/-- Exact analytical phase-rotation step
`\psi(t + \Delta t) = \psi_{\mathrm{int}} \exp(i (1 - |\psi_{\mathrm{int}}|^2) \Delta t / (2\xi^2))`
for the nonlinear substep `\partial_t \psi = \frac{i}{2\xi^2}(1 - |\psi|^2)\psi` of operator
splitting. -/
@[expose] def gpeNonlinearStep (ξ dt : ℝ) (ψ : ℂ) : ℂ :=
  ψ * Complex.exp (Complex.I * ((1 - Complex.normSq ψ : ℝ) : ℂ) * (dt : ℂ) / (2 * (ξ : ℂ) ^ 2))

/-- Unapplied definition of `gpeNonlinearStep`. -/
theorem gpeNonlinearStep_def :
    gpeNonlinearStep = fun (ξ dt : ℝ) (ψ : ℂ) ↦
      ψ * Complex.exp
        (Complex.I * ((1 - Complex.normSq ψ : ℝ) : ℂ) * (dt : ℂ) / (2 * (ξ : ℂ) ^ 2)) :=
  rfl

/-- Evaluation of `gpeNonlinearStep`. -/
@[simp]
theorem gpeNonlinearStep_apply (ξ dt : ℝ) (ψ : ℂ) :
    gpeNonlinearStep ξ dt ψ =
      ψ * Complex.exp
        (Complex.I * ((1 - Complex.normSq ψ : ℝ) : ℂ) * (dt : ℂ) / (2 * (ξ : ℂ) ^ 2)) :=
  rfl

/-- The nonlinear phase-rotation step leaves the pointwise probability density `|\psi|^2`
invariant. -/
theorem normSq_gpeNonlinearStep (ξ dt : ℝ) (ψ : ℂ) :
    Complex.normSq (gpeNonlinearStep ξ dt ψ) = Complex.normSq ψ := by
  rw [gpeNonlinearStep_apply, Complex.normSq_mul]
  set θ : ℝ := (1 - Complex.normSq ψ) * dt / (2 * ξ ^ 2)
  have hexp :
      Complex.I * ((1 - Complex.normSq ψ : ℝ) : ℂ) * (dt : ℂ) / (2 * (ξ : ℂ) ^ 2) =
        (θ : ℂ) * Complex.I := by
    dsimp [θ]
    push_cast
    ring
  rw [hexp, Complex.normSq_eq_norm_sq (Complex.exp _), Complex.norm_exp_ofReal_mul_I, one_pow,
    mul_one]

/-- Zero time step leaves `\psi` unchanged. -/
theorem gpeNonlinearStep_zero (ξ : ℝ) (ψ : ℂ) :
    gpeNonlinearStep ξ 0 ψ = ψ := by
  simp [gpeNonlinearStep]

/-- Composing two nonlinear substeps of durations `s` and `t` equals a single substep of
duration `s + t`. -/
theorem gpeNonlinearStep_add (ξ s t : ℝ) (ψ : ℂ) :
    gpeNonlinearStep ξ t (gpeNonlinearStep ξ s ψ) = gpeNonlinearStep ξ (s + t) ψ := by
  rw [gpeNonlinearStep_apply, normSq_gpeNonlinearStep, gpeNonlinearStep_apply,
    gpeNonlinearStep_apply, mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  ring

/-- The nonlinear phase-rotation flow satisfies the exact ODE
`\partial_t \psi = \frac{i}{2\xi^2}(1 - |\psi|^2)\psi` at every time `dt`. -/
theorem hasDerivAt_gpeNonlinearStep {ξ : ℝ} (hξ : ξ ≠ 0) (dt : ℝ) (ψ : ℂ) :
    HasDerivAt (fun s ↦ gpeNonlinearStep ξ s ψ)
      ((Complex.I / (2 * (ξ : ℂ) ^ 2)) * ((1 - Complex.normSq ψ : ℝ) : ℂ) *
        gpeNonlinearStep ξ dt ψ) dt := by
  have _ := hξ
  set c : ℂ := Complex.I * ((1 - Complex.normSq ψ : ℝ) : ℂ) / (2 * (ξ : ℂ) ^ 2)
  have hlin : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * c) c dt := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := dt)).mul_const c
  have hexp : HasDerivAt (fun s : ℝ ↦ Complex.exp ((s : ℂ) * c))
      (Complex.exp ((dt : ℂ) * c) * c) dt :=
    (Complex.hasDerivAt_exp ((dt : ℂ) * c)).comp dt hlin
  have hmul : HasDerivAt (fun s : ℝ ↦ ψ * Complex.exp ((s : ℂ) * c))
      (ψ * (Complex.exp ((dt : ℂ) * c) * c)) dt :=
    hexp.const_mul ψ
  have hfun : (fun s : ℝ ↦ ψ * Complex.exp ((s : ℂ) * c)) = fun s ↦ gpeNonlinearStep ξ s ψ := by
    ext s
    rw [gpeNonlinearStep_apply]
    congr 2
    dsimp [c]
    ring
  have hexp_arg :
      Complex.I * ((1 - Complex.normSq ψ : ℝ) : ℂ) * (dt : ℂ) / (2 * (ξ : ℂ) ^ 2) =
        (dt : ℂ) * c := by
    dsimp [c]
    ring
  rw [hfun] at hmul
  convert hmul using 1
  rw [gpeNonlinearStep_apply, hexp_arg]
  dsimp [c]
  ring

/-- At `dt = 0`, the time derivative of `gpeNonlinearStep` equals the nonlinear right-hand side
`(i / (2\xi^2))(1 - |\psi|^2)\psi`. -/
theorem hasDerivAt_gpeNonlinearStep_zero {ξ : ℝ} (hξ : ξ ≠ 0) (ψ : ℂ) :
    HasDerivAt (fun s ↦ gpeNonlinearStep ξ s ψ)
      ((Complex.I / (2 * (ξ : ℂ) ^ 2)) * ((1 - Complex.normSq ψ : ℝ) : ℂ) * ψ) 0 := by
  simpa [gpeNonlinearStep_zero] using hasDerivAt_gpeNonlinearStep hξ 0 ψ

/-! ### 5. Conserved Invariants on the Unit Disk -/

/-- Total condensate mass `n_{\mathrm{tot}} = \int_{B_1(0)} |\psi(z)|^2 \, d\mathbf{a}`
on the unit disk `Metric.ball (0 : ℂ) 1`. -/
@[expose] def becMass (ψ : ℂ → ℂ) : ℝ :=
  ∫ z in Metric.ball (0 : ℂ) 1, Complex.normSq (ψ z)

/-- Unapplied definition of `becMass`. -/
theorem becMass_def :
    becMass = fun (ψ : ℂ → ℂ) ↦ ∫ z in Metric.ball (0 : ℂ) 1, Complex.normSq (ψ z) :=
  rfl

/-- Evaluation of `becMass`. -/
@[simp]
theorem becMass_apply (ψ : ℂ → ℂ) :
    becMass ψ = ∫ z in Metric.ball (0 : ℂ) 1, Complex.normSq (ψ z) :=
  rfl

/-- Total condensate angular momentum
`L = -i \int_{B_1(0)} \psi^*(z) \, \partial_\theta \psi(z) \, d\mathbf{a}`, where
`\partial_\theta \psi(z) = D\psi(z)(i z)` in Cartesian coordinates on `\mathbb{C}`. -/
@[expose] def becAngularMomentum (ψ : ℂ → ℂ) : ℂ :=
  -Complex.I * ∫ z in Metric.ball (0 : ℂ) 1, starRingEnd ℂ (ψ z) * fderiv ℝ ψ z (Complex.I * z)

/-- Unapplied definition of `becAngularMomentum`. -/
theorem becAngularMomentum_def :
    becAngularMomentum = fun (ψ : ℂ → ℂ) ↦
      -Complex.I *
        ∫ z in Metric.ball (0 : ℂ) 1, starRingEnd ℂ (ψ z) * fderiv ℝ ψ z (Complex.I * z) :=
  rfl

/-- Evaluation of `becAngularMomentum`. -/
@[simp]
theorem becAngularMomentum_apply (ψ : ℂ → ℂ) :
    becAngularMomentum ψ =
      -Complex.I *
        ∫ z in Metric.ball (0 : ℂ) 1, starRingEnd ℂ (ψ z) * fderiv ℝ ψ z (Complex.I * z) :=
  rfl

/-- Standard Gross–Pitaevskii energy functional
`E = \frac{1}{2} \int_{B_1(0)} [|\nabla \psi|^2 + \frac{1}{2\xi^2}(|\psi|^2 - 1)^2] \, d\mathbf{a}`
on the unit disk, normalized so the bulk condensate density `|\psi|^2 = 1` has zero potential
energy. -/
@[expose] def becEnergy (ξ : ℝ) (ψ : ℂ → ℂ) : ℝ :=
  (1 / 2) * ∫ z in Metric.ball (0 : ℂ) 1,
    (‖fderiv ℝ ψ z 1‖ ^ 2 + ‖fderiv ℝ ψ z Complex.I‖ ^ 2 +
      (1 / (2 * ξ ^ 2)) * (Complex.normSq (ψ z) - 1) ^ 2)

/-- Unapplied definition of `becEnergy`. -/
theorem becEnergy_def :
    becEnergy = fun (ξ : ℝ) (ψ : ℂ → ℂ) ↦
      (1 / 2) * ∫ z in Metric.ball (0 : ℂ) 1,
        (‖fderiv ℝ ψ z 1‖ ^ 2 + ‖fderiv ℝ ψ z Complex.I‖ ^ 2 +
          (1 / (2 * ξ ^ 2)) * (Complex.normSq (ψ z) - 1) ^ 2) :=
  rfl

/-- Evaluation of `becEnergy`. -/
@[simp]
theorem becEnergy_apply (ξ : ℝ) (ψ : ℂ → ℂ) :
    becEnergy ξ ψ =
      (1 / 2) * ∫ z in Metric.ball (0 : ℂ) 1,
        (‖fderiv ℝ ψ z 1‖ ^ 2 + ‖fderiv ℝ ψ z Complex.I‖ ^ 2 +
          (1 / (2 * ξ ^ 2)) * (Complex.normSq (ψ z) - 1) ^ 2) :=
  rfl

/-- The energy diagnostic expression
`E_{\mathrm{paper}} = \frac{1}{2} \int_{B_1(0)} [|\nabla \psi|^2 +`
`\frac{1}{2\xi^2}(|\psi|^2 + 1)^2] \, d\mathbf{a}` written in `\label{eq:energy}`. -/
@[expose] def becEnergyPaper (ξ : ℝ) (ψ : ℂ → ℂ) : ℝ :=
  (1 / 2) * ∫ z in Metric.ball (0 : ℂ) 1,
    (‖fderiv ℝ ψ z 1‖ ^ 2 + ‖fderiv ℝ ψ z Complex.I‖ ^ 2 +
      (1 / (2 * ξ ^ 2)) * (Complex.normSq (ψ z) + 1) ^ 2)

/-- Unapplied definition of `becEnergyPaper`. -/
theorem becEnergyPaper_def :
    becEnergyPaper = fun (ξ : ℝ) (ψ : ℂ → ℂ) ↦
      (1 / 2) * ∫ z in Metric.ball (0 : ℂ) 1,
        (‖fderiv ℝ ψ z 1‖ ^ 2 + ‖fderiv ℝ ψ z Complex.I‖ ^ 2 +
          (1 / (2 * ξ ^ 2)) * (Complex.normSq (ψ z) + 1) ^ 2) :=
  rfl

/-- Evaluation of `becEnergyPaper`. -/
@[simp]
theorem becEnergyPaper_apply (ξ : ℝ) (ψ : ℂ → ℂ) :
    becEnergyPaper ξ ψ =
      (1 / 2) * ∫ z in Metric.ball (0 : ℂ) 1,
        (‖fderiv ℝ ψ z 1‖ ^ 2 + ‖fderiv ℝ ψ z Complex.I‖ ^ 2 +
          (1 / (2 * ξ ^ 2)) * (Complex.normSq (ψ z) + 1) ^ 2) :=
  rfl

/-- Total condensate mass is nonnegative. -/
theorem becMass_nonneg (ψ : ℂ → ℂ) : 0 ≤ becMass ψ :=
  MeasureTheory.integral_nonneg fun z ↦ Complex.normSq_nonneg (ψ z)

/-- The exact nonlinear operator-splitting substep preserves total condensate mass. -/
theorem becMass_gpeNonlinearStep (ξ dt : ℝ) (ψ : ℂ → ℂ) :
    becMass (fun z ↦ gpeNonlinearStep ξ dt (ψ z)) = becMass ψ := by
  simp only [becMass_apply, normSq_gpeNonlinearStep]

/-- The standard Gross–Pitaevskii energy `becEnergy` is nonnegative. -/
theorem becEnergy_nonneg (ξ : ℝ) (ψ : ℂ → ℂ) : 0 ≤ becEnergy ξ ψ := by
  rw [becEnergy_apply]
  exact mul_nonneg (by positivity) (MeasureTheory.integral_nonneg fun z ↦ by positivity)

/-- `becEnergyPaper` (`\label{eq:energy}`) and `becEnergy` differ by the conserved mass multiple
`\xi^{-2} n_{\mathrm{tot}}`. -/
theorem becEnergyPaper_sub_becEnergy {ξ : ℝ} {ψ : ℂ → ℂ}
    (hE : IntegrableOn
      (fun z ↦ ‖fderiv ℝ ψ z 1‖ ^ 2 + ‖fderiv ℝ ψ z Complex.I‖ ^ 2 +
        (1 / (2 * ξ ^ 2)) * (Complex.normSq (ψ z) - 1) ^ 2)
      (Metric.ball (0 : ℂ) 1))
    (hM : IntegrableOn (fun z ↦ Complex.normSq (ψ z)) (Metric.ball (0 : ℂ) 1)) :
    becEnergyPaper ξ ψ - becEnergy ξ ψ = (1 / ξ ^ 2) * becMass ψ := by
  have hdiff_pt : ∀ z : ℂ,
      (‖fderiv ℝ ψ z 1‖ ^ 2 + ‖fderiv ℝ ψ z Complex.I‖ ^ 2 +
        (1 / (2 * ξ ^ 2)) * (Complex.normSq (ψ z) + 1) ^ 2) -
      (‖fderiv ℝ ψ z 1‖ ^ 2 + ‖fderiv ℝ ψ z Complex.I‖ ^ 2 +
        (1 / (2 * ξ ^ 2)) * (Complex.normSq (ψ z) - 1) ^ 2) =
      (2 / ξ ^ 2) * Complex.normSq (ψ z) := by
    intro z
    ring
  have hEP : IntegrableOn
      (fun z ↦ ‖fderiv ℝ ψ z 1‖ ^ 2 + ‖fderiv ℝ ψ z Complex.I‖ ^ 2 +
        (1 / (2 * ξ ^ 2)) * (Complex.normSq (ψ z) + 1) ^ 2)
      (Metric.ball (0 : ℂ) 1) := by
    have hsum : IntegrableOn
        (fun z ↦ (‖fderiv ℝ ψ z 1‖ ^ 2 + ‖fderiv ℝ ψ z Complex.I‖ ^ 2 +
          (1 / (2 * ξ ^ 2)) * (Complex.normSq (ψ z) - 1) ^ 2) +
          (2 / ξ ^ 2) * Complex.normSq (ψ z))
        (Metric.ball (0 : ℂ) 1) :=
      hE.add (hM.const_mul (2 / ξ ^ 2))
    refine hsum.congr_fun (fun z _ ↦ ?_) measurableSet_ball
    linarith [hdiff_pt z]
  rw [becEnergyPaper_apply, becEnergy_apply, ← mul_sub, ← MeasureTheory.integral_sub hEP hE]
  simp_rw [hdiff_pt, MeasureTheory.integral_const_mul, ← becMass_apply]
  ring

private theorem hasFDerivAt_radial_ofReal {f f' : ℝ → ℝ} {z : ℂ} (hz : z ≠ 0)
    (hf : HasDerivAt f (f' ‖z‖) ‖z‖) :
    HasFDerivAt (fun w : ℂ ↦ (f ‖w‖ : ℂ))
      (Complex.ofRealCLM.comp ((f' ‖z‖) • (‖z‖⁻¹ • innerSL ℝ z))) z := by
  have hnorm : HasFDerivAt (fun w : ℂ ↦ ‖w‖) (‖z‖⁻¹ • innerSL ℝ z) z :=
    TauCeti.hasFDerivAt_norm_of_ne hz
  have hcomp : HasFDerivAt (f ∘ fun w : ℂ ↦ ‖w‖) ((f' ‖z‖) • (‖z‖⁻¹ • innerSL ℝ z)) z :=
    hf.comp_hasFDerivAt z hnorm
  exact Complex.ofRealCLM.hasFDerivAt.comp z hcomp

private theorem hasFDerivAt_pow_real (n : ℕ) (z : ℂ) :
    HasFDerivAt (fun w : ℂ ↦ w ^ n)
      (((n : ℂ) * z ^ (n - 1)) • ContinuousLinearMap.id ℝ ℂ) z := by
  simpa using (hasFDerivAt_id z).pow n

/-- For any radial-azimuthal mode `\psi(z) = f(|z|) z^n` (`n \in \mathbb{N}`), the azimuthal
derivative `\partial_\theta \psi(z) = D\psi(z)(i z)` satisfies
`\partial_\theta \psi(z) = i n \psi(z)` at every `z \neq 0`. -/
theorem fderiv_radial_mul_pow_I_mul {f f' : ℝ → ℝ} {z : ℂ} (hz : z ≠ 0)
    (hf : HasDerivAt f (f' ‖z‖) ‖z‖) (n : ℕ) :
    fderiv ℝ (fun w : ℂ ↦ (f ‖w‖ : ℂ) * w ^ n) z (Complex.I * z) =
      Complex.I * (n : ℂ) * ((f ‖z‖ : ℂ) * z ^ n) := by
  have hrad := hasFDerivAt_radial_ofReal hz hf
  have hpow := hasFDerivAt_pow_real n z
  have hprod :
      HasFDerivAt (fun w : ℂ ↦ (f ‖w‖ : ℂ) * w ^ n)
        ((f ‖z‖ : ℂ) • (((n : ℂ) * z ^ (n - 1)) • ContinuousLinearMap.id ℝ ℂ) +
          z ^ n • Complex.ofRealCLM.comp ((f' ‖z‖) • (‖z‖⁻¹ • innerSL ℝ z))) z :=
    hrad.mul hpow
  rw [hprod.fderiv]
  have hinner : inner ℝ z (Complex.I * z) = 0 := by
    rw [Complex.inner]
    have hmul : Complex.I * z * starRingEnd ℂ z = Complex.I * (Complex.normSq z : ℂ) := by
      calc
        Complex.I * z * starRingEnd ℂ z = Complex.I * (z * starRingEnd ℂ z) := by ring
        _ = Complex.I * (Complex.normSq z : ℂ) := by rw [Complex.mul_conj]
    rw [hmul, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im]
    ring
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    hinner, smul_zero, map_zero, ContinuousLinearMap.id_apply]
  cases n with
  | zero => simp
  | succ m =>
    simp only [Nat.add_sub_cancel, pow_succ]
    ring

/-- Any radial-azimuthal eigenmode `\psi(z) = f(|z|) z^n` (`n \in \mathbb{N}`) has quantized
total angular momentum `L = n \, n_{\mathrm{tot}}`. -/
theorem becAngularMomentum_azimuthalMode {f f' : ℝ → ℝ}
    (hf : ∀ r : ℝ, 0 < r → HasDerivAt f (f' r) r) (n : ℕ) :
    becAngularMomentum (fun w : ℂ ↦ (f ‖w‖ : ℂ) * w ^ n) =
      (n : ℂ) * (becMass (fun w : ℂ ↦ (f ‖w‖ : ℂ) * w ^ n) : ℂ) := by
  set ψ : ℂ → ℂ := fun w ↦ (f ‖w‖ : ℂ) * w ^ n
  have hae :
      (fun z ↦ starRingEnd ℂ (ψ z) * fderiv ℝ ψ z (Complex.I * z)) =ᵐ[volume.restrict
        (Metric.ball (0 : ℂ) 1)]
      (fun z ↦ Complex.I * (n : ℂ) * (Complex.normSq (ψ z) : ℂ)) := by
    have hcompl : ({(0 : ℂ)}ᶜ : Set ℂ) ∈ ae (volume.restrict (Metric.ball (0 : ℂ) 1)) := by
      rw [mem_ae_iff, compl_compl]
      exact le_antisymm
        (le_trans (Measure.restrict_le_self _) (measure_singleton (0 : ℂ)).le) bot_le
    filter_upwards [hcompl] with z hz
    have hz0 : z ≠ 0 := by simpa using hz
    have hfz : HasDerivAt f (f' ‖z‖) ‖z‖ := hf ‖z‖ (norm_pos_iff.mpr hz0)
    dsimp [ψ]
    rw [fderiv_radial_mul_pow_I_mul hz0 hfz n]
    calc
      starRingEnd ℂ ((f ‖z‖ : ℂ) * z ^ n) * (Complex.I * (n : ℂ) * ((f ‖z‖ : ℂ) * z ^ n)) =
          Complex.I * (n : ℂ) * (((f ‖z‖ : ℂ) * z ^ n) * starRingEnd ℂ ((f ‖z‖ : ℂ) * z ^ n)) := by
        ring
      _ = Complex.I * (n : ℂ) * (Complex.normSq ((f ‖z‖ : ℂ) * z ^ n) : ℂ) := by
        rw [Complex.mul_conj]
  have hint_real :
      (∫ a : ℂ in Metric.ball (0 : ℂ) 1, (Complex.normSq (ψ a) : ℂ)) = (becMass ψ : ℂ) := by
    simpa [becMass_apply] using
      (integral_ofReal (𝕜 := ℂ) (μ := volume.restrict (Metric.ball (0 : ℂ) 1))
        (f := fun a ↦ Complex.normSq (ψ a)))
  rw [becAngularMomentum_apply, MeasureTheory.integral_congr_ae hae,
    MeasureTheory.integral_const_mul, hint_real]
  calc
    -Complex.I * (Complex.I * (n : ℂ) * (becMass ψ : ℂ)) =
        (-(Complex.I * Complex.I)) * (n : ℂ) * (becMass ψ : ℂ) := by ring
    _ = (n : ℂ) * (becMass ψ : ℂ) := by rw [Complex.I_mul_I]; ring

end Papers.arxiv_2210_09736
