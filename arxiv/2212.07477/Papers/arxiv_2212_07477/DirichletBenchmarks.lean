module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nadim Saad, Gaurav Gupta, Shima Alizadeh,
   Danielle C. Maddix, "Guiding continuous operator learning through Physics-based boundary
   constraints", arXiv:2212.07477 (v2), https://arxiv.org/abs/2212.07477. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_07477.BoundaryOperators
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Real.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Analytical Dirichlet PDE Benchmarks for BOON

Formalization under standard Lean axioms of the three Dirichlet-type partial differential
equation benchmarks from Section 4.1 (`src/experiments.tex`) and Appendices D.1–D.3
(`src/appendix.tex`) of Saad, Gupta, Alizadeh, and Maddix (`arXiv:2212.07477v2`).

## Main declarations

- **1D Stokes' Second Problem** (`stokesWaveNumber`, `stokesExact`, `stokesExact_ic`,
  `stokesExact_bc`, `stokesExact_abs_le`, `stokesExact_pde`,
  `stokesExact_satisfiesDirichletBC`, `stokesExact_isBVPSolution`): oscillatory Stokes boundary
  layer solution on $y \in [0, 1]$, $t \ge 0$ with $k = \sqrt{\omega / (2\nu)}$, directly
  verified against `SatisfiesDirichletBC` and `IsBVPSolution`.
- **1D Viscous Burgers' Equation** (`burgersRiemannIC`, `burgersShockSpeed`, `burgersExact`,
  `burgers_rankineHugoniot`, `burgersExact_pde`, `burgersExact_left_bc`,
  `burgersExact_right_bc`, `burgersExact_strict_ordering`, `burgersExact_tendsto_riemannIC_left`,
  `burgersExact_tendsto_riemannIC_right`, `burgersExact_isBVPSolution`): Rankine–Hugoniot shock
  speed, traveling-wave shock profile, strict shock ordering, vanishing-viscosity convergence to
  the Riemann initial datum, and BVP verification via `domainBoundary_Icc_eq_pair`.
- **2D Navier–Stokes Lid-Driven Cavity Flow** (`vorticity2D`, `lidCavity_vorticity_bcs`,
  `IsLidCavityDirichletBC`, `IsLidCavityDirichletBC.vorticity_bcs`,
  `isLidCavityDirichletBC_witness`, `navierStokes_vorticity_transport`, `taylorGreenU1`,
  `taylorGreenU2`, `taylorGreenP`, `taylorGreen_vorticity`, `taylorGreen_div_zero`,
  `taylorGreen_momentum_x`, `taylorGreen_momentum_y`, `taylorGreen_vorticity_pde`,
  `taylorGreen_vorticity_transport_via_navierStokes`): scalar $z$-vorticity boundary reduction on
  the open cavity walls, classical vorticity transport equation derived by eliminating pressure
  via Clairaut's mixed-derivative symmetry, and the Taylor–Green decaying vortex satisfying
  incompressibility, both momentum PDEs, and `navierStokes_vorticity_transport`.

## Source correspondence

- Sec. 4.1.1 and App. D.1 (1D Stokes' second problem).
- Sec. 4.1.2 and App. D.2.1 (1D viscous Burgers' equation with Dirichlet BCs).
- Sec. 4.1.3 and App. D.3 (2D Navier–Stokes lid-driven cavity flow).
-/

public section

noncomputable section

namespace Papers.arxiv_2212_07477

open Filter Real Set
open scoped Topology

private lemma iteratedDeriv_two_apply (f : ℝ → ℝ) (x : ℝ) :
    iteratedDeriv 2 f x = deriv (deriv f) x := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]

private lemma hasDerivAt_const_mul_id (c x : ℝ) : HasDerivAt (fun t ↦ c * t) c x := by
  simpa using (hasDerivAt_id x).const_mul c

/-! ### 1. 1D Stokes' Second Problem -/

/-- Wavenumber $k = \sqrt{\omega / (2\nu)}$ for Stokes' second problem. -/
def stokesWaveNumber (ω ν : ℝ) : ℝ := Real.sqrt (ω / (2 * ν))

/-- Unfolding lemma for `stokesWaveNumber`. -/
theorem stokesWaveNumber_def (ω ν : ℝ) :
    stokesWaveNumber ω ν = Real.sqrt (ω / (2 * ν)) := by rfl

private lemma two_mul_nu_mul_stokesWaveNumber_sq {ω ν : ℝ} (hν : 0 < ν) (hω : 0 ≤ ω) :
    2 * ν * stokesWaveNumber ω ν ^ 2 = ω := by
  rw [stokesWaveNumber_def, Real.sq_sqrt (div_nonneg hω (by positivity))]
  have hne : 2 * ν ≠ 0 := by positivity
  field_simp

/-- Exact analytical solution $u(y, t) = U e^{-k y} \cos(k y - \omega t)$ to Stokes' second
problem, where $k = \sqrt{\omega / (2\nu)}$. -/
def stokesExact (U ν ω y t : ℝ) : ℝ :=
  U * Real.exp (-stokesWaveNumber ω ν * y) * Real.cos (stokesWaveNumber ω ν * y - ω * t)

/-- Unfolding lemma for `stokesExact`. -/
theorem stokesExact_def (U ν ω y t : ℝ) :
    stokesExact U ν ω y t =
      U * Real.exp (-stokesWaveNumber ω ν * y) * Real.cos (stokesWaveNumber ω ν * y - ω * t) := by
  rfl

/-- Initial condition for Stokes' second problem at $t = 0$. -/
theorem stokesExact_ic (U ν ω y : ℝ) (_hν : 0 < ν) (_hω : 0 ≤ ω) :
    stokesExact U ν ω y 0 =
      U * Real.exp (-stokesWaveNumber ω ν * y) * Real.cos (stokesWaveNumber ω ν * y) := by
  simp [stokesExact_def]

/-- Oscillating plate Dirichlet boundary condition at $y = 0$ for Stokes' second problem. -/
theorem stokesExact_bc (U ν ω t : ℝ) (_hν : 0 < ν) (_hω : 0 ≤ ω) :
    stokesExact U ν ω 0 t = U * Real.cos (ω * t) := by
  simp [stokesExact_def, Real.cos_neg]

/-- Amplitude bound $|u(y, t)| \le |U|$ for Stokes' second problem on $y \ge 0$. -/
theorem stokesExact_abs_le {U ν ω y t : ℝ} (_hν : 0 < ν) (_hω : 0 ≤ ω) (hy : 0 ≤ y) :
    |stokesExact U ν ω y t| ≤ |U| := by
  rw [stokesExact_def, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
  have hexp : Real.exp (-stokesWaveNumber ω ν * y) ≤ 1 := Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Real.sqrt_nonneg _)) hy)
  calc |U| * Real.exp (-stokesWaveNumber ω ν * y) *
        |Real.cos (stokesWaveNumber ω ν * y - ω * t)| ≤ |U| * 1 * 1 := by
        gcongr; exact Real.abs_cos_le_one _
    _ = |U| := by ring

private lemma hasDerivAt_stokesExact_t (U ν ω y t : ℝ) :
    HasDerivAt (fun τ ↦ stokesExact U ν ω y τ)
      (U * ω * Real.exp (-stokesWaveNumber ω ν * y) *
        Real.sin (stokesWaveNumber ω ν * y - ω * t)) t := by
  let k := stokesWaveNumber ω ν
  exact (((hasDerivAt_const t (k * y)).fun_sub
    (hasDerivAt_const_mul_id ω t)).cos.const_mul (U * Real.exp (-k * y))).congr_of_eventuallyEq
    (Eventually.of_forall fun τ ↦ by simp [stokesExact_def, k, mul_assoc])
    |>.congr_deriv (by ring)

private lemma hasDerivAt_stokesExact_y (U ν ω t y : ℝ) :
    HasDerivAt (fun η ↦ stokesExact U ν ω η t)
      (-U * stokesWaveNumber ω ν * Real.exp (-stokesWaveNumber ω ν * y) *
        (Real.cos (stokesWaveNumber ω ν * y - ω * t) +
          Real.sin (stokesWaveNumber ω ν * y - ω * t))) y := by
  let k := stokesWaveNumber ω ν
  exact (((hasDerivAt_const_mul_id (-k) y).exp.fun_mul
    ((hasDerivAt_const_mul_id k y).fun_sub (hasDerivAt_const y (ω * t))).cos).const_mul
    U).congr_of_eventuallyEq
    (Eventually.of_forall fun η ↦ by simp [stokesExact_def, k, mul_assoc])
    |>.congr_deriv (by ring)

private lemma hasDerivAt_stokesExact_yy (U ν ω t y : ℝ) :
    HasDerivAt
      (fun η ↦ -U * stokesWaveNumber ω ν * Real.exp (-stokesWaveNumber ω ν * η) *
        (Real.cos (stokesWaveNumber ω ν * η - ω * t) +
          Real.sin (stokesWaveNumber ω ν * η - ω * t)))
      (2 * U * stokesWaveNumber ω ν ^ 2 * Real.exp (-stokesWaveNumber ω ν * y) *
        Real.sin (stokesWaveNumber ω ν * y - ω * t)) y := by
  let k := stokesWaveNumber ω ν
  have harg := (hasDerivAt_const_mul_id k y).fun_sub (hasDerivAt_const y (ω * t))
  exact (((hasDerivAt_const_mul_id (-k) y).exp.fun_mul
    (harg.cos.fun_add harg.sin)).const_mul (-U * k)).congr_of_eventuallyEq
    (Eventually.of_forall fun η ↦ by simp [k]; ring) |>.congr_deriv (by ring)

/-- Stokes' second problem PDE: $u_t = \nu u_{yy}$ for $\nu > 0$ and $\omega \ge 0$. -/
theorem stokesExact_pde (U ν ω y t : ℝ) (hν : 0 < ν) (hω : 0 ≤ ω) :
    deriv (fun τ ↦ stokesExact U ν ω y τ) t =
      ν * iteratedDeriv 2 (fun η ↦ stokesExact U ν ω η t) y := by
  have hyy : iteratedDeriv 2 (fun η ↦ stokesExact U ν ω η t) y =
      2 * U * stokesWaveNumber ω ν ^ 2 * Real.exp (-stokesWaveNumber ω ν * y) *
        Real.sin (stokesWaveNumber ω ν * y - ω * t) := by
    rw [iteratedDeriv_two_apply, show deriv (fun η ↦ stokesExact U ν ω η t) =
      fun η ↦ -U * stokesWaveNumber ω ν * Real.exp (-stokesWaveNumber ω ν * η) *
        (Real.cos (stokesWaveNumber ω ν * η - ω * t) +
          Real.sin (stokesWaveNumber ω ν * η - ω * t)) from
      funext fun η ↦ (hasDerivAt_stokesExact_y U ν ω t η).deriv]
    exact (hasDerivAt_stokesExact_yy U ν ω t y).deriv
  rw [(hasDerivAt_stokesExact_t U ν ω y t).deriv, hyy]
  have hk2 := two_mul_nu_mul_stokesWaveNumber_sq hν hω
  calc U * ω * Real.exp (-stokesWaveNumber ω ν * y) *
        Real.sin (stokesWaveNumber ω ν * y - ω * t)
      = U * (2 * ν * stokesWaveNumber ω ν ^ 2) * Real.exp (-stokesWaveNumber ω ν * y) *
          Real.sin (stokesWaveNumber ω ν * y - ω * t) := by rw [hk2]
    _ = _ := by ring

/-- `stokesExact` satisfies `SatisfiesDirichletBC` on $\{0\}$ with
boundary datum $\alpha_{\mathrm{D}}(y, t) = U \cos(\omega t)$. -/
theorem stokesExact_satisfiesDirichletBC (U ν ω : ℝ) (hν : 0 < ν) (hω : 0 ≤ ω) :
    SatisfiesDirichletBC {0} (fun _ t ↦ U * Real.cos (ω * t)) (stokesExact U ν ω) := by
  rw [satisfiesDirichletBC_iff]
  rintro y hy t _
  rw [Set.mem_singleton_iff.mp hy, stokesExact_bc U ν ω t hν hω]

/-- `stokesExact` solves `IsBVPSolution` on $[0, 1]$ for $\nu > 0$ and $\omega \ge 0$, with
PDE residual $u_t - \nu u_{yy}$, initial condition `stokesExact_ic`, and Dirichlet boundary
residual matching $U \cos(\omega t)$ at $y = 0$ and `stokesExact U ν ω 1 t` at $y = 1$. -/
theorem stokesExact_isBVPSolution (U ν ω : ℝ) (hν : 0 < ν) (hω : 0 ≤ ω) :
    IsBVPSolution (Set.Icc (0 : ℝ) 1)
      (fun u y t ↦ deriv (fun τ ↦ u y τ) t - ν * iteratedDeriv 2 (fun η ↦ u η t) y)
      (fun y ↦ U * Real.exp (-stokesWaveNumber ω ν * y) * Real.cos (stokesWaveNumber ω ν * y))
      (dirichletResidual fun y t ↦ if y = 0 then U * Real.cos (ω * t) else stokesExact U ν ω 1 t)
      (stokesExact U ν ω) := by
  rw [isBVPSolution_def]
  refine ⟨fun y _ t _ ↦ ?_, fun y _ ↦ stokesExact_ic U ν ω y hν hω, fun y hy t _ ↦ ?_⟩
  · rw [sub_eq_zero, stokesExact_pde U ν ω y t hν hω]
  · rw [domainBoundary_Icc_eq_pair zero_le_one] at hy
    rw [dirichletResidual_eq_zero_iff]
    rcases hy with rfl | rfl <;> simp [stokesExact_bc U ν ω t hν hω]

/-! ### 2. 1D Viscous Burgers' Equation -/

/-- Piecewise constant Riemann initial condition for the 1D viscous Burgers' equation. -/
def burgersRiemannIC (uL uR x : ℝ) : ℝ := if x ≤ 1 / 2 then uL else uR

/-- Unfolding lemma for `burgersRiemannIC`. -/
theorem burgersRiemannIC_def (uL uR x : ℝ) :
    burgersRiemannIC uL uR x = if x ≤ 1 / 2 then uL else uR := by rfl

/-- Rankine–Hugoniot shock speed $s = (u_L + u_R) / 2$ for the quadratic flux $f(u) = u^2 / 2$. -/
def burgersShockSpeed (uL uR : ℝ) : ℝ := (uL + uR) / 2

/-- Unfolding lemma for `burgersShockSpeed`. -/
theorem burgersShockSpeed_def (uL uR : ℝ) :
    burgersShockSpeed uL uR = (uL + uR) / 2 := by rfl

/-- Rankine–Hugoniot jump condition $(f(u_L) - f(u_R)) / (u_L - u_R) = s$ for $f(u) = u^2 / 2$. -/
theorem burgers_rankineHugoniot (uL uR : ℝ) (hu : uL ≠ uR) :
    (uL ^ 2 / 2 - uR ^ 2 / 2) / (uL - uR) = burgersShockSpeed uL uR := by
  have hne : uL - uR ≠ 0 := sub_ne_zero.mpr hu
  rw [burgersShockSpeed_def]; field_simp; ring

/-- Traveling-wave viscous shock profile solving the 1D viscous Burgers' equation. -/
def burgersExact (uL uR ν x t : ℝ) : ℝ :=
  (uL + uR) / 2 -
    (uL - uR) / 2 *
      Real.tanh (((x - 1 / 2 - burgersShockSpeed uL uR * t) * (uL - uR)) / (4 * ν))

/-- Unfolding lemma for `burgersExact`. -/
theorem burgersExact_def (uL uR ν x t : ℝ) :
    burgersExact uL uR ν x t =
      (uL + uR) / 2 -
        (uL - uR) / 2 *
          Real.tanh (((x - 1 / 2 - burgersShockSpeed uL uR * t) * (uL - uR)) / (4 * ν)) := by
  rfl

private lemma hasDerivAt_tanh_custom (z : ℝ) :
    HasDerivAt Real.tanh (1 - Real.tanh z ^ 2) z := by
  have hneg : HasDerivAt (fun w ↦ Real.exp (-w)) (-Real.exp (-z)) z :=
    ((hasDerivAt_id z).neg.exp).congr_deriv (by simp)
  have hdiv := ((Real.hasDerivAt_exp z).fun_sub hneg).fun_div
    ((Real.hasDerivAt_exp z).fun_add hneg) (by positivity)
  have hfun : (fun w ↦ (Real.exp w - Real.exp (-w)) / (Real.exp w + Real.exp (-w))) =
      Real.tanh := by
    ext w; rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]; field_simp
  rw [hfun] at hdiv
  refine hdiv.congr_deriv ?_
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
  field_simp; ring

private def burgersPhase (uL uR ν x t : ℝ) : ℝ :=
  ((x - 1 / 2 - burgersShockSpeed uL uR * t) * (uL - uR)) / (4 * ν)

private lemma hasDerivAt_burgersPhase_t (uL uR ν x t : ℝ) :
    HasDerivAt (fun τ ↦ burgersPhase uL uR ν x τ)
      (-burgersShockSpeed uL uR * (uL - uR) / (4 * ν)) t := by
  have h1 := ((hasDerivAt_const t (x - 1 / 2)).fun_sub
    (hasDerivAt_const_mul_id (burgersShockSpeed uL uR) t)).mul_const (uL - uR)
    |>.div_const (4 * ν)
  exact (h1.congr_of_eventuallyEq
    (Eventually.of_forall fun τ ↦ by simp [burgersPhase])).congr_deriv (by ring)

private lemma hasDerivAt_burgersPhase_x (uL uR ν t x : ℝ) :
    HasDerivAt (fun ξ ↦ burgersPhase uL uR ν ξ t) ((uL - uR) / (4 * ν)) x := by
  have h1 := (((hasDerivAt_id x).fun_sub (hasDerivAt_const x (1 / 2))).fun_sub
    (hasDerivAt_const x (burgersShockSpeed uL uR * t))).mul_const (uL - uR) |>.div_const (4 * ν)
  exact (h1.congr_of_eventuallyEq
    (Eventually.of_forall fun ξ ↦ by simp [burgersPhase])).congr_deriv (by ring)

private lemma hasDerivAt_burgersExact_t (uL uR ν x t : ℝ) (hν : 0 < ν) :
    HasDerivAt (fun τ ↦ burgersExact uL uR ν x τ)
      ((uL - uR) ^ 2 * burgersShockSpeed uL uR / (8 * ν) *
        (1 - Real.tanh (burgersPhase uL uR ν x t) ^ 2)) t := by
  have htanh := (hasDerivAt_tanh_custom (burgersPhase uL uR ν x t)).comp t
    (hasDerivAt_burgersPhase_t uL uR ν x t)
  have hsub := (hasDerivAt_const t ((uL + uR) / 2)).fun_sub (htanh.const_mul ((uL - uR) / 2))
  refine (hsub.congr_of_eventuallyEq
    (Eventually.of_forall fun τ ↦ by simp [burgersExact_def, burgersPhase])).congr_deriv ?_
  have hne : ν ≠ 0 := hν.ne'; field_simp; ring

private lemma hasDerivAt_burgersExact_x (uL uR ν t x : ℝ) (hν : 0 < ν) :
    HasDerivAt (fun ξ ↦ burgersExact uL uR ν ξ t)
      (-(uL - uR) ^ 2 / (8 * ν) * (1 - Real.tanh (burgersPhase uL uR ν x t) ^ 2)) x := by
  have htanh := (hasDerivAt_tanh_custom (burgersPhase uL uR ν x t)).comp x
    (hasDerivAt_burgersPhase_x uL uR ν t x)
  have hsub := (hasDerivAt_const x ((uL + uR) / 2)).fun_sub (htanh.const_mul ((uL - uR) / 2))
  refine (hsub.congr_of_eventuallyEq
    (Eventually.of_forall fun ξ ↦ by simp [burgersExact_def, burgersPhase])).congr_deriv ?_
  have hne : ν ≠ 0 := hν.ne'; field_simp; ring

private lemma hasDerivAt_burgersExact_xx (uL uR ν t x : ℝ) (hν : 0 < ν) :
    HasDerivAt
      (fun ξ ↦ -(uL - uR) ^ 2 / (8 * ν) * (1 - Real.tanh (burgersPhase uL uR ν ξ t) ^ 2))
      ((uL - uR) ^ 3 / (16 * ν ^ 2) * Real.tanh (burgersPhase uL uR ν x t) *
        (1 - Real.tanh (burgersPhase uL uR ν x t) ^ 2)) x := by
  have htanh := (hasDerivAt_tanh_custom (burgersPhase uL uR ν x t)).comp x
    (hasDerivAt_burgersPhase_x uL uR ν t x)
  have hone := ((hasDerivAt_const x 1).fun_sub (htanh.fun_pow 2)).const_mul
    (-(uL - uR) ^ 2 / (8 * ν))
  refine (hone.congr_of_eventuallyEq
    (Eventually.of_forall fun ξ ↦ by simp [burgersPhase])).congr_deriv ?_
  dsimp only [Function.comp_apply]
  have hne : ν ≠ 0 := hν.ne'; field_simp; ring

/-- The traveling-wave profile solves the 1D viscous Burgers' equation
$u_t + u u_x = \nu u_{xx}$ for every $\nu > 0$. -/
theorem burgersExact_pde (uL uR ν x t : ℝ) (hν : 0 < ν) :
    deriv (fun τ ↦ burgersExact uL uR ν x τ) t +
      burgersExact uL uR ν x t * deriv (fun ξ ↦ burgersExact uL uR ν ξ t) x =
      ν * iteratedDeriv 2 (fun ξ ↦ burgersExact uL uR ν ξ t) x := by
  have hxx : iteratedDeriv 2 (fun ξ ↦ burgersExact uL uR ν ξ t) x =
      (uL - uR) ^ 3 / (16 * ν ^ 2) * Real.tanh (burgersPhase uL uR ν x t) *
        (1 - Real.tanh (burgersPhase uL uR ν x t) ^ 2) := by
    rw [iteratedDeriv_two_apply, show deriv (fun ξ ↦ burgersExact uL uR ν ξ t) =
      fun ξ ↦ -(uL - uR) ^ 2 / (8 * ν) * (1 - Real.tanh (burgersPhase uL uR ν ξ t) ^ 2) from
      funext fun ξ ↦ (hasDerivAt_burgersExact_x uL uR ν t ξ hν).deriv]
    exact (hasDerivAt_burgersExact_xx uL uR ν t x hν).deriv
  rw [(hasDerivAt_burgersExact_t uL uR ν x t hν).deriv,
    (hasDerivAt_burgersExact_x uL uR ν t x hν).deriv, hxx]
  rw [burgersExact_def, burgersShockSpeed_def]
  change (uL - uR) ^ 2 * ((uL + uR) / 2) / (8 * ν) *
      (1 - Real.tanh (burgersPhase uL uR ν x t) ^ 2) +
    ((uL + uR) / 2 - (uL - uR) / 2 * Real.tanh (burgersPhase uL uR ν x t)) *
      (-(uL - uR) ^ 2 / (8 * ν) * (1 - Real.tanh (burgersPhase uL uR ν x t) ^ 2)) =
    ν * ((uL - uR) ^ 3 / (16 * ν ^ 2) * Real.tanh (burgersPhase uL uR ν x t) *
      (1 - Real.tanh (burgersPhase uL uR ν x t) ^ 2))
  have hne : ν ≠ 0 := hν.ne'; field_simp; ring

/-- Explicit simplified boundary trace at $x = 0$ for the Burgers traveling-wave profile. -/
theorem burgersExact_left_bc (uL uR ν t : ℝ) (_hν : 0 < ν) :
    burgersExact uL uR ν 0 t =
      (uL + uR) / 2 +
        (uL - uR) / 2 *
          Real.tanh (((1 / 2 + burgersShockSpeed uL uR * t) * (uL - uR)) / (4 * ν)) := by
  rw [burgersExact_def, show (((0 - 1 / 2 - burgersShockSpeed uL uR * t) * (uL - uR)) / (4 * ν)) =
    -(((1 / 2 + burgersShockSpeed uL uR * t) * (uL - uR)) / (4 * ν)) by ring, Real.tanh_neg]
  ring

/-- Explicit simplified boundary trace at $x = 1$ for the Burgers traveling-wave profile. -/
theorem burgersExact_right_bc (uL uR ν t : ℝ) (_hν : 0 < ν) :
    burgersExact uL uR ν 1 t =
      (uL + uR) / 2 -
        (uL - uR) / 2 *
          Real.tanh (((1 / 2 - burgersShockSpeed uL uR * t) * (uL - uR)) / (4 * ν)) := by
  rw [burgersExact_def, show (((1 - 1 / 2 - burgersShockSpeed uL uR * t) * (uL - uR)) / (4 * ν)) =
    (((1 / 2 - burgersShockSpeed uL uR * t) * (uL - uR)) / (4 * ν)) by ring]

/-- `burgersExact` solves the viscous Burgers boundary value problem `IsBVPSolution` on $[0, 1]$
with time-varying boundary traces `burgersExact_left_bc` at $x = 0$ and `burgersExact_right_bc` at
$x = 1$ along `domainBoundary (Set.Icc 0 1) = {0, 1}`. -/
theorem burgersExact_isBVPSolution (uL uR ν : ℝ) (hν : 0 < ν) :
    IsBVPSolution (Set.Icc (0 : ℝ) 1)
      (fun u x t ↦ deriv (fun τ ↦ u x τ) t + u x t * deriv (fun ξ ↦ u ξ t) x -
        ν * iteratedDeriv 2 (fun ξ ↦ u ξ t) x)
      (fun x ↦ burgersExact uL uR ν x 0)
      (dirichletResidual fun x t ↦
        if x = 0 then
          (uL + uR) / 2 + (uL - uR) / 2 *
            Real.tanh (((1 / 2 + burgersShockSpeed uL uR * t) * (uL - uR)) / (4 * ν))
        else
          (uL + uR) / 2 - (uL - uR) / 2 *
            Real.tanh (((1 / 2 - burgersShockSpeed uL uR * t) * (uL - uR)) / (4 * ν)))
      (burgersExact uL uR ν) := by
  rw [isBVPSolution_def]
  refine ⟨fun x _ t _ ↦ ?_, fun _ _ ↦ rfl, fun x hx t _ ↦ ?_⟩
  · rw [sub_eq_zero, burgersExact_pde uL uR ν x t hν]
  · rw [domainBoundary_Icc_eq_pair zero_le_one] at hx
    rw [dirichletResidual_eq_zero_iff]
    rcases hx with rfl | rfl
    · simp [burgersExact_left_bc uL uR ν t hν]
    · simp [burgersExact_right_bc uL uR ν t hν]

private lemma abs_tanh_lt_one (z : ℝ) : |Real.tanh z| < 1 := by
  rw [Real.tanh_eq_sinh_div_cosh, abs_div, abs_of_pos (Real.cosh_pos z),
    div_lt_one (Real.cosh_pos z), Real.sinh_eq, Real.cosh_eq, abs_div]
  have h2 : (0 : ℝ) < 2 := by norm_num
  rw [abs_of_pos h2]
  have hp1 : 0 < Real.exp z := Real.exp_pos z
  have hp2 : 0 < Real.exp (-z) := Real.exp_pos (-z)
  exact div_lt_div_of_pos_right (abs_lt.mpr ⟨by linarith, by linarith⟩) h2

/-- Strict shock ordering $u_R < u_{\mathrm{exact}}(x, t) < u_L$ for $u_R < u_L$ and $\nu > 0$. -/
theorem burgersExact_strict_ordering (uL uR ν x t : ℝ) (hLR : uR < uL) (_hν : 0 < ν) :
    uR < burgersExact uL uR ν x t ∧ burgersExact uL uR ν x t < uL := by
  rcases abs_lt.mp (abs_tanh_lt_one (burgersPhase uL uR ν x t)) with ⟨hlo, hhi⟩
  have hpos : 0 < (uL - uR) / 2 := by linarith
  rw [burgersExact_def]
  change uR < (uL + uR) / 2 - (uL - uR) / 2 * Real.tanh (burgersPhase uL uR ν x t) ∧
    (uL + uR) / 2 - (uL - uR) / 2 * Real.tanh (burgersPhase uL uR ν x t) < uL
  constructor <;> nlinarith

private lemma tendsto_tanh_atTop_one : Tendsto Real.tanh atTop (𝓝 1) := by
  have hfun : Real.tanh = fun z ↦ (1 - Real.exp (-2 * z)) / (1 + Real.exp (-2 * z)) := by
    ext z; rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
    have hpos : Real.exp z ≠ 0 := (Real.exp_pos z).ne'
    have hexp : Real.exp (-2 * z) = Real.exp (-z) / Real.exp z := by
      rw [show -2 * z = (-z) - z by ring, Real.exp_sub]
    rw [hexp]; field_simp
  rw [hfun]
  have hexp : Tendsto (fun z : ℝ ↦ Real.exp (-2 * z)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num))
  simpa [Pi.div_def] using
    ((tendsto_const_nhds (x := (1 : ℝ))).sub hexp).div
      ((tendsto_const_nhds (x := (1 : ℝ))).add hexp) (by norm_num)

private lemma tendsto_tanh_atBot_neg_one : Tendsto Real.tanh atBot (𝓝 (-1)) := by
  have hfun : Real.tanh = fun z ↦ -Real.tanh (-z) := by ext z; simp [Real.tanh_neg]
  rw [hfun]; simpa using (tendsto_tanh_atTop_one.comp tendsto_neg_atBot_atTop).neg

/-- Vanishing-viscosity limit at $t = 0$ on the left of the discontinuity ($x < 1/2$):
$u_{\mathrm{exact}}(x, 0) \to u_L$ as $\nu \to 0^+$ when $u_R < u_L$. -/
theorem burgersExact_tendsto_riemannIC_left {uL uR x : ℝ} (hLR : uR < uL) (hx : x < 1 / 2) :
    Tendsto (fun ν ↦ burgersExact uL uR ν x 0) (𝓝[>] 0) (𝓝 (burgersRiemannIC uL uR x)) := by
  rw [burgersRiemannIC_def]
  split_ifs with hle
  · have hneg : (x - 1 / 2) * (uL - uR) < 0 :=
      mul_neg_of_neg_of_pos (sub_neg.mpr hx) (sub_pos.mpr hLR)
    have harg : Tendsto (fun ν : ℝ ↦ (((x - 1 / 2) * (uL - uR)) / 4) * ν⁻¹) (𝓝[>] 0) atBot :=
      tendsto_inv_nhdsGT_zero.const_mul_atTop_of_neg (div_neg_of_neg_of_pos hneg (by norm_num))
    have hlim := (tendsto_const_nhds (x := (uL + uR) / 2)).sub
      ((tendsto_tanh_atBot_neg_one.comp harg).const_mul ((uL - uR) / 2))
    rw [show (uL + uR) / 2 - (uL - uR) / 2 * (-1) = uL by ring] at hlim
    have harg_eq : ∀ ν : ℝ, ((x - 1 / 2 - burgersShockSpeed uL uR * 0) * (uL - uR)) /
        (4 * ν) = (((x - 1 / 2) * (uL - uR)) / 4) * ν⁻¹ := fun ν ↦ by
      rw [burgersShockSpeed_def]; ring
    exact hlim.congr' (Eventually.of_forall fun ν ↦ by
      simp only [burgersExact_def, Function.comp_apply, harg_eq])
  · exact absurd hx.le hle

/-- Vanishing-viscosity limit at $t = 0$ on the right of the discontinuity ($x > 1/2$):
$u_{\mathrm{exact}}(x, 0) \to u_R$ as $\nu \to 0^+$ when $u_R < u_L$. -/
theorem burgersExact_tendsto_riemannIC_right {uL uR x : ℝ} (hLR : uR < uL) (hx : 1 / 2 < x) :
    Tendsto (fun ν ↦ burgersExact uL uR ν x 0) (𝓝[>] 0) (𝓝 (burgersRiemannIC uL uR x)) := by
  rw [burgersRiemannIC_def]
  split_ifs with hle
  · exact absurd hx (not_lt.mpr hle)
  · have hpos : 0 < (x - 1 / 2) * (uL - uR) := mul_pos (sub_pos.mpr hx) (sub_pos.mpr hLR)
    have harg : Tendsto (fun ν : ℝ ↦ (((x - 1 / 2) * (uL - uR)) / 4) * ν⁻¹) (𝓝[>] 0) atTop :=
      tendsto_inv_nhdsGT_zero.const_mul_atTop (div_pos hpos (by norm_num))
    have hlim := (tendsto_const_nhds (x := (uL + uR) / 2)).sub
      ((tendsto_tanh_atTop_one.comp harg).const_mul ((uL - uR) / 2))
    rw [show (uL + uR) / 2 - (uL - uR) / 2 * 1 = uR by ring] at hlim
    have harg_eq : ∀ ν : ℝ, ((x - 1 / 2 - burgersShockSpeed uL uR * 0) * (uL - uR)) /
        (4 * ν) = (((x - 1 / 2) * (uL - uR)) / 4) * ν⁻¹ := fun ν ↦ by
      rw [burgersShockSpeed_def]; ring
    exact hlim.congr' (Eventually.of_forall fun ν ↦ by
      simp only [burgersExact_def, Function.comp_apply, harg_eq])

/-! ### 3. 2D Navier–Stokes Lid-Driven Cavity Flow -/

/-- Scalar $z$-component of vorticity
$w = \partial u^{(2)} / \partial x - \partial u^{(1)} / \partial y$ for a 2D time-dependent
velocity field $(u^{(1)}, u^{(2)})$. -/
def vorticity2D (u1 u2 : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) : ℝ :=
  deriv (fun ξ ↦ u2 ξ y t) x - deriv (fun η ↦ u1 x η t) y

/-- Unfolding lemma for `vorticity2D`. -/
theorem vorticity2D_def (u1 u2 : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    vorticity2D u1 u2 x y t =
      deriv (fun ξ ↦ u2 ξ y t) x - deriv (fun η ↦ u1 x η t) y := by rfl

private lemma deriv_eq_zero_of_eq_zero_on_Ioo {g : ℝ → ℝ} {z : ℝ}
    (hg : ∀ s ∈ Set.Ioo (0 : ℝ) 1, g s = 0) (hz : z ∈ Set.Ioo (0 : ℝ) 1) :
    deriv g z = 0 := by
  have hev : g =ᶠ[𝓝 z] fun _ ↦ (0 : ℝ) :=
    Filter.eventuallyEq_iff_exists_mem.mpr ⟨Set.Ioo 0 1, Ioo_mem_nhds hz.1 hz.2, hg⟩
  rw [hev.deriv_eq, deriv_const]

/-- Vorticity boundary conditions on the open walls of the unit square $[0, 1]^2$ for the
2D lid-driven cavity problem. -/
theorem lidCavity_vorticity_bcs (u1 u2 : ℝ → ℝ → ℝ → ℝ) (t : ℝ)
    (hu2 : ∀ x ∈ Set.Icc (0 : ℝ) 1, u2 x 0 t = 0 ∧ u2 x 1 t = 0)
    (hu1 : ∀ y ∈ Set.Icc (0 : ℝ) 1, u1 0 y t = 0 ∧ u1 1 y t = 0) :
    (∀ x ∈ Set.Ioo (0 : ℝ) 1,
      vorticity2D u1 u2 x 0 t = -deriv (fun η ↦ u1 x η t) 0 ∧
      vorticity2D u1 u2 x 1 t = -deriv (fun η ↦ u1 x η t) 1) ∧
    (∀ y ∈ Set.Ioo (0 : ℝ) 1,
      vorticity2D u1 u2 0 y t = deriv (fun ξ ↦ u2 ξ y t) 0 ∧
      vorticity2D u1 u2 1 y t = deriv (fun ξ ↦ u2 ξ y t) 1) := by
  refine ⟨fun x hx ↦ ⟨?_, ?_⟩, fun y hy ↦ ⟨?_, ?_⟩⟩
  · rw [vorticity2D_def,
      deriv_eq_zero_of_eq_zero_on_Ioo (fun ξ hξ ↦ (hu2 ξ (Ioo_subset_Icc_self hξ)).1) hx, zero_sub]
  · rw [vorticity2D_def,
      deriv_eq_zero_of_eq_zero_on_Ioo (fun ξ hξ ↦ (hu2 ξ (Ioo_subset_Icc_self hξ)).2) hx, zero_sub]
  · rw [vorticity2D_def,
      deriv_eq_zero_of_eq_zero_on_Ioo (fun η hη ↦ (hu1 η (Ioo_subset_Icc_self hη)).1) hy, sub_zero]
  · rw [vorticity2D_def,
      deriv_eq_zero_of_eq_zero_on_Ioo (fun η hη ↦ (hu1 η (Ioo_subset_Icc_self hη)).2) hy, sub_zero]

/-- Full Dirichlet no-slip / moving-lid velocity boundary conditions on $[0, 1]^2$ for the
2D lid-driven cavity flow with top-lid tangential velocity $U$. The stationary vertical walls
are restricted to $y \in [0, 1)$ to avoid conflicting corner values with the moving top lid at
$(0, 1)$ and $(1, 1)$. -/
def IsLidCavityDirichletBC (U : ℝ) (u1 u2 : ℝ → ℝ → ℝ → ℝ) (t : ℝ) : Prop :=
  (∀ x ∈ Set.Icc (0 : ℝ) 1,
    u1 x 0 t = 0 ∧ u2 x 0 t = 0 ∧ u1 x 1 t = U ∧ u2 x 1 t = 0) ∧
  (∀ y ∈ Set.Ico (0 : ℝ) 1,
    u1 0 y t = 0 ∧ u2 0 y t = 0 ∧ u1 1 y t = 0 ∧ u2 1 y t = 0)

/-- Characterization lemma for `IsLidCavityDirichletBC`. -/
theorem isLidCavityDirichletBC_iff (U : ℝ) (u1 u2 : ℝ → ℝ → ℝ → ℝ) (t : ℝ) :
    IsLidCavityDirichletBC U u1 u2 t ↔
      (∀ x ∈ Set.Icc (0 : ℝ) 1,
        u1 x 0 t = 0 ∧ u2 x 0 t = 0 ∧ u1 x 1 t = U ∧ u2 x 1 t = 0) ∧
      (∀ y ∈ Set.Ico (0 : ℝ) 1,
        u1 0 y t = 0 ∧ u2 0 y t = 0 ∧ u1 1 y t = 0 ∧ u2 1 y t = 0) :=
  Iff.rfl

/-- The full lid-driven cavity Dirichlet boundary conditions imply the open-edge vorticity
boundary conditions. -/
theorem IsLidCavityDirichletBC.vorticity_bcs {U : ℝ} {u1 u2 : ℝ → ℝ → ℝ → ℝ} {t : ℝ}
    (hbc : IsLidCavityDirichletBC U u1 u2 t) :
    (∀ x ∈ Set.Ioo (0 : ℝ) 1,
      vorticity2D u1 u2 x 0 t = -deriv (fun η ↦ u1 x η t) 0 ∧
      vorticity2D u1 u2 x 1 t = -deriv (fun η ↦ u1 x η t) 1) ∧
    (∀ y ∈ Set.Ioo (0 : ℝ) 1,
      vorticity2D u1 u2 0 y t = deriv (fun ξ ↦ u2 ξ y t) 0 ∧
      vorticity2D u1 u2 1 y t = deriv (fun ξ ↦ u2 ξ y t) 1) := by
  refine ⟨fun x hx ↦ ⟨?_, ?_⟩, fun y hy ↦ ⟨?_, ?_⟩⟩
  · rw [vorticity2D_def,
      deriv_eq_zero_of_eq_zero_on_Ioo (fun ξ hξ ↦ (hbc.1 ξ (Ioo_subset_Icc_self hξ)).2.1) hx,
      zero_sub]
  · rw [vorticity2D_def,
      deriv_eq_zero_of_eq_zero_on_Ioo (fun ξ hξ ↦ (hbc.1 ξ (Ioo_subset_Icc_self hξ)).2.2.2) hx,
      zero_sub]
  · rw [vorticity2D_def,
      deriv_eq_zero_of_eq_zero_on_Ioo (fun η hη ↦ (hbc.2 η ⟨hη.1.le, hη.2⟩).1) hy, sub_zero]
  · rw [vorticity2D_def,
      deriv_eq_zero_of_eq_zero_on_Ioo (fun η hη ↦ (hbc.2 η ⟨hη.1.le, hη.2⟩).2.2.1) hy, sub_zero]

/-- Non-vacuous witness showing `IsLidCavityDirichletBC U` is satisfiable for every lid velocity
`U` (including `U ≠ 0`), with nontrivial wall vorticity `-U` along the open horizontal walls. -/
theorem isLidCavityDirichletBC_witness (U t : ℝ) :
    let u1 : ℝ → ℝ → ℝ → ℝ := fun x y _ ↦
      if x = 0 ∨ x = 1 then (if y = 1 then U else 0) else U * y
    let u2 : ℝ → ℝ → ℝ → ℝ := fun _ _ _ ↦ 0
    IsLidCavityDirichletBC U u1 u2 t ∧
      ∀ x ∈ Set.Ioo (0 : ℝ) 1,
        vorticity2D u1 u2 x 0 t = -U ∧ vorticity2D u1 u2 x 1 t = -U := by
  intro u1 u2
  have hbc : IsLidCavityDirichletBC U u1 u2 t := by
    refine ⟨fun x _ ↦ ?_, fun y hy ↦ ?_⟩
    · by_cases hx : x = 0 ∨ x = 1 <;> simp [u1, u2, hx]
    · have hy1 : y ≠ 1 := hy.2.ne
      simp [u1, u2, hy1]
  refine ⟨hbc, fun x hx ↦ ?_⟩
  have hne : ¬ (x = 0 ∨ x = 1) := not_or.mpr ⟨hx.1.ne', hx.2.ne⟩
  have hderiv : ∀ y : ℝ, deriv (fun η ↦ u1 x η t) y = U := fun y ↦ by
    have hfun : (fun η ↦ u1 x η t) = fun η ↦ U * η := funext fun η ↦ ite_eq_right hne
    rw [hfun, (hasDerivAt_const_mul_id U y).deriv]
  have hv := hbc.vorticity_bcs.1 x hx
  rw [hv.1, hv.2, hderiv 0, hderiv 1]
  exact ⟨rfl, rfl⟩

private abbrev R3 := ℝ × ℝ × ℝ
private def e1 : R3 := (1, 0, 0)
private def e2 : R3 := (0, 1, 0)
private def e3 : R3 := (0, 0, 1)
private def uncurry3 (f : ℝ → ℝ → ℝ → ℝ) (q : R3) : ℝ := f q.1 q.2.1 q.2.2
private def dirD (v : R3) (F : R3 → ℝ) (q : R3) : ℝ := fderiv ℝ F q v

private lemma dirD_contDiffAt {n : ℕ} {F : R3 → ℝ} {q : R3}
    (hF : ContDiffAt ℝ (n + 1) F q) (v : R3) : ContDiffAt ℝ n (dirD v F) q :=
  (ContinuousLinearMap.apply ℝ ℝ v).contDiff.contDiffAt.comp q (hF.fderiv_right (m := n) le_rfl)

private lemma dirD_differentiableAt {F : R3 → ℝ} {q : R3}
    (hF : ContDiffAt ℝ 2 F q) (v : R3) : DifferentiableAt ℝ (dirD v F) q :=
  (dirD_contDiffAt (n := 1) hF v).differentiableAt one_ne_zero

private lemma dirD_comm {F : R3 → ℝ} {q : R3}
    (hF : ContDiffAt ℝ 2 F q) (v w : R3) : dirD v (dirD w F) q = dirD w (dirD v F) q := by
  have hdf : DifferentiableAt ℝ (fderiv ℝ F) q :=
    (hF.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have h : ∀ u, fderiv ℝ (dirD u F) q =
      (ContinuousLinearMap.apply ℝ ℝ u).comp (fderiv ℝ (fderiv ℝ F) q) := fun u ↦ by
    change fderiv ℝ ((ContinuousLinearMap.apply ℝ ℝ u) ∘ fderiv ℝ F) q = _
    rw [fderiv_comp q (ContinuousLinearMap.apply ℝ ℝ u).differentiableAt hdf,
      ContinuousLinearMap.fderiv]
  simp only [dirD, h, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]
  exact (hF.isSymmSndFDerivAt minSmoothness_of_isRCLikeNormedField.le).eq v w

private lemma dirD_comm_left_of_contDiffOn {F : R3 → ℝ} {Ω : Set R3} {q : R3}
    (hΩ : IsOpen Ω) (hF : ContDiffOn ℝ 3 F Ω) (hq : q ∈ Ω) (u v w : R3) :
    dirD u (dirD v (dirD w F)) q = dirD v (dirD w (dirD u F)) q := by
  have h1 := dirD_comm (dirD_contDiffAt (n := 2) (hF.contDiffAt (hΩ.mem_nhds hq)) w) u v
  have hev : dirD u (dirD w F) =ᶠ[𝓝 q] dirD w (dirD u F) :=
    Filter.eventuallyEq_iff_exists_mem.mpr ⟨Ω, hΩ.mem_nhds hq,
      fun r hr ↦ dirD_comm ((hF.contDiffAt (hΩ.mem_nhds hr)).of_le (by norm_num)) u w⟩
  rw [h1]; exact DFunLike.congr_fun hev.fderiv_eq v

private lemma hasDerivAt_line_x (y t x : ℝ) : HasDerivAt (fun ξ ↦ (ξ, y, t)) e1 x := by
  simpa [e1] using (hasDerivAt_id x).prodMk ((hasDerivAt_const x y).prodMk (hasDerivAt_const x t))

private lemma hasDerivAt_line_y (x t y : ℝ) : HasDerivAt (fun η ↦ (x, η, t)) e2 y := by
  simpa [e2] using (hasDerivAt_const y x).prodMk ((hasDerivAt_id y).prodMk (hasDerivAt_const y t))

private lemma hasDerivAt_line_t (x y t : ℝ) : HasDerivAt (fun τ ↦ (x, y, τ)) e3 t := by
  simpa [e3] using (hasDerivAt_const t x).prodMk ((hasDerivAt_const t y).prodMk (hasDerivAt_id t))

private lemma deriv_line_eq {f : ℝ → ℝ} {G : R3 → ℝ} {Ω : Set R3} {γ : ℝ → R3} {s : ℝ} {v : R3}
    (hΩ : IsOpen Ω) (hγ : HasDerivAt γ v s) (hg : ∀ z, γ z ∈ Ω → f z = G (γ z))
    (hG : DifferentiableAt ℝ G (γ s)) (hs : γ s ∈ Ω) : deriv f s = dirD v G (γ s) := by
  have hev : f =ᶠ[𝓝 s] fun z ↦ G (γ z) := by
    filter_upwards [hγ.continuousAt.preimage_mem_nhds (hΩ.mem_nhds hs)] with z hz; exact hg z hz
  rw [hev.deriv_eq]; exact (hG.hasFDerivAt.comp_hasDerivAt s hγ).deriv

private lemma iteratedDeriv2_line_eq {f : ℝ → ℝ} {G : R3 → ℝ} {Ω : Set R3} {γ : ℝ → R3}
    {s : ℝ} {v : R3} (hΩ : IsOpen Ω) (hγ : ∀ z, HasDerivAt γ v z)
    (hg : ∀ z, γ z ∈ Ω → f z = G (γ z)) (hG : ContDiffOn ℝ 2 G Ω) (hs : γ s ∈ Ω) :
    iteratedDeriv 2 f s = dirD v (dirD v G) (γ s) := by
  have hev : deriv f =ᶠ[𝓝 s] fun z ↦ dirD v G (γ z) := by
    filter_upwards [(hγ s).continuousAt.preimage_mem_nhds (hΩ.mem_nhds hs)] with z hz
    exact deriv_line_eq hΩ (hγ z) hg
      ((hG.contDiffAt (hΩ.mem_nhds hz)).differentiableAt two_ne_zero) hz
  rw [iteratedDeriv_two_apply, hev.deriv_eq]
  exact ((dirD_differentiableAt (hG.contDiffAt (hΩ.mem_nhds hs)) v).hasFDerivAt.comp_hasDerivAt
    s (hγ s)).deriv

private lemma deriv_x_on {g : ℝ → ℝ → ℝ → ℝ} {G : R3 → ℝ} {Ω : Set R3} {q : R3}
    (hΩ : IsOpen Ω) (hg : ∀ r ∈ Ω, g r.1 r.2.1 r.2.2 = G r)
    (hG : DifferentiableAt ℝ G q) (hq : q ∈ Ω) :
    deriv (fun ξ ↦ g ξ q.2.1 q.2.2) q.1 = dirD e1 G q :=
  deriv_line_eq hΩ (hasDerivAt_line_x q.2.1 q.2.2 q.1) (fun _ hξ ↦ hg _ hξ) hG hq

private lemma deriv_y_on {g : ℝ → ℝ → ℝ → ℝ} {G : R3 → ℝ} {Ω : Set R3} {q : R3}
    (hΩ : IsOpen Ω) (hg : ∀ r ∈ Ω, g r.1 r.2.1 r.2.2 = G r)
    (hG : DifferentiableAt ℝ G q) (hq : q ∈ Ω) :
    deriv (fun η ↦ g q.1 η q.2.2) q.2.1 = dirD e2 G q :=
  deriv_line_eq hΩ (hasDerivAt_line_y q.1 q.2.2 q.2.1) (fun _ hη ↦ hg _ hη) hG hq

private lemma deriv_t_on {g : ℝ → ℝ → ℝ → ℝ} {G : R3 → ℝ} {Ω : Set R3} {q : R3}
    (hΩ : IsOpen Ω) (hg : ∀ r ∈ Ω, g r.1 r.2.1 r.2.2 = G r)
    (hG : DifferentiableAt ℝ G q) (hq : q ∈ Ω) :
    deriv (fun τ ↦ g q.1 q.2.1 τ) q.2.2 = dirD e3 G q :=
  deriv_line_eq hΩ (hasDerivAt_line_t q.1 q.2.1 q.2.2) (fun _ hτ ↦ hg _ hτ) hG hq

private lemma iteratedDeriv2_x_on {g : ℝ → ℝ → ℝ → ℝ} {G : R3 → ℝ} {Ω : Set R3} {q : R3}
    (hΩ : IsOpen Ω) (hg : ∀ r ∈ Ω, g r.1 r.2.1 r.2.2 = G r)
    (hG : ContDiffOn ℝ 2 G Ω) (hq : q ∈ Ω) :
    iteratedDeriv 2 (fun ξ ↦ g ξ q.2.1 q.2.2) q.1 = dirD e1 (dirD e1 G) q :=
  iteratedDeriv2_line_eq hΩ (hasDerivAt_line_x q.2.1 q.2.2) (fun _ hξ ↦ hg _ hξ) hG hq

private lemma iteratedDeriv2_y_on {g : ℝ → ℝ → ℝ → ℝ} {G : R3 → ℝ} {Ω : Set R3} {q : R3}
    (hΩ : IsOpen Ω) (hg : ∀ r ∈ Ω, g r.1 r.2.1 r.2.2 = G r)
    (hG : ContDiffOn ℝ 2 G Ω) (hq : q ∈ Ω) :
    iteratedDeriv 2 (fun η ↦ g q.1 η q.2.2) q.2.1 = dirD e2 (dirD e2 G) q :=
  iteratedDeriv2_line_eq hΩ (hasDerivAt_line_y q.1 q.2.2) (fun _ hη ↦ hg _ hη) hG hq

private lemma dirD_add {G H : R3 → ℝ} {q : R3}
    (hG : DifferentiableAt ℝ G q) (hH : DifferentiableAt ℝ H q) (v : R3) :
    dirD v (fun r ↦ G r + H r) q = dirD v G q + dirD v H q := by
  simp only [dirD, fderiv_fun_add hG hH, add_apply]

private lemma dirD_sub {G H : R3 → ℝ} {q : R3}
    (hG : DifferentiableAt ℝ G q) (hH : DifferentiableAt ℝ H q) (v : R3) :
    dirD v (fun r ↦ G r - H r) q = dirD v G q - dirD v H q := by
  simp only [dirD, fderiv_fun_sub hG hH, sub_apply]

private lemma dirD_mul {G H : R3 → ℝ} {q : R3}
    (hG : DifferentiableAt ℝ G q) (hH : DifferentiableAt ℝ H q) (v : R3) :
    dirD v (fun r ↦ G r * H r) q = dirD v G q * H q + G q * dirD v H q := by
  simp only [dirD, fderiv_fun_mul hG hH, add_apply, smul_apply, smul_eq_mul]; ring

private lemma dirD_momentum_lhs {U1 U2 Ui : R3 → ℝ} {q : R3}
    (hq1 : ContDiffAt ℝ 2 U1 q) (hq2 : ContDiffAt ℝ 2 U2 q) (hqi : ContDiffAt ℝ 2 Ui q)
    (v : R3) :
    dirD v (fun r ↦ dirD e3 Ui r + U1 r * dirD e1 Ui r + U2 r * dirD e2 Ui r) q =
      dirD v (dirD e3 Ui) q + (dirD v U1 q * dirD e1 Ui q + U1 q * dirD v (dirD e1 Ui) q) +
        (dirD v U2 q * dirD e2 Ui q + U2 q * dirD v (dirD e2 Ui) q) := by
  have d1 := hq1.differentiableAt two_ne_zero; have d2 := hq2.differentiableAt two_ne_zero
  have di1 := dirD_differentiableAt hqi e1; have di2 := dirD_differentiableAt hqi e2
  have di3 := dirD_differentiableAt hqi e3
  rw [dirD_add (di3.fun_add (d1.fun_mul di1)) (d2.fun_mul di2), dirD_add di3 (d1.fun_mul di1),
    dirD_mul d1 di1, dirD_mul d2 di2]

private lemma dirD_momentum_rhs (Re : ℝ) {P Ui : R3 → ℝ} {q : R3}
    (hqP : ContDiffAt ℝ 2 P q) (hqi : ContDiffAt ℝ 3 Ui q) (w v : R3) :
    dirD v (fun r ↦ -dirD w P r +
        (1 / Re) * (dirD e1 (dirD e1 Ui) r + dirD e2 (dirD e2 Ui) r)) q =
      -dirD v (dirD w P) q + (1 / Re) * (dirD v (dirD e1 (dirD e1 Ui)) q +
        dirD v (dirD e2 (dirD e2 Ui)) q) := by
  have dPw := dirD_differentiableAt hqP w
  have di11 := dirD_differentiableAt (dirD_contDiffAt (n := 2) hqi e1) e1
  have di22 := dirD_differentiableAt (dirD_contDiffAt (n := 2) hqi e2) e2
  rw [dirD_add dPw.fun_neg ((di11.fun_add di22).const_mul (1 / Re))]
  have hneg : dirD v (fun r ↦ -dirD w P r) q = -dirD v (dirD w P) q := by
    change fderiv ℝ (fun r ↦ -dirD w P r) q v = -(fderiv ℝ (dirD w P) q v)
    rw [fderiv_fun_neg]; rfl
  have hmul : dirD v (fun r ↦ (1 / Re) * (dirD e1 (dirD e1 Ui) r +
        dirD e2 (dirD e2 Ui) r)) q =
      (1 / Re) * dirD v (fun r ↦ dirD e1 (dirD e1 Ui) r + dirD e2 (dirD e2 Ui) r) q := by
    change fderiv ℝ (fun r ↦ (1 / Re) * (dirD e1 (dirD e1 Ui) r +
        dirD e2 (dirD e2 Ui) r)) q v =
      (1 / Re) * fderiv ℝ (fun r ↦ dirD e1 (dirD e1 Ui) r + dirD e2 (dirD e2 Ui) r) q v
    rw [fderiv_const_mul (di11.fun_add di22)]; rfl
  rw [hneg, hmul, dirD_add di11 di22]

private lemma dirD_dirD_W_eq {U1 U2 : R3 → ℝ} {Ω : Set R3} {q : R3}
    (hΩ : IsOpen Ω) (hU1 : ContDiffOn ℝ 3 U1 Ω) (hU2 : ContDiffOn ℝ 3 U2 Ω)
    (hq : q ∈ Ω) (v : R3) :
    dirD v (dirD v (fun r ↦ dirD e1 U2 r - dirD e2 U1 r)) q =
      dirD v (dirD v (dirD e1 U2)) q - dirD v (dirD v (dirD e2 U1)) q := by
  have hev : dirD v (fun r ↦ dirD e1 U2 r - dirD e2 U1 r) =ᶠ[𝓝 q]
      fun r ↦ dirD v (dirD e1 U2) r - dirD v (dirD e2 U1) r := by
    filter_upwards [hΩ.mem_nhds hq] with r hr
    exact dirD_sub
      (dirD_differentiableAt ((hU2.contDiffAt (hΩ.mem_nhds hr)).of_le (by norm_num)) e1)
      (dirD_differentiableAt ((hU1.contDiffAt (hΩ.mem_nhds hr)).of_le (by norm_num)) e2) v
  change fderiv ℝ (dirD v (fun r ↦ dirD e1 U2 r - dirD e2 U1 r)) q v = _
  rw [hev.fderiv_eq]
  exact dirD_sub
    (dirD_differentiableAt (dirD_contDiffAt (n := 2) (hU2.contDiffAt (hΩ.mem_nhds hq)) e1) v)
    (dirD_differentiableAt (dirD_contDiffAt (n := 2) (hU1.contDiffAt (hΩ.mem_nhds hq)) e2) v) v

/-- Vorticity transport equation
$w_t + u^{(1)} w_x + u^{(2)} w_y = \frac{1}{\mathrm{Re}}(w_{xx} + w_{yy})$ for a $C^3$
divergence-free 2D velocity field $(u^{(1)}, u^{(2)})$ and $C^2$ pressure $p$ solving the 2D
incompressible Navier–Stokes equations on an open space-time domain $\Omega$. -/
theorem navierStokes_vorticity_transport (u1 u2 p : ℝ → ℝ → ℝ → ℝ) (Re : ℝ) (hRe : Re ≠ 0)
    (Ω : Set (ℝ × ℝ × ℝ)) (hΩ : IsOpen Ω)
    (hu1 : ContDiffOn ℝ 3 (fun q : ℝ × ℝ × ℝ ↦ u1 q.1 q.2.1 q.2.2) Ω)
    (hu2 : ContDiffOn ℝ 3 (fun q : ℝ × ℝ × ℝ ↦ u2 q.1 q.2.1 q.2.2) Ω)
    (hp : ContDiffOn ℝ 2 (fun q : ℝ × ℝ × ℝ ↦ p q.1 q.2.1 q.2.2) Ω)
    (hdiv : ∀ q ∈ Ω,
      deriv (fun ξ ↦ u1 ξ q.2.1 q.2.2) q.1 + deriv (fun η ↦ u2 q.1 η q.2.2) q.2.1 = 0)
    (hmom1 : ∀ q ∈ Ω,
      deriv (fun τ ↦ u1 q.1 q.2.1 τ) q.2.2 +
        u1 q.1 q.2.1 q.2.2 * deriv (fun ξ ↦ u1 ξ q.2.1 q.2.2) q.1 +
        u2 q.1 q.2.1 q.2.2 * deriv (fun η ↦ u1 q.1 η q.2.2) q.2.1 =
      -deriv (fun ξ ↦ p ξ q.2.1 q.2.2) q.1 +
        (1 / Re) * (iteratedDeriv 2 (fun ξ ↦ u1 ξ q.2.1 q.2.2) q.1 +
          iteratedDeriv 2 (fun η ↦ u1 q.1 η q.2.2) q.2.1))
    (hmom2 : ∀ q ∈ Ω,
      deriv (fun τ ↦ u2 q.1 q.2.1 τ) q.2.2 +
        u1 q.1 q.2.1 q.2.2 * deriv (fun ξ ↦ u2 ξ q.2.1 q.2.2) q.1 +
        u2 q.1 q.2.1 q.2.2 * deriv (fun η ↦ u2 q.1 η q.2.2) q.2.1 =
      -deriv (fun η ↦ p q.1 η q.2.2) q.2.1 +
        (1 / Re) * (iteratedDeriv 2 (fun ξ ↦ u2 ξ q.2.1 q.2.2) q.1 +
          iteratedDeriv 2 (fun η ↦ u2 q.1 η q.2.2) q.2.1))
    (x y t : ℝ) (hmem : (x, y, t) ∈ Ω) :
    deriv (fun τ ↦ vorticity2D u1 u2 x y τ) t +
      u1 x y t * deriv (fun ξ ↦ vorticity2D u1 u2 ξ y t) x +
      u2 x y t * deriv (fun η ↦ vorticity2D u1 u2 x η t) y =
    (1 / Re) * (iteratedDeriv 2 (fun ξ ↦ vorticity2D u1 u2 ξ y t) x +
      iteratedDeriv 2 (fun η ↦ vorticity2D u1 u2 x η t) y) := by
  let U1 : R3 → ℝ := uncurry3 u1
  let U2 : R3 → ℝ := uncurry3 u2
  let P : R3 → ℝ := uncurry3 p
  let W : R3 → ℝ := fun q ↦ dirD e1 U2 q - dirD e2 U1 q
  have hU1_3 : ContDiffOn ℝ 3 U1 Ω := hu1; have hU2_3 : ContDiffOn ℝ 3 U2 Ω := hu2
  have hU1_2 : ContDiffOn ℝ 2 U1 Ω := hU1_3.of_le (by norm_num)
  have hU2_2 : ContDiffOn ℝ 2 U2 Ω := hU2_3.of_le (by norm_num)
  have hW_2 : ContDiffOn ℝ 2 W Ω := fun r hr ↦
    ((dirD_contDiffAt (n := 2) (hU2_3.contDiffAt (hΩ.mem_nhds hr)) e1).sub
      (dirD_contDiffAt (n := 2) (hU1_3.contDiffAt (hΩ.mem_nhds hr)) e2)).contDiffWithinAt
  have hw_eq : ∀ r ∈ Ω, vorticity2D u1 u2 r.1 r.2.1 r.2.2 = W r := fun r hr ↦ by
    have d1 := (hU1_2.contDiffAt (hΩ.mem_nhds hr)).differentiableAt two_ne_zero
    have d2 := (hU2_2.contDiffAt (hΩ.mem_nhds hr)).differentiableAt two_ne_zero
    rw [vorticity2D_def, deriv_x_on hΩ (fun _ _ ↦ rfl) d2 hr,
      deriv_y_on hΩ (fun _ _ ↦ rfl) d1 hr]; rfl
  let q : R3 := (x, y, t); have hq : q ∈ Ω := hmem
  have hW_diff : DifferentiableAt ℝ W q :=
    (hW_2.contDiffAt (hΩ.mem_nhds hq)).differentiableAt two_ne_zero
  have hwt := deriv_t_on hΩ hw_eq hW_diff hmem; have hwx := deriv_x_on hΩ hw_eq hW_diff hmem
  have hwy := deriv_y_on hΩ hw_eq hW_diff hmem
  have hwxx := iteratedDeriv2_x_on hΩ hw_eq hW_2 hmem
  have hwyy := iteratedDeriv2_y_on hΩ hw_eq hW_2 hmem
  let lhs1 : R3 → ℝ := fun r ↦ dirD e3 U1 r + U1 r * dirD e1 U1 r + U2 r * dirD e2 U1 r
  let rhs1 : R3 → ℝ := fun r ↦
    -dirD e1 P r + (1 / Re) * (dirD e1 (dirD e1 U1) r + dirD e2 (dirD e2 U1) r)
  let lhs2 : R3 → ℝ := fun r ↦ dirD e3 U2 r + U1 r * dirD e1 U2 r + U2 r * dirD e2 U2 r
  let rhs2 : R3 → ℝ := fun r ↦
    -dirD e2 P r + (1 / Re) * (dirD e1 (dirD e1 U2) r + dirD e2 (dirD e2 U2) r)
  have heq1 : lhs1 =ᶠ[𝓝 q] rhs1 := by
    filter_upwards [hΩ.mem_nhds hq] with r hr
    have d1 := (hU1_2.contDiffAt (hΩ.mem_nhds hr)).differentiableAt two_ne_zero
    have dP := (hp.contDiffAt (hΩ.mem_nhds hr)).differentiableAt two_ne_zero
    have hm := hmom1 r hr
    rwa [deriv_t_on hΩ (fun _ _ ↦ rfl) d1 hr, deriv_x_on hΩ (fun _ _ ↦ rfl) d1 hr,
      deriv_y_on hΩ (fun _ _ ↦ rfl) d1 hr, deriv_x_on hΩ (fun _ _ ↦ rfl) dP hr,
      iteratedDeriv2_x_on hΩ (fun _ _ ↦ rfl) hU1_2 hr,
      iteratedDeriv2_y_on hΩ (fun _ _ ↦ rfl) hU1_2 hr] at hm
  have heq2 : lhs2 =ᶠ[𝓝 q] rhs2 := by
    filter_upwards [hΩ.mem_nhds hq] with r hr
    have d2 := (hU2_2.contDiffAt (hΩ.mem_nhds hr)).differentiableAt two_ne_zero
    have dP := (hp.contDiffAt (hΩ.mem_nhds hr)).differentiableAt two_ne_zero
    have hm := hmom2 r hr
    rwa [deriv_t_on hΩ (fun _ _ ↦ rfl) d2 hr, deriv_x_on hΩ (fun _ _ ↦ rfl) d2 hr,
      deriv_y_on hΩ (fun _ _ ↦ rfl) d2 hr, deriv_y_on hΩ (fun _ _ ↦ rfl) dP hr,
      iteratedDeriv2_x_on hΩ (fun _ _ ↦ rfl) hU2_2 hr,
      iteratedDeriv2_y_on hΩ (fun _ _ ↦ rfl) hU2_2 hr] at hm
  have hq1 : ContDiffAt ℝ 3 U1 q := hU1_3.contDiffAt (hΩ.mem_nhds hq)
  have hq2 : ContDiffAt ℝ 3 U2 q := hU2_3.contDiffAt (hΩ.mem_nhds hq)
  have hqP : ContDiffAt ℝ 2 P q := hp.contDiffAt (hΩ.mem_nhds hq)
  have hq1_2 : ContDiffAt ℝ 2 U1 q := hq1.of_le (by norm_num)
  have hq2_2 : ContDiffAt ℝ 2 U2 q := hq2.of_le (by norm_num)
  have dU1_e2 := dirD_differentiableAt hq1_2 e2; have dU2_e1 := dirD_differentiableAt hq2_2 e1
  have hdiv_q : dirD e1 U1 q + dirD e2 U2 q = 0 := by
    have hd := hdiv q hq
    rwa [deriv_x_on hΩ (fun _ _ ↦ rfl) (hq1_2.differentiableAt two_ne_zero) hq,
      deriv_y_on hΩ (fun _ _ ↦ rfl) (hq2_2.differentiableAt two_ne_zero) hq] at hd
  have hsub : dirD e1 lhs2 q - dirD e2 lhs1 q = dirD e1 rhs2 q - dirD e2 rhs1 q := by
    simp only [dirD, heq2.fderiv_eq, heq1.fderiv_eq]
  rw [dirD_momentum_lhs hq1_2 hq2_2 hq2_2 e1, dirD_momentum_lhs hq1_2 hq2_2 hq1_2 e2,
    dirD_momentum_rhs Re hqP hq2 e2 e1, dirD_momentum_rhs Re hqP hq1 e1 e2,
    dirD_comm hqP e1 e2, dirD_comm hq1_2 e2 e3, dirD_comm hq1_2 e2 e1,
    dirD_comm hq2_2 e1 e3, dirD_comm hq2_2 e1 e2,
    dirD_comm_left_of_contDiffOn hΩ hU1_3 hq e2 e1 e1,
    dirD_comm_left_of_contDiffOn hΩ hU2_3 hq e1 e2 e2] at hsub
  rw [hwt, hwx, hwy, hwxx, hwyy,
    dirD_sub dU2_e1 dU1_e2 e3, dirD_sub dU2_e1 dU1_e2 e1, dirD_sub dU2_e1 dU1_e2 e2,
    dirD_dirD_W_eq hΩ hU1_3 hU2_3 hq e1, dirD_dirD_W_eq hΩ hU1_3 hU2_3 hq e2]
  have hmul :
      Re * (dirD e3 (dirD e1 U2) q - dirD e3 (dirD e2 U1) q +
          U1 q * (dirD e1 (dirD e1 U2) q - dirD e1 (dirD e2 U1) q) +
          U2 q * (dirD e2 (dirD e1 U2) q - dirD e2 (dirD e2 U1) q)) =
        Re * ((1 / Re) * (dirD e1 (dirD e1 (dirD e1 U2)) q - dirD e1 (dirD e1 (dirD e2 U1)) q +
          (dirD e2 (dirD e2 (dirD e1 U2)) q - dirD e2 (dirD e2 (dirD e2 U1)) q))) := by
    have hsub' := congrArg (Re * ·) hsub
    field_simp at hsub' ⊢
    linear_combination hsub' - Re * (dirD e1 U2 q - dirD e2 U1 q) * hdiv_q
  exact mul_left_cancel₀ hRe hmul

/-- Horizontal velocity component of the Taylor–Green decaying vortex benchmark. -/
def taylorGreenU1 (Re x y t : ℝ) : ℝ :=
  -Real.cos x * Real.sin y * Real.exp (-2 * t / Re)

/-- Unfolding lemma for `taylorGreenU1`. -/
theorem taylorGreenU1_def (Re x y t : ℝ) :
    taylorGreenU1 Re x y t = -Real.cos x * Real.sin y * Real.exp (-2 * t / Re) := by rfl

/-- Vertical velocity component of the Taylor–Green decaying vortex benchmark. -/
def taylorGreenU2 (Re x y t : ℝ) : ℝ :=
  Real.sin x * Real.cos y * Real.exp (-2 * t / Re)

/-- Unfolding lemma for `taylorGreenU2`. -/
theorem taylorGreenU2_def (Re x y t : ℝ) :
    taylorGreenU2 Re x y t = Real.sin x * Real.cos y * Real.exp (-2 * t / Re) := by rfl

/-- Pressure field of the Taylor–Green decaying vortex benchmark. -/
def taylorGreenP (Re x y t : ℝ) : ℝ :=
  -(1 / 4) * (Real.cos (2 * x) + Real.cos (2 * y)) * Real.exp (-4 * t / Re)

/-- Unfolding lemma for `taylorGreenP`. -/
theorem taylorGreenP_def (Re x y t : ℝ) :
    taylorGreenP Re x y t =
      -(1 / 4) * (Real.cos (2 * x) + Real.cos (2 * y)) * Real.exp (-4 * t / Re) := by rfl

/-- Closed-form scalar vorticity $w(x, y, t) = 2 \cos x \cos y e^{-2t/\mathrm{Re}}$ of the
Taylor–Green decaying vortex. -/
theorem taylorGreen_vorticity (Re : ℝ) (_hRe : Re ≠ 0) (x y t : ℝ) :
    vorticity2D (taylorGreenU1 Re) (taylorGreenU2 Re) x y t =
      2 * Real.cos x * Real.cos y * Real.exp (-2 * t / Re) := by
  have hx : HasDerivAt (fun ξ ↦ taylorGreenU2 Re ξ y t)
      (Real.cos x * Real.cos y * Real.exp (-2 * t / Re)) x := by
    convert ((Real.hasDerivAt_sin x).mul_const (Real.cos y)).mul_const
      (Real.exp (-2 * t / Re)) using 1
    ext ξ; simp [taylorGreenU2_def]
  have hy : HasDerivAt (fun η ↦ taylorGreenU1 Re x η t)
      (-Real.cos x * Real.cos y * Real.exp (-2 * t / Re)) y := by
    convert ((Real.hasDerivAt_sin y).const_mul (-Real.cos x)).mul_const
      (Real.exp (-2 * t / Re)) using 1
    ext η; simp [taylorGreenU1_def]
  rw [vorticity2D_def, hx.deriv, hy.deriv]; ring

/-- Incompressibility $\partial u^{(1)} / \partial x + \partial u^{(2)} / \partial y = 0$ of the
Taylor–Green decaying vortex. -/
theorem taylorGreen_div_zero (Re : ℝ) (_hRe : Re ≠ 0) (x y t : ℝ) :
    deriv (fun ξ ↦ taylorGreenU1 Re ξ y t) x + deriv (fun η ↦ taylorGreenU2 Re x η t) y = 0 := by
  have hx : HasDerivAt (fun ξ ↦ taylorGreenU1 Re ξ y t)
      (Real.sin x * Real.sin y * Real.exp (-2 * t / Re)) x := by
    convert (((Real.hasDerivAt_cos x).neg).mul_const (Real.sin y)).mul_const
      (Real.exp (-2 * t / Re)) using 1
    · ext ξ; simp [taylorGreenU1_def]
    · ring
  have hy : HasDerivAt (fun η ↦ taylorGreenU2 Re x η t)
      (-Real.sin x * Real.sin y * Real.exp (-2 * t / Re)) y := by
    convert ((Real.hasDerivAt_cos y).const_mul (Real.sin x)).mul_const
      (Real.exp (-2 * t / Re)) using 1
    · ext η; simp [taylorGreenU2_def]
    · ring
  rw [hx.deriv, hy.deriv]; ring

/-- The Taylor–Green decaying vortex explicitly satisfies the 2D vorticity transport PDE
$w_t + u^{(1)} w_x + u^{(2)} w_y = \frac{1}{\mathrm{Re}}(w_{xx} + w_{yy})$ for
$\mathrm{Re} \ne 0$. -/
theorem taylorGreen_vorticity_pde {Re : ℝ} (hRe : Re ≠ 0) (x y t : ℝ) :
    deriv (fun τ ↦ vorticity2D (taylorGreenU1 Re) (taylorGreenU2 Re) x y τ) t +
      taylorGreenU1 Re x y t *
        deriv (fun ξ ↦ vorticity2D (taylorGreenU1 Re) (taylorGreenU2 Re) ξ y t) x +
      taylorGreenU2 Re x y t *
        deriv (fun η ↦ vorticity2D (taylorGreenU1 Re) (taylorGreenU2 Re) x η t) y =
    (1 / Re) *
      (iteratedDeriv 2 (fun ξ ↦ vorticity2D (taylorGreenU1 Re) (taylorGreenU2 Re) ξ y t) x +
        iteratedDeriv 2 (fun η ↦ vorticity2D (taylorGreenU1 Re) (taylorGreenU2 Re) x η t) y) := by
  have hw : ∀ a b c : ℝ, vorticity2D (taylorGreenU1 Re) (taylorGreenU2 Re) a b c =
      2 * Real.cos a * Real.cos b * Real.exp (-2 * c / Re) :=
    fun a b c ↦ taylorGreen_vorticity Re hRe a b c
  have hcos : ∀ A θ : ℝ, deriv (fun s ↦ A * Real.cos s) θ = -A * Real.sin θ := fun A θ ↦ by
    convert ((Real.hasDerivAt_cos θ).const_mul A).deriv using 1; ring
  have hsin : ∀ A θ : ℝ, deriv (fun s ↦ A * Real.sin s) θ = A * Real.cos θ := fun A θ ↦ by
    convert ((Real.hasDerivAt_sin θ).const_mul A).deriv using 1
  have ht : deriv (fun τ ↦ vorticity2D (taylorGreenU1 Re) (taylorGreenU2 Re) x y τ) t =
      -(4 / Re) * Real.cos x * Real.cos y * Real.exp (-2 * t / Re) := by
    have hfun : (fun τ ↦ vorticity2D (taylorGreenU1 Re) (taylorGreenU2 Re) x y τ) =
        fun τ ↦ (2 * Real.cos x * Real.cos y) * Real.exp ((-2 / Re) * τ) := by
      ext τ; rw [hw, show -2 * τ / Re = (-2 / Re) * τ by ring]
    have hd : HasDerivAt (fun τ ↦ (2 * Real.cos x * Real.cos y) * Real.exp ((-2 / Re) * τ))
        (-(4 / Re) * Real.cos x * Real.cos y * Real.exp (-2 * t / Re)) t := by
      convert (hasDerivAt_const_mul_id (-2 / Re) t).exp.const_mul
        (2 * Real.cos x * Real.cos y) using 1
      rw [show (-2 / Re) * t = -2 * t / Re by ring]; ring
    rw [hfun, hd.deriv]
  have hx : deriv (fun ξ ↦ vorticity2D (taylorGreenU1 Re) (taylorGreenU2 Re) ξ y t) x =
      -2 * Real.sin x * Real.cos y * Real.exp (-2 * t / Re) := by
    have hfun : (fun ξ ↦ vorticity2D (taylorGreenU1 Re) (taylorGreenU2 Re) ξ y t) =
        fun ξ ↦ (2 * Real.cos y * Real.exp (-2 * t / Re)) * Real.cos ξ := by
      ext ξ; rw [hw]; ring
    rw [hfun, hcos]; ring
  have hy : deriv (fun η ↦ vorticity2D (taylorGreenU1 Re) (taylorGreenU2 Re) x η t) y =
      -2 * Real.cos x * Real.sin y * Real.exp (-2 * t / Re) := by
    have hfun : (fun η ↦ vorticity2D (taylorGreenU1 Re) (taylorGreenU2 Re) x η t) =
        fun η ↦ (2 * Real.cos x * Real.exp (-2 * t / Re)) * Real.cos η := by
      ext η; rw [hw]; ring
    rw [hfun, hcos]; ring
  have hxx : iteratedDeriv 2 (fun ξ ↦ vorticity2D (taylorGreenU1 Re) (taylorGreenU2 Re) ξ y t) x =
      -2 * Real.cos x * Real.cos y * Real.exp (-2 * t / Re) := by
    have hfun : (fun ξ ↦ vorticity2D (taylorGreenU1 Re) (taylorGreenU2 Re) ξ y t) =
        fun ξ ↦ (2 * Real.cos y * Real.exp (-2 * t / Re)) * Real.cos ξ := by
      ext ξ; rw [hw]; ring
    have hd1 : deriv (fun ξ ↦ (2 * Real.cos y * Real.exp (-2 * t / Re)) * Real.cos ξ) =
        fun ξ ↦ (-(2 * Real.cos y * Real.exp (-2 * t / Re))) * Real.sin ξ :=
      funext fun ξ ↦ by rw [hcos]
    rw [hfun, iteratedDeriv_two_apply, hd1, hsin]; ring
  have hyy : iteratedDeriv 2 (fun η ↦ vorticity2D (taylorGreenU1 Re) (taylorGreenU2 Re) x η t) y =
      -2 * Real.cos x * Real.cos y * Real.exp (-2 * t / Re) := by
    have hfun : (fun η ↦ vorticity2D (taylorGreenU1 Re) (taylorGreenU2 Re) x η t) =
        fun η ↦ (2 * Real.cos x * Real.exp (-2 * t / Re)) * Real.cos η := by
      ext η; rw [hw]; ring
    have hd1 : deriv (fun η ↦ (2 * Real.cos x * Real.exp (-2 * t / Re)) * Real.cos η) =
        fun η ↦ (-(2 * Real.cos x * Real.exp (-2 * t / Re))) * Real.sin η :=
      funext fun η ↦ by rw [hcos]
    rw [hfun, iteratedDeriv_two_apply, hd1, hsin]; ring
  rw [ht, hx, hy, hxx, hyy, taylorGreenU1_def, taylorGreenU2_def]
  field_simp; ring

/-- Horizontal Navier–Stokes momentum equation
$u^{(1)}_t + u^{(1)} u^{(1)}_x + u^{(2)} u^{(1)}_y = -p_x + \frac{1}{\mathrm{Re}}(u^{(1)}_{xx}
+ u^{(1)}_{yy})$ for the Taylor–Green decaying vortex. -/
theorem taylorGreen_momentum_x (Re : ℝ) (hRe : Re ≠ 0) (x y t : ℝ) :
    deriv (fun τ ↦ taylorGreenU1 Re x y τ) t +
      taylorGreenU1 Re x y t * deriv (fun ξ ↦ taylorGreenU1 Re ξ y t) x +
      taylorGreenU2 Re x y t * deriv (fun η ↦ taylorGreenU1 Re x η t) y =
    -deriv (fun ξ ↦ taylorGreenP Re ξ y t) x +
      (1 / Re) * (iteratedDeriv 2 (fun ξ ↦ taylorGreenU1 Re ξ y t) x +
        iteratedDeriv 2 (fun η ↦ taylorGreenU1 Re x η t) y) := by
  have hu1_t : deriv (fun τ ↦ taylorGreenU1 Re x y τ) t =
      (2 / Re) * Real.cos x * Real.sin y * Real.exp (-2 * t / Re) := by
    have hfun : (fun τ ↦ taylorGreenU1 Re x y τ) =
        fun τ ↦ (-Real.cos x * Real.sin y) * Real.exp ((-2 / Re) * τ) := by
      ext τ; rw [taylorGreenU1_def, show -2 * τ / Re = (-2 / Re) * τ by ring]
    have hd : HasDerivAt (fun τ ↦ (-Real.cos x * Real.sin y) * Real.exp ((-2 / Re) * τ))
        ((2 / Re) * Real.cos x * Real.sin y * Real.exp (-2 * t / Re)) t := by
      convert (hasDerivAt_const_mul_id (-2 / Re) t).exp.const_mul
        (-Real.cos x * Real.sin y) using 1
      rw [show (-2 / Re) * t = -2 * t / Re by ring]; ring
    rw [hfun, hd.deriv]
  have hu1_x : deriv (fun ξ ↦ taylorGreenU1 Re ξ y t) x =
      Real.sin x * Real.sin y * Real.exp (-2 * t / Re) := by
    have hd : HasDerivAt (fun ξ ↦ taylorGreenU1 Re ξ y t)
        (Real.sin x * Real.sin y * Real.exp (-2 * t / Re)) x := by
      convert (((Real.hasDerivAt_cos x).neg).mul_const (Real.sin y)).mul_const
        (Real.exp (-2 * t / Re)) using 1
      · ext ξ; simp [taylorGreenU1_def]
      · ring
    exact hd.deriv
  have hu1_y : deriv (fun η ↦ taylorGreenU1 Re x η t) y =
      -Real.cos x * Real.cos y * Real.exp (-2 * t / Re) := by
    have hd : HasDerivAt (fun η ↦ taylorGreenU1 Re x η t)
        (-Real.cos x * Real.cos y * Real.exp (-2 * t / Re)) y := by
      convert ((Real.hasDerivAt_sin y).const_mul (-Real.cos x)).mul_const
        (Real.exp (-2 * t / Re)) using 1
      ext η; simp [taylorGreenU1_def]
    exact hd.deriv
  have hu1_xx : iteratedDeriv 2 (fun ξ ↦ taylorGreenU1 Re ξ y t) x =
      Real.cos x * Real.sin y * Real.exp (-2 * t / Re) := by
    have hd1 : deriv (fun ξ ↦ taylorGreenU1 Re ξ y t) =
        fun ξ ↦ Real.sin ξ * (Real.sin y * Real.exp (-2 * t / Re)) := funext fun ξ ↦ by
      have hd : HasDerivAt (fun z ↦ taylorGreenU1 Re z y t)
          (Real.sin ξ * (Real.sin y * Real.exp (-2 * t / Re))) ξ := by
        convert (((Real.hasDerivAt_cos ξ).neg).mul_const (Real.sin y)).mul_const
          (Real.exp (-2 * t / Re)) using 1
        · ext z; simp [taylorGreenU1_def]
        · ring
      exact hd.deriv
    have hd2 : HasDerivAt (fun ξ ↦ Real.sin ξ * (Real.sin y * Real.exp (-2 * t / Re)))
        (Real.cos x * Real.sin y * Real.exp (-2 * t / Re)) x := by
      convert (Real.hasDerivAt_sin x).mul_const (Real.sin y * Real.exp (-2 * t / Re)) using 1
      ring
    rw [iteratedDeriv_two_apply, hd1, hd2.deriv]
  have hu1_yy : iteratedDeriv 2 (fun η ↦ taylorGreenU1 Re x η t) y =
      Real.cos x * Real.sin y * Real.exp (-2 * t / Re) := by
    have hd1 : deriv (fun η ↦ taylorGreenU1 Re x η t) =
        fun η ↦ (-Real.cos x * Real.exp (-2 * t / Re)) * Real.cos η := funext fun η ↦ by
      have hd : HasDerivAt (fun z ↦ taylorGreenU1 Re x z t)
          ((-Real.cos x * Real.exp (-2 * t / Re)) * Real.cos η) η := by
        convert ((Real.hasDerivAt_sin η).const_mul (-Real.cos x)).mul_const
          (Real.exp (-2 * t / Re)) using 1
        · ext z; simp [taylorGreenU1_def]
        · ring
      exact hd.deriv
    have hd2 : HasDerivAt (fun η ↦ (-Real.cos x * Real.exp (-2 * t / Re)) * Real.cos η)
        (Real.cos x * Real.sin y * Real.exp (-2 * t / Re)) y := by
      convert (Real.hasDerivAt_cos y).const_mul (-Real.cos x * Real.exp (-2 * t / Re)) using 1
      ring
    rw [iteratedDeriv_two_apply, hd1, hd2.deriv]
  have hp_x : deriv (fun ξ ↦ taylorGreenP Re ξ y t) x =
      (1 / 2) * Real.sin (2 * x) * Real.exp (-4 * t / Re) := by
    have hfun : (fun ξ ↦ taylorGreenP Re ξ y t) =
        fun ξ ↦ (-(1 / 4) * (Real.cos (2 * ξ) + Real.cos (2 * y))) * Real.exp (-4 * t / Re) := by
      ext ξ; rw [taylorGreenP_def]
    have hd : HasDerivAt
        (fun ξ ↦ (-(1 / 4) * (Real.cos (2 * ξ) + Real.cos (2 * y))) * Real.exp (-4 * t / Re))
        ((1 / 2) * Real.sin (2 * x) * Real.exp (-4 * t / Re)) x := by
      convert ((((hasDerivAt_const_mul_id 2 x).cos.add_const (Real.cos (2 * y))).const_mul
        (-(1 / 4))).mul_const (Real.exp (-4 * t / Re))) using 1
      ring
    rw [hfun, hd.deriv]
  rw [hu1_t, hu1_x, hu1_y, hu1_xx, hu1_yy, hp_x, taylorGreenU1_def, taylorGreenU2_def,
    Real.sin_two_mul x]
  have hexp : Real.exp (-4 * t / Re) = Real.exp (-2 * t / Re) * Real.exp (-2 * t / Re) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hexp]
  have htrig : Real.sin y ^ 2 + Real.cos y ^ 2 = 1 := Real.sin_sq_add_cos_sq y
  have hre1 : Re * (1 / Re) = 1 := mul_one_div_cancel hRe
  have hre2 : Re * (2 / Re) = 2 := mul_div_cancel₀ 2 hRe
  apply mul_left_cancel₀ hRe
  linear_combination (Real.cos x * Real.sin y * Real.exp (-2 * t / Re)) * hre2 -
    (2 * Real.cos x * Real.sin y * Real.exp (-2 * t / Re)) * hre1 -
    (Re * Real.sin x * Real.cos x * Real.exp (-2 * t / Re) * Real.exp (-2 * t / Re)) * htrig

/-- Vertical Navier–Stokes momentum equation
$u^{(2)}_t + u^{(1)} u^{(2)}_x + u^{(2)} u^{(2)}_y = -p_y + \frac{1}{\mathrm{Re}}(u^{(2)}_{xx}
+ u^{(2)}_{yy})$ for the Taylor–Green decaying vortex. -/
theorem taylorGreen_momentum_y (Re : ℝ) (hRe : Re ≠ 0) (x y t : ℝ) :
    deriv (fun τ ↦ taylorGreenU2 Re x y τ) t +
      taylorGreenU1 Re x y t * deriv (fun ξ ↦ taylorGreenU2 Re ξ y t) x +
      taylorGreenU2 Re x y t * deriv (fun η ↦ taylorGreenU2 Re x η t) y =
    -deriv (fun η ↦ taylorGreenP Re x η t) y +
      (1 / Re) * (iteratedDeriv 2 (fun ξ ↦ taylorGreenU2 Re ξ y t) x +
        iteratedDeriv 2 (fun η ↦ taylorGreenU2 Re x η t) y) := by
  have hu2_t : deriv (fun τ ↦ taylorGreenU2 Re x y τ) t =
      -(2 / Re) * Real.sin x * Real.cos y * Real.exp (-2 * t / Re) := by
    have hfun : (fun τ ↦ taylorGreenU2 Re x y τ) =
        fun τ ↦ (Real.sin x * Real.cos y) * Real.exp ((-2 / Re) * τ) := by
      ext τ; rw [taylorGreenU2_def, show -2 * τ / Re = (-2 / Re) * τ by ring]
    have hd : HasDerivAt (fun τ ↦ (Real.sin x * Real.cos y) * Real.exp ((-2 / Re) * τ))
        (-(2 / Re) * Real.sin x * Real.cos y * Real.exp (-2 * t / Re)) t := by
      convert (hasDerivAt_const_mul_id (-2 / Re) t).exp.const_mul
        (Real.sin x * Real.cos y) using 1
      rw [show (-2 / Re) * t = -2 * t / Re by ring]; ring
    rw [hfun, hd.deriv]
  have hu2_x : deriv (fun ξ ↦ taylorGreenU2 Re ξ y t) x =
      Real.cos x * Real.cos y * Real.exp (-2 * t / Re) := by
    have hd : HasDerivAt (fun ξ ↦ taylorGreenU2 Re ξ y t)
        (Real.cos x * Real.cos y * Real.exp (-2 * t / Re)) x := by
      convert ((Real.hasDerivAt_sin x).mul_const (Real.cos y)).mul_const
        (Real.exp (-2 * t / Re)) using 1
      ext ξ; simp [taylorGreenU2_def]
    exact hd.deriv
  have hu2_y : deriv (fun η ↦ taylorGreenU2 Re x η t) y =
      -Real.sin x * Real.sin y * Real.exp (-2 * t / Re) := by
    have hd : HasDerivAt (fun η ↦ taylorGreenU2 Re x η t)
        (-Real.sin x * Real.sin y * Real.exp (-2 * t / Re)) y := by
      convert ((Real.hasDerivAt_cos y).const_mul (Real.sin x)).mul_const
        (Real.exp (-2 * t / Re)) using 1
      · ext η; simp [taylorGreenU2_def]
      · ring
    exact hd.deriv
  have hu2_xx : iteratedDeriv 2 (fun ξ ↦ taylorGreenU2 Re ξ y t) x =
      -Real.sin x * Real.cos y * Real.exp (-2 * t / Re) := by
    have hd1 : deriv (fun ξ ↦ taylorGreenU2 Re ξ y t) =
        fun ξ ↦ Real.cos ξ * (Real.cos y * Real.exp (-2 * t / Re)) := funext fun ξ ↦ by
      have hd : HasDerivAt (fun z ↦ taylorGreenU2 Re z y t)
          (Real.cos ξ * (Real.cos y * Real.exp (-2 * t / Re))) ξ := by
        convert ((Real.hasDerivAt_sin ξ).mul_const (Real.cos y)).mul_const
          (Real.exp (-2 * t / Re)) using 1
        · ext z; simp [taylorGreenU2_def]
        · ring
      exact hd.deriv
    have hd2 : HasDerivAt (fun ξ ↦ Real.cos ξ * (Real.cos y * Real.exp (-2 * t / Re)))
        (-Real.sin x * Real.cos y * Real.exp (-2 * t / Re)) x := by
      convert (Real.hasDerivAt_cos x).mul_const (Real.cos y * Real.exp (-2 * t / Re)) using 1
      ring
    rw [iteratedDeriv_two_apply, hd1, hd2.deriv]
  have hu2_yy : iteratedDeriv 2 (fun η ↦ taylorGreenU2 Re x η t) y =
      -Real.sin x * Real.cos y * Real.exp (-2 * t / Re) := by
    have hd1 : deriv (fun η ↦ taylorGreenU2 Re x η t) =
        fun η ↦ (-Real.sin x * Real.exp (-2 * t / Re)) * Real.sin η := funext fun η ↦ by
      have hd : HasDerivAt (fun z ↦ taylorGreenU2 Re x z t)
          ((-Real.sin x * Real.exp (-2 * t / Re)) * Real.sin η) η := by
        convert ((Real.hasDerivAt_cos η).const_mul (Real.sin x)).mul_const
          (Real.exp (-2 * t / Re)) using 1
        · ext z; simp [taylorGreenU2_def]
        · ring
      exact hd.deriv
    have hd2 : HasDerivAt (fun η ↦ (-Real.sin x * Real.exp (-2 * t / Re)) * Real.sin η)
        (-Real.sin x * Real.cos y * Real.exp (-2 * t / Re)) y := by
      convert (Real.hasDerivAt_sin y).const_mul (-Real.sin x * Real.exp (-2 * t / Re)) using 1
      ring
    rw [iteratedDeriv_two_apply, hd1, hd2.deriv]
  have hp_y : deriv (fun η ↦ taylorGreenP Re x η t) y =
      (1 / 2) * Real.sin (2 * y) * Real.exp (-4 * t / Re) := by
    have hfun : (fun η ↦ taylorGreenP Re x η t) =
        fun η ↦ (-(1 / 4) * (Real.cos (2 * x) + Real.cos (2 * η))) * Real.exp (-4 * t / Re) := by
      ext η; rw [taylorGreenP_def]
    have hd : HasDerivAt
        (fun η ↦ (-(1 / 4) * (Real.cos (2 * x) + Real.cos (2 * η))) * Real.exp (-4 * t / Re))
        ((1 / 2) * Real.sin (2 * y) * Real.exp (-4 * t / Re)) y := by
      convert ((((hasDerivAt_const_mul_id 2 y).cos.const_add (Real.cos (2 * x))).const_mul
        (-(1 / 4))).mul_const (Real.exp (-4 * t / Re))) using 1
      ring
    rw [hfun, hd.deriv]
  rw [hu2_t, hu2_x, hu2_y, hu2_xx, hu2_yy, hp_y, taylorGreenU1_def, taylorGreenU2_def,
    Real.sin_two_mul y]
  have hexp : Real.exp (-4 * t / Re) = Real.exp (-2 * t / Re) * Real.exp (-2 * t / Re) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hexp]
  have htrig : Real.sin x ^ 2 + Real.cos x ^ 2 = 1 := Real.sin_sq_add_cos_sq x
  have hre1 : Re * (1 / Re) = 1 := mul_one_div_cancel hRe
  have hre2 : Re * (2 / Re) = 2 := mul_div_cancel₀ 2 hRe
  apply mul_left_cancel₀ hRe
  linear_combination -(Real.sin x * Real.cos y * Real.exp (-2 * t / Re)) * hre2 -
    (-2 * Real.sin x * Real.cos y * Real.exp (-2 * t / Re)) * hre1 -
    (Re * Real.sin y * Real.cos y * Real.exp (-2 * t / Re) * Real.exp (-2 * t / Re)) * htrig

/-- Direct non-vacuous instantiation of `navierStokes_vorticity_transport` on the smooth
Taylor–Green decaying vortex solution `(taylorGreenU1 Re, taylorGreenU2 Re, taylorGreenP Re)`
over `Set.univ`. -/
theorem taylorGreen_vorticity_transport_via_navierStokes (Re : ℝ) (hRe : Re ≠ 0) (x y t : ℝ) :
    deriv (fun τ ↦ vorticity2D (taylorGreenU1 Re) (taylorGreenU2 Re) x y τ) t +
      taylorGreenU1 Re x y t *
        deriv (fun ξ ↦ vorticity2D (taylorGreenU1 Re) (taylorGreenU2 Re) ξ y t) x +
      taylorGreenU2 Re x y t *
        deriv (fun η ↦ vorticity2D (taylorGreenU1 Re) (taylorGreenU2 Re) x η t) y =
    (1 / Re) *
      (iteratedDeriv 2 (fun ξ ↦ vorticity2D (taylorGreenU1 Re) (taylorGreenU2 Re) ξ y t) x +
        iteratedDeriv 2 (fun η ↦ vorticity2D (taylorGreenU1 Re) (taylorGreenU2 Re) x η t) y) := by
  have h1 : ContDiff ℝ (3 : ℕ∞) (fun q : ℝ × ℝ × ℝ ↦ q.1) := contDiff_fst
  have h2 : ContDiff ℝ (3 : ℕ∞) (fun q : ℝ × ℝ × ℝ ↦ q.2.1) := contDiff_fst.comp contDiff_snd
  have h3 : ContDiff ℝ (3 : ℕ∞) (fun q : ℝ × ℝ × ℝ ↦ q.2.2) := contDiff_snd.comp contDiff_snd
  have hu1 : ContDiffOn ℝ 3
      (fun q : ℝ × ℝ × ℝ ↦ taylorGreenU1 Re q.1 q.2.1 q.2.2) Set.univ := by
    simpa [taylorGreenU1_def] using
      (((h1.cos.neg).mul h2.sin).mul
        (((contDiff_const (c := (2 : ℝ)).mul h3).neg).div_const Re).exp).contDiffOn
  have hu2 : ContDiffOn ℝ 3
      (fun q : ℝ × ℝ × ℝ ↦ taylorGreenU2 Re q.1 q.2.1 q.2.2) Set.univ := by
    simpa [taylorGreenU2_def] using
      ((h1.sin.mul h2.cos).mul
        (((contDiff_const (c := (2 : ℝ)).mul h3).neg).div_const Re).exp).contDiffOn
  have hp : ContDiffOn ℝ 2
      (fun q : ℝ × ℝ × ℝ ↦ taylorGreenP Re q.1 q.2.1 q.2.2) Set.univ := by
    have p1 : ContDiff ℝ (2 : ℕ∞) (fun q : ℝ × ℝ × ℝ ↦ q.1) := contDiff_fst
    have p2 : ContDiff ℝ (2 : ℕ∞) (fun q : ℝ × ℝ × ℝ ↦ q.2.1) := contDiff_fst.comp contDiff_snd
    have p3 : ContDiff ℝ (2 : ℕ∞) (fun q : ℝ × ℝ × ℝ ↦ q.2.2) := contDiff_snd.comp contDiff_snd
    simpa [taylorGreenP_def] using
      ((contDiff_const (c := -(1 / 4 : ℝ)).mul
        ((contDiff_const (c := (2 : ℝ)).mul p1).cos.add
          (contDiff_const (c := (2 : ℝ)).mul p2).cos)).mul
        (((contDiff_const (c := (4 : ℝ)).mul p3).neg).div_const Re).exp).contDiffOn
  exact navierStokes_vorticity_transport (taylorGreenU1 Re) (taylorGreenU2 Re) (taylorGreenP Re) Re
    hRe Set.univ isOpen_univ hu1 hu2 hp
    (fun q _ ↦ taylorGreen_div_zero Re hRe q.1 q.2.1 q.2.2)
    (fun q _ ↦ taylorGreen_momentum_x Re hRe q.1 q.2.1 q.2.2)
    (fun q _ ↦ taylorGreen_momentum_y Re hRe q.1 q.2.1 q.2.2)
    x y t (Set.mem_univ _)

end Papers.arxiv_2212_07477
