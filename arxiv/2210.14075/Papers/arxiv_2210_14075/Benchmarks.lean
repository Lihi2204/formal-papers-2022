module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingcheng Lu, James D. Baeder,
   "Non-Oscillatory Limited-Time Integration for Conservation Laws and Convection-Diffusion
   Equations", arXiv:2210.14075 (v1), https://arxiv.org/abs/2210.14075. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.CompressibleEuler.EntropyPair
public import PaperLib.Analysis.PDE.CompressibleEuler
public import Mathlib.Analysis.Complex.Trigonometric
public import Papers.arxiv_2210_14075.TimeLimiters

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Numerical Benchmarks and PDE Model Verification

Formalization of the continuous PDE models, initial data, characteristic-wise Lax–Friedrichs
flux splitting, parabolic diffusion coefficients, and exact/counterexample vortex solutions from
Section 5 of Jingcheng Lu and James D. Baeder, "Non-Oscillatory Limited-Time Integration for
Conservation Laws and Convection-Diffusion Equations" (`arXiv:2210.14075v1`):

1. **1D linear advection (Section 5.1)**: the smooth exact solution `advectSin4Exact` with
   `2π`-periodicity in space and time, `[0, 1]` range, and exact PDE verification, plus the
   piecewise multi-wave profile `multiWaveInit`.
2. **1D inviscid Burgers' equation (Section 5.2)**: `burgers1DFlux`, exact derivative, and the
   Rankine–Hugoniot shock speed `(u_L + u_R) / 2`.
3. **1D compressible Euler equations (Section 5.3)**: canonical conservative-state bridge to
   `CompressibleEuler.eulerFlux` (`d = 1`, `γ = 7 / 5`), exact Fréchet flux Jacobian, right
   eigenvector matrix and its explicit inverse, exact diagonalization, bridge to
   `TauCeti.PDE.CompressibleEuler.normalFluxJacobian` along `n = (1, 0, 0)`, characteristic-wise
   Lax–Friedrichs splitting (Eq. (5.1)) with identity and consistency proofs, and
   admissibility of the Sod, Lax, and Osher–Shu initial states.
4. **1D convection-diffusion benchmarks (Section 5.4)**: discontinuous and smooth hyperbolic
   tangent viscosity profiles for viscous Burgers and 1D Buckley–Leverett, strict `(0, 1)` bounds,
   parabolicity `∂_s (ε ν(u) s) > 0`, and Buckley–Leverett flux bounds `[0, 1]`.
5. **2D benchmarks & isentropic vortex (Section 5.5)**: 2D Buckley–Leverett fluxes and initial
   data, canonical bridge between 2D Euler conservative states and
   `TauCeti.PDE.CompressibleEuler.shuVortex`, admissibility and exact 2D Euler PDE verification of
   `vortexRepaired`, and explicit `x`-momentum PDE residual counterexample for the literal
   printed formula `vortexLiteral`.

## Main declarations

- `advectSin4Exact`, `advectSin4Exact_solves_pde`, `multiWaveInit`
- `burgers1DFlux`, `hasDerivAt_burgers1DFlux`, `burgers1D_rankineHugoniot`
- `euler1DToCons`, `consToEuler1D`, `euler1DFlux`, `euler1DPressure`, `euler1DJacobian`,
  `euler1DRightEig`, `euler1DRightEigInv`, `euler1DEigenvalues`, `hasFDerivAt_euler1DFlux`,
  `euler1DRightEigInv_mul`, `euler1DRightEig_mul_inv`, `euler1DJacobian_mul_rightEig`,
  `normalFluxJacobian_embed1D`, `euler1DCharLFFluxPlus`, `euler1DCharLFFluxMinus`,
  `euler1DCharLFNumericalFlux`, `euler1DCharLF_rightEig_dissipation`, `sodInit_admissible`,
  `laxInit_admissible`, `osherShuInit_admissible`
- `viscousBurgersDiffDisc`, `viscousBurgersDiffSmooth`, `viscousBurgersDissFlux`,
  `isParabolicDiffusiveFlux_viscousBurgersDissFlux`, `bl1DFlux`, `bl1DFlux_lipschitz`,
  `bl1DDiffSmooth`, `bl1DDissFlux`, `isParabolicDiffusiveFlux_bl1DDissFlux`
- `bl2DF`, `bl2DG`, `bl2DInit`, `vortexRepaired`, `vortexRepaired_eq_shuVortex`,
  `vortexRepaired_solves_pde`, `vortexLiteral`, `vortexLiteral_xMom_residual_at_6_5_0`,
  `vortexLiteral_not_eulerSolution`

## Source correspondence

Corresponds to `main.tex`, Section 5 (lines 380–820):
- Section 5.1: `advectSin4Exact`, `multiWaveInit`.
- Section 5.2: `burgers1DFlux`, `burgers1D_rankineHugoniot`.
- Section 5.3 & Eq. (5.1): 1D Euler flux/eigensystem, characteristic Lax–Friedrichs
  splitting, Sod, Lax, and Osher–Shu initial data.
- Section 5.4: viscous Burgers and viscous Buckley–Leverett convection-diffusion models.
- Section 5.5: 2D Buckley–Leverett and 2D Euler isentropic vortex.

## Formalization notes

In Section 5.5 of `arXiv:2210.14075v1` (`main.tex` lines 780–784), the 2D isentropic vortex
perturbation defines `r = \bar{x}^2 + \bar{y}^2` instead of `r^2 = \bar{x}^2 + \bar{y}^2`, turning
the Gaussian exponents `0.5(1 - r^2)` and `1 - r^2` into `0.5(1 - (\bar{x}^2 + \bar{y}^2)^2)` and
`1 - (\bar{x}^2 + \bar{y}^2)^2`. Although `vortexLiteral` is everywhere smooth, physically
admissible, and satisfies `u(x, y, t) = u(x - t, y - t, 0)`, its `x`-momentum PDE residual at
`(6, 5, 0)` equals `ρ * (25 / (4 π^2)) * (2 - 1) > 0` (`vortexLiteral_xMom_residual_at_6_5_0`),
so `vortexLiteral` does not solve the 2D Euler equations (`vortexLiteral_not_eulerSolution`).
Replacing `r` by `r^2 = \bar{x}^2 + \bar{y}^2` yields `vortexRepaired`, which solves the 2D Euler
equations globally (`vortexRepaired_solves_pde`).
-/

public section

open scoped Matrix
noncomputable section

namespace Papers.arxiv_2210_14075

private lemma hasDerivAt_sq' {f : ℝ → ℝ} {a s : ℝ} (hf : HasDerivAt f a s) :
    HasDerivAt (fun r ↦ f r ^ 2) (2 * f s * a) s :=
  (hf.pow 2).congr_deriv (by ring)

/-! ### 1. One-Dimensional Linear Advection Benchmarks -/

section LinearAdvection

/-- Smooth exact traveling-wave solution $\sin^4((x - t)/2)$ of $\partial_t u + \partial_x u = 0$
on $[0, 2\pi]$. -/
def advectSin4Exact (x t : ℝ) : ℝ := (Real.sin ((x - t) / 2)) ^ 4
theorem advectSin4Exact_def (x t : ℝ) :
    advectSin4Exact x t = (Real.sin ((x - t) / 2)) ^ 4 := by rfl
@[simp, grind =] theorem advectSin4Exact_zero (x : ℝ) :
    advectSin4Exact x 0 = (Real.sin (x / 2)) ^ 4 := by simp [advectSin4Exact_def]

/-- Exact $2\pi$-periodicity of `advectSin4Exact` in the spatial variable $x$. -/
@[simp, grind =] theorem advectSin4Exact_add_two_pi_left (x t : ℝ) :
    advectSin4Exact (x + 2 * Real.pi) t = advectSin4Exact x t := by
  rw [advectSin4Exact_def, advectSin4Exact_def]
  rw [show (x + 2 * Real.pi - t) / 2 = (x - t) / 2 + Real.pi by ring, Real.sin_add_pi]; ring

/-- Exact $2\pi$-periodicity of `advectSin4Exact` in the time variable $t$. -/
@[simp, grind =] theorem advectSin4Exact_add_two_pi_right (x t : ℝ) :
    advectSin4Exact x (t + 2 * Real.pi) = advectSin4Exact x t := by
  rw [advectSin4Exact_def, advectSin4Exact_def]
  rw [show (x - (t + 2 * Real.pi)) / 2 = (x - t) / 2 - Real.pi by ring, Real.sin_sub_pi]; ring

theorem advectSin4Exact_periodic_x (t : ℝ) :
    Function.Periodic (fun x ↦ advectSin4Exact x t) (2 * Real.pi) :=
  fun x ↦ advectSin4Exact_add_two_pi_left x t
theorem advectSin4Exact_periodic_t (x : ℝ) :
    Function.Periodic (advectSin4Exact x) (2 * Real.pi) :=
  fun t ↦ advectSin4Exact_add_two_pi_right x t
theorem advectSin4Exact_nonneg (x t : ℝ) : 0 ≤ advectSin4Exact x t := by
  rw [advectSin4Exact_def]; positivity
theorem advectSin4Exact_le_one (x t : ℝ) : advectSin4Exact x t ≤ 1 := by
  rw [advectSin4Exact_def]
  have hsq : Real.sin ((x - t) / 2) ^ 2 ≤ 1 := by
    nlinarith [Real.sin_sq_add_cos_sq ((x - t) / 2), sq_nonneg (Real.cos ((x - t) / 2))]
  nlinarith [sq_nonneg (Real.sin ((x - t) / 2))]
theorem advectSin4Exact_mem_Icc (x t : ℝ) : advectSin4Exact x t ∈ Set.Icc 0 1 :=
  ⟨advectSin4Exact_nonneg x t, advectSin4Exact_le_one x t⟩
theorem hasDerivAt_advectSin4Exact_t (x t : ℝ) :
    HasDerivAt (fun s ↦ advectSin4Exact x s)
      (-2 * Real.sin ((x - t) / 2) ^ 3 * Real.cos ((x - t) / 2)) t := by
  have harg : HasDerivAt (fun s ↦ (x - s) / 2) (-(1 / 2 : ℝ)) t :=
    (((hasDerivAt_id t).const_sub x).div_const 2).congr_deriv (by ring)
  exact ((harg.sin.pow 4).congr_deriv (by ring))
theorem hasDerivAt_advectSin4Exact_x (x t : ℝ) :
    HasDerivAt (fun y ↦ advectSin4Exact y t)
      (2 * Real.sin ((x - t) / 2) ^ 3 * Real.cos ((x - t) / 2)) x := by
  have harg : HasDerivAt (fun y ↦ (y - t) / 2) (1 / 2 : ℝ) x :=
    (((hasDerivAt_id x).sub_const t).div_const 2).congr_deriv (by ring)
  exact ((harg.sin.pow 4).congr_deriv (by ring))

/-- `advectSin4Exact` satisfies $\partial_t u + \partial_x u = 0$ identically on $\mathbb{R}^2$. -/
theorem advectSin4Exact_solves_pde (x t : ℝ) :
    ∃ d_t d_x : ℝ,
      HasDerivAt (fun s ↦ advectSin4Exact x s) d_t t ∧
      HasDerivAt (fun y ↦ advectSin4Exact y t) d_x x ∧
      d_t + d_x = 0 :=
  ⟨_, _, hasDerivAt_advectSin4Exact_t x t, hasDerivAt_advectSin4Exact_x x t, by ring⟩
theorem advectSin4Exact_deriv_pde (x t : ℝ) :
    deriv (fun s ↦ advectSin4Exact x s) t + deriv (fun y ↦ advectSin4Exact y t) x = 0 := by
  rw [(hasDerivAt_advectSin4Exact_t x t).deriv, (hasDerivAt_advectSin4Exact_x x t).deriv]; ring

/-- Multi-wave initial profile on `[0, 2π]` parameterized by three subintervals
`[a₁, b₁]`, `[a₂, b₂]`, `[a₃, b₃]` (`main.tex:436` omits exact subinterval endpoints):
a $\sin^4(\pi x)$ lobe on `[a₁, b₁]`, a unit step on `[a₂, b₂]`, and a symmetric unit hat function
`1 - |2 * x - (a₃ + b₃)| / (b₃ - a₃)` on `[a₃, b₃]`. -/
def multiWaveInit (a₁ b₁ a₂ b₂ a₃ b₃ x : ℝ) : ℝ :=
  if a₁ ≤ x ∧ x ≤ b₁ then (Real.sin (Real.pi * x)) ^ 4
  else if a₂ ≤ x ∧ x ≤ b₂ then 1
  else if a₃ ≤ x ∧ x ≤ b₃ then 1 - |2 * x - (a₃ + b₃)| / (b₃ - a₃)
  else 0
theorem multiWaveInit_def (a₁ b₁ a₂ b₂ a₃ b₃ x : ℝ) :
    multiWaveInit a₁ b₁ a₂ b₂ a₃ b₃ x =
      if a₁ ≤ x ∧ x ≤ b₁ then (Real.sin (Real.pi * x)) ^ 4
      else if a₂ ≤ x ∧ x ≤ b₂ then 1
      else if a₃ ≤ x ∧ x ≤ b₃ then 1 - |2 * x - (a₃ + b₃)| / (b₃ - a₃)
      else 0 := by rfl
theorem multiWaveInit_of_mem_sin {a₁ b₁ a₂ b₂ a₃ b₃ x : ℝ} (hx : x ∈ Set.Icc a₁ b₁) :
    multiWaveInit a₁ b₁ a₂ b₂ a₃ b₃ x = (Real.sin (Real.pi * x)) ^ 4 := by
  rw [multiWaveInit_def]; exact ite_eq_left_iff.mpr fun h ↦ absurd ⟨hx.1, hx.2⟩ h
theorem multiWaveInit_of_mem_step {a₁ b₁ a₂ b₂ a₃ b₃ x : ℝ}
    (hd12 : Disjoint (Set.Icc a₁ b₁) (Set.Icc a₂ b₂)) (hx : x ∈ Set.Icc a₂ b₂) :
    multiWaveInit a₁ b₁ a₂ b₂ a₃ b₃ x = 1 := by
  have h1 : ¬ (a₁ ≤ x ∧ x ≤ b₁) := fun h ↦ Set.disjoint_right.mp hd12 hx h
  rw [multiWaveInit_def, ite_eq_right_iff.mpr fun h ↦ absurd h h1]
  exact ite_eq_left_iff.mpr fun h ↦ absurd ⟨hx.1, hx.2⟩ h
theorem multiWaveInit_of_mem_hat {a₁ b₁ a₂ b₂ a₃ b₃ x : ℝ}
    (hd13 : Disjoint (Set.Icc a₁ b₁) (Set.Icc a₃ b₃))
    (hd23 : Disjoint (Set.Icc a₂ b₂) (Set.Icc a₃ b₃)) (hx : x ∈ Set.Icc a₃ b₃) :
    multiWaveInit a₁ b₁ a₂ b₂ a₃ b₃ x = 1 - |2 * x - (a₃ + b₃)| / (b₃ - a₃) := by
  have h1 : ¬ (a₁ ≤ x ∧ x ≤ b₁) := fun h ↦ Set.disjoint_right.mp hd13 hx h
  have h2 : ¬ (a₂ ≤ x ∧ x ≤ b₂) := fun h ↦ Set.disjoint_right.mp hd23 hx h
  rw [multiWaveInit_def, ite_eq_right_iff.mpr fun h ↦ absurd h h1,
    ite_eq_right_iff.mpr fun h ↦ absurd h h2]
  exact ite_eq_left_iff.mpr fun h ↦ absurd ⟨hx.1, hx.2⟩ h
@[simp, grind =] theorem multiWaveInit_of_neg {a₁ b₁ a₂ b₂ a₃ b₃ x : ℝ}
    (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) (ha₃ : 0 ≤ a₃) (hx : x < 0) :
    multiWaveInit a₁ b₁ a₂ b₂ a₃ b₃ x = 0 := by
  rw [multiWaveInit_def]; split_ifs <;> first | rfl | linarith
@[simp, grind =] theorem multiWaveInit_of_two_pi_le {a₁ b₁ a₂ b₂ a₃ b₃ x : ℝ}
    (hb₁ : b₁ < 2 * Real.pi) (hb₂ : b₂ < 2 * Real.pi) (hb₃ : b₃ < 2 * Real.pi)
    (hx : 2 * Real.pi ≤ x) :
    multiWaveInit a₁ b₁ a₂ b₂ a₃ b₃ x = 0 := by
  rw [multiWaveInit_def]; split_ifs <;> first | rfl | linarith
theorem multiWaveInit_nonneg {a₁ b₁ a₂ b₂ a₃ b₃ : ℝ} (ha₃ : a₃ < b₃) (x : ℝ) :
    0 ≤ multiWaveInit a₁ b₁ a₂ b₂ a₃ b₃ x := by
  rw [multiWaveInit_def]; split_ifs with h1 h2 h3
  · positivity
  · norm_num
  · rw [sub_nonneg, div_le_one (sub_pos.mpr ha₃), abs_le]; constructor <;> linarith [h3.1, h3.2]
  · norm_num
theorem multiWaveInit_le_one {a₁ b₁ a₂ b₂ a₃ b₃ : ℝ} (ha₃ : a₃ < b₃) (x : ℝ) :
    multiWaveInit a₁ b₁ a₂ b₂ a₃ b₃ x ≤ 1 := by
  rw [multiWaveInit_def]; split_ifs with h1 h2 h3
  · have hsq : Real.sin (Real.pi * x) ^ 2 ≤ 1 := by
      nlinarith [Real.sin_sq_add_cos_sq (Real.pi * x), sq_nonneg (Real.cos (Real.pi * x))]
    nlinarith [sq_nonneg (Real.sin (Real.pi * x))]
  · norm_num
  · linarith [div_nonneg (abs_nonneg (2 * x - (a₃ + b₃))) (sub_pos.mpr ha₃).le]
  · norm_num
theorem multiWaveInit_mem_Icc {a₁ b₁ a₂ b₂ a₃ b₃ : ℝ} (ha₃ : a₃ < b₃) (x : ℝ) :
    multiWaveInit a₁ b₁ a₂ b₂ a₃ b₃ x ∈ Set.Icc 0 1 :=
  ⟨multiWaveInit_nonneg ha₃ x, multiWaveInit_le_one ha₃ x⟩

/-- Non-vacuity witness for `multiWaveInit` on disjoint subintervals `[0, 1]`, `[2, 3]`, `[4, 6]`
contained in `[0, 2π]`. -/
example (x : ℝ) :
    multiWaveInit 0 1 2 3 4 6 x ∈ Set.Icc 0 1 ∧
    multiWaveInit 0 1 2 3 4 6 (1 / 2) = 1 ∧
    multiWaveInit 0 1 2 3 4 6 (5 / 2) = 1 ∧
    multiWaveInit 0 1 2 3 4 6 5 = 1 := by
  have hd : ∀ {a₁ b₁ a₂ b₂ : ℝ}, b₁ < a₂ → Disjoint (Set.Icc a₁ b₁) (Set.Icc a₂ b₂) :=
    fun h ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦ by linarith [h1.2, h2.1]
  refine ⟨multiWaveInit_mem_Icc (by norm_num) x, ?_,
    multiWaveInit_of_mem_step (hd (by norm_num)) ⟨by norm_num, by norm_num⟩, ?_⟩
  · rw [multiWaveInit_of_mem_sin ⟨by norm_num, by norm_num⟩,
      show Real.pi * (1 / 2 : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two]; norm_num
  · rw [multiWaveInit_of_mem_hat (hd (by norm_num)) (hd (by norm_num)) ⟨by norm_num, by norm_num⟩]
    norm_num

end LinearAdvection

/-! ### 2. One-Dimensional Inviscid Burgers' Equation -/

section Burgers1D

/-- Quadratic flux $f(u) = u^2 / 2$ for the one-dimensional inviscid Burgers' equation. -/
def burgers1DFlux (u : ℝ) : ℝ := u ^ 2 / 2
theorem burgers1DFlux_def (u : ℝ) : burgers1DFlux u = u ^ 2 / 2 := by rfl
@[simp, grind =] theorem burgers1DFlux_zero : burgers1DFlux 0 = 0 := by simp [burgers1DFlux_def]
@[simp, grind =] theorem burgers1DFlux_neg (u : ℝ) : burgers1DFlux (-u) = burgers1DFlux u := by
  rw [burgers1DFlux_def, burgers1DFlux_def]; ring
theorem burgers1DFlux_nonneg (u : ℝ) : 0 ≤ burgers1DFlux u := by
  rw [burgers1DFlux_def]; positivity
theorem hasDerivAt_burgers1DFlux (u : ℝ) : HasDerivAt burgers1DFlux u u :=
  ((hasDerivAt_sq' (hasDerivAt_id u)).div_const 2).congr_deriv (by simp)

/-- Rankine–Hugoniot shock speed $(f(u_L) - f(u_R)) / (u_L - u_R) = (u_L + u_R) / 2$ for
$u_L \neq u_R$. -/
theorem burgers1D_rankineHugoniot {uL uR : ℝ} (h : uL ≠ uR) :
    (burgers1DFlux uL - burgers1DFlux uR) / (uL - uR) = (uL + uR) / 2 := by
  have hne : uL - uR ≠ 0 := sub_ne_zero.mpr h
  rw [burgers1DFlux_def, burgers1DFlux_def]; field_simp [hne]; ring

end Burgers1D

/-! ### 3. One-Dimensional Compressible Euler Equations and Characteristic Lax–Friedrichs -/

section Euler1D

/-- Standard diatomic ideal-gas adiabatic index $\gamma = 1.4 = 7 / 5$. -/
def euler1DGamma : ℝ := 7 / 5
theorem euler1DGamma_def : euler1DGamma = 7 / 5 := by rfl
theorem one_lt_euler1DGamma : 1 < euler1DGamma := by rw [euler1DGamma_def]; norm_num

/-- Embedding of a 1D conservative state $(\rho, \rho u, e) \in \mathbb{R}^3$ into
$\mathbb{R} \times \mathbb{R}^1 \times \mathbb{R}$. -/
def euler1DToCons (U : Fin 3 → ℝ) : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ :=
  (U 0, WithLp.toLp 2 (fun _ : Fin 1 ↦ U 1), U 2)

/-- Projection from $\mathbb{R} \times \mathbb{R}^1 \times \mathbb{R}$ to $\mathbb{R}^3$. -/
def consToEuler1D (V : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ) : Fin 3 → ℝ := ![V.1, V.2.1 0, V.2.2]
theorem euler1DToCons_def (U : Fin 3 → ℝ) :
    euler1DToCons U = (U 0, WithLp.toLp 2 (fun _ : Fin 1 ↦ U 1), U 2) := by rfl
theorem consToEuler1D_def (V : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ) :
    consToEuler1D V = ![V.1, V.2.1 0, V.2.2] := by rfl
@[simp, grind =] theorem euler1DToCons_fst (U : Fin 3 → ℝ) : (euler1DToCons U).1 = U 0 := by rfl
@[simp, grind =] theorem euler1DToCons_momentum_apply (U : Fin 3 → ℝ) (i : Fin 1) :
    (euler1DToCons U).2.1 i = U 1 := by rfl
@[simp, grind =] theorem euler1DToCons_energy (U : Fin 3 → ℝ) :
    (euler1DToCons U).2.2 = U 2 := by rfl
@[simp, grind =] theorem consToEuler1D_zero (V : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ) :
    consToEuler1D V 0 = V.1 := by rfl
@[simp, grind =] theorem consToEuler1D_one (V : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ) :
    consToEuler1D V 1 = V.2.1 0 := by rfl
@[simp, grind =] theorem consToEuler1D_two (V : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ) :
    consToEuler1D V 2 = V.2.2 := by rfl
@[simp, grind =] theorem consToEuler1D_euler1DToCons (U : Fin 3 → ℝ) :
    consToEuler1D (euler1DToCons U) = U := by ext i; fin_cases i <;> rfl
@[simp, grind =] theorem euler1DToCons_consToEuler1D (V : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ) :
    euler1DToCons (consToEuler1D V) = V := by
  rcases V with ⟨ρ, m, E⟩; refine Prod.ext rfl (Prod.ext ?_ rfl); ext i; fin_cases i; rfl

/-- Ideal-gas pressure $p(\mathbf{U}) = (\gamma - 1)(e - m^2 / (2\rho))$ in 1D conservative
variables $\mathbf{U} = (\rho, m, e)$. -/
def euler1DPressure (γ : ℝ) (U : Fin 3 → ℝ) : ℝ := (γ - 1) * (U 2 - U 1 ^ 2 / (2 * U 0))
theorem euler1DPressure_def (γ : ℝ) (U : Fin 3 → ℝ) :
    euler1DPressure γ U = (γ - 1) * (U 2 - U 1 ^ 2 / (2 * U 0)) := by rfl
theorem eulerPressureOfCons_euler1DToCons (γ : ℝ) (U : Fin 3 → ℝ) :
    CompressibleEuler.eulerPressureOfCons γ (euler1DToCons U) = euler1DPressure γ U := by
  rw [CompressibleEuler.eulerPressureOfCons_def, euler1DPressure_def, euler1DToCons_fst,
    euler1DToCons_energy, EuclideanSpace.real_norm_sq_eq]; simp

/-- One-dimensional compressible Euler flux vector
$\mathbf{F}(\mathbf{U}) = [m,\; m^2/\rho + p,\; (e + p)m/\rho]^T$. -/
def euler1DFlux (γ : ℝ) (U : Fin 3 → ℝ) : Fin 3 → ℝ :=
  let p := euler1DPressure γ U
  ![U 1, U 1 ^ 2 / U 0 + p, (U 2 + p) * (U 1 / U 0)]
theorem euler1DFlux_def (γ : ℝ) (U : Fin 3 → ℝ) :
    euler1DFlux γ U = ![U 1, U 1 ^ 2 / U 0 + euler1DPressure γ U,
      (U 2 + euler1DPressure γ U) * (U 1 / U 0)] := by rfl
@[simp, grind =] theorem euler1DFlux_zero (γ : ℝ) (U : Fin 3 → ℝ) :
    euler1DFlux γ U 0 = U 1 := by rfl
@[simp, grind =] theorem euler1DFlux_one (γ : ℝ) (U : Fin 3 → ℝ) :
    euler1DFlux γ U 1 = U 1 ^ 2 / U 0 + euler1DPressure γ U := by rfl
@[simp, grind =] theorem euler1DFlux_two (γ : ℝ) (U : Fin 3 → ℝ) :
    euler1DFlux γ U 2 = (U 2 + euler1DPressure γ U) * (U 1 / U 0) := by rfl

/-- Exact bridge from `euler1DFlux` to `CompressibleEuler.eulerFlux` (`d = 1`). -/
theorem euler1DToCons_euler1DFlux (γ : ℝ) (U : Fin 3 → ℝ) :
    euler1DToCons (euler1DFlux γ U) = CompressibleEuler.eulerFlux γ 0 (euler1DToCons U) := by
  rw [CompressibleEuler.eulerFlux_def, eulerPressureOfCons_euler1DToCons]
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · ext i; fin_cases i
    simp [euler1DToCons_momentum_apply, euler1DFlux_one, PiLp.smul_apply, smul_eq_mul,
      EuclideanSpace.single]; ring
  · simp [euler1DToCons_energy, euler1DFlux_two]
theorem consToEuler1D_eulerFlux (γ : ℝ) (V : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ) :
    consToEuler1D (CompressibleEuler.eulerFlux γ 0 V) = euler1DFlux γ (consToEuler1D V) := by
  rw [← euler1DToCons_consToEuler1D V, ← euler1DToCons_euler1DFlux,
    consToEuler1D_euler1DToCons, euler1DToCons_consToEuler1D]

/-- Primitive-to-conservative conversion $(\rho, u, p) \mapsto (\rho, \rho u, p/(\gamma-1) +
\rho u^2 / 2)$ for the 1D Euler equations. -/
def euler1DPrimToCons (γ ρ u p : ℝ) : Fin 3 → ℝ := ![ρ, ρ * u, p / (γ - 1) + ρ * u ^ 2 / 2]
theorem euler1DPrimToCons_def (γ ρ u p : ℝ) :
    euler1DPrimToCons γ ρ u p = ![ρ, ρ * u, p / (γ - 1) + ρ * u ^ 2 / 2] := by rfl
@[simp, grind =] theorem euler1DPrimToCons_zero (γ ρ u p : ℝ) :
    euler1DPrimToCons γ ρ u p 0 = ρ := by rfl
@[simp, grind =] theorem euler1DPrimToCons_one (γ ρ u p : ℝ) :
    euler1DPrimToCons γ ρ u p 1 = ρ * u := by rfl
@[simp, grind =] theorem euler1DPrimToCons_two (γ ρ u p : ℝ) :
    euler1DPrimToCons γ ρ u p 2 = p / (γ - 1) + ρ * u ^ 2 / 2 := by rfl

theorem euler1DPressure_primToCons {γ ρ u p : ℝ} (hγ : γ ≠ 1) (hρ : ρ ≠ 0) :
    euler1DPressure γ (euler1DPrimToCons γ ρ u p) = p := by
  rw [euler1DPressure_def, euler1DPrimToCons_zero, euler1DPrimToCons_one, euler1DPrimToCons_two,
    show (ρ * u) ^ 2 / (2 * ρ) = ρ * (ρ * u ^ 2) / (ρ * 2) by ring, mul_div_mul_left _ _ hρ,
    add_sub_cancel_right, mul_div_cancel₀ _ (sub_ne_zero.mpr hγ)]

theorem euler1DToCons_primToCons_mem_eulerAdmissibleSet {γ ρ u p : ℝ}
    (hγ : 1 < γ) (hρ : 0 < ρ) (hp : 0 < p) :
    euler1DToCons (euler1DPrimToCons γ ρ u p) ∈ CompressibleEuler.eulerAdmissibleSet 1 := by
  have hγ1 : 0 < γ - 1 := sub_pos.mpr hγ
  rw [CompressibleEuler.mem_eulerAdmissibleSet_iff, euler1DToCons_fst, euler1DToCons_energy,
    EuclideanSpace.real_norm_sq_eq]
  simp only [Fin.sum_univ_one, euler1DToCons_momentum_apply, euler1DPrimToCons_zero,
    euler1DPrimToCons_one, euler1DPrimToCons_two]
  refine ⟨hρ, ?_⟩
  have hdiff : p / (γ - 1) + ρ * u ^ 2 / 2 - (ρ * u) ^ 2 / (2 * ρ) = p / (γ - 1) := by
    field_simp [hρ.ne']; ring
  rw [hdiff]; exact div_pos hp hγ1

/-- Acoustic sound speed $c(\mathbf{U}) = \sqrt{\gamma p(\mathbf{U}) / \rho}$ in 1D. -/
def euler1DSoundSpeed (γ : ℝ) (U : Fin 3 → ℝ) : ℝ := Real.sqrt (γ * euler1DPressure γ U / U 0)
theorem euler1DSoundSpeed_def (γ : ℝ) (U : Fin 3 → ℝ) :
    euler1DSoundSpeed γ U = Real.sqrt (γ * euler1DPressure γ U / U 0) := by rfl
theorem euler1DSoundSpeed_pos {γ : ℝ} {U : Fin 3 → ℝ}
    (hγ : 0 < γ) (hρ : 0 < U 0) (hp : 0 < euler1DPressure γ U) :
    0 < euler1DSoundSpeed γ U := Real.sqrt_pos.mpr (div_pos (mul_pos hγ hp) hρ)
theorem euler1DSoundSpeed_sq {γ : ℝ} {U : Fin 3 → ℝ}
    (hγ : 0 < γ) (hρ : 0 < U 0) (hp : 0 < euler1DPressure γ U) :
    euler1DSoundSpeed γ U ^ 2 = γ * euler1DPressure γ U / U 0 :=
  Real.sq_sqrt (le_of_lt (div_pos (mul_pos hγ hp) hρ))

/-- Specific total enthalpy $H = (e + p) / \rho$ of a 1D conservative state $\mathbf{U}$. -/
def euler1DEnthalpy (γ : ℝ) (U : Fin 3 → ℝ) : ℝ := (U 2 + euler1DPressure γ U) / U 0
theorem euler1DEnthalpy_def (γ : ℝ) (U : Fin 3 → ℝ) :
    euler1DEnthalpy γ U = (U 2 + euler1DPressure γ U) / U 0 := by rfl
theorem euler1DEnthalpy_eq_soundSpeed {γ : ℝ} {U : Fin 3 → ℝ}
    (hγ : 1 < γ) (hρ : 0 < U 0) (hp : 0 < euler1DPressure γ U) :
    euler1DEnthalpy γ U = euler1DSoundSpeed γ U ^ 2 / (γ - 1) + (U 1 / U 0) ^ 2 / 2 := by
  have hγ0 : 0 < γ := lt_trans zero_lt_one hγ
  have hγ1 : γ - 1 ≠ 0 := (sub_pos.mpr hγ).ne'
  rw [euler1DEnthalpy_def, euler1DSoundSpeed_sq hγ0 hρ hp, euler1DPressure_def]
  field_simp [hρ.ne', hγ1]; ring

/-- Characteristic eigenvalues $(u - c, u, u + c)$ of the 1D Euler flux Jacobian. -/
def euler1DEigenvalues (γ : ℝ) (U : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![U 1 / U 0 - euler1DSoundSpeed γ U, U 1 / U 0, U 1 / U 0 + euler1DSoundSpeed γ U]
theorem euler1DEigenvalues_def (γ : ℝ) (U : Fin 3 → ℝ) :
    euler1DEigenvalues γ U =
      ![U 1 / U 0 - euler1DSoundSpeed γ U, U 1 / U 0,
        U 1 / U 0 + euler1DSoundSpeed γ U] := by rfl
@[simp, grind =] theorem euler1DEigenvalues_zero (γ : ℝ) (U : Fin 3 → ℝ) :
    euler1DEigenvalues γ U 0 = U 1 / U 0 - euler1DSoundSpeed γ U := by rfl
@[simp, grind =] theorem euler1DEigenvalues_one (γ : ℝ) (U : Fin 3 → ℝ) :
    euler1DEigenvalues γ U 1 = U 1 / U 0 := by rfl
@[simp, grind =] theorem euler1DEigenvalues_two (γ : ℝ) (U : Fin 3 → ℝ) :
    euler1DEigenvalues γ U 2 = U 1 / U 0 + euler1DSoundSpeed γ U := by rfl

/-- Exact $3 \times 3$ flux Jacobian $\partial \mathbf{F} / \partial \mathbf{U}$ for the 1D
compressible Euler equations. -/
def euler1DJacobian (γ : ℝ) (U : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let u := U 1 / U 0; let H := euler1DEnthalpy γ U; let α := γ - 1
  Matrix.of ![![0, 1, 0], ![(γ - 3) / 2 * u ^ 2, (3 - γ) * u, α],
    ![u * (α / 2 * u ^ 2 - H), H - α * u ^ 2, γ * u]]
theorem euler1DJacobian_def (γ : ℝ) (U : Fin 3 → ℝ) :
    let u := U 1 / U 0; let H := euler1DEnthalpy γ U; let α := γ - 1
    euler1DJacobian γ U = Matrix.of ![![0, 1, 0], ![(γ - 3) / 2 * u ^ 2, (3 - γ) * u, α],
      ![u * (α / 2 * u ^ 2 - H), H - α * u ^ 2, γ * u]] := by rfl
@[simp, grind =] theorem euler1DJacobian_apply (γ : ℝ) (U : Fin 3 → ℝ) (i j : Fin 3) :
    euler1DJacobian γ U i j = ![![0, 1, 0],
      ![(γ - 3) / 2 * (U 1 / U 0) ^ 2, (3 - γ) * (U 1 / U 0), γ - 1],
      ![(U 1 / U 0) * ((γ - 1) / 2 * (U 1 / U 0) ^ 2 - euler1DEnthalpy γ U),
        euler1DEnthalpy γ U - (γ - 1) * (U 1 / U 0) ^ 2, γ * (U 1 / U 0)]] i j := by rfl

private abbrev proj3 (i : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i

private lemma hasFDerivAt_div_rho3 {f : (Fin 3 → ℝ) → ℝ} {f' : (Fin 3 → ℝ) →L[ℝ] ℝ}
    {U : Fin 3 → ℝ} (hf : HasFDerivAt f f' U) (hρ : U 0 ≠ 0) :
    HasFDerivAt (fun q ↦ f q / q 0) ((U 0)⁻¹ • f' + (-(f U / (U 0) ^ 2)) • proj3 0) U := by
  have hinv : HasFDerivAt (fun q : Fin 3 → ℝ ↦ (q 0)⁻¹) ((-(U 0 ^ 2)⁻¹) • proj3 0) U :=
    ((hasFDerivAt_inv hρ).comp U ((proj3 0).hasFDerivAt (x := U))).congr_fderiv
      (ContinuousLinearMap.ext fun _ ↦ by simp [proj3]; ring)
  rw [show (fun q : Fin 3 → ℝ ↦ f q / q 0) = (fun q ↦ f q * (q 0)⁻¹) from
    funext fun _ ↦ div_eq_mul_inv _ _]
  exact (hf.mul hinv).congr_fderiv (ContinuousLinearMap.ext fun _ ↦ by
    simp [proj3, smul_eq_mul]; ring)

private lemma hasFDerivAt_euler1DPressure (γ : ℝ) {U : Fin 3 → ℝ} (hρ : U 0 ≠ 0) :
    HasFDerivAt (euler1DPressure γ)
      ((γ - 1) • (proj3 2 - (2 : ℝ)⁻¹ •
        ((U 0)⁻¹ • ((2 * U 1) • proj3 1) + (-(U 1 ^ 2 / U 0 ^ 2)) • proj3 0))) U := by
  have hnum : HasFDerivAt (fun q : Fin 3 → ℝ ↦ q 1 ^ 2) ((2 * U 1) • proj3 1) U :=
    (((proj3 1).hasFDerivAt (x := U)).pow 2).congr_fderiv
      (ContinuousLinearMap.ext fun _ ↦ by simp [proj3])
  rw [show euler1DPressure γ = fun q : Fin 3 → ℝ ↦
      (γ - 1) * (q 2 - (2 : ℝ)⁻¹ * (q 1 ^ 2 / q 0)) from
    funext fun q ↦ by rw [euler1DPressure_def]; ring]
  exact (((proj3 2).hasFDerivAt (x := U)).sub
    ((hasFDerivAt_div_rho3 hnum hρ).const_mul (2 : ℝ)⁻¹)).const_mul (γ - 1)

/-- Exact Fréchet derivative of `euler1DFlux γ` at every state $\mathbf{U}$ with $\rho \neq 0$. -/
theorem hasFDerivAt_euler1DFlux (γ : ℝ) {U : Fin 3 → ℝ} (hρ : U 0 ≠ 0) :
    HasFDerivAt (euler1DFlux γ) (Matrix.toLin' (euler1DJacobian γ U)).toContinuousLinearMap U := by
  have heq : ContinuousLinearMap.pi (fun i : Fin 3 ↦
      (proj3 i).comp (Matrix.toLin' (euler1DJacobian γ U)).toContinuousLinearMap) =
      (Matrix.toLin' (euler1DJacobian γ U)).toContinuousLinearMap := by ext v i; rfl
  rw [← heq, hasFDerivAt_pi]
  intro i
  have h1 := (proj3 1).hasFDerivAt (x := U); have h2 := (proj3 2).hasFDerivAt (x := U)
  have hp := hasFDerivAt_euler1DPressure γ hρ
  have h1sq : HasFDerivAt (fun q : Fin 3 → ℝ ↦ q 1 ^ 2) ((2 * U 1) • proj3 1) U :=
    (h1.pow 2).congr_fderiv (ContinuousLinearMap.ext fun _ ↦ by simp [proj3])
  match i with
  | 0 =>
    rw [show (fun q ↦ euler1DFlux γ q 0) = fun q ↦ q 1 from funext fun _ ↦ rfl]
    exact h1.congr_fderiv (ContinuousLinearMap.ext fun _ ↦ by
      simp [proj3, Matrix.mulVec, dotProduct, Fin.sum_univ_three])
  | 1 =>
    rw [show (fun q ↦ euler1DFlux γ q 1) = fun q ↦ q 1 ^ 2 / q 0 + euler1DPressure γ q from
      funext fun _ ↦ rfl]
    refine ((hasFDerivAt_div_rho3 h1sq hρ).add hp).congr_fderiv (ContinuousLinearMap.ext fun _ ↦ ?_)
    simp [proj3, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; field_simp [hρ]; ring
  | 2 =>
    rw [show (fun q ↦ euler1DFlux γ q 2) = fun q ↦ (q 2 + euler1DPressure γ q) * q 1 / q 0 from
      funext fun q ↦ by rw [euler1DFlux_two]; ring]
    refine (hasFDerivAt_div_rho3 ((h2.add hp).mul h1) hρ).congr_fderiv
      (ContinuousLinearMap.ext fun _ ↦ ?_)
    simp [proj3, Matrix.mulVec, dotProduct, Fin.sum_univ_three, euler1DEnthalpy_def,
      euler1DPressure_def]; field_simp [hρ]; ring

/-- Right eigenvector matrix $\mathbf{R}$ of the 1D Euler flux Jacobian `euler1DJacobian`. -/
def euler1DRightEig (γ : ℝ) (U : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let u := U 1 / U 0; let c := euler1DSoundSpeed γ U; let H := euler1DEnthalpy γ U
  Matrix.of ![![1, 1, 1], ![u - c, u, u + c], ![H - u * c, u ^ 2 / 2, H + u * c]]
theorem euler1DRightEig_def (γ : ℝ) (U : Fin 3 → ℝ) :
    let u := U 1 / U 0; let c := euler1DSoundSpeed γ U; let H := euler1DEnthalpy γ U
    euler1DRightEig γ U =
      Matrix.of ![![1, 1, 1], ![u - c, u, u + c], ![H - u * c, u ^ 2 / 2, H + u * c]] := by rfl
@[simp, grind =] theorem euler1DRightEig_apply (γ : ℝ) (U : Fin 3 → ℝ) (i j : Fin 3) :
    euler1DRightEig γ U i j = ![![1, 1, 1],
      ![U 1 / U 0 - euler1DSoundSpeed γ U, U 1 / U 0, U 1 / U 0 + euler1DSoundSpeed γ U],
      ![euler1DEnthalpy γ U - U 1 / U 0 * euler1DSoundSpeed γ U, (U 1 / U 0) ^ 2 / 2,
        euler1DEnthalpy γ U + U 1 / U 0 * euler1DSoundSpeed γ U]] i j := by rfl

/-- Explicit inverse right eigenvector matrix $\mathbf{R}^{-1}$ of the 1D Euler flux Jacobian. -/
def euler1DRightEigInv (γ : ℝ) (U : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let u := U 1 / U 0; let c := euler1DSoundSpeed γ U
  let b1 := (γ - 1) / c ^ 2; let b2 := b1 * u ^ 2 / 2
  Matrix.of ![![(b2 + u / c) / 2, -(b1 * u + 1 / c) / 2, b1 / 2], ![1 - b2, b1 * u, -b1],
    ![(b2 - u / c) / 2, -(b1 * u - 1 / c) / 2, b1 / 2]]
theorem euler1DRightEigInv_def (γ : ℝ) (U : Fin 3 → ℝ) :
    let u := U 1 / U 0; let c := euler1DSoundSpeed γ U
    let b1 := (γ - 1) / c ^ 2; let b2 := b1 * u ^ 2 / 2
    euler1DRightEigInv γ U = Matrix.of ![![(b2 + u / c) / 2, -(b1 * u + 1 / c) / 2, b1 / 2],
      ![1 - b2, b1 * u, -b1], ![(b2 - u / c) / 2, -(b1 * u - 1 / c) / 2, b1 / 2]] := by rfl
@[simp, grind =] theorem euler1DRightEigInv_apply (γ : ℝ) (U : Fin 3 → ℝ) (i j : Fin 3) :
    euler1DRightEigInv γ U i j =
      ![![((γ - 1) / euler1DSoundSpeed γ U ^ 2 * (U 1 / U 0) ^ 2 / 2 +
            (U 1 / U 0) / euler1DSoundSpeed γ U) / 2,
          -((γ - 1) / euler1DSoundSpeed γ U ^ 2 * (U 1 / U 0) +
            1 / euler1DSoundSpeed γ U) / 2, (γ - 1) / euler1DSoundSpeed γ U ^ 2 / 2],
        ![1 - (γ - 1) / euler1DSoundSpeed γ U ^ 2 * (U 1 / U 0) ^ 2 / 2,
          (γ - 1) / euler1DSoundSpeed γ U ^ 2 * (U 1 / U 0),
          -((γ - 1) / euler1DSoundSpeed γ U ^ 2)],
        ![((γ - 1) / euler1DSoundSpeed γ U ^ 2 * (U 1 / U 0) ^ 2 / 2 -
            (U 1 / U 0) / euler1DSoundSpeed γ U) / 2,
          -((γ - 1) / euler1DSoundSpeed γ U ^ 2 * (U 1 / U 0) -
            1 / euler1DSoundSpeed γ U) / 2,
          (γ - 1) / euler1DSoundSpeed γ U ^ 2 / 2]] i j := by rfl

theorem euler1DRightEigInv_mul {γ : ℝ} {U : Fin 3 → ℝ}
    (hγ : 1 < γ) (hρ : 0 < U 0) (hp : 0 < euler1DPressure γ U) :
    euler1DRightEigInv γ U * euler1DRightEig γ U = 1 := by
  have hγ1 : γ - 1 ≠ 0 := (sub_pos.mpr hγ).ne'
  have hc : euler1DSoundSpeed γ U ≠ 0 :=
    (euler1DSoundSpeed_pos (lt_trans zero_lt_one hγ) hρ hp).ne'
  have hH := euler1DEnthalpy_eq_soundSpeed hγ hρ hp
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, hH] <;> field_simp [hc, hγ1] <;> ring

theorem euler1DRightEig_mul_inv {γ : ℝ} {U : Fin 3 → ℝ}
    (hγ : 1 < γ) (hρ : 0 < U 0) (hp : 0 < euler1DPressure γ U) :
    euler1DRightEig γ U * euler1DRightEigInv γ U = 1 := by
  have hγ1 : γ - 1 ≠ 0 := (sub_pos.mpr hγ).ne'
  have hc : euler1DSoundSpeed γ U ≠ 0 :=
    (euler1DSoundSpeed_pos (lt_trans zero_lt_one hγ) hρ hp).ne'
  have hH := euler1DEnthalpy_eq_soundSpeed hγ hρ hp
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, hH] <;> field_simp [hc, hγ1] <;> ring

/-- Exact diagonalization $A(\mathbf{U})\mathbf{R}(\mathbf{U}) =
\mathbf{R}(\mathbf{U})\,\mathrm{diag}(u - c, u, u + c)$. -/
theorem euler1DJacobian_mul_rightEig {γ : ℝ} {U : Fin 3 → ℝ}
    (hγ : 1 < γ) (hρ : 0 < U 0) (hp : 0 < euler1DPressure γ U) :
    euler1DJacobian γ U * euler1DRightEig γ U =
      euler1DRightEig γ U * Matrix.diagonal (euler1DEigenvalues γ U) := by
  have hγ1 : γ - 1 ≠ 0 := (sub_pos.mpr hγ).ne'
  have hH := euler1DEnthalpy_eq_soundSpeed hγ hρ hp
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, Matrix.diagonal, hH] <;> field_simp [hγ1] <;> ring

/-- Embedding of a 1D conservative state or tangent vector into 3D Euler coordinates (`v = w = 0`).
-/
def embed1DTo3D (r : Fin 3 → ℝ) : Fin 5 → ℝ := ![r 0, r 1, 0, 0, r 2]
theorem embed1DTo3D_def (r : Fin 3 → ℝ) : embed1DTo3D r = ![r 0, r 1, 0, 0, r 2] := by rfl
@[simp, grind =] theorem embed1DTo3D_zero (r : Fin 3 → ℝ) : embed1DTo3D r 0 = r 0 := by rfl
@[simp, grind =] theorem embed1DTo3D_one (r : Fin 3 → ℝ) : embed1DTo3D r 1 = r 1 := by rfl
@[simp, grind =] theorem embed1DTo3D_two (r : Fin 3 → ℝ) : embed1DTo3D r 2 = 0 := by rfl
@[simp, grind =] theorem embed1DTo3D_three (r : Fin 3 → ℝ) : embed1DTo3D r 3 = 0 := by rfl
@[simp, grind =] theorem embed1DTo3D_four (r : Fin 3 → ℝ) : embed1DTo3D r 4 = r 2 := by rfl

private def proj3DTo1D (Q : Fin 5 → ℝ) : Fin 3 → ℝ := ![Q 0, Q 1, Q 4]

private def embed1DTo3DCLM : (Fin 3 → ℝ) →L[ℝ] (Fin 5 → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := embed1DTo3D
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp }

private def proj3DTo1DCLM : (Fin 5 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := proj3DTo1D
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp [proj3DTo1D]
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp [proj3DTo1D] }

private lemma proj3DTo1D_normalFlux_embed1D (γ : ℝ) (q : Fin 3 → ℝ) :
    proj3DTo1D (TauCeti.PDE.CompressibleEuler.normalFlux γ (embed1DTo3D q) ![1, 0, 0]) =
      euler1DFlux γ q := by
  rw [TauCeti.PDE.CompressibleEuler.normalFlux_def, Fin.sum_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_smul, zero_smul, add_zero,
    TauCeti.PDE.CompressibleEuler.eulerFlux_zero, TauCeti.PDE.CompressibleEuler.pressure_def,
    TauCeti.PDE.CompressibleEuler.kineticEnergy_def]
  ext i; fin_cases i <;> simp [proj3DTo1D, euler1DPressure_def] <;> ring

/-- Exact bridge from `TauCeti.PDE.CompressibleEuler.normalFluxJacobian` at `v = w = 0` and
unit normal `n = (1, 0, 0)` to `euler1DJacobian`. -/
theorem normalFluxJacobian_embed1D (γ : ℝ) {U : Fin 3 → ℝ} (hρ : U 0 ≠ 0) (r : Fin 3 → ℝ) :
    TauCeti.PDE.CompressibleEuler.normalFluxJacobian γ (embed1DTo3D U) ![1, 0, 0] *ᵥ
        embed1DTo3D r =
      embed1DTo3D (euler1DJacobian γ U *ᵥ r) := by
  have hnf := TauCeti.PDE.CompressibleEuler.hasFDerivAt_normalFlux γ (Q := embed1DTo3D U)
    (by simpa using hρ) ![1, 0, 0]
  have hcomp := hnf.comp U (embed1DTo3DCLM.hasFDerivAt (x := U))
  have h1d : HasFDerivAt (fun q ↦ proj3DTo1D
      (TauCeti.PDE.CompressibleEuler.normalFlux γ (embed1DTo3D q) ![1, 0, 0]))
      (Matrix.toLin' (euler1DJacobian γ U)).toContinuousLinearMap U := by
    rw [show (fun q ↦ proj3DTo1D
        (TauCeti.PDE.CompressibleEuler.normalFlux γ (embed1DTo3D q) ![1, 0, 0])) =
      euler1DFlux γ from funext (proj3DTo1D_normalFlux_embed1D γ)]
    exact hasFDerivAt_euler1DFlux γ hρ
  have huniq := ((proj3DTo1DCLM.hasFDerivAt).comp U hcomp).unique h1d
  have h134 : ∀ i : Fin 3,
      proj3DTo1D (TauCeti.PDE.CompressibleEuler.normalFluxJacobian γ (embed1DTo3D U) ![1, 0, 0] *ᵥ
        embed1DTo3D r) i = (euler1DJacobian γ U *ᵥ r) i := fun i ↦ by
    have hv := DFunLike.congr_fun huniq r
    simpa [proj3DTo1DCLM, embed1DTo3DCLM, Matrix.toLin'_apply] using congr_fun hv i
  have hconst_zero : ∀ k : Fin 5, k = 2 ∨ k = 3 →
      (TauCeti.PDE.CompressibleEuler.normalFluxJacobian γ (embed1DTo3D U) ![1, 0, 0] *ᵥ
        embed1DTo3D r) k = 0 := by
    intro k hk
    have hpk := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 ↦ ℝ) k).hasFDerivAt.comp
      U hcomp
    have hz : HasFDerivAt (fun q : Fin 3 → ℝ ↦
        TauCeti.PDE.CompressibleEuler.normalFlux γ (embed1DTo3D q) ![1, 0, 0] k)
        (0 : (Fin 3 → ℝ) →L[ℝ] ℝ) U := by
      rw [show (fun q ↦ TauCeti.PDE.CompressibleEuler.normalFlux γ (embed1DTo3D q) ![1, 0, 0] k) =
          fun _ ↦ 0 from funext fun q ↦ by
        rw [TauCeti.PDE.CompressibleEuler.normalFlux_def, Fin.sum_univ_three]
        rcases hk with rfl | rfl <;> simp]
      exact hasFDerivAt_const (0 : ℝ) U
    exact congr_fun (congrArg DFunLike.coe (hpk.unique hz)) r
  ext i; fin_cases i
  · simpa [proj3DTo1D] using h134 0
  · simpa [proj3DTo1D] using h134 1
  · exact hconst_zero 2 (Or.inl rfl)
  · exact hconst_zero 3 (Or.inr rfl)
  · simpa [proj3DTo1D] using h134 2

/-- Embedded right eigenvectors of `euler1DRightEig` are exact right eigenvectors of
`TauCeti.PDE.CompressibleEuler.normalFluxJacobian` along `n = (1, 0, 0)`. -/
theorem normalFluxJacobian_embed1D_rightEig {γ : ℝ} {U : Fin 3 → ℝ}
    (hγ : 1 < γ) (hρ : 0 < U 0) (hp : 0 < euler1DPressure γ U) (k : Fin 3) :
    TauCeti.PDE.CompressibleEuler.normalFluxJacobian γ (embed1DTo3D U) ![1, 0, 0] *ᵥ
        embed1DTo3D (fun i ↦ euler1DRightEig γ U i k) =
      euler1DEigenvalues γ U k • embed1DTo3D (fun i ↦ euler1DRightEig γ U i k) := by
  rw [normalFluxJacobian_embed1D γ hρ.ne']
  have hcol : euler1DJacobian γ U *ᵥ (fun i ↦ euler1DRightEig γ U i k) =
      euler1DEigenvalues γ U k • (fun i ↦ euler1DRightEig γ U i k) := by
    ext i
    calc (euler1DJacobian γ U *ᵥ fun l ↦ euler1DRightEig γ U l k) i
        = (euler1DJacobian γ U * euler1DRightEig γ U) i k := rfl
      _ = (euler1DRightEig γ U * Matrix.diagonal (euler1DEigenvalues γ U)) i k := by
            rw [euler1DJacobian_mul_rightEig hγ hρ hp]
      _ = euler1DRightEig γ U i k * euler1DEigenvalues γ U k := by simp [Matrix.mul_diagonal]
      _ = (euler1DEigenvalues γ U k • fun l ↦ euler1DRightEig γ U l k) i := by simp [mul_comm]
  rw [hcol]; ext i; fin_cases i <;> simp

theorem euler1DEigenvalues_eq_eulerEigenvalues (γ : ℝ) (U : Fin 3 → ℝ) :
    TauCeti.PDE.CompressibleEuler.eulerEigenvalues γ (embed1DTo3D U) ![1, 0, 0] 0 =
      euler1DEigenvalues γ U 0 ∧
    TauCeti.PDE.CompressibleEuler.eulerEigenvalues γ (embed1DTo3D U) ![1, 0, 0] 1 =
      euler1DEigenvalues γ U 1 ∧
    TauCeti.PDE.CompressibleEuler.eulerEigenvalues γ (embed1DTo3D U) ![1, 0, 0] 4 =
      euler1DEigenvalues γ U 2 := by
  have hvel : TauCeti.PDE.CompressibleEuler.velocity (embed1DTo3D U) ⬝ᵥ ![1, 0, 0] = U 1 / U 0 := by
    rw [TauCeti.PDE.CompressibleEuler.velocity_def, dotProduct, Fin.sum_univ_three]; simp
  have hc : TauCeti.PDE.CompressibleEuler.soundSpeed γ (embed1DTo3D U) =
      euler1DSoundSpeed γ U := by
    rw [TauCeti.PDE.CompressibleEuler.soundSpeed_def, euler1DSoundSpeed_def,
      TauCeti.PDE.CompressibleEuler.pressure_def,
      TauCeti.PDE.CompressibleEuler.kineticEnergy_def, euler1DPressure_def]; simp
  refine ⟨?_, ?_, ?_⟩
  · rw [TauCeti.PDE.CompressibleEuler.eulerEigenvalues_zero, euler1DEigenvalues_zero, hvel, hc]
  · rw [TauCeti.PDE.CompressibleEuler.eulerEigenvalues_one, euler1DEigenvalues_one, hvel]
  · rw [TauCeti.PDE.CompressibleEuler.eulerEigenvalues_four, euler1DEigenvalues_two, hvel, hc]

/-- Positive characteristic-wise Lax–Friedrichs split flux
$\mathbf{F}^+(\mathbf{U}) = \frac{1}{2}(\mathbf{F}(\mathbf{U}) +
\mathbf{R}\Lambda\mathbf{R}^{-1}\mathbf{U})$. -/
def euler1DCharLFFluxPlus (γ : ℝ) (R Rinv : Matrix (Fin 3) (Fin 3) ℝ)
    (Λ : Fin 3 → ℝ) (U : Fin 3 → ℝ) : Fin 3 → ℝ :=
  (1 / 2 : ℝ) • (euler1DFlux γ U + (R * Matrix.diagonal Λ * Rinv) *ᵥ U)

/-- Negative characteristic-wise Lax–Friedrichs split flux
$\mathbf{F}^-(\mathbf{U}) = \frac{1}{2}(\mathbf{F}(\mathbf{U}) -
\mathbf{R}\Lambda\mathbf{R}^{-1}\mathbf{U})$. -/
def euler1DCharLFFluxMinus (γ : ℝ) (R Rinv : Matrix (Fin 3) (Fin 3) ℝ)
    (Λ : Fin 3 → ℝ) (U : Fin 3 → ℝ) : Fin 3 → ℝ :=
  (1 / 2 : ℝ) • (euler1DFlux γ U - (R * Matrix.diagonal Λ * Rinv) *ᵥ U)

/-- Characteristic-wise Lax–Friedrichs interface numerical flux
$\hat{\mathbf{F}}(U_L, U_R) = \mathbf{F}^+(U_L) + \mathbf{F}^-(U_R)$. -/
def euler1DCharLFNumericalFlux (γ : ℝ) (R Rinv : Matrix (Fin 3) (Fin 3) ℝ)
    (Λ : Fin 3 → ℝ) (UL UR : Fin 3 → ℝ) : Fin 3 → ℝ :=
  euler1DCharLFFluxPlus γ R Rinv Λ UL + euler1DCharLFFluxMinus γ R Rinv Λ UR
theorem euler1DCharLFFluxPlus_def (γ : ℝ) (R Rinv : Matrix (Fin 3) (Fin 3) ℝ)
    (Λ : Fin 3 → ℝ) (U : Fin 3 → ℝ) :
    euler1DCharLFFluxPlus γ R Rinv Λ U =
      (1 / 2 : ℝ) • (euler1DFlux γ U + (R * Matrix.diagonal Λ * Rinv) *ᵥ U) := by rfl
theorem euler1DCharLFFluxMinus_def (γ : ℝ) (R Rinv : Matrix (Fin 3) (Fin 3) ℝ)
    (Λ : Fin 3 → ℝ) (U : Fin 3 → ℝ) :
    euler1DCharLFFluxMinus γ R Rinv Λ U =
      (1 / 2 : ℝ) • (euler1DFlux γ U - (R * Matrix.diagonal Λ * Rinv) *ᵥ U) := by rfl
theorem euler1DCharLFNumericalFlux_def (γ : ℝ) (R Rinv : Matrix (Fin 3) (Fin 3) ℝ)
    (Λ : Fin 3 → ℝ) (UL UR : Fin 3 → ℝ) :
    euler1DCharLFNumericalFlux γ R Rinv Λ UL UR =
      euler1DCharLFFluxPlus γ R Rinv Λ UL + euler1DCharLFFluxMinus γ R Rinv Λ UR := by rfl
@[simp, grind =] theorem euler1DCharLFFluxPlus_apply (γ : ℝ) (R Rinv : Matrix (Fin 3) (Fin 3) ℝ)
    (Λ : Fin 3 → ℝ) (U : Fin 3 → ℝ) (i : Fin 3) :
    euler1DCharLFFluxPlus γ R Rinv Λ U i =
      (1 / 2 : ℝ) * (euler1DFlux γ U i + ((R * Matrix.diagonal Λ * Rinv) *ᵥ U) i) := by rfl
@[simp, grind =] theorem euler1DCharLFFluxMinus_apply (γ : ℝ) (R Rinv : Matrix (Fin 3) (Fin 3) ℝ)
    (Λ : Fin 3 → ℝ) (U : Fin 3 → ℝ) (i : Fin 3) :
    euler1DCharLFFluxMinus γ R Rinv Λ U i =
      (1 / 2 : ℝ) * (euler1DFlux γ U i - ((R * Matrix.diagonal Λ * Rinv) *ᵥ U) i) := by rfl
@[simp, grind =] theorem euler1DCharLFNumericalFlux_apply (γ : ℝ)
    (R Rinv : Matrix (Fin 3) (Fin 3) ℝ) (Λ UL UR : Fin 3 → ℝ) (i : Fin 3) :
    euler1DCharLFNumericalFlux γ R Rinv Λ UL UR i =
      euler1DCharLFFluxPlus γ R Rinv Λ UL i + euler1DCharLFFluxMinus γ R Rinv Λ UR i := by rfl

/-- Exact flux-splitting identity $\mathbf{F}^+(\mathbf{U}) + \mathbf{F}^-(\mathbf{U}) =
\mathbf{F}(\mathbf{U})$ identically for arbitrary matrices `R`, `Rinv`, and eigenvalues `Λ`. -/
@[simp, grind =]
theorem euler1DCharLFFluxPlus_add_minus (γ : ℝ) (R Rinv : Matrix (Fin 3) (Fin 3) ℝ)
    (Λ : Fin 3 → ℝ) (U : Fin 3 → ℝ) :
    euler1DCharLFFluxPlus γ R Rinv Λ U + euler1DCharLFFluxMinus γ R Rinv Λ U =
      euler1DFlux γ U := by ext i; simp; ring

/-- Exact consistency of the characteristic-wise Lax–Friedrichs numerical flux on uniform states.
-/
@[simp, grind =]
theorem euler1DCharLFNumericalFlux_self (γ : ℝ) (R Rinv : Matrix (Fin 3) (Fin 3) ℝ)
    (Λ : Fin 3 → ℝ) (U : Fin 3 → ℝ) :
    euler1DCharLFNumericalFlux γ R Rinv Λ U U = euler1DFlux γ U := by
  rw [euler1DCharLFNumericalFlux_def, euler1DCharLFFluxPlus_add_minus]

theorem euler1DCharLFNumericalFlux_consistent_reconst (γ : ℝ)
    (R Rinv : Matrix (Fin 3) (Fin 3) ℝ) (Λ : Fin 3 → ℝ) (U fHatPlus fHatMinus : Fin 3 → ℝ)
    (hp : fHatPlus = euler1DCharLFFluxPlus γ R Rinv Λ U)
    (hm : fHatMinus = euler1DCharLFFluxMinus γ R Rinv Λ U) :
    fHatPlus + fHatMinus = euler1DFlux γ U := by rw [hp, hm, euler1DCharLFFluxPlus_add_minus]

theorem euler1DCharLF_eigenspace_dissipation {γ : ℝ} {R Rinv : Matrix (Fin 3) (Fin 3) ℝ}
    (hinv : Rinv * R = 1) (Λ : Fin 3 → ℝ) (U : Fin 3 → ℝ) :
    Rinv *ᵥ (euler1DCharLFFluxPlus γ R Rinv Λ U - euler1DCharLFFluxMinus γ R Rinv Λ U) =
      Matrix.diagonal Λ *ᵥ (Rinv *ᵥ U) := by
  have hdiff : euler1DCharLFFluxPlus γ R Rinv Λ U - euler1DCharLFFluxMinus γ R Rinv Λ U =
      (R * Matrix.diagonal Λ * Rinv) *ᵥ U := by ext i; simp; ring
  rw [hdiff, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hinv, Matrix.one_mul,
    ← Matrix.mulVec_mulVec]

/-- Specialization of `euler1DCharLF_eigenspace_dissipation` to `euler1DRightEig` and
`euler1DRightEigInv`. -/
theorem euler1DCharLF_rightEig_dissipation {γ : ℝ} {U0 U : Fin 3 → ℝ}
    (hγ : 1 < γ) (hρ : 0 < U0 0) (hp : 0 < euler1DPressure γ U0) (Λ : Fin 3 → ℝ) :
    euler1DRightEigInv γ U0 *ᵥ
        (euler1DCharLFFluxPlus γ (euler1DRightEig γ U0) (euler1DRightEigInv γ U0) Λ U -
          euler1DCharLFFluxMinus γ (euler1DRightEig γ U0) (euler1DRightEigInv γ U0) Λ U) =
      Matrix.diagonal Λ *ᵥ (euler1DRightEigInv γ U0 *ᵥ U) :=
  euler1DCharLF_eigenspace_dissipation (euler1DRightEigInv_mul hγ hρ hp) Λ U

/-- Sod shock-tube initial state on $[0, 1]$ with interface at $x = 0.5$. -/
def sodInit (x : ℝ) : Fin 3 → ℝ :=
  if x < 1 / 2 then euler1DPrimToCons euler1DGamma 1 0 1
  else euler1DPrimToCons euler1DGamma (1 / 8) 0 (1 / 10)
theorem sodInit_def (x : ℝ) :
    sodInit x = if x < 1 / 2 then euler1DPrimToCons euler1DGamma 1 0 1
      else euler1DPrimToCons euler1DGamma (1 / 8) 0 (1 / 10) := by rfl
@[grind =] theorem sodInit_left {x : ℝ} (hx : x < 1 / 2) :
    sodInit x = euler1DPrimToCons euler1DGamma 1 0 1 := by
  rw [sodInit_def]; exact ite_eq_left_iff.mpr fun h ↦ absurd hx h
@[grind =] theorem sodInit_right {x : ℝ} (hx : 1 / 2 ≤ x) :
    sodInit x = euler1DPrimToCons euler1DGamma (1 / 8) 0 (1 / 10) := by
  rw [sodInit_def]; exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hx)
theorem sodInit_admissible (x : ℝ) :
    euler1DToCons (sodInit x) ∈ CompressibleEuler.eulerAdmissibleSet 1 := by
  by_cases hx : x < 1 / 2
  · rw [sodInit_left hx]
    exact euler1DToCons_primToCons_mem_eulerAdmissibleSet one_lt_euler1DGamma (by norm_num)
      (by norm_num)
  · rw [sodInit_right (not_lt.mp hx)]
    exact euler1DToCons_primToCons_mem_eulerAdmissibleSet one_lt_euler1DGamma (by norm_num)
      (by norm_num)
theorem sodInit_pressure_pos (x : ℝ) : 0 < euler1DPressure euler1DGamma (sodInit x) := by
  rw [← eulerPressureOfCons_euler1DToCons]
  exact CompressibleEuler.eulerPressureOfCons_pos one_lt_euler1DGamma (sodInit_admissible x)

/-- Lax shock-tube initial state on $[0, 1]$ with interface at $x = 0.5$. -/
def laxInit (x : ℝ) : Fin 3 → ℝ :=
  if x < 1 / 2 then euler1DPrimToCons euler1DGamma 0.445 0.698 3.528
  else euler1DPrimToCons euler1DGamma 0.5 0 0.571
theorem laxInit_def (x : ℝ) :
    laxInit x = if x < 1 / 2 then euler1DPrimToCons euler1DGamma 0.445 0.698 3.528
      else euler1DPrimToCons euler1DGamma 0.5 0 0.571 := by rfl
@[grind =] theorem laxInit_left {x : ℝ} (hx : x < 1 / 2) :
    laxInit x = euler1DPrimToCons euler1DGamma 0.445 0.698 3.528 := by
  rw [laxInit_def]; exact ite_eq_left_iff.mpr fun h ↦ absurd hx h
@[grind =] theorem laxInit_right {x : ℝ} (hx : 1 / 2 ≤ x) :
    laxInit x = euler1DPrimToCons euler1DGamma 0.5 0 0.571 := by
  rw [laxInit_def]; exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hx)
theorem laxInit_admissible (x : ℝ) :
    euler1DToCons (laxInit x) ∈ CompressibleEuler.eulerAdmissibleSet 1 := by
  by_cases hx : x < 1 / 2
  · rw [laxInit_left hx]
    exact euler1DToCons_primToCons_mem_eulerAdmissibleSet one_lt_euler1DGamma (by norm_num)
      (by norm_num)
  · rw [laxInit_right (not_lt.mp hx)]
    exact euler1DToCons_primToCons_mem_eulerAdmissibleSet one_lt_euler1DGamma (by norm_num)
      (by norm_num)
theorem laxInit_pressure_pos (x : ℝ) : 0 < euler1DPressure euler1DGamma (laxInit x) := by
  rw [← eulerPressureOfCons_euler1DToCons]
  exact CompressibleEuler.eulerPressureOfCons_pos one_lt_euler1DGamma (laxInit_admissible x)

/-- Osher–Shu shock-entropy interaction initial state on $[-5, 5]$ with interface at $x = -4$. -/
def osherShuInit (x : ℝ) : Fin 3 → ℝ :=
  if x < -4 then euler1DPrimToCons euler1DGamma 3.857143 2.6293690 10.33333
  else euler1DPrimToCons euler1DGamma (1 + 0.2 * Real.sin (5 * x)) 0 1
theorem osherShuInit_def (x : ℝ) :
    osherShuInit x = if x < -4 then euler1DPrimToCons euler1DGamma 3.857143 2.6293690 10.33333
      else euler1DPrimToCons euler1DGamma (1 + 0.2 * Real.sin (5 * x)) 0 1 := by rfl
@[simp, grind =] theorem osherShuInit_left {x : ℝ} (hx : x < -4) :
    osherShuInit x = euler1DPrimToCons euler1DGamma 3.857143 2.6293690 10.33333 := by
  rw [osherShuInit_def]; exact ite_eq_left_iff.mpr fun h ↦ absurd hx h
@[simp, grind =] theorem osherShuInit_right {x : ℝ} (hx : -4 ≤ x) :
    osherShuInit x = euler1DPrimToCons euler1DGamma (1 + 0.2 * Real.sin (5 * x)) 0 1 := by
  rw [osherShuInit_def]; exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hx)
private lemma osherShuDensityR_ge (x : ℝ) : (0.8 : ℝ) ≤ 1 + 0.2 * Real.sin (5 * x) := by
  linarith [Real.neg_one_le_sin (5 * x)]
theorem osherShuInit_admissible (x : ℝ) :
    euler1DToCons (osherShuInit x) ∈ CompressibleEuler.eulerAdmissibleSet 1 := by
  by_cases hx : x < -4
  · rw [osherShuInit_left hx]
    exact euler1DToCons_primToCons_mem_eulerAdmissibleSet one_lt_euler1DGamma (by norm_num)
      (by norm_num)
  · rw [osherShuInit_right (not_lt.mp hx)]
    exact euler1DToCons_primToCons_mem_eulerAdmissibleSet one_lt_euler1DGamma
      (lt_of_lt_of_le (by norm_num) (osherShuDensityR_ge x)) (by norm_num)
theorem osherShuInit_pressure_pos (x : ℝ) :
    0 < euler1DPressure euler1DGamma (osherShuInit x) := by
  rw [← eulerPressureOfCons_euler1DToCons]
  exact CompressibleEuler.eulerPressureOfCons_pos one_lt_euler1DGamma (osherShuInit_admissible x)

end Euler1D

/-! ### 4. One-Dimensional Convection-Diffusion Benchmarks -/

section ConvectionDiffusion

/-- Discontinuous viscosity switch $\nu(u) = \mathbf{1}_{|u| \ge 0.5}$ for viscous Burgers. -/
def viscousBurgersDiffDisc (u : ℝ) : ℝ := discontinuousDiffCoeff (1 / 2) u
theorem viscousBurgersDiffDisc_def (u : ℝ) :
    viscousBurgersDiffDisc u = if (1 / 2 : ℝ) ≤ |u| then 1 else 0 := by
  rw [viscousBurgersDiffDisc, discontinuousDiffCoeff_apply]
@[grind =] theorem viscousBurgersDiffDisc_parabolic {u : ℝ} (hu : (1 / 2 : ℝ) ≤ |u|) :
    viscousBurgersDiffDisc u = 1 := by
  rw [viscousBurgersDiffDisc_def]; exact ite_eq_left_iff.mpr fun h ↦ absurd hu h
@[grind =] theorem viscousBurgersDiffDisc_hyperbolic {u : ℝ} (hu : |u| < 1 / 2) :
    viscousBurgersDiffDisc u = 0 := by
  rw [viscousBurgersDiffDisc_def]; exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hu)
theorem viscousBurgersDiffDisc_mem_Icc (u : ℝ) : viscousBurgersDiffDisc u ∈ Set.Icc 0 1 :=
  discontinuousDiffCoeff_mem_Icc (1 / 2) u

/-- Smooth hyperbolic-tangent viscosity profile
$\nu^{\epsilon_1}(u) = \frac{1}{2}\bigl(1 + \tanh((|u| - 0.5)/\epsilon_1)\bigr)$ (approximating
`viscousBurgersDiffDisc` for smoothing width $\epsilon_1 > 0$). -/
def viscousBurgersDiffSmooth (ε₁ u : ℝ) : ℝ := tanhDiffCoeff (1 / 2) ε₁ u
theorem viscousBurgersDiffSmooth_def (ε₁ u : ℝ) :
    viscousBurgersDiffSmooth ε₁ u = (1 + Real.tanh ((|u| - 1 / 2) / ε₁)) / 2 := by
  rw [viscousBurgersDiffSmooth, tanhDiffCoeff_apply]
@[simp, grind =] theorem viscousBurgersDiffSmooth_neg (ε₁ u : ℝ) :
    viscousBurgersDiffSmooth ε₁ (-u) = viscousBurgersDiffSmooth ε₁ u := by
  simp [viscousBurgersDiffSmooth_def]
theorem viscousBurgersDiffSmooth_mem_Ioo (ε₁ u : ℝ) :
    viscousBurgersDiffSmooth ε₁ u ∈ Set.Ioo 0 1 :=
  tanhDiffCoeff_mem_Ioo (1 / 2) ε₁ u
theorem viscousBurgersDiffSmooth_pos (ε₁ u : ℝ) : 0 < viscousBurgersDiffSmooth ε₁ u :=
  (viscousBurgersDiffSmooth_mem_Ioo ε₁ u).1
theorem viscousBurgersDiffSmooth_lt_one (ε₁ u : ℝ) : viscousBurgersDiffSmooth ε₁ u < 1 :=
  (viscousBurgersDiffSmooth_mem_Ioo ε₁ u).2

/-- Dissipation flux $Q(u, s) = \epsilon\,\nu^{0.05}(u)\,s$ for the smoothed viscous Burgers
equation. -/
def viscousBurgersDissFlux (ε u s : ℝ) : ℝ :=
  viscousBurgersDiffFlux ε (viscousBurgersDiffSmooth (1 / 20)) u s
theorem viscousBurgersDissFlux_def (ε u s : ℝ) :
    viscousBurgersDissFlux ε u s = ε * viscousBurgersDiffSmooth (1 / 20) u * s := by
  rw [viscousBurgersDissFlux, viscousBurgersDiffFlux_apply]
@[simp, grind =] theorem viscousBurgersDissFlux_zero (ε u : ℝ) :
    viscousBurgersDissFlux ε u 0 = 0 := by simp [viscousBurgersDissFlux_def]
theorem hasDerivAt_viscousBurgersDissFlux (ε u s : ℝ) :
    HasDerivAt (viscousBurgersDissFlux ε u) (ε * viscousBurgersDiffSmooth (1 / 20) u) s :=
  (((hasDerivAt_id s).const_mul (ε * viscousBurgersDiffSmooth (1 / 20) u)).congr_deriv
    (mul_one _)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun τ ↦ viscousBurgersDissFlux_def ε u τ)
theorem viscousBurgersDissFlux_parabolic {ε : ℝ} (hε : 0 < ε) (u : ℝ) :
    0 < ε * viscousBurgersDiffSmooth (1 / 20) u :=
  mul_pos hε (viscousBurgersDiffSmooth_pos (1 / 20) u)
theorem isParabolicDiffusiveFlux_viscousBurgersDissFlux {ε : ℝ} (hε : 0 ≤ ε) :
    IsParabolicDiffusiveFlux (viscousBurgersDissFlux ε) :=
  isParabolicDiffusiveFlux_viscousBurgers hε fun u ↦ (viscousBurgersDiffSmooth_pos (1 / 20) u).le

/-- Initial data for the 1D viscous Burgers benchmark on $[-1.5, 1.5]$. -/
def viscousBurgersInit (x : ℝ) : ℝ :=
  if -0.9 ≤ x ∧ x ≤ -0.1 then 2 else if 0.1 ≤ x ∧ x ≤ 0.9 then -2 else 0
theorem viscousBurgersInit_def (x : ℝ) :
    viscousBurgersInit x =
      if -0.9 ≤ x ∧ x ≤ -0.1 then 2 else if 0.1 ≤ x ∧ x ≤ 0.9 then -2 else 0 := by rfl
@[simp, grind =] theorem viscousBurgersInit_of_lt {x : ℝ} (hx : x < -0.9) :
    viscousBurgersInit x = 0 := by
  rw [viscousBurgersInit_def]; split_ifs <;> first | rfl | linarith
@[simp, grind =] theorem viscousBurgersInit_of_gt {x : ℝ} (hx : 0.9 < x) :
    viscousBurgersInit x = 0 := by
  rw [viscousBurgersInit_def]; split_ifs <;> first | rfl | linarith

/-- One-dimensional Buckley–Leverett two-phase fractional flow flux
$f(u) = u^2 / (u^2 + (1 - u)^2)$. -/
def bl1DFlux (u : ℝ) : ℝ := buckleyLeverettFlux u
theorem bl1DFlux_def (u : ℝ) : bl1DFlux u = u ^ 2 / (u ^ 2 + (1 - u) ^ 2) := by
  rw [bl1DFlux, buckleyLeverettFlux_apply]
@[simp, grind =] theorem bl1DFlux_zero : bl1DFlux 0 = 0 := by simp [bl1DFlux_def]
@[simp, grind =] theorem bl1DFlux_one : bl1DFlux 1 = 1 := by norm_num [bl1DFlux_def]
private lemma bl1DDenom_ge_half (u : ℝ) : (1 / 2 : ℝ) ≤ u ^ 2 + (1 - u) ^ 2 := by
  nlinarith [sq_nonneg (u - 1 / 2)]
theorem bl1DDenom_pos (u : ℝ) : 0 < u ^ 2 + (1 - u) ^ 2 :=
  lt_of_lt_of_le (by norm_num) (bl1DDenom_ge_half u)
theorem bl1DFlux_mem_Icc (u : ℝ) : bl1DFlux u ∈ Set.Icc 0 1 := buckleyLeverettFlux_mem_Icc u
theorem bl1DFlux_nonneg (u : ℝ) : 0 ≤ bl1DFlux u := (bl1DFlux_mem_Icc u).1
theorem bl1DFlux_le_one (u : ℝ) : bl1DFlux u ≤ 1 := (bl1DFlux_mem_Icc u).2
theorem hasDerivAt_bl1DFlux (u : ℝ) :
    HasDerivAt bl1DFlux (2 * u * (1 - u) / (u ^ 2 + (1 - u) ^ 2) ^ 2) u := by
  have hnum : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * u) u :=
    (hasDerivAt_sq' (hasDerivAt_id u)).congr_deriv (by simp)
  have h1m : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) u := (hasDerivAt_id u).const_sub 1
  have hden : HasDerivAt (fun x : ℝ ↦ x ^ 2 + (1 - x) ^ 2) (2 * u - 2 * (1 - u)) u :=
    (hnum.add (hasDerivAt_sq' h1m)).congr_deriv (by ring)
  have hd : u ^ 2 + (1 - u) ^ 2 ≠ 0 := (bl1DDenom_pos u).ne'
  exact ((hnum.div hden hd).congr_deriv (by field_simp [hd]; ring)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun τ ↦ bl1DFlux_def τ)
theorem bl1DFlux_lipschitz (u v : ℝ) : |bl1DFlux v - bl1DFlux u| ≤ 2 * |v - u| :=
  buckleyLeverettFlux_lipschitz u v

/-- Smooth hyperbolic-tangent viscosity profile
$\nu^{\epsilon_1}(u) = \frac{1}{2}\bigl(1 + \tanh((|u| - 0.2)/\epsilon_1)\bigr)$ for viscous
Buckley–Leverett (for smoothing width $\epsilon_1 > 0$). -/
def bl1DDiffSmooth (ε₁ u : ℝ) : ℝ := tanhDiffCoeff (1 / 5) ε₁ u
theorem bl1DDiffSmooth_def (ε₁ u : ℝ) :
    bl1DDiffSmooth ε₁ u = (1 + Real.tanh ((|u| - 1 / 5) / ε₁)) / 2 := by
  rw [bl1DDiffSmooth, tanhDiffCoeff_apply]
@[simp, grind =] theorem bl1DDiffSmooth_neg (ε₁ u : ℝ) :
    bl1DDiffSmooth ε₁ (-u) = bl1DDiffSmooth ε₁ u := by simp [bl1DDiffSmooth_def]
theorem bl1DDiffSmooth_mem_Ioo (ε₁ u : ℝ) : bl1DDiffSmooth ε₁ u ∈ Set.Ioo 0 1 :=
  tanhDiffCoeff_mem_Ioo (1 / 5) ε₁ u

/-- Dissipation flux $Q(u, s) = \epsilon\,\nu^{0.03}(u)\,s$ for the viscous Buckley–Leverett
equation. -/
def bl1DDissFlux (ε u s : ℝ) : ℝ := viscousBurgersDiffFlux ε (bl1DDiffSmooth (3 / 100)) u s
theorem bl1DDissFlux_def (ε u s : ℝ) :
    bl1DDissFlux ε u s = ε * bl1DDiffSmooth (3 / 100) u * s := by
  rw [bl1DDissFlux, viscousBurgersDiffFlux_apply]
@[simp, grind =] theorem bl1DDissFlux_zero (ε u : ℝ) :
    bl1DDissFlux ε u 0 = 0 := by simp [bl1DDissFlux_def]
theorem hasDerivAt_bl1DDissFlux (ε u s : ℝ) :
    HasDerivAt (bl1DDissFlux ε u) (ε * bl1DDiffSmooth (3 / 100) u) s :=
  (((hasDerivAt_id s).const_mul (ε * bl1DDiffSmooth (3 / 100) u)).congr_deriv
    (mul_one _)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun τ ↦ bl1DDissFlux_def ε u τ)
theorem bl1DDissFlux_parabolic {ε : ℝ} (hε : 0 < ε) (u : ℝ) :
    0 < ε * bl1DDiffSmooth (3 / 100) u :=
  mul_pos hε (bl1DDiffSmooth_mem_Ioo (3 / 100) u).1
theorem isParabolicDiffusiveFlux_bl1DDissFlux {ε : ℝ} (hε : 0 ≤ ε) :
    IsParabolicDiffusiveFlux (bl1DDissFlux ε) :=
  isParabolicDiffusiveFlux_viscousBurgers hε fun u ↦ (bl1DDiffSmooth_mem_Ioo (3 / 100) u).1.le

/-- Initial data for the 1D viscous Buckley–Leverett benchmark. -/
def bl1DInit (x : ℝ) : ℝ :=
  if |x + 1 / Real.sqrt 2| < 0.4 then 0.9
  else if |x - 1 / Real.sqrt 2| < 0.4 then -0.9 else 0
theorem bl1DInit_def (x : ℝ) :
    bl1DInit x =
      if |x + 1 / Real.sqrt 2| < 0.4 then 0.9
      else if |x - 1 / Real.sqrt 2| < 0.4 then -0.9 else 0 := by rfl
@[simp, grind =] theorem bl1DInit_zero : bl1DInit 0 = 0 := by
  have hrt : Real.sqrt 2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hinv : (0.5 : ℝ) < 1 / Real.sqrt 2 := by rw [lt_div_iff₀ (by positivity)]; linarith
  have hpos : 0 < 1 / Real.sqrt 2 := by positivity
  rw [bl1DInit_def, zero_add, zero_sub, abs_neg, abs_of_pos hpos]
  split_ifs <;> first | rfl | linarith
theorem bl1DInit_mem_Icc (x : ℝ) : bl1DInit x ∈ Set.Icc (-1) 1 := by
  rw [bl1DInit_def]; split_ifs <;> norm_num

end ConvectionDiffusion

/-! ### 5. Two-Dimensional Benchmarks, Isentropic Vortex, and 2D Vortex Exponent Discrepancy -/

section TwoDimensional

/-- Two-dimensional Buckley–Leverett $x$-flux $f(u) = u^2 / (u^2 + (1 - u)^2)$. -/
def bl2DF (u : ℝ) : ℝ := bl1DFlux u
/-- Two-dimensional Buckley–Leverett $y$-flux $g(u) = f(u)(1 - 5(1 - u)^2)$ (with gravity). -/
def bl2DG (u : ℝ) : ℝ := bl1DFlux u * (1 - 5 * (1 - u) ^ 2)
/-- Circular-patch initial condition for the 2D Buckley–Leverett equation. -/
def bl2DInit (x y : ℝ) : ℝ := if x ^ 2 + y ^ 2 < 0.5 then 0.9 else 0
theorem bl2DF_def (u : ℝ) : bl2DF u = bl1DFlux u := by rfl
theorem bl2DG_def (u : ℝ) : bl2DG u = bl1DFlux u * (1 - 5 * (1 - u) ^ 2) := by rfl
theorem bl2DInit_def (x y : ℝ) :
    bl2DInit x y = if x ^ 2 + y ^ 2 < 0.5 then 0.9 else 0 := by rfl
@[simp, grind =] theorem bl2DF_zero : bl2DF 0 = 0 := bl1DFlux_zero
@[simp, grind =] theorem bl2DF_one : bl2DF 1 = 1 := bl1DFlux_one
@[simp, grind =] theorem bl2DG_zero : bl2DG 0 = 0 := by simp [bl2DG_def]
@[simp, grind =] theorem bl2DG_one : bl2DG 1 = 1 := by simp [bl2DG_def]
@[simp, grind =] theorem bl2DInit_origin : bl2DInit 0 0 = 0.9 := by norm_num [bl2DInit_def]
theorem bl2DF_mem_Icc (u : ℝ) : bl2DF u ∈ Set.Icc 0 1 := bl1DFlux_mem_Icc u
theorem bl2DInit_mem_Icc (x y : ℝ) : bl2DInit x y ∈ Set.Icc 0 1 := by
  rw [bl2DInit_def]; split_ifs <;> norm_num
theorem hasDerivAt_bl2DF (u : ℝ) :
    HasDerivAt bl2DF (2 * u * (1 - u) / (u ^ 2 + (1 - u) ^ 2) ^ 2) u := hasDerivAt_bl1DFlux u
theorem hasDerivAt_bl2DG (u : ℝ) :
    HasDerivAt bl2DG
      ((2 * u * (1 - u) / (u ^ 2 + (1 - u) ^ 2) ^ 2) * (1 - 5 * (1 - u) ^ 2) +
        bl1DFlux u * (10 * (1 - u))) u := by
  have h1m : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) u := (hasDerivAt_id u).const_sub 1
  have hg : HasDerivAt (fun x : ℝ ↦ 1 - 5 * (1 - x) ^ 2) (10 * (1 - u)) u :=
    (((hasDerivAt_sq' h1m).const_mul 5).const_sub 1).congr_deriv (by ring)
  exact (hasDerivAt_bl1DFlux u).mul hg

/-- Embedding from 2D conservative Euler states $(\rho, \mathbf{m}, e) \in
\mathbb{R} \times \mathbb{R}^2 \times \mathbb{R}$ to 3D conservative Euler states
`Fin 5 → ℝ` with zero $z$-momentum. -/
def euler2DToEuler3D (U : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) : Fin 5 → ℝ :=
  ![U.1, U.2.1 0, U.2.1 1, 0, U.2.2]
/-- Projection from 3D conservative Euler states `Fin 5 → ℝ` to 2D conservative states
$\mathbb{R} \times \mathbb{R}^2 \times \mathbb{R}$. -/
def euler3DToEuler2D (Q : Fin 5 → ℝ) : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ :=
  (Q 0, WithLp.toLp 2 ![Q 1, Q 2], Q 4)
theorem euler2DToEuler3D_def (U : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) :
    euler2DToEuler3D U = ![U.1, U.2.1 0, U.2.1 1, 0, U.2.2] := by rfl
theorem euler3DToEuler2D_def (Q : Fin 5 → ℝ) :
    euler3DToEuler2D Q = (Q 0, WithLp.toLp 2 ![Q 1, Q 2], Q 4) := by rfl
@[simp, grind =] theorem euler2DToEuler3D_zero (U : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) :
    euler2DToEuler3D U 0 = U.1 := by rfl
@[simp, grind =] theorem euler2DToEuler3D_one (U : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) :
    euler2DToEuler3D U 1 = U.2.1 0 := by rfl
@[simp, grind =] theorem euler2DToEuler3D_two (U : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) :
    euler2DToEuler3D U 2 = U.2.1 1 := by rfl
@[simp, grind =] theorem euler2DToEuler3D_three (U : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) :
    euler2DToEuler3D U 3 = 0 := by rfl
@[simp, grind =] theorem euler2DToEuler3D_four (U : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) :
    euler2DToEuler3D U 4 = U.2.2 := by rfl
@[simp, grind =] theorem euler3DToEuler2D_fst (Q : Fin 5 → ℝ) :
    (euler3DToEuler2D Q).1 = Q 0 := by rfl
@[simp, grind =] theorem euler3DToEuler2D_mom_zero (Q : Fin 5 → ℝ) :
    (euler3DToEuler2D Q).2.1 0 = Q 1 := by rfl
@[simp, grind =] theorem euler3DToEuler2D_mom_one (Q : Fin 5 → ℝ) :
    (euler3DToEuler2D Q).2.1 1 = Q 2 := by rfl
@[simp, grind =] theorem euler3DToEuler2D_energy (Q : Fin 5 → ℝ) :
    (euler3DToEuler2D Q).2.2 = Q 4 := by rfl
@[simp, grind =] theorem euler3DToEuler2D_euler2DToEuler3D
    (U : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) :
    euler3DToEuler2D (euler2DToEuler3D U) = U := by
  rcases U with ⟨ρ, m, E⟩; refine Prod.ext rfl (Prod.ext ?_ rfl); ext i; fin_cases i <;> rfl

theorem eulerPressureOfCons_euler3DToEuler2D (γ : ℝ) {Q : Fin 5 → ℝ} (hQ3 : Q 3 = 0) :
    CompressibleEuler.eulerPressureOfCons γ (euler3DToEuler2D Q) =
      TauCeti.PDE.CompressibleEuler.pressure γ Q := by
  rw [CompressibleEuler.eulerPressureOfCons_def, TauCeti.PDE.CompressibleEuler.pressure_def,
    TauCeti.PDE.CompressibleEuler.kineticEnergy_def, EuclideanSpace.real_norm_sq_eq]
  simp [Fin.sum_univ_two, hQ3]

theorem eulerFlux_zero_euler3DToEuler2D (γ : ℝ) {Q : Fin 5 → ℝ} (hQ3 : Q 3 = 0) :
    CompressibleEuler.eulerFlux γ 0 (euler3DToEuler2D Q) =
      euler3DToEuler2D (TauCeti.PDE.CompressibleEuler.eulerFlux γ Q 0) := by
  have hp := eulerPressureOfCons_euler3DToEuler2D γ hQ3
  rw [CompressibleEuler.eulerFlux_def, TauCeti.PDE.CompressibleEuler.eulerFlux_zero, hp]
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · ext i; fin_cases i <;>
      simp [PiLp.smul_apply, smul_eq_mul, EuclideanSpace.single] <;> ring
  · simp; ring

theorem eulerFlux_one_euler3DToEuler2D (γ : ℝ) {Q : Fin 5 → ℝ} (hQ3 : Q 3 = 0) :
    CompressibleEuler.eulerFlux γ 1 (euler3DToEuler2D Q) =
      euler3DToEuler2D (TauCeti.PDE.CompressibleEuler.eulerFlux γ Q 1) := by
  have hp := eulerPressureOfCons_euler3DToEuler2D γ hQ3
  rw [CompressibleEuler.eulerFlux_def, TauCeti.PDE.CompressibleEuler.eulerFlux_one, hp]
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · ext i; fin_cases i <;>
      simp [PiLp.smul_apply, smul_eq_mul, EuclideanSpace.single] <;> ring
  · simp; ring

private def euler3DToEuler2DCLM : (Fin 5 → ℝ) →L[ℝ] (ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := euler3DToEuler2D
      map_add' := fun _ _ ↦ by refine Prod.ext rfl (Prod.ext ?_ rfl); ext i; fin_cases i <;> rfl
      map_smul' := fun _ _ ↦ by
        refine Prod.ext rfl (Prod.ext ?_ rfl); ext i; fin_cases i <;> rfl }

private lemma euler3DToEuler2DCLM_apply (Q : Fin 5 → ℝ) :
    euler3DToEuler2DCLM Q = euler3DToEuler2D Q := rfl

/-- Repaired 2D isentropic vortex conservative state ($\gamma = 7/5$, $\varepsilon = 5$, center
$(5, 5)$, mean flow $(1, 1)$, and $r^2 = \bar{x}^2 + \bar{y}^2$). -/
def vortexRepaired (x y t : ℝ) : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ :=
  let r2 := (x - t - 5) ^ 2 + (y - t - 5) ^ 2
  let E := Real.exp ((1 - r2) / 2)
  let T := 1 - ((euler1DGamma - 1) * 5 ^ 2) / (8 * euler1DGamma * Real.pi ^ 2) * Real.exp (1 - r2)
  let ρ := T ^ (1 / (euler1DGamma - 1))
  let u := 1 - 5 / (2 * Real.pi) * E * (y - t - 5)
  let v := 1 + 5 / (2 * Real.pi) * E * (x - t - 5)
  (ρ, WithLp.toLp 2 ![ρ * u, ρ * v],
    T ^ (euler1DGamma / (euler1DGamma - 1)) / (euler1DGamma - 1) + ρ * (u ^ 2 + v ^ 2) / 2)
theorem vortexRepaired_def (x y t : ℝ) :
    let r2 := (x - t - 5) ^ 2 + (y - t - 5) ^ 2
    let E := Real.exp ((1 - r2) / 2)
    let T := 1 - ((euler1DGamma - 1) * 5 ^ 2) / (8 * euler1DGamma * Real.pi ^ 2) * Real.exp (1 - r2)
    let ρ := T ^ (1 / (euler1DGamma - 1))
    let u := 1 - 5 / (2 * Real.pi) * E * (y - t - 5)
    let v := 1 + 5 / (2 * Real.pi) * E * (x - t - 5)
    vortexRepaired x y t = (ρ, WithLp.toLp 2 ![ρ * u, ρ * v],
      T ^ (euler1DGamma / (euler1DGamma - 1)) / (euler1DGamma - 1) +
        ρ * (u ^ 2 + v ^ 2) / 2) := by rfl
@[simp, grind =] theorem vortexRepaired_fst (x y t : ℝ) :
    (vortexRepaired x y t).1 = (1 - (euler1DGamma - 1) * 5 ^ 2 /
      (8 * euler1DGamma * Real.pi ^ 2) *
        Real.exp (1 - ((x - t - 5) ^ 2 + (y - t - 5) ^ 2))) ^ (1 / (euler1DGamma - 1)) := by rfl

theorem vortexRepaired_advective (x y t : ℝ) :
    vortexRepaired x y t = vortexRepaired (x - t) (y - t) 0 := by
  simp [vortexRepaired_def, sub_zero]

theorem vortexRepaired_eq_shuVortex (x y t : ℝ) :
    vortexRepaired x y t =
      euler3DToEuler2D
        (TauCeti.PDE.CompressibleEuler.shuVortex euler1DGamma 5 ![1, 1, 0] 5 5 ![x, y, 0] t) := by
  rw [TauCeti.PDE.CompressibleEuler.shuVortex_def, TauCeti.PDE.CompressibleEuler.shuVortexPrim_def,
    TauCeti.PDE.CompressibleEuler.shuVortexTemp_def, TauCeti.PDE.CompressibleEuler.primToCons_def,
    vortexRepaired_def, euler3DToEuler2D_def]
  have hξ : x - 5 - t = x - t - 5 := by ring
  have hη : y - 5 - t = y - t - 5 := by ring
  have hc0 (a b c d e : ℝ) : ![a, b, c, d, e] 0 = a := rfl
  have hc1 (a b c d e : ℝ) : ![a, b, c, d, e] 1 = b := rfl
  have hc2 (a b c d e : ℝ) : ![a, b, c, d, e] 2 = c := rfl
  have hc3 (a b c d e : ℝ) : ![a, b, c, d, e] 3 = d := rfl
  have hc4 (a b c d e : ℝ) : ![a, b, c, d, e] 4 = e := rfl
  have hT : 1 + -((euler1DGamma - 1) * 5 ^ 2) / (8 * euler1DGamma * Real.pi ^ 2) *
      Real.exp (1 - ((x - t - 5) ^ 2 + (y - t - 5) ^ 2)) =
      1 - (euler1DGamma - 1) * 5 ^ 2 / (8 * euler1DGamma * Real.pi ^ 2) *
        Real.exp (1 - ((x - t - 5) ^ 2 + (y - t - 5) ^ 2)) := by ring
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, hξ, hη, hc0, hc1, hc2, hc3, hc4]
  rw [hT]
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · ext i; fin_cases i <;> rfl
  · rw [show (![1, 1, 0] : Fin 3 → ℝ) 2 = 0 from rfl]; ring

private lemma vortex_param_bound :
    (euler1DGamma - 1) * (5 : ℝ) ^ 2 * Real.exp 1 < 8 * euler1DGamma * Real.pi ^ 2 := by
  rw [euler1DGamma_def]; nlinarith [Real.exp_one_lt_d9, Real.pi_gt_three]

theorem vortexRepaired_admissible (x y t : ℝ) :
    vortexRepaired x y t ∈ CompressibleEuler.eulerAdmissibleSet 2 := by
  have hphys := TauCeti.PDE.CompressibleEuler.shuVortex_isPhysical
    (uInf := ![1, 1, 0]) (x₀ := 5) (y₀ := 5) one_lt_euler1DGamma vortex_param_bound ![x, y, 0] t
  have hQ3 :
      TauCeti.PDE.CompressibleEuler.shuVortex euler1DGamma 5 ![1, 1, 0] 5 5 ![x, y, 0] t 3 = 0 := by
    rw [TauCeti.PDE.CompressibleEuler.shuVortex_def, TauCeti.PDE.CompressibleEuler.primToCons_three,
      TauCeti.PDE.CompressibleEuler.shuVortexPrim_def]; simp
  rw [vortexRepaired_eq_shuVortex, CompressibleEuler.mem_eulerAdmissibleSet_iff]
  have hp : 0 < CompressibleEuler.eulerPressureOfCons euler1DGamma (euler3DToEuler2D
      (TauCeti.PDE.CompressibleEuler.shuVortex euler1DGamma 5 ![1, 1, 0] 5 5 ![x, y, 0] t)) := by
    rw [eulerPressureOfCons_euler3DToEuler2D euler1DGamma hQ3]; exact hphys.pressure_pos
  rw [CompressibleEuler.eulerPressureOfCons_def] at hp
  exact ⟨hphys.density_pos, (mul_pos_iff_of_pos_left (sub_pos.mpr one_lt_euler1DGamma)).mp hp⟩

theorem vortexRepaired_pressure_pos (x y t : ℝ) :
    0 < CompressibleEuler.eulerPressureOfCons euler1DGamma (vortexRepaired x y t) :=
  CompressibleEuler.eulerPressureOfCons_pos one_lt_euler1DGamma (vortexRepaired_admissible x y t)

/-- `vortexRepaired` solves the 2D compressible Euler equations identically on $\mathbb{R}^3$. -/
theorem vortexRepaired_solves_pde (x y t : ℝ) :
    DifferentiableAt ℝ (fun s ↦ vortexRepaired x y s) t ∧
    DifferentiableAt ℝ
      (fun s ↦ CompressibleEuler.eulerFlux euler1DGamma 0 (vortexRepaired s y t)) x ∧
    DifferentiableAt ℝ
      (fun s ↦ CompressibleEuler.eulerFlux euler1DGamma 1 (vortexRepaired x s t)) y ∧
    deriv (fun s ↦ vortexRepaired x y s) t +
      deriv (fun s ↦ CompressibleEuler.eulerFlux euler1DGamma 0 (vortexRepaired s y t)) x +
      deriv (fun s ↦ CompressibleEuler.eulerFlux euler1DGamma 1 (vortexRepaired x s t)) y = 0 := by
  let Q := TauCeti.PDE.CompressibleEuler.shuVortex euler1DGamma 5 ![1, 1, 0] 5 5
  have hsol := TauCeti.PDE.CompressibleEuler.shuVortex_isClassicalEulerSolution
    (uInf := ![1, 1, 0]) (x₀ := 5) (y₀ := 5) one_lt_euler1DGamma vortex_param_bound
  rw [TauCeti.PDE.CompressibleEuler.isClassicalEulerSolution_iff] at hsol
  rcases hsol ![x, y, 0] t (Set.mem_univ _) with ⟨_, hdtQ, hdxQ, hpde⟩
  have hQ3 : ∀ a b c : ℝ, Q ![a, b, 0] c 3 = 0 := fun a b c ↦ by
    simp only [Q]
    rw [TauCeti.PDE.CompressibleEuler.shuVortex_def, TauCeti.PDE.CompressibleEuler.primToCons_three,
      TauCeti.PDE.CompressibleEuler.shuVortexPrim_def]; simp
  have hdt : HasDerivAt (fun s ↦ vortexRepaired x y s)
      (euler3DToEuler2DCLM (deriv (fun s ↦ Q ![x, y, 0] s) t)) t :=
    (euler3DToEuler2DCLM.hasFDerivAt.comp_hasDerivAt t hdtQ.hasDerivAt).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ vortexRepaired_eq_shuVortex x y s)
  have hup0 : ∀ s : ℝ, Function.update (![x, y, 0] : Fin 3 → ℝ) 0 s = ![s, y, 0] := fun s ↦ by
    ext i; fin_cases i <;> rfl
  have hup1 : ∀ s : ℝ, Function.update (![x, y, 0] : Fin 3 → ℝ) 1 s = ![x, s, 0] := fun s ↦ by
    ext i; fin_cases i <;> rfl
  have hdx : HasDerivAt (fun s ↦ CompressibleEuler.eulerFlux euler1DGamma 0 (vortexRepaired s y t))
      (euler3DToEuler2DCLM (deriv (fun s ↦ TauCeti.PDE.CompressibleEuler.eulerFlux euler1DGamma
        (Q (Function.update ![x, y, 0] 0 s) t) 0) x)) x := by
    refine (euler3DToEuler2DCLM.hasFDerivAt.comp_hasDerivAt x
      (hdxQ 0).hasDerivAt).congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)
    rw [Function.comp_apply, euler3DToEuler2DCLM_apply, hup0 s,
      ← eulerFlux_zero_euler3DToEuler2D euler1DGamma (hQ3 s y t), ← vortexRepaired_eq_shuVortex]
  have hdy : HasDerivAt (fun s ↦ CompressibleEuler.eulerFlux euler1DGamma 1 (vortexRepaired x s t))
      (euler3DToEuler2DCLM (deriv (fun s ↦ TauCeti.PDE.CompressibleEuler.eulerFlux euler1DGamma
        (Q (Function.update ![x, y, 0] 1 s) t) 1) y)) y := by
    refine (euler3DToEuler2DCLM.hasFDerivAt.comp_hasDerivAt y
      (hdxQ 1).hasDerivAt).congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)
    rw [Function.comp_apply, euler3DToEuler2DCLM_apply, hup1 s,
      ← eulerFlux_one_euler3DToEuler2D euler1DGamma (hQ3 x s t), ← vortexRepaired_eq_shuVortex]
  have hdz : deriv (fun s ↦ TauCeti.PDE.CompressibleEuler.eulerFlux euler1DGamma
      (Q (Function.update ![x, y, 0] 2 s) t) 2) 0 = 0 := by
    have hc : ∀ s, TauCeti.PDE.CompressibleEuler.eulerFlux euler1DGamma
        (Q (Function.update ![x, y, 0] 2 s) t) 2 =
        TauCeti.PDE.CompressibleEuler.eulerFlux euler1DGamma (Q ![x, y, 0] t) 2 := fun s ↦ by
      refine congrArg (fun q ↦ TauCeti.PDE.CompressibleEuler.eulerFlux euler1DGamma q 2) ?_
      simp only [Q, TauCeti.PDE.CompressibleEuler.shuVortex_def,
        TauCeti.PDE.CompressibleEuler.shuVortexPrim_def,
        TauCeti.PDE.CompressibleEuler.shuVortexTemp_def, Function.update]
      simp
    rw [show (fun s ↦ TauCeti.PDE.CompressibleEuler.eulerFlux euler1DGamma
        (Q (Function.update ![x, y, 0] 2 s) t) 2) = fun _ ↦
        TauCeti.PDE.CompressibleEuler.eulerFlux euler1DGamma (Q ![x, y, 0] t) 2 from funext hc]
    exact deriv_const 0 _
  refine ⟨hdt.differentiableAt, hdx.differentiableAt, hdy.differentiableAt, ?_⟩
  rw [hdt.deriv, hdx.deriv, hdy.deriv, ← map_add, ← map_add]
  rw [Fin.sum_univ_three] at hpde
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hpde
  rw [show (![x, y, 0] : Fin 3 → ℝ) 2 = 0 from rfl, hdz, add_zero] at hpde
  rw [show deriv (fun s ↦ Q ![x, y, 0] s) t +
      deriv (fun s ↦ TauCeti.PDE.CompressibleEuler.eulerFlux euler1DGamma
        (Q (Function.update ![x, y, 0] 0 s) t) 0) x +
      deriv (fun s ↦ TauCeti.PDE.CompressibleEuler.eulerFlux euler1DGamma
        (Q (Function.update ![x, y, 0] 1 s) t) 1) y = 0 from by
    linear_combination hpde, map_zero]

/-- Literal printed 2D vortex state from Section 5.5 of `main.tex`, where $r = \bar{x}^2 +
\bar{y}^2$ (making $1 - r^2 = 1 - (\bar{x}^2 + \bar{y}^2)^2$). -/
def vortexLiteral (x y t : ℝ) : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ :=
  let r := (x - t - 5) ^ 2 + (y - t - 5) ^ 2
  let E := Real.exp ((1 - r ^ 2) / 2)
  let T := 1 - ((euler1DGamma - 1) * 5 ^ 2) / (8 * euler1DGamma * Real.pi ^ 2) *
    Real.exp (1 - r ^ 2)
  let ρ := T ^ (1 / (euler1DGamma - 1))
  let u := 1 - 5 / (2 * Real.pi) * E * (y - t - 5)
  let v := 1 + 5 / (2 * Real.pi) * E * (x - t - 5)
  (ρ, WithLp.toLp 2 ![ρ * u, ρ * v],
    T ^ (euler1DGamma / (euler1DGamma - 1)) / (euler1DGamma - 1) + ρ * (u ^ 2 + v ^ 2) / 2)
theorem vortexLiteral_def (x y t : ℝ) :
    let r := (x - t - 5) ^ 2 + (y - t - 5) ^ 2
    let E := Real.exp ((1 - r ^ 2) / 2)
    let T := 1 - ((euler1DGamma - 1) * 5 ^ 2) / (8 * euler1DGamma * Real.pi ^ 2) *
      Real.exp (1 - r ^ 2)
    let ρ := T ^ (1 / (euler1DGamma - 1))
    let u := 1 - 5 / (2 * Real.pi) * E * (y - t - 5)
    let v := 1 + 5 / (2 * Real.pi) * E * (x - t - 5)
    vortexLiteral x y t = (ρ, WithLp.toLp 2 ![ρ * u, ρ * v],
      T ^ (euler1DGamma / (euler1DGamma - 1)) / (euler1DGamma - 1) +
        ρ * (u ^ 2 + v ^ 2) / 2) := by rfl
@[simp, grind =] theorem vortexLiteral_fst (x y t : ℝ) :
    (vortexLiteral x y t).1 = (1 - (euler1DGamma - 1) * 5 ^ 2 /
      (8 * euler1DGamma * Real.pi ^ 2) *
        Real.exp (1 - ((x - t - 5) ^ 2 + (y - t - 5) ^ 2) ^ 2)) ^ (1 / (euler1DGamma - 1)) := by
  rfl

theorem vortexLiteral_advective (x y t : ℝ) :
    vortexLiteral x y t = vortexLiteral (x - t) (y - t) 0 := by simp [vortexLiteral_def, sub_zero]

private lemma vortexLiteral_temp_pos (x y t : ℝ) :
    0 < 1 - ((euler1DGamma - 1) * (5 : ℝ) ^ 2) / (8 * euler1DGamma * Real.pi ^ 2) *
      Real.exp (1 - ((x - t - 5) ^ 2 + (y - t - 5) ^ 2) ^ 2) := by
  have hden : 0 < 8 * euler1DGamma * Real.pi ^ 2 := by rw [euler1DGamma_def]; positivity
  have hexp : Real.exp (1 - ((x - t - 5) ^ 2 + (y - t - 5) ^ 2) ^ 2) ≤ Real.exp 1 :=
    Real.exp_le_exp.mpr (by linarith [sq_nonneg ((x - t - 5) ^ 2 + (y - t - 5) ^ 2)])
  have hnum : (euler1DGamma - 1) * (5 : ℝ) ^ 2 *
      Real.exp (1 - ((x - t - 5) ^ 2 + (y - t - 5) ^ 2) ^ 2) < 8 * euler1DGamma * Real.pi ^ 2 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left hexp
      (mul_nonneg (sub_nonneg.mpr one_lt_euler1DGamma.le) (by norm_num))) vortex_param_bound
  rw [sub_pos, div_mul_eq_mul_div, div_lt_one hden]; exact hnum

theorem vortexLiteral_admissible (x y t : ℝ) :
    vortexLiteral x y t ∈ CompressibleEuler.eulerAdmissibleSet 2 := by
  have hT := vortexLiteral_temp_pos x y t
  have hγ1 : 0 < euler1DGamma - 1 := sub_pos.mpr one_lt_euler1DGamma
  rw [vortexLiteral_def, CompressibleEuler.mem_eulerAdmissibleSet_iff,
    EuclideanSpace.real_norm_sq_eq]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  set T := 1 - ((euler1DGamma - 1) * (5 : ℝ) ^ 2) / (8 * euler1DGamma * Real.pi ^ 2) *
    Real.exp (1 - ((x - t - 5) ^ 2 + (y - t - 5) ^ 2) ^ 2)
  set ρ := T ^ (1 / (euler1DGamma - 1))
  have hρ : 0 < ρ := Real.rpow_pos_of_pos hT _
  have hp : 0 < T ^ (euler1DGamma / (euler1DGamma - 1)) := Real.rpow_pos_of_pos hT _
  refine ⟨hρ, ?_⟩
  set u := 1 - 5 / (2 * Real.pi) *
    Real.exp ((1 - ((x - t - 5) ^ 2 + (y - t - 5) ^ 2) ^ 2) / 2) * (y - t - 5)
  set v := 1 + 5 / (2 * Real.pi) *
    Real.exp ((1 - ((x - t - 5) ^ 2 + (y - t - 5) ^ 2) ^ 2) / 2) * (x - t - 5)
  have hdiff : T ^ (euler1DGamma / (euler1DGamma - 1)) / (euler1DGamma - 1) +
      ρ * (u ^ 2 + v ^ 2) / 2 - ((ρ * u) ^ 2 + (ρ * v) ^ 2) / (2 * ρ) =
      T ^ (euler1DGamma / (euler1DGamma - 1)) / (euler1DGamma - 1) := by field_simp [hρ.ne']; ring
  rw [hdiff]; exact div_pos hp hγ1

private lemma hasDerivAt_euler2D_prim_flux {γ : ℝ} (hγ : γ ≠ 1) {ρ u v p : ℝ → ℝ}
    {dρ du dv dp s : ℝ} (hρ_ne : ∀ r, ρ r ≠ 0) (hρ : HasDerivAt ρ dρ s)
    (hu : HasDerivAt u du s) (hv : HasDerivAt v dv s) (hp : HasDerivAt p dp s) :
    let cons r : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ :=
      (ρ r, WithLp.toLp 2 ![ρ r * u r, ρ r * v r], p r / (γ - 1) + ρ r * (u r ^ 2 + v r ^ 2) / 2)
    let E := p s / (γ - 1) + ρ s * (u s ^ 2 + v s ^ 2) / 2
    let dE := dp / (γ - 1) + (dρ * (u s ^ 2 + v s ^ 2) + ρ s * (2 * u s * du + 2 * v s * dv)) / 2
    HasDerivAt cons (dρ, WithLp.toLp 2 ![dρ * u s + ρ s * du, dρ * v s + ρ s * dv], dE) s ∧
    HasDerivAt (fun r ↦ CompressibleEuler.eulerFlux γ 0 (cons r))
      (dρ * u s + ρ s * du, WithLp.toLp 2 ![dρ * u s ^ 2 + ρ s * (2 * u s * du) + dp,
        (dρ * u s + ρ s * du) * v s + ρ s * u s * dv], du * (E + p s) + u s * (dE + dp)) s ∧
    HasDerivAt (fun r ↦ CompressibleEuler.eulerFlux γ 1 (cons r))
      (dρ * v s + ρ s * dv, WithLp.toLp 2 ![(dρ * v s + ρ s * dv) * u s + ρ s * v s * du,
        dρ * v s ^ 2 + ρ s * (2 * v s * dv) + dp], dv * (E + p s) + v s * (dE + dp)) s := by
  have hγ1 : γ - 1 ≠ 0 := sub_ne_zero.mpr hγ
  have hu2 := hasDerivAt_sq' hu; have hv2 := hasDerivAt_sq' hv
  have hE : HasDerivAt (fun r ↦ p r / (γ - 1) + ρ r * (u r ^ 2 + v r ^ 2) / 2)
      (dp / (γ - 1) + (dρ * (u s ^ 2 + v s ^ 2) + ρ s * (2 * u s * du + 2 * v s * dv)) / 2) s :=
    ((hp.div_const (γ - 1)).add ((hρ.mul (hu2.add hv2)).div_const 2)).congr_deriv
      (by simp [Pi.add_apply])
  have htoLp : ∀ {a b : ℝ → ℝ} {da db : ℝ}, HasDerivAt a da s → HasDerivAt b db s →
      HasDerivAt (fun r ↦ WithLp.toLp 2 ![a r, b r]) (WithLp.toLp 2 ![da, db]) s :=
    fun ha hb ↦ (WithLp.linearEquiv 2 ℝ
      (Fin 2 → ℝ)).symm.toLinearMap.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s
      (hasDerivAt_pi.mpr fun i ↦ by fin_cases i <;> assumption)
  have hp_cons : ∀ r, CompressibleEuler.eulerPressureOfCons γ (ρ r, WithLp.toLp 2 ![ρ r * u r,
      ρ r * v r], p r / (γ - 1) + ρ r * (u r ^ 2 + v r ^ 2) / 2) = p r := fun r ↦ by
    rw [CompressibleEuler.eulerPressureOfCons_def, EuclideanSpace.real_norm_sq_eq]
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp [hρ_ne r, hγ1]; ring
  have hflux0 : ∀ r, CompressibleEuler.eulerFlux γ 0 (ρ r, WithLp.toLp 2 ![ρ r * u r, ρ r * v r],
      p r / (γ - 1) + ρ r * (u r ^ 2 + v r ^ 2) / 2) = (ρ r * u r, WithLp.toLp 2 ![ρ r * u r ^ 2 +
        p r, (ρ r * u r) * v r], u r * ((p r / (γ - 1) + ρ r * (u r ^ 2 + v r ^ 2) / 2) + p r)) :=
    fun r ↦ by
      rw [CompressibleEuler.eulerFlux_def, hp_cons r]
      refine Prod.ext rfl (Prod.ext (by ext i; fin_cases i <;>
        simp [PiLp.smul_apply, smul_eq_mul, EuclideanSpace.single] <;> field_simp [hρ_ne r])
        (by dsimp; field_simp [hρ_ne r]))
  have hflux1 : ∀ r, CompressibleEuler.eulerFlux γ 1 (ρ r, WithLp.toLp 2 ![ρ r * u r, ρ r * v r],
      p r / (γ - 1) + ρ r * (u r ^ 2 + v r ^ 2) / 2) =
      (ρ r * v r, WithLp.toLp 2 ![(ρ r * v r) * u r, ρ r * v r ^ 2 + p r],
        v r * ((p r / (γ - 1) + ρ r * (u r ^ 2 + v r ^ 2) / 2) + p r)) :=
    fun r ↦ by
      rw [CompressibleEuler.eulerFlux_def, hp_cons r]
      refine Prod.ext rfl (Prod.ext (by ext i; fin_cases i <;>
        simp [PiLp.smul_apply, smul_eq_mul, EuclideanSpace.single] <;> field_simp [hρ_ne r])
        (by dsimp; field_simp [hρ_ne r]))
  refine ⟨hρ.prodMk ((htoLp (hρ.mul hu) (hρ.mul hv)).prodMk hE), ?_, ?_⟩
  · simp_rw [hflux0]; exact (hρ.mul hu).prodMk ((htoLp ((hρ.mul hu2).add hp)
      ((hρ.mul hu).mul hv)).prodMk (hu.mul (hE.add hp)))
  · simp_rw [hflux1]; exact (hρ.mul hv).prodMk ((htoLp ((hρ.mul hv).mul hu)
      ((hρ.mul hv2).add hp)).prodMk (hv.mul (hE.add hp)))

private lemma hasDerivAt_vortexLiteral_curve {fξ fη : ℝ → ℝ} {dξ dη s : ℝ}
    (hξ : HasDerivAt fξ dξ s) (hη : HasDerivAt fη dη s) :
    let γ := euler1DGamma; let r := fξ s ^ 2 + fη s ^ 2; let dr := 2 * fξ s * dξ + 2 * fη s * dη
    let E := Real.exp ((1 - r ^ 2) / 2); let dE := -(r * dr) * E
    let T := 1 - ((γ - 1) * 5 ^ 2) / (8 * γ * Real.pi ^ 2) * Real.exp (1 - r ^ 2)
    let dT := ((γ - 1) * 5 ^ 2) / (4 * γ * Real.pi ^ 2) * Real.exp (1 - r ^ 2) * r * dr
    let ρ := T ^ (1 / (γ - 1)); let dρ := (1 / (γ - 1)) * T ^ (1 / (γ - 1) - 1) * dT
    let u := 1 - 5 / (2 * Real.pi) * E * fη s; let du := -(5 / (2 * Real.pi) * (dE * fη s + E * dη))
    let v := 1 + 5 / (2 * Real.pi) * E * fξ s; let dv := 5 / (2 * Real.pi) * (dE * fξ s + E * dξ)
    let p := T ^ (γ / (γ - 1)); let dp := (γ / (γ - 1)) * T ^ (1 / (γ - 1)) * dT
    let Etot := p / (γ - 1) + ρ * (u ^ 2 + v ^ 2) / 2
    let dEtot := dp / (γ - 1) + (dρ * (u ^ 2 + v ^ 2) + ρ * (2 * u * du + 2 * v * dv)) / 2
    HasDerivAt (fun z ↦ vortexLiteral (fξ z + 5) (fη z + 5) 0)
      (dρ, WithLp.toLp 2 ![dρ * u + ρ * du, dρ * v + ρ * dv], dEtot) s ∧
    HasDerivAt (fun z ↦ CompressibleEuler.eulerFlux γ 0 (vortexLiteral (fξ z + 5) (fη z + 5) 0))
      (dρ * u + ρ * du, WithLp.toLp 2 ![dρ * u ^ 2 + ρ * (2 * u * du) + dp,
        (dρ * u + ρ * du) * v + ρ * u * dv], du * (Etot + p) + u * (dEtot + dp)) s ∧
    HasDerivAt (fun z ↦ CompressibleEuler.eulerFlux γ 1 (vortexLiteral (fξ z + 5) (fη z + 5) 0))
      (dρ * v + ρ * dv, WithLp.toLp 2 ![(dρ * v + ρ * dv) * u + ρ * v * du,
        dρ * v ^ 2 + ρ * (2 * v * dv) + dp], dv * (Etot + p) + v * (dEtot + dp)) s := by
  have hγ : euler1DGamma ≠ 1 := one_lt_euler1DGamma.ne'
  have hγ1 : euler1DGamma - 1 ≠ 0 := sub_ne_zero.mpr hγ
  let rFn : ℝ → ℝ := fun z ↦ fξ z ^ 2 + fη z ^ 2
  let dr := 2 * fξ s * dξ + 2 * fη s * dη
  let dT := ((euler1DGamma - 1) * (5 : ℝ) ^ 2) / (4 * euler1DGamma * Real.pi ^ 2) *
    Real.exp (1 - rFn s ^ 2) * rFn s * dr
  let T := 1 - ((euler1DGamma - 1) * (5 : ℝ) ^ 2) / (8 * euler1DGamma * Real.pi ^ 2) *
    Real.exp (1 - rFn s ^ 2)
  have hr : HasDerivAt rFn dr s := (hasDerivAt_sq' hξ).add (hasDerivAt_sq' hη)
  have hr2 : HasDerivAt (fun z ↦ 1 - rFn z ^ 2) (-(2 * rFn s * dr)) s :=
    (hasDerivAt_sq' hr).const_sub 1
  have hE : HasDerivAt (fun z ↦ Real.exp ((1 - rFn z ^ 2) / 2))
      (-(rFn s * dr) * Real.exp ((1 - rFn s ^ 2) / 2)) s :=
    ((hr2.div_const 2).exp).congr_deriv (by ring)
  have hT_pos : ∀ z, 0 < 1 - ((euler1DGamma - 1) * (5 : ℝ) ^ 2) /
      (8 * euler1DGamma * Real.pi ^ 2) * Real.exp (1 - rFn z ^ 2) := fun z ↦ by
    simpa [rFn, sub_zero] using vortexLiteral_temp_pos (fξ z + 5) (fη z + 5) 0
  have hT : HasDerivAt (fun z ↦ 1 - ((euler1DGamma - 1) * (5 : ℝ) ^ 2) /
      (8 * euler1DGamma * Real.pi ^ 2) * Real.exp (1 - rFn z ^ 2)) dT s :=
    (((hr2.exp.const_mul (((euler1DGamma - 1) * (5 : ℝ) ^ 2) /
      (8 * euler1DGamma * Real.pi ^ 2))).const_sub 1)).congr_deriv (by dsimp [dT]; ring)
  have hρ : HasDerivAt (fun z ↦ (1 - ((euler1DGamma - 1) * (5 : ℝ) ^ 2) /
      (8 * euler1DGamma * Real.pi ^ 2) * Real.exp (1 - rFn z ^ 2)) ^ (1 / (euler1DGamma - 1)))
      ((1 / (euler1DGamma - 1)) * T ^ (1 / (euler1DGamma - 1) - 1) * dT) s :=
    (hT.rpow_const (p := 1 / (euler1DGamma - 1)) (Or.inl (hT_pos s).ne')).congr_deriv (by ring)
  have hp : HasDerivAt (fun z ↦ (1 - ((euler1DGamma - 1) * (5 : ℝ) ^ 2) /
      (8 * euler1DGamma * Real.pi ^ 2) * Real.exp (1 - rFn z ^ 2)) ^
        (euler1DGamma / (euler1DGamma - 1)))
      ((euler1DGamma / (euler1DGamma - 1)) * T ^ (1 / (euler1DGamma - 1)) * dT) s := by
    have h := hT.rpow_const (p := euler1DGamma / (euler1DGamma - 1)) (Or.inl (hT_pos s).ne')
    rw [show euler1DGamma / (euler1DGamma - 1) - 1 = 1 / (euler1DGamma - 1) by
      field_simp [hγ1]; ring] at h
    exact h.congr_deriv (by ring)
  have hu : HasDerivAt (fun z ↦ 1 - 5 / (2 * Real.pi) *
      Real.exp ((1 - rFn z ^ 2) / 2) * fη z)
      (-((5 : ℝ) / (2 * Real.pi) *
        ((-(rFn s * dr) * Real.exp ((1 - rFn s ^ 2) / 2)) * fη s +
          Real.exp ((1 - rFn s ^ 2) / 2) * dη))) s :=
    (((hE.const_mul (5 / (2 * Real.pi))).mul hη).const_sub 1).congr_deriv (by ring)
  have hv : HasDerivAt (fun z ↦ 1 + 5 / (2 * Real.pi) *
      Real.exp ((1 - rFn z ^ 2) / 2) * fξ z)
      ((5 : ℝ) / (2 * Real.pi) *
        ((-(rFn s * dr) * Real.exp ((1 - rFn s ^ 2) / 2)) * fξ s +
          Real.exp ((1 - rFn s ^ 2) / 2) * dξ)) s :=
    (((hE.const_mul (5 / (2 * Real.pi))).mul hξ).const_add 1).congr_deriv (by ring)
  have hres := hasDerivAt_euler2D_prim_flux hγ
    (fun z ↦ (Real.rpow_pos_of_pos (hT_pos z) _).ne') hρ hu hv hp
  simpa only [vortexLiteral_def, rFn, add_sub_cancel_right, sub_zero] using hres

/-- **Printed 2D Vortex Formula Counterexample**: at `(x, y, t) = (6, 5, 0)` (`x̄ = 1, ȳ = 0`), the
literal printed 2D vortex formula `vortexLiteral` has strictly positive `x`-momentum PDE residual
`ρ * (25 / (4 * π^2)) * (2 - 1) > 0`. -/
theorem vortexLiteral_xMom_residual_at_6_5_0 :
    (deriv (fun s ↦ vortexLiteral 6 5 s) 0 +
      deriv (fun s ↦ CompressibleEuler.eulerFlux euler1DGamma 0 (vortexLiteral s 5 0)) 6 +
      deriv (fun s ↦ CompressibleEuler.eulerFlux euler1DGamma 1 (vortexLiteral 6 s 0)) 5).2.1 0 =
      (vortexLiteral 6 5 0).1 * (25 / (4 * Real.pi ^ 2)) * (2 - 1) := by
  have hηt : HasDerivAt (fun s : ℝ ↦ -s) (-1) 0 := by
    simpa [Pi.neg_def] using (hasDerivAt_id (0 : ℝ)).neg
  have hdt := (hasDerivAt_vortexLiteral_curve (fξ := fun s ↦ 1 - s) (fη := fun s ↦ -s) (s := 0)
    (by simpa using (hasDerivAt_id (0 : ℝ)).const_sub 1) hηt).1
  have hdx := (hasDerivAt_vortexLiteral_curve (fξ := fun s ↦ s - 5) (fη := fun _ ↦ 0) (s := 6)
    (by simpa using (hasDerivAt_id (6 : ℝ)).sub_const 5) (hasDerivAt_const 6 (0 : ℝ))).2.1
  have hdy := (hasDerivAt_vortexLiteral_curve (fξ := fun _ ↦ 1) (fη := fun s ↦ s - 5) (s := 5)
    (hasDerivAt_const 5 (1 : ℝ)) (by simpa using (hasDerivAt_id (5 : ℝ)).sub_const 5)).2.2
  have ht_eq : (fun s ↦ vortexLiteral (1 - s + 5) (-s + 5) 0) = fun s ↦ vortexLiteral 6 5 s :=
    funext fun s ↦ by
      rw [vortexLiteral_advective 6 5 s, show 1 - s + 5 = 6 - s by ring,
        show -s + 5 = 5 - s by ring]
  have hx_eq : (fun s ↦ CompressibleEuler.eulerFlux euler1DGamma 0
      (vortexLiteral (s - 5 + 5) (0 + 5) 0)) =
      fun s ↦ CompressibleEuler.eulerFlux euler1DGamma 0 (vortexLiteral s 5 0) :=
    funext fun s ↦ by rw [show s - 5 + 5 = s by ring, show (0 + 5 : ℝ) = 5 by ring]
  have hy_eq : (fun s ↦ CompressibleEuler.eulerFlux euler1DGamma 1
      (vortexLiteral (1 + 5) (s - 5 + 5) 0)) =
      fun s ↦ CompressibleEuler.eulerFlux euler1DGamma 1 (vortexLiteral 6 s 0) :=
    funext fun s ↦ by rw [show (1 + 5 : ℝ) = 6 by ring, show s - 5 + 5 = s by ring]
  rw [ht_eq] at hdt; rw [hx_eq] at hdx; rw [hy_eq] at hdy; rw [hdt.deriv, hdx.deriv, hdy.deriv]
  have hγ : euler1DGamma ≠ 0 := (lt_trans zero_lt_one one_lt_euler1DGamma).ne'
  have hγ1 : euler1DGamma - 1 ≠ 0 := sub_ne_zero.mpr one_lt_euler1DGamma.ne'
  have hπ : Real.pi ≠ 0 := Real.pi_pos.ne'
  simp only [Prod.fst_add, Prod.snd_add, PiLp.add_apply, Matrix.cons_val_zero, sub_zero, neg_zero]
  norm_num [Real.exp_zero]
  generalize (1 - (euler1DGamma - 1) * 25 / (8 * euler1DGamma * Real.pi ^ 2)) ^
    (euler1DGamma - 1)⁻¹ = ρ₀
  generalize (1 - (euler1DGamma - 1) * 25 / (8 * euler1DGamma * Real.pi ^ 2)) ^
    ((euler1DGamma - 1)⁻¹ - 1) = ρ₁
  field_simp [hγ, hγ1, hπ]; ring

/-- The literal printed formula `vortexLiteral` is physically admissible and advected everywhere,
yet fails the 2D compressible Euler equations at `(6, 5, 0)`. -/
theorem vortexLiteral_not_eulerSolution :
    (∀ x y t, vortexLiteral x y t ∈ CompressibleEuler.eulerAdmissibleSet 2) ∧
    (∀ x y t, vortexLiteral x y t = vortexLiteral (x - t) (y - t) 0) ∧
    deriv (fun s ↦ vortexLiteral 6 5 s) 0 +
      deriv (fun s ↦ CompressibleEuler.eulerFlux euler1DGamma 0 (vortexLiteral s 5 0)) 6 +
      deriv (fun s ↦ CompressibleEuler.eulerFlux euler1DGamma 1 (vortexLiteral 6 s 0)) 5 ≠ 0 := by
  refine ⟨vortexLiteral_admissible, vortexLiteral_advective, fun hzero ↦ ?_⟩
  have hm := congrArg (fun V : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ ↦ V.2.1 0) hzero
  rw [vortexLiteral_xMom_residual_at_6_5_0] at hm
  have hpos : 0 < (vortexLiteral 6 5 0).1 * (25 / (4 * Real.pi ^ 2)) * (2 - 1) := by
    have := (vortexLiteral_admissible 6 5 0).1; positivity
  exact hpos.ne' (by simpa using hm)

end TwoDimensional

end Papers.arxiv_2210_14075
