module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arpit Babbar, Sudarshan Kumar Kenettinkara,
   Praveen Chandrashekar, "Lax-Wendroff flux reconstruction method for hyperbolic conservation
   laws", arXiv:2207.02954, https://arxiv.org/abs/2207.02954, DOI:
   https://doi.org/10.1016/j.jcp.2022.111423. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2207_02954.AnalyticalBenchmarks

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Two-Dimensional Scalar Advection, Burgers, and 2D Euler Isentropic Vortex Benchmarks

Exact 2D constant and rotational advection solutions (with inflow/outflow boundary signs on
`[0, 1]^2`), LeVeque's composite rotation signal (smooth hump, cone, and slotted disc), the
diagonal traveling reduction and smooth/shocked characteristic analysis for 2D inviscid Burgers,
the 2D compressible Euler equations (`\label{eq:2deuler}`, `\label{eq:2dstate}`), full verification
of the exact 2D isentropic vortex solution, and the Mach-10 Double Mach reflection shock initial
and boundary conditions with exact Rankine–Hugoniot jump verification.

## Main declarations

* **2D scalar advection & Burgers**: `Papers.«arxiv-2207.02954».advect2DConstSol`,
  `rotate2DSol`, `rotate2DGaussianInit`, `rotate2D_inflow_outflow_signs`, `rotate2DShiftedSol`,
  `rotateHumpInit`, `rotateConeInit`, `leVequeSlottedDisc`, `rotateSlottedDiscInit`,
  `compositeRotateInit`, `compositeRotate_discs_disjoint`, `compositeRotateInit_mem_Icc`,
  `compositeRotateInit_leVeque_mem_Icc`, `burgers2D_of_1D_pde`, `burgers2DInit1D`,
  `burgers2DChar`, `burgers2DCharInv`, `burgers2DSol`, `burgers2DSol_satisfies_pde`,
  `burgers2D_smooth_and_shock_times`.
* **2D Euler, isentropic vortex & Double Mach reflection**:
  `Papers.«arxiv-2207.02954».euler2DConserved`, `euler2DPressure`, `euler2DFluxX`,
  `euler2DFluxY`, `euler2DFluxXPrim`, `euler2DFluxYPrim`, `vortexDensity`, `vortexVelX`,
  `vortexVelY`, `vortexPressure`, `vortexConserved`, `vortex_positivity`,
  `vortex_paper_positivity_cond`, `vortex_vel_div_free`, `vortex_satisfies_pde`,
  `vortex_diagonal_period`, `isentropic_vortex_paper_witness`, `dmrBoundaryPrim`,
  `dmrInitPrim`, `dmrBoundaryConserved`, `dmrInitConserved`, `dmrBoundaryPrim_pos`,
  `dmr_rankineHugoniot`, `dmrBoundaryConserved_rankineHugoniot`.

## Source correspondence

* `paper.tex`:
  - Section 11 (`\label{sec:res2d}`, `\label{eq:2dvaradv}`, `\label{eq:2dburger}`):
    `advect2DConstSol`, `rotate2DSol`, `rotate2DGaussianInit`, `rotate2DShiftedSol`,
    `rotateHumpInit`, `rotateConeInit`, `leVequeSlottedDisc`, `rotateSlottedDiscInit`,
    `compositeRotateInit`, `compositeRotate_discs_disjoint`, `compositeRotateInit_mem_Icc`,
    `burgers2D_of_1D_pde`, `burgers2DSol`, `burgers2DSol_satisfies_pde`,
    `burgers2D_smooth_and_shock_times`.
  - Section 12 (`\label{eq:2deuler}`, `\label{eq:2dstate}`): `euler2DConserved`,
    `euler2DPressure`, `euler2DFluxX`, `euler2DFluxY`, `euler2DFluxXPrim`, `euler2DFluxYPrim`,
    `vortexDensity`, `vortexVelX`, `vortexVelY`, `vortexPressure`, `vortexConserved`,
    `vortex_positivity`, `vortex_paper_positivity_cond`, `vortex_vel_div_free`,
    `vortex_satisfies_pde`, `vortex_diagonal_period`, `isentropic_vortex_paper_witness`,
    `dmrBoundaryPrim`, `dmrInitPrim`, `dmrBoundaryConserved`, `dmrInitConserved`,
    `dmrBoundaryPrim_pos`, `dmr_rankineHugoniot`, `dmrBoundaryConserved_rankineHugoniot`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2207_02954

/-! ### 1. 2D Scalar Advection and 2D Inviscid Burgers (`\label{eq:2dburger}`, Section 11) -/

section Benchmarks2D

/-- Exact solution $u(x, y, t) = \sin(2\pi(x - t))\sin(2\pi(y - t))$ for $u_t + u_x + u_y = 0$. -/
noncomputable def advect2DConstSol (x y t : ℝ) : ℝ :=
  Real.sin (2 * Real.pi * (x - t)) * Real.sin (2 * Real.pi * (y - t))

theorem advect2DConstSol_def : advect2DConstSol = fun x y t ↦
    Real.sin (2 * Real.pi * (x - t)) * Real.sin (2 * Real.pi * (y - t)) := rfl

@[grind =] theorem advect2DConstSol_apply (x y t : ℝ) : advect2DConstSol x y t =
    Real.sin (2 * Real.pi * (x - t)) * Real.sin (2 * Real.pi * (y - t)) := rfl

@[simp] theorem advect2DConstSol_zero (x y : ℝ) :
    advect2DConstSol x y 0 = Real.sin (2 * Real.pi * x) * Real.sin (2 * Real.pi * y) := by
  simp [advect2DConstSol_apply]

theorem advect2DConstSol_satisfies_pde (x y t : ℝ) :
    deriv (advect2DConstSol x y) t +
      deriv (fun s ↦ advect2DConstSol s y t) x +
      deriv (fun r ↦ advect2DConstSol x r t) y = 0 := by
  set α := 2 * Real.pi * (x - t); set β := 2 * Real.pi * (y - t)
  have h1t : HasDerivAt (fun τ ↦ 2 * Real.pi * (x - τ)) (-(2 * Real.pi)) t := by
    simpa using ((hasDerivAt_id' t).const_sub x).const_mul (2 * Real.pi)
  have h2t : HasDerivAt (fun τ ↦ 2 * Real.pi * (y - τ)) (-(2 * Real.pi)) t := by
    simpa using ((hasDerivAt_id' t).const_sub y).const_mul (2 * Real.pi)
  have h1x : HasDerivAt (fun s ↦ 2 * Real.pi * (s - t)) (2 * Real.pi) x := by
    simpa using ((hasDerivAt_id' x).sub_const t).const_mul (2 * Real.pi)
  have h2y : HasDerivAt (fun r ↦ 2 * Real.pi * (r - t)) (2 * Real.pi) y := by
    simpa using ((hasDerivAt_id' y).sub_const t).const_mul (2 * Real.pi)
  have ht : HasDerivAt (advect2DConstSol x y)
      (Real.cos α * (-(2 * Real.pi)) * Real.sin β +
        Real.sin α * (Real.cos β * (-(2 * Real.pi)))) t := h1t.sin.fun_mul h2t.sin
  have hx : HasDerivAt (fun s ↦ advect2DConstSol s y t)
      (Real.cos α * (2 * Real.pi) * Real.sin β) x := h1x.sin.mul_const (Real.sin β)
  have hy : HasDerivAt (fun r ↦ advect2DConstSol x r t)
      (Real.sin α * (Real.cos β * (2 * Real.pi))) y := h2y.sin.const_mul (Real.sin α)
  rw [ht.deriv, hx.deriv, hy.deriv]; ring

/-- Exact circular-rotation solution $u(x, y, t) = u_0(x\cos t + y\sin t, -x\sin t + y\cos t)$
for $\mathbf{a}(x, y) = (-y, x)$. -/
noncomputable def rotate2DSol (u0 : ℝ × ℝ → ℝ) (x y t : ℝ) : ℝ :=
  u0 (x * Real.cos t + y * Real.sin t, -x * Real.sin t + y * Real.cos t)

theorem rotate2DSol_def (u0 : ℝ × ℝ → ℝ) : rotate2DSol u0 = fun x y t ↦
    u0 (x * Real.cos t + y * Real.sin t, -x * Real.sin t + y * Real.cos t) := rfl

@[grind =] theorem rotate2DSol_apply (u0 : ℝ × ℝ → ℝ) (x y t : ℝ) : rotate2DSol u0 x y t =
    u0 (x * Real.cos t + y * Real.sin t, -x * Real.sin t + y * Real.cos t) := rfl

@[simp] theorem rotate2DSol_zero (u0 : ℝ × ℝ → ℝ) (x y : ℝ) :
    rotate2DSol u0 x y 0 = u0 (x, y) := by simp [rotate2DSol_apply]

/-- For any $C^1$ datum `u0`, `rotate2DSol u0` satisfies
$\partial_t u + \partial_x (-y u) + \partial_y (x u) = 0$ everywhere on $\mathbb{R}^3$. -/
theorem rotate2DSol_satisfies_pde {u0 : ℝ × ℝ → ℝ} (hu0 : ContDiff ℝ 1 u0) (x y t : ℝ) :
    deriv (rotate2DSol u0 x y) t +
      deriv (fun s ↦ (-y) * rotate2DSol u0 s y t) x +
      deriv (fun r ↦ x * rotate2DSol u0 x r t) y = 0 := by
  set ξ := x * Real.cos t + y * Real.sin t; set η := -x * Real.sin t + y * Real.cos t
  set G := fderiv ℝ u0 (ξ, η); have hG := (hu0.differentiable one_ne_zero (ξ, η)).hasFDerivAt
  have hp_t : HasDerivAt
      (fun τ : ℝ ↦ (x * Real.cos τ + y * Real.sin τ, -x * Real.sin τ + y * Real.cos τ))
      (η, -ξ) t :=
    ((((Real.hasDerivAt_cos t).const_mul x).fun_add
      ((Real.hasDerivAt_sin t).const_mul y)).congr_deriv (by dsimp [η]; ring)).prodMk
      ((((Real.hasDerivAt_sin t).const_mul (-x)).fun_add
        ((Real.hasDerivAt_cos t).const_mul y)).congr_deriv (by dsimp [ξ]; ring))
  have hx1 : HasDerivAt (fun s : ℝ ↦ s * Real.cos t + y * Real.sin t) (Real.cos t) x := by
    simpa using ((hasDerivAt_id' x).mul_const (Real.cos t)).add_const (y * Real.sin t)
  have hx2 : HasDerivAt (fun s : ℝ ↦ -s * Real.sin t + y * Real.cos t) (-Real.sin t) x := by
    simpa using ((hasDerivAt_id' x).neg.mul_const (Real.sin t)).add_const (y * Real.cos t)
  have hy1 : HasDerivAt (fun r : ℝ ↦ x * Real.cos t + r * Real.sin t) (Real.sin t) y := by
    simpa using ((hasDerivAt_id' y).mul_const (Real.sin t)).const_add (x * Real.cos t)
  have hy2 : HasDerivAt (fun r : ℝ ↦ -x * Real.sin t + r * Real.cos t) (Real.cos t) y := by
    simpa using ((hasDerivAt_id' y).mul_const (Real.cos t)).const_add (-x * Real.sin t)
  have ht : HasDerivAt (rotate2DSol u0 x y) (G (η, -ξ)) t := hG.comp_hasDerivAt t hp_t
  have hx : HasDerivAt (fun s ↦ (-y) * rotate2DSol u0 s y t)
      ((-y) * G (Real.cos t, -Real.sin t)) x :=
    (hG.comp_hasDerivAt x (hx1.prodMk hx2)).const_mul (-y)
  have hy : HasDerivAt (fun r ↦ x * rotate2DSol u0 x r t)
      (x * G (Real.sin t, Real.cos t)) y := (hG.comp_hasDerivAt y (hy1.prodMk hy2)).const_mul x
  rw [ht.deriv, hx.deriv, hy.deriv]
  simp_rw [← smul_eq_mul, ← map_smul, ← map_add]
  have hzero : (η, -ξ) + (-y) • (Real.cos t, -Real.sin t) + x • (Real.sin t, Real.cos t) = 0 := by
    ext <;> dsimp [ξ, η] <;> ring
  rw [hzero, map_zero]

/-- Smooth Gaussian initial datum $u_0(x, y) = 1 + \exp(-50((x - 1/2)^2 + y^2))$ for rotation. -/
noncomputable def rotate2DGaussianInit (p : ℝ × ℝ) : ℝ :=
  1 + Real.exp (-50 * ((p.1 - 1 / 2) ^ 2 + p.2 ^ 2))

theorem rotate2DGaussianInit_def :
    rotate2DGaussianInit = fun p ↦ 1 + Real.exp (-50 * ((p.1 - 1 / 2) ^ 2 + p.2 ^ 2)) := rfl

@[grind =] theorem rotate2DGaussianInit_apply (p : ℝ × ℝ) :
    rotate2DGaussianInit p = 1 + Real.exp (-50 * ((p.1 - 1 / 2) ^ 2 + p.2 ^ 2)) := rfl

theorem rotate2DGaussian_satisfies_pde (x y t : ℝ) :
    deriv (rotate2DSol rotate2DGaussianInit x y) t +
      deriv (fun s ↦ (-y) * rotate2DSol rotate2DGaussianInit s y t) x +
      deriv (fun r ↦ x * rotate2DSol rotate2DGaussianInit x r t) y = 0 :=
  rotate2DSol_satisfies_pde (contDiff_const.add (Real.contDiff_exp.comp
    (contDiff_const.mul (((contDiff_fst.sub contDiff_const).pow 2).add (contDiff_snd.pow 2)))))
    x y t

/-- Inflow/outflow normal signs on `[0, 1]^2` for $\mathbf{a}(x, y) = (-y, x)$. -/
theorem rotate2D_inflow_outflow_signs {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    ((-0 : ℝ) * 0 + x * (-1) ≤ 0) ∧ ((-y) * 1 + 1 * 0 ≤ 0) ∧
      (0 ≤ (-1 : ℝ) * 0 + x * 1) ∧ (0 ≤ (-y) * (-1) + 0 * 0) :=
  ⟨by linarith [hx.1], by linarith [hy.1], by linarith [hx.1], by linarith [hy.1]⟩

/-- Shifted circular-rotation solution around `(1 / 2, 1 / 2)` for
$\mathbf{a}(x, y) = (\frac{1}{2} - y, x - \frac{1}{2})$. -/
noncomputable def rotate2DShiftedSol (u0 : ℝ × ℝ → ℝ) (x y t : ℝ) : ℝ :=
  rotate2DSol (fun p ↦ u0 (p.1 + 1 / 2, p.2 + 1 / 2)) (x - 1 / 2) (y - 1 / 2) t

theorem rotate2DShiftedSol_def (u0 : ℝ × ℝ → ℝ) : rotate2DShiftedSol u0 = fun x y t ↦
    rotate2DSol (fun p ↦ u0 (p.1 + 1 / 2, p.2 + 1 / 2)) (x - 1 / 2) (y - 1 / 2) t := rfl

@[grind =] theorem rotate2DShiftedSol_apply (u0 : ℝ × ℝ → ℝ) (x y t : ℝ) :
    rotate2DShiftedSol u0 x y t =
      rotate2DSol (fun p ↦ u0 (p.1 + 1 / 2, p.2 + 1 / 2)) (x - 1 / 2) (y - 1 / 2) t := rfl

@[simp] theorem rotate2DShiftedSol_zero (u0 : ℝ × ℝ → ℝ) (x y : ℝ) :
    rotate2DShiftedSol u0 x y 0 = u0 (x, y) := by simp [rotate2DShiftedSol_apply]

theorem rotate2DShiftedSol_two_pi (u0 : ℝ × ℝ → ℝ) (x y : ℝ) :
    rotate2DShiftedSol u0 x y (2 * Real.pi) = u0 (x, y) := by
  simp [rotate2DShiftedSol_apply, rotate2DSol_apply]

theorem rotate2DShiftedSol_satisfies_pde {u0 : ℝ × ℝ → ℝ} (hu0 : ContDiff ℝ 1 u0) (x y t : ℝ) :
    deriv (rotate2DShiftedSol u0 x y) t +
      deriv (fun s ↦ (1 / 2 - y) * rotate2DShiftedSol u0 s y t) x +
      deriv (fun r ↦ (x - 1 / 2) * rotate2DShiftedSol u0 x r t) y = 0 := by
  let v0 : ℝ × ℝ → ℝ := fun p ↦ u0 (p.1 + 1 / 2, p.2 + 1 / 2)
  have hv0 : ContDiff ℝ 1 v0 :=
    hu0.comp ((contDiff_fst.add contDiff_const).prodMk (contDiff_snd.add contDiff_const))
  have hx_eq : (fun s ↦ (1 / 2 - y) * rotate2DShiftedSol u0 s y t) =
      fun s ↦ (-(y - 1 / 2)) * rotate2DSol v0 (s - 1 / 2) (y - 1 / 2) t := by
    ext s; simp [rotate2DShiftedSol_apply, v0]
  have hy_eq : (fun r ↦ (x - 1 / 2) * rotate2DShiftedSol u0 x r t) =
      fun r ↦ (x - 1 / 2) * rotate2DSol v0 (x - 1 / 2) (r - 1 / 2) t := rfl
  rw [show rotate2DShiftedSol u0 x y = rotate2DSol v0 (x - 1 / 2) (y - 1 / 2) from rfl,
    hx_eq, deriv_comp_sub_const (fun u ↦ (-(y - 1 / 2)) * rotate2DSol v0 u (y - 1 / 2) t),
    hy_eq, deriv_comp_sub_const (fun v ↦ (x - 1 / 2) * rotate2DSol v0 (x - 1 / 2) v t)]
  exact rotate2DSol_satisfies_pde hv0 (x - 1 / 2) (y - 1 / 2) t

/-- Smooth cosine hump $u_1(x, y) = \frac{1}{4}(1 + \cos(\pi q(x, y)))$ centered at
`(0.25, 0.5)` with radius `0.15`. -/
noncomputable def rotateHumpInit (x y : ℝ) : ℝ :=
  let q := min (Real.sqrt ((x - 0.25) ^ 2 + (y - 0.5) ^ 2)) 0.15 / 0.15
  (1 / 4 : ℝ) * (1 + Real.cos (Real.pi * q))

theorem rotateHumpInit_def : rotateHumpInit = fun x y ↦
    let q := min (Real.sqrt ((x - 0.25) ^ 2 + (y - 0.5) ^ 2)) 0.15 / 0.15
    (1 / 4 : ℝ) * (1 + Real.cos (Real.pi * q)) := rfl

@[grind =] theorem rotateHumpInit_apply (x y : ℝ) : rotateHumpInit x y =
    let q := min (Real.sqrt ((x - 0.25) ^ 2 + (y - 0.5) ^ 2)) 0.15 / 0.15
    (1 / 4 : ℝ) * (1 + Real.cos (Real.pi * q)) := rfl

theorem rotateHumpInit_mem_Icc (x y : ℝ) : rotateHumpInit x y ∈ Set.Icc (0 : ℝ) 1 := by
  rw [rotateHumpInit_apply]
  exact ⟨by linarith [Real.neg_one_le_cos (Real.pi *
    (min (Real.sqrt ((x - 0.25) ^ 2 + (y - 0.5) ^ 2)) 0.15 / 0.15))],
    by linarith [Real.cos_le_one (Real.pi *
      (min (Real.sqrt ((x - 0.25) ^ 2 + (y - 0.5) ^ 2)) 0.15 / 0.15))]⟩

theorem rotateHumpInit_eq_zero_of_outside {x y : ℝ}
    (h : (0.15 : ℝ) ^ 2 ≤ (x - 0.25) ^ 2 + (y - 0.5) ^ 2) :
    rotateHumpInit x y = 0 := by
  have hsq : (0.15 : ℝ) ≤ Real.sqrt ((x - 0.25) ^ 2 + (y - 0.5) ^ 2) := Real.le_sqrt_of_sq_le h
  rw [rotateHumpInit_apply, min_eq_right hsq]
  norm_num [Real.cos_pi]

/-- Conical peak $u_2(x, y) = 1 - \frac{1}{0.15}\sqrt{(x - 0.5)^2 + (y - 0.25)^2}$ inside
the closed disc of radius `0.15` centered at `(0.5, 0.25)`, and `0` elsewhere. -/
noncomputable def rotateConeInit (x y : ℝ) : ℝ :=
  if (x - 0.5) ^ 2 + (y - 0.25) ^ 2 ≤ (0.15 : ℝ) ^ 2 then
    1 - Real.sqrt ((x - 0.5) ^ 2 + (y - 0.25) ^ 2) / 0.15
  else 0

theorem rotateConeInit_def : rotateConeInit = fun x y ↦
    if (x - 0.5) ^ 2 + (y - 0.25) ^ 2 ≤ (0.15 : ℝ) ^ 2 then
      1 - Real.sqrt ((x - 0.5) ^ 2 + (y - 0.25) ^ 2) / 0.15
    else 0 := rfl

@[grind =] theorem rotateConeInit_apply (x y : ℝ) : rotateConeInit x y =
    if (x - 0.5) ^ 2 + (y - 0.25) ^ 2 ≤ (0.15 : ℝ) ^ 2 then
      1 - Real.sqrt ((x - 0.5) ^ 2 + (y - 0.25) ^ 2) / 0.15
    else 0 := rfl

theorem rotateConeInit_mem_Icc (x y : ℝ) : rotateConeInit x y ∈ Set.Icc (0 : ℝ) 1 := by
  rw [rotateConeInit_apply]; split_ifs with h
  · have hle : Real.sqrt ((x - 0.5) ^ 2 + (y - 0.25) ^ 2) / 0.15 ≤ 1 :=
      (div_le_one (by norm_num)).mpr (Real.sqrt_le_iff.mpr ⟨by norm_num, h⟩)
    have hnn : 0 ≤ Real.sqrt ((x - 0.5) ^ 2 + (y - 0.25) ^ 2) / 0.15 :=
      div_nonneg (Real.sqrt_nonneg _) (by norm_num)
    exact ⟨by linarith, by linarith⟩
  · norm_num

theorem rotateConeInit_eq_zero_of_notMem {x y : ℝ}
    (h : ¬((x - 0.5) ^ 2 + (y - 0.25) ^ 2 ≤ (0.15 : ℝ) ^ 2)) :
    rotateConeInit x y = 0 := by
  rw [rotateConeInit_apply]; split_ifs; rfl

/-- LeVeque slotted disc `C` centered at `(0.5, 0.75)` with radius `0.15` and slot
`|x - 0.5| < 0.025, y < 0.85`. -/
def leVequeSlottedDisc : Set (ℝ × ℝ) :=
  {p | (p.1 - 0.5) ^ 2 + (p.2 - 0.75) ^ 2 ≤ (0.15 : ℝ) ^ 2 ∧
    ¬(|p.1 - 0.5| < (0.025 : ℝ) ∧ p.2 < 0.85)}

theorem mem_leVequeSlottedDisc (p : ℝ × ℝ) : p ∈ leVequeSlottedDisc ↔
    (p.1 - 0.5) ^ 2 + (p.2 - 0.75) ^ 2 ≤ (0.15 : ℝ) ^ 2 ∧
      ¬(|p.1 - 0.5| < (0.025 : ℝ) ∧ p.2 < 0.85) := Iff.rfl

/-- Indicator profile $u_3$ of a slotted disc `C`. -/
noncomputable def rotateSlottedDiscInit (C : Set (ℝ × ℝ)) (x y : ℝ) : ℝ :=
  Set.indicator C (fun _ ↦ 1) (x, y)

theorem rotateSlottedDiscInit_def (C : Set (ℝ × ℝ)) :
    rotateSlottedDiscInit C = fun x y ↦ Set.indicator C (fun _ ↦ 1) (x, y) := rfl

@[grind =] theorem rotateSlottedDiscInit_apply (C : Set (ℝ × ℝ)) (x y : ℝ) :
    rotateSlottedDiscInit C x y = Set.indicator C (fun _ ↦ 1) (x, y) := rfl

theorem rotateSlottedDiscInit_mem_Icc (C : Set (ℝ × ℝ)) (x y : ℝ) :
    rotateSlottedDiscInit C x y ∈ Set.Icc (0 : ℝ) 1 := by
  rw [rotateSlottedDiscInit_apply]; by_cases h : (x, y) ∈ C
  · rw [Set.indicator_of_mem h]; norm_num
  · rw [Set.indicator_of_notMem h]; norm_num

/-- Composite rotation initial datum $u_0 = u_1 + u_2 + u_3$ combining the hump, cone, and
slotted disc (`\label{eq:2dvaradv}`). -/
noncomputable def compositeRotateInit (C : Set (ℝ × ℝ)) (p : ℝ × ℝ) : ℝ :=
  rotateHumpInit p.1 p.2 + rotateConeInit p.1 p.2 + rotateSlottedDiscInit C p.1 p.2

theorem compositeRotateInit_def (C : Set (ℝ × ℝ)) : compositeRotateInit C = fun p ↦
    rotateHumpInit p.1 p.2 + rotateConeInit p.1 p.2 + rotateSlottedDiscInit C p.1 p.2 := rfl

@[grind =] theorem compositeRotateInit_apply (C : Set (ℝ × ℝ)) (p : ℝ × ℝ) :
    compositeRotateInit C p =
      rotateHumpInit p.1 p.2 + rotateConeInit p.1 p.2 + rotateSlottedDiscInit C p.1 p.2 := rfl

/-- Mutual pairwise disjointness of the three closed discs of radius `0.15` supporting the
smooth hump, cone, and slotted disc. -/
theorem compositeRotate_discs_disjoint :
    let D1 : Set (ℝ × ℝ) := {p | (p.1 - 0.25) ^ 2 + (p.2 - 0.5) ^ 2 ≤ (0.15 : ℝ) ^ 2}
    let D2 : Set (ℝ × ℝ) := {p | (p.1 - 0.5) ^ 2 + (p.2 - 0.25) ^ 2 ≤ (0.15 : ℝ) ^ 2}
    let D3 : Set (ℝ × ℝ) := {p | (p.1 - 0.5) ^ 2 + (p.2 - 0.75) ^ 2 ≤ (0.15 : ℝ) ^ 2}
    Disjoint D1 D2 ∧ Disjoint D1 D3 ∧ Disjoint D2 D3 := by
  refine ⟨Set.disjoint_left.mpr fun p h1 h2 ↦ ?_,
    Set.disjoint_left.mpr fun p h1 h3 ↦ ?_,
    Set.disjoint_left.mpr fun p h2 h3 ↦ ?_⟩
  · dsimp at h1 h2; nlinarith [sq_nonneg (p.1 - 0.375), sq_nonneg (p.2 - 0.375)]
  · dsimp at h1 h3; nlinarith [sq_nonneg (p.1 - 0.375), sq_nonneg (p.2 - 0.625)]
  · dsimp at h2 h3; nlinarith [sq_nonneg (p.2 - 0.5)]

/-- Range preservation `compositeRotateInit C p ∈ [0, 1]` whenever `C` is contained in the
closed disc of radius `0.15` centered at `(0.5, 0.75)`. -/
theorem compositeRotateInit_mem_Icc {C : Set (ℝ × ℝ)}
    (hC : C ⊆ {p : ℝ × ℝ | (p.1 - 0.5) ^ 2 + (p.2 - 0.75) ^ 2 ≤ (0.15 : ℝ) ^ 2})
    (p : ℝ × ℝ) : compositeRotateInit C p ∈ Set.Icc (0 : ℝ) 1 := by
  rcases compositeRotate_discs_disjoint with ⟨hd12, hd13, hd23⟩
  rw [compositeRotateInit_apply]
  by_cases h1 : (p.1 - 0.25) ^ 2 + (p.2 - 0.5) ^ 2 ≤ (0.15 : ℝ) ^ 2
  · have h2 : ¬((p.1 - 0.5) ^ 2 + (p.2 - 0.25) ^ 2 ≤ (0.15 : ℝ) ^ 2) :=
      Set.disjoint_left.mp hd12 h1
    have h3 : p ∉ C := fun hp ↦ Set.disjoint_left.mp hd13 h1 (hC hp)
    rw [rotateConeInit_eq_zero_of_notMem h2, rotateSlottedDiscInit_apply,
      Set.indicator_of_notMem h3, add_zero, add_zero]
    exact rotateHumpInit_mem_Icc p.1 p.2
  · rw [rotateHumpInit_eq_zero_of_outside (le_of_not_ge h1), zero_add]
    by_cases h2 : (p.1 - 0.5) ^ 2 + (p.2 - 0.25) ^ 2 ≤ (0.15 : ℝ) ^ 2
    · have h3 : p ∉ C := fun hp ↦ Set.disjoint_left.mp hd23 h2 (hC hp)
      rw [rotateSlottedDiscInit_apply, Set.indicator_of_notMem h3, add_zero]
      exact rotateConeInit_mem_Icc p.1 p.2
    · rw [rotateConeInit_eq_zero_of_notMem h2, zero_add]
      exact rotateSlottedDiscInit_mem_Icc C p.1 p.2

/-- Range preservation `compositeRotateInit leVequeSlottedDisc p ∈ [0, 1]` everywhere. -/
theorem compositeRotateInit_leVeque_mem_Icc (p : ℝ × ℝ) :
    compositeRotateInit leVequeSlottedDisc p ∈ Set.Icc (0 : ℝ) 1 :=
  compositeRotateInit_mem_Icc (fun q hq ↦ ((mem_leVequeSlottedDisc q).mp hq).1) p

/-- Diagonal traveling-wave reduction for 2D Burgers (`\label{eq:2dburger}`): if `w(z, τ)` solves
1D Burgers at `(x + y, 2 * t)`, then `u(x, y, t) = w(x + y, 2 * t)` solves
$\partial_t u + \partial_x (u^2/2) + \partial_y (u^2/2) = 0$. -/
theorem burgers2D_of_1D_pde {w : ℝ → ℝ → ℝ} {x y t wt fz : ℝ}
    (ht : HasDerivAt (w (x + y)) wt (2 * t))
    (hz : HasDerivAt (fun z ↦ burgersFlux (w z (2 * t))) fz (x + y)) (hpde : wt + fz = 0) :
    deriv (fun τ ↦ w (x + y) (2 * τ)) t +
      deriv (fun s ↦ burgersFlux (w (s + y) (2 * t))) x +
      deriv (fun r ↦ burgersFlux (w (x + r) (2 * t))) y = 0 := by
  have ht_lin : HasDerivAt (fun τ : ℝ ↦ 2 * τ) 2 t := by
    simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
  have hx_lin : HasDerivAt (fun s : ℝ ↦ s + y) 1 x := by
    simpa using (hasDerivAt_id x).add_const y
  have hy_lin : HasDerivAt (fun r : ℝ ↦ x + r) 1 y := by
    simpa using (hasDerivAt_id y).const_add x
  have ht2 := ht.comp t ht_lin
  have hx := hz.comp x hx_lin
  have hy := hz.comp y hy_lin
  change deriv (w (x + y) ∘ fun τ : ℝ ↦ 2 * τ) t +
    deriv ((fun z ↦ burgersFlux (w z (2 * t))) ∘ fun s : ℝ ↦ s + y) x +
    deriv ((fun z ↦ burgersFlux (w z (2 * t))) ∘ fun r : ℝ ↦ x + r) y = 0
  rw [ht2.deriv, hx.deriv, hy.deriv]
  linarith

/-- 1D diagonal initial profile $w_0(z) = \frac{1}{4} + \frac{1}{2} \sin(2\pi z)$. -/
noncomputable def burgers2DInit1D (z : ℝ) : ℝ :=
  1 / 4 + (1 / 2 : ℝ) * Real.sin (2 * Real.pi * z)

theorem burgers2DInit1D_def :
    burgers2DInit1D = fun z ↦ 1 / 4 + (1 / 2 : ℝ) * Real.sin (2 * Real.pi * z) := rfl

@[grind =] theorem burgers2DInit1D_apply (z : ℝ) :
    burgers2DInit1D z = 1 / 4 + (1 / 2 : ℝ) * Real.sin (2 * Real.pi * z) := rfl

private lemma contDiff_burgers2DInit1D : ContDiff ℝ 1 burgers2DInit1D :=
  contDiff_const.add (contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)))

private lemma abs_burgers2DInit1D_le (ξ : ℝ) : |burgers2DInit1D ξ| ≤ 3 / 4 := by
  rw [burgers2DInit1D_apply]
  rcases abs_le.mp (Real.abs_sin_le_one (2 * Real.pi * ξ)) with ⟨hl, hr⟩
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma deriv_burgers2DInit1D (ξ : ℝ) :
    deriv burgers2DInit1D ξ = Real.pi * Real.cos (2 * Real.pi * ξ) := by
  have h1 : HasDerivAt (fun z ↦ 2 * Real.pi * z) (2 * Real.pi) ξ := by
    simpa using (hasDerivAt_id' ξ).const_mul (2 * Real.pi)
  exact ((h1.sin.const_mul (1 / 2 : ℝ)).const_add (1 / 4 : ℝ) |>.congr_deriv (by ring) :
    HasDerivAt burgers2DInit1D (Real.pi * Real.cos (2 * Real.pi * ξ)) ξ).deriv

private lemma abs_deriv_burgers2DInit1D_le (ξ : ℝ) : |deriv burgers2DInit1D ξ| ≤ Real.pi := by
  rw [deriv_burgers2DInit1D, abs_mul, abs_of_pos Real.pi_pos]
  nlinarith [Real.abs_cos_le_one (2 * Real.pi * ξ), Real.pi_pos]

/-- Characteristic map for 2D diagonal Burgers: $\Phi_t(\xi) = \xi + 2 t w_0(\xi)$. -/
noncomputable def burgers2DChar (t ξ : ℝ) : ℝ := ξ + 2 * t * burgers2DInit1D ξ

theorem burgers2DChar_def (t : ℝ) :
    burgers2DChar t = fun ξ ↦ ξ + 2 * t * burgers2DInit1D ξ := rfl

@[grind =] theorem burgers2DChar_apply (t ξ : ℝ) :
    burgers2DChar t ξ = ξ + 2 * t * burgers2DInit1D ξ := rfl

/-- Characteristic inverse map for 2D diagonal Burgers. -/
noncomputable def burgers2DCharInv (t z : ℝ) : ℝ := Function.invFun (burgers2DChar t) z

theorem burgers2DCharInv_def (t : ℝ) :
    burgers2DCharInv t = Function.invFun (burgers2DChar t) := rfl

@[grind =] theorem burgers2DCharInv_apply (t z : ℝ) :
    burgers2DCharInv t z = Function.invFun (burgers2DChar t) z := rfl

/-- Smooth characteristic solution of 2D Burgers (`\label{eq:2dburger}`) prior to shock time
$t_c = 1 / (2\pi)$. -/
noncomputable def burgers2DSol (x y t : ℝ) : ℝ := burgers2DInit1D (burgers2DCharInv t (x + y))

theorem burgers2DSol_def :
    burgers2DSol = fun x y t ↦ burgers2DInit1D (burgers2DCharInv t (x + y)) := rfl

@[grind =] theorem burgers2DSol_apply (x y t : ℝ) :
    burgers2DSol x y t = burgers2DInit1D (burgers2DCharInv t (x + y)) := rfl

/-- For `0 ≤ t < 1 / (2 * π)`, `burgers2DChar t` is `StrictMono`, `Bijective`, and
`burgers2DSol` solves the 2D Burgers PDE (`\label{eq:2dburger}`) everywhere on `ℝ^2`. -/
theorem burgers2DSol_satisfies_pde {t : ℝ} (ht0 : 0 ≤ t) (htc : t < 1 / (2 * Real.pi))
    (x y : ℝ) :
    StrictMono (burgers2DChar t) ∧ Function.Bijective (burgers2DChar t) ∧
      deriv (burgers2DSol x y) t +
        deriv (fun s ↦ burgersFlux (burgers2DSol s y t)) x +
        deriv (fun r ↦ burgersFlux (burgers2DSol x r t)) y = 0 := by
  have h2t : |2 * t| * Real.pi < 1 := by
    rw [abs_of_nonneg (by linarith)]; rw [lt_div_iff₀ (by positivity)] at htc; linarith
  have hcm : burgers2DChar t = burgersCharMap burgers2DInit1D (2 * t) := by
    ext ξ; rw [burgers2DChar_apply, burgersCharMap_apply]
  refine ⟨hcm ▸ strictMono_burgersCharMap contDiff_burgers2DInit1D abs_deriv_burgers2DInit1D_le h2t,
    hcm ▸ bijective_burgersCharMap contDiff_burgers2DInit1D abs_burgers2DInit1D_le
      abs_deriv_burgers2DInit1D_le h2t, ?_⟩
  let w : ℝ → ℝ → ℝ := fun z τ ↦ burgers2DInit1D (burgersCharMapInv burgers2DInit1D τ z)
  have ht_w : HasDerivAt (w (x + y)) _ (2 * t) :=
    hasDerivAt_burgersCharSol_time contDiff_burgers2DInit1D abs_burgers2DInit1D_le
      abs_deriv_burgers2DInit1D_le Real.pi_pos.le h2t (x + y)
  have hz_w : HasDerivAt (fun z ↦ burgersFlux (w z (2 * t))) _ (x + y) :=
    hasDerivAt_burgersCharSol_flux contDiff_burgers2DInit1D abs_burgers2DInit1D_le
      abs_deriv_burgers2DInit1D_le h2t (x + y)
  have hfn : ∀ x' y' t', burgers2DSol x' y' t' = w (x' + y') (2 * t') := fun x' y' t' ↦ by
    dsimp only [w]
    rw [burgers2DSol_apply, burgers2DCharInv_apply, burgersCharMapInv_apply]
    congr 2
  simp_rw [hfn]; exact burgers2D_of_1D_pde ht_w hz_w (by ring)

/-- Smooth (`t = 0.1 < 1 / (2 * π)`) vs shocked (`t = 0.2 > 1 / (2 * π)`) 2D Burgers times. -/
theorem burgers2D_smooth_and_shock_times (x y : ℝ) :
    (0.1 : ℝ) < 1 / (2 * Real.pi) ∧
      (deriv (burgers2DSol x y) 0.1 +
        deriv (fun s ↦ burgersFlux (burgers2DSol s y 0.1)) x +
        deriv (fun r ↦ burgersFlux (burgers2DSol x r 0.1)) y = 0) ∧
      deriv (burgers2DChar (1 / (2 * Real.pi))) (1 / 2) = 0 ∧
      1 / (2 * Real.pi) < (0.2 : ℝ) ∧ deriv (burgers2DChar 0.2) (1 / 2) < 0 := by
  have h01 : (0.1 : ℝ) < 1 / (2 * Real.pi) := by
    rw [lt_div_iff₀ (by positivity)]; linarith [Real.pi_lt_four]
  have h02 : 1 / (2 * Real.pi) < (0.2 : ℝ) := by
    rw [div_lt_iff₀ (by positivity)]; linarith [Real.pi_gt_three]
  have hder : ∀ t : ℝ, HasDerivAt (burgers2DChar t)
      (1 + 2 * t * (Real.pi * Real.cos (2 * Real.pi * (1 / 2)))) (1 / 2) := fun t ↦ by
    have h := hasDerivAt_burgersCharMap contDiff_burgers2DInit1D (2 * t) (1 / 2)
    rw [deriv_burgers2DInit1D] at h
    simpa [burgers2DChar_def, burgersCharMap_def] using h
  have hcos : Real.cos (2 * Real.pi * (1 / 2 : ℝ)) = -1 := by
    rw [show 2 * Real.pi * (1 / 2 : ℝ) = Real.pi by ring, Real.cos_pi]
  refine ⟨h01, (burgers2DSol_satisfies_pde (by norm_num) h01 x y).2.2, ?_, h02, ?_⟩
  · rw [(hder (1 / (2 * Real.pi))).deriv, hcos]; field_simp [Real.pi_pos.ne']; ring
  · rw [(hder 0.2).deriv, hcos]; linarith [Real.pi_gt_three]

end Benchmarks2D

/-! ### 2. 2D Euler Equations (`\label{eq:2deuler}`, `\label{eq:2dstate}`) and Isentropic Vortex -/

section Euler2DVortex

private lemma fin4_vec_ext {a b : Fin 4 → ℝ} (h0 : a 0 = b 0) (h1 : a 1 = b 1)
    (h2 : a 2 = b 2) (h3 : a 3 = b 3) : a = b := by ext i; fin_cases i <;> assumption

/-- Conserved 2D Euler state $U = (\rho, \rho u, \rho v, E)^\top$ (`\label{eq:2dstate}`). -/
noncomputable def euler2DConserved (γ ρ u v p : ℝ) : Fin 4 → ℝ :=
  ![ρ, ρ * u, ρ * v, p / (γ - 1) + (1 / 2 : ℝ) * ρ * (u ^ 2 + v ^ 2)]
theorem euler2DConserved_def (γ ρ u v p : ℝ) : euler2DConserved γ ρ u v p =
    ![ρ, ρ * u, ρ * v, p / (γ - 1) + (1 / 2 : ℝ) * ρ * (u ^ 2 + v ^ 2)] := rfl
@[grind =] theorem euler2DConserved_apply (γ ρ u v p : ℝ) (i : Fin 4) :
    euler2DConserved γ ρ u v p i =
      ![ρ, ρ * u, ρ * v, p / (γ - 1) + (1 / 2 : ℝ) * ρ * (u ^ 2 + v ^ 2)] i := rfl
@[simp] theorem euler2DConserved_zero (γ ρ u v p : ℝ) : euler2DConserved γ ρ u v p 0 = ρ := rfl
@[simp] theorem euler2DConserved_one (γ ρ u v p : ℝ) : euler2DConserved γ ρ u v p 1 = ρ * u := rfl
@[simp] theorem euler2DConserved_two (γ ρ u v p : ℝ) : euler2DConserved γ ρ u v p 2 = ρ * v := rfl
@[simp] theorem euler2DConserved_three (γ ρ u v p : ℝ) :
    euler2DConserved γ ρ u v p 3 = p / (γ - 1) + (1 / 2 : ℝ) * ρ * (u ^ 2 + v ^ 2) := rfl

/-- Pressure recovered from a conserved 2D Euler state `U`. -/
noncomputable def euler2DPressure (γ : ℝ) (U : Fin 4 → ℝ) : ℝ :=
  (γ - 1) * (U 3 - (1 / 2 : ℝ) * (U 1 ^ 2 + U 2 ^ 2) / U 0)
theorem euler2DPressure_def (γ : ℝ) (U : Fin 4 → ℝ) :
    euler2DPressure γ U = (γ - 1) * (U 3 - (1 / 2 : ℝ) * (U 1 ^ 2 + U 2 ^ 2) / U 0) := rfl

@[simp] theorem euler2DPressure_euler2DConserved {γ : ℝ} (hγ : γ ≠ 1) (ρ u v p : ℝ) :
    euler2DPressure γ (euler2DConserved γ ρ u v p) = p := by
  have hγ1 : γ - 1 ≠ 0 := sub_ne_zero.mpr hγ
  rw [euler2DPressure_def, euler2DConserved_zero, euler2DConserved_one, euler2DConserved_two,
    euler2DConserved_three]
  by_cases hρ : ρ = 0
  · subst hρ; simp [mul_div_cancel₀ p hγ1]
  · field_simp [hρ, hγ1]; ring

theorem euler2DConserved_euler2DPressure {γ : ℝ} (hγ : γ ≠ 1) {U : Fin 4 → ℝ} (hρ : U 0 ≠ 0) :
    euler2DConserved γ (U 0) (U 1 / U 0) (U 2 / U 0) (euler2DPressure γ U) = U := by
  have hγ1 : γ - 1 ≠ 0 := sub_ne_zero.mpr hγ
  refine fin4_vec_ext rfl (mul_div_cancel₀ _ hρ) (mul_div_cancel₀ _ hρ) ?_
  rw [euler2DConserved_three, euler2DPressure_def]; field_simp [hρ, hγ1]; ring

/-- Conserved 2D Euler $x$-flux (`\label{eq:2deuler}`). -/
noncomputable def euler2DFluxX (γ : ℝ) (U : Fin 4 → ℝ) : Fin 4 → ℝ :=
  let p := euler2DPressure γ U
  ![U 1, p + U 1 ^ 2 / U 0, U 1 * U 2 / U 0, (U 3 + p) * (U 1 / U 0)]
theorem euler2DFluxX_def (γ : ℝ) (U : Fin 4 → ℝ) : euler2DFluxX γ U =
    let p := euler2DPressure γ U
    ![U 1, p + U 1 ^ 2 / U 0, U 1 * U 2 / U 0, (U 3 + p) * (U 1 / U 0)] := rfl
@[grind =] theorem euler2DFluxX_apply (γ : ℝ) (U : Fin 4 → ℝ) (i : Fin 4) : euler2DFluxX γ U i =
    (let p := euler2DPressure γ U
     ![U 1, p + U 1 ^ 2 / U 0, U 1 * U 2 / U 0, (U 3 + p) * (U 1 / U 0)] i) := rfl
@[simp] theorem euler2DFluxX_zero (γ : ℝ) (U : Fin 4 → ℝ) : euler2DFluxX γ U 0 = U 1 := rfl
@[simp] theorem euler2DFluxX_one (γ : ℝ) (U : Fin 4 → ℝ) :
    euler2DFluxX γ U 1 = euler2DPressure γ U + U 1 ^ 2 / U 0 := rfl
@[simp] theorem euler2DFluxX_two (γ : ℝ) (U : Fin 4 → ℝ) :
    euler2DFluxX γ U 2 = U 1 * U 2 / U 0 := rfl
@[simp] theorem euler2DFluxX_three (γ : ℝ) (U : Fin 4 → ℝ) :
    euler2DFluxX γ U 3 = (U 3 + euler2DPressure γ U) * (U 1 / U 0) := rfl

/-- Conserved 2D Euler $y$-flux (`\label{eq:2deuler}`). -/
noncomputable def euler2DFluxY (γ : ℝ) (U : Fin 4 → ℝ) : Fin 4 → ℝ :=
  let p := euler2DPressure γ U
  ![U 2, U 1 * U 2 / U 0, p + U 2 ^ 2 / U 0, (U 3 + p) * (U 2 / U 0)]
theorem euler2DFluxY_def (γ : ℝ) (U : Fin 4 → ℝ) : euler2DFluxY γ U =
    let p := euler2DPressure γ U
    ![U 2, U 1 * U 2 / U 0, p + U 2 ^ 2 / U 0, (U 3 + p) * (U 2 / U 0)] := rfl
@[grind =] theorem euler2DFluxY_apply (γ : ℝ) (U : Fin 4 → ℝ) (i : Fin 4) : euler2DFluxY γ U i =
    (let p := euler2DPressure γ U
     ![U 2, U 1 * U 2 / U 0, p + U 2 ^ 2 / U 0, (U 3 + p) * (U 2 / U 0)] i) := rfl
@[simp] theorem euler2DFluxY_zero (γ : ℝ) (U : Fin 4 → ℝ) : euler2DFluxY γ U 0 = U 2 := rfl
@[simp] theorem euler2DFluxY_one (γ : ℝ) (U : Fin 4 → ℝ) :
    euler2DFluxY γ U 1 = U 1 * U 2 / U 0 := rfl
@[simp] theorem euler2DFluxY_two (γ : ℝ) (U : Fin 4 → ℝ) :
    euler2DFluxY γ U 2 = euler2DPressure γ U + U 2 ^ 2 / U 0 := rfl
@[simp] theorem euler2DFluxY_three (γ : ℝ) (U : Fin 4 → ℝ) :
    euler2DFluxY γ U 3 = (U 3 + euler2DPressure γ U) * (U 2 / U 0) := rfl

/-- Primitive 2D Euler $x$-flux. -/
noncomputable def euler2DFluxXPrim (γ ρ u v p : ℝ) : Fin 4 → ℝ :=
  let E := p / (γ - 1) + (1 / 2 : ℝ) * ρ * (u ^ 2 + v ^ 2)
  ![ρ * u, p + ρ * u ^ 2, ρ * u * v, (E + p) * u]
theorem euler2DFluxXPrim_def (γ ρ u v p : ℝ) : euler2DFluxXPrim γ ρ u v p =
    let E := p / (γ - 1) + (1 / 2 : ℝ) * ρ * (u ^ 2 + v ^ 2)
    ![ρ * u, p + ρ * u ^ 2, ρ * u * v, (E + p) * u] := rfl
@[grind =] theorem euler2DFluxXPrim_apply (γ ρ u v p : ℝ) (i : Fin 4) :
    euler2DFluxXPrim γ ρ u v p i =
      (let E := p / (γ - 1) + (1 / 2 : ℝ) * ρ * (u ^ 2 + v ^ 2)
       ![ρ * u, p + ρ * u ^ 2, ρ * u * v, (E + p) * u] i) := rfl
@[simp] theorem euler2DFluxXPrim_zero (γ ρ u v p : ℝ) :
    euler2DFluxXPrim γ ρ u v p 0 = ρ * u := rfl
@[simp] theorem euler2DFluxXPrim_one (γ ρ u v p : ℝ) :
    euler2DFluxXPrim γ ρ u v p 1 = p + ρ * u ^ 2 := rfl
@[simp] theorem euler2DFluxXPrim_two (γ ρ u v p : ℝ) :
    euler2DFluxXPrim γ ρ u v p 2 = ρ * u * v := rfl
@[simp] theorem euler2DFluxXPrim_three (γ ρ u v p : ℝ) : euler2DFluxXPrim γ ρ u v p 3 =
    (p / (γ - 1) + (1 / 2 : ℝ) * ρ * (u ^ 2 + v ^ 2) + p) * u := rfl

/-- Primitive 2D Euler $y$-flux. -/
noncomputable def euler2DFluxYPrim (γ ρ u v p : ℝ) : Fin 4 → ℝ :=
  let E := p / (γ - 1) + (1 / 2 : ℝ) * ρ * (u ^ 2 + v ^ 2)
  ![ρ * v, ρ * u * v, p + ρ * v ^ 2, (E + p) * v]
theorem euler2DFluxYPrim_def (γ ρ u v p : ℝ) : euler2DFluxYPrim γ ρ u v p =
    let E := p / (γ - 1) + (1 / 2 : ℝ) * ρ * (u ^ 2 + v ^ 2)
    ![ρ * v, ρ * u * v, p + ρ * v ^ 2, (E + p) * v] := rfl
@[grind =] theorem euler2DFluxYPrim_apply (γ ρ u v p : ℝ) (i : Fin 4) :
    euler2DFluxYPrim γ ρ u v p i =
      (let E := p / (γ - 1) + (1 / 2 : ℝ) * ρ * (u ^ 2 + v ^ 2)
       ![ρ * v, ρ * u * v, p + ρ * v ^ 2, (E + p) * v] i) := rfl
@[simp] theorem euler2DFluxYPrim_zero (γ ρ u v p : ℝ) :
    euler2DFluxYPrim γ ρ u v p 0 = ρ * v := rfl
@[simp] theorem euler2DFluxYPrim_one (γ ρ u v p : ℝ) :
    euler2DFluxYPrim γ ρ u v p 1 = ρ * u * v := rfl
@[simp] theorem euler2DFluxYPrim_two (γ ρ u v p : ℝ) :
    euler2DFluxYPrim γ ρ u v p 2 = p + ρ * v ^ 2 := rfl
@[simp] theorem euler2DFluxYPrim_three (γ ρ u v p : ℝ) : euler2DFluxYPrim γ ρ u v p 3 =
    (p / (γ - 1) + (1 / 2 : ℝ) * ρ * (u ^ 2 + v ^ 2) + p) * v := rfl

theorem euler2DFluxX_conserved_eq_prim {γ ρ : ℝ} (hρ : ρ ≠ 0) (hγ : γ ≠ 1) (u v p : ℝ) :
    euler2DFluxX γ (euler2DConserved γ ρ u v p) = euler2DFluxXPrim γ ρ u v p := by
  refine fin4_vec_ext rfl ?_ ?_ ?_
  · rw [euler2DFluxX_one, euler2DPressure_euler2DConserved hγ, euler2DConserved_zero,
      euler2DConserved_one, euler2DFluxXPrim_one]; field_simp [hρ]
  · rw [euler2DFluxX_two, euler2DConserved_zero, euler2DConserved_one, euler2DConserved_two,
      euler2DFluxXPrim_two]; field_simp [hρ]
  · rw [euler2DFluxX_three, euler2DPressure_euler2DConserved hγ, euler2DConserved_zero,
      euler2DConserved_one, euler2DConserved_three, euler2DFluxXPrim_three,
      mul_div_cancel_left₀ u hρ]

theorem euler2DFluxY_conserved_eq_prim {γ ρ : ℝ} (hρ : ρ ≠ 0) (hγ : γ ≠ 1) (u v p : ℝ) :
    euler2DFluxY γ (euler2DConserved γ ρ u v p) = euler2DFluxYPrim γ ρ u v p := by
  refine fin4_vec_ext rfl ?_ ?_ ?_
  · rw [euler2DFluxY_one, euler2DConserved_zero, euler2DConserved_one, euler2DConserved_two,
      euler2DFluxYPrim_one]; field_simp [hρ]
  · rw [euler2DFluxY_two, euler2DPressure_euler2DConserved hγ, euler2DConserved_zero,
      euler2DConserved_two, euler2DFluxYPrim_two]; field_simp [hρ]
  · rw [euler2DFluxY_three, euler2DPressure_euler2DConserved hγ, euler2DConserved_zero,
      euler2DConserved_two, euler2DConserved_three, euler2DFluxYPrim_three,
      mul_div_cancel_left₀ v hρ]

/-- Exact isentropic vortex density $\rho(x, y, t)$. -/
noncomputable def vortexDensity (γ β xc yc M α x y t : ℝ) : ℝ :=
  let dx := x - (xc + M * Real.cos α * t); let dy := y - (yc + M * Real.sin α * t)
  (1 - β ^ 2 * (γ - 1) / (8 * γ * Real.pi ^ 2) * Real.exp (1 - (dx ^ 2 + dy ^ 2))) ^
    (1 / (γ - 1))
theorem vortexDensity_def (γ β xc yc M α : ℝ) : vortexDensity γ β xc yc M α = fun x y t ↦
    let dx := x - (xc + M * Real.cos α * t); let dy := y - (yc + M * Real.sin α * t)
    (1 - β ^ 2 * (γ - 1) / (8 * γ * Real.pi ^ 2) * Real.exp (1 - (dx ^ 2 + dy ^ 2))) ^
      (1 / (γ - 1)) := rfl
@[grind =] theorem vortexDensity_apply (γ β xc yc M α x y t : ℝ) :
    vortexDensity γ β xc yc M α x y t =
      let dx := x - (xc + M * Real.cos α * t); let dy := y - (yc + M * Real.sin α * t)
      (1 - β ^ 2 * (γ - 1) / (8 * γ * Real.pi ^ 2) * Real.exp (1 - (dx ^ 2 + dy ^ 2))) ^
        (1 / (γ - 1)) := rfl

/-- Exact isentropic vortex $x$-velocity $u(x, y, t)$. -/
noncomputable def vortexVelX (β xc yc M α x y t : ℝ) : ℝ :=
  let dx := x - (xc + M * Real.cos α * t); let dy := y - (yc + M * Real.sin α * t)
  M * Real.cos α - β * dy / (2 * Real.pi) * Real.exp ((1 - (dx ^ 2 + dy ^ 2)) / 2)
theorem vortexVelX_def (β xc yc M α : ℝ) : vortexVelX β xc yc M α = fun x y t ↦
    let dx := x - (xc + M * Real.cos α * t); let dy := y - (yc + M * Real.sin α * t)
    M * Real.cos α - β * dy / (2 * Real.pi) * Real.exp ((1 - (dx ^ 2 + dy ^ 2)) / 2) := rfl
@[grind =] theorem vortexVelX_apply (β xc yc M α x y t : ℝ) : vortexVelX β xc yc M α x y t =
    let dx := x - (xc + M * Real.cos α * t); let dy := y - (yc + M * Real.sin α * t)
    M * Real.cos α - β * dy / (2 * Real.pi) * Real.exp ((1 - (dx ^ 2 + dy ^ 2)) / 2) := rfl

/-- Exact isentropic vortex $y$-velocity $v(x, y, t)$. -/
noncomputable def vortexVelY (β xc yc M α x y t : ℝ) : ℝ :=
  let dx := x - (xc + M * Real.cos α * t); let dy := y - (yc + M * Real.sin α * t)
  M * Real.sin α + β * dx / (2 * Real.pi) * Real.exp ((1 - (dx ^ 2 + dy ^ 2)) / 2)
theorem vortexVelY_def (β xc yc M α : ℝ) : vortexVelY β xc yc M α = fun x y t ↦
    let dx := x - (xc + M * Real.cos α * t); let dy := y - (yc + M * Real.sin α * t)
    M * Real.sin α + β * dx / (2 * Real.pi) * Real.exp ((1 - (dx ^ 2 + dy ^ 2)) / 2) := rfl
@[grind =] theorem vortexVelY_apply (β xc yc M α x y t : ℝ) : vortexVelY β xc yc M α x y t =
    let dx := x - (xc + M * Real.cos α * t); let dy := y - (yc + M * Real.sin α * t)
    M * Real.sin α + β * dx / (2 * Real.pi) * Real.exp ((1 - (dx ^ 2 + dy ^ 2)) / 2) := rfl

/-- Exact isentropic vortex pressure $p = \rho^\gamma$. -/
noncomputable def vortexPressure (γ β xc yc M α x y t : ℝ) : ℝ :=
  (vortexDensity γ β xc yc M α x y t) ^ γ
theorem vortexPressure_def (γ β xc yc M α : ℝ) :
    vortexPressure γ β xc yc M α = fun x y t ↦ (vortexDensity γ β xc yc M α x y t) ^ γ := rfl
@[grind =] theorem vortexPressure_apply (γ β xc yc M α x y t : ℝ) :
    vortexPressure γ β xc yc M α x y t = (vortexDensity γ β xc yc M α x y t) ^ γ := rfl

/-- Conserved 2D Euler state of the exact isentropic vortex. -/
noncomputable def vortexConserved (γ β xc yc M α x y t : ℝ) : Fin 4 → ℝ :=
  euler2DConserved γ (vortexDensity γ β xc yc M α x y t)
    (vortexVelX β xc yc M α x y t) (vortexVelY β xc yc M α x y t)
    (vortexPressure γ β xc yc M α x y t)
theorem vortexConserved_def (γ β xc yc M α : ℝ) : vortexConserved γ β xc yc M α = fun x y t ↦
    euler2DConserved γ (vortexDensity γ β xc yc M α x y t)
      (vortexVelX β xc yc M α x y t) (vortexVelY β xc yc M α x y t)
      (vortexPressure γ β xc yc M α x y t) := rfl
@[grind =] theorem vortexConserved_apply (γ β xc yc M α x y t : ℝ) (i : Fin 4) :
    vortexConserved γ β xc yc M α x y t i =
      euler2DConserved γ (vortexDensity γ β xc yc M α x y t)
        (vortexVelX β xc yc M α x y t) (vortexVelY β xc yc M α x y t)
        (vortexPressure γ β xc yc M α x y t) i := rfl

private lemma vortex_base_pos {γ β : ℝ} (hγ : 1 < γ)
    (hpos : 0 < 1 - β ^ 2 * (γ - 1) / (8 * γ * Real.pi ^ 2) * Real.exp 1) (dx dy : ℝ) :
    0 < 1 - β ^ 2 * (γ - 1) / (8 * γ * Real.pi ^ 2) * Real.exp (1 - (dx ^ 2 + dy ^ 2)) := by
  have hc : 0 ≤ β ^ 2 * (γ - 1) / (8 * γ * Real.pi ^ 2) := by positivity
  have hexp : Real.exp (1 - (dx ^ 2 + dy ^ 2)) ≤ Real.exp 1 :=
    Real.exp_le_exp.mpr (by nlinarith [sq_nonneg dx, sq_nonneg dy])
  nlinarith

/-- Strict positivity of density and pressure and unit entropy $p / \rho^\gamma = 1$. -/
theorem vortex_positivity {γ β : ℝ} (hγ : 1 < γ)
    (hpos : 0 < 1 - β ^ 2 * (γ - 1) / (8 * γ * Real.pi ^ 2) * Real.exp 1)
    (xc yc M α x y t : ℝ) :
    0 < vortexDensity γ β xc yc M α x y t ∧ 0 < vortexPressure γ β xc yc M α x y t ∧
      vortexPressure γ β xc yc M α x y t / (vortexDensity γ β xc yc M α x y t) ^ γ = 1 := by
  have hS := vortex_base_pos hγ hpos
    (x - (xc + M * Real.cos α * t)) (y - (yc + M * Real.sin α * t))
  have hρ : 0 < vortexDensity γ β xc yc M α x y t := by
    rw [vortexDensity_apply]; exact Real.rpow_pos_of_pos hS _
  have hp : 0 < vortexPressure γ β xc yc M α x y t := by
    rw [vortexPressure_apply]; exact Real.rpow_pos_of_pos hρ _
  exact ⟨hρ, hp, by rw [vortexPressure_apply, div_self (Real.rpow_pos_of_pos hρ _).ne']⟩

/-- Explicit positivity check for paper vortex parameters `β = 5, γ = 7 / 5`. -/
theorem vortex_paper_positivity_cond :
    0 < 1 - (5 : ℝ) ^ 2 * (7 / 5 - 1) / (8 * (7 / 5) * Real.pi ^ 2) * Real.exp 1 := by
  have hpi : (9 : ℝ) < Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
  have hrew : (5 : ℝ) ^ 2 * (7 / 5 - 1) / (8 * (7 / 5) * Real.pi ^ 2) =
      25 / (28 * Real.pi ^ 2) := by field_simp [Real.pi_pos.ne']; ring
  rw [hrew]
  have hc : 25 / (28 * Real.pi ^ 2) < 25 / 252 :=
    div_lt_div_of_pos_left (by norm_num) (by norm_num) (by linarith)
  have hpos : 0 < 25 / (28 * Real.pi ^ 2) := by positivity
  nlinarith [Real.exp_one_lt_three]

private lemma hasDerivAt_vortexPrimitives {γ β M α : ℝ} (hγ : 1 < γ)
    (hpos : 0 < 1 - β ^ 2 * (γ - 1) / (8 * γ * Real.pi ^ 2) * Real.exp 1)
    {fx fy : ℝ → ℝ} {s₀ kx ky : ℝ} (hfx : HasDerivAt fx kx s₀) (hfy : HasDerivAt fy ky s₀) :
    let dx := fx s₀; let dy := fy s₀; let rSq := dx ^ 2 + dy ^ 2
    let E1 := Real.exp ((1 - rSq) / 2); let ω := β / (2 * Real.pi) * E1
    let c := β ^ 2 * (γ - 1) / (8 * γ * Real.pi ^ 2); let S := 1 - c * Real.exp (1 - rSq)
    let ρ := S ^ (1 / (γ - 1)); let q := dx * kx + dy * ky
    HasDerivAt (fun s ↦ (1 - c * Real.exp (1 - (fx s ^ 2 + fy s ^ 2))) ^ (1 / (γ - 1)))
      (ρ / (γ * S) * ω ^ 2 * q) s₀ ∧
    HasDerivAt (fun s ↦ M * Real.cos α -
        β * fy s / (2 * Real.pi) * Real.exp ((1 - (fx s ^ 2 + fy s ^ 2)) / 2))
      (-ky * ω + dy * ω * q) s₀ ∧
    HasDerivAt (fun s ↦ M * Real.sin α +
        β * fx s / (2 * Real.pi) * Real.exp ((1 - (fx s ^ 2 + fy s ^ 2)) / 2))
      (kx * ω - dx * ω * q) s₀ ∧
    HasDerivAt (fun s ↦ ((1 - c * Real.exp (1 - (fx s ^ 2 + fy s ^ 2))) ^ (1 / (γ - 1))) ^ γ)
      (ρ * ω ^ 2 * q) s₀ := by
  intro dx dy rSq E1 ω c S ρ q
  have hS : 0 < S := vortex_base_pos hγ hpos dx dy
  have hγ1 : γ - 1 ≠ 0 := by linarith
  have hγ0 : γ ≠ 0 := by linarith
  have hr : HasDerivAt (fun s ↦ 1 - (fx s ^ 2 + fy s ^ 2)) (-2 * q) s₀ :=
    (((hfx.fun_pow 2).fun_add (hfy.fun_pow 2)).const_sub 1).congr_deriv (by dsimp [q]; ring)
  have hE1 : HasDerivAt (fun s ↦ Real.exp ((1 - (fx s ^ 2 + fy s ^ 2)) / 2)) (-E1 * q) s₀ :=
    (hr.div_const 2).exp.congr_deriv (by dsimp [E1]; ring)
  have hE2 : HasDerivAt (fun s ↦ Real.exp (1 - (fx s ^ 2 + fy s ^ 2)))
      (-2 * Real.exp (1 - rSq) * q) s₀ := hr.exp.congr_deriv (by dsimp [rSq]; ring)
  have hS_der : HasDerivAt (fun s ↦ 1 - c * Real.exp (1 - (fx s ^ 2 + fy s ^ 2)))
      ((γ - 1) / γ * ω ^ 2 * q) s₀ := by
    refine ((hE2.const_mul c).const_sub 1).congr_deriv ?_
    have hEsq : Real.exp (1 - rSq) = E1 ^ 2 := by
      dsimp [E1]; rw [← Real.exp_nat_mul]; congr 1; ring
    dsimp [ω, c]; rw [hEsq]; field_simp [hγ0, Real.pi_pos.ne']; ring
  have hρ_der : HasDerivAt
      (fun s ↦ (1 - c * Real.exp (1 - (fx s ^ 2 + fy s ^ 2))) ^ (1 / (γ - 1)))
      (ρ / (γ * S) * ω ^ 2 * q) s₀ := by
    refine (hS_der.rpow_const (p := 1 / (γ - 1)) (Or.inl hS.ne')).congr_deriv ?_
    have hpow : (1 - c * Real.exp (1 - (fx s₀ ^ 2 + fy s₀ ^ 2))) ^ (1 / (γ - 1) - 1) = ρ / S :=
      Real.rpow_sub_one hS.ne' _
    rw [hpow]; field_simp [hγ1, hγ0, hS.ne']
  have hu_der : HasDerivAt (fun s ↦ M * Real.cos α -
      β * fy s / (2 * Real.pi) * Real.exp ((1 - (fx s ^ 2 + fy s ^ 2)) / 2))
      (-ky * ω + dy * ω * q) s₀ :=
    ((((hfy.const_mul β).div_const (2 * Real.pi)).fun_mul hE1).const_sub
      (M * Real.cos α)).congr_deriv (by dsimp [ω, E1]; ring)
  have hv_der : HasDerivAt (fun s ↦ M * Real.sin α +
      β * fx s / (2 * Real.pi) * Real.exp ((1 - (fx s ^ 2 + fy s ^ 2)) / 2))
      (kx * ω - dx * ω * q) s₀ :=
    ((((hfx.const_mul β).div_const (2 * Real.pi)).fun_mul hE1).const_add
      (M * Real.sin α)).congr_deriv (by dsimp [ω, E1]; ring)
  have hp_der : HasDerivAt
      (fun s ↦ ((1 - c * Real.exp (1 - (fx s ^ 2 + fy s ^ 2))) ^ (1 / (γ - 1))) ^ γ)
      (ρ * ω ^ 2 * q) s₀ := by
    refine (hρ_der.rpow_const (p := γ) (Or.inl (Real.rpow_pos_of_pos hS _).ne')).congr_deriv ?_
    have hpow : ((1 - c * Real.exp (1 - (fx s₀ ^ 2 + fy s₀ ^ 2))) ^ (1 / (γ - 1))) ^ (γ - 1) =
        S := by
      dsimp [ρ] at *; rw [← Real.rpow_mul hS.le, one_div_mul_cancel hγ1, Real.rpow_one]
    rw [hpow]; field_simp [hγ0, hS.ne']
  exact ⟨hρ_der, hu_der, hv_der, hp_der⟩

/-- Divergence-free velocity field $\partial_x u + \partial_y v = 0$ for the 2D isentropic
vortex. -/
theorem vortex_vel_div_free {γ β : ℝ} (hγ : 1 < γ)
    (hpos : 0 < 1 - β ^ 2 * (γ - 1) / (8 * γ * Real.pi ^ 2) * Real.exp 1)
    (xc yc M α x y t : ℝ) :
    deriv (fun s ↦ vortexVelX β xc yc M α s y t) x +
      deriv (fun r ↦ vortexVelY β xc yc M α x r t) y = 0 := by
  have hx : HasDerivAt (fun s ↦ vortexVelX β xc yc M α s y t) _ x :=
    (hasDerivAt_vortexPrimitives (M := M) (α := α) hγ hpos
      ((hasDerivAt_id' x).sub_const (xc + M * Real.cos α * t))
      (hasDerivAt_const x (y - (yc + M * Real.sin α * t)))).2.1
  have hy : HasDerivAt (fun r ↦ vortexVelY β xc yc M α x r t) _ y :=
    (hasDerivAt_vortexPrimitives (M := M) (α := α) hγ hpos
      (hasDerivAt_const y (x - (xc + M * Real.cos α * t)))
      ((hasDerivAt_id' y).sub_const (yc + M * Real.sin α * t))).2.2.1
  rw [hx.deriv, hy.deriv]; ring

private lemma vortex_algebra_cancel {γ K P U0 V0 dx dy ω u v p ρ : ℝ}
    (hγ1 : γ - 1 ≠ 0) (hu : u = U0 - dy * ω) (hv : v = V0 + dx * ω) (hP : P = ρ * ω ^ 2) :
    let qt := dx * (-U0) + dy * (-V0)
    let ρt := K * qt; let ρx := K * dx; let ρy := K * dy
    let ut := V0 * ω + dy * ω * qt; let ux := dy * ω * dx; let uy := -ω + dy * ω * dy
    let vt := -U0 * ω - dx * ω * qt; let vx := ω - dx * ω * dx; let vy := -dx * ω * dy
    let pt := P * qt; let px := P * dx; let py := P * dy
    (ρt + (ρx * u + ρ * ux) + (ρy * v + ρ * vy) = 0) ∧
    (ρt * u + ρ * ut + (px + (ρx * u ^ 2 + ρ * (2 * u * ux))) +
      ((ρy * u + ρ * uy) * v + ρ * u * vy) = 0) ∧
    (ρt * v + ρ * vt + ((ρx * u + ρ * ux) * v + ρ * u * vx) +
      (py + (ρy * v ^ 2 + ρ * (2 * v * vy))) = 0) ∧
    (pt / (γ - 1) + (1 / 2 * ρt * (u ^ 2 + v ^ 2) + 1 / 2 * ρ * (2 * u * ut + 2 * v * vt)) +
      ((px / (γ - 1) + (1 / 2 * ρx * (u ^ 2 + v ^ 2) + 1 / 2 * ρ * (2 * u * ux + 2 * v * vx)) +
          px) * u + (p / (γ - 1) + 1 / 2 * ρ * (u ^ 2 + v ^ 2) + p) * ux) +
      ((py / (γ - 1) + (1 / 2 * ρy * (u ^ 2 + v ^ 2) + 1 / 2 * ρ * (2 * u * uy + 2 * v * vy)) +
          py) * v + (p / (γ - 1) + 1 / 2 * ρ * (u ^ 2 + v ^ 2) + p) * vy) = 0) := by
  subst hu hv hP; refine ⟨?_, ?_, ?_, ?_⟩ <;> field_simp [hγ1] <;> ring

/-- **Exact 2D Euler PDE satisfaction for the isentropic vortex** (`\label{eq:2deuler}`,
`\label{eq:2dstate}`): everywhere on $\mathbb{R}^3$,
$\partial_t U_i + \partial_x F_i(U) + \partial_y G_i(U) = 0$ for all `i : Fin 4`. -/
theorem vortex_satisfies_pde {γ β : ℝ} (hγ : 1 < γ)
    (hpos : 0 < 1 - β ^ 2 * (γ - 1) / (8 * γ * Real.pi ^ 2) * Real.exp 1)
    (xc yc M α x y t : ℝ) (i : Fin 4) :
    deriv (fun τ ↦ vortexConserved γ β xc yc M α x y τ i) t +
      deriv (fun s ↦ euler2DFluxX γ (vortexConserved γ β xc yc M α s y t) i) x +
      deriv (fun r ↦ euler2DFluxY γ (vortexConserved γ β xc yc M α x r t) i) y = 0 := by
  have hfx : ∀ s : ℝ, euler2DFluxX γ (vortexConserved γ β xc yc M α s y t) =
      euler2DFluxXPrim γ (vortexDensity γ β xc yc M α s y t) (vortexVelX β xc yc M α s y t)
        (vortexVelY β xc yc M α s y t) (vortexPressure γ β xc yc M α s y t) := fun s ↦
    euler2DFluxX_conserved_eq_prim (vortex_positivity hγ hpos xc yc M α s y t).1.ne' hγ.ne' _ _ _
  have hfy : ∀ r : ℝ, euler2DFluxY γ (vortexConserved γ β xc yc M α x r t) =
      euler2DFluxYPrim γ (vortexDensity γ β xc yc M α x r t) (vortexVelX β xc yc M α x r t)
        (vortexVelY β xc yc M α x r t) (vortexPressure γ β xc yc M α x r t) := fun r ↦
    euler2DFluxY_conserved_eq_prim (vortex_positivity hγ hpos xc yc M α x r t).1.ne' hγ.ne' _ _ _
  simp_rw [hfx, hfy]
  set U0 := M * Real.cos α; set V0 := M * Real.sin α
  set dx := x - (xc + U0 * t); set dy := y - (yc + V0 * t)
  set rSq := dx ^ 2 + dy ^ 2; set E1 := Real.exp ((1 - rSq) / 2); set ω := β / (2 * Real.pi) * E1
  set c := β ^ 2 * (γ - 1) / (8 * γ * Real.pi ^ 2); set S := 1 - c * Real.exp (1 - rSq)
  set ρ := S ^ (1 / (γ - 1)); set K := ρ / (γ * S) * ω ^ 2; set P := ρ * ω ^ 2
  set u := M * Real.cos α - β * dy / (2 * Real.pi) * E1
  set v := M * Real.sin α + β * dx / (2 * Real.pi) * E1; set p := ρ ^ γ
  set qt := dx * (-U0) + dy * (-V0)
  have hftx : HasDerivAt (fun τ ↦ x - (xc + U0 * τ)) (-U0) t := by
    simpa using ((hasDerivAt_id' t).const_mul U0).const_add xc |>.const_sub x
  have hfty : HasDerivAt (fun τ ↦ y - (yc + V0 * τ)) (-V0) t := by
    simpa using ((hasDerivAt_id' t).const_mul V0).const_add yc |>.const_sub y
  obtain ⟨hρ_t, hu_t, hv_t, hp_t⟩ := hasDerivAt_vortexPrimitives (M := M) (α := α) hγ hpos hftx hfty
  obtain ⟨hρ_x, hu_x, hv_x, hp_x⟩ := hasDerivAt_vortexPrimitives (M := M) (α := α) hγ hpos
    ((hasDerivAt_id' x).sub_const (xc + U0 * t)) (hasDerivAt_const x dy)
  obtain ⟨hρ_y, hu_y, hv_y, hp_y⟩ := hasDerivAt_vortexPrimitives (M := M) (α := α) hγ hpos
    (hasDerivAt_const y dx) ((hasDerivAt_id' y).sub_const (yc + V0 * t))
  replace hρ_t : HasDerivAt (fun τ ↦ vortexDensity γ β xc yc M α x y τ) (K * qt) t := hρ_t
  replace hu_t : HasDerivAt (fun τ ↦ vortexVelX β xc yc M α x y τ) (V0 * ω + dy * ω * qt) t :=
    hu_t.congr_deriv (by dsimp [U0, V0, dx, dy, qt]; ring)
  replace hv_t : HasDerivAt (fun τ ↦ vortexVelY β xc yc M α x y τ) (-U0 * ω - dx * ω * qt) t :=
    hv_t.congr_deriv (by dsimp [U0, V0, dx, dy, qt])
  replace hp_t : HasDerivAt (fun τ ↦ vortexPressure γ β xc yc M α x y τ) (P * qt) t := hp_t
  replace hρ_x : HasDerivAt (fun s ↦ vortexDensity γ β xc yc M α s y t) (K * dx) x :=
    hρ_x.congr_deriv (by dsimp [dx]; ring)
  replace hu_x : HasDerivAt (fun s ↦ vortexVelX β xc yc M α s y t) (dy * ω * dx) x :=
    hu_x.congr_deriv (by dsimp [dx]; ring)
  replace hv_x : HasDerivAt (fun s ↦ vortexVelY β xc yc M α s y t) (ω - dx * ω * dx) x :=
    hv_x.congr_deriv (by dsimp [dx]; ring)
  replace hp_x : HasDerivAt (fun s ↦ vortexPressure γ β xc yc M α s y t) (P * dx) x :=
    hp_x.congr_deriv (by dsimp [dx]; ring)
  replace hρ_y : HasDerivAt (fun r ↦ vortexDensity γ β xc yc M α x r t) (K * dy) y :=
    hρ_y.congr_deriv (by dsimp [dy]; ring)
  replace hu_y : HasDerivAt (fun r ↦ vortexVelX β xc yc M α x r t) (-ω + dy * ω * dy) y :=
    hu_y.congr_deriv (by dsimp [dy]; ring)
  replace hv_y : HasDerivAt (fun r ↦ vortexVelY β xc yc M α x r t) (-dx * ω * dy) y :=
    hv_y.congr_deriv (by dsimp [dy]; ring)
  replace hp_y : HasDerivAt (fun r ↦ vortexPressure γ β xc yc M α x r t) (P * dy) y :=
    hp_y.congr_deriv (by dsimp [dy]; ring)
  have hu_t2 : HasDerivAt (fun τ ↦ vortexVelX β xc yc M α x y τ ^ 2)
      (2 * u * (V0 * ω + dy * ω * qt)) t := (hu_t.fun_pow 2).congr_deriv (by
        simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, vortexVelX_apply]; rfl)
  have hv_t2 : HasDerivAt (fun τ ↦ vortexVelY β xc yc M α x y τ ^ 2)
      (2 * v * (-U0 * ω - dx * ω * qt)) t := (hv_t.fun_pow 2).congr_deriv (by
        simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, vortexVelY_apply]; rfl)
  have hu_x2 : HasDerivAt (fun s ↦ vortexVelX β xc yc M α s y t ^ 2) (2 * u * (dy * ω * dx)) x :=
    (hu_x.fun_pow 2).congr_deriv (by
      simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, vortexVelX_apply]; rfl)
  have hv_x2 : HasDerivAt (fun s ↦ vortexVelY β xc yc M α s y t ^ 2)
      (2 * v * (ω - dx * ω * dx)) x := (hv_x.fun_pow 2).congr_deriv (by
        simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, vortexVelY_apply]; rfl)
  have hu_y2 : HasDerivAt (fun r ↦ vortexVelX β xc yc M α x r t ^ 2)
      (2 * u * (-ω + dy * ω * dy)) y := (hu_y.fun_pow 2).congr_deriv (by
        simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, vortexVelX_apply]; rfl)
  have hv_y2 : HasDerivAt (fun r ↦ vortexVelY β xc yc M α x r t ^ 2) (2 * v * (-dx * ω * dy)) y :=
    (hv_y.fun_pow 2).congr_deriv (by
      simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, vortexVelY_apply]; rfl)
  obtain ⟨hcal0, hcal1, hcal2, hcal3⟩ := vortex_algebra_cancel (γ := γ) (K := K) (P := P)
    (U0 := U0) (V0 := V0) (dx := dx) (dy := dy) (ω := ω) (u := u) (v := v) (p := p) (ρ := ρ)
    (by linarith) (by dsimp [u, U0, ω]; ring) (by dsimp [v, V0, ω]; ring) rfl
  let ρf := vortexDensity γ β xc yc M α; let uf := vortexVelX β xc yc M α
  let vf := vortexVelY β xc yc M α; let pf := vortexPressure γ β xc yc M α
  have h0 : deriv (fun τ ↦ vortexConserved γ β xc yc M α x y τ 0) t +
      deriv (fun s ↦ euler2DFluxXPrim γ (ρf s y t) (uf s y t) (vf s y t) (pf s y t) 0) x +
      deriv (fun r ↦ euler2DFluxYPrim γ (ρf x r t) (uf x r t) (vf x r t) (pf x r t) 0) y = 0 := by
    have ht : HasDerivAt (fun τ ↦ vortexConserved γ β xc yc M α x y τ 0) (K * qt) t := hρ_t
    have hx : HasDerivAt (fun s ↦ euler2DFluxXPrim γ (ρf s y t) (uf s y t) (vf s y t) (pf s y t) 0)
        _ x := hρ_x.fun_mul hu_x
    have hy : HasDerivAt (fun r ↦ euler2DFluxYPrim γ (ρf x r t) (uf x r t) (vf x r t) (pf x r t) 0)
        _ y := hρ_y.fun_mul hv_y
    rw [ht.deriv, hx.deriv, hy.deriv]; exact hcal0
  have h1 : deriv (fun τ ↦ vortexConserved γ β xc yc M α x y τ 1) t +
      deriv (fun s ↦ euler2DFluxXPrim γ (ρf s y t) (uf s y t) (vf s y t) (pf s y t) 1) x +
      deriv (fun r ↦ euler2DFluxYPrim γ (ρf x r t) (uf x r t) (vf x r t) (pf x r t) 1) y = 0 := by
    have ht : HasDerivAt (fun τ ↦ vortexConserved γ β xc yc M α x y τ 1) _ t := hρ_t.fun_mul hu_t
    have hx : HasDerivAt (fun s ↦ euler2DFluxXPrim γ (ρf s y t) (uf s y t) (vf s y t) (pf s y t) 1)
        _ x := hp_x.fun_add (hρ_x.fun_mul hu_x2)
    have hy : HasDerivAt (fun r ↦ euler2DFluxYPrim γ (ρf x r t) (uf x r t) (vf x r t) (pf x r t) 1)
        _ y := (hρ_y.fun_mul hu_y).fun_mul hv_y
    rw [ht.deriv, hx.deriv, hy.deriv]; exact hcal1
  have h2 : deriv (fun τ ↦ vortexConserved γ β xc yc M α x y τ 2) t +
      deriv (fun s ↦ euler2DFluxXPrim γ (ρf s y t) (uf s y t) (vf s y t) (pf s y t) 2) x +
      deriv (fun r ↦ euler2DFluxYPrim γ (ρf x r t) (uf x r t) (vf x r t) (pf x r t) 2) y = 0 := by
    have ht : HasDerivAt (fun τ ↦ vortexConserved γ β xc yc M α x y τ 2) _ t := hρ_t.fun_mul hv_t
    have hx : HasDerivAt (fun s ↦ euler2DFluxXPrim γ (ρf s y t) (uf s y t) (vf s y t) (pf s y t) 2)
        _ x := (hρ_x.fun_mul hu_x).fun_mul hv_x
    have hy : HasDerivAt (fun r ↦ euler2DFluxYPrim γ (ρf x r t) (uf x r t) (vf x r t) (pf x r t) 2)
        _ y := hp_y.fun_add (hρ_y.fun_mul hv_y2)
    rw [ht.deriv, hx.deriv, hy.deriv]; exact hcal2
  have h3 : deriv (fun τ ↦ vortexConserved γ β xc yc M α x y τ 3) t +
      deriv (fun s ↦ euler2DFluxXPrim γ (ρf s y t) (uf s y t) (vf s y t) (pf s y t) 3) x +
      deriv (fun r ↦ euler2DFluxYPrim γ (ρf x r t) (uf x r t) (vf x r t) (pf x r t) 3) y = 0 := by
    have ht : HasDerivAt (fun τ ↦ vortexConserved γ β xc yc M α x y τ 3) _ t :=
      (hp_t.div_const (γ - 1)).fun_add
        ((hρ_t.const_mul (1 / 2 : ℝ)).fun_mul (hu_t2.fun_add hv_t2))
    have hx : HasDerivAt (fun s ↦ euler2DFluxXPrim γ (ρf s y t) (uf s y t) (vf s y t) (pf s y t) 3)
        _ x := (((hp_x.div_const (γ - 1)).fun_add
          ((hρ_x.const_mul (1 / 2 : ℝ)).fun_mul (hu_x2.fun_add hv_x2))).fun_add hp_x).fun_mul hu_x
    have hy : HasDerivAt (fun r ↦ euler2DFluxYPrim γ (ρf x r t) (uf x r t) (vf x r t) (pf x r t) 3)
        _ y := (((hp_y.div_const (γ - 1)).fun_add
          ((hρ_y.const_mul (1 / 2 : ℝ)).fun_mul (hu_y2.fun_add hv_y2))).fun_add hp_y).fun_mul hv_y
    rw [ht.deriv, hx.deriv, hy.deriv]; exact hcal3
  fin_cases i <;> assumption

/-- Diagonal periodic return at `T = 20 * √2 / M` when `α = π / 4` (`M ≠ 0`). -/
theorem vortex_diagonal_period {γ β xc yc M : ℝ} (hM : M ≠ 0) (x y : ℝ) :
    let T := 20 * Real.sqrt 2 / M
    vortexConserved γ β xc yc M (Real.pi / 4) x y T =
      vortexConserved γ β xc yc M (Real.pi / 4) (x - 20) (y - 20) 0 := by
  intro T
  have hshift : M * (Real.sqrt 2 / 2) * T = 20 := by
    have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    rw [show T = 20 * Real.sqrt 2 / M from rfl]; field_simp [hM]; nlinarith [h2]
  have hx : x - (xc + M * Real.cos (Real.pi / 4) * T) =
      (x - 20) - (xc + M * Real.cos (Real.pi / 4) * 0) := by
    rw [Real.cos_pi_div_four, hshift]; ring
  have hy : y - (yc + M * Real.sin (Real.pi / 4) * T) =
      (y - 20) - (yc + M * Real.sin (Real.pi / 4) * 0) := by
    rw [Real.sin_pi_div_four, hshift]; ring
  simp only [vortexConserved_def, vortexPressure_def, vortexDensity_def, vortexVelX_def,
    vortexVelY_def]
  rw [hx, hy]

/-- Concrete witness for the Section 12.1 paper configuration: `γ = 7 / 5`, `β = 5`, `M = 1 / 2`,
`α = π / 4`, `(xc, yc) = (0, 0)`, `T = 40 * √2`. -/
theorem isentropic_vortex_paper_witness (x y t : ℝ) :
    0 < vortexDensity (7 / 5) 5 0 0 (1 / 2) (Real.pi / 4) x y t ∧
      0 < vortexPressure (7 / 5) 5 0 0 (1 / 2) (Real.pi / 4) x y t ∧
      (∀ i : Fin 4,
        deriv (fun τ ↦ vortexConserved (7 / 5) 5 0 0 (1 / 2) (Real.pi / 4) x y τ i) t +
          deriv (fun s ↦ euler2DFluxX (7 / 5)
            (vortexConserved (7 / 5) 5 0 0 (1 / 2) (Real.pi / 4) s y t) i) x +
          deriv (fun r ↦ euler2DFluxY (7 / 5)
            (vortexConserved (7 / 5) 5 0 0 (1 / 2) (Real.pi / 4) x r t) i) y = 0) ∧
      vortexConserved (7 / 5) 5 0 0 (1 / 2) (Real.pi / 4) x y (20 * Real.sqrt 2 / (1 / 2)) =
        vortexConserved (7 / 5) 5 0 0 (1 / 2) (Real.pi / 4) (x - 20) (y - 20) 0 :=
  ⟨(vortex_positivity (by norm_num) vortex_paper_positivity_cond 0 0 (1 / 2)
      (Real.pi / 4) x y t).1,
    (vortex_positivity (by norm_num) vortex_paper_positivity_cond 0 0 (1 / 2)
      (Real.pi / 4) x y t).2.1,
    fun i ↦ vortex_satisfies_pde (by norm_num) vortex_paper_positivity_cond 0 0 (1 / 2)
      (Real.pi / 4) x y t i,
    vortex_diagonal_period (by norm_num) x y⟩

/-- Double Mach reflection boundary primitive state `(ρ, u, v, p)` across the oblique
Mach-10 shock front `x = 1 / 6 + (y + 20 * t) / √3`. -/
noncomputable def dmrBoundaryPrim (x y t : ℝ) : ℝ × ℝ × ℝ × ℝ :=
  if x < 1 / 6 + (y + 20 * t) / Real.sqrt 3 then
    (8, 8.25 * Real.cos (Real.pi / 6), -8.25 * Real.sin (Real.pi / 6), 116.5)
  else (1.4, 0, 0, 1)

theorem dmrBoundaryPrim_def : dmrBoundaryPrim = fun x y t ↦
    if x < 1 / 6 + (y + 20 * t) / Real.sqrt 3 then
      (8, 8.25 * Real.cos (Real.pi / 6), -8.25 * Real.sin (Real.pi / 6), 116.5)
    else (1.4, 0, 0, 1) := rfl

@[grind =] theorem dmrBoundaryPrim_apply (x y t : ℝ) : dmrBoundaryPrim x y t =
    if x < 1 / 6 + (y + 20 * t) / Real.sqrt 3 then
      (8, 8.25 * Real.cos (Real.pi / 6), -8.25 * Real.sin (Real.pi / 6), 116.5)
    else (1.4, 0, 0, 1) := rfl

/-- Double Mach reflection initial primitive state `u_0(x, y) = u_b(x, y, 0)`. -/
noncomputable def dmrInitPrim (x y : ℝ) : ℝ × ℝ × ℝ × ℝ := dmrBoundaryPrim x y 0

theorem dmrInitPrim_def : dmrInitPrim = fun x y ↦ dmrBoundaryPrim x y 0 := rfl

@[grind =] theorem dmrInitPrim_apply (x y : ℝ) : dmrInitPrim x y = dmrBoundaryPrim x y 0 := rfl

/-- Conserved 2D Euler state associated with `dmrBoundaryPrim x y t`. -/
noncomputable def dmrBoundaryConserved (γ x y t : ℝ) : Fin 4 → ℝ :=
  let q := dmrBoundaryPrim x y t
  euler2DConserved γ q.1 q.2.1 q.2.2.1 q.2.2.2

theorem dmrBoundaryConserved_def (γ : ℝ) : dmrBoundaryConserved γ = fun x y t ↦
    let q := dmrBoundaryPrim x y t
    euler2DConserved γ q.1 q.2.1 q.2.2.1 q.2.2.2 := rfl

@[grind =] theorem dmrBoundaryConserved_apply (γ x y t : ℝ) (i : Fin 4) :
    dmrBoundaryConserved γ x y t i =
      (let q := dmrBoundaryPrim x y t
       euler2DConserved γ q.1 q.2.1 q.2.2.1 q.2.2.2 i) := rfl

/-- Conserved 2D Euler initial state associated with `dmrInitPrim x y`. -/
noncomputable def dmrInitConserved (γ x y : ℝ) : Fin 4 → ℝ := dmrBoundaryConserved γ x y 0

theorem dmrInitConserved_def (γ : ℝ) :
    dmrInitConserved γ = fun x y ↦ dmrBoundaryConserved γ x y 0 := rfl

@[grind =] theorem dmrInitConserved_apply (γ x y : ℝ) (i : Fin 4) :
    dmrInitConserved γ x y i = dmrBoundaryConserved γ x y 0 i := rfl

/-- Strict density and pressure positivity (`0 < ρ`, `0 < p`) for `dmrBoundaryPrim` everywhere
on `ℝ^3`. -/
theorem dmrBoundaryPrim_pos (x y t : ℝ) :
    0 < (dmrBoundaryPrim x y t).1 ∧ 0 < (dmrBoundaryPrim x y t).2.2.2 := by
  rw [dmrBoundaryPrim_apply]; split_ifs <;> norm_num

/-- Exact Mach-10 Rankine–Hugoniot shock jump identity for `γ = 7 / 5` across the Double Mach
reflection shock moving with unit normal `(√3 / 2, -1 / 2)` and normal speed `10`. -/
theorem dmr_rankineHugoniot :
    let U_L := euler2DConserved (7 / 5) 8 (8.25 * Real.cos (Real.pi / 6))
      (-8.25 * Real.sin (Real.pi / 6)) 116.5
    let U_R := euler2DConserved (7 / 5) 1.4 0 0 1
    let F_L := euler2DFluxX (7 / 5) U_L
    let F_R := euler2DFluxX (7 / 5) U_R
    let G_L := euler2DFluxY (7 / 5) U_L
    let G_R := euler2DFluxY (7 / 5) U_R
    (Real.sqrt 3 / 2) • (F_L - F_R) + (-1 / 2 : ℝ) • (G_L - G_R) = (10 : ℝ) • (U_L - U_R) := by
  intro U_L U_R F_L F_R G_L G_R
  have hFL : F_L = euler2DFluxXPrim (7 / 5) 8 (8.25 * Real.cos (Real.pi / 6))
      (-8.25 * Real.sin (Real.pi / 6)) 116.5 :=
    euler2DFluxX_conserved_eq_prim (by norm_num) (by norm_num) _ _ _
  have hFR : F_R = euler2DFluxXPrim (7 / 5) 1.4 0 0 1 :=
    euler2DFluxX_conserved_eq_prim (by norm_num) (by norm_num) _ _ _
  have hGL : G_L = euler2DFluxYPrim (7 / 5) 8 (8.25 * Real.cos (Real.pi / 6))
      (-8.25 * Real.sin (Real.pi / 6)) 116.5 :=
    euler2DFluxY_conserved_eq_prim (by norm_num) (by norm_num) _ _ _
  have hGR : G_R = euler2DFluxYPrim (7 / 5) 1.4 0 0 1 :=
    euler2DFluxY_conserved_eq_prim (by norm_num) (by norm_num) _ _ _
  have h2 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h3 : Real.sqrt 3 ^ 3 = 3 * Real.sqrt 3 := by rw [pow_succ, h2]
  have h4 : Real.sqrt 3 ^ 4 = 9 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, h2]; norm_num
  rw [hFL, hFR, hGL, hGR]
  refine fin4_vec_ext ?_ ?_ ?_ ?_ <;>
    simp only [U_L, U_R, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      Real.cos_pi_div_six, Real.sin_pi_div_six,
      euler2DFluxXPrim_zero, euler2DFluxXPrim_one, euler2DFluxXPrim_two, euler2DFluxXPrim_three,
      euler2DFluxYPrim_zero, euler2DFluxYPrim_one, euler2DFluxYPrim_two, euler2DFluxYPrim_three,
      euler2DConserved_zero, euler2DConserved_one, euler2DConserved_two, euler2DConserved_three] <;>
    (ring_nf; simp only [h2, h3, h4]; ring)

/-- Rankine–Hugoniot shock jump identity evaluated directly on `dmrBoundaryConserved (7 / 5)`
across the moving shock front `x = 1 / 6 + (y + 20 * t) / √3`. -/
theorem dmrBoundaryConserved_rankineHugoniot {xL xR y t : ℝ}
    (hxL : xL < 1 / 6 + (y + 20 * t) / Real.sqrt 3)
    (hxR : 1 / 6 + (y + 20 * t) / Real.sqrt 3 < xR) :
    let U_L := dmrBoundaryConserved (7 / 5) xL y t
    let U_R := dmrBoundaryConserved (7 / 5) xR y t
    (Real.sqrt 3 / 2) • (euler2DFluxX (7 / 5) U_L - euler2DFluxX (7 / 5) U_R) +
      (-1 / 2 : ℝ) • (euler2DFluxY (7 / 5) U_L - euler2DFluxY (7 / 5) U_R) =
      (10 : ℝ) • (U_L - U_R) := by
  have hL : dmrBoundaryPrim xL y t =
      (8, 8.25 * Real.cos (Real.pi / 6), -8.25 * Real.sin (Real.pi / 6), 116.5) := by
    rw [dmrBoundaryPrim_apply]; split_ifs; rfl
  have hR : dmrBoundaryPrim xR y t = (1.4, 0, 0, 1) := by
    have hn : ¬(xR < 1 / 6 + (y + 20 * t) / Real.sqrt 3) := not_lt.mpr hxR.le
    rw [dmrBoundaryPrim_apply]; split_ifs; rfl
  simpa only [dmrBoundaryConserved_def, hL, hR] using dmr_rankineHugoniot

end Euler2DVortex

end Papers.arxiv_2207_02954
