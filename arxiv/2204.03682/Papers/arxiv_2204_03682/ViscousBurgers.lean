module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph Nakao, Jiajie Chen, Jingmei Qiu, "An
   Eulerian-Lagrangian Runge-Kutta finite volume (EL-RK-FV) method for solving convection and
   convection-diffusion equations", arXiv:2204.03682v1, https://arxiv.org/abs/2204.03682v1, DOI:
   https://doi.org/10.1016/j.jcp.2022.111589. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# 1D Viscous Burgers' Equation and Cole–Hopf Fourier Series (Example 9)

Formalization of Example 9 (`\label{1D_viscous_burgers}`, `ELRKFV_paper.tex:1143-1153`) using
standard Lean axioms: the Cole–Hopf heat series `burgersHeatSeries`, double integration by parts
and Fourier inversion at `t = 0`, uniform continuity on `ℝ × [0, ∞)`, term-by-term smoothness for
`t > 0`, strict positivity via a periodic parabolic minimum principle, spatial periodicity, initial
datum `0.2 * sin (π * x)`, and exact satisfaction of `u_t + (u^2 / 2)_x = ε u_{xx}`.

## Main declarations

- `burgersInitKernel`, `burgersFourierCoeff`, `burgersHeatSeries`, `burgersHeatSeriesDx`,
  `burgersHeatSeriesDxx`, `burgersHeatSeriesDxxx`, `coleHopfVelocity`, `burgersExactSol`.
- `hasDerivAt_coleHopfVelocity_pde`, `burgersHeatSeries_zero`, `burgersHeatSeries_continuousOn`,
  `burgersHeatSeries_pos`, `burgersExactSol_eq_paper_series`, `burgersExactSol_periodic`,
  `burgersExactSol_init`, `burgersExactSol_pde`.

## Source correspondence

- `ELRKFV_paper.tex:1143-1153` (`\label{1D_viscous_burgers}`): Example 9, 1D viscous Burgers'
  equation on `[0, 2]` with periodic boundary conditions, `ε = 0.1`, initial condition
  `u(x, t = 0) = 0.2 * sin (π * x)`, and the Cole–Hopf Fourier cosine-series exact solution.

## Formalization notes

- `ELRKFV_paper.tex:1146`: Equation `\eqref{1D_viscous_burgers}` prints
  `u_t + \left(\frac{u^2}{2}\right) = \epsilon u_{xx}`, omitting the spatial derivative subscript
  `_x` on `(u^2 / 2)`. The intended PDE is `u_t + (u^2 / 2)_x = \epsilon u_{xx}` (matching
  `burgersExactSol_pde` and the 2D Burgers flux in `\eqref{2D_viscousburgers}`).
-/

public section

namespace Papers.arxiv_2204_03682

open Real Set MeasureTheory Filter
open scoped Topology

section Definitions

/-- Initial Cole–Hopf heat kernel `exp (-(1 - cos (π * x)) / (10 * π * ε))` for Example 9
(`ELRKFV_paper.tex:1150`). -/
noncomputable def burgersInitKernel (ε x : ℝ) : ℝ :=
  Real.exp (-(1 - Real.cos (Real.pi * x)) / (10 * Real.pi * ε))

lemma burgersInitKernel_def (ε x : ℝ) :
    burgersInitKernel ε x = Real.exp (-(1 - Real.cos (Real.pi * x)) / (10 * Real.pi * ε)) := by
  rfl

@[simp, grind =] lemma burgersInitKernel_apply (ε x : ℝ) :
    burgersInitKernel ε x = Real.exp (-(1 - Real.cos (Real.pi * x)) / (10 * Real.pi * ε)) := by
  rfl

/-- Fourier cosine coefficient `c_n` of `burgersInitKernel ε` on `[0, 1]`
(`ELRKFV_paper.tex:1150`). -/
noncomputable def burgersFourierCoeff (ε : ℝ) (n : ℕ) : ℝ :=
  if n = 0 then ∫ x in (0 : ℝ)..1, burgersInitKernel ε x
  else 2 * ∫ x in (0 : ℝ)..1, burgersInitKernel ε x * Real.cos ((n : ℝ) * Real.pi * x)

lemma burgersFourierCoeff_def (ε : ℝ) (n : ℕ) :
    burgersFourierCoeff ε n =
      if n = 0 then ∫ x in (0 : ℝ)..1, burgersInitKernel ε x
      else 2 * ∫ x in (0 : ℝ)..1, burgersInitKernel ε x * Real.cos ((n : ℝ) * Real.pi * x) := by
  rfl

@[simp, grind =] lemma burgersFourierCoeff_apply (ε : ℝ) (n : ℕ) :
    burgersFourierCoeff ε n =
      if n = 0 then ∫ x in (0 : ℝ)..1, burgersInitKernel ε x
      else 2 * ∫ x in (0 : ℝ)..1, burgersInitKernel ε x * Real.cos ((n : ℝ) * Real.pi * x) := by
  rfl

/-- Cole–Hopf heat-equation Fourier cosine series
`c₀ + ∑_{n=1}^∞ c_n * exp (-n² * π² * ε * t) * cos (n * π * x)`. -/
noncomputable def burgersHeatSeries (ε x t : ℝ) : ℝ :=
  burgersFourierCoeff ε 0 +
    ∑' n : ℕ+, burgersFourierCoeff ε n *
      Real.exp (-((n : ℝ) ^ 2 * Real.pi ^ 2 * ε * t)) * Real.cos ((n : ℝ) * Real.pi * x)

lemma burgersHeatSeries_def (ε x t : ℝ) :
    burgersHeatSeries ε x t =
      burgersFourierCoeff ε 0 +
        ∑' n : ℕ+, burgersFourierCoeff ε n *
          Real.exp (-((n : ℝ) ^ 2 * Real.pi ^ 2 * ε * t)) *
          Real.cos ((n : ℝ) * Real.pi * x) := by
  rfl

@[simp, grind =] lemma burgersHeatSeries_apply (ε x t : ℝ) :
    burgersHeatSeries ε x t =
      burgersFourierCoeff ε 0 +
        ∑' n : ℕ+, burgersFourierCoeff ε n *
          Real.exp (-((n : ℝ) ^ 2 * Real.pi ^ 2 * ε * t)) *
          Real.cos ((n : ℝ) * Real.pi * x) := by
  rfl

/-- First spatial derivative series `-π ∑_{n=1}^∞ c_n * exp (-n² π² ε t) * n * sin (n π x)`
of `burgersHeatSeries`. -/
noncomputable def burgersHeatSeriesDx (ε x t : ℝ) : ℝ :=
  -Real.pi * ∑' n : ℕ+, burgersFourierCoeff ε n *
    Real.exp (-((n : ℝ) ^ 2 * Real.pi ^ 2 * ε * t)) * (n : ℝ) * Real.sin ((n : ℝ) * Real.pi * x)

lemma burgersHeatSeriesDx_def (ε x t : ℝ) :
    burgersHeatSeriesDx ε x t =
      -Real.pi * ∑' n : ℕ+, burgersFourierCoeff ε n *
        Real.exp (-((n : ℝ) ^ 2 * Real.pi ^ 2 * ε * t)) *
        (n : ℝ) * Real.sin ((n : ℝ) * Real.pi * x) := by
  rfl

@[simp, grind =] lemma burgersHeatSeriesDx_apply (ε x t : ℝ) :
    burgersHeatSeriesDx ε x t =
      -Real.pi * ∑' n : ℕ+, burgersFourierCoeff ε n *
        Real.exp (-((n : ℝ) ^ 2 * Real.pi ^ 2 * ε * t)) *
        (n : ℝ) * Real.sin ((n : ℝ) * Real.pi * x) := by
  rfl

/-- Second spatial derivative series `-π² ∑_{n=1}^∞ c_n * exp (-n² π² ε t) * n² * cos (n π x)`
of `burgersHeatSeries`. -/
noncomputable def burgersHeatSeriesDxx (ε x t : ℝ) : ℝ :=
  -(Real.pi ^ 2) * ∑' n : ℕ+, burgersFourierCoeff ε n *
    Real.exp (-((n : ℝ) ^ 2 * Real.pi ^ 2 * ε * t)) *
    (n : ℝ) ^ 2 * Real.cos ((n : ℝ) * Real.pi * x)

lemma burgersHeatSeriesDxx_def (ε x t : ℝ) :
    burgersHeatSeriesDxx ε x t =
      -(Real.pi ^ 2) * ∑' n : ℕ+, burgersFourierCoeff ε n *
        Real.exp (-((n : ℝ) ^ 2 * Real.pi ^ 2 * ε * t)) *
        (n : ℝ) ^ 2 * Real.cos ((n : ℝ) * Real.pi * x) := by
  rfl

@[simp, grind =] lemma burgersHeatSeriesDxx_apply (ε x t : ℝ) :
    burgersHeatSeriesDxx ε x t =
      -(Real.pi ^ 2) * ∑' n : ℕ+, burgersFourierCoeff ε n *
        Real.exp (-((n : ℝ) ^ 2 * Real.pi ^ 2 * ε * t)) *
        (n : ℝ) ^ 2 * Real.cos ((n : ℝ) * Real.pi * x) := by
  rfl

/-- Third spatial derivative series `π³ ∑_{n=1}^∞ c_n * exp (-n² π² ε t) * n³ * sin (n π x)`
of `burgersHeatSeries`. -/
noncomputable def burgersHeatSeriesDxxx (ε x t : ℝ) : ℝ :=
  Real.pi ^ 3 * ∑' n : ℕ+, burgersFourierCoeff ε n *
    Real.exp (-((n : ℝ) ^ 2 * Real.pi ^ 2 * ε * t)) *
    (n : ℝ) ^ 3 * Real.sin ((n : ℝ) * Real.pi * x)

lemma burgersHeatSeriesDxxx_def (ε x t : ℝ) :
    burgersHeatSeriesDxxx ε x t =
      Real.pi ^ 3 * ∑' n : ℕ+, burgersFourierCoeff ε n *
        Real.exp (-((n : ℝ) ^ 2 * Real.pi ^ 2 * ε * t)) *
        (n : ℝ) ^ 3 * Real.sin ((n : ℝ) * Real.pi * x) := by
  rfl

@[simp, grind =] lemma burgersHeatSeriesDxxx_apply (ε x t : ℝ) :
    burgersHeatSeriesDxxx ε x t =
      Real.pi ^ 3 * ∑' n : ℕ+, burgersFourierCoeff ε n *
        Real.exp (-((n : ℝ) ^ 2 * Real.pi ^ 2 * ε * t)) *
        (n : ℝ) ^ 3 * Real.sin ((n : ℝ) * Real.pi * x) := by
  rfl

/-- Cole–Hopf transformation `u = -2 * ε * (θ_x / θ)`. -/
noncomputable def coleHopfVelocity (ε θ θx : ℝ) : ℝ :=
  -2 * ε * (θx / θ)

lemma coleHopfVelocity_def (ε θ θx : ℝ) :
    coleHopfVelocity ε θ θx = -2 * ε * (θx / θ) := by rfl

@[simp, grind =] lemma coleHopfVelocity_apply (ε θ θx : ℝ) :
    coleHopfVelocity ε θ θx = -2 * ε * (θx / θ) := by rfl

/-- Exact Cole–Hopf solution `u(x, t) = -2 * ε * θ_x(x, t) / θ(x, t)` for Example 9
(`ELRKFV_paper.tex:1149`). -/
noncomputable def burgersExactSol (ε x t : ℝ) : ℝ :=
  coleHopfVelocity ε (burgersHeatSeries ε x t) (deriv (fun y ↦ burgersHeatSeries ε y t) x)

lemma burgersExactSol_def (ε x t : ℝ) :
    burgersExactSol ε x t =
      coleHopfVelocity ε (burgersHeatSeries ε x t)
        (deriv (fun y ↦ burgersHeatSeries ε y t) x) := by
  rfl

@[simp, grind =] lemma burgersExactSol_apply (ε x t : ℝ) :
    burgersExactSol ε x t =
      coleHopfVelocity ε (burgersHeatSeries ε x t)
        (deriv (fun y ↦ burgersHeatSeries ε y t) x) := by
  rfl

end Definitions

section AbstractColeHopf

/-- Abstract Cole–Hopf transformation lemma: if a nonvanishing heat solution `θ` satisfies
`θ_t = ε * θ_xx` and `(θ_x)_t = ε * θ_xxx` at `(x, t)`, then `u = -2 * ε * (θ_x / θ)` solves
1D viscous Burgers' equation in both advective and conservative forms. -/
theorem hasDerivAt_coleHopfVelocity_pde {ε x t : ℝ} {θ : ℝ → ℝ → ℝ}
    {θ₁ θ₂ : ℝ → ℝ} {θ₃ θt θxt : ℝ}
    (hθ_pos : ∀ y, θ y t ≠ 0)
    (hθ1 : ∀ y, HasDerivAt (fun z ↦ θ z t) (θ₁ y) y)
    (hθ2 : ∀ y, HasDerivAt θ₁ (θ₂ y) y)
    (hθ3 : HasDerivAt θ₂ θ₃ x)
    (hθt : HasDerivAt (fun s ↦ θ x s) θt t)
    (hθxt : HasDerivAt (fun s ↦ deriv (fun z ↦ θ z s) x) θxt t)
    (hpde1 : θt = ε * θ₂ x)
    (hpde2 : θxt = ε * θ₃) :
    let u : ℝ → ℝ → ℝ := fun y s ↦ coleHopfVelocity ε (θ y s) (deriv (fun z ↦ θ z s) y)
    HasDerivAt (fun s ↦ u x s) (-2 * ε * ((θxt * θ x t - θ₁ x * θt) / (θ x t) ^ 2)) t ∧
    HasDerivAt (fun y ↦ u y t)
      (-2 * ε * ((θ₂ x * θ x t - (θ₁ x) ^ 2) / (θ x t) ^ 2)) x ∧
    (deriv (fun s ↦ u x s) t + u x t * deriv (fun y ↦ u y t) x =
      ε * deriv (fun y ↦ deriv (fun z ↦ u z t) y) x) ∧
    (deriv (fun s ↦ u x s) t + deriv (fun y ↦ u y t ^ 2 / 2) x =
      ε * deriv (fun y ↦ deriv (fun z ↦ u z t) y) x) := by
  intro u
  have hut : HasDerivAt (fun s ↦ u x s)
      (-2 * ε * ((θxt * θ x t - θ₁ x * θt) / (θ x t) ^ 2)) t := by
    have hq := (hθxt.fun_div hθt (hθ_pos x)).const_mul (-2 * ε)
    rwa [(hθ1 x).deriv] at hq
  have hu_eq : ∀ y, u y t = -2 * ε * (θ₁ y / θ y t) := fun y ↦ by
    simp only [u, coleHopfVelocity_apply, (hθ1 y).deriv]
  have hux_all : ∀ y, HasDerivAt (fun z ↦ u z t)
      (-2 * ε * ((θ₂ y * θ y t - (θ₁ y) ^ 2) / (θ y t) ^ 2)) y := fun y ↦ by
    have hq := ((hθ2 y).fun_div (hθ1 y) (hθ_pos y)).const_mul (-2 * ε)
    rw [sq]
    convert hq using 1
    ext z
    exact hu_eq z
  let ux : ℝ → ℝ := fun y ↦ -2 * ε * (θ₂ y / θ y t - (θ₁ y / θ y t) ^ 2)
  have hderiv_ux : (fun y ↦ deriv (fun z ↦ u z t) y) = ux := by
    ext y
    rw [(hux_all y).deriv]
    simp only [ux]
    field_simp [hθ_pos y]
  have huxx : HasDerivAt ux
      (-2 * ε * ((θ₃ * θ x t - θ₂ x * θ₁ x) / (θ x t) ^ 2 -
        2 * (θ₁ x / θ x t) *
          ((θ₂ x * θ x t - θ₁ x * θ₁ x) / (θ x t) ^ 2))) x := by
    have hd2 := hθ3.fun_div (hθ1 x) (hθ_pos x)
    have hd1 := ((hθ2 x).fun_div (hθ1 x) (hθ_pos x)).fun_pow 2
    have hd := (hd2.fun_sub hd1).const_mul (-2 * ε)
    rw [show (2 - 1 : ℕ) = 1 by rfl, pow_one] at hd
    exact hd
  have hflux : HasDerivAt (fun y ↦ u y t ^ 2 / 2)
      (u x t * (-2 * ε * ((θ₂ x * θ x t - (θ₁ x) ^ 2) / (θ x t) ^ 2))) x := by
    have h := ((hux_all x).fun_pow 2).div_const 2
    convert h using 1
    ring
  refine ⟨hut, hux_all x, ?_, ?_⟩
  · rw [hut.deriv, (hux_all x).deriv, hderiv_ux, huxx.deriv, hu_eq x, hpde1, hpde2]
    field_simp [hθ_pos x]; ring
  · rw [hut.deriv, hflux.deriv, hderiv_ux, huxx.deriv, hu_eq x, hpde1, hpde2]
    field_simp [hθ_pos x]; ring

end AbstractColeHopf

section InitKernelAndCoefficients

/-- Strict positivity of `burgersInitKernel ε x`. -/
theorem burgersInitKernel_pos (ε x : ℝ) : 0 < burgersInitKernel ε x :=
  Real.exp_pos _

/-- Upper bound `burgersInitKernel ε x ≤ 1` when `0 < ε`. -/
theorem burgersInitKernel_le_one {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    burgersInitKernel ε x ≤ 1 := by
  rw [burgersInitKernel_apply, Real.exp_le_one_iff]
  have hcos : Real.cos (Real.pi * x) ≤ 1 := Real.cos_le_one _
  have hden : 0 < 10 * Real.pi * ε := by positivity
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) hden.le

/-- Uniform positive lower bound `exp (-2 / (10 * π * ε)) ≤ burgersInitKernel ε x` when `0 < ε`. -/
theorem burgersInitKernel_ge_exp {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    Real.exp (-2 / (10 * Real.pi * ε)) ≤ burgersInitKernel ε x := by
  rw [burgersInitKernel_apply, Real.exp_le_exp]
  have hcos : -1 ≤ Real.cos (Real.pi * x) := Real.neg_one_le_cos _
  have hden : 0 < 10 * Real.pi * ε := by positivity
  exact div_le_div_of_nonneg_right (by linarith) hden.le

/-- Spatial `2`-periodicity of `burgersInitKernel ε`. -/
theorem burgersInitKernel_periodic (ε : ℝ) : Function.Periodic (burgersInitKernel ε) 2 := by
  intro x
  simp only [burgersInitKernel_apply]
  rw [show Real.pi * (x + 2) = Real.pi * x + 2 * Real.pi by ring, Real.cos_add_two_pi]

/-- Evenness of `burgersInitKernel ε`. -/
theorem burgersInitKernel_even (ε x : ℝ) : burgersInitKernel ε (-x) = burgersInitKernel ε x := by
  simp only [burgersInitKernel_apply, mul_neg, Real.cos_neg]

/-- Continuity of `burgersInitKernel ε` on `ℝ`. -/
theorem continuous_burgersInitKernel (ε : ℝ) : Continuous (burgersInitKernel ε) := by
  rw [show burgersInitKernel ε = fun x ↦
    Real.exp (-(1 - Real.cos (Real.pi * x)) / (10 * Real.pi * ε)) from
    funext (burgersInitKernel_apply ε)]
  fun_prop

/-- First derivative of `burgersInitKernel ε` when `ε ≠ 0`. -/
theorem hasDerivAt_burgersInitKernel {ε : ℝ} (hε : ε ≠ 0) (x : ℝ) :
    HasDerivAt (burgersInitKernel ε)
      (-(Real.sin (Real.pi * x) / (10 * ε)) * burgersInitKernel ε x) x := by
  have harg : HasDerivAt (fun y ↦ -(1 - Real.cos (Real.pi * y)) / (10 * Real.pi * ε))
      (-(Real.sin (Real.pi * x) / (10 * ε))) x := by
    have hcos := (Real.hasDerivAt_cos (Real.pi * x)).comp x ((hasDerivAt_id' x).const_mul Real.pi)
    convert (((hasDerivAt_const x 1).sub hcos).neg).div_const (10 * Real.pi * ε) using 1
    · ext y; rfl
    · field_simp [hε, Real.pi_ne_zero]; ring
  convert harg.exp using 1
  · ext y; rw [burgersInitKernel_apply]
  · rw [burgersInitKernel_apply]; ring

private lemma hasDerivAt_burgersInitKernel_dx {ε : ℝ} (hε : ε ≠ 0) (x : ℝ) :
    HasDerivAt (fun y ↦ -(Real.sin (Real.pi * y) / (10 * ε)) * burgersInitKernel ε y)
      ((-(Real.pi * Real.cos (Real.pi * x) / (10 * ε)) +
        (Real.sin (Real.pi * x) / (10 * ε)) ^ 2) * burgersInitKernel ε x) x := by
  have hsin := (((Real.hasDerivAt_sin (Real.pi * x)).comp x
    ((hasDerivAt_id' x).const_mul Real.pi)).div_const (10 * ε)).neg
  convert hsin.fun_mul (hasDerivAt_burgersInitKernel hε x) using 1
  · ext y; rfl
  · simp only [Function.comp_apply, Pi.neg_apply, mul_one]; ring

/-- Uniform bound `|burgersFourierCoeff ε n| ≤ 2` for `0 < ε` and all `n : ℕ`. -/
theorem abs_burgersFourierCoeff_le_two {ε : ℝ} (hε : 0 < ε) (n : ℕ) :
    |burgersFourierCoeff ε n| ≤ 2 := by
  rw [burgersFourierCoeff_def]
  have h1 : (1 : ℝ) * |(1 : ℝ) - 0| = 1 := by norm_num
  split_ifs with hn
  · have hnorm : ‖∫ x in (0 : ℝ)..1, burgersInitKernel ε x‖ ≤ 1 * |(1 : ℝ) - 0| :=
      intervalIntegral.norm_integral_le_of_norm_le_const fun x _ ↦ by
        rw [Real.norm_eq_abs, abs_of_pos (burgersInitKernel_pos ε x)]
        exact burgersInitKernel_le_one hε x
    rw [Real.norm_eq_abs, h1] at hnorm; linarith
  · have hnorm : ‖∫ x in (0 : ℝ)..1,
        burgersInitKernel ε x * Real.cos ((n : ℝ) * Real.pi * x)‖ ≤ 1 * |(1 : ℝ) - 0| :=
      intervalIntegral.norm_integral_le_of_norm_le_const fun x _ ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (burgersInitKernel_pos ε x)]
        exact (mul_le_mul (burgersInitKernel_le_one hε x)
          (Real.abs_cos_le_one ((n : ℝ) * Real.pi * x)) (abs_nonneg _) zero_le_one).trans_eq
          (mul_one 1)
    rw [Real.norm_eq_abs, h1] at hnorm
    rw [abs_mul, abs_of_nonneg (by norm_num)]; linarith

private lemma summable_div_pnat_sq (M : ℝ) : Summable (fun n : ℕ+ ↦ M / (n : ℝ) ^ 2) := by
  have h := ((Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)).mul_left M).congr
    fun n : ℕ ↦ by rw [mul_one_div]
  exact h.comp_injective PNat.coe_injective

/-- Decay bound `|burgersFourierCoeff ε n| ≤ C / n²` for `0 < ε` via double integration by
parts on `[0, 1]`. -/
theorem abs_burgersFourierCoeff_le_div_sq {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ+, |burgersFourierCoeff ε n| ≤ C / (n : ℝ) ^ 2 := by
  let M : ℝ := Real.pi / (10 * ε) + 1 / (10 * ε) ^ 2
  refine ⟨2 * M / Real.pi ^ 2, by positivity, fun n ↦ ?_⟩
  let ω : ℝ := (n : ℝ) * Real.pi
  have hω : ω ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr n.ne_zero) Real.pi_ne_zero
  let f : ℝ → ℝ := burgersInitKernel ε
  let f₁ : ℝ → ℝ := fun x ↦ -(Real.sin (Real.pi * x) / (10 * ε)) * f x
  let f₂ : ℝ → ℝ := fun x ↦
    (-(Real.pi * Real.cos (Real.pi * x) / (10 * ε)) +
      (Real.sin (Real.pi * x) / (10 * ε)) ^ 2) * f x
  have hc_f : Continuous f := continuous_burgersInitKernel ε
  have hc1 : Continuous f₁ :=
    (((Real.continuous_sin.comp (by fun_prop)).div_const _).neg).mul hc_f
  have hc2 : Continuous f₂ :=
    (((continuous_const.mul (Real.continuous_cos.comp (by fun_prop))).div_const _).neg.add
      (((Real.continuous_sin.comp (by fun_prop)).div_const _).pow 2)).mul hc_f
  have hibp1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := 0) (b := 1)
    (fun x _ ↦ hasDerivAt_burgersInitKernel hε.ne' x)
    (fun x _ ↦ show HasDerivAt (fun y ↦ Real.sin (ω * y) / ω) (Real.cos (ω * x)) x from by
      convert ((Real.hasDerivAt_sin (ω * x)).comp x ((hasDerivAt_id' x).const_mul ω)).div_const ω
        using 1
      · ext y; rfl
      · field_simp [hω])
    (hc1.intervalIntegrable 0 1) (Continuous.intervalIntegrable (by fun_prop) 0 1)
  have hsin1 : Real.sin (ω * 1) = 0 := by rw [mul_one]; exact Real.sin_nat_mul_pi (n : ℕ)
  rw [mul_zero, Real.sin_zero, zero_div, mul_zero, hsin1, zero_div, mul_zero, sub_self,
    zero_sub] at hibp1
  have hibp2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := 0) (b := 1)
    (fun x _ ↦ hasDerivAt_burgersInitKernel_dx hε.ne' x)
    (fun x _ ↦ show HasDerivAt (fun y ↦ -Real.cos (ω * y) / ω) (Real.sin (ω * x)) x from by
      convert (((Real.hasDerivAt_cos (ω * x)).comp x
        ((hasDerivAt_id' x).const_mul ω)).neg).div_const ω using 1
      · ext y; simp [neg_div]
      · field_simp [hω])
    (hc2.intervalIntegrable 0 1) (Continuous.intervalIntegrable (by fun_prop) 0 1)
  have hf1_0 : -(Real.sin (Real.pi * 0) / (10 * ε)) * f 0 = 0 := by simp
  have hf1_1 : -(Real.sin (Real.pi * 1) / (10 * ε)) * f 1 = 0 := by simp
  rw [hf1_1, zero_mul, hf1_0, zero_mul, sub_self, zero_sub] at hibp2
  have hp1 : (∫ x in (0 : ℝ)..1, f₁ x * (Real.sin (ω * x) / ω)) =
      ω⁻¹ * ∫ x in (0 : ℝ)..1, f₁ x * Real.sin (ω * x) := by
    rw [← intervalIntegral.integral_const_mul]; congr 1; ext x; ring
  have hp2 : (∫ x in (0 : ℝ)..1, f₂ x * (-Real.cos (ω * x) / ω)) =
      -(ω⁻¹ * ∫ x in (0 : ℝ)..1, f₂ x * Real.cos (ω * x)) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_neg]
    congr 1; ext x; ring
  have hid : (∫ x in (0 : ℝ)..1, f x * Real.cos (ω * x)) =
      -(ω ^ 2)⁻¹ * ∫ x in (0 : ℝ)..1, f₂ x * Real.cos (ω * x) := by
    rw [hibp1, hp1, hibp2, hp2]; ring
  have hnorm : |∫ x in (0 : ℝ)..1, f₂ x * Real.cos (ω * x)| ≤ M := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
      (f := fun x ↦ f₂ x * Real.cos (ω * x)) fun x _ ↦ by
        have hfx : |f x| ≤ 1 :=
          (abs_of_pos (burgersInitKernel_pos ε x)).trans_le (burgersInitKernel_le_one hε x)
        have h1 : Real.pi * |Real.cos (Real.pi * x)| / (10 * ε) ≤ Real.pi / (10 * ε) := by
          gcongr; simpa using mul_le_of_le_one_right Real.pi_pos.le (Real.abs_cos_le_one _)
        have h2 : (|Real.sin (Real.pi * x)| / (10 * ε)) ^ 2 ≤ 1 / (10 * ε) ^ 2 := by
          rw [div_pow]
          exact div_le_div_of_nonneg_right
            (pow_le_one₀ (abs_nonneg _) (Real.abs_sin_le_one (Real.pi * x)) (n := 2))
            (by positivity)
        have hf2_b : |f₂ x| ≤ M := by
          rw [show f₂ x = (-(Real.pi * Real.cos (Real.pi * x) / (10 * ε)) +
            (Real.sin (Real.pi * x) / (10 * ε)) ^ 2) * f x from rfl, abs_mul]
          refine (mul_le_mul (abs_add_le _ _) hfx (abs_nonneg _) (by positivity)).trans ?_
          rw [mul_one, abs_neg, abs_div, abs_mul, abs_of_pos Real.pi_pos,
            abs_of_pos (show (0 : ℝ) < 10 * ε by positivity), abs_pow, abs_div,
            abs_of_pos (show (0 : ℝ) < 10 * ε by positivity)]
          dsimp only [M]; linarith
        rw [Real.norm_eq_abs, abs_mul]
        exact (mul_le_mul hf2_b (Real.abs_cos_le_one _) (abs_nonneg _) (by positivity)).trans_eq
          (mul_one M)
    simpa [Real.norm_eq_abs] using h
  have hcoeff : burgersFourierCoeff ε n = 2 * ∫ x in (0 : ℝ)..1, f x * Real.cos (ω * x) := by
    simp [burgersFourierCoeff_apply, f, ω, n.ne_zero]
  rw [hcoeff, hid, abs_mul, abs_mul, abs_of_nonneg (by norm_num), abs_neg, abs_inv,
    abs_of_nonneg (sq_nonneg ω)]
  calc 2 * ((ω ^ 2)⁻¹ * |∫ x in (0 : ℝ)..1, f₂ x * Real.cos (ω * x)|)
      ≤ 2 * ((ω ^ 2)⁻¹ * M) := by gcongr
    _ = 2 * M / Real.pi ^ 2 / (n : ℝ) ^ 2 := by dsimp only [ω]; rw [mul_pow]; ring

/-- Absolute summability of the Fourier coefficients `burgersFourierCoeff ε n` (`n : ℕ+`). -/
theorem summable_abs_burgersFourierCoeff {ε : ℝ} (hε : 0 < ε) :
    Summable (fun n : ℕ+ ↦ |burgersFourierCoeff ε n|) := by
  obtain ⟨C, _, hC⟩ := abs_burgersFourierCoeff_le_div_sq hε
  exact (summable_div_pnat_sq C).of_nonneg_of_le (fun _ ↦ abs_nonneg _) hC

private lemma burgers_int_eq_two_mul_half {f : ℝ → ℝ} (heven : ∀ x, f (-x) = f x)
    (hc : Continuous f) : ∫ x in (-1 : ℝ)..1, f x = 2 * ∫ x in (0 : ℝ)..1, f x := by
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (-1) 0 (μ := volume)) (hc.intervalIntegrable 0 1 (μ := volume))
  have hneg : ∫ x in (-1 : ℝ)..0, f x = ∫ x in (0 : ℝ)..1, f x := by
    have h := intervalIntegral.integral_comp_neg f (a := (-1 : ℝ)) (b := 0)
    simp only [neg_zero, neg_neg] at h
    rw [← h]; congr 1; ext x; exact (heven x).symm
  rw [← hsplit, hneg]; ring

private lemma burgers_int_odd_eq_zero {f : ℝ → ℝ} (hodd : ∀ x, f (-x) = -f x) :
    ∫ x in (-1 : ℝ)..1, f x = 0 := by
  have h := intervalIntegral.integral_comp_neg f (a := (-1 : ℝ)) (b := 1)
  have h1 : ∫ x in (-1 : ℝ)..1, f (-x) = -∫ x in (-1 : ℝ)..1, f x := by
    simp_rw [hodd, intervalIntegral.integral_neg]
  rw [h, neg_neg] at h1; linarith

private lemma cos_int_mul_pi (k : ℤ) (y : ℝ) :
    Real.cos ((k : ℝ) * Real.pi * y) = Real.cos ((k.natAbs : ℝ) * Real.pi * y) := by
  rcases le_total 0 k with hk | hk
  · rw [← Int.natAbs_of_nonneg hk]; rfl
  · have h' : (k.natAbs : ℝ) = -(k : ℝ) := by
      rw [← Int.cast_natCast, Int.ofNat_natAbs_of_nonpos hk, Int.cast_neg]
    rw [h', show -(k : ℝ) * Real.pi * y = -((k : ℝ) * Real.pi * y) by ring, Real.cos_neg]

private def intSplitEquiv : Unit ⊕ (ℕ+ ⊕ ℕ+) ≃ ℤ where
  toFun | Sum.inl () => 0 | Sum.inr (Sum.inl n) => (n : ℤ) | Sum.inr (Sum.inr n) => -(n : ℤ)
  invFun
    | Int.ofNat 0 => Sum.inl ()
    | Int.ofNat (k + 1) => Sum.inr (Sum.inl ⟨k + 1, Nat.succ_pos k⟩)
    | Int.negSucc k => Sum.inr (Sum.inr ⟨k + 1, Nat.succ_pos k⟩)
  left_inv
    | Sum.inl () => rfl
    | Sum.inr (Sum.inl ⟨_ + 1, _⟩) => rfl
    | Sum.inr (Sum.inr ⟨k + 1, _⟩) => by
      change (match (-(↑(k + 1) : ℤ)) with
        | Int.ofNat 0 => Sum.inl ()
        | Int.ofNat (m + 1) => Sum.inr (Sum.inl ⟨m + 1, Nat.succ_pos m⟩)
        | Int.negSucc m => Sum.inr (Sum.inr ⟨m + 1, Nat.succ_pos m⟩) :
          Unit ⊕ (ℕ+ ⊕ ℕ+)) = _
      rw [show -(↑(k + 1) : ℤ) = Int.negSucc k by rfl]
  right_inv | Int.ofNat 0 => rfl | Int.ofNat (_ + 1) => rfl | Int.negSucc _ => rfl

/-- Initial identity `burgersHeatSeries ε x 0 = burgersInitKernel ε x` for all `0 < ε` and
`x : ℝ`, proved via Fourier inversion on `AddCircle 2`. -/
theorem burgersHeatSeries_zero {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    burgersHeatSeries ε x 0 = burgersInitKernel ε x := by
  let _ : Fact (0 < (2 : ℝ)) := ⟨by norm_num⟩
  have hg_per : Function.Periodic (fun y : ℝ ↦ (burgersInitKernel ε y : ℂ)) 2 := fun y ↦ by
    simp only [burgersInitKernel_periodic ε y]
  let G : C(AddCircle (2 : ℝ), ℂ) := ⟨hg_per.lift,
    continuous_coinduced_dom.mpr (Complex.continuous_ofReal.comp (continuous_burgersInitKernel ε))⟩
  have hcoeff : ∀ k : ℤ, fourierCoeff (⇑G) k =
      ((if k = 0 then burgersFourierCoeff ε 0
        else burgersFourierCoeff ε k.natAbs / 2 : ℝ) : ℂ) := by
    intro k
    change fourierCoeff (T := (2 : ℝ)) hg_per.lift k = _
    rw [fourierCoeff_eq_intervalIntegral hg_per.lift k (-1)]
    norm_num only
    have hfun : (fun y : ℝ ↦ (@fourier 2 (-k) y) • hg_per.lift (y : AddCircle (2 : ℝ))) =
        fun y : ℝ ↦
          ((burgersInitKernel ε y * Real.cos ((k : ℝ) * Real.pi * y) : ℝ) : ℂ) -
          Complex.I * ((burgersInitKernel ε y * Real.sin ((k : ℝ) * Real.pi * y) : ℝ) : ℂ) := by
      ext y
      rw [smul_eq_mul, hg_per.lift_coe y, fourier_coe_apply,
        show (2 * ↑Real.pi * Complex.I * ↑(-k) * ↑y / ↑(2 : ℝ) : ℂ) =
          ↑(-((k : ℝ) * Real.pi * y)) * Complex.I by push_cast; ring,
        Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
      push_cast; ring
    have hint_sub : (∫ y in (-1 : ℝ)..1,
          (@fourier 2 (-k) y) • hg_per.lift (y : AddCircle (2 : ℝ))) =
        (∫ y in (-1 : ℝ)..1,
          ((burgersInitKernel ε y * Real.cos ((k : ℝ) * Real.pi * y) : ℝ) : ℂ)) -
        (∫ y in (-1 : ℝ)..1,
          Complex.I * ((burgersInitKernel ε y * Real.sin ((k : ℝ) * Real.pi * y) : ℝ) : ℂ)) := by
      simp_rw [hfun]
      exact intervalIntegral.integral_sub
        ((Complex.continuous_ofReal.comp
          ((continuous_burgersInitKernel ε).mul (by fun_prop))).intervalIntegrable (-1) 1)
        ((continuous_const.mul (Complex.continuous_ofReal.comp
          ((continuous_burgersInitKernel ε).mul (by fun_prop)))).intervalIntegrable (-1) 1)
    have hodd : ∫ y in (-1 : ℝ)..1,
        burgersInitKernel ε y * Real.sin ((k : ℝ) * Real.pi * y) = 0 :=
      burgers_int_odd_eq_zero fun y ↦ by rw [burgersInitKernel_even, mul_neg, Real.sin_neg]; ring
    have heven : ∫ y in (-1 : ℝ)..1,
        burgersInitKernel ε y * Real.cos ((k : ℝ) * Real.pi * y) =
        2 * ∫ y in (0 : ℝ)..1, burgersInitKernel ε y * Real.cos ((k : ℝ) * Real.pi * y) :=
      burgers_int_eq_two_mul_half
        (fun y ↦ by rw [burgersInitKernel_even, mul_neg, Real.cos_neg])
        ((continuous_burgersInitKernel ε).mul (by fun_prop))
    rw [hint_sub, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal,
      hodd, Complex.ofReal_zero, mul_zero, sub_zero, heven]
    by_cases hk : k = 0
    · subst hk; simp [Complex.real_smul]
    · have hnat : k.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hk
      rw [show (fun y : ℝ ↦ burgersInitKernel ε y * Real.cos ((k : ℝ) * Real.pi * y)) =
        fun y : ℝ ↦ burgersInitKernel ε y * Real.cos ((k.natAbs : ℝ) * Real.pi * y) from
          funext fun y ↦ by rw [cos_int_mul_pi k y]]
      simp only [hk, ↓reduceIte, burgersFourierCoeff_apply, hnat, Complex.real_smul]
      push_cast; ring
  have hsum_abs : Summable (fun k : ℤ ↦ fourierCoeff (⇑G) k) := by
    have hs_nat : Summable (fun n : ℕ ↦ ‖fourierCoeff (⇑G) (n : ℤ)‖) := by
      refine (summable_nat_add_iff 1).mp ?_
      have hsucc : Summable (fun n : ℕ ↦ |burgersFourierCoeff ε (n + 1)| / 2) :=
        ((summable_abs_burgersFourierCoeff hε).comp_injective
          (fun _ _ h ↦ Nat.succ.inj (congrArg PNat.val h) :
            Function.Injective (fun n : ℕ ↦ (⟨n + 1, Nat.succ_pos n⟩ : ℕ+)))).div_const 2
      refine hsucc.congr fun n ↦ ?_
      have hk : ((n + 1 : ℕ) : ℤ) ≠ 0 := by omega
      rw [hcoeff ((n + 1 : ℕ) : ℤ), ite_eq_right_iff.mpr (fun h ↦ absurd h hk),
        Int.natAbs_natCast, Complex.norm_real, Real.norm_eq_abs, abs_div,
        abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact summable_int_iff_summable_nat_and_neg.mpr ⟨hs_nat.of_norm, (hs_nat.congr fun n ↦ by
      rw [hcoeff (n : ℤ), hcoeff (-(n : ℤ))]
      by_cases hn : n = 0
      · subst hn; simp
      · simp [hn, Int.natAbs_neg]).of_norm⟩
  have hre := Complex.reCLM.hasSum
    (has_pointwise_sum_fourier_series_of_summable hsum_abs (x : AddCircle (2 : ℝ)))
  rw [Complex.reCLM_apply, show G (x : AddCircle (2 : ℝ)) = (burgersInitKernel ε x : ℂ) from
    hg_per.lift_coe x, Complex.ofReal_re] at hre
  let term : ℤ → ℝ := fun k ↦ Complex.re (fourierCoeff (⇑G) k • fourier (T := (2 : ℝ)) k x)
  have hterm_val : ∀ k : ℤ, term k =
      if k = 0 then burgersFourierCoeff ε 0
      else (burgersFourierCoeff ε k.natAbs / 2) * Real.cos ((k.natAbs : ℝ) * Real.pi * x) := by
    intro k
    change Complex.re (fourierCoeff (⇑G) k • fourier (T := (2 : ℝ)) k x) = _
    rw [smul_eq_mul, hcoeff k, fourier_coe_apply,
      show (2 * ↑Real.pi * Complex.I * ↑k * ↑x / ↑(2 : ℝ) : ℂ) =
        ↑((k : ℝ) * Real.pi * x) * Complex.I by push_cast; ring, Complex.exp_mul_I]
    by_cases hk : k = 0
    · subst hk; simp
    · simp_rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk]
      rw [Complex.re_ofReal_mul, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero, sub_zero, mul_one, add_zero, cos_int_mul_pi k x]
  have hsum_pnat : Summable (fun n : ℕ+ ↦
      (burgersFourierCoeff ε n / 2) * Real.cos ((n : ℝ) * Real.pi * x)) :=
    ((summable_abs_burgersFourierCoeff hε).div_const 2).of_norm_bounded fun n ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)
  let S := ∑' n : ℕ+, (burgersFourierCoeff ε n / 2) * Real.cos ((n : ℝ) * Real.pi * x)
  have hsum_sum : HasSum (term ∘ intSplitEquiv) (burgersFourierCoeff ε 0 + (S + S)) := by
    have hcomp : term ∘ intSplitEquiv = fun z ↦ match z with
        | Sum.inl () => burgersFourierCoeff ε 0
        | Sum.inr (Sum.inl n) => (burgersFourierCoeff ε n / 2) * Real.cos ((n : ℝ) * Real.pi * x)
        | Sum.inr (Sum.inr n) => (burgersFourierCoeff ε n / 2) * Real.cos ((n : ℝ) * Real.pi * x)
        := by
      ext z; rcases z with ⟨⟩ | (n | n) <;> simp [intSplitEquiv, hterm_val, PNat.ne_zero]
    rw [hcomp]
    exact (hasSum_unique _).sum (hsum_pnat.hasSum.sum hsum_pnat.hasSum)
  have heq := hre.unique ((Equiv.hasSum_iff intSplitEquiv).mp hsum_sum)
  have hS2 : S + S = ∑' n : ℕ+, burgersFourierCoeff ε n *
      Real.exp (-((n : ℝ) ^ 2 * Real.pi ^ 2 * ε * 0)) * Real.cos ((n : ℝ) * Real.pi * x) := by
    dsimp [S]; rw [← two_mul, ← tsum_mul_left]
    congr 1; ext n; simp [mul_zero, Real.exp_zero]; ring
  rw [burgersHeatSeries_apply, ← hS2, ← heq]

end InitKernelAndCoefficients

section ContinuityAndDerivatives

/-- Spatial `2`-periodicity of `burgersHeatSeries ε · t` for all `ε, t : ℝ`. -/
theorem burgersHeatSeries_periodic (ε t : ℝ) :
    Function.Periodic (fun x ↦ burgersHeatSeries ε x t) 2 := by
  intro x
  simp only [burgersHeatSeries_apply]
  congr 1; congr 1; ext n
  rw [show (n : ℝ) * Real.pi * (x + 2) = (n : ℝ) * Real.pi * x + (n : ℕ) * (2 * Real.pi) by
    ring, Real.cos_add_nat_mul_two_pi]

/-- Joint continuity of `burgersHeatSeries ε` on `ℝ × [0, ∞)` for `0 < ε`. -/
theorem burgersHeatSeries_continuousOn {ε : ℝ} (hε : 0 < ε) :
    ContinuousOn (fun p : ℝ × ℝ ↦ burgersHeatSeries ε p.1 p.2)
      (Set.univ ×ˢ Set.Ici (0 : ℝ)) := by
  have hu : TendstoUniformlyOn
      (fun (s : Finset ℕ+) (p : ℝ × ℝ) ↦ ∑ n ∈ s, burgersFourierCoeff ε n *
        Real.exp (-((n : ℝ) ^ 2 * Real.pi ^ 2 * ε * p.2)) * Real.cos ((n : ℝ) * Real.pi * p.1))
      (fun p : ℝ × ℝ ↦ ∑' n : ℕ+, burgersFourierCoeff ε n *
        Real.exp (-((n : ℝ) ^ 2 * Real.pi ^ 2 * ε * p.2)) * Real.cos ((n : ℝ) * Real.pi * p.1))
      Filter.atTop (Set.univ ×ˢ Set.Ici (0 : ℝ)) := by
    refine tendstoUniformlyOn_tsum (summable_abs_burgersFourierCoeff hε) fun n p hp ↦ ?_
    have hexp : Real.exp (-((n : ℝ) ^ 2 * Real.pi ^ 2 * ε * p.2)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (by positivity) hp.2))
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc |burgersFourierCoeff ε n| * Real.exp (-((n : ℝ) ^ 2 * Real.pi ^ 2 * ε * p.2)) *
          |Real.cos ((n : ℝ) * Real.pi * p.1)|
        ≤ |burgersFourierCoeff ε n| * 1 * 1 := by gcongr; exact Real.abs_cos_le_one _
      _ = |burgersFourierCoeff ε n| := by ring
  have hsum : ContinuousOn (fun p : ℝ × ℝ ↦ ∑' n : ℕ+, burgersFourierCoeff ε n *
      Real.exp (-((n : ℝ) ^ 2 * Real.pi ^ 2 * ε * p.2)) * Real.cos ((n : ℝ) * Real.pi * p.1))
      (Set.univ ×ˢ Set.Ici (0 : ℝ)) :=
    hu.continuousOn (Filter.Eventually.of_forall fun (s : Finset ℕ+) ↦
      Continuous.continuousOn (by fun_prop)).frequently
  exact (continuousOn_const.add hsum).congr fun p _ ↦ (burgersHeatSeries_apply ε p.1 p.2).symm

private lemma burgers_mode_bound {ε t₀ : ℝ} (hε : 0 < ε) (ht₀ : 0 < t₀) (k : ℕ) (hk : k ≤ 4) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (n : ℕ+) (s : ℝ), t₀ / 2 < s →
      (n : ℝ) ^ k * |burgersFourierCoeff ε n| *
        Real.exp (-((n : ℝ) ^ 2 * Real.pi ^ 2 * ε * s)) ≤ M / (n : ℝ) ^ 2 := by
  let c : ℝ := Real.pi ^ 2 * ε * (t₀ / 2)
  have hc : 0 < c := by positivity
  refine ⟨12 / c ^ 3, by positivity, fun n s hs ↦ ?_⟩
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr n.pos
  have hk4 : (n : ℝ) ^ k ≤ (n : ℝ) ^ 4 := pow_le_pow_right₀ hn1 hk
  have hpow := Real.pow_div_factorial_le_exp ((n : ℝ) ^ 2 * c) (by positivity) 3
  have hpow' : ((n : ℝ) ^ 2 * c) ^ 3 / ↑(Nat.factorial 3) = (n : ℝ) ^ 6 * c ^ 3 / 6 := by
    norm_num [Nat.factorial]; ring
  rw [hpow'] at hpow
  have hexp_le : Real.exp ((n : ℝ) ^ 2 * c) ≤ Real.exp ((n : ℝ) ^ 2 * Real.pi ^ 2 * ε * s) := by
    rw [Real.exp_le_exp]
    have : 0 ≤ (n : ℝ) ^ 2 * Real.pi ^ 2 * ε := by positivity
    dsimp only [c]; nlinarith
  have h6 : (n : ℝ) ^ 6 * c ^ 3 / 6 ≤ Real.exp ((n : ℝ) ^ 2 * Real.pi ^ 2 * ε * s) :=
    hpow.trans hexp_le
  have hexp_b : (n : ℝ) ^ 6 * Real.exp (-((n : ℝ) ^ 2 * Real.pi ^ 2 * ε * s)) ≤ 6 / c ^ 3 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
    nlinarith [pow_pos hc 3]
  have hcoeff := abs_burgersFourierCoeff_le_two hε n
  calc (n : ℝ) ^ k * |burgersFourierCoeff ε n| *
        Real.exp (-((n : ℝ) ^ 2 * Real.pi ^ 2 * ε * s))
      ≤ (n : ℝ) ^ 4 * 2 * Real.exp (-((n : ℝ) ^ 2 * Real.pi ^ 2 * ε * s)) := by gcongr
    _ = 2 * ((n : ℝ) ^ 6 * Real.exp (-((n : ℝ) ^ 2 * Real.pi ^ 2 * ε * s))) / (n : ℝ) ^ 2 := by
          have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.ne_zero
          field_simp [hn0]
    _ ≤ 2 * (6 / c ^ 3) / (n : ℝ) ^ 2 := by gcongr
    _ = 12 / c ^ 3 / (n : ℝ) ^ 2 := by ring

private lemma hasDerivAt_tsum_cos_mode (a : ℕ+ → ℝ)
    (ha : ∃ M : ℝ, 0 ≤ M ∧ ∀ n : ℕ+, (n : ℝ) * |a n| ≤ M / (n : ℝ) ^ 2) (x : ℝ) :
    HasDerivAt (fun y ↦ ∑' n : ℕ+, a n * Real.cos ((n : ℝ) * Real.pi * y))
      (-Real.pi * ∑' n : ℕ+, a n * (n : ℝ) * Real.sin ((n : ℝ) * Real.pi * x)) x := by
  obtain ⟨M, _, hM⟩ := ha
  have hd : ∀ (n : ℕ+) (y : ℝ), HasDerivAt (fun z ↦ a n * Real.cos ((n : ℝ) * Real.pi * z))
      (-Real.pi * (a n * (n : ℝ) * Real.sin ((n : ℝ) * Real.pi * y))) y := fun n y ↦ by
    have h := ((Real.hasDerivAt_cos ((n : ℝ) * Real.pi * y)).comp y
      ((hasDerivAt_id' y).const_mul ((n : ℝ) * Real.pi))).const_mul (a n)
    convert h using 1
    · ext z; rfl
    · ring
  have hb : ∀ (n : ℕ+) (y : ℝ),
      ‖-Real.pi * (a n * (n : ℝ) * Real.sin ((n : ℝ) * Real.pi * y))‖ ≤
        (Real.pi * M) / (n : ℝ) ^ 2 := fun n y ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos Real.pi_pos, abs_mul, abs_mul,
      show |(n : ℝ)| = (n : ℝ) from abs_of_pos (Nat.cast_pos.mpr n.pos)]
    calc Real.pi * (|a n| * (n : ℝ) * |Real.sin ((n : ℝ) * Real.pi * y)|)
        ≤ Real.pi * (|a n| * (n : ℝ) * 1) := by gcongr; exact Real.abs_sin_le_one _
      _ = Real.pi * ((n : ℝ) * |a n|) := by ring
      _ ≤ Real.pi * (M / (n : ℝ) ^ 2) := by gcongr; exact hM n
      _ = (Real.pi * M) / (n : ℝ) ^ 2 := by ring
  have hs0 : Summable (fun n : ℕ+ ↦ a n * Real.cos ((n : ℝ) * Real.pi * 0)) :=
    (summable_div_pnat_sq M).of_norm_bounded fun n ↦ by
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr n.pos
      rw [Real.norm_eq_abs, mul_zero, Real.cos_zero, mul_one]
      exact (le_mul_of_one_le_left (abs_nonneg _) hn1).trans (hM n)
  have hts := hasDerivAt_tsum (summable_div_pnat_sq (Real.pi * M)) hd hb hs0 x
  rwa [tsum_mul_left] at hts

private lemma hasDerivAt_tsum_sin_mode (a : ℕ+ → ℝ)
    (ha : ∃ M : ℝ, 0 ≤ M ∧ ∀ n : ℕ+, (n : ℝ) * |a n| ≤ M / (n : ℝ) ^ 2) (x : ℝ) :
    HasDerivAt (fun y ↦ ∑' n : ℕ+, a n * Real.sin ((n : ℝ) * Real.pi * y))
      (Real.pi * ∑' n : ℕ+, a n * (n : ℝ) * Real.cos ((n : ℝ) * Real.pi * x)) x := by
  obtain ⟨M, _, hM⟩ := ha
  have hd : ∀ (n : ℕ+) (y : ℝ), HasDerivAt (fun z ↦ a n * Real.sin ((n : ℝ) * Real.pi * z))
      (Real.pi * (a n * (n : ℝ) * Real.cos ((n : ℝ) * Real.pi * y))) y := fun n y ↦ by
    have h := ((Real.hasDerivAt_sin ((n : ℝ) * Real.pi * y)).comp y
      ((hasDerivAt_id' y).const_mul ((n : ℝ) * Real.pi))).const_mul (a n)
    convert h using 1
    · ext z; rfl
    · ring
  have hb : ∀ (n : ℕ+) (y : ℝ),
      ‖Real.pi * (a n * (n : ℝ) * Real.cos ((n : ℝ) * Real.pi * y))‖ ≤
        (Real.pi * M) / (n : ℝ) ^ 2 := fun n y ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos Real.pi_pos, abs_mul, abs_mul,
      show |(n : ℝ)| = (n : ℝ) from abs_of_pos (Nat.cast_pos.mpr n.pos)]
    calc Real.pi * (|a n| * (n : ℝ) * |Real.cos ((n : ℝ) * Real.pi * y)|)
        ≤ Real.pi * (|a n| * (n : ℝ) * 1) := by gcongr; exact Real.abs_cos_le_one _
      _ = Real.pi * ((n : ℝ) * |a n|) := by ring
      _ ≤ Real.pi * (M / (n : ℝ) ^ 2) := by gcongr; exact hM n
      _ = (Real.pi * M) / (n : ℝ) ^ 2 := by ring
  have hs0 : Summable (fun n : ℕ+ ↦ a n * Real.sin ((n : ℝ) * Real.pi * 0)) := by
    simp [summable_zero]
  have hts := hasDerivAt_tsum (summable_div_pnat_sq (Real.pi * M)) hd hb hs0 x
  rwa [tsum_mul_left] at hts

private lemma hasDerivAt_tsum_heat_t {ε t₀ : ℝ} (hε : 0 < ε) (ht₀ : 0 < t₀) (b : ℕ+ → ℝ)
    (k : ℕ) (hk : k ≤ 2) (hb : ∀ n : ℕ+, |b n| ≤ (n : ℝ) ^ k * |burgersFourierCoeff ε n|) :
    HasDerivAt
      (fun s ↦ ∑' n : ℕ+, b n * Real.exp (-((n : ℝ) ^ 2 * Real.pi ^ 2 * ε * s)))
      (-(ε * Real.pi ^ 2) * ∑' n : ℕ+,
        b n * Real.exp (-((n : ℝ) ^ 2 * Real.pi ^ 2 * ε * t₀)) * (n : ℝ) ^ 2) t₀ := by
  obtain ⟨M, _, hM⟩ := burgers_mode_bound hε ht₀ (k + 2) (by omega)
  obtain ⟨M0, _, hM0⟩ := burgers_mode_bound hε ht₀ k (by omega)
  have hd : ∀ n : ℕ+, ∀ s ∈ Set.Ioi (t₀ / 2),
      HasDerivAt (fun r ↦ b n * Real.exp (-((n : ℝ) ^ 2 * Real.pi ^ 2 * ε * r)))
        (-(ε * Real.pi ^ 2) *
          (b n * Real.exp (-((n : ℝ) ^ 2 * Real.pi ^ 2 * ε * s)) * (n : ℝ) ^ 2)) s :=
    fun n s _ ↦ by
      have hlin : HasDerivAt (fun r ↦ -((n : ℝ) ^ 2 * Real.pi ^ 2 * ε * r))
          (-((n : ℝ) ^ 2 * Real.pi ^ 2 * ε)) s := by
        convert (hasDerivAt_id' s).const_mul (-((n : ℝ) ^ 2 * Real.pi ^ 2 * ε)) using 1
        · ext r; ring
        · ring
      convert (hlin.exp).const_mul (b n) using 1; ring
  have hbd : ∀ n : ℕ+, ∀ s ∈ Set.Ioi (t₀ / 2),
      ‖-(ε * Real.pi ^ 2) *
        (b n * Real.exp (-((n : ℝ) ^ 2 * Real.pi ^ 2 * ε * s)) * (n : ℝ) ^ 2)‖ ≤
        (ε * Real.pi ^ 2 * M) / (n : ℝ) ^ 2 := fun n s hs ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos (by positivity : 0 < ε * Real.pi ^ 2),
      abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
      show |(n : ℝ) ^ 2| = (n : ℝ) ^ 2 from abs_of_nonneg (sq_nonneg _)]
    calc ε * Real.pi ^ 2 * (|b n| * Real.exp (-((n : ℝ) ^ 2 * Real.pi ^ 2 * ε * s)) *
          (n : ℝ) ^ 2)
        ≤ ε * Real.pi ^ 2 * (((n : ℝ) ^ k * |burgersFourierCoeff ε n|) *
          Real.exp (-((n : ℝ) ^ 2 * Real.pi ^ 2 * ε * s)) * (n : ℝ) ^ 2) := by
          gcongr; exact hb n
      _ = ε * Real.pi ^ 2 * ((n : ℝ) ^ (k + 2) * |burgersFourierCoeff ε n| *
          Real.exp (-((n : ℝ) ^ 2 * Real.pi ^ 2 * ε * s))) := by rw [pow_add]; ring
      _ ≤ ε * Real.pi ^ 2 * (M / (n : ℝ) ^ 2) := by gcongr; exact hM n s hs
      _ = (ε * Real.pi ^ 2 * M) / (n : ℝ) ^ 2 := by ring
  have hs0 : Summable (fun n : ℕ+ ↦ b n * Real.exp (-((n : ℝ) ^ 2 * Real.pi ^ 2 * ε * t₀))) :=
    (summable_div_pnat_sq M0).of_norm_bounded fun n ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      calc |b n| * Real.exp (-((n : ℝ) ^ 2 * Real.pi ^ 2 * ε * t₀))
          ≤ (n : ℝ) ^ k * |burgersFourierCoeff ε n| *
            Real.exp (-((n : ℝ) ^ 2 * Real.pi ^ 2 * ε * t₀)) := by gcongr; exact hb n
        _ ≤ M0 / (n : ℝ) ^ 2 := hM0 n t₀ (half_lt_self ht₀)
  have hts := hasDerivAt_tsum_of_isPreconnected (summable_div_pnat_sq _) isOpen_Ioi
    isPreconnected_Ioi hd hbd (half_lt_self ht₀) hs0 (half_lt_self ht₀)
  rwa [tsum_mul_left] at hts

/-- First spatial derivative of `burgersHeatSeries` for `0 < ε` and `0 < t`. -/
theorem hasDerivAt_burgersHeatSeries_x {ε t : ℝ} (hε : 0 < ε) (ht : 0 < t) (x : ℝ) :
    HasDerivAt (fun y ↦ burgersHeatSeries ε y t) (burgersHeatSeriesDx ε x t) x := by
  obtain ⟨M, hM0, hM⟩ := burgers_mode_bound hε ht 1 (by omega)
  have h := (hasDerivAt_tsum_cos_mode
    (fun n ↦ burgersFourierCoeff ε n * Real.exp (-((n : ℝ) ^ 2 * Real.pi ^ 2 * ε * t)))
    ⟨M, hM0, fun n ↦ by
      rw [abs_mul, abs_of_pos (Real.exp_pos _), ← mul_assoc]
      simpa only [pow_one] using hM n t (half_lt_self ht)⟩ x).const_add (burgersFourierCoeff ε 0)
  convert h using 1
  · ext y; exact burgersHeatSeries_apply ε y t
  · rw [burgersHeatSeriesDx_apply]

/-- Second spatial derivative of `burgersHeatSeries` for `0 < ε` and `0 < t`. -/
theorem hasDerivAt_burgersHeatSeriesDx_x {ε t : ℝ} (hε : 0 < ε) (ht : 0 < t) (x : ℝ) :
    HasDerivAt (fun y ↦ burgersHeatSeriesDx ε y t) (burgersHeatSeriesDxx ε x t) x := by
  obtain ⟨M, hM0, hM⟩ := burgers_mode_bound hε ht 2 (by omega)
  have h := (hasDerivAt_tsum_sin_mode
    (fun n ↦ burgersFourierCoeff ε n * Real.exp (-((n : ℝ) ^ 2 * Real.pi ^ 2 * ε * t)) *
      (n : ℝ))
    ⟨M, hM0, fun n ↦ by
      rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
        show |(n : ℝ)| = (n : ℝ) from abs_of_pos (Nat.cast_pos.mpr n.pos)]
      calc (n : ℝ) * (|burgersFourierCoeff ε n| *
            Real.exp (-((n : ℝ) ^ 2 * Real.pi ^ 2 * ε * t)) * (n : ℝ))
          = (n : ℝ) ^ 2 * |burgersFourierCoeff ε n| *
            Real.exp (-((n : ℝ) ^ 2 * Real.pi ^ 2 * ε * t)) := by ring
        _ ≤ M / (n : ℝ) ^ 2 := hM n t (half_lt_self ht)⟩ x).const_mul (-Real.pi)
  convert h using 1
  · ext y; rw [burgersHeatSeriesDx_apply]
  · rw [burgersHeatSeriesDxx_apply, ← mul_assoc]
    congr 1
    · ring
    · congr 1; ext n; ring

/-- Third spatial derivative of `burgersHeatSeries` for `0 < ε` and `0 < t`. -/
theorem hasDerivAt_burgersHeatSeriesDxx_x {ε t : ℝ} (hε : 0 < ε) (ht : 0 < t) (x : ℝ) :
    HasDerivAt (fun y ↦ burgersHeatSeriesDxx ε y t) (burgersHeatSeriesDxxx ε x t) x := by
  obtain ⟨M, hM0, hM⟩ := burgers_mode_bound hε ht 3 (by omega)
  have h := (hasDerivAt_tsum_cos_mode
    (fun n ↦ burgersFourierCoeff ε n * Real.exp (-((n : ℝ) ^ 2 * Real.pi ^ 2 * ε * t)) *
      (n : ℝ) ^ 2)
    ⟨M, hM0, fun n ↦ by
      rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
        show |(n : ℝ) ^ 2| = (n : ℝ) ^ 2 from abs_of_nonneg (sq_nonneg _)]
      calc (n : ℝ) * (|burgersFourierCoeff ε n| *
            Real.exp (-((n : ℝ) ^ 2 * Real.pi ^ 2 * ε * t)) * (n : ℝ) ^ 2)
          = (n : ℝ) ^ 3 * |burgersFourierCoeff ε n| *
            Real.exp (-((n : ℝ) ^ 2 * Real.pi ^ 2 * ε * t)) := by ring
        _ ≤ M / (n : ℝ) ^ 2 := hM n t (half_lt_self ht)⟩ x).const_mul (-(Real.pi ^ 2))
  convert h using 1
  · ext y; rw [burgersHeatSeriesDxx_apply]
  · rw [burgersHeatSeriesDxxx_apply, ← mul_assoc]
    congr 1
    · ring
    · congr 1; ext n; ring

/-- Time derivative of `burgersHeatSeries` equals `ε * burgersHeatSeriesDxx` for `0 < ε, t₀`. -/
theorem hasDerivAt_burgersHeatSeries_t {ε t₀ : ℝ} (hε : 0 < ε) (ht₀ : 0 < t₀) (x : ℝ) :
    HasDerivAt (fun s ↦ burgersHeatSeries ε x s)
      (ε * burgersHeatSeriesDxx ε x t₀) t₀ := by
  have h := (hasDerivAt_tsum_heat_t hε ht₀
    (fun n ↦ burgersFourierCoeff ε n * Real.cos ((n : ℝ) * Real.pi * x)) 0 (by omega)
    fun n ↦ by
      rw [pow_zero, one_mul, abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).const_add
    (burgersFourierCoeff ε 0)
  convert h using 1
  · ext s; rw [burgersHeatSeries_apply]; congr 1; congr 1; ext n; ring
  · rw [burgersHeatSeriesDxx_apply, ← mul_assoc]
    congr 1
    · ring
    · congr 1; ext n; ring

/-- Time derivative of `burgersHeatSeriesDx` equals `ε * burgersHeatSeriesDxxx` for
`0 < ε, t₀`. -/
theorem hasDerivAt_burgersHeatSeriesDx_t {ε t₀ : ℝ} (hε : 0 < ε) (ht₀ : 0 < t₀) (x : ℝ) :
    HasDerivAt (fun s ↦ burgersHeatSeriesDx ε x s)
      (ε * burgersHeatSeriesDxxx ε x t₀) t₀ := by
  have h := (hasDerivAt_tsum_heat_t hε ht₀
    (fun n ↦ burgersFourierCoeff ε n * (n : ℝ) * Real.sin ((n : ℝ) * Real.pi * x)) 1 (by omega)
    fun n ↦ by
      rw [pow_one, abs_mul, abs_mul,
        show |(n : ℝ)| = (n : ℝ) from abs_of_pos (Nat.cast_pos.mpr n.pos)]
      calc |burgersFourierCoeff ε n| * (n : ℝ) * |Real.sin ((n : ℝ) * Real.pi * x)|
          ≤ |burgersFourierCoeff ε n| * (n : ℝ) * 1 := by gcongr; exact Real.abs_sin_le_one _
        _ = (n : ℝ) * |burgersFourierCoeff ε n| := by ring).const_mul (-Real.pi)
  convert h using 1
  · ext s; rw [burgersHeatSeriesDx_apply]; congr 1; congr 1; ext n; ring
  · rw [burgersHeatSeriesDxxx_apply, ← mul_assoc, ← mul_assoc]
    congr 1
    · ring
    · congr 1; ext n; ring

end ContinuityAndDerivatives

section MinimumPrinciple

private lemma second_deriv_nonneg_of_isMin {f f' : ℝ → ℝ} {x₀ f'' : ℝ}
    (hmin : ∀ y : ℝ, f x₀ ≤ f y)
    (hf' : ∀ y : ℝ, HasDerivAt f (f' y) y)
    (hf'' : HasDerivAt f' f'' x₀) :
    0 ≤ f'' := by
  have hloc : IsLocalMin f x₀ := Filter.Eventually.of_forall hmin
  have hf'0 : f' x₀ = 0 := hloc.hasDerivAt_eq_zero (hf' x₀)
  have hf_cont : Continuous f := Differentiable.continuous fun y ↦ (hf' y).differentiableAt
  have hex : ∀ n : ℕ, ∃ c ∈ Set.Ioo x₀ (x₀ + 1 / ((n : ℝ) + 1)),
      f' c = (f (x₀ + 1 / ((n : ℝ) + 1)) - f x₀) / (x₀ + 1 / ((n : ℝ) + 1) - x₀) := fun n ↦
    exists_hasDerivAt_eq_slope f f' (lt_add_of_pos_right x₀ (by positivity))
      hf_cont.continuousOn (fun y _ ↦ hf' y)
  let c : ℕ → ℝ := fun n ↦ Classical.choose (hex n)
  have hc_mem : ∀ n : ℕ, c n ∈ Set.Ioo x₀ (x₀ + 1 / ((n : ℝ) + 1)) :=
    fun n ↦ (Classical.choose_spec (hex n)).1
  have hc_eq : ∀ n : ℕ, f' (c n) =
      (f (x₀ + 1 / ((n : ℝ) + 1)) - f x₀) / (x₀ + 1 / ((n : ℝ) + 1) - x₀) :=
    fun n ↦ (Classical.choose_spec (hex n)).2
  have hc_tend : Filter.Tendsto c Filter.atTop (𝓝[≠] x₀) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Filter.Eventually.of_forall fun n ↦ (hc_mem n).1.ne'⟩
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using (tendsto_const_nhds (x := x₀)).add tendsto_one_div_add_atTop_nhds_zero_nat)
      (fun n ↦ (hc_mem n).1.le) (fun n ↦ (hc_mem n).2.le)
  have hslope_nn : ∀ n, 0 ≤ slope f' x₀ (c n) := fun n ↦ by
    rw [slope_def_field, hf'0, sub_zero, hc_eq n]
    exact div_nonneg
      (div_nonneg (sub_nonneg.mpr (hmin _))
        (sub_nonneg.mpr (lt_add_of_pos_right x₀ (by positivity)).le))
      (sub_pos.mpr (hc_mem n).1).le
  exact ge_of_tendsto ((hasDerivAt_iff_tendsto_slope.mp hf'').comp hc_tend)
    (Filter.Eventually.of_forall hslope_nn)

/-- Parabolic minimum principle: `burgersHeatSeries ε x t ≥ exp (-2 / (10 * π * ε))` for all
`0 < ε`, `0 ≤ t`, and `x : ℝ`. -/
theorem burgersHeatSeries_ge_init_min {ε : ℝ} (hε : 0 < ε) {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    Real.exp (-2 / (10 * Real.pi * ε)) ≤ burgersHeatSeries ε x t := by
  rcases ht.eq_or_lt with rfl | ht_pos
  · rw [burgersHeatSeries_zero hε x]; exact burgersInitKernel_ge_exp hε x
  by_contra hlt
  push Not at hlt
  let m : ℝ := Real.exp (-2 / (10 * Real.pi * ε))
  let δ : ℝ := (m - burgersHeatSeries ε x t) / (2 * t)
  have hδ : 0 < δ := div_pos (sub_pos.mpr hlt) (by positivity)
  let K : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) 2 ×ˢ Set.Icc (0 : ℝ) t
  let w : ℝ × ℝ → ℝ := fun p ↦ burgersHeatSeries ε p.1 p.2 + δ * p.2
  have hw_cont : ContinuousOn w K := by
    have hsub : K ⊆ Set.univ ×ˢ Set.Ici (0 : ℝ) :=
      Set.prod_mono (Set.subset_univ _) fun _ hs ↦ hs.1
    exact ((burgersHeatSeries_continuousOn hε).mono hsub).add
      (continuousOn_const.mul continuousOn_snd)
  obtain ⟨⟨x₀, t₀⟩, hp₀, hmin⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMinOn
    ⟨(0, 0), by simp [ht_pos.le]⟩ hw_cont
  have ht₀_le : ¬ 0 < t₀ := by
    intro ht₀
    have hsp_min : ∀ y : ℝ, burgersHeatSeries ε x₀ t₀ ≤ burgersHeatSeries ε y t₀ := by
      intro y
      obtain ⟨y', hy', hy_eq⟩ := (burgersHeatSeries_periodic ε t₀).exists_mem_Ico₀
        (by norm_num : (0 : ℝ) < 2) y
      have hle : w (x₀, t₀) ≤ w (y', t₀) :=
        hmin ⟨⟨hy'.1, hy'.2.le⟩, hp₀.2⟩
      simp only [w, ← hy_eq] at hle
      linarith
    have hdxx : 0 ≤ burgersHeatSeriesDxx ε x₀ t₀ :=
      second_deriv_nonneg_of_isMin hsp_min (hasDerivAt_burgersHeatSeries_x hε ht₀)
        (hasDerivAt_burgersHeatSeriesDx_x hε ht₀ x₀)
    have hwt : HasDerivAt (fun s ↦ w (x₀, s)) (ε * burgersHeatSeriesDxx ε x₀ t₀ + δ) t₀ :=
      (hasDerivAt_burgersHeatSeries_t hε ht₀ x₀).add
        (by simpa using (hasDerivAt_id' t₀).const_mul δ)
    let s : ℕ → ℝ := fun n ↦ t₀ - (t₀ / 2) * (1 / ((n : ℝ) + 1))
    have hs_mem : ∀ n, s n ∈ Set.Icc (0 : ℝ) t := fun n ↦ by
      have h0 : 0 < 1 / ((n : ℝ) + 1) := by positivity
      have h1 : 1 / ((n : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
      exact ⟨by dsimp [s]; nlinarith, by dsimp [s]; linarith [hp₀.2.2, mul_pos (half_pos ht₀) h0]⟩
    have hs_lt : ∀ n, s n < t₀ := fun n ↦ by
      have : 0 < (t₀ / 2) * (1 / ((n : ℝ) + 1)) := by positivity
      dsimp [s]; linarith
    have hs_tend : Filter.Tendsto s Filter.atTop (𝓝[≠] t₀) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, Filter.Eventually.of_forall fun n ↦ (hs_lt n).ne⟩
      dsimp only [s]
      simpa using (tendsto_const_nhds (x := t₀)).sub
        ((tendsto_const_nhds (x := t₀ / 2)).mul tendsto_one_div_add_atTop_nhds_zero_nat)
    have hslope_le : ∀ n, slope (fun r ↦ w (x₀, r)) t₀ (s n) ≤ 0 := fun n ↦ by
      rw [slope_def_field]
      exact div_nonpos_of_nonneg_of_nonpos
        (sub_nonneg.mpr (hmin ⟨hp₀.1, hs_mem n⟩)) (sub_neg.mpr (hs_lt n)).le
    have hwt_le : ε * burgersHeatSeriesDxx ε x₀ t₀ + δ ≤ 0 :=
      le_of_tendsto ((hasDerivAt_iff_tendsto_slope.mp hwt).comp hs_tend)
        (Filter.Eventually.of_forall hslope_le)
    linarith [mul_nonneg hε.le hdxx]
  have ht₀_eq : t₀ = 0 := le_antisymm (not_lt.mp ht₀_le) hp₀.2.1
  obtain ⟨x', hx', hx_eq⟩ := (burgersHeatSeries_periodic ε t).exists_mem_Ico₀
    (by norm_num : (0 : ℝ) < 2) x
  have hle_end : w (x₀, t₀) ≤ w (x', t) := hmin ⟨⟨hx'.1, hx'.2.le⟩, ht_pos.le, le_rfl⟩
  simp only [w, ht₀_eq, mul_zero, add_zero, burgersHeatSeries_zero hε x₀, ← hx_eq] at hle_end
  have hinit : m ≤ burgersInitKernel ε x₀ := burgersInitKernel_ge_exp hε x₀
  have hfinal : burgersHeatSeries ε x t + δ * t = (burgersHeatSeries ε x t + m) / 2 := by
    dsimp [δ]; field_simp [ht_pos.ne']; ring
  linarith

/-- Strict positivity `0 < burgersHeatSeries ε x t` for all `0 < ε`, `0 ≤ t`, and `x : ℝ`. -/
theorem burgersHeatSeries_pos {ε : ℝ} (hε : 0 < ε) {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    0 < burgersHeatSeries ε x t :=
  (Real.exp_pos _).trans_le (burgersHeatSeries_ge_init_min hε ht x)

end MinimumPrinciple

section MainExample9Theorems

private lemma burgersExactSol_coleHopf_aux {ε x t : ℝ} (hε : 0 < ε) (ht : 0 < t) :
    (deriv (fun s ↦ burgersExactSol ε x s) t +
      burgersExactSol ε x t * deriv (fun y ↦ burgersExactSol ε y t) x =
      ε * deriv (fun y ↦ deriv (fun z ↦ burgersExactSol ε z t) y) x) ∧
    (deriv (fun s ↦ burgersExactSol ε x s) t +
      deriv (fun y ↦ burgersExactSol ε y t ^ 2 / 2) x =
      ε * deriv (fun y ↦ deriv (fun z ↦ burgersExactSol ε z t) y) x) := by
  have hpos : ∀ y, burgersHeatSeries ε y t ≠ 0 := fun y ↦ (burgersHeatSeries_pos hε ht.le y).ne'
  have hxt : HasDerivAt (fun s ↦ deriv (fun z ↦ burgersHeatSeries ε z s) x)
      (ε * burgersHeatSeriesDxxx ε x t) t := by
    refine (hasDerivAt_burgersHeatSeriesDx_t hε ht x).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioi.mem_nhds ht] with s hs
    exact (hasDerivAt_burgersHeatSeries_x hε hs x).deriv
  have hch := hasDerivAt_coleHopfVelocity_pde hpos
    (hasDerivAt_burgersHeatSeries_x hε ht) (hasDerivAt_burgersHeatSeriesDx_x hε ht)
    (hasDerivAt_burgersHeatSeriesDxx_x hε ht x) (hasDerivAt_burgersHeatSeries_t hε ht x)
    hxt rfl rfl
  simp only [← burgersExactSol_apply] at hch
  exact ⟨hch.2.2.1, hch.2.2.2⟩

/-- Equality between `burgersExactSol` and the paper's explicit Cole–Hopf Fourier series
(`ELRKFV_paper.tex:1149`) for `0 < ε` and `0 < t`. -/
theorem burgersExactSol_eq_paper_series {ε x t : ℝ} (hε : 0 < ε) (ht : 0 < t) :
    burgersExactSol ε x t =
      2 * ε * Real.pi *
        (∑' n : ℕ+, burgersFourierCoeff ε n *
          Real.exp (-((n : ℝ) ^ 2 * Real.pi ^ 2 * ε * t)) *
          (n : ℝ) * Real.sin ((n : ℝ) * Real.pi * x)) /
        burgersHeatSeries ε x t := by
  rw [burgersExactSol_apply, coleHopfVelocity_apply,
    (hasDerivAt_burgersHeatSeries_x hε ht x).deriv, burgersHeatSeriesDx_apply]
  ring

/-- Spatial `2`-periodicity of `burgersExactSol ε · t` for all `ε, t : ℝ`. -/
theorem burgersExactSol_periodic (ε t : ℝ) :
    Function.Periodic (fun x ↦ burgersExactSol ε x t) 2 := by
  intro x
  have hper := burgersHeatSeries_periodic ε t
  have hd : deriv (fun y ↦ burgersHeatSeries ε y t) (x + 2) =
      deriv (fun y ↦ burgersHeatSeries ε y t) x := by
    rw [← deriv_comp_add_const (fun y ↦ burgersHeatSeries ε y t) 2 x]
    congr 1; ext y; exact hper y
  simp only [burgersExactSol_apply, hper x, hd]

/-- Initial condition `burgersExactSol ε x 0 = 0.2 * sin (π * x)` for all `0 < ε` and `x : ℝ`. -/
theorem burgersExactSol_init {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    burgersExactSol ε x 0 = (0.2 : ℝ) * Real.sin (Real.pi * x) := by
  have h0 : (fun y ↦ burgersHeatSeries ε y 0) = burgersInitKernel ε :=
    funext (burgersHeatSeries_zero hε)
  have hθ_ne : burgersInitKernel ε x ≠ 0 := (burgersInitKernel_pos ε x).ne'
  rw [burgersExactSol_apply, burgersHeatSeries_zero hε x, coleHopfVelocity_apply, h0,
    (hasDerivAt_burgersInitKernel hε.ne' x).deriv, show (0.2 : ℝ) = 1 / 5 by norm_num]
  field_simp [hε.ne', hθ_ne]; ring

/-- Initial condition specialized to the paper's parameter `ε = 0.1` (`ELRKFV_paper.tex:1148`). -/
theorem burgersExactSol_init_paper (x : ℝ) :
    burgersExactSol (0.1 : ℝ) x 0 = (0.2 : ℝ) * Real.sin (Real.pi * x) :=
  burgersExactSol_init (by norm_num) x

/-- Conservative PDE satisfaction `u_t + (u^2 / 2)_x = ε u_{xx}` (`ELRKFV_paper.tex:1146`)
for all `0 < ε`, `0 < t`, and `x : ℝ`. -/
theorem burgersExactSol_pde {ε x t : ℝ} (hε : 0 < ε) (ht : 0 < t) :
    deriv (fun s ↦ burgersExactSol ε x s) t +
      deriv (fun y ↦ burgersExactSol ε y t ^ 2 / 2) x =
      ε * deriv (fun y ↦ deriv (fun z ↦ burgersExactSol ε z t) y) x :=
  (burgersExactSol_coleHopf_aux hε ht).2

/-- Advective PDE satisfaction `u_t + u u_x = ε u_{xx}` for all `0 < ε`, `0 < t`, and `x : ℝ`. -/
theorem burgersExactSol_pde_advective {ε x t : ℝ} (hε : 0 < ε) (ht : 0 < t) :
    deriv (fun s ↦ burgersExactSol ε x s) t +
      burgersExactSol ε x t * deriv (fun y ↦ burgersExactSol ε y t) x =
      ε * deriv (fun y ↦ deriv (fun z ↦ burgersExactSol ε z t) y) x :=
  (burgersExactSol_coleHopf_aux hε ht).1

/-- Full Example 9 verification at the paper's parameter `ε = 0.1` (`ELRKFV_paper.tex:1146-1149`):
`2`-periodicity, initial datum `0.2 * sin (π * x)`, and exact PDE satisfaction for `0 < t`. -/
theorem burgersExactSol_paper_params (x : ℝ) {t : ℝ} (ht : 0 < t) :
    Function.Periodic (fun y ↦ burgersExactSol (0.1 : ℝ) y t) 2 ∧
    burgersExactSol (0.1 : ℝ) x 0 = (0.2 : ℝ) * Real.sin (Real.pi * x) ∧
    (deriv (fun s ↦ burgersExactSol (0.1 : ℝ) x s) t +
      deriv (fun y ↦ burgersExactSol (0.1 : ℝ) y t ^ 2 / 2) x =
      (0.1 : ℝ) * deriv (fun y ↦ deriv (fun z ↦ burgersExactSol (0.1 : ℝ) z t) y) x) :=
  ⟨burgersExactSol_periodic 0.1 t, burgersExactSol_init_paper x,
    burgersExactSol_pde (by norm_num) ht⟩

end MainExample9Theorems

end Papers.arxiv_2204_03682
