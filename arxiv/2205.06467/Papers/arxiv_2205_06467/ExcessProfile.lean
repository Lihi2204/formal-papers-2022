module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry E. Pelinovsky, Bjorn de Rijk,
   "Extinction of multiple shocks in the modular Burgers equation", arXiv:2205.06467 (2022-06-16),
   https://arxiv.org/abs/2205.06467, DOI: https://doi.org/10.1007/s11071-022-07873-x. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2205_06467.OddInterfaceDynamics
public import Papers.arxiv_2205_06467.ViscousShock

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Papers.arxiv_2205_06467.InitialData

/-!
# Excess Variable and Printed Subsection 3.1 Sign Discrepancy

This module formalizes the excess variable $z(t, x) = 1 - u(t, x)$ from Subsection 3.1 of
Pelinovsky and de Rijk (`arXiv:2205.06467`), establishes its exact modular
PDE $\partial_t z = -\partial_x |1 - z| + \partial_{xx} z$ and regional linear reductions,
defines the printed sign-omitting PDE residual `printedExcessResidual` (`MBevaporation7.tex`,
line 235), and proves formal refutations on both the stationary viscous shock
`viscousShockWave 1 (-1) 0` and general odd three-interface BVP solutions (`\eqref{num-Burg}`),
together with an unconditional standing-hypothesis non-vacuity witness.

## Main declarations

- `Papers.arxiv_2205_06467.excessProfile`,
  `Papers.arxiv_2205_06467.excessProfile_def`,
  `Papers.arxiv_2205_06467.excessProfile_apply`,
  `Papers.arxiv_2205_06467.deriv_excessProfile_time`,
  `Papers.arxiv_2205_06467.deriv_excessProfile_space`,
  `Papers.arxiv_2205_06467.deriv2_excessProfile_space`,
  `Papers.arxiv_2205_06467.excessProfile_pde_eq_zero_iff`,
  `Papers.arxiv_2205_06467.excessProfile_pde_of_eventually_neg`,
  `Papers.arxiv_2205_06467.excessProfile_pde_of_eventually_pos`: excess variable $z = 1 - u$,
  its modular PDE $\partial_t z = -\partial_x |1 - z| + \partial_{xx} z$, and linear reductions.
- `Papers.arxiv_2205_06467.printedExcessResidual`,
  `Papers.arxiv_2205_06467.printedExcessResidual_def`,
  `Papers.arxiv_2205_06467.printedExcessResidual_apply`,
  `Papers.arxiv_2205_06467.printedExcessResidual_excessProfile_eq_of_pde`,
  `Papers.arxiv_2205_06467.excessProfile_stationaryShock_pos`,
  `Papers.arxiv_2205_06467.integrableOn_excessProfile_stationaryShock`,
  `Papers.arxiv_2205_06467.excessProfile_printed_pde_false_stationaryShock`,
  `Papers.arxiv_2205_06467.exists_printedExcessResidual_ne_zero_of_odd_bvp`,
  `Papers.arxiv_2205_06467.exists_printedExcessResidual_ne_zero_of_odd_bvp_full`,
  `Papers.arxiv_2205_06467.exists_printedExcessResidual_ne_zero_of_odd_bvp_full_witness`:
  printed Subsection 3.1 PDE residual, stationary-shock counterexample, BVP refutations under
  full standing hypotheses, and non-vacuity witness.

## Source correspondence

`MBevaporation7.tex`:
- Subsection 3.1 (`\label{sec-4.1}`, lines 234–235, 253–254): `excessProfile`,
  `excessProfile_pde_eq_zero_iff`, `excessProfile_pde_of_eventually_neg`,
  `excessProfile_pde_of_eventually_pos`, `printedExcessResidual`,
  `printedExcessResidual_excessProfile_eq_of_pde`,
  `excessProfile_printed_pde_false_stationaryShock`,
  `exists_printedExcessResidual_ne_zero_of_odd_bvp`,
  `exists_printedExcessResidual_ne_zero_of_odd_bvp_full`,
  `exists_printedExcessResidual_ne_zero_of_odd_bvp_full_witness`.

## Formalization notes

See `Papers/arxiv_2205_06467/README.md` (`## Formalization Notes`): `printedExcessResidual`
records the displayed equation $\partial_t z = \partial_x |1 - z| + \partial_{xx} z$ in
Subsection 3.1 (`MBevaporation7.tex`, line 235) of `arXiv:2205.06467` (updated 2022-06-16), which
omits the minus sign on $\partial_x |1 - z|$. `excessProfile_printed_pde_false_stationaryShock`,
`exists_printedExcessResidual_ne_zero_of_odd_bvp`, and
`exists_printedExcessResidual_ne_zero_of_odd_bvp_full` formally refute that displayed equation,
while `excessProfile_pde_eq_zero_iff` establishes the exact corrected equivalence.
-/

public section

noncomputable section

namespace Papers.arxiv_2205_06467

open Filter MeasureTheory Set Topology

/-! ### Excess variable $z = 1 - u$, true PDE, and line-235 sign-discrepancy refutations -/

section ExcessVariableAndPrintedSignDiscrepancy

/-- Excess variable $z(t, x) = 1 - u(t, x)$ measuring the deviation of $u(t, x)$ from its right
far-field limit $+1$. -/
def excessProfile (u : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ := 1 - u t x

theorem excessProfile_def (u : ℝ → ℝ → ℝ) (t x : ℝ) :
    excessProfile u t x = 1 - u t x := by rfl

@[simp, grind =]
theorem excessProfile_apply (u : ℝ → ℝ → ℝ) (t x : ℝ) :
    excessProfile u t x = 1 - u t x := by rfl

/-- Temporal derivative identity $\partial_t (1 - u(t, x)) = -\partial_t u(t, x)$. -/
theorem deriv_excessProfile_time (u : ℝ → ℝ → ℝ) (t x : ℝ) :
    deriv (fun s ↦ excessProfile u s x) t = -deriv (fun s ↦ u s x) t := by
  have hfn : (fun s ↦ excessProfile u s x) = fun s ↦ (1 : ℝ) - u s x :=
    funext fun s ↦ excessProfile_def u s x
  rw [hfn]
  exact deriv_const_sub (1 : ℝ)

/-- Spatial first-derivative identity $\partial_x (1 - u(t, x)) = -\partial_x u(t, x)$. -/
theorem deriv_excessProfile_space (u : ℝ → ℝ → ℝ) (t x : ℝ) :
    deriv (excessProfile u t) x = -deriv (u t) x := by
  have hfn : excessProfile u t = fun y ↦ (1 : ℝ) - u t y :=
    funext fun y ↦ excessProfile_def u t y
  rw [hfn]
  exact deriv_const_sub (1 : ℝ)

/-- Spatial second-derivative identity $\partial_{xx} (1 - u(t, x)) = -\partial_{xx} u(t, x)$. -/
theorem deriv2_excessProfile_space (u : ℝ → ℝ → ℝ) (t x : ℝ) :
    deriv (deriv (excessProfile u t)) x = -deriv (deriv (u t)) x := by
  have hfn : deriv (excessProfile u t) = -deriv (u t) :=
    funext fun y ↦ deriv_excessProfile_space u t y
  rw [hfn, deriv.neg]

/-- Exact modular Burgers' PDE equivalence in the excess variable $z = 1 - u$:
$\partial_t u = \partial_x |u| + \partial_{xx} u$ holds at $(t, x)$ if and only if
$\partial_t z = -\partial_x |1 - z| + \partial_{xx} z$. -/
theorem excessProfile_pde_eq_zero_iff (u : ℝ → ℝ → ℝ) (t x : ℝ) :
    modularBurgersResidual u t x = 0 ↔
      deriv (fun s ↦ excessProfile u s x) t =
        -deriv (fun y ↦ |1 - excessProfile u t y|) x +
          deriv (deriv (excessProfile u t)) x := by
  have habs : (fun y ↦ |1 - excessProfile u t y|) = fun y ↦ |u t y| := by
    ext y
    rw [excessProfile_def]
    ring_nf
  rw [modularBurgersResidual_eq_zero_iff, deriv_excessProfile_time, deriv2_excessProfile_space,
    habs]
  constructor <;> intro h <;> linarith

/-- On a neighborhood where $u(t, \cdot) < 0$ (i.e., $z(t, \cdot) > 1$), the excess variable
satisfies $z_t = z_{xx} - z_x$. -/
theorem excessProfile_pde_of_eventually_neg {u : ℝ → ℝ → ℝ} {t x : ℝ}
    (hneg : ∀ᶠ y in 𝓝 x, u t y < 0) (hpde : modularBurgersResidual u t x = 0) :
    deriv (fun s ↦ excessProfile u s x) t =
      deriv (deriv (excessProfile u t)) x - deriv (excessProfile u t) x := by
  have hu := (modularBurgersResidual_eq_zero_iff_of_eventually_neg hneg).mp hpde
  rw [deriv_excessProfile_time, deriv2_excessProfile_space, deriv_excessProfile_space, hu]
  ring

/-- On a neighborhood where $u(t, \cdot) > 0$ (i.e., $z(t, \cdot) < 1$), the excess variable
satisfies $z_t = z_{xx} + z_x$. -/
theorem excessProfile_pde_of_eventually_pos {u : ℝ → ℝ → ℝ} {t x : ℝ}
    (hpos : ∀ᶠ y in 𝓝 x, 0 < u t y) (hpde : modularBurgersResidual u t x = 0) :
    deriv (fun s ↦ excessProfile u s x) t =
      deriv (deriv (excessProfile u t)) x + deriv (excessProfile u t) x := by
  have hu := (modularBurgersResidual_eq_zero_iff_of_eventually_pos hpos).mp hpde
  rw [deriv_excessProfile_time, deriv2_excessProfile_space, deriv_excessProfile_space, hu]
  ring

/-- Residual $\partial_t z - \partial_x |1 - z| - \partial_{xx} z$ of the PDE printed in
Subsection 3.1 (`MBevaporation7.tex`, line 235) of `arXiv:2205.06467`, which omits the minus sign
on $\partial_x |1 - z|$. -/
def printedExcessResidual (z : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  deriv (fun s ↦ z s x) t - deriv (fun y ↦ |1 - z t y|) x - deriv (deriv (z t)) x

theorem printedExcessResidual_def (z : ℝ → ℝ → ℝ) (t x : ℝ) :
    printedExcessResidual z t x =
      deriv (fun s ↦ z s x) t - deriv (fun y ↦ |1 - z t y|) x - deriv (deriv (z t)) x := by rfl

@[simp, grind =]
theorem printedExcessResidual_apply (z : ℝ → ℝ → ℝ) (t x : ℝ) :
    printedExcessResidual z t x =
      deriv (fun s ↦ z s x) t - deriv (fun y ↦ |1 - z t y|) x - deriv (deriv (z t)) x := by rfl

/-- Exact discrepancy formula: for any solution $u$ of the modular Burgers' equation at $(t, x)$,
the printed Subsection 3.1 residual on $z = 1 - u$ evaluates to $-2\,\partial_x |u(t, x)|$. -/
theorem printedExcessResidual_excessProfile_eq_of_pde {u : ℝ → ℝ → ℝ} {t x : ℝ}
    (hpde : modularBurgersResidual u t x = 0) :
    printedExcessResidual (excessProfile u) t x = -2 * deriv (fun y ↦ |u t y|) x := by
  have htrue := (excessProfile_pde_eq_zero_iff u t x).mp hpde
  have habs : (fun y ↦ |1 - excessProfile u t y|) = fun y ↦ |u t y| := by
    ext y
    rw [excessProfile_def]
    ring_nf
  rw [printedExcessResidual_def, htrue, habs]
  ring

/-- Standing-assumption check for the stationary viscous shock `viscousShockWave 1 (-1) 0`:
$z(t, x) = 1 - u(t, x) > 0$ for all $(t, x) \in \mathbb{R}^2$. -/
theorem excessProfile_stationaryShock_pos (t x : ℝ) :
    0 < excessProfile (viscousShockWave 1 (-1) 0) t x := by
  rw [excessProfile_def, viscousShockWave_apply, viscousShockSpeed_neg_self, zero_mul, sub_zero]
  linarith [viscousShockProfile_lt_uPos (uPos := 1) (uNeg := -1) (by norm_num) (by norm_num) 0 x]

/-- Standing-assumption check for the stationary viscous shock `viscousShockWave 1 (-1) 0`:
$z(t, \cdot) = 1 - u(t, \cdot)$ is integrable on $(0, \infty)$. -/
theorem integrableOn_excessProfile_stationaryShock (t : ℝ) :
    IntegrableOn (excessProfile (viscousShockWave 1 (-1) 0) t) (Ioi 0) :=
  (integrableOn_exp_neg_Ioi (0 : ℝ)).congr_fun
    (fun x (hx : 0 < x) ↦ by
      rw [excessProfile_def, viscousShockWave_apply, viscousShockSpeed_neg_self, zero_mul, sub_zero,
        viscousShockProfile_of_lt hx, viscousShockSpeed_neg_self]
      ring_nf)
    measurableSet_Ioi

/-- Formal counterexample refuting the displayed PDE
$\partial_t z = \partial_x |1 - z| + \partial_{xx} z$ of Subsection 3.1 (`MBevaporation7.tex`,
line 235) on the stationary viscous shock $u(t, x) = \mathrm{viscousShockWave}\;1\;(-1)\;0\;t\;x$
at every $x \ne 0$. -/
theorem excessProfile_printed_pde_false_stationaryShock (t x : ℝ) (hx : x ≠ 0) :
    printedExcessResidual (excessProfile (viscousShockWave 1 (-1) 0)) t x ≠ 0 := by
  let u := viscousShockWave 1 (-1) 0
  have hpde : modularBurgersResidual u t x = 0 := by
    refine modularBurgersResidual_viscousShockWave_eq_zero (by norm_num) (by norm_num) 0 t x ?_
    simpa [viscousShockSpeed_neg_self] using hx
  rw [printedExcessResidual_excessProfile_eq_of_pde hpde]
  have hderiv_ne : deriv (fun y ↦ |u t y|) x ≠ 0 := by
    have heq_u : u t = viscousShockProfile 1 (-1) 0 := by
      ext y
      simp [u, viscousShockWave_apply, viscousShockSpeed_neg_self]
    rcases hx.lt_or_gt with hlt | hgt
    · have hneg_nhd : ∀ᶠ y in 𝓝 x, u t y < 0 := by
        filter_upwards [Iio_mem_nhds hlt] with y hy
        rw [heq_u]
        exact viscousShockProfile_neg_of_lt (by norm_num) (by norm_num) hy
      rw [deriv_abs_of_eventually_neg hneg_nhd, heq_u]
      have hd := deriv_viscousShockProfile_pos (uPos := 1) (uNeg := -1)
        (by norm_num) (by norm_num) 0 x
      linarith
    · have hpos_nhd : ∀ᶠ y in 𝓝 x, 0 < u t y := by
        filter_upwards [Ioi_mem_nhds hgt] with y hy
        rw [heq_u]
        exact viscousShockProfile_pos_of_gt (by norm_num) (by norm_num) hy
      rw [deriv_abs_of_eventually_pos hpos_nhd, heq_u]
      exact (deriv_viscousShockProfile_pos (uPos := 1) (uNeg := -1)
        (by norm_num) (by norm_num) 0 x).ne'
  exact mul_ne_zero (by norm_num) hderiv_ne

/-- Universal refutation of the printed Subsection 3.1 PDE (`MBevaporation7.tex`, line 235) on any
solution of the three-interface BVP `\eqref{num-Burg}`: whenever $u(t, \xi) = 0$, $u(t, x) > 0$
and $u$ satisfies the modular Burgers' equation on $(\xi, \infty)$ with $u(t, \cdot)$ continuous on
$[\xi, \infty)$ and differentiable on $(\xi, \infty)$, there exists $x > \xi$ where
`printedExcessResidual (excessProfile u) t x ≠ 0`. -/
theorem exists_printedExcessResidual_ne_zero_of_odd_bvp {u : ℝ → ℝ → ℝ} {t ξ : ℝ}
    (hu_cont : ContinuousOn (u t) (Ici ξ))
    (hu_diff : DifferentiableOn ℝ (u t) (Ioi ξ))
    (hu_zero : u t ξ = 0)
    (hpos : ∀ x ∈ Ioi ξ, 0 < u t x)
    (hpde : ∀ x ∈ Ioi ξ, modularBurgersResidual u t x = 0) :
    ∃ x ∈ Ioi ξ, printedExcessResidual (excessProfile u) t x ≠ 0 := by
  have hlt : ξ < ξ + 1 := by linarith
  obtain ⟨c, hc, hc_eq⟩ := exists_deriv_eq_slope (u t) hlt
    (hu_cont.mono fun x hx ↦ hx.1)
    (hu_diff.mono fun x hx ↦ hx.1)
  have hc_pos : 0 < deriv (u t) c := by
    rw [hc_eq, hu_zero, sub_zero]
    have hnum : 0 < u t (ξ + 1) := hpos (ξ + 1) hlt
    have hden : 0 < (ξ + 1) - ξ := by linarith
    exact div_pos hnum hden
  refine ⟨c, hc.1, ?_⟩
  rw [printedExcessResidual_excessProfile_eq_of_pde (hpde c hc.1)]
  have hpos_nhd : ∀ᶠ y in 𝓝 c, 0 < u t y := by
    filter_upwards [Ioi_mem_nhds hc.1] with y hy
    exact hpos y hy
  rw [deriv_abs_of_eventually_pos hpos_nhd]
  linarith

/-- Refutation of the printed Subsection 3.1 PDE (`MBevaporation7.tex`, line 235) from the
right-region regularity, Dirichlet, sign, and PDE hypotheses of the odd three-interface BVP
`\eqref{num-Burg}` and `\label{sec-4.1}` (see
`exists_printedExcessResidual_ne_zero_of_odd_bvp_full_witness` for a simultaneous instantiation of
all twelve standing BVP hypotheses). -/
theorem exists_printedExcessResidual_ne_zero_of_odd_bvp_full {u : ℝ → ℝ → ℝ} {t ξ : ℝ}
    (hu_c1 : ContDiff ℝ 1 (u t))
    (hu_ξ : u t ξ = 0)
    (hpos : ∀ x ∈ Ioi ξ, 0 < u t x)
    (hpde_pos : ∀ x ∈ Ioi ξ, modularBurgersResidual u t x = 0) :
    ∃ x ∈ Ioi ξ, printedExcessResidual (excessProfile u) t x ≠ 0 :=
  exists_printedExcessResidual_ne_zero_of_odd_bvp
    hu_c1.continuous.continuousOn
    (hu_c1.differentiable one_ne_zero).differentiableOn
    hu_ξ hpos hpde_pos

/-- Unconditional standing-hypothesis non-vacuity witness for
`exists_printedExcessResidual_ne_zero_of_odd_bvp_full`, showing that all standing hypotheses of the
odd three-interface BVP (`\eqref{num-Burg}` and `\label{sec-4.1}`) are simultaneously satisfied at
$t = 0$, $\xi = 1$ by the matched quartic-Gaussian initial datum `initialShockData 1` while the
displayed equation at line 235 fails. -/
theorem exists_printedExcessResidual_ne_zero_of_odd_bvp_full_witness :
    ∃ u : ℝ → ℝ → ℝ,
      Function.Odd (u 0) ∧
      ContDiff ℝ 1 (u 0) ∧
      (0 : ℝ) < 1 ∧
      u 0 0 = 0 ∧
      u 0 1 = 0 ∧
      (∀ x ∈ Ioo (0 : ℝ) 1, u 0 x < 0) ∧
      (∀ x ∈ Ioi (1 : ℝ), 0 < u 0 x) ∧
      Tendsto (u 0) atTop (𝓝 1) ∧
      (∀ x ∈ Ioi (0 : ℝ), 0 ≤ excessProfile u 0 x) ∧
      IntegrableOn (excessProfile u 0) (Ioi 0) ∧
      (∀ x ∈ Ioo (0 : ℝ) 1, modularBurgersResidual u 0 x = 0) ∧
      (∀ x ∈ Ioi (1 : ℝ), modularBurgersResidual u 0 x = 0) ∧
      (∃ x ∈ Ioi (1 : ℝ), printedExcessResidual (excessProfile u) 0 x ≠ 0) := by
  let a := initCoeffA 1
  let b := initCoeffB 1
  let c := initCoeffC 1
  let ψ : ℝ → ℝ := fun x ↦
    if 1 ≤ x then
      deriv (initialShockData 1) x + (2 - 4 * x ^ 2) * Real.exp (-(x ^ 2 - 1))
    else
      -deriv (initialShockData 1) x + (-12 * a * x ^ 2 + 6 * (a - b) * x + 2 * (b - c))
  let u : ℝ → ℝ → ℝ := fun s x ↦ initialShockData 1 x + s * ψ x
  have hu0 : u 0 = initialShockData 1 := by
    ext x
    simp [u]
  have hodd : Function.Odd (u 0) := hu0 ▸ odd_initialShockData 1
  have hu_c1 : ContDiff ℝ 1 (u 0) := hu0 ▸ contDiff_initialShockData 1
  have hu_zero : u 0 0 = 0 := by simp [hu0]
  have hu_one : u 0 1 = 0 := by simp [hu0]
  have hneg : ∀ x ∈ Ioo (0 : ℝ) 1, u 0 x < 0 := fun x hx ↦
    hu0 ▸ initialShockData_neg_of_mem_Ioo zero_lt_one hx
  have hpos : ∀ x ∈ Ioi (1 : ℝ), 0 < u 0 x := fun x hx ↦
    hu0 ▸ (initialShockData_pos_and_lt_one_of_mem_Ioi zero_lt_one hx).1
  have htend : Tendsto (u 0) atTop (𝓝 1) := hu0 ▸ tendsto_initialShockData_atTop zero_lt_one
  have hz_nonneg : ∀ x ∈ Ioi (0 : ℝ), 0 ≤ excessProfile u 0 x := fun x hx ↦ by
    rw [excessProfile_apply, hu0]
    exact one_sub_initialShockData_nonneg_of_nonneg zero_lt_one hx.le
  have hz_int : IntegrableOn (excessProfile u 0) (Ioi 0) := by
    have heq : excessProfile u 0 = fun x ↦ 1 - initialShockData 1 x := by
      ext x
      rw [excessProfile_apply, hu0]
    rw [heq]
    exact integrableOn_one_sub_initialShockData zero_lt_one
  have hut : ∀ x, deriv (fun s ↦ u s x) 0 = ψ x := fun x ↦
    ((((hasDerivAt_id (0 : ℝ)).mul_const (ψ x)).const_add
      (initialShockData 1 x)).congr_deriv (by ring)).deriv
  have hpde_neg : ∀ x ∈ Ioo (0 : ℝ) 1, modularBurgersResidual u 0 x = 0 := fun x hx ↦ by
    rw [modularBurgersResidual_eq_zero_iff_of_eventually_neg
      (Filter.Eventually.mono (Ioo_mem_nhds hx.1 hx.2) fun y hy ↦ hneg y hy)]
    let P : ℝ → ℝ := fun y ↦ -(a * y ^ 4) + (a - b) * y ^ 3 + (b - c) * y ^ 2 + c * y
    have hP1 : ∀ y, HasDerivAt P
        (-4 * a * y ^ 3 + 3 * (a - b) * y ^ 2 + 2 * (b - c) * y + c) y := fun y ↦
      (((((hasDerivAt_pow 4 y).const_mul a).neg.add
        ((hasDerivAt_pow 3 y).const_mul (a - b))).add
          ((hasDerivAt_pow 2 y).const_mul (b - c))).add
            ((hasDerivAt_id y).const_mul c)).congr_deriv (by ring)
    have hP2 : deriv (deriv P) x = -12 * a * x ^ 2 + 6 * (a - b) * x + 2 * (b - c) := by
      rw [funext fun y ↦ (hP1 y).deriv]
      exact (((((hasDerivAt_pow 3 x).const_mul (-4 * a)).add
        ((hasDerivAt_pow 2 x).const_mul (3 * (a - b)))).add
          ((hasDerivAt_id x).const_mul (2 * (b - c)))).add_const c).congr_deriv
        (by ring) |>.deriv
    have heq : u 0 =ᶠ[𝓝 x] P := by
      filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
      rw [hu0, initialShockData_of_nonneg_of_le_one hy.1.le hy.2.le, initQuarticAnsatz_def]
      dsimp [P]
      ring
    rw [hut x, show ψ x = -deriv (initialShockData 1) x +
        (-12 * a * x ^ 2 + 6 * (a - b) * x + 2 * (b - c)) by simp [ψ, not_le.mpr hx.2],
      ← hu0, heq.deriv.deriv_eq, hP2]
  have hpde_pos : ∀ x ∈ Ioi (1 : ℝ), modularBurgersResidual u 0 x = 0 := fun x (hx : 1 < x) ↦ by
    rw [modularBurgersResidual_eq_zero_iff_of_eventually_pos
      (Filter.Eventually.mono (Ioi_mem_nhds hx) fun y hy ↦ hpos y hy)]
    let G : ℝ → ℝ := fun y ↦ 1 - Real.exp (-(y ^ 2 - 1))
    have hexp : ∀ y, HasDerivAt (fun z ↦ Real.exp (-(z ^ 2 - 1)))
        (-2 * y * Real.exp (-(y ^ 2 - 1))) y := fun y ↦ by
      have harg : HasDerivAt (fun z ↦ -(z ^ 2 - 1)) (-2 * y) y :=
        (((hasDerivAt_pow 2 y).sub_const 1).neg).congr_deriv (by ring)
      exact harg.exp.congr_deriv (by ring)
    have hG1 : ∀ y, HasDerivAt G (2 * y * Real.exp (-(y ^ 2 - 1))) y := fun y ↦
      ((hexp y).const_sub 1).congr_deriv (by ring)
    have hG2 : deriv (deriv G) x = (2 - 4 * x ^ 2) * Real.exp (-(x ^ 2 - 1)) := by
      rw [funext fun y ↦ (hG1 y).deriv]
      exact (((hasDerivAt_id x).const_mul 2).mul (hexp x)).congr_deriv
        (by dsimp only [id]; ring) |>.deriv
    have heq : u 0 =ᶠ[𝓝 x] G := by
      filter_upwards [Ioi_mem_nhds hx] with y (hy : 1 < y)
      rw [hu0, initialShockData_of_one_le hy.le, initGaussianTail_def]
      dsimp [G]
      ring_nf
    rw [hut x, show ψ x = deriv (initialShockData 1) x +
        (2 - 4 * x ^ 2) * Real.exp (-(x ^ 2 - 1)) by simp [ψ, hx.le],
      ← hu0, heq.deriv.deriv_eq, hG2]
  exact ⟨u, hodd, hu_c1, zero_lt_one, hu_zero, hu_one, hneg, hpos, htend, hz_nonneg, hz_int,
    hpde_neg, hpde_pos,
    exists_printedExcessResidual_ne_zero_of_odd_bvp_full hu_c1 hu_one hpos hpde_pos⟩

end ExcessVariableAndPrintedSignDiscrepancy

end Papers.arxiv_2205_06467
