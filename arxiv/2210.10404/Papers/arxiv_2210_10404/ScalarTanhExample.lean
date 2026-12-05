module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ron Ofir, Thomas Kriecherbauer, Lars Grüne, and Michael Margaliot, "On the gain of entrainment in
the n-dimensional ribosome flow model", arXiv:2210.10404, https://arxiv.org/abs/2210.10404
(J. R. Soc. Interface 20 (2023), DOI: 10.1098/rsif.2022.0763). Original paper copyright (c) 2023
the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Analysis.ODE.NonautonomousFlow
public import PaperLib.Analysis.ODE.PeriodicPoincare
public import PaperLib.Dynamics.PhaseReduction.PeriodicAverage

import PaperLib.Analysis.ODE.NonlinearComparison
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Analysis.ODE.ScalarComparison

/-!
# Scalar Hyperbolic Tangent Control System and Strict Gain of Entrainment

This module formalizes the scalar contractive control system
$$\dot x(t) = 1 - \frac{3}{2}\tanh(x(t)) + u(t), \qquad y(t) = x(t),$$
comparing the $1$-periodic zero-mean control $u(t) = \sin(2\pi t)$ against the constant control
$v(t) \equiv 0$, and gives an analytic proof under standard Lean axioms of strict gain of
entrainment (GOE):
$$\int_0^1 \gamma(t)\,dt > e = \mathrm{artanh}(2/3) = \frac{1}{2}\log 5,$$
where $\gamma$ is the unique globally attracting $1$-periodic solution for $u(t) = \sin(2\pi t)$.

## Main declarations

- `Papers.«arxiv-2210.10404».tanhExampleField`, `Papers.«arxiv-2210.10404».tanhExampleField_def`,
  `Papers.«arxiv-2210.10404».hasDerivAt_tanhExampleField`,
  `Papers.«arxiv-2210.10404».deriv_tanhExampleField_neg`,
  `Papers.«arxiv-2210.10404».lipschitzWith_tanhExampleField`: the scalar vector field
  $f(x, u(t)) = 1 - \frac{3}{2}\tanh(x) + u(t)$, its strictly negative spatial derivative
  $-\frac{3}{2\cosh^2(x)}$, and its global $\frac{3}{2}$-Lipschitz bound.
- `Papers.«arxiv-2210.10404».tanhExampleControl`,
  `Papers.«arxiv-2210.10404».tanhExampleControl_def`,
  `Papers.«arxiv-2210.10404».tanhExampleControl_periodic`,
  `Papers.«arxiv-2210.10404».tanhExampleControl_mem_Icc`,
  `Papers.«arxiv-2210.10404».periodAverage_tanhExampleControl`: the $1$-periodic
  sinusoidal control $u(t) = \sin(2\pi t)$ taking values in $[-1, 1]$ with zero period average.
- `Papers.«arxiv-2210.10404».tanhExampleEquilibrium`,
  `Papers.«arxiv-2210.10404».tanhExampleEquilibrium_def`,
  `Papers.«arxiv-2210.10404».tanh_tanhExampleEquilibrium`,
  `Papers.«arxiv-2210.10404».tanhExampleEquilibrium_pos`,
  `Papers.«arxiv-2210.10404».tanhExampleField_zero_eq_zero_iff`,
  `Papers.«arxiv-2210.10404».tanhExampleEquilibrium_ges`: the unique equilibrium
  $e = \frac{1}{2}\log 5 > 0$ under constant zero control and global exponential convergence to $e$.
- `Papers.«arxiv-2210.10404».tanhExample_nonneg_invariant`: forward invariance of $[0, \infty)$
  whenever $u(t) \ge -1$.
- `Papers.«arxiv-2210.10404».existsUnique_tanhExamplePeriodicSol`,
  `Papers.«arxiv-2210.10404».tanhExamplePeriodicSol`,
  `Papers.«arxiv-2210.10404».isNonautPeriodicODESol_tanhExamplePeriodicSol`,
  `Papers.«arxiv-2210.10404».eq_tanhExamplePeriodicSol_of_isNonautPeriodicODESol`,
  `Papers.«arxiv-2210.10404».tanhExamplePeriodicSol_pos`,
  `Papers.«arxiv-2210.10404».tanhExamplePeriodicSol_not_const`,
  `Papers.«arxiv-2210.10404».tanhExamplePeriodicSol_ges`,
  `Papers.«arxiv-2210.10404».nonautFlowGlobal_tanhExample_ges`: existence, uniqueness, strict
  positivity, non-constancy,
  and global exponential convergence to the $1$-periodic solution $\gamma$.
- `Papers.«arxiv-2210.10404».periodAverage_tanh_tanhExamplePeriodicSol`,
  `Papers.«arxiv-2210.10404».tanhExample_strict_goe`: exact period
  average $\int_0^1 \tanh(\gamma(t))\,dt = 2/3$ and strict gain of entrainment
  $\frac{1}{2}\log 5 < \int_0^1 \gamma(t)\,dt$.

## Source correspondence

- `main.tex` (`arXiv:2210.10404`, Section 1):
  - `\eqref{eq:sys}` and Example `\label{exa:tanh}`: `Papers.«arxiv-2210.10404».tanhExampleField`,
    `Papers.«arxiv-2210.10404».tanhExampleControl`,
    `Papers.«arxiv-2210.10404».tanhExampleEquilibrium`,
    `Papers.«arxiv-2210.10404».existsUnique_tanhExamplePeriodicSol`,
    `Papers.«arxiv-2210.10404».tanhExamplePeriodicSol`,
    `Papers.«arxiv-2210.10404».tanhExamplePeriodicSol_ges`,
    `Papers.«arxiv-2210.10404».tanhExample_strict_goe`.
-/

@[expose] public section

open Filter Function MeasureTheory Set
open scoped NNReal

namespace Papers.arxiv_2210_10404

open ODE Dynamics

/-! ### Elementary analytic properties of `Real.tanh` -/

section TanhHelpers

private lemma hasDerivAt_tanh (x : ℝ) :
    HasDerivAt Real.tanh (1 / Real.cosh x ^ 2) x := by
  have hfun : Real.tanh = fun y ↦ Real.sinh y / Real.cosh y :=
    funext Real.tanh_eq_sinh_div_cosh
  rw [hfun]
  have hd := (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) (Real.cosh_pos x).ne'
  refine hd.congr_deriv ?_
  have hsq : Real.cosh x * Real.cosh x - Real.sinh x * Real.sinh x = 1 := by
    simpa only [sq] using Real.cosh_sq_sub_sinh_sq x
  rw [hsq]

private lemma continuous_tanh : Continuous Real.tanh :=
  continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_tanh x).continuousAt

private lemma strictMono_tanh : StrictMono Real.tanh :=
  strictMono_of_deriv_pos fun x ↦ by
    rw [(hasDerivAt_tanh x).deriv]
    exact div_pos zero_lt_one (sq_pos_of_pos (Real.cosh_pos x))

private lemma tanh_eq_exp_two_mul (x : ℝ) :
    Real.tanh x = (Real.exp (2 * x) - 1) / (Real.exp (2 * x) + 1) := by
  rw [Real.tanh_eq, Real.exp_neg]
  have h2x : Real.exp (2 * x) = Real.exp x ^ 2 := by rw [two_mul, Real.exp_add, sq]
  have hx : Real.exp x ≠ 0 := (Real.exp_pos x).ne'
  rw [h2x]
  field_simp [hx]

private lemma lipschitzWith_one_tanh : LipschitzWith 1 Real.tanh := by
  refine lipschitzWith_of_nnNorm_deriv_le (fun x ↦ (hasDerivAt_tanh x).differentiableAt) fun x ↦ ?_
  rw [(hasDerivAt_tanh x).deriv, ← NNReal.coe_le_coe, NNReal.coe_one, coe_nnNorm,
    Real.norm_of_nonneg (by positivity)]
  have h1 : (1 : ℝ) ≤ Real.cosh x ^ 2 := by
    have hc := Real.one_le_cosh x
    nlinarith
  exact div_le_one_of_le₀ h1 (by positivity)

private lemma tanh_le_self_of_nonneg {x : ℝ} (hx : 0 ≤ x) : Real.tanh x ≤ x := by
  have hd (y : ℝ) : HasDerivAt (fun z : ℝ ↦ z - Real.tanh z) (1 - 1 / Real.cosh y ^ 2) y :=
    (hasDerivAt_id' y).sub (hasDerivAt_tanh y)
  have hmono : Monotone (fun y : ℝ ↦ y - Real.tanh y) := by
    refine monotone_of_deriv_nonneg (fun y ↦ (hd y).differentiableAt) fun y ↦ ?_
    rw [(hd y).deriv, sub_nonneg]
    have h1 : (1 : ℝ) ≤ Real.cosh y ^ 2 := by
      have hc := Real.one_le_cosh y
      nlinarith
    exact div_le_one_of_le₀ h1 (by positivity)
  have h0 := hmono hx
  simp only [Real.tanh_zero, sub_zero] at h0
  linarith

private lemma tanh_sub_ge_of_mem_Icc {M a b : ℝ} (hM : 0 ≤ M)
    (ha : a ∈ Icc (-M) M) (hb : b ∈ Icc (-M) M) (hab : a ≤ b) :
    (1 / Real.cosh M ^ 2) * (b - a) ≤ Real.tanh b - Real.tanh a := by
  let k : ℝ := 1 / Real.cosh M ^ 2
  have hd (y : ℝ) : HasDerivAt (fun z : ℝ ↦ Real.tanh z - k * z) (1 / Real.cosh y ^ 2 - k) y :=
    (hasDerivAt_tanh y).sub (((hasDerivAt_id' y).const_mul k).congr_deriv (mul_one k))
  have hmono : MonotoneOn (fun y : ℝ ↦ Real.tanh y - k * y) (Icc (-M) M) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc (-M) M)
      (continuous_tanh.sub (continuous_const.mul continuous_id)).continuousOn
      (fun y _ ↦ (hd y).differentiableAt.differentiableWithinAt) fun y hy ↦ ?_
    have hy_Icc : y ∈ Icc (-M) M := interior_subset hy
    rw [(hd y).deriv, sub_nonneg]
    have habs : |y| ≤ |M| := by
      rw [abs_of_nonneg hM]
      exact abs_le.mpr hy_Icc
    have hcosh : Real.cosh y ≤ Real.cosh M := Real.cosh_le_cosh.mpr habs
    have hsq : Real.cosh y ^ 2 ≤ Real.cosh M ^ 2 :=
      pow_le_pow_left₀ (Real.cosh_pos y).le hcosh 2
    exact one_div_le_one_div_of_le (sq_pos_of_pos (Real.cosh_pos y)) hsq
  have hle := hmono ha hb hab
  dsimp only [k] at hle
  linarith

private lemma tanh_lt_tangent_of_pos_of_ne {m x : ℝ} (hm : 0 < m) (hx : 0 ≤ x) (hne : x ≠ m) :
    Real.tanh x < Real.tanh m + (1 / Real.cosh m ^ 2) * (x - m) := by
  let g : ℝ → ℝ := fun y ↦ Real.tanh m + (1 / Real.cosh m ^ 2) * (y - m) - Real.tanh y
  have hg_deriv : ∀ y, HasDerivAt g (1 / Real.cosh m ^ 2 - 1 / Real.cosh y ^ 2) y := fun y ↦ by
    have hlin : HasDerivAt (fun z ↦ Real.tanh m + (1 / Real.cosh m ^ 2) * (z - m))
        (1 / Real.cosh m ^ 2) y := by
      simpa only [mul_one] using
        (((hasDerivAt_id' y).sub_const m).const_mul (1 / Real.cosh m ^ 2)).const_add (Real.tanh m)
    exact hlin.sub (hasDerivAt_tanh y)
  have hg_cont : Continuous g := continuous_iff_continuousAt.mpr fun y ↦ (hg_deriv y).continuousAt
  have hg_m : g m = 0 := by simp [g]
  suffices h0 : 0 < g x by dsimp only [g] at h0; linarith
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hanti : StrictAntiOn g (Icc x m) := by
      refine strictAntiOn_of_deriv_neg (convex_Icc x m) hg_cont.continuousOn fun y hy ↦ ?_
      rw [interior_Icc] at hy
      rw [(hg_deriv y).deriv, sub_neg]
      have hy_pos : 0 < y := hx.trans_lt hy.1
      have hcosh : Real.cosh y < Real.cosh m := Real.cosh_lt_cosh.mpr <| by
        rw [abs_of_pos hy_pos, abs_of_pos hm]; exact hy.2
      have hsq : Real.cosh y ^ 2 < Real.cosh m ^ 2 :=
        pow_lt_pow_left₀ hcosh (Real.cosh_pos y).le two_ne_zero
      exact one_div_lt_one_div_of_lt (sq_pos_of_pos (Real.cosh_pos y)) hsq
    rw [← hg_m]
    exact hanti (left_mem_Icc.mpr hlt.le) (right_mem_Icc.mpr hlt.le) hlt
  · have hmono : StrictMonoOn g (Icc m x) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc m x) hg_cont.continuousOn fun y hy ↦ ?_
      rw [interior_Icc] at hy
      rw [(hg_deriv y).deriv, sub_pos]
      have hy_pos : 0 < y := hm.trans hy.1
      have hcosh : Real.cosh m < Real.cosh y := Real.cosh_lt_cosh.mpr <| by
        rw [abs_of_pos hm, abs_of_pos hy_pos]; exact hy.1
      have hsq : Real.cosh m ^ 2 < Real.cosh y ^ 2 :=
        pow_lt_pow_left₀ hcosh (Real.cosh_pos m).le two_ne_zero
      exact one_div_lt_one_div_of_lt (sq_pos_of_pos (Real.cosh_pos m)) hsq
    rw [← hg_m]
    exact hmono (left_mem_Icc.mpr hgt.le) (right_mem_Icc.mpr hgt.le) hgt

private lemma tanh_le_tangent_of_pos {m x : ℝ} (hm : 0 < m) (hx : 0 ≤ x) :
    Real.tanh x ≤ Real.tanh m + (1 / Real.cosh m ^ 2) * (x - m) := by
  rcases eq_or_ne x m with rfl | hne
  · simp
  · exact (tanh_lt_tangent_of_pos_of_ne hm hx hne).le

end TanhHelpers

/-! ### Vector field, sinusoidal control, and equilibrium -/

section FieldControlEquilibrium

/-- The scalar control vector field $f(t, x) = 1 - \frac{3}{2}\tanh(x) + u(t)$ driven by a
time-dependent control $u : \mathbb{R} \to \mathbb{R}$. -/
noncomputable def tanhExampleField (u : ℝ → ℝ) (t x : ℝ) : ℝ :=
  1 - (3 / 2 : ℝ) * Real.tanh x + u t

/-- Defining equality for `Papers.«arxiv-2210.10404».tanhExampleField`. -/
theorem tanhExampleField_def (u : ℝ → ℝ) (t x : ℝ) :
    tanhExampleField u t x = 1 - (3 / 2 : ℝ) * Real.tanh x + u t := rfl

/-- The spatial derivative of `Papers.«arxiv-2210.10404».tanhExampleField u t` at any $x \in
\mathbb{R}$ is $-\frac{3}{2\cosh^2(x)}$. -/
theorem hasDerivAt_tanhExampleField (u : ℝ → ℝ) (t x : ℝ) :
    HasDerivAt (tanhExampleField u t) (-(3 / 2 : ℝ) / Real.cosh x ^ 2) x := by
  have h1 : HasDerivAt (fun y : ℝ ↦ 1 - (3 / 2 : ℝ) * Real.tanh y + u t)
      (0 - (3 / 2 : ℝ) * (1 / Real.cosh x ^ 2) + 0) x :=
    ((hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_tanh x).const_mul (3 / 2 : ℝ))).add
      (hasDerivAt_const x (u t))
  refine h1.congr_deriv ?_
  ring

/-- The spatial Jacobian of `Papers.«arxiv-2210.10404».tanhExampleField u t` is strictly negative at
every $x \in \mathbb{R}$. -/
theorem deriv_tanhExampleField_neg (u : ℝ → ℝ) (t x : ℝ) :
    deriv (tanhExampleField u t) x < 0 := by
  rw [(hasDerivAt_tanhExampleField u t x).deriv]
  exact div_neg_of_neg_of_pos (by norm_num) (sq_pos_of_pos (Real.cosh_pos x))

/-- `Papers.«arxiv-2210.10404».tanhExampleField u t` is globally $\frac{3}{2}$-Lipschitz in the
state variable $x$, uniformly in $t$ and $u$. -/
theorem lipschitzWith_tanhExampleField (u : ℝ → ℝ) (t : ℝ) :
    LipschitzWith (3 / 2 : ℝ≥0) (tanhExampleField u t) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  have hdiff : tanhExampleField u t x - tanhExampleField u t y =
      -(3 / 2 : ℝ) * (Real.tanh x - Real.tanh y) := by
    simp only [tanhExampleField_def]; ring
  have hcoe : ((3 / 2 : ℝ≥0) : ℝ) = 3 / 2 := by norm_num
  rw [Real.dist_eq, hdiff, abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2), hcoe]
  have hlip := lipschitzWith_one_tanh.dist_le_mul x y
  simp only [NNReal.coe_one, one_mul, Real.dist_eq] at hlip
  exact mul_le_mul_of_nonneg_left hlip (by norm_num)

/-- The $1$-periodic sinusoidal control $u(t) = \sin(2\pi t)$. -/
noncomputable def tanhExampleControl (t : ℝ) : ℝ :=
  Real.sin (2 * Real.pi * t)

/-- Defining equality for `Papers.«arxiv-2210.10404».tanhExampleControl`. -/
theorem tanhExampleControl_def (t : ℝ) :
    tanhExampleControl t = Real.sin (2 * Real.pi * t) := rfl

/-- `Papers.«arxiv-2210.10404».tanhExampleControl` is $1$-periodic on $\mathbb{R}$. -/
theorem tanhExampleControl_periodic : Function.Periodic tanhExampleControl 1 := fun t ↦ by
  simp only [tanhExampleControl_def, mul_add, mul_one, Real.sin_add_two_pi]

/-- `Papers.«arxiv-2210.10404».tanhExampleControl` takes values in $[-1, 1]$ for all $t \in
\mathbb{R}$. -/
theorem tanhExampleControl_mem_Icc (t : ℝ) : tanhExampleControl t ∈ Icc (-1 : ℝ) 1 :=
  ⟨Real.neg_one_le_sin _, Real.sin_le_one _⟩

/-- The period-$1$ average of `Papers.«arxiv-2210.10404».tanhExampleControl` is $0$. -/
@[simp]
theorem periodAverage_tanhExampleControl :
    Dynamics.periodAverage 1 tanhExampleControl = 0 := by
  have hfun : tanhExampleControl = fun t ↦ Real.sin (2 * Real.pi * t) := rfl
  rw [hfun, Dynamics.periodAverage_comp_mul_eq_phaseAverage Real.two_pi_pos
      (div_self Real.two_pi_pos.ne').symm Real.sin, Dynamics.phaseAverage_sin]

/-- The equilibrium $e = \mathrm{artanh}(2/3) = \frac{1}{2}\log 5$ of the scalar system under
constant control $v(t) \equiv 0$. -/
noncomputable def tanhExampleEquilibrium : ℝ :=
  (1 / 2 : ℝ) * Real.log 5

/-- Defining equality for `Papers.«arxiv-2210.10404».tanhExampleEquilibrium`. -/
theorem tanhExampleEquilibrium_def :
    tanhExampleEquilibrium = (1 / 2 : ℝ) * Real.log 5 := rfl

/-- The hyperbolic tangent at `Papers.«arxiv-2210.10404».tanhExampleEquilibrium` equals $2/3$. -/
@[simp]
theorem tanh_tanhExampleEquilibrium : Real.tanh tanhExampleEquilibrium = 2 / 3 := by
  rw [tanh_eq_exp_two_mul, tanhExampleEquilibrium_def,
    show 2 * ((1 / 2 : ℝ) * Real.log 5) = Real.log 5 by ring,
    Real.exp_log (by norm_num : (0 : ℝ) < 5)]
  norm_num

/-- `Papers.«arxiv-2210.10404».tanhExampleEquilibrium` is strictly positive. -/
theorem tanhExampleEquilibrium_pos : 0 < tanhExampleEquilibrium := by
  rw [tanhExampleEquilibrium_def]
  exact mul_pos (by norm_num) (Real.log_pos (by norm_num))

/-- Under the constant zero control, `Papers.«arxiv-2210.10404».tanhExampleField (fun _ ↦ 0) t x =
0` holds if and only if $x = e = \frac{1}{2}\log 5$. -/
theorem tanhExampleField_zero_eq_zero_iff (t x : ℝ) :
    tanhExampleField (fun _ ↦ 0) t x = 0 ↔ x = tanhExampleEquilibrium := by
  rw [tanhExampleField_def, add_zero]
  constructor
  · intro h
    have ht : Real.tanh x = Real.tanh tanhExampleEquilibrium := by
      rw [tanh_tanhExampleEquilibrium]; linarith
    exact strictMono_tanh.injective ht
  · rintro rfl
    rw [tanh_tanhExampleEquilibrium]
    norm_num

/-- Forward invariance of $[0, \infty)$: for any control $u$ bounded below by $-1$, every solution
of $\dot x(t) = 1 - \frac{3}{2}\tanh(x(t)) + u(t)$ on $[0, \infty)$ starting at $x(0) \ge 0$ stays
nonnegative for all $t \ge 0$. -/
theorem tanhExample_nonneg_invariant {u x : ℝ → ℝ} (hu : ∀ t, -1 ≤ u t)
    (hx_cont : ContinuousOn x (Ici 0))
    (hx_deriv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt x (tanhExampleField u t (x t)) t)
    (hx0 : 0 ≤ x 0) :
    ∀ t ≥ 0, 0 ≤ x t := by
  intro t ht
  have hcomp := ode_comparison_le_of_le (a := 0) (b := t) (K := 0)
    (F := tanhExampleField u) (φ₁ := fun _ ↦ 0) (φ₂ := x)
    (φ₁' := fun _ ↦ 0) (φ₂' := fun s ↦ tanhExampleField u s (x s))
    le_rfl continuousOn_const (hx_cont.mono fun s hs ↦ hs.1)
    (fun s _ ↦ hasDerivAt_const s (0 : ℝ))
    (fun s hs ↦ hx_deriv s hs.1)
    (fun s _ y₁ y₂ hy ↦ by
      rw [tanhExampleField_def, tanhExampleField_def, zero_mul]
      have htm := strictMono_tanh.monotone hy
      linarith)
    (fun s _ ↦ by
      rw [tanhExampleField_def, Real.tanh_zero]
      linarith [hu s])
    (fun _ _ ↦ le_rfl) hx0
  exact hcomp t ⟨ht, le_rfl⟩

end FieldControlEquilibrium

/-! ### Subsolutions, supersolutions, and trapping estimates -/

section Barriers

private lemma continuous_tanhExampleControl : Continuous tanhExampleControl := by
  unfold tanhExampleControl; fun_prop

private lemma continuous_uncurry_tanhExampleField_control :
    Continuous (uncurry (tanhExampleField tanhExampleControl)) := by
  change Continuous fun p : ℝ × ℝ ↦ 1 - (3 / 2 : ℝ) * Real.tanh p.2 + tanhExampleControl p.1
  exact (continuous_const.sub (continuous_const.mul (continuous_tanh.comp continuous_snd))).add
    (continuous_tanhExampleControl.comp continuous_fst)

private lemma tanhExampleField_control_periodic (t x : ℝ) :
    tanhExampleField tanhExampleControl (t + 1) x = tanhExampleField tanhExampleControl t x := by
  simp only [tanhExampleField_def, tanhExampleControl_periodic t]

private lemma tanhExampleField_one_sided_lip (u : ℝ → ℝ) (t y₁ y₂ : ℝ) (hy : y₂ ≤ y₁) :
    tanhExampleField u t y₁ - tanhExampleField u t y₂ ≤ 0 * (y₁ - y₂) := by
  rw [tanhExampleField_def, tanhExampleField_def, zero_mul]
  have htm := strictMono_tanh.monotone hy
  linarith

/-- Explicit positive $1$-periodic subsolution of the sinusoidal system. -/
private noncomputable def tanhSub (t : ℝ) : ℝ :=
  2 / 3 + ((3 / 2 : ℝ) * Real.sin (2 * Real.pi * t) - 2 * Real.pi * Real.cos (2 * Real.pi * t)) /
    ((3 / 2 : ℝ) ^ 2 + (2 * Real.pi) ^ 2)

private lemma tanhSub_periodic : Function.Periodic tanhSub 1 := fun t ↦ by
  simp only [tanhSub, mul_add, mul_one, Real.sin_add_two_pi, Real.cos_add_two_pi]

private lemma tanhSub_gt_half (t : ℝ) : (1 / 2 : ℝ) < tanhSub t := by
  set a : ℝ := 3 / 2
  set b : ℝ := 2 * Real.pi
  set D : ℝ := a ^ 2 + b ^ 2
  set s : ℝ := Real.sin (b * t)
  set c : ℝ := Real.cos (b * t)
  have hpi : 3 < Real.pi := Real.pi_gt_three
  have hD_gt : 36 < D := by dsimp only [D, a, b]; nlinarith
  have hD_pos : 0 < D := by linarith
  have hsc : s ^ 2 + c ^ 2 = 1 := Real.sin_sq_add_cos_sq (b * t)
  have hlag : (a * s - b * c) ^ 2 ≤ D := by
    have hid : (a * s - b * c) ^ 2 + (b * s + a * c) ^ 2 = D * (s ^ 2 + c ^ 2) := by
      dsimp only [D]; ring
    rw [hsc, mul_one] at hid
    nlinarith [sq_nonneg (b * s + a * c)]
  have hlin : -D < 6 * (a * s - b * c) := by nlinarith
  have hdiv : (-1 : ℝ) / 6 < (a * s - b * c) / D := by
    rw [div_lt_div_iff₀ (by norm_num) hD_pos]
    linarith
  change 1 / 2 < 2 / 3 + (a * s - b * c) / D
  linarith

private lemma tanhSub_pos (t : ℝ) : 0 < tanhSub t :=
  lt_trans (by norm_num) (tanhSub_gt_half t)

private lemma hasDerivAt_tanhSub (t : ℝ) :
    HasDerivAt tanhSub (1 - (3 / 2 : ℝ) * tanhSub t + tanhExampleControl t) t := by
  set D : ℝ := (3 / 2 : ℝ) ^ 2 + (2 * Real.pi) ^ 2
  have hD_pos : 0 < D := by positivity
  have harg : HasDerivAt (fun r : ℝ ↦ 2 * Real.pi * r) (2 * Real.pi) t := by
    simpa only [mul_one] using (hasDerivAt_id' t).const_mul (2 * Real.pi)
  have hsin : HasDerivAt (fun r : ℝ ↦ Real.sin (2 * Real.pi * r))
      (Real.cos (2 * Real.pi * t) * (2 * Real.pi)) t := harg.sin
  have hcos : HasDerivAt (fun r : ℝ ↦ Real.cos (2 * Real.pi * r))
      (-(Real.sin (2 * Real.pi * t)) * (2 * Real.pi)) t := harg.cos
  have hnum : HasDerivAt
      (fun r : ℝ ↦ (3 / 2 : ℝ) * Real.sin (2 * Real.pi * r) -
        2 * Real.pi * Real.cos (2 * Real.pi * r))
      ((3 / 2 : ℝ) * (Real.cos (2 * Real.pi * t) * (2 * Real.pi)) -
        2 * Real.pi * (-(Real.sin (2 * Real.pi * t)) * (2 * Real.pi))) t :=
    (hsin.const_mul (3 / 2 : ℝ)).sub (hcos.const_mul (2 * Real.pi))
  have hfull : HasDerivAt tanhSub
      (((3 / 2 : ℝ) * (Real.cos (2 * Real.pi * t) * (2 * Real.pi)) -
        2 * Real.pi * (-(Real.sin (2 * Real.pi * t)) * (2 * Real.pi))) / D) t :=
    (hnum.div_const D).const_add (2 / 3 : ℝ)
  refine hfull.congr_deriv ?_
  rw [tanhSub, tanhExampleControl_def]
  have hD_ne : D ≠ 0 := hD_pos.ne'
  change ((3 / 2 : ℝ) * (Real.cos (2 * Real.pi * t) * (2 * Real.pi)) -
      2 * Real.pi * (-Real.sin (2 * Real.pi * t) * (2 * Real.pi))) / D =
    1 - (3 / 2 : ℝ) * (2 / 3 + ((3 / 2 : ℝ) * Real.sin (2 * Real.pi * t) -
      2 * Real.pi * Real.cos (2 * Real.pi * t)) / D) + Real.sin (2 * Real.pi * t)
  field_simp [hD_ne]
  dsimp only [D]
  ring

private lemma continuous_tanhSub : Continuous tanhSub :=
  continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_tanhSub t).continuousAt

private lemma tanhSub_subsolution (t : ℝ) :
    1 - (3 / 2 : ℝ) * tanhSub t + tanhExampleControl t ≤
      tanhExampleField tanhExampleControl t (tanhSub t) := by
  rw [tanhExampleField_def]
  have hle := tanh_le_self_of_nonneg (tanhSub_pos t).le
  linarith

/-- Periodic upper/lower oscillation barrier $y_C(t) = C - \frac{1}{2\pi}\cos(2\pi t)$. -/
private noncomputable def tanhBarrier (C t : ℝ) : ℝ :=
  C - (1 / (2 * Real.pi)) * Real.cos (2 * Real.pi * t)

private lemma tanhBarrier_periodic (C : ℝ) : Function.Periodic (tanhBarrier C) 1 := fun t ↦ by
  simp only [tanhBarrier, mul_add, mul_one, Real.cos_add_two_pi]

private lemma hasDerivAt_tanhBarrier (C t : ℝ) :
    HasDerivAt (tanhBarrier C) (tanhExampleControl t) t := by
  have harg : HasDerivAt (fun r : ℝ ↦ 2 * Real.pi * r) (2 * Real.pi) t := by
    simpa only [mul_one] using (hasDerivAt_id' t).const_mul (2 * Real.pi)
  have hcos : HasDerivAt (fun r : ℝ ↦ Real.cos (2 * Real.pi * r))
      (-(Real.sin (2 * Real.pi * t)) * (2 * Real.pi)) t := harg.cos
  have hsub : HasDerivAt (tanhBarrier C)
      (0 - (1 / (2 * Real.pi)) * (-(Real.sin (2 * Real.pi * t)) * (2 * Real.pi))) t :=
    (hasDerivAt_const t C).sub (hcos.const_mul (1 / (2 * Real.pi)))
  refine hsub.congr_deriv ?_
  rw [tanhExampleControl_def]
  have hpi : 2 * Real.pi ≠ 0 := Real.two_pi_pos.ne'
  field_simp [hpi]
  ring

private lemma continuous_tanhBarrier (C : ℝ) : Continuous (tanhBarrier C) :=
  continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_tanhBarrier C t).continuousAt

private lemma abs_osc_lt_sixth (t : ℝ) :
    |(1 / (2 * Real.pi)) * Real.cos (2 * Real.pi * t)| < 1 / 6 := by
  have hpi : 3 < Real.pi := Real.pi_gt_three
  have h2pi : (6 : ℝ) < 2 * Real.pi := by linarith
  have hinv : 1 / (2 * Real.pi) < 1 / 6 :=
    one_div_lt_one_div_of_lt (by norm_num) h2pi
  have hcos : |Real.cos (2 * Real.pi * t)| ≤ 1 := Real.abs_cos_le_one _
  rw [abs_mul, abs_of_pos (one_div_pos.mpr Real.two_pi_pos)]
  calc 1 / (2 * Real.pi) * |Real.cos (2 * Real.pi * t)|
      ≤ 1 / (2 * Real.pi) * 1 := mul_le_mul_of_nonneg_left hcos (by positivity)
    _ = 1 / (2 * Real.pi) := mul_one _
    _ < 1 / 6 := hinv

private lemma tanhBarrier_upper_supersol {C : ℝ} (hC : 2 ≤ C) (t : ℝ) :
    tanhExampleField tanhExampleControl t (tanhBarrier C t) ≤ tanhExampleControl t := by
  rw [tanhExampleField_def]
  have hosc := (abs_lt.mp (abs_osc_lt_sixth t)).2
  have hy : (3 / 2 : ℝ) < tanhBarrier C t := by
    dsimp only [tanhBarrier]; linarith
  have h3 : (3 : ℝ) < 2 * tanhBarrier C t := by linarith
  have hexp1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hexp3 : (8 : ℝ) ≤ Real.exp 3 := by
    have hpow : (2 : ℝ) ^ 3 ≤ Real.exp 1 ^ 3 := pow_le_pow_left₀ (by norm_num) hexp1 3
    have hmul : Real.exp 1 ^ 3 = Real.exp 3 := by
      rw [← Real.exp_nat_mul]; norm_num
    linarith
  have hexp_gt : (5 : ℝ) < Real.exp (2 * tanhBarrier C t) := by
    have hlt : Real.exp 3 < Real.exp (2 * tanhBarrier C t) := Real.exp_lt_exp.mpr h3
    linarith
  have htanh_gt : (2 / 3 : ℝ) < Real.tanh (tanhBarrier C t) := by
    rw [tanh_eq_exp_two_mul, div_lt_div_iff₀ (by norm_num) (by positivity)]
    linarith
  linarith

private lemma tanhBarrier_lower_subsol {C : ℝ} (hC : 2 ≤ C) (t : ℝ) :
    tanhExampleControl t ≤ tanhExampleField tanhExampleControl t (tanhBarrier (-C) t) := by
  rw [tanhExampleField_def]
  have hosc := (abs_lt.mp (abs_osc_lt_sixth t)).1
  have hy : tanhBarrier (-C) t < 0 := by
    dsimp only [tanhBarrier]; linarith
  have htanh_neg : Real.tanh (tanhBarrier (-C) t) < 0 := by
    simpa only [Real.tanh_zero] using strictMono_tanh hy
  linarith

private lemma tanhSub_zero_le_tanhBarrier_two_zero : tanhSub 0 ≤ tanhBarrier 2 0 := by
  have hsub0 : tanhSub 0 ≤ 2 / 3 := by
    simp only [tanhSub, mul_zero, Real.sin_zero, mul_zero, Real.cos_zero, mul_one, zero_sub,
      neg_div]
    have hpos : 0 < 2 * Real.pi / ((3 / 2 : ℝ) ^ 2 + (2 * Real.pi) ^ 2) := by positivity
    linarith
  have hosc := (abs_lt.mp (abs_osc_lt_sixth 0)).2
  have hsup0 : (11 / 6 : ℝ) < tanhBarrier 2 0 := by
    dsimp only [tanhBarrier]; linarith
  linarith

/-- Exponential contraction between two ordered solutions staying in `[-M, M]`. -/
private lemma sub_le_exp_neg_mul_of_sol_mem_Icc {u x₁ x₂ : ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hx₁_cont : ContinuousOn x₁ (Ici 0)) (hx₂_cont : ContinuousOn x₂ (Ici 0))
    (hx₁_deriv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt x₁ (tanhExampleField u t (x₁ t)) t)
    (hx₂_deriv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt x₂ (tanhExampleField u t (x₂ t)) t)
    (hx₁_bd : ∀ t ≥ 0, x₁ t ∈ Icc (-M) M) (hx₂_bd : ∀ t ≥ 0, x₂ t ∈ Icc (-M) M)
    (hinit : x₁ 0 ≤ x₂ 0) :
    ∀ t ≥ 0, x₁ t ≤ x₂ t ∧
      x₂ t - x₁ t ≤ Real.exp (-((3 / 2 : ℝ) / Real.cosh M ^ 2) * t) * (x₂ 0 - x₁ 0) := by
  intro t ht
  have hle : ∀ s ∈ Icc (0 : ℝ) t, x₁ s ≤ x₂ s :=
    ode_comparison_le_of_le (a := 0) (b := t) (K := 0) (F := tanhExampleField u)
      (φ₁ := x₁) (φ₂ := x₂)
      (φ₁' := fun s ↦ tanhExampleField u s (x₁ s))
      (φ₂' := fun s ↦ tanhExampleField u s (x₂ s))
      le_rfl (hx₁_cont.mono fun s hs ↦ hs.1) (hx₂_cont.mono fun s hs ↦ hs.1)
      (fun s hs ↦ hx₁_deriv s hs.1) (fun s hs ↦ hx₂_deriv s hs.1)
      (fun s _ y₁ y₂ hy ↦ tanhExampleField_one_sided_lip u s y₁ y₂ hy)
      (fun _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl) hinit
  refine ⟨hle t ⟨ht, le_rfl⟩, ?_⟩
  set c : ℝ := (3 / 2 : ℝ) / Real.cosh M ^ 2
  have hgr := TauCeti.le_mul_exp_integral_of_deriv_le_mul ht
    (f := fun s ↦ x₂ s - x₁ s)
    (f' := fun s ↦ tanhExampleField u s (x₂ s) - tanhExampleField u s (x₁ s))
    (q := fun _ ↦ -c)
    ((hx₂_cont.sub hx₁_cont).mono fun s hs ↦ hs.1) continuousOn_const intervalIntegrable_const
    (fun s hs ↦ (hx₂_deriv s hs.1).sub (hx₁_deriv s hs.1))
    fun s hs ↦ by
      have hs0 : 0 ≤ s := hs.1.le
      have hxs : x₁ s ≤ x₂ s := hle s (Ioo_subset_Icc_self hs)
      have htan := tanh_sub_ge_of_mem_Icc hM (hx₁_bd s hs0) (hx₂_bd s hs0) hxs
      have hdiff : tanhExampleField u s (x₂ s) - tanhExampleField u s (x₁ s) =
          -(3 / 2 : ℝ) * (Real.tanh (x₂ s) - Real.tanh (x₁ s)) := by
        simp only [tanhExampleField_def]; ring
      rw [hdiff]
      have hmul : (3 / 2 : ℝ) * ((1 / Real.cosh M ^ 2) * (x₂ s - x₁ s)) ≤
          (3 / 2 : ℝ) * (Real.tanh (x₂ s) - Real.tanh (x₁ s)) :=
        mul_le_mul_of_nonneg_left htan (by norm_num)
      have hc_eq : c * (x₂ s - x₁ s) = (3 / 2 : ℝ) * ((1 / Real.cosh M ^ 2) * (x₂ s - x₁ s)) := by
        dsimp only [c]; ring
      linarith
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm t (-c), mul_comm] at hgr
  exact hgr

/-- Symmetric exponential contraction between two solutions staying in `[-M, M]`. -/
private lemma abs_sub_le_exp_neg_mul_of_sol_mem_Icc {u x₁ x₂ : ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hx₁_cont : ContinuousOn x₁ (Ici 0)) (hx₂_cont : ContinuousOn x₂ (Ici 0))
    (hx₁_deriv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt x₁ (tanhExampleField u t (x₁ t)) t)
    (hx₂_deriv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt x₂ (tanhExampleField u t (x₂ t)) t)
    (hx₁_bd : ∀ t ≥ 0, x₁ t ∈ Icc (-M) M) (hx₂_bd : ∀ t ≥ 0, x₂ t ∈ Icc (-M) M) :
    ∀ t ≥ 0, |x₁ t - x₂ t| ≤
      Real.exp (-((3 / 2 : ℝ) / Real.cosh M ^ 2) * t) * |x₁ 0 - x₂ 0| := by
  rcases le_total (x₁ 0) (x₂ 0) with h0 | h0
  · intro t ht
    obtain ⟨hle, hbd⟩ := sub_le_exp_neg_mul_of_sol_mem_Icc hM hx₁_cont hx₂_cont
      hx₁_deriv hx₂_deriv hx₁_bd hx₂_bd h0 t ht
    rw [abs_sub_comm (x₁ t), abs_sub_comm (x₁ 0), abs_of_nonneg (sub_nonneg.mpr hle),
      abs_of_nonneg (sub_nonneg.mpr h0)]
    exact hbd
  · intro t ht
    obtain ⟨hle, hbd⟩ := sub_le_exp_neg_mul_of_sol_mem_Icc hM hx₂_cont hx₁_cont
      hx₂_deriv hx₁_deriv hx₂_bd hx₁_bd h0 t ht
    rw [abs_of_nonneg (sub_nonneg.mpr hle), abs_of_nonneg (sub_nonneg.mpr h0)]
    exact hbd

end Barriers

/-! ### Existence, uniqueness, positivity, and global attraction of the periodic solution -/

section PeriodicSolution

/-- Existence of a strictly positive $1$-periodic solution bounded between `tanhSub` and
`tanhBarrier 2`. -/
private lemma exists_pos_tanhExamplePeriodicSol :
    ∃ γ : ℝ → ℝ,
      IsNonautPeriodicODESol 1 (tanhExampleField tanhExampleControl) γ ∧
      ∀ t, 0 < γ t ∧ γ t ≤ 3 := by
  let f := tanhExampleField tanhExampleControl
  have hf_cont : ∀ x, ContinuousOn (fun t ↦ f t x) (Icc (0 : ℝ) (0 + 1)) := fun x ↦
    (continuous_uncurry_tanhExampleField_control.comp
      (continuous_id.prodMk continuous_const)).continuousOn
  have hf_lip : ∀ t ∈ Icc (0 : ℝ) (0 + 1), LipschitzWith (3 / 2 : ℝ≥0) (f t) := fun t _ ↦
    lipschitzWith_tanhExampleField tanhExampleControl t
  let P : ℝ → ℝ := poincareReturnMap f 0 1
  have hP_cont : Continuous P := continuous_poincareReturnMap zero_le_one hf_cont hf_lip
  have htrap : ∀ x₀ ∈ Icc (tanhSub 0) (tanhBarrier 2 0),
      ∃ x : ℝ → ℝ, ContinuousOn x (Icc 0 1) ∧ x 0 = x₀ ∧
        IsNonautODESolOn f x (Icc 0 1) ∧ x 1 = P x₀ ∧
        ∀ t ∈ Icc (0 : ℝ) 1, tanhSub t ≤ x t ∧ x t ≤ tanhBarrier 2 t := by
    intro x₀ hx₀
    obtain ⟨x, hx_cont, hx_init, hx_sol, hx_end, -⟩ :=
      poincareReturnMap_spec zero_le_one hf_cont hf_lip x₀
    rw [zero_add] at hx_cont hx_sol hx_end
    have hlow : ∀ t ∈ Icc (0 : ℝ) 1, tanhSub t ≤ x t :=
      ode_comparison_le_of_le (a := 0) (b := 1) (K := 0) (F := f)
        (φ₁ := tanhSub) (φ₂ := x)
        (φ₁' := fun t ↦ 1 - (3 / 2 : ℝ) * tanhSub t + tanhExampleControl t)
        (φ₂' := fun t ↦ f t (x t))
        le_rfl continuous_tanhSub.continuousOn hx_cont
        (fun t _ ↦ hasDerivAt_tanhSub t)
        (fun t ht ↦ hx_sol.hasDerivAt_of_mem_interior (by rwa [interior_Icc]))
        (fun t _ y₁ y₂ hy ↦ tanhExampleField_one_sided_lip tanhExampleControl t y₁ y₂ hy)
        (fun t _ ↦ tanhSub_subsolution t) (fun _ _ ↦ le_rfl) (hx_init.symm ▸ hx₀.1)
    have hhigh : ∀ t ∈ Icc (0 : ℝ) 1, x t ≤ tanhBarrier 2 t :=
      ode_comparison_le_of_le (a := 0) (b := 1) (K := 0) (F := f)
        (φ₁ := x) (φ₂ := tanhBarrier 2)
        (φ₁' := fun t ↦ f t (x t)) (φ₂' := tanhExampleControl)
        le_rfl hx_cont (continuous_tanhBarrier 2).continuousOn
        (fun t ht ↦ hx_sol.hasDerivAt_of_mem_interior (by rwa [interior_Icc]))
        (fun t _ ↦ hasDerivAt_tanhBarrier 2 t)
        (fun t _ y₁ y₂ hy ↦ tanhExampleField_one_sided_lip tanhExampleControl t y₁ y₂ hy)
        (fun _ _ ↦ le_rfl)
        (fun t _ ↦ tanhBarrier_upper_supersol le_rfl t) (hx_init.symm ▸ hx₀.2)
    exact ⟨x, hx_cont, hx_init, hx_sol, hx_end, fun t ht ↦ ⟨hlow t ht, hhigh t ht⟩⟩
  have hPa : tanhSub 0 ≤ P (tanhSub 0) := by
    obtain ⟨x, -, -, -, hx_end, hbd⟩ :=
      htrap (tanhSub 0) ⟨le_rfl, tanhSub_zero_le_tanhBarrier_two_zero⟩
    have h1 := (hbd 1 ⟨zero_le_one, le_rfl⟩).1
    have hper : tanhSub 1 = tanhSub 0 := by simpa only [zero_add] using tanhSub_periodic 0
    linarith
  have hPb : P (tanhBarrier 2 0) ≤ tanhBarrier 2 0 := by
    obtain ⟨x, -, -, -, hx_end, hbd⟩ :=
      htrap (tanhBarrier 2 0) ⟨tanhSub_zero_le_tanhBarrier_two_zero, le_rfl⟩
    have h1 := (hbd 1 ⟨zero_le_one, le_rfl⟩).2
    have hper : tanhBarrier 2 1 = tanhBarrier 2 0 := by
      simpa only [zero_add] using tanhBarrier_periodic 2 0
    linarith
  have hivt : (0 : ℝ) ∈ (fun z ↦ P z - z) '' Icc (tanhSub 0) (tanhBarrier 2 0) :=
    intermediate_value_Icc' tanhSub_zero_le_tanhBarrier_two_zero
      (hP_cont.sub continuous_id).continuousOn
      ⟨by change P (tanhBarrier 2 0) - tanhBarrier 2 0 ≤ 0; linarith,
       by change 0 ≤ P (tanhSub 0) - tanhSub 0; linarith⟩
  obtain ⟨xStar, hxStar_mem, hxStar_eq⟩ := hivt
  have hfix : P xStar = xStar := sub_eq_zero.mp hxStar_eq
  obtain ⟨x, -, hx_init, hx_sol, hx_end, hbd⟩ := htrap xStar hxStar_mem
  have hx_mem : ∀ t ∈ Icc (0 : ℝ) (0 + 1), x t ∈ {y : ℝ | 0 < y ∧ y ≤ 3} := by
    intro t ht
    rw [zero_add] at ht
    obtain ⟨hl, hu⟩ := hbd t ht
    refine ⟨lt_of_lt_of_le (tanhSub_pos t) hl, ?_⟩
    have hosc := (abs_lt.mp (abs_osc_lt_sixth t)).1
    have hup : tanhBarrier 2 t ≤ 3 := by dsimp only [tanhBarrier]; linarith
    exact hu.trans hup
  have hx_eq : x (0 + 1) = x 0 := by rw [zero_add, hx_end, hfix, hx_init]
  obtain ⟨γ, hγ_per, -, hγ_mem⟩ := exists_isNonautPeriodicODESol_of_eq_endpoint
    (t₀ := 0) (ω := 1) (K := {y : ℝ | 0 < y ∧ y ≤ 3}) zero_lt_one
    tanhExampleField_control_periodic hx_mem (by simpa only [zero_add] using hx_sol) hx_eq
  exact ⟨γ, hγ_per, hγ_mem⟩

private lemma eq_of_isNonautPeriodicODESol_le {γ₁ γ₂ : ℝ → ℝ}
    (h₁ : IsNonautPeriodicODESol 1 (tanhExampleField tanhExampleControl) γ₁)
    (h₂ : IsNonautPeriodicODESol 1 (tanhExampleField tanhExampleControl) γ₂)
    (h0 : γ₁ 0 ≤ γ₂ 0) : γ₁ = γ₂ := by
  have hle : ∀ t ∈ Icc (0 : ℝ) 1, γ₁ t ≤ γ₂ t :=
    ode_comparison_le_of_le (a := 0) (b := 1) (K := 0)
      (F := tanhExampleField tanhExampleControl) (φ₁ := γ₁) (φ₂ := γ₂)
      (φ₁' := fun t ↦ tanhExampleField tanhExampleControl t (γ₁ t))
      (φ₂' := fun t ↦ tanhExampleField tanhExampleControl t (γ₂ t))
      le_rfl h₁.continuous.continuousOn h₂.continuous.continuousOn
      (fun t _ ↦ h₁.2 t) (fun t _ ↦ h₂.2 t)
      (fun t _ y₁ y₂ hy ↦ tanhExampleField_one_sided_lip tanhExampleControl t y₁ y₂ hy)
      (fun _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl) h0
  let h : ℝ → ℝ := fun t ↦ Real.tanh (γ₂ t) - Real.tanh (γ₁ t)
  have hh_cont : Continuous h :=
    (continuous_tanh.comp h₂.continuous).sub (continuous_tanh.comp h₁.continuous)
  have hd_deriv : ∀ t ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun s ↦ γ₂ s - γ₁ s) (-(3 / 2 : ℝ) * h t) t := fun t _ ↦ by
    refine ((h₂.2 t).sub (h₁.2 t)).congr_deriv ?_
    simp only [tanhExampleField_def, h]; ring
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hd_deriv
    ((continuous_const.mul hh_cont).intervalIntegrable 0 1)
  have hper_eq : (γ₂ 1 - γ₁ 1) - (γ₂ 0 - γ₁ 0) = 0 := by
    have h1' : γ₁ 1 = γ₁ 0 := by simpa only [zero_add] using h₁.1 0
    have h2' : γ₂ 1 = γ₂ 0 := by simpa only [zero_add] using h₂.1 0
    linarith
  rw [hper_eq, intervalIntegral.integral_const_mul] at hint
  have hint0 : ∫ t in (0 : ℝ)..1, h t = 0 :=
    (mul_eq_zero.mp hint).resolve_left (by norm_num)
  have heq_Icc : ∀ t ∈ Icc (0 : ℝ) 1, γ₁ t = γ₂ t := by
    intro t ht
    by_contra hne
    have hlt : γ₁ t < γ₂ t := lt_of_le_of_ne (hle t ht) hne
    have hpos_int : (∫ s in (0 : ℝ)..1, (0 : ℝ)) < ∫ s in (0 : ℝ)..1, h s :=
      intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt zero_lt_one
        continuousOn_const hh_cont.continuousOn
        (fun s hs ↦ sub_nonneg.mpr (strictMono_tanh.monotone (hle s (Ioc_subset_Icc_self hs))))
        ⟨t, ht, sub_pos.mpr (strictMono_tanh hlt)⟩
    rw [intervalIntegral.integral_zero, hint0] at hpos_int
    exact lt_irrefl 0 hpos_int
  funext t
  set k : ℤ := ⌊t⌋
  have hr : t - (k : ℝ) ∈ Icc (0 : ℝ) 1 :=
    ⟨sub_nonneg.mpr (Int.floor_le t), by linarith [Int.lt_floor_add_one t]⟩
  have h1t : γ₁ t = γ₁ (t - (k : ℝ)) := by
    have hp := h₁.1.int_mul k (t - (k : ℝ))
    simpa only [mul_one, sub_add_cancel] using hp
  have h2t : γ₂ t = γ₂ (t - (k : ℝ)) := by
    have hp := h₂.1.int_mul k (t - (k : ℝ))
    simpa only [mul_one, sub_add_cancel] using hp
  rw [h1t, h2t, heq_Icc _ hr]

/-- The scalar control system $\dot x(t) = 1 - \frac{3}{2}\tanh(x(t)) + \sin(2\pi t)$ admits a
unique global $1$-periodic solution $\gamma : \mathbb{R} \to \mathbb{R}$. -/
theorem existsUnique_tanhExamplePeriodicSol :
    ∃! γ : ℝ → ℝ, IsNonautPeriodicODESol 1 (tanhExampleField tanhExampleControl) γ := by
  obtain ⟨γ₀, hγ₀, -⟩ := exists_pos_tanhExamplePeriodicSol
  refine ⟨γ₀, hγ₀, fun γ hγ ↦ ?_⟩
  rcases le_total (γ 0) (γ₀ 0) with hle | hle
  · exact eq_of_isNonautPeriodicODESol_le hγ hγ₀ hle
  · exact (eq_of_isNonautPeriodicODESol_le hγ₀ hγ hle).symm

/-- The unique $1$-periodic solution $\gamma$ of $\dot x(t) = 1 - \frac{3}{2}\tanh(x(t)) + \sin(2\pi
t)$. -/
noncomputable def tanhExamplePeriodicSol : ℝ → ℝ :=
  existsUnique_tanhExamplePeriodicSol.choose

/-- `Papers.«arxiv-2210.10404».tanhExamplePeriodicSol` is a global $1$-periodic ODE solution of
`Papers.«arxiv-2210.10404».tanhExampleField tanhExampleControl`. -/
theorem isNonautPeriodicODESol_tanhExamplePeriodicSol :
    IsNonautPeriodicODESol 1 (tanhExampleField tanhExampleControl) tanhExamplePeriodicSol :=
  existsUnique_tanhExamplePeriodicSol.choose_spec.1

/-- Any global $1$-periodic ODE solution of `Papers.«arxiv-2210.10404».tanhExampleField
tanhExampleControl` coincides with `Papers.«arxiv-2210.10404».tanhExamplePeriodicSol`. -/
theorem eq_tanhExamplePeriodicSol_of_isNonautPeriodicODESol {γ : ℝ → ℝ}
    (hγ : IsNonautPeriodicODESol 1 (tanhExampleField tanhExampleControl) γ) :
    γ = tanhExamplePeriodicSol :=
  existsUnique_tanhExamplePeriodicSol.choose_spec.2 γ hγ

private lemma tanhExamplePeriodicSol_bounds (t : ℝ) :
    0 < tanhExamplePeriodicSol t ∧ tanhExamplePeriodicSol t ≤ 3 := by
  obtain ⟨γ₀, hγ₀, hbd⟩ := exists_pos_tanhExamplePeriodicSol
  rw [← eq_tanhExamplePeriodicSol_of_isNonautPeriodicODESol hγ₀]
  exact hbd t

/-- The unique $1$-periodic solution `Papers.«arxiv-2210.10404».tanhExamplePeriodicSol` is strictly
positive for all $t \in \mathbb{R}$. -/
theorem tanhExamplePeriodicSol_pos (t : ℝ) : 0 < tanhExamplePeriodicSol t :=
  (tanhExamplePeriodicSol_bounds t).1

/-- The unique $1$-periodic solution `Papers.«arxiv-2210.10404».tanhExamplePeriodicSol` is
non-constant. -/
theorem tanhExamplePeriodicSol_not_const :
    ¬ ∃ c, ∀ t, tanhExamplePeriodicSol t = c := by
  rintro ⟨c, hc⟩
  have hfun : tanhExamplePeriodicSol = fun _ ↦ c := funext hc
  have hzero : ∀ t : ℝ, tanhExampleField tanhExampleControl t c = 0 := fun t ↦ by
    have hd1 := isNonautPeriodicODESol_tanhExamplePeriodicSol.2 t
    rw [hfun] at hd1
    exact hd1.unique (hasDerivAt_const t c)
  have h0 := hzero 0
  have hq := hzero (1 / 4)
  simp only [tanhExampleField_def, tanhExampleControl_def, mul_zero, Real.sin_zero, add_zero] at h0
  have hsin : Real.sin (2 * Real.pi * (1 / 4 : ℝ)) = 1 := by
    rw [show 2 * Real.pi * (1 / 4 : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two]
  simp only [tanhExampleField_def, tanhExampleControl_def, hsin] at hq
  linarith

/-- **Global exponential convergence to the periodic orbit**: every solution $x$ of $\dot x(t) = 1 -
\frac{3}{2}\tanh(x(t)) + \sin(2\pi t)$ on $[0, \infty)$ converges exponentially to
`Papers.«arxiv-2210.10404».tanhExamplePeriodicSol`. -/
theorem tanhExamplePeriodicSol_ges {x : ℝ → ℝ}
    (hx_cont : ContinuousOn x (Ici 0))
    (hx_deriv : ∀ t ∈ Ioi (0 : ℝ),
      HasDerivAt x (tanhExampleField tanhExampleControl t (x t)) t) :
    ∃ c > 0, ∀ t ≥ 0,
      |x t - tanhExamplePeriodicSol t| ≤
        Real.exp (-c * t) * |x 0 - tanhExamplePeriodicSol 0| := by
  set C : ℝ := max 2 (|x 0| + 1)
  have hC2 : 2 ≤ C := le_max_left _ _
  have hCx : |x 0| + 1 ≤ C := le_max_right _ _
  have hosc0 := abs_lt.mp (abs_osc_lt_sixth 0)
  have hlow0 : tanhBarrier (-C) 0 ≤ x 0 := by
    have hx0 : -|x 0| ≤ x 0 := neg_abs_le (x 0)
    dsimp only [tanhBarrier]; linarith
  have hhigh0 : x 0 ≤ tanhBarrier C 0 := by
    have hx0 : x 0 ≤ |x 0| := le_abs_self (x 0)
    dsimp only [tanhBarrier]; linarith
  set M : ℝ := C + 1
  have hM : 0 ≤ M := by linarith
  have hx_bd : ∀ t ≥ 0, x t ∈ Icc (-M) M := fun t ht ↦ by
    have hlow := ode_comparison_le_of_le (a := 0) (b := t) (K := 0)
      (F := tanhExampleField tanhExampleControl) (φ₁ := tanhBarrier (-C)) (φ₂ := x)
      (φ₁' := tanhExampleControl)
      (φ₂' := fun s ↦ tanhExampleField tanhExampleControl s (x s))
      le_rfl (continuous_tanhBarrier (-C)).continuousOn (hx_cont.mono fun s hs ↦ hs.1)
      (fun s _ ↦ hasDerivAt_tanhBarrier (-C) s) (fun s hs ↦ hx_deriv s hs.1)
      (fun s _ y₁ y₂ hy ↦ tanhExampleField_one_sided_lip tanhExampleControl s y₁ y₂ hy)
      (fun s _ ↦ tanhBarrier_lower_subsol hC2 s) (fun _ _ ↦ le_rfl) hlow0 t ⟨ht, le_rfl⟩
    have hhigh := ode_comparison_le_of_le (a := 0) (b := t) (K := 0)
      (F := tanhExampleField tanhExampleControl) (φ₁ := x) (φ₂ := tanhBarrier C)
      (φ₁' := fun s ↦ tanhExampleField tanhExampleControl s (x s))
      (φ₂' := tanhExampleControl)
      le_rfl (hx_cont.mono fun s hs ↦ hs.1) (continuous_tanhBarrier C).continuousOn
      (fun s hs ↦ hx_deriv s hs.1) (fun s _ ↦ hasDerivAt_tanhBarrier C s)
      (fun s _ y₁ y₂ hy ↦ tanhExampleField_one_sided_lip tanhExampleControl s y₁ y₂ hy)
      (fun _ _ ↦ le_rfl) (fun s _ ↦ tanhBarrier_upper_supersol hC2 s) hhigh0 t ⟨ht, le_rfl⟩
    have hosct := abs_lt.mp (abs_osc_lt_sixth t)
    dsimp only [tanhBarrier, M] at hlow hhigh ⊢
    exact ⟨by linarith, by linarith⟩
  have hγ_bd : ∀ t ≥ 0, tanhExamplePeriodicSol t ∈ Icc (-M) M := fun t _ ↦ by
    obtain ⟨hp, h3⟩ := tanhExamplePeriodicSol_bounds t
    dsimp only [M]
    exact ⟨by linarith, by linarith⟩
  refine ⟨(3 / 2 : ℝ) / Real.cosh M ^ 2, by positivity,
    abs_sub_le_exp_neg_mul_of_sol_mem_Icc hM hx_cont
      isNonautPeriodicODESol_tanhExamplePeriodicSol.continuous.continuousOn
      hx_deriv (fun t _ ↦ isNonautPeriodicODESol_tanhExamplePeriodicSol.2 t) hx_bd hγ_bd⟩

/-- For every initial condition $x_0 \in \mathbb{R}$, the canonical global flow
`ODE.nonautFlowGlobal (tanhExampleField tanhExampleControl) 0 x₀` converges exponentially to
`Papers.«arxiv-2210.10404».tanhExamplePeriodicSol`. -/
theorem nonautFlowGlobal_tanhExample_ges (x₀ : ℝ) :
    ∃ c > 0, ∀ t ≥ 0,
      |nonautFlowGlobal (tanhExampleField tanhExampleControl) 0 x₀ t -
        tanhExamplePeriodicSol t| ≤
        Real.exp (-c * t) * |x₀ - tanhExamplePeriodicSol 0| := by
  have hlip : ∀ τ : ℝ, ∀ y z : ℝ,
      ‖tanhExampleField tanhExampleControl τ y - tanhExampleField tanhExampleControl τ z‖ ≤
        (3 / 2 : ℝ) * ‖y - z‖ := fun τ y z ↦ by
    simpa only [NNReal.coe_ofNat, NNReal.coe_div, dist_eq_norm] using
      (lipschitzWith_tanhExampleField tanhExampleControl τ).dist_le_mul y z
  have hderiv : ∀ t : ℝ,
      HasDerivAt (nonautFlowGlobal (tanhExampleField tanhExampleControl) 0 x₀)
        (tanhExampleField tanhExampleControl t
          (nonautFlowGlobal (tanhExampleField tanhExampleControl) 0 x₀ t)) t :=
    hasDerivAt_nonautFlowGlobal continuous_uncurry_tanhExampleField_control hlip 0 x₀
  have hcont : ContinuousOn (nonautFlowGlobal (tanhExampleField tanhExampleControl) 0 x₀) (Ici 0) :=
    (continuous_iff_continuousAt.mpr fun t ↦ (hderiv t).continuousAt).continuousOn
  simpa only [nonautFlowGlobal_init] using
    tanhExamplePeriodicSol_ges hcont (fun t _ ↦ hderiv t)

/-- **Global exponential convergence under constant zero control**: every solution $x$ of $\dot x(t)
= 1 - \frac{3}{2}\tanh(x(t))$ on $[0, \infty)$ converges exponentially to the equilibrium
`Papers.«arxiv-2210.10404».tanhExampleEquilibrium`. -/
theorem tanhExampleEquilibrium_ges {x : ℝ → ℝ}
    (hx_cont : ContinuousOn x (Ici 0))
    (hx_deriv : ∀ t ∈ Ioi (0 : ℝ),
      HasDerivAt x (tanhExampleField (fun _ ↦ 0) t (x t)) t) :
    ∃ c > 0, ∀ t ≥ 0,
      |x t - tanhExampleEquilibrium| ≤
        Real.exp (-c * t) * |x 0 - tanhExampleEquilibrium| := by
  set M : ℝ := max tanhExampleEquilibrium (|x 0| + 1)
  have hMe : tanhExampleEquilibrium ≤ M := le_max_left _ _
  have hMx : |x 0| + 1 ≤ M := le_max_right _ _
  have hM : 0 ≤ M := le_trans tanhExampleEquilibrium_pos.le hMe
  have hnegM : -M < 0 := by linarith [tanhExampleEquilibrium_pos]
  have hx_bd : ∀ t ≥ 0, x t ∈ Icc (-M) M := fun t ht ↦ by
    have hlow := ode_comparison_le_of_le (a := 0) (b := t) (K := 0)
      (F := tanhExampleField (fun _ ↦ 0)) (φ₁ := fun _ ↦ -M) (φ₂ := x)
      (φ₁' := fun _ ↦ 0) (φ₂' := fun s ↦ tanhExampleField (fun _ ↦ 0) s (x s))
      le_rfl continuousOn_const (hx_cont.mono fun s hs ↦ hs.1)
      (fun s _ ↦ hasDerivAt_const s (-M)) (fun s hs ↦ hx_deriv s hs.1)
      (fun s _ y₁ y₂ hy ↦ tanhExampleField_one_sided_lip (fun _ ↦ 0) s y₁ y₂ hy)
      (fun s _ ↦ by
        rw [tanhExampleField_def, add_zero]
        have ht_neg : Real.tanh (-M) < 0 := by
          simpa only [Real.tanh_zero] using strictMono_tanh hnegM
        linarith)
      (fun _ _ ↦ le_rfl) (by linarith [neg_abs_le (x 0)]) t ⟨ht, le_rfl⟩
    have hhigh := ode_comparison_le_of_le (a := 0) (b := t) (K := 0)
      (F := tanhExampleField (fun _ ↦ 0)) (φ₁ := x) (φ₂ := fun _ ↦ M)
      (φ₁' := fun s ↦ tanhExampleField (fun _ ↦ 0) s (x s)) (φ₂' := fun _ ↦ 0)
      le_rfl (hx_cont.mono fun s hs ↦ hs.1) continuousOn_const
      (fun s hs ↦ hx_deriv s hs.1) (fun s _ ↦ hasDerivAt_const s M)
      (fun s _ y₁ y₂ hy ↦ tanhExampleField_one_sided_lip (fun _ ↦ 0) s y₁ y₂ hy)
      (fun _ _ ↦ le_rfl)
      (fun s _ ↦ by
        rw [tanhExampleField_def, add_zero]
        have htm : 2 / 3 ≤ Real.tanh M := by
          simpa only [tanh_tanhExampleEquilibrium] using strictMono_tanh.monotone hMe
        linarith)
      (by linarith [le_abs_self (x 0)]) t ⟨ht, le_rfl⟩
    exact ⟨hlow, hhigh⟩
  have he_deriv : ∀ t ∈ Ioi (0 : ℝ),
      HasDerivAt (fun _ : ℝ ↦ tanhExampleEquilibrium)
        (tanhExampleField (fun _ ↦ 0) t tanhExampleEquilibrium) t := fun t _ ↦ by
    rw [(tanhExampleField_zero_eq_zero_iff t tanhExampleEquilibrium).mpr rfl]
    exact hasDerivAt_const t tanhExampleEquilibrium
  have he_bd : ∀ t : ℝ, t ≥ 0 → tanhExampleEquilibrium ∈ Icc (-M) M := fun _ _ ↦
    ⟨by linarith [tanhExampleEquilibrium_pos], hMe⟩
  exact ⟨(3 / 2 : ℝ) / Real.cosh M ^ 2, by positivity,
    abs_sub_le_exp_neg_mul_of_sol_mem_Icc hM hx_cont continuousOn_const hx_deriv he_deriv
      hx_bd he_bd⟩

end PeriodicSolution

/-! ### Rigorous analytic proof of strict gain of entrainment -/

section StrictGOE

/-- Integrating $\dot\gamma(t) = 1 - \frac{3}{2}\tanh(\gamma(t)) + \sin(2\pi t)$ over $[0, 1]$
yields the exact period average $\int_0^1 \tanh(\gamma(t))\,dt = 2/3$. -/
@[simp]
theorem periodAverage_tanh_tanhExamplePeriodicSol :
    Dynamics.periodAverage 1 (fun t ↦ Real.tanh (tanhExamplePeriodicSol t)) = 2 / 3 := by
  let γ := tanhExamplePeriodicSol
  have hγ := isNonautPeriodicODESol_tanhExamplePeriodicSol
  have hcont_tanh : Continuous (fun t ↦ Real.tanh (γ t)) := continuous_tanh.comp hγ.continuous
  have hcont_rhs : Continuous (fun t ↦ tanhExampleField tanhExampleControl t (γ t)) :=
    (continuous_const.sub (continuous_const.mul hcont_tanh)).add continuous_tanhExampleControl
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ ↦ hγ.2 t) (hcont_rhs.intervalIntegrable 0 1)
  have hper : γ 1 - γ 0 = 0 := by
    have h1 : γ 1 = γ 0 := by simpa only [zero_add] using hγ.1 0
    linarith
  rw [hper] at hftc
  have havg0 : Dynamics.periodAverage 1 (fun t ↦ tanhExampleField tanhExampleControl t (γ t)) =
      0 := by
    rw [Dynamics.periodAverage_def, hftc, mul_zero]
  have hsplit : Dynamics.periodAverage 1 (fun t ↦ tanhExampleField tanhExampleControl t (γ t)) =
      1 - (3 / 2 : ℝ) * Dynamics.periodAverage 1 (fun t ↦ Real.tanh (γ t)) +
        Dynamics.periodAverage 1 tanhExampleControl := by
    have hi1 : IntervalIntegrable (fun _ : ℝ ↦ (1 : ℝ)) volume 0 1 := intervalIntegrable_const
    have hi2 : IntervalIntegrable (fun t ↦ (3 / 2 : ℝ) * Real.tanh (γ t)) volume 0 1 :=
      (continuous_const.mul hcont_tanh).intervalIntegrable 0 1
    have hi3 : IntervalIntegrable tanhExampleControl volume 0 1 :=
      continuous_tanhExampleControl.intervalIntegrable 0 1
    have hfun : (fun t ↦ tanhExampleField tanhExampleControl t (γ t)) =
        fun t ↦ (1 - (3 / 2 : ℝ) * Real.tanh (γ t)) + tanhExampleControl t := rfl
    rw [hfun, Dynamics.periodAverage_add (hi1.sub hi2) hi3,
      Dynamics.periodAverage_sub hi1 hi2,
      Dynamics.periodAverage_const one_ne_zero 1,
      Dynamics.periodAverage_smul]
  rw [hsplit, periodAverage_tanhExampleControl] at havg0
  linarith

/-- **Strict gain of entrainment (GOE)** for $\dot x(t) = 1 - \frac{3}{2}\tanh(x(t)) + \sin(2\pi
t)$: the period average of the unique $1$-periodic solution $\gamma$ is strictly greater than the
constant-control equilibrium $e = \frac{1}{2}\log 5$. -/
theorem tanhExample_strict_goe :
    tanhExampleEquilibrium < Dynamics.periodAverage 1 tanhExamplePeriodicSol := by
  let γ := tanhExamplePeriodicSol
  have hγ := isNonautPeriodicODESol_tanhExamplePeriodicSol
  set m : ℝ := Dynamics.periodAverage 1 γ
  have hm_pos : 0 < m := by
    dsimp only [m]
    rw [Dynamics.periodAverage_def, inv_one, one_mul]
    exact intervalIntegral.intervalIntegral_pos_of_pos
      (hγ.continuous.intervalIntegrable 0 1) tanhExamplePeriodicSol_pos zero_lt_one
  have hex_ne : ∃ t₀ ∈ Icc (0 : ℝ) 1, γ t₀ ≠ m := by
    by_contra hall
    push Not at hall
    apply tanhExamplePeriodicSol_not_const
    refine ⟨m, fun t ↦ ?_⟩
    set k : ℤ := ⌊t⌋
    have hr : t - (k : ℝ) ∈ Icc (0 : ℝ) 1 :=
      ⟨sub_nonneg.mpr (Int.floor_le t), by linarith [Int.lt_floor_add_one t]⟩
    have hshift : γ t = γ (t - (k : ℝ)) := by
      have hp := hγ.1.int_mul k (t - (k : ℝ))
      simpa only [mul_one, sub_add_cancel] using hp
    change γ t = m
    rw [hshift]
    exact hall _ hr
  obtain ⟨t₀, ht₀_mem, ht₀_ne⟩ := hex_ne
  let L : ℝ → ℝ := fun t ↦ Real.tanh m + (1 / Real.cosh m ^ 2) * (γ t - m)
  have hcont_tanh : Continuous (fun t ↦ Real.tanh (γ t)) := continuous_tanh.comp hγ.continuous
  have hcont_L : Continuous L :=
    continuous_const.add (continuous_const.mul (hγ.continuous.sub continuous_const))
  have hlt_int : (∫ t in (0 : ℝ)..1, Real.tanh (γ t)) < ∫ t in (0 : ℝ)..1, L t :=
    intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt zero_lt_one
      hcont_tanh.continuousOn hcont_L.continuousOn
      (fun t _ ↦ tanh_le_tangent_of_pos hm_pos (tanhExamplePeriodicSol_pos t).le)
      ⟨t₀, ht₀_mem, tanh_lt_tangent_of_pos_of_ne hm_pos (tanhExamplePeriodicSol_pos t₀).le ht₀_ne⟩
  have hlhs : (∫ t in (0 : ℝ)..1, Real.tanh (γ t)) = Real.tanh tanhExampleEquilibrium := by
    have havg := periodAverage_tanh_tanhExamplePeriodicSol
    rw [Dynamics.periodAverage_def, inv_one, one_mul] at havg
    rw [havg, tanh_tanhExampleEquilibrium]
  have hrhs : (∫ t in (0 : ℝ)..1, L t) = Real.tanh m := by
    have havgL : Dynamics.periodAverage 1 L = Real.tanh m := by
      have h1 : IntervalIntegrable (fun _ : ℝ ↦ Real.tanh m) volume 0 1 :=
        intervalIntegrable_const
      have h2 : IntervalIntegrable (fun t ↦ (1 / Real.cosh m ^ 2) * (γ t - m)) volume 0 1 :=
        (continuous_const.mul (hγ.continuous.sub continuous_const)).intervalIntegrable 0 1
      have h3 : IntervalIntegrable γ volume 0 1 := hγ.continuous.intervalIntegrable 0 1
      have h4 : IntervalIntegrable (fun _ : ℝ ↦ m) volume 0 1 := intervalIntegrable_const
      change Dynamics.periodAverage 1 (fun t ↦ Real.tanh m + (1 / Real.cosh m ^ 2) * (γ t - m)) = _
      rw [Dynamics.periodAverage_add h1 h2, Dynamics.periodAverage_const one_ne_zero,
        Dynamics.periodAverage_smul, Dynamics.periodAverage_sub h3 h4,
        Dynamics.periodAverage_const one_ne_zero]
      change Real.tanh m + (1 / Real.cosh m ^ 2) * (m - m) = Real.tanh m
      ring
    rw [Dynamics.periodAverage_def, inv_one, one_mul] at havgL
    exact havgL
  rw [hlhs, hrhs] at hlt_int
  exact strictMono_tanh.lt_iff_lt.mp hlt_int

end StrictGOE

end Papers.arxiv_2210_10404
