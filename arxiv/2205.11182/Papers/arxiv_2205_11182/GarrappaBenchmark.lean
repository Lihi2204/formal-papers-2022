module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P. Amodio, L. Brugnano, F. Iavernaro, "A
   note on a stable algorithm for computing the fractional integrals of orthogonal polynomials",
   arXiv:2205.11182, https://arxiv.org/abs/2205.11182, DOI:
   https://doi.org/10.1016/j.aml.2022.108338. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_11182.Defs

/-!
# Garrappa's Non-Smooth Benchmark Fractional Initial Value Problem

Formalizes the nonlinear Caputo fractional initial value problem from Garrappa (2018) studied in
Section 3 of P. Amodio, L. Brugnano, and F. Iavernaro, *"A note on a stable algorithm for
computing the fractional integrals of orthogonal polynomials"* (`arXiv:2205.11182v1`):
$$y^{(\alpha)}(t) = -y(t)^{3/2} + \frac{40320}{\Gamma(9 - \alpha)} t^{8 - \alpha}
  - 3 \frac{\Gamma(5 + \alpha/2)}{\Gamma(5 - \alpha/2)} t^{4 - \alpha/2}
  + \left(\frac{3}{2} t^{\alpha/2} - t^4\right)^3 + \frac{9}{4}\Gamma(\alpha + 1),$$
for $t \in [0, T]$ with initial condition $y(0) = 0$ and non-smooth exact solution
$y(t) = t^8 - 3 t^{4 + \alpha/2} + \frac{9}{4} t^\alpha$.

We establish the square factorization $y(t) = \bigl(\frac{3}{2} t^{\alpha/2} - t^4\bigr)^2$,
nonnegativity on $[0, \infty)$, non-differentiability at the origin within $[0, \infty)$ for
$0 < \alpha < 1$, exact Caputo fractional derivative evaluations for $0 < \alpha \le 1$, the sharp
interval characterization $t \le (3/2)^{(4 - \alpha/2)^{-1}}$ under which $y$ satisfies the
differential equation and `IsCaputoIVPSolution`, continuous right-hand limit behavior as
$t \to 0^+$, concrete witnesses for the numerical test horizons $T = 1/2$ and $T = 1$ at
$\alpha = 1/2$, and a refutation at $t = 2$ beyond the critical horizon.

## Main declarations

- `garrappaBenchmarkField_zero_time`, `garrappaExactSolution_zero`: initial evaluations of the
  benchmark vector field and exact solution profile at $t = 0$.
- `garrappaExactSolution_eq_sq`, `garrappaExactSolution_nonneg`,
  `garrappaExactSolution_rpow_three_halves`,
  `not_differentiableWithinAt_garrappaExactSolution_zero`: algebraic square identity,
  nonnegativity, $3/2$-power absolute-cube evaluation, and origin non-smoothness for
  $0 < \alpha < 1$.
- `caputoDeriv_garrappaExactSolution`, `caputoDerivExact_garrappaExactSolution`: closed-form
  Caputo fractional derivative of `garrappaExactSolution` for $0 < \alpha < 1$ and
  $0 < \alpha \le 1$.
- `caputoDeriv_garrappaExactSolution_eq_field_iff`,
  `caputoDerivExact_garrappaExactSolution_eq_field_iff`, `garrappaExactSolution_solves_ivp`,
  `garrappaExactSolution_solves_ivp_of_le_one`, `isCaputoIVPSolution_garrappaExactSolution_iff`,
  `isCaputoIVPSolution_garrappaExactSolution`: sharp horizon equivalence
  $t \le (3/2)^{(4 - \alpha/2)^{-1}}$ and initial value problem theorems.
- `garrappaExactSolution_solves_fig1`, `garrappaExactSolution_solves_fig2`,
  `isCaputoIVPSolution_garrappaExactSolution_fig1`,
  `isCaputoIVPSolution_garrappaExactSolution_fig2`, `garrappaExactSolution_not_solves_at_two`,
  `not_isCaputoIVPSolution_garrappaExactSolution_two`: concrete witnesses for the test cases
  $(\alpha, T) = (1/2, 1/2)$ and $(\alpha, T) = (1/2, 1)$, and counterexample at $t = 2$.

## Source correspondence

* `threterm_new.tex` (`arXiv:2205.11182v1`, Section 3):
  - `\label{prob1}` (lines 337–345): `garrappaBenchmarkField_zero_time`,
    `garrappaExactSolution_zero`, `garrappaExactSolution_eq_sq`,
    `not_differentiableWithinAt_garrappaExactSolution_zero`,
    `caputoDeriv_garrappaExactSolution`, `caputoDerivExact_garrappaExactSolution`,
    `caputoDerivExact_garrappaExactSolution_eq_field_iff`,
    `garrappaExactSolution_solves_ivp`, `garrappaExactSolution_solves_ivp_of_le_one`,
    `isCaputoIVPSolution_garrappaExactSolution_iff`,
    `isCaputoIVPSolution_garrappaExactSolution`.
  - `\label{fig1}`, `\label{fig2}` (lines 345, 357–366):
    `garrappaExactSolution_solves_fig1`, `garrappaExactSolution_solves_fig2`,
    `isCaputoIVPSolution_garrappaExactSolution_fig1`,
    `isCaputoIVPSolution_garrappaExactSolution_fig2`.

## Formalization notes

* Statement note on `\label{prob1}` (`threterm_new.tex`, lines 338–344): the displayed equation is
  written on $[0, T]$ for arbitrary $T > 0$, whereas since
  $y(t) = \bigl(\frac{3}{2} t^{\alpha/2} - t^4\bigr)^2 \ge 0$, the nonlinear term satisfies
  $y(t)^{3/2} = \bigl|\frac{3}{2} t^{\alpha/2} - t^4\bigr|^3$, which cancels
  $\bigl(\frac{3}{2} t^{\alpha/2} - t^4\bigr)^3$ if and only if
  $\frac{3}{2} t^{\alpha/2} - t^4 \ge 0$, equivalently $t \le (3/2)^{1/(4 - \alpha/2)}$ for
  $t > 0$ (`caputoDerivExact_garrappaExactSolution_eq_field_iff`). Consequently, the displayed
  formula solves `\label{prob1}` on $(0, T]$ precisely under the horizon bound
  $T \le (3/2)^{1/(4 - \alpha/2)}$ (`isCaputoIVPSolution_garrappaExactSolution_iff`), which holds
  whenever $T \le 1$ (`isCaputoIVPSolution_garrappaExactSolution`) and in particular for both
  numerical experiments $T = 1/2$ and $T = 1$ reported in Section 3, while failing at $t = 2$ for
  $\alpha = 1/2$ (`not_isCaputoIVPSolution_garrappaExactSolution_two`).
-/

public section

namespace Papers.arxiv_2205_11182

open Filter MeasureTheory Set
open scoped Topology

/-! ### Initial Evaluations, Algebraic Factorization, and Non-Smoothness at the Origin -/

/-- Evaluation of `garrappaBenchmarkField` at $(t, y) = (0, 0)$ for $0 < \alpha \le 1$. -/
@[simp] theorem garrappaBenchmarkField_zero_time {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    garrappaBenchmarkField α 0 0 = (9 / 4 : ℝ) * Real.Gamma (α + 1) := by
  have h8 : 8 - α ≠ 0 := by linarith
  have h4 : 4 - α / 2 ≠ 0 := by linarith
  have h2 : α / 2 ≠ 0 := by linarith
  rw [garrappaBenchmarkField_def, Real.zero_rpow (by norm_num : (3 / 2 : ℝ) ≠ 0),
    Real.zero_rpow h8, Real.zero_rpow h4, Real.zero_rpow h2]
  ring

/-- For $\alpha > 0$, `garrappaExactSolution` satisfies the homogeneous initial condition
$y_\alpha(0) = 0$. -/
@[simp] theorem garrappaExactSolution_zero {α : ℝ} (hα : 0 < α) :
    garrappaExactSolution α 0 = 0 := by
  have h4 : 4 + α / 2 ≠ 0 := by linarith
  rw [garrappaExactSolution_def, Real.zero_rpow h4, Real.zero_rpow hα.ne']
  ring

/-- For $\alpha > 0$ and $t \ge 0$, `garrappaExactSolution α t` factors as the exact square
$\bigl(\frac{3}{2} t^{\alpha/2} - t^4\bigr)^2$. -/
theorem garrappaExactSolution_eq_sq {α t : ℝ} (hα : 0 < α) (ht : 0 ≤ t) :
    garrappaExactSolution α t = ((3 / 2 : ℝ) * t ^ (α / 2) - t ^ 4) ^ 2 := by
  rcases ht.eq_or_lt with rfl | ht_pos
  · rw [garrappaExactSolution_zero hα, Real.zero_rpow (half_pos hα).ne']
    ring
  · have hmul : t ^ 4 * t ^ (α / 2) = t ^ (4 + α / 2) := by
      rw [← Real.rpow_natCast t 4, ← Real.rpow_add ht_pos, Nat.cast_ofNat]
    have hsq : (t ^ (α / 2)) ^ 2 = t ^ α := by
      rw [← Real.rpow_natCast (t ^ (α / 2)) 2, ← Real.rpow_mul ht, Nat.cast_ofNat,
        div_mul_cancel₀ α two_ne_zero]
    rw [garrappaExactSolution_def]
    calc t ^ 8 - 3 * t ^ (4 + α / 2) + (9 / 4 : ℝ) * t ^ α
        = (t ^ 4) ^ 2 - 3 * (t ^ 4 * t ^ (α / 2)) + (9 / 4 : ℝ) * (t ^ (α / 2)) ^ 2 := by
          rw [hmul, hsq]; ring
      _ = ((3 / 2 : ℝ) * t ^ (α / 2) - t ^ 4) ^ 2 := by ring

/-- For $\alpha > 0$ and $t \ge 0$, `garrappaExactSolution α t` is nonnegative. -/
theorem garrappaExactSolution_nonneg {α t : ℝ} (hα : 0 < α) (ht : 0 ≤ t) :
    0 ≤ garrappaExactSolution α t := by
  rw [garrappaExactSolution_eq_sq hα ht]
  exact sq_nonneg _

/-- For $\alpha > 0$ and $t \ge 0$, raising `garrappaExactSolution α t` to the power $3/2$ yields
$\bigl|\frac{3}{2} t^{\alpha/2} - t^4\bigr|^3$. -/
theorem garrappaExactSolution_rpow_three_halves {α t : ℝ} (hα : 0 < α) (ht : 0 ≤ t) :
    (garrappaExactSolution α t) ^ (3 / 2 : ℝ) = |(3 / 2 : ℝ) * t ^ (α / 2) - t ^ 4| ^ 3 := by
  let u : ℝ := (3 / 2 : ℝ) * t ^ (α / 2) - t ^ 4
  rw [garrappaExactSolution_eq_sq hα ht, show ((3 / 2 : ℝ) * t ^ (α / 2) - t ^ 4) = u from rfl,
    ← sq_abs u, ← Real.rpow_natCast |u| 2, ← Real.rpow_mul (abs_nonneg u),
    show ((2 : ℕ) : ℝ) * (3 / 2 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast |u| 3]

/-- Non-smoothness at the origin: for $0 < \alpha < 1$, `garrappaExactSolution α` is not
right-differentiable at $t = 0$ within $[0, \infty)$ because its leading $t^\alpha$ term has
unbounded difference quotient as $t \to 0^+$. -/
theorem not_differentiableWithinAt_garrappaExactSolution_zero {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) :
    ¬ DifferentiableWithinAt ℝ (garrappaExactSolution α) (Set.Ici 0) 0 := by
  intro hd
  have hslope : Tendsto (slope (garrappaExactSolution α) 0) (𝓝[>] 0)
      (𝓝 (derivWithin (garrappaExactSolution α) (Ici 0) 0)) :=
    (hasDerivWithinAt_iff_tendsto_slope' (by simp)).mp
      (hd.hasDerivWithinAt.mono Ioi_subset_Ici_self)
  have hrpow0 : Tendsto (fun t : ℝ ↦ t ^ (1 - α)) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous fun t : ℝ ↦ t ^ (1 - α) :=
      continuous_id.rpow_const fun _ ↦ Or.inr (sub_nonneg.mpr hα1.le)
    have ht0 := (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))
    rwa [Real.zero_rpow (sub_pos.mpr hα1).ne'] at ht0
  have hlim0 : Tendsto (fun t : ℝ ↦ slope (garrappaExactSolution α) 0 t * t ^ (1 - α))
      (𝓝[>] 0) (𝓝 0) := by
    simpa using hslope.mul hrpow0
  have hcont : Continuous fun t : ℝ ↦ t ^ (8 - α) - 3 * t ^ (4 - α / 2) + (9 / 4 : ℝ) :=
    ((continuous_id.rpow_const fun _ ↦ Or.inr (by linarith)).sub
      (continuous_const.mul (continuous_id.rpow_const fun _ ↦ Or.inr (by linarith)))).add
      continuous_const
  have hlim_pos : Tendsto (fun t : ℝ ↦ t ^ (8 - α) - 3 * t ^ (4 - α / 2) + (9 / 4 : ℝ))
      (𝓝[>] 0) (𝓝 (9 / 4 : ℝ)) := by
    have h8 : 8 - α ≠ 0 := by linarith
    have h4 : 4 - α / 2 ≠ 0 := by linarith
    have ht0 := (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))
    simpa only [Real.zero_rpow h8, Real.zero_rpow h4, mul_zero, sub_zero, zero_add] using ht0
  have hlim_pos' : Tendsto (fun t : ℝ ↦ slope (garrappaExactSolution α) 0 t * t ^ (1 - α))
      (𝓝[>] 0) (𝓝 (9 / 4 : ℝ)) := by
    refine hlim_pos.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have hmul_div : garrappaExactSolution α t / t * t ^ (1 - α) =
        garrappaExactSolution α t * t ^ (-α) := by
      rw [div_eq_mul_inv, mul_assoc, ← Real.rpow_neg_one t, ← Real.rpow_add ht,
        show -1 + (1 - α) = -α by ring]
    rw [slope_def_field, garrappaExactSolution_zero hα0, sub_zero, sub_zero, hmul_div,
      garrappaExactSolution_def]
    have ht8 : t ^ 8 * t ^ (-α) = t ^ (8 - α) := by
      rw [← Real.rpow_natCast t 8, ← Real.rpow_add ht, Nat.cast_ofNat, sub_eq_add_neg]
    have ht4 : t ^ (4 + α / 2) * t ^ (-α) = t ^ (4 - α / 2) := by
      rw [← Real.rpow_add ht]; congr 1; ring
    have htα : t ^ α * t ^ (-α) = 1 := by
      rw [← Real.rpow_add ht, add_neg_cancel, Real.rpow_zero]
    calc t ^ (8 - α) - 3 * t ^ (4 - α / 2) + (9 / 4 : ℝ)
        = t ^ 8 * t ^ (-α) - 3 * (t ^ (4 + α / 2) * t ^ (-α)) +
            (9 / 4 : ℝ) * (t ^ α * t ^ (-α)) := by rw [ht8, ht4, htα]; ring
      _ = (t ^ 8 - 3 * t ^ (4 + α / 2) + (9 / 4 : ℝ) * t ^ α) * t ^ (-α) := by ring
  have heq : (0 : ℝ) = 9 / 4 := tendsto_nhds_unique hlim0 hlim_pos'
  norm_num at heq

/-! ### Exact Caputo Fractional Derivative Evaluations -/

private lemma integrableOn_beta_kernel_zero {p q t : ℝ} (hp : 0 < p) (hq : 0 < q) (ht : 0 < t) :
    IntegrableOn (fun s : ℝ ↦ (t - s) ^ (p - 1) * s ^ (q - 1)) (Ioo 0 t) := by
  let m : ℝ := t / 2
  have hm0 : 0 ≤ m := by dsimp only [m]; positivity
  have hmt : m ≤ t := by dsimp only [m]; linarith
  have hleft : IntervalIntegrable (fun s : ℝ ↦ (t - s) ^ (p - 1) * s ^ (q - 1)) volume 0 m := by
    rw [show (fun s : ℝ ↦ (t - s) ^ (p - 1) * s ^ (q - 1)) =
        fun s : ℝ ↦ s ^ (q - 1) * (t - s) ^ (p - 1) by ext s; ring]
    refine (intervalIntegral.intervalIntegrable_rpow' (by linarith)).mul_continuousOn ?_
    rw [uIcc_of_le hm0]
    exact ContinuousOn.rpow_const (continuousOn_const.sub continuousOn_id) fun s hs ↦
      Or.inl (sub_ne_zero.mpr (by dsimp only [m] at hs; linarith [hs.2]))
  have hright : IntervalIntegrable (fun s : ℝ ↦ (t - s) ^ (p - 1) * s ^ (q - 1)) volume m t := by
    have hr : IntervalIntegrable (fun s : ℝ ↦ (t - s) ^ (p - 1)) volume m t := by
      simpa [sub_self] using
        ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := t - m)
          (by linarith)).comp_sub_left t).symm
    refine hr.mul_continuousOn ?_
    rw [uIcc_of_le hmt]
    exact ContinuousOn.rpow_const continuousOn_id fun s hs ↦
      Or.inl (by dsimp only [m] at hs; linarith [hs.1])
  exact (intervalIntegrable_iff_integrableOn_Ioo_of_le ht.le).mp (hleft.trans hright)

private lemma riemannLiouvilleIntegrable_deriv_rpow {α β t : ℝ}
    (hα1 : α < 1) (hβ : 0 < β) (ht : 0 < t) :
    RiemannLiouvilleIntegrable (1 - α) 0 (deriv fun s : ℝ ↦ s ^ β) t := by
  rw [riemannLiouvilleIntegrable_iff]
  have hdom : IntegrableOn
      (fun s : ℝ ↦ (β / Real.Gamma (1 - α)) * ((t - s) ^ ((1 - α) - 1) * s ^ (β - 1)))
      (Ioo 0 t) :=
    (integrableOn_beta_kernel_zero (sub_pos.mpr hα1) hβ ht).const_mul _
  refine hdom.congr_fun (fun s hs ↦ ?_) measurableSet_Ioo
  have hd : deriv (fun u : ℝ ↦ u ^ β) s = β * s ^ (β - 1) := by
    simpa using (Real.hasDerivAt_rpow_const (x := s) (p := β) (Or.inl hs.1.ne')).deriv
  dsimp only
  rw [hd, smul_eq_mul]
  ring

private lemma caputoDeriv_zero_rpow {α β t : ℝ} (hα1 : α < 1) (hβ : 0 < β) (ht : 0 < t) :
    caputoDeriv α 0 (fun s : ℝ ↦ s ^ β) t =
      Real.Gamma (β + 1) / Real.Gamma (β + 1 - α) * t ^ (β - α) := by
  simpa only [sub_zero] using caputoDeriv_sub_rpow (a := 0) hα1 hβ ht

private lemma caputoDerivExact_eq_caputoDeriv {α a x : ℝ} {f : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) :
    caputoDerivExact α a f x = caputoDeriv α a f x := by
  rw [caputoDerivExact_eq_caputoDerivOrder_of_mem_Ioo (m := 1)
    (by simpa using hα0) (by simpa using hα1), caputoDerivOrder_one]

/-- Closed-form Caputo fractional derivative of `garrappaExactSolution` for $0 < \alpha < 1$ and
$t > 0$. -/
theorem caputoDeriv_garrappaExactSolution {α t : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (ht : 0 < t) :
    caputoDeriv α 0 (garrappaExactSolution α) t =
      40320 / Real.Gamma (9 - α) * t ^ (8 - α) -
        3 * (Real.Gamma (5 + α / 2) / Real.Gamma (5 - α / 2)) * t ^ (4 - α / 2) +
        (9 / 4 : ℝ) * Real.Gamma (α + 1) := by
  let f₁ : ℝ → ℝ := fun s ↦ s ^ (8 : ℝ)
  let f₂ : ℝ → ℝ := fun s ↦ s ^ (4 + α / 2)
  let f₃ : ℝ → ℝ := fun s ↦ s ^ α
  have hcongr_deriv : EqOn (deriv (garrappaExactSolution α))
      (deriv f₁ - (3 : ℝ) • deriv f₂ + ((9 / 4 : ℝ) • deriv f₃)) (Ioo 0 t) := by
    intro s hs
    have hev : garrappaExactSolution α =ᶠ[𝓝 s] fun u ↦ f₁ u - 3 * f₂ u + (9 / 4 : ℝ) * f₃ u := by
      filter_upwards [Ioo_mem_nhds hs.1 hs.2] with u _
      simp only [garrappaExactSolution_def, f₁, f₂, f₃]
      rw [← Real.rpow_natCast u 8, Nat.cast_ofNat]
    have hd1 := Real.hasDerivAt_rpow_const (x := s) (p := 8) (Or.inl hs.1.ne')
    have hd2 := Real.hasDerivAt_rpow_const (x := s) (p := 4 + α / 2) (Or.inl hs.1.ne')
    have hd3 := Real.hasDerivAt_rpow_const (x := s) (p := α) (Or.inl hs.1.ne')
    have hd := (((hd1.sub (hd2.const_mul 3)).add (hd3.const_mul (9 / 4 : ℝ))).congr_of_eventuallyEq
      hev).deriv
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, f₁, f₂, f₃,
      hd1.deriv, hd2.deriv, hd3.deriv]
    exact hd
  have hI1 : RiemannLiouvilleIntegrable (1 - α) 0 (deriv f₁) t :=
    riemannLiouvilleIntegrable_deriv_rpow hα1 (by norm_num) ht
  have hI2 : RiemannLiouvilleIntegrable (1 - α) 0 (deriv f₂) t :=
    riemannLiouvilleIntegrable_deriv_rpow hα1 (by linarith) ht
  have hI3 : RiemannLiouvilleIntegrable (1 - α) 0 (deriv f₃) t :=
    riemannLiouvilleIntegrable_deriv_rpow hα1 hα0 ht
  rw [caputoDeriv_def, riemannLiouvilleIntegral_congr hcongr_deriv,
    riemannLiouvilleIntegral_add (hI1.sub (hI2.smul 3)) (hI3.smul (9 / 4)),
    riemannLiouvilleIntegral_sub hI1 (hI2.smul 3),
    riemannLiouvilleIntegral_const_smul, riemannLiouvilleIntegral_const_smul,
    ← caputoDeriv_def, ← caputoDeriv_def, ← caputoDeriv_def, smul_eq_mul, smul_eq_mul,
    caputoDeriv_zero_rpow hα1 (by norm_num : (0 : ℝ) < 8) ht,
    caputoDeriv_zero_rpow hα1 (by linarith : 0 < 4 + α / 2) ht,
    caputoDeriv_zero_rpow hα1 hα0 ht]
  have hG9 : Real.Gamma (8 + 1) = 40320 := by
    rw [show (8 : ℝ) + 1 = (8 : ℕ) + 1 by norm_num, Real.Gamma_nat_eq_factorial 8]
    norm_num
  rw [hG9, show (8 : ℝ) + 1 - α = 9 - α by ring,
    show 4 + α / 2 + 1 = 5 + α / 2 by ring,
    show 5 + α / 2 - α = 5 - α / 2 by ring,
    show 4 + α / 2 - α = 4 - α / 2 by ring,
    show α + 1 - α = 1 by ring, sub_self, Real.Gamma_one, div_one, Real.rpow_zero, mul_one]
  ring

/-- Closed-form integer-exact Caputo fractional derivative of `garrappaExactSolution` for all
$0 < \alpha \le 1$ and $t > 0$, unifying $0 < \alpha < 1$ with $\alpha = 1$. -/
theorem caputoDerivExact_garrappaExactSolution {α t : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (ht : 0 < t) :
    caputoDerivExact α 0 (garrappaExactSolution α) t =
      40320 / Real.Gamma (9 - α) * t ^ (8 - α) -
        3 * (Real.Gamma (5 + α / 2) / Real.Gamma (5 - α / 2)) * t ^ (4 - α / 2) +
        (9 / 4 : ℝ) * Real.Gamma (α + 1) := by
  rcases hα1.eq_or_lt with rfl | hlt
  · rw [← Nat.cast_one, caputoDerivExact_natCast, iteratedDeriv_one, Nat.cast_one]
    have hev : garrappaExactSolution 1 =ᶠ[𝓝 t]
        fun s : ℝ ↦ s ^ 8 - 3 * s ^ (9 / 2 : ℝ) + (9 / 4 : ℝ) * s := by
      filter_upwards [Ioi_mem_nhds ht] with s _
      rw [garrappaExactSolution_def, show (4 : ℝ) + 1 / 2 = 9 / 2 by norm_num, Real.rpow_one]
    have hd1 : HasDerivAt (fun s : ℝ ↦ s ^ 8) ((8 : ℕ) * t ^ (8 - 1)) t := hasDerivAt_pow 8 t
    have hd2 : HasDerivAt (fun s : ℝ ↦ s ^ (9 / 2 : ℝ))
        ((9 / 2 : ℝ) * t ^ ((9 / 2 : ℝ) - 1)) t :=
      Real.hasDerivAt_rpow_const (x := t) (p := 9 / 2) (Or.inl ht.ne')
    have hd3 : HasDerivAt (fun s : ℝ ↦ (9 / 4 : ℝ) * s) ((9 / 4 : ℝ) * 1) t :=
      (hasDerivAt_id t).const_mul (9 / 4 : ℝ)
    have hd := ((hd1.sub (hd2.const_mul 3)).add hd3).congr_of_eventuallyEq hev
    rw [hd.deriv]
    have hG8 : Real.Gamma (9 - 1) = 5040 := by
      rw [show (9 : ℝ) - 1 = (7 : ℕ) + 1 by norm_num, Real.Gamma_nat_eq_factorial 7]
      norm_num
    have hG_half : Real.Gamma (5 + 1 / 2) / Real.Gamma (5 - 1 / 2) = 9 / 2 := by
      have hpos : 0 < Real.Gamma (9 / 2 : ℝ) := Real.Gamma_pos_of_pos (by norm_num)
      rw [show (5 : ℝ) + 1 / 2 = 9 / 2 + 1 by norm_num,
        show (5 : ℝ) - 1 / 2 = 9 / 2 by norm_num,
        Real.Gamma_add_one (by norm_num : (9 / 2 : ℝ) ≠ 0), mul_div_cancel_right₀ _ hpos.ne']
    have hG2 : Real.Gamma (1 + 1) = 1 := by
      rw [Real.Gamma_add_one one_ne_zero, Real.Gamma_one, mul_one]
    have ht7 : t ^ ((8 : ℝ) - 1) = t ^ 7 := by
      rw [show (8 : ℝ) - 1 = ((7 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [hG8, hG_half, hG2, ht7, show (9 / 2 : ℝ) - 1 = 7 / 2 by norm_num,
      show (4 : ℝ) - 1 / 2 = 7 / 2 by norm_num, Nat.cast_ofNat]
    ring
  · rw [caputoDerivExact_eq_caputoDeriv hα0 hlt]
    exact caputoDeriv_garrappaExactSolution hα0 hlt ht

/-! ### Sharp Horizon Characterization and Initial Value Problem Theorems -/

/-- Sharp horizon equivalence for `caputoDerivExact`: for $0 < \alpha \le 1$ and $t > 0$,
`garrappaExactSolution α` satisfies the differential equation at $t$ if and only if
$t \le (3/2)^{(4 - \alpha/2)^{-1}}$. -/
theorem caputoDerivExact_garrappaExactSolution_eq_field_iff {α t : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (ht : 0 < t) :
    caputoDerivExact α 0 (garrappaExactSolution α) t =
      garrappaBenchmarkField α t (garrappaExactSolution α t) ↔
      t ≤ (3 / 2 : ℝ) ^ ((4 - α / 2)⁻¹) := by
  let u : ℝ := (3 / 2 : ℝ) * t ^ (α / 2) - t ^ 4
  let p : ℝ := 4 - α / 2
  have hp : 0 < p := by dsimp only [p]; linarith
  have heq_cube :
      (caputoDerivExact α 0 (garrappaExactSolution α) t =
        garrappaBenchmarkField α t (garrappaExactSolution α t)) ↔ |u| ^ 3 = u ^ 3 := by
    rw [caputoDerivExact_garrappaExactSolution hα0 hα1 ht, garrappaBenchmarkField_def,
      garrappaExactSolution_rpow_three_halves hα0 ht.le]
    dsimp only [u]
    constructor <;> intro h <;> linarith
  have hcube_iff : |u| ^ 3 = u ^ 3 ↔ 0 ≤ u := by
    have hodd : Odd 3 := by decide
    rw [hodd.strictMono_pow.injective.eq_iff, abs_eq_self]
  have hu_iff : 0 ≤ u ↔ t ^ p ≤ 3 / 2 := by
    have ht_half_pos : 0 < t ^ (α / 2) := Real.rpow_pos_of_pos ht _
    have ht_prod : t ^ p * t ^ (α / 2) = t ^ 4 := by
      dsimp only [p]
      rw [← Real.rpow_add ht, sub_add_cancel, ← Real.rpow_natCast t 4, Nat.cast_ofNat]
    dsimp only [u]
    rw [sub_nonneg, ← ht_prod]
    exact ⟨fun h ↦ le_of_mul_le_mul_right h ht_half_pos,
      fun h ↦ mul_le_mul_of_nonneg_right h ht_half_pos.le⟩
  have hrpow_iff : t ^ p ≤ 3 / 2 ↔ t ≤ (3 / 2 : ℝ) ^ (p⁻¹) := by
    constructor
    · intro h
      have h1 := Real.rpow_le_rpow (Real.rpow_nonneg ht.le p) h (inv_nonneg.mpr hp.le)
      rwa [← Real.rpow_mul ht.le, mul_inv_cancel₀ hp.ne', Real.rpow_one] at h1
    · intro h
      have h1 := Real.rpow_le_rpow ht.le h hp.le
      rwa [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3 / 2), inv_mul_cancel₀ hp.ne',
        Real.rpow_one] at h1
  exact heq_cube.trans (hcube_iff.trans (hu_iff.trans hrpow_iff))

/-- Sharp horizon equivalence for `caputoDeriv`: for $0 < \alpha < 1$ and $t > 0$,
`garrappaExactSolution α` satisfies the differential equation at $t$ if and only if
$t \le (3/2)^{(4 - \alpha/2)^{-1}}$. -/
theorem caputoDeriv_garrappaExactSolution_eq_field_iff {α t : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (ht : 0 < t) :
    caputoDeriv α 0 (garrappaExactSolution α) t =
      garrappaBenchmarkField α t (garrappaExactSolution α t) ↔
      t ≤ (3 / 2 : ℝ) ^ ((4 - α / 2)⁻¹) := by
  rw [← caputoDerivExact_eq_caputoDeriv hα0 hα1]
  exact caputoDerivExact_garrappaExactSolution_eq_field_iff hα0 hα1.le ht

/-- **Garrappa benchmark initial value problem theorem**: for $0 < \alpha \le 1$ and
$0 < T \le (3/2)^{(4 - \alpha/2)^{-1}}$, `garrappaExactSolution α` satisfies the homogeneous
initial condition at $0$, solves the Caputo fractional differential equation pointwise on
$(0, T]$, and its Caputo derivative converges as $t \to 0^+$ to the initial vector field value
`garrappaBenchmarkField α 0 (garrappaExactSolution α 0)`. -/
theorem garrappaExactSolution_solves_ivp {α T : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hT0 : 0 < T) (hT : T ≤ (3 / 2 : ℝ) ^ ((4 - α / 2)⁻¹)) :
    garrappaExactSolution α 0 = 0 ∧
      (∀ t ∈ Set.Ioc 0 T,
        caputoDerivExact α 0 (garrappaExactSolution α) t =
          garrappaBenchmarkField α t (garrappaExactSolution α t)) ∧
      Filter.Tendsto (caputoDerivExact α 0 (garrappaExactSolution α))
        (nhdsWithin 0 (Set.Ioi 0))
        (nhds (garrappaBenchmarkField α 0 (garrappaExactSolution α 0))) := by
  have hode : ∀ t ∈ Ioc 0 T,
      caputoDerivExact α 0 (garrappaExactSolution α) t =
        garrappaBenchmarkField α t (garrappaExactSolution α t) := fun t ht ↦
    (caputoDerivExact_garrappaExactSolution_eq_field_iff hα0 hα1 ht.1).mpr (ht.2.trans hT)
  have hsol_eq : garrappaExactSolution α =
      fun t : ℝ ↦ t ^ 8 - 3 * t ^ (4 + α / 2) + (9 / 4 : ℝ) * t ^ α :=
    funext (garrappaExactSolution_def α)
  have hcont_sol : Continuous (garrappaExactSolution α) := by
    rw [hsol_eq]
    exact ((continuous_pow 8).sub
      (continuous_const.mul (continuous_id.rpow_const fun _ ↦ Or.inr (by linarith)))).add
      (continuous_const.mul (continuous_id.rpow_const fun _ ↦ Or.inr hα0.le))
  have hrhs_eq : (fun t : ℝ ↦ garrappaBenchmarkField α t (garrappaExactSolution α t)) =
      fun t : ℝ ↦ -(garrappaExactSolution α t ^ (3 / 2 : ℝ)) +
        40320 / Real.Gamma (9 - α) * t ^ (8 - α) -
        3 * (Real.Gamma (5 + α / 2) / Real.Gamma (5 - α / 2)) * t ^ (4 - α / 2) +
        ((3 / 2 : ℝ) * t ^ (α / 2) - t ^ 4) ^ 3 + (9 / 4 : ℝ) * Real.Gamma (α + 1) :=
    funext fun t ↦ garrappaBenchmarkField_def α t (garrappaExactSolution α t)
  have hcont_rhs : Continuous
      (fun t : ℝ ↦ garrappaBenchmarkField α t (garrappaExactSolution α t)) := by
    rw [hrhs_eq]
    exact (((((hcont_sol.rpow_const fun _ ↦ Or.inr (by norm_num)).neg.add
      (continuous_const.mul (continuous_id.rpow_const fun _ ↦ Or.inr (by linarith)))).sub
      (continuous_const.mul (continuous_id.rpow_const fun _ ↦ Or.inr (by linarith)))).add
      (((continuous_const.mul
        (continuous_id.rpow_const fun _ ↦ Or.inr (by positivity))).sub (continuous_pow 4)).pow
        3)).add continuous_const)
  have htend : Tendsto (caputoDerivExact α 0 (garrappaExactSolution α))
      (𝓝[>] 0) (𝓝 (garrappaBenchmarkField α 0 (garrappaExactSolution α 0))) := by
    refine (hcont_rhs.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [Ioc_mem_nhdsGT hT0] with t ht
    exact (hode t ht).symm
  exact ⟨garrappaExactSolution_zero hα0, hode, htend⟩

/-- Sufficient unit-horizon corollary: since $1 \le (3/2)^{(4 - \alpha/2)^{-1}}$ for all
$0 < \alpha \le 1$, `garrappaExactSolution α` solves the benchmark initial value problem on
$(0, T]$ for every $0 < T \le 1$. -/
theorem garrappaExactSolution_solves_ivp_of_le_one {α T : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hT0 : 0 < T) (hT1 : T ≤ 1) :
    garrappaExactSolution α 0 = 0 ∧
      ∀ t ∈ Set.Ioc 0 T,
        caputoDerivExact α 0 (garrappaExactSolution α) t =
          garrappaBenchmarkField α t (garrappaExactSolution α t) := by
  have hbound : (1 : ℝ) ≤ (3 / 2 : ℝ) ^ ((4 - α / 2)⁻¹) :=
    Real.one_le_rpow (by norm_num) (inv_nonneg.mpr (by linarith))
  have h := garrappaExactSolution_solves_ivp hα0 hα1 hT0 (hT1.trans hbound)
  exact ⟨h.1, h.2.1⟩

/-- Sharp `IsCaputoIVPSolution` horizon equivalence for Garrappa's benchmark problem: for
$0 < \alpha \le 1$ and $T > 0$, `garrappaExactSolution α` solves the Caputo initial value problem
on $(0, T]$ if and only if $T \le (3 / 2)^{(4 - \alpha / 2)^{-1}}$. -/
theorem isCaputoIVPSolution_garrappaExactSolution_iff {α T : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hT0 : 0 < T) :
    IsCaputoIVPSolution α T (garrappaBenchmarkField α) 0 (garrappaExactSolution α) ↔
      T ≤ (3 / 2 : ℝ) ^ ((4 - α / 2)⁻¹) := by
  rw [isCaputoIVPSolution_iff]
  constructor
  · intro h
    exact (caputoDerivExact_garrappaExactSolution_eq_field_iff hα0 hα1 hT0).mp
      (h.2 T ⟨hT0, le_rfl⟩)
  · intro hT
    have hsol := garrappaExactSolution_solves_ivp hα0 hα1 hT0 hT
    exact ⟨hsol.1, hsol.2.1⟩

/-- For $0 < \alpha \le 1$ and $T \le 1$, `garrappaExactSolution α` solves Garrappa's benchmark
Caputo fractional initial value problem on $(0, T]$. -/
theorem isCaputoIVPSolution_garrappaExactSolution {α T : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hT1 : T ≤ 1) :
    IsCaputoIVPSolution α T (garrappaBenchmarkField α) 0 (garrappaExactSolution α) := by
  rcases le_or_gt T 0 with hT0 | hT0
  · rw [isCaputoIVPSolution_iff, Set.Ioc_eq_empty_of_le hT0]
    exact ⟨garrappaExactSolution_zero hα0, fun _ ht ↦ ht.elim⟩
  · rw [isCaputoIVPSolution_iff]
    exact garrappaExactSolution_solves_ivp_of_le_one hα0 hα1 hT0 hT1

/-! ### Concrete Parameter Witnesses and Horizon Counterexample -/

/-- Concrete benchmark witness at fractional order $\alpha = 1/2$ and terminal horizon $T = 1/2$,
verifying the homogeneous initial condition and fractional differential equation on $(0, 1/2]$ for
both `caputoDeriv` and `caputoDerivExact`. -/
theorem garrappaExactSolution_solves_fig1 :
    garrappaExactSolution (1 / 2) 0 = 0 ∧
      (∀ t ∈ Set.Ioc (0 : ℝ) (1 / 2),
        caputoDeriv (1 / 2) 0 (garrappaExactSolution (1 / 2)) t =
          garrappaBenchmarkField (1 / 2) t (garrappaExactSolution (1 / 2) t)) ∧
      (∀ t ∈ Set.Ioc (0 : ℝ) (1 / 2),
        caputoDerivExact (1 / 2) 0 (garrappaExactSolution (1 / 2)) t =
          garrappaBenchmarkField (1 / 2) t (garrappaExactSolution (1 / 2) t)) := by
  have h := garrappaExactSolution_solves_ivp_of_le_one
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
  refine ⟨h.1, fun t ht ↦ ?_, h.2⟩
  rw [← caputoDerivExact_eq_caputoDeriv (by norm_num) (by norm_num)]
  exact h.2 t ht

/-- Concrete benchmark witness at fractional order $\alpha = 1/2$ and terminal horizon $T = 1$,
verifying the homogeneous initial condition and fractional differential equation on $(0, 1]$ for
both `caputoDeriv` and `caputoDerivExact`. -/
theorem garrappaExactSolution_solves_fig2 :
    garrappaExactSolution (1 / 2) 0 = 0 ∧
      (∀ t ∈ Set.Ioc (0 : ℝ) 1,
        caputoDeriv (1 / 2) 0 (garrappaExactSolution (1 / 2)) t =
          garrappaBenchmarkField (1 / 2) t (garrappaExactSolution (1 / 2) t)) ∧
      (∀ t ∈ Set.Ioc (0 : ℝ) 1,
        caputoDerivExact (1 / 2) 0 (garrappaExactSolution (1 / 2)) t =
          garrappaBenchmarkField (1 / 2) t (garrappaExactSolution (1 / 2) t)) := by
  have h := garrappaExactSolution_solves_ivp_of_le_one
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
    zero_lt_one le_rfl
  refine ⟨h.1, fun t ht ↦ ?_, h.2⟩
  rw [← caputoDerivExact_eq_caputoDeriv (by norm_num) (by norm_num)]
  exact h.2 t ht

/-- Concrete `IsCaputoIVPSolution` witness at fractional order $\alpha = 1/2$ and terminal horizon
$T = 1/2$. -/
theorem isCaputoIVPSolution_garrappaExactSolution_fig1 :
    IsCaputoIVPSolution (1 / 2) (1 / 2) (garrappaBenchmarkField (1 / 2)) 0
      (garrappaExactSolution (1 / 2)) :=
  isCaputoIVPSolution_garrappaExactSolution (by norm_num) (by norm_num) (by norm_num)

/-- Concrete `IsCaputoIVPSolution` witness at fractional order $\alpha = 1/2$ and terminal horizon
$T = 1$. -/
theorem isCaputoIVPSolution_garrappaExactSolution_fig2 :
    IsCaputoIVPSolution (1 / 2) 1 (garrappaBenchmarkField (1 / 2)) 0
      (garrappaExactSolution (1 / 2)) :=
  isCaputoIVPSolution_garrappaExactSolution (by norm_num) (by norm_num) le_rfl

/-- Horizon sharpness counterexample: for $\alpha = 1/2 \in (0, 1]$ and $T = 2 > 0$, at $t = 2$
the analytical profile `garrappaExactSolution (1 / 2)` fails to satisfy the displayed benchmark
differential equation for both `caputoDeriv` and `caputoDerivExact`, witnessing that the upper
bound $T \le (3/2)^{(4 - \alpha/2)^{-1}}$ cannot be omitted. -/
theorem garrappaExactSolution_not_solves_at_two :
    (2 : ℝ) ∈ Set.Ioc 0 2 ∧
      caputoDeriv (1 / 2) 0 (garrappaExactSolution (1 / 2)) 2 ≠
        garrappaBenchmarkField (1 / 2) 2 (garrappaExactSolution (1 / 2) 2) ∧
      caputoDerivExact (1 / 2) 0 (garrappaExactSolution (1 / 2)) 2 ≠
        garrappaBenchmarkField (1 / 2) 2 (garrappaExactSolution (1 / 2) 2) := by
  have hnot_le : ¬ ((2 : ℝ) ≤ (3 / 2 : ℝ) ^ ((4 - (1 / 2 : ℝ) / 2)⁻¹)) := by
    have hle : (3 / 2 : ℝ) ^ ((4 - (1 / 2 : ℝ) / 2)⁻¹) ≤ (3 / 2 : ℝ) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    rw [Real.rpow_one] at hle
    linarith
  have hne_exact : caputoDerivExact (1 / 2) 0 (garrappaExactSolution (1 / 2)) 2 ≠
      garrappaBenchmarkField (1 / 2) 2 (garrappaExactSolution (1 / 2) 2) := by
    rw [Ne, caputoDerivExact_garrappaExactSolution_eq_field_iff
      (by norm_num) (by norm_num) (by norm_num)]
    exact hnot_le
  refine ⟨⟨by norm_num, le_rfl⟩, ?_, hne_exact⟩
  rwa [← caputoDerivExact_eq_caputoDeriv (by norm_num) (by norm_num)]

/-- Negative `IsCaputoIVPSolution` witness: at fractional order $\alpha = 1/2$ and horizon $T = 2$,
`garrappaExactSolution (1 / 2)` does not satisfy `IsCaputoIVPSolution`. -/
theorem not_isCaputoIVPSolution_garrappaExactSolution_two :
    ¬ IsCaputoIVPSolution (1 / 2) 2 (garrappaBenchmarkField (1 / 2)) 0
      (garrappaExactSolution (1 / 2)) := by
  rw [isCaputoIVPSolution_iff]
  rintro ⟨-, hode⟩
  have hnot := garrappaExactSolution_not_solves_at_two
  exact hnot.2.2 (hode 2 hnot.1)

end Papers.arxiv_2205_11182

end
