module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei Guo, Jannatul Ferdous Ema, Jing-Mei
   Qiu, "A Local Macroscopic Conservative (LoMaC) low rank tensor method with the discontinuous
   Galerkin method for the Vlasov dynamics", arXiv:2210.07208 (v1),
   https://arxiv.org/abs/2210.07208v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_07208.ContinuousVlasov

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Analytical Properties of the 2D, 1D1V, and 2D2V Numerical Benchmarks

Formalization of the exact analytical initial-boundary value problems and low-rank tensor
structures in Section 4 (`\label{ex:linear}`–`\label{ex:two2d}`) of Guo, Ema, and Qiu
(`arXiv:2210.07208v1`) under standard Lean axioms:
- 2D linear advection: exact solution `u(x_1, x_2, t) =
  \sin(x_1 + x_2 - 2t)`, PDE satisfaction, `2\pi`-periodicity, and exact rank-2 separability.
- Forced 1D1V Vlasov–Poisson: manufactured solution `(f, E, \psi)`, exact
  Poisson balance `E_x = \rho - \sqrt{\pi}`, forced Vlasov transport, macroscopic mass, momentum,
  and total energy balances (`numerical.tex:78-82`), global conservation of total mass, momentum,
  and energy (`numerical.tex:84`), `\pi`-periodicity, and exact rank-1 separability.
- 1D1V weak and strong Landau damping (`\label{ex:weak1d}`,
  `\eqref{eq:landau1d}`): initial data, exact moments `(\rho_0, J_0, \kappa_0)`, spatial period
  `2\pi/k`, charge neutrality, and exact rank-1 separability.
- 1D1V bump-on-tail (`\label{ex:bumpontail}`, `\eqref{eq:bump1d}`): initial data, exact charge
  density, spatial period `2\pi/k`, and exact rank-1 separability.
- 2D2V weak Landau damping and two-stream instability (`\label{ex:weak2d}`,
  `\eqref{eq:weak}`, `\eqref{eq:two2d}`): initial data, three-way Hierarchical Tucker rank-1
  tensor factorization, spatial periodicity, and 2D charge neutrality.
-/

public section
namespace Papers.arxiv_2210_07208

open Filter Function MeasureTheory Real Set
open scoped Interval Topology

section LinearAdvection

/-- Exact solution `u(x_1, x_2, t) = \sin(x_1 + x_2 - 2t)` of the 2D linear advection problem. -/
noncomputable def linearAdvectionExact (t x₁ x₂ : ℝ) : ℝ := Real.sin (x₁ + x₂ - 2 * t)
theorem linearAdvectionExact_def :
    linearAdvectionExact = fun t x₁ x₂ ↦ Real.sin (x₁ + x₂ - 2 * t) := by rfl
@[simp, grind =] theorem linearAdvectionExact_apply (t x₁ x₂ : ℝ) :
    linearAdvectionExact t x₁ x₂ = Real.sin (x₁ + x₂ - 2 * t) := by rfl

theorem linearAdvectionExact_zero (x₁ x₂ : ℝ) :
    linearAdvectionExact 0 x₁ x₂ = Real.sin (x₁ + x₂) := by
  simp [linearAdvectionExact_apply]

theorem linearAdvectionExact_periodic_x₁ (t x₁ x₂ : ℝ) :
    linearAdvectionExact t (x₁ + 2 * Real.pi) x₂ = linearAdvectionExact t x₁ x₂ := by
  simp only [linearAdvectionExact_apply,
    show x₁ + 2 * Real.pi + x₂ - 2 * t = (x₁ + x₂ - 2 * t) + 2 * Real.pi by ring]
  exact Real.sin_add_two_pi _

theorem linearAdvectionExact_periodic_x₂ (t x₁ x₂ : ℝ) :
    linearAdvectionExact t x₁ (x₂ + 2 * Real.pi) = linearAdvectionExact t x₁ x₂ := by
  simp only [linearAdvectionExact_apply,
    show x₁ + (x₂ + 2 * Real.pi) - 2 * t = (x₁ + x₂ - 2 * t) + 2 * Real.pi by ring]
  exact Real.sin_add_two_pi _

/-- Exact PDE satisfaction `u_t + u_{x_1} + u_{x_2} = 0` for `\label{ex:linear}`. -/
theorem linearAdvectionExact_pde (t x₁ x₂ : ℝ) :
    deriv (linearAdvectionExact · x₁ x₂) t +
      deriv (linearAdvectionExact t · x₂) x₁ +
      deriv (linearAdvectionExact t x₁) x₂ = 0 := by
  have hdt : HasDerivAt (linearAdvectionExact · x₁ x₂)
      (Real.cos (x₁ + x₂ - 2 * t) * (-2)) t := by
    have hi : HasDerivAt (fun s : ℝ ↦ x₁ + x₂ - 2 * s) (-2) t := by
      convert ((hasDerivAt_const t (x₁ + x₂)).sub ((hasDerivAt_id' t).const_mul 2)) using 1
      norm_num
    exact hi.sin
  have hdx₁ : HasDerivAt (linearAdvectionExact t · x₂) (Real.cos (x₁ + x₂ - 2 * t) * 1) x₁ := by
    have hi : HasDerivAt (fun y : ℝ ↦ y + x₂ - 2 * t) 1 x₁ := by
      convert (((hasDerivAt_id' x₁).add_const x₂).sub_const (2 * t)) using 1
    exact hi.sin
  have hdx₂ : HasDerivAt (linearAdvectionExact t x₁) (Real.cos (x₁ + x₂ - 2 * t) * 1) x₂ := by
    have hi : HasDerivAt (fun y : ℝ ↦ x₁ + y - 2 * t) 1 x₂ := by
      convert (((hasDerivAt_const x₂ x₁).add (hasDerivAt_id' x₂)).sub_const (2 * t)) using 1
      norm_num
    exact hi.sin
  rw [hdt.deriv, hdx₁.deriv, hdx₂.deriv]; ring

/-- Exact rank-2 separable representation `u(x_1, x_2, t) = \sin(x_1 - 2t)\cos(x_2) +
\cos(x_1 - 2t)\sin(x_2)` explaining why the numerical rank stays 2.
-/
theorem linearAdvectionExact_rank_two (t x₁ x₂ : ℝ) :
    linearAdvectionExact t x₁ x₂ =
      Real.sin (x₁ - 2 * t) * Real.cos x₂ + Real.cos (x₁ - 2 * t) * Real.sin x₂ := by
  rw [linearAdvectionExact_apply, show x₁ + x₂ - 2 * t = (x₁ - 2 * t) + x₂ by ring]
  exact Real.sin_add (x₁ - 2 * t) x₂

end LinearAdvection

section ForcedVlasovPoisson

/-- Manufactured distribution `f` for the forced 1D1V Vlasov–Poisson problem. -/
noncomputable def forcedVpExactF (t x v : ℝ) : ℝ :=
  (2 - Real.cos (2 * x - 2 * Real.pi * t)) * Real.exp (-(4 * v - 1) ^ 2 / 4)
theorem forcedVpExactF_def : forcedVpExactF =
    fun t x v ↦ (2 - Real.cos (2 * x - 2 * Real.pi * t)) * Real.exp (-(4 * v - 1) ^ 2 / 4) := by
  rfl
@[simp, grind =] theorem forcedVpExactF_apply (t x v : ℝ) : forcedVpExactF t x v =
    (2 - Real.cos (2 * x - 2 * Real.pi * t)) * Real.exp (-(4 * v - 1) ^ 2 / 4) := by rfl

/-- Manufactured electric field `E(x, t) = -(\sqrt{\pi}/4)\sin(2x - 2\pi t)` for the forced
1D1V Vlasov–Poisson benchmark. -/
noncomputable def forcedVpExactE (t x : ℝ) : ℝ :=
  -(Real.sqrt Real.pi / 4) * Real.sin (2 * x - 2 * Real.pi * t)
theorem forcedVpExactE_def : forcedVpExactE =
    fun t x ↦ -(Real.sqrt Real.pi / 4) * Real.sin (2 * x - 2 * Real.pi * t) := by rfl
@[simp, grind =] theorem forcedVpExactE_apply (t x : ℝ) : forcedVpExactE t x =
    -(Real.sqrt Real.pi / 4) * Real.sin (2 * x - 2 * Real.pi * t) := by rfl

/-- Manufactured forcing source `\psi(x, v, t)` for the forced 1D1V Vlasov–Poisson benchmark. -/
noncomputable def forcedVpSource (t x v : ℝ) : ℝ :=
  (((4 * Real.sqrt Real.pi + 2) * v - (2 * Real.pi + Real.sqrt Real.pi)) *
      Real.sin (2 * x - 2 * Real.pi * t) +
    Real.sqrt Real.pi * (1 / 4 - v) * Real.sin (4 * x - 4 * Real.pi * t)) *
    Real.exp (-(4 * v - 1) ^ 2 / 4)
theorem forcedVpSource_def : forcedVpSource = fun t x v ↦
    (((4 * Real.sqrt Real.pi + 2) * v - (2 * Real.pi + Real.sqrt Real.pi)) *
        Real.sin (2 * x - 2 * Real.pi * t) +
      Real.sqrt Real.pi * (1 / 4 - v) * Real.sin (4 * x - 4 * Real.pi * t)) *
      Real.exp (-(4 * v - 1) ^ 2 / 4) := by rfl
@[simp, grind =] theorem forcedVpSource_apply (t x v : ℝ) : forcedVpSource t x v =
    (((4 * Real.sqrt Real.pi + 2) * v - (2 * Real.pi + Real.sqrt Real.pi)) *
        Real.sin (2 * x - 2 * Real.pi * t) +
      Real.sqrt Real.pi * (1 / 4 - v) * Real.sin (4 * x - 4 * Real.pi * t)) *
      Real.exp (-(4 * v - 1) ^ 2 / 4) := by rfl

private theorem integral_exp_four_sq :
    ∫ u : ℝ, Real.exp (-(4 : ℝ) * u ^ 2) = Real.sqrt Real.pi / 2 := by
  rw [integral_gaussian (4 : ℝ),
    show Real.pi / (4 : ℝ) = Real.pi / (2 : ℝ) ^ 2 by norm_num,
    Real.sqrt_div (Real.pi_pos.le), Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]

private theorem tendsto_mul_exp_four_sq_atTop :
    Tendsto (fun u : ℝ ↦ u * Real.exp (-(4 : ℝ) * u ^ 2)) atTop (𝓝 0) := by
  have h0 : Tendsto (fun u : ℝ ↦ (4 * u) ^ 1 * Real.exp (-(4 * u))) atTop (𝓝 0) :=
    (tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
      (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 4))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using h0)
    (eventually_ge_atTop (1 : ℝ) |>.mono fun u hu ↦
      mul_nonneg (by linarith) (Real.exp_pos _).le)
    (eventually_ge_atTop (1 : ℝ) |>.mono fun u hu ↦ ?_)
  have hle : 4 * u ≤ 4 * u ^ 2 := by nlinarith
  calc u * Real.exp (-(4 : ℝ) * u ^ 2) ≤ u * Real.exp (-(4 * u)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by linarith)
    _ ≤ 4 * u * Real.exp (-(4 * u)) := by
        have := Real.exp_pos (-(4 * u)); nlinarith

private theorem integral_mul_exp_four_sq_zero :
    ∫ u : ℝ, u * Real.exp (-(4 : ℝ) * u ^ 2) = 0 := by
  have hder : ∀ u : ℝ, HasDerivAt (fun z : ℝ ↦ -(1 / 8 : ℝ) * Real.exp (-(4 : ℝ) * z ^ 2))
      (u * Real.exp (-(4 : ℝ) * u ^ 2)) u := fun u ↦ by
    convert (((hasDerivAt_pow 2 u).const_mul (-(4 : ℝ))).exp.const_mul (-(1 / 8 : ℝ))) using 1
    dsimp; ring
  have hint : Integrable fun u : ℝ ↦ u * Real.exp (-(4 : ℝ) * u ^ 2) := by
    simpa [mul_comm] using integrable_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 4)
  have hdecay : Tendsto (fun u : ℝ ↦ -(1 / 8 : ℝ) * Real.exp (-(4 : ℝ) * u ^ 2))
      atTop (𝓝 0) := by
    have he := (tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg
      (by norm_num : -(4 : ℝ) < 0) |>.comp (tendsto_pow_atTop two_ne_zero))).const_mul
      (-(1 / 8 : ℝ))
    simpa using he
  have hdecay' : Tendsto (fun u : ℝ ↦ -(1 / 8 : ℝ) * Real.exp (-(4 : ℝ) * u ^ 2))
      atBot (𝓝 0) := by
    have hcomp := hdecay.comp tendsto_neg_atBot_atTop
    simpa [Function.comp_def, neg_sq] using hcomp
  exact integral_hasDerivAt_eq_zero hder hint hdecay hdecay'

/-- Exact charge density `\rho(x, t) = \frac{\sqrt{\pi}}{2}(2 - \cos(2x - 2\pi t))`
for the forced 1D1V Vlasov–Poisson benchmark. -/
theorem vlasovMass1D_forcedVpExactF (t x : ℝ) :
    vlasovMass1D forcedVpExactF t x =
      (Real.sqrt Real.pi / 2) * (2 - Real.cos (2 * x - 2 * Real.pi * t)) := by
  rw [vlasovMass1D_apply]
  simp_rw [forcedVpExactF_apply,
    show ∀ v : ℝ, -(4 * v - 1) ^ 2 / 4 = -(4 : ℝ) * (v - 1 / 4) ^ 2 from fun _ ↦ by ring]
  rw [integral_const_mul,
    integral_sub_right_eq_self (fun u ↦ Real.exp (-(4 : ℝ) * u ^ 2)) (1 / 4 : ℝ),
    integral_exp_four_sq]
  ring

/-- Exact Poisson equation `E_x(x, t) = \rho(x, t) - \sqrt{\pi}` for the forced 1D1V
Vlasov–Poisson benchmark. -/
theorem forcedVp_poisson (t x : ℝ) :
    deriv (forcedVpExactE t) x = vlasovMass1D forcedVpExactF t x - Real.sqrt Real.pi := by
  have hd : HasDerivAt (forcedVpExactE t)
      (-(Real.sqrt Real.pi / 4) * (Real.cos (2 * x - 2 * Real.pi * t) * 2)) x := by
    have hi : HasDerivAt (fun y : ℝ ↦ 2 * y - 2 * Real.pi * t) 2 x := by
      convert (((hasDerivAt_id' x).const_mul 2).sub_const (2 * Real.pi * t)) using 1
      ring
    exact (hi.sin).const_mul _
  rw [hd.deriv, vlasovMass1D_forcedVpExactF]; ring

/-- Exact forced Vlasov equation `\partial_t f + v \partial_x f + E \partial_v f = \psi`
for the forced 1D1V Vlasov–Poisson benchmark. -/
theorem forcedVp_pde (t x v : ℝ) :
    vlasovTransport1D forcedVpExactE forcedVpExactF t x v = forcedVpSource t x v := by
  have hdt : HasDerivAt (forcedVpExactF · x v)
      ((Real.sin (2 * x - 2 * Real.pi * t) * (-2 * Real.pi)) *
        Real.exp (-(4 * v - 1) ^ 2 / 4)) t := by
    have hi : HasDerivAt (fun s : ℝ ↦ 2 * x - 2 * Real.pi * s) (-2 * Real.pi) t := by
      convert
        ((hasDerivAt_const t (2 * x)).sub ((hasDerivAt_id' t).const_mul (2 * Real.pi))) using 1
      ring
    have hfn : (forcedVpExactF · x v) = fun s : ℝ ↦
        (2 - Real.cos (2 * x - 2 * Real.pi * s)) * Real.exp (-(4 * v - 1) ^ 2 / 4) := rfl
    rw [hfn]
    convert (hi.cos.const_sub (2 : ℝ)).mul_const (Real.exp (-(4 * v - 1) ^ 2 / 4)) using 1
    ring
  have hdx : HasDerivAt (forcedVpExactF t · v)
      ((Real.sin (2 * x - 2 * Real.pi * t) * 2) * Real.exp (-(4 * v - 1) ^ 2 / 4)) x := by
    have hi : HasDerivAt (fun y : ℝ ↦ 2 * y - 2 * Real.pi * t) 2 x := by
      convert (((hasDerivAt_id' x).const_mul 2).sub_const (2 * Real.pi * t)) using 1
      ring
    have hfn : (forcedVpExactF t · v) = fun y : ℝ ↦
        (2 - Real.cos (2 * y - 2 * Real.pi * t)) * Real.exp (-(4 * v - 1) ^ 2 / 4) := rfl
    rw [hfn]
    convert (hi.cos.const_sub (2 : ℝ)).mul_const (Real.exp (-(4 * v - 1) ^ 2 / 4)) using 1
    ring
  have hdv : HasDerivAt (forcedVpExactF t x)
      ((2 - Real.cos (2 * x - 2 * Real.pi * t)) *
        (Real.exp (-(4 * v - 1) ^ 2 / 4) * (-2 * (4 * v - 1)))) v := by
    have hi : HasDerivAt (fun u : ℝ ↦ -(4 * u - 1) ^ 2 / 4) (-2 * (4 * v - 1)) v := by
      have h1 : HasDerivAt (fun u : ℝ ↦ 4 * u - 1) 4 v := by
        convert (((hasDerivAt_id' v).const_mul 4).sub_const (1 : ℝ)) using 1
        ring
      convert ((h1.pow 2).neg.div_const 4) using 1
      dsimp; ring
    exact (hi.exp).const_mul _
  rw [vlasovTransport1D_apply, hdt.deriv, hdx.deriv, hdv.deriv, forcedVpExactE_apply,
    forcedVpSource_apply,
    show 4 * x - 4 * Real.pi * t = 2 * (2 * x - 2 * Real.pi * t) by ring,
    Real.sin_two_mul]
  ring

/-- Exact current density `J(x, t) = \frac{1}{4}\rho(x, t)` for the forced 1D1V Vlasov–Poisson
benchmark (`\label{ex:forced}`, `numerical.tex:78`). -/
theorem vlasovCurrent1D_forcedVpExactF (t x : ℝ) :
    vlasovCurrent1D forcedVpExactF t x = (1 / 4 : ℝ) * vlasovMass1D forcedVpExactF t x := by
  rw [vlasovCurrent1D_apply, vlasovMass1D_apply]
  simp_rw [forcedVpExactF_apply,
    show ∀ v : ℝ, v * ((2 - Real.cos (2 * x - 2 * Real.pi * t)) *
      Real.exp (-(4 * v - 1) ^ 2 / 4)) =
      (2 - Real.cos (2 * x - 2 * Real.pi * t)) *
        (((v - 1 / 4) + 1 / 4) * Real.exp (-(4 : ℝ) * (v - 1 / 4) ^ 2)) from fun _ ↦ by ring,
    show ∀ v : ℝ, (2 - Real.cos (2 * x - 2 * Real.pi * t)) * Real.exp (-(4 * v - 1) ^ 2 / 4) =
      (2 - Real.cos (2 * x - 2 * Real.pi * t)) * Real.exp (-(4 : ℝ) * (v - 1 / 4) ^ 2) from
      fun _ ↦ by ring]
  rw [integral_const_mul, integral_const_mul,
    integral_sub_right_eq_self (fun u ↦ (u + 1 / 4) * Real.exp (-(4 : ℝ) * u ^ 2)) (1 / 4 : ℝ),
    integral_sub_right_eq_self (fun u ↦ Real.exp (-(4 : ℝ) * u ^ 2)) (1 / 4 : ℝ)]
  have h1 : Integrable fun u : ℝ ↦ u * Real.exp (-(4 : ℝ) * u ^ 2) := by
    simpa [mul_comm] using integrable_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 4)
  have h0 : Integrable fun u : ℝ ↦ (1 / 4 : ℝ) * Real.exp (-(4 : ℝ) * u ^ 2) :=
    (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 4)).const_mul (1 / 4 : ℝ)
  have hsplit : (fun u : ℝ ↦ (u + 1 / 4) * Real.exp (-(4 : ℝ) * u ^ 2)) =
      fun u : ℝ ↦ u * Real.exp (-(4 : ℝ) * u ^ 2) + (1 / 4 : ℝ) * Real.exp (-(4 : ℝ) * u ^ 2) := by
    ext u; ring
  rw [hsplit, integral_add h1 h0, integral_mul_exp_four_sq_zero, integral_const_mul, zero_add]
  ring

/-- Macroscopic mass balance equation `\partial_t \rho + \partial_x J = ...` for the forced 1D1V
Vlasov–Poisson benchmark (`\label{ex:forced}`, `numerical.tex:78`). -/
theorem forcedVp_macro_mass_balance (t x : ℝ) :
    deriv (vlasovMass1D forcedVpExactF · x) t + deriv (vlasovCurrent1D forcedVpExactF t) x =
      (Real.sqrt Real.pi / 4) * (1 - 4 * Real.pi) * Real.sin (2 * x - 2 * Real.pi * t) := by
  have hfn_t : (vlasovMass1D forcedVpExactF · x) =
      fun s : ℝ ↦ (Real.sqrt Real.pi / 2) * (2 - Real.cos (2 * x - 2 * Real.pi * s)) :=
    funext fun s ↦ vlasovMass1D_forcedVpExactF s x
  have hfn_x : vlasovCurrent1D forcedVpExactF t =
      fun y : ℝ ↦ (1 / 4 : ℝ) * ((Real.sqrt Real.pi / 2) *
        (2 - Real.cos (2 * y - 2 * Real.pi * t))) :=
    funext fun y ↦ by rw [vlasovCurrent1D_forcedVpExactF, vlasovMass1D_forcedVpExactF]
  have hdt : HasDerivAt (fun s : ℝ ↦ (Real.sqrt Real.pi / 2) *
      (2 - Real.cos (2 * x - 2 * Real.pi * s)))
      ((Real.sqrt Real.pi / 2) * (Real.sin (2 * x - 2 * Real.pi * t) * (-2 * Real.pi))) t := by
    have hi : HasDerivAt (fun s : ℝ ↦ 2 * x - 2 * Real.pi * s) (-2 * Real.pi) t := by
      convert
        ((hasDerivAt_const t (2 * x)).sub ((hasDerivAt_id' t).const_mul (2 * Real.pi))) using 1
      ring
    convert (hi.cos.const_sub (2 : ℝ)).const_mul (Real.sqrt Real.pi / 2) using 1
    ring
  have hdx : HasDerivAt (fun y : ℝ ↦ (1 / 4 : ℝ) * ((Real.sqrt Real.pi / 2) *
      (2 - Real.cos (2 * y - 2 * Real.pi * t))))
      ((1 / 4 : ℝ) * ((Real.sqrt Real.pi / 2) *
        (Real.sin (2 * x - 2 * Real.pi * t) * 2))) x := by
    have hi : HasDerivAt (fun y : ℝ ↦ 2 * y - 2 * Real.pi * t) 2 x := by
      convert (((hasDerivAt_id' x).const_mul 2).sub_const (2 * Real.pi * t)) using 1
      ring
    convert ((hi.cos.const_sub (2 : ℝ)).const_mul (Real.sqrt Real.pi / 2)).const_mul (1 / 4 : ℝ)
      using 1
    ring
  rw [hfn_t, hfn_x, hdt.deriv, hdx.deriv]; ring

private theorem integral_u_sq_exp_four_sq :
    ∫ u : ℝ, u ^ 2 * Real.exp (-(4 : ℝ) * u ^ 2) = Real.sqrt Real.pi / 16 := by
  have hder : ∀ u : ℝ, HasDerivAt (fun z : ℝ ↦ -(1 / 8 : ℝ) * Real.exp (-(4 : ℝ) * z ^ 2))
      (u * Real.exp (-(4 : ℝ) * u ^ 2)) u := fun u ↦ by
    convert (((hasDerivAt_pow 2 u).const_mul (-(4 : ℝ))).exp.const_mul (-(1 / 8 : ℝ))) using 1
    dsimp; ring
  have hg_int : Integrable fun u : ℝ ↦ -(1 / 8 : ℝ) * Real.exp (-(4 : ℝ) * u ^ 2) :=
    (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 4)).const_mul _
  have hvg'_int : Integrable fun u : ℝ ↦ u * (u * Real.exp (-(4 : ℝ) * u ^ 2)) := by
    simpa [sq, mul_assoc, mul_comm] using
      integrable_rpow_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 4)
        (by norm_num : (-1 : ℝ) < 2)
  have htop : Tendsto (fun u : ℝ ↦ u * (-(1 / 8 : ℝ) * Real.exp (-(4 : ℝ) * u ^ 2)))
      atTop (𝓝 0) := by
    simpa [mul_assoc, mul_left_comm] using tendsto_mul_exp_four_sq_atTop.const_mul (-(1 / 8 : ℝ))
  have hbot : Tendsto (fun u : ℝ ↦ u * (-(1 / 8 : ℝ) * Real.exp (-(4 : ℝ) * u ^ 2)))
      atBot (𝓝 0) := by
    have hcomp := tendsto_mul_exp_four_sq_atTop.comp tendsto_neg_atBot_atTop
    simpa [Function.comp_def, neg_sq, mul_assoc, mul_left_comm] using hcomp.const_mul (1 / 8 : ℝ)
  have hibp := integral_mul_hasDerivAt_eq_neg hder hg_int hvg'_int htop hbot
  simp_rw [← mul_assoc, ← sq] at hibp
  rw [hibp, integral_const_mul, integral_exp_four_sq]; ring

private theorem integral_u_cube_exp_four_sq_zero :
    ∫ u : ℝ, u ^ 3 * Real.exp (-(4 : ℝ) * u ^ 2) = 0 := by
  have hder : ∀ u : ℝ,
      HasDerivAt (fun z : ℝ ↦ -(1 / 8 : ℝ) * (z ^ 2 + 1 / 4) * Real.exp (-(4 : ℝ) * z ^ 2))
        (u ^ 3 * Real.exp (-(4 : ℝ) * u ^ 2)) u := fun u ↦ by
    have h1 : HasDerivAt (fun z : ℝ ↦ -(1 / 8 : ℝ) * (z ^ 2 + 1 / 4))
        (-(1 / 4 : ℝ) * u) u := by
      convert (((hasDerivAt_pow 2 u).add_const (1 / 4 : ℝ)).const_mul (-(1 / 8 : ℝ))) using 1
      ring
    have h2 : HasDerivAt (fun z : ℝ ↦ Real.exp (-(4 : ℝ) * z ^ 2))
        (Real.exp (-(4 : ℝ) * u ^ 2) * (-(8 : ℝ) * u)) u := by
      convert ((hasDerivAt_pow 2 u).const_mul (-(4 : ℝ))).exp using 1
      dsimp; ring
    convert h1.mul h2 using 1
    ring
  have hint : Integrable fun u : ℝ ↦ u ^ 3 * Real.exp (-(4 : ℝ) * u ^ 2) := by
    simpa [mul_comm] using
      integrable_rpow_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 4)
        (by norm_num : (-1 : ℝ) < 3)
  have htop : Tendsto
      (fun u : ℝ ↦ -(1 / 8 : ℝ) * (u ^ 2 + 1 / 4) * Real.exp (-(4 : ℝ) * u ^ 2))
      atTop (𝓝 0) := by
    have h0 : Tendsto (fun u : ℝ ↦ (4 * u) ^ 2 * Real.exp (-(4 * u))) atTop (𝓝 0) :=
      (tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp
        (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 4))
    have hbd : Tendsto (fun u : ℝ ↦ (u ^ 2 + 1 / 4) * Real.exp (-(4 : ℝ) * u ^ 2))
        atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0
        (Eventually.of_forall fun u ↦ mul_nonneg (by positivity) (Real.exp_pos _).le)
        (eventually_ge_atTop (1 : ℝ) |>.mono fun u hu ↦ ?_)
      have hexp : Real.exp (-(4 : ℝ) * u ^ 2) ≤ Real.exp (-(4 * u)) :=
        Real.exp_le_exp.mpr (by nlinarith)
      have hsq : u ^ 2 + 1 / 4 ≤ (4 * u) ^ 2 := by nlinarith
      exact mul_le_mul hsq hexp (Real.exp_pos _).le (by positivity)
    simpa [mul_assoc] using hbd.const_mul (-(1 / 8 : ℝ))
  have hbot : Tendsto
      (fun u : ℝ ↦ -(1 / 8 : ℝ) * (u ^ 2 + 1 / 4) * Real.exp (-(4 : ℝ) * u ^ 2))
      atBot (𝓝 0) := by
    have hcomp := htop.comp tendsto_neg_atBot_atTop
    simpa [Function.comp_def, neg_sq] using hcomp
  exact integral_hasDerivAt_eq_zero hder hint htop hbot

/-- Exact stress tensor `\sigma(x, t) = \frac{3\sqrt{\pi}}{32}(2 - \cos(2x - 2\pi t))`
for the forced 1D1V Vlasov–Poisson benchmark. -/
theorem vlasovStress1D_forcedVpExactF (t x : ℝ) :
    vlasovStress1D forcedVpExactF t x =
      (3 * Real.sqrt Real.pi / 32) * (2 - Real.cos (2 * x - 2 * Real.pi * t)) := by
  rw [vlasovStress1D_apply]
  simp_rw [forcedVpExactF_apply,
    show ∀ v : ℝ, v ^ 2 * ((2 - Real.cos (2 * x - 2 * Real.pi * t)) *
      Real.exp (-(4 * v - 1) ^ 2 / 4)) =
      (2 - Real.cos (2 * x - 2 * Real.pi * t)) *
        (((v - 1 / 4) + 1 / 4) ^ 2 * Real.exp (-(4 : ℝ) * (v - 1 / 4) ^ 2)) from
      fun _ ↦ by ring]
  rw [integral_const_mul,
    integral_sub_right_eq_self (fun u ↦ (u + 1 / 4) ^ 2 * Real.exp (-(4 : ℝ) * u ^ 2))
      (1 / 4 : ℝ)]
  have h2 : Integrable fun u : ℝ ↦ u ^ 2 * Real.exp (-(4 : ℝ) * u ^ 2) := by
    simpa [mul_comm] using
      integrable_rpow_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 4)
        (by norm_num : (-1 : ℝ) < 2)
  have h1b : Integrable fun u : ℝ ↦ u * Real.exp (-(4 : ℝ) * u ^ 2) := by
    simpa [mul_comm] using integrable_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 4)
  have h1 : Integrable fun u : ℝ ↦ (1 / 2 : ℝ) * (u * Real.exp (-(4 : ℝ) * u ^ 2)) :=
    h1b.const_mul (1 / 2 : ℝ)
  have h0 : Integrable fun u : ℝ ↦ (1 / 16 : ℝ) * Real.exp (-(4 : ℝ) * u ^ 2) :=
    (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 4)).const_mul (1 / 16 : ℝ)
  have h21 : Integrable fun u : ℝ ↦ u ^ 2 * Real.exp (-(4 : ℝ) * u ^ 2) +
      (1 / 2 : ℝ) * (u * Real.exp (-(4 : ℝ) * u ^ 2)) := h2.add h1
  rw [show (fun u : ℝ ↦ (u + 1 / 4) ^ 2 * Real.exp (-(4 : ℝ) * u ^ 2)) =
      fun u ↦ (u ^ 2 * Real.exp (-(4 : ℝ) * u ^ 2) +
        (1 / 2 : ℝ) * (u * Real.exp (-(4 : ℝ) * u ^ 2))) +
        (1 / 16 : ℝ) * Real.exp (-(4 : ℝ) * u ^ 2) from funext fun _ ↦ by ring,
    integral_add h21 h0, integral_add h2 h1, integral_const_mul, integral_const_mul,
    integral_u_sq_exp_four_sq, integral_mul_exp_four_sq_zero, integral_exp_four_sq]
  ring

/-- Macroscopic momentum balance equation for the forced 1D1V Vlasov–Poisson benchmark
(`\label{ex:forced}`, `numerical.tex:79`). -/
theorem forcedVp_macro_momentum_balance (t x : ℝ) :
    deriv (vlasovCurrent1D forcedVpExactF · x) t + deriv (vlasovStress1D forcedVpExactF t) x =
      vlasovMass1D forcedVpExactF t x * forcedVpExactE t x +
        (Real.sqrt Real.pi / 16) * (3 + 4 * Real.sqrt Real.pi - 4 * Real.pi) *
          Real.sin (2 * x - 2 * Real.pi * t) -
        (Real.pi / 16) * Real.sin (4 * x - 4 * Real.pi * t) := by
  have hfn_t : (vlasovCurrent1D forcedVpExactF · x) =
      fun s : ℝ ↦ (Real.sqrt Real.pi / 8) * (2 - Real.cos (2 * x - 2 * Real.pi * s)) :=
    funext fun s ↦ by rw [vlasovCurrent1D_forcedVpExactF, vlasovMass1D_forcedVpExactF]; ring
  have hfn_x : vlasovStress1D forcedVpExactF t =
      fun y : ℝ ↦ (3 * Real.sqrt Real.pi / 32) * (2 - Real.cos (2 * y - 2 * Real.pi * t)) :=
    funext fun y ↦ vlasovStress1D_forcedVpExactF t y
  have hdt : HasDerivAt (fun s : ℝ ↦ (Real.sqrt Real.pi / 8) *
      (2 - Real.cos (2 * x - 2 * Real.pi * s)))
      ((Real.sqrt Real.pi / 8) * (Real.sin (2 * x - 2 * Real.pi * t) * (-2 * Real.pi))) t := by
    have hi : HasDerivAt (fun s : ℝ ↦ 2 * x - 2 * Real.pi * s) (-2 * Real.pi) t := by
      convert
        ((hasDerivAt_const t (2 * x)).sub ((hasDerivAt_id' t).const_mul (2 * Real.pi))) using 1
      ring
    convert (hi.cos.const_sub (2 : ℝ)).const_mul (Real.sqrt Real.pi / 8) using 1
    ring
  have hdx : HasDerivAt (fun y : ℝ ↦ (3 * Real.sqrt Real.pi / 32) *
      (2 - Real.cos (2 * y - 2 * Real.pi * t)))
      ((3 * Real.sqrt Real.pi / 32) * (Real.sin (2 * x - 2 * Real.pi * t) * 2)) x := by
    have hi : HasDerivAt (fun y : ℝ ↦ 2 * y - 2 * Real.pi * t) 2 x := by
      convert (((hasDerivAt_id' x).const_mul 2).sub_const (2 * Real.pi * t)) using 1
      ring
    convert (hi.cos.const_sub (2 : ℝ)).const_mul (3 * Real.sqrt Real.pi / 32) using 1
    ring
  rw [hfn_t, hfn_x, hdt.deriv, hdx.deriv, vlasovMass1D_forcedVpExactF, forcedVpExactE_apply,
    show 4 * x - 4 * Real.pi * t = 2 * (2 * x - 2 * Real.pi * t) by ring, Real.sin_two_mul]
  have hsq : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi :=
    Real.mul_self_sqrt Real.pi_pos.le
  have hterm : (Real.sqrt Real.pi / 2) * (2 - Real.cos (2 * x - 2 * Real.pi * t)) *
      (-(Real.sqrt Real.pi / 4) * Real.sin (2 * x - 2 * Real.pi * t)) =
      -(Real.pi / 8) * (2 - Real.cos (2 * x - 2 * Real.pi * t)) *
        Real.sin (2 * x - 2 * Real.pi * t) := by
    calc _ = -(Real.sqrt Real.pi * Real.sqrt Real.pi / 8) *
            (2 - Real.cos (2 * x - 2 * Real.pi * t)) * Real.sin (2 * x - 2 * Real.pi * t) := by ring
      _ = _ := by rw [hsq]
  have h4 : (Real.sqrt Real.pi / 16) * (3 + 4 * Real.sqrt Real.pi - 4 * Real.pi) =
      3 * Real.sqrt Real.pi / 16 + Real.pi / 4 - Real.pi * Real.sqrt Real.pi / 4 := by
    calc (Real.sqrt Real.pi / 16) * (3 + 4 * Real.sqrt Real.pi - 4 * Real.pi)
        = 3 * Real.sqrt Real.pi / 16 + (Real.sqrt Real.pi * Real.sqrt Real.pi) / 4 -
            Real.pi * Real.sqrt Real.pi / 4 := by ring
      _ = _ := by rw [hsq]
  rw [hterm, h4]
  ring

/-- Exact kinetic energy density `\kappa(x, t)` for the forced 1D1V Vlasov–Poisson benchmark. -/
theorem vlasovKineticEnergy1D_forcedVpExactF (t x : ℝ) :
    vlasovKineticEnergy1D forcedVpExactF t x =
      (3 * Real.sqrt Real.pi / 64) * (2 - Real.cos (2 * x - 2 * Real.pi * t)) := by
  rw [vlasovKineticEnergy1D_apply, show (∫ v, v ^ 2 * forcedVpExactF t x v) =
      vlasovStress1D forcedVpExactF t x from (vlasovStress1D_apply _ _ _).symm,
    vlasovStress1D_forcedVpExactF]
  ring

/-- Exact total energy density `e(x, t) = \kappa(x, t) + \frac{1}{2}E(x, t)^2` for the forced
1D1V Vlasov–Poisson benchmark. -/
theorem vlasovTotalEnergy1D_forcedVpExactF (t x : ℝ) :
    vlasovTotalEnergy1D forcedVpExactF forcedVpExactE t x =
      (3 * Real.sqrt Real.pi / 64) * (2 - Real.cos (2 * x - 2 * Real.pi * t)) +
        (Real.pi / 32) * (Real.sin (2 * x - 2 * Real.pi * t)) ^ 2 := by
  rw [vlasovTotalEnergy1D_apply, vlasovKineticEnergy1D_forcedVpExactF, forcedVpExactE_apply]
  have hsq : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi :=
    Real.mul_self_sqrt Real.pi_pos.le
  calc _ = (3 * Real.sqrt Real.pi / 64) * (2 - Real.cos (2 * x - 2 * Real.pi * t)) +
          ((Real.sqrt Real.pi * Real.sqrt Real.pi) / 32) *
            (Real.sin (2 * x - 2 * Real.pi * t)) ^ 2 := by ring
    _ = _ := by rw [hsq]

/-- Exact energy flux `Q(x, t)` for the forced 1D1V Vlasov–Poisson benchmark. -/
theorem vlasovEnergyFlux1D_forcedVpExactF (t x : ℝ) :
    vlasovEnergyFlux1D forcedVpExactF t x =
      (7 * Real.sqrt Real.pi / 256) * (2 - Real.cos (2 * x - 2 * Real.pi * t)) := by
  rw [vlasovEnergyFlux1D_apply]
  simp_rw [forcedVpExactF_apply,
    show ∀ v : ℝ, v ^ 3 * ((2 - Real.cos (2 * x - 2 * Real.pi * t)) *
      Real.exp (-(4 * v - 1) ^ 2 / 4)) =
      (2 - Real.cos (2 * x - 2 * Real.pi * t)) *
        (((v - 1 / 4) + 1 / 4) ^ 3 * Real.exp (-(4 : ℝ) * (v - 1 / 4) ^ 2)) from
      fun _ ↦ by ring]
  rw [integral_const_mul,
    integral_sub_right_eq_self (fun u ↦ (u + 1 / 4) ^ 3 * Real.exp (-(4 : ℝ) * u ^ 2))
      (1 / 4 : ℝ)]
  have h3 : Integrable fun u : ℝ ↦ u ^ 3 * Real.exp (-(4 : ℝ) * u ^ 2) := by
    simpa [mul_comm] using
      integrable_rpow_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 4)
        (by norm_num : (-1 : ℝ) < 3)
  have h2b : Integrable fun u : ℝ ↦ u ^ 2 * Real.exp (-(4 : ℝ) * u ^ 2) := by
    simpa [mul_comm] using
      integrable_rpow_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 4)
        (by norm_num : (-1 : ℝ) < 2)
  have h2 : Integrable fun u : ℝ ↦ (3 / 4 : ℝ) * (u ^ 2 * Real.exp (-(4 : ℝ) * u ^ 2)) :=
    h2b.const_mul (3 / 4 : ℝ)
  have h1b : Integrable fun u : ℝ ↦ u * Real.exp (-(4 : ℝ) * u ^ 2) := by
    simpa [mul_comm] using integrable_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 4)
  have h1 : Integrable fun u : ℝ ↦ (3 / 16 : ℝ) * (u * Real.exp (-(4 : ℝ) * u ^ 2)) :=
    h1b.const_mul (3 / 16 : ℝ)
  have h0 : Integrable fun u : ℝ ↦ (1 / 64 : ℝ) * Real.exp (-(4 : ℝ) * u ^ 2) :=
    (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 4)).const_mul (1 / 64 : ℝ)
  have h32 : Integrable fun u : ℝ ↦ u ^ 3 * Real.exp (-(4 : ℝ) * u ^ 2) +
      (3 / 4 : ℝ) * (u ^ 2 * Real.exp (-(4 : ℝ) * u ^ 2)) := h3.add h2
  have h321 : Integrable fun u : ℝ ↦ (u ^ 3 * Real.exp (-(4 : ℝ) * u ^ 2) +
      (3 / 4 : ℝ) * (u ^ 2 * Real.exp (-(4 : ℝ) * u ^ 2))) +
      (3 / 16 : ℝ) * (u * Real.exp (-(4 : ℝ) * u ^ 2)) := h32.add h1
  rw [show (fun u : ℝ ↦ (u + 1 / 4) ^ 3 * Real.exp (-(4 : ℝ) * u ^ 2)) =
      fun u ↦ ((u ^ 3 * Real.exp (-(4 : ℝ) * u ^ 2) +
        (3 / 4 : ℝ) * (u ^ 2 * Real.exp (-(4 : ℝ) * u ^ 2))) +
        (3 / 16 : ℝ) * (u * Real.exp (-(4 : ℝ) * u ^ 2))) +
        (1 / 64 : ℝ) * Real.exp (-(4 : ℝ) * u ^ 2) from funext fun _ ↦ by ring,
    integral_add h321 h0, integral_add h32 h1, integral_add h3 h2,
    integral_const_mul, integral_const_mul, integral_const_mul,
    integral_u_cube_exp_four_sq_zero, integral_u_sq_exp_four_sq,
    integral_mul_exp_four_sq_zero, integral_exp_four_sq]
  ring

/-- Macroscopic energy balance equation for the forced 1D1V Vlasov–Poisson benchmark
(`\label{ex:forced}`, `numerical.tex:81-82`). -/
theorem forcedVp_macro_energy_balance (t x : ℝ) :
    deriv (vlasovTotalEnergy1D forcedVpExactF forcedVpExactE · x) t +
      deriv (vlasovEnergyFlux1D forcedVpExactF t) x =
      (Real.sqrt Real.pi / 128) * (7 + 8 * Real.sqrt Real.pi - 12 * Real.pi) *
          Real.sin (2 * x - 2 * Real.pi * t) -
        (Real.pi / 64) * Real.sin (4 * x - 4 * Real.pi * t) +
        (Real.sqrt Real.pi / 8) * (2 - (1 - 4 * Real.pi) * Real.cos (2 * x - 2 * Real.pi * t)) *
          forcedVpExactE t x := by
  have hfn_t : (vlasovTotalEnergy1D forcedVpExactF forcedVpExactE · x) =
      fun s : ℝ ↦ (3 * Real.sqrt Real.pi / 64) * (2 - Real.cos (2 * x - 2 * Real.pi * s)) +
        (Real.pi / 32) * (Real.sin (2 * x - 2 * Real.pi * s)) ^ 2 :=
    funext fun s ↦ vlasovTotalEnergy1D_forcedVpExactF s x
  have hfn_x : vlasovEnergyFlux1D forcedVpExactF t =
      fun y : ℝ ↦ (7 * Real.sqrt Real.pi / 256) * (2 - Real.cos (2 * y - 2 * Real.pi * t)) :=
    funext fun y ↦ vlasovEnergyFlux1D_forcedVpExactF t y
  have hdt : HasDerivAt (fun s : ℝ ↦
      (3 * Real.sqrt Real.pi / 64) * (2 - Real.cos (2 * x - 2 * Real.pi * s)) +
        (Real.pi / 32) * (Real.sin (2 * x - 2 * Real.pi * s)) ^ 2)
      ((3 * Real.sqrt Real.pi / 64) * (Real.sin (2 * x - 2 * Real.pi * t) * (-2 * Real.pi)) +
        (Real.pi / 32) * (2 * Real.sin (2 * x - 2 * Real.pi * t) *
          (Real.cos (2 * x - 2 * Real.pi * t) * (-2 * Real.pi)))) t := by
    have hi : HasDerivAt (fun s : ℝ ↦ 2 * x - 2 * Real.pi * s) (-2 * Real.pi) t := by
      convert
        ((hasDerivAt_const t (2 * x)).sub ((hasDerivAt_id' t).const_mul (2 * Real.pi))) using 1
      ring
    have h1 : HasDerivAt (fun s : ℝ ↦ (3 * Real.sqrt Real.pi / 64) *
        (2 - Real.cos (2 * x - 2 * Real.pi * s)))
        ((3 * Real.sqrt Real.pi / 64) * (Real.sin (2 * x - 2 * Real.pi * t) * (-2 * Real.pi)))
        t := by
      convert (hi.cos.const_sub (2 : ℝ)).const_mul (3 * Real.sqrt Real.pi / 64) using 1
      ring
    have h2 : HasDerivAt (fun s : ℝ ↦ (Real.pi / 32) * (Real.sin (2 * x - 2 * Real.pi * s)) ^ 2)
        ((Real.pi / 32) * (2 * Real.sin (2 * x - 2 * Real.pi * t) *
          (Real.cos (2 * x - 2 * Real.pi * t) * (-2 * Real.pi)))) t := by
      convert ((hi.sin).pow 2).const_mul (Real.pi / 32) using 1
      ring
    have hsum : (fun s : ℝ ↦ (3 * Real.sqrt Real.pi / 64) *
          (2 - Real.cos (2 * x - 2 * Real.pi * s)) +
          (Real.pi / 32) * (Real.sin (2 * x - 2 * Real.pi * s)) ^ 2) =
        (fun s : ℝ ↦ (3 * Real.sqrt Real.pi / 64) *
          (2 - Real.cos (2 * x - 2 * Real.pi * s))) +
        (fun s : ℝ ↦ (Real.pi / 32) * (Real.sin (2 * x - 2 * Real.pi * s)) ^ 2) := by
      ext s; simp only [Pi.add_apply]
    rw [hsum]
    exact h1.add h2
  have hdx : HasDerivAt (fun y : ℝ ↦ (7 * Real.sqrt Real.pi / 256) *
      (2 - Real.cos (2 * y - 2 * Real.pi * t)))
      ((7 * Real.sqrt Real.pi / 256) * (Real.sin (2 * x - 2 * Real.pi * t) * 2)) x := by
    have hi : HasDerivAt (fun y : ℝ ↦ 2 * y - 2 * Real.pi * t) 2 x := by
      convert (((hasDerivAt_id' x).const_mul 2).sub_const (2 * Real.pi * t)) using 1
      ring
    convert (hi.cos.const_sub (2 : ℝ)).const_mul (7 * Real.sqrt Real.pi / 256) using 1
    ring
  rw [hfn_t, hfn_x, hdt.deriv, hdx.deriv, forcedVpExactE_apply,
    show 4 * x - 4 * Real.pi * t = 2 * (2 * x - 2 * Real.pi * t) by ring, Real.sin_two_mul]
  have hsq : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi :=
    Real.mul_self_sqrt Real.pi_pos.le
  have hterm : (Real.sqrt Real.pi / 8) *
      (2 - (1 - 4 * Real.pi) * Real.cos (2 * x - 2 * Real.pi * t)) *
      (-(Real.sqrt Real.pi / 4) * Real.sin (2 * x - 2 * Real.pi * t)) =
      -(Real.pi / 32) * (2 - (1 - 4 * Real.pi) * Real.cos (2 * x - 2 * Real.pi * t)) *
        Real.sin (2 * x - 2 * Real.pi * t) := by
    calc _ = -(Real.sqrt Real.pi * Real.sqrt Real.pi / 32) *
            (2 - (1 - 4 * Real.pi) * Real.cos (2 * x - 2 * Real.pi * t)) *
            Real.sin (2 * x - 2 * Real.pi * t) := by ring
      _ = _ := by rw [hsq]
  have h4 : (Real.sqrt Real.pi / 128) * (7 + 8 * Real.sqrt Real.pi - 12 * Real.pi) =
      7 * Real.sqrt Real.pi / 128 + Real.pi / 16 - 3 * Real.pi * Real.sqrt Real.pi / 32 := by
    calc (Real.sqrt Real.pi / 128) * (7 + 8 * Real.sqrt Real.pi - 12 * Real.pi)
        = 7 * Real.sqrt Real.pi / 128 + (Real.sqrt Real.pi * Real.sqrt Real.pi) / 16 -
            3 * Real.pi * Real.sqrt Real.pi / 32 := by ring
      _ = _ := by rw [hsq]
  rw [hterm, h4]
  ring

/-- Global conservation of total mass, momentum, and energy on `[-\pi, \pi]` for the forced 1D1V
Vlasov–Poisson benchmark (`\label{ex:forced}`, `numerical.tex:84`). -/
theorem forcedVp_global_conservation (t : ℝ) :
    ∫ x in (-Real.pi)..Real.pi, vlasovMass1D forcedVpExactF t x =
      2 * Real.pi * Real.sqrt Real.pi ∧
    ∫ x in (-Real.pi)..Real.pi, vlasovCurrent1D forcedVpExactF t x =
      Real.pi * Real.sqrt Real.pi / 2 ∧
    ∫ x in (-Real.pi)..Real.pi, vlasovTotalEnergy1D forcedVpExactF forcedVpExactE t x =
      3 * Real.pi * Real.sqrt Real.pi / 16 + Real.pi ^ 2 / 32 := by
  have hcos : ∫ x in (-Real.pi)..Real.pi, Real.cos (2 * x - 2 * Real.pi * t) = 0 := by
    have hd : ∀ x ∈ uIcc (-Real.pi) Real.pi,
        HasDerivAt (fun y : ℝ ↦ Real.sin (2 * y - 2 * Real.pi * t) / 2)
          (Real.cos (2 * x - 2 * Real.pi * t)) x := fun x _ ↦ by
      have hi : HasDerivAt (fun y : ℝ ↦ 2 * y - 2 * Real.pi * t) 2 x := by
        convert (((hasDerivAt_id' x).const_mul 2).sub_const (2 * Real.pi * t)) using 1
        ring
      convert (hi.sin).div_const 2 using 1
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((Real.continuous_cos.comp
        ((continuous_const.mul continuous_id).sub continuous_const)).intervalIntegrable _ _)]
    have hp : Real.sin (2 * Real.pi - 2 * Real.pi * t) =
        Real.sin (2 * (-Real.pi) - 2 * Real.pi * t) := by
      rw [show 2 * Real.pi - 2 * Real.pi * t =
          ((2 * (-Real.pi) - 2 * Real.pi * t) + 2 * Real.pi) + 2 * Real.pi by ring,
        Real.sin_add_two_pi, Real.sin_add_two_pi]
    rw [hp, sub_self]
  have hcos4 : ∫ x in (-Real.pi)..Real.pi, Real.cos (4 * x - 4 * Real.pi * t) = 0 := by
    have hd : ∀ x ∈ uIcc (-Real.pi) Real.pi,
        HasDerivAt (fun y : ℝ ↦ Real.sin (4 * y - 4 * Real.pi * t) / 4)
          (Real.cos (4 * x - 4 * Real.pi * t)) x := fun x _ ↦ by
      have hi : HasDerivAt (fun y : ℝ ↦ 4 * y - 4 * Real.pi * t) 4 x := by
        convert (((hasDerivAt_id' x).const_mul 4).sub_const (4 * Real.pi * t)) using 1
        ring
      convert (hi.sin).div_const 4 using 1
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((Real.continuous_cos.comp
        ((continuous_const.mul continuous_id).sub continuous_const)).intervalIntegrable _ _)]
    have hp : Real.sin (4 * Real.pi - 4 * Real.pi * t) =
        Real.sin (4 * (-Real.pi) - 4 * Real.pi * t) := by
      rw [show 4 * Real.pi - 4 * Real.pi * t =
          ((((4 * (-Real.pi) - 4 * Real.pi * t) + 2 * Real.pi) + 2 * Real.pi) +
            2 * Real.pi) + 2 * Real.pi by ring,
        Real.sin_add_two_pi, Real.sin_add_two_pi, Real.sin_add_two_pi, Real.sin_add_two_pi]
    rw [hp, sub_self]
  have htwocos : ∫ x in (-Real.pi)..Real.pi, (2 - Real.cos (2 * x - 2 * Real.pi * t)) =
      4 * Real.pi := by
    have hic : IntervalIntegrable (fun x : ℝ ↦ Real.cos (2 * x - 2 * Real.pi * t))
        volume (-Real.pi) Real.pi :=
      (Real.continuous_cos.comp
        ((continuous_const.mul continuous_id).sub continuous_const)).intervalIntegrable _ _
    rw [intervalIntegral.integral_sub intervalIntegrable_const hic, hcos, sub_zero,
      intervalIntegral.integral_const, smul_eq_mul]
    ring
  have hsin2 : ∫ x in (-Real.pi)..Real.pi, (Real.sin (2 * x - 2 * Real.pi * t)) ^ 2 =
      Real.pi := by
    have hid : (fun x : ℝ ↦ (Real.sin (2 * x - 2 * Real.pi * t)) ^ 2) =
        fun x : ℝ ↦ (1 / 2 : ℝ) - (1 / 2 : ℝ) * Real.cos (4 * x - 4 * Real.pi * t) := by
      ext x
      have hc := Real.cos_two_mul (2 * x - 2 * Real.pi * t)
      have hs := Real.sin_sq_add_cos_sq (2 * x - 2 * Real.pi * t)
      rw [show 2 * (2 * x - 2 * Real.pi * t) = 4 * x - 4 * Real.pi * t by ring] at hc
      linarith
    have hic4 : IntervalIntegrable (fun x : ℝ ↦ (1 / 2 : ℝ) * Real.cos (4 * x - 4 * Real.pi * t))
        volume (-Real.pi) Real.pi :=
      ((Real.continuous_cos.comp
        ((continuous_const.mul continuous_id).sub continuous_const)).const_mul
        (1 / 2 : ℝ)).intervalIntegrable _ _
    rw [hid, intervalIntegral.integral_sub intervalIntegrable_const hic4,
      intervalIntegral.integral_const_mul, hcos4, mul_zero, sub_zero,
      intervalIntegral.integral_const, smul_eq_mul]
    ring
  refine ⟨?_, ?_, ?_⟩
  · simp_rw [vlasovMass1D_forcedVpExactF, intervalIntegral.integral_const_mul, htwocos]
    ring
  · simp_rw [vlasovCurrent1D_forcedVpExactF, vlasovMass1D_forcedVpExactF,
      intervalIntegral.integral_const_mul, htwocos]
    ring
  · simp_rw [vlasovTotalEnergy1D_forcedVpExactF]
    have hi1 : IntervalIntegrable (fun x : ℝ ↦
        (3 * Real.sqrt Real.pi / 64) * (2 - Real.cos (2 * x - 2 * Real.pi * t)))
        volume (-Real.pi) Real.pi :=
      ((continuous_const.sub (Real.continuous_cos.comp
        ((continuous_const.mul continuous_id).sub continuous_const))).const_mul _
      ).intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun x : ℝ ↦
        (Real.pi / 32) * (Real.sin (2 * x - 2 * Real.pi * t)) ^ 2)
        volume (-Real.pi) Real.pi :=
      (((Real.continuous_sin.comp
        ((continuous_const.mul continuous_id).sub continuous_const)).pow 2).const_mul
        _).intervalIntegrable _ _
    rw [intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, htwocos, hsin2]
    ring

/-- `\pi`-periodicity and rank-1 separability for the forced 1D1V Vlasov–Poisson benchmark. -/
theorem forcedVpExactF_periodic_and_rank_one (t x v : ℝ) :
    forcedVpExactF t (x + Real.pi) v = forcedVpExactF t x v ∧
    forcedVpExactE t (x + Real.pi) = forcedVpExactE t x ∧
    forcedVpSource t (x + Real.pi) v = forcedVpSource t x v ∧
    forcedVpExactF t x v =
      (2 - Real.cos (2 * x - 2 * Real.pi * t)) * Real.exp (-(4 * v - 1) ^ 2 / 4) := by
  have h2 : 2 * (x + Real.pi) - 2 * Real.pi * t =
      (2 * x - 2 * Real.pi * t) + 2 * Real.pi := by ring
  have h4 : 4 * (x + Real.pi) - 4 * Real.pi * t =
      ((4 * x - 4 * Real.pi * t) + 2 * Real.pi) + 2 * Real.pi := by ring
  refine ⟨?_, ?_, ?_, forcedVpExactF_apply t x v⟩
  · simp only [forcedVpExactF_apply, h2, Real.cos_add_two_pi]
  · simp only [forcedVpExactE_apply, h2, Real.sin_add_two_pi]
  · simp only [forcedVpSource_apply, h2, h4, Real.sin_add_two_pi]

end ForcedVlasovPoisson

section LandauBumpAnd2D2VInitialData

/-- 1D1V Landau damping initial distribution (`\eqref{eq:landau1d}`). -/
noncomputable def landau1DInit (α k x v : ℝ) : ℝ :=
  (Real.sqrt (2 * Real.pi))⁻¹ * (1 + α * Real.cos (k * x)) * Real.exp (-v ^ 2 / 2)
theorem landau1DInit_def : landau1DInit = fun α k x v ↦
    (Real.sqrt (2 * Real.pi))⁻¹ * (1 + α * Real.cos (k * x)) * Real.exp (-v ^ 2 / 2) := by rfl
@[simp, grind =] theorem landau1DInit_apply (α k x v : ℝ) : landau1DInit α k x v =
    (Real.sqrt (2 * Real.pi))⁻¹ * (1 + α * Real.cos (k * x)) * Real.exp (-v ^ 2 / 2) := by rfl

/-- Exact initial charge density `\rho_0(x) = 1 + \alpha \cos(kx)` for 1D1V Landau damping. -/
theorem vlasovMass1D_landau1DInit (α k x : ℝ) :
    vlasovMass1D (fun _ y v ↦ landau1DInit α k y v) 0 x = 1 + α * Real.cos (k * x) := by
  rw [vlasovMass1D_apply]
  simp_rw [landau1DInit_apply,
    show ∀ v : ℝ, (Real.sqrt (2 * Real.pi))⁻¹ * (1 + α * Real.cos (k * x)) *
      Real.exp (-v ^ 2 / 2) =
      ((Real.sqrt (2 * Real.pi))⁻¹ * (1 + α * Real.cos (k * x))) *
        Real.exp (-(1 / 2 : ℝ) * v ^ 2) from fun _ ↦ by ring]
  rw [integral_const_mul, integral_gaussian (1 / 2 : ℝ),
    show Real.pi / (1 / 2 : ℝ) = 2 * Real.pi by ring]
  have hne : Real.sqrt (2 * Real.pi) ≠ 0 := Real.sqrt_ne_zero'.mpr (by positivity)
  field_simp [hne]

/-- Spatial period `L_x = 2\pi / k` and global charge neutrality
`\int_0^{L_x} (\rho_0(x) - 1)\,dx = 0` for 1D1V Landau damping. -/
theorem landau1DInit_period_and_neutrality (α : ℝ) {k : ℝ} (hk : k ≠ 0) (x v : ℝ) :
    landau1DInit α k (x + 2 * Real.pi / k) v = landau1DInit α k x v ∧
    ∫ y in (0 : ℝ)..(2 * Real.pi / k),
      (vlasovMass1D (fun _ z w ↦ landau1DInit α k z w) 0 y - 1) = 0 := by
  refine ⟨?_, ?_⟩
  · simp only [landau1DInit_apply,
      show k * (x + 2 * Real.pi / k) = k * x + 2 * Real.pi by field_simp [hk],
      Real.cos_add_two_pi]
  · simp_rw [vlasovMass1D_landau1DInit, add_sub_cancel_left]
    rw [intervalIntegral.integral_const_mul]
    have hd : ∀ y ∈ uIcc (0 : ℝ) (2 * Real.pi / k),
        HasDerivAt (fun z : ℝ ↦ Real.sin (k * z) / k) (Real.cos (k * y)) y := fun y _ ↦ by
      have h1 : HasDerivAt (fun z : ℝ ↦ Real.sin (k * z)) (Real.cos (k * y) * k) y := by
        simpa using ((hasDerivAt_id' y).const_mul k).sin
      convert h1.div_const k using 1
      field_simp [hk]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _),
      mul_div_cancel₀ _ hk]
    simp

/-- 1D1V bump-on-tail initial distribution (`\eqref{eq:bump1d}`). -/
noncomputable def bumpOnTail1DInit (α k np nb u vt x v : ℝ) : ℝ :=
  (1 + α * Real.cos (k * x)) *
    (np * Real.exp (-v ^ 2 / 2) + nb * Real.exp (-(v - u) ^ 2 / (2 * vt)))
theorem bumpOnTail1DInit_def : bumpOnTail1DInit = fun α k np nb u vt x v ↦
    (1 + α * Real.cos (k * x)) *
      (np * Real.exp (-v ^ 2 / 2) + nb * Real.exp (-(v - u) ^ 2 / (2 * vt))) := by rfl
@[simp, grind =] theorem bumpOnTail1DInit_apply (α k np nb u vt x v : ℝ) :
    bumpOnTail1DInit α k np nb u vt x v =
      (1 + α * Real.cos (k * x)) *
        (np * Real.exp (-v ^ 2 / 2) + nb * Real.exp (-(v - u) ^ 2 / (2 * vt))) := by rfl

/-- Exact initial charge density `\rho_0(x)` for the 1D1V bump-on-tail problem. -/
theorem vlasovMass1D_bumpOnTail1DInit (α k np nb u : ℝ) {vt : ℝ} (hvt : 0 < vt) (x : ℝ) :
    vlasovMass1D (fun _ y v ↦ bumpOnTail1DInit α k np nb u vt y v) 0 x =
      (1 + α * Real.cos (k * x)) *
        (np * Real.sqrt (2 * Real.pi) + nb * Real.sqrt (2 * Real.pi * vt)) := by
  rw [vlasovMass1D_apply]
  simp_rw [bumpOnTail1DInit_apply]
  rw [integral_const_mul]
  have h1 : Integrable fun v : ℝ ↦ np * Real.exp (-v ^ 2 / 2) := by
    simpa [div_eq_mul_inv, mul_comm] using
      (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).const_mul np
  have h2 : Integrable fun v : ℝ ↦ nb * Real.exp (-(v - u) ^ 2 / (2 * vt)) := by
    have hb : Integrable fun z : ℝ ↦ Real.exp (-(1 / (2 * vt)) * z ^ 2) :=
      integrable_exp_neg_mul_sq (by positivity)
    exact ((hb.comp_sub_right u).const_mul nb).congr (ae_of_all _ fun v ↦ by
      dsimp only [Function.comp_def]
      exact congrArg (nb * Real.exp ·) (by ring))
  rw [integral_add h1 h2, integral_const_mul, integral_const_mul]
  have hi1 : ∫ v : ℝ, Real.exp (-v ^ 2 / 2) = Real.sqrt (2 * Real.pi) := by
    simp_rw [show ∀ v : ℝ, -v ^ 2 / 2 = -(1 / 2 : ℝ) * v ^ 2 from fun _ ↦ by ring]
    rw [integral_gaussian (1 / 2 : ℝ), show Real.pi / (1 / 2 : ℝ) = 2 * Real.pi by ring]
  have hi2 : ∫ v : ℝ, Real.exp (-(v - u) ^ 2 / (2 * vt)) = Real.sqrt (2 * Real.pi * vt) := by
    simp_rw [show ∀ v : ℝ, -(v - u) ^ 2 / (2 * vt) = -(1 / (2 * vt)) * (v - u) ^ 2 from
      fun _ ↦ by ring]
    rw [integral_sub_right_eq_self (fun z : ℝ ↦ Real.exp (-(1 / (2 * vt)) * z ^ 2)) u,
      integral_gaussian (1 / (2 * vt)), div_eq_mul_inv, one_div, inv_inv,
      show Real.pi * (2 * vt) = 2 * Real.pi * vt by ring]
  rw [hi1, hi2]

/-- 2D2V weak Landau damping initial distribution (`\eqref{eq:weak}`). -/
noncomputable def landau2D2VInit (α k x₁ x₂ v₁ v₂ : ℝ) : ℝ :=
  (2 * Real.pi)⁻¹ * (1 + α * (Real.cos (k * x₁) + Real.cos (k * x₂))) *
    Real.exp (-(v₁ ^ 2 + v₂ ^ 2) / 2)
theorem landau2D2VInit_def : landau2D2VInit = fun α k x₁ x₂ v₁ v₂ ↦
    (2 * Real.pi)⁻¹ * (1 + α * (Real.cos (k * x₁) + Real.cos (k * x₂))) *
      Real.exp (-(v₁ ^ 2 + v₂ ^ 2) / 2) := by rfl
@[simp, grind =] theorem landau2D2VInit_apply (α k x₁ x₂ v₁ v₂ : ℝ) :
    landau2D2VInit α k x₁ x₂ v₁ v₂ =
      (2 * Real.pi)⁻¹ * (1 + α * (Real.cos (k * x₁) + Real.cos (k * x₂))) *
        Real.exp (-(v₁ ^ 2 + v₂ ^ 2) / 2) := by rfl

/-- Three-way Hierarchical Tucker rank-1 factorization of `landau2D2VInit` into `(x_1, x_2)`,
`v_1`, and `v_2` modes, together with its exact 2D charge density `\rho_0(x_1, x_2)`. -/
theorem landau2D2VInit_ht_factorization_and_density (α k x₁ x₂ v₁ v₂ : ℝ) :
    landau2D2VInit α k x₁ x₂ v₁ v₂ =
      (1 + α * (Real.cos (k * x₁) + Real.cos (k * x₂))) *
        ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-v₁ ^ 2 / 2)) *
        ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-v₂ ^ 2 / 2)) ∧
    (∫ w₁ : ℝ, ∫ w₂ : ℝ, landau2D2VInit α k x₁ x₂ w₁ w₂) =
      1 + α * (Real.cos (k * x₁) + Real.cos (k * x₂)) := by
  have hpi : Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi) = 2 * Real.pi :=
    Real.mul_self_sqrt (by positivity)
  have hfac : ∀ w₁ w₂ : ℝ, landau2D2VInit α k x₁ x₂ w₁ w₂ =
      (1 + α * (Real.cos (k * x₁) + Real.cos (k * x₂))) *
        ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-w₁ ^ 2 / 2)) *
        ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-w₂ ^ 2 / 2)) := by
    intro w₁ w₂
    rw [landau2D2VInit_apply,
      show -(w₁ ^ 2 + w₂ ^ 2) / 2 = (-w₁ ^ 2 / 2) + (-w₂ ^ 2 / 2) by ring,
      Real.exp_add]
    calc (2 * Real.pi)⁻¹ * (1 + α * (Real.cos (k * x₁) + Real.cos (k * x₂))) *
          (Real.exp (-w₁ ^ 2 / 2) * Real.exp (-w₂ ^ 2 / 2))
        = (Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi))⁻¹ *
            (1 + α * (Real.cos (k * x₁) + Real.cos (k * x₂))) *
            (Real.exp (-w₁ ^ 2 / 2) * Real.exp (-w₂ ^ 2 / 2)) := by rw [hpi]
      _ = _ := by rw [mul_inv]; ring
  refine ⟨hfac v₁ v₂, ?_⟩
  have h1d : ∫ z : ℝ, (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-z ^ 2 / 2) = 1 := by
    simp_rw [show ∀ z : ℝ, -z ^ 2 / 2 = -(1 / 2 : ℝ) * z ^ 2 from fun _ ↦ by ring]
    rw [integral_const_mul, integral_gaussian (1 / 2 : ℝ),
      show Real.pi / (1 / 2 : ℝ) = 2 * Real.pi by ring,
      inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr (by positivity))]
  have hinner (w₁ : ℝ) : ∫ w₂ : ℝ, landau2D2VInit α k x₁ x₂ w₁ w₂ =
      (1 + α * (Real.cos (k * x₁) + Real.cos (k * x₂))) *
        ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-w₁ ^ 2 / 2)) := by
    simp_rw [hfac w₁]
    rw [integral_const_mul, h1d, mul_one]
  simp_rw [hinner]
  rw [integral_const_mul, h1d, mul_one]

/-- 2D2V two-stream instability initial distribution (`\eqref{eq:two2d}`). -/
noncomputable def twoStream2D2VInit (α k v₀ x₁ x₂ v₁ v₂ : ℝ) : ℝ :=
  (4 * (2 * Real.pi))⁻¹ * (1 + α * (Real.cos (k * x₁) + Real.cos (k * x₂))) *
    (Real.exp (-(v₁ - v₀) ^ 2 / 2) + Real.exp (-(v₁ + v₀) ^ 2 / 2)) *
    (Real.exp (-(v₂ - v₀) ^ 2 / 2) + Real.exp (-(v₂ + v₀) ^ 2 / 2))
theorem twoStream2D2VInit_def : twoStream2D2VInit = fun α k v₀ x₁ x₂ v₁ v₂ ↦
    (4 * (2 * Real.pi))⁻¹ * (1 + α * (Real.cos (k * x₁) + Real.cos (k * x₂))) *
      (Real.exp (-(v₁ - v₀) ^ 2 / 2) + Real.exp (-(v₁ + v₀) ^ 2 / 2)) *
      (Real.exp (-(v₂ - v₀) ^ 2 / 2) + Real.exp (-(v₂ + v₀) ^ 2 / 2)) := by rfl
@[simp, grind =] theorem twoStream2D2VInit_apply (α k v₀ x₁ x₂ v₁ v₂ : ℝ) :
    twoStream2D2VInit α k v₀ x₁ x₂ v₁ v₂ =
      (4 * (2 * Real.pi))⁻¹ * (1 + α * (Real.cos (k * x₁) + Real.cos (k * x₂))) *
        (Real.exp (-(v₁ - v₀) ^ 2 / 2) + Real.exp (-(v₁ + v₀) ^ 2 / 2)) *
        (Real.exp (-(v₂ - v₀) ^ 2 / 2) + Real.exp (-(v₂ + v₀) ^ 2 / 2)) := by rfl

/-- Three-way Hierarchical Tucker rank-1 factorization of `twoStream2D2VInit` and exact 2D charge
density `\rho_0(x_1, x_2) = 1 + \alpha(\cos(kx_1) + \cos(kx_2))`. -/
theorem twoStream2D2VInit_ht_factorization_and_density (α k v₀ x₁ x₂ v₁ v₂ : ℝ) :
    twoStream2D2VInit α k v₀ x₁ x₂ v₁ v₂ =
      (1 + α * (Real.cos (k * x₁) + Real.cos (k * x₂))) *
        ((2 * Real.sqrt (2 * Real.pi))⁻¹ *
          (Real.exp (-(v₁ - v₀) ^ 2 / 2) + Real.exp (-(v₁ + v₀) ^ 2 / 2))) *
        ((2 * Real.sqrt (2 * Real.pi))⁻¹ *
          (Real.exp (-(v₂ - v₀) ^ 2 / 2) + Real.exp (-(v₂ + v₀) ^ 2 / 2))) ∧
    (∫ w₁ : ℝ, ∫ w₂ : ℝ, twoStream2D2VInit α k v₀ x₁ x₂ w₁ w₂) =
      1 + α * (Real.cos (k * x₁) + Real.cos (k * x₂)) := by
  have hpi : Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi) = 2 * Real.pi :=
    Real.mul_self_sqrt (by positivity)
  have hfac : ∀ w₁ w₂ : ℝ, twoStream2D2VInit α k v₀ x₁ x₂ w₁ w₂ =
      (1 + α * (Real.cos (k * x₁) + Real.cos (k * x₂))) *
        ((2 * Real.sqrt (2 * Real.pi))⁻¹ *
          (Real.exp (-(w₁ - v₀) ^ 2 / 2) + Real.exp (-(w₁ + v₀) ^ 2 / 2))) *
        ((2 * Real.sqrt (2 * Real.pi))⁻¹ *
          (Real.exp (-(w₂ - v₀) ^ 2 / 2) + Real.exp (-(w₂ + v₀) ^ 2 / 2))) := by
    intro w₁ w₂
    have h4pi : 4 * (2 * Real.pi) =
        (2 * Real.sqrt (2 * Real.pi)) * (2 * Real.sqrt (2 * Real.pi)) := by
      calc 4 * (2 * Real.pi) = 4 * (Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi)) := by
            rw [hpi]
        _ = (2 * Real.sqrt (2 * Real.pi)) * (2 * Real.sqrt (2 * Real.pi)) := by ring
    rw [twoStream2D2VInit_apply, h4pi, mul_inv]
    ring
  refine ⟨hfac v₁ v₂, ?_⟩
  have h1d : ∫ z : ℝ, (2 * Real.sqrt (2 * Real.pi))⁻¹ *
      (Real.exp (-(z - v₀) ^ 2 / 2) + Real.exp (-(z + v₀) ^ 2 / 2)) = 1 := by
    rw [integral_const_mul]
    have hb : Integrable fun u : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * u ^ 2) :=
      integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)
    have hsub : ∫ z : ℝ, Real.exp (-(z - v₀) ^ 2 / 2) = Real.sqrt (2 * Real.pi) := by
      simp_rw [show ∀ z : ℝ, -(z - v₀) ^ 2 / 2 = -(1 / 2 : ℝ) * (z - v₀) ^ 2 from fun _ ↦ by ring]
      rw [integral_sub_right_eq_self (fun u : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * u ^ 2)) v₀,
        integral_gaussian (1 / 2 : ℝ), show Real.pi / (1 / 2 : ℝ) = 2 * Real.pi by ring]
    have hadd : ∫ z : ℝ, Real.exp (-(z + v₀) ^ 2 / 2) = Real.sqrt (2 * Real.pi) := by
      simp_rw [show ∀ z : ℝ, -(z + v₀) ^ 2 / 2 = -(1 / 2 : ℝ) * (z - (-v₀)) ^ 2 from
        fun _ ↦ by ring]
      rw [integral_sub_right_eq_self (fun u : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * u ^ 2)) (-v₀),
        integral_gaussian (1 / 2 : ℝ), show Real.pi / (1 / 2 : ℝ) = 2 * Real.pi by ring]
    have hi1 : Integrable fun z : ℝ ↦ Real.exp (-(z - v₀) ^ 2 / 2) :=
      (hb.comp_sub_right v₀).congr (ae_of_all _ fun z ↦ by
        dsimp only [Function.comp_def]; exact congrArg Real.exp (by ring))
    have hi2 : Integrable fun z : ℝ ↦ Real.exp (-(z + v₀) ^ 2 / 2) :=
      (hb.comp_sub_right (-v₀)).congr (ae_of_all _ fun z ↦ by
        dsimp only [Function.comp_def]; exact congrArg Real.exp (by ring))
    rw [integral_add hi1 hi2, hsub, hadd]
    have hne : Real.sqrt (2 * Real.pi) ≠ 0 := Real.sqrt_ne_zero'.mpr (by positivity)
    field_simp [hne]; ring
  have hinner (w₁ : ℝ) : ∫ w₂ : ℝ, twoStream2D2VInit α k v₀ x₁ x₂ w₁ w₂ =
      (1 + α * (Real.cos (k * x₁) + Real.cos (k * x₂))) *
        ((2 * Real.sqrt (2 * Real.pi))⁻¹ *
          (Real.exp (-(w₁ - v₀) ^ 2 / 2) + Real.exp (-(w₁ + v₀) ^ 2 / 2))) := by
    simp_rw [hfac w₁]
    rw [integral_const_mul, h1d, mul_one]
  simp_rw [hinner]
  rw [integral_const_mul, h1d, mul_one]

/-- Rank-1 factorization of 1D1V Landau damping initial data. -/
theorem landau1DInit_rank_one (α k x v : ℝ) :
    landau1DInit α k x v =
      (1 + α * Real.cos (k * x)) * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-v ^ 2 / 2)) := by
  rw [landau1DInit_apply]; ring

/-- Vanishing initial current density `J_0(x) = 0` for 1D1V Landau damping. -/
theorem vlasovCurrent1D_landau1DInit (α k x : ℝ) :
    vlasovCurrent1D (fun _ y v ↦ landau1DInit α k y v) 0 x = 0 := by
  rw [vlasovCurrent1D_apply]
  simp_rw [landau1DInit_apply,
    show ∀ v : ℝ, v * ((Real.sqrt (2 * Real.pi))⁻¹ * (1 + α * Real.cos (k * x)) *
      Real.exp (-v ^ 2 / 2)) =
      ((Real.sqrt (2 * Real.pi))⁻¹ * (1 + α * Real.cos (k * x))) *
        (v * Real.exp (-(1 / 2 : ℝ) * v ^ 2)) from fun _ ↦ by ring,
    integral_const_mul]
  have hodd : ∫ v : ℝ, v * Real.exp (-(1 / 2 : ℝ) * v ^ 2) = 0 := by
    have hder : ∀ u : ℝ, HasDerivAt (fun z : ℝ ↦ -Real.exp (-(1 / 2 : ℝ) * z ^ 2))
        (u * Real.exp (-(1 / 2 : ℝ) * u ^ 2)) u := fun u ↦ by
      convert (((hasDerivAt_pow 2 u).const_mul (-(1 / 2 : ℝ))).exp.neg) using 1
      dsimp; ring
    have hint : Integrable fun u : ℝ ↦ u * Real.exp (-(1 / 2 : ℝ) * u ^ 2) := by
      simpa [mul_comm] using integrable_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)
    have htop : Tendsto (fun u : ℝ ↦ -Real.exp (-(1 / 2 : ℝ) * u ^ 2)) atTop (𝓝 0) :=
      (tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num : -(1 / 2 : ℝ) < 0)
        |>.comp (tendsto_pow_atTop two_ne_zero))).neg.trans (by simp)
    have hbot : Tendsto (fun u : ℝ ↦ -Real.exp (-(1 / 2 : ℝ) * u ^ 2)) atBot (𝓝 0) := by
      have hcomp := htop.comp tendsto_neg_atBot_atTop
      simpa [Function.comp_def, neg_sq] using hcomp
    exact integral_hasDerivAt_eq_zero hder hint htop hbot
  rw [hodd, mul_zero]

/-- Exact initial kinetic energy density `\kappa_0(x) = \frac{1}{2}(1 + \alpha \cos(kx))` for
1D1V Landau damping. -/
theorem vlasovKineticEnergy1D_landau1DInit (α k x : ℝ) :
    vlasovKineticEnergy1D (fun _ y v ↦ landau1DInit α k y v) 0 x =
      (1 / 2 : ℝ) * (1 + α * Real.cos (k * x)) := by
  rw [vlasovKineticEnergy1D_apply]
  simp_rw [landau1DInit_apply,
    show ∀ v : ℝ, v ^ 2 * ((Real.sqrt (2 * Real.pi))⁻¹ * (1 + α * Real.cos (k * x)) *
      Real.exp (-v ^ 2 / 2)) =
      ((Real.sqrt (2 * Real.pi))⁻¹ * (1 + α * Real.cos (k * x))) *
        (v ^ 2 * Real.exp (-(1 / 2 : ℝ) * v ^ 2)) from fun _ ↦ by ring,
    integral_const_mul]
  have h2 : ∫ v : ℝ, v ^ 2 * Real.exp (-(1 / 2 : ℝ) * v ^ 2) = Real.sqrt (2 * Real.pi) := by
    have hder : ∀ u : ℝ, HasDerivAt (fun z : ℝ ↦ -Real.exp (-(1 / 2 : ℝ) * z ^ 2))
        (u * Real.exp (-(1 / 2 : ℝ) * u ^ 2)) u := fun u ↦ by
      convert (((hasDerivAt_pow 2 u).const_mul (-(1 / 2 : ℝ))).exp.neg) using 1
      dsimp; ring
    have hg_int : Integrable fun u : ℝ ↦ -Real.exp (-(1 / 2 : ℝ) * u ^ 2) :=
      (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).neg
    have hvg'_int : Integrable fun u : ℝ ↦ u * (u * Real.exp (-(1 / 2 : ℝ) * u ^ 2)) := by
      simpa [sq, mul_assoc, mul_comm] using
        integrable_rpow_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)
          (by norm_num : (-1 : ℝ) < 2)
    have htop1 : Tendsto (fun u : ℝ ↦ ((1 / 2 : ℝ) * u) ^ 1 * Real.exp (-((1 / 2 : ℝ) * u)))
        atTop (𝓝 0) :=
      (tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
        (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2))
    have hpos : Tendsto (fun u : ℝ ↦ u * Real.exp (-(1 / 2 : ℝ) * u ^ 2)) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (by simpa only [mul_zero, pow_one] using htop1.const_mul 4)
        (eventually_ge_atTop (1 : ℝ) |>.mono fun u hu ↦
          mul_nonneg (by linarith) (Real.exp_pos _).le)
        (eventually_ge_atTop (1 : ℝ) |>.mono fun u hu ↦ ?_)
      have hle : (1 / 2 : ℝ) * u ≤ (1 / 2 : ℝ) * u ^ 2 := by nlinarith
      calc u * Real.exp (-(1 / 2 : ℝ) * u ^ 2) ≤ u * Real.exp (-((1 / 2 : ℝ) * u)) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by linarith)
        _ ≤ 4 * ((1 / 2 : ℝ) * u * Real.exp (-((1 / 2 : ℝ) * u))) := by
            have := Real.exp_pos (-((1 / 2 : ℝ) * u)); nlinarith
    have htop : Tendsto (fun u : ℝ ↦ u * (-Real.exp (-(1 / 2 : ℝ) * u ^ 2))) atTop (𝓝 0) := by
      simpa [mul_neg] using hpos.neg
    have hbot : Tendsto (fun u : ℝ ↦ u * (-Real.exp (-(1 / 2 : ℝ) * u ^ 2))) atBot (𝓝 0) := by
      have hcomp := hpos.comp tendsto_neg_atBot_atTop
      simpa [Function.comp_def, neg_sq] using hcomp
    have hibp := integral_mul_hasDerivAt_eq_neg hder hg_int hvg'_int htop hbot
    simp_rw [← mul_assoc, ← sq] at hibp
    rw [hibp, integral_neg, neg_neg, integral_gaussian (1 / 2 : ℝ),
      show Real.pi / (1 / 2 : ℝ) = 2 * Real.pi by ring]
  rw [h2]
  have hne : Real.sqrt (2 * Real.pi) ≠ 0 := Real.sqrt_ne_zero'.mpr (by positivity)
  field_simp [hne]

/-- Spatial period `L_x = 2\pi / k` and rank-1 separability of the 1D1V bump-on-tail initial
distribution. -/
theorem bumpOnTail1DInit_period_and_rank_one (α : ℝ) {k : ℝ} (hk : k ≠ 0)
    (np nb u vt x v : ℝ) :
    bumpOnTail1DInit α k np nb u vt (x + 2 * Real.pi / k) v = bumpOnTail1DInit α k np nb u vt x v ∧
    bumpOnTail1DInit α k np nb u vt x v =
      (1 + α * Real.cos (k * x)) *
        (np * Real.exp (-v ^ 2 / 2) + nb * Real.exp (-(v - u) ^ 2 / (2 * vt))) := by
  refine ⟨?_, bumpOnTail1DInit_apply α k np nb u vt x v⟩
  simp only [bumpOnTail1DInit_apply,
    show k * (x + 2 * Real.pi / k) = k * x + 2 * Real.pi by field_simp [hk],
    Real.cos_add_two_pi]

private theorem integral_cos_period {k : ℝ} (hk : k ≠ 0) :
    ∫ y in (0 : ℝ)..(2 * Real.pi / k), Real.cos (k * y) = 0 := by
  have hd : ∀ y ∈ uIcc (0 : ℝ) (2 * Real.pi / k),
      HasDerivAt (fun z : ℝ ↦ Real.sin (k * z) / k) (Real.cos (k * y)) y := fun y _ ↦ by
    have h1 : HasDerivAt (fun z : ℝ ↦ Real.sin (k * z)) (Real.cos (k * y) * k) y := by
      simpa using ((hasDerivAt_id' y).const_mul k).sin
    convert h1.div_const k using 1
    field_simp [hk]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _),
    mul_div_cancel₀ _ hk]
  simp

/-- Spatial period `L_x = 2\pi / k` in both coordinates and 2D charge neutrality
`\int_0^{L_x}\int_0^{L_x} (\rho_0(x_1, x_2) - 1)\,dx_2\,dx_1 = 0` for 2D2V weak Landau damping. -/
theorem landau2D2VInit_period_and_neutrality (α : ℝ) {k : ℝ} (hk : k ≠ 0) (x₁ x₂ v₁ v₂ : ℝ) :
    landau2D2VInit α k (x₁ + 2 * Real.pi / k) x₂ v₁ v₂ = landau2D2VInit α k x₁ x₂ v₁ v₂ ∧
    landau2D2VInit α k x₁ (x₂ + 2 * Real.pi / k) v₁ v₂ = landau2D2VInit α k x₁ x₂ v₁ v₂ ∧
    ∫ y₁ in (0 : ℝ)..(2 * Real.pi / k), ∫ y₂ in (0 : ℝ)..(2 * Real.pi / k),
      ((∫ w₁ : ℝ, ∫ w₂ : ℝ, landau2D2VInit α k y₁ y₂ w₁ w₂) - 1) = 0 := by
  have hL : k * (2 * Real.pi / k) = 2 * Real.pi := by field_simp [hk]
  refine ⟨?_, ?_, ?_⟩
  · simp only [landau2D2VInit_apply,
      show k * (x₁ + 2 * Real.pi / k) = k * x₁ + 2 * Real.pi by linarith, Real.cos_add_two_pi]
  · simp only [landau2D2VInit_apply,
      show k * (x₂ + 2 * Real.pi / k) = k * x₂ + 2 * Real.pi by linarith, Real.cos_add_two_pi]
  · simp_rw [fun y₁ y₂ ↦ (landau2D2VInit_ht_factorization_and_density α k y₁ y₂ v₁ v₂).2,
      add_sub_cancel_left, mul_add]
    have hinner (y₁ : ℝ) : ∫ y₂ in (0 : ℝ)..(2 * Real.pi / k),
        (α * Real.cos (k * y₁) + α * Real.cos (k * y₂)) =
        (2 * Real.pi / k * α) * Real.cos (k * y₁) := by
      have hc2 : IntervalIntegrable (fun y₂ : ℝ ↦ α * Real.cos (k * y₂)) volume 0
          (2 * Real.pi / k) :=
        ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).const_mul α
          ).intervalIntegrable _ _
      rw [intervalIntegral.integral_add intervalIntegrable_const hc2,
        intervalIntegral.integral_const, smul_eq_mul, sub_zero,
        intervalIntegral.integral_const_mul, integral_cos_period hk, mul_zero, add_zero]
      ring
    simp_rw [hinner, intervalIntegral.integral_const_mul, integral_cos_period hk, mul_zero]

/-- Spatial period `L_x = 2\pi / k` in both coordinates and 2D charge neutrality
`\int_0^{L_x}\int_0^{L_x} (\rho_0(x_1, x_2) - 1)\,dx_2\,dx_1 = 0` for the 2D2V two-stream
instability. -/
theorem twoStream2D2VInit_period_and_neutrality (α : ℝ) {k : ℝ} (hk : k ≠ 0)
    (v₀ x₁ x₂ v₁ v₂ : ℝ) :
    twoStream2D2VInit α k v₀ (x₁ + 2 * Real.pi / k) x₂ v₁ v₂ =
      twoStream2D2VInit α k v₀ x₁ x₂ v₁ v₂ ∧
    twoStream2D2VInit α k v₀ x₁ (x₂ + 2 * Real.pi / k) v₁ v₂ =
      twoStream2D2VInit α k v₀ x₁ x₂ v₁ v₂ ∧
    ∫ y₁ in (0 : ℝ)..(2 * Real.pi / k), ∫ y₂ in (0 : ℝ)..(2 * Real.pi / k),
      ((∫ w₁ : ℝ, ∫ w₂ : ℝ, twoStream2D2VInit α k v₀ y₁ y₂ w₁ w₂) - 1) = 0 := by
  have hL : k * (2 * Real.pi / k) = 2 * Real.pi := by field_simp [hk]
  refine ⟨?_, ?_, ?_⟩
  · simp only [twoStream2D2VInit_apply,
      show k * (x₁ + 2 * Real.pi / k) = k * x₁ + 2 * Real.pi by linarith, Real.cos_add_two_pi]
  · simp only [twoStream2D2VInit_apply,
      show k * (x₂ + 2 * Real.pi / k) = k * x₂ + 2 * Real.pi by linarith, Real.cos_add_two_pi]
  · simp_rw [fun y₁ y₂ ↦
        (twoStream2D2VInit_ht_factorization_and_density α k v₀ y₁ y₂ v₁ v₂).2,
      add_sub_cancel_left, mul_add]
    have hinner (y₁ : ℝ) : ∫ y₂ in (0 : ℝ)..(2 * Real.pi / k),
        (α * Real.cos (k * y₁) + α * Real.cos (k * y₂)) =
        (2 * Real.pi / k * α) * Real.cos (k * y₁) := by
      have hc2 : IntervalIntegrable (fun y₂ : ℝ ↦ α * Real.cos (k * y₂)) volume 0
          (2 * Real.pi / k) :=
        ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).const_mul α
          ).intervalIntegrable _ _
      rw [intervalIntegral.integral_add intervalIntegrable_const hc2,
        intervalIntegral.integral_const, smul_eq_mul, sub_zero,
        intervalIntegral.integral_const_mul, integral_cos_period hk, mul_zero, add_zero]
      ring
    simp_rw [hinner, intervalIntegral.integral_const_mul, integral_cos_period hk, mul_zero]

end LandauBumpAnd2D2VInitialData
end Papers.arxiv_2210_07208
