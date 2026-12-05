module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuheng Liu, Xiyue Huang, Pavlos
   Protopapas, "Evaluating Error Bound for Physics-Informed Neural Networks on Linear Dynamical
   Systems", arXiv:2207.01114 (v1), https://arxiv.org/abs/2207.01114. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Integrating Factor Machinery and First-Order Solution Formulas

Shared integrating factor identities, exact and perturbed-initial-condition analytical solution
formulas, residual-integral bounds for constant and nonconstant first-order linear ODEs, and
asymptotic big-`O` shift helpers for `arXiv:2207.01114v1`.

## Main declarations

- `exactFirstOrderSol`: closed-form analytical solution for constant-coefficient first-order
  linear ODEs `u' + (λ + i ω) u = f` with initial value `u₀*` at `t₀`.
- `perturbedFirstOrderSol`: closed-form solution under perturbed initial condition `u(t₀)`.
- `integratingFactor_sub_eq`: exact integral representation of `u(t) - u*(t)` with an
  integrating factor `exp (P t + i Q t)`.
- `norm_sub_le_integratingFactor_nonconst`: general residual-integral error bound for
  `u' + (p(t) + i q(t)) u = f(t)`.
- `norm_sub_le_integratingFactor_const`: constant-coefficient residual-integral error bound
  with an arbitrary upper bound function `B` on the residual.
- `norm_sub_exact_le_perturbed_add`: triangle-inequality bound separating residual error from a
  perturbed initial condition.
- `isBigO_atTop_mul_pow_of_le`, `isBigO_atTop_const_of_le`: asymptotic `O(ε t^m)` and `O(ε)`
  helpers.

## Source correspondence

- `section:1st-order` (`eq:1st-order-2`, `eq:1st-order-triangle-inequality`,
  `eq:1st-order-generic`) in `main.tex`.
- `section:nonconstant` (`eq:nonconstant-unclear`) in `main.tex`.

## Implementation notes

Downstream source statement notes are documented in `Papers/arxiv-2207.01114/README.md`
(`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2207_01114

open Complex MeasureTheory Filter Asymptotics
open scoped Topology intervalIntegral

section SolutionDefinitions

/-- Closed-form analytical solution to the constant-coefficient first-order linear ODE
`u' + (lam + i * omega) u = f` with initial condition `u(t₀) = u₀`. -/
noncomputable def exactFirstOrderSol (lam omega t₀ : ℝ) (u₀ : ℂ) (f : ℝ → ℂ) (t : ℝ) : ℂ :=
  Complex.exp ((lam + Complex.I * omega : ℂ) * ((t₀ - t : ℝ) : ℂ)) * u₀ +
    Complex.exp (-(lam + Complex.I * omega : ℂ) * (t : ℂ)) *
      ∫ τ in t₀..t, Complex.exp ((lam + Complex.I * omega : ℂ) * (τ : ℂ)) * f τ

theorem exactFirstOrderSol_def (lam omega t₀ : ℝ) (u₀ : ℂ) (f : ℝ → ℂ) (t : ℝ) :
    exactFirstOrderSol lam omega t₀ u₀ f t =
      Complex.exp ((lam + Complex.I * omega : ℂ) * ((t₀ - t : ℝ) : ℂ)) * u₀ +
        Complex.exp (-(lam + Complex.I * omega : ℂ) * (t : ℂ)) *
          ∫ τ in t₀..t, Complex.exp ((lam + Complex.I * omega : ℂ) * (τ : ℂ)) * f τ := by
  rfl

@[simp]
theorem exactFirstOrderSol_at_t₀ (lam omega t₀ : ℝ) (u₀ : ℂ) (f : ℝ → ℂ) :
    exactFirstOrderSol lam omega t₀ u₀ f t₀ = u₀ := by
  simp [exactFirstOrderSol_def]

/-- Solution to `u' + (lam + i * omega) u = f` starting from the perturbed initial condition
`u(t₀)` of an approximate solution `u`. -/
noncomputable def perturbedFirstOrderSol (lam omega t₀ : ℝ) (u : ℝ → ℂ) (f : ℝ → ℂ) (t : ℝ) :
    ℂ :=
  exactFirstOrderSol lam omega t₀ (u t₀) f t

theorem perturbedFirstOrderSol_def (lam omega t₀ : ℝ) (u f : ℝ → ℂ) (t : ℝ) :
    perturbedFirstOrderSol lam omega t₀ u f t = exactFirstOrderSol lam omega t₀ (u t₀) f t := by
  rfl

@[simp]
theorem perturbedFirstOrderSol_at_t₀ (lam omega t₀ : ℝ) (u f : ℝ → ℂ) :
    perturbedFirstOrderSol lam omega t₀ u f t₀ = u t₀ := by
  simp [perturbedFirstOrderSol_def]

/-- When `u t₀ = u₀`, `perturbedFirstOrderSol` coincides identically with
`exactFirstOrderSol`. -/
theorem perturbedFirstOrderSol_eq_exact (lam omega t₀ : ℝ) {u f : ℝ → ℂ} {u₀ : ℂ}
    (hic : u t₀ = u₀) (t : ℝ) :
    perturbedFirstOrderSol lam omega t₀ u f t = exactFirstOrderSol lam omega t₀ u₀ f t := by
  simp [perturbedFirstOrderSol_def, hic]

end SolutionDefinitions

section IntegratingFactorIdentities

private lemma hasDerivAt_ofReal_mul_complex (c : ℂ) (τ : ℝ) :
    HasDerivAt (fun x : ℝ ↦ c * (x : ℂ)) c τ := by
  have hid : HasDerivAt (fun x : ℝ ↦ (x : ℂ)) (1 : ℂ) τ := by
    simpa using (hasDerivAt_id τ).ofReal_comp
  simpa using hid.const_mul c

private lemma hasDerivAt_exp_linear (c : ℂ) (τ : ℝ) :
    HasDerivAt (fun x : ℝ ↦ Complex.exp (c * (x : ℂ)))
      (c * Complex.exp (c * (τ : ℂ))) τ := by
  have h := (Complex.hasDerivAt_exp (c * (τ : ℂ))).scomp τ (hasDerivAt_ofReal_mul_complex c τ)
  exact h.congr_deriv (smul_eq_mul _ _)

private lemma hasDerivAt_exp_antideriv_mul {P Q : ℝ → ℝ} {p q : ℝ → ℝ} {v v' : ℝ → ℂ} {τ : ℝ}
    (hP : HasDerivAt P (p τ) τ) (hQ : HasDerivAt Q (q τ) τ) (hv : HasDerivAt v (v' τ) τ) :
    HasDerivAt (fun x : ℝ ↦ Complex.exp ((P x : ℂ) + Complex.I * (Q x : ℂ)) * v x)
      (Complex.exp ((P τ : ℂ) + Complex.I * (Q τ : ℂ)) *
        (v' τ + ((p τ : ℂ) + Complex.I * (q τ : ℂ)) * v τ)) τ := by
  have hP_c : HasDerivAt (fun x : ℝ ↦ (P x : ℂ)) (p τ : ℂ) τ := hP.ofReal_comp
  have hQ_c : HasDerivAt (fun x : ℝ ↦ (Q x : ℂ)) (q τ : ℂ) τ := hQ.ofReal_comp
  have hPQ : HasDerivAt (fun x : ℝ ↦ (P x : ℂ) + Complex.I * (Q x : ℂ))
      ((p τ : ℂ) + Complex.I * (q τ : ℂ)) τ :=
    hP_c.add (hQ_c.const_mul Complex.I)
  have hexp : HasDerivAt (fun x : ℝ ↦ Complex.exp ((P x : ℂ) + Complex.I * (Q x : ℂ)))
      (((p τ : ℂ) + Complex.I * (q τ : ℂ)) *
        Complex.exp ((P τ : ℂ) + Complex.I * (Q τ : ℂ))) τ := by
    have h := (Complex.hasDerivAt_exp ((P τ : ℂ) + Complex.I * (Q τ : ℂ))).scomp τ hPQ
    exact h.congr_deriv (smul_eq_mul _ _)
  convert hexp.mul hv using 1
  ring

/-- Exact integrating factor formula for a nonconstant-coefficient first-order linear ODE on
`[t₀, t]`: if `P' = p`, `Q' = q`, and `u' = u'` on `(t₀, t)` with `P, Q, u` continuous on
`[t₀, t]`, then `exp (P t + i Q t) u(t) - exp (P t₀ + i Q t₀) u(t₀)` equals the integral of
`exp (P τ + i Q τ) (u' τ + (p τ + i q τ) u τ)`. -/
theorem integratingFactor_eq_integral_nonconst {t₀ t : ℝ} (ht : t₀ ≤ t)
    {P Q p q : ℝ → ℝ} {u u' : ℝ → ℂ}
    (hP_cont : ContinuousOn P (Set.Icc t₀ t))
    (hQ_cont : ContinuousOn Q (Set.Icc t₀ t))
    (hu_cont : ContinuousOn u (Set.Icc t₀ t))
    (hP : ∀ τ ∈ Set.Ioo t₀ t, HasDerivAt P (p τ) τ)
    (hQ : ∀ τ ∈ Set.Ioo t₀ t, HasDerivAt Q (q τ) τ)
    (hu : ∀ τ ∈ Set.Ioo t₀ t, HasDerivAt u (u' τ) τ)
    (hint : IntervalIntegrable
      (fun τ ↦ Complex.exp ((P τ : ℂ) + Complex.I * (Q τ : ℂ)) *
        (u' τ + ((p τ : ℂ) + Complex.I * (q τ : ℂ)) * u τ)) volume t₀ t) :
    Complex.exp ((P t : ℂ) + Complex.I * (Q t : ℂ)) * u t -
        Complex.exp ((P t₀ : ℂ) + Complex.I * (Q t₀ : ℂ)) * u t₀ =
      ∫ τ in t₀..t, Complex.exp ((P τ : ℂ) + Complex.I * (Q τ : ℂ)) *
        (u' τ + ((p τ : ℂ) + Complex.I * (q τ : ℂ)) * u τ) := by
  have hcont : ContinuousOn
      (fun x : ℝ ↦ Complex.exp ((P x : ℂ) + Complex.I * (Q x : ℂ)) * u x) (Set.Icc t₀ t) := by
    have hPc : ContinuousOn (fun x : ℝ ↦ (P x : ℂ)) (Set.Icc t₀ t) :=
      Complex.continuous_ofReal.comp_continuousOn hP_cont
    have hQc : ContinuousOn (fun x : ℝ ↦ (Q x : ℂ)) (Set.Icc t₀ t) :=
      Complex.continuous_ofReal.comp_continuousOn hQ_cont
    exact (Complex.continuous_exp.comp_continuousOn (hPc.add (continuousOn_const.mul hQc))).mul
      hu_cont
  symm
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht hcont
    (fun τ hτ ↦ hasDerivAt_exp_antideriv_mul (hP τ hτ) (hQ τ hτ) (hu τ hτ)) hint

/-- Integrating factor representation for the error `u(t) - u*(t)` when `u` and `u*` share
the same initial condition at `t₀` and `u*` solves `u*' + (p + i q) u* = f`. -/
theorem integratingFactor_sub_eq {t₀ t : ℝ} (ht : t₀ ≤ t)
    {P Q p q : ℝ → ℝ} {u u' uStar uStar' f : ℝ → ℂ}
    (hP_cont : ContinuousOn P (Set.Icc t₀ t))
    (hQ_cont : ContinuousOn Q (Set.Icc t₀ t))
    (hu_cont : ContinuousOn u (Set.Icc t₀ t))
    (huStar_cont : ContinuousOn uStar (Set.Icc t₀ t))
    (hP : ∀ τ ∈ Set.Ioo t₀ t, HasDerivAt P (p τ) τ)
    (hQ : ∀ τ ∈ Set.Ioo t₀ t, HasDerivAt Q (q τ) τ)
    (hu : ∀ τ ∈ Set.Ioo t₀ t, HasDerivAt u (u' τ) τ)
    (huStar : ∀ τ ∈ Set.Ioo t₀ t, HasDerivAt uStar (uStar' τ) τ)
    (hsol : ∀ τ ∈ Set.Ioo t₀ t,
      uStar' τ + ((p τ : ℂ) + Complex.I * (q τ : ℂ)) * uStar τ = f τ)
    (hic : u t₀ = uStar t₀)
    (hint : IntervalIntegrable
      (fun τ ↦ Complex.exp ((P τ : ℂ) + Complex.I * (Q τ : ℂ)) *
        (u' τ + ((p τ : ℂ) + Complex.I * (q τ : ℂ)) * u τ - f τ)) volume t₀ t) :
    u t - uStar t =
      Complex.exp (-((P t : ℂ) + Complex.I * (Q t : ℂ))) *
        ∫ τ in t₀..t, Complex.exp ((P τ : ℂ) + Complex.I * (Q τ : ℂ)) *
          (u' τ + ((p τ : ℂ) + Complex.I * (q τ : ℂ)) * u τ - f τ) := by
  have hdiff : ∀ τ ∈ Set.Ioo t₀ t, HasDerivAt (fun x ↦ u x - uStar x) (u' τ - uStar' τ) τ :=
    fun τ hτ ↦ (hu τ hτ).sub (huStar τ hτ)
  have heq_Ioo : ∀ τ ∈ Set.Ioo t₀ t,
      Complex.exp ((P τ : ℂ) + Complex.I * (Q τ : ℂ)) *
        ((u' τ - uStar' τ) + ((p τ : ℂ) + Complex.I * (q τ : ℂ)) * (u τ - uStar τ)) =
      Complex.exp ((P τ : ℂ) + Complex.I * (Q τ : ℂ)) *
        (u' τ + ((p τ : ℂ) + Complex.I * (q τ : ℂ)) * u τ - f τ) := by
    intro τ hτ
    have hst := hsol τ hτ
    rw [← hst]
    ring
  have heq_ae : ∀ᵐ τ ∂volume, τ ∈ Set.uIoc t₀ t →
      Complex.exp ((P τ : ℂ) + Complex.I * (Q τ : ℂ)) *
        (u' τ + ((p τ : ℂ) + Complex.I * (q τ : ℂ)) * u τ - f τ) =
      Complex.exp ((P τ : ℂ) + Complex.I * (Q τ : ℂ)) *
        ((u' τ - uStar' τ) + ((p τ : ℂ) + Complex.I * (q τ : ℂ)) * (u τ - uStar τ)) := by
    rw [Set.uIoc_of_le ht]
    have hne : ∀ᵐ τ ∂volume, τ ≠ t := by
      rw [ae_iff]
      simp
    filter_upwards [hne] with τ hτne hτ
    have hτ' : τ ∈ Set.Ioo t₀ t := ⟨hτ.1, lt_of_le_of_ne hτ.2 hτne⟩
    exact (heq_Ioo τ hτ').symm
  have hint' : IntervalIntegrable
      (fun τ ↦ Complex.exp ((P τ : ℂ) + Complex.I * (Q τ : ℂ)) *
        ((u' τ - uStar' τ) + ((p τ : ℂ) + Complex.I * (q τ : ℂ)) * (u τ - uStar τ)))
      volume t₀ t :=
    hint.congr_ae ((ae_restrict_iff' measurableSet_uIoc).mpr heq_ae)
  have hftc := integratingFactor_eq_integral_nonconst ht hP_cont hQ_cont (hu_cont.sub huStar_cont)
    hP hQ hdiff hint'
  have hic_sub : u t₀ - uStar t₀ = 0 := sub_eq_zero.mpr hic
  simp only [Pi.sub_apply, hic_sub, mul_zero, sub_zero] at hftc
  have hcongr_integral :
      ∫ τ in t₀..t, Complex.exp ((P τ : ℂ) + Complex.I * (Q τ : ℂ)) *
        ((u' τ - uStar' τ) + ((p τ : ℂ) + Complex.I * (q τ : ℂ)) * (u τ - uStar τ)) =
      ∫ τ in t₀..t, Complex.exp ((P τ : ℂ) + Complex.I * (Q τ : ℂ)) *
        (u' τ + ((p τ : ℂ) + Complex.I * (q τ : ℂ)) * u τ - f τ) :=
    intervalIntegral.integral_congr_ae (by
      filter_upwards [heq_ae] with τ hτ_imp hτ
      exact (hτ_imp hτ).symm)
  rw [hcongr_integral] at hftc
  calc
    u t - uStar t
        = Complex.exp (-((P t : ℂ) + Complex.I * (Q t : ℂ))) *
            (Complex.exp ((P t : ℂ) + Complex.I * (Q t : ℂ)) * (u t - uStar t)) := by
          rw [← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]
    _ = Complex.exp (-((P t : ℂ) + Complex.I * (Q t : ℂ))) *
          ∫ τ in t₀..t, Complex.exp ((P τ : ℂ) + Complex.I * (Q τ : ℂ)) *
            (u' τ + ((p τ : ℂ) + Complex.I * (q τ : ℂ)) * u τ - f τ) := by
          rw [hftc]

/-- Norm of `exp ((x : ℂ) + I * (y : ℂ))` equals `Real.exp x`. -/
theorem norm_exp_real_add_I_mul_real (x y : ℝ) :
    ‖Complex.exp ((x : ℂ) + Complex.I * (y : ℂ))‖ = Real.exp x := by
  rw [Complex.norm_exp]
  simp

/-- Norm of `exp (-((x : ℂ) + I * (y : ℂ)))` equals `Real.exp (-x)`. -/
theorem norm_exp_neg_real_add_I_mul_real (x y : ℝ) :
    ‖Complex.exp (-((x : ℂ) + Complex.I * (y : ℂ)))‖ = Real.exp (-x) := by
  rw [Complex.norm_exp]
  simp

/-- General residual-integral error bound for nonconstant-coefficient first-order linear ODEs
when `u` and `u*` share the initial value at `t₀`:
`‖u t - u* t‖ ≤ Real.exp (-P t) * ∫ τ in t₀..t, Real.exp (P τ) * B τ`
whenever `‖Ru τ‖ ≤ B τ` on `(t₀, t]`. -/
theorem norm_sub_le_integratingFactor_nonconst {t₀ t : ℝ} (ht : t₀ ≤ t)
    {P Q p q : ℝ → ℝ} {u u' uStar uStar' f : ℝ → ℂ} {B : ℝ → ℝ}
    (hP_cont : ContinuousOn P (Set.Icc t₀ t))
    (hQ_cont : ContinuousOn Q (Set.Icc t₀ t))
    (hu_cont : ContinuousOn u (Set.Icc t₀ t))
    (huStar_cont : ContinuousOn uStar (Set.Icc t₀ t))
    (hP : ∀ τ ∈ Set.Ioo t₀ t, HasDerivAt P (p τ) τ)
    (hQ : ∀ τ ∈ Set.Ioo t₀ t, HasDerivAt Q (q τ) τ)
    (hu : ∀ τ ∈ Set.Ioo t₀ t, HasDerivAt u (u' τ) τ)
    (huStar : ∀ τ ∈ Set.Ioo t₀ t, HasDerivAt uStar (uStar' τ) τ)
    (hsol : ∀ τ ∈ Set.Ioo t₀ t,
      uStar' τ + ((p τ : ℂ) + Complex.I * (q τ : ℂ)) * uStar τ = f τ)
    (hic : u t₀ = uStar t₀)
    (hres : ∀ τ ∈ Set.Ioc t₀ t,
      ‖u' τ + ((p τ : ℂ) + Complex.I * (q τ : ℂ)) * u τ - f τ‖ ≤ B τ)
    (hint : IntervalIntegrable
      (fun τ ↦ Complex.exp ((P τ : ℂ) + Complex.I * (Q τ : ℂ)) *
        (u' τ + ((p τ : ℂ) + Complex.I * (q τ : ℂ)) * u τ - f τ)) volume t₀ t)
    (hB_int : IntervalIntegrable (fun τ ↦ Real.exp (P τ) * B τ) volume t₀ t) :
    ‖u t - uStar t‖ ≤ Real.exp (-P t) * ∫ τ in t₀..t, Real.exp (P τ) * B τ := by
  have hrepr := integratingFactor_sub_eq ht hP_cont hQ_cont hu_cont huStar_cont
    hP hQ hu huStar hsol hic hint
  rw [hrepr, norm_mul, norm_exp_neg_real_add_I_mul_real]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  refine intervalIntegral.norm_integral_le_of_norm_le ht ?_ hB_int
  refine ae_of_all volume fun τ hτ ↦ ?_
  rw [norm_mul, norm_exp_real_add_I_mul_real]
  exact mul_le_mul_of_nonneg_left (hres τ hτ) (Real.exp_pos _).le

/-- Constant-coefficient integrating factor bound for `u' + (lam + i * omega) u = f` with an
arbitrary residual upper bound `B : ℝ → ℝ`. -/
theorem norm_sub_le_integratingFactor_const {t₀ t lam omega : ℝ} (ht : t₀ ≤ t)
    {u u' uStar uStar' f : ℝ → ℂ} {B : ℝ → ℝ}
    (hu_cont : ContinuousOn u (Set.Icc t₀ t))
    (huStar_cont : ContinuousOn uStar (Set.Icc t₀ t))
    (hu : ∀ τ ∈ Set.Ioo t₀ t, HasDerivAt u (u' τ) τ)
    (huStar : ∀ τ ∈ Set.Ioo t₀ t, HasDerivAt uStar (uStar' τ) τ)
    (hsol : ∀ τ ∈ Set.Ioo t₀ t,
      uStar' τ + ((lam : ℂ) + Complex.I * (omega : ℂ)) * uStar τ = f τ)
    (hic : u t₀ = uStar t₀)
    (hres : ∀ τ ∈ Set.Ioc t₀ t,
      ‖u' τ + ((lam : ℂ) + Complex.I * (omega : ℂ)) * u τ - f τ‖ ≤ B τ)
    (hint : IntervalIntegrable
      (fun τ ↦ Complex.exp (((lam * τ : ℝ) : ℂ) + Complex.I * ((omega * τ : ℝ) : ℂ)) *
        (u' τ + ((lam : ℂ) + Complex.I * (omega : ℂ)) * u τ - f τ)) volume t₀ t)
    (hB_int : IntervalIntegrable (fun τ ↦ Real.exp (lam * τ) * B τ) volume t₀ t) :
    ‖u t - uStar t‖ ≤ Real.exp (-lam * t) * ∫ τ in t₀..t, Real.exp (lam * τ) * B τ := by
  have hP_cont : ContinuousOn (fun x : ℝ ↦ lam * x) (Set.Icc t₀ t) :=
    (continuous_const.mul continuous_id).continuousOn
  have hQ_cont : ContinuousOn (fun x : ℝ ↦ omega * x) (Set.Icc t₀ t) :=
    (continuous_const.mul continuous_id).continuousOn
  have hP : ∀ τ ∈ Set.Ioo t₀ t, HasDerivAt (fun x : ℝ ↦ lam * x) lam τ := fun τ _ ↦ by
    simpa using (hasDerivAt_id τ).const_mul lam
  have hQ : ∀ τ ∈ Set.Ioo t₀ t, HasDerivAt (fun x : ℝ ↦ omega * x) omega τ := fun τ _ ↦ by
    simpa using (hasDerivAt_id τ).const_mul omega
  simpa [neg_mul] using norm_sub_le_integratingFactor_nonconst ht hP_cont hQ_cont hu_cont
    huStar_cont hP hQ hu huStar hsol hic hres hint hB_int

/-- Continuity of `exactFirstOrderSol` on `[a, b]` when `f` is continuous on `[a, b]` and
`t₀ ∈ [a, b]`. -/
theorem continuousOn_exactFirstOrderSol {lam omega t₀ a b : ℝ} {u₀ : ℂ} {f : ℝ → ℂ}
    (ht₀ : t₀ ∈ Set.Icc a b) (hf : ContinuousOn f (Set.Icc a b)) :
    ContinuousOn (exactFirstOrderSol lam omega t₀ u₀ f) (Set.Icc a b) := by
  set c : ℂ := (lam : ℂ) + Complex.I * (omega : ℂ)
  have hcont_exp_int :
      ContinuousOn (fun s : ℝ ↦ Complex.exp (c * (s : ℂ)) * f s) (Set.Icc a b) :=
    (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).continuousOn.mul
      hf
  have hab : a ≤ b := ht₀.1.trans ht₀.2
  have hint_ab : IntervalIntegrable (fun s ↦ Complex.exp (c * (s : ℂ)) * f s) volume a b :=
    hcont_exp_int.intervalIntegrable_of_Icc hab
  have hprim : ContinuousOn (fun x ↦ ∫ s in t₀..x, Complex.exp (c * (s : ℂ)) * f s)
      (Set.Icc a b) := by
    rw [← Set.uIcc_of_le hab]
    exact intervalIntegral.continuousOn_primitive_interval' hint_ab
      (by rwa [Set.uIcc_of_le hab])
  have hhom : Continuous (fun x : ℝ ↦ Complex.exp (c * ((t₀ - x : ℝ) : ℂ)) * u₀) :=
    (Complex.continuous_exp.comp
      (continuous_const.mul
        (Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)))).mul_const u₀
  have hneg : Continuous (fun x : ℝ ↦ Complex.exp (-c * (x : ℂ))) :=
    Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
  have hcomb : ContinuousOn
      (fun x : ℝ ↦ Complex.exp (c * ((t₀ - x : ℝ) : ℂ)) * u₀ +
        Complex.exp (-c * (x : ℂ)) * ∫ s in t₀..x, Complex.exp (c * (s : ℂ)) * f s)
      (Set.Icc a b) :=
    hhom.continuousOn.add (hneg.continuousOn.mul hprim)
  refine hcomb.congr (fun x _ ↦ ?_)
  simp [exactFirstOrderSol_def, c]

/-- `exactFirstOrderSol` solves `u*' + (lam + i * omega) u* = f` on `Set.Ioo a b` whenever `f`
is continuous on `Set.Icc a b` and `t₀ ∈ Set.Icc a b`. -/
theorem hasDerivAt_exactFirstOrderSol {lam omega t₀ a b τ : ℝ} {u₀ : ℂ} {f : ℝ → ℂ}
    (ht₀ : t₀ ∈ Set.Icc a b) (hτ : τ ∈ Set.Ioo a b) (hf : ContinuousOn f (Set.Icc a b)) :
    HasDerivAt (exactFirstOrderSol lam omega t₀ u₀ f)
      (f τ - ((lam : ℂ) + Complex.I * (omega : ℂ)) *
        exactFirstOrderSol lam omega t₀ u₀ f τ) τ := by
  set c : ℂ := (lam : ℂ) + Complex.I * (omega : ℂ)
  have hcont_exp_int :
      ContinuousOn (fun s : ℝ ↦ Complex.exp (c * (s : ℂ)) * f s) (Set.Icc a b) :=
    (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).continuousOn.mul
      hf
  have hf_int : ∀ x ∈ Set.Icc a b,
      IntervalIntegrable (fun s ↦ Complex.exp (c * (s : ℂ)) * f s) volume t₀ x := fun x hx ↦
    (hcont_exp_int.mono (Set.uIcc_subset_Icc ht₀ hx)).intervalIntegrable
  have hf_meas : StronglyMeasurableAtFilter
      (fun s : ℝ ↦ Complex.exp (c * (s : ℂ)) * f s) (𝓝 τ) volume :=
    (hcont_exp_int.mono Set.Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo τ hτ
  have hf_cont_at : ContinuousAt (fun s : ℝ ↦ Complex.exp (c * (s : ℂ)) * f s) τ :=
    hcont_exp_int.continuousAt (Icc_mem_nhds hτ.1 hτ.2)
  have hJ : HasDerivAt (fun x : ℝ ↦ ∫ s in t₀..x, Complex.exp (c * (s : ℂ)) * f s)
      (Complex.exp (c * (τ : ℂ)) * f τ) τ :=
    intervalIntegral.integral_hasDerivAt_right (hf_int τ (Set.Ioo_subset_Icc_self hτ))
      hf_meas hf_cont_at
  have hneg : HasDerivAt (fun x : ℝ ↦ Complex.exp (-c * (x : ℂ)))
      (-c * Complex.exp (-c * (τ : ℂ))) τ :=
    hasDerivAt_exp_linear (-c) τ
  have hprod : HasDerivAt
      (fun x : ℝ ↦ Complex.exp (-c * (x : ℂ)) *
        ∫ s in t₀..x, Complex.exp (c * (s : ℂ)) * f s)
      ((-c * Complex.exp (-c * (τ : ℂ))) *
          (∫ s in t₀..τ, Complex.exp (c * (s : ℂ)) * f s) +
        Complex.exp (-c * (τ : ℂ)) * (Complex.exp (c * (τ : ℂ)) * f τ)) τ :=
    hneg.mul hJ
  have hhom : HasDerivAt (fun x : ℝ ↦ Complex.exp (c * ((t₀ - x : ℝ) : ℂ)) * u₀)
      (-c * (Complex.exp (c * ((t₀ - τ : ℝ) : ℂ)) * u₀)) τ := by
    have hr : HasDerivAt (fun x : ℝ ↦ ((t₀ - x : ℝ) : ℂ)) (-1 : ℂ) τ :=
      (hasDerivAt_const τ t₀ |>.sub (hasDerivAt_id τ)).ofReal_comp.congr_deriv (by simp)
    have harg : HasDerivAt (fun x : ℝ ↦ c * ((t₀ - x : ℝ) : ℂ)) (-c) τ := by
      simpa using hr.const_mul c
    have hexp : HasDerivAt (fun x : ℝ ↦ Complex.exp (c * ((t₀ - x : ℝ) : ℂ)))
        ((-c) * Complex.exp (c * ((t₀ - τ : ℝ) : ℂ))) τ := by
      have h := (Complex.hasDerivAt_exp (c * ((t₀ - τ : ℝ) : ℂ))).scomp τ harg
      exact h.congr_deriv (smul_eq_mul _ _)
    convert hexp.mul_const u₀ using 1
    ring
  have hsum := hhom.add hprod
  convert hsum using 1
  · ext x
    simp [exactFirstOrderSol_def, c]
  · have hcancel : Complex.exp (-c * (τ : ℂ)) * Complex.exp (c * (τ : ℂ)) = 1 := by
      rw [← Complex.exp_add]
      simp
    calc
      f τ - c * exactFirstOrderSol lam omega t₀ u₀ f τ
          = f τ - c * (Complex.exp (c * ((t₀ - τ : ℝ) : ℂ)) * u₀ +
              Complex.exp (-c * (τ : ℂ)) *
                ∫ s in t₀..τ, Complex.exp (c * (s : ℂ)) * f s) := by
            simp [exactFirstOrderSol_def, c]
      _ = -c * (Complex.exp (c * ((t₀ - τ : ℝ) : ℂ)) * u₀) +
            (-c * Complex.exp (-c * (τ : ℂ)) *
                (∫ s in t₀..τ, Complex.exp (c * (s : ℂ)) * f s) +
              Complex.exp (-c * (τ : ℂ)) * (Complex.exp (c * (τ : ℂ)) * f τ)) := by
            rw [← mul_assoc (Complex.exp (-c * (τ : ℂ))), hcancel, one_mul]
            ring

/-- Triangle inequality decomposition separating the residual error from a perturbed initial
condition `u(t₀)`. -/
theorem norm_sub_exact_le_perturbed_add {t₀ t lam omega ε : ℝ} (ht : t₀ ≤ t)
    {u u' f : ℝ → ℂ} {u₀ : ℂ}
    (hu_cont : ContinuousOn u (Set.Icc t₀ t))
    (hu : ∀ τ ∈ Set.Ioo t₀ t, HasDerivAt u (u' τ) τ)
    (hf : ContinuousOn f (Set.Icc t₀ t))
    (hres : ∀ τ ∈ Set.Ioc t₀ t,
      ‖u' τ + ((lam : ℂ) + Complex.I * (omega : ℂ)) * u τ - f τ‖ ≤ ε)
    (hint : IntervalIntegrable
      (fun τ ↦ Complex.exp (((lam * τ : ℝ) : ℂ) + Complex.I * ((omega * τ : ℝ) : ℂ)) *
        (u' τ + ((lam : ℂ) + Complex.I * (omega : ℂ)) * u τ - f τ)) volume t₀ t) :
    ‖u t - exactFirstOrderSol lam omega t₀ u₀ f t‖ ≤
      ε * Real.exp (-lam * t) * (∫ τ in t₀..t, Real.exp (lam * τ)) +
        ‖perturbedFirstOrderSol lam omega t₀ u f t -
          exactFirstOrderSol lam omega t₀ u₀ f t‖ := by
  set uTilde := perturbedFirstOrderSol lam omega t₀ u f
  set uStar := exactFirstOrderSol lam omega t₀ u₀ f
  have ht₀_mem : t₀ ∈ Set.Icc t₀ t := Set.left_mem_Icc.mpr ht
  have huTilde_cont : ContinuousOn uTilde (Set.Icc t₀ t) := by
    change ContinuousOn (fun x ↦ exactFirstOrderSol lam omega t₀ (u t₀) f x) (Set.Icc t₀ t)
    exact continuousOn_exactFirstOrderSol ht₀_mem hf
  have huTilde_diff : ∀ τ ∈ Set.Ioo t₀ t,
      HasDerivAt uTilde (f τ - ((lam : ℂ) + Complex.I * (omega : ℂ)) * uTilde τ) τ := by
    intro τ hτ
    change HasDerivAt (exactFirstOrderSol lam omega t₀ (u t₀) f)
      (f τ - ((lam : ℂ) + Complex.I * (omega : ℂ)) *
        exactFirstOrderSol lam omega t₀ (u t₀) f τ) τ
    exact hasDerivAt_exactFirstOrderSol ht₀_mem hτ hf
  have hsol : ∀ τ ∈ Set.Ioo t₀ t,
      (f τ - ((lam : ℂ) + Complex.I * (omega : ℂ)) * uTilde τ) +
        ((lam : ℂ) + Complex.I * (omega : ℂ)) * uTilde τ = f τ := fun τ _ ↦ by ring
  have hic : u t₀ = uTilde t₀ := by simp [uTilde]
  have hB_int : IntervalIntegrable (fun τ ↦ Real.exp (lam * τ) * ε) volume t₀ t :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      continuous_const).intervalIntegrable t₀ t
  have h1 : ‖u t - uTilde t‖ ≤ Real.exp (-lam * t) * ∫ τ in t₀..t, Real.exp (lam * τ) * ε :=
    norm_sub_le_integratingFactor_const ht hu_cont huTilde_cont hu huTilde_diff hsol hic hres hint
      hB_int
  have h1' : ‖u t - uTilde t‖ ≤ ε * Real.exp (-lam * t) * ∫ τ in t₀..t, Real.exp (lam * τ) := by
    rw [intervalIntegral.integral_mul_const] at h1
    linarith
  calc
    ‖u t - uStar t‖ = ‖(u t - uTilde t) + (uTilde t - uStar t)‖ := by ring_nf
    _ ≤ ‖u t - uTilde t‖ + ‖uTilde t - uStar t‖ := norm_add_le _ _
    _ ≤ ε * Real.exp (-lam * t) * (∫ τ in t₀..t, Real.exp (lam * τ)) +
          ‖uTilde t - uStar t‖ := add_le_add h1' le_rfl

end IntegratingFactorIdentities

section AsymptoticsHelpers

/-- `t - t₀ = O(t)` as `t → ∞`. -/
theorem isBigO_sub_atTop (t₀ : ℝ) :
    (fun t : ℝ ↦ t - t₀) =O[atTop] (fun t : ℝ ↦ t) := by
  refine IsBigO.of_bound (1 + |t₀|) ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
  have ht0 : 0 ≤ t := by linarith
  rw [Real.norm_eq_abs, Real.norm_of_nonneg ht0]
  calc
    |t - t₀| ≤ |t| + |t₀| := abs_sub t t₀
    _ = t + |t₀| := by rw [abs_of_nonneg ht0]
    _ ≤ t + |t₀| * t := by nlinarith [abs_nonneg t₀]
    _ = (1 + |t₀|) * t := by ring

/-- `(t - t₀)^m = O(t^m)` as `t → ∞`. -/
theorem isBigO_sub_pow_atTop (t₀ : ℝ) (m : ℕ) :
    (fun t : ℝ ↦ (t - t₀) ^ m) =O[atTop] (fun t : ℝ ↦ t ^ m) := by
  induction m with
  | zero => simp [isBigO_refl]
  | succ m ih => simpa [pow_succ] using ih.mul (isBigO_sub_atTop t₀)

/-- If `∀ t ≥ t₀, ‖g t‖ ≤ ε * K * (t - t₀) ^ m` with `0 ≤ ε`, then
`g =O[atTop] (fun t ↦ ε * t ^ m)`. -/
theorem isBigO_atTop_mul_pow_of_le {g : ℝ → ℝ} {t₀ ε K : ℝ} {m : ℕ}
    (hε : 0 ≤ ε) (hle : ∀ t, t₀ ≤ t → ‖g t‖ ≤ ε * K * (t - t₀) ^ m) :
    g =O[atTop] (fun t : ℝ ↦ ε * t ^ m) := by
  have h1 : g =O[atTop] (fun t : ℝ ↦ ε * (t - t₀) ^ m) := by
    refine IsBigO.of_bound |K| ?_
    filter_upwards [eventually_ge_atTop t₀] with t ht₀
    have h0 : 0 ≤ t - t₀ := sub_nonneg.mpr ht₀
    have hnorm : ‖ε * (t - t₀) ^ m‖ = ε * (t - t₀) ^ m :=
      Real.norm_of_nonneg (mul_nonneg hε (pow_nonneg h0 _))
    rw [hnorm]
    calc
      ‖g t‖ ≤ ε * K * (t - t₀) ^ m := hle t ht₀
      _ ≤ ε * |K| * (t - t₀) ^ m := by
        gcongr
        exact le_abs_self K
      _ = |K| * (ε * (t - t₀) ^ m) := by ring
  have h2 : (fun t : ℝ ↦ ε * (t - t₀) ^ m) =O[atTop] (fun t : ℝ ↦ ε * t ^ m) :=
    (isBigO_refl (fun _ ↦ ε) atTop).mul (isBigO_sub_pow_atTop t₀ m)
  exact h1.trans h2

/-- If `∀ t ≥ t₀, ‖g t‖ ≤ ε * K` with `0 ≤ ε`, then `g =O[atTop] (fun _ ↦ ε)`. -/
theorem isBigO_atTop_const_of_le {g : ℝ → ℝ} {t₀ ε K : ℝ}
    (hε : 0 ≤ ε) (hle : ∀ t, t₀ ≤ t → ‖g t‖ ≤ ε * K) :
    g =O[atTop] (fun _ : ℝ ↦ ε) := by
  simpa using isBigO_atTop_mul_pow_of_le (m := 0) hε (by simpa using hle)

end AsymptoticsHelpers

end Papers.arxiv_2207_01114
