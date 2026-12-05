module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre Mendy, Babacar M. Ndiaye,
   Diaraf Seck, and Idrissa Ly, "The Wade Formula and the oil price fluctuation: An Optimal
   Control Theory approach", arXiv:2211.13714 (2022-11-24), https://arxiv.org/abs/2211.13714.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Optimization.Control.MaximumPrinciple.Basic
public import Papers.arxiv_2211_13714.Model

import PaperLib.Optimization.Control.MaximumPrinciple.Necessity
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.ODE.ScalarLinear

/-!
# Optimal Control Theory for the Wade Oil Price Model

Formalizes the Pontryagin optimal control analysis of Section 3 (`\label{modelres}`, lines 73–138)
and the price-sensitivity interpretation of Section 4 item 8 (lines 209–210) of Pierre Mendy,
Babacar M. Ndiaye, Diaraf Seck, and Idrissa Ly, *The Wade Formula and the oil price fluctuation:
An Optimal Control Theory approach* (`arXiv:2211.13714`, `2022-11-24`):

- The scalar state dynamics `wadeDynamics`, super-cost integrand `wadeCost`, Pontryagin control
  Hamiltonian `wadeHamiltonian` built from `Dynamics.pontryaginHamiltonian`, and the backward
  adjoint ODE `wadeAdjointRHS` with explicit exponential solution and uniqueness.
- State and control differentiation of the Hamiltonian (`hasDerivAt_wadeHamiltonian_state`,
  `hasDerivAt_wadeHamiltonian_control`), the general `m ≥ 2` fractional-power stationarity
  formula (`wadeHamiltonian_stationarity_rpow`), and the quadratic (`m = 2`) equivalence
  (`wadeHamiltonian_stationarity_sq_iff`).
- The optimal importing-country demand `wadeOptimalDemand` (and constant-rate specialization
  `wadeOptimalDemand_const`), construction of piecewise admissible control processes from
  continuous controls (`isPiecewiseAdmissibleProcess_of_continuousControl`), global Pontryagin
  sufficiency for fixed-endpoint `m = 2` (`wade_fixedEndpoint_global_min`), free-endpoint convex
  Bolza (`wade_freeEndpoint_bolza_global_min`), and fixed-endpoint even-power
  (`wade_fixedEndpoint_evenPow_global_min`) problems.
- First-order Pontryagin necessity for `C¹` Bolza terminal costs (`wade_bolza_necessity` and the
  free-endpoint `Φ = 0` specialization forcing `c₀ = 0`), fixed-endpoint necessity and uniqueness
  (`wade_fixedEndpoint_necessity`, `wade_fixedEndpoint_unique_minimizer`), and the constant-`α`,
  `P₀ = 29` specialization (`wade_optimal_condition_fixedEndpoint`).
- Price-gap and time monotonicity (`wadeOptimalDemand_antitone_abs_price`,
  `abs_wadeSuperProfit_optimalDemand_antitone_abs_price`, `wadeOptimalDemand_antitone_time`) and a
  concrete nontrivial optimal witness with `c₀ > 0` strictly outperforming constant demand
  (`exists_wade_nontrivial_optimal_witness`).

## Main declarations

- `Papers.arxiv_2211_13714.wadeDynamics`, `Papers.arxiv_2211_13714.wadeCost`,
  `Papers.arxiv_2211_13714.wadeHamiltonian`, `Papers.arxiv_2211_13714.wadeHamiltonian_eq`,
  `Papers.arxiv_2211_13714.wadeAdjointRHS`,
  `Papers.arxiv_2211_13714.hasDerivWithinAt_wadeAdjoint_exp`,
  `Papers.arxiv_2211_13714.wadeAdjoint_eq_of_hasDerivWithinAt`,
  `Papers.arxiv_2211_13714.wadeAdjoint_eq_of_hasDerivWithinAt_const`.
- `Papers.arxiv_2211_13714.hasDerivAt_wadeHamiltonian_state`,
  `Papers.arxiv_2211_13714.hasDerivAt_wadeHamiltonian_control`,
  `Papers.arxiv_2211_13714.wadeHamiltonian_stationarity_rpow`,
  `Papers.arxiv_2211_13714.wadeHamiltonian_stationarity_sq_iff`.
- `Papers.arxiv_2211_13714.wadeOptimalDemand`,
  `Papers.arxiv_2211_13714.wadeOptimalDemand_const`,
  `Papers.arxiv_2211_13714.isPiecewiseAdmissibleProcess_of_continuousControl`,
  `Papers.arxiv_2211_13714.wade_fixedEndpoint_global_min`,
  `Papers.arxiv_2211_13714.wade_freeEndpoint_bolza_global_min`,
  `Papers.arxiv_2211_13714.wade_fixedEndpoint_evenPow_global_min`,
  `Papers.arxiv_2211_13714.wade_bolza_necessity`,
  `Papers.arxiv_2211_13714.wade_freeEndpoint_zero_terminal_necessity`,
  `Papers.arxiv_2211_13714.wade_fixedEndpoint_necessity`,
  `Papers.arxiv_2211_13714.wade_fixedEndpoint_unique_minimizer`,
  `Papers.arxiv_2211_13714.wade_optimal_condition_fixedEndpoint`,
  `Papers.arxiv_2211_13714.wadeOptimalDemand_antitone_abs_price`,
  `Papers.arxiv_2211_13714.abs_wadeSuperProfit_optimalDemand_antitone_abs_price`,
  `Papers.arxiv_2211_13714.wadeOptimalDemand_antitone_time`,
  `Papers.arxiv_2211_13714.exists_wade_nontrivial_optimal_witness`.

## Source correspondence

- `The_Wade_Formula_and_the_oil_price_fluctuation.tex`:
  - Section 3 (`\label{modelres}`, lines 73–138): Hamiltonian, adjoint ODE,
    stationarity formula, and optimal demand `a*(t)`.
  - Section 4 item 8 (lines 209–210): decrease of `a*(t)` and `|S(t)|` as price moves away from
    `29`.

## Formalization Notes

See `README.md#formalization-notes` for Section 3 terminal-condition and exponent-parity
notes; here we formalize the well-posed fixed-endpoint (`R T = R_T`), convex Bolza, and even-power
problems alongside the free-endpoint `Φ = 0` specialization (`c₀ = 0`).
-/

@[expose] public section

open MeasureTheory Set

namespace Papers.arxiv_2211_13714

/-! ### 1. Wade Control Dynamics, Cost, Hamiltonian, and Costate ODE -/

section HamiltonianAndCostate

/-- State dynamics `-a - w t + α t * R` (equivalently `-(a + w t) + α t * R`) for the Wade
optimal control problem, matching `reservesRHS α (a + w) t R` when control `a` is applied at
time `t`. -/
def wadeDynamics (α w : ℝ → ℝ) (t R a : ℝ) : ℝ :=
  -a - w t + α t * R

/-- Function-level unfolding of `wadeDynamics`. -/
theorem wadeDynamics_def (α w : ℝ → ℝ) :
    wadeDynamics α w = fun t R a ↦ -a - w t + α t * R :=
  rfl

/-- Pointwise evaluation of `wadeDynamics`. -/
@[simp, grind =]
theorem wadeDynamics_apply (α w : ℝ → ℝ) (t R a : ℝ) :
    wadeDynamics α w t R a = -a - w t + α t * R :=
  rfl

/-- Compatibility of `wadeDynamics` with `reservesRHS` for total demand `a + w`. -/
theorem wadeDynamics_eq_reservesRHS (α a w : ℝ → ℝ) (t R : ℝ) :
    wadeDynamics α w t R (a t) = reservesRHS α (a + w) t R := by
  simp only [wadeDynamics_apply, reservesRHS_apply, Pi.add_apply]
  ring

/-- Running super-cost `((p t - P₀ t) * a) ^ m` of order `m : ℕ` for the Wade optimal control
problem with benchmark price `P₀`, market price `p`, and importing-country demand `a`. -/
def wadeCost (P₀ p : ℝ → ℝ) (m : ℕ) (t : ℝ) : ℝ → ℝ → ℝ :=
  fun _ a ↦ ((p t - P₀ t) * a) ^ m

/-- Function-level unfolding of `wadeCost`. -/
theorem wadeCost_def (P₀ p : ℝ → ℝ) (m : ℕ) :
    wadeCost P₀ p m = fun t _ a ↦ ((p t - P₀ t) * a) ^ m :=
  rfl

/-- Pointwise evaluation of `wadeCost`. -/
@[simp, grind =]
theorem wadeCost_apply (P₀ p : ℝ → ℝ) (m : ℕ) (t R a : ℝ) :
    wadeCost P₀ p m t R a = ((p t - P₀ t) * a) ^ m :=
  rfl

/-- Expresses `wadeCost` along a control profile `a` as the `m`-th power of `wadeSuperProfit`. -/
theorem wadeCost_eq_wadeSuperProfit_pow (P₀ p a : ℝ → ℝ) (m : ℕ) (t R : ℝ) :
    wadeCost P₀ p m t R (a t) = (wadeSuperProfit P₀ p a t) ^ m := by
  simp only [wadeCost_apply, wadeSuperProfit_apply]

/-- Normal Pontryagin control Hamiltonian for the Wade oil-reserves super-cost minimization
problem, defined via `Dynamics.pontryaginHamiltonian`. -/
noncomputable def wadeHamiltonian (P₀ p α w : ℝ → ℝ) (m : ℕ) (t R lam a : ℝ) : ℝ :=
  Dynamics.pontryaginHamiltonian (wadeDynamics α w) (wadeCost P₀ p m) t R lam a

/-- Function-level unfolding of `wadeHamiltonian` into `Dynamics.pontryaginHamiltonian`. -/
theorem wadeHamiltonian_def (P₀ p α w : ℝ → ℝ) (m : ℕ) :
    wadeHamiltonian P₀ p α w m =
      Dynamics.pontryaginHamiltonian (wadeDynamics α w) (wadeCost P₀ p m) :=
  rfl

/-- Algebraic evaluation of `wadeHamiltonian`. -/
@[simp, grind =]
theorem wadeHamiltonian_eq (P₀ p α w : ℝ → ℝ) (m : ℕ) (t R lam a : ℝ) :
    wadeHamiltonian P₀ p α w m t R lam a =
      ((p t - P₀ t) * a) ^ m + lam * (-a - w t + α t * R) := by
  rw [wadeHamiltonian_def]
  simp only [Dynamics.pontryaginHamiltonian_apply, wadeCost_apply, wadeDynamics_apply,
    RCLike.inner_apply, RCLike.conj_to_real]
  ring

/-- Right-hand side `-(α t * lam)` of the Wade costate (adjoint) ODE
`lam'(t) = -α(t) * lam(t)`. -/
def wadeAdjointRHS (α : ℝ → ℝ) (t lam : ℝ) : ℝ :=
  -(α t * lam)

/-- Function-level unfolding of `wadeAdjointRHS`. -/
theorem wadeAdjointRHS_def (α : ℝ → ℝ) :
    wadeAdjointRHS α = fun t lam ↦ -(α t * lam) :=
  rfl

/-- Pointwise evaluation of `wadeAdjointRHS`. -/
@[simp, grind =]
theorem wadeAdjointRHS_apply (α : ℝ → ℝ) (t lam : ℝ) :
    wadeAdjointRHS α t lam = -(α t * lam) :=
  rfl

private lemma hasDerivWithinAt_primitive_Icc {f : ℝ → ℝ} {a b : ℝ}
    (hf : ContinuousOn f (Icc a b)) {t : ℝ} (ht : t ∈ Icc a b) :
    HasDerivWithinAt (fun x ↦ ∫ s in a..x, f s) (f t) (Icc a b) t := by
  have : Fact (t ∈ Icc a b) := ⟨ht⟩
  exact intervalIntegral.integral_hasDerivWithinAt_right
    ((hf.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1)
    (hf.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t) (hf t ht)

/-- On `[t₀, T]`, for continuous `α`, the exponential curve
`t ↦ c₀ * Real.exp (-(∫ u in t₀..t, α u))` solves the Wade adjoint ODE `lam' = -α * lam`. -/
theorem hasDerivWithinAt_wadeAdjoint_exp {α : ℝ → ℝ} {t₀ T : ℝ}
    (hα : ContinuousOn α (Icc t₀ T)) (c₀ : ℝ) :
    ∀ t ∈ Icc t₀ T,
      HasDerivWithinAt (fun s ↦ c₀ * Real.exp (-(∫ u in t₀..s, α u)))
        (wadeAdjointRHS α t (c₀ * Real.exp (-(∫ u in t₀..t, α u)))) (Icc t₀ T) t := by
  intro t ht
  have hprim := hasDerivWithinAt_primitive_Icc hα ht
  refine ((hprim.neg.exp).const_mul c₀).congr_deriv ?_
  simp only [wadeAdjointRHS_apply, Pi.neg_apply]
  ring

/-- Global derivative of the constant-rate Wade adjoint curve `s ↦ c₀ * Real.exp (-α₀ * s)`. -/
theorem hasDerivAt_wadeAdjoint_exp_const (α₀ c₀ t : ℝ) :
    HasDerivAt (fun s ↦ c₀ * Real.exp (-α₀ * s))
      (wadeAdjointRHS (fun _ ↦ α₀) t (c₀ * Real.exp (-α₀ * t))) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ -α₀ * s) (-α₀) t := by
    convert (hasDerivAt_id t).const_mul (-α₀) using 1
    · ext s
      simp only [id_eq]
    · ring
  refine (hlin.exp.const_mul c₀).congr_deriv ?_
  simp only [wadeAdjointRHS_apply]
  ring

/-- Uniqueness for the Wade adjoint ODE on any order-connected set `I` where `α` is continuous:
every solution `lam` equals `lam t₀ * Real.exp (-(∫ u in t₀..t, α u))`. -/
theorem wadeAdjoint_eq_of_hasDerivWithinAt {α lam : ℝ → ℝ} {I : Set ℝ} (hIc : I.OrdConnected)
    (hα : ContinuousOn α I) {t₀ : ℝ} (ht₀ : t₀ ∈ I)
    (hlam : ∀ t ∈ I, HasDerivWithinAt lam (wadeAdjointRHS α t (lam t)) I t) :
    ∀ t ∈ I, lam t = lam t₀ * Real.exp (-(∫ u in t₀..t, α u)) := by
  have hsmul : ∀ u ∈ I, HasDerivWithinAt lam ((-α u) • lam u) I u := fun u hu ↦ by
    simpa only [wadeAdjointRHS_apply, smul_eq_mul, neg_mul] using hlam u hu
  intro t ht
  rw [TauCeti.eq_exp_integral_smul_of_hasDerivWithinAt_smul hIc hα.neg hsmul ht₀ ht]
  simp only [Pi.neg_apply, intervalIntegral.integral_neg, smul_eq_mul, mul_comm]

/-- Constant-rate specialization of `wadeAdjoint_eq_of_hasDerivWithinAt`. -/
theorem wadeAdjoint_eq_of_hasDerivWithinAt_const {α₀ : ℝ} {lam : ℝ → ℝ} {I : Set ℝ}
    (hIc : I.OrdConnected) {t₀ : ℝ} (ht₀ : t₀ ∈ I)
    (hlam : ∀ t ∈ I, HasDerivWithinAt lam (wadeAdjointRHS (fun _ ↦ α₀) t (lam t)) I t) :
    ∀ t ∈ I, lam t = lam t₀ * Real.exp (-α₀ * (t - t₀)) := by
  intro t ht
  have h := wadeAdjoint_eq_of_hasDerivWithinAt hIc continuousOn_const ht₀ hlam t ht
  simpa only [intervalIntegral.integral_const, smul_eq_mul, mul_comm _ α₀, neg_mul] using h

end HamiltonianAndCostate

/-! ### 2. Hamiltonian Stationarity and General-`m` Demand Formula -/

section Stationarity

/-- Exact derivative of the Wade Hamiltonian `x ↦ wadeHamiltonian P₀ p α w m t x lam a` with
respect to the oil reserves state `R` (`∂H/∂R = α(t) * λ(t)`). -/
theorem hasDerivAt_wadeHamiltonian_state (P₀ p α w : ℝ → ℝ) (m : ℕ)
    (t R lam a : ℝ) :
    HasDerivAt (fun x ↦ wadeHamiltonian P₀ p α w m t x lam a) (α t * lam) R := by
  have heq : (fun x ↦ wadeHamiltonian P₀ p α w m t x lam a) =
      fun x ↦ ((p t - P₀ t) * a) ^ m + lam * (-a - w t + α t * x) := by
    ext x
    exact wadeHamiltonian_eq P₀ p α w m t x lam a
  rw [heq]
  have hlin : HasDerivAt (fun x : ℝ ↦ -a - w t + α t * x) (α t) R := by
    convert ((hasDerivAt_id R).const_mul (α t)).const_add (-a - w t) using 1
    · ext x
      simp only [id_eq]
    · ring
  exact ((hasDerivAt_const R (((p t - P₀ t) * a) ^ m)).add (hlin.const_mul lam)).congr_deriv
    (by ring)

/-- Exact derivative of the Wade Hamiltonian `a ↦ wadeHamiltonian P₀ p α w m t R lam a` with
respect to the importing-country demand control `a`. -/
theorem hasDerivAt_wadeHamiltonian_control (P₀ p α w : ℝ → ℝ) (m : ℕ)
    (t R lam a : ℝ) :
    HasDerivAt (fun u ↦ wadeHamiltonian P₀ p α w m t R lam u)
      ((m : ℝ) * ((p t - P₀ t) * a) ^ (m - 1) * (p t - P₀ t) - lam) a := by
  have heq : (fun u ↦ wadeHamiltonian P₀ p α w m t R lam u) =
      fun u ↦ ((p t - P₀ t) * u) ^ m + lam * (-u - w t + α t * R) := by
    ext u
    exact wadeHamiltonian_eq P₀ p α w m t R lam u
  rw [heq]
  have hpow : HasDerivAt (fun u : ℝ ↦ ((p t - P₀ t) * u) ^ m)
      ((m : ℝ) * ((p t - P₀ t) * a) ^ (m - 1) * (p t - P₀ t)) a := by
    cases m with
    | zero =>
      simp only [pow_zero, Nat.cast_zero, zero_mul]
      exact hasDerivAt_const a (1 : ℝ)
    | succ k =>
      have hmul : HasDerivAt (fun u : ℝ ↦ (p t - P₀ t) * u) (p t - P₀ t) a := by
        convert (hasDerivAt_id a).const_mul (p t - P₀ t) using 1
        · ext u
          simp only [id_eq]
        · ring
      convert hmul.pow (k + 1) using 1
  have hlin : HasDerivAt (fun u : ℝ ↦ lam * (-u - w t + α t * R)) (-lam) a := by
    have hinner : HasDerivAt (fun u : ℝ ↦ -u - w t + α t * R) (-1) a := by
      convert (((hasDerivAt_id a).neg).sub_const (w t)).add_const (α t * R) using 1
      ext u
      simp only [Pi.neg_apply, id_eq]
    convert hinner.const_mul lam using 1
    ring
  exact hpow.add hlin

/-- General-`m` (`m ≥ 2`) stationarity formula: when `p t ≠ P₀ t`, `(p t - P₀ t) * a ≥ 0`, and
`∂H/∂a = 0`, the super-profit satisfies
`(p t - P₀ t) * a = (lam / (m * (p t - P₀ t))) ^ (1 / (m - 1))`. -/
theorem wadeHamiltonian_stationarity_rpow {P₀ p α w : ℝ → ℝ} {m : ℕ} (hm : 2 ≤ m)
    {t R lam a : ℝ} (hp : p t ≠ P₀ t) (hS : 0 ≤ (p t - P₀ t) * a)
    (hstat : deriv (fun u ↦ wadeHamiltonian P₀ p α w m t R lam u) a = 0) :
    (p t - P₀ t) * a = (lam / ((m : ℝ) * (p t - P₀ t))) ^ (1 / ((m : ℝ) - 1)) := by
  have hd := (hasDerivAt_wadeHamiltonian_control P₀ p α w m t R lam a).deriv
  rw [hd, sub_eq_zero] at hstat
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hp_sub_ne : p t - P₀ t ≠ 0 := sub_ne_zero.mpr hp
  have hm_sub_ne : (m : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (by omega : m ≠ 1))
  have hpow_eq : ((p t - P₀ t) * a) ^ (m - 1) = lam / ((m : ℝ) * (p t - P₀ t)) := by
    rw [eq_div_iff (mul_ne_zero hm_ne hp_sub_ne)]
    linarith
  rw [← hpow_eq, ← Real.rpow_natCast ((p t - P₀ t) * a) (m - 1), ← Real.rpow_mul hS]
  have hexp : ((m - 1 : ℕ) : ℝ) * (1 / ((m : ℝ) - 1)) = 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one, mul_one_div_cancel hm_sub_ne]
  rw [hexp, Real.rpow_one]

/-- Quadratic (`m = 2`) stationarity equivalence: when `p t ≠ P₀ t`, `∂H/∂a = 0` holds if and
only if `a = lam / (2 * (p t - P₀ t) ^ 2)`. -/
theorem wadeHamiltonian_stationarity_sq_iff (P₀ p α w : ℝ → ℝ) {t R lam a : ℝ}
    (hp : p t ≠ P₀ t) :
    deriv (fun u ↦ wadeHamiltonian P₀ p α w 2 t R lam u) a = 0 ↔
      a = lam / (2 * (p t - P₀ t) ^ 2) := by
  rw [(hasDerivAt_wadeHamiltonian_control P₀ p α w 2 t R lam a).deriv]
  have hden : 2 * (p t - P₀ t) ^ 2 ≠ 0 :=
    mul_ne_zero two_ne_zero (pow_ne_zero 2 (sub_ne_zero.mpr hp))
  simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, sub_eq_zero]
  rw [show 2 * ((p t - P₀ t) * a) * (p t - P₀ t) = a * (2 * (p t - P₀ t) ^ 2) by ring]
  exact (eq_div_iff hden).symm

end Stationarity

/-! ### 3. Optimal Demand, Sufficiency, Necessity, Uniqueness, Monotonicity, and Witness -/

section OptimalControl

/-- Candidate optimal importing-country demand
`c₀ * Real.exp (-(∫ u in 0..t, α u)) / (2 * (p t - P₀ t) ^ 2)` for the quadratic (`m = 2`) Wade
optimal control problem. -/
noncomputable def wadeOptimalDemand (P₀ p α : ℝ → ℝ) (c₀ t : ℝ) : ℝ :=
  c₀ * Real.exp (-(∫ u in (0 : ℝ)..t, α u)) / (2 * (p t - P₀ t) ^ 2)

/-- Function-level unfolding of `wadeOptimalDemand`. -/
theorem wadeOptimalDemand_def (P₀ p α : ℝ → ℝ) (c₀ : ℝ) :
    wadeOptimalDemand P₀ p α c₀ = fun t ↦
      c₀ * Real.exp (-(∫ u in (0 : ℝ)..t, α u)) / (2 * (p t - P₀ t) ^ 2) :=
  rfl

/-- Pointwise evaluation of `wadeOptimalDemand`. -/
@[simp, grind =]
theorem wadeOptimalDemand_apply (P₀ p α : ℝ → ℝ) (c₀ t : ℝ) :
    wadeOptimalDemand P₀ p α c₀ t =
      c₀ * Real.exp (-(∫ u in (0 : ℝ)..t, α u)) / (2 * (p t - P₀ t) ^ 2) :=
  rfl

/-- Constant-rate specialization of `wadeOptimalDemand`. -/
theorem wadeOptimalDemand_const (P₀ p : ℝ → ℝ) (α₀ c₀ t : ℝ) :
    wadeOptimalDemand P₀ p (fun _ ↦ α₀) c₀ t =
      c₀ * Real.exp (-α₀ * t) / (2 * (p t - P₀ t) ^ 2) := by
  simp only [wadeOptimalDemand_apply, intervalIntegral.integral_const, sub_zero, smul_eq_mul,
    mul_comm _ α₀, neg_mul]

/-- Continuity of `wadeOptimalDemand P₀ p α c₀` on `[0, T]` when `α`, `P₀`, `p` are continuous on
`[0, T]` and `p t ≠ P₀ t` on `[0, T]`. -/
theorem continuousOn_wadeOptimalDemand {P₀ p α : ℝ → ℝ} {T : ℝ}
    (hα : ContinuousOn α (Icc 0 T)) (hP₀ : ContinuousOn P₀ (Icc 0 T))
    (hp : ContinuousOn p (Icc 0 T)) (hp_ne : ∀ t ∈ Icc 0 T, p t ≠ P₀ t) (c₀ : ℝ) :
    ContinuousOn (wadeOptimalDemand P₀ p α c₀) (Icc 0 T) := by
  have hprim : ContinuousOn (fun t ↦ ∫ u in (0 : ℝ)..t, α u) (Icc 0 T) :=
    fun t ht ↦ (hasDerivWithinAt_primitive_Icc hα ht).continuousWithinAt
  have hnum : ContinuousOn (fun t ↦ c₀ * Real.exp (-(∫ u in (0 : ℝ)..t, α u))) (Icc 0 T) :=
    continuousOn_const.mul (Real.continuous_exp.comp_continuousOn hprim.neg)
  have hden : ContinuousOn (fun t ↦ 2 * (p t - P₀ t) ^ 2) (Icc 0 T) :=
    continuousOn_const.mul ((hp.sub hP₀).pow 2)
  refine hnum.div hden fun t ht ↦ ?_
  exact mul_ne_zero two_ne_zero (pow_ne_zero 2 (sub_ne_zero.mpr (hp_ne t ht)))

/-- Any continuous `Ω`-valued control `a` on `[0, T]` (`0 ≤ T`), paired with its integrating-factor
trajectory `reservesExplicitSol α (a + w) 0 Q`, forms a `Dynamics.IsPiecewiseAdmissibleProcess` on
`[0, T]`. -/
theorem isPiecewiseAdmissibleProcess_of_continuousControl {P₀ p α w a : ℝ → ℝ} {Ω : Set ℝ}
    {m : ℕ} {T Q : ℝ} (hT : 0 ≤ T) (hα : ContinuousOn α (Icc 0 T))
    (hP₀ : ContinuousOn P₀ (Icc 0 T)) (hp : ContinuousOn p (Icc 0 T))
    (hw : ContinuousOn w (Icc 0 T)) (ha : ContinuousOn a (Icc 0 T))
    (ha_mem : ∀ t ∈ Icc 0 T, a t ∈ Ω) :
    Dynamics.IsPiecewiseAdmissibleProcess (wadeDynamics α w) (wadeCost P₀ p m) Ω 0 T Q
      (reservesExplicitSol α (a + w) 0 Q) a := by
  let R := reservesExplicitSol α (a + w) 0 Q
  have hivp := isReservesIVPOn_reservesExplicitSol_Icc hα (ha.add hw) Q
  have hR_cont : ContinuousOn R (Icc 0 T) :=
    fun t ht ↦ (hivp.1 t ht).continuousWithinAt
  have hf_cont : ContinuousOn (fun t ↦ wadeDynamics α w t (R t) (a t)) (Icc 0 T) :=
    (ha.neg.sub hw).add (hα.mul hR_cont)
  have hL_cont : ContinuousOn (fun t ↦ wadeCost P₀ p m t (R t) (a t)) (Icc 0 T) :=
    ((hp.sub hP₀).mul ha).pow m
  refine Dynamics.isPiecewiseAdmissibleProcess_iff.mpr
    ⟨hivp.2, hR_cont, ha_mem, hf_cont.intervalIntegrable_of_Icc hT,
      hL_cont.intervalIntegrable_of_Icc hT, ∅, fun t ht ↦ ?_⟩
  have hderiv := (hivp.1 t (Ioo_subset_Icc_self ht.1)).hasDerivAt
    (Icc_mem_nhds ht.1.1 ht.1.2)
  rwa [← wadeDynamics_eq_reservesRHS] at hderiv

/-- Unfolding `bolzaCost` for `wadeCost` with zero terminal cost to the `m`-th power integral of
`wadeSuperProfit`. -/
theorem bolzaCost_wadeCost_zero_eq (P₀ p : ℝ → ℝ) (m : ℕ) (T : ℝ) (R a : ℝ → ℝ) :
    Dynamics.bolzaCost (wadeCost P₀ p m) (fun _ ↦ 0) 0 T R a =
      ∫ t in (0 : ℝ)..T, (wadeSuperProfit P₀ p a t) ^ m := by
  simp only [Dynamics.bolzaCost_apply, wadeCost_apply, wadeSuperProfit_apply, add_zero]

private lemma convexOn_deriv_tangent_le {f : ℝ → ℝ} (hconv : ConvexOn ℝ univ f)
    {x f' : ℝ} (hf : HasDerivAt f f' x) (y : ℝ) :
    f' * (y - x) ≤ f y - f x := by
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · have hsl := hconv.le_slope_of_hasDerivAt (mem_univ x) (mem_univ y) hxy hf
    rw [slope_def_field] at hsl
    exact (le_div_iff₀ (sub_pos.mpr hxy)).mp hsl
  · simp
  · have hsl := hconv.slope_le_of_hasDerivAt (mem_univ y) (mem_univ x) hyx hf
    rw [slope_def_field] at hsl
    have hmul := (div_le_iff₀ (sub_pos.mpr hyx)).mp hsl
    linarith

private lemma convexOn_even_pow (k : ℕ) :
    ConvexOn ℝ univ (fun u : ℝ ↦ u ^ (2 * (k + 1))) := by
  refine convexOn_of_hasDerivWithinAt2_nonneg convex_univ
    (f' := fun x ↦ (2 * (k + 1) : ℝ) * x ^ (2 * k + 1))
    (f'' := fun x ↦ (2 * (k + 1) : ℝ) * (2 * k + 1 : ℝ) * x ^ (2 * k))
    (continuous_pow (2 * (k + 1))).continuousOn
    (fun x _ ↦ ((hasDerivAt_pow (2 * (k + 1)) x).congr_deriv ?_).hasDerivWithinAt)
    (fun x _ ↦ ?_) (fun x _ ↦ ?_)
  · rw [show 2 * (k + 1) - 1 = 2 * k + 1 by omega]
    push_cast
    ring
  · have hd := (hasDerivAt_pow (2 * k + 1) x).const_mul ((2 * (k + 1) : ℝ))
    refine (hd.congr_deriv ?_).hasDerivWithinAt
    rw [show 2 * k + 1 - 1 = 2 * k by omega]
    push_cast
    ring
  · refine mul_nonneg (mul_nonneg (by positivity) (by positivity)) ?_
    rw [mul_comm 2 k, pow_mul]
    exact sq_nonneg (x ^ k)

private lemma even_pow_sub_ge_tangent (k : ℕ) (x y : ℝ) :
    (2 * (k + 1) : ℝ) * x ^ (2 * k + 1) * (y - x) ≤ y ^ (2 * (k + 1)) - x ^ (2 * (k + 1)) := by
  have hd : HasDerivAt (fun u : ℝ ↦ u ^ (2 * (k + 1)))
      ((2 * (k + 1) : ℝ) * x ^ (2 * k + 1)) x := by
    refine (hasDerivAt_pow (2 * (k + 1)) x).congr_deriv ?_
    rw [show 2 * (k + 1) - 1 = 2 * k + 1 by omega]
    push_cast
    ring
  exact convexOn_deriv_tangent_le (convexOn_even_pow k) hd y

/-- **Mangasarian–Pontryagin global sufficiency for fixed-endpoint even-power Wade problems.**
For any `m = 2 * (k + 1)` and any piecewise admissible process `(R_star, a_star)` steering from `Q`
to `R_T` that satisfies Pontryagin stationarity with costate
`lam(t) = c₀ * exp (-∫₀ᵗ α)`, `(R_star, a_star)` globally minimizes the `m`-th power super-cost
over all fixed-endpoint piecewise admissible processes. -/
theorem wade_fixedEndpoint_evenPow_global_min {P₀ p α w : ℝ → ℝ} {k : ℕ} {T Q R_T c₀ : ℝ}
    (hT : 0 ≤ T) (hα : ContinuousOn α (Icc 0 T))
    {R_star a_star : ℝ → ℝ}
    (hadm_star : Dynamics.IsPiecewiseAdmissibleProcess (wadeDynamics α w)
      (wadeCost P₀ p (2 * (k + 1))) univ 0 T Q R_star a_star)
    (hterm_star : R_star T = R_T)
    (hstat : ∀ t ∈ Ioo 0 T,
      deriv (fun u ↦ wadeHamiltonian P₀ p α w (2 * (k + 1)) t (R_star t)
        (c₀ * Real.exp (-(∫ s in (0 : ℝ)..t, α s))) u) (a_star t) = 0)
    {R a : ℝ → ℝ}
    (hadm : Dynamics.IsPiecewiseAdmissibleProcess (wadeDynamics α w)
      (wadeCost P₀ p (2 * (k + 1))) univ 0 T Q R a)
    (hterm : R T = R_T) :
    Dynamics.bolzaCost (wadeCost P₀ p (2 * (k + 1))) (fun _ ↦ 0) 0 T R_star a_star ≤
      Dynamics.bolzaCost (wadeCost P₀ p (2 * (k + 1))) (fun _ ↦ 0) 0 T R a := by
  let lam : ℝ → ℝ := fun t ↦ c₀ * Real.exp (-(∫ s in (0 : ℝ)..t, α s))
  let lam' : ℝ → ℝ := fun t ↦ wadeAdjointRHS α t (lam t)
  have hlam_deriv : ∀ t ∈ Icc 0 T, HasDerivWithinAt lam (lam' t) (Icc 0 T) t :=
    hasDerivWithinAt_wadeAdjoint_exp hα c₀
  have hlam_cont : ContinuousOn lam (Icc 0 T) :=
    fun t ht ↦ (hlam_deriv t ht).continuousWithinAt
  have hlam'_int : IntervalIntegrable lam' volume 0 T :=
    (hα.mul hlam_cont).neg.intervalIntegrable_of_Icc hT
  refine Dynamics.bolzaCost_le_of_pontryagin_fixed_endpoint hT hadm_star hterm_star
    (F_p := ∅) hlam_cont hlam'_int
    (fun t ht ↦ (hlam_deriv t (Ioo_subset_Icc_self ht.1)).hasDerivAt
      (Icc_mem_nhds ht.1.1 ht.1.2)) ?_ ?_ hadm hterm
  · intro t ht u _
    have hderiv := (hasDerivAt_wadeHamiltonian_control P₀ p α w (2 * (k + 1)) t (R_star t)
      (lam t) (a_star t)).deriv
    have hst := hstat t ht
    rw [hderiv, sub_eq_zero] at hst
    have hlam_eq : lam t =
        (2 * (k + 1) : ℝ) * ((p t - P₀ t) * a_star t) ^ (2 * k + 1) * (p t - P₀ t) := by
      rw [← hst, show 2 * (k + 1) - 1 = 2 * k + 1 by omega]
      push_cast
      ring
    have htan := even_pow_sub_ge_tangent k ((p t - P₀ t) * a_star t) ((p t - P₀ t) * u)
    simp only [Dynamics.pontryaginHamiltonian_apply, wadeCost_apply, wadeDynamics_apply,
      RCLike.inner_apply, RCLike.conj_to_real]
    have hdiff : ((p t - P₀ t) * u) ^ (2 * (k + 1)) + lam t * (-(u + w t) + α t * R_star t) -
        (((p t - P₀ t) * a_star t) ^ (2 * (k + 1)) +
          lam t * (-(a_star t + w t) + α t * R_star t)) =
        (((p t - P₀ t) * u) ^ (2 * (k + 1)) - ((p t - P₀ t) * a_star t) ^ (2 * (k + 1))) -
          (2 * (k + 1) : ℝ) * ((p t - P₀ t) * a_star t) ^ (2 * k + 1) *
            ((p t - P₀ t) * u - (p t - P₀ t) * a_star t) := by
      rw [hlam_eq]
      ring
    linarith [htan, hdiff]
  · intro t _ y u _
    simp only [Dynamics.pontryaginHamiltonian_apply, wadeCost_apply, wadeDynamics_apply,
      RCLike.inner_apply, RCLike.conj_to_real, lam', wadeAdjointRHS_apply]
    linarith

/-- **Mangasarian–Pontryagin global sufficiency for fixed-endpoint quadratic (`m = 2`) Wade
problems.** When `a_star = wadeOptimalDemand P₀ p α c₀` steers `reservesExplicitSol` from `Q` to
`R_T`, `(R_star, a_star)` globally minimizes `bolzaCost (wadeCost P₀ p 2) (fun _ ↦ 0) 0 T` over
all fixed-endpoint piecewise admissible processes. -/
theorem wade_fixedEndpoint_global_min {P₀ p α w : ℝ → ℝ} {T Q R_T c₀ : ℝ}
    (hT : 0 ≤ T) (hα : ContinuousOn α (Icc 0 T)) (hP₀ : ContinuousOn P₀ (Icc 0 T))
    (hp : ContinuousOn p (Icc 0 T)) (hw : ContinuousOn w (Icc 0 T))
    (hp_ne : ∀ t ∈ Icc 0 T, p t ≠ P₀ t)
    (hterm_star : reservesExplicitSol α (wadeOptimalDemand P₀ p α c₀ + w) 0 Q T = R_T)
    {R a : ℝ → ℝ}
    (hadm : Dynamics.IsPiecewiseAdmissibleProcess (wadeDynamics α w) (wadeCost P₀ p 2)
      univ 0 T Q R a)
    (hterm : R T = R_T) :
    Dynamics.bolzaCost (wadeCost P₀ p 2) (fun _ ↦ 0) 0 T
        (reservesExplicitSol α (wadeOptimalDemand P₀ p α c₀ + w) 0 Q)
        (wadeOptimalDemand P₀ p α c₀) ≤
      Dynamics.bolzaCost (wadeCost P₀ p 2) (fun _ ↦ 0) 0 T R a := by
  let a_star := wadeOptimalDemand P₀ p α c₀
  let R_star := reservesExplicitSol α (a_star + w) 0 Q
  have ha_cont : ContinuousOn a_star (Icc 0 T) :=
    continuousOn_wadeOptimalDemand hα hP₀ hp hp_ne c₀
  have hadm_star : Dynamics.IsPiecewiseAdmissibleProcess (wadeDynamics α w) (wadeCost P₀ p 2)
      univ 0 T Q R_star a_star :=
    isPiecewiseAdmissibleProcess_of_continuousControl hT hα hP₀ hp hw ha_cont fun _ _ ↦ trivial
  refine wade_fixedEndpoint_evenPow_global_min (k := 0) (c₀ := c₀) hT hα hadm_star hterm_star
    (fun t ht ↦ ?_) hadm hterm
  exact (wadeHamiltonian_stationarity_sq_iff P₀ p α w (hp_ne t (Ioo_subset_Icc_self ht))).mpr rfl

/-- **Mangasarian–Pontryagin global sufficiency for free-endpoint convex Bolza Wade problems.**
If `Φ` is convex on `ℝ` and differentiable at `R_star T`, and `c₀` satisfies the terminal
transversality relation `c₀ * Real.exp (-(∫ u in 0..T, α u)) = deriv Φ (R_star T)`, then
`(R_star, wadeOptimalDemand P₀ p α c₀)` globally minimizes `bolzaCost (wadeCost P₀ p 2) Φ 0 T`
over all piecewise admissible processes. -/
theorem wade_freeEndpoint_bolza_global_min {P₀ p α w Φ : ℝ → ℝ} {T Q c₀ : ℝ}
    (hT : 0 ≤ T) (hα : ContinuousOn α (Icc 0 T)) (hP₀ : ContinuousOn P₀ (Icc 0 T))
    (hp : ContinuousOn p (Icc 0 T)) (hw : ContinuousOn w (Icc 0 T))
    (hp_ne : ∀ t ∈ Icc 0 T, p t ≠ P₀ t) (hΦ_conv : ConvexOn ℝ univ Φ)
    (hΦ_diff : DifferentiableAt ℝ Φ
      (reservesExplicitSol α (wadeOptimalDemand P₀ p α c₀ + w) 0 Q T))
    (htrans : c₀ * Real.exp (-(∫ u in (0 : ℝ)..T, α u)) =
      deriv Φ (reservesExplicitSol α (wadeOptimalDemand P₀ p α c₀ + w) 0 Q T))
    {R a : ℝ → ℝ}
    (hadm : Dynamics.IsPiecewiseAdmissibleProcess (wadeDynamics α w) (wadeCost P₀ p 2)
      univ 0 T Q R a) :
    Dynamics.bolzaCost (wadeCost P₀ p 2) Φ 0 T
        (reservesExplicitSol α (wadeOptimalDemand P₀ p α c₀ + w) 0 Q)
        (wadeOptimalDemand P₀ p α c₀) ≤
      Dynamics.bolzaCost (wadeCost P₀ p 2) Φ 0 T R a := by
  let a_star := wadeOptimalDemand P₀ p α c₀
  let R_star := reservesExplicitSol α (a_star + w) 0 Q
  have ha_cont : ContinuousOn a_star (Icc 0 T) :=
    continuousOn_wadeOptimalDemand hα hP₀ hp hp_ne c₀
  have hadm_star : Dynamics.IsPiecewiseAdmissibleProcess (wadeDynamics α w) (wadeCost P₀ p 2)
      univ 0 T Q R_star a_star :=
    isPiecewiseAdmissibleProcess_of_continuousControl hT hα hP₀ hp hw ha_cont fun _ _ ↦ trivial
  let lam : ℝ → ℝ := fun t ↦ c₀ * Real.exp (-(∫ s in (0 : ℝ)..t, α s))
  let lam' : ℝ → ℝ := fun t ↦ wadeAdjointRHS α t (lam t)
  have hlam_deriv : ∀ t ∈ Icc 0 T, HasDerivWithinAt lam (lam' t) (Icc 0 T) t :=
    hasDerivWithinAt_wadeAdjoint_exp hα c₀
  have hlam_cont : ContinuousOn lam (Icc 0 T) :=
    fun t ht ↦ (hlam_deriv t ht).continuousWithinAt
  have hlam'_int : IntervalIntegrable lam' volume 0 T :=
    (hα.mul hlam_cont).neg.intervalIntegrable_of_Icc hT
  refine Dynamics.bolzaCost_le_of_pontryagin_free_endpoint hT hadm_star (F_p := ∅)
    hlam_cont hlam'_int
    (fun t ht ↦ (hlam_deriv t (Ioo_subset_Icc_self ht.1)).hasDerivAt
      (Icc_mem_nhds ht.1.1 ht.1.2)) ?_ ?_ ?_ hadm
  · intro t ht u _
    have hlam_eq : lam t = 2 * (p t - P₀ t) ^ 2 * a_star t := by
      have hp_sub_ne : p t - P₀ t ≠ 0 := sub_ne_zero.mpr (hp_ne t (Ioo_subset_Icc_self ht))
      dsimp only [a_star, wadeOptimalDemand, lam]
      field_simp [hp_sub_ne]
    simp only [Dynamics.pontryaginHamiltonian_apply, wadeCost_apply, wadeDynamics_apply,
      RCLike.inner_apply, RCLike.conj_to_real]
    have hsq : ((p t - P₀ t) * u) ^ 2 + lam t * (-(u + w t) + α t * R_star t) -
        (((p t - P₀ t) * a_star t) ^ 2 + lam t * (-(a_star t + w t) + α t * R_star t)) =
        (p t - P₀ t) ^ 2 * (u - a_star t) ^ 2 := by
      rw [hlam_eq]
      ring
    nlinarith [sq_nonneg ((p t - P₀ t) * (u - a_star t)), hsq]
  · intro t _ y u _
    simp only [Dynamics.pontryaginHamiltonian_apply, wadeCost_apply, wadeDynamics_apply,
      RCLike.inner_apply, RCLike.conj_to_real, lam', wadeAdjointRHS_apply]
    linarith
  · intro y
    simp only [RCLike.inner_apply, RCLike.conj_to_real, mul_comm (y - R_star T)]
    change lam T * (y - R_star T) ≤ Φ y - Φ (R_star T)
    have hlamT : lam T = deriv Φ (R_star T) := htrans
    rw [hlamT]
    exact convexOn_deriv_tangent_le hΦ_conv hΦ_diff.hasDerivAt y

/-- **First-order Pontryagin necessity for free-endpoint `C¹` Bolza Wade problems.**
Every continuous-control minimizer `(R_star, a_star)` of `bolzaCost (wadeCost P₀ p 2) Φ 0 T` on
`[0, T]` (`0 < T`) satisfies `a_star t = wadeOptimalDemand P₀ p α c₀ t` everywhere on `[0, T]`
with multiplier `c₀ = Real.exp (∫ u in 0..T, α u) * deriv Φ (R_star T)`. -/
theorem wade_bolza_necessity {P₀ p α w Φ : ℝ → ℝ} {T Q : ℝ} {R_star a_star : ℝ → ℝ}
    (hT : 0 < T) (hα : ContinuousOn α (Icc 0 T)) (hP₀ : ContinuousOn P₀ (Icc 0 T))
    (hp : ContinuousOn p (Icc 0 T))
    (hp_ne : ∀ t ∈ Icc 0 T, p t ≠ P₀ t) (hΦ : ContDiff ℝ 1 Φ)
    (ha_cont : ContinuousOn a_star (Icc 0 T))
    (hadm_star : Dynamics.IsPiecewiseAdmissibleProcess (wadeDynamics α w)
      (wadeCost P₀ p 2) univ 0 T Q R_star a_star)
    (hmin : ∀ (R a : ℝ → ℝ),
      Dynamics.IsPiecewiseAdmissibleProcess (wadeDynamics α w)
        (wadeCost P₀ p 2) univ 0 T Q R a →
      Dynamics.bolzaCost (wadeCost P₀ p 2) Φ 0 T R_star a_star ≤
        Dynamics.bolzaCost (wadeCost P₀ p 2) Φ 0 T R a) :
    ∀ t ∈ Icc 0 T, a_star t =
      wadeOptimalDemand P₀ p α (Real.exp (∫ u in (0 : ℝ)..T, α u) * deriv Φ (R_star T)) t := by
  obtain ⟨hR_0, hR_cont, -, hf_int, hL_int, F_star, hR_deriv⟩ :=
    Dynamics.isPiecewiseAdmissibleProcess_iff.mp hadm_star
  let α_ext : ℝ → ℝ := fun u ↦ α (projIcc 0 T hT.le u)
  have hα_ext_cont : Continuous α_ext :=
    hα.comp_continuous (continuous_subtype_val.comp continuous_projIcc) fun u ↦ Subtype.mem _
  have hα_ext_eq : ∀ t ∈ Icc 0 T, α_ext t = α t := fun t ht ↦ by
    simp only [α_ext, projIcc_of_mem hT.le ht]
  have hint_ext_eq : ∀ t ∈ Icc 0 T,
      ∫ u in (0 : ℝ)..t, α_ext u = ∫ u in (0 : ℝ)..t, α u := fun t ht ↦ by
    refine intervalIntegral.integral_congr fun u hu ↦ hα_ext_eq u ?_
    rw [uIcc_of_le ht.1] at hu
    exact ⟨hu.1, hu.2.trans ht.2⟩
  let c₀ : ℝ := Real.exp (∫ u in (0 : ℝ)..T, α u) * deriv Φ (R_star T)
  let lam : ℝ → ℝ := fun t ↦ c₀ * Real.exp (-(∫ u in (0 : ℝ)..t, α_ext u))
  have hlam_deriv_all : ∀ t : ℝ, HasDerivAt lam (-α_ext t * lam t) t := fun t ↦ by
    have hprim := intervalIntegral.integral_hasDerivAt_right
      (hα_ext_cont.intervalIntegrable 0 t)
      hα_ext_cont.aestronglyMeasurable.stronglyMeasurableAtFilter hα_ext_cont.continuousAt
    refine ((hprim.neg.exp).const_mul c₀).congr_deriv ?_
    dsimp only [lam]
    simp only [Pi.neg_apply]
    ring
  have hlam_cont : ContinuousOn lam (Icc 0 T) :=
    fun t _ ↦ (hlam_deriv_all t).continuousAt.continuousWithinAt
  let δa : ℝ → ℝ := fun t ↦ 2 * (p t - P₀ t) ^ 2 * a_star t - lam t
  have hδa_cont : ContinuousOn δa (Icc 0 T) :=
    ((continuousOn_const.mul ((hp.sub hP₀).pow 2)).mul ha_cont).sub hlam_cont
  let y : ℝ → ℝ := reservesExplicitSol α δa 0 0
  have hy_ivp := isReservesIVPOn_reservesExplicitSol_Icc hα hδa_cont 0
  have hy_cont : ContinuousOn y (Icc 0 T) := fun t ht ↦ (hy_ivp.1 t ht).continuousWithinAt
  have hy_deriv : ∀ t ∈ Ioo 0 T \ ((∅ : Finset ℝ) : Set ℝ),
      HasDerivAt y ((α_ext t • ContinuousLinearMap.id ℝ ℝ) (y t) +
        ((-1 : ℝ) • ContinuousLinearMap.id ℝ ℝ) (δa t)) t := by
    intro t ht
    have ht_Icc : t ∈ Icc 0 T := Ioo_subset_Icc_self ht.1
    have hd := (hy_ivp.1 t ht_Icc).hasDerivAt (Icc_mem_nhds ht.1.1 ht.1.2)
    refine hd.congr_deriv ?_
    simp only [reservesRHS_apply, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul,
      hα_ext_eq t ht_Icc]
    ring
  have hlamT : lam T = deriv Φ (R_star T) := by
    dsimp only [lam, c₀]
    rw [hint_ext_eq T (right_mem_Icc.mpr hT.le), mul_comm (Real.exp _), mul_assoc,
      ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  have hadj_op (c x : ℝ) :
      ContinuousLinearMap.adjoint (c • ContinuousLinearMap.id ℝ ℝ) x = c * x := by
    refine ext_inner_right ℝ fun z ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_left]
    simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, RCLike.inner_apply,
      RCLike.conj_to_real]
    ring
  have hadj_id := Dynamics.adjoint_variational_identity hT.le
    (A := fun t ↦ α_ext t • ContinuousLinearMap.id ℝ ℝ)
    (B := fun _ ↦ (-1 : ℝ) • ContinuousLinearMap.id ℝ ℝ)
    ((hα_ext_cont.continuousOn).smul continuousOn_const)
    (g_x := fun _ ↦ (0 : ℝ)) (g_f := deriv Φ (R_star T)) (p := lam) (y := y)
    (δu := δa) (F_y := ∅) continuousOn_const
    (fun t _ ↦ (hlam_deriv_all t).congr_deriv (by rw [hadj_op, sub_zero]; ring))
    hlamT hy_ivp.2 hy_cont
    (hδa_cont.neg.congr (fun t _ ↦ by
      simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, Pi.neg_apply]
      ring) |>.intervalIntegrable_of_Icc hT.le)
    hy_deriv
  simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, RCLike.inner_apply,
    RCLike.conj_to_real, mul_zero, intervalIntegral.integral_zero, zero_add, neg_mul,
    one_mul] at hadj_id
  have hint_J1 : IntervalIntegrable (fun t ↦ 2 * (p t - P₀ t) ^ 2 * a_star t * δa t)
      volume 0 T :=
    (((continuousOn_const.mul ((hp.sub hP₀).pow 2)).mul ha_cont).mul
      hδa_cont).intervalIntegrable_of_Icc hT.le
  have hint_J2 : IntervalIntegrable (fun t ↦ ((p t - P₀ t) * δa t) ^ 2) volume 0 T :=
    (((hp.sub hP₀).mul hδa_cont).pow 2).intervalIntegrable_of_Icc hT.le
  have hadm_eps : ∀ ε : ℝ,
      Dynamics.IsPiecewiseAdmissibleProcess (wadeDynamics α w) (wadeCost P₀ p 2)
        univ 0 T Q (fun t ↦ R_star t + ε * y t) (fun t ↦ a_star t + ε * δa t) := by
    intro ε
    have hf_eps : IntervalIntegrable
        (fun t ↦ wadeDynamics α w t (R_star t + ε * y t) (a_star t + ε * δa t)) volume 0 T := by
      have hy'_int : IntervalIntegrable (fun t ↦ α t * y t - δa t) volume 0 T :=
        ((hα.mul hy_cont).sub hδa_cont).intervalIntegrable_of_Icc hT.le
      refine (hf_int.add (hy'_int.const_mul ε)).congr fun t _ ↦ ?_
      simp only [wadeDynamics_apply]
      ring
    have hL_eps : IntervalIntegrable
        (fun t ↦ wadeCost P₀ p 2 t (R_star t + ε * y t) (a_star t + ε * δa t)) volume 0 T := by
      refine ((hL_int.add (hint_J1.const_mul ε)).add (hint_J2.const_mul (ε ^ 2))).congr
        fun t _ ↦ ?_
      simp only [wadeCost_apply]
      ring
    have hy0 : y 0 = 0 := hy_ivp.2
    refine Dynamics.isPiecewiseAdmissibleProcess_iff.mpr
      ⟨by simp [hR_0, hy0], hR_cont.add (continuousOn_const.mul hy_cont),
        fun _ _ ↦ trivial, hf_eps, hL_eps, F_star, fun t ht ↦ ?_⟩
    have hy_d := (hy_ivp.1 t (Ioo_subset_Icc_self ht.1)).hasDerivAt
      (Icc_mem_nhds ht.1.1 ht.1.2)
    refine ((hR_deriv t ht).add (hy_d.const_mul ε)).congr_deriv ?_
    simp only [wadeDynamics_apply, reservesRHS_apply]
    ring
  let J₀ : ℝ := ∫ t in (0 : ℝ)..T, ((p t - P₀ t) * a_star t) ^ 2
  let J₁ : ℝ := ∫ t in (0 : ℝ)..T, 2 * (p t - P₀ t) ^ 2 * a_star t * δa t
  let J₂ : ℝ := ∫ t in (0 : ℝ)..T, ((p t - P₀ t) * δa t) ^ 2
  let g : ℝ → ℝ := fun ε ↦ J₀ + ε * J₁ + ε ^ 2 * J₂ + Φ (R_star T + ε * y T)
  have hg_eq : ∀ ε : ℝ,
      Dynamics.bolzaCost (wadeCost P₀ p 2) Φ 0 T
        (fun t ↦ R_star t + ε * y t) (fun t ↦ a_star t + ε * δa t) = g ε := by
    intro ε
    simp only [Dynamics.bolzaCost_apply, wadeCost_apply, g, J₀, J₁, J₂]
    have hL_int' : IntervalIntegrable (fun t ↦ ((p t - P₀ t) * a_star t) ^ 2) volume 0 T := by
      simpa only [wadeCost_apply] using hL_int
    have hsplit : ∫ t in (0 : ℝ)..T, ((p t - P₀ t) * (a_star t + ε * δa t)) ^ 2 =
        (∫ t in (0 : ℝ)..T, ((p t - P₀ t) * a_star t) ^ 2) +
        (∫ t in (0 : ℝ)..T, ε * (2 * (p t - P₀ t) ^ 2 * a_star t * δa t)) +
        (∫ t in (0 : ℝ)..T, ε ^ 2 * ((p t - P₀ t) * δa t) ^ 2) := by
      rw [← intervalIntegral.integral_add hL_int' (hint_J1.const_mul ε),
        ← intervalIntegral.integral_add (hL_int'.add (hint_J1.const_mul ε))
          (hint_J2.const_mul (ε ^ 2))]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      ring
    rw [hsplit, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hg_min : IsLocalMin g 0 := Filter.Eventually.of_forall fun ε ↦ by
    have hle := hmin _ _ (hadm_eps ε)
    have h0 : g 0 = Dynamics.bolzaCost (wadeCost P₀ p 2) Φ 0 T R_star a_star := by
      simpa only [zero_mul, add_zero] using (hg_eq 0).symm
    rwa [h0, ← hg_eq ε]
  have hΦ_deriv : HasDerivAt (fun ε ↦ Φ (R_star T + ε * y T)) (deriv Φ (R_star T) * y T) 0 := by
    have harg : HasDerivAt (fun ε : ℝ ↦ R_star T + ε * y T) (y T) 0 := by
      convert ((hasDerivAt_id (0 : ℝ)).mul_const (y T)).const_add (R_star T) using 1
      · ext ε
        simp only [id_eq]
      · ring
    have hΦ_d : HasDerivAt Φ (deriv Φ (R_star T)) (R_star T + 0 * y T) := by
      simpa only [zero_mul, add_zero] using (hΦ.differentiable one_ne_zero (R_star T)).hasDerivAt
    exact hΦ_d.comp 0 harg
  have hpoly_deriv : HasDerivAt (fun ε : ℝ ↦ J₀ + ε * J₁ + ε ^ 2 * J₂) J₁ 0 := by
    have h1 : HasDerivAt (fun ε : ℝ ↦ J₀ + ε * J₁) J₁ 0 := by
      convert ((hasDerivAt_id (0 : ℝ)).mul_const J₁).const_add J₀ using 1
      · ext ε
        simp only [id_eq]
      · ring
    have h2 : HasDerivAt (fun ε : ℝ ↦ ε ^ 2 * J₂) 0 0 := by
      convert (hasDerivAt_pow 2 (0 : ℝ)).mul_const J₂ using 1
      simp
    convert h1.add h2 using 1
    ring
  have hderiv_zero : J₁ + deriv Φ (R_star T) * y T = 0 :=
    hg_min.hasDerivAt_eq_zero (hpoly_deriv.add hΦ_deriv)
  have hint_δa_sq : ∫ t in (0 : ℝ)..T, (δa t) ^ 2 = 0 := by
    have hint_lam : IntervalIntegrable (fun t ↦ (-δa t) * lam t) volume 0 T :=
      (hδa_cont.neg.mul hlam_cont).intervalIntegrable_of_Icc hT.le
    have hzero : (∫ t in (0 : ℝ)..T, (δa t) ^ 2) = J₁ + ∫ t in (0 : ℝ)..T, (-δa t) * lam t := by
      rw [← intervalIntegral.integral_add hint_J1 hint_lam]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      dsimp only [δa]
      ring
    have hadj_neg : y T * deriv Φ (R_star T) = ∫ t in (0 : ℝ)..T, (-δa t) * lam t := by
      simpa only [neg_mul] using hadj_id
    rw [hzero, ← hadj_neg]
    linarith [hderiv_zero]
  have hδa_zero : ∀ t ∈ Icc 0 T, δa t = 0 := by
    intro t ht
    by_contra hne
    have hpos : 0 < ∫ s in (0 : ℝ)..T, (δa s) ^ 2 :=
      intervalIntegral.integral_pos hT (hδa_cont.pow 2) (fun s _ ↦ sq_nonneg (δa s))
        ⟨t, ht, sq_pos_of_ne_zero hne⟩
    linarith
  intro t ht
  have ht_eq := hδa_zero t ht
  dsimp only [δa] at ht_eq
  rw [sub_eq_zero] at ht_eq
  have hden : 2 * (p t - P₀ t) ^ 2 ≠ 0 :=
    mul_ne_zero two_ne_zero (pow_ne_zero 2 (sub_ne_zero.mpr (hp_ne t ht)))
  rw [wadeOptimalDemand_apply, ← hint_ext_eq t ht]
  dsimp only [lam] at ht_eq
  exact (eq_div_iff hden).mpr (by rw [← ht_eq]; ring)

/-- Specialization of `wade_bolza_necessity` to zero terminal cost `Φ = 0`: free-endpoint
minimizers force `c₀ = 0` and identically zero demand `a_star t = 0` on `[0, T]`. -/
theorem wade_freeEndpoint_zero_terminal_necessity {P₀ p α w : ℝ → ℝ} {T Q : ℝ}
    {R_star a_star : ℝ → ℝ}
    (hT : 0 < T) (hα : ContinuousOn α (Icc 0 T)) (hP₀ : ContinuousOn P₀ (Icc 0 T))
    (hp : ContinuousOn p (Icc 0 T))
    (hp_ne : ∀ t ∈ Icc 0 T, p t ≠ P₀ t) (ha_cont : ContinuousOn a_star (Icc 0 T))
    (hadm_star : Dynamics.IsPiecewiseAdmissibleProcess (wadeDynamics α w)
      (wadeCost P₀ p 2) univ 0 T Q R_star a_star)
    (hmin : ∀ (R a : ℝ → ℝ),
      Dynamics.IsPiecewiseAdmissibleProcess (wadeDynamics α w)
        (wadeCost P₀ p 2) univ 0 T Q R a →
      Dynamics.bolzaCost (wadeCost P₀ p 2) (fun _ ↦ 0) 0 T R_star a_star ≤
        Dynamics.bolzaCost (wadeCost P₀ p 2) (fun _ ↦ 0) 0 T R a) :
    ∀ t ∈ Icc 0 T, a_star t = 0 := by
  have hnec := wade_bolza_necessity hT hα hP₀ hp hp_ne contDiff_const ha_cont hadm_star hmin
  intro t ht
  simpa only [deriv_const', mul_zero, wadeOptimalDemand_apply, zero_mul, zero_div] using hnec t ht

private lemma intervalIntegrable_control_of_admissible {P₀ p α w : ℝ → ℝ} {T Q : ℝ}
    {R a : ℝ → ℝ} (hT : 0 ≤ T) (hα : ContinuousOn α (Icc 0 T)) (hw : ContinuousOn w (Icc 0 T))
    (hadm : Dynamics.IsPiecewiseAdmissibleProcess (wadeDynamics α w) (wadeCost P₀ p 2)
      univ 0 T Q R a) :
    IntervalIntegrable a volume 0 T := by
  obtain ⟨-, hR_cont, -, hf_int, -, -, -⟩ :=
    Dynamics.isPiecewiseAdmissibleProcess_iff.mp hadm
  have hrem_int : IntervalIntegrable (fun t ↦ α t * R t - w t) volume 0 T :=
    ((hα.mul hR_cont).sub hw).intervalIntegrable_of_Icc hT
  refine (hrem_int.sub hf_int).congr fun t _ ↦ ?_
  simp only [wadeDynamics_apply]
  ring

private lemma admissible_endpoint_integral_eq {P₀ p α w : ℝ → ℝ} {T Q R_T : ℝ}
    {R a : ℝ → ℝ} (hT : 0 ≤ T) (hα : ContinuousOn α (Icc 0 T)) (hw : ContinuousOn w (Icc 0 T))
    (hadm : Dynamics.IsPiecewiseAdmissibleProcess (wadeDynamics α w) (wadeCost P₀ p 2)
      univ 0 T Q R a)
    (hterm : R T = R_T) :
    ∫ t in (0 : ℝ)..T, Real.exp (-(∫ u in (0 : ℝ)..t, α u)) * a t =
      Q - Real.exp (-(∫ u in (0 : ℝ)..T, α u)) * R_T -
        ∫ t in (0 : ℝ)..T, Real.exp (-(∫ u in (0 : ℝ)..t, α u)) * w t := by
  obtain ⟨hR_0, hR_cont, -, -, -, F, hR_deriv⟩ :=
    Dynamics.isPiecewiseAdmissibleProcess_iff.mp hadm
  let A : ℝ → ℝ := fun t ↦ ∫ u in (0 : ℝ)..t, α u
  have hA_deriv : ∀ t ∈ Icc 0 T, HasDerivWithinAt A (α t) (Icc 0 T) t :=
    fun t ht ↦ hasDerivWithinAt_primitive_Icc hα ht
  have hA_cont : ContinuousOn A (Icc 0 T) := fun t ht ↦ (hA_deriv t ht).continuousWithinAt
  have he_cont : ContinuousOn (fun t ↦ Real.exp (-A t)) (Icc 0 T) :=
    Real.continuous_exp.comp_continuousOn hA_cont.neg
  have ha_int : IntervalIntegrable a volume 0 T :=
    intervalIntegrable_control_of_admissible hT hα hw hadm
  have hea_int : IntervalIntegrable (fun t ↦ Real.exp (-A t) * a t) volume 0 T :=
    ha_int.continuousOn_mul (uIcc_of_le hT ▸ he_cont)
  have hew_int : IntervalIntegrable (fun t ↦ Real.exp (-A t) * w t) volume 0 T :=
    (he_cont.mul hw).intervalIntegrable_of_Icc hT
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_off_finset (F := F)
    (a := 0) (b := T) (γ := fun t ↦ Real.exp (-A t) * R t)
    (g := fun t ↦ -(Real.exp (-A t) * a t + Real.exp (-A t) * w t))
    (uIcc_of_le hT ▸ (he_cont.mul hR_cont)) (fun t ht ↦ ?_) (hea_int.add hew_int).neg
  · dsimp only [A] at hftc
    simp only [intervalIntegral.integral_same, neg_zero, Real.exp_zero, one_mul, hR_0,
      hterm] at hftc
    rw [intervalIntegral.integral_neg, intervalIntegral.integral_add hea_int hew_int] at hftc
    linarith
  · rw [min_eq_left hT, max_eq_right hT] at ht
    have hAd := (hA_deriv t (Ioo_subset_Icc_self ht.1)).hasDerivAt (Icc_mem_nhds ht.1.1 ht.1.2)
    have hmul := (hAd.neg.exp).mul (hR_deriv t ht)
    refine hmul.congr_deriv ?_
    simp only [wadeDynamics_apply, Pi.neg_apply]
    ring

private lemma wade_fixedEndpoint_l2_identity {P₀ p α w : ℝ → ℝ} {T Q R_T c₀ : ℝ}
    (hT : 0 ≤ T) (hα : ContinuousOn α (Icc 0 T)) (hP₀ : ContinuousOn P₀ (Icc 0 T))
    (hp : ContinuousOn p (Icc 0 T)) (hw : ContinuousOn w (Icc 0 T))
    (hp_ne : ∀ t ∈ Icc 0 T, p t ≠ P₀ t)
    (hterm_hat : reservesExplicitSol α (wadeOptimalDemand P₀ p α c₀ + w) 0 Q T = R_T)
    {R a : ℝ → ℝ}
    (hadm : Dynamics.IsPiecewiseAdmissibleProcess (wadeDynamics α w) (wadeCost P₀ p 2)
      univ 0 T Q R a)
    (hterm : R T = R_T) :
    (∫ t in (0 : ℝ)..T, ((p t - P₀ t) * a t) ^ 2) =
      (∫ t in (0 : ℝ)..T, ((p t - P₀ t) * wadeOptimalDemand P₀ p α c₀ t) ^ 2) +
        ∫ t in (0 : ℝ)..T, ((p t - P₀ t) * (a t - wadeOptimalDemand P₀ p α c₀ t)) ^ 2 := by
  let a_hat := wadeOptimalDemand P₀ p α c₀
  let A : ℝ → ℝ := fun t ↦ ∫ u in (0 : ℝ)..t, α u
  have ha_hat_cont : ContinuousOn a_hat (Icc 0 T) :=
    continuousOn_wadeOptimalDemand hα hP₀ hp hp_ne c₀
  have hadm_hat := isPiecewiseAdmissibleProcess_of_continuousControl (Ω := univ) (m := 2)
    (Q := Q) hT hα hP₀ hp hw ha_hat_cont fun _ _ ↦ trivial
  have hint_a := admissible_endpoint_integral_eq hT hα hw hadm hterm
  have hint_hat := admissible_endpoint_integral_eq hT hα hw hadm_hat hterm_hat
  have hint_eq : ∫ t in (0 : ℝ)..T, Real.exp (-A t) * a t =
      ∫ t in (0 : ℝ)..T, Real.exp (-A t) * a_hat t := hint_a.trans hint_hat.symm
  have hA_cont : ContinuousOn A (Icc 0 T) :=
    fun t ht ↦ (hasDerivWithinAt_primitive_Icc hα ht).continuousWithinAt
  have he_cont : ContinuousOn (fun t ↦ Real.exp (-A t)) (Icc 0 T) :=
    Real.continuous_exp.comp_continuousOn hA_cont.neg
  have ha_int := intervalIntegrable_control_of_admissible hT hα hw hadm
  have hea_int : IntervalIntegrable (fun t ↦ Real.exp (-A t) * a t) volume 0 T :=
    ha_int.continuousOn_mul (uIcc_of_le hT ▸ he_cont)
  have he_hat_int : IntervalIntegrable (fun t ↦ Real.exp (-A t) * a_hat t) volume 0 T :=
    (he_cont.mul ha_hat_cont).intervalIntegrable_of_Icc hT
  have hcross : ∀ t ∈ Icc 0 T,
      2 * (p t - P₀ t) ^ 2 * a_hat t = c₀ * Real.exp (-A t) := fun t ht ↦ by
    have hp0 : p t - P₀ t ≠ 0 := sub_ne_zero.mpr (hp_ne t ht)
    dsimp only [a_hat, wadeOptimalDemand, A]
    field_simp [hp0]
  have hLa_int : IntervalIntegrable (fun t ↦ ((p t - P₀ t) * a t) ^ 2) volume 0 T :=
    (Dynamics.isPiecewiseAdmissibleProcess_iff.mp hadm).2.2.2.2.1
  have hLhat_int : IntervalIntegrable (fun t ↦ ((p t - P₀ t) * a_hat t) ^ 2) volume 0 T :=
    (((hp.sub hP₀).mul ha_hat_cont).pow 2).intervalIntegrable_of_Icc hT
  have h2_int : IntervalIntegrable (fun t ↦ 2 * (p t - P₀ t) ^ 2 * a_hat t * a t) volume 0 T := by
    refine (hea_int.const_mul c₀).congr_ae ?_
    rw [uIoc_of_le hT]
    refine (ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall fun t ht ↦ ?_)
    have hc := hcross t (Ioc_subset_Icc_self ht)
    change c₀ * (Real.exp (-A t) * a t) = 2 * (p t - P₀ t) ^ 2 * a_hat t * a t
    rw [← mul_assoc, ← hc]
  have hdiff_sq :
      ∫ t in (0 : ℝ)..T, ((p t - P₀ t) * (a t - a_hat t)) ^ 2 =
        (∫ t in (0 : ℝ)..T, ((p t - P₀ t) * a t) ^ 2) -
          (∫ t in (0 : ℝ)..T, 2 * (p t - P₀ t) ^ 2 * a_hat t * a t) +
          (∫ t in (0 : ℝ)..T, ((p t - P₀ t) * a_hat t) ^ 2) := by
    rw [← intervalIntegral.integral_sub hLa_int h2_int,
      ← intervalIntegral.integral_add (hLa_int.sub h2_int) hLhat_int]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    ring
  have hcross_a :
      ∫ t in (0 : ℝ)..T, 2 * (p t - P₀ t) ^ 2 * a_hat t * a t =
        c₀ * ∫ t in (0 : ℝ)..T, Real.exp (-A t) * a t := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le hT] at ht
    rw [← mul_assoc, ← hcross t ht]
  have hcross_hat :
      c₀ * ∫ t in (0 : ℝ)..T, Real.exp (-A t) * a_hat t =
        2 * ∫ t in (0 : ℝ)..T, ((p t - P₀ t) * a_hat t) ^ 2 := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le hT] at ht
    have hc := hcross t ht
    change c₀ * (Real.exp (-A t) * a_hat t) = 2 * ((p t - P₀ t) * a_hat t) ^ 2
    rw [← mul_assoc, ← hc]
    ring
  rw [hdiff_sq, hcross_a, hint_eq, hcross_hat]
  ring

private lemma exists_optimalDemand_for_endpoint {P₀ p α w : ℝ → ℝ} {T Q R_T : ℝ}
    (hT : 0 < T) (hα : ContinuousOn α (Icc 0 T)) (hP₀ : ContinuousOn P₀ (Icc 0 T))
    (hp : ContinuousOn p (Icc 0 T)) (hw : ContinuousOn w (Icc 0 T))
    (hp_ne : ∀ t ∈ Icc 0 T, p t ≠ P₀ t) :
    ∃ c₀ : ℝ,
      reservesExplicitSol α (wadeOptimalDemand P₀ p α c₀ + w) 0 Q T = R_T := by
  let A : ℝ → ℝ := fun t ↦ ∫ u in (0 : ℝ)..t, α u
  have hA_cont : ContinuousOn A (Icc 0 T) :=
    fun t ht ↦ (hasDerivWithinAt_primitive_Icc hα ht).continuousWithinAt
  have he_cont : ContinuousOn (fun t ↦ Real.exp (-A t)) (Icc 0 T) :=
    Real.continuous_exp.comp_continuousOn hA_cont.neg
  let g : ℝ → ℝ := fun t ↦ Real.exp (-A t) ^ 2 / (2 * (p t - P₀ t) ^ 2)
  have hg_cont : ContinuousOn g (Icc 0 T) :=
    (he_cont.pow 2).div (continuousOn_const.mul ((hp.sub hP₀).pow 2)) fun t ht ↦
      mul_ne_zero two_ne_zero (pow_ne_zero 2 (sub_ne_zero.mpr (hp_ne t ht)))
  have hg_pos : 0 < ∫ t in (0 : ℝ)..T, g t := by
    refine intervalIntegral.integral_pos hT hg_cont (fun t ht ↦ ?_) ⟨0, left_mem_Icc.mpr hT.le, ?_⟩
    · dsimp only [g]
      positivity
    · dsimp only [g]
      exact div_pos (sq_pos_of_pos (Real.exp_pos _))
        (mul_pos two_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr (hp_ne 0 (left_mem_Icc.mpr hT.le)))))
  let M : ℝ := Q - Real.exp (-A T) * R_T - ∫ t in (0 : ℝ)..T, Real.exp (-A t) * w t
  let c₀ : ℝ := M / ∫ t in (0 : ℝ)..T, g t
  refine ⟨c₀, ?_⟩
  have ha_cont := continuousOn_wadeOptimalDemand hα hP₀ hp hp_ne c₀
  have hivp := isReservesIVPOn_reservesExplicitSol_Icc hα (ha_cont.add hw) Q
  refine (reserves_endpoint_eq_iff_integral hT.le hα ha_cont hw hivp).mpr ?_
  have hint_g : ∫ t in (0 : ℝ)..T, Real.exp (-A t) * wadeOptimalDemand P₀ p α c₀ t =
      c₀ * ∫ t in (0 : ℝ)..T, g t := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    dsimp only [wadeOptimalDemand, g, A]
    ring
  rw [hint_g]
  dsimp only [c₀, M, A]
  exact div_mul_cancel₀ M hg_pos.ne'

/-- **Exact `L²` characterization of fixed-endpoint Wade minimizers.** If `a_star =
wadeOptimalDemand P₀ p α c₀` steers `R_star` to `R_T` on `[0, T]` (`0 < T`), then any
continuous-control piecewise admissible process `(R, a)` achieving `R T = R_T` with
`bolzaCost ... R a ≤ bolzaCost ... R_star a_star` agrees identically with `(R_star, a_star)` on
`[0, T]`. -/
theorem wade_fixedEndpoint_eq_of_bolzaCost_le {P₀ p α w : ℝ → ℝ} {T Q R_T c₀ : ℝ}
    (hT : 0 < T) (hα : ContinuousOn α (Icc 0 T)) (hP₀ : ContinuousOn P₀ (Icc 0 T))
    (hp : ContinuousOn p (Icc 0 T)) (hw : ContinuousOn w (Icc 0 T))
    (hp_ne : ∀ t ∈ Icc 0 T, p t ≠ P₀ t)
    (hterm_star : reservesExplicitSol α (wadeOptimalDemand P₀ p α c₀ + w) 0 Q T = R_T)
    {R a : ℝ → ℝ} (ha_cont : ContinuousOn a (Icc 0 T))
    (hadm : Dynamics.IsPiecewiseAdmissibleProcess (wadeDynamics α w) (wadeCost P₀ p 2)
      univ 0 T Q R a)
    (hterm : R T = R_T)
    (hle : Dynamics.bolzaCost (wadeCost P₀ p 2) (fun _ ↦ 0) 0 T R a ≤
      Dynamics.bolzaCost (wadeCost P₀ p 2) (fun _ ↦ 0) 0 T
        (reservesExplicitSol α (wadeOptimalDemand P₀ p α c₀ + w) 0 Q)
        (wadeOptimalDemand P₀ p α c₀)) :
    ∀ t ∈ Icc 0 T, a t = wadeOptimalDemand P₀ p α c₀ t ∧
      R t = reservesExplicitSol α (wadeOptimalDemand P₀ p α c₀ + w) 0 Q t := by
  let a_star := wadeOptimalDemand P₀ p α c₀
  let R_star := reservesExplicitSol α (a_star + w) 0 Q
  have hid := wade_fixedEndpoint_l2_identity hT.le hα hP₀ hp hw hp_ne hterm_star hadm hterm
  simp only [Dynamics.bolzaCost_apply, wadeCost_apply, add_zero] at hle
  have hint_le : ∫ t in (0 : ℝ)..T, ((p t - P₀ t) * (a t - a_star t)) ^ 2 ≤ 0 := by linarith
  have hdiff_cont : ContinuousOn (fun t ↦ ((p t - P₀ t) * (a t - a_star t)) ^ 2) (Icc 0 T) :=
    ((hp.sub hP₀).mul (ha_cont.sub (continuousOn_wadeOptimalDemand hα hP₀ hp hp_ne c₀))).pow 2
  have ha_eq : ∀ t ∈ Icc 0 T, a t = a_star t := by
    intro t ht
    by_contra hne
    have hpos : 0 < ∫ s in (0 : ℝ)..T, ((p s - P₀ s) * (a s - a_star s)) ^ 2 := by
      refine intervalIntegral.integral_pos hT hdiff_cont (fun s _ ↦ sq_nonneg _) ⟨t, ht, ?_⟩
      exact sq_pos_of_ne_zero (mul_ne_zero (sub_ne_zero.mpr (hp_ne t ht)) (sub_ne_zero.mpr hne))
    linarith
  have hR_ivp : IsReservesIVPOn α (a_star + w) R (Icc 0 T) 0 Q := by
    obtain ⟨hR0, -, -, -, -, F, hRd⟩ := Dynamics.isPiecewiseAdmissibleProcess_iff.mp hadm
    have hivp_a : IsReservesIVPOn α (a + w) R (Icc 0 T) 0 Q := by
      refine ⟨fun t ht ↦ ?_, hR0⟩
      have hcont_rhs : ContinuousOn (fun s ↦ reservesRHS α (a + w) s (R s)) (Icc 0 T) := by
        have hRc : ContinuousOn R (Icc 0 T) :=
          (Dynamics.isPiecewiseAdmissibleProcess_iff.mp hadm).2.1
        have hsum : ContinuousOn (fun s ↦ -(a s + w s) + α s * R s) (Icc 0 T) :=
          (ha_cont.add hw).neg.add (hα.mul hRc)
        simpa only [reservesRHS_apply, Pi.add_apply] using hsum
      have hR_eq : ∀ s ∈ Icc 0 T, R s = Q + ∫ u in (0 : ℝ)..s, reservesRHS α (a + w) u (R u) := by
        intro s hs
        have hRc : ContinuousOn R (Icc 0 T) :=
          (Dynamics.isPiecewiseAdmissibleProcess_iff.mp hadm).2.1
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_off_finset (F := F)
          (a := 0) (b := s) (γ := R) (g := fun u ↦ reservesRHS α (a + w) u (R u))
          ((hRc.mono (uIcc_of_le hs.1 ▸ Icc_subset_Icc_right hs.2)))
          (fun u hu ↦ by
            rw [min_eq_left hs.1, max_eq_right hs.1] at hu
            have hu_Ioo : u ∈ Ioo 0 T \ (F : Set ℝ) :=
              ⟨⟨hu.1.1, hu.1.2.trans_le hs.2⟩, hu.2⟩
            simpa only [wadeDynamics_eq_reservesRHS] using hRd u hu_Ioo)
          ((hcont_rhs.mono (Icc_subset_Icc_right hs.2)).intervalIntegrable_of_Icc hs.1)
        linarith [hR0]
      have hprim := hasDerivWithinAt_primitive_Icc hcont_rhs ht
      exact (hprim.const_add Q).congr (fun s hs ↦ hR_eq s hs) (hR_eq t ht)
    refine ⟨fun t ht ↦ ?_, hivp_a.2⟩
    refine (hivp_a.1 t ht).congr_deriv ?_
    simp only [reservesRHS_apply, Pi.add_apply, ha_eq t ht]
  intro t ht
  exact ⟨ha_eq t ht, reserves_eq_reservesExplicitSol_Icc hT.le hα
    ((continuousOn_wadeOptimalDemand hα hP₀ hp hp_ne c₀).add hw) hR_ivp t ht⟩

/-- **First-order Pontryagin necessity for fixed-endpoint quadratic (`m = 2`) Wade problems.**
For any continuous-control piecewise admissible minimizer `(R_star, a_star)` with `R_star T = R_T`
on `[0, T]` (`0 < T`), there exists `c₀ : ℝ` such that `a_star t = wadeOptimalDemand P₀ p α c₀ t`
for all `t ∈ Icc 0 T`. -/
theorem wade_fixedEndpoint_necessity {P₀ p α w : ℝ → ℝ} {T Q R_T : ℝ} {R_star a_star : ℝ → ℝ}
    (hT : 0 < T) (hα : ContinuousOn α (Icc 0 T)) (hP₀ : ContinuousOn P₀ (Icc 0 T))
    (hp : ContinuousOn p (Icc 0 T)) (hw : ContinuousOn w (Icc 0 T))
    (hp_ne : ∀ t ∈ Icc 0 T, p t ≠ P₀ t) (ha_cont : ContinuousOn a_star (Icc 0 T))
    (hadm_star : Dynamics.IsPiecewiseAdmissibleProcess (wadeDynamics α w)
      (wadeCost P₀ p 2) univ 0 T Q R_star a_star)
    (hterm_star : R_star T = R_T)
    (hmin : ∀ (R a : ℝ → ℝ),
      Dynamics.IsPiecewiseAdmissibleProcess (wadeDynamics α w)
        (wadeCost P₀ p 2) univ 0 T Q R a →
      R T = R_T →
      Dynamics.bolzaCost (wadeCost P₀ p 2) (fun _ ↦ 0) 0 T R_star a_star ≤
        Dynamics.bolzaCost (wadeCost P₀ p 2) (fun _ ↦ 0) 0 T R a) :
    ∃ c₀ : ℝ, ∀ t ∈ Icc 0 T, a_star t = wadeOptimalDemand P₀ p α c₀ t := by
  obtain ⟨c₀, hterm_hat⟩ := exists_optimalDemand_for_endpoint (Q := Q) (R_T := R_T) hT hα hP₀ hp
    hw hp_ne
  let a_hat := wadeOptimalDemand P₀ p α c₀
  let R_hat := reservesExplicitSol α (a_hat + w) 0 Q
  have hadm_hat := isPiecewiseAdmissibleProcess_of_continuousControl (Ω := univ) (m := 2)
    (Q := Q) hT.le hα hP₀ hp hw (continuousOn_wadeOptimalDemand hα hP₀ hp hp_ne c₀)
    fun _ _ ↦ trivial
  have hle := hmin R_hat a_hat hadm_hat hterm_hat
  refine ⟨c₀, fun t ht ↦ ?_⟩
  exact (wade_fixedEndpoint_eq_of_bolzaCost_le hT hα hP₀ hp hw hp_ne hterm_hat ha_cont
    hadm_star hterm_star hle t ht).1

/-- **Uniqueness of fixed-endpoint quadratic (`m = 2`) Wade minimizers.** Any two
continuous-control piecewise admissible processes `(R₁, a₁)` and `(R₂, a₂)` minimizing the
quadratic super-cost subject to `Rᵢ 0 = Q` and `Rᵢ T = R_T` (`0 < T`) coincide pointwise on
`[0, T]`. -/
theorem wade_fixedEndpoint_unique_minimizer {P₀ p α w : ℝ → ℝ} {T Q R_T : ℝ}
    {R₁ a₁ R₂ a₂ : ℝ → ℝ}
    (hT : 0 < T) (hα : ContinuousOn α (Icc 0 T)) (hP₀ : ContinuousOn P₀ (Icc 0 T))
    (hp : ContinuousOn p (Icc 0 T)) (hw : ContinuousOn w (Icc 0 T))
    (hp_ne : ∀ t ∈ Icc 0 T, p t ≠ P₀ t)
    (ha₁_cont : ContinuousOn a₁ (Icc 0 T))
    (hadm₁ : Dynamics.IsPiecewiseAdmissibleProcess (wadeDynamics α w)
      (wadeCost P₀ p 2) univ 0 T Q R₁ a₁)
    (hterm₁ : R₁ T = R_T)
    (hmin₁ : ∀ (R a : ℝ → ℝ),
      Dynamics.IsPiecewiseAdmissibleProcess (wadeDynamics α w)
        (wadeCost P₀ p 2) univ 0 T Q R a →
      R T = R_T →
      Dynamics.bolzaCost (wadeCost P₀ p 2) (fun _ ↦ 0) 0 T R₁ a₁ ≤
        Dynamics.bolzaCost (wadeCost P₀ p 2) (fun _ ↦ 0) 0 T R a)
    (ha₂_cont : ContinuousOn a₂ (Icc 0 T))
    (hadm₂ : Dynamics.IsPiecewiseAdmissibleProcess (wadeDynamics α w)
      (wadeCost P₀ p 2) univ 0 T Q R₂ a₂)
    (hterm₂ : R₂ T = R_T)
    (hmin₂ : ∀ (R a : ℝ → ℝ),
      Dynamics.IsPiecewiseAdmissibleProcess (wadeDynamics α w)
        (wadeCost P₀ p 2) univ 0 T Q R a →
      R T = R_T →
      Dynamics.bolzaCost (wadeCost P₀ p 2) (fun _ ↦ 0) 0 T R₂ a₂ ≤
        Dynamics.bolzaCost (wadeCost P₀ p 2) (fun _ ↦ 0) 0 T R a) :
    ∀ t ∈ Icc 0 T, a₁ t = a₂ t ∧ R₁ t = R₂ t := by
  obtain ⟨c₀, hterm_hat⟩ := exists_optimalDemand_for_endpoint (Q := Q) (R_T := R_T) hT hα hP₀ hp
    hw hp_ne
  let a_hat := wadeOptimalDemand P₀ p α c₀
  let R_hat := reservesExplicitSol α (a_hat + w) 0 Q
  have hadm_hat := isPiecewiseAdmissibleProcess_of_continuousControl (Ω := univ) (m := 2)
    (Q := Q) hT.le hα hP₀ hp hw (continuousOn_wadeOptimalDemand hα hP₀ hp hp_ne c₀)
    fun _ _ ↦ trivial
  have h1 := wade_fixedEndpoint_eq_of_bolzaCost_le hT hα hP₀ hp hw hp_ne hterm_hat ha₁_cont
    hadm₁ hterm₁ (hmin₁ R_hat a_hat hadm_hat hterm_hat)
  have h2 := wade_fixedEndpoint_eq_of_bolzaCost_le hT hα hP₀ hp hw hp_ne hterm_hat ha₂_cont
    hadm₂ hterm₂ (hmin₂ R_hat a_hat hadm_hat hterm_hat)
  intro t ht
  exact ⟨(h1 t ht).1.trans (h2 t ht).1.symm, (h1 t ht).2.trans (h2 t ht).2.symm⟩

/-- **Constant-rate, benchmark-price-29 specialization (`wade_optimal_condition_fixedEndpoint`).**
For constant reserve growth rate `α₀` and constant Wade benchmark price `P₀ = wadeWinWinPrice = 29`,
any continuous-control fixed-endpoint minimizer `(R_star, a_star)` satisfies
`a_star t = c₀ * Real.exp (-α₀ * t) / (2 * (p t - 29) ^ 2)` on `[0, T]`. -/
theorem wade_optimal_condition_fixedEndpoint {p w : ℝ → ℝ} {α₀ T Q R_T : ℝ}
    {R_star a_star : ℝ → ℝ}
    (hT : 0 < T) (hp : ContinuousOn p (Icc 0 T)) (hw : ContinuousOn w (Icc 0 T))
    (hp_ne : ∀ t ∈ Icc 0 T, p t ≠ 29) (ha_cont : ContinuousOn a_star (Icc 0 T))
    (hadm_star : Dynamics.IsPiecewiseAdmissibleProcess (wadeDynamics (fun _ ↦ α₀) w)
      (wadeCost (fun _ ↦ wadeWinWinPrice) p 2) univ 0 T Q R_star a_star)
    (hterm_star : R_star T = R_T)
    (hmin : ∀ (R a : ℝ → ℝ),
      Dynamics.IsPiecewiseAdmissibleProcess (wadeDynamics (fun _ ↦ α₀) w)
        (wadeCost (fun _ ↦ wadeWinWinPrice) p 2) univ 0 T Q R a →
      R T = R_T →
      Dynamics.bolzaCost (wadeCost (fun _ ↦ wadeWinWinPrice) p 2) (fun _ ↦ 0) 0 T R_star a_star ≤
        Dynamics.bolzaCost (wadeCost (fun _ ↦ wadeWinWinPrice) p 2) (fun _ ↦ 0) 0 T R a) :
    ∃ c₀ : ℝ, ∀ t ∈ Icc 0 T,
      a_star t = c₀ * Real.exp (-α₀ * t) / (2 * (p t - 29) ^ 2) := by
  have hp_ne' : ∀ t ∈ Icc 0 T, p t ≠ wadeWinWinPrice := by
    simpa only [wadeWinWinPrice_def] using hp_ne
  obtain ⟨c₀, hc₀⟩ := wade_fixedEndpoint_necessity hT continuousOn_const continuousOn_const
    hp hw hp_ne' ha_cont hadm_star hterm_star hmin
  refine ⟨c₀, fun t ht ↦ ?_⟩
  rw [hc₀ t ht, wadeOptimalDemand_const, wadeWinWinPrice_def]

/-- **Price-distance monotonicity (Section 4, item 8).** When `c₀ ≥ 0` and `p₁ t ≠ P₀ t`,
increasing the barrel price deviation `|p t - P₀ t|` decreases the optimal demand `a*(t)`. -/
theorem wadeOptimalDemand_antitone_abs_price {P₀ p₁ p₂ α : ℝ → ℝ} {c₀ t : ℝ}
    (hc₀ : 0 ≤ c₀) (hp₁ : p₁ t ≠ P₀ t) (hdist : |p₁ t - P₀ t| ≤ |p₂ t - P₀ t|) :
    wadeOptimalDemand P₀ p₂ α c₀ t ≤ wadeOptimalDemand P₀ p₁ α c₀ t := by
  simp only [wadeOptimalDemand_apply]
  have hnum : 0 ≤ c₀ * Real.exp (-(∫ u in (0 : ℝ)..t, α u)) :=
    mul_nonneg hc₀ (Real.exp_pos _).le
  have hden₁ : 0 < 2 * (p₁ t - P₀ t) ^ 2 :=
    mul_pos two_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hp₁))
  have hsq : (p₁ t - P₀ t) ^ 2 ≤ (p₂ t - P₀ t) ^ 2 := by
    simpa only [sq_abs] using sq_le_sq' (by linarith [abs_nonneg (p₁ t - P₀ t)]) hdist
  exact div_le_div_of_nonneg_left hnum hden₁ (by linarith)

/-- **Super-cost magnitude monotonicity in price deviation (Section 4, item 8).** When `c₀ ≥ 0`
and `p₁ t ≠ P₀ t`, increasing `|p t - P₀ t|` decreases `|S(t)|` along `wadeOptimalDemand`. -/
theorem abs_wadeSuperProfit_optimalDemand_antitone_abs_price {P₀ p₁ p₂ α : ℝ → ℝ} {c₀ t : ℝ}
    (hc₀ : 0 ≤ c₀) (hp₁ : p₁ t ≠ P₀ t) (hdist : |p₁ t - P₀ t| ≤ |p₂ t - P₀ t|) :
    |wadeSuperProfit P₀ p₂ (wadeOptimalDemand P₀ p₂ α c₀) t| ≤
      |wadeSuperProfit P₀ p₁ (wadeOptimalDemand P₀ p₁ α c₀) t| := by
  have hnum : 0 ≤ c₀ * Real.exp (-(∫ u in (0 : ℝ)..t, α u)) :=
    mul_nonneg hc₀ (Real.exp_pos _).le
  have habs : ∀ p : ℝ → ℝ, p t ≠ P₀ t →
      |wadeSuperProfit P₀ p (wadeOptimalDemand P₀ p α c₀) t| =
        c₀ * Real.exp (-(∫ u in (0 : ℝ)..t, α u)) / (2 * |p t - P₀ t|) := by
    intro p hp
    have hd : p t - P₀ t ≠ 0 := sub_ne_zero.mpr hp
    simp only [wadeSuperProfit_apply, wadeOptimalDemand_apply]
    have hmul : (p t - P₀ t) *
        (c₀ * Real.exp (-(∫ u in (0 : ℝ)..t, α u)) / (2 * (p t - P₀ t) ^ 2)) =
        c₀ * Real.exp (-(∫ u in (0 : ℝ)..t, α u)) / (2 * (p t - P₀ t)) := by
      field_simp
    rw [hmul, abs_div, abs_of_nonneg hnum, abs_mul, abs_of_pos two_pos]
  have hp₂ : p₂ t ≠ P₀ t :=
    sub_ne_zero.mp (abs_pos.mp (lt_of_lt_of_le (abs_pos.mpr (sub_ne_zero.mpr hp₁)) hdist))
  rw [habs p₂ hp₂, habs p₁ hp₁]
  have hden₁ : 0 < 2 * |p₁ t - P₀ t| :=
    mul_pos two_pos (abs_pos.mpr (sub_ne_zero.mpr hp₁))
  exact div_le_div_of_nonneg_left hnum hden₁ (by linarith)

/-- **Time monotonicity of optimal demand under constant prices.** When `c₀ ≥ 0`, `α` is
continuous and nonnegative on `[0, T]`, and prices `P₀₀, p₀` are constant,
`wadeOptimalDemand (fun _ ↦ P₀₀) (fun _ ↦ p₀) α c₀` is antitone on `[0, T]`. -/
theorem wadeOptimalDemand_antitone_time (P₀₀ p₀ : ℝ) {α : ℝ → ℝ} {T c₀ : ℝ}
    (hc₀ : 0 ≤ c₀) (hα_cont : ContinuousOn α (Icc 0 T)) (hα_nonneg : ∀ t ∈ Icc 0 T, 0 ≤ α t) :
    AntitoneOn (wadeOptimalDemand (fun _ ↦ P₀₀) (fun _ ↦ p₀) α c₀) (Icc 0 T) := by
  intro t₁ ht₁ t₂ ht₂ ht
  simp only [wadeOptimalDemand_apply]
  have hint1 : IntervalIntegrable α volume 0 t₁ :=
    (hα_cont.mono (Icc_subset_Icc_right ht₁.2)).intervalIntegrable_of_Icc ht₁.1
  have hint2 : IntervalIntegrable α volume t₁ t₂ :=
    (hα_cont.mono (Icc_subset_Icc ht₁.1 ht₂.2)).intervalIntegrable_of_Icc ht
  have hsplit : (∫ u in (0 : ℝ)..t₁, α u) + (∫ u in t₁..t₂, α u) = ∫ u in (0 : ℝ)..t₂, α u :=
    intervalIntegral.integral_add_adjacent_intervals hint1 hint2
  have hnonneg_tail : 0 ≤ ∫ u in t₁..t₂, α u :=
    intervalIntegral.integral_nonneg ht fun u hu ↦ hα_nonneg u ⟨ht₁.1.trans hu.1, hu.2.trans ht₂.2⟩
  have hexp : Real.exp (-(∫ u in (0 : ℝ)..t₂, α u)) ≤ Real.exp (-(∫ u in (0 : ℝ)..t₁, α u)) :=
    Real.exp_le_exp.mpr (by linarith)
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hexp hc₀) (by positivity)

private lemma integral_exp_const_mul_unit (r : ℝ) (hr : r ≠ 0) :
    ∫ s in (0 : ℝ)..1, Real.exp (r * s) = (-r)⁻¹ * (1 - Real.exp r) := by
  have hcomp := intervalIntegral.integral_comp_mul_left (fun u : ℝ ↦ Real.exp u)
    (a := (0 : ℝ)) (b := (1 : ℝ)) (c := r) hr
  simp only [mul_zero, mul_one, integral_exp, smul_eq_mul, Real.exp_zero] at hcomp
  rw [hcomp]
  field_simp [hr]
  ring

/-- **Concrete nontrivial fixed-endpoint optimal control witness.** With `T = 1`, `α = 1 / 5`,
`P₀ = wadeWinWinPrice = 29`, `p = 30`, `w = 0`, `Q = 1`, and `R_T = 0`, there exist `c₀ > 0`,
optimal demand `a_star = wadeOptimalDemand ... c₀`, and an admissible constant demand `k` hitting
the same terminal reserve `R_T = 0`, such that `(R_star, a_star)` globally minimizes the quadratic
super-cost and strictly beats the constant-demand policy. -/
theorem exists_wade_nontrivial_optimal_witness :
    ∃ (c₀ k : ℝ) (R_star a_star R_const : ℝ → ℝ),
      0 < c₀ ∧
      (∀ t : ℝ, a_star t =
        wadeOptimalDemand (fun _ ↦ wadeWinWinPrice) (fun _ ↦ 30) (fun _ ↦ 1 / 5) c₀ t) ∧
      Dynamics.IsPiecewiseAdmissibleProcess (wadeDynamics (fun _ ↦ 1 / 5) (fun _ ↦ 0))
        (wadeCost (fun _ ↦ wadeWinWinPrice) (fun _ ↦ 30) 2) univ 0 1 1 R_star a_star ∧
      R_star 1 = 0 ∧
      Dynamics.IsPiecewiseAdmissibleProcess (wadeDynamics (fun _ ↦ 1 / 5) (fun _ ↦ 0))
        (wadeCost (fun _ ↦ wadeWinWinPrice) (fun _ ↦ 30) 2) univ 0 1 1 R_const (fun _ ↦ k) ∧
      R_const 1 = 0 ∧
      (∀ (R a : ℝ → ℝ),
        Dynamics.IsPiecewiseAdmissibleProcess (wadeDynamics (fun _ ↦ 1 / 5) (fun _ ↦ 0))
          (wadeCost (fun _ ↦ wadeWinWinPrice) (fun _ ↦ 30) 2) univ 0 1 1 R a →
        R 1 = 0 →
        Dynamics.bolzaCost (wadeCost (fun _ ↦ wadeWinWinPrice) (fun _ ↦ 30) 2)
          (fun _ ↦ 0) 0 1 R_star a_star ≤
          Dynamics.bolzaCost (wadeCost (fun _ ↦ wadeWinWinPrice) (fun _ ↦ 30) 2)
            (fun _ ↦ 0) 0 1 R a) ∧
      Dynamics.bolzaCost (wadeCost (fun _ ↦ wadeWinWinPrice) (fun _ ↦ 30) 2)
        (fun _ ↦ 0) 0 1 R_star a_star <
        Dynamics.bolzaCost (wadeCost (fun _ ↦ wadeWinWinPrice) (fun _ ↦ 30) 2)
          (fun _ ↦ 0) 0 1 R_const (fun _ ↦ k) := by
  let P₀ : ℝ → ℝ := fun _ ↦ wadeWinWinPrice
  let p : ℝ → ℝ := fun _ ↦ 30
  let α : ℝ → ℝ := fun _ ↦ 1 / 5
  let w : ℝ → ℝ := fun _ ↦ 0
  have hp_ne : ∀ t ∈ Icc (0 : ℝ) 1, p t ≠ P₀ t := fun t _ ↦ by
    simp only [p, P₀, wadeWinWinPrice_def]
    norm_num
  let c₀ : ℝ := 4 / (5 * (1 - Real.exp (-(2 / 5 : ℝ))))
  let k : ℝ := 1 / (5 * (1 - Real.exp (-(1 / 5 : ℝ))))
  have hc₀_pos : 0 < c₀ := by
    have hexp : Real.exp (-(2 / 5 : ℝ)) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    dsimp only [c₀]
    positivity
  have hk_den : 1 - Real.exp (-(1 / 5 : ℝ)) ≠ 0 := by
    have hexp : Real.exp (-(1 / 5 : ℝ)) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    linarith
  have hc₀_den : 1 - Real.exp (-(2 / 5 : ℝ)) ≠ 0 := by
    have hexp : Real.exp (-(2 / 5 : ℝ)) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    linarith
  let a_star : ℝ → ℝ := wadeOptimalDemand P₀ p α c₀
  let R_star : ℝ → ℝ := reservesExplicitSol α (a_star + w) 0 1
  let R_const : ℝ → ℝ := reservesExplicitSol α ((fun _ ↦ k) + w) 0 1
  have ha_star_cont : ContinuousOn a_star (Icc 0 1) :=
    continuousOn_wadeOptimalDemand continuousOn_const continuousOn_const continuousOn_const
      hp_ne c₀
  have hadm_star : Dynamics.IsPiecewiseAdmissibleProcess (wadeDynamics α w)
      (wadeCost P₀ p 2) univ 0 1 1 R_star a_star :=
    isPiecewiseAdmissibleProcess_of_continuousControl zero_le_one continuousOn_const
      continuousOn_const continuousOn_const continuousOn_const ha_star_cont fun _ _ ↦ trivial
  have hadm_const : Dynamics.IsPiecewiseAdmissibleProcess (wadeDynamics α w)
      (wadeCost P₀ p 2) univ 0 1 1 R_const (fun _ ↦ k) :=
    isPiecewiseAdmissibleProcess_of_continuousControl zero_le_one continuousOn_const
      continuousOn_const continuousOn_const continuousOn_const continuousOn_const
      fun _ _ ↦ trivial
  have hterm_star : R_star 1 = 0 := by
    have hivp := isReservesIVPOn_reservesExplicitSol_Icc (α := α) (v := a_star + w)
      continuousOn_const (ha_star_cont.add continuousOn_const) 1
    refine (reserves_endpoint_eq_iff_integral_const zero_le_one ha_star_cont
      continuousOn_const hivp).mpr ?_
    have hint : ∫ s in (0 : ℝ)..1, Real.exp (-(1 / 5 : ℝ) * s) * a_star s =
        (c₀ / 2) * ∫ s in (0 : ℝ)..1, Real.exp (-(2 / 5 : ℝ) * s) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      have heq : a_star s = c₀ * Real.exp (-(1 / 5 : ℝ) * s) / 2 := by
        rw [show a_star s = wadeOptimalDemand P₀ p α c₀ s from rfl, wadeOptimalDemand_const]
        simp only [p, P₀, wadeWinWinPrice_def]
        norm_num
      rw [heq, show (c₀ / 2) * Real.exp (-(2 / 5 : ℝ) * s) =
          Real.exp (-(1 / 5 : ℝ) * s) * (c₀ * Real.exp (-(1 / 5 : ℝ) * s) / 2) by
        rw [show -(2 / 5 : ℝ) * s = -(1 / 5 : ℝ) * s + -(1 / 5 : ℝ) * s by ring, Real.exp_add]
        ring]
    have hexp_int := integral_exp_const_mul_unit (-(2 / 5 : ℝ)) (by norm_num)
    simp only [mul_zero, intervalIntegral.integral_zero, sub_zero]
    rw [hint, hexp_int]
    dsimp only [c₀]
    field_simp [hc₀_den]
    norm_num
  have hterm_const : R_const 1 = 0 := by
    have hivp := isReservesIVPOn_reservesExplicitSol_Icc (α := α) (v := (fun _ ↦ k) + w)
      (t₀ := (0 : ℝ)) (T := (1 : ℝ)) continuousOn_const
      (continuousOn_const.add continuousOn_const) 1
    refine (reserves_endpoint_eq_iff_integral_const zero_le_one continuousOn_const
      continuousOn_const hivp).mpr ?_
    have hexp_int := integral_exp_const_mul_unit (-(1 / 5 : ℝ)) (by norm_num)
    simp only [mul_zero, intervalIntegral.integral_zero, sub_zero,
      intervalIntegral.integral_mul_const, hexp_int]
    dsimp only [k]
    field_simp [hk_den]
  have hopt : ∀ (R a : ℝ → ℝ),
      Dynamics.IsPiecewiseAdmissibleProcess (wadeDynamics α w) (wadeCost P₀ p 2)
        univ 0 1 1 R a →
      R 1 = 0 →
      Dynamics.bolzaCost (wadeCost P₀ p 2) (fun _ ↦ 0) 0 1 R_star a_star ≤
        Dynamics.bolzaCost (wadeCost P₀ p 2) (fun _ ↦ 0) 0 1 R a :=
    fun R a hadm hterm ↦ wade_fixedEndpoint_global_min zero_le_one continuousOn_const
      continuousOn_const continuousOn_const continuousOn_const hp_ne hterm_star hadm hterm
  have hstrict : Dynamics.bolzaCost (wadeCost P₀ p 2) (fun _ ↦ 0) 0 1 R_star a_star <
      Dynamics.bolzaCost (wadeCost P₀ p 2) (fun _ ↦ 0) 0 1 R_const (fun _ ↦ k) := by
    have hle := hopt R_const (fun _ ↦ k) hadm_const hterm_const
    refine lt_of_le_of_ne hle fun heq ↦ ?_
    have heq_pts := wade_fixedEndpoint_eq_of_bolzaCost_le zero_lt_one continuousOn_const
      continuousOn_const continuousOn_const continuousOn_const hp_ne hterm_star
      continuousOn_const hadm_const hterm_const heq.symm.le
    have h0 := (heq_pts 0 ⟨le_rfl, zero_le_one⟩).1
    have h1 := (heq_pts 1 ⟨zero_le_one, le_rfl⟩).1
    have ha01 : a_star 0 = a_star 1 := h0.symm.trans h1
    dsimp only [a_star, α, p, P₀] at ha01
    rw [wadeOptimalDemand_const, wadeOptimalDemand_const, wadeWinWinPrice_def] at ha01
    simp only [mul_zero, mul_one, Real.exp_zero] at ha01
    have hexp_ne : Real.exp (-(1 / 5 : ℝ)) ≠ 1 := ne_of_lt (Real.exp_lt_one_iff.mpr (by norm_num))
    have hc₀_ne : c₀ ≠ 0 := hc₀_pos.ne'
    have hden_ne : (2 * ((30 : ℝ) - 29) ^ 2) ≠ 0 := by norm_num
    have heq' : c₀ = c₀ * Real.exp (-(1 / 5 : ℝ)) := by
      have := congrArg (fun x ↦ x * (2 * ((30 : ℝ) - 29) ^ 2)) ha01
      simpa only [div_mul_cancel₀ _ hden_ne] using this
    have hexp1 : Real.exp (-(1 / 5 : ℝ)) = 1 := by
      calc Real.exp (-(1 / 5 : ℝ)) = c₀⁻¹ * (c₀ * Real.exp (-(1 / 5 : ℝ))) := by
            rw [← mul_assoc, inv_mul_cancel₀ hc₀_ne, one_mul]
        _ = c₀⁻¹ * c₀ := by rw [← heq']
        _ = 1 := inv_mul_cancel₀ hc₀_ne
    exact hexp_ne hexp1
  exact ⟨c₀, k, R_star, a_star, R_const, hc₀_pos, fun _ ↦ rfl, hadm_star, hterm_star,
    hadm_const, hterm_const, hopt, hstrict⟩

end OptimalControl

end Papers.arxiv_2211_13714
