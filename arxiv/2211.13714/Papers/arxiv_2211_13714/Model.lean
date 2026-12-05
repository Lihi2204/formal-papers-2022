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

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

import Mathlib.Analysis.Calculus.Deriv.Mul
import TauCeti.Analysis.ODE.ScalarLinear

/-!
# Wade Formula, World Oil Reserves Dynamics, and Benchmark Price ODE

Formalizes the foundational mathematical model of Pierre Mendy, Babacar M. Ndiaye, Diaraf Seck,
and Idrissa Ly, *The Wade Formula and the oil price fluctuation: An Optimal Control Theory
approach* (`arXiv:2211.13714`, `2022-11-24`):

- The Wade Formula conservation law `(p t - P₀ t) * q t = S t` (Section 2), with
  the constant win-win price `wadeWinWinPrice = 29` and time-varying benchmark `P₀`.
- The scalar inhomogeneous linear ODE `R'(t) = -v(t) + α(t) * R(t)` governing world oil reserves
  (Section 3), explicit integrating-factor solution, uniqueness on order-connected
  intervals, and exact endpoint-reachability integral equivalence.
- The generalized time-varying win-win price ODE `P₀'(t) = f (i t) - μ * P₀ t` with `P₀ t =
  i t + pr` (Section 5), explicit solution, compatibility criterion, and concrete
  witness.

## Main declarations

- `Papers.arxiv_2211_13714.wadeWinWinPrice`, `Papers.arxiv_2211_13714.wadeSuperProfit`,
  `Papers.arxiv_2211_13714.IsWadeConservationLaw`.
- `Papers.arxiv_2211_13714.reservesRHS`, `Papers.arxiv_2211_13714.IsReservesSolutionOn`,
  `Papers.arxiv_2211_13714.IsReservesIVPOn`, `Papers.arxiv_2211_13714.reservesExplicitSol`,
  `Papers.arxiv_2211_13714.reserves_eq_of_isReservesIVPOn`,
  `Papers.arxiv_2211_13714.isReservesIVPOn_reservesExplicitSol_Icc`,
  `Papers.arxiv_2211_13714.reserves_eq_reservesExplicitSol_Icc`,
  `Papers.arxiv_2211_13714.reservesExplicitSol_const_rate`,
  `Papers.arxiv_2211_13714.reserves_endpoint_eq_iff_integral`,
  `Papers.arxiv_2211_13714.reserves_endpoint_eq_iff_integral_const`.
- `Papers.arxiv_2211_13714.benchmarkPriceRHS`, `Papers.arxiv_2211_13714.IsBenchmarkPriceSystem`,
  `Papers.arxiv_2211_13714.benchmarkPriceSol`,
  `Papers.arxiv_2211_13714.benchmarkPrice_eq_of_hasDerivWithinAt_Icc`,
  `Papers.arxiv_2211_13714.hasDerivWithinAt_benchmarkPriceSol_Icc`,
  `Papers.arxiv_2211_13714.isBenchmarkPriceSystem_iff_investment_ode`,
  `Papers.arxiv_2211_13714.exists_benchmarkPriceSystem_witness`.

## Source correspondence

- `The_Wade_Formula_and_the_oil_price_fluctuation.tex`:
  - Section 2 (`\label{model}`, lines 61–71): Wade formula and conservation law.
  - Section 3 (`\label{modelres}`, lines 73–84): reserves ODE.
  - Section 5 (`\label{ccl}`, lines 252–256): time-varying win-win price ODE.

## Formalization Notes

None in this module; see `README.md#formalization-notes` for discrepancies in Section 3 and
Sections 3.1–3.2 formalized in `Papers/arxiv_2211_13714/Errata.lean`.
-/

@[expose] public section

open MeasureTheory Set

namespace Papers.arxiv_2211_13714

/-! ### 1. Wade Formula and Conservation Law -/

section WadeFormula

/-- The constant benchmark ("win-win") barrel price `P₀ = 29` in the Wade Formula. -/
def wadeWinWinPrice : ℝ := 29

/-- Definitional unfolding of `wadeWinWinPrice`. -/
theorem wadeWinWinPrice_def : wadeWinWinPrice = 29 := rfl

/-- Super-profit (or super-cost) at time `t` associated with benchmark price `P₀`, market price
`p`, and oil quantity `q`: `(p t - P₀ t) * q t`. -/
def wadeSuperProfit (P₀ p q : ℝ → ℝ) (t : ℝ) : ℝ :=
  (p t - P₀ t) * q t

/-- Function-level unfolding of `wadeSuperProfit`. -/
theorem wadeSuperProfit_def (P₀ p q : ℝ → ℝ) :
    wadeSuperProfit P₀ p q = fun t ↦ (p t - P₀ t) * q t :=
  rfl

/-- Pointwise evaluation of `wadeSuperProfit`. -/
@[simp, grind =]
theorem wadeSuperProfit_apply (P₀ p q : ℝ → ℝ) (t : ℝ) :
    wadeSuperProfit P₀ p q t = (p t - P₀ t) * q t :=
  rfl

/-- The Wade conservation law `(p t - P₀ t) * q t = S t` holds across every `t ∈ I`. -/
def IsWadeConservationLaw (P₀ p q S : ℝ → ℝ) (I : Set ℝ) : Prop :=
  ∀ t ∈ I, (p t - P₀ t) * q t = S t

/-- Definitional unfolding of `IsWadeConservationLaw`. -/
theorem isWadeConservationLaw_def (P₀ p q S : ℝ → ℝ) (I : Set ℝ) :
    IsWadeConservationLaw P₀ p q S I = (∀ t ∈ I, (p t - P₀ t) * q t = S t) :=
  rfl

/-- Unfolding equivalence for `IsWadeConservationLaw`. -/
@[simp, grind =]
theorem isWadeConservationLaw_iff {P₀ p q S : ℝ → ℝ} {I : Set ℝ} :
    IsWadeConservationLaw P₀ p q S I ↔ ∀ t ∈ I, (p t - P₀ t) * q t = S t :=
  Iff.rfl

/-- `wadeSuperProfit P₀ p q` automatically satisfies `IsWadeConservationLaw` on any domain `I`. -/
theorem isWadeConservationLaw_wadeSuperProfit (P₀ p q : ℝ → ℝ) (I : Set ℝ) :
    IsWadeConservationLaw P₀ p q (wadeSuperProfit P₀ p q) I :=
  fun _ _ ↦ rfl

/-- Conservation-law form `(p t - P₀ t) * q t - S t = 0` on `I`. -/
theorem isWadeConservationLaw_iff_sub_eq_zero {P₀ p q S : ℝ → ℝ} {I : Set ℝ} :
    IsWadeConservationLaw P₀ p q S I ↔ ∀ t ∈ I, (p t - P₀ t) * q t - S t = 0 := by
  simp only [isWadeConservationLaw_iff, sub_eq_zero]

/-- Vanishing of super-profit at `t` characterizes either benchmark price `p t = P₀ t` or zero
quantity `q t = 0`. -/
theorem wadeSuperProfit_eq_zero_iff {P₀ p q : ℝ → ℝ} {t : ℝ} :
    wadeSuperProfit P₀ p q t = 0 ↔ p t = P₀ t ∨ q t = 0 := by
  simp [wadeSuperProfit_apply, mul_eq_zero, sub_eq_zero]

/-- Additivity of `wadeSuperProfit` in the quantity variable. -/
theorem wadeSuperProfit_add_quantity (P₀ p q₁ q₂ : ℝ → ℝ) (t : ℝ) :
    wadeSuperProfit P₀ p (q₁ + q₂) t =
      wadeSuperProfit P₀ p q₁ t + wadeSuperProfit P₀ p q₂ t := by
  simp only [wadeSuperProfit_apply, Pi.add_apply]; ring

/-- Scalar homogeneity of `wadeSuperProfit` in the quantity variable. -/
theorem wadeSuperProfit_smul_quantity (P₀ p q : ℝ → ℝ) (c t : ℝ) :
    wadeSuperProfit P₀ p (c • q) t = c * wadeSuperProfit P₀ p q t := by
  simp only [wadeSuperProfit_apply, Pi.smul_apply, smul_eq_mul]; ring

end WadeFormula

/-! ### 2. World Oil Reserves ODE and Integrating Factor -/

section ReservesODE

/-- Right-hand side `-v t + α t * R` of the reserves ODE `R'(t) = -v(t) + α(t) R(t)`. -/
def reservesRHS (α v : ℝ → ℝ) (t R : ℝ) : ℝ :=
  -v t + α t * R

/-- Function-level unfolding of `reservesRHS`. -/
theorem reservesRHS_def (α v : ℝ → ℝ) :
    reservesRHS α v = fun t R ↦ -v t + α t * R :=
  rfl

/-- Pointwise evaluation of `reservesRHS`. -/
@[simp, grind =]
theorem reservesRHS_apply (α v : ℝ → ℝ) (t R : ℝ) :
    reservesRHS α v t R = -v t + α t * R :=
  rfl

/-- `R` solves the world oil reserves ODE `R'(t) = -v(t) + α(t) R(t)` within `I`. -/
def IsReservesSolutionOn (α v R : ℝ → ℝ) (I : Set ℝ) : Prop :=
  ∀ t ∈ I, HasDerivWithinAt R (reservesRHS α v t (R t)) I t

/-- Definitional unfolding of `IsReservesSolutionOn`. -/
theorem isReservesSolutionOn_def (α v R : ℝ → ℝ) (I : Set ℝ) :
    IsReservesSolutionOn α v R I =
      (∀ t ∈ I, HasDerivWithinAt R (reservesRHS α v t (R t)) I t) :=
  rfl

/-- Unfolding equivalence for `IsReservesSolutionOn`. -/
@[simp, grind =]
theorem isReservesSolutionOn_iff {α v R : ℝ → ℝ} {I : Set ℝ} :
    IsReservesSolutionOn α v R I ↔
      ∀ t ∈ I, HasDerivWithinAt R (reservesRHS α v t (R t)) I t :=
  Iff.rfl

/-- `R` solves the reserves initial-value problem on `I` with `R t₀ = Q`. -/
def IsReservesIVPOn (α v R : ℝ → ℝ) (I : Set ℝ) (t₀ Q : ℝ) : Prop :=
  IsReservesSolutionOn α v R I ∧ R t₀ = Q

/-- Definitional unfolding of `IsReservesIVPOn`. -/
theorem isReservesIVPOn_def (α v R : ℝ → ℝ) (I : Set ℝ) (t₀ Q : ℝ) :
    IsReservesIVPOn α v R I t₀ Q = (IsReservesSolutionOn α v R I ∧ R t₀ = Q) :=
  rfl

/-- Unfolding equivalence for `IsReservesIVPOn`. -/
@[simp, grind =]
theorem isReservesIVPOn_iff {α v R : ℝ → ℝ} {I : Set ℝ} {t₀ Q : ℝ} :
    IsReservesIVPOn α v R I t₀ Q ↔ IsReservesSolutionOn α v R I ∧ R t₀ = Q :=
  Iff.rfl

/-- Explicit integrating-factor solution of `R'(t) = -v(t) + α(t) R(t)` with `R(t₀) = Q`. -/
noncomputable def reservesExplicitSol (α v : ℝ → ℝ) (t₀ Q t : ℝ) : ℝ :=
  Real.exp (∫ u in t₀..t, α u) *
    (Q - ∫ s in t₀..t, Real.exp (-(∫ u in t₀..s, α u)) * v s)

/-- Function-level unfolding of `reservesExplicitSol`. -/
theorem reservesExplicitSol_def (α v : ℝ → ℝ) (t₀ Q : ℝ) :
    reservesExplicitSol α v t₀ Q = fun t ↦
      Real.exp (∫ u in t₀..t, α u) *
        (Q - ∫ s in t₀..t, Real.exp (-(∫ u in t₀..s, α u)) * v s) :=
  rfl

/-- Pointwise evaluation of `reservesExplicitSol`. -/
@[simp, grind =]
theorem reservesExplicitSol_apply (α v : ℝ → ℝ) (t₀ Q t : ℝ) :
    reservesExplicitSol α v t₀ Q t =
      Real.exp (∫ u in t₀..t, α u) *
        (Q - ∫ s in t₀..t, Real.exp (-(∫ u in t₀..s, α u)) * v s) :=
  rfl

/-- At the initial time `t₀`, `reservesExplicitSol` equals `Q`. -/
theorem reservesExplicitSol_self (α v : ℝ → ℝ) (t₀ Q : ℝ) :
    reservesExplicitSol α v t₀ Q t₀ = Q := by
  simp [reservesExplicitSol_apply]

/-- Uniqueness of solutions to the reserves initial-value problem on any order-connected set `I`
where `α` is continuous. -/
theorem reserves_eq_of_isReservesIVPOn {α v R₁ R₂ : ℝ → ℝ} {I : Set ℝ} (hIc : I.OrdConnected)
    (hα : ContinuousOn α I) {t₀ Q : ℝ} (ht₀ : t₀ ∈ I)
    (hR₁ : IsReservesIVPOn α v R₁ I t₀ Q) (hR₂ : IsReservesIVPOn α v R₂ I t₀ Q) :
    ∀ t ∈ I, R₁ t = R₂ t := by
  have hdiff : ∀ u ∈ I, HasDerivWithinAt (fun s ↦ R₁ s - R₂ s) (α u • (R₁ u - R₂ u)) I u := by
    intro u hu
    have hd := (hR₁.1 u hu).sub (hR₂.1 u hu)
    refine hd.congr_deriv ?_
    simp only [reservesRHS_apply, smul_eq_mul]; ring
  intro t ht
  have hsol := TauCeti.eq_exp_integral_smul_of_hasDerivWithinAt_smul hIc hα hdiff ht₀ ht
  have hinit : R₁ t₀ - R₂ t₀ = 0 := sub_eq_zero.mpr (hR₁.2.trans hR₂.2.symm)
  rw [hinit, smul_zero] at hsol
  exact sub_eq_zero.mp hsol

private lemma hasDerivWithinAt_primitive_Icc {f : ℝ → ℝ} {a b : ℝ}
    (hf : ContinuousOn f (Icc a b)) {t : ℝ} (ht : t ∈ Icc a b) :
    HasDerivWithinAt (fun x ↦ ∫ s in a..x, f s) (f t) (Icc a b) t := by
  have : Fact (t ∈ Icc a b) := ⟨ht⟩
  exact intervalIntegral.integral_hasDerivWithinAt_right
    ((hf.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1)
    (hf.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t) (hf t ht)

/-- On `[t₀, T]`, for continuous `α` and `v`, `reservesExplicitSol α v t₀ Q` solves
the reserves initial-value problem `R'(t) = -v(t) + α(t) R(t)` with `R(t₀) = Q`. -/
theorem isReservesIVPOn_reservesExplicitSol_Icc {α v : ℝ → ℝ} {t₀ T : ℝ}
    (hα : ContinuousOn α (Icc t₀ T)) (hv : ContinuousOn v (Icc t₀ T)) (Q : ℝ) :
    IsReservesIVPOn α v (reservesExplicitSol α v t₀ Q) (Icc t₀ T) t₀ Q := by
  refine ⟨fun t ht ↦ ?_, reservesExplicitSol_self α v t₀ Q⟩
  let A : ℝ → ℝ := fun x ↦ ∫ u in t₀..x, α u
  have hA_deriv : ∀ x ∈ Icc t₀ T, HasDerivWithinAt A (α x) (Icc t₀ T) x :=
    fun x hx ↦ hasDerivWithinAt_primitive_Icc hα hx
  have hA_cont : ContinuousOn A (Icc t₀ T) :=
    fun x hx ↦ (hA_deriv x hx).continuousWithinAt
  let g : ℝ → ℝ := fun s ↦ Real.exp (-A s) * v s
  have hg_cont : ContinuousOn g (Icc t₀ T) :=
    (Real.continuous_exp.comp_continuousOn hA_cont.neg).mul hv
  have hB_deriv : HasDerivWithinAt (fun x ↦ ∫ s in t₀..x, g s) (g t) (Icc t₀ T) t :=
    hasDerivWithinAt_primitive_Icc hg_cont ht
  have hexp_deriv : HasDerivWithinAt (fun x ↦ Real.exp (A x)) (Real.exp (A t) * α t)
      (Icc t₀ T) t := by
    simpa only [mul_comm] using (hA_deriv t ht).exp
  have hmul := hexp_deriv.mul ((hasDerivWithinAt_const t (Icc t₀ T) Q).sub hB_deriv)
  refine hmul.congr_deriv ?_
  have hcancel : Real.exp (A t) * Real.exp (-A t) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  simp only [reservesRHS_apply, reservesExplicitSol_apply, Pi.sub_apply, zero_sub, A, g]
  linear_combination -v t * hcancel

/-- On `[t₀, T]` (`t₀ ≤ T`), every solution to the reserves initial-value problem coincides
pointwise with `reservesExplicitSol α v t₀ Q`. -/
theorem reserves_eq_reservesExplicitSol_Icc {α v R : ℝ → ℝ} {t₀ T Q : ℝ} (ht₀T : t₀ ≤ T)
    (hα : ContinuousOn α (Icc t₀ T)) (hv : ContinuousOn v (Icc t₀ T))
    (hR : IsReservesIVPOn α v R (Icc t₀ T) t₀ Q) :
    ∀ t ∈ Icc t₀ T, R t = reservesExplicitSol α v t₀ Q t :=
  reserves_eq_of_isReservesIVPOn ordConnected_Icc hα (left_mem_Icc.mpr ht₀T) hR
    (isReservesIVPOn_reservesExplicitSol_Icc hα hv Q)

/-- Specialization of `reservesExplicitSol` for a constant rate `α₀`:
`exp (α₀ * (t - t₀)) * Q - ∫ s in t₀..t, exp (α₀ * (t - s)) * v s`. -/
theorem reservesExplicitSol_const_rate (α₀ : ℝ) (v : ℝ → ℝ) (t₀ Q t : ℝ) :
    reservesExplicitSol (fun _ ↦ α₀) v t₀ Q t =
      Real.exp (α₀ * (t - t₀)) * Q - ∫ s in t₀..t, Real.exp (α₀ * (t - s)) * v s := by
  simp only [reservesExplicitSol_apply, intervalIntegral.integral_const, smul_eq_mul,
    mul_comm _ α₀]
  have heq : ∀ s : ℝ, Real.exp (α₀ * (t - t₀)) * (Real.exp (-(α₀ * (s - t₀))) * v s) =
      Real.exp (α₀ * (t - s)) * v s := fun s ↦ by
    rw [← mul_assoc, ← Real.exp_add]
    congr 2
    ring
  have hint : IntervalIntegrable (fun s : ℝ ↦ Real.exp (-(α₀ * (s - t₀))) * v s) volume t₀ t ↔
      IntervalIntegrable (fun s : ℝ ↦ Real.exp (α₀ * (t - s)) * v s) volume t₀ t := by
    constructor
    · intro h
      exact (h.const_mul (Real.exp (α₀ * (t - t₀)))).congr fun s _ ↦ heq s
    · intro h
      have h' := h.const_mul (Real.exp (-(α₀ * (t - t₀))))
      refine h'.congr fun s _ ↦ ?_
      rw [← mul_assoc, ← Real.exp_add]
      congr 2
      ring
  by_cases hvi : IntervalIntegrable (fun s : ℝ ↦ Real.exp (-(α₀ * (s - t₀))) * v s) volume t₀ t
  · have hmul : Real.exp (α₀ * (t - t₀)) *
        ∫ s in t₀..t, Real.exp (-(α₀ * (s - t₀))) * v s =
        ∫ s in t₀..t, Real.exp (α₀ * (t - s)) * v s := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun s _ ↦ heq s
    linarith [mul_sub (Real.exp (α₀ * (t - t₀))) Q
      (∫ s in t₀..t, Real.exp (-(α₀ * (s - t₀))) * v s)]
  · have hvi2 : ¬ IntervalIntegrable (fun s : ℝ ↦ Real.exp (α₀ * (t - s)) * v s) volume t₀ t :=
      fun h ↦ hvi (hint.mpr h)
    rw [intervalIntegral.integral_undef hvi, intervalIntegral.integral_undef hvi2, sub_zero,
      sub_zero]

/-- Exact endpoint-reachability integral equivalence for the reserves ODE with demand
`v = a + w` on `[t₀, T]`: `R T = R_T` if and only if the weighted demand integral of `a` equals
`Q - exp (-∫_{t₀}^T α) * R_T - ∫_{t₀}^T exp (-∫_{t₀}^s α) * w(s) ds`. -/
theorem reserves_endpoint_eq_iff_integral {α a w R : ℝ → ℝ} {t₀ T Q R_T : ℝ} (ht₀T : t₀ ≤ T)
    (hα : ContinuousOn α (Icc t₀ T)) (ha : ContinuousOn a (Icc t₀ T))
    (hw : ContinuousOn w (Icc t₀ T)) (hR : IsReservesIVPOn α (a + w) R (Icc t₀ T) t₀ Q) :
    R T = R_T ↔
      ∫ s in t₀..T, Real.exp (-(∫ u in t₀..s, α u)) * a s =
        Q - Real.exp (-(∫ u in t₀..T, α u)) * R_T -
          ∫ s in t₀..T, Real.exp (-(∫ u in t₀..s, α u)) * w s := by
  have hRT := reserves_eq_reservesExplicitSol_Icc ht₀T hα (ha.add hw) hR T (right_mem_Icc.mpr ht₀T)
  let A : ℝ → ℝ := fun x ↦ ∫ u in t₀..x, α u
  have hA_cont : ContinuousOn A (Icc t₀ T) := fun x hx ↦
    (hasDerivWithinAt_primitive_Icc hα hx).continuousWithinAt
  have he_cont : ContinuousOn (fun s ↦ Real.exp (-A s)) (Icc t₀ T) :=
    Real.continuous_exp.comp_continuousOn hA_cont.neg
  have hint_a : IntervalIntegrable (fun s ↦ Real.exp (-A s) * a s) volume t₀ T :=
    (he_cont.mul ha).intervalIntegrable_of_Icc ht₀T
  have hint_w : IntervalIntegrable (fun s ↦ Real.exp (-A s) * w s) volume t₀ T :=
    (he_cont.mul hw).intervalIntegrable_of_Icc ht₀T
  have hsplit : (∫ s in t₀..T, Real.exp (-A s) * (a + w) s) =
      (∫ s in t₀..T, Real.exp (-A s) * a s) + ∫ s in t₀..T, Real.exp (-A s) * w s := by
    rw [← intervalIntegral.integral_add hint_a hint_w]
    exact intervalIntegral.integral_congr fun s _ ↦ by simp only [Pi.add_apply]; ring
  rw [hRT, reservesExplicitSol_apply]
  change Real.exp (A T) * (Q - ∫ s in t₀..T, Real.exp (-A s) * (a + w) s) = R_T ↔ _
  rw [hsplit]
  constructor
  · intro h
    have h1 := congrArg (fun x ↦ Real.exp (-A T) * x) h
    have hcancel : Real.exp (-A T) * Real.exp (A T) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    rw [← mul_assoc, hcancel, one_mul] at h1
    linarith
  · intro h
    have h1 : Q - ((∫ s in t₀..T, Real.exp (-A s) * a s) +
        ∫ s in t₀..T, Real.exp (-A s) * w s) = Real.exp (-A T) * R_T := by linarith
    rw [h1, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]

/-- Constant-rate specialization of `reserves_endpoint_eq_iff_integral` on `[0, T]`. -/
theorem reserves_endpoint_eq_iff_integral_const {α₀ : ℝ} {a w R : ℝ → ℝ} {T Q R_T : ℝ}
    (hT : 0 ≤ T) (ha : ContinuousOn a (Icc 0 T)) (hw : ContinuousOn w (Icc 0 T))
    (hR : IsReservesIVPOn (fun _ ↦ α₀) (a + w) R (Icc 0 T) 0 Q) :
    R T = R_T ↔
      ∫ s in (0 : ℝ)..T, Real.exp (-α₀ * s) * a s =
        Q - Real.exp (-α₀ * T) * R_T - ∫ s in (0 : ℝ)..T, Real.exp (-α₀ * s) * w s := by
  have heq := reserves_endpoint_eq_iff_integral (R_T := R_T) hT continuousOn_const ha hw hR
  simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm _ α₀, neg_mul]
    using heq

end ReservesODE

/-! ### 3. Generalized Time-Varying Benchmark Price ODE (Section 5) -/

section BenchmarkPriceODE

/-- Right-hand side `f (i t) - μ * P₀` of the Section 5 benchmark price ODE
`P₀'(t) = f(i(t)) - μ P₀(t)`. -/
def benchmarkPriceRHS (f i : ℝ → ℝ) (μ : ℝ) (t P₀ : ℝ) : ℝ :=
  f (i t) - μ * P₀

/-- Function-level unfolding of `benchmarkPriceRHS`. -/
theorem benchmarkPriceRHS_def (f i : ℝ → ℝ) (μ : ℝ) :
    benchmarkPriceRHS f i μ = fun t P₀ ↦ f (i t) - μ * P₀ :=
  rfl

/-- Pointwise evaluation of `benchmarkPriceRHS`. -/
@[simp, grind =]
theorem benchmarkPriceRHS_apply (f i : ℝ → ℝ) (μ : ℝ) (t P₀ : ℝ) :
    benchmarkPriceRHS f i μ t P₀ = f (i t) - μ * P₀ :=
  rfl

/-- Compatibility system `P₀'(t) = f(i(t)) - μ P₀(t)` and `P₀(t) = i(t) + pr` on `I`. -/
def IsBenchmarkPriceSystem (f i P₀ : ℝ → ℝ) (μ pr : ℝ) (I : Set ℝ) : Prop :=
  (∀ t ∈ I, HasDerivWithinAt P₀ (benchmarkPriceRHS f i μ t (P₀ t)) I t) ∧
    ∀ t ∈ I, P₀ t = i t + pr

/-- Definitional unfolding of `IsBenchmarkPriceSystem`. -/
theorem isBenchmarkPriceSystem_def (f i P₀ : ℝ → ℝ) (μ pr : ℝ) (I : Set ℝ) :
    IsBenchmarkPriceSystem f i P₀ μ pr I =
      ((∀ t ∈ I, HasDerivWithinAt P₀ (benchmarkPriceRHS f i μ t (P₀ t)) I t) ∧
        ∀ t ∈ I, P₀ t = i t + pr) :=
  rfl

/-- Unfolding equivalence for `IsBenchmarkPriceSystem`. -/
@[simp, grind =]
theorem isBenchmarkPriceSystem_iff {f i P₀ : ℝ → ℝ} {μ pr : ℝ} {I : Set ℝ} :
    IsBenchmarkPriceSystem f i P₀ μ pr I ↔
      (∀ t ∈ I, HasDerivWithinAt P₀ (benchmarkPriceRHS f i μ t (P₀ t)) I t) ∧
        ∀ t ∈ I, P₀ t = i t + pr :=
  Iff.rfl

/-- Explicit solution of `P₀'(t) = f(i(t)) - μ P₀(t)` with `P₀(t₀) = P₀_init`. -/
noncomputable def benchmarkPriceSol (f i : ℝ → ℝ) (μ P₀_init t₀ t : ℝ) : ℝ :=
  Real.exp (-μ * (t - t₀)) * P₀_init +
    ∫ s in t₀..t, Real.exp (-μ * (t - s)) * f (i s)

/-- Function-level unfolding of `benchmarkPriceSol`. -/
theorem benchmarkPriceSol_def (f i : ℝ → ℝ) (μ P₀_init t₀ : ℝ) :
    benchmarkPriceSol f i μ P₀_init t₀ = fun t ↦
      Real.exp (-μ * (t - t₀)) * P₀_init +
        ∫ s in t₀..t, Real.exp (-μ * (t - s)) * f (i s) :=
  rfl

/-- Pointwise evaluation of `benchmarkPriceSol`. -/
@[simp, grind =]
theorem benchmarkPriceSol_apply (f i : ℝ → ℝ) (μ P₀_init t₀ t : ℝ) :
    benchmarkPriceSol f i μ P₀_init t₀ t =
      Real.exp (-μ * (t - t₀)) * P₀_init +
        ∫ s in t₀..t, Real.exp (-μ * (t - s)) * f (i s) :=
  rfl

/-- At `t₀`, `benchmarkPriceSol` evaluates to `P₀_init`. -/
theorem benchmarkPriceSol_self (f i : ℝ → ℝ) (μ P₀_init t₀ : ℝ) :
    benchmarkPriceSol f i μ P₀_init t₀ t₀ = P₀_init := by
  simp [benchmarkPriceSol_apply]

/-- Uniqueness for the generalized benchmark price ODE on `[t₀, T]`. -/
theorem benchmarkPrice_eq_of_hasDerivWithinAt_Icc {f i P₁ P₂ : ℝ → ℝ} {μ t₀ T P₀_init : ℝ}
    (ht₀T : t₀ ≤ T)
    (hP₁ : ∀ t ∈ Icc t₀ T, HasDerivWithinAt P₁ (benchmarkPriceRHS f i μ t (P₁ t)) (Icc t₀ T) t)
    (hP₂ : ∀ t ∈ Icc t₀ T, HasDerivWithinAt P₂ (benchmarkPriceRHS f i μ t (P₂ t)) (Icc t₀ T) t)
    (h₁₀ : P₁ t₀ = P₀_init) (h₂₀ : P₂ t₀ = P₀_init) :
    ∀ t ∈ Icc t₀ T, P₁ t = P₂ t := by
  refine reserves_eq_of_isReservesIVPOn (α := fun _ ↦ -μ) (v := fun t ↦ -f (i t))
    ordConnected_Icc continuousOn_const (left_mem_Icc.mpr ht₀T) ⟨fun t ht ↦ ?_, h₁₀⟩
    ⟨fun t ht ↦ ?_, h₂₀⟩
  · exact (hP₁ t ht).congr_deriv (by simp only [reservesRHS_apply, benchmarkPriceRHS_apply]; ring)
  · exact (hP₂ t ht).congr_deriv (by simp only [reservesRHS_apply, benchmarkPriceRHS_apply]; ring)

/-- On `[t₀, T]`, for `f ∘ i` continuous on `[t₀, T]`, `benchmarkPriceSol` solves the benchmark
price ODE with initial value `P₀_init`. -/
theorem hasDerivWithinAt_benchmarkPriceSol_Icc {f i : ℝ → ℝ} {μ P₀_init t₀ T : ℝ}
    (hfi : ContinuousOn (fun t ↦ f (i t)) (Icc t₀ T)) :
    ∀ t ∈ Icc t₀ T, HasDerivWithinAt (benchmarkPriceSol f i μ P₀_init t₀)
      (benchmarkPriceRHS f i μ t (benchmarkPriceSol f i μ P₀_init t₀ t)) (Icc t₀ T) t := by
  have hivp := isReservesIVPOn_reservesExplicitSol_Icc (α := fun _ ↦ -μ)
    (v := fun t ↦ -f (i t)) continuousOn_const hfi.neg P₀_init
  intro t ht
  have heq : (fun s ↦ reservesExplicitSol (fun _ ↦ -μ) (fun u ↦ -f (i u)) t₀ P₀_init s) =
      benchmarkPriceSol f i μ P₀_init t₀ := by
    ext s
    rw [reservesExplicitSol_const_rate, benchmarkPriceSol_apply, sub_eq_add_neg,
      ← intervalIntegral.integral_neg]
    simp only [neg_mul, mul_neg, neg_neg]
  rw [← heq]
  exact (hivp.1 t ht).congr_deriv (by simp only [reservesRHS_apply, benchmarkPriceRHS_apply]; ring)

/-- Compatibility of `P₀(t) = i(t) + pr` with `P₀'(t) = f(i(t)) - μ P₀(t)` on `I` is equivalent
to `i` solving `i'(t) = f(i(t)) - μ (i(t) + pr)` and `P₀ = i + pr` on `I`. -/
theorem isBenchmarkPriceSystem_iff_investment_ode {f i P₀ : ℝ → ℝ} {μ pr : ℝ} {I : Set ℝ} :
    IsBenchmarkPriceSystem f i P₀ μ pr I ↔
      (∀ t ∈ I, HasDerivWithinAt i (f (i t) - μ * (i t + pr)) I t) ∧
        ∀ t ∈ I, P₀ t = i t + pr := by
  constructor
  · rintro ⟨hP, hEq⟩
    refine ⟨fun t ht ↦ ?_, hEq⟩
    have hPi : HasDerivWithinAt (fun s ↦ P₀ s - pr) (f (i t) - μ * P₀ t) I t :=
      (hP t ht).sub_const pr
    rw [hEq t ht] at hPi
    exact hPi.congr (fun s hs ↦ by rw [hEq s hs]; ring) (by rw [hEq t ht]; ring)
  · rintro ⟨hi, hEq⟩
    refine ⟨fun t ht ↦ ?_, hEq⟩
    have hi' : HasDerivWithinAt (fun s ↦ i s + pr) (f (i t) - μ * (i t + pr)) I t :=
      (hi t ht).add_const pr
    rw [← hEq t ht] at hi'
    exact hi'.congr (fun s hs ↦ hEq s hs) (hEq t ht)

/-- Concrete nontrivial Section 5 witness with `μ = 1 / 2 ∈ [0, 1)`, `pr = 1`, non-constant
investment `i(t) = 29 - Real.exp (-t / 2)`, constant `f(x) = 15`, and time-varying win-win
price `P₀(t) = 30 - Real.exp (-t / 2)`. -/
theorem exists_benchmarkPriceSystem_witness :
    ∃ (f i P₀ : ℝ → ℝ) (μ pr : ℝ),
      μ ∈ Ico (0 : ℝ) 1 ∧ 0 < pr ∧
      IsBenchmarkPriceSystem f i P₀ μ pr univ ∧
      P₀ 0 ≠ P₀ 1 := by
  let f : ℝ → ℝ := fun _ ↦ 15
  let i : ℝ → ℝ := fun t ↦ 29 - Real.exp (-t / 2)
  let P₀ : ℝ → ℝ := fun t ↦ 30 - Real.exp (-t / 2)
  refine ⟨f, i, P₀, 1 / 2, 1, ⟨by norm_num, by norm_num⟩, by norm_num, ⟨fun t _ ↦ ?_, ?_⟩, ?_⟩
  · have hd : HasDerivAt P₀ ((1 / 2 : ℝ) * Real.exp (-t / 2)) t := by
      have harg : HasDerivAt (fun s : ℝ ↦ -s / 2) (-(1 / 2 : ℝ)) t := by
        simpa [div_eq_mul_inv] using (hasDerivAt_id t).neg.div_const (2 : ℝ)
      have hexp := harg.exp
      exact (((hasDerivAt_const t (30 : ℝ)).sub hexp).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun s ↦ by simp [P₀, neg_div])).congr_deriv (by ring)
    refine (hd.congr_deriv ?_).hasDerivWithinAt
    simp only [benchmarkPriceRHS_apply, f, P₀]
    ring
  · intro t _
    dsimp [P₀, i]
    ring
  · simp only [P₀, neg_zero, zero_div, Real.exp_zero, ne_eq, sub_right_inj]
    exact ne_of_gt (Real.exp_lt_one_iff.mpr (by norm_num))

end BenchmarkPriceODE

end Papers.arxiv_2211_13714
