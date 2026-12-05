module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicoleta Bîlă, "On a Side Condition for
   Wronskian-Involving Differential Equations", arXiv:2206.05673 (v2),
   https://arxiv.org/abs/2206.05673. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2206_05673.SideConditionODE

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Convex.Topology
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Order-Reduction Integration Method for Trace-Free Third-Order ODEs

Formalization of Section 2.3 (`arXiv:2206.05673v2`) on the four-step order-reduction integration
method constructing a fundamental solution triple of `u''' + γ₀(t; δ) u' + δ u = 0` from a known
solution `x₀`, verified under standard Lean axioms.

## Main declarations

* `recoveredGamma`, `recoveredGamma_spec`, `eq_recoveredGamma_of_solvesTraceFree`: recovery of the
  coefficient `γ₀(t; δ) = -(x₀'''(t) + δ x₀(t)) / x₀'(t)` from a known solution `x₀`.
* `orderReduction_ode_identity`, `orderReduction_secondOrder_iff_of_solves`,
  `orderReduction_secondOrder_iff`: reduction of `u''' + γ u' + δ u = 0` under `u(t) = x₀(t) W(t)`
  (`W' = w`) to the homogeneous linear second-order ODE
  `x₀ w'' + 3 x₀' w' + (3 x₀'' + γ x₀) w = 0`.
* `orderReductionTriple`, `wronskian3_orderReduction`, `orderReduction_fundamentalTriple_of_solves`,
  `orderReduction_fundamentalTriple`, `linearIndependent_orderReductionTriple`,
  `orderReduction_fundamentalTriple_integral`: construction of the fundamental solution triple
  `(x₀, x₀ ∫ w₁, x₀ ∫ w₂)`, its Wronskian `x₀³ W(w₁, w₂)`, Wronskian nonvanishing, and linear
  independence.

## Source correspondence

* `NBila_v2.tex` (`arXiv:2206.05673v2`, Section 2.3, ):
  * Step 1: `recoveredGamma`, `recoveredGamma_spec`, `eq_recoveredGamma_of_solvesTraceFree`.
  * Step 2: `orderReduction_ode_identity`,
    `orderReduction_secondOrder_iff_of_solves`, `orderReduction_secondOrder_iff`.
  * Steps 3–4: `orderReductionTriple`, `wronskian3_orderReduction`,
    `orderReduction_fundamentalTriple_of_solves`, `orderReduction_fundamentalTriple`,
    `linearIndependent_orderReductionTriple`, `orderReduction_fundamentalTriple_integral`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set
open scoped ContDiff Topology

namespace Papers.arxiv_2206_05673

section OrderReduction

private lemma iteratedDeriv_two_eq_ord (u : ℝ → ℝ) (t : ℝ) :
    deriv (deriv u) t = iteratedDeriv 2 u t := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]

private lemma hasDerivAt_zero_of_contDiffAt1_ord {u : ℝ → ℝ} {t : ℝ} (hu : ContDiffAt ℝ 1 u t) :
    HasDerivAt u (deriv u t) t :=
  (hu.differentiableAt one_ne_zero).hasDerivAt

private lemma hasDerivAt_deriv_of_contDiffAt2_ord {u : ℝ → ℝ} {t : ℝ} (hu : ContDiffAt ℝ 2 u t) :
    HasDerivAt (deriv u) (iteratedDeriv 2 u t) t := by
  have hcd2 : ContDiffAt ℝ ((1 + 1 : ℕ) : WithTop ℕ∞) u t := hu
  have hcd1 : ContDiffAt ℝ (1 : ℕ) (deriv u) t := by
    simpa using hcd2.derivWithin (m := (1 : ℕ)) (by norm_cast)
  rw [← iteratedDeriv_two_eq_ord]
  exact (hcd1.differentiableAt one_ne_zero).hasDerivAt

private lemma hasDerivAt_iteratedDeriv2_of_contDiffAt3_ord {u : ℝ → ℝ} {t : ℝ}
    (hu : ContDiffAt ℝ 3 u t) :
    HasDerivAt (iteratedDeriv 2 u) (iteratedDeriv 3 u t) t := by
  have hdiff2 : DifferentiableAt ℝ (iteratedDeriv 2 u) t := by
    rw [iteratedDeriv_eq_equiv_comp]
    exact (ContinuousMultilinearMap.piFieldEquiv ℝ (Fin 2) ℝ).symm.differentiableAt.comp _
      (hu.differentiableAt_iteratedFDeriv (by norm_num))
  have hd := hdiff2.hasDerivAt
  rwa [← iteratedDeriv_succ] at hd

private lemma solvesThirdOrderLinearODE_zero_of_traceFree_ord {γ : ℝ → ℝ} {δ : ℝ}
    {u : ℝ → ℝ} {I : Set ℝ} (hsol : SolvesTraceFreeThirdOrderODE γ δ u I) :
    SolvesThirdOrderLinearODE (fun _ ↦ 0) γ δ u I := fun t ht ↦ by
  simpa using hsol t ht

/-- Recovered coefficient `γ₀(t; δ) = -(x₀'''(t) + δ x₀(t)) / x₀'(t)` from a known solution `x₀`
of `u''' + γ(t) u' + δ u = 0`. -/
noncomputable def recoveredGamma (x₀ : ℝ → ℝ) (δ : ℝ) (t : ℝ) : ℝ :=
  -(iteratedDeriv 3 x₀ t + δ * x₀ t) / deriv x₀ t

theorem recoveredGamma_def (x₀ : ℝ → ℝ) (δ : ℝ) (t : ℝ) :
    recoveredGamma x₀ δ t = -(iteratedDeriv 3 x₀ t + δ * x₀ t) / deriv x₀ t :=
  rfl

@[simp, grind =] theorem recoveredGamma_apply (x₀ : ℝ → ℝ) (δ : ℝ) (t : ℝ) :
    recoveredGamma x₀ δ t = -(iteratedDeriv 3 x₀ t + δ * x₀ t) / deriv x₀ t :=
  rfl

/-- Whenever `x₀'(t) ≠ 0` on `I`, `x₀` solves `u''' + recoveredGamma x₀ δ t * u' + δ u = 0` on `I`.
-/
theorem recoveredGamma_spec {x₀ : ℝ → ℝ} {δ : ℝ} {I : Set ℝ}
    (hderiv : ∀ t ∈ I, deriv x₀ t ≠ 0) :
    SolvesTraceFreeThirdOrderODE (recoveredGamma x₀ δ) δ x₀ I := by
  intro t ht
  rw [recoveredGamma_def]
  field_simp [hderiv t ht]
  ring

/-- Uniqueness of `recoveredGamma`: if `x₀` solves `u''' + γ(t) u' + δ u = 0` on `I` and
`x₀'(t) ≠ 0` on `I`, then `γ(t) = recoveredGamma x₀ δ t` on `I`. -/
theorem eq_recoveredGamma_of_solvesTraceFree {γ x₀ : ℝ → ℝ} {δ : ℝ} {I : Set ℝ}
    (hsol : SolvesTraceFreeThirdOrderODE γ δ x₀ I) (hderiv : ∀ t ∈ I, deriv x₀ t ≠ 0) :
    ∀ t ∈ I, γ t = recoveredGamma x₀ δ t := by
  intro t ht
  rw [recoveredGamma_def]
  have h1 : iteratedDeriv 3 x₀ t + γ t * deriv x₀ t + δ * x₀ t = 0 := hsol t ht
  field_simp [hderiv t ht]
  linarith

private lemma orderReduction_derivs2 {I : Set ℝ} (hI : IsOpen I) {x₀ w Y : ℝ → ℝ}
    (hx₀ : ContDiffOn ℝ 2 x₀ I) (hw : ContDiffOn ℝ 1 w I)
    (hY : ∀ t ∈ I, HasDerivAt Y (w t) t) {t : ℝ} (ht : t ∈ I) :
    deriv (fun s ↦ x₀ s * Y s) t = deriv x₀ t * Y t + x₀ t * w t ∧
    iteratedDeriv 2 (fun s ↦ x₀ s * Y s) t =
      iteratedDeriv 2 x₀ t * Y t + 2 * deriv x₀ t * w t + x₀ t * deriv w t := by
  let u : ℝ → ℝ := fun s ↦ x₀ s * Y s
  have hx0_d0 : ∀ s ∈ I, HasDerivAt x₀ (deriv x₀ s) s := fun s hs ↦
    hasDerivAt_zero_of_contDiffAt1_ord ((hx₀.contDiffAt (hI.mem_nhds hs)).of_le (by norm_num))
  have hx0_d1 : HasDerivAt (deriv x₀) (iteratedDeriv 2 x₀ t) t :=
    hasDerivAt_deriv_of_contDiffAt2_ord (hx₀.contDiffAt (hI.mem_nhds ht))
  have hw_d0 : HasDerivAt w (deriv w t) t :=
    hasDerivAt_zero_of_contDiffAt1_ord (hw.contDiffAt (hI.mem_nhds ht))
  have hu1_on : ∀ s ∈ I, deriv u s = deriv x₀ s * Y s + x₀ s * w s :=
    fun s hs ↦ ((hx0_d0 s hs).mul (hY s hs)).deriv
  let u₁ : ℝ → ℝ := fun s ↦ deriv x₀ s * Y s + x₀ s * w s
  have hev : deriv u =ᶠ[𝓝 t] u₁ :=
    eventuallyEq_iff_exists_mem.mpr ⟨I, hI.mem_nhds ht, hu1_on⟩
  have hd : HasDerivAt u₁
      ((iteratedDeriv 2 x₀ t * Y t + deriv x₀ t * w t) +
        (deriv x₀ t * w t + x₀ t * deriv w t)) t :=
    (hx0_d1.mul (hY t ht)).add ((hx0_d0 t ht).mul hw_d0)
  refine ⟨hu1_on t ht, ?_⟩
  rw [iteratedDeriv_succ, iteratedDeriv_one, hev.deriv_eq, hd.deriv]
  ring

private lemma orderReduction_derivs {I : Set ℝ} (hI : IsOpen I) {x₀ w W : ℝ → ℝ}
    (hx₀ : ContDiffOn ℝ 3 x₀ I) (hw : ContDiffOn ℝ 2 w I)
    (hW : ∀ t ∈ I, HasDerivAt W (w t) t) {t : ℝ} (ht : t ∈ I) :
    deriv (fun s ↦ x₀ s * W s) t = deriv x₀ t * W t + x₀ t * w t ∧
    iteratedDeriv 2 (fun s ↦ x₀ s * W s) t =
      iteratedDeriv 2 x₀ t * W t + 2 * deriv x₀ t * w t + x₀ t * deriv w t ∧
    iteratedDeriv 3 (fun s ↦ x₀ s * W s) t =
      iteratedDeriv 3 x₀ t * W t + 3 * iteratedDeriv 2 x₀ t * w t +
        3 * deriv x₀ t * deriv w t + x₀ t * iteratedDeriv 2 w t := by
  have hx₀2 : ContDiffOn ℝ 2 x₀ I := hx₀.of_le (by norm_num)
  have hw1 : ContDiffOn ℝ 1 w I := hw.of_le (by norm_num)
  have hu12 : ∀ s ∈ I, iteratedDeriv 2 (fun r ↦ x₀ r * W r) s =
      iteratedDeriv 2 x₀ s * W s + 2 * deriv x₀ s * w s + x₀ s * deriv w s :=
    fun s hs ↦ (orderReduction_derivs2 hI hx₀2 hw1 hW hs).2
  have hx0_d0 : HasDerivAt x₀ (deriv x₀ t) t :=
    hasDerivAt_zero_of_contDiffAt1_ord ((hx₀.contDiffAt (hI.mem_nhds ht)).of_le (by norm_num))
  have hx0_d1 : HasDerivAt (deriv x₀) (iteratedDeriv 2 x₀ t) t :=
    hasDerivAt_deriv_of_contDiffAt2_ord (hx₀2.contDiffAt (hI.mem_nhds ht))
  have hx0_d2 : HasDerivAt (iteratedDeriv 2 x₀) (iteratedDeriv 3 x₀ t) t :=
    hasDerivAt_iteratedDeriv2_of_contDiffAt3_ord (hx₀.contDiffAt (hI.mem_nhds ht))
  have hw_d0 : HasDerivAt w (deriv w t) t :=
    hasDerivAt_zero_of_contDiffAt1_ord (hw1.contDiffAt (hI.mem_nhds ht))
  have hw_d1 : HasDerivAt (deriv w) (iteratedDeriv 2 w t) t :=
    hasDerivAt_deriv_of_contDiffAt2_ord (hw.contDiffAt (hI.mem_nhds ht))
  let u₂ : ℝ → ℝ :=
    fun s ↦ iteratedDeriv 2 x₀ s * W s + 2 * deriv x₀ s * w s + x₀ s * deriv w s
  have hev : iteratedDeriv 2 (fun s ↦ x₀ s * W s) =ᶠ[𝓝 t] u₂ :=
    eventuallyEq_iff_exists_mem.mpr ⟨I, hI.mem_nhds ht, hu12⟩
  have hd : HasDerivAt u₂
      ((iteratedDeriv 3 x₀ t * W t + iteratedDeriv 2 x₀ t * w t) +
        2 * (iteratedDeriv 2 x₀ t * w t + deriv x₀ t * deriv w t) +
        (deriv x₀ t * deriv w t + x₀ t * iteratedDeriv 2 w t)) t :=
    ((hx0_d2.mul (hW t ht)).add
      (by simpa [mul_assoc] using (hx0_d1.mul hw_d0).const_mul 2)).add (hx0_d0.mul hw_d1)
  refine ⟨(orderReduction_derivs2 hI hx₀2 hw1 hW ht).1, hu12 t ht, ?_⟩
  rw [iteratedDeriv_succ, hev.deriv_eq, hd.deriv]
  ring

/-- Differential identity for the order-reduction substitution `u(t) = x₀(t) W(t)` with
`W'(t) = w(t)`:
`u''' + γ u' + δ u = (x₀''' + γ x₀' + δ x₀) W + [x₀ w'' + 3 x₀' w' + (3 x₀'' + γ x₀) w]`. -/
theorem orderReduction_ode_identity {I : Set ℝ} (hI : IsOpen I) {γ x₀ w W : ℝ → ℝ} (δ : ℝ)
    (hx₀ : ContDiffOn ℝ 3 x₀ I) (hw : ContDiffOn ℝ 2 w I)
    (hW : ∀ t ∈ I, HasDerivAt W (w t) t) {t : ℝ} (ht : t ∈ I) :
    iteratedDeriv 3 (fun s ↦ x₀ s * W s) t + γ t * deriv (fun s ↦ x₀ s * W s) t +
        δ * (x₀ t * W t) =
      (iteratedDeriv 3 x₀ t + γ t * deriv x₀ t + δ * x₀ t) * W t +
        (x₀ t * iteratedDeriv 2 w t + 3 * deriv x₀ t * deriv w t +
          (3 * iteratedDeriv 2 x₀ t + γ t * x₀ t) * w t) := by
  obtain ⟨h1, _, h3⟩ := orderReduction_derivs hI hx₀ hw hW ht
  rw [h1, h3]
  ring

/-- Order-reduction equivalence relative to a known solution `x₀` of
`u''' + γ(t) u' + δ u = 0` on an open set `I`: `u = x₀ W` (`W' = w`) solves the third-order ODE
on `I` if and only if `w` solves `x₀ w'' + 3 x₀' w' + (3 x₀'' + γ x₀) w = 0` on `I`. -/
theorem orderReduction_secondOrder_iff_of_solves {I : Set ℝ} (hI : IsOpen I)
    {γ x₀ w W : ℝ → ℝ} {δ : ℝ}
    (hx₀ : ContDiffOn ℝ 3 x₀ I) (hw : ContDiffOn ℝ 2 w I)
    (hW : ∀ t ∈ I, HasDerivAt W (w t) t)
    (hsol : SolvesTraceFreeThirdOrderODE γ δ x₀ I) :
    SolvesTraceFreeThirdOrderODE γ δ (fun t ↦ x₀ t * W t) I ↔
      ∀ t ∈ I, x₀ t * iteratedDeriv 2 w t + 3 * deriv x₀ t * deriv w t +
        (3 * iteratedDeriv 2 x₀ t + γ t * x₀ t) * w t = 0 := by
  refine forall₂_congr fun t ht ↦ ?_
  rw [orderReduction_ode_identity hI δ hx₀ hw hW ht, hsol t ht, zero_mul, zero_add]

/-- Order-reduction equivalence with `γ₀ = recoveredGamma x₀ δ`: when `x₀' ≠ 0` on an open set
`I`, `u = x₀ W` (`W' = w`) solves `u''' + γ₀(t; δ) u' + δ u = 0` on `I` if and only if `w` solves
`x₀ w'' + 3 x₀' w' + (3 x₀'' + γ₀(t; δ) x₀) w = 0` on `I`. -/
theorem orderReduction_secondOrder_iff {I : Set ℝ} (hI : IsOpen I)
    {x₀ w W : ℝ → ℝ} {δ : ℝ}
    (hx₀ : ContDiffOn ℝ 3 x₀ I) (hw : ContDiffOn ℝ 2 w I)
    (hW : ∀ t ∈ I, HasDerivAt W (w t) t) (hderiv : ∀ t ∈ I, deriv x₀ t ≠ 0) :
    SolvesTraceFreeThirdOrderODE (recoveredGamma x₀ δ) δ (fun t ↦ x₀ t * W t) I ↔
      ∀ t ∈ I, x₀ t * iteratedDeriv 2 w t + 3 * deriv x₀ t * deriv w t +
        (3 * iteratedDeriv 2 x₀ t + recoveredGamma x₀ δ t * x₀ t) * w t = 0 :=
  orderReduction_secondOrder_iff_of_solves hI hx₀ hw hW (recoveredGamma_spec hderiv)

/-- Solution triple `(x₀, x₀ Y₁, x₀ Y₂)` produced by the order-reduction method. -/
def orderReductionTriple (x₀ Y₁ Y₂ : ℝ → ℝ) : (ℝ → ℝ) × (ℝ → ℝ) × (ℝ → ℝ) :=
  (x₀, fun t ↦ x₀ t * Y₁ t, fun t ↦ x₀ t * Y₂ t)

theorem orderReductionTriple_def (x₀ Y₁ Y₂ : ℝ → ℝ) :
    orderReductionTriple x₀ Y₁ Y₂ = (x₀, fun t ↦ x₀ t * Y₁ t, fun t ↦ x₀ t * Y₂ t) :=
  rfl

/-- Wronskian identity for the order-reduction triple:
`W(x₀, x₀ Y₁, x₀ Y₂)(t) = x₀(t)^3 * (w₁(t) w₂'(t) - w₁'(t) w₂(t))` where `Yᵢ' = wᵢ`. -/
theorem wronskian3_orderReduction {I : Set ℝ} (hI : IsOpen I) {x₀ w₁ w₂ Y₁ Y₂ : ℝ → ℝ}
    (hx₀ : ContDiffOn ℝ 2 x₀ I) (hw₁ : ContDiffOn ℝ 1 w₁ I) (hw₂ : ContDiffOn ℝ 1 w₂ I)
    (hY₁ : ∀ t ∈ I, HasDerivAt Y₁ (w₁ t) t) (hY₂ : ∀ t ∈ I, HasDerivAt Y₂ (w₂ t) t)
    {t : ℝ} (ht : t ∈ I) :
    wronskian3 x₀ (fun s ↦ x₀ s * Y₁ s) (fun s ↦ x₀ s * Y₂ s) t =
      x₀ t ^ 3 * (w₁ t * deriv w₂ t - deriv w₁ t * w₂ t) := by
  obtain ⟨hy1, hy2⟩ := orderReduction_derivs2 hI hx₀ hw₁ hY₁ ht
  obtain ⟨hz1, hz2⟩ := orderReduction_derivs2 hI hx₀ hw₂ hY₂ ht
  rw [wronskian3_eq, hy1, hy2, hz1, hz2]
  ring

private lemma satisfiesWronskianNonvanishing_on_of_traceFreeODE
    {γ : ℝ → ℝ} {δ : ℝ} {x y z : ℝ → ℝ} {I : Set ℝ} (hδ : δ ≠ 0)
    (hsolx : SolvesTraceFreeThirdOrderODE γ δ x I)
    (hsoly : SolvesTraceFreeThirdOrderODE γ δ y I)
    (hsolz : SolvesTraceFreeThirdOrderODE γ δ z I)
    (hW : ∀ t ∈ I, wronskian3 x y z t ≠ 0) :
    SatisfiesWronskianNonvanishing x y z I := by
  intro t ht
  refine ⟨hW t ht, ?_⟩
  rw [wronskian3Deriv_eq_neg_mul_wronskian3
    (solvesThirdOrderLinearODE_zero_of_traceFree_ord hsolx)
    (solvesThirdOrderLinearODE_zero_of_traceFree_ord hsoly)
    (solvesThirdOrderLinearODE_zero_of_traceFree_ord hsolz) t ht]
  exact mul_ne_zero (neg_ne_zero.mpr hδ) (hW t ht)

/-- Fundamental solution verification for a given coefficient `γ` solved by `x₀`: if `w₁, w₂`
solve the reduced second-order equation `x₀ w'' + 3 x₀' w' + (3 x₀'' + γ x₀) w = 0` with
nonvanishing `2 × 2` Wronskian on `I`, `Yᵢ' = wᵢ`, `x₀ ≠ 0` on `I`, and `δ ≠ 0`, then
`(x₀, x₀ Y₁, x₀ Y₂)` solves `u''' + γ u' + δ u = 0` on `I` and satisfies
`SatisfiesWronskianNonvanishing`. -/
theorem orderReduction_fundamentalTriple_of_solves {I : Set ℝ} (hI : IsOpen I)
    {γ x₀ w₁ w₂ Y₁ Y₂ : ℝ → ℝ} {δ : ℝ} (hδ : δ ≠ 0)
    (hx₀ : ContDiffOn ℝ 3 x₀ I) (hw₁ : ContDiffOn ℝ 2 w₁ I) (hw₂ : ContDiffOn ℝ 2 w₂ I)
    (hY₁ : ∀ t ∈ I, HasDerivAt Y₁ (w₁ t) t) (hY₂ : ∀ t ∈ I, HasDerivAt Y₂ (w₂ t) t)
    (hsol : SolvesTraceFreeThirdOrderODE γ δ x₀ I)
    (hx₀_ne : ∀ t ∈ I, x₀ t ≠ 0)
    (hw_wronskian : ∀ t ∈ I, w₁ t * deriv w₂ t - deriv w₁ t * w₂ t ≠ 0)
    (hode₁ : ∀ t ∈ I, x₀ t * iteratedDeriv 2 w₁ t + 3 * deriv x₀ t * deriv w₁ t +
      (3 * iteratedDeriv 2 x₀ t + γ t * x₀ t) * w₁ t = 0)
    (hode₂ : ∀ t ∈ I, x₀ t * iteratedDeriv 2 w₂ t + 3 * deriv x₀ t * deriv w₂ t +
      (3 * iteratedDeriv 2 x₀ t + γ t * x₀ t) * w₂ t = 0) :
    let (x, y, z) := orderReductionTriple x₀ Y₁ Y₂
    SolvesTraceFreeThirdOrderODE γ δ x I ∧
    SolvesTraceFreeThirdOrderODE γ δ y I ∧
    SolvesTraceFreeThirdOrderODE γ δ z I ∧
    SatisfiesWronskianNonvanishing x y z I := by
  have hsoly : SolvesTraceFreeThirdOrderODE γ δ (fun t ↦ x₀ t * Y₁ t) I :=
    (orderReduction_secondOrder_iff_of_solves hI hx₀ hw₁ hY₁ hsol).mpr hode₁
  have hsolz : SolvesTraceFreeThirdOrderODE γ δ (fun t ↦ x₀ t * Y₂ t) I :=
    (orderReduction_secondOrder_iff_of_solves hI hx₀ hw₂ hY₂ hsol).mpr hode₂
  refine ⟨hsol, hsoly, hsolz, ?_⟩
  refine satisfiesWronskianNonvanishing_on_of_traceFreeODE hδ hsol hsoly hsolz fun t ht ↦ ?_
  rw [wronskian3_orderReduction hI (hx₀.of_le (by norm_num)) (hw₁.of_le (by norm_num))
    (hw₂.of_le (by norm_num)) hY₁ hY₂ ht]
  exact mul_ne_zero (pow_ne_zero 3 (hx₀_ne t ht)) (hw_wronskian t ht)

/-- Fundamental solution verification for the order-reduction method with recovered coefficient
`γ₀(t; δ) = recoveredGamma x₀ δ t`: if `w₁, w₂` solve
`x₀ w'' + 3 x₀' w' + (3 x₀'' + γ₀ x₀) w = 0` with nonvanishing `2 × 2` Wronskian on `I`,
`Yᵢ' = wᵢ`, `x₀ ≠ 0` and `x₀' ≠ 0` on `I`, and `δ ≠ 0`, then `(x₀, x₀ Y₁, x₀ Y₂)` solves
`u''' + γ₀(t; δ) u' + δ u = 0` on `I` and satisfies `SatisfiesWronskianNonvanishing`. -/
theorem orderReduction_fundamentalTriple {I : Set ℝ} (hI : IsOpen I)
    {x₀ w₁ w₂ Y₁ Y₂ : ℝ → ℝ} {δ : ℝ} (hδ : δ ≠ 0)
    (hx₀ : ContDiffOn ℝ 3 x₀ I) (hw₁ : ContDiffOn ℝ 2 w₁ I) (hw₂ : ContDiffOn ℝ 2 w₂ I)
    (hY₁ : ∀ t ∈ I, HasDerivAt Y₁ (w₁ t) t) (hY₂ : ∀ t ∈ I, HasDerivAt Y₂ (w₂ t) t)
    (hderiv : ∀ t ∈ I, deriv x₀ t ≠ 0) (hx₀_ne : ∀ t ∈ I, x₀ t ≠ 0)
    (hw_wronskian : ∀ t ∈ I, w₁ t * deriv w₂ t - deriv w₁ t * w₂ t ≠ 0)
    (hode₁ : ∀ t ∈ I, x₀ t * iteratedDeriv 2 w₁ t + 3 * deriv x₀ t * deriv w₁ t +
      (3 * iteratedDeriv 2 x₀ t + recoveredGamma x₀ δ t * x₀ t) * w₁ t = 0)
    (hode₂ : ∀ t ∈ I, x₀ t * iteratedDeriv 2 w₂ t + 3 * deriv x₀ t * deriv w₂ t +
      (3 * iteratedDeriv 2 x₀ t + recoveredGamma x₀ δ t * x₀ t) * w₂ t = 0) :
    let (x, y, z) := orderReductionTriple x₀ Y₁ Y₂
    SolvesTraceFreeThirdOrderODE (recoveredGamma x₀ δ) δ x I ∧
    SolvesTraceFreeThirdOrderODE (recoveredGamma x₀ δ) δ y I ∧
    SolvesTraceFreeThirdOrderODE (recoveredGamma x₀ δ) δ z I ∧
    SatisfiesWronskianNonvanishing x y z I :=
  orderReduction_fundamentalTriple_of_solves hI hδ hx₀ hw₁ hw₂ hY₁ hY₂
    (recoveredGamma_spec hderiv) hx₀_ne hw_wronskian hode₁ hode₂

private lemma contDiffOn_antideriv {I : Set ℝ} (hI : IsOpen I) {w Y : ℝ → ℝ}
    (hw : ContDiffOn ℝ 1 w I) (hY : ∀ t ∈ I, HasDerivAt Y (w t) t) :
    ContDiffOn ℝ 2 Y I :=
  (contDiffOn_succ_iff_deriv_of_isOpen hI).mpr
    ⟨fun s hs ↦ (hY s hs).differentiableAt.differentiableWithinAt,
     fun h ↦ absurd h (by decide), hw.congr fun s hs ↦ (hY s hs).deriv⟩

/-- Linear independence on `I` of the order-reduction solution triple `(x₀, x₀ Y₁, x₀ Y₂)` when
`I` is open, `t₀ ∈ I`, `x₀(t₀) ≠ 0`, and `w₁ w₂' - w₁' w₂ ≠ 0` at `t₀`. -/
theorem linearIndependent_orderReductionTriple {I : Set ℝ} (hI : IsOpen I)
    {x₀ w₁ w₂ Y₁ Y₂ : ℝ → ℝ} {t₀ : ℝ} (ht₀ : t₀ ∈ I)
    (hx₀ : ContDiffOn ℝ 2 x₀ I) (hw₁ : ContDiffOn ℝ 1 w₁ I) (hw₂ : ContDiffOn ℝ 1 w₂ I)
    (hY₁ : ∀ t ∈ I, HasDerivAt Y₁ (w₁ t) t) (hY₂ : ∀ t ∈ I, HasDerivAt Y₂ (w₂ t) t)
    (hx₀_ne : x₀ t₀ ≠ 0) (hw_wronskian : w₁ t₀ * deriv w₂ t₀ - deriv w₁ t₀ * w₂ t₀ ≠ 0) :
    let (x, y, z) := orderReductionTriple x₀ Y₁ Y₂
    LinearIndependent ℝ ![Set.domRestrict I x, Set.domRestrict I y, Set.domRestrict I z] := by
  have hW : wronskian3 x₀ (fun s ↦ x₀ s * Y₁ s) (fun s ↦ x₀ s * Y₂ s) t₀ ≠ 0 := by
    rw [wronskian3_orderReduction hI hx₀ hw₁ hw₂ hY₁ hY₂ ht₀]
    exact mul_ne_zero (pow_ne_zero 3 hx₀_ne) hw_wronskian
  exact linearIndependent_on_of_wronskian3_ne_zero hI ht₀
    (hx₀.contDiffAt (hI.mem_nhds ht₀))
    ((hx₀.mul (contDiffOn_antideriv hI hw₁ hY₁)).contDiffAt (hI.mem_nhds ht₀))
    ((hx₀.mul (contDiffOn_antideriv hI hw₂ hY₂)).contDiffAt (hI.mem_nhds ht₀)) hW

private lemma hasDerivAt_intervalIntegral_of_contDiffOn {I : Set ℝ}
    (hI_open : IsOpen I) (hI_conn : IsPreconnected I) {t₀ : ℝ} (ht₀ : t₀ ∈ I)
    {w : ℝ → ℝ} (hw : ContDiffOn ℝ 2 w I) :
    ∀ t ∈ I, HasDerivAt (fun u ↦ ∫ s in t₀..u, w s) (w t) t := fun t ht ↦
  intervalIntegral.integral_hasDerivAt_right
    ((hw.continuousOn.mono (hI_conn.ordConnected.uIcc_subset ht₀ ht)).intervalIntegrable)
    (hw.continuousOn.stronglyMeasurableAtFilter hI_open t ht)
    (hw.continuousOn.continuousAt (hI_open.mem_nhds ht))

/-- Integral-form order-reduction fundamental solution triple on a connected open set `I`
containing `t₀`, with `Yᵢ(t) = ∫ s in t₀..t, wᵢ(s)`. -/
theorem orderReduction_fundamentalTriple_integral {I : Set ℝ}
    (hI_open : IsOpen I) (hI_conn : IsPreconnected I) {t₀ : ℝ} (ht₀ : t₀ ∈ I)
    {x₀ w₁ w₂ : ℝ → ℝ} {δ : ℝ} (hδ : δ ≠ 0)
    (hx₀ : ContDiffOn ℝ 3 x₀ I) (hw₁ : ContDiffOn ℝ 2 w₁ I) (hw₂ : ContDiffOn ℝ 2 w₂ I)
    (hderiv : ∀ t ∈ I, deriv x₀ t ≠ 0) (hx₀_ne : ∀ t ∈ I, x₀ t ≠ 0)
    (hw_wronskian : ∀ t ∈ I, w₁ t * deriv w₂ t - deriv w₁ t * w₂ t ≠ 0)
    (hode₁ : ∀ t ∈ I, x₀ t * iteratedDeriv 2 w₁ t + 3 * deriv x₀ t * deriv w₁ t +
      (3 * iteratedDeriv 2 x₀ t + recoveredGamma x₀ δ t * x₀ t) * w₁ t = 0)
    (hode₂ : ∀ t ∈ I, x₀ t * iteratedDeriv 2 w₂ t + 3 * deriv x₀ t * deriv w₂ t +
      (3 * iteratedDeriv 2 x₀ t + recoveredGamma x₀ δ t * x₀ t) * w₂ t = 0) :
    let Y₁ : ℝ → ℝ := fun t ↦ ∫ s in t₀..t, w₁ s
    let Y₂ : ℝ → ℝ := fun t ↦ ∫ s in t₀..t, w₂ s
    let (x, y, z) := orderReductionTriple x₀ Y₁ Y₂
    SolvesTraceFreeThirdOrderODE (recoveredGamma x₀ δ) δ x I ∧
    SolvesTraceFreeThirdOrderODE (recoveredGamma x₀ δ) δ y I ∧
    SolvesTraceFreeThirdOrderODE (recoveredGamma x₀ δ) δ z I ∧
    SatisfiesWronskianNonvanishing x y z I ∧
    LinearIndependent ℝ ![Set.domRestrict I x, Set.domRestrict I y, Set.domRestrict I z] := by
  have hY₁ := hasDerivAt_intervalIntegral_of_contDiffOn hI_open hI_conn ht₀ hw₁
  have hY₂ := hasDerivAt_intervalIntegral_of_contDiffOn hI_open hI_conn ht₀ hw₂
  obtain ⟨h1, h2, h3, h4⟩ := orderReduction_fundamentalTriple hI_open hδ hx₀ hw₁ hw₂ hY₁ hY₂
    hderiv hx₀_ne hw_wronskian hode₁ hode₂
  exact ⟨h1, h2, h3, h4, linearIndependent_orderReductionTriple hI_open ht₀
    (hx₀.of_le (by norm_num)) (hw₁.of_le (by norm_num)) (hw₂.of_le (by norm_num))
    hY₁ hY₂ (hx₀_ne t₀ ht₀) (hw_wronskian t₀ ht₀)⟩

end OrderReduction

end Papers.arxiv_2206_05673
