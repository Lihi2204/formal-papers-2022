module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleš Wodecki, Pavel Strachota, Tomáš
   Oberhuber, Kateřina Škardová, Monika Balázsová, "Numerical Optimization of the Dirichlet
   Boundary Condition in the Phase Field Model with an Application to Pure Substance
   Solidification", arXiv:2208.13910, https://arxiv.org/abs/2208.13910, DOI:
   https://doi.org/10.1016/j.camwa.2023.06.007. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.VariationalDiscretization
public import Mathlib.Analysis.Calculus.FDeriv.Prod

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Abstract Adjoint Method and First-Optimize-Then-Discretize KKT System

Formalization of the abstract Banach/Hilbert optimal control framework from Section 2 and
Section 4.1 of Wodecki et al. (`PF-Adjoint1.tex`, `arXiv:2208.13910v1`):

- State equation `e(y, u) = 0` with solution operator `S : U → Y` (`e (S u) u = 0`) on Banach
  spaces `Y, U` and a Hilbert space `Z`.
- Cost functional `J : Y × U → ℝ`, reduced cost functional `Jhat u = J (S u) u`, and Lagrangian
  `L(y, u, λ) = J(y, u) + ⟪λ, e(y, u)⟫_ℝ`.
- Partial Fréchet derivatives `L_λ`, `L_y`, `L_u`, Fréchet chain rule for `Jhat`, adjoint condition
  `L_y(S u, u, λ₀) = 0`, and simplified reduced derivative `Jhat'(u) s = L_u(S u, u, λ₀) s`
  independent of `S'(u)`.
- First-order KKT optimality conditions for convex-constrained and unconstrained minima, gradient
  descent step characterization, and the bridge to `OptimalControl.trackingCost`.

## Main declarations

* `Papers.arxiv_2208_13910.reducedCost`: reduced cost `u ↦ J(S u, u)`.
* `Papers.arxiv_2208_13910.stateResidualLagrangian`: Lagrangian `J(y, u) + ⟪λ, e(y, u)⟫_ℝ`.
* `Papers.arxiv_2208_13910.stateResidualLagrangian_eq_reducedCost`: `L(S u, u, λ) = Jhat u`.
* `Papers.arxiv_2208_13910.hasFDerivAt_stateResidualLagrangian_multiplier`,
  `Papers.arxiv_2208_13910.stateResidualLagrangian_multiplier_eq_zero_iff`: partial Fréchet
  derivative `L_λ = ⟪e(y, u), ·⟫_ℝ` and primal feasibility characterization `L_λ = 0 ↔ e(y, u) = 0`.
* `Papers.arxiv_2208_13910.hasFDerivAt_reducedCost`,
  `Papers.arxiv_2208_13910.hasFDerivAt_reducedCost_of_adjoint`: chain rule and adjoint
  elimination.
* `Papers.arxiv_2208_13910.IsAbstractKKT`, `Papers.arxiv_2208_13910.isAbstractKKT_of_min`,
  `Papers.arxiv_2208_13910.isAbstractKKT_of_min_univ`: first-order KKT conditions.
* `Papers.arxiv_2208_13910.gradientDescentStep`: gradient descent update rule.
* `Papers.arxiv_2208_13910.trackingCost_stateResidualLagrangian_eq`,
  `Papers.arxiv_2208_13910.skewPlanar_isAbstractKKT_witness`: bridges and non-vacuity witness
  on `OptimalControl.trackingCost` and `OptimalControl.skewPlanarOp`.

## Source correspondence

* , ,
  –:
  `Papers.arxiv_2208_13910.stateResidualLagrangian`, `Papers.arxiv_2208_13910.reducedCost`,
  `Papers.arxiv_2208_13910.stateResidualLagrangian_eq_reducedCost`,
  `Papers.arxiv_2208_13910.hasFDerivAt_reducedCost`,
  `Papers.arxiv_2208_13910.hasFDerivAt_reducedCost_of_adjoint`.
* , ,
  ,
  :
  `Papers.arxiv_2208_13910.hasFDerivAt_stateResidualLagrangian_multiplier`,
  `Papers.arxiv_2208_13910.stateResidualLagrangian_multiplier_eq_zero_iff`,
  `Papers.arxiv_2208_13910.IsAbstractKKT`, `Papers.arxiv_2208_13910.isAbstractKKT_of_min`,
  `Papers.arxiv_2208_13910.isAbstractKKT_unconstrained_iff`,
  `Papers.arxiv_2208_13910.gradientDescentStep`.

## Formalization Notes

None.
-/

public section

noncomputable section

open OptimalControl
open scoped InnerProductSpace

namespace Papers.arxiv_2208_13910

section ReducedCostDef

variable {Y U : Type*}

/-- The reduced cost functional `Jhat(u) = J(S u, u)` associated with a solution operator
`S : U → Y`. -/
def reducedCost (J : Y → U → ℝ) (S : U → Y) (u : U) : ℝ :=
  J (S u) u

lemma reducedCost_def (J : Y → U → ℝ) (S : U → Y) :
    reducedCost J S = fun u ↦ J (S u) u := by rfl

@[simp, grind =]
lemma reducedCost_apply (J : Y → U → ℝ) (S : U → Y) (u : U) :
    reducedCost J S u = J (S u) u := by rfl

end ReducedCostDef

section LagrangianDef

variable {Y U Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]

/-- The abstract Lagrangian `L(y, u, λ) = J(y, u) + ⟪λ, e(y, u)⟫_ℝ` associated with a cost
functional `J : Y × U → ℝ` and state map `e : Y → U → Z`. -/
def stateResidualLagrangian (J : Y → U → ℝ) (e : Y → U → Z)
    (y : Y) (u : U) (lam : Z) : ℝ :=
  J y u + ⟪lam, e y u⟫_ℝ

lemma stateResidualLagrangian_def (J : Y → U → ℝ) (e : Y → U → Z) :
    stateResidualLagrangian J e = fun y u lam ↦ J y u + ⟪lam, e y u⟫_ℝ := by rfl

@[simp, grind =]
lemma stateResidualLagrangian_apply (J : Y → U → ℝ) (e : Y → U → Z)
    (y : Y) (u : U) (lam : Z) :
    stateResidualLagrangian J e y u lam = J y u + ⟪lam, e y u⟫_ℝ := by rfl

/-- Whenever `S u` solves the state equation `e (S u) u = 0`, the Lagrangian evaluates to the
reduced cost `reducedCost J S u` for every multiplier `lam : Z`. -/
theorem stateResidualLagrangian_eq_reducedCost {J : Y → U → ℝ} {e : Y → U → Z}
    {S : U → Y} {u : U} (hstate : e (S u) u = 0) (lam : Z) :
    stateResidualLagrangian J e (S u) u lam = reducedCost J S u := by
  simp [hstate]

/-- Partial Fréchet derivative of `lam ↦ stateResidualLagrangian J e y u lam` with respect to the
multiplier `lam`, represented by `innerSL ℝ (e y u)` (`L_λ μ = ⟪e(y, u), μ⟫_ℝ = ⟪μ, e(y, u)⟫_ℝ`). -/
theorem hasFDerivAt_stateResidualLagrangian_multiplier (J : Y → U → ℝ) (e : Y → U → Z)
    (y : Y) (u : U) (lam : Z) :
    HasFDerivAt (fun lam' ↦ stateResidualLagrangian J e y u lam') (innerSL ℝ (e y u)) lam := by
  have heq : (fun lam' ↦ stateResidualLagrangian J e y u lam') =
      fun lam' ↦ J y u + innerSL ℝ (e y u) lam' := by
    ext lam'
    simp [stateResidualLagrangian_apply, real_inner_comm]
  rw [heq]
  simpa only [zero_add] using (hasFDerivAt_const (J y u) lam).fun_add
    (innerSL ℝ (e y u)).hasFDerivAt

/-- The partial Fréchet derivative `L_λ = innerSL ℝ (e y u)` vanishes if and only if the primal
state equation `e y u = 0` holds. -/
theorem stateResidualLagrangian_multiplier_eq_zero_iff (e : Y → U → Z) (y : Y) (u : U) :
    innerSL ℝ (e y u) = 0 ↔ e y u = 0 := by
  rw [← map_zero (innerSL ℝ (E := Z)), (innerSL_inj (𝕜 := ℝ) (E := Z))]

end LagrangianDef

section LagrangianDerivatives

variable {Y U Z : Type*}
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]

omit [NormedAddCommGroup U] [NormedSpace ℝ U] in
/-- Partial Fréchet derivative of `y ↦ stateResidualLagrangian J e y u lam` at `(y, u)` in terms
of the partial Fréchet derivatives `J_y` and `e_y`. -/
theorem hasFDerivAt_stateResidualLagrangian_state {J : Y → U → ℝ} {e : Y → U → Z}
    {y : Y} {u : U} {J_y : Y →L[ℝ] ℝ} {e_y : Y →L[ℝ] Z}
    (hJ : HasFDerivAt (fun y' ↦ J y' u) J_y y)
    (he : HasFDerivAt (fun y' ↦ e y' u) e_y y) (lam : Z) :
    HasFDerivAt (fun y' ↦ stateResidualLagrangian J e y' u lam)
      (J_y + (innerSL ℝ lam).comp e_y) y := by
  have hinner : HasFDerivAt (fun y' ↦ ⟪lam, e y' u⟫_ℝ) ((innerSL ℝ lam).comp e_y) y :=
    (innerSL ℝ lam).hasFDerivAt.comp y he
  simpa only [stateResidualLagrangian_apply] using hJ.fun_add hinner

omit [NormedAddCommGroup Y] [NormedSpace ℝ Y] in
/-- Partial Fréchet derivative of `u ↦ stateResidualLagrangian J e y u lam` at `(y, u)` in terms
of the partial Fréchet derivatives `J_u` and `e_u`. -/
theorem hasFDerivAt_stateResidualLagrangian_control {J : Y → U → ℝ} {e : Y → U → Z}
    {y : Y} {u : U} {J_u : U →L[ℝ] ℝ} {e_u : U →L[ℝ] Z}
    (hJ : HasFDerivAt (fun u' ↦ J y u') J_u u)
    (he : HasFDerivAt (fun u' ↦ e y u') e_u u) (lam : Z) :
    HasFDerivAt (fun u' ↦ stateResidualLagrangian J e y u' lam)
      (J_u + (innerSL ℝ lam).comp e_u) u := by
  have hinner : HasFDerivAt (fun u' ↦ ⟪lam, e y u'⟫_ℝ) ((innerSL ℝ lam).comp e_u) u :=
    (innerSL ℝ lam).hasFDerivAt.comp u he
  simpa only [stateResidualLagrangian_apply] using hJ.fun_add hinner

/-- Joint Fréchet derivative of `(y, u) ↦ stateResidualLagrangian J e y u lam` from joint Fréchet
derivatives of `J` and `e`. -/
theorem hasFDerivAt_stateResidualLagrangian_prod {J : Y → U → ℝ} {e : Y → U → Z}
    {y : Y} {u : U} {J_y : Y →L[ℝ] ℝ} {J_u : U →L[ℝ] ℝ}
    {e_y : Y →L[ℝ] Z} {e_u : U →L[ℝ] Z}
    (hJ : HasFDerivAt (fun p : Y × U ↦ J p.1 p.2) (J_y.coprod J_u) (y, u))
    (he : HasFDerivAt (fun p : Y × U ↦ e p.1 p.2) (e_y.coprod e_u) (y, u)) (lam : Z) :
    HasFDerivAt (fun p : Y × U ↦ stateResidualLagrangian J e p.1 p.2 lam)
      ((J_y + (innerSL ℝ lam).comp e_y).coprod (J_u + (innerSL ℝ lam).comp e_u)) (y, u) := by
  have hinner : HasFDerivAt (fun p : Y × U ↦ ⟪lam, e p.1 p.2⟫_ℝ)
      ((innerSL ℝ lam).comp (e_y.coprod e_u)) (y, u) :=
    (innerSL ℝ lam).hasFDerivAt.comp (y, u) he
  have hadd := hJ.fun_add hinner
  refine hadd.congr_fderiv ?_
  ext p
  · simp
  · simp

end LagrangianDerivatives

section ChainRuleAndAdjointElimination

variable {Y U Z : Type*}
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]

/-- **Chain rule for the reduced cost functional**: on normed/Banach spaces `Y, U` and inner
product/Hilbert space `Z`, if `e (S u') u' = 0` for all `u'`, `S` is Fréchet differentiable at
`u` with derivative `S'`, and `J, e` have joint Fréchet derivatives at `(S u, u)`, then for every
`lam : Z`, `reducedCost J S` is Fréchet differentiable at `u` with derivative
`L_y ∘ S' + L_u`. -/
theorem hasFDerivAt_reducedCost {J : Y → U → ℝ} {e : Y → U → Z} {S : U → Y}
    (hS_eq : ∀ u', e (S u') u' = 0) {u : U} {S' : U →L[ℝ] Y}
    {J_y : Y →L[ℝ] ℝ} {J_u : U →L[ℝ] ℝ} {e_y : Y →L[ℝ] Z} {e_u : U →L[ℝ] Z}
    (hS : HasFDerivAt S S' u)
    (hJ : HasFDerivAt (fun p : Y × U ↦ J p.1 p.2) (J_y.coprod J_u) (S u, u))
    (he : HasFDerivAt (fun p : Y × U ↦ e p.1 p.2) (e_y.coprod e_u) (S u, u))
    (lam : Z) :
    HasFDerivAt (reducedCost J S)
      ((J_y + (innerSL ℝ lam).comp e_y).comp S' + (J_u + (innerSL ℝ lam).comp e_u)) u := by
  have hL := hasFDerivAt_stateResidualLagrangian_prod hJ he lam
  have hpair : HasFDerivAt (fun u' : U ↦ (S u', u'))
      (S'.prod (ContinuousLinearMap.id ℝ U)) u :=
    hS.prodMk (hasFDerivAt_id u)
  have hcomp := HasFDerivAt.comp (f := fun u' : U ↦ (S u', u')) u hL hpair
  have hfun : (fun u' ↦ stateResidualLagrangian J e (S u') u' lam) = reducedCost J S := by
    ext u'
    exact stateResidualLagrangian_eq_reducedCost (hS_eq u') lam
  change HasFDerivAt (fun u' ↦ stateResidualLagrangian J e (S u') u' lam) _ u at hcomp
  rw [hfun] at hcomp
  refine hcomp.congr_fderiv ?_
  ext s
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.coprod_apply, add_apply,
    innerSL_apply_apply]

/-- **Adjoint elimination theorem**: if `lam₀ : Z` solves the adjoint equation
`J_y + ⟪lam₀, e_y ·⟫_ℝ = 0`, then the Fréchet derivative of `reducedCost J S` at `u` equals
`L_u = J_u + ⟪lam₀, e_u ·⟫_ℝ`, eliminating `S'`. -/
theorem hasFDerivAt_reducedCost_of_adjoint {J : Y → U → ℝ} {e : Y → U → Z} {S : U → Y}
    (hS_eq : ∀ u', e (S u') u' = 0) {u : U} {S' : U →L[ℝ] Y}
    {J_y : Y →L[ℝ] ℝ} {J_u : U →L[ℝ] ℝ} {e_y : Y →L[ℝ] Z} {e_u : U →L[ℝ] Z}
    (hS : HasFDerivAt S S' u)
    (hJ : HasFDerivAt (fun p : Y × U ↦ J p.1 p.2) (J_y.coprod J_u) (S u, u))
    (he : HasFDerivAt (fun p : Y × U ↦ e p.1 p.2) (e_y.coprod e_u) (S u, u))
    {lam₀ : Z} (hadj : J_y + (innerSL ℝ lam₀).comp e_y = 0) :
    HasFDerivAt (reducedCost J S) (J_u + (innerSL ℝ lam₀).comp e_u) u := by
  have h := hasFDerivAt_reducedCost hS_eq hS hJ he lam₀
  rwa [hadj, ContinuousLinearMap.zero_comp, zero_add] at h

/-- When `Y₀` is a Hilbert space and `J_y` is represented by its Riesz gradient `grad_y`, the
adjoint condition `J_y + ⟪lam₀, e_y ·⟫_ℝ = 0` is equivalent to `e_y.adjoint lam₀ + grad_y = 0`.
-/
theorem adjoint_equation_hilbert_iff {Y₀ : Type*}
    [CompleteSpace Z]
    [NormedAddCommGroup Y₀] [InnerProductSpace ℝ Y₀] [CompleteSpace Y₀]
    (grad_y : Y₀) (e_y : Y₀ →L[ℝ] Z) (lam₀ : Z) :
    innerSL ℝ grad_y + (innerSL ℝ lam₀).comp e_y = 0 ↔ e_y.adjoint lam₀ + grad_y = 0 := by
  constructor
  · intro h
    rw [← innerSL_inj (𝕜 := ℝ)]
    ext v
    have hv := congrArg (fun f : Y₀ →L[ℝ] ℝ ↦ f v) h
    simp only [add_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply, zero_apply] at hv ⊢
    rw [inner_add_left, ContinuousLinearMap.adjoint_inner_left, inner_zero_left]
    linarith
  · intro h
    ext v
    have hv := congrArg (fun w : Y₀ ↦ ⟪w, v⟫_ℝ) h
    simp only [inner_add_left, ContinuousLinearMap.adjoint_inner_left, inner_zero_left] at hv
    simp only [add_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply, zero_apply]
    linarith

end ChainRuleAndAdjointElimination

section AbstractKKTDef

variable {Y U Z : Type*}
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]

/-- First-order KKT optimality conditions for the constrained minimization problem
`min_{u ∈ U_ad} J(y, u)` subject to `e(y, u) = 0`:
1. Primal feasibility `e(y_bar, u_bar) = 0`;
2. Adjoint equation `J_y + ⟪lam₀, e_y ·⟫_ℝ = 0`;
3. Variational inequality `(J_u + ⟪lam₀, e_u ·⟫_ℝ) (v - u_bar) ≥ 0` for all `v ∈ U_ad`. -/
def IsAbstractKKT (e : Y → U → Z) (U_ad : Set U)
    (J_y : Y →L[ℝ] ℝ) (J_u : U →L[ℝ] ℝ) (e_y : Y →L[ℝ] Z) (e_u : U →L[ℝ] Z)
    (y_bar : Y) (u_bar : U) (lam₀ : Z) : Prop :=
  u_bar ∈ U_ad ∧
    e y_bar u_bar = 0 ∧
    J_y + (innerSL ℝ lam₀).comp e_y = 0 ∧
    ∀ v ∈ U_ad, 0 ≤ (J_u + (innerSL ℝ lam₀).comp e_u) (v - u_bar)

lemma isAbstractKKT_def (e : Y → U → Z) (U_ad : Set U)
    (J_y : Y →L[ℝ] ℝ) (J_u : U →L[ℝ] ℝ) (e_y : Y →L[ℝ] Z) (e_u : U →L[ℝ] Z)
    (y_bar : Y) (u_bar : U) (lam₀ : Z) :
    IsAbstractKKT e U_ad J_y J_u e_y e_u y_bar u_bar lam₀ =
      (u_bar ∈ U_ad ∧
        e y_bar u_bar = 0 ∧
        J_y + (innerSL ℝ lam₀).comp e_y = 0 ∧
        ∀ v ∈ U_ad, 0 ≤ (J_u + (innerSL ℝ lam₀).comp e_u) (v - u_bar)) := by rfl

@[simp, grind =]
lemma isAbstractKKT_iff {e : Y → U → Z} {U_ad : Set U}
    {J_y : Y →L[ℝ] ℝ} {J_u : U →L[ℝ] ℝ} {e_y : Y →L[ℝ] Z} {e_u : U →L[ℝ] Z}
    {y_bar : Y} {u_bar : U} {lam₀ : Z} :
    IsAbstractKKT e U_ad J_y J_u e_y e_u y_bar u_bar lam₀ ↔
      u_bar ∈ U_ad ∧
        e y_bar u_bar = 0 ∧
        J_y + (innerSL ℝ lam₀).comp e_y = 0 ∧
        ∀ v ∈ U_ad, 0 ≤ (J_u + (innerSL ℝ lam₀).comp e_u) (v - u_bar) := by exact Iff.rfl

/-- On the unconstrained control space `U_ad = Set.univ`, the variational inequality
`∀ s : U, 0 ≤ L_u s` is equivalent to `∀ s : U, L_u s = 0`. -/
theorem isAbstractKKT_unconstrained_iff {e : Y → U → Z}
    {J_y : Y →L[ℝ] ℝ} {J_u : U →L[ℝ] ℝ} {e_y : Y →L[ℝ] Z} {e_u : U →L[ℝ] Z}
    {y_bar : Y} {u_bar : U} {lam₀ : Z} :
    IsAbstractKKT e Set.univ J_y J_u e_y e_u y_bar u_bar lam₀ ↔
      e y_bar u_bar = 0 ∧
        J_y + (innerSL ℝ lam₀).comp e_y = 0 ∧
        ∀ s : U, (J_u + (innerSL ℝ lam₀).comp e_u) s = 0 := by
  simp only [isAbstractKKT_iff, Set.mem_univ, true_and]
  constructor
  · rintro ⟨he, hadj, hvi⟩
    refine ⟨he, hadj, fun s ↦ ?_⟩
    have hpos := hvi (u_bar + s) trivial
    have hneg := hvi (u_bar - s) trivial
    simp only [add_sub_cancel_left, sub_sub_cancel_left, map_neg, neg_nonneg] at hpos hneg
    linarith
  · rintro ⟨he, hadj, hzero⟩
    exact ⟨he, hadj, fun v _ ↦ (hzero (v - u_bar)).ge⟩

/-- Necessary first-order KKT condition at a minimum `u_bar` on a convex admissible set `U_ad`
when the adjoint equation admits a multiplier `lam₀`. -/
theorem isAbstractKKT_of_min {J : Y → U → ℝ} {e : Y → U → Z} {S : U → Y}
    {U_ad : Set U} (hU : Convex ℝ U_ad) (hS_eq : ∀ u', e (S u') u' = 0)
    {u_bar : U} (hu_mem : u_bar ∈ U_ad)
    (hmin : ∀ v ∈ U_ad, reducedCost J S u_bar ≤ reducedCost J S v)
    {S' : U →L[ℝ] Y} {J_y : Y →L[ℝ] ℝ} {J_u : U →L[ℝ] ℝ}
    {e_y : Y →L[ℝ] Z} {e_u : U →L[ℝ] Z}
    (hS : HasFDerivAt S S' u_bar)
    (hJ : HasFDerivAt (fun p : Y × U ↦ J p.1 p.2) (J_y.coprod J_u) (S u_bar, u_bar))
    (he : HasFDerivAt (fun p : Y × U ↦ e p.1 p.2) (e_y.coprod e_u) (S u_bar, u_bar))
    {lam₀ : Z} (hadj : J_y + (innerSL ℝ lam₀).comp e_y = 0) :
    IsAbstractKKT e U_ad J_y J_u e_y e_u (S u_bar) u_bar lam₀ := by
  refine ⟨hu_mem, hS_eq u_bar, hadj, fun v hv ↦ ?_⟩
  let d := v - u_bar
  let g := J_u + (innerSL ℝ lam₀).comp e_u
  have hline : HasDerivAt (fun t : ℝ ↦ u_bar + t • d) d (0 : ℝ) := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const d).const_add u_bar
  have hJred : HasFDerivAt (reducedCost J S) g (u_bar + (0 : ℝ) • d) := by
    simpa only [zero_smul, add_zero] using hasFDerivAt_reducedCost_of_adjoint hS_eq hS hJ he hadj
  have hderiv : HasDerivAt (fun t : ℝ ↦ reducedCost J S (u_bar + t • d)) (g d) (0 : ℝ) := by
    simpa only [Function.comp_def] using hJred.comp_hasDerivAt (0 : ℝ) hline
  have hnonneg_t : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0),
      0 ≤ t⁻¹ * (reducedCost J S (u_bar + t • d) - reducedCost J S u_bar) := by
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with t ht
    have hmem : u_bar + t • d ∈ U_ad := by
      have hconv := hU hu_mem hv (sub_nonneg.mpr ht.2.le) ht.1.le (by ring)
      convert hconv using 1
      simp only [d]
      module
    exact mul_nonneg (inv_nonneg.mpr ht.1.le) (sub_nonneg.mpr (hmin _ hmem))
  have hlim : Filter.Tendsto
      (fun t : ℝ ↦ t⁻¹ * (reducedCost J S (u_bar + t • d) - reducedCost J S u_bar))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (g d)) := by
    have hs := (hasDerivWithinAt_iff_tendsto_slope.mp
      (hderiv.hasDerivWithinAt (s := Set.Ioi 0))).mono_left
      (nhdsWithin_mono 0 (fun t (ht : t ∈ Set.Ioi (0 : ℝ)) ↦ ⟨ht, ne_of_gt ht⟩))
    refine hs.congr fun t ↦ ?_
    simp [slope_def_module, smul_eq_mul]
  exact ge_of_tendsto hlim hnonneg_t

/-- Unconstrained specialization of `isAbstractKKT_of_min` (`U_ad = Set.univ`), yielding
`e(S u_bar, u_bar) = 0`, the adjoint equation, and `L_u s = 0` for all directions `s : U`. -/
theorem isAbstractKKT_of_min_univ {J : Y → U → ℝ} {e : Y → U → Z} {S : U → Y}
    (hS_eq : ∀ u', e (S u') u' = 0) {u_bar : U}
    (hmin : ∀ v : U, reducedCost J S u_bar ≤ reducedCost J S v)
    {S' : U →L[ℝ] Y} {J_y : Y →L[ℝ] ℝ} {J_u : U →L[ℝ] ℝ}
    {e_y : Y →L[ℝ] Z} {e_u : U →L[ℝ] Z}
    (hS : HasFDerivAt S S' u_bar)
    (hJ : HasFDerivAt (fun p : Y × U ↦ J p.1 p.2) (J_y.coprod J_u) (S u_bar, u_bar))
    (he : HasFDerivAt (fun p : Y × U ↦ e p.1 p.2) (e_y.coprod e_u) (S u_bar, u_bar))
    {lam₀ : Z} (hadj : J_y + (innerSL ℝ lam₀).comp e_y = 0) :
    e (S u_bar) u_bar = 0 ∧
      J_y + (innerSL ℝ lam₀).comp e_y = 0 ∧
      ∀ s : U, (J_u + (innerSL ℝ lam₀).comp e_u) s = 0 :=
  isAbstractKKT_unconstrained_iff.mp
    (isAbstractKKT_of_min convex_univ hS_eq (Set.mem_univ u_bar) (fun v _ ↦ hmin v)
      hS hJ he hadj)

end AbstractKKTDef

section GradientDescent

variable {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]

/-- One step of the gradient descent iteration `u ↦ u - ε • g` with step size `ε : ℝ` and
gradient vector `g : U`. -/
def gradientDescentStep (ε : ℝ) (g : U → U) (u : U) : U :=
  u - ε • g u

lemma gradientDescentStep_def (ε : ℝ) (g : U → U) :
    gradientDescentStep ε g = fun u ↦ u - ε • g u := by rfl

@[simp, grind =]
lemma gradientDescentStep_apply (ε : ℝ) (g : U → U) (u : U) :
    gradientDescentStep ε g u = u - ε • g u := by rfl

/-- For nonzero step size `ε ≠ 0`, a control `u` is a fixed point of `gradientDescentStep ε g`
if and only if the gradient `g u` vanishes. -/
theorem gradientDescentStep_eq_self_iff {ε : ℝ} (hε : ε ≠ 0) (g : U → U) (u : U) :
    gradientDescentStep ε g u = u ↔ g u = 0 := by
  rw [gradientDescentStep_apply, sub_eq_self, smul_eq_zero, or_iff_right hε]

end GradientDescent

section BridgeToTrackingControl

variable {Y U : Type*}
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]

/-- Bridge to `OptimalControl.trackingCost`: for the linear-quadratic tracking problem with state
map `e y u = y - (y₀ + S u)`, the Lagrangian multiplier `lam₀ = -(y₀ + S u - y_d)` yields
`L_y = 0` and recovers `L_u s = ⟪reducedTrackingGrad S y₀ y_d lam u, s⟫_ℝ`. -/
theorem trackingCost_stateResidualLagrangian_eq (S : U →L[ℝ] Y) (y₀ y_d : Y) (lam : ℝ)
    (u s : U) :
    let e : Y → U → Y := fun y u' ↦ y - (y₀ + S u')
    let lam₀ : Y := -(y₀ + S u - y_d)
    stateResidualLagrangian (trackingCost y_d lam) e (y₀ + S u) u lam₀ =
      reducedTrackingCost S y₀ y_d lam u ∧
    innerSL ℝ (y₀ + S u - y_d) +
      (innerSL ℝ lam₀).comp (ContinuousLinearMap.id ℝ Y) = 0 ∧
    (innerSL ℝ (lam • u) + (innerSL ℝ lam₀).comp (-S)) s =
      ⟪reducedTrackingGrad S y₀ y_d lam u, s⟫_ℝ := by
  refine ⟨?_, ?_, ?_⟩
  · simp [stateResidualLagrangian_apply, reducedTrackingCost_apply]
  · ext v
    simp only [add_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
      ContinuousLinearMap.id_apply, zero_apply, inner_neg_left]
    ring
  · simp only [add_apply, ContinuousLinearMap.comp_apply, neg_apply, innerSL_apply_apply,
      inner_neg_left, inner_neg_right, neg_neg, ContinuousLinearMap.adjoint_inner_left,
      reducedTrackingGrad_apply, inner_add_left, real_inner_smul_left]
    ring

/-- Concrete non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` using the non-self-adjoint
operator `OptimalControl.skewPlanarOp`: `IsAbstractKKT` is inhabited on the box
`[0, 1] × [-1, 1]` by the active optimal control `u_star = (1, -1)`. -/
theorem skewPlanar_isAbstractKKT_witness :
    let u_a : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, -1]
    let u_b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    let U_ad : Set (EuclideanSpace ℝ (Fin 2)) := {u | ∀ i, u_a i ≤ u i ∧ u i ≤ u_b i}
    let y₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let y_d : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![5, 0]
    let u_star : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, -1]
    let e : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →
        EuclideanSpace ℝ (Fin 2) := fun y u ↦ y - (y₀ + skewPlanarOp u)
    let y_star := y₀ + skewPlanarOp u_star
    let lam₀ := -(y_star - y_d)
    IsAbstractKKT e U_ad (innerSL ℝ (y_star - y_d)) (innerSL ℝ ((1 : ℝ) • u_star))
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) (-skewPlanarOp)
      y_star u_star lam₀ := by
  intro u_a u_b U_ad y₀ y_d u_star e y_star lam₀
  obtain ⟨hopt, -⟩ := witness_isReducedOptimalControl_skewPlanar
  have hconv : Convex ℝ U_ad := by
    intro u hu v hv a b ha hb hab i
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hu hv ⊢
    have hl : u_a i = a * u_a i + b * u_a i := by rw [← add_mul, hab, one_mul]
    have hr : u_b i = a * u_b i + b * u_b i := by rw [← add_mul, hab, one_mul]
    exact ⟨by linarith [mul_le_mul_of_nonneg_left (hu i).1 ha,
        mul_le_mul_of_nonneg_left (hv i).1 hb],
      by linarith [mul_le_mul_of_nonneg_left (hu i).2 ha,
        mul_le_mul_of_nonneg_left (hv i).2 hb]⟩
  have hvi := (isReducedOptimalControl_iff_vi skewPlanarOp y₀ y_d zero_le_one hconv).mp hopt
  have hbridge := trackingCost_stateResidualLagrangian_eq skewPlanarOp y₀ y_d 1 u_star
  refine ⟨hvi.1, sub_self _, (hbridge 0).2.1, fun v hv ↦ ?_⟩
  rw [(hbridge (v - u_star)).2.2]
  exact hvi.2 v hv

end BridgeToTrackingControl

end Papers.arxiv_2208_13910
