module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jun Zhou, Feng Qi, Zhigang Hua, Daohong
   Jian, Ziqi Liu, Hua Wu, Xingwen Zhang, Shuang Yang, "A Practical Distributed ADMM Solver for
   Billion-Scale Generalized Assignment Problems", arXiv:2210.16986,
   https://arxiv.org/abs/2210.16986. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Order.Filter.Extr
public import Papers.arxiv_2210_16986.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Accelerated Exact Solver for Separable Quadratic Subproblems on the Sub-Simplex

Formalizes Section 3.3 of Jun Zhou, Feng Qi, Zhigang Hua, Daohong Jian, Ziqi Liu, Hua Wu,
Xingwen Zhang, and Shuang Yang, *"A Practical Distributed ADMM Solver for Billion-Scale
Generalized Assignment Problems"* (`arXiv:2210.16986`, `main.tex:440–506`,
Eqs. `ADMMS1g`–`ADMMS1m`).

## Main definitions

* `Papers.arxiv_2210_16986.itemSubproblemObj`, `Papers.arxiv_2210_16986.simplexQPObj`:
  per-item separable quadratic subproblem (Eqs. `ADMMS1g`, `ADMMS1h`, `main.tex:446, 455`).
* `Papers.arxiv_2210_16986.simplexQPLagrangian`, `Papers.arxiv_2210_16986.primalFromDual`,
  `Papers.arxiv_2210_16986.simplexQPDualObj`: partial Lagrangian (Eq. `ADMMS1i`), closed-form
  inner minimizer (`main.tex:469`), and dual objective (Eq. `ADMMS1j`, `main.tex:473`).
* `Papers.arxiv_2210_16986.activeSet`, `Papers.arxiv_2210_16986.intervalQuadObj`,
  `Papers.arxiv_2210_16986.intervalOptPi`: piecewise-quadratic active set, interval dual
  objective (Eqs. `ADMMS1k`, `ADMMS1m`), and closed-form interval maximizer (Eq. `ADMMS1l`).
* `Papers.arxiv_2210_16986.solveDualPi`, `Papers.arxiv_2210_16986.solveSimplexQP`: exact
  sorted-breakpoint algorithm solving the sub-simplex QP in `≤ |J|` intervals (`O(J log J)`).

## Main results

* `Papers.arxiv_2210_16986.simplexQPLagrangian_primalFromDual_eq_dualObj`: closed-form inner
  minimization gives the exact dual objective (Eq. `ADMMS1j`).
* `Papers.arxiv_2210_16986.hasDerivAt_simplexQPDualObj`,
  `Papers.arxiv_2210_16986.simplexQPDualObj_concaveOn`: the dual function is everywhere
  differentiable with derivative `∑ j, primalFromDual γ η π j - 1` and globally concave.
* `Papers.arxiv_2210_16986.simplexQPDualObj_eq_intervalQuadObj`,
  `Papers.arxiv_2210_16986.intervalQuadObj_expanded`,
  `Papers.arxiv_2210_16986.intervalOptPi_isMaxOn`: exact piecewise-quadratic form and closed-form
  interval maximizer (Eqs. `ADMMS1k`–`ADMMS1m`).
* `Papers.arxiv_2210_16986.solveDualPi_isMaxOn`,
  `Papers.arxiv_2210_16986.solveSimplexQP_isMinOn`,
  `Papers.arxiv_2210_16986.solveSimplexQP_unique`,
  `Papers.arxiv_2210_16986.solveSimplexQP_strong_duality`: global dual optimality, strong
  duality, and unique global primal optimality of the sorted-breakpoint solver.
* `Papers.arxiv_2210_16986.simplexQP_omitting_zero_interval_misses_optimum`: counterexample
  showing that the initial interval `[0, min(-η_j)]` must be included alongside consecutive
  positive threshold intervals `[−η_{j'}, −η_{j'+1}]` (`main.tex:478–494`).
-/

public section

namespace Papers.arxiv_2210_16986

/-! ### Per-Item Quadratic Subproblem Transformation (`ADMMS1g` → `ADMMS1h`) -/

/-- Per-item separable quadratic subproblem objective (Eq. `ADMMS1g`, `main.tex:446`):
`∑ j, (a_j x_j^2 + B_j x_j + β (x_j - x_j^{(t)})^2)`. -/
def itemSubproblemObj {J : Type*} [Fintype J]
    (a B : J → ℝ) (β : ℝ) (xt x : J → ℝ) : ℝ :=
  ∑ j : J, (a j * (x j) ^ 2 + B j * x j + β * (x j - xt j) ^ 2)

/-- Explicit sum formula for `itemSubproblemObj`. -/
theorem itemSubproblemObj_eq_sum {J : Type*} [Fintype J]
    (a B : J → ℝ) (β : ℝ) (xt x : J → ℝ) :
    itemSubproblemObj a B β xt x =
      ∑ j : J, (a j * (x j) ^ 2 + B j * x j + β * (x j - xt j) ^ 2) := by
  rfl

/-- Simplified quadratic subproblem objective on the sub-simplex (Eq. `ADMMS1h`, `main.tex:455`):
`∑ j, (γ_j x_j^2 + η_j x_j)`. -/
def simplexQPObj {J : Type*} [Fintype J] (γ η x : J → ℝ) : ℝ :=
  ∑ j : J, (γ j * (x j) ^ 2 + η j * x j)

/-- Explicit sum formula for `simplexQPObj`. -/
theorem simplexQPObj_eq_sum {J : Type*} [Fintype J] (γ η x : J → ℝ) :
    simplexQPObj γ η x = ∑ j : J, (γ j * (x j) ^ 2 + η j * x j) := by
  rfl

/-- Exact equivalence between Eqs. (`ADMMS1g`) and (`ADMMS1h`) (`main.tex:446–459`): with
`γ_j = a_j + β` and `η_j = B_j - 2 β x_j^{(t)}`, the objectives differ by the `x`-independent
constant `∑ j, β (x_j^{(t)})^2`. -/
theorem itemSubproblemObj_eq_simplexQPObj_add_const {J : Type*} [Fintype J]
    (a B : J → ℝ) (β : ℝ) (xt x : J → ℝ) :
    itemSubproblemObj a B β xt x =
      simplexQPObj (fun j ↦ a j + β) (fun j ↦ B j - 2 * β * xt j) x +
        ∑ j : J, β * (xt j) ^ 2 := by
  unfold itemSubproblemObj simplexQPObj
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Global minimizers of Eq. (`ADMMS1g`) on `subSimplex J` coincide identically with global
minimizers of Eq. (`ADMMS1h`). -/
theorem itemSubproblem_isMin_iff_simplexQP {J : Type*} [Fintype J]
    (a B : J → ℝ) (β : ℝ) (xt xstar : J → ℝ) :
    IsMinOn (itemSubproblemObj a B β xt) (subSimplex J) xstar ↔
      IsMinOn (simplexQPObj (fun j ↦ a j + β) (fun j ↦ B j - 2 * β * xt j))
        (subSimplex J) xstar := by
  simp only [isMinOn_iff, itemSubproblemObj_eq_simplexQPObj_add_const, add_le_add_iff_right]

/-! ### Partial Lagrangian, Inner Minimization, and Dual Objective (`ADMMS1i`–`ADMMS1j`) -/

/-- Partial Lagrangian of Eq. (`ADMMS1h`) relaxing `∑ j, x_j ≤ 1` with multiplier `π ≥ 0`
(Eq. `ADMMS1i`, `main.tex:464`). -/
def simplexQPLagrangian {J : Type*} [Fintype J]
    (γ η x : J → ℝ) (π : ℝ) : ℝ :=
  simplexQPObj γ η x + π * (∑ j : J, x j - 1)

/-- Closed-form primal recovery `x_j(π) = max(0, -(η_j + π) / (2 γ_j))` (`main.tex:469`). -/
noncomputable def primalFromDual {J : Type*} (γ η : J → ℝ) (π : ℝ) (j : J) : ℝ :=
  max 0 (-((η j + π) / (2 * γ j)))

/-- Closed-form formula for `primalFromDual`. -/
theorem primalFromDual_eq_max {J : Type*} (γ η : J → ℝ) (π : ℝ) (j : J) :
    primalFromDual γ η π j = max 0 (-((η j + π) / (2 * γ j))) := by
  rfl

/-- Primal recovery is always entrywise nonnegative. -/
theorem primalFromDual_nonneg {J : Type*} (γ η : J → ℝ) (π : ℝ) (j : J) :
    0 ≤ primalFromDual γ η π j :=
  le_max_left 0 _

/-- Primal recovery is antitone (non-increasing) in `π` when `0 < γ j`. -/
theorem primalFromDual_antitone {J : Type*} {γ η : J → ℝ} {j : J} (hγ : 0 < γ j)
    {π₁ π₂ : ℝ} (hπ : π₁ ≤ π₂) :
    primalFromDual γ η π₂ j ≤ primalFromDual γ η π₁ j := by
  unfold primalFromDual
  refine max_le_max_left 0 ?_
  rw [neg_le_neg_iff]
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

/-- One-dimensional nonnegative quadratic lower bound with exact squared residual gap. -/
private lemma quad_nonneg_min_gap {g c x : ℝ} (hg : 0 < g) (hx : 0 ≤ x) :
    g * (max 0 (-(c / (2 * g)))) ^ 2 + c * max 0 (-(c / (2 * g))) +
      g * (x - max 0 (-(c / (2 * g)))) ^ 2 ≤ g * x ^ 2 + c * x := by
  set u := -(c / (2 * g))
  have h2g : 2 * g ≠ 0 := by positivity
  rcases le_total c 0 with hc | hc
  · have hu : 0 ≤ u := by
      have : c / (2 * g) ≤ 0 := div_nonpos_of_nonpos_of_nonneg hc (by positivity)
      linarith
    rw [max_eq_right hu]
    have hcu : 2 * g * u + c = 0 := by
      simp only [u]; field_simp [h2g]; ring
    have hid :
        g * x ^ 2 + c * x - (g * u ^ 2 + c * u + g * (x - u) ^ 2) = (2 * g * u + c) * (x - u) := by
      ring
    linarith [hid, show (2 * g * u + c) * (x - u) = 0 by rw [hcu, zero_mul]]
  · have hu : u ≤ 0 := by
      have : 0 ≤ c / (2 * g) := div_nonneg hc (by positivity)
      linarith
    rw [max_eq_left hu]
    have hid :
        g * x ^ 2 + c * x - (g * 0 ^ 2 + c * 0 + g * (x - 0) ^ 2) = c * x := by
      ring
    nlinarith [mul_nonneg hc hx]

/-- Exact quadratic gap inequality for the inner minimization of `simplexQPLagrangian` over
`x ≥ 0`: for `∀ j, 0 < γ j` and `∀ j, 0 ≤ x j`,
`L(x(π), π) + ∑ j, γ_j (x_j - x_j(π))^2 ≤ L(x, π)` (`main.tex:469`). -/
theorem simplexQPLagrangian_gap {J : Type*} [Fintype J]
    {γ : J → ℝ} (hγ : ∀ j, 0 < γ j) (η : J → ℝ) (π : ℝ) {x : J → ℝ} (hx : ∀ j, 0 ≤ x j) :
    simplexQPLagrangian γ η (primalFromDual γ η π) π +
      ∑ j : J, γ j * (x j - primalFromDual γ η π j) ^ 2 ≤
      simplexQPLagrangian γ η x π := by
  unfold simplexQPLagrangian simplexQPObj
  have hrewrite : ∀ z : J → ℝ,
      (∑ j : J, (γ j * (z j) ^ 2 + η j * z j)) + π * (∑ j : J, z j - 1) =
        (∑ j : J, (γ j * (z j) ^ 2 + (η j + π) * z j)) - π := by
    intro z
    rw [mul_sub, mul_one, Finset.mul_sum, ← add_sub_assoc, ← Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hrewrite, hrewrite]
  have hsum_le :
      ∑ j : J,
        (γ j * (primalFromDual γ η π j) ^ 2 + (η j + π) * primalFromDual γ η π j +
          γ j * (x j - primalFromDual γ η π j) ^ 2) ≤
      ∑ j : J, (γ j * (x j) ^ 2 + (η j + π) * x j) :=
    Finset.sum_le_sum fun j _ ↦ quad_nonneg_min_gap (hγ j) (hx j)
  rw [Finset.sum_add_distrib] at hsum_le
  linarith

/-- Closed-form dual objective `q(π)` (Eq. `ADMMS1j`, `main.tex:473`):
`∑ j, (γ_j * max(0, (η_j + π) / (2 γ_j))^2 - (η_j + π)^2 / (4 γ_j)) - π`. -/
noncomputable def simplexQPDualObj {J : Type*} [Fintype J]
    (γ η : J → ℝ) (π : ℝ) : ℝ :=
  ∑ j : J, (γ j * (max 0 ((η j + π) / (2 * γ j))) ^ 2 - (η j + π) ^ 2 / (4 * γ j)) - π

private lemma one_dim_dual_term_eq {g c : ℝ} (hg : 0 < g) :
    g * (max 0 (-(c / (2 * g)))) ^ 2 + c * max 0 (-(c / (2 * g))) =
      g * (max 0 (c / (2 * g))) ^ 2 - c ^ 2 / (4 * g) := by
  have hgne : g ≠ 0 := ne_of_gt hg
  rcases le_total c 0 with hc | hc
  · have h1 : c / (2 * g) ≤ 0 := div_nonpos_of_nonpos_of_nonneg hc (by positivity)
    have h2 : 0 ≤ -(c / (2 * g)) := neg_nonneg.mpr h1
    rw [max_eq_right h2, max_eq_left h1]
    field_simp [hgne]
    ring
  · have h1 : 0 ≤ c / (2 * g) := div_nonneg hc (by positivity)
    have h2 : -(c / (2 * g)) ≤ 0 := neg_nonpos.mpr h1
    rw [max_eq_left h2, max_eq_right h1]
    field_simp [hgne]
    ring

/-- Substituting `x_j(π) = max(0, -(η_j + π) / (2 γ_j))` into the partial Lagrangian (Eq. `ADMMS1i`)
yields the exact closed-form dual objective (Eq. `ADMMS1j`, `main.tex:469–476`). -/
theorem simplexQPLagrangian_primalFromDual_eq_dualObj {J : Type*} [Fintype J]
    {γ : J → ℝ} (hγ : ∀ j, 0 < γ j) (η : J → ℝ) (π : ℝ) :
    simplexQPLagrangian γ η (primalFromDual γ η π) π = simplexQPDualObj γ η π := by
  unfold simplexQPLagrangian simplexQPObj simplexQPDualObj primalFromDual
  rw [mul_sub, mul_one, Finset.mul_sum, ← add_sub_assoc, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have h := one_dim_dual_term_eq (g := γ j) (c := η j + π) (hγ j)
  linarith

/-- Piecewise evaluation of each summand in `simplexQPDualObj`. -/
private lemma dual_term_eq_ite {g c : ℝ} (hg : 0 < g) :
    g * (max 0 (c / (2 * g))) ^ 2 - c ^ 2 / (4 * g) =
      if c ≤ 0 then -(c ^ 2 / (4 * g)) else 0 := by
  have hgne : g ≠ 0 := ne_of_gt hg
  split_ifs with hc
  · have h1 : c / (2 * g) ≤ 0 := div_nonpos_of_nonpos_of_nonneg hc (by positivity)
    rw [max_eq_left h1]
    ring
  · have h1 : 0 ≤ c / (2 * g) := div_nonneg (le_of_not_ge hc) (by positivity)
    rw [max_eq_right h1]
    field_simp [hgne]
    ring

/-- Equivalent negation-of-squared-hinge form of each summand in `simplexQPDualObj`. -/
private lemma dual_term_eq_neg_hinge_sq {g c : ℝ} (hg : 0 < g) :
    g * (max 0 (c / (2 * g))) ^ 2 - c ^ 2 / (4 * g) =
      -(max 0 (-c)) ^ 2 / (4 * g) := by
  rw [dual_term_eq_ite hg]
  split_ifs with hc
  · rw [max_eq_right (neg_nonneg.mpr hc), neg_sq, neg_div]
  · rw [max_eq_left (neg_nonpos.mpr (le_of_not_ge hc))]
    simp

/-- Weak duality for the sub-simplex QP: for `∀ j, 0 < γ j`, any primal feasible `x ∈ subSimplex J`
and any dual multiplier `π ≥ 0`, `simplexQPDualObj γ η π ≤ simplexQPObj γ η x`. -/
theorem simplexQP_weak_duality {J : Type*} [Fintype J]
    {γ η : J → ℝ} (hγ : ∀ j, 0 < γ j)
    {x : J → ℝ} (hx : x ∈ subSimplex J) {π : ℝ} (hπ : 0 ≤ π) :
    simplexQPDualObj γ η π ≤ simplexQPObj γ η x := by
  have hx' := mem_subSimplex_iff.mp hx
  have hgap := simplexQPLagrangian_gap hγ η π hx'.1
  rw [simplexQPLagrangian_primalFromDual_eq_dualObj hγ η] at hgap
  have hsq : 0 ≤ ∑ j : J, γ j * (x j - primalFromDual γ η π j) ^ 2 :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (le_of_lt (hγ j)) (sq_nonneg _)
  have hpen : π * (∑ j : J, x j - 1) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hπ (by linarith [hx'.2])
  unfold simplexQPLagrangian at hgap
  linarith

/-! ### Differentiability, Concavity, and KKT Strong Duality of the Dual Function -/

private lemma hasDerivAt_neg_max_neg_sq (η : ℝ) (π : ℝ) :
    HasDerivAt (fun t : ℝ ↦ -(max 0 (-(η + t))) ^ 2) (2 * max 0 (-(η + π))) π := by
  rw [hasDerivAt_iff_isLittleO]
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  filter_upwards [Metric.ball_mem_nhds π hε] with t ht
  rw [Metric.mem_ball, Real.dist_eq] at ht
  rw [Real.norm_eq_abs, Real.norm_eq_abs]
  set a := max 0 (-(η + π))
  set b := max 0 (-(η + t))
  have hbound : |(-(b ^ 2) - -(a ^ 2)) - (t - π) * (2 * a)| ≤ |t - π| ^ 2 := by
    -- Case split on signs of `η + π` and `η + t`.
    rcases le_total (η + π) 0 with hp | hp
    · have ha_eq : a = -(η + π) := max_eq_right (by linarith)
      rcases le_total (η + t) 0 with ht' | ht'
      · have hb_eq : b = -(η + t) := max_eq_right (by linarith)
        have hcalc : (-(b ^ 2) - -(a ^ 2)) - (t - π) * (2 * a) = -(t - π) ^ 2 := by
          rw [ha_eq, hb_eq]; ring
        rw [hcalc, abs_neg, abs_pow, sq_abs]
      · have hb_eq : b = 0 := max_eq_left (by linarith)
        have hcalc2 : (-(b ^ 2) - -(a ^ 2)) - (t - π) * (2 * a) =
            (η + t) ^ 2 - (t - π) ^ 2 := by
          rw [ha_eq, hb_eq]; ring
        rw [hcalc2]
        have hle1 : (η + t) ^ 2 ≤ (t - π) ^ 2 := by
          have : 0 ≤ η + t := ht'
          have : η + t ≤ t - π := by linarith
          nlinarith
        have hle2 : 0 ≤ (η + t) ^ 2 := sq_nonneg _
        rw [abs_le]
        constructor <;> nlinarith [sq_abs (t - π)]
    · have ha_eq : a = 0 := max_eq_left (by linarith)
      rcases le_total (η + t) 0 with ht' | ht'
      · have hb_eq : b = -(η + t) := max_eq_right (by linarith)
        have hcalc : (-(b ^ 2) - -(a ^ 2)) - (t - π) * (2 * a) = -(η + t) ^ 2 := by
          rw [ha_eq, hb_eq]; ring
        rw [hcalc, abs_neg, abs_of_nonneg (sq_nonneg _)]
        have hle : -(η + t) ≤ -(t - π) := by linarith
        have hnn : 0 ≤ -(η + t) := by linarith
        have : (η + t) ^ 2 ≤ (t - π) ^ 2 := by nlinarith
        simpa only [sq_abs] using this
      · have hb_eq : b = 0 := max_eq_left (by linarith)
        rw [ha_eq, hb_eq]
        simp [sq_nonneg]
  have hgoal : |(-(b ^ 2) - -(a ^ 2)) - (t - π) * (2 * a)| ≤ ε * |t - π| := by
    calc |(-(b ^ 2) - -(a ^ 2)) - (t - π) * (2 * a)|
        ≤ |t - π| ^ 2 := hbound
      _ = |t - π| * |t - π| := sq _
      _ ≤ ε * |t - π| := mul_le_mul_of_nonneg_right (le_of_lt ht) (abs_nonneg _)
  simpa only [a, b, smul_eq_mul] using hgoal

/-- The dual objective `simplexQPDualObj γ η` is everywhere differentiable on `ℝ` with
exact derivative `q'(π) = ∑ j, x_j(π) - 1`. -/
theorem hasDerivAt_simplexQPDualObj {J : Type*} [Fintype J]
    {γ : J → ℝ} (hγ : ∀ j, 0 < γ j) (η : J → ℝ) (π : ℝ) :
    HasDerivAt (simplexQPDualObj γ η) (∑ j : J, primalFromDual γ η π j - 1) π := by
  have heq : simplexQPDualObj γ η = fun t ↦
      (∑ j : J, -(max 0 (-(η j + t))) ^ 2 / (4 * γ j)) - t := by
    funext t
    unfold simplexQPDualObj
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ dual_term_eq_neg_hinge_sq (hγ j)
  rw [heq]
  have hsum :
      HasDerivAt (fun t ↦ ∑ j : J, -(max 0 (-(η j + t))) ^ 2 / (4 * γ j))
        (∑ j : J, primalFromDual γ η π j) π := by
    have h := HasDerivAt.fun_sum (u := (Finset.univ : Finset J))
      (A := fun j t ↦ -(max 0 (-(η j + t))) ^ 2 / (4 * γ j))
      (A' := fun j ↦ (2 * max 0 (-(η j + π))) / (4 * γ j))
      (fun j _ ↦ (hasDerivAt_neg_max_neg_sq (η j) π).div_const (4 * γ j))
    convert h using 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    unfold primalFromDual
    have hgj : 0 < γ j := hγ j
    have hgne : γ j ≠ 0 := ne_of_gt hgj
    rcases le_total (η j + π) 0 with hc | hc
    · have h1 : 0 ≤ -(η j + π) := by linarith
      have h2 : 0 ≤ -((η j + π) / (2 * γ j)) := by
        rw [neg_nonneg]; exact div_nonpos_of_nonpos_of_nonneg hc (by positivity)
      rw [max_eq_right h1, max_eq_right h2]
      field_simp [hgne]
      ring
    · have h1 : -(η j + π) ≤ 0 := by linarith
      have h2 : -((η j + π) / (2 * γ j)) ≤ 0 := by
        rw [neg_nonpos]; exact div_nonneg hc (by positivity)
      rw [max_eq_left h1, max_eq_left h2]
      simp
  exact hsum.sub (hasDerivAt_id π)

/-- The dual objective `simplexQPDualObj γ η` is concave on `ℝ` (`main.tex:478`). -/
theorem simplexQPDualObj_concaveOn {J : Type*} [Fintype J]
    {γ η : J → ℝ} (hγ : ∀ j, 0 < γ j) :
    ConcaveOn ℝ Set.univ (simplexQPDualObj γ η) := by
  refine ⟨convex_univ, fun π₁ _ π₂ _ a b ha hb hab ↦ ?_⟩
  simp only [simplexQPDualObj, smul_eq_mul]
  have hlin : a * π₁ + b * π₂ = a * π₁ + b * π₂ := rfl
  have hterm : ∀ j : J,
      a * (γ j * max 0 ((η j + π₁) / (2 * γ j)) ^ 2 - (η j + π₁) ^ 2 / (4 * γ j)) +
        b * (γ j * max 0 ((η j + π₂) / (2 * γ j)) ^ 2 - (η j + π₂) ^ 2 / (4 * γ j)) ≤
      γ j * max 0 ((η j + (a * π₁ + b * π₂)) / (2 * γ j)) ^ 2 -
        (η j + (a * π₁ + b * π₂)) ^ 2 / (4 * γ j) := by
    intro j
    rw [dual_term_eq_neg_hinge_sq (hγ j), dual_term_eq_neg_hinge_sq (hγ j),
      dual_term_eq_neg_hinge_sq (hγ j)]
    have h4g : 0 < 4 * γ j := by linarith [hγ j]
    have hcomb : -(η j + (a * π₁ + b * π₂)) = a * (-(η j + π₁)) + b * (-(η j + π₂)) := by
      have hb' : b = 1 - a := by linarith
      rw [hb']; ring
    have hmax_le :
        max 0 (-(η j + (a * π₁ + b * π₂))) ≤
          a * max 0 (-(η j + π₁)) + b * max 0 (-(η j + π₂)) := by
      rw [hcomb]
      refine max_le (add_nonneg (mul_nonneg ha (le_max_left 0 _)) (mul_nonneg hb (le_max_left 0 _)))
        ?_
      exact add_le_add (mul_le_mul_of_nonneg_left (le_max_right 0 _) ha)
        (mul_le_mul_of_nonneg_left (le_max_right 0 _) hb)
    have hsq_le1 :
        max 0 (-(η j + (a * π₁ + b * π₂))) ^ 2 ≤
          (a * max 0 (-(η j + π₁)) + b * max 0 (-(η j + π₂))) ^ 2 := by
      have hnn := le_max_left (0 : ℝ) (-(η j + (a * π₁ + b * π₂)))
      nlinarith
    have hsq_le2 :
        (a * max 0 (-(η j + π₁)) + b * max 0 (-(η j + π₂))) ^ 2 ≤
          a * max 0 (-(η j + π₁)) ^ 2 + b * max 0 (-(η j + π₂)) ^ 2 := by
      have hb' : b = 1 - a := by linarith
      have hid :
          a * max 0 (-(η j + π₁)) ^ 2 + b * max 0 (-(η j + π₂)) ^ 2 -
            (a * max 0 (-(η j + π₁)) + b * max 0 (-(η j + π₂))) ^ 2 =
          a * b * (max 0 (-(η j + π₁)) - max 0 (-(η j + π₂))) ^ 2 := by
        rw [hb']; ring
      nlinarith [mul_nonneg ha hb, sq_nonneg (max 0 (-(η j + π₁)) - max 0 (-(η j + π₂)))]
    have hsq_le := hsq_le1.trans hsq_le2
    have hdiv := div_le_div_of_nonneg_right hsq_le (le_of_lt h4g)
    have hdiv_eq :
        (a * max 0 (-(η j + π₁)) ^ 2 + b * max 0 (-(η j + π₂)) ^ 2) / (4 * γ j) =
          a * (max 0 (-(η j + π₁)) ^ 2 / (4 * γ j)) +
            b * (max 0 (-(η j + π₂)) ^ 2 / (4 * γ j)) := by
      ring
    simp only [neg_div]
    linarith [hdiv, hdiv_eq]
  have hsum := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ hterm j
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  linarith

/-- KKT sufficiency and strong duality for the sub-simplex QP: if `π* ≥ 0` satisfies primal
feasibility `∑ j, x_j(π*) ≤ 1` and complementary slackness `π* (∑ j, x_j(π*) - 1) = 0`, then
`x(π*)` is the unique global minimizer of `simplexQPObj` on `subSimplex J`, `π*` is a global
maximizer of `simplexQPDualObj` on `[0, ∞)`, and strong duality holds. -/
theorem simplexQP_kkt_optimality {J : Type*} [Fintype J]
    {γ η : J → ℝ} (hγ : ∀ j, 0 < γ j) {πstar : ℝ}
    (hπ : 0 ≤ πstar)
    (hsum : ∑ j : J, primalFromDual γ η πstar j ≤ 1)
    (hcomp : πstar * (∑ j : J, primalFromDual γ η πstar j - 1) = 0) :
    primalFromDual γ η πstar ∈ subSimplex J ∧
    simplexQPObj γ η (primalFromDual γ η πstar) = simplexQPDualObj γ η πstar ∧
    IsMinOn (simplexQPObj γ η) (subSimplex J) (primalFromDual γ η πstar) ∧
    (∀ x ∈ subSimplex J,
      simplexQPObj γ η x ≤ simplexQPObj γ η (primalFromDual γ η πstar) →
        x = primalFromDual γ η πstar) ∧
    IsMaxOn (simplexQPDualObj γ η) (Set.Ici 0) πstar := by
  have hfeas : primalFromDual γ η πstar ∈ subSimplex J :=
    mem_subSimplex_iff.mpr ⟨primalFromDual_nonneg γ η πstar, hsum⟩
  have hsd : simplexQPObj γ η (primalFromDual γ η πstar) = simplexQPDualObj γ η πstar := by
    rw [← simplexQPLagrangian_primalFromDual_eq_dualObj hγ η]
    unfold simplexQPLagrangian
    linarith
  have hmin : IsMinOn (simplexQPObj γ η) (subSimplex J) (primalFromDual γ η πstar) := by
    intro x hx
    rw [hsd]
    exact simplexQP_weak_duality hγ hx hπ
  have huniq : ∀ x ∈ subSimplex J,
      simplexQPObj γ η x ≤ simplexQPObj γ η (primalFromDual γ η πstar) →
        x = primalFromDual γ η πstar := by
    intro x hx hle
    have hx' := mem_subSimplex_iff.mp hx
    have hgap := simplexQPLagrangian_gap hγ η πstar hx'.1
    have hpen : πstar * (∑ j : J, x j - 1) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hπ (by linarith [hx'.2])
    unfold simplexQPLagrangian at hgap
    have hsum_sq_le : ∑ j : J, γ j * (x j - primalFromDual γ η πstar j) ^ 2 ≤ 0 := by linarith
    have hsum_sq_zero : ∑ j : J, γ j * (x j - primalFromDual γ η πstar j) ^ 2 = 0 :=
      le_antisymm hsum_sq_le
        (Finset.sum_nonneg fun j _ ↦ mul_nonneg (le_of_lt (hγ j)) (sq_nonneg _))
    funext j
    have hj0 : γ j * (x j - primalFromDual γ η πstar j) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg
        (fun k _ ↦ mul_nonneg (le_of_lt (hγ k)) (sq_nonneg _))).mp
        hsum_sq_zero j (Finset.mem_univ j)
    have hsq0 : (x j - primalFromDual γ η πstar j) ^ 2 = 0 :=
      (mul_eq_zero.mp hj0).resolve_left (ne_of_gt (hγ j))
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
  have hmax : IsMaxOn (simplexQPDualObj γ η) (Set.Ici 0) πstar := by
    intro π hπ'
    rw [← hsd]
    exact simplexQP_weak_duality hγ hfeas hπ'
  exact ⟨hfeas, hsd, hmin, huniq, hmax⟩

/-- First-order KKT necessity for any dual maximizer `π* ≥ 0` of `simplexQPDualObj` on `[0, ∞)`:
primal feasibility `∑ j, x_j(π*) ≤ 1` and complementary slackness `π* (∑ j, x_j(π*) - 1) = 0`. -/
theorem dual_isMaxOn_implies_kkt {J : Type*} [Fintype J]
    {γ η : J → ℝ} (hγ : ∀ j, 0 < γ j) {πstar : ℝ}
    (hπ : 0 ≤ πstar) (hmax : IsMaxOn (simplexQPDualObj γ η) (Set.Ici 0) πstar) :
    ∑ j : J, primalFromDual γ η πstar j ≤ 1 ∧
    πstar * (∑ j : J, primalFromDual γ η πstar j - 1) = 0 := by
  have hderiv := hasDerivAt_simplexQPDualObj hγ η πstar
  have hle : ∑ j : J, primalFromDual γ η πstar j - 1 ≤ 0 := by
    by_contra hgt
    push Not at hgt
    set d := ∑ j : J, primalFromDual γ η πstar j - 1
    have hlo := Asymptotics.isLittleO_iff.mp (hasDerivAt_iff_isLittleO.mp hderiv) (half_pos hgt)
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hlo
    set t := πstar + δ / 2
    have ht_dist : dist t πstar < δ := by
      rw [Real.dist_eq]
      have : t - πstar = δ / 2 := by simp [t]
      rw [this, abs_of_pos (half_pos hδ)]
      linarith
    have hbd := hball ht_dist
    simp only [Real.norm_eq_abs, smul_eq_mul] at hbd
    have hsub : t - πstar = δ / 2 := by simp [t]
    rw [hsub, abs_of_pos (half_pos hδ)] at hbd
    have hqgt : simplexQPDualObj γ η πstar < simplexQPDualObj γ η t := by
      have h1 := (abs_le.mp hbd).1
      nlinarith [half_pos hgt, half_pos hδ]
    have hqle : simplexQPDualObj γ η t ≤ simplexQPDualObj γ η πstar :=
      hmax (by change 0 ≤ t; linarith [hπ, half_pos hδ])
    linarith
  refine ⟨by linarith, ?_⟩
  rcases eq_or_lt_of_le hπ with rfl | hpos
  · simp
  · have hloc : IsLocalMax (simplexQPDualObj γ η) πstar :=
      hmax.isLocalMax (Ici_mem_nhds hpos)
    have hzero : ∑ j : J, primalFromDual γ η πstar j - 1 = 0 :=
      hloc.hasDerivAt_eq_zero hderiv
    rw [hzero, mul_zero]

/-! ### Piecewise-Quadratic Form and Closed-Form Interval Maximizer (`ADMMS1k`–`ADMMS1m`) -/

/-- Active coordinate set `J' = {j | η_j ≤ -b}` on an interval `[a, b]` between consecutive
thresholds (`main.tex:484, 492`). -/
noncomputable def activeSet {J : Type*} [Fintype J] (η : J → ℝ) (b : ℝ) : Finset J :=
  by
    classical
    exact Finset.univ.filter (fun j ↦ η j ≤ -b)

/-- Piecewise-quadratic dual objective on an interval with active set `S`
(Eq. `ADMMS1k`, `main.tex:482`): `∑_{j ∈ S} -(η_j + π)^2 / (4 γ_j) - π`. -/
noncomputable def intervalQuadObj {J : Type*} (γ η : J → ℝ) (S : Finset J) (π : ℝ) : ℝ :=
  ∑ j ∈ S, -((η j + π) ^ 2 / (4 * γ j)) - π

/-- Expanded quadratic polynomial form (Eq. `ADMMS1m`, `main.tex:499`):
`-(∑_{j ∈ S} 1/(4γ_j)) π^2 - (∑_{j ∈ S} η_j/(2γ_j) + 1) π - ∑_{j ∈ S} η_j^2/(4γ_j)`. -/
theorem intervalQuadObj_expanded {J : Type*} {γ η : J → ℝ} (S : Finset J)
    (hγ : ∀ j ∈ S, γ j ≠ 0) (π : ℝ) :
    intervalQuadObj γ η S π =
      -(∑ j ∈ S, 1 / (4 * γ j)) * π ^ 2 -
        (∑ j ∈ S, η j / (2 * γ j) + 1) * π -
        ∑ j ∈ S, (η j) ^ 2 / (4 * γ j) := by
  unfold intervalQuadObj
  have h1 :
      -(∑ j ∈ S, 1 / (4 * γ j)) * π ^ 2 - (∑ j ∈ S, η j / (2 * γ j) + 1) * π -
        ∑ j ∈ S, (η j) ^ 2 / (4 * γ j) =
      ∑ j ∈ S, (-(1 / (4 * γ j)) * π ^ 2 - (η j / (2 * γ j)) * π - (η j) ^ 2 / (4 * γ j)) -
        π := by
    simp only [Finset.sum_sub_distrib, ← Finset.sum_mul, Finset.sum_neg_distrib]
    ring
  rw [h1]
  congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hgj := hγ j hj
  field_simp [hgj]
  ring

/-- On any interval `[a, b]` containing no threshold `-η_j` in `(a, b)`, `simplexQPDualObj γ η π`
agrees identically with `intervalQuadObj γ η (activeSet η b) π` (Eq. `ADMMS1k`,
`main.tex:480–486`). -/
theorem simplexQPDualObj_eq_intervalQuadObj {J : Type*} [Fintype J]
    {γ η : J → ℝ} (hγ : ∀ j, 0 < γ j) {a b π : ℝ}
    (hno : ∀ j, -η j ≤ a ∨ b ≤ -η j) (hπ : π ∈ Set.Icc a b) :
    simplexQPDualObj γ η π = intervalQuadObj γ η (activeSet η b) π := by
  classical
  unfold simplexQPDualObj intervalQuadObj activeSet
  congr 1
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : J ↦ η j ≤ -b)]
  have h_in :
      ∑ j ∈ Finset.univ.filter (fun j : J ↦ η j ≤ -b),
        (γ j * max 0 ((η j + π) / (2 * γ j)) ^ 2 - (η j + π) ^ 2 / (4 * γ j)) =
      ∑ j ∈ Finset.univ.filter (fun j : J ↦ η j ≤ -b), -((η j + π) ^ 2 / (4 * γ j)) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjb : η j ≤ -b := (Finset.mem_filter.mp hj).2
    rw [dual_term_eq_ite (hγ j)]
    simp only [show η j + π ≤ 0 by linarith [hπ.2], ↓reduceIte]
  have h_out :
      ∑ j ∈ Finset.univ.filter (fun j : J ↦ ¬ η j ≤ -b),
        (γ j * max 0 ((η j + π) / (2 * γ j)) ^ 2 - (η j + π) ^ 2 / (4 * γ j)) = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hjnb : -b < η j := lt_of_not_ge (Finset.mem_filter.mp hj).2
    have hja : -η j ≤ a := (hno j).resolve_right (by linarith)
    rw [dual_term_eq_ite (hγ j)]
    split_ifs with hle
    · have h0 : η j + π = 0 := by linarith [hπ.1]
      simp [h0]
    · rfl
  rw [h_in, h_out, add_zero]

/-- Closed-form interval maximizer (Eq. `ADMMS1l`, `main.tex:491`):
`π* = max(a, min(b, -(∑_{j ∈ J'} (η_j / (2γ_j)) + 1) / (∑_{j ∈ J'} 1 / (2γ_j))))`. -/
noncomputable def intervalOptPi {J : Type*} [Fintype J]
    (γ η : J → ℝ) (a b : ℝ) : ℝ :=
  max a (min b
    (-((∑ j ∈ activeSet η b, η j / (2 * γ j) + 1) /
      (∑ j ∈ activeSet η b, 1 / (2 * γ j)))))

/-- `intervalOptPi γ η a b` lies in `[a, b]` whenever `a ≤ b`. -/
theorem intervalOptPi_mem_Icc {J : Type*} [Fintype J]
    (γ η : J → ℝ) {a b : ℝ} (hab : a ≤ b) :
    intervalOptPi γ η a b ∈ Set.Icc a b := by
  unfold intervalOptPi
  exact ⟨le_max_left a _, max_le hab (min_le_left b _)⟩

/-- For any concave quadratic `q(π) = -A π^2 - B π - C` with `A > 0`, the clamped vertex
`max a (min b (-B / (2A)))` maximizes `q` over `[a, b]`. -/
private lemma quad_clamped_vertex_isMaxOn {A B C a b : ℝ} (hA : 0 < A) (hab : a ≤ b) :
    IsMaxOn (fun π ↦ -A * π ^ 2 - B * π - C) (Set.Icc a b) (max a (min b (-(B / (2 * A))))) := by
  rw [isMaxOn_iff]
  intro π hπ
  set p₀ := -(B / (2 * A))
  set p := max a (min b p₀)
  have h2A : 2 * A ≠ 0 := by positivity
  have hcomp : ∀ t : ℝ, -A * t ^ 2 - B * t - C = -A * (t - p₀) ^ 2 + (A * p₀ ^ 2 - C) := by
    intro t
    simp only [p₀]
    field_simp [h2A]
    ring
  rw [hcomp π, hcomp p]
  have hdist : (p - p₀) ^ 2 ≤ (π - p₀) ^ 2 := by
    rcases le_total p₀ a with h1 | h1
    · have hp : p = a := by
        simp only [p]
        rw [min_eq_right (h1.trans hab), max_eq_left h1]
      rw [hp]
      have : 0 ≤ a - p₀ := by linarith
      have : a - p₀ ≤ π - p₀ := by linarith [hπ.1]
      nlinarith
    · rcases le_total p₀ b with h2 | h2
      · have hp : p = p₀ := by
          simp only [p]
          rw [min_eq_right h2, max_eq_right h1]
        rw [hp, sub_self, sq]
        nlinarith [sq_nonneg (π - p₀)]
      · have hp : p = b := by
          simp only [p]
          rw [min_eq_left h2, max_eq_right hab]
        rw [hp]
        have : 0 ≤ p₀ - b := by linarith
        have : p₀ - b ≤ p₀ - π := by linarith [hπ.2]
        nlinarith
  nlinarith

/-- On any threshold-free interval `[a, b]` with nonempty active set `activeSet η b`,
`intervalOptPi γ η a b` (Eq. `ADMMS1l`, `main.tex:491`) maximizes `simplexQPDualObj γ η` on
`[a, b]`. -/
theorem intervalOptPi_isMaxOn {J : Type*} [Fintype J]
    {γ η : J → ℝ} (hγ : ∀ j, 0 < γ j) {a b : ℝ} (hab : a ≤ b)
    (hno : ∀ j, -η j ≤ a ∨ b ≤ -η j) (hne : (activeSet η b).Nonempty) :
    IsMaxOn (simplexQPDualObj γ η) (Set.Icc a b) (intervalOptPi γ η a b) := by
  set S := activeSet η b
  set A := ∑ j ∈ S, 1 / (4 * γ j)
  set B := ∑ j ∈ S, η j / (2 * γ j) + 1
  set C := ∑ j ∈ S, (η j) ^ 2 / (4 * γ j)
  have hA_pos : 0 < A := by
    refine Finset.sum_pos (fun j _ ↦ by positivity [hγ j]) hne
  have h2A_eq : 2 * A = ∑ j ∈ S, 1 / (2 * γ j) := by
    simp only [A, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hgj : γ j ≠ 0 := ne_of_gt (hγ j)
    field_simp [hgj]
    ring
  rw [isMaxOn_iff]
  intro π hπ
  have hp_mem : intervalOptPi γ η a b ∈ Set.Icc a b := intervalOptPi_mem_Icc γ η hab
  rw [simplexQPDualObj_eq_intervalQuadObj hγ hno hπ,
    simplexQPDualObj_eq_intervalQuadObj hγ hno hp_mem,
    intervalQuadObj_expanded S (fun j _ ↦ ne_of_gt (hγ j)) π,
    intervalQuadObj_expanded S (fun j _ ↦ ne_of_gt (hγ j)) (intervalOptPi γ η a b)]
  have hopt_eq : intervalOptPi γ η a b = max a (min b (-(B / (2 * A)))) := by
    unfold intervalOptPi
    rw [h2A_eq]
  rw [hopt_eq]
  exact quad_clamped_vertex_isMaxOn (C := C) hA_pos hab hπ

/-! ### Exact Sorted-Breakpoint Solver and Global Optimality (`main.tex:478–505`) -/

/-- Consecutive adjacent pairs `[(t₀, t₁), (t₁, t₂), ...]` of a list. -/
def consecutivePairs : List ℝ → List (ℝ × ℝ)
  | [] => []
  | [_] => []
  | a :: b :: rest => (a, b) :: consecutivePairs (b :: rest)

/-- Number of consecutive pairs is at most `l.length - 1`. -/
theorem consecutivePairs_length (l : List ℝ) :
    (consecutivePairs l).length = l.length - 1 := by
  match l with
  | [] => rfl
  | [_] => rfl
  | a :: b :: rest =>
      simp only [consecutivePairs, List.length_cons, consecutivePairs_length (b :: rest)]
      omega

/-- Sorted non-negative breakpoint list `{0} ∪ {max(0, -η_j) | j ∈ J}` in strictly ascending
order. Including `0` ensures the initial interval `[0, min(-η_j > 0)]` is searched alongside all
positive threshold intervals `[−η_{j'}, −η_{j'+1}]`. -/
noncomputable def sortedBreakpoints {J : Type*} [Fintype J] (η : J → ℝ) : List ℝ :=
  by
    classical
    exact (insert (0 : ℝ) (Finset.univ.image (fun j : J ↦ max 0 (-η j)))).sort (· ≤ ·)

/-- Candidate dual multipliers produced by evaluating Eq. (`ADMMS1l`) on every consecutive
interval of `sortedBreakpoints η`, together with `0`. -/
noncomputable def candidatePis {J : Type*} [Fintype J] (γ η : J → ℝ) : List ℝ :=
  0 :: (consecutivePairs (sortedBreakpoints η)).map (fun p ↦ intervalOptPi γ η p.1 p.2)

/-- Exact bound on the number of candidate dual multipliers (`≤ |J| + 1`, i.e., at most `|J|`
consecutive breakpoint intervals after sorting `≤ |J| + 1` breakpoints, `main.tex:505`). -/
theorem candidatePis_length_le {J : Type*} [Fintype J] (γ η : J → ℝ) :
    (candidatePis γ η).length ≤ Fintype.card J + 1 := by
  classical
  unfold candidatePis sortedBreakpoints
  rw [List.length_cons, List.length_map, consecutivePairs_length, Finset.length_sort]
  have hcard :
      (insert (0 : ℝ) (Finset.univ.image (fun j : J ↦ max 0 (-η j)))).card ≤
        Fintype.card J + 1 := by
    calc (insert (0 : ℝ) (Finset.univ.image (fun j : J ↦ max 0 (-η j)))).card
        ≤ (Finset.univ.image (fun j : J ↦ max 0 (-η j))).card + 1 := Finset.card_insert_le _ _
      _ ≤ Finset.univ.card + 1 := Nat.add_le_add_right Finset.card_image_le 1
      _ = Fintype.card J + 1 := by rw [Finset.card_univ]
  omega

/-- Pick the element maximizing `f` from a nonempty candidate list, initialized at `init`. -/
noncomputable def argmaxList (f : ℝ → ℝ) (init : ℝ) : List ℝ → ℝ
  | [] => init
  | x :: xs =>
      let best := argmaxList f init xs
      if f best ≤ f x then x else best

private lemma argmaxList_mem {f : ℝ → ℝ} {init : ℝ} {l : List ℝ} :
    argmaxList f init l = init ∨ argmaxList f init l ∈ l := by
  induction l with
  | nil => exact Or.inl rfl
  | cons x xs ih =>
      unfold argmaxList
      dsimp only
      split_ifs
      · exact Or.inr (List.mem_cons_self ..)
      · rcases ih with h | h
        · exact Or.inl h
        · exact Or.inr (List.mem_cons_of_mem x h)

private lemma argmaxList_ge_init {f : ℝ → ℝ} {init : ℝ} {l : List ℝ} :
    f init ≤ f (argmaxList f init l) := by
  induction l with
  | nil => exact le_refl _
  | cons x xs ih =>
      unfold argmaxList
      dsimp only
      split_ifs with h
      · exact ih.trans h
      · exact ih

private lemma argmaxList_ge_mem {f : ℝ → ℝ} {init : ℝ} {l : List ℝ} {x : ℝ} (hx : x ∈ l) :
    f x ≤ f (argmaxList f init l) := by
  induction l with
  | nil => cases hx
  | cons y ys ih =>
      unfold argmaxList
      dsimp only
      rcases List.mem_cons.mp hx with rfl | hys
      · split_ifs with h
        · exact le_refl _
        · exact le_of_not_ge h
      · split_ifs with h
        · exact (ih hys).trans h
        · exact ih hys

/-- Exact dual multiplier `π*` selected by maximizing `simplexQPDualObj` over `candidatePis`
(`main.tex:503`). -/
noncomputable def solveDualPi {J : Type*} [Fintype J] (γ η : J → ℝ) : ℝ :=
  argmaxList (simplexQPDualObj γ η) 0 (candidatePis γ η)

/-- Exact primal solution `x_j* = max(0, -(η_j + π*) / (2 γ_j))` returned by the Section 3.3
accelerated solver (`main.tex:503`). -/
noncomputable def solveSimplexQP {J : Type*} [Fintype J] (γ η : J → ℝ) : J → ℝ :=
  primalFromDual γ η (solveDualPi γ η)

/-- Primal recovery identity for `solveSimplexQP`. -/
theorem solveSimplexQP_eq_primalFromDual {J : Type*} [Fintype J] (γ η : J → ℝ) :
    solveSimplexQP γ η = primalFromDual γ η (solveDualPi γ η) := by
  rfl

private lemma mem_sortedBreakpoints_iff {J : Type*} [Fintype J] (η : J → ℝ) (t : ℝ) :
    t ∈ sortedBreakpoints η ↔ t = 0 ∨ ∃ j : J, max 0 (-η j) = t := by
  classical
  unfold sortedBreakpoints
  simp [Finset.mem_sort]

private lemma sortedBreakpoints_nonneg {J : Type*} [Fintype J] (η : J → ℝ) {t : ℝ}
    (ht : t ∈ sortedBreakpoints η) : 0 ≤ t := by
  rcases (mem_sortedBreakpoints_iff η t).mp ht with rfl | ⟨j, rfl⟩
  · exact le_refl 0
  · exact le_max_left 0 _

private lemma consecutivePairs_lt_and_no_between {l : List ℝ} (hsort : l.Pairwise (· < ·))
    {a b : ℝ} (hp : (a, b) ∈ consecutivePairs l) :
    a ∈ l ∧ b ∈ l ∧ a < b ∧ ∀ x ∈ l, x ≤ a ∨ b ≤ x := by
  match l with
  | [] => simp [consecutivePairs] at hp
  | [_] => simp [consecutivePairs] at hp
  | x :: y :: rest =>
      rw [List.pairwise_cons] at hsort
      rcases List.mem_cons.mp hp with hhead | htail
      · injection hhead with hax hby
        subst hax; subst hby
        refine ⟨List.mem_cons_self .., List.mem_cons_of_mem _ (List.mem_cons_self ..),
          hsort.1 b (List.mem_cons_self ..), fun z hz ↦ ?_⟩
        rcases List.mem_cons.mp hz with rfl | hz'
        · exact Or.inl (le_refl _)
        · rcases List.mem_cons.mp hz' with rfl | hz''
          · exact Or.inr (le_refl _)
          · exact Or.inr (le_of_lt ((List.pairwise_cons.mp hsort.2).1 z hz''))
      · obtain ⟨ha, hb, hab, hno⟩ := consecutivePairs_lt_and_no_between hsort.2 htail
        refine ⟨List.mem_cons_of_mem _ ha, List.mem_cons_of_mem _ hb, hab, fun z hz ↦ ?_⟩
        rcases List.mem_cons.mp hz with rfl | hz'
        · exact Or.inl (le_of_lt (hsort.1 a ha))
        · exact hno z hz'

private lemma exists_consecutivePair_cover {l : List ℝ} (hl : l ≠ [])
    {π : ℝ} (hlo : l.head hl ≤ π) (hhi : π ≤ l.getLast hl) :
    π = l.head hl ∨ ∃ p ∈ consecutivePairs l, π ∈ Set.Icc p.1 p.2 := by
  match l with
  | [] => exact absurd rfl hl
  | [x] =>
      simp only [List.head_cons, List.getLast_singleton] at hlo hhi
      exact Or.inl (le_antisymm hhi hlo)
  | x :: y :: rest =>
      simp only [List.head_cons] at hlo
      by_cases hxy : π ≤ y
      · exact Or.inr ⟨(x, y), List.mem_cons_self .., hlo, hxy⟩
      · have hgt : y ≤ π := le_of_not_ge hxy
        have hhi' : π ≤ (y :: rest).getLast (List.cons_ne_nil _ _) := by
          simpa only [List.getLast_cons (List.cons_ne_nil y rest)] using hhi
        rcases exists_consecutivePair_cover (List.cons_ne_nil y rest) hgt hhi' with
          heq | ⟨p, hp, hmem⟩
        · exact Or.inr ⟨(x, y), List.mem_cons_self .., hlo, by simpa using le_of_eq heq⟩
        · exact Or.inr ⟨p, List.mem_cons_of_mem _ hp, hmem⟩

private lemma sortedBreakpoints_pairwise_lt {J : Type*} [Fintype J] (η : J → ℝ) :
    (sortedBreakpoints η).Pairwise (· < ·) := by
  classical
  unfold sortedBreakpoints
  set S := insert (0 : ℝ) (Finset.univ.image (fun j : J ↦ max 0 (-η j)))
  have hle := Finset.pairwise_sort S (· ≤ ·)
  have hnd := Finset.sort_nodup S (· ≤ ·)
  exact List.pairwise_iff_getElem.mpr fun i j hi hj hij ↦
    lt_of_le_of_ne (List.pairwise_iff_getElem.mp hle i j hi hj hij)
      (List.pairwise_iff_getElem.mp hnd i j hi hj hij)

/-- Every candidate in `candidatePis` is nonnegative, hence `0 ≤ solveDualPi γ η`. -/
theorem solveDualPi_nonneg {J : Type*} [Fintype J] (γ η : J → ℝ) :
    0 ≤ solveDualPi γ η := by
  set p := solveDualPi γ η
  have hmem0 : p = 0 ∨ p ∈ candidatePis γ η :=
    argmaxList_mem (f := simplexQPDualObj γ η) (init := 0) (l := candidatePis γ η)
  rcases hmem0 with h0 | hmem
  · rw [h0]
  · unfold candidatePis at hmem
    rcases List.mem_cons.mp hmem with h0 | hmap
    · rw [h0]
    · rcases List.mem_map.mp hmap with ⟨⟨a, b⟩, hp, hval⟩
      rw [← hval]
      have hsort := sortedBreakpoints_pairwise_lt η
      obtain ⟨ha_mem, _, hab, _⟩ := consecutivePairs_lt_and_no_between hsort hp
      have ha0 : 0 ≤ a := sortedBreakpoints_nonneg η ha_mem
      exact ha0.trans (intervalOptPi_mem_Icc γ η (le_of_lt hab)).1

/-- Global dual optimality of `solveDualPi` (Section 3.3, `main.tex:478–505`): for `∀ j, 0 < γ j`,
`solveDualPi γ η` globally maximizes `simplexQPDualObj γ η` over all `π ≥ 0`. -/
theorem solveDualPi_isMaxOn {J : Type*} [Fintype J]
    {γ η : J → ℝ} (hγ : ∀ j, 0 < γ j) :
    IsMaxOn (simplexQPDualObj γ η) (Set.Ici 0) (solveDualPi γ η) := by
  classical
  have hsort := sortedBreakpoints_pairwise_lt η
  have h0_mem : (0 : ℝ) ∈ sortedBreakpoints η :=
    (mem_sortedBreakpoints_iff η 0).mpr (Or.inl rfl)
  have hne : sortedBreakpoints η ≠ [] := List.ne_nil_of_mem h0_mem
  have hhead : (sortedBreakpoints η).head hne = 0 := by
    have hle0 : (sortedBreakpoints η).head hne ≤ 0 := by
      have h0_cons : (0 : ℝ) ∈ (sortedBreakpoints η).head hne :: (sortedBreakpoints η).tail := by
        simpa only [List.cons_head_tail hne] using h0_mem
      rcases List.mem_cons.mp h0_cons with h | htail
      · exact le_of_eq h.symm
      · have hpw := hsort
        rw [← List.cons_head_tail hne, List.pairwise_cons] at hpw
        exact le_of_lt (hpw.1 0 htail)
    exact le_antisymm hle0 (sortedBreakpoints_nonneg η (List.head_mem hne))
  have hlast_ge : ∀ t ∈ sortedBreakpoints η, t ≤ (sortedBreakpoints η).getLast hne := by
    intro t ht
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp ht
    rw [List.getLast_eq_getElem]
    rcases eq_or_lt_of_le (Nat.le_sub_one_of_lt hk) with heq | hlt
    · simp [heq]
    · exact le_of_lt (List.pairwise_iff_getElem.mp hsort k _ hk
        (Nat.sub_lt (List.length_pos_of_ne_nil hne) Nat.zero_lt_one) hlt)
  -- Show every `π ∈ [0, last]` is bounded by `solveDualPi`.
  have hcover : ∀ π, 0 ≤ π → π ≤ (sortedBreakpoints η).getLast hne →
      simplexQPDualObj γ η π ≤ simplexQPDualObj γ η (solveDualPi γ η) := by
    intro π hπ0 hπhi
    have hlo : (sortedBreakpoints η).head hne ≤ π := by rw [hhead]; exact hπ0
    rcases exists_consecutivePair_cover hne hlo hπhi with heq | ⟨⟨a, b⟩, hp, hmem⟩
    · rw [heq, hhead]
      exact argmaxList_ge_init
    · obtain ⟨ha_mem, hb_mem, hab, hno_list⟩ := consecutivePairs_lt_and_no_between hsort hp
      have hno : ∀ j : J, -η j ≤ a ∨ b ≤ -η j := by
        intro j
        have hmj : max 0 (-η j) ∈ sortedBreakpoints η :=
          (mem_sortedBreakpoints_iff η _).mpr (Or.inr ⟨j, rfl⟩)
        rcases hno_list (max 0 (-η j)) hmj with hle | hge
        · exact Or.inl ((le_max_right 0 _).trans hle)
        · have hbpos : 0 < b := lt_of_le_of_lt (sortedBreakpoints_nonneg η ha_mem) hab
          have hpos : 0 < -η j := by
            by_contra hnp
            rw [max_eq_left (not_lt.mp hnp)] at hge
            linarith
          rw [max_eq_right (le_of_lt hpos)] at hge
          exact Or.inr hge
      have hactive_ne : (activeSet η b).Nonempty := by
        have hbpos : 0 < b := lt_of_le_of_lt (sortedBreakpoints_nonneg η ha_mem) hab
        rcases (mem_sortedBreakpoints_iff η b).mp hb_mem with hb0 | ⟨j, hj⟩
        · linarith
        · have hj_eq : -η j = b := by
            by_contra hne_eq
            rcases le_total (-η j) 0 with hle | hge
            · rw [max_eq_left hle] at hj; linarith
            · rw [max_eq_right hge] at hj; exact hne_eq hj
          refine ⟨j, ?_⟩
          unfold activeSet
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          linarith
      have hinterval_max := intervalOptPi_isMaxOn hγ (le_of_lt hab) hno hactive_ne hmem
      have hcand_mem : intervalOptPi γ η a b ∈ candidatePis γ η :=
        List.mem_cons_of_mem 0 (List.mem_map.mpr ⟨(a, b), hp, rfl⟩)
      exact hinterval_max.trans (argmaxList_ge_mem hcand_mem)
  intro π hπ
  rcases le_total π ((sortedBreakpoints η).getLast hne) with hle | hge
  · exact hcover π hπ hle
  · -- For `π ≥ last`, all coordinates are inactive, so `q(π) = -π ≤ -last = q(last)`.
    set M := (sortedBreakpoints η).getLast hne
    have hM_ge_all : ∀ j : J, -η j ≤ M := fun j ↦
      (le_max_right 0 _).trans (hlast_ge (max 0 (-η j))
        ((mem_sortedBreakpoints_iff η _).mpr (Or.inr ⟨j, rfl⟩)))
    have hq_tail : ∀ t, M ≤ t → simplexQPDualObj γ η t = -t := by
      intro t ht
      unfold simplexQPDualObj
      have hsum0 :
          ∑ j : J, (γ j * max 0 ((η j + t) / (2 * γ j)) ^ 2 - (η j + t) ^ 2 / (4 * γ j)) = 0 := by
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        rw [dual_term_eq_ite (hγ j)]
        split_ifs with hle'
        · have h0 : η j + t = 0 := by linarith [hM_ge_all j]
          simp [h0]
        · rfl
      rw [hsum0, zero_sub]
    have hq_le : simplexQPDualObj γ η π ≤ simplexQPDualObj γ η M := by
      rw [hq_tail π hge, hq_tail M (le_refl M)]
      linarith
    exact hq_le.trans (hcover M (sortedBreakpoints_nonneg η (List.getLast_mem hne)) (le_refl M))

/-- Feasibility, strong duality, global optimality, and uniqueness of the Section 3.3
accelerated solver `solveSimplexQP` (`main.tex:440–505`). -/
theorem solveSimplexQP_mem_subSimplex {J : Type*} [Fintype J]
    {γ η : J → ℝ} (hγ : ∀ j, 0 < γ j) :
    solveSimplexQP γ η ∈ subSimplex J := by
  have hkkt := dual_isMaxOn_implies_kkt hγ (solveDualPi_nonneg γ η) (solveDualPi_isMaxOn hγ)
  exact (simplexQP_kkt_optimality hγ (solveDualPi_nonneg γ η) hkkt.1 hkkt.2).1

/-- Strong duality: the primal objective at `solveSimplexQP γ η` equals the dual objective at
`solveDualPi γ η`. -/
theorem solveSimplexQP_strong_duality {J : Type*} [Fintype J]
    {γ η : J → ℝ} (hγ : ∀ j, 0 < γ j) :
    simplexQPObj γ η (solveSimplexQP γ η) = simplexQPDualObj γ η (solveDualPi γ η) := by
  have hkkt := dual_isMaxOn_implies_kkt hγ (solveDualPi_nonneg γ η) (solveDualPi_isMaxOn hγ)
  exact (simplexQP_kkt_optimality hγ (solveDualPi_nonneg γ η) hkkt.1 hkkt.2).2.1

/-- Global primal optimality: `solveSimplexQP γ η` minimizes `simplexQPObj γ η` over the entire
sub-simplex `subSimplex J`. -/
theorem solveSimplexQP_isMinOn {J : Type*} [Fintype J]
    {γ η : J → ℝ} (hγ : ∀ j, 0 < γ j) :
    IsMinOn (simplexQPObj γ η) (subSimplex J) (solveSimplexQP γ η) := by
  have hkkt := dual_isMaxOn_implies_kkt hγ (solveDualPi_nonneg γ η) (solveDualPi_isMaxOn hγ)
  exact (simplexQP_kkt_optimality hγ (solveDualPi_nonneg γ η) hkkt.1 hkkt.2).2.2.1

/-- Uniqueness: `solveSimplexQP γ η` is the unique global minimizer of `simplexQPObj γ η` on
`subSimplex J`. -/
theorem solveSimplexQP_unique {J : Type*} [Fintype J]
    {γ η : J → ℝ} (hγ : ∀ j, 0 < γ j) {x : J → ℝ} (hx : x ∈ subSimplex J)
    (hle : simplexQPObj γ η x ≤ simplexQPObj γ η (solveSimplexQP γ η)) :
    x = solveSimplexQP γ η := by
  have hkkt := dual_isMaxOn_implies_kkt hγ (solveDualPi_nonneg γ η) (solveDualPi_isMaxOn hγ)
  exact (simplexQP_kkt_optimality hγ (solveDualPi_nonneg γ η) hkkt.1 hkkt.2).2.2.2.1 x hx hle

/-! ### Formalization Note 2: Omitting the Initial `[0, min(-η_j)]` Interval -/

/-- Formalization Note 2 counterexample (`main.tex:478–494`): searching only consecutive intervals
`[-η_{j'}, -η_{j'+1}]` between sorted non-negative values `{-η_j}` without prepending `0` misses
the global optimum whenever `∑ j, max(0, -η_j / (2γ_j)) < 1` (so the unique optimal multiplier is
`π* = 0`). On `J = Fin 2`, `γ = (1, 1)`, `η = (-1/2, -1)`, the sorted non-negative thresholds are
`1/2 < 1`, yet every `π ∈ [1/2, 1]` has strictly smaller dual objective than `π* = 0`. -/
theorem simplexQP_omitting_zero_interval_misses_optimum :
    ∃ (γ η : Fin 2 → ℝ),
      (∀ j, 0 < γ j) ∧
      -η 0 = 1 / 2 ∧ -η 1 = 1 ∧
      simplexQPDualObj γ η 0 = -(5 / 16) ∧
      ∀ π ∈ Set.Icc (1 / 2 : ℝ) 1, simplexQPDualObj γ η π < simplexQPDualObj γ η 0 := by
  let γ : Fin 2 → ℝ := fun _ ↦ 1
  let η : Fin 2 → ℝ := fun j ↦ if j.val = 0 then -(1 / 2) else -1
  have hγ : ∀ j, 0 < γ j := fun _ ↦ by norm_num [γ]
  have h0 : -η 0 = 1 / 2 := by simp [η]
  have h1 : -η 1 = 1 := by simp [η]
  have hq0 : simplexQPDualObj γ η 0 = -(5 / 16) := by
    unfold simplexQPDualObj
    simp only [Fin.sum_univ_two, γ, η, Fin.val_zero, Fin.val_one, ↓reduceIte, one_ne_zero]
    rw [max_eq_left (by norm_num : (-(1 / 2 : ℝ) + 0) / (2 * 1) ≤ 0),
      max_eq_left (by norm_num : (-1 + (0 : ℝ)) / (2 * 1) ≤ 0)]
    norm_num
  refine ⟨γ, η, hγ, h0, h1, hq0, fun π hπ ↦ ?_⟩
  rw [hq0]
  unfold simplexQPDualObj
  simp only [Fin.sum_univ_two, γ, η, Fin.val_zero, Fin.val_one, ↓reduceIte, one_ne_zero]
  have hp0 : 0 ≤ (-(1 / 2 : ℝ) + π) / (2 * 1) := by linarith [hπ.1]
  have hp1 : (-1 + π) / (2 * 1) ≤ 0 := by linarith [hπ.2]
  rw [max_eq_right hp0, max_eq_left hp1]
  nlinarith [hπ.1, hπ.2]

end Papers.arxiv_2210_16986
