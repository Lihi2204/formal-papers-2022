module

/- Source paper attribution (adapted work):
   Adapted from: Kehan Long, Yinzhuang Yi, Jorge Cortés, and Nikolay Atanasov,
   "Safe and Stable Control Synthesis for Uncertain System Models via Distributionally Robust
   Optimization", arXiv:2210.01341 (v1), https://arxiv.org/abs/2210.01341v1.
   Copyright (c) 2022 Kehan Long, Yinzhuang Yi, Jorge Cortés, and Nikolay Atanasov, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5
   of CC BY 4.0). Modifications: AI-generated Lean 4 formalization adapted from the source
   preprint; no endorsement by the original authors is implied.
-/

public import Papers.arxiv_2210_01341.ProblemFormulation

import PaperLib.Optimization.DistributionallyRobust.PolyhedralTailRisk

/-!
# Euclidean ($L_2$) Second-Order Cone Reformulations for Uncertain Control Synthesis

Formalization of the finite-dimensional quadratic and second-order cone program (SOCP)
reformulations under Euclidean ($L_2$) uncertainty geometry from Section IV of Kehan Long,
Yinzhuang Yi, Jorge Cortés, and Nikolay Atanasov, *Safe and Stable Control Synthesis for Uncertain
System Models via Distributionally Robust Optimization* (`arXiv:2210.01341v1`):

1. **Unbounded Euclidean support ($\Xi = \mathbb{R}^k$) QP and SOCP reformulations**:
   intermediate quadratic program (`Papers.arxiv_2210_01341.IsUnboundedDRCCPQPL2Feasible`,
   `Papers.arxiv_2210_01341.IsUnboundedDRCCPQPL2Optimal`), rotated second-order cone program
   (`Papers.arxiv_2210_01341.IsUnboundedDRCCPSOCPFeasible`,
   `Papers.arxiv_2210_01341.IsUnboundedDRCCPSOCPOptimal`), feasible-projection equivalences,
   `EReal` optimal-value equalities, and exact optimizer correspondence.
2. **Compact polyhedral Euclidean support ($\Xi = \{\zeta \in \mathbb{R}^k \mid C \zeta \le d\}$)
   SOCP reformulations**: per-constraint dual formulation
   (`Papers.arxiv_2210_01341.IsBoundedDRCCPSOCPFeasible`,
   `Papers.arxiv_2210_01341.IsBoundedDRCCPSOCPOptimal`) with exact feasible-projection, `EReal`
   optimal-value, and optimizer equivalences for all $M$; literal shared-multiplier formulation
   (`Papers.arxiv_2210_01341.IsSharedBoundedDRCCPSOCPFeasible`,
   `Papers.arxiv_2210_01341.IsSharedBoundedDRCCPSOCPOptimal`) with conservative soundness,
   single-constraint ($M = 1$) coincidence, and a standing-assumption-compliant two-constraint
   ($M = 2$) non-equivalence witness on $\Xi = [-1, 1]$.
3. **Zero-matrix ($C = 0, d = 0$) comparison between the two formulations**: support identity
   `Papers.arxiv_2210_01341.polyhedron_zero_eq_univ_l2`, exact reduction of
   `Papers.arxiv_2210_01341.IsBoundedDRCCPSOCPFeasible` and
   `Papers.arxiv_2210_01341.IsBoundedDRCCPSOCPOptimal` at $C = 0, d = 0$ to
   `Papers.arxiv_2210_01341.IsUnboundedDRCCPSOCPFeasible` and
   `Papers.arxiv_2210_01341.IsUnboundedDRCCPSOCPOptimal`, and a two-constraint ($M = 2$)
   non-reduction witness for the shared-multiplier formulation at $C = 0, d = 0$.

## Main declarations

- `Papers.arxiv_2210_01341.IsUnboundedDRCCPQPL2Feasible`,
  `Papers.arxiv_2210_01341.IsUnboundedDRCCPQPL2Optimal`,
  `Papers.arxiv_2210_01341.IsUnboundedDRCCPSOCPFeasible`,
  `Papers.arxiv_2210_01341.IsUnboundedDRCCPSOCPOptimal`,
  `Papers.arxiv_2210_01341.isGeneralControlSynthesisFeasible_univ_l2_iff_exists_qp`,
  `Papers.arxiv_2210_01341.isGeneralControlSynthesisFeasible_univ_l2_iff_exists_socp`,
  `Papers.arxiv_2210_01341.iInf_generalControlSynthesisObj_univ_l2_eq_qp`,
  `Papers.arxiv_2210_01341.iInf_generalControlSynthesisObj_univ_l2_eq_socp`,
  `Papers.arxiv_2210_01341.isGeneralControlSynthesisOptimal_univ_l2_iff_exists_qpOptimal`,
  `Papers.arxiv_2210_01341.isGeneralControlSynthesisOptimal_univ_l2_iff_exists_socpOptimal`,
  `Papers.arxiv_2210_01341.isUnboundedDRCCPSOCPOptimal_imp_optimal`,
`Papers.arxiv_2210_01341.exists_isUnboundedDRCCPSOCPOptimal_iff_isGeneralControlSynthesisOptimal`.
- `Papers.arxiv_2210_01341.IsBoundedDRCCPSOCPFeasible`,
  `Papers.arxiv_2210_01341.IsBoundedDRCCPSOCPOptimal`,
  `Papers.arxiv_2210_01341.IsSharedBoundedDRCCPSOCPFeasible`,
  `Papers.arxiv_2210_01341.IsSharedBoundedDRCCPSOCPOptimal`,
  `Papers.arxiv_2210_01341.isBoundedDRCCPSOCPFeasible_of_shared`,
  `Papers.arxiv_2210_01341.isGeneralControlSynthesisFeasible_polyhedron_l2_of_shared`,
  `Papers.arxiv_2210_01341.isGeneralControlSynthesisFeasible_polyhedron_l2_iff_exists_socp`,
  `Papers.arxiv_2210_01341.iInf_generalControlSynthesisObj_polyhedron_l2_eq_socp`,
  `Papers.arxiv_2210_01341.isGeneralControlSynthesisOptimal_polyhedron_l2_iff_exists_socpOptimal`,
  `Papers.arxiv_2210_01341.isBoundedDRCCPSOCPOptimal_imp_optimal`,
`Papers.arxiv_2210_01341.exists_isBoundedDRCCPSOCPOptimal_iff_isGeneralControlSynthesisOptimal`,
  `Papers.arxiv_2210_01341.exists_isSharedBoundedDRCCPSOCPFeasible_fin_one_iff`,
  `Papers.arxiv_2210_01341.not_equiv_sharedBoundedDRCCPSOCP_fin_two`.
- `Papers.arxiv_2210_01341.polyhedron_zero_eq_univ_l2`,
  `Papers.arxiv_2210_01341.exists_isBoundedDRCCPSOCPFeasible_zero_iff`,
  `Papers.arxiv_2210_01341.exists_isBoundedDRCCPSOCPOptimal_zero_iff`,
  `Papers.arxiv_2210_01341.not_equiv_sharedBoundedDRCCPSOCP_zero_fin_two`.

## Source correspondence

- `tex/Approach.tex` (`\label{sec: convex_formulate}`, lines
  354–454):
  `Papers.arxiv_2210_01341.IsUnboundedDRCCPQPL2Feasible`,
  `Papers.arxiv_2210_01341.IsUnboundedDRCCPQPL2Optimal`,
  `Papers.arxiv_2210_01341.IsUnboundedDRCCPSOCPFeasible`,
  `Papers.arxiv_2210_01341.IsUnboundedDRCCPSOCPOptimal`,
  `Papers.arxiv_2210_01341.isUnboundedDRCCPSOCPFeasible_iff_qp_and_soc`,
  `Papers.arxiv_2210_01341.isGeneralControlSynthesisFeasible_univ_l2_iff_exists_qp`,
  `Papers.arxiv_2210_01341.isGeneralControlSynthesisFeasible_univ_l2_iff_exists_socp`,
  `Papers.arxiv_2210_01341.iInf_generalControlSynthesisObj_univ_l2_eq_qp`,
  `Papers.arxiv_2210_01341.iInf_generalControlSynthesisObj_univ_l2_eq_socp`,
  `Papers.arxiv_2210_01341.isGeneralControlSynthesisOptimal_univ_l2_iff_exists_qpOptimal`,
  `Papers.arxiv_2210_01341.isGeneralControlSynthesisOptimal_univ_l2_iff_exists_socpOptimal`,
  `Papers.arxiv_2210_01341.isUnboundedDRCCPSOCPOptimal_imp_optimal`,
`Papers.arxiv_2210_01341.exists_isUnboundedDRCCPSOCPOptimal_iff_isGeneralControlSynthesisOptimal`.
- `tex/Approach.tex` (lines 588–635):
  `Papers.arxiv_2210_01341.IsBoundedDRCCPSOCPFeasible`,
  `Papers.arxiv_2210_01341.IsBoundedDRCCPSOCPOptimal`,
  `Papers.arxiv_2210_01341.IsSharedBoundedDRCCPSOCPFeasible`,
  `Papers.arxiv_2210_01341.IsSharedBoundedDRCCPSOCPOptimal`,
  `Papers.arxiv_2210_01341.isBoundedDRCCPSOCPFeasible_of_shared`,
  `Papers.arxiv_2210_01341.isGeneralControlSynthesisFeasible_polyhedron_l2_of_shared`,
  `Papers.arxiv_2210_01341.isGeneralControlSynthesisFeasible_polyhedron_l2_iff_exists_socp`,
  `Papers.arxiv_2210_01341.iInf_generalControlSynthesisObj_polyhedron_l2_eq_socp`,
  `Papers.arxiv_2210_01341.isGeneralControlSynthesisOptimal_polyhedron_l2_iff_exists_socpOptimal`,
  `Papers.arxiv_2210_01341.isBoundedDRCCPSOCPOptimal_imp_optimal`,
`Papers.arxiv_2210_01341.exists_isBoundedDRCCPSOCPOptimal_iff_isGeneralControlSynthesisOptimal`,
  `Papers.arxiv_2210_01341.exists_isSharedBoundedDRCCPSOCPFeasible_fin_one_iff`,
  `Papers.arxiv_2210_01341.not_equiv_sharedBoundedDRCCPSOCP_fin_two`.
- `tex/Approach.tex` (lines 640–642, zero-matrix comparison):
  `Papers.arxiv_2210_01341.polyhedron_zero_eq_univ_l2`,
  `Papers.arxiv_2210_01341.exists_isBoundedDRCCPSOCPFeasible_zero_iff`,
  `Papers.arxiv_2210_01341.exists_isBoundedDRCCPSOCPOptimal_zero_iff`,
  `Papers.arxiv_2210_01341.not_equiv_sharedBoundedDRCCPSOCP_zero_fin_two`.

## Formalization Notes

- **Per-constraint vs. shared dual multipliers in `Approach.tex`
  (`\label{eq: CBF_Affine_Reformulation_final}`, lines 594–600, and lines 640–642)**:
  In `\label{eq: CBF_Affine_Reformulation_final}`, the dual variables $\beta \in \mathbb{R}_{\ge 0}$
  and $\eta_i \in \mathbb{R}^q$ appear without a constraint subscript $l \in [M]$, whereas $t_l$ and
  $s_l(i)$ are indexed by $l$. Dualizing each worst-case CVaR constraint $l \in [M]$ separately
  yields per-constraint multipliers $\beta_l$ and $\eta_{l,i}$
  (`Papers.arxiv_2210_01341.IsBoundedDRCCPSOCPFeasible`), which gives an exact reformulation of
  `\label{eq: general_control_synthesis}` for all $M$
  (`Papers.arxiv_2210_01341.isGeneralControlSynthesisFeasible_polyhedron_l2_iff_exists_socp`) and
  reduces at $C = 0, d = 0$ directly to `\label{eq: CBF_Convex_final}`
  (`Papers.arxiv_2210_01341.exists_isBoundedDRCCPSOCPFeasible_zero_iff`,
  `Papers.arxiv_2210_01341.exists_isBoundedDRCCPSOCPOptimal_zero_iff`). For $M = 1$, the shared
  and per-constraint formulations coincide
  (`Papers.arxiv_2210_01341.exists_isSharedBoundedDRCCPSOCPFeasible_fin_one_iff`). For $M = 2$,
  sharing $(\beta, \eta_i)$ across constraints with opposite perturbation sensitivities is strictly
  more restrictive and can be infeasible even when `\label{eq: general_control_synthesis}` admits
  an optimal control (`Papers.arxiv_2210_01341.not_equiv_sharedBoundedDRCCPSOCP_fin_two`,
  `Papers.arxiv_2210_01341.not_equiv_sharedBoundedDRCCPSOCP_zero_fin_two`). In addition, at
  $C = 0, d = 0$, the polyhedron $\Xi = \mathbb{R}^k$ is non-compact whenever $k \ge 1$, so the
  zero-matrix reduction holds algebraically at the level of the SOCP constraints
  (`Papers.arxiv_2210_01341.exists_isBoundedDRCCPSOCPFeasible_zero_iff`) outside the compactness
  hypothesis of `\label{proposition: affine_final_socp}`.
-/

@[expose] public section

namespace Papers.arxiv_2210_01341

open Filter MeasureTheory Metric ProbabilityTheory Set ChanceConstrained
open scoped ENNReal Matrix NNReal Topology

/-! ## 1. Unbounded Euclidean Support ($\Xi = \mathbb{R}^k$) QP and SOCP Reformulations -/

private lemma affineUncertainConstraint_eq_vecMul_dotProduct {m k : ℕ}
    (qVec : Fin (m + 1) → ℝ) (RMat : Matrix (Fin (m + 1)) (Fin k) ℝ) (offset : ℝ)
    (uBar : EuclideanSpace ℝ (Fin (m + 1))) (ζ : Fin k → ℝ) :
    affineUncertainConstraint qVec RMat offset uBar ζ =
      (WithLp.ofLp uBar ᵥ* RMat) ⬝ᵥ ζ + (WithLp.ofLp uBar ⬝ᵥ qVec + offset) := by
  rw [affineUncertainConstraint_def, Matrix.dotProduct_mulVec]; ring

section UnboundedDefs

variable {m k N M : ℕ} (U : Set (EuclideanSpace ℝ (Fin (m + 1))))
  (kBar : EuclideanSpace ℝ (Fin (m + 1))) (ξ : Fin N → EuclideanSpace ℝ (Fin k)) (r ε : ℝ)
  (qVec : Fin M → Fin (m + 1) → ℝ) (RMat : Fin M → Matrix (Fin (m + 1)) (Fin k) ℝ)
  (offset : Fin M → ℝ) (uBar : EuclideanSpace ℝ (Fin (m + 1))) (y : ℝ)
  (t : Fin M → ℝ) (s : Fin M → Fin N → ℝ)

/-- Feasibility predicate for the intermediate Euclidean ($L_2$) quadratic-objective DRCCP
reformulation over unbounded uncertainty support $\Xi = \mathbb{R}^k$, prior to the rotated
second-order cone epigraph transformation of the objective. -/
def IsUnboundedDRCCPQPL2Feasible : Prop :=
  uBar ∈ U ∧
    (∀ l : Fin M, r * ‖WithLp.toLp 2 (WithLp.ofLp uBar ᵥ* RMat l)‖ +
      (N : ℝ)⁻¹ * (∑ i : Fin N, s l i) - t l * ε ≤ 0) ∧
    (∀ (l : Fin M) (i : Fin N),
      affineUncertainConstraint (qVec l) (RMat l) (offset l) uBar (WithLp.ofLp (ξ i)) +
        t l ≤ s l i ∧ 0 ≤ s l i)

theorem isUnboundedDRCCPQPL2Feasible_def :
    IsUnboundedDRCCPQPL2Feasible U ξ r ε qVec RMat offset uBar t s ↔
      uBar ∈ U ∧ (∀ l : Fin M, r * ‖WithLp.toLp 2 (WithLp.ofLp uBar ᵥ* RMat l)‖ +
        (N : ℝ)⁻¹ * (∑ i : Fin N, s l i) - t l * ε ≤ 0) ∧
      (∀ (l : Fin M) (i : Fin N),
        affineUncertainConstraint (qVec l) (RMat l) (offset l) uBar (WithLp.ofLp (ξ i)) +
          t l ≤ s l i ∧ 0 ≤ s l i) := Iff.rfl

/-- Global optimality predicate for the intermediate Euclidean ($L_2$) quadratic-objective DRCCP
program over unbounded support $\Xi = \mathbb{R}^k$, minimizing
`Papers.arxiv_2210_01341.generalControlSynthesisObj kBar uBar`. -/
def IsUnboundedDRCCPQPL2Optimal : Prop :=
  IsUnboundedDRCCPQPL2Feasible U ξ r ε qVec RMat offset uBar t s ∧
    ∀ uBar' t' s', IsUnboundedDRCCPQPL2Feasible U ξ r ε qVec RMat offset uBar' t' s' →
      generalControlSynthesisObj kBar uBar ≤ generalControlSynthesisObj kBar uBar'

theorem isUnboundedDRCCPQPL2Optimal_def :
    IsUnboundedDRCCPQPL2Optimal U kBar ξ r ε qVec RMat offset uBar t s ↔
      IsUnboundedDRCCPQPL2Feasible U ξ r ε qVec RMat offset uBar t s ∧
        ∀ uBar' t' s', IsUnboundedDRCCPQPL2Feasible U ξ r ε qVec RMat offset uBar' t' s' →
          generalControlSynthesisObj kBar uBar ≤ generalControlSynthesisObj kBar uBar' := Iff.rfl

/-- Feasibility predicate for the Euclidean ($L_2$) second-order cone program (SOCP) reformulation
of distributionally robust control synthesis over unbounded uncertainty support
$\Xi = \mathbb{R}^k$. -/
def IsUnboundedDRCCPSOCPFeasible : Prop :=
  uBar ∈ U ∧
    (∀ l : Fin M, r * ‖WithLp.toLp 2 (WithLp.ofLp uBar ᵥ* RMat l)‖ +
      (N : ℝ)⁻¹ * (∑ i : Fin N, s l i) - t l * ε ≤ 0) ∧
    (∀ (l : Fin M) (i : Fin N),
      affineUncertainConstraint (qVec l) (RMat l) (offset l) uBar (WithLp.ofLp (ξ i)) +
        t l ≤ s l i ∧ 0 ≤ s l i) ∧
    socObjectiveIneq kBar uBar y

theorem isUnboundedDRCCPSOCPFeasible_def :
    IsUnboundedDRCCPSOCPFeasible U kBar ξ r ε qVec RMat offset uBar y t s ↔
      uBar ∈ U ∧ (∀ l : Fin M, r * ‖WithLp.toLp 2 (WithLp.ofLp uBar ᵥ* RMat l)‖ +
        (N : ℝ)⁻¹ * (∑ i : Fin N, s l i) - t l * ε ≤ 0) ∧
      (∀ (l : Fin M) (i : Fin N),
        affineUncertainConstraint (qVec l) (RMat l) (offset l) uBar (WithLp.ofLp (ξ i)) +
          t l ≤ s l i ∧ 0 ≤ s l i) ∧ socObjectiveIneq kBar uBar y := Iff.rfl

/-- `Papers.arxiv_2210_01341.IsUnboundedDRCCPSOCPFeasible` decomposes into
`Papers.arxiv_2210_01341.IsUnboundedDRCCPQPL2Feasible` and
`Papers.arxiv_2210_01341.socObjectiveIneq kBar uBar y`. -/
theorem isUnboundedDRCCPSOCPFeasible_iff_qp_and_soc :
    IsUnboundedDRCCPSOCPFeasible U kBar ξ r ε qVec RMat offset uBar y t s ↔
      IsUnboundedDRCCPQPL2Feasible U ξ r ε qVec RMat offset uBar t s ∧
        socObjectiveIneq kBar uBar y := by
  rw [isUnboundedDRCCPSOCPFeasible_def, isUnboundedDRCCPQPL2Feasible_def, and_assoc, and_assoc]

/-- Global optimality predicate for the Euclidean ($L_2$) unbounded-support SOCP: `(uBar, y, t, s)`
is feasible and minimizes the linear epigraph variable `y` across all feasible tuples. -/
def IsUnboundedDRCCPSOCPOptimal : Prop :=
  IsUnboundedDRCCPSOCPFeasible U kBar ξ r ε qVec RMat offset uBar y t s ∧
    ∀ uBar' y' t' s',
      IsUnboundedDRCCPSOCPFeasible U kBar ξ r ε qVec RMat offset uBar' y' t' s' → y ≤ y'

theorem isUnboundedDRCCPSOCPOptimal_def :
    IsUnboundedDRCCPSOCPOptimal U kBar ξ r ε qVec RMat offset uBar y t s ↔
      IsUnboundedDRCCPSOCPFeasible U kBar ξ r ε qVec RMat offset uBar y t s ∧
        ∀ uBar' y' t' s',
          IsUnboundedDRCCPSOCPFeasible U kBar ξ r ε qVec RMat offset uBar' y' t' s' → y ≤ y' :=
  Iff.rfl

end UnboundedDefs

section UnboundedIffs

variable {m k N M : ℕ} {U : Set (EuclideanSpace ℝ (Fin (m + 1)))}
  {kBar : EuclideanSpace ℝ (Fin (m + 1))} {ξ : Fin N → EuclideanSpace ℝ (Fin k)} {r ε : ℝ}
  {qVec : Fin M → Fin (m + 1) → ℝ} {RMat : Fin M → Matrix (Fin (m + 1)) (Fin k) ℝ}
  {offset : Fin M → ℝ} {uBar : EuclideanSpace ℝ (Fin (m + 1))} {y : ℝ}
  {t : Fin M → ℝ} {s : Fin M → Fin N → ℝ}

@[simp, grind =] theorem isUnboundedDRCCPQPL2Feasible_iff :
    IsUnboundedDRCCPQPL2Feasible U ξ r ε qVec RMat offset uBar t s ↔
      uBar ∈ U ∧ (∀ l : Fin M, r * ‖WithLp.toLp 2 (WithLp.ofLp uBar ᵥ* RMat l)‖ +
        (N : ℝ)⁻¹ * (∑ i : Fin N, s l i) - t l * ε ≤ 0) ∧
      (∀ (l : Fin M) (i : Fin N),
        affineUncertainConstraint (qVec l) (RMat l) (offset l) uBar (WithLp.ofLp (ξ i)) +
          t l ≤ s l i ∧ 0 ≤ s l i) := Iff.rfl

@[simp, grind =] theorem isUnboundedDRCCPQPL2Optimal_iff :
    IsUnboundedDRCCPQPL2Optimal U kBar ξ r ε qVec RMat offset uBar t s ↔
      IsUnboundedDRCCPQPL2Feasible U ξ r ε qVec RMat offset uBar t s ∧
        ∀ uBar' t' s', IsUnboundedDRCCPQPL2Feasible U ξ r ε qVec RMat offset uBar' t' s' →
          generalControlSynthesisObj kBar uBar ≤ generalControlSynthesisObj kBar uBar' := Iff.rfl

@[simp, grind =] theorem isUnboundedDRCCPSOCPFeasible_iff :
    IsUnboundedDRCCPSOCPFeasible U kBar ξ r ε qVec RMat offset uBar y t s ↔
      uBar ∈ U ∧ (∀ l : Fin M, r * ‖WithLp.toLp 2 (WithLp.ofLp uBar ᵥ* RMat l)‖ +
        (N : ℝ)⁻¹ * (∑ i : Fin N, s l i) - t l * ε ≤ 0) ∧
      (∀ (l : Fin M) (i : Fin N),
        affineUncertainConstraint (qVec l) (RMat l) (offset l) uBar (WithLp.ofLp (ξ i)) +
          t l ≤ s l i ∧ 0 ≤ s l i) ∧ socObjectiveIneq kBar uBar y := Iff.rfl

@[simp, grind =] theorem isUnboundedDRCCPSOCPOptimal_iff :
    IsUnboundedDRCCPSOCPOptimal U kBar ξ r ε qVec RMat offset uBar y t s ↔
      IsUnboundedDRCCPSOCPFeasible U kBar ξ r ε qVec RMat offset uBar y t s ∧
        ∀ uBar' y' t' s',
          IsUnboundedDRCCPSOCPFeasible U kBar ξ r ε qVec RMat offset uBar' y' t' s' → y ≤ y' :=
  Iff.rfl

end UnboundedIffs

section UnboundedEquiv

/-- **Unbounded Euclidean DRCCP feasible-projection equivalence (intermediate QP form)**: for
`0 < N`, `0 ≤ r`, and `ε ∈ Set.Ioo (0 : ℝ) 1`, `uBar` is feasible for the general control
synthesis problem over `Ξ = Set.univ` in `EuclideanSpace ℝ (Fin k)` under the 1-Wasserstein ball if
and only if there exist slack variables `(t, s)` satisfying
`Papers.arxiv_2210_01341.IsUnboundedDRCCPQPL2Feasible`. -/
theorem isGeneralControlSynthesisFeasible_univ_l2_iff_exists_qp {m k N M : ℕ}
    (hN : 0 < N) {r : ℝ} (hr : 0 ≤ r) {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    (U : Set (EuclideanSpace ℝ (Fin (m + 1)))) (ξ : Fin N → EuclideanSpace ℝ (Fin k))
    (qVec : Fin M → Fin (m + 1) → ℝ) (RMat : Fin M → Matrix (Fin (m + 1)) (Fin k) ℝ)
    (offset : Fin M → ℝ) (uBar : EuclideanSpace ℝ (Fin (m + 1))) :
    IsGeneralControlSynthesisFeasible 2 1 U Set.univ ξ r ε qVec RMat offset uBar ↔
      ∃ (t : Fin M → ℝ) (s : Fin M → Fin N → ℝ),
        IsUnboundedDRCCPQPL2Feasible U ξ r ε qVec RMat offset uBar t s := by
  rw [isGeneralControlSynthesisFeasible_iff]
  have hcongr : ∀ l : Fin M,
      IsDRCVaRFeasible (empiricalWassersteinBall 1 Set.univ ξ r)
        (fun ζ : EuclideanSpace ℝ (Fin k) ↦
          affineUncertainConstraint (qVec l) (RMat l) (offset l) uBar (WithLp.ofLp ζ)) ε ↔
      ∃ (tl : ℝ) (sl : Fin N → ℝ),
        (r * ‖WithLp.toLp 2 (WithLp.ofLp uBar ᵥ* RMat l)‖ +
          (N : ℝ)⁻¹ * (∑ i : Fin N, sl i) - tl * ε ≤ 0) ∧
        (∀ i : Fin N,
          affineUncertainConstraint (qVec l) (RMat l) (offset l) uBar (WithLp.ofLp (ξ i)) +
            tl ≤ sl i ∧ 0 ≤ sl i) := fun l ↦ by
    have hfun : (fun ζ : EuclideanSpace ℝ (Fin k) ↦
        affineUncertainConstraint (qVec l) (RMat l) (offset l) uBar (WithLp.ofLp ζ)) =
        fun ζ : PiLp 2 (fun _ : Fin k ↦ ℝ) ↦
          (WithLp.ofLp uBar ᵥ* RMat l) ⬝ᵥ WithLp.ofLp ζ +
            (WithLp.ofLp uBar ⬝ᵥ qVec l + offset l) := by
      ext ζ; exact affineUncertainConstraint_eq_vecMul_dotProduct _ _ _ _ _
    rw [hfun, isDRCVaRFeasible_univ_iff_exists_slack 2 2 hN ξ
      (WithLp.ofLp uBar ᵥ* RMat l) (WithLp.ofLp uBar ⬝ᵥ qVec l + offset l) hr hε]
    refine exists_congr fun tl ↦ exists_congr fun sl ↦ ?_
    have hsl : ∀ i : Fin N,
        (WithLp.ofLp uBar ᵥ* RMat l) ⬝ᵥ WithLp.ofLp (ξ i) +
          (WithLp.ofLp uBar ⬝ᵥ qVec l + offset l) + tl =
        affineUncertainConstraint (qVec l) (RMat l) (offset l) uBar (WithLp.ofLp (ξ i)) +
          tl := fun i ↦ by rw [affineUncertainConstraint_eq_vecMul_dotProduct]
    simp_rw [hsl]
    exact ⟨fun ⟨h0, hle, hbud⟩ ↦ ⟨hbud, fun i ↦ ⟨hle i, h0 i⟩⟩,
      fun ⟨hbud, hboth⟩ ↦ ⟨fun i ↦ (hboth i).2, fun i ↦ (hboth i).1, hbud⟩⟩
  simp_rw [hcongr]
  constructor
  · rintro ⟨hu, hall⟩; choose t s hts using hall
    exact ⟨t, s, isUnboundedDRCCPQPL2Feasible_iff.mpr
      ⟨hu, fun l ↦ (hts l).1, fun l i ↦ (hts l).2 i⟩⟩
  · rintro ⟨t, s, hqp⟩; rw [isUnboundedDRCCPQPL2Feasible_iff] at hqp
    exact ⟨hqp.1, fun l ↦ ⟨t l, s l, hqp.2.1 l, hqp.2.2 l⟩⟩

/-- **Unbounded Euclidean DRCCP feasible-projection equivalence (SOCP form)**: for `0 < N`,
`0 ≤ r`, and `ε ∈ Set.Ioo (0 : ℝ) 1`, `uBar` is feasible for the general control synthesis problem
over `Ξ = Set.univ` in `EuclideanSpace ℝ (Fin k)` under the 1-Wasserstein ball if and only if there
exist `(y, t, s)` satisfying `Papers.arxiv_2210_01341.IsUnboundedDRCCPSOCPFeasible`. -/
theorem isGeneralControlSynthesisFeasible_univ_l2_iff_exists_socp {m k N M : ℕ}
    (hN : 0 < N) {r : ℝ} (hr : 0 ≤ r) {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    (U : Set (EuclideanSpace ℝ (Fin (m + 1)))) (kBar : EuclideanSpace ℝ (Fin (m + 1)))
    (ξ : Fin N → EuclideanSpace ℝ (Fin k)) (qVec : Fin M → Fin (m + 1) → ℝ)
    (RMat : Fin M → Matrix (Fin (m + 1)) (Fin k) ℝ) (offset : Fin M → ℝ)
    (uBar : EuclideanSpace ℝ (Fin (m + 1))) :
    IsGeneralControlSynthesisFeasible 2 1 U Set.univ ξ r ε qVec RMat offset uBar ↔
      ∃ (y : ℝ) (t : Fin M → ℝ) (s : Fin M → Fin N → ℝ),
        IsUnboundedDRCCPSOCPFeasible U kBar ξ r ε qVec RMat offset uBar y t s := by
  rw [isGeneralControlSynthesisFeasible_univ_l2_iff_exists_qp hN hr hε]
  refine ⟨fun ⟨t, s, hqp⟩ ↦ ⟨generalControlSynthesisObj kBar uBar, t, s, ?_⟩,
    fun ⟨_, t, s, hsocp⟩ ↦ ⟨t, s, ((isUnboundedDRCCPSOCPFeasible_iff_qp_and_soc _ _ _ _ _ _ _ _ _
      _ _ _).mp hsocp).1⟩⟩
  rw [isUnboundedDRCCPSOCPFeasible_iff_qp_and_soc,
    socObjectiveIneq_iff_generalControlSynthesisObj_le]
  exact ⟨hqp, le_rfl⟩

/-- **Unbounded Euclidean DRCCP optimal-value equivalence (intermediate QP form)**: for `0 < N`,
`0 ≤ r`, and `ε ∈ Set.Ioo (0 : ℝ) 1`, the `EReal` optimal value of the general control synthesis
problem over `Ξ = Set.univ` coincides with that of
`Papers.arxiv_2210_01341.IsUnboundedDRCCPQPL2Feasible`. -/
theorem iInf_generalControlSynthesisObj_univ_l2_eq_qp {m k N M : ℕ}
    (hN : 0 < N) {r : ℝ} (hr : 0 ≤ r) {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    (U : Set (EuclideanSpace ℝ (Fin (m + 1)))) (kBar : EuclideanSpace ℝ (Fin (m + 1)))
    (ξ : Fin N → EuclideanSpace ℝ (Fin k)) (qVec : Fin M → Fin (m + 1) → ℝ)
    (RMat : Fin M → Matrix (Fin (m + 1)) (Fin k) ℝ) (offset : Fin M → ℝ) :
    (⨅ (uBar : EuclideanSpace ℝ (Fin (m + 1)))
      (_ : IsGeneralControlSynthesisFeasible 2 1 U Set.univ ξ r ε qVec RMat offset uBar),
      (generalControlSynthesisObj kBar uBar : EReal)) =
    ⨅ (uBar : EuclideanSpace ℝ (Fin (m + 1))) (t : Fin M → ℝ) (s : Fin M → Fin N → ℝ)
      (_ : IsUnboundedDRCCPQPL2Feasible U ξ r ε qVec RMat offset uBar t s),
      (generalControlSynthesisObj kBar uBar : EReal) := by
  refine le_antisymm
    (le_iInf fun uBar ↦ le_iInf fun t ↦ le_iInf fun s ↦ le_iInf fun hqp ↦ iInf₂_le uBar
      ((isGeneralControlSynthesisFeasible_univ_l2_iff_exists_qp hN hr hε U ξ qVec RMat offset
        uBar).mpr ⟨t, s, hqp⟩))
    (le_iInf fun uBar ↦ le_iInf fun hfeas ↦ ?_)
  obtain ⟨t, s, hqp⟩ := (isGeneralControlSynthesisFeasible_univ_l2_iff_exists_qp hN hr hε U ξ
    qVec RMat offset uBar).mp hfeas
  exact iInf_le_of_le uBar (iInf_le_of_le t (iInf_le_of_le s (iInf_le _ hqp)))

/-- **Unbounded Euclidean DRCCP optimal-value equivalence (SOCP form)**: for `0 < N`, `0 ≤ r`, and
`ε ∈ Set.Ioo (0 : ℝ) 1`, the `EReal` optimal value of the general control synthesis problem over
`Ξ = Set.univ` coincides with the `EReal` infimum of `y` over
`Papers.arxiv_2210_01341.IsUnboundedDRCCPSOCPFeasible`. -/
theorem iInf_generalControlSynthesisObj_univ_l2_eq_socp {m k N M : ℕ}
    (hN : 0 < N) {r : ℝ} (hr : 0 ≤ r) {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    (U : Set (EuclideanSpace ℝ (Fin (m + 1)))) (kBar : EuclideanSpace ℝ (Fin (m + 1)))
    (ξ : Fin N → EuclideanSpace ℝ (Fin k)) (qVec : Fin M → Fin (m + 1) → ℝ)
    (RMat : Fin M → Matrix (Fin (m + 1)) (Fin k) ℝ) (offset : Fin M → ℝ) :
    (⨅ (uBar : EuclideanSpace ℝ (Fin (m + 1)))
      (_ : IsGeneralControlSynthesisFeasible 2 1 U Set.univ ξ r ε qVec RMat offset uBar),
      (generalControlSynthesisObj kBar uBar : EReal)) =
    ⨅ (uBar : EuclideanSpace ℝ (Fin (m + 1))) (y : ℝ) (t : Fin M → ℝ) (s : Fin M → Fin N → ℝ)
      (_ : IsUnboundedDRCCPSOCPFeasible U kBar ξ r ε qVec RMat offset uBar y t s),
      (y : EReal) := by
  refine le_antisymm ?_ ?_
  · refine le_iInf fun uBar ↦ le_iInf fun y ↦ le_iInf fun t ↦ le_iInf fun s ↦
      le_iInf fun hsocp ↦ ?_
    rw [isUnboundedDRCCPSOCPFeasible_iff_qp_and_soc,
      socObjectiveIneq_iff_generalControlSynthesisObj_le] at hsocp
    exact (iInf₂_le uBar ((isGeneralControlSynthesisFeasible_univ_l2_iff_exists_qp hN hr hε U ξ
      qVec RMat offset uBar).mpr ⟨t, s, hsocp.1⟩)).trans (EReal.coe_le_coe_iff.mpr hsocp.2)
  · refine le_iInf fun uBar ↦ le_iInf fun hfeas ↦ ?_
    obtain ⟨t, s, hqp⟩ := (isGeneralControlSynthesisFeasible_univ_l2_iff_exists_qp hN hr hε U ξ
      qVec RMat offset uBar).mp hfeas
    have hsocp : IsUnboundedDRCCPSOCPFeasible U kBar ξ r ε qVec RMat offset uBar
        (generalControlSynthesisObj kBar uBar) t s :=
      (isUnboundedDRCCPSOCPFeasible_iff_qp_and_soc _ _ _ _ _ _ _ _ _ _ _ _).mpr
        ⟨hqp, (socObjectiveIneq_iff_generalControlSynthesisObj_le kBar uBar _).mpr le_rfl⟩
    exact iInf_le_of_le uBar (iInf_le_of_le (generalControlSynthesisObj kBar uBar)
      (iInf_le_of_le t (iInf_le_of_le s (iInf_le _ hsocp))))

/-- **Unbounded Euclidean DRCCP optimizer correspondence (intermediate QP form)**: for `0 < N`,
`0 ≤ r`, and `ε ∈ Set.Ioo (0 : ℝ) 1`, `uBar` is globally optimal for the general control synthesis
problem over `Ξ = Set.univ` if and only if there exist `(t, s)` such that `(uBar, t, s)` satisfies
`Papers.arxiv_2210_01341.IsUnboundedDRCCPQPL2Optimal`. -/
theorem isGeneralControlSynthesisOptimal_univ_l2_iff_exists_qpOptimal {m k N M : ℕ}
    (hN : 0 < N) {r : ℝ} (hr : 0 ≤ r) {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    (U : Set (EuclideanSpace ℝ (Fin (m + 1)))) (kBar : EuclideanSpace ℝ (Fin (m + 1)))
    (ξ : Fin N → EuclideanSpace ℝ (Fin k)) (qVec : Fin M → Fin (m + 1) → ℝ)
    (RMat : Fin M → Matrix (Fin (m + 1)) (Fin k) ℝ) (offset : Fin M → ℝ)
    (uBar : EuclideanSpace ℝ (Fin (m + 1))) :
    IsGeneralControlSynthesisOptimal 2 1 U kBar Set.univ ξ r ε qVec RMat offset uBar ↔
      ∃ t s, IsUnboundedDRCCPQPL2Optimal U kBar ξ r ε qVec RMat offset uBar t s := by
  rw [isGeneralControlSynthesisOptimal_iff]
  constructor
  · rintro ⟨hfeas, hmin⟩
    obtain ⟨t, s, hqp⟩ := (isGeneralControlSynthesisFeasible_univ_l2_iff_exists_qp hN hr hε U ξ
      qVec RMat offset uBar).mp hfeas
    refine ⟨t, s, isUnboundedDRCCPQPL2Optimal_iff.mpr ⟨hqp, fun uBar' t' s' hqp' ↦ hmin uBar' ?_⟩⟩
    exact (isGeneralControlSynthesisFeasible_univ_l2_iff_exists_qp hN hr hε U ξ qVec RMat offset
      uBar').mpr ⟨t', s', hqp'⟩
  · rintro ⟨t, s, hopt⟩; rw [isUnboundedDRCCPQPL2Optimal_iff] at hopt
    refine ⟨(isGeneralControlSynthesisFeasible_univ_l2_iff_exists_qp hN hr hε U ξ qVec RMat offset
      uBar).mpr ⟨t, s, hopt.1⟩, fun uBar' hfeas' ↦ ?_⟩
    obtain ⟨t', s', hqp'⟩ := (isGeneralControlSynthesisFeasible_univ_l2_iff_exists_qp hN hr hε U ξ
      qVec RMat offset uBar').mp hfeas'
    exact hopt.2 uBar' t' s' hqp'

/-- **Unbounded Euclidean DRCCP optimizer soundness (SOCP to synthesis)**: for `0 < N`, `0 ≤ r`, and
`ε ∈ Set.Ioo (0 : ℝ) 1`, every `(uBar, y, t, s)` satisfying
`Papers.arxiv_2210_01341.IsUnboundedDRCCPSOCPOptimal` yields an optimal control `uBar` for the
general control synthesis problem over `Ξ = Set.univ` with exact optimal value
`y = Papers.arxiv_2210_01341.generalControlSynthesisObj kBar uBar`. -/
theorem isUnboundedDRCCPSOCPOptimal_imp_optimal {m k N M : ℕ}
    (hN : 0 < N) {r : ℝ} (hr : 0 ≤ r) {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    {U : Set (EuclideanSpace ℝ (Fin (m + 1)))} {kBar : EuclideanSpace ℝ (Fin (m + 1))}
    {ξ : Fin N → EuclideanSpace ℝ (Fin k)} {qVec : Fin M → Fin (m + 1) → ℝ}
    {RMat : Fin M → Matrix (Fin (m + 1)) (Fin k) ℝ} {offset : Fin M → ℝ}
    {uBar : EuclideanSpace ℝ (Fin (m + 1))} {y : ℝ} {t : Fin M → ℝ} {s : Fin M → Fin N → ℝ}
    (hopt : IsUnboundedDRCCPSOCPOptimal U kBar ξ r ε qVec RMat offset uBar y t s) :
    IsGeneralControlSynthesisOptimal 2 1 U kBar Set.univ ξ r ε qVec RMat offset uBar ∧
      y = generalControlSynthesisObj kBar uBar := by
  rw [isUnboundedDRCCPSOCPOptimal_iff] at hopt
  obtain ⟨hsocp, hmin⟩ := hopt
  rw [isUnboundedDRCCPSOCPFeasible_iff_qp_and_soc,
    socObjectiveIneq_iff_generalControlSynthesisObj_le] at hsocp
  obtain ⟨hqp, hobj_le_y⟩ := hsocp
  have htight : IsUnboundedDRCCPSOCPFeasible U kBar ξ r ε qVec RMat offset uBar
      (generalControlSynthesisObj kBar uBar) t s :=
    (isUnboundedDRCCPSOCPFeasible_iff_qp_and_soc _ _ _ _ _ _ _ _ _ _ _ _).mpr
      ⟨hqp, (socObjectiveIneq_iff_generalControlSynthesisObj_le kBar uBar _).mpr le_rfl⟩
  have hy_eq : y = generalControlSynthesisObj kBar uBar :=
    le_antisymm (hmin uBar (generalControlSynthesisObj kBar uBar) t s htight) hobj_le_y
  refine ⟨isGeneralControlSynthesisOptimal_iff.mpr ⟨?_, fun uBar' hfeas' ↦ ?_⟩, hy_eq⟩
  · exact (isGeneralControlSynthesisFeasible_univ_l2_iff_exists_qp hN hr hε U ξ qVec RMat offset
      uBar).mpr ⟨t, s, hqp⟩
  · obtain ⟨t', s', hqp'⟩ := (isGeneralControlSynthesisFeasible_univ_l2_iff_exists_qp hN hr hε U ξ
      qVec RMat offset uBar').mp hfeas'
    rw [← hy_eq]
    exact hmin uBar' (generalControlSynthesisObj kBar uBar') t' s'
      ((isUnboundedDRCCPSOCPFeasible_iff_qp_and_soc _ _ _ _ _ _ _ _ _ _ _ _).mpr
        ⟨hqp', (socObjectiveIneq_iff_generalControlSynthesisObj_le kBar uBar' _).mpr le_rfl⟩)

/-- **Unbounded Euclidean DRCCP optimizer correspondence (SOCP form)**: for `0 < N`, `0 ≤ r`, and
`ε ∈ Set.Ioo (0 : ℝ) 1`, `uBar` is globally optimal for the general control synthesis problem over
`Ξ = Set.univ` if and only if there exist `(t, s)` such that
`(uBar, Papers.arxiv_2210_01341.generalControlSynthesisObj kBar uBar, t, s)` satisfies
`Papers.arxiv_2210_01341.IsUnboundedDRCCPSOCPOptimal`. -/
theorem isGeneralControlSynthesisOptimal_univ_l2_iff_exists_socpOptimal {m k N M : ℕ}
    (hN : 0 < N) {r : ℝ} (hr : 0 ≤ r) {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    (U : Set (EuclideanSpace ℝ (Fin (m + 1)))) (kBar : EuclideanSpace ℝ (Fin (m + 1)))
    (ξ : Fin N → EuclideanSpace ℝ (Fin k)) (qVec : Fin M → Fin (m + 1) → ℝ)
    (RMat : Fin M → Matrix (Fin (m + 1)) (Fin k) ℝ) (offset : Fin M → ℝ)
    (uBar : EuclideanSpace ℝ (Fin (m + 1))) :
    IsGeneralControlSynthesisOptimal 2 1 U kBar Set.univ ξ r ε qVec RMat offset uBar ↔
      ∃ t s, IsUnboundedDRCCPSOCPOptimal U kBar ξ r ε qVec RMat offset uBar
        (generalControlSynthesisObj kBar uBar) t s := by
  refine ⟨fun hopt ↦ ?_, fun ⟨t, s, hopt⟩ ↦ (isUnboundedDRCCPSOCPOptimal_imp_optimal hN hr hε
    hopt).1⟩
  rw [isGeneralControlSynthesisOptimal_iff] at hopt
  obtain ⟨hfeas, hmin⟩ := hopt
  obtain ⟨t, s, hqp⟩ := (isGeneralControlSynthesisFeasible_univ_l2_iff_exists_qp hN hr hε U ξ
    qVec RMat offset uBar).mp hfeas
  refine ⟨t, s, isUnboundedDRCCPSOCPOptimal_iff.mpr
    ⟨(isUnboundedDRCCPSOCPFeasible_iff_qp_and_soc _ _ _ _ _ _ _ _ _ _ _ _).mpr
      ⟨hqp, (socObjectiveIneq_iff_generalControlSynthesisObj_le kBar uBar _).mpr le_rfl⟩,
      fun uBar' y' t' s' hsocp' ↦ ?_⟩⟩
  rw [isUnboundedDRCCPSOCPFeasible_iff_qp_and_soc,
    socObjectiveIneq_iff_generalControlSynthesisObj_le] at hsocp'
  exact (hmin uBar' ((isGeneralControlSynthesisFeasible_univ_l2_iff_exists_qp hN hr hε U ξ
    qVec RMat offset uBar').mpr ⟨t', s', hsocp'.1⟩)).trans hsocp'.2

/-- **Unbounded Euclidean DRCCP existential optimizer equivalence (SOCP form)**: for `0 < N`,
`0 ≤ r`, and `ε ∈ Set.Ioo (0 : ℝ) 1`, there exist `(y, t, s)` such that `(uBar, y, t, s)`
satisfies `Papers.arxiv_2210_01341.IsUnboundedDRCCPSOCPOptimal` if and only if `uBar` is
globally optimal for `Papers.arxiv_2210_01341.IsGeneralControlSynthesisOptimal` over
`Ξ = Set.univ`. -/
theorem exists_isUnboundedDRCCPSOCPOptimal_iff_isGeneralControlSynthesisOptimal {m k N M : ℕ}
    (hN : 0 < N) {r : ℝ} (hr : 0 ≤ r) {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    (U : Set (EuclideanSpace ℝ (Fin (m + 1)))) (kBar : EuclideanSpace ℝ (Fin (m + 1)))
    (ξ : Fin N → EuclideanSpace ℝ (Fin k)) (qVec : Fin M → Fin (m + 1) → ℝ)
    (RMat : Fin M → Matrix (Fin (m + 1)) (Fin k) ℝ) (offset : Fin M → ℝ)
    (uBar : EuclideanSpace ℝ (Fin (m + 1))) :
    (∃ y t s, IsUnboundedDRCCPSOCPOptimal U kBar ξ r ε qVec RMat offset uBar y t s) ↔
      IsGeneralControlSynthesisOptimal 2 1 U kBar Set.univ ξ r ε qVec RMat offset uBar := by
  refine ⟨fun ⟨y, t, s, hopt⟩ ↦ (isUnboundedDRCCPSOCPOptimal_imp_optimal hN hr hε hopt).1,
    fun hopt ↦ ?_⟩
  obtain ⟨t, s, hsocp⟩ := (isGeneralControlSynthesisOptimal_univ_l2_iff_exists_socpOptimal hN hr
    hε U kBar ξ qVec RMat offset uBar).mp hopt
  exact ⟨generalControlSynthesisObj kBar uBar, t, s, hsocp⟩

end UnboundedEquiv

/-! ## 2. Bounded Polyhedral Euclidean Support -/

section BoundedDefs

variable {m k q N M : ℕ} (U : Set (EuclideanSpace ℝ (Fin (m + 1))))
  (kBar : EuclideanSpace ℝ (Fin (m + 1))) (C : Matrix (Fin q) (Fin k) ℝ) (d : Fin q → ℝ)
  (ξ : Fin N → EuclideanSpace ℝ (Fin k)) (r ε : ℝ) (qVec : Fin M → Fin (m + 1) → ℝ)
  (RMat : Fin M → Matrix (Fin (m + 1)) (Fin k) ℝ) (offset : Fin M → ℝ)
  (uBar : EuclideanSpace ℝ (Fin (m + 1))) (y : ℝ) (t : Fin M → ℝ) (s : Fin M → Fin N → ℝ)

/-- Feasibility predicate for the Euclidean ($L_2$) second-order cone program (SOCP) reformulation
of distributionally robust control synthesis over a compact polyhedral support
`{ζ : EuclideanSpace ℝ (Fin k) | C *ᵥ WithLp.ofLp ζ ≤ d}`, with per-constraint dual multipliers
`β : Fin M → ℝ` and `η : Fin M → Fin N → Fin q → ℝ`. -/
def IsBoundedDRCCPSOCPFeasible (β : Fin M → ℝ) (η : Fin M → Fin N → Fin q → ℝ) : Prop :=
  uBar ∈ U ∧ (∀ l : Fin M, 0 ≤ β l) ∧
    (∀ l : Fin M, β l * r + (N : ℝ)⁻¹ * (∑ i : Fin N, s l i) - t l * ε ≤ 0) ∧
    (∀ (l : Fin M) (i : Fin N), 0 ≤ s l i) ∧
    (∀ (l : Fin M) (i : Fin N), WithLp.ofLp uBar ⬝ᵥ qVec l + t l +
      (WithLp.ofLp uBar ᵥ* RMat l - η l i ᵥ* C) ⬝ᵥ WithLp.ofLp (ξ i) + η l i ⬝ᵥ d + offset l ≤
        s l i) ∧
    (∀ (l : Fin M) (i : Fin N),
      ‖WithLp.toLp 2 (WithLp.ofLp uBar ᵥ* RMat l - η l i ᵥ* C)‖ ≤ β l ∧ 0 ≤ η l i) ∧
    socObjectiveIneq kBar uBar y

theorem isBoundedDRCCPSOCPFeasible_def (β : Fin M → ℝ) (η : Fin M → Fin N → Fin q → ℝ) :
    IsBoundedDRCCPSOCPFeasible U kBar C d ξ r ε qVec RMat offset uBar y t s β η ↔
      uBar ∈ U ∧ (∀ l : Fin M, 0 ≤ β l) ∧
        (∀ l : Fin M, β l * r + (N : ℝ)⁻¹ * (∑ i : Fin N, s l i) - t l * ε ≤ 0) ∧
        (∀ (l : Fin M) (i : Fin N), 0 ≤ s l i) ∧
        (∀ (l : Fin M) (i : Fin N), WithLp.ofLp uBar ⬝ᵥ qVec l + t l +
          (WithLp.ofLp uBar ᵥ* RMat l - η l i ᵥ* C) ⬝ᵥ WithLp.ofLp (ξ i) + η l i ⬝ᵥ d + offset l ≤
            s l i) ∧
        (∀ (l : Fin M) (i : Fin N),
          ‖WithLp.toLp 2 (WithLp.ofLp uBar ᵥ* RMat l - η l i ᵥ* C)‖ ≤ β l ∧ 0 ≤ η l i) ∧
        socObjectiveIneq kBar uBar y := Iff.rfl

/-- Global optimality predicate for the per-constraint compact-polyhedron Euclidean ($L_2$) SOCP,
minimizing the epigraph scalar `y` across all feasible `(uBar, y, t, s, β, η)` tuples. -/
def IsBoundedDRCCPSOCPOptimal (β : Fin M → ℝ) (η : Fin M → Fin N → Fin q → ℝ) : Prop :=
  IsBoundedDRCCPSOCPFeasible U kBar C d ξ r ε qVec RMat offset uBar y t s β η ∧
    ∀ uBar' y' t' s' β' η',
      IsBoundedDRCCPSOCPFeasible U kBar C d ξ r ε qVec RMat offset uBar' y' t' s' β' η' → y ≤ y'

theorem isBoundedDRCCPSOCPOptimal_def (β : Fin M → ℝ) (η : Fin M → Fin N → Fin q → ℝ) :
    IsBoundedDRCCPSOCPOptimal U kBar C d ξ r ε qVec RMat offset uBar y t s β η ↔
      IsBoundedDRCCPSOCPFeasible U kBar C d ξ r ε qVec RMat offset uBar y t s β η ∧
        ∀ uBar' y' t' s' β' η',
          IsBoundedDRCCPSOCPFeasible U kBar C d ξ r ε qVec RMat offset uBar' y' t' s' β' η' →
            y ≤ y' := Iff.rfl

/-- Feasibility predicate for the shared-multiplier compact-polyhedron Euclidean ($L_2$) SOCP, in
which a single scalar `β : ℝ` and samplewise vector family `η : Fin N → Fin q → ℝ` are shared
across all constraints `l : Fin M`. -/
def IsSharedBoundedDRCCPSOCPFeasible (β : ℝ) (η : Fin N → Fin q → ℝ) : Prop :=
  uBar ∈ U ∧ 0 ≤ β ∧
    (∀ l : Fin M, β * r + (N : ℝ)⁻¹ * (∑ i : Fin N, s l i) - t l * ε ≤ 0) ∧
    (∀ (l : Fin M) (i : Fin N), 0 ≤ s l i) ∧
    (∀ (l : Fin M) (i : Fin N), WithLp.ofLp uBar ⬝ᵥ qVec l + t l +
      (WithLp.ofLp uBar ᵥ* RMat l - η i ᵥ* C) ⬝ᵥ WithLp.ofLp (ξ i) + η i ⬝ᵥ d + offset l ≤
        s l i) ∧
    (∀ (l : Fin M) (i : Fin N),
      ‖WithLp.toLp 2 (WithLp.ofLp uBar ᵥ* RMat l - η i ᵥ* C)‖ ≤ β ∧ 0 ≤ η i) ∧
    socObjectiveIneq kBar uBar y

theorem isSharedBoundedDRCCPSOCPFeasible_def (β : ℝ) (η : Fin N → Fin q → ℝ) :
    IsSharedBoundedDRCCPSOCPFeasible U kBar C d ξ r ε qVec RMat offset uBar y t s β η ↔
      uBar ∈ U ∧ 0 ≤ β ∧
        (∀ l : Fin M, β * r + (N : ℝ)⁻¹ * (∑ i : Fin N, s l i) - t l * ε ≤ 0) ∧
        (∀ (l : Fin M) (i : Fin N), 0 ≤ s l i) ∧
        (∀ (l : Fin M) (i : Fin N), WithLp.ofLp uBar ⬝ᵥ qVec l + t l +
          (WithLp.ofLp uBar ᵥ* RMat l - η i ᵥ* C) ⬝ᵥ WithLp.ofLp (ξ i) + η i ⬝ᵥ d + offset l ≤
            s l i) ∧
        (∀ (l : Fin M) (i : Fin N),
          ‖WithLp.toLp 2 (WithLp.ofLp uBar ᵥ* RMat l - η i ᵥ* C)‖ ≤ β ∧ 0 ≤ η i) ∧
        socObjectiveIneq kBar uBar y := Iff.rfl

/-- Global optimality predicate for the shared-multiplier compact-polyhedron Euclidean ($L_2$)
SOCP. -/
def IsSharedBoundedDRCCPSOCPOptimal (β : ℝ) (η : Fin N → Fin q → ℝ) : Prop :=
  IsSharedBoundedDRCCPSOCPFeasible U kBar C d ξ r ε qVec RMat offset uBar y t s β η ∧
    ∀ uBar' y' t' s' β' η',
      IsSharedBoundedDRCCPSOCPFeasible U kBar C d ξ r ε qVec RMat offset uBar' y' t' s' β' η' →
        y ≤ y'

theorem isSharedBoundedDRCCPSOCPOptimal_def (β : ℝ) (η : Fin N → Fin q → ℝ) :
    IsSharedBoundedDRCCPSOCPOptimal U kBar C d ξ r ε qVec RMat offset uBar y t s β η ↔
      IsSharedBoundedDRCCPSOCPFeasible U kBar C d ξ r ε qVec RMat offset uBar y t s β η ∧
        ∀ uBar' y' t' s' β' η',
          IsSharedBoundedDRCCPSOCPFeasible U kBar C d ξ r ε qVec RMat offset uBar' y' t' s' β'
            η' → y ≤ y' := Iff.rfl

end BoundedDefs

section BoundedIffs

variable {m k q N M : ℕ} {U : Set (EuclideanSpace ℝ (Fin (m + 1)))}
  {kBar : EuclideanSpace ℝ (Fin (m + 1))} {C : Matrix (Fin q) (Fin k) ℝ} {d : Fin q → ℝ}
  {ξ : Fin N → EuclideanSpace ℝ (Fin k)} {r ε : ℝ} {qVec : Fin M → Fin (m + 1) → ℝ}
  {RMat : Fin M → Matrix (Fin (m + 1)) (Fin k) ℝ} {offset : Fin M → ℝ}
  {uBar : EuclideanSpace ℝ (Fin (m + 1))} {y : ℝ} {t : Fin M → ℝ} {s : Fin M → Fin N → ℝ}

@[simp, grind =] theorem isBoundedDRCCPSOCPFeasible_iff
    {β : Fin M → ℝ} {η : Fin M → Fin N → Fin q → ℝ} :
    IsBoundedDRCCPSOCPFeasible U kBar C d ξ r ε qVec RMat offset uBar y t s β η ↔
      uBar ∈ U ∧ (∀ l : Fin M, 0 ≤ β l) ∧
        (∀ l : Fin M, β l * r + (N : ℝ)⁻¹ * (∑ i : Fin N, s l i) - t l * ε ≤ 0) ∧
        (∀ (l : Fin M) (i : Fin N), 0 ≤ s l i) ∧
        (∀ (l : Fin M) (i : Fin N), WithLp.ofLp uBar ⬝ᵥ qVec l + t l +
          (WithLp.ofLp uBar ᵥ* RMat l - η l i ᵥ* C) ⬝ᵥ WithLp.ofLp (ξ i) + η l i ⬝ᵥ d + offset l ≤
            s l i) ∧
        (∀ (l : Fin M) (i : Fin N),
          ‖WithLp.toLp 2 (WithLp.ofLp uBar ᵥ* RMat l - η l i ᵥ* C)‖ ≤ β l ∧ 0 ≤ η l i) ∧
        socObjectiveIneq kBar uBar y := Iff.rfl

@[simp, grind =] theorem isBoundedDRCCPSOCPOptimal_iff
    {β : Fin M → ℝ} {η : Fin M → Fin N → Fin q → ℝ} :
    IsBoundedDRCCPSOCPOptimal U kBar C d ξ r ε qVec RMat offset uBar y t s β η ↔
      IsBoundedDRCCPSOCPFeasible U kBar C d ξ r ε qVec RMat offset uBar y t s β η ∧
        ∀ uBar' y' t' s' β' η',
          IsBoundedDRCCPSOCPFeasible U kBar C d ξ r ε qVec RMat offset uBar' y' t' s' β' η' →
            y ≤ y' := Iff.rfl

@[simp, grind =] theorem isSharedBoundedDRCCPSOCPFeasible_iff {β : ℝ} {η : Fin N → Fin q → ℝ} :
    IsSharedBoundedDRCCPSOCPFeasible U kBar C d ξ r ε qVec RMat offset uBar y t s β η ↔
      uBar ∈ U ∧ 0 ≤ β ∧
        (∀ l : Fin M, β * r + (N : ℝ)⁻¹ * (∑ i : Fin N, s l i) - t l * ε ≤ 0) ∧
        (∀ (l : Fin M) (i : Fin N), 0 ≤ s l i) ∧
        (∀ (l : Fin M) (i : Fin N), WithLp.ofLp uBar ⬝ᵥ qVec l + t l +
          (WithLp.ofLp uBar ᵥ* RMat l - η i ᵥ* C) ⬝ᵥ WithLp.ofLp (ξ i) + η i ⬝ᵥ d + offset l ≤
            s l i) ∧
        (∀ (l : Fin M) (i : Fin N),
          ‖WithLp.toLp 2 (WithLp.ofLp uBar ᵥ* RMat l - η i ᵥ* C)‖ ≤ β ∧ 0 ≤ η i) ∧
        socObjectiveIneq kBar uBar y := Iff.rfl

@[simp, grind =] theorem isSharedBoundedDRCCPSOCPOptimal_iff {β : ℝ} {η : Fin N → Fin q → ℝ} :
    IsSharedBoundedDRCCPSOCPOptimal U kBar C d ξ r ε qVec RMat offset uBar y t s β η ↔
      IsSharedBoundedDRCCPSOCPFeasible U kBar C d ξ r ε qVec RMat offset uBar y t s β η ∧
        ∀ uBar' y' t' s' β' η',
          IsSharedBoundedDRCCPSOCPFeasible U kBar C d ξ r ε qVec RMat offset uBar' y' t' s' β'
            η' → y ≤ y' := Iff.rfl

/-- Every feasible tuple for `Papers.arxiv_2210_01341.IsSharedBoundedDRCCPSOCPFeasible` induces
a feasible tuple for `Papers.arxiv_2210_01341.IsBoundedDRCCPSOCPFeasible` via constant
replication `l ↦ β` and `l ↦ η`. -/
theorem isBoundedDRCCPSOCPFeasible_of_shared {β : ℝ} {η : Fin N → Fin q → ℝ}
    (h : IsSharedBoundedDRCCPSOCPFeasible U kBar C d ξ r ε qVec RMat offset uBar y t s β η) :
    IsBoundedDRCCPSOCPFeasible U kBar C d ξ r ε qVec RMat offset uBar y t s
      (fun _ ↦ β) (fun _ ↦ η) := by
  rw [isSharedBoundedDRCCPSOCPFeasible_iff] at h
  rw [isBoundedDRCCPSOCPFeasible_iff]
  exact ⟨h.1, fun _ ↦ h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩

end BoundedIffs

section BoundedEquiv

private lemma isGeneralControlSynthesisFeasible_polyhedron_l2_iff_constraints {m k q N M : ℕ}
    (hN : 0 < N) {r : ℝ} (hr : 0 ≤ r) {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    (U : Set (EuclideanSpace ℝ (Fin (m + 1))))
    {C : Matrix (Fin q) (Fin k) ℝ} {d : Fin q → ℝ}
    (hcomp : IsCompact {ζ : EuclideanSpace ℝ (Fin k) | C *ᵥ WithLp.ofLp ζ ≤ d})
    {ξ : Fin N → EuclideanSpace ℝ (Fin k)} (hξ : ∀ i, C *ᵥ WithLp.ofLp (ξ i) ≤ d)
    (qVec : Fin M → Fin (m + 1) → ℝ) (RMat : Fin M → Matrix (Fin (m + 1)) (Fin k) ℝ)
    (offset : Fin M → ℝ) (uBar : EuclideanSpace ℝ (Fin (m + 1))) :
    IsGeneralControlSynthesisFeasible 2 1 U
        {ζ : EuclideanSpace ℝ (Fin k) | C *ᵥ WithLp.ofLp ζ ≤ d} ξ r ε qVec RMat offset uBar ↔
      ∃ (t : Fin M → ℝ) (s : Fin M → Fin N → ℝ) (β : Fin M → ℝ)
        (η : Fin M → Fin N → Fin q → ℝ),
        uBar ∈ U ∧ (∀ l : Fin M, 0 ≤ β l) ∧
        (∀ l : Fin M, β l * r + (N : ℝ)⁻¹ * (∑ i : Fin N, s l i) - t l * ε ≤ 0) ∧
        (∀ (l : Fin M) (i : Fin N), 0 ≤ s l i) ∧
        (∀ (l : Fin M) (i : Fin N), WithLp.ofLp uBar ⬝ᵥ qVec l + t l +
          (WithLp.ofLp uBar ᵥ* RMat l - η l i ᵥ* C) ⬝ᵥ WithLp.ofLp (ξ i) + η l i ⬝ᵥ d + offset l ≤
            s l i) ∧
        (∀ (l : Fin M) (i : Fin N),
          ‖WithLp.toLp 2 (WithLp.ofLp uBar ᵥ* RMat l - η l i ᵥ* C)‖ ≤ β l ∧ 0 ≤ η l i) := by
  rw [isGeneralControlSynthesisFeasible_iff]
  have hcongr : ∀ l : Fin M,
      IsDRCVaRFeasible
        (empiricalWassersteinBall 1
          {ζ : EuclideanSpace ℝ (Fin k) | C *ᵥ WithLp.ofLp ζ ≤ d} ξ r)
        (fun ζ : EuclideanSpace ℝ (Fin k) ↦
          affineUncertainConstraint (qVec l) (RMat l) (offset l) uBar (WithLp.ofLp ζ)) ε ↔
      ∃ (tl : ℝ) (sl : Fin N → ℝ) (βl : ℝ) (ηl : Fin N → Fin q → ℝ),
        0 ≤ βl ∧ (βl * r + (N : ℝ)⁻¹ * (∑ i : Fin N, sl i) - tl * ε ≤ 0) ∧
        (∀ i : Fin N, 0 ≤ sl i) ∧
        (∀ i : Fin N, WithLp.ofLp uBar ⬝ᵥ qVec l + tl +
          (WithLp.ofLp uBar ᵥ* RMat l - ηl i ᵥ* C) ⬝ᵥ WithLp.ofLp (ξ i) + ηl i ⬝ᵥ d + offset l ≤
            sl i) ∧
        (∀ i : Fin N,
          ‖WithLp.toLp 2 (WithLp.ofLp uBar ᵥ* RMat l - ηl i ᵥ* C)‖ ≤ βl ∧ 0 ≤ ηl i) := fun l ↦ by
    have hfun : (fun ζ : EuclideanSpace ℝ (Fin k) ↦
        affineUncertainConstraint (qVec l) (RMat l) (offset l) uBar (WithLp.ofLp ζ)) =
        fun ζ : PiLp 2 (fun _ : Fin k ↦ ℝ) ↦
          (WithLp.ofLp uBar ᵥ* RMat l) ⬝ᵥ WithLp.ofLp ζ +
            (WithLp.ofLp uBar ⬝ᵥ qVec l + offset l) := by
      ext ζ; exact affineUncertainConstraint_eq_vecMul_dotProduct _ _ _ _ _
    rw [hfun, isDRCVaRFeasible_polyhedron_iff_exists_dual 2 2 C d hcomp hN ξ hξ
      (WithLp.ofLp uBar ᵥ* RMat l) (WithLp.ofLp uBar ⬝ᵥ qVec l + offset l) hr hε]
    refine exists_congr fun tl ↦ exists_congr fun sl ↦ exists_congr fun βl ↦
      exists_congr fun ηl ↦ ?_
    have htr : ∀ i : Fin N, C.transpose *ᵥ ηl i = ηl i ᵥ* C := fun i ↦
      Matrix.mulVec_transpose C (ηl i)
    have hlin : ∀ i : Fin N,
        (WithLp.ofLp uBar ⬝ᵥ qVec l + offset l) + tl +
          (WithLp.ofLp uBar ᵥ* RMat l - C.transpose *ᵥ ηl i) ⬝ᵥ WithLp.ofLp (ξ i) +
          d ⬝ᵥ ηl i =
        WithLp.ofLp uBar ⬝ᵥ qVec l + tl +
          (WithLp.ofLp uBar ᵥ* RMat l - ηl i ᵥ* C) ⬝ᵥ WithLp.ofLp (ξ i) +
          ηl i ⬝ᵥ d + offset l := fun i ↦ by rw [htr i, dotProduct_comm d (ηl i)]; ring
    simp_rw [hlin, htr]
    exact ⟨fun ⟨hβ, hs0, hη0, hnorm, hineq, hbud⟩ ↦
        ⟨hβ, hbud, hs0, hineq, fun i ↦ ⟨hnorm i, hη0 i⟩⟩,
      fun ⟨hβ, hbud, hs0, hineq, hnh⟩ ↦
        ⟨hβ, hs0, fun i ↦ (hnh i).2, fun i ↦ (hnh i).1, hineq, hbud⟩⟩
  simp_rw [hcongr]
  constructor
  · rintro ⟨hu, hall⟩; choose t s β η hdual using hall
    exact ⟨t, s, β, η, hu, fun l ↦ (hdual l).1, fun l ↦ (hdual l).2.1,
      fun l i ↦ (hdual l).2.2.1 i, fun l i ↦ (hdual l).2.2.2.1 i,
      fun l i ↦ (hdual l).2.2.2.2 i⟩
  · rintro ⟨t, s, β, η, hu, hβ, hbud, hs0, hineq, hnh⟩
    exact ⟨hu, fun l ↦ ⟨t l, s l, β l, η l, hβ l, hbud l, hs0 l, hineq l, hnh l⟩⟩

/-- **Compact-polyhedron Euclidean DRCCP feasible-projection equivalence (per-constraint SOCP)**:
for `0 < N`, `0 ≤ r`, `ε ∈ Set.Ioo (0 : ℝ) 1`, compact polyhedron
`{ζ : EuclideanSpace ℝ (Fin k) | C *ᵥ WithLp.ofLp ζ ≤ d}`, and sample support
`∀ i, C *ᵥ WithLp.ofLp (ξ i) ≤ d`, `uBar` is feasible for the general control synthesis problem
under the 1-Wasserstein ball if and only if there exist `(y, t, s, β, η)` satisfying
`Papers.arxiv_2210_01341.IsBoundedDRCCPSOCPFeasible`. -/
theorem isGeneralControlSynthesisFeasible_polyhedron_l2_iff_exists_socp {m k q N M : ℕ}
    (hN : 0 < N) {r : ℝ} (hr : 0 ≤ r) {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    (U : Set (EuclideanSpace ℝ (Fin (m + 1)))) (kBar : EuclideanSpace ℝ (Fin (m + 1)))
    {C : Matrix (Fin q) (Fin k) ℝ} {d : Fin q → ℝ}
    (hcomp : IsCompact {ζ : EuclideanSpace ℝ (Fin k) | C *ᵥ WithLp.ofLp ζ ≤ d})
    {ξ : Fin N → EuclideanSpace ℝ (Fin k)} (hξ : ∀ i, C *ᵥ WithLp.ofLp (ξ i) ≤ d)
    (qVec : Fin M → Fin (m + 1) → ℝ) (RMat : Fin M → Matrix (Fin (m + 1)) (Fin k) ℝ)
    (offset : Fin M → ℝ) (uBar : EuclideanSpace ℝ (Fin (m + 1))) :
    IsGeneralControlSynthesisFeasible 2 1 U
        {ζ : EuclideanSpace ℝ (Fin k) | C *ᵥ WithLp.ofLp ζ ≤ d} ξ r ε qVec RMat offset uBar ↔
      ∃ y t s β η, IsBoundedDRCCPSOCPFeasible U kBar C d ξ r ε qVec RMat offset uBar y t s β η := by
  rw [isGeneralControlSynthesisFeasible_polyhedron_l2_iff_constraints hN hr hε U hcomp hξ]
  refine ⟨fun ⟨t, s, β, η, hu, hβ, hbud, hs0, hineq, hnh⟩ ↦
    ⟨generalControlSynthesisObj kBar uBar, t, s, β, η, isBoundedDRCCPSOCPFeasible_iff.mpr
      ⟨hu, hβ, hbud, hs0, hineq, hnh,
        (socObjectiveIneq_iff_generalControlSynthesisObj_le kBar uBar _).mpr le_rfl⟩⟩,
    fun ⟨y, t, s, β, η, hsocp⟩ ↦ ?_⟩
  rw [isBoundedDRCCPSOCPFeasible_iff] at hsocp
  exact ⟨t, s, β, η, hsocp.1, hsocp.2.1, hsocp.2.2.1, hsocp.2.2.2.1, hsocp.2.2.2.2.1,
    hsocp.2.2.2.2.2.1⟩

/-- **Conservative soundness of the shared-multiplier polyhedral SOCP**: under `0 < N`, `0 ≤ r`,
`ε ∈ Set.Ioo (0 : ℝ) 1`, compact `{ζ | C *ᵥ WithLp.ofLp ζ ≤ d}`, and
`∀ i, C *ᵥ WithLp.ofLp (ξ i) ≤ d`, every `(uBar, y, t, s, β, η)` satisfying
`Papers.arxiv_2210_01341.IsSharedBoundedDRCCPSOCPFeasible` projects to a feasible control `uBar`
for `Papers.arxiv_2210_01341.IsGeneralControlSynthesisFeasible`. -/
theorem isGeneralControlSynthesisFeasible_polyhedron_l2_of_shared {m k q N M : ℕ}
    (hN : 0 < N) {r : ℝ} (hr : 0 ≤ r) {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    {U : Set (EuclideanSpace ℝ (Fin (m + 1)))} {kBar : EuclideanSpace ℝ (Fin (m + 1))}
    {C : Matrix (Fin q) (Fin k) ℝ} {d : Fin q → ℝ}
    (hcomp : IsCompact {ζ : EuclideanSpace ℝ (Fin k) | C *ᵥ WithLp.ofLp ζ ≤ d})
    {ξ : Fin N → EuclideanSpace ℝ (Fin k)} (hξ : ∀ i, C *ᵥ WithLp.ofLp (ξ i) ≤ d)
    {qVec : Fin M → Fin (m + 1) → ℝ} {RMat : Fin M → Matrix (Fin (m + 1)) (Fin k) ℝ}
    {offset : Fin M → ℝ} {uBar : EuclideanSpace ℝ (Fin (m + 1))}
    {y : ℝ} {t : Fin M → ℝ} {s : Fin M → Fin N → ℝ} {β : ℝ} {η : Fin N → Fin q → ℝ}
    (h : IsSharedBoundedDRCCPSOCPFeasible U kBar C d ξ r ε qVec RMat offset uBar y t s β η) :
    IsGeneralControlSynthesisFeasible 2 1 U
      {ζ : EuclideanSpace ℝ (Fin k) | C *ᵥ WithLp.ofLp ζ ≤ d} ξ r ε qVec RMat offset uBar :=
  (isGeneralControlSynthesisFeasible_polyhedron_l2_iff_exists_socp hN hr hε U kBar hcomp hξ
    qVec RMat offset uBar).mpr
    ⟨y, t, s, fun _ ↦ β, fun _ ↦ η, isBoundedDRCCPSOCPFeasible_of_shared h⟩

/-- **Compact-polyhedron Euclidean DRCCP optimal-value equivalence (per-constraint SOCP)**: for
`0 < N`, `0 ≤ r`, `ε ∈ Set.Ioo (0 : ℝ) 1`, compact `{ζ | C *ᵥ WithLp.ofLp ζ ≤ d}`, and
`∀ i, C *ᵥ WithLp.ofLp (ξ i) ≤ d`, the `EReal` optimal value of the general control synthesis
problem coincides with the `EReal` infimum of `y` over
`Papers.arxiv_2210_01341.IsBoundedDRCCPSOCPFeasible`. -/
theorem iInf_generalControlSynthesisObj_polyhedron_l2_eq_socp {m k q N M : ℕ}
    (hN : 0 < N) {r : ℝ} (hr : 0 ≤ r) {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    (U : Set (EuclideanSpace ℝ (Fin (m + 1)))) (kBar : EuclideanSpace ℝ (Fin (m + 1)))
    {C : Matrix (Fin q) (Fin k) ℝ} {d : Fin q → ℝ}
    (hcomp : IsCompact {ζ : EuclideanSpace ℝ (Fin k) | C *ᵥ WithLp.ofLp ζ ≤ d})
    {ξ : Fin N → EuclideanSpace ℝ (Fin k)} (hξ : ∀ i, C *ᵥ WithLp.ofLp (ξ i) ≤ d)
    (qVec : Fin M → Fin (m + 1) → ℝ) (RMat : Fin M → Matrix (Fin (m + 1)) (Fin k) ℝ)
    (offset : Fin M → ℝ) :
    (⨅ (uBar : EuclideanSpace ℝ (Fin (m + 1)))
      (_ : IsGeneralControlSynthesisFeasible 2 1 U
        {ζ : EuclideanSpace ℝ (Fin k) | C *ᵥ WithLp.ofLp ζ ≤ d} ξ r ε qVec RMat offset uBar),
      (generalControlSynthesisObj kBar uBar : EReal)) =
    ⨅ (uBar : EuclideanSpace ℝ (Fin (m + 1))) (y : ℝ) (t : Fin M → ℝ) (s : Fin M → Fin N → ℝ)
      (β : Fin M → ℝ) (η : Fin M → Fin N → Fin q → ℝ)
      (_ : IsBoundedDRCCPSOCPFeasible U kBar C d ξ r ε qVec RMat offset uBar y t s β η),
      (y : EReal) := by
  refine le_antisymm ?_ ?_
  · refine le_iInf fun uBar ↦ le_iInf fun y ↦ le_iInf fun t ↦ le_iInf fun s ↦
      le_iInf fun β ↦ le_iInf fun η ↦ le_iInf fun hsocp ↦ ?_
    exact (iInf₂_le uBar ((isGeneralControlSynthesisFeasible_polyhedron_l2_iff_exists_socp hN hr
      hε U kBar hcomp hξ qVec RMat offset uBar).mpr ⟨y, t, s, β, η, hsocp⟩)).trans
      (EReal.coe_le_coe_iff.mpr ((socObjectiveIneq_iff_generalControlSynthesisObj_le kBar uBar
        y).mp ((isBoundedDRCCPSOCPFeasible_iff.mp hsocp).2.2.2.2.2.2)))
  · refine le_iInf fun uBar ↦ le_iInf fun hfeas ↦ ?_
    obtain ⟨t, s, β, η, hu, hβ, hbud, hs0, hineq, hnh⟩ :=
      (isGeneralControlSynthesisFeasible_polyhedron_l2_iff_constraints hN hr hε U hcomp hξ
        qVec RMat offset uBar).mp hfeas
    have hsocp : IsBoundedDRCCPSOCPFeasible U kBar C d ξ r ε qVec RMat offset uBar
        (generalControlSynthesisObj kBar uBar) t s β η :=
      isBoundedDRCCPSOCPFeasible_iff.mpr ⟨hu, hβ, hbud, hs0, hineq, hnh,
        (socObjectiveIneq_iff_generalControlSynthesisObj_le kBar uBar _).mpr le_rfl⟩
    exact iInf_le_of_le uBar (iInf_le_of_le (generalControlSynthesisObj kBar uBar)
      (iInf_le_of_le t (iInf_le_of_le s (iInf_le_of_le β (iInf_le_of_le η (iInf_le _ hsocp))))))

/-- **Compact-polyhedron Euclidean DRCCP optimizer soundness (per-constraint SOCP to synthesis)**:
under `0 < N`, `0 ≤ r`, `ε ∈ Set.Ioo (0 : ℝ) 1`, compact `{ζ | C *ᵥ WithLp.ofLp ζ ≤ d}`, and
`∀ i, C *ᵥ WithLp.ofLp (ξ i) ≤ d`, every `(uBar, y, t, s, β, η)` satisfying
`Papers.arxiv_2210_01341.IsBoundedDRCCPSOCPOptimal` yields a globally optimal control `uBar` for
the general control synthesis problem with
`y = Papers.arxiv_2210_01341.generalControlSynthesisObj kBar uBar`. -/
theorem isBoundedDRCCPSOCPOptimal_imp_optimal {m k q N M : ℕ}
    (hN : 0 < N) {r : ℝ} (hr : 0 ≤ r) {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    {U : Set (EuclideanSpace ℝ (Fin (m + 1)))} {kBar : EuclideanSpace ℝ (Fin (m + 1))}
    {C : Matrix (Fin q) (Fin k) ℝ} {d : Fin q → ℝ}
    (hcomp : IsCompact {ζ : EuclideanSpace ℝ (Fin k) | C *ᵥ WithLp.ofLp ζ ≤ d})
    {ξ : Fin N → EuclideanSpace ℝ (Fin k)} (hξ : ∀ i, C *ᵥ WithLp.ofLp (ξ i) ≤ d)
    {qVec : Fin M → Fin (m + 1) → ℝ} {RMat : Fin M → Matrix (Fin (m + 1)) (Fin k) ℝ}
    {offset : Fin M → ℝ} {uBar : EuclideanSpace ℝ (Fin (m + 1))}
    {y : ℝ} {t : Fin M → ℝ} {s : Fin M → Fin N → ℝ}
    {β : Fin M → ℝ} {η : Fin M → Fin N → Fin q → ℝ}
    (hopt : IsBoundedDRCCPSOCPOptimal U kBar C d ξ r ε qVec RMat offset uBar y t s β η) :
    IsGeneralControlSynthesisOptimal 2 1 U kBar
        {ζ : EuclideanSpace ℝ (Fin k) | C *ᵥ WithLp.ofLp ζ ≤ d} ξ r ε qVec RMat offset uBar ∧
      y = generalControlSynthesisObj kBar uBar := by
  rw [isBoundedDRCCPSOCPOptimal_iff] at hopt
  obtain ⟨hsocp, hmin⟩ := hopt
  have hp := isBoundedDRCCPSOCPFeasible_iff.mp hsocp
  have htight : IsBoundedDRCCPSOCPFeasible U kBar C d ξ r ε qVec RMat offset uBar
      (generalControlSynthesisObj kBar uBar) t s β η :=
    isBoundedDRCCPSOCPFeasible_iff.mpr ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1,
      hp.2.2.2.2.2.1, (socObjectiveIneq_iff_generalControlSynthesisObj_le kBar uBar _).mpr le_rfl⟩
  have hy_eq : y = generalControlSynthesisObj kBar uBar :=
    le_antisymm (hmin uBar (generalControlSynthesisObj kBar uBar) t s β η htight)
      ((socObjectiveIneq_iff_generalControlSynthesisObj_le kBar uBar y).mp hp.2.2.2.2.2.2)
  refine ⟨isGeneralControlSynthesisOptimal_iff.mpr ⟨?_, fun uBar' hfeas' ↦ ?_⟩, hy_eq⟩
  · exact (isGeneralControlSynthesisFeasible_polyhedron_l2_iff_exists_socp hN hr hε U kBar hcomp
      hξ qVec RMat offset uBar).mpr ⟨y, t, s, β, η, hsocp⟩
  · obtain ⟨t', s', β', η', hu', hβ', hbud', hs0', hineq', hnh'⟩ :=
      (isGeneralControlSynthesisFeasible_polyhedron_l2_iff_constraints hN hr hε U hcomp hξ
        qVec RMat offset uBar').mp hfeas'
    rw [← hy_eq]
    exact hmin uBar' (generalControlSynthesisObj kBar uBar') t' s' β' η'
      (isBoundedDRCCPSOCPFeasible_iff.mpr ⟨hu', hβ', hbud', hs0', hineq', hnh',
        (socObjectiveIneq_iff_generalControlSynthesisObj_le kBar uBar' _).mpr le_rfl⟩)

/-- **Compact-polyhedron Euclidean DRCCP optimizer correspondence (per-constraint SOCP)**: under
`0 < N`, `0 ≤ r`, `ε ∈ Set.Ioo (0 : ℝ) 1`, compact `{ζ | C *ᵥ WithLp.ofLp ζ ≤ d}`, and
`∀ i, C *ᵥ WithLp.ofLp (ξ i) ≤ d`, `uBar` is globally optimal for the general control synthesis
problem if and only if there exist `(t, s, β, η)` such that
`(uBar, Papers.arxiv_2210_01341.generalControlSynthesisObj kBar uBar, t, s, β, η)` satisfies
`Papers.arxiv_2210_01341.IsBoundedDRCCPSOCPOptimal`. -/
theorem isGeneralControlSynthesisOptimal_polyhedron_l2_iff_exists_socpOptimal {m k q N M : ℕ}
    (hN : 0 < N) {r : ℝ} (hr : 0 ≤ r) {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    (U : Set (EuclideanSpace ℝ (Fin (m + 1)))) (kBar : EuclideanSpace ℝ (Fin (m + 1)))
    {C : Matrix (Fin q) (Fin k) ℝ} {d : Fin q → ℝ}
    (hcomp : IsCompact {ζ : EuclideanSpace ℝ (Fin k) | C *ᵥ WithLp.ofLp ζ ≤ d})
    {ξ : Fin N → EuclideanSpace ℝ (Fin k)} (hξ : ∀ i, C *ᵥ WithLp.ofLp (ξ i) ≤ d)
    (qVec : Fin M → Fin (m + 1) → ℝ) (RMat : Fin M → Matrix (Fin (m + 1)) (Fin k) ℝ)
    (offset : Fin M → ℝ) (uBar : EuclideanSpace ℝ (Fin (m + 1))) :
    IsGeneralControlSynthesisOptimal 2 1 U kBar
        {ζ : EuclideanSpace ℝ (Fin k) | C *ᵥ WithLp.ofLp ζ ≤ d} ξ r ε qVec RMat offset uBar ↔
      ∃ t s β η, IsBoundedDRCCPSOCPOptimal U kBar C d ξ r ε qVec RMat offset uBar
        (generalControlSynthesisObj kBar uBar) t s β η := by
  refine ⟨fun hopt ↦ ?_, fun ⟨t, s, β, η, hopt⟩ ↦
    (isBoundedDRCCPSOCPOptimal_imp_optimal hN hr hε hcomp hξ hopt).1⟩
  rw [isGeneralControlSynthesisOptimal_iff] at hopt
  obtain ⟨hfeas, hmin⟩ := hopt
  obtain ⟨t, s, β, η, hu, hβ, hbud, hs0, hineq, hnh⟩ :=
    (isGeneralControlSynthesisFeasible_polyhedron_l2_iff_constraints hN hr hε U hcomp hξ
      qVec RMat offset uBar).mp hfeas
  refine ⟨t, s, β, η, isBoundedDRCCPSOCPOptimal_iff.mpr
    ⟨isBoundedDRCCPSOCPFeasible_iff.mpr ⟨hu, hβ, hbud, hs0, hineq, hnh,
      (socObjectiveIneq_iff_generalControlSynthesisObj_le kBar uBar _).mpr le_rfl⟩,
      fun uBar' y' t' s' β' η' hsocp' ↦ ?_⟩⟩
  exact (hmin uBar' ((isGeneralControlSynthesisFeasible_polyhedron_l2_iff_exists_socp hN hr hε U
    kBar hcomp hξ qVec RMat offset uBar').mpr ⟨y', t', s', β', η', hsocp'⟩)).trans
    ((socObjectiveIneq_iff_generalControlSynthesisObj_le kBar uBar' y').mp
      ((isBoundedDRCCPSOCPFeasible_iff.mp hsocp').2.2.2.2.2.2))

/-- **Compact-polyhedron Euclidean DRCCP existential optimizer equivalence (per-constraint SOCP)**:
under `0 < N`, `0 ≤ r`, `ε ∈ Set.Ioo (0 : ℝ) 1`, compact `{ζ | C *ᵥ WithLp.ofLp ζ ≤ d}`, and
`∀ i, C *ᵥ WithLp.ofLp (ξ i) ≤ d`, there exist `(y, t, s, β, η)` satisfying
`Papers.arxiv_2210_01341.IsBoundedDRCCPSOCPOptimal` if and only if `uBar` is globally optimal
for `Papers.arxiv_2210_01341.IsGeneralControlSynthesisOptimal`. -/
theorem exists_isBoundedDRCCPSOCPOptimal_iff_isGeneralControlSynthesisOptimal {m k q N M : ℕ}
    (hN : 0 < N) {r : ℝ} (hr : 0 ≤ r) {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    (U : Set (EuclideanSpace ℝ (Fin (m + 1)))) (kBar : EuclideanSpace ℝ (Fin (m + 1)))
    {C : Matrix (Fin q) (Fin k) ℝ} {d : Fin q → ℝ}
    (hcomp : IsCompact {ζ : EuclideanSpace ℝ (Fin k) | C *ᵥ WithLp.ofLp ζ ≤ d})
    {ξ : Fin N → EuclideanSpace ℝ (Fin k)} (hξ : ∀ i, C *ᵥ WithLp.ofLp (ξ i) ≤ d)
    (qVec : Fin M → Fin (m + 1) → ℝ) (RMat : Fin M → Matrix (Fin (m + 1)) (Fin k) ℝ)
    (offset : Fin M → ℝ) (uBar : EuclideanSpace ℝ (Fin (m + 1))) :
    (∃ y t s β η, IsBoundedDRCCPSOCPOptimal U kBar C d ξ r ε qVec RMat offset uBar y t s β η) ↔
      IsGeneralControlSynthesisOptimal 2 1 U kBar
        {ζ : EuclideanSpace ℝ (Fin k) | C *ᵥ WithLp.ofLp ζ ≤ d} ξ r ε qVec RMat offset uBar := by
  refine ⟨fun ⟨y, t, s, β, η, hopt⟩ ↦
    (isBoundedDRCCPSOCPOptimal_imp_optimal hN hr hε hcomp hξ hopt).1, fun hopt ↦ ?_⟩
  obtain ⟨t, s, β, η, hsocp⟩ :=
    (isGeneralControlSynthesisOptimal_polyhedron_l2_iff_exists_socpOptimal hN hr hε U kBar hcomp
      hξ qVec RMat offset uBar).mp hopt
  exact ⟨generalControlSynthesisObj kBar uBar, t, s, β, η, hsocp⟩

/-- **Single-constraint (`M = 1`) coincidence of shared and per-constraint polyhedral SOCPs**:
for `Fin 1`, existence of shared multipliers `(β, η)` satisfying
`Papers.arxiv_2210_01341.IsSharedBoundedDRCCPSOCPFeasible` is equivalent to existence of indexed
multipliers `(β, η)` satisfying `Papers.arxiv_2210_01341.IsBoundedDRCCPSOCPFeasible`. -/
theorem exists_isSharedBoundedDRCCPSOCPFeasible_fin_one_iff {m k q N : ℕ}
    (U : Set (EuclideanSpace ℝ (Fin (m + 1)))) (kBar : EuclideanSpace ℝ (Fin (m + 1)))
    (C : Matrix (Fin q) (Fin k) ℝ) (d : Fin q → ℝ) (ξ : Fin N → EuclideanSpace ℝ (Fin k))
    (r ε : ℝ) (qVec : Fin 1 → Fin (m + 1) → ℝ)
    (RMat : Fin 1 → Matrix (Fin (m + 1)) (Fin k) ℝ) (offset : Fin 1 → ℝ)
    (uBar : EuclideanSpace ℝ (Fin (m + 1))) (y : ℝ) (t : Fin 1 → ℝ) (s : Fin 1 → Fin N → ℝ) :
    (∃ β η, IsSharedBoundedDRCCPSOCPFeasible U kBar C d ξ r ε qVec RMat offset uBar y t s β η) ↔
      (∃ β η, IsBoundedDRCCPSOCPFeasible U kBar C d ξ r ε qVec RMat offset uBar y t s β η) := by
  refine ⟨fun ⟨β, η, h⟩ ↦ ⟨fun _ ↦ β, fun _ ↦ η, isBoundedDRCCPSOCPFeasible_of_shared h⟩,
    fun ⟨β, η, h⟩ ↦ ⟨β 0, η 0, ?_⟩⟩
  rw [isBoundedDRCCPSOCPFeasible_iff] at h
  rw [isSharedBoundedDRCCPSOCPFeasible_iff]
  refine ⟨h.1, h.2.1 0, fun l ↦ ?_, h.2.2.2.1, fun l i ↦ ?_, fun l i ↦ ?_, h.2.2.2.2.2.2⟩
  · rw [Subsingleton.elim l 0]; exact h.2.2.1 0
  · rw [Subsingleton.elim l 0]; exact h.2.2.2.2.1 0 i
  · rw [Subsingleton.elim l 0]; exact h.2.2.2.2.2.1 0 i

private lemma abs_apply_le_norm_toLp_two {k : ℕ} (v : Fin k → ℝ) (j : Fin k) :
    |v j| ≤ ‖WithLp.toLp 2 v‖ := by
  simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (WithLp.toLp 2 v) j

private lemma vecMul_firstRow_apply_zero (v : Fin 2 → ℝ) (a : ℝ) :
    (v ᵥ* Matrix.of ![![a], ![0]]) (0 : Fin 1) = v 0 * a := by
  change ∑ j : Fin 2, v j * ![![a], ![0]] j 0 = v 0 * a
  rw [Fin.sum_univ_two]; change v 0 * a + v 1 * 0 = v 0 * a; ring

private lemma vecMul_unitIntervalMat_apply_zero (w : Fin 2 → ℝ) :
    (w ᵥ* Matrix.of ![![(1 : ℝ)], ![-1]]) (0 : Fin 1) = w 0 - w 1 := by
  change ∑ j : Fin 2, w j * ![![(1 : ℝ)], ![-1]] j 0 = w 0 - w 1
  rw [Fin.sum_univ_two]; change w 0 * 1 + w 1 * (-1) = w 0 - w 1; ring

private lemma polyhedron_unitInterval_eq_closedBall :
    let C : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![(1 : ℝ)], ![-1]]
    let d : Fin 2 → ℝ := ![(1 : ℝ), 1]
    {ζ : EuclideanSpace ℝ (Fin 1) | C *ᵥ WithLp.ofLp ζ ≤ d} =
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1 := by
  intro C d; ext ζ
  have hnorm : ‖ζ‖ = |ζ 0| := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _), EuclideanSpace.norm_sq_eq, Fin.sum_univ_one,
      Real.norm_eq_abs]
  rw [Set.mem_ofPred_eq, Metric.mem_closedBall, dist_zero_right, hnorm, abs_le]
  constructor
  · intro h
    have h0 : 1 * ζ 0 ≤ 1 := by
      have h0' := h 0; simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one] at h0'; exact h0'
    have h1 : (-1) * ζ 0 ≤ 1 := by
      have h1' := h 1; simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one] at h1'; exact h1'
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hlow, hhigh⟩; rw [Pi.le_def, Fin.forall_fin_two]
    refine ⟨?_, ?_⟩
    · change ∑ j : Fin 1, (1 : ℝ) * ζ j ≤ 1; rw [Fin.sum_univ_one]; linarith
    · change ∑ j : Fin 1, (-1 : ℝ) * ζ j ≤ 1; rw [Fin.sum_univ_one]; linarith

/-- **Two-constraint (`M = 2`) non-equivalence witness for shared polyhedral multipliers**:
on the compact interval `Ξ = [-1, 1]` in `EuclideanSpace ℝ (Fin 1)` (with nonempty interior,
empirical sample `ξ 0 = 0 ∈ Ξ`, positive Wasserstein radius `r = 10`, and risk level `ε = 1 / 2`),
two affine constraints with opposite disturbance sensitivities `(RMat 0) 0 0 = 1` and
`(RMat 1) 0 0 = -1` and offset `-1` satisfy `ζ 0 - 1 ≤ 0` and `-ζ 0 - 1 ≤ 0` everywhere on `Ξ`.
Consequently, `kBar = Papers.arxiv_2210_01341.augmentedControl 0` is globally optimal for
`Papers.arxiv_2210_01341.IsGeneralControlSynthesisOptimal` and for
`Papers.arxiv_2210_01341.IsBoundedDRCCPSOCPOptimal` at objective value `0`, whereas
`Papers.arxiv_2210_01341.IsSharedBoundedDRCCPSOCPFeasible` admits no feasible tuple at `kBar`
(and in fact no feasible tuple over `U = Papers.arxiv_2210_01341.augmentedInputSet 1`). -/
theorem not_equiv_sharedBoundedDRCCPSOCP_fin_two :
    let U : Set (EuclideanSpace ℝ (Fin 2)) := augmentedInputSet 1
    let kBar : EuclideanSpace ℝ (Fin 2) := augmentedControl 0
    let C : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![(1 : ℝ)], ![-1]]
    let d : Fin 2 → ℝ := ![(1 : ℝ), 1]
    let Ξ : Set (EuclideanSpace ℝ (Fin 1)) := {ζ | C *ᵥ WithLp.ofLp ζ ≤ d}
    let ξ : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ WithLp.toLp 2 ![0]
    let r : ℝ := 10
    let ε : ℝ := 1 / 2
    let qVec : Fin 2 → Fin 2 → ℝ := fun _ ↦ 0
    let RMat : Fin 2 → Matrix (Fin 2) (Fin 1) ℝ :=
      ![Matrix.of ![![(1 : ℝ)], ![0]], Matrix.of ![![(-1 : ℝ)], ![0]]]
    let offset : Fin 2 → ℝ := fun _ ↦ -1
    IsCompact Ξ ∧ (interior Ξ).Nonempty ∧ (∀ i, C *ᵥ WithLp.ofLp (ξ i) ≤ d) ∧
      0 < r ∧ ε ∈ Set.Ioo (0 : ℝ) 1 ∧
      IsGeneralControlSynthesisOptimal 2 1 U kBar Ξ ξ r ε qVec RMat offset kBar ∧
      (∃ t s β η, IsBoundedDRCCPSOCPOptimal U kBar C d ξ r ε qVec RMat offset kBar 0 t s β η) ∧
      (¬ ∃ y t s β η,
        IsSharedBoundedDRCCPSOCPFeasible U kBar C d ξ r ε qVec RMat offset kBar y t s β η) ∧
      (¬ ∃ uBar y t s β η,
        IsSharedBoundedDRCCPSOCPFeasible U kBar C d ξ r ε qVec RMat offset uBar y t s β η) := by
  intro U kBar C d Ξ ξ r ε qVec RMat offset
  have hΞ_eq : Ξ = Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1 :=
    polyhedron_unitInterval_eq_closedBall
  have hcomp : IsCompact Ξ := by rw [hΞ_eq]; exact isCompact_closedBall _ 1
  have hint_ne : (interior Ξ).Nonempty := by
    rw [hΞ_eq]; exact ⟨0, Metric.ball_subset_interior_closedBall (Metric.mem_ball_self zero_lt_one)⟩
  have hξ : ∀ i, C *ᵥ WithLp.ofLp (ξ i) ≤ d := fun i ↦ by
    change ξ i ∈ Ξ; rw [hΞ_eq, Metric.mem_closedBall, dist_zero_right]
    have h0 : ξ i = 0 := by ext j; fin_cases j; rfl
    simp [h0]
  have hr_pos : 0 < r := by norm_num [r]
  have hε : ε ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num [ε], by norm_num [ε]⟩
  let ηWit : Fin 2 → Fin 1 → Fin 2 → ℝ := fun l _ ↦ if l = 0 then ![(1 : ℝ), 0] else ![0, 1]
  have hkBar0 : kBar 0 = 1 := augmentedControl_zero 0
  have hfeas_kBar : IsBoundedDRCCPSOCPFeasible U kBar C d ξ r ε qVec RMat offset kBar 0
      0 0 0 ηWit := by
    rw [isBoundedDRCCPSOCPFeasible_iff, socObjectiveIneq_iff_generalControlSynthesisObj_le]
    refine ⟨augmentedControl_mem_augmentedInputSet 0, fun _ ↦ le_rfl,
      fun _ ↦ by simp, fun _ _ ↦ le_rfl, ?_, ?_, by simp⟩
    · rw [Fin.forall_fin_two]
      constructor <;> intro i <;> fin_cases i <;>
        simp [qVec, ξ, ηWit, d, offset, dotProduct, Fin.sum_univ_two]
    · rw [Fin.forall_fin_two]
      constructor <;> intro i
      · refine ⟨?_, fun j ↦ by fin_cases j <;> simp [ηWit]⟩
        have hzero : WithLp.ofLp kBar ᵥ* RMat 0 - ηWit 0 i ᵥ* C = 0 := by
          ext j; rw [Subsingleton.elim j 0, Pi.sub_apply, Pi.zero_apply]
          change (WithLp.ofLp kBar ᵥ* Matrix.of ![![(1 : ℝ)], ![0]]) 0 -
            (![(1 : ℝ), 0] ᵥ* Matrix.of ![![(1 : ℝ)], ![-1]]) 0 = 0
          rw [vecMul_firstRow_apply_zero, vecMul_unitIntervalMat_apply_zero]
          change kBar 0 * 1 - (1 - 0) = 0; linarith [hkBar0]
        simp [hzero]
      · refine ⟨?_, fun j ↦ by fin_cases j <;> simp [ηWit]⟩
        have hzero : WithLp.ofLp kBar ᵥ* RMat 1 - ηWit 1 i ᵥ* C = 0 := by
          ext j; rw [Subsingleton.elim j 0, Pi.sub_apply, Pi.zero_apply]
          change (WithLp.ofLp kBar ᵥ* Matrix.of ![![(-1 : ℝ)], ![0]]) 0 -
            (![(0 : ℝ), 1] ᵥ* Matrix.of ![![(1 : ℝ)], ![-1]]) 0 = 0
          rw [vecMul_firstRow_apply_zero, vecMul_unitIntervalMat_apply_zero]
          change kBar 0 * (-1) - (0 - 1) = 0; linarith [hkBar0]
        simp [hzero]
  have hopt_socp : IsBoundedDRCCPSOCPOptimal U kBar C d ξ r ε qVec RMat offset kBar 0
      0 0 0 ηWit :=
    isBoundedDRCCPSOCPOptimal_iff.mpr ⟨hfeas_kBar, fun uBar' y' _ _ _ _ hsocp' ↦
      (generalControlSynthesisObj_nonneg kBar uBar').trans
        ((socObjectiveIneq_iff_generalControlSynthesisObj_le kBar uBar' y').mp
          ((isBoundedDRCCPSOCPFeasible_iff.mp hsocp').2.2.2.2.2.2))⟩
  have hopt_gen : IsGeneralControlSynthesisOptimal 2 1 U kBar Ξ ξ r ε qVec RMat offset kBar :=
    (isBoundedDRCCPSOCPOptimal_imp_optimal Nat.one_pos hr_pos.le hε hcomp hξ hopt_socp).1
  have hno_shared_all : ¬ ∃ uBar y t s β η,
      IsSharedBoundedDRCCPSOCPFeasible U kBar C d ξ r ε qVec RMat offset uBar y t s β η := by
    rintro ⟨uBar, y, t, s, β, η, hsh⟩
    rw [isSharedBoundedDRCCPSOCPFeasible_iff] at hsh
    obtain ⟨hu, _, hbud, hs0, hineq, hnh, _⟩ := hsh
    have hu0 : uBar 0 = 1 := mem_augmentedInputSet_iff.mp hu
    have hnorm0 := (abs_apply_le_norm_toLp_two _ 0).trans (hnh 0 0).1
    have hnorm1 := (abs_apply_le_norm_toLp_two _ 0).trans (hnh 1 0).1
    have hv0 : (WithLp.ofLp uBar ᵥ* RMat 0 - η 0 ᵥ* C) 0 = 1 - (η 0 0 - η 0 1) := by
      rw [Pi.sub_apply]
      change (WithLp.ofLp uBar ᵥ* Matrix.of ![![(1 : ℝ)], ![0]]) 0 -
        (η 0 ᵥ* Matrix.of ![![(1 : ℝ)], ![-1]]) 0 = 1 - (η 0 0 - η 0 1)
      rw [vecMul_firstRow_apply_zero, vecMul_unitIntervalMat_apply_zero]
      change uBar 0 * 1 - (η 0 0 - η 0 1) = 1 - (η 0 0 - η 0 1); rw [hu0, one_mul]
    have hv1 : (WithLp.ofLp uBar ᵥ* RMat 1 - η 0 ᵥ* C) 0 = -1 - (η 0 0 - η 0 1) := by
      rw [Pi.sub_apply]
      change (WithLp.ofLp uBar ᵥ* Matrix.of ![![(-1 : ℝ)], ![0]]) 0 -
        (η 0 ᵥ* Matrix.of ![![(1 : ℝ)], ![-1]]) 0 = -1 - (η 0 0 - η 0 1)
      rw [vecMul_firstRow_apply_zero, vecMul_unitIntervalMat_apply_zero]
      change uBar 0 * (-1) - (η 0 0 - η 0 1) = -1 - (η 0 0 - η 0 1); rw [hu0, one_mul]
    rw [hv0] at hnorm0; rw [hv1] at hnorm1
    have hβ1 : 1 ≤ β := by
      linarith [le_abs_self (1 - (η 0 0 - η 0 1)), neg_le_abs (-1 - (η 0 0 - η 0 1))]
    have hη00 : 0 ≤ η 0 0 := (hnh 0 0).2 0
    have hη01 : 0 ≤ η 0 1 := (hnh 0 0).2 1
    have hξ0 : WithLp.ofLp (ξ 0) = 0 := by ext j; fin_cases j; rfl
    have hineq0 := hineq 0 0
    have hq0 : qVec 0 = 0 := rfl
    rw [hq0, hξ0, dotProduct_zero, dotProduct_zero] at hineq0
    have hηd : η 0 ⬝ᵥ d = η 0 0 + η 0 1 := by
      change ∑ j : Fin 2, η 0 j * ![(1 : ℝ), 1] j = η 0 0 + η 0 1
      rw [Fin.sum_univ_two]; change η 0 0 * 1 + η 0 1 * 1 = η 0 0 + η 0 1; ring
    have hoff0 : offset 0 = -1 := rfl
    rw [hηd, hoff0] at hineq0
    have hbud0 := hbud 0
    simp only [r, ε, Nat.cast_one, inv_one, one_mul, Fin.sum_univ_one] at hbud0
    linarith [hs0 0 0]
  exact ⟨hcomp, hint_ne, hξ, hr_pos, hε, hopt_gen, ⟨0, 0, 0, ηWit, hopt_socp⟩,
    fun ⟨y, t, s, β, η, h⟩ ↦ hno_shared_all ⟨kBar, y, t, s, β, η, h⟩, hno_shared_all⟩

end BoundedEquiv

/-! ## 3. Comparison at $C = 0, d = 0$ -/

section ZeroMatrixComparison

/-- Setting `C = 0` and `d = 0` makes the Euclidean polyhedral support set coincide with
`Set.univ`. -/
theorem polyhedron_zero_eq_univ_l2 (k q : ℕ) :
    {ζ : EuclideanSpace ℝ (Fin k) |
      (0 : Matrix (Fin q) (Fin k) ℝ) *ᵥ WithLp.ofLp ζ ≤ 0} = Set.univ := by
  ext ζ; simp

/-- **Exact reduction of the per-constraint polyhedral SOCP at `C = 0, d = 0`**: for `0 < N` and
`0 ≤ r`, there exist per-constraint multipliers `(β, η)` satisfying
`Papers.arxiv_2210_01341.IsBoundedDRCCPSOCPFeasible` at `C = 0` and `d = 0` if and only if
`(uBar, y, t, s)` satisfies `Papers.arxiv_2210_01341.IsUnboundedDRCCPSOCPFeasible`. -/
theorem exists_isBoundedDRCCPSOCPFeasible_zero_iff {m k q N M : ℕ}
    (hN : 0 < N) {r : ℝ} (hr : 0 ≤ r)
    (U : Set (EuclideanSpace ℝ (Fin (m + 1)))) (kBar : EuclideanSpace ℝ (Fin (m + 1)))
    (ξ : Fin N → EuclideanSpace ℝ (Fin k)) (ε : ℝ)
    (qVec : Fin M → Fin (m + 1) → ℝ) (RMat : Fin M → Matrix (Fin (m + 1)) (Fin k) ℝ)
    (offset : Fin M → ℝ) (uBar : EuclideanSpace ℝ (Fin (m + 1))) (y : ℝ)
    (t : Fin M → ℝ) (s : Fin M → Fin N → ℝ) :
    (∃ β η, IsBoundedDRCCPSOCPFeasible U kBar (0 : Matrix (Fin q) (Fin k) ℝ) (0 : Fin q → ℝ)
        ξ r ε qVec RMat offset uBar y t s β η) ↔
      IsUnboundedDRCCPSOCPFeasible U kBar ξ r ε qVec RMat offset uBar y t s := by
  have hlin_zero : ∀ (l : Fin M) (i : Fin N) (v : Fin q → ℝ),
      WithLp.ofLp uBar ⬝ᵥ qVec l + t l +
        (WithLp.ofLp uBar ᵥ* RMat l - v ᵥ* (0 : Matrix (Fin q) (Fin k) ℝ)) ⬝ᵥ
          WithLp.ofLp (ξ i) + v ⬝ᵥ (0 : Fin q → ℝ) + offset l =
      affineUncertainConstraint (qVec l) (RMat l) (offset l) uBar (WithLp.ofLp (ξ i)) +
        t l := fun l i v ↦ by
    rw [Matrix.vecMul_zero, sub_zero, dotProduct_zero, add_zero,
      affineUncertainConstraint_def, Matrix.dotProduct_mulVec]; ring
  constructor
  · rintro ⟨β, η, h⟩
    rw [isBoundedDRCCPSOCPFeasible_iff] at h
    obtain ⟨hu, _, hbud, hs0, hineq, hnh, hsoc⟩ := h
    rw [isUnboundedDRCCPSOCPFeasible_iff]
    refine ⟨hu, fun l ↦ ?_, fun l i ↦ ⟨?_, hs0 l i⟩, hsoc⟩
    · have hnorm : ‖WithLp.toLp 2 (WithLp.ofLp uBar ᵥ* RMat l)‖ ≤ β l := by
        simpa only [Matrix.vecMul_zero, sub_zero] using (hnh l ⟨0, hN⟩).1
      have hmul : r * ‖WithLp.toLp 2 (WithLp.ofLp uBar ᵥ* RMat l)‖ ≤ β l * r :=
        (mul_comm r _).trans_le (mul_le_mul_of_nonneg_right hnorm hr)
      linarith [hbud l]
    · have hi := hineq l i; rwa [hlin_zero l i (η l i)] at hi
  · intro h
    rw [isUnboundedDRCCPSOCPFeasible_iff] at h
    obtain ⟨hu, hbud, hslack, hsoc⟩ := h
    refine ⟨fun l ↦ ‖WithLp.toLp 2 (WithLp.ofLp uBar ᵥ* RMat l)‖, fun _ _ _ ↦ 0, ?_⟩
    rw [isBoundedDRCCPSOCPFeasible_iff]
    refine ⟨hu, fun _ ↦ norm_nonneg _, fun l ↦ ?_, fun l i ↦ (hslack l i).2, fun l i ↦ ?_,
      fun _ _ ↦ ⟨by simp, fun _ ↦ le_rfl⟩, hsoc⟩
    · linarith [hbud l, mul_comm r ‖WithLp.toLp 2 (WithLp.ofLp uBar ᵥ* RMat l)‖]
    · rw [hlin_zero l i (fun _ ↦ 0)]; exact (hslack l i).1

/-- **Exact optimality reduction of the per-constraint polyhedral SOCP at `C = 0, d = 0`**: for
`0 < N` and `0 ≤ r`, there exist per-constraint multipliers `(β, η)` satisfying
`Papers.arxiv_2210_01341.IsBoundedDRCCPSOCPOptimal` at `C = 0` and `d = 0` if and only if
`(uBar, y, t, s)` satisfies `Papers.arxiv_2210_01341.IsUnboundedDRCCPSOCPOptimal`. -/
theorem exists_isBoundedDRCCPSOCPOptimal_zero_iff {m k q N M : ℕ}
    (hN : 0 < N) {r : ℝ} (hr : 0 ≤ r)
    (U : Set (EuclideanSpace ℝ (Fin (m + 1)))) (kBar : EuclideanSpace ℝ (Fin (m + 1)))
    (ξ : Fin N → EuclideanSpace ℝ (Fin k)) (ε : ℝ)
    (qVec : Fin M → Fin (m + 1) → ℝ) (RMat : Fin M → Matrix (Fin (m + 1)) (Fin k) ℝ)
    (offset : Fin M → ℝ) (uBar : EuclideanSpace ℝ (Fin (m + 1))) (y : ℝ)
    (t : Fin M → ℝ) (s : Fin M → Fin N → ℝ) :
    (∃ β η, IsBoundedDRCCPSOCPOptimal U kBar (0 : Matrix (Fin q) (Fin k) ℝ) (0 : Fin q → ℝ)
        ξ r ε qVec RMat offset uBar y t s β η) ↔
      IsUnboundedDRCCPSOCPOptimal U kBar ξ r ε qVec RMat offset uBar y t s := by
  have hmin :
      (∀ uBar' y' t' s' β' η',
        IsBoundedDRCCPSOCPFeasible U kBar (0 : Matrix (Fin q) (Fin k) ℝ) (0 : Fin q → ℝ)
          ξ r ε qVec RMat offset uBar' y' t' s' β' η' → y ≤ y') ↔
      (∀ uBar' y' t' s',
        IsUnboundedDRCCPSOCPFeasible U kBar ξ r ε qVec RMat offset uBar' y' t' s' → y ≤ y') := by
    refine forall₄_congr fun uBar' y' t' s' ↦ ?_
    rw [← exists_isBoundedDRCCPSOCPFeasible_zero_iff hN hr U kBar ξ ε qVec RMat offset
      uBar' y' t' s']
    exact ⟨fun h ⟨β', η', hfeas⟩ ↦ h β' η' hfeas, fun h β' η' hfeas ↦ h ⟨β', η', hfeas⟩⟩
  simp_rw [isBoundedDRCCPSOCPOptimal_iff, isUnboundedDRCCPSOCPOptimal_iff]
  rw [← exists_isBoundedDRCCPSOCPFeasible_zero_iff hN hr U kBar ξ ε qVec RMat offset uBar y t s,
    hmin]
  exact ⟨fun ⟨β, η, hfeas, hle⟩ ↦ ⟨⟨β, η, hfeas⟩, hle⟩,
    fun ⟨⟨β, η, hfeas⟩, hle⟩ ↦ ⟨β, η, hfeas, hle⟩⟩

/-- **Non-reduction of the shared-multiplier polyhedral SOCP at `C = 0, d = 0` for `M = 2`**:
for `m = 1, k = 1`, arbitrary row count `q : ℕ`, `N = 1, M = 2, r = 1, ε = 1 / 2`, there exists a
concrete two-constraint instance at which `(kBar, 0, ![0, 2], 0)` satisfies
`Papers.arxiv_2210_01341.IsUnboundedDRCCPSOCPFeasible` (and per-constraint
`Papers.arxiv_2210_01341.IsBoundedDRCCPSOCPFeasible` at `C = 0, d = 0`), while
`Papers.arxiv_2210_01341.IsSharedBoundedDRCCPSOCPFeasible` at `C = 0, d = 0` has no solution
`(β, η)` (and in fact no solution `(uBar, y, t', s', β, η)` over
`U = Papers.arxiv_2210_01341.augmentedInputSet 1`). -/
theorem not_equiv_sharedBoundedDRCCPSOCP_zero_fin_two (q : ℕ) :
    let U : Set (EuclideanSpace ℝ (Fin 2)) := augmentedInputSet 1
    let kBar : EuclideanSpace ℝ (Fin 2) := augmentedControl 0
    let C : Matrix (Fin q) (Fin 1) ℝ := 0
    let d : Fin q → ℝ := 0
    let ξ : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
    let r : ℝ := 1
    let ε : ℝ := 1 / 2
    let qVec : Fin 2 → Fin 2 → ℝ := 0
    let RMat : Fin 2 → Matrix (Fin 2) (Fin 1) ℝ := ![0, Matrix.of ![![(1 : ℝ)], ![0]]]
    let offset : Fin 2 → ℝ := ![0, -2]
    let t : Fin 2 → ℝ := ![0, 2]
    let s : Fin 2 → Fin 1 → ℝ := 0
    IsUnboundedDRCCPSOCPFeasible U kBar ξ r ε qVec RMat offset kBar 0 t s ∧
      (∃ β η, IsBoundedDRCCPSOCPFeasible U kBar C d ξ r ε qVec RMat offset kBar 0 t s β η) ∧
      (¬ ∃ β η,
        IsSharedBoundedDRCCPSOCPFeasible U kBar C d ξ r ε qVec RMat offset kBar 0 t s β η) ∧
      (¬ ∃ uBar y t' s' β η,
        IsSharedBoundedDRCCPSOCPFeasible U kBar C d ξ r ε qVec RMat offset uBar y t' s' β η) := by
  intro U kBar C d ξ r ε qVec RMat offset t s
  have hkBar0 : kBar 0 = 1 := augmentedControl_zero 0
  have hunb : IsUnboundedDRCCPSOCPFeasible U kBar ξ r ε qVec RMat offset kBar 0 t s := by
    rw [isUnboundedDRCCPSOCPFeasible_iff, socObjectiveIneq_iff_generalControlSynthesisObj_le]
    refine ⟨augmentedControl_mem_augmentedInputSet 0, ?_, ?_, by simp⟩
    · rw [Fin.forall_fin_two]
      constructor
      · simp [r, ε, RMat, s, t]
      · have hvec : WithLp.ofLp kBar ᵥ* RMat 1 = ![(1 : ℝ)] := by
          ext j; rw [Subsingleton.elim j 0]
          change (WithLp.ofLp kBar ᵥ* Matrix.of ![![(1 : ℝ)], ![0]]) 0 = 1
          rw [vecMul_firstRow_apply_zero]; change kBar 0 * 1 = 1; linarith [hkBar0]
        have hnorm : ‖WithLp.toLp 2 (WithLp.ofLp kBar ᵥ* RMat 1)‖ = 1 := by
          rw [hvec, PiLp.norm_eq_of_L2, Fin.sum_univ_one]; simp
        rw [hnorm]; norm_num [r, ε, s, t]
    · rw [Fin.forall_fin_two]
      constructor <;> intro i <;> fin_cases i <;>
        simp [affineUncertainConstraint_apply, qVec, RMat, offset, ξ, t, s]
  have hper : ∃ β η,
      IsBoundedDRCCPSOCPFeasible U kBar C d ξ r ε qVec RMat offset kBar 0 t s β η :=
    (exists_isBoundedDRCCPSOCPFeasible_zero_iff Nat.one_pos (by norm_num [r]) U kBar ξ ε
      qVec RMat offset kBar 0 t s).mpr hunb
  have hno_shared_all : ¬ ∃ uBar y t' s' β η,
      IsSharedBoundedDRCCPSOCPFeasible U kBar C d ξ r ε qVec RMat offset uBar y t' s' β η := by
    rintro ⟨uBar, y, t', s', β, η, hsh⟩
    rw [isSharedBoundedDRCCPSOCPFeasible_iff] at hsh
    obtain ⟨hu, _, hbud, hs0, hineq, hnh, _⟩ := hsh
    have hu0 : uBar 0 = 1 := mem_augmentedInputSet_iff.mp hu
    have hnorm1 := (abs_apply_le_norm_toLp_two _ 0).trans (hnh 1 0).1
    have hv1 : (WithLp.ofLp uBar ᵥ* RMat 1 - η 0 ᵥ* C) 0 = 1 := by
      have hC0 : η 0 ᵥ* C = 0 := Matrix.vecMul_zero (η 0)
      rw [hC0, sub_zero]
      change (WithLp.ofLp uBar ᵥ* Matrix.of ![![(1 : ℝ)], ![0]]) 0 = 1
      rw [vecMul_firstRow_apply_zero]; change uBar 0 * 1 = 1; rw [hu0, one_mul]
    rw [hv1] at hnorm1
    have hβ1 : 1 ≤ β := by norm_num at hnorm1; exact hnorm1
    have ht0_le : t' 0 ≤ s' 0 0 := by simpa [qVec, C, d, ξ, offset] using hineq 0 0
    have hbud0 := hbud 0
    simp only [r, ε, mul_one, Nat.cast_one, inv_one, one_mul, Fin.sum_univ_one] at hbud0
    linarith [hs0 0 0]
  exact ⟨hunb, hper, fun ⟨β, η, h⟩ ↦ hno_shared_all ⟨kBar, 0, t, s, β, η, h⟩, hno_shared_all⟩

end ZeroMatrixComparison

end Papers.arxiv_2210_01341
