module

/- Source paper attribution (adapted work):
Manuel Berkemeier, Sebastian Peitz, "Multi-Objective Trust-Region Filter Method for Nonlinear
Constraints using Inexact Gradients", arXiv:2208.12094 (v1, 2022-08-25),
https://arxiv.org/abs/2208.12094. Copyright © 2022 Manuel Berkemeier, Sebastian Peitz.
Licensed under Creative Commons Attribution 4.0 International (CC BY 4.0):
https://creativecommons.org/licenses/by/4.0/ (legalcode:
https://creativecommons.org/licenses/by/4.0/legalcode), without warranties (CC BY 4.0 Section 5).
Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
No endorsement by the authors or licensor is implied. -/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.Seminorm.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Papers.arxiv_2208_12094.FullyLinear
public import Papers.arxiv_2208_12094.Optimality

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.Compact

/-!
# Composite-Step Subproblems, Criticality Norm Equivalence, and Backtracking Sufficient Decrease

Formalization of the composite-step subproblems, criticality norm equivalence and modified
criticality measure, and backtracking sufficient decrease analysis from Manuel Berkemeier and
Sebastian Peitz, *Multi-Objective Trust-Region Filter Method for Nonlinear Constraints using
Inexact Gradients* (`arXiv:2208.12094v1`).

## Main declarations

- **Subproblems and normal-step compatibility**:
  `Papers.arxiv_2208_12094.approxLinearizedFeasibleSet`,
  `convex_approxLinearizedFeasibleSet`, `isClosed_approxLinearizedFeasibleSet`,
  `approxLinearizedFeasibleSet_eq_linearizedFeasibleSet`, `IsNormalStep`, `exists_isNormalStep`,
  `IsCompatibleNormalStep`, `IsCompatibleNormalStep.of_le`, `critRadiusVal`, `critVal`,
  `IsTangentialMinimizer`, `exists_critRadiusVal_minimizer`, `exists_isTangentialMinimizer`,
  `critVal_eq_exactLinSubproblemValue`.
- **Parameterized criticality radius and norm equivalence**:
  `monotoneOn_critRadiusVal`, `antitoneOn_critRadiusVal_div`, `continuousOn_critRadiusVal`,
  `critVal_equiv_normTwo_sharp`, `critVal_equiv_normTwo_sq`, `critical_values_equivalent`.
- **Modified criticality measure**:
  `modCrit`, `tendsto_modCrit_zero_iff`, `modCrit_equiv`, `sufficient_decrease_modCrit`.
- **Backtracking decrease and derivation of sufficient decrease**:
  `backtrackingConst`, `exists_backtracking_index`, `backtracking_decrease_of_minimal`,
  `thm_backtracking`, `exists_initial_stepsize`, `sufficient_decrease_of_backtracking_at`,
  `sufficient_decrease_of_backtracking`.

## Source correspondence

Anchored to `trm_filters.tex` (`arXiv:2208.12094v1`):

- `\label{eqn:orgiastThripses}`: `approxLinearizedFeasibleSet`,
  `convex_approxLinearizedFeasibleSet`, `isClosed_approxLinearizedFeasibleSet`.
- `\label{eqn:itr_normal}`: `IsNormalStep`, `exists_isNormalStep`.
- `\label{def:compatible_normal_step}`, `\label{eqn:compatible_normal_step}`:
  `IsCompatibleNormalStep`, `IsCompatibleNormalStep.of_le`.
- `\label{eqn:itr_tangential}`, `\label{eqn:itr_tangential_theta}`:
  `critRadiusVal`, `critVal`, `IsTangentialMinimizer`, `exists_isTangentialMinimizer`.
- `\label{thm:delouserProthalamion}` (Conn–Gould–Toint parameterized criticality continuity):
  `monotoneOn_critRadiusVal`, `continuousOn_critRadiusVal`, `antitoneOn_critRadiusVal_div`.
- `\label{thm:critical_values_equivalent}`:
  `critVal_equiv_normTwo_sharp`, `critVal_equiv_normTwo_sq`, `critical_values_equivalent`.
- `\label{eqn:ScaryPitchOld}`, `\label{eqn:sufficient_decrease_critMin}`:
  `modCrit`, `tendsto_modCrit_zero_iff`, `modCrit_equiv`, `sufficient_decrease_modCrit`.
- `\label{thm:backtracking}` (backtracking line-search bound):
  `backtrackingConst`, `exists_backtracking_index`, `backtracking_decrease_of_minimal`,
  `thm_backtracking`.
- `\label{eqn:step-size_init}` (initial step-size bound): `exists_initial_stepsize`.
- `\label{ass:sufficient_decrease}`, `\label{eqn:sufficient_decrease}`:
  `sufficient_decrease_of_backtracking_at`, `sufficient_decrease_of_backtracking`.

## Formalization Notes

1. **`\label{def:compatible_normal_step}` vs. Appendix sufficient-decrease derivation**:
   Definition allows `c_Δ ∈ (0, 1]`, whereas the backtracking derivation divides by and multiplies
   by `1 - c_Δ` to obtain `c_sd ∈ (0, 1)`, requiring strict inequality `c_Δ ∈ (0, 1)`. We assume
   `cDelta ∈ Set.Ioo 0 1` in `sufficient_decrease_of_backtracking`.
2. **`\label{thm:critical_values_equivalent}` and `\label{eqn:overclaimedOrchestrate}`**:
   the paper proves equivalence with constant `w = c ^ 2`; direct comparison with `1 / c` and `c`
   yields the sharper constant `c` (`critVal_equiv_normTwo_sharp`), from which `c ^ 2` follows.
   The appendix display also has a stray radius `ϑ_2` on the RHS and repeats `<` for the
   symmetric case.
3. **`\label{ass:sufficient_decrease}`**: the prose describes `ω_2` as using the
   `∞`-norm, whereas the notation and appendix derivation use the Euclidean `2`-norm.
4. **Appendix backtracking derivation**: the third displayed line writes `‖d‖_k / ‖d‖_{tr,k}`
   where the initial step-size lemma supplies `‖d‖_{tr,k} / ‖d‖_{tr,k} = 1 ≥ 1 / c ^ 2`.
-/

@[expose] public section

open Filter Set
open scoped InnerProductSpace Topology

namespace Papers.arxiv_2208_12094

section SubproblemsAndCompatibility

variable {n K M P : ℕ}

/-- The approximate linearized feasible set at `x` defined by surrogate equality constraints `mh`
and surrogate inequality constraints `mg`:
`{y | (∀ i, mh i x + ⟪∇ (mh i) x, y - x⟫ = 0) ∧ (∀ j, mg j x + ⟪∇ (mg j) x, y - x⟫ ≤ 0)}`. -/
def approxLinearizedFeasibleSet (mh : Fin M → EuclideanSpace ℝ (Fin n) → ℝ)
    (mg : Fin P → EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {y | (∀ i, mh i x + ⟪gradient (mh i) x, y - x⟫_ℝ = 0) ∧
    (∀ j, mg j x + ⟪gradient (mg j) x, y - x⟫_ℝ ≤ 0)}

lemma approxLinearizedFeasibleSet_def (mh : Fin M → EuclideanSpace ℝ (Fin n) → ℝ)
    (mg : Fin P → EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    approxLinearizedFeasibleSet mh mg x =
      {y | (∀ i, mh i x + ⟪gradient (mh i) x, y - x⟫_ℝ = 0) ∧
        (∀ j, mg j x + ⟪gradient (mg j) x, y - x⟫_ℝ ≤ 0)} := rfl

@[simp, grind =]
lemma mem_approxLinearizedFeasibleSet_iff (mh : Fin M → EuclideanSpace ℝ (Fin n) → ℝ)
    (mg : Fin P → EuclideanSpace ℝ (Fin n) → ℝ) {x y : EuclideanSpace ℝ (Fin n)} :
    y ∈ approxLinearizedFeasibleSet mh mg x ↔
      (∀ i, mh i x + ⟪gradient (mh i) x, y - x⟫_ℝ = 0) ∧
        (∀ j, mg j x + ⟪gradient (mg j) x, y - x⟫_ℝ ≤ 0) := Iff.rfl

/-- Characterization of shifted membership `x + s ∈ approxLinearizedFeasibleSet mh mg x`. -/
lemma add_mem_approxLinearizedFeasibleSet_iff (mh : Fin M → EuclideanSpace ℝ (Fin n) → ℝ)
    (mg : Fin P → EuclideanSpace ℝ (Fin n) → ℝ) {x s : EuclideanSpace ℝ (Fin n)} :
    x + s ∈ approxLinearizedFeasibleSet mh mg x ↔
      (∀ i, mh i x + ⟪gradient (mh i) x, s⟫_ℝ = 0) ∧
        (∀ j, mg j x + ⟪gradient (mg j) x, s⟫_ℝ ≤ 0) := by
  simp only [mem_approxLinearizedFeasibleSet_iff, add_sub_cancel_left]

/-- For exact constraint functions of a `MultiobjectiveProblem`, `approxLinearizedFeasibleSet`
coincides with `MultiobjectiveProblem.linearizedFeasibleSet`. -/
theorem approxLinearizedFeasibleSet_eq_linearizedFeasibleSet
    (prob : MultiobjectiveProblem n K M P) (x : EuclideanSpace ℝ (Fin n)) :
    approxLinearizedFeasibleSet prob.eqCon prob.ineqCon x = prob.linearizedFeasibleSet x := by
  ext y; rw [mem_approxLinearizedFeasibleSet_iff, prob.mem_linearizedFeasibleSet_iff]

/-- Every approximate linearized feasible set is convex. -/
theorem convex_approxLinearizedFeasibleSet (mh : Fin M → EuclideanSpace ℝ (Fin n) → ℝ)
    (mg : Fin P → EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    Convex ℝ (approxLinearizedFeasibleSet mh mg x) := by
  intro y hy z hz a b ha hb hab
  rw [mem_approxLinearizedFeasibleSet_iff] at hy hz ⊢
  have hcomb : a • y + b • z - x = a • (y - x) + b • (z - x) := by
    calc a • y + b • z - x = a • y + b • z - (a + b) • x := by rw [hab, one_smul]
      _ = a • (y - x) + b • (z - x) := by simp only [add_smul, smul_sub]; abel
  have haff : ∀ (φ : EuclideanSpace ℝ (Fin n) → ℝ),
      φ x + ⟪gradient φ x, a • y + b • z - x⟫_ℝ =
        a * (φ x + ⟪gradient φ x, y - x⟫_ℝ) + b * (φ x + ⟪gradient φ x, z - x⟫_ℝ) := fun φ ↦ by
    rw [hcomb, inner_add_right, inner_smul_right, inner_smul_right]
    conv_lhs => rw [← one_mul (φ x), ← hab]
    ring
  refine ⟨fun i ↦ by rw [haff, hy.1 i, hz.1 i]; ring, fun j ↦ by
    rw [haff]; exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha (hy.2 j))
      (mul_nonpos_of_nonneg_of_nonpos hb (hz.2 j))⟩

/-- Every approximate linearized feasible set is closed in `ℝⁿ`. -/
theorem isClosed_approxLinearizedFeasibleSet (mh : Fin M → EuclideanSpace ℝ (Fin n) → ℝ)
    (mg : Fin P → EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    IsClosed (approxLinearizedFeasibleSet mh mg x) := by
  have heq : approxLinearizedFeasibleSet mh mg x =
      (⋂ i : Fin M, {y | mh i x + ⟪gradient (mh i) x, y - x⟫_ℝ = 0}) ∩
        (⋂ j : Fin P, {y | mg j x + ⟪gradient (mg j) x, y - x⟫_ℝ ≤ 0}) := by
    ext y; simp [mem_approxLinearizedFeasibleSet_iff]
  have hcont : ∀ φ : EuclideanSpace ℝ (Fin n) → ℝ,
      Continuous (fun y ↦ φ x + ⟪gradient φ x, y - x⟫_ℝ) := fun _ ↦
    continuous_const.add (continuous_const.inner (continuous_id.sub continuous_const))
  rw [heq]
  exact (isClosed_iInter fun i ↦ isClosed_eq (hcont _) continuous_const).inter
    (isClosed_iInter fun j ↦ isClosed_le (hcont _) continuous_const)

/-- A vector `nStep` is a normal step at `x` for surrogate constraints `(mh, mg)` if `x + nStep`
lies in the approximate linearized feasible set and minimizes `‖v‖ ^ 2` among all steps `v` with
`x + v ∈ approxLinearizedFeasibleSet mh mg x`. -/
def IsNormalStep (mh : Fin M → EuclideanSpace ℝ (Fin n) → ℝ)
    (mg : Fin P → EuclideanSpace ℝ (Fin n) → ℝ) (x nStep : EuclideanSpace ℝ (Fin n)) : Prop :=
  x + nStep ∈ approxLinearizedFeasibleSet mh mg x ∧
    ∀ v : EuclideanSpace ℝ (Fin n),
      x + v ∈ approxLinearizedFeasibleSet mh mg x → ‖nStep‖ ^ 2 ≤ ‖v‖ ^ 2

lemma isNormalStep_def (mh : Fin M → EuclideanSpace ℝ (Fin n) → ℝ)
    (mg : Fin P → EuclideanSpace ℝ (Fin n) → ℝ) (x nStep : EuclideanSpace ℝ (Fin n)) :
    IsNormalStep mh mg x nStep =
      (x + nStep ∈ approxLinearizedFeasibleSet mh mg x ∧
        ∀ v, x + v ∈ approxLinearizedFeasibleSet mh mg x → ‖nStep‖ ^ 2 ≤ ‖v‖ ^ 2) := rfl

@[simp, grind =]
lemma isNormalStep_iff (mh : Fin M → EuclideanSpace ℝ (Fin n) → ℝ)
    (mg : Fin P → EuclideanSpace ℝ (Fin n) → ℝ) (x nStep : EuclideanSpace ℝ (Fin n)) :
    IsNormalStep mh mg x nStep ↔
      x + nStep ∈ approxLinearizedFeasibleSet mh mg x ∧
        ∀ v, x + v ∈ approxLinearizedFeasibleSet mh mg x → ‖nStep‖ ^ 2 ≤ ‖v‖ ^ 2 := Iff.rfl

namespace IsNormalStep

variable {mh : Fin M → EuclideanSpace ℝ (Fin n) → ℝ}
  {mg : Fin P → EuclideanSpace ℝ (Fin n) → ℝ} {x nStep : EuclideanSpace ℝ (Fin n)}

/-- Feasibility of `x + nStep` in `approxLinearizedFeasibleSet`. -/
lemma mem (h : IsNormalStep mh mg x nStep) : x + nStep ∈ approxLinearizedFeasibleSet mh mg x := h.1

/-- Squared-norm minimality of a normal step. -/
lemma norm_sq_le (h : IsNormalStep mh mg x nStep) {v : EuclideanSpace ℝ (Fin n)}
    (hv : x + v ∈ approxLinearizedFeasibleSet mh mg x) : ‖nStep‖ ^ 2 ≤ ‖v‖ ^ 2 := h.2 v hv

/-- Norm minimality of a normal step. -/
theorem norm_le (h : IsNormalStep mh mg x nStep) {v : EuclideanSpace ℝ (Fin n)}
    (hv : x + v ∈ approxLinearizedFeasibleSet mh mg x) : ‖nStep‖ ≤ ‖v‖ :=
  le_of_sq_le_sq (h.2 v hv) (norm_nonneg v)

end IsNormalStep

/-- Whenever the approximate linearized feasible set is nonempty, a minimum-norm normal step
exists. -/
theorem exists_isNormalStep {mh : Fin M → EuclideanSpace ℝ (Fin n) → ℝ}
    {mg : Fin P → EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hne : (approxLinearizedFeasibleSet mh mg x).Nonempty) :
    ∃ nStep : EuclideanSpace ℝ (Fin n), IsNormalStep mh mg x nStep := by
  obtain ⟨y₀, hy₀⟩ := hne
  let S := {v | x + v ∈ approxLinearizedFeasibleSet mh mg x} ∩ Metric.closedBall 0 ‖y₀ - x‖
  have hS_compact : IsCompact S := (isCompact_closedBall 0 ‖y₀ - x‖).inter_left
    ((isClosed_approxLinearizedFeasibleSet mh mg x).preimage (continuous_const.add continuous_id))
  obtain ⟨nStep, hnS, hmin⟩ := hS_compact.exists_isMinOn
    ⟨y₀ - x, by simpa [S, Metric.mem_closedBall] using hy₀⟩ (continuous_norm.pow 2).continuousOn
  refine ⟨nStep, hnS.1, fun v hv ↦ ?_⟩
  by_cases hle : ‖v‖ ≤ ‖y₀ - x‖
  · exact hmin ⟨hv, by simpa [Metric.mem_closedBall] using hle⟩
  · push Not at hle
    exact sq_le_sq' (by linarith [norm_nonneg nStep, norm_nonneg v])
      ((by simpa [Metric.mem_closedBall] using hnS.2 : ‖nStep‖ ≤ ‖y₀ - x‖).trans hle.le)

/-- Compatibility condition for a normal step `nStep` relative to trust-region seminorm `νTr`,
radius `ΔBar`, and parameters `(cDelta, cMu, μ)`:
`νTr nStep ≤ cDelta * ΔBar * min 1 (cMu * ΔBar ^ μ)`. -/
def IsCompatibleNormalStep (cDelta cMu μ : ℝ) (νTr : Seminorm ℝ (EuclideanSpace ℝ (Fin n)))
    (ΔBar : ℝ) (nStep : EuclideanSpace ℝ (Fin n)) : Prop :=
  νTr nStep ≤ cDelta * ΔBar * min 1 (cMu * ΔBar ^ μ)

lemma isCompatibleNormalStep_def (cDelta cMu μ : ℝ) (νTr : Seminorm ℝ (EuclideanSpace ℝ (Fin n)))
    (ΔBar : ℝ) (nStep : EuclideanSpace ℝ (Fin n)) :
    IsCompatibleNormalStep cDelta cMu μ νTr ΔBar nStep =
      (νTr nStep ≤ cDelta * ΔBar * min 1 (cMu * ΔBar ^ μ)) := rfl

@[simp, grind =]
lemma isCompatibleNormalStep_iff (cDelta cMu μ : ℝ) (νTr : Seminorm ℝ (EuclideanSpace ℝ (Fin n)))
    (ΔBar : ℝ) (nStep : EuclideanSpace ℝ (Fin n)) :
    IsCompatibleNormalStep cDelta cMu μ νTr ΔBar nStep ↔
      νTr nStep ≤ cDelta * ΔBar * min 1 (cMu * ΔBar ^ μ) := Iff.rfl

namespace IsCompatibleNormalStep

variable {cDelta cMu μ ΔBar : ℝ} {νTr : Seminorm ℝ (EuclideanSpace ℝ (Fin n))}
  {nStep : EuclideanSpace ℝ (Fin n)}

/-- A compatible normal step satisfies `νTr nStep ≤ cDelta * ΔBar` when `0 ≤ cDelta, ΔBar`. -/
theorem le_mul (h : IsCompatibleNormalStep cDelta cMu μ νTr ΔBar nStep)
    (hcDelta : 0 ≤ cDelta) (hΔ : 0 ≤ ΔBar) : νTr nStep ≤ cDelta * ΔBar :=
  h.trans ((mul_le_mul_of_nonneg_left (min_le_left 1 _) (mul_nonneg hcDelta hΔ)).trans_eq
    (mul_one _))

/-- A compatible normal step with `0 ≤ cDelta ≤ 1` stays within the trust-region radius `ΔBar`. -/
theorem le_radius (h : IsCompatibleNormalStep cDelta cMu μ νTr ΔBar nStep)
    (hcDelta0 : 0 ≤ cDelta) (hcDelta1 : cDelta ≤ 1) (hΔ : 0 ≤ ΔBar) : νTr nStep ≤ ΔBar :=
  (h.le_mul hcDelta0 hΔ).trans ((mul_le_mul_of_nonneg_right hcDelta1 hΔ).trans_eq (one_mul _))

/-- Compatibility of a normal step is monotone in the trust-region radius: if `nStep` is
compatible for `Δ₁ ≥ 0` and `Δ₁ ≤ Δ₂` (with `0 ≤ cDelta, cMu, μ`), it remains compatible for
`Δ₂`. -/
theorem of_le {Δ₁ Δ₂ : ℝ} (h : IsCompatibleNormalStep cDelta cMu μ νTr Δ₁ nStep)
    (hcDelta : 0 ≤ cDelta) (hcMu : 0 ≤ cMu) (hμ : 0 ≤ μ) (hΔ₁ : 0 ≤ Δ₁) (hle : Δ₁ ≤ Δ₂) :
    IsCompatibleNormalStep cDelta cMu μ νTr Δ₂ nStep := by
  rw [isCompatibleNormalStep_iff] at h ⊢
  exact h.trans (mul_le_mul (mul_le_mul_of_nonneg_left hle hcDelta)
    (min_le_min_left 1 (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hΔ₁ hle hμ) hcMu))
    (le_min zero_le_one (mul_nonneg hcMu (Real.rpow_nonneg hΔ₁ μ)))
    (mul_nonneg hcDelta (hΔ₁.trans hle)))

end IsCompatibleNormalStep

/-- Parameterized tangential criticality value of radius `ϑ`:
`ω(xN; mf, L, ν, ϑ) = - inf { max_l ⟪∇ (mf l) xN, d⟫ | xN + d ∈ L ∧ ν d ≤ ϑ }`. -/
noncomputable def critRadiusVal (mf : Fin K → EuclideanSpace ℝ (Fin n) → ℝ) [NeZero K]
    (xN : EuclideanSpace ℝ (Fin n)) (L : Set (EuclideanSpace ℝ (Fin n)))
    (ν : Seminorm ℝ (EuclideanSpace ℝ (Fin n))) (ϑ : ℝ) : ℝ :=
  - sInf {val : ℝ | ∃ d, xN + d ∈ L ∧ ν d ≤ ϑ ∧
    val = Finset.univ.sup' Finset.univ_nonempty fun l ↦ ⟪gradient (mf l) xN, d⟫_ℝ}

lemma critRadiusVal_def (mf : Fin K → EuclideanSpace ℝ (Fin n) → ℝ) [NeZero K]
    (xN : EuclideanSpace ℝ (Fin n)) (L : Set (EuclideanSpace ℝ (Fin n)))
    (ν : Seminorm ℝ (EuclideanSpace ℝ (Fin n))) (ϑ : ℝ) :
    critRadiusVal mf xN L ν ϑ =
      - sInf {val : ℝ | ∃ d, xN + d ∈ L ∧ ν d ≤ ϑ ∧
        val = Finset.univ.sup' Finset.univ_nonempty fun l ↦ ⟪gradient (mf l) xN, d⟫_ℝ} := rfl

/-- Unit-radius tangential criticality value `ω(xN; mf, L, ν) := critRadiusVal mf xN L ν 1`. -/
noncomputable def critVal (mf : Fin K → EuclideanSpace ℝ (Fin n) → ℝ) [NeZero K]
    (xN : EuclideanSpace ℝ (Fin n)) (L : Set (EuclideanSpace ℝ (Fin n)))
    (ν : Seminorm ℝ (EuclideanSpace ℝ (Fin n))) : ℝ :=
  critRadiusVal mf xN L ν 1

lemma critVal_def (mf : Fin K → EuclideanSpace ℝ (Fin n) → ℝ) [NeZero K]
    (xN : EuclideanSpace ℝ (Fin n)) (L : Set (EuclideanSpace ℝ (Fin n)))
    (ν : Seminorm ℝ (EuclideanSpace ℝ (Fin n))) :
    critVal mf xN L ν = critRadiusVal mf xN L ν 1 := rfl

/-- A direction `d` is a tangential subproblem minimizer at `xN` for `(mf, L, ν)` if `xN + d ∈ L`,
`ν d ≤ 1`, and `-max_l ⟪∇ (mf l) xN, d⟫ = critVal mf xN L ν`. -/
def IsTangentialMinimizer (mf : Fin K → EuclideanSpace ℝ (Fin n) → ℝ) [NeZero K]
    (xN : EuclideanSpace ℝ (Fin n)) (L : Set (EuclideanSpace ℝ (Fin n)))
    (ν : Seminorm ℝ (EuclideanSpace ℝ (Fin n))) (d : EuclideanSpace ℝ (Fin n)) : Prop :=
  xN + d ∈ L ∧ ν d ≤ 1 ∧
    -(Finset.univ.sup' Finset.univ_nonempty fun l ↦ ⟪gradient (mf l) xN, d⟫_ℝ) =
      critVal mf xN L ν

lemma isTangentialMinimizer_def (mf : Fin K → EuclideanSpace ℝ (Fin n) → ℝ) [NeZero K]
    (xN : EuclideanSpace ℝ (Fin n)) (L : Set (EuclideanSpace ℝ (Fin n)))
    (ν : Seminorm ℝ (EuclideanSpace ℝ (Fin n))) (d : EuclideanSpace ℝ (Fin n)) :
    IsTangentialMinimizer mf xN L ν d =
      (xN + d ∈ L ∧ ν d ≤ 1 ∧
        -(Finset.univ.sup' Finset.univ_nonempty fun l ↦ ⟪gradient (mf l) xN, d⟫_ℝ) =
          critVal mf xN L ν) := rfl

@[simp, grind =]
lemma isTangentialMinimizer_iff (mf : Fin K → EuclideanSpace ℝ (Fin n) → ℝ) [NeZero K]
    (xN : EuclideanSpace ℝ (Fin n)) (L : Set (EuclideanSpace ℝ (Fin n)))
    (ν : Seminorm ℝ (EuclideanSpace ℝ (Fin n))) (d : EuclideanSpace ℝ (Fin n)) :
    IsTangentialMinimizer mf xN L ν d ↔
      xN + d ∈ L ∧ ν d ≤ 1 ∧
        -(Finset.univ.sup' Finset.univ_nonempty fun l ↦ ⟪gradient (mf l) xN, d⟫_ℝ) =
          critVal mf xN L ν := Iff.rfl

namespace IsTangentialMinimizer

variable {mf : Fin K → EuclideanSpace ℝ (Fin n) → ℝ} [NeZero K]
  {xN : EuclideanSpace ℝ (Fin n)} {L : Set (EuclideanSpace ℝ (Fin n))}
  {ν : Seminorm ℝ (EuclideanSpace ℝ (Fin n))} {d : EuclideanSpace ℝ (Fin n)}

/-- Feasibility projection `xN + d ∈ L` for a tangential minimizer. -/
lemma mem (h : IsTangentialMinimizer mf xN L ν d) : xN + d ∈ L := h.1

/-- Unit-ball bound `ν d ≤ 1` for a tangential minimizer. -/
lemma seminorm_le (h : IsTangentialMinimizer mf xN L ν d) : ν d ≤ 1 := h.2.1

/-- Optimality equality for a tangential minimizer. -/
lemma neg_max_inner_eq (h : IsTangentialMinimizer mf xN L ν d) :
    -(Finset.univ.sup' Finset.univ_nonempty fun l ↦ ⟪gradient (mf l) xN, d⟫_ℝ) =
      critVal mf xN L ν := h.2.2

end IsTangentialMinimizer

/-- For exact objective functions and exact linearized feasible set of a `MultiobjectiveProblem`,
`critVal` coincides with `MultiobjectiveProblem.exactLinSubproblemValue`. -/
theorem critVal_eq_exactLinSubproblemValue [NeZero K]
    (prob : MultiobjectiveProblem n K M P) (x : EuclideanSpace ℝ (Fin n))
    (ν : Seminorm ℝ (EuclideanSpace ℝ (Fin n))) :
    critVal prob.obj x (prob.linearizedFeasibleSet x) ν =
      prob.exactLinSubproblemValue x ν := by
  rw [critVal_def, critRadiusVal_def, prob.exactLinSubproblemValue_def]
  congr 2; ext val; simp [and_assoc]

section CritRadiusBasic

variable [NeZero K] {mf : Fin K → EuclideanSpace ℝ (Fin n) → ℝ}
  {xN : EuclideanSpace ℝ (Fin n)} {L : Set (EuclideanSpace ℝ (Fin n))}
  {c ϑ : ℝ} {ν : Seminorm ℝ (EuclideanSpace ℝ (Fin n))}

private lemma bddBelow_critRadiusSet (mf : Fin K → EuclideanSpace ℝ (Fin n) → ℝ)
    (xN : EuclideanSpace ℝ (Fin n)) (L : Set (EuclideanSpace ℝ (Fin n)))
    (hν : IsEquivNorm c ν) (ϑ : ℝ) (l : Fin K) :
    -(‖gradient (mf l) xN‖ * (c * max 0 ϑ)) ∈
      lowerBounds {val : ℝ | ∃ d, xN + d ∈ L ∧ ν d ≤ ϑ ∧
        val = Finset.univ.sup' Finset.univ_nonempty fun j ↦ ⟪gradient (mf j) xN, d⟫_ℝ} := by
  rintro _ ⟨d, -, hdν, rfl⟩
  have hd_norm : ‖d‖ ≤ c * max 0 ϑ :=
    (hν.norm_le_mul d).trans (mul_le_mul_of_nonneg_left (hdν.trans (le_max_right 0 ϑ)) hν.pos.le)
  have hlow : -(‖gradient (mf l) xN‖ * (c * max 0 ϑ)) ≤ ⟪gradient (mf l) xN, d⟫_ℝ := by
    linarith [neg_abs_le ⟪gradient (mf l) xN, d⟫_ℝ, abs_real_inner_le_norm (gradient (mf l) xN) d,
      mul_le_mul_of_nonneg_left hd_norm (norm_nonneg (gradient (mf l) xN))]
  exact hlow.trans (Finset.le_sup' (fun j ↦ ⟪gradient (mf j) xN, d⟫_ℝ) (Finset.mem_univ l))

private lemma continuous_maxInner (g : Fin K → EuclideanSpace ℝ (Fin n)) :
    Continuous (fun d : EuclideanSpace ℝ (Fin n) ↦
      Finset.univ.sup' Finset.univ_nonempty fun l ↦ ⟪g l, d⟫_ℝ) := by
  classical
  have hgen : ∀ (s : Finset (Fin K)) (hs : s.Nonempty),
      Continuous (fun d : EuclideanSpace ℝ (Fin n) ↦ s.sup' hs fun l ↦ ⟪g l, d⟫_ℝ) := fun s hs ↦ by
    refine Finset.Nonempty.cons_induction (fun a ↦ ?_) (fun a t ha ht ih ↦ ?_) hs
    · rw [show (fun d : EuclideanSpace ℝ (Fin n) ↦
          ({a} : Finset (Fin K)).sup' (Finset.singleton_nonempty a) fun l ↦ ⟪g l, d⟫_ℝ) =
          fun d ↦ ⟪g a, d⟫_ℝ by ext d; simp]
      exact continuous_const.inner continuous_id
    · rw [show (fun d : EuclideanSpace ℝ (Fin n) ↦
          (t.cons a ha).sup' (Finset.cons_nonempty ha) fun l ↦ ⟪g l, d⟫_ℝ) =
          fun d ↦ max ⟪g a, d⟫_ℝ (t.sup' ht fun l ↦ ⟪g l, d⟫_ℝ) by
        ext d; exact Finset.sup'_cons ht (fun l ↦ ⟪g l, d⟫_ℝ)]
      exact (continuous_const.inner continuous_id).max ih
  exact hgen Finset.univ Finset.univ_nonempty

private lemma maxInner_smul_of_nonneg (g : Fin K → EuclideanSpace ℝ (Fin n))
    {t : ℝ} (ht : 0 ≤ t) (d : EuclideanSpace ℝ (Fin n)) :
    (Finset.univ.sup' Finset.univ_nonempty fun l ↦ ⟪g l, t • d⟫_ℝ) =
      t * Finset.univ.sup' Finset.univ_nonempty fun l ↦ ⟪g l, d⟫_ℝ := by
  refine le_antisymm ?_ ?_
  · rw [Finset.sup'_le_iff]; intro l _; rw [inner_smul_right]
    exact mul_le_mul_of_nonneg_left
      (Finset.le_sup' (fun j ↦ ⟪g j, d⟫_ℝ) (Finset.mem_univ l)) ht
  · obtain ⟨l, -, hl⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun j ↦ ⟪g j, d⟫_ℝ)
    rw [hl, ← inner_smul_right]; exact Finset.le_sup' (fun j ↦ ⟪g j, t • d⟫_ℝ) (Finset.mem_univ l)

/-- Whenever `xN ∈ L` and `0 ≤ ϑ`, the parameterized criticality value is nonnegative. -/
theorem critRadiusVal_nonneg (hxN : xN ∈ L) (ν : Seminorm ℝ (EuclideanSpace ℝ (Fin n)))
    (hϑ : 0 ≤ ϑ) : 0 ≤ critRadiusVal mf xN L ν ϑ := by
  let S : Set ℝ := {val : ℝ | ∃ d, xN + d ∈ L ∧ ν d ≤ ϑ ∧
    val = Finset.univ.sup' Finset.univ_nonempty fun l ↦ ⟪gradient (mf l) xN, d⟫_ℝ}
  rw [critRadiusVal_def]
  by_cases hbdd : BddBelow S
  · exact neg_nonneg.mpr (csInf_le hbdd ⟨0, by simpa using hxN, by simpa using hϑ, by simp⟩)
  · rw [Real.sInf_of_not_bddBelow hbdd, neg_zero]

/-- Whenever `xN ∈ L`, the unit-radius criticality value `critVal mf xN L ν` is nonnegative. -/
theorem critVal_nonneg (hxN : xN ∈ L) (ν : Seminorm ℝ (EuclideanSpace ℝ (Fin n))) :
    0 ≤ critVal mf xN L ν := critRadiusVal_nonneg hxN ν zero_le_one

/-- For any `c`-equivalent seminorm `ν`, every feasible direction `d` gives a lower bound
`-max_l ⟪∇ (mf l) xN, d⟫ ≤ critRadiusVal mf xN L ν ϑ`. -/
theorem neg_max_inner_le_critRadiusVal {d : EuclideanSpace ℝ (Fin n)} (hν : IsEquivNorm c ν)
    (hdL : xN + d ∈ L) (hdν : ν d ≤ ϑ) :
    -(Finset.univ.sup' Finset.univ_nonempty fun l ↦ ⟪gradient (mf l) xN, d⟫_ℝ) ≤
      critRadiusVal mf xN L ν ϑ := by
  rw [critRadiusVal_def]
  exact neg_le_neg (csInf_le ⟨_, bddBelow_critRadiusSet mf xN L hν ϑ 0⟩ ⟨d, hdL, hdν, rfl⟩)

/-- Upper bound `critRadiusVal mf xN L ν ϑ ≤ ‖∇ (mf l) xN‖ * c * ϑ` for any objective index `l`
when `xN ∈ L`, `0 ≤ ϑ`, and `ν` is `c`-equivalent to the Euclidean norm. -/
theorem critRadiusVal_le_norm_gradient_mul (hxN : xN ∈ L) (hν : IsEquivNorm c ν)
    (hϑ : 0 ≤ ϑ) (l : Fin K) : critRadiusVal mf xN L ν ϑ ≤ ‖gradient (mf l) xN‖ * c * ϑ := by
  let S : Set ℝ := {val : ℝ | ∃ d, xN + d ∈ L ∧ ν d ≤ ϑ ∧
    val = Finset.univ.sup' Finset.univ_nonempty fun j ↦ ⟪gradient (mf j) xN, d⟫_ℝ}
  have hlow := bddBelow_critRadiusSet mf xN L hν ϑ l; rw [max_eq_right hϑ] at hlow
  have hsInf := le_csInf (⟨0, 0, by simpa using hxN, by simpa using hϑ, by simp⟩ : S.Nonempty) hlow
  rw [critRadiusVal_def]; linarith

/-- At radius `ϑ = 0`, the parameterized criticality value vanishes when `xN ∈ L` and `ν` is
equivalent to the Euclidean norm. -/
theorem critRadiusVal_zero (hxN : xN ∈ L) (hν : IsEquivNorm c ν) :
    critRadiusVal mf xN L ν 0 = 0 := by
  linarith [critRadiusVal_le_norm_gradient_mul (mf := mf) hxN hν le_rfl (0 : Fin K),
    critRadiusVal_nonneg (mf := mf) hxN ν le_rfl]

/-- Existence of a minimizer achieving `critRadiusVal mf xN L ν ϑ` when `xN ∈ L`, `L` is closed,
`ν` is `c`-equivalent to the Euclidean norm, and `0 ≤ ϑ`. -/
theorem exists_critRadiusVal_minimizer (hxN : xN ∈ L) (hL : IsClosed L) (hν : IsEquivNorm c ν)
    (hϑ : 0 ≤ ϑ) :
    ∃ d : EuclideanSpace ℝ (Fin n), xN + d ∈ L ∧ ν d ≤ ϑ ∧
      -(Finset.univ.sup' Finset.univ_nonempty fun l ↦ ⟪gradient (mf l) xN, d⟫_ℝ) =
        critRadiusVal mf xN L ν ϑ := by
  let D := {d : EuclideanSpace ℝ (Fin n) | xN + d ∈ L} ∩ trustRegionBall ν 0 ϑ
  have hD_compact : IsCompact D :=
    (hν.isCompact_trustRegionBall 0 ϑ).inter_left (hL.preimage (continuous_const.add continuous_id))
  let φ : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun d ↦ Finset.univ.sup' Finset.univ_nonempty fun l ↦ ⟪gradient (mf l) xN, d⟫_ℝ
  obtain ⟨d₀, hd₀, hmin⟩ := hD_compact.exists_isMinOn ⟨0, by simpa [D] using ⟨hxN, hϑ⟩⟩
    (continuous_maxInner fun l ↦ gradient (mf l) xN).continuousOn
  have hd₀_ν : ν d₀ ≤ ϑ := by simpa [D] using hd₀.2
  have hlow : ∀ val ∈ {val : ℝ | ∃ d, xN + d ∈ L ∧ ν d ≤ ϑ ∧ val = φ d}, φ d₀ ≤ val := by
    rintro _ ⟨d, hdL, hdν, rfl⟩; exact hmin ⟨hdL, by simpa [trustRegionBall_def] using hdν⟩
  have hsInf : sInf {val : ℝ | ∃ d, xN + d ∈ L ∧ ν d ≤ ϑ ∧ val = φ d} = φ d₀ :=
    le_antisymm (csInf_le ⟨φ d₀, hlow⟩ ⟨d₀, hd₀.1, hd₀_ν, rfl⟩)
      (le_csInf ⟨φ d₀, d₀, hd₀.1, hd₀_ν, rfl⟩ hlow)
  exact ⟨d₀, hd₀.1, hd₀_ν, by rw [critRadiusVal_def]; exact congrArg Neg.neg hsInf.symm⟩

/-- Existence of a tangential subproblem minimizer when `xN ∈ L`, `L` is closed, and `ν` is
`c`-equivalent to the Euclidean norm. -/
theorem exists_isTangentialMinimizer (hxN : xN ∈ L) (hL : IsClosed L) (hν : IsEquivNorm c ν) :
    ∃ d : EuclideanSpace ℝ (Fin n), IsTangentialMinimizer mf xN L ν d :=
  exists_critRadiusVal_minimizer hxN hL hν zero_le_one

end CritRadiusBasic

end SubproblemsAndCompatibility

section CriticalityRadiusAndNormEquivalence

variable {n K : ℕ} [NeZero K] {mf : Fin K → EuclideanSpace ℝ (Fin n) → ℝ}
  {xN : EuclideanSpace ℝ (Fin n)} {L : Set (EuclideanSpace ℝ (Fin n))}
  {c : ℝ} {ν : Seminorm ℝ (EuclideanSpace ℝ (Fin n))}

private lemma critRadiusVal_le_of_ball_subset {c₂ ϑ₁ ϑ₂ : ℝ}
    {ν₁ ν₂ : Seminorm ℝ (EuclideanSpace ℝ (Fin n))} (hxN : xN ∈ L) (hν₂ : IsEquivNorm c₂ ν₂)
    (hϑ₁ : 0 ≤ ϑ₁) (hsub : ∀ d, ν₁ d ≤ ϑ₁ → ν₂ d ≤ ϑ₂) :
    critRadiusVal mf xN L ν₁ ϑ₁ ≤ critRadiusVal mf xN L ν₂ ϑ₂ := by
  rw [critRadiusVal_def, critRadiusVal_def]
  exact neg_le_neg (csInf_le_csInf ⟨_, bddBelow_critRadiusSet mf xN L hν₂ ϑ₂ 0⟩
    ⟨0, 0, by simpa using hxN, by simpa using hϑ₁, by simp⟩
    fun _ ⟨d, hdL, hd₁, hval⟩ ↦ ⟨d, hdL, hsub d hd₁, hval⟩)

/-- The parameterized criticality value `ϑ ↦ critRadiusVal mf xN L ν ϑ` is monotone nondecreasing
on `[0, ∞)` whenever `xN ∈ L` and `ν` is equivalent to the Euclidean norm. -/
theorem monotoneOn_critRadiusVal (hxN : xN ∈ L) (hν : IsEquivNorm c ν) :
    MonotoneOn (critRadiusVal mf xN L ν) (Set.Ici 0) :=
  fun _ hϑ₁ _ _ hle ↦ critRadiusVal_le_of_ball_subset hxN hν hϑ₁ fun _ hd ↦ hd.trans hle

/-- The scaled criticality ratio `ϑ ↦ critRadiusVal mf xN L ν ϑ / ϑ` is antitone (non-increasing)
on `(0, ∞)` whenever `xN ∈ L`, `L` is convex, and `ν` is equivalent to the Euclidean norm. -/
theorem antitoneOn_critRadiusVal_div (hxN : xN ∈ L) (hL : Convex ℝ L) (hν : IsEquivNorm c ν) :
    AntitoneOn (fun ϑ ↦ critRadiusVal mf xN L ν ϑ / ϑ) (Set.Ioi 0) := by
  intro ϑ₁ hϑ₁ ϑ₂ hϑ₂ hle
  let S₁ : Set ℝ := {val : ℝ | ∃ d, xN + d ∈ L ∧ ν d ≤ ϑ₁ ∧
    val = Finset.univ.sup' Finset.univ_nonempty fun l ↦ ⟪gradient (mf l) xN, d⟫_ℝ}
  let S₂ : Set ℝ := {val : ℝ | ∃ d, xN + d ∈ L ∧ ν d ≤ ϑ₂ ∧
    val = Finset.univ.sup' Finset.univ_nonempty fun l ↦ ⟪gradient (mf l) xN, d⟫_ℝ}
  let t : ℝ := ϑ₁ / ϑ₂
  have ht_pos : 0 < t := div_pos hϑ₁ hϑ₂
  have hlow : ∀ val ∈ S₂, (ϑ₂ / ϑ₁) * sInf S₁ ≤ val := by
    rintro _ ⟨d₂, hd₂L, hd₂ν, rfl⟩
    have htd_L : xN + t • d₂ ∈ L := by
      rw [show xN + t • d₂ = (1 - t) • xN + t • (xN + d₂) by
        simp only [sub_smul, one_smul, smul_add]; abel]
      exact hL hxN hd₂L (sub_nonneg.mpr ((div_le_one hϑ₂).mpr hle)) ht_pos.le (by ring)
    have htd_ν : ν (t • d₂) ≤ ϑ₁ := by
      rw [map_smul_eq_mul, Real.norm_of_nonneg ht_pos.le]
      exact (mul_le_mul_of_nonneg_left hd₂ν ht_pos.le).trans_eq (div_mul_cancel₀ ϑ₁ hϑ₂.ne')
    have hle_sInf : sInf S₁ ≤ t * Finset.univ.sup' Finset.univ_nonempty fun l ↦
        ⟪gradient (mf l) xN, d₂⟫_ℝ :=
      csInf_le ⟨_, bddBelow_critRadiusSet mf xN L hν ϑ₁ 0⟩ ⟨t • d₂, htd_L, htd_ν,
        (maxInner_smul_of_nonneg (fun l ↦ gradient (mf l) xN) ht_pos.le d₂).symm⟩
    have hmul := mul_le_mul_of_nonneg_left hle_sInf (div_pos hϑ₂ hϑ₁).le
    have hcancel : (ϑ₂ / ϑ₁) * t = 1 := by dsimp only [t]; field_simp [hϑ₁.ne', hϑ₂.ne']
    rwa [← mul_assoc, hcancel, one_mul] at hmul
  have hsInf_le : (ϑ₂ / ϑ₁) * sInf S₁ ≤ sInf S₂ :=
    le_csInf ⟨0, 0, by simpa using hxN, by simpa using hϑ₂.le, by simp⟩ hlow
  have hdiv_le : sInf S₁ / ϑ₁ ≤ sInf S₂ / ϑ₂ := by
    have h1 := mul_le_mul_of_nonneg_right hsInf_le (inv_pos.mpr hϑ₂).le
    have hlhs : (ϑ₂ / ϑ₁) * sInf S₁ * ϑ₂⁻¹ = sInf S₁ / ϑ₁ := by field_simp [hϑ₁.ne', hϑ₂.ne']
    rwa [hlhs, ← div_eq_mul_inv] at h1
  change critRadiusVal mf xN L ν ϑ₂ / ϑ₂ ≤ critRadiusVal mf xN L ν ϑ₁ / ϑ₁
  rw [critRadiusVal_def, critRadiusVal_def, neg_div, neg_div]
  exact neg_le_neg hdiv_le

/-- The parameterized criticality value `ϑ ↦ critRadiusVal mf xN L ν ϑ` is continuous on `[0, ∞)`
whenever `xN ∈ L`, `L` is convex, and `ν` is equivalent to the Euclidean norm. -/
theorem continuousOn_critRadiusVal (hxN : xN ∈ L) (hL : Convex ℝ L) (hν : IsEquivNorm c ν) :
    ContinuousOn (critRadiusVal mf xN L ν) (Set.Ici 0) := by
  set ω : ℝ → ℝ := critRadiusVal mf xN L ν
  have hmono := monotoneOn_critRadiusVal (mf := mf) hxN hν
  have hanti := antitoneOn_critRadiusVal_div (mf := mf) hxN hL hν
  have hω0 : ω 0 = 0 := critRadiusVal_zero hxN hν
  intro ϑ₀ hϑ₀; rw [Metric.continuousWithinAt_iff]; intro ε hε
  rcases eq_or_lt_of_le (show 0 ≤ ϑ₀ from hϑ₀) with rfl | hϑ₀_pos
  · let M : ℝ := ‖gradient (mf 0) xN‖ * c
    have hM_nn : 0 ≤ M := mul_nonneg (norm_nonneg _) hν.pos.le
    refine ⟨ε / (M + 1), div_pos hε (by linarith), fun ϑ hϑ hdist ↦ ?_⟩
    have hϑ_nn : 0 ≤ ϑ := hϑ
    have hϑ_lt : ϑ < ε / (M + 1) := by rwa [Real.dist_eq, sub_zero, abs_of_nonneg hϑ_nn] at hdist
    rw [Real.dist_eq, hω0, sub_zero, abs_of_nonneg (critRadiusVal_nonneg hxN ν hϑ_nn)]
    calc ω ϑ ≤ M * ϑ := critRadiusVal_le_norm_gradient_mul hxN hν hϑ_nn 0
      _ ≤ (M + 1) * ϑ := by nlinarith
      _ < (M + 1) * (ε / (M + 1)) := mul_lt_mul_of_pos_left hϑ_lt (by linarith)
      _ = ε := mul_div_cancel₀ ε (by linarith)
  · let Kslope : ℝ := ω ϑ₀ / ϑ₀
    have hK_nn : 0 ≤ Kslope := div_nonneg (critRadiusVal_nonneg hxN ν hϑ₀_pos.le) hϑ₀_pos.le
    refine ⟨ε / (Kslope + 1), div_pos hε (by linarith), fun ϑ hϑ hdist ↦ ?_⟩
    have hϑ_nn : 0 ≤ ϑ := hϑ
    have hlip : |ω ϑ - ω ϑ₀| ≤ Kslope * |ϑ - ϑ₀| := by
      rcases eq_or_lt_of_le hϑ_nn with rfl | hϑ_pos
      · rw [hω0, zero_sub, abs_neg, abs_of_nonneg (critRadiusVal_nonneg hxN ν hϑ₀_pos.le),
          zero_sub, abs_neg, abs_of_nonneg hϑ₀_pos.le]
        dsimp only [Kslope]; rw [div_mul_cancel₀ _ hϑ₀_pos.ne']
      · rcases le_total ϑ ϑ₀ with hle | hle
        · have h2 := mul_le_mul_of_nonneg_left (hanti hϑ_pos hϑ₀_pos hle) hϑ_pos.le
          rw [mul_div_cancel₀ _ hϑ_pos.ne', mul_div_assoc', mul_div_right_comm] at h2
          rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hmono hϑ_nn hϑ₀_pos.le hle)),
            abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
          have heq : Kslope * (ϑ₀ - ϑ) = ω ϑ₀ - (ϑ / ϑ₀) * ω ϑ₀ := by
            dsimp only [Kslope]; field_simp [hϑ₀_pos.ne']
          linarith
        · have h2 := mul_le_mul_of_nonneg_left (hanti hϑ₀_pos hϑ_pos hle) hϑ_pos.le
          rw [mul_div_cancel₀ _ hϑ_pos.ne', mul_div_assoc', mul_div_right_comm] at h2
          rw [abs_of_nonneg (sub_nonneg.mpr (hmono hϑ₀_pos.le hϑ_nn hle)),
            abs_of_nonneg (sub_nonneg.mpr hle)]
          have heq : Kslope * (ϑ - ϑ₀) = (ϑ / ϑ₀) * ω ϑ₀ - ω ϑ₀ := by
            dsimp only [Kslope]; field_simp [hϑ₀_pos.ne']
          linarith
    rw [Real.dist_eq] at hdist ⊢
    calc |ω ϑ - ω ϑ₀| ≤ (Kslope + 1) * |ϑ - ϑ₀| :=
          hlip.trans (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _))
      _ < (Kslope + 1) * (ε / (Kslope + 1)) := mul_lt_mul_of_pos_left hdist (by linarith)
      _ = ε := mul_div_cancel₀ ε (by linarith)

/-- Sharp equivalence of tangential criticality values between a `c`-equivalent seminorm `ν` and
the Euclidean norm: `(1 / c) * ω_ν ≤ ω₂ ≤ c * ω_ν`. -/
theorem critVal_equiv_normTwo_sharp (hxN : xN ∈ L) (hL : Convex ℝ L) (hν : IsEquivNorm c ν) :
    (1 / c) * critVal mf xN L ν ≤ critVal mf xN L (normTwoSeminorm n) ∧
      critVal mf xN L (normTwoSeminorm n) ≤ c * critVal mf xN L ν := by
  have hc1 := hν.one_le; have hc_pos := hν.pos
  have hnorm2 := isEquivNorm_normTwoSeminorm n
  have hanti := antitoneOn_critRadiusVal_div (mf := mf) hxN hL hnorm2
  have h_upper : critVal mf xN L ν ≤ critRadiusVal mf xN L (normTwoSeminorm n) c := by
    rw [critVal_def]; refine critRadiusVal_le_of_ball_subset hxN hnorm2 zero_le_one fun d hd ↦ ?_
    rw [normTwoSeminorm_apply]; exact (hν.norm_le_mul d).trans (by nlinarith)
  have h_lower : critRadiusVal mf xN L (normTwoSeminorm n) (1 / c) ≤ critVal mf xN L ν := by
    rw [critVal_def]
    refine critRadiusVal_le_of_ball_subset hxN hν (div_nonneg zero_le_one hc_pos.le) fun d hd ↦ ?_
    rw [normTwoSeminorm_apply] at hd
    exact (hν.le_mul_norm d).trans ((mul_le_mul_of_nonneg_left hd hc_pos.le).trans_eq
      (mul_one_div_cancel hc_pos.ne'))
  refine ⟨?_, ?_⟩
  · have hscale : critRadiusVal mf xN L (normTwoSeminorm n) c / c ≤
        critRadiusVal mf xN L (normTwoSeminorm n) 1 / 1 := hanti zero_lt_one hc_pos hc1
    rw [div_one, ← critVal_def] at hscale
    exact ((mul_le_mul_of_nonneg_left h_upper (div_nonneg zero_le_one hc_pos.le)).trans_eq
      (by ring)).trans hscale
  · have hscale : critRadiusVal mf xN L (normTwoSeminorm n) 1 / 1 ≤
        critRadiusVal mf xN L (normTwoSeminorm n) (1 / c) / (1 / c) :=
      hanti (div_pos zero_lt_one hc_pos) zero_lt_one ((div_le_one hc_pos).mpr hc1)
    have hdiv : critRadiusVal mf xN L (normTwoSeminorm n) (1 / c) / (1 / c) =
        c * critRadiusVal mf xN L (normTwoSeminorm n) (1 / c) := by field_simp [hc_pos.ne']
    rw [div_one, ← critVal_def, hdiv] at hscale
    exact hscale.trans (mul_le_mul_of_nonneg_left h_lower hc_pos.le)

/-- Equivalence of tangential criticality values with constant `c ^ 2`:
`(1 / c ^ 2) * ω_ν ≤ ω₂ ≤ c ^ 2 * ω_ν`. -/
theorem critVal_equiv_normTwo_sq (hxN : xN ∈ L) (hL : Convex ℝ L) (hν : IsEquivNorm c ν) :
    (1 / c ^ 2) * critVal mf xN L ν ≤ critVal mf xN L (normTwoSeminorm n) ∧
      critVal mf xN L (normTwoSeminorm n) ≤ c ^ 2 * critVal mf xN L ν := by
  obtain ⟨h1, h2⟩ := critVal_equiv_normTwo_sharp (mf := mf) hxN hL hν
  have hc_le_sq : c ≤ c ^ 2 := by nlinarith [hν.one_le]
  have hω_nn : 0 ≤ critVal mf xN L ν := critVal_nonneg hxN ν
  refine ⟨?_, h2.trans (mul_le_mul_of_nonneg_right hc_le_sq hω_nn)⟩
  calc (1 / c ^ 2) * critVal mf xN L ν
      ≤ (1 / c) * critVal mf xN L ν :=
        mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le hν.pos hc_le_sq) hω_nn
    _ ≤ critVal mf xN L (normTwoSeminorm n) := h1

/-- Uniform equivalence of criticality values across a uniformly `c`-equivalent family of problem
norms: there exists `w ≥ 1` such that `(1 / w) * ω_{νProb k} ≤ ω₂ ≤ w * ω_{νProb k}` for every
iteration `k`, objective model family `mf`, convex set `L`, and base point `xN ∈ L`. -/
theorem critical_values_equivalent
    {νTr νProb : ℕ → Seminorm ℝ (EuclideanSpace ℝ (Fin n))}
    (hnorms : IsUniformlyEquivNorms c νTr νProb) :
    ∃ w : ℝ, 1 ≤ w ∧
      ∀ (k : ℕ) (mf : Fin K → EuclideanSpace ℝ (Fin n) → ℝ)
        (xN : EuclideanSpace ℝ (Fin n)) (L : Set (EuclideanSpace ℝ (Fin n))),
        xN ∈ L → Convex ℝ L →
          (1 / w) * critVal mf xN L (νProb k) ≤ critVal mf xN L (normTwoSeminorm n) ∧
            critVal mf xN L (normTwoSeminorm n) ≤ w * critVal mf xN L (νProb k) :=
  ⟨c, hnorms.one_le, fun k _ _ _ hxN hL ↦ critVal_equiv_normTwo_sharp hxN hL (hnorms.prob k)⟩

end CriticalityRadiusAndNormEquivalence

section ModifiedCriticality

/-- The modified criticality measure `modCrit ω := min 1 ω`. -/
def modCrit (ω : ℝ) : ℝ := min 1 ω

lemma modCrit_def (ω : ℝ) : modCrit ω = min 1 ω := rfl

@[simp, grind =] lemma modCrit_apply (ω : ℝ) : modCrit ω = min 1 ω := rfl

/-- `modCrit ω` is bounded above by `1`. -/
lemma modCrit_le_one (ω : ℝ) : modCrit ω ≤ 1 := min_le_left 1 ω
/-- `modCrit ω` is bounded above by `ω`. -/
lemma modCrit_le_self (ω : ℝ) : modCrit ω ≤ ω := min_le_right 1 ω
/-- `modCrit ω` is nonnegative whenever `ω ≥ 0`. -/
lemma modCrit_nonneg {ω : ℝ} (hω : 0 ≤ ω) : 0 ≤ modCrit ω := le_min zero_le_one hω
/-- `modCrit` is monotone. -/
theorem monotone_modCrit : Monotone modCrit := fun _ _ h ↦ min_le_min_left 1 h

/-- A real sequence converges to `0` if and only if its modified criticality sequence
`k ↦ modCrit (ω k)` converges to `0`. -/
theorem tendsto_modCrit_zero_iff (ω : ℕ → ℝ) :
    Tendsto ω atTop (𝓝 0) ↔ Tendsto (fun k ↦ modCrit (ω k)) atTop (𝓝 0) := by
  constructor
  · intro h
    simpa [Function.comp_def, show modCrit 0 = 0 by simp] using
      ((continuous_const.min continuous_id : Continuous modCrit).tendsto 0).comp h
  · intro h
    refine h.congr'
      ((h.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).mono fun k hk ↦ ?_)
    rw [modCrit_apply] at hk ⊢
    exact min_eq_right (le_of_lt (by
      by_contra hge; push Not at hge; rw [min_eq_left hge] at hk; linarith))

/-- Equivalence of criticality measures with constant `w ≥ 1` transfers directly to `modCrit`. -/
theorem modCrit_equiv {w ω ω₂ : ℝ} (hw : 1 ≤ w) (h1 : (1 / w) * ω ≤ ω₂) (h2 : ω₂ ≤ w * ω) :
    (1 / w) * modCrit ω ≤ modCrit ω₂ ∧ modCrit ω₂ ≤ w * modCrit ω := by
  have hw_pos : 0 < w := by linarith
  refine ⟨?_, ?_⟩
  · rw [modCrit_apply, modCrit_apply, mul_min_of_nonneg _ _ (div_nonneg zero_le_one hw_pos.le),
      mul_one]; exact min_le_min ((div_le_one hw_pos).mpr hw) h1
  · rw [modCrit_apply, modCrit_apply, mul_min_of_nonneg _ _ hw_pos.le, mul_one]
    exact min_le_min hw h2

/-- Sufficient decrease bound in terms of the modified criticality measure `modCrit ω₂`:
when `1 ≤ W`, `0 ≤ cSd`, `0 ≤ ω₂`, `0 ≤ Δ`, a lower bound
`cSd * ω₂ * min (ω₂ / W) (min Δ 1) ≤ lhs` implies
`cSd * modCrit ω₂ * min (modCrit ω₂ / W) Δ ≤ lhs`. -/
theorem sufficient_decrease_modCrit {W cSd ω₂ Δ lhs : ℝ} (hW : 1 ≤ W) (hcSd : 0 ≤ cSd)
    (hω : 0 ≤ ω₂) (hΔ : 0 ≤ Δ) (hdec : cSd * ω₂ * min (ω₂ / W) (min Δ 1) ≤ lhs) :
    cSd * modCrit ω₂ * min (modCrit ω₂ / W) Δ ≤ lhs := by
  have hW_pos : 0 < W := by linarith
  have hmin_le : min (modCrit ω₂ / W) Δ ≤ min (ω₂ / W) (min Δ 1) :=
    le_min (min_le_of_left_le (div_le_div_of_nonneg_right (modCrit_le_self ω₂) hW_pos.le))
      (le_min (min_le_right _ _)
        (min_le_of_left_le ((div_le_one hW_pos).mpr ((modCrit_le_one ω₂).trans hW))))
  have hprod := mul_le_mul (modCrit_le_self ω₂) hmin_le
    (le_min (div_nonneg (modCrit_nonneg hω) hW_pos.le) hΔ) hω
  exact (show cSd * modCrit ω₂ * min (modCrit ω₂ / W) Δ ≤ cSd * ω₂ * min (ω₂ / W) (min Δ 1) by
    linarith [mul_le_mul_of_nonneg_left hprod hcSd]).trans hdec

end ModifiedCriticality

section BacktrackingAndSufficientDecrease

variable {n K : ℕ}

/-- Explicit backtracking sufficient-decrease constant `min a (2 * a * b * (1 - a))` for Armijo
parameter `a` and backtracking factor `b`. -/
def backtrackingConst (a b : ℝ) : ℝ := min a (2 * a * b * (1 - a))

lemma backtrackingConst_def (a b : ℝ) : backtrackingConst a b = min a (2 * a * b * (1 - a)) := rfl

@[simp, grind =] lemma backtrackingConst_apply (a b : ℝ) :
    backtrackingConst a b = min a (2 * a * b * (1 - a)) := rfl

/-- For Armijo parameter `a ∈ (0, 1)` and backtracking factor `b ∈ (0, 1)`, the backtracking
constant lies in `(0, 1)`. -/
theorem backtrackingConst_mem_Ioo {a b : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) 1)
    (hb : b ∈ Set.Ioo (0 : ℝ) 1) : backtrackingConst a b ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [backtrackingConst_apply]
  exact ⟨lt_min ha.1 (mul_pos (mul_pos (mul_pos zero_lt_two ha.1) hb.1) (sub_pos.mpr ha.2)),
    (min_le_left _ _).trans_lt ha.2⟩

private lemma mem_inter_trustRegionBall_of_step
    {L : Set (EuclideanSpace ℝ (Fin n))} (hL : Convex ℝ L)
    {ν : Seminorm ℝ (EuclideanSpace ℝ (Fin n))} {x d : EuclideanSpace ℝ (Fin n)} {σ t : ℝ}
    (hx : x ∈ L) (hd : 0 < ν d) (hxσ : x + (σ / ν d) • d ∈ L)
    (ht0 : 0 ≤ t) (htσ : t ≤ σ / ν d) : x + t • d ∈ L ∩ trustRegionBall ν x σ := by
  have hσ : 0 ≤ σ := by
    have := mul_nonneg (ht0.trans htσ) hd.le; rwa [div_mul_cancel₀ _ hd.ne'] at this
  refine ⟨?_, ?_⟩
  · rcases eq_or_lt_of_le hσ with rfl | hσ_pos
    · simpa [le_antisymm (by simpa using htσ) ht0] using hx
    · let lam : ℝ := t * ν d / σ
      have hlam_mul : lam * (σ / ν d) = t := by dsimp only [lam]; field_simp [hd.ne', hσ_pos.ne']
      rw [show x + t • d = (1 - lam) • x + lam • (x + (σ / ν d) • d) by
        rw [sub_smul, one_smul, smul_add, smul_smul, hlam_mul]; abel]
      exact hL hx hxσ (sub_nonneg.mpr ((div_le_one hσ_pos).mpr ((le_div_iff₀ hd).mp htσ)))
        (div_nonneg (mul_nonneg ht0 hd.le) hσ_pos.le) (by ring)
  · rw [mem_trustRegionBall_iff, add_sub_cancel_left, map_smul_eq_mul, Real.norm_of_nonneg ht0]
    exact (le_div_iff₀ hd).mp htσ

section BacktrackingCore

variable [NeZero K] {mf : Fin K → EuclideanSpace ℝ (Fin n) → ℝ}
  {L : Set (EuclideanSpace ℝ (Fin n))} {c σ H a b : ℝ}
  {ν : Seminorm ℝ (EuclideanSpace ℝ (Fin n))} {x d : EuclideanSpace ℝ (Fin n)}

private lemma maxScalar_sub_ge_taylor (hL : Convex ℝ L) (hν : IsEquivNorm c ν) (hx : x ∈ L)
    (hd : 0 < ν d) (hxσ : x + (σ / ν d) • d ∈ L) (hH : 0 ≤ H)
    (hdiff : ∀ l : Fin K, ∀ z ∈ L ∩ trustRegionBall ν x σ, DifferentiableAt ℝ (mf l) z)
    (hlip : ∀ l : Fin K,
      LipschitzOnWith (Real.toNNReal H) (gradient (mf l)) (L ∩ trustRegionBall ν x σ))
    {t : ℝ} (ht0 : 0 ≤ t) (htσ : t ≤ σ / ν d) :
    let ω := -(Finset.univ.sup' Finset.univ_nonempty fun l ↦ ⟪gradient (mf l) x, d⟫_ℝ)
    t * ω - (H / 2) * c ^ 2 * (ν d) ^ 2 * t ^ 2 ≤
      maxScalar mf x - maxScalar mf (x + t • d) := by
  intro ω
  have hσ : 0 ≤ σ := by
    have := mul_nonneg (ht0.trans htσ) hd.le; rwa [div_mul_cancel₀ _ hd.ne'] at this
  have hmax_le : maxScalar mf (x + t • d) ≤
      maxScalar mf x - t * ω + (H / 2) * c ^ 2 * (ν d) ^ 2 * t ^ 2 := by
    rw [maxScalar_le_iff]; intro l
    have htay := abs_sub_sub_inner_gradient_le (hL.inter (convex_trustRegionBall ν x σ)) hH
      (hdiff l) (hlip l) ⟨hx, self_mem_trustRegionBall ν x hσ⟩
      (mem_inter_trustRegionBall_of_step hL hx hd hxσ ht0 htσ)
    rw [add_sub_cancel_left] at htay
    have hupper := (abs_le.mp htay).2; have hfl_le := le_maxScalar mf x l
    have hinner_le : ⟪gradient (mf l) x, t • d⟫_ℝ ≤ -(t * ω) := by
      rw [inner_smul_right]
      have hsup : ⟪gradient (mf l) x, d⟫_ℝ ≤ -ω := by
        dsimp only [ω]; rw [neg_neg]
        exact Finset.le_sup' (fun j ↦ ⟪gradient (mf j) x, d⟫_ℝ) (Finset.mem_univ l)
      linarith [mul_le_mul_of_nonneg_left hsup ht0]
    have hnorm_sq : ‖t • d‖ ^ 2 ≤ c ^ 2 * (ν d) ^ 2 * t ^ 2 := by
      rw [norm_smul, Real.norm_of_nonneg ht0, mul_pow]
      linarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg d) (hν.norm_le_mul d) 2)
        (sq_nonneg t), show t ^ 2 * (c * ν d) ^ 2 = c ^ 2 * (ν d) ^ 2 * t ^ 2 by ring]
    linarith [mul_le_mul_of_nonneg_left hnorm_sq (div_nonneg hH zero_le_two)]
  linarith

/-- Part 1 of the backtracking decrease lemma: for a convex set `L`, descent direction `d` with
`0 < ν d` and `0 < ω = -max_l ⟪∇ (mf l) x, d⟫`, initial step `σ ≥ 0` with `x + (σ / ν d) • d ∈ L`,
and `H`-Lipschitz gradients on `L ∩ B_ν(x; σ)`, there exists `j : ℕ` satisfying the Armijo
sufficient decrease inequality for `maxScalar mf`. -/
theorem exists_backtracking_index (hL : Convex ℝ L) (hν : IsEquivNorm c ν) (hx : x ∈ L)
    (hd : 0 < ν d)
    (hω : 0 < -(Finset.univ.sup' Finset.univ_nonempty fun l ↦ ⟪gradient (mf l) x, d⟫_ℝ))
    (hσ : 0 ≤ σ) (hxσ : x + (σ / ν d) • d ∈ L)
    (ha : a ∈ Set.Ioo (0 : ℝ) 1) (hb : b ∈ Set.Ioo (0 : ℝ) 1) (hH : 0 < H)
    (hdiff : ∀ l : Fin K, ∀ z ∈ L ∩ trustRegionBall ν x σ, DifferentiableAt ℝ (mf l) z)
    (hlip : ∀ l : Fin K,
      LipschitzOnWith (Real.toNNReal H) (gradient (mf l)) (L ∩ trustRegionBall ν x σ)) :
    let ω := -(Finset.univ.sup' Finset.univ_nonempty fun l ↦ ⟪gradient (mf l) x, d⟫_ℝ)
    ∃ j : ℕ, a * (b ^ j * σ / ν d) * ω ≤
      maxScalar mf x - maxScalar mf (x + (b ^ j * σ / ν d) • d) := by
  intro ω
  rcases eq_or_lt_of_le hσ with rfl | hσ_pos
  · exact ⟨0, by simp⟩
  · have hdenom_pos : 0 < (H / 2) * c ^ 2 * (ν d) ^ 2 * (σ / ν d) := by
      have := hν.pos; have := div_pos hσ_pos hd; positivity
    obtain ⟨j, hj⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one hb.1.le hb.2).eventually
      (Iio_mem_nhds (div_pos (mul_pos (sub_pos.mpr ha.2) hω) hdenom_pos))).exists
    refine ⟨j, ?_⟩
    let t : ℝ := b ^ j * σ / ν d
    have ht0 : 0 ≤ t := div_nonneg (mul_nonneg (pow_nonneg hb.1.le j) hσ_pos.le) hd.le
    have htσ : t ≤ σ / ν d := div_le_div_of_nonneg_right
      (mul_le_of_le_one_left hσ_pos.le (pow_le_one₀ hb.1.le hb.2.le)) hd.le
    have htay := maxScalar_sub_ge_taylor hL hν hx hd hxσ hH.le hdiff hlip ht0 htσ
    have hquad_le : (H / 2) * c ^ 2 * (ν d) ^ 2 * t ≤ (1 - a) * ω := by
      have hlt := (lt_div_iff₀ hdenom_pos).mp hj
      have heq : (H / 2) * c ^ 2 * (ν d) ^ 2 * t =
          b ^ j * ((H / 2) * c ^ 2 * (ν d) ^ 2 * (σ / ν d)) := by dsimp only [t]; ring
      linarith
    linarith [mul_le_mul_of_nonneg_right hquad_le ht0,
      show (H / 2) * c ^ 2 * (ν d) ^ 2 * t * t = (H / 2) * c ^ 2 * (ν d) ^ 2 * t ^ 2 by ring]

/-- Part 2 of the backtracking decrease lemma: if `j : ℕ` is the smallest index satisfying the
Armijo condition, then `maxScalar mf` decreases by at least
`backtrackingConst a b * ω * min (ω / (ν d ^ 2 * c ^ 2 * H)) (σ / ν d)`. -/
theorem backtracking_decrease_of_minimal (hL : Convex ℝ L) (hν : IsEquivNorm c ν) (hx : x ∈ L)
    (hd : 0 < ν d)
    (hω : 0 < -(Finset.univ.sup' Finset.univ_nonempty fun l ↦ ⟪gradient (mf l) x, d⟫_ℝ))
    (hσ : 0 ≤ σ) (hxσ : x + (σ / ν d) • d ∈ L)
    (ha : a ∈ Set.Ioo (0 : ℝ) 1) (hb : b ∈ Set.Ioo (0 : ℝ) 1) (hH : 0 < H)
    (hdiff : ∀ l : Fin K, ∀ z ∈ L ∩ trustRegionBall ν x σ, DifferentiableAt ℝ (mf l) z)
    (hlip : ∀ l : Fin K,
      LipschitzOnWith (Real.toNNReal H) (gradient (mf l)) (L ∩ trustRegionBall ν x σ))
    {j : ℕ}
    (hArmijo : a * (b ^ j * σ / ν d) *
      (-(Finset.univ.sup' Finset.univ_nonempty fun l ↦ ⟪gradient (mf l) x, d⟫_ℝ)) ≤
        maxScalar mf x - maxScalar mf (x + (b ^ j * σ / ν d) • d))
    (hmin : ∀ m < j, maxScalar mf x - maxScalar mf (x + (b ^ m * σ / ν d) • d) <
      a * (b ^ m * σ / ν d) *
        (-(Finset.univ.sup' Finset.univ_nonempty fun l ↦ ⟪gradient (mf l) x, d⟫_ℝ))) :
    let ω := -(Finset.univ.sup' Finset.univ_nonempty fun l ↦ ⟪gradient (mf l) x, d⟫_ℝ)
    backtrackingConst a b * ω * min (ω / (ν d ^ 2 * c ^ 2 * H)) (σ / ν d) ≤
      maxScalar mf x - maxScalar mf (x + (b ^ j * σ / ν d) • d) := by
  intro ω; have hcSd_pos := (backtrackingConst_mem_Ioo ha hb).1
  cases j with
  | zero =>
    have hArm0 : a * (σ / ν d) * ω ≤ maxScalar mf x - maxScalar mf (x + (σ / ν d) • d) := by
      simpa only [pow_zero, one_mul] using hArmijo
    simpa only [pow_zero, one_mul] using
      calc backtrackingConst a b * ω * min (ω / (ν d ^ 2 * c ^ 2 * H)) (σ / ν d)
          ≤ backtrackingConst a b * ω * (σ / ν d) :=
            mul_le_mul_of_nonneg_left (min_le_right _ _) (mul_nonneg hcSd_pos.le hω.le)
        _ ≤ a * (σ / ν d) * ω := by
            rw [backtrackingConst_def]
            linarith [mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (min_le_left a (2 * a * b * (1 - a))) hω.le)
              (div_nonneg hσ hd.le)]
        _ ≤ maxScalar mf x - maxScalar mf (x + (σ / ν d) • d) := hArm0
  | succ m =>
    let t : ℝ := b ^ m * σ / ν d
    have ht0 : 0 ≤ t := div_nonneg (mul_nonneg (pow_nonneg hb.1.le m) hσ) hd.le
    have htσ : t ≤ σ / ν d := div_le_div_of_nonneg_right
      (mul_le_of_le_one_left hσ (pow_le_one₀ hb.1.le hb.2.le)) hd.le
    have hstrict := (maxScalar_sub_ge_taylor hL hν hx hd hxσ hH.le hdiff hlip ht0 htσ).trans_lt
      (hmin m (Nat.lt_succ_self m))
    have hlin : (1 - a) * ω < (H / 2) * c ^ 2 * (ν d) ^ 2 * t :=
      lt_of_mul_lt_mul_left (by linarith :
        t * ((1 - a) * ω) < t * ((H / 2) * c ^ 2 * (ν d) ^ 2 * t)) ht0
    have hdenom_pos : 0 < ν d ^ 2 * c ^ 2 * H := by have := hν.pos; positivity
    have ht_lb : 2 * (1 - a) * ω / (ν d ^ 2 * c ^ 2 * H) ≤ t := by
      rw [div_le_iff₀ hdenom_pos]; linarith
    have hArm_succ : a * (b * t) * ω ≤
        maxScalar mf x - maxScalar mf (x + (b ^ (m + 1) * σ / ν d) • d) := by
      rwa [← show b ^ (m + 1) * σ / ν d = b * t by dsimp only [t]; rw [pow_succ]; ring]
    calc backtrackingConst a b * ω * min (ω / (ν d ^ 2 * c ^ 2 * H)) (σ / ν d)
        ≤ backtrackingConst a b * ω * (ω / (ν d ^ 2 * c ^ 2 * H)) :=
          mul_le_mul_of_nonneg_left (min_le_left _ _) (mul_nonneg hcSd_pos.le hω.le)
      _ ≤ (2 * a * b * (1 - a)) * ω * (ω / (ν d ^ 2 * c ^ 2 * H)) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (min_le_right _ _) hω.le) (div_nonneg hω.le hdenom_pos.le)
      _ = a * b * (2 * (1 - a) * ω / (ν d ^ 2 * c ^ 2 * H)) * ω := by ring
      _ ≤ a * (b * t) * ω := by
          linarith [mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left ht_lb (mul_nonneg ha.1.le hb.1.le)) hω.le]
      _ ≤ maxScalar mf x - maxScalar mf (x + (b ^ (m + 1) * σ / ν d) • d) := hArm_succ

/-- Combined backtracking decrease theorem: produces the minimal Armijo backtracking index `j : ℕ`
whose step `x + (b ^ j * σ / ν d) • d` stays in `L ∩ B_ν(x; σ)` and satisfies both the Armijo
condition and the quadratic-or-step sufficient decrease lower bound with constant
`backtrackingConst a b ∈ (0, 1)`. -/
theorem thm_backtracking (hL : Convex ℝ L) (hν : IsEquivNorm c ν) (hx : x ∈ L) (hd : 0 < ν d)
    (hω : 0 < -(Finset.univ.sup' Finset.univ_nonempty fun l ↦ ⟪gradient (mf l) x, d⟫_ℝ))
    (hσ : 0 ≤ σ) (hxσ : x + (σ / ν d) • d ∈ L)
    (ha : a ∈ Set.Ioo (0 : ℝ) 1) (hb : b ∈ Set.Ioo (0 : ℝ) 1) (hH : 0 < H)
    (hdiff : ∀ l : Fin K, ∀ z ∈ L ∩ trustRegionBall ν x σ, DifferentiableAt ℝ (mf l) z)
    (hlip : ∀ l : Fin K,
      LipschitzOnWith (Real.toNNReal H) (gradient (mf l)) (L ∩ trustRegionBall ν x σ)) :
    let ω := -(Finset.univ.sup' Finset.univ_nonempty fun l ↦ ⟪gradient (mf l) x, d⟫_ℝ)
    ∃ j : ℕ, x + (b ^ j * σ / ν d) • d ∈ L ∩ trustRegionBall ν x σ ∧
      a * (b ^ j * σ / ν d) * ω ≤ maxScalar mf x - maxScalar mf (x + (b ^ j * σ / ν d) • d) ∧
      backtrackingConst a b * ω * min (ω / (ν d ^ 2 * c ^ 2 * H)) (σ / ν d) ≤
        maxScalar mf x - maxScalar mf (x + (b ^ j * σ / ν d) • d) := by
  classical
  intro ω
  have hex := exists_backtracking_index hL hν hx hd hω hσ hxσ ha hb hH hdiff hlip
  let j : ℕ := Nat.find hex; have hj := Nat.find_spec hex
  have hmin : ∀ m < j, maxScalar mf x - maxScalar mf (x + (b ^ m * σ / ν d) • d) <
      a * (b ^ m * σ / ν d) * ω := fun m hm ↦ lt_of_not_ge (Nat.find_min hex hm)
  exact ⟨j, mem_inter_trustRegionBall_of_step hL hx hd hxσ
    (div_nonneg (mul_nonneg (pow_nonneg hb.1.le j) hσ) hd.le)
    (div_le_div_of_nonneg_right (mul_le_of_le_one_left hσ (pow_le_one₀ hb.1.le hb.2.le)) hd.le),
    hj, backtracking_decrease_of_minimal hL hν hx hd hω hσ hxσ ha hb hH hdiff hlip hj hmin⟩

end BacktrackingCore

/-- Initial backtracking step-size lemma: if `L` is convex, `x + nStep ∈ L`, `x + nStep + d ∈ L`,
`νTr nStep ≤ Δ`, and `0 < νTr d`, then there exists `σBar ≥ 0` satisfying
`min (Δ - νTr nStep) (νTr d) ≤ σBar ≤ Δ - νTr nStep` and
`x + nStep + (σBar / νTr d) • d ∈ L ∩ trustRegionBall νTr x Δ`. -/
theorem exists_initial_stepsize {L : Set (EuclideanSpace ℝ (Fin n))} (hL : Convex ℝ L)
    {νTr : Seminorm ℝ (EuclideanSpace ℝ (Fin n))} {x nStep d : EuclideanSpace ℝ (Fin n)} {Δ : ℝ}
    (hxN : x + nStep ∈ L) (hxd : x + nStep + d ∈ L) (hn : νTr nStep ≤ Δ) (hd : 0 < νTr d) :
    ∃ σBar : ℝ, 0 ≤ σBar ∧ min (Δ - νTr nStep) (νTr d) ≤ σBar ∧ σBar ≤ Δ - νTr nStep ∧
      x + nStep + (σBar / νTr d) • d ∈ L ∩ trustRegionBall νTr x Δ := by
  let σBar : ℝ := min (Δ - νTr nStep) (νTr d); let t : ℝ := σBar / νTr d
  have hσ0 : 0 ≤ σBar := le_min (sub_nonneg.mpr hn) hd.le
  have ht0 : 0 ≤ t := div_nonneg hσ0 hd.le
  refine ⟨σBar, hσ0, le_rfl, min_le_left _ _, ?_, ?_⟩
  · rw [show x + nStep + t • d = (1 - t) • (x + nStep) + t • (x + nStep + d) by
      simp only [sub_smul, one_smul, smul_add]; abel]
    exact hL hxN hxd (sub_nonneg.mpr ((div_le_one hd).mpr (min_le_right _ _))) ht0 (by ring)
  · rw [mem_trustRegionBall_iff, show x + nStep + t • d - x = nStep + t • d by abel]
    calc νTr (nStep + t • d) ≤ νTr nStep + νTr (t • d) := map_add_le_add νTr _ _
      _ = νTr nStep + σBar := by
        rw [map_smul_eq_mul, Real.norm_of_nonneg ht0, div_mul_cancel₀ _ hd.ne']
      _ ≤ Δ := by linarith [min_le_left (Δ - νTr nStep) (νTr d)]

private lemma backtracking_lower_bound_algebra {c cDelta Δ H cSdT ω ω₂ dNorm nNorm σBar : ℝ}
    (hc1 : 1 ≤ c) (hcDelta : cDelta ∈ Set.Ioo (0 : ℝ) 1) (hΔ : 0 < Δ) (hH : 0 < H)
    (hcSdT : 0 < cSdT) (hω_nn : 0 ≤ ω) (hω₂_nn : 0 ≤ ω₂) (hω₂_le : ω₂ ≤ c * ω)
    (hd_pos : 0 < dNorm) (hd_le : dNorm ≤ c ^ 2) (hn_le_mul : nNorm ≤ cDelta * Δ)
    (hn_le_Δ : nNorm ≤ Δ) (hσBar_ge : min (Δ - nNorm) dNorm ≤ σBar) :
    (cSdT * (1 - cDelta) / c ^ 3) * ω₂ * min (ω₂ / max 1 (c ^ 5 * H)) (min Δ 1) ≤
      cSdT * ω * min (ω / (dNorm ^ 2 * c ^ 2 * H)) (σBar / dNorm) := by
  let W : ℝ := max 1 (c ^ 5 * H); have hc_pos : 0 < c := by linarith
  have h1cDelta : 0 < 1 - cDelta := sub_pos.mpr hcDelta.2
  have hW_pos : 0 < W := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hω₂_div_c : ω₂ / c ≤ ω := (div_le_iff₀ hc_pos).mpr (by linarith)
  have hquad_bound : ((1 - cDelta) / c ^ 2) * (ω₂ / W) ≤ ω / (dNorm ^ 2 * c ^ 2 * H) := by
    have hd_sq : dNorm ^ 2 ≤ c ^ 4 := by
      linarith [pow_le_pow_left₀ hd_pos.le hd_le 2, show (c ^ 2) ^ 2 = c ^ 4 by ring]
    have hdenom_le : dNorm ^ 2 * c ^ 2 * H ≤ c ^ 6 * H := by
      linarith [mul_le_mul_of_nonneg_right hd_sq (mul_nonneg (sq_nonneg c) hH.le),
        show c ^ 4 * (c ^ 2 * H) = c ^ 6 * H by ring]
    have hW_scaled : (1 - cDelta) * (c ^ 5 * H) ≤ W :=
      (mul_le_mul_of_nonneg_right (show 1 - cDelta ≤ 1 by linarith [hcDelta.1])
        (by positivity)).trans (by rw [one_mul]; exact le_max_right _ _)
    calc ((1 - cDelta) / c ^ 2) * (ω₂ / W)
        ≤ ((1 - cDelta) / c ^ 2) * (ω₂ / ((1 - cDelta) * (c ^ 5 * H))) := mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_left hω₂_nn (by positivity) hW_scaled)
          (div_nonneg h1cDelta.le (sq_nonneg c))
      _ = (ω₂ / c) / (c ^ 6 * H) := by field_simp [h1cDelta.ne', hc_pos.ne', hH.ne']
      _ ≤ ω / (c ^ 6 * H) := div_le_div_of_nonneg_right hω₂_div_c (by positivity)
      _ ≤ ω / (dNorm ^ 2 * c ^ 2 * H) := div_le_div_of_nonneg_left hω_nn (by positivity) hdenom_le
  have hstep_bound : ((1 - cDelta) / c ^ 2) * min Δ 1 ≤ σBar / dNorm := by
    have hΔ_term : ((1 - cDelta) / c ^ 2) * Δ ≤ (Δ - nNorm) / dNorm :=
      calc ((1 - cDelta) / c ^ 2) * Δ = (1 - cDelta) * Δ / c ^ 2 := by ring
        _ ≤ (Δ - nNorm) / c ^ 2 := div_le_div_of_nonneg_right (by linarith) (sq_nonneg c)
        _ ≤ (Δ - nNorm) / dNorm := div_le_div_of_nonneg_left (sub_nonneg.mpr hn_le_Δ) hd_pos hd_le
    have h1_term : ((1 - cDelta) / c ^ 2) * 1 ≤ 1 := by
      rw [mul_one, div_le_one (sq_pos_of_pos hc_pos)]; nlinarith [hcDelta.1]
    calc ((1 - cDelta) / c ^ 2) * min Δ 1
        = min (((1 - cDelta) / c ^ 2) * Δ) (((1 - cDelta) / c ^ 2) * 1) :=
          mul_min_of_nonneg _ _ (div_nonneg h1cDelta.le (sq_nonneg c))
      _ ≤ min ((Δ - nNorm) / dNorm) 1 := min_le_min hΔ_term h1_term
      _ = min ((Δ - nNorm) / dNorm) (dNorm / dNorm) := by rw [div_self hd_pos.ne']
      _ = min (Δ - nNorm) dNorm / dNorm := min_div_div_right hd_pos.le _ _
      _ ≤ σBar / dNorm := div_le_div_of_nonneg_right hσBar_ge hd_pos.le
  have hmin_total : ((1 - cDelta) / c ^ 2) * min (ω₂ / W) (min Δ 1) ≤
      min (ω / (dNorm ^ 2 * c ^ 2 * H)) (σBar / dNorm) := by
    rw [mul_min_of_nonneg _ _ (div_nonneg h1cDelta.le (sq_nonneg c))]
    exact min_le_min hquad_bound hstep_bound
  calc (cSdT * (1 - cDelta) / c ^ 3) * ω₂ * min (ω₂ / W) (min Δ 1)
      = cSdT * (ω₂ / c) * (((1 - cDelta) / c ^ 2) * min (ω₂ / W) (min Δ 1)) := by
        field_simp [hc_pos.ne']
    _ ≤ cSdT * ω * min (ω / (dNorm ^ 2 * c ^ 2 * H)) (σBar / dNorm) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hω₂_div_c hcSdT.le) hmin_total
          (mul_nonneg (div_nonneg h1cDelta.le (sq_nonneg c))
            (le_min (div_nonneg hω₂_nn hW_pos.le) (le_min hΔ.le zero_le_one)))
          (mul_nonneg hcSdT.le hω_nn)

/-- Pointwise derivation of the sufficient decrease condition from backtracking: given a compatible
normal step (`cDelta ∈ (0, 1)`), a tangential minimizer `d` for `νProb`, `c`-equivalent norms
`νTr` and `νProb`, and `H`-Lipschitz surrogate gradients on `L ∩ B_{νTr}(x; Δ)`, backtracking with
parameters `a, b ∈ (0, 1)` produces a feasible step-size `σ ≥ 0` achieving sufficient decrease
relative to the Euclidean criticality value `ω₂` with explicit constants
`cSd = backtrackingConst a b * (1 - cDelta) / c ^ 3 ∈ (0, 1)` and `W = max 1 (c ^ 5 * H) ≥ 1`. -/
theorem sufficient_decrease_of_backtracking_at [NeZero K]
    {mf : Fin K → EuclideanSpace ℝ (Fin n) → ℝ} {L : Set (EuclideanSpace ℝ (Fin n))}
    (hL : Convex ℝ L) {c cDelta cMu μ Δ H a b : ℝ}
    {νTr νProb : Seminorm ℝ (EuclideanSpace ℝ (Fin n))}
    (hνTr : IsEquivNorm c νTr) (hνProb : IsEquivNorm c νProb)
    (hcDelta : cDelta ∈ Set.Ioo (0 : ℝ) 1) (hΔ : 0 < Δ)
    (ha : a ∈ Set.Ioo (0 : ℝ) 1) (hb : b ∈ Set.Ioo (0 : ℝ) 1) (hH : 0 < H)
    {x nStep d : EuclideanSpace ℝ (Fin n)} (hxN : x + nStep ∈ L)
    (hcomp : IsCompatibleNormalStep cDelta cMu μ νTr Δ nStep)
    (hd_min : IsTangentialMinimizer mf (x + nStep) L νProb d)
    (hdiff : ∀ l : Fin K, ∀ z ∈ L ∩ trustRegionBall νTr x Δ, DifferentiableAt ℝ (mf l) z)
    (hlip : ∀ l : Fin K,
      LipschitzOnWith (Real.toNNReal H) (gradient (mf l)) (L ∩ trustRegionBall νTr x Δ)) :
    let cSd := backtrackingConst a b * (1 - cDelta) / c ^ 3
    let W := max 1 (c ^ 5 * H)
    let ω₂ := critVal mf (x + nStep) L (normTwoSeminorm n)
    ∃ σ : ℝ, 0 ≤ σ ∧ x + nStep + σ • d ∈ L ∩ trustRegionBall νTr x Δ ∧
      cSd * ω₂ * min (ω₂ / W) (min Δ 1) ≤
        maxScalar mf (x + nStep) - maxScalar mf (x + nStep + σ • d) := by
  intro cSd W ω₂; let xN := x + nStep; let ω := critVal mf xN L νProb
  have hn_le_mul := hcomp.le_mul hcDelta.1.le hΔ.le
  have hn_le_Δ := hcomp.le_radius hcDelta.1.le hcDelta.2.le hΔ.le
  have hequiv := critVal_equiv_normTwo_sharp (mf := mf) hxN hL hνProb
  have hω_nn := critVal_nonneg (mf := mf) hxN νProb
  have hω₂_nn := critVal_nonneg (mf := mf) hxN (normTwoSeminorm n)
  rcases eq_or_lt_of_le hω_nn with hω0 | hω_pos
  · have hω₂_zero : ω₂ = 0 :=
      le_antisymm (by have h := hequiv.2; rw [← hω0, mul_zero] at h; exact h) hω₂_nn
    refine ⟨0, le_rfl, ⟨by simpa using hxN, by simpa using hn_le_Δ⟩, ?_⟩; simp [hω₂_zero]
  · have hd_tr_pos : 0 < νTr d := hνTr.pos_of_ne_zero fun hd0 ↦ by
      have hval := hd_min.neg_max_inner_eq; rw [hd0] at hval
      simp only [inner_zero_right, Finset.sup'_const, neg_zero] at hval; exact hω_pos.ne hval
    have hd_tr_le : νTr d ≤ c ^ 2 :=
      (hνProb.pairwise hνTr d).2.trans (mul_le_of_le_one_right (sq_nonneg c) hd_min.seminorm_le)
    obtain ⟨σBar, hσBar_nn, hσBar_ge, hσBar_le_rem, hσBar_mem⟩ :=
      exists_initial_stepsize hL hxN hd_min.mem hn_le_Δ hd_tr_pos
    have hball_sub : L ∩ trustRegionBall νTr xN σBar ⊆ L ∩ trustRegionBall νTr x Δ := fun z hz ↦ by
      refine ⟨hz.1, ?_⟩; have hz2 : νTr (z - xN) ≤ σBar := hz.2
      rw [mem_trustRegionBall_iff, show z - x = (z - xN) + nStep by dsimp only [xN]; abel]
      linarith [map_add_le_add νTr (z - xN) nStep]
    have hω_eq := hd_min.neg_max_inner_eq
    obtain ⟨j, hj_mem, -, hj_dec⟩ := thm_backtracking hL hνTr hxN hd_tr_pos (hω_eq.symm ▸ hω_pos)
      hσBar_nn hσBar_mem.1 ha hb hH (fun l z hz ↦ hdiff l z (hball_sub hz))
      (fun l ↦ (hlip l).mono hball_sub)
    rw [hω_eq] at hj_dec
    exact ⟨b ^ j * σBar / νTr d, div_nonneg (mul_nonneg (pow_nonneg hb.1.le j) hσBar_nn)
      hd_tr_pos.le, hball_sub hj_mem, (backtracking_lower_bound_algebra hνTr.one_le hcDelta hΔ hH
        (backtrackingConst_mem_Ioo ha hb).1 hω_nn hω₂_nn hequiv.2 hd_tr_pos hd_tr_le
        hn_le_mul hn_le_Δ hσBar_ge).trans hj_dec⟩

/-- Uniform derivation of the sufficient decrease assumption from backtracking: given norm
equivalence constant `c ≥ 1`, compatibility parameter `cDelta ∈ (0, 1)`, backtracking parameters
`a, b ∈ (0, 1)`, and Lipschitz-gradient bound `H > 0`, there exist uniform constants
`cSd ∈ (0, 1)` and `W ≥ 1` such that every compatible normal step and tangential minimizer admit
a feasible trial step-size `σ ≥ 0` satisfying the sufficient decrease inequality. -/
theorem sufficient_decrease_of_backtracking [NeZero K]
    {c cDelta H a b : ℝ} (hc : 1 ≤ c) (hcDelta : cDelta ∈ Set.Ioo (0 : ℝ) 1)
    (ha : a ∈ Set.Ioo (0 : ℝ) 1) (hb : b ∈ Set.Ioo (0 : ℝ) 1) (hH : 0 < H) :
    ∃ cSd ∈ Set.Ioo (0 : ℝ) 1, ∃ W : ℝ, 1 ≤ W ∧
      ∀ (mf : Fin K → EuclideanSpace ℝ (Fin n) → ℝ) (L : Set (EuclideanSpace ℝ (Fin n)))
        (x nStep d : EuclideanSpace ℝ (Fin n))
        (νTr νProb : Seminorm ℝ (EuclideanSpace ℝ (Fin n))) (cMu μ Δ : ℝ),
        Convex ℝ L → IsEquivNorm c νTr → IsEquivNorm c νProb → 0 < Δ → x + nStep ∈ L →
        IsCompatibleNormalStep cDelta cMu μ νTr Δ nStep →
        IsTangentialMinimizer mf (x + nStep) L νProb d →
        (∀ l : Fin K, ∀ z ∈ L ∩ trustRegionBall νTr x Δ, DifferentiableAt ℝ (mf l) z) →
        (∀ l : Fin K,
          LipschitzOnWith (Real.toNNReal H) (gradient (mf l)) (L ∩ trustRegionBall νTr x Δ)) →
        ∃ σ : ℝ, 0 ≤ σ ∧ x + nStep + σ • d ∈ L ∩ trustRegionBall νTr x Δ ∧
          cSd * critVal mf (x + nStep) L (normTwoSeminorm n) *
              min (critVal mf (x + nStep) L (normTwoSeminorm n) / W) (min Δ 1) ≤
            maxScalar mf (x + nStep) - maxScalar mf (x + nStep + σ • d) := by
  let cSd : ℝ := backtrackingConst a b * (1 - cDelta) / c ^ 3
  have hc_pos : 0 < c := by linarith
  have hcSdT := backtrackingConst_mem_Ioo ha hb
  have hcSd_mem : cSd ∈ Set.Ioo (0 : ℝ) 1 := by
    refine ⟨div_pos (mul_pos hcSdT.1 (sub_pos.mpr hcDelta.2)) (pow_pos hc_pos 3), ?_⟩
    dsimp only [cSd]; rw [div_lt_one (pow_pos hc_pos 3)]
    have hc3 : 1 ≤ c ^ 3 := one_le_pow₀ hc
    nlinarith [hcSdT.1, hcSdT.2, hcDelta.1]
  exact ⟨cSd, hcSd_mem, max 1 (c ^ 5 * H), le_max_left _ _,
    fun _ _ _ _ _ _ _ _ _ _ hL hνTr hνProb hΔ hxN hcomp hd_min hdiff hlip ↦
      sufficient_decrease_of_backtracking_at hL hνTr hνProb hcDelta hΔ ha hb hH
        hxN hcomp hd_min hdiff hlip⟩

end BacktrackingAndSufficientDecrease

end Papers.arxiv_2208_12094
