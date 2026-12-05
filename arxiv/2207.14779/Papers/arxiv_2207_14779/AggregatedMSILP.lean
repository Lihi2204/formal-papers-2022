module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Margarita P. Castro, Merve Bodur, Yongjia
   Song, "Markov Chain-based Policies for Multi-stage Stochastic Integer Linear Programming with
   an Application to Disaster Relief Logistics", arXiv:2207.14779 (v1),
   https://arxiv.org/abs/2207.14779. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.StochasticProgramming.Basic
public import Papers.arxiv_2207_14779.ScenarioTree
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Aggregated Multi-Stage Stochastic Integer Linear Programs (`P^A`)

This module formalizes Section 2.5 of Castro, Bodur, and Song (`arXiv:2207.14779v1`) under standard
Lean axioms, bridging scenario-tree probability distributions to
`Optimization.IsProbWeights` and developing the stage-aggregated MSILP formulation `(P^A)`:

1. **Probability-weight bridges** (`ScenarioTree.stageProbWeights`,
   `ScenarioTree.childTransProbWeights`): unconditional stage probabilities and conditional child
   transition probabilities satisfy `Optimization.IsProbWeights`.
2. **Stage-indexed integer-state aggregations** (`StageAggregation`): maps
   $\phi_t : \mathcal{N}_t \to \{t\} \times [q_t]$ indexing aggregated integer state variables
   $z^A \in \mathbb{Z}^{\ell \cdot \sum_{t \in [T]} q_t}$, together with the refinement preorder
   `StageAggregation.Refines`.
3. **Aggregated MSILP `(P^A)`** (`MSILP.aggCostToGo`, `MSILP.aggRootVal`, `MSILP.aggExtensiveVal`):
   nested continuous-recourse Bellman formulation, reduction to `partiallyExtendedCostToGo` and
   joint convexity, Bellman-extensive equivalence, primal feasibility lifting into `(P)` with
   $Q_{\mathsf{r}} = Q^R_{\mathsf{r}} \le Q^A_{\mathsf{r}}$, refinement monotonicity, and exactness
   when $\phi$ is injective on scenario-tree nodes.

## Main declarations

* `Papers.arxiv_2207_14779.ScenarioTree.isProbWeights_stageProbWeights`,
  `Papers.arxiv_2207_14779.ScenarioTree.isProbWeights_childTransProbWeights`: bridges to
  `Optimization.IsProbWeights`.
* `Papers.arxiv_2207_14779.StageAggregation`,
  `Papers.arxiv_2207_14779.StageAggregation.Refines`: stage-indexed node aggregation and its
  refinement preorder.
* `Papers.arxiv_2207_14779.MSILP.aggCostToGo`, `Papers.arxiv_2207_14779.MSILP.aggRootVal`,
  `Papers.arxiv_2207_14779.MSILP.aggExtensiveVal`: nested and extensive formulations of `(P^A)`.
* `Papers.arxiv_2207_14779.MSILP.aggRootVal_eq_aggExtensiveVal`,
  `Papers.arxiv_2207_14779.MSILP.nestedRootVal_le_aggRootVal`,
  `Papers.arxiv_2207_14779.MSILP.aggRootVal_mono_refines`,
  `Papers.arxiv_2207_14779.MSILP.aggRootVal_eq_nestedRootVal_of_injective`: exact Bellman
  equivalence, feasibility lifting, refinement monotonicity, and injective exactness.

## Source correspondence

* `\label{mod:aggregated}`, `\label{aggre:vars}`
  (`sec-modeling.tex`, Section 2.5 of `arXiv:2207.14779v1`): `StageAggregation`,
  `MSILP.IsAggFirstStageFeasible`, `MSILP.aggCostToGo`, `MSILP.aggRootVal`,
  `MSILP.aggRootVal_eq_aggExtensiveVal`, `MSILP.nestedRootVal_le_aggRootVal`,
  `MSILP.aggRootVal_mono_refines`, and `MSILP.aggRootVal_eq_nestedRootVal_of_injective`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2207_14779

/-! ### 1. Scenario-Tree Probability Weight Bridges -/

namespace ScenarioTree

section ProbWeights

variable {N : Type*} [Fintype N] [DecidableEq N] (T : ScenarioTree N)

/-- Unconditional node probabilities restricted to stage `t`. -/
def stageProbWeights (t : Fin T.horizon) (n : ↥(T.stageNodes t)) : ℝ := T.prob n.1

/-- Definitional unfolding of `stageProbWeights`. -/
theorem stageProbWeights_def (t : Fin T.horizon) (n : ↥(T.stageNodes t)) :
    T.stageProbWeights t n = T.prob n.1 := rfl

@[simp, grind =]
theorem stageProbWeights_apply (t : Fin T.horizon) (n : ↥(T.stageNodes t)) :
    T.stageProbWeights t n = T.prob n.1 := rfl

/-- In every stage `t`, unconditional node probabilities satisfy `Optimization.IsProbWeights`. -/
theorem isProbWeights_stageProbWeights (t : Fin T.horizon) :
    Optimization.IsProbWeights (T.stageProbWeights t) := by
  refine ⟨fun n ↦ (T.prob_pos n.1).le, ?_⟩
  simp only [stageProbWeights_apply, Finset.univ_eq_attach]
  rw [Finset.sum_attach (s := T.stageNodes t) (f := T.prob)]
  exact T.sum_prob_stageNodes_eq_one t

/-- Conditional transition probabilities from `n` to its children `↥(T.children n)`. -/
noncomputable def childTransProbWeights (n : N) (n' : ↥(T.children n)) : ℝ := T.transProb n n'.1

/-- Definitional unfolding of `childTransProbWeights`. -/
theorem childTransProbWeights_def (n : N) (n' : ↥(T.children n)) :
    T.childTransProbWeights n n' = T.transProb n n'.1 := rfl

@[simp, grind =]
theorem childTransProbWeights_apply (n : N) (n' : ↥(T.children n)) :
    T.childTransProbWeights n n' = T.transProb n n'.1 := rfl

/-- At every non-terminal node `n`, child transition probabilities satisfy `IsProbWeights`. -/
theorem isProbWeights_childTransProbWeights {n : N} (h : (T.stage n).val + 1 < T.horizon) :
    Optimization.IsProbWeights (T.childTransProbWeights n) := by
  refine ⟨fun n' ↦ (T.transProb_pos n n'.1).le, ?_⟩
  simp only [childTransProbWeights_apply, Finset.univ_eq_attach]
  rw [Finset.sum_attach (s := T.children n) (f := T.transProb n)]
  exact T.sum_transProb_children_eq_one h

end ProbWeights

end ScenarioTree

/-! ### 2. Stage-Indexed Integer-State Aggregations and Refinement -/

/-- Stage-indexed integer-state aggregation on a scenario tree `T`, assigning each stage `t` a
number of variable groups `numGroups t` ($q_t$) and mapping each node `n` to its aggregated group
index `groupIdx n : Fin (numGroups (T.stage n))`, inducing $\phi_t(n) = (t, \mathrm{groupIdx}(n))$.
-/
@[ext]
structure StageAggregation {N : Type*} [Fintype N] [DecidableEq N] (T : ScenarioTree N) where
  /-- Number of aggregated integer-variable groups $q_t$ in each stage `t`. -/
  numGroups : Fin T.horizon → ℕ
  /-- Within-stage group assignment for each node `n` of the scenario tree. -/
  groupIdx : ∀ n : N, Fin (numGroups (T.stage n))

namespace StageAggregation

variable {N : Type*} [Fintype N] [DecidableEq N] {T : ScenarioTree N}

/-- Total index type $\bigsqcup_{t \in [T]} [q_t]$ of aggregated integer-variable groups. -/
abbrev VarIdx (agg : StageAggregation T) : Type :=
  Σ t : Fin T.horizon, Fin (agg.numGroups t)

/-- Total number $\sum_{t \in [T]} q_t$ of aggregated integer-variable groups across all stages. -/
def totalGroups (agg : StageAggregation T) : ℕ := ∑ t : Fin T.horizon, agg.numGroups t

/-- Definitional unfolding of `totalGroups`. -/
theorem totalGroups_def (agg : StageAggregation T) :
    agg.totalGroups = ∑ t : Fin T.horizon, agg.numGroups t := rfl

/-- Cardinality of `agg.VarIdx` equals `agg.totalGroups`. -/
theorem card_varIdx (agg : StageAggregation T) : Fintype.card agg.VarIdx = agg.totalGroups := by
  simp [VarIdx, totalGroups]

/-- Node-to-group mapping $\phi_{t(n)}(n) = (t(n), \mathrm{groupIdx}(n))$. -/
def phi (agg : StageAggregation T) (n : N) : agg.VarIdx := ⟨T.stage n, agg.groupIdx n⟩

/-- Definitional unfolding of `phi`. -/
theorem phi_def (agg : StageAggregation T) (n : N) :
    agg.phi n = ⟨T.stage n, agg.groupIdx n⟩ := rfl

@[simp, grind =]
theorem phi_fst (agg : StageAggregation T) (n : N) : (agg.phi n).1 = T.stage n := rfl

@[simp, grind =]
theorem phi_snd (agg : StageAggregation T) (n : N) : (agg.phi n).2 = agg.groupIdx n := rfl

/-- Two nodes map to the same `phi` index iff they lie in the same stage and their `groupIdx`
values are heterogeneously equal. -/
theorem phi_eq_iff {agg : StageAggregation T} {n n' : N} :
    agg.phi n = agg.phi n' ↔
      T.stage n = T.stage n' ∧ HEq (agg.groupIdx n) (agg.groupIdx n') :=
  Sigma.mk.inj_iff

/-- Expands an aggregated family `zA : agg.VarIdx → β` to a node-indexed family `n ↦ zA (φ n)`. -/
def expand (agg : StageAggregation T) {β : Type*} (zA : agg.VarIdx → β) (n : N) : β :=
  zA (agg.phi n)

/-- Definitional unfolding of `expand`. -/
theorem expand_def (agg : StageAggregation T) {β : Type*} (zA : agg.VarIdx → β) (n : N) :
    agg.expand zA n = zA (agg.phi n) := rfl

@[simp, grind =]
theorem expand_apply (agg : StageAggregation T) {β : Type*} (zA : agg.VarIdx → β) (n : N) :
    agg.expand zA n = zA (agg.phi n) := rfl

/-- Canonical flattened-coordinate equivalence
`(agg.VarIdx → Fin ℓ → ℤ) ≃ (Fin (ℓ * agg.totalGroups) → ℤ)` witnessing
$z^A \in \mathbb{Z}^{\ell \cdot \sum_{t \in [T]} q_t}$. -/
noncomputable def flatIntEquiv (agg : StageAggregation T) (ℓ : ℕ) :
    (agg.VarIdx → Fin ℓ → ℤ) ≃ (Fin (ℓ * agg.totalGroups) → ℤ) :=
  (Equiv.curry agg.VarIdx (Fin ℓ) ℤ).symm.trans <|
    Equiv.arrowCongr
      (Fintype.equivFinOfCardEq
        (by rw [Fintype.card_prod, Fintype.card_fin, agg.card_varIdx, mul_comm]))
      (Equiv.refl ℤ)

/-- Aggregation `agg₁` refines `agg₂` if any two nodes merged by `agg₁` are merged by `agg₂`. -/
def Refines (agg₁ agg₂ : StageAggregation T) : Prop :=
  ∀ n n' : N, agg₁.phi n = agg₁.phi n' → agg₂.phi n = agg₂.phi n'

/-- Definitional unfolding of `Refines`. -/
theorem refines_def (agg₁ agg₂ : StageAggregation T) :
    agg₁.Refines agg₂ ↔ ∀ n n' : N, agg₁.phi n = agg₁.phi n' → agg₂.phi n = agg₂.phi n' :=
  Iff.rfl

@[simp, grind =]
theorem refines_iff {agg₁ agg₂ : StageAggregation T} :
    agg₁.Refines agg₂ ↔ ∀ n n' : N, agg₁.phi n = agg₁.phi n' → agg₂.phi n = agg₂.phi n' :=
  Iff.rfl

/-- Reflexivity of `Refines`. -/
theorem Refines.refl (agg : StageAggregation T) : agg.Refines agg := fun _ _ h ↦ h

/-- Transitivity of `Refines`. -/
theorem Refines.trans {agg₁ agg₂ agg₃ : StageAggregation T}
    (h₁₂ : agg₁.Refines agg₂) (h₂₃ : agg₂.Refines agg₃) : agg₁.Refines agg₃ :=
  fun n n' h ↦ h₂₃ n n' (h₁₂ n n' h)

/-- Lifts a coarse aggregated decision `zA₂ : agg₂.VarIdx → β` (`[Inhabited β]`) along a
refinement `h : agg₁.Refines agg₂` to a fine aggregated decision `agg₁.VarIdx → β` agreeing at
every scenario-tree node. -/
noncomputable def Refines.lift {agg₁ agg₂ : StageAggregation T} (_h : agg₁.Refines agg₂)
    {β : Type*} [Inhabited β] (zA₂ : agg₂.VarIdx → β) (idx : agg₁.VarIdx) : β :=
  if hmem : ∃ n : N, agg₁.phi n = idx then zA₂ (agg₂.phi hmem.choose) else default

@[simp]
theorem Refines.lift_phi {agg₁ agg₂ : StageAggregation T} (h : agg₁.Refines agg₂)
    {β : Type*} [Inhabited β] (zA₂ : agg₂.VarIdx → β) (n : N) :
    h.lift zA₂ (agg₁.phi n) = zA₂ (agg₂.phi n) := by
  have hex : ∃ m : N, agg₁.phi m = agg₁.phi n := ⟨n, rfl⟩
  simp only [Refines.lift, hex, ↓reduceDIte]
  exact congrArg zA₂ (h hex.choose n hex.choose_spec)

@[simp]
theorem Refines.expand_lift {agg₁ agg₂ : StageAggregation T} (h : agg₁.Refines agg₂)
    {β : Type*} [Inhabited β] (zA₂ : agg₂.VarIdx → β) :
    agg₁.expand (h.lift zA₂) = agg₂.expand zA₂ := by
  ext n; simp

end StageAggregation

/-! ### 3. Aggregated MSILP Formulation `(P^A)` and Extensive Form -/

/-- Policy $(x, y, z^A)$ for the aggregated MSILP `(P^A)` under stage aggregation `agg`. -/
@[ext]
structure AggMSILPPolicy (N : Type*) [Fintype N] [DecidableEq N] {T : ScenarioTree N}
    (agg : StageAggregation T) (k r ℓ : ℕ) where
  /-- Continuous state decision vector $x_n \in \mathbb{R}^k$ at each node $n$. -/
  x : N → Fin k → ℝ
  /-- Continuous local decision vector $y_n \in \mathbb{R}^r$ at each node $n$. -/
  y : N → Fin r → ℝ
  /-- Aggregated integer state decision vector $z^A_{\phi_t(n)} \in \mathbb{Z}^\ell$. -/
  zA : agg.VarIdx → Fin ℓ → ℤ

namespace AggMSILPPolicy

variable {N : Type*} [Fintype N] [DecidableEq N] {T : ScenarioTree N}
  {agg : StageAggregation T} {k r ℓ : ℕ}

/-- Canonical lifting of an aggregated policy `(x, y, z^A)` to a full MSILP policy
`(x, y, n ↦ z^A (agg.phi n))`. -/
def toMSILPPolicy (pol : AggMSILPPolicy N agg k r ℓ) : MSILPPolicy N k r ℓ where
  x := pol.x
  y := pol.y
  z := agg.expand pol.zA

/-- Definitional unfolding of `toMSILPPolicy`. -/
theorem toMSILPPolicy_def (pol : AggMSILPPolicy N agg k r ℓ) :
    pol.toMSILPPolicy = ⟨pol.x, pol.y, agg.expand pol.zA⟩ := rfl

@[simp]
theorem toMSILPPolicy_x (pol : AggMSILPPolicy N agg k r ℓ) : pol.toMSILPPolicy.x = pol.x := rfl

@[simp]
theorem toMSILPPolicy_y (pol : AggMSILPPolicy N agg k r ℓ) : pol.toMSILPPolicy.y = pol.y := rfl

@[simp]
theorem toMSILPPolicy_z (pol : AggMSILPPolicy N agg k r ℓ) (n : N) :
    pol.toMSILPPolicy.z n = pol.zA (agg.phi n) := rfl

end AggMSILPPolicy

namespace MSILP

section AggregatedDefs

variable {N : Type*} [Fintype N] [DecidableEq N] {T : ScenarioTree N} {k r ℓ : ℕ}
  (P : MSILP N T k r ℓ) (agg : StageAggregation T)

/-- First-stage root and integer-transition constraints `\eqref{aggre:root}`--`\eqref{aggre:zphi}`
of the aggregated MSILP `(P^A)`. -/
def IsAggFirstStageFeasible (xRoot : Fin k → ℝ) (yRoot : Fin r → ℝ)
    (zA : agg.VarIdx → Fin ℓ → ℤ) : Prop :=
  P.IsRootFeasible xRoot yRoot (zA (agg.phi T.root)) ∧
    ∀ n, n ≠ T.root →
      P.IsNodeZFeasibleReal n (intVecToReal (zA (agg.phi (T.parent n))))
        (intVecToReal (zA (agg.phi n)))

/-- Definitional unfolding of `IsAggFirstStageFeasible`. -/
theorem isAggFirstStageFeasible_def (xRoot : Fin k → ℝ) (yRoot : Fin r → ℝ)
    (zA : agg.VarIdx → Fin ℓ → ℤ) :
    P.IsAggFirstStageFeasible agg xRoot yRoot zA ↔
      P.IsRootFeasible xRoot yRoot (zA (agg.phi T.root)) ∧
        ∀ n, n ≠ T.root →
          P.IsNodeZFeasibleReal n (intVecToReal (zA (agg.phi (T.parent n))))
            (intVecToReal (zA (agg.phi n))) := Iff.rfl

/-- Extensive-form feasibility of an aggregated policy `pol : AggMSILPPolicy N agg k r ℓ` for
`(P^A)`. -/
def IsAggExtensiveFeasible (pol : AggMSILPPolicy N agg k r ℓ) : Prop :=
  P.IsAggFirstStageFeasible agg (pol.x T.root) (pol.y T.root) pol.zA ∧
    ∀ n, n ≠ T.root →
      P.IsNodeContFeasible n (pol.x (T.parent n))
        (intVecToReal (pol.zA (agg.phi (T.parent n))))
        (intVecToReal (pol.zA (agg.phi n))) (pol.x n) (pol.y n)

/-- Definitional unfolding of `IsAggExtensiveFeasible`. -/
theorem isAggExtensiveFeasible_def (pol : AggMSILPPolicy N agg k r ℓ) :
    P.IsAggExtensiveFeasible agg pol ↔
      P.IsAggFirstStageFeasible agg (pol.x T.root) (pol.y T.root) pol.zA ∧
        ∀ n, n ≠ T.root →
          P.IsNodeContFeasible n (pol.x (T.parent n))
            (intVecToReal (pol.zA (agg.phi (T.parent n))))
            (intVecToReal (pol.zA (agg.phi n))) (pol.x n) (pol.y n) := Iff.rfl

/-- Extensive-form objective value of an aggregated policy `pol` for `(P^A)`. -/
def aggExtensiveObj (pol : AggMSILPPolicy N agg k r ℓ) : ℝ :=
  ∑ n : N, T.prob n * P.nodeStageCost n (pol.x n) (pol.y n) (pol.zA (agg.phi n))

/-- Definitional unfolding of `aggExtensiveObj`. -/
theorem aggExtensiveObj_def (pol : AggMSILPPolicy N agg k r ℓ) :
    P.aggExtensiveObj agg pol =
      ∑ n : N, T.prob n * P.nodeStageCost n (pol.x n) (pol.y n) (pol.zA (agg.phi n)) := rfl

/-- Optimal value of the extensive form `Ex` of the aggregated MSILP `(P^A)` in `EReal`. -/
noncomputable def aggExtensiveVal : EReal :=
  sInf { v : EReal | ∃ pol : AggMSILPPolicy N agg k r ℓ,
    P.IsAggExtensiveFeasible agg pol ∧ v = (P.aggExtensiveObj agg pol : EReal) }

/-- Definitional unfolding of `aggExtensiveVal`. -/
theorem aggExtensiveVal_def :
    P.aggExtensiveVal agg =
      sInf { v : EReal | ∃ pol : AggMSILPPolicy N agg k r ℓ,
        P.IsAggExtensiveFeasible agg pol ∧ v = (P.aggExtensiveObj agg pol : EReal) } := rfl

/-- Lifting an aggregated policy to `(P)` preserves feasibility exactly (`sec-modeling.tex`,
Section 2.5). -/
@[simp]
theorem isAggExtensiveFeasible_iff_toMSILPPolicy (pol : AggMSILPPolicy N agg k r ℓ) :
    P.IsAggExtensiveFeasible agg pol ↔ P.IsExtensiveFeasible pol.toMSILPPolicy := by
  simp only [isAggExtensiveFeasible_def, isAggFirstStageFeasible_def, isExtensiveFeasible_def,
    isNodeFeasible_def, AggMSILPPolicy.toMSILPPolicy_x, AggMSILPPolicy.toMSILPPolicy_y,
    AggMSILPPolicy.toMSILPPolicy_z]
  exact ⟨fun ⟨⟨hr, hz⟩, hc⟩ ↦ ⟨hr, fun n hn ↦ ⟨hz n hn, hc n hn⟩⟩,
    fun ⟨hr, h⟩ ↦ ⟨⟨hr, fun n hn ↦ (h n hn).1⟩, fun n hn ↦ (h n hn).2⟩⟩

/-- Lifting an aggregated policy to `(P)` preserves the expected objective value identically. -/
@[simp]
theorem aggExtensiveObj_eq_extensiveObj (pol : AggMSILPPolicy N agg k r ℓ) :
    P.aggExtensiveObj agg pol = P.extensiveObj pol.toMSILPPolicy := rfl

end AggregatedDefs

/-- Nested continuous-recourse cost-to-go value function
$Q^A_n(x_{a(n)}, z^A) \in [-\infty, +\infty]$ of the aggregated MSILP `(P^A)` at node `n`
(`sec-modeling.tex`, Section 2.5). -/
noncomputable def aggCostToGo {N : Type*} [Fintype N] [DecidableEq N] {T : ScenarioTree N}
    {k r ℓ : ℕ} (P : MSILP N T k r ℓ) (agg : StageAggregation T) (n : N)
    (xParent : Fin k → ℝ) (zAReal : agg.VarIdx → Fin ℓ → ℝ) : EReal :=
  sInf { v : EReal | ∃ (xNode : Fin k → ℝ) (yNode : Fin r → ℝ),
    P.IsNodeContFeasible n xParent (zAReal (agg.phi (T.parent n))) (zAReal (agg.phi n))
      xNode yNode ∧
    v = upperAdd (P.nodeContCost n xNode yNode : EReal)
      (upperSum (T.children n).attach (fun ⟨n', hn'⟩ ↦
        have : T.horizon - 1 - (T.stage n').val < T.horizon - 1 - (T.stage n).val := by
          have h1 := T.stage_of_mem_children hn'
          have h2 := T.stage_lt_horizon_of_mem_children hn'
          omega
        (T.transProb n n' : EReal) * P.aggCostToGo agg n' xNode zAReal)) }
termination_by T.horizon - 1 - (T.stage n).val

/-- Bellman recursion equation for `aggCostToGo`. -/
theorem aggCostToGo_def {N : Type*} [Fintype N] [DecidableEq N] {T : ScenarioTree N}
    {k r ℓ : ℕ} (P : MSILP N T k r ℓ) (agg : StageAggregation T) (n : N)
    (xParent : Fin k → ℝ) (zAReal : agg.VarIdx → Fin ℓ → ℝ) :
    P.aggCostToGo agg n xParent zAReal =
      sInf { v : EReal | ∃ (xNode : Fin k → ℝ) (yNode : Fin r → ℝ),
        P.IsNodeContFeasible n xParent (zAReal (agg.phi (T.parent n))) (zAReal (agg.phi n))
          xNode yNode ∧
        v = upperAdd (P.nodeContCost n xNode yNode : EReal)
          (upperSum (T.children n) (fun n' ↦
            (T.transProb n n' : EReal) * P.aggCostToGo agg n' xNode zAReal)) } := by
  rw [aggCostToGo]
  congr 1; ext v; simp only [Set.mem_ofPred_eq]
  refine exists₂_congr fun xNode yNode ↦ and_congr_right fun _ ↦ ?_
  rw [upperSum_attach (s := T.children n)
    (f := fun n' ↦ (T.transProb n n' : EReal) * P.aggCostToGo agg n' xNode zAReal)]

/-- Optimal root value $Q^A_{\mathsf{r}}$ of the nested aggregated MSILP `(P^A)`. -/
noncomputable def aggRootVal {N : Type*} [Fintype N] [DecidableEq N] {T : ScenarioTree N}
    {k r ℓ : ℕ} (P : MSILP N T k r ℓ) (agg : StageAggregation T) : EReal :=
  sInf { v : EReal | ∃ (xRoot : Fin k → ℝ) (yRoot : Fin r → ℝ) (zA : agg.VarIdx → Fin ℓ → ℤ),
    P.IsAggFirstStageFeasible agg xRoot yRoot zA ∧
    v = upperAdd
      ((∑ n : N, T.prob n * (P.c n ⬝ᵥ intVecToReal (zA (agg.phi n))) +
        P.nodeContCost T.root xRoot yRoot : ℝ) : EReal)
      (upperSum (T.children T.root) (fun n ↦
        (T.transProb T.root n : EReal) *
          P.aggCostToGo agg n xRoot (fun idx ↦ intVecToReal (zA idx)))) }

/-- Definitional unfolding of `aggRootVal`. -/
theorem aggRootVal_def {N : Type*} [Fintype N] [DecidableEq N] {T : ScenarioTree N}
    {k r ℓ : ℕ} (P : MSILP N T k r ℓ) (agg : StageAggregation T) :
    P.aggRootVal agg =
      sInf { v : EReal | ∃ (xRoot : Fin k → ℝ) (yRoot : Fin r → ℝ) (zA : agg.VarIdx → Fin ℓ → ℤ),
        P.IsAggFirstStageFeasible agg xRoot yRoot zA ∧
        v = upperAdd
          ((∑ n : N, T.prob n * (P.c n ⬝ᵥ intVecToReal (zA (agg.phi n))) +
            P.nodeContCost T.root xRoot yRoot : ℝ) : EReal)
          (upperSum (T.children T.root) (fun n ↦
            (T.transProb T.root n : EReal) *
              P.aggCostToGo agg n xRoot (fun idx ↦ intVecToReal (zA idx)))) } := rfl

section AggregatedTheorems

variable {N : Type*} [Fintype N] [DecidableEq N] {T : ScenarioTree N} {k r ℓ : ℕ}
  (P : MSILP N T k r ℓ) (agg : StageAggregation T)

/-- Exact identification of `aggCostToGo` with `partiallyExtendedCostToGo` evaluated at the
node-expanded trajectory `agg.expand zAReal`. -/
theorem aggCostToGo_eq_partiallyExtendedCostToGo (n : N) (xParent : Fin k → ℝ)
    (zAReal : agg.VarIdx → Fin ℓ → ℝ) :
    P.aggCostToGo agg n xParent zAReal =
      P.partiallyExtendedCostToGo n xParent (agg.expand zAReal) := by
  suffices ∀ d : ℕ, ∀ m : N, T.horizon - 1 - (T.stage m).val = d → ∀ xP : Fin k → ℝ,
      P.aggCostToGo agg m xP zAReal =
        P.partiallyExtendedCostToGo m xP (agg.expand zAReal) from
    this _ n rfl xParent
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro m hd xP
    rw [P.aggCostToGo_def, P.partiallyExtendedCostToGo_def]
    congr 1; ext v; simp only [Set.mem_ofPred_eq, StageAggregation.expand_apply]
    refine exists₂_congr fun xNode yNode ↦ and_congr_right fun _ ↦ ?_
    have hsum : upperSum (T.children m)
        (fun n' ↦ (T.transProb m n' : EReal) * P.aggCostToGo agg n' xNode zAReal) =
      upperSum (T.children m) (fun n' ↦ (T.transProb m n' : EReal) *
        P.partiallyExtendedCostToGo n' xNode (agg.expand zAReal)) := by
      refine upperSum_congr rfl fun n' hn' ↦ ?_
      have hlt : T.horizon - 1 - (T.stage n').val < d := by
        have h1 := T.stage_of_mem_children hn'
        have h2 := T.stage_lt_horizon_of_mem_children hn'
        omega
      rw [ih _ hlt n' rfl xNode]
    rw [hsum]

/-- Joint Jensen convexity of `aggCostToGo` in `(xParent, zAReal)` on `EReal`. -/
theorem aggCostToGo_jensen (n : N) {x₁ x₂ : Fin k → ℝ}
    {z₁ z₂ : agg.VarIdx → Fin ℓ → ℝ} {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) :
    P.aggCostToGo agg n (a • x₁ + b • x₂) (a • z₁ + b • z₂) ≤
      upperAdd ((a : EReal) * P.aggCostToGo agg n x₁ z₁)
        ((b : EReal) * P.aggCostToGo agg n x₂ z₂) := by
  have hexp : agg.expand (a • z₁ + b • z₂) = a • agg.expand z₁ + b • agg.expand z₂ := rfl
  rw [P.aggCostToGo_eq_partiallyExtendedCostToGo, P.aggCostToGo_eq_partiallyExtendedCostToGo,
    P.aggCostToGo_eq_partiallyExtendedCostToGo, hexp]
  exact P.partiallyExtendedCostToGo_jensen n ha hb hab

/-- Real-valued convexity (`ConvexOn ℝ`) of `(xParent, zAReal) ↦ (P.aggCostToGo agg n ...).toReal`
on any convex set where `aggCostToGo` is finite. -/
theorem convexOn_aggCostToGo (n : N)
    {S : Set ((Fin k → ℝ) × (agg.VarIdx → Fin ℓ → ℝ))} (hS : Convex ℝ S)
    (hfin : ∀ p ∈ S, P.aggCostToGo agg n p.1 p.2 ≠ ⊤ ∧ P.aggCostToGo agg n p.1 p.2 ≠ ⊥) :
    ConvexOn ℝ S (fun p ↦ (P.aggCostToGo agg n p.1 p.2).toReal) := by
  refine ⟨hS, fun p₁ hp₁ p₂ hp₂ a b ha hb hab ↦ ?_⟩
  rcases ha.eq_or_lt with rfl | ha_pos
  · have hb1 : b = 1 := by linarith
    subst hb1; simp
  · rcases hb.eq_or_lt with rfl | hb_pos
    · have ha1 : a = 1 := by linarith
      subst ha1; simp
    · have hp_mem : a • p₁ + b • p₂ ∈ S := hS hp₁ hp₂ ha hb hab
      obtain ⟨v₁, hv₁⟩ := EReal.canLift.prf _ (hfin p₁ hp₁)
      obtain ⟨v₂, hv₂⟩ := EReal.canLift.prf _ (hfin p₂ hp₂)
      obtain ⟨vc, hvc⟩ := EReal.canLift.prf _ (hfin (a • p₁ + b • p₂) hp_mem)
      have hj := P.aggCostToGo_jensen agg n (x₁ := p₁.1) (x₂ := p₂.1)
        (z₁ := p₁.2) (z₂ := p₂.2) ha_pos hb_pos hab
      have hp1 : (a • p₁ + b • p₂).1 = a • p₁.1 + b • p₂.1 := rfl
      have hp2 : (a • p₁ + b • p₂).2 = a • p₁.2 + b • p₂.2 := rfl
      rw [← hp1, ← hp2, ← hvc, ← hv₁, ← hv₂, ← EReal.coe_mul, ← EReal.coe_mul, upperAdd_coe,
        EReal.coe_le_coe_iff] at hj
      simpa only [← hvc, ← hv₁, ← hv₂, EReal.toReal_coe, smul_eq_mul] using hj

private def IsAggSubtreeContFeasible (n : N) (xParent : Fin k → ℝ)
    (zAReal : agg.VarIdx → Fin ℓ → ℝ) (x : N → Fin k → ℝ) (y : N → Fin r → ℝ) : Prop :=
  P.IsNodeContFeasible n xParent (zAReal (agg.phi (T.parent n))) (zAReal (agg.phi n))
      (x n) (y n) ∧
    ∀ m ∈ T.subtreeNodes n, m ≠ n →
      P.IsNodeContFeasible m (x (T.parent m)) (zAReal (agg.phi (T.parent m)))
        (zAReal (agg.phi m)) (x m) (y m)

private noncomputable def aggSubtreeContObj (n : N) (x : N → Fin k → ℝ)
    (y : N → Fin r → ℝ) : ℝ :=
  ∑ m ∈ T.subtreeNodes n, (T.prob m / T.prob n) * P.nodeContCost m (x m) (y m)

private theorem upperAdd_children_sInf_eq (m : N) (c0 : ℝ) (xM : Fin k → ℝ)
    (zAReal : agg.VarIdx → Fin ℓ → ℝ) (Q : N → EReal)
    (hQ : ∀ n' ∈ T.children m, Q n' =
      sInf (Real.toEReal '' { val : ℝ | ∃ (x : N → Fin k → ℝ) (y : N → Fin r → ℝ),
        P.IsAggSubtreeContFeasible agg n' xM zAReal x y ∧
          val = P.aggSubtreeContObj n' x y })) :
    upperAdd (c0 : EReal)
      (upperSum (T.children m) (fun n' ↦ (T.transProb m n' : EReal) * Q n')) =
    sInf { w : EReal | ∃ (famX : N → N → Fin k → ℝ) (famY : N → N → Fin r → ℝ),
      (∀ n' ∈ T.children m,
        P.IsAggSubtreeContFeasible agg n' xM zAReal (famX n') (famY n')) ∧
      w = ((c0 + ∑ n' ∈ T.children m, T.transProb m n' *
        P.aggSubtreeContObj n' (famX n') (famY n') : ℝ) : EReal) } := by
  classical
  let childSet (n' : N) : Set ℝ :=
    { val : ℝ | ∃ (x : N → Fin k → ℝ) (y : N → Fin r → ℝ),
      P.IsAggSubtreeContFeasible agg n' xM zAReal x y ∧
        val = T.transProb m n' * P.aggSubtreeContObj n' x y }
  have hch : ∀ n' ∈ T.children m,
      (T.transProb m n' : EReal) * Q n' = sInf (Real.toEReal '' childSet n') := fun n' hn' ↦ by
    rw [hQ n' hn', mul_sInf_coe_image_of_pos (T.transProb_pos m n')]
    congr 1; ext v; simp only [Set.mem_image, Set.mem_ofPred_eq, childSet]
    exact ⟨fun ⟨_, ⟨x, y, hp, rfl⟩, h⟩ ↦ ⟨_, ⟨x, y, hp, rfl⟩, h⟩,
      fun ⟨_, ⟨x, y, hp, rfl⟩, h⟩ ↦ ⟨_, ⟨x, y, hp, rfl⟩, h⟩⟩
  rw [upperSum_congr rfl hch, upperSum_sInf_coe_image, upperAdd_coe_left, coe_add_sInf]
  congr 1; ext w; simp only [Set.mem_image, Set.mem_ofPred_eq, childSet]
  constructor
  · rintro ⟨_, ⟨g, hg, rfl⟩, rfl⟩
    have hsel : ∀ n' : N, ∃ xy : (N → Fin k → ℝ) × (N → Fin r → ℝ), n' ∈ T.children m →
        P.IsAggSubtreeContFeasible agg n' xM zAReal xy.1 xy.2 ∧
          g n' = T.transProb m n' * P.aggSubtreeContObj n' xy.1 xy.2 := fun n' ↦
      if hn' : n' ∈ T.children m then
        let ⟨x, y, hp, heq⟩ := hg n' hn'; ⟨(x, y), fun _ ↦ ⟨hp, heq⟩⟩
      else ⟨(fun _ _ ↦ 0, fun _ _ ↦ 0), fun h ↦ (hn' h).elim⟩
    choose fam hfam using hsel
    refine ⟨fun n' ↦ (fam n').1, fun n' ↦ (fam n').2, fun n' hn' ↦ (hfam n' hn').1, ?_⟩
    rw [← EReal.coe_add]; congr 1; congr 1
    exact Finset.sum_congr rfl fun n' hn' ↦ (hfam n' hn').2
  · rintro ⟨famX, famY, hfam, rfl⟩
    refine ⟨_, ⟨fun n' ↦ T.transProb m n' * P.aggSubtreeContObj n' (famX n') (famY n'),
      fun n' hn' ↦ ⟨famX n', famY n', hfam n' hn', rfl⟩, rfl⟩, ?_⟩
    rw [← EReal.coe_add]

private theorem aggCostToGo_eq_sInf_subtree (n : N) (xParent : Fin k → ℝ)
    (zAReal : agg.VarIdx → Fin ℓ → ℝ) :
    P.aggCostToGo agg n xParent zAReal =
      sInf (Real.toEReal '' { val : ℝ | ∃ (x : N → Fin k → ℝ) (y : N → Fin r → ℝ),
        P.IsAggSubtreeContFeasible agg n xParent zAReal x y ∧
          val = P.aggSubtreeContObj n x y }) := by
  classical
  suffices ∀ d : ℕ, ∀ m : N, T.horizon - 1 - (T.stage m).val = d → ∀ xP : Fin k → ℝ,
      P.aggCostToGo agg m xP zAReal =
        sInf (Real.toEReal '' { val : ℝ | ∃ (x : N → Fin k → ℝ) (y : N → Fin r → ℝ),
          P.IsAggSubtreeContFeasible agg m xP zAReal x y ∧
            val = P.aggSubtreeContObj m x y }) from
    this _ n rfl xParent
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro m hd xP
    rw [P.aggCostToGo_def]
    have hstep (xM : Fin k → ℝ) (yM : Fin r → ℝ) :=
      P.upperAdd_children_sInf_eq agg m (P.nodeContCost m xM yM) xM zAReal
        (fun n' ↦ P.aggCostToGo agg n' xM zAReal) fun n' hn' ↦ by
          have h1 := T.stage_of_mem_children hn'
          have h2 := T.stage_lt_horizon_of_mem_children hn'
          exact ih _ (by omega) n' rfl xM
    have hset :
        { v : EReal | ∃ (xM : Fin k → ℝ) (yM : Fin r → ℝ),
          P.IsNodeContFeasible m xP (zAReal (agg.phi (T.parent m))) (zAReal (agg.phi m)) xM yM ∧
          v = upperAdd (P.nodeContCost m xM yM : EReal)
            (upperSum (T.children m) (fun n' ↦
              (T.transProb m n' : EReal) * P.aggCostToGo agg n' xM zAReal)) } =
        { v : EReal | ∃ xyM : (Fin k → ℝ) × (Fin r → ℝ),
          P.IsNodeContFeasible m xP (zAReal (agg.phi (T.parent m))) (zAReal (agg.phi m))
            xyM.1 xyM.2 ∧
          v = sInf { w : EReal | ∃ (famX : N → N → Fin k → ℝ) (famY : N → N → Fin r → ℝ),
            (∀ n' ∈ T.children m,
              P.IsAggSubtreeContFeasible agg n' xyM.1 zAReal (famX n') (famY n')) ∧
            w = ((P.nodeContCost m xyM.1 xyM.2 +
              ∑ n' ∈ T.children m, T.transProb m n' *
                P.aggSubtreeContObj n' (famX n') (famY n') : ℝ) : EReal) } } := by
      ext v; simp only [Set.mem_ofPred_eq, Prod.exists]
      exact exists₂_congr fun xM yM ↦ and_congr_right fun _ ↦
        ⟨fun h ↦ h.trans (hstep xM yM), fun h ↦ h.trans (hstep xM yM).symm⟩
    rw [hset, sInf_nested]
    congr 1; ext w; simp only [Set.mem_ofPred_eq, Set.mem_image, Prod.exists]
    constructor
    · rintro ⟨xM, yM, hb, famX, famY, hfam, rfl⟩
      let xG := T.glueSubtree m xM famX
      let yG := T.glueSubtree m yM famY
      refine ⟨P.aggSubtreeContObj m xG yG, ⟨xG, yG, ?_, rfl⟩, ?_⟩
      · refine ⟨by simpa [xG, yG, T.glueSubtree_self] using hb, fun u hu hum ↦ ?_⟩
        rw [T.subtreeNodes_eq_insert_biUnion_children, Finset.mem_insert,
          Finset.mem_biUnion] at hu
        rcases hu with rfl | ⟨n', hn', hun'⟩
        · exact (hum rfl).elim
        · rcases eq_or_ne u n' with rfl | hun''
          · obtain ⟨_, hpar⟩ := T.mem_children.mp hn'
            simpa [xG, yG, hpar, T.glueSubtree_self,
              T.glueSubtree_of_mem_child m _ _ hn' (T.self_mem_subtreeNodes u)] using
              (hfam u hn').1
          · have hpu := T.parent_mem_subtreeNodes_of_ne hun' hun''
            simpa [xG, yG, T.glueSubtree_of_mem_child m _ _ hn' hun',
              T.glueSubtree_of_mem_child m _ _ hn' hpu] using (hfam n' hn').2 u hun' hun''
      · congr 1; simp only [aggSubtreeContObj]
        rw [T.sum_subtreeNodes_prob_div m (fun u ↦ P.nodeContCost u (xG u) (yG u))]
        simp only [xG, yG, T.glueSubtree_self]; congr 1
        refine Finset.sum_congr rfl fun n' hn' ↦ ?_; congr 1
        refine (Finset.sum_congr rfl fun u hu ↦ ?_).symm
        rw [T.glueSubtree_of_mem_child m _ _ hn' hu, T.glueSubtree_of_mem_child m _ _ hn' hu]
    · rintro ⟨_, ⟨x, y, hxy, rfl⟩, rfl⟩
      refine ⟨x m, y m, hxy.1, fun _ ↦ x, fun _ ↦ y, fun n' hn' ↦ ?_, ?_⟩
      · obtain ⟨_, hpar⟩ := T.mem_children.mp hn'
        have hn'sub := T.subtreeNodes_subset_of_mem_children hn' (T.self_mem_subtreeNodes n')
        have hn'ne : n' ≠ m := fun h ↦ T.notMem_biUnion_children_subtreeNodes m
          (Finset.mem_biUnion.mpr ⟨n', hn', h ▸ T.self_mem_subtreeNodes n'⟩)
        refine ⟨by simpa [hpar] using hxy.2 n' hn'sub hn'ne, fun u hu _ ↦ ?_⟩
        have husub := T.subtreeNodes_subset_of_mem_children hn' hu
        have hum : u ≠ m := fun h ↦ T.notMem_biUnion_children_subtreeNodes m
          (Finset.mem_biUnion.mpr ⟨n', hn', h ▸ hu⟩)
        exact hxy.2 u husub hum
      · congr 1; exact T.sum_subtreeNodes_prob_div m (fun u ↦ P.nodeContCost u (x u) (y u))

/-- Bellman-extensive equivalence for the aggregated MSILP `(P^A)`: the nested root value
`P.aggRootVal agg` equals the extensive-form optimal value `P.aggExtensiveVal agg`. -/
theorem aggRootVal_eq_aggExtensiveVal : P.aggRootVal agg = P.aggExtensiveVal agg := by
  classical
  rw [P.aggRootVal_def, P.aggExtensiveVal_def]
  have hstep (xR : Fin k → ℝ) (yR : Fin r → ℝ) (zA : agg.VarIdx → Fin ℓ → ℤ) :=
    P.upperAdd_children_sInf_eq agg T.root
      (∑ n : N, T.prob n * (P.c n ⬝ᵥ intVecToReal (zA (agg.phi n))) +
        P.nodeContCost T.root xR yR) xR (fun idx ↦ intVecToReal (zA idx))
      (fun n ↦ P.aggCostToGo agg n xR (fun idx ↦ intVecToReal (zA idx)))
      (fun n _ ↦ P.aggCostToGo_eq_sInf_subtree agg n xR _)
  have hset :
      { v : EReal | ∃ (xR : Fin k → ℝ) (yR : Fin r → ℝ) (zA : agg.VarIdx → Fin ℓ → ℤ),
        P.IsAggFirstStageFeasible agg xR yR zA ∧
        v = upperAdd
          ((∑ n : N, T.prob n * (P.c n ⬝ᵥ intVecToReal (zA (agg.phi n))) +
            P.nodeContCost T.root xR yR : ℝ) : EReal)
          (upperSum (T.children T.root) (fun n ↦
            (T.transProb T.root n : EReal) *
              P.aggCostToGo agg n xR (fun idx ↦ intVecToReal (zA idx)))) } =
      { v : EReal | ∃ tup : (Fin k → ℝ) × (Fin r → ℝ) × (agg.VarIdx → Fin ℓ → ℤ),
        P.IsAggFirstStageFeasible agg tup.1 tup.2.1 tup.2.2 ∧
        v = sInf { w : EReal | ∃ (famX : N → N → Fin k → ℝ) (famY : N → N → Fin r → ℝ),
          (∀ n ∈ T.children T.root,
            P.IsAggSubtreeContFeasible agg n tup.1 (fun idx ↦ intVecToReal (tup.2.2 idx))
              (famX n) (famY n)) ∧
          w = (((∑ n : N, T.prob n * (P.c n ⬝ᵥ intVecToReal (tup.2.2 (agg.phi n))) +
              P.nodeContCost T.root tup.1 tup.2.1) +
            ∑ n ∈ T.children T.root, T.transProb T.root n *
              P.aggSubtreeContObj n (famX n) (famY n) : ℝ) : EReal) } } := by
    ext v; simp only [Set.mem_ofPred_eq, Prod.exists]
    exact exists₃_congr fun xR yR zA ↦ and_congr_right fun _ ↦
      ⟨fun h ↦ h.trans (hstep xR yR zA), fun h ↦ h.trans (hstep xR yR zA).symm⟩
  rw [hset, sInf_nested]
  congr 1; ext w; simp only [Set.mem_ofPred_eq, Prod.exists]
  constructor
  · rintro ⟨xR, yR, zA, ⟨hroot, hz⟩, famX, famY, hfam, rfl⟩
    let pol : AggMSILPPolicy N agg k r ℓ :=
      { x := T.glueSubtree T.root xR famX, y := T.glueSubtree T.root yR famY, zA := zA }
    refine ⟨pol, ⟨⟨by simpa [pol, T.glueSubtree_self] using hroot, hz⟩, fun m hm ↦ ?_⟩, ?_⟩
    · have hmem : m ∈ T.subtreeNodes T.root := by simp
      rw [T.subtreeNodes_eq_insert_biUnion_children, Finset.mem_insert,
        Finset.mem_biUnion] at hmem
      rcases hmem with rfl | ⟨n, hn, hmn⟩
      · exact (hm rfl).elim
      · rcases eq_or_ne m n with rfl | hmn'
        · obtain ⟨_, hpar⟩ := T.mem_children.mp hn
          simpa [pol, hpar, T.glueSubtree_self,
            T.glueSubtree_of_mem_child T.root _ _ hn (T.self_mem_subtreeNodes m)] using
            (hfam m hn).1
        · have hpm := T.parent_mem_subtreeNodes_of_ne hmn hmn'
          simpa [pol, T.glueSubtree_of_mem_child T.root _ _ hn hmn,
            T.glueSubtree_of_mem_child T.root _ _ hn hpm] using (hfam n hn).2 m hmn hmn'
    · congr 1
      have hcont := T.sum_subtreeNodes_prob_div T.root
        (fun m ↦ P.nodeContCost m (pol.x m) (pol.y m))
      rw [T.subtreeNodes_root, T.prob_root] at hcont
      simp only [div_one] at hcont
      have hsplit : P.aggExtensiveObj agg pol =
          ∑ m : N, T.prob m * (P.c m ⬝ᵥ intVecToReal (zA (agg.phi m))) +
            ∑ m : N, T.prob m * P.nodeContCost m (pol.x m) (pol.y m) := by
        simp only [aggExtensiveObj, nodeStageCost_def, mul_add, Finset.sum_add_distrib, pol]
      rw [hsplit, hcont, add_assoc]; congr 1; simp only [pol, T.glueSubtree_self]; congr 1
      refine Finset.sum_congr rfl fun n hn ↦ ?_; congr 1
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      rw [T.glueSubtree_of_mem_child T.root _ _ hn hm,
        T.glueSubtree_of_mem_child T.root _ _ hn hm]
  · rintro ⟨pol, ⟨hfs, hcont⟩, rfl⟩
    refine ⟨pol.x T.root, pol.y T.root, pol.zA, hfs, fun _ ↦ pol.x, fun _ ↦ pol.y,
      fun n hn ↦ ?_, ?_⟩
    · obtain ⟨hne, hpar⟩ := T.mem_children.mp hn
      refine ⟨by simpa [hpar] using hcont n hne, fun m hm _ ↦ hcont m ?_⟩
      intro hmr
      exact T.notMem_biUnion_children_subtreeNodes T.root
        (Finset.mem_biUnion.mpr ⟨n, hn, hmr ▸ hm⟩)
    · congr 1
      have hsum := T.sum_subtreeNodes_prob_div T.root
        (fun m ↦ P.nodeContCost m (pol.x m) (pol.y m))
      rw [T.subtreeNodes_root, T.prob_root] at hsum
      simp only [div_one] at hsum
      have hsplit : P.aggExtensiveObj agg pol =
          ∑ m : N, T.prob m * (P.c m ⬝ᵥ intVecToReal (pol.zA (agg.phi m))) +
            ∑ m : N, T.prob m * P.nodeContCost m (pol.x m) (pol.y m) := by
        simp only [aggExtensiveObj, nodeStageCost_def, mul_add, Finset.sum_add_distrib]
      rw [hsplit, hsum, add_assoc]; rfl

/-- Primal restriction bound: the extensive-form optimal value of `(P)` never exceeds the optimal
value of `(P^A)` (`sec-modeling.tex`, Section 2.5). -/
theorem extensiveVal_le_aggRootVal : P.extensiveVal ≤ P.aggRootVal agg := by
  rw [P.aggRootVal_eq_aggExtensiveVal, P.extensiveVal_def, P.aggExtensiveVal_def]
  refine le_sInf ?_
  rintro _ ⟨pol, hfeas, rfl⟩
  exact sInf_le ⟨pol.toMSILPPolicy, (P.isAggExtensiveFeasible_iff_toMSILPPolicy agg pol).mp hfeas,
    by simp⟩

/-- Primal restriction bound $Q_{\mathsf{r}} \le Q^A_{\mathsf{r}}$ between the nested MSILP `(P)`
and the aggregated MSILP `(P^A)`. -/
theorem nestedRootVal_le_aggRootVal : P.nestedRootVal ≤ P.aggRootVal agg := by
  rw [P.nestedRootVal_eq_extensiveVal]
  exact P.extensiveVal_le_aggRootVal agg

/-- Primal restriction bound $Q^R_{\mathsf{r}} \le Q^A_{\mathsf{r}}$ between the partially extended
formulation `(P^R)` and the aggregated MSILP `(P^A)`. -/
theorem partiallyExtendedRootVal_le_aggRootVal :
    P.partiallyExtendedRootVal ≤ P.aggRootVal agg := by
  rw [P.partiallyExtendedRootVal_eq_extensiveVal]
  exact P.extensiveVal_le_aggRootVal agg

/-- Refinement monotonicity: if `agg₁` refines `agg₂` (`agg₁.Refines agg₂`), then `(P^A)` under
`agg₁` achieves an optimal value at most that under `agg₂`. -/
theorem aggRootVal_mono_refines {agg₁ agg₂ : StageAggregation T} (h : agg₁.Refines agg₂) :
    P.aggRootVal agg₁ ≤ P.aggRootVal agg₂ := by
  rw [P.aggRootVal_eq_aggExtensiveVal agg₁, P.aggRootVal_eq_aggExtensiveVal agg₂,
    P.aggExtensiveVal_def, P.aggExtensiveVal_def]
  refine le_sInf ?_
  rintro _ ⟨pol₂, hfeas₂, rfl⟩
  let pol₁ : AggMSILPPolicy N agg₁ k r ℓ :=
    { x := pol₂.x, y := pol₂.y, zA := h.lift pol₂.zA }
  have hpol : pol₁.toMSILPPolicy = pol₂.toMSILPPolicy := by
    ext n <;> simp [pol₁]
  refine sInf_le ⟨pol₁, ?_, by simp [hpol]⟩
  rw [P.isAggExtensiveFeasible_iff_toMSILPPolicy, hpol,
    ← P.isAggExtensiveFeasible_iff_toMSILPPolicy]
  exact hfeas₂

/-- When the node-to-group mapping `agg.phi` is injective on `N`, `(P^A)` is equivalent to `(P)`:
$Q^A_{\mathsf{r}} = Q_{\mathsf{r}}$. -/
theorem aggRootVal_eq_nestedRootVal_of_injective (hinj : Function.Injective agg.phi) :
    P.aggRootVal agg = P.nestedRootVal := by
  apply le_antisymm
  · rw [P.aggRootVal_eq_aggExtensiveVal, P.nestedRootVal_eq_extensiveVal,
      P.aggExtensiveVal_def, P.extensiveVal_def]
    refine le_sInf ?_
    rintro _ ⟨pol, hfeas, rfl⟩
    classical
    let zA : agg.VarIdx → Fin ℓ → ℤ := fun idx ↦
      if h : ∃ n : N, agg.phi n = idx then pol.z h.choose else 0
    have hzA : ∀ n : N, zA (agg.phi n) = pol.z n := fun n ↦ by
      have hex : ∃ m : N, agg.phi m = agg.phi n := ⟨n, rfl⟩
      simp only [zA, hex, ↓reduceDIte]
      exact congrArg pol.z (hinj hex.choose_spec)
    let polA : AggMSILPPolicy N agg k r ℓ := ⟨pol.x, pol.y, zA⟩
    have hto : polA.toMSILPPolicy = pol := by ext n <;> simp [polA, hzA]
    refine sInf_le ⟨polA, ?_, by simp [hto]⟩
    rwa [P.isAggExtensiveFeasible_iff_toMSILPPolicy, hto]
  · exact P.nestedRootVal_le_aggRootVal agg

/-- When `agg.phi` is injective on `N`, `(P^A)` is equivalent to the partially extended
formulation `(P^R)`: $Q^A_{\mathsf{r}} = Q^R_{\mathsf{r}}$. -/
theorem aggRootVal_eq_partiallyExtendedRootVal_of_injective
    (hinj : Function.Injective agg.phi) :
    P.aggRootVal agg = P.partiallyExtendedRootVal := by
  rw [P.aggRootVal_eq_nestedRootVal_of_injective agg hinj,
    P.partiallyExtendedRootVal_eq_nestedRootVal]

end AggregatedTheorems

end MSILP

end Papers.arxiv_2207_14779
