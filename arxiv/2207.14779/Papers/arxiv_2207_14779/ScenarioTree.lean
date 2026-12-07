module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Margarita P. Castro, Merve Bodur, Yongjia
   Song, "Markov Chain-based Policies for Multi-stage Stochastic Integer Linear Programming with
   an Application to Disaster Relief Logistics", arXiv:2207.14779 (v2),
   https://arxiv.org/abs/2207.14779. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Logic.Equiv.Fin.Basic
public import Papers.arxiv_2207_14779.ExtendedRealInf
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Scenario Trees and Multi-Stage Stochastic Integer Linear Programs

This module formalizes Sections 2.1 and 2.3 of Castro, Bodur, and Song (`arXiv:2207.14779v2`)
under standard Lean axioms:

1. **Finite scenario trees** (`ScenarioTree`), stage partitions (`stageNodes`), children sets
   (`children`), conditional transition probabilities (`transProb`), stage-indexed ancestors
   (`ancAt`), root-to-node paths (`pathNodes`), and rooted subtrees (`subtreeNodes`).
2. **Multi-stage stochastic integer linear programs** (`MSILP`, `MSILPPolicy`), their nested
   Bellman formulation (`nestedCostToGo`, `nestedRootVal`), extensive form (`extensiveObj`,
   `extensiveVal`), partially extended formulation (`partiallyExtendedCostToGo`,
   `partiallyExtendedRootVal`), Bellman-extensive equivalence, reformulation validity, and joint
   convexity of the continuous-recourse cost-to-go functions.

## Main declarations

* `Papers.arxiv_2207_14779.ScenarioTree`: finite scenario tree with stage partition, parent map,
  and positive node probabilities summing to $1$ in every stage.
* `Papers.arxiv_2207_14779.MSILP`, `Papers.arxiv_2207_14779.MSILPPolicy`: generic multi-stage
  stochastic integer linear program with mixed-integer state variables and continuous local
  recourse variables, proved equivalent across extensive, nested Bellman, and partially extended
  formulations (`nestedRootVal_eq_extensiveVal`, `partiallyExtendedRootVal_eq_nestedRootVal`),
  with convex continuous-recourse value functions (`partiallyExtendedCostToGo_jensen`,
  `convexOn_partiallyExtendedCostToGo`).

## Source correspondence

* `\label{mod:scenarioTree}`,
  `\label{eq:st_all}` (`sec-modeling.tex`, Section 2.1 of `arXiv:2207.14779v2`): `ScenarioTree`,
  `MSILP`, `MSILP.IsRootFeasible`, `MSILP.IsNodeFeasible`, `MSILP.nestedCostToGo`,
  `MSILP.nestedRootVal`, `MSILP.extensiveVal`, and `MSILP.nestedRootVal_eq_extensiveVal`.
* `\label{mod:reformulation}` (`sec-modeling.tex`, Section 2.3 of `arXiv:2207.14779v2`):
  `MSILP.partiallyExtendedCostToGo`, `MSILP.partiallyExtendedRootVal`,
  `MSILP.partiallyExtendedRootVal_eq_nestedRootVal`, `MSILP.partiallyExtendedCostToGo_jensen`, and
  `MSILP.convexOn_partiallyExtendedCostToGo`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2207_14779

/-! ### 1. Finite Scenario Trees -/

/-- A finite scenario tree $\mathcal{T}$ on node set `N` over planning horizon
`{1, ..., horizon}` (indexed `0`-based by `Fin horizon`), with unique stage-$1$ root node `root`,
parent map `parent`, and strictly positive unconditional node probabilities `prob` satisfying flow
conservation across every non-terminal stage. -/
structure ScenarioTree (N : Type*) [Fintype N] [DecidableEq N] where
  /-- Number of stages $T \ge 1$ in the planning horizon. -/
  horizon : ℕ
  /-- Strict positivity of the planning horizon. -/
  horizon_pos : 0 < horizon
  /-- Unique root node $\mathsf{r}$ in the first stage. -/
  root : N
  /-- Zero-based stage index of each node (`0` represents stage $1$). -/
  stage : N → Fin horizon
  /-- Parent map $a : \mathcal{N} \to \mathcal{N}$ (fixed at `root`). -/
  parent : N → N
  /-- Unconditional probability $p_n$ that node $n$ occurs. -/
  prob : N → ℝ
  /-- The root node belongs to the initial stage. -/
  stage_root : stage root = ⟨0, horizon_pos⟩
  /-- The root node is the unique node in the initial stage $\mathcal{N}_1 = \{\mathsf{r}\}$. -/
  eq_root_of_stage_zero : ∀ n, stage n = ⟨0, horizon_pos⟩ → n = root
  /-- Convention fixing the parent of the root node to the root itself. -/
  parent_root : parent root = root
  /-- Every non-root node in stage $t > 1$ has its parent in stage $t - 1$. -/
  stage_parent : ∀ n, n ≠ root → (stage (parent n)).val + 1 = (stage n).val
  /-- Every node occurs with strictly positive probability $p_n > 0$. -/
  prob_pos : ∀ n, 0 < prob n
  /-- The root node occurs with probability $1$. -/
  prob_root : prob root = 1
  /-- Every non-terminal node's probability equals the sum of its children's probabilities. -/
  prob_eq_sum_children : ∀ n, (stage n).val + 1 < horizon →
    prob n = ∑ n' ∈ Finset.univ.filter (fun n' ↦ n' ≠ root ∧ parent n' = n), prob n'

namespace ScenarioTree

section Basic

variable {N : Type*} [Fintype N] [DecidableEq N] (T : ScenarioTree N)

@[simp]
theorem stage_root_val : (T.stage T.root).val = 0 := by rw [T.stage_root]

theorem stage_eq_zero_iff {n : N} : T.stage n = ⟨0, T.horizon_pos⟩ ↔ n = T.root :=
  ⟨T.eq_root_of_stage_zero n, fun h ↦ h ▸ T.stage_root⟩

theorem stage_val_eq_zero_iff {n : N} : (T.stage n).val = 0 ↔ n = T.root := by
  rw [← T.stage_eq_zero_iff, Fin.ext_iff]

theorem stage_pos_of_ne_root {n : N} (hn : n ≠ T.root) : 0 < (T.stage n).val :=
  Nat.pos_of_ne_zero (fun h0 ↦ hn (T.stage_val_eq_zero_iff.mp h0))

/-- Finite set $\mathcal{N}_t$ of nodes belonging to stage `t`. -/
def stageNodes (t : Fin T.horizon) : Finset N :=
  Finset.univ.filter (fun n ↦ T.stage n = t)

/-- Definitional unfolding of `stageNodes`. -/
theorem stageNodes_def (t : Fin T.horizon) :
    T.stageNodes t = Finset.univ.filter (fun n ↦ T.stage n = t) := rfl

@[simp, grind =]
theorem mem_stageNodes {t : Fin T.horizon} {n : N} : n ∈ T.stageNodes t ↔ T.stage n = t := by
  simp [stageNodes]

/-- The initial stage contains exclusively the root node: $\mathcal{N}_1 = \{\mathsf{r}\}$. -/
@[simp]
theorem stageNodes_zero : T.stageNodes ⟨0, T.horizon_pos⟩ = {T.root} := by
  ext n; simp [T.stage_eq_zero_iff]

/-- Distinct stages have disjoint node sets. -/
theorem pairwiseDisjoint_stageNodes :
    Set.PairwiseDisjoint (Finset.univ : Finset (Fin T.horizon)) T.stageNodes := by
  intro t₁ _ t₂ _ hne
  change Disjoint (T.stageNodes t₁) (T.stageNodes t₂)
  rw [Finset.disjoint_left]
  intro n h₁ h₂
  exact hne ((T.mem_stageNodes.mp h₁).symm.trans (T.mem_stageNodes.mp h₂))

/-- The stage node sets partition the full node set `Finset.univ`. -/
@[simp]
theorem biUnion_stageNodes :
    (Finset.univ : Finset (Fin T.horizon)).biUnion T.stageNodes = Finset.univ := by
  ext n; simp

/-- Summing a function over all nodes equals summing stage by stage. -/
theorem sum_stageNodes {β : Type*} [AddCommMonoid β] (f : N → β) :
    ∑ t : Fin T.horizon, ∑ n ∈ T.stageNodes t, f n = ∑ n : N, f n := by
  rw [← Finset.sum_biUnion T.pairwiseDisjoint_stageNodes, T.biUnion_stageNodes]

/-- Set $\mathcal{C}(n)$ of children of node `n`. -/
def children (n : N) : Finset N :=
  Finset.univ.filter (fun n' ↦ n' ≠ T.root ∧ T.parent n' = n)

/-- Definitional unfolding of `children`. -/
theorem children_def (n : N) :
    T.children n = Finset.univ.filter (fun n' ↦ n' ≠ T.root ∧ T.parent n' = n) := rfl

@[simp, grind =]
theorem mem_children {n n' : N} : n' ∈ T.children n ↔ n' ≠ T.root ∧ T.parent n' = n := by
  simp [children]

/-- Every child `n'` of `n` lies in stage `(T.stage n).val + 1`. -/
theorem stage_of_mem_children {n n' : N} (h : n' ∈ T.children n) :
    (T.stage n').val = (T.stage n).val + 1 := by
  obtain ⟨hne, hpar⟩ := T.mem_children.mp h
  have hst := T.stage_parent n' hne
  rw [hpar] at hst
  exact hst.symm

/-- If `n` has a child, then `n` lies in a non-terminal stage. -/
theorem stage_lt_horizon_of_mem_children {n n' : N} (h : n' ∈ T.children n) :
    (T.stage n).val + 1 < T.horizon := by
  rw [← T.stage_of_mem_children h]; exact (T.stage n').isLt

/-- Leaf (terminal-stage) nodes have no children: $\mathcal{C}(n) = \emptyset$. -/
theorem children_eq_empty_of_terminal {n : N} (h : (T.stage n).val + 1 = T.horizon) :
    T.children n = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro n' hn'
  have hlt := T.stage_lt_horizon_of_mem_children hn'
  omega

/-- Every non-terminal node has at least one child. -/
theorem children_nonempty_of_lt_horizon {n : N} (h : (T.stage n).val + 1 < T.horizon) :
    (T.children n).Nonempty := by
  by_contra hemp
  rw [Finset.not_nonempty_iff_eq_empty] at hemp
  have hprob : T.prob n = ∑ n' ∈ T.children n, T.prob n' := T.prob_eq_sum_children n h
  rw [hemp, Finset.sum_empty] at hprob
  exact (T.prob_pos n).ne' hprob

/-- Distinct nodes have disjoint children sets. -/
theorem pairwiseDisjoint_children (s : Finset N) :
    Set.PairwiseDisjoint (s : Set N) T.children := by
  intro n₁ _ n₂ _ hne
  change Disjoint (T.children n₁) (T.children n₂)
  rw [Finset.disjoint_left]
  intro n' h₁ h₂
  exact hne ((T.mem_children.mp h₁).2.symm.trans (T.mem_children.mp h₂).2)

/-- Each non-initial stage equals the disjoint union of children of the preceding stage. -/
theorem stageNodes_succ {k : ℕ} (hk : k + 1 < T.horizon) :
    T.stageNodes ⟨k + 1, hk⟩ =
      (T.stageNodes ⟨k, Nat.lt_of_succ_lt hk⟩).biUnion T.children := by
  ext n'
  simp only [mem_stageNodes, Finset.mem_biUnion, mem_children, Fin.ext_iff]
  constructor
  · intro hst
    have hne : n' ≠ T.root := fun hr ↦ by rw [hr, T.stage_root_val] at hst; omega
    have hpar := T.stage_parent n' hne
    exact ⟨T.parent n', by omega, hne, rfl⟩
  · rintro ⟨n, hnst, hne, rfl⟩
    have hpar := T.stage_parent n' hne
    omega

/-- Unconditional node probabilities sum to $1$ in every stage $t \in [T]$. -/
@[simp]
theorem sum_prob_stageNodes_eq_one (t : Fin T.horizon) :
    ∑ n ∈ T.stageNodes t, T.prob n = 1 := by
  obtain ⟨k, hk⟩ := t
  induction k with
  | zero => rw [T.stageNodes_zero, Finset.sum_singleton, T.prob_root]
  | succ k ih =>
    have hk' : k < T.horizon := Nat.lt_of_succ_lt hk
    rw [T.stageNodes_succ hk,
      Finset.sum_biUnion (T.pairwiseDisjoint_children (T.stageNodes ⟨k, hk'⟩))]
    have hcongr : ∀ n ∈ T.stageNodes ⟨k, hk'⟩,
        ∑ n' ∈ T.children n, T.prob n' = T.prob n := by
      intro n hn
      have hst : (T.stage n).val = k := congrArg Fin.val (T.mem_stageNodes.mp hn)
      exact (T.prob_eq_sum_children n (hst ▸ hk)).symm
    rw [Finset.sum_congr rfl hcongr]
    exact ih hk'

/-- Every stage of a scenario tree is nonempty. -/
theorem stageNodes_nonempty (t : Fin T.horizon) : (T.stageNodes t).Nonempty := by
  by_contra hemp
  have h1 := T.sum_prob_stageNodes_eq_one t
  rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.sum_empty] at h1
  exact zero_ne_one h1

/-- Conditional transition probability $\bar{p}_{nn'} := p_{n'} / p_n$. -/
noncomputable def transProb (n n' : N) : ℝ := T.prob n' / T.prob n

/-- Definitional unfolding of `transProb`. -/
theorem transProb_def (n n' : N) : T.transProb n n' = T.prob n' / T.prob n := rfl

@[simp, grind =]
theorem transProb_apply (n n' : N) : T.transProb n n' = T.prob n' / T.prob n := rfl

/-- Transition probabilities between any two nodes are strictly positive. -/
theorem transProb_pos (n n' : N) : 0 < T.transProb n n' :=
  div_pos (T.prob_pos n') (T.prob_pos n)

/-- Multiplying a parent probability by the conditional transition probability recovers the child
probability. -/
theorem prob_mul_transProb (n n' : N) : T.prob n * T.transProb n n' = T.prob n' :=
  mul_div_cancel₀ (T.prob n') (T.prob_pos n).ne'

/-- Transition probability from the root node equals the unconditional node probability. -/
theorem transProb_root (n' : N) : T.transProb T.root n' = T.prob n' := by
  simp [transProb, T.prob_root]

/-- Transition probabilities from a non-terminal node to its children sum to $1$. -/
theorem sum_transProb_children_eq_one {n : N} (h : (T.stage n).val + 1 < T.horizon) :
    ∑ n' ∈ T.children n, T.transProb n n' = 1 := by
  have hprob : ∑ n' ∈ T.children n, T.prob n' = T.prob n := (T.prob_eq_sum_children n h).symm
  simp only [transProb_apply, div_eq_mul_inv, ← Finset.sum_mul, hprob]
  exact mul_inv_cancel₀ (T.prob_pos n).ne'

private theorem stage_iterate_parent {n : N} :
    ∀ d : ℕ, d ≤ (T.stage n).val → (T.stage (T.parent^[d] n)).val = (T.stage n).val - d
  | 0, _ => by simp
  | d + 1, hd => by
    rw [Function.iterate_succ_apply']
    have ih := stage_iterate_parent d (Nat.le_of_succ_le hd)
    have hpos : 0 < (T.stage (T.parent^[d] n)).val := by omega
    have hne : T.parent^[d] n ≠ T.root := fun hr ↦ by rw [hr, T.stage_root_val] at hpos; omega
    have hpar := T.stage_parent (T.parent^[d] n) hne
    omega

/-- Ancestor of node `n` at zero-based stage `τ` (equal to `T.root` when `τ = 0` and `n` when
`τ = (T.stage n).val`). -/
def ancAt (n : N) (τ : ℕ) : N := T.parent^[((T.stage n).val - τ)] n

/-- Definitional unfolding of `ancAt`. -/
theorem ancAt_def (n : N) (τ : ℕ) : T.ancAt n τ = T.parent^[((T.stage n).val - τ)] n := rfl

/-- For `τ ≤ (T.stage n).val`, the ancestor `T.ancAt n τ` lies in stage `τ`. -/
theorem stage_ancAt {n : N} {τ : ℕ} (hτ : τ ≤ (T.stage n).val) :
    (T.stage (T.ancAt n τ)).val = τ := by
  rw [ancAt, T.stage_iterate_parent ((T.stage n).val - τ) (Nat.sub_le _ _)]; omega

/-- The stage-$0$ ancestor of every node is the root node. -/
@[simp]
theorem ancAt_zero_eq_root (n : N) : T.ancAt n 0 = T.root :=
  T.stage_val_eq_zero_iff.mp (T.stage_ancAt (Nat.zero_le _))

/-- The ancestor of `n` at its own stage is `n`. -/
@[simp]
theorem ancAt_stage_eq_self (n : N) : T.ancAt n (T.stage n).val = n := by simp [ancAt]

/-- For `n ≠ T.root` and `τ ≤ (T.stage (T.parent n)).val`, the stage-`τ` ancestor of `T.parent n`
agrees with that of `n`. -/
theorem ancAt_parent {n : N} (hn : n ≠ T.root) {τ : ℕ} (hτ : τ ≤ (T.stage (T.parent n)).val) :
    T.ancAt (T.parent n) τ = T.ancAt n τ := by
  have hpar := T.stage_parent n hn
  have hsub : (T.stage n).val - τ = ((T.stage (T.parent n)).val - τ) + 1 := by omega
  rw [ancAt, ancAt, hsub, Function.iterate_succ_apply]

/-- For `n ≠ T.root`, the ancestor of `n` one stage earlier is `T.parent n`. -/
@[simp]
theorem ancAt_pred_stage_eq_parent {n : N} (hn : n ≠ T.root) :
    T.ancAt n ((T.stage n).val - 1) = T.parent n := by
  have hpar := T.stage_parent n hn
  have h1 : (T.stage n).val - ((T.stage n).val - 1) = 1 := by omega
  simp [ancAt, h1]

/-- Transitivity of `ancAt` along `τ₁ ≤ τ₂ ≤ (T.stage n).val`. -/
theorem ancAt_ancAt {n : N} {τ₁ τ₂ : ℕ} (h₁₂ : τ₁ ≤ τ₂) (h₂ : τ₂ ≤ (T.stage n).val) :
    T.ancAt (T.ancAt n τ₂) τ₁ = T.ancAt n τ₁ := by
  rw [ancAt, T.stage_ancAt h₂, ancAt, ← Function.iterate_add_apply]; congr 1; omega

/-- Set $\mathcal{P}(n)$ of nodes on the unique path from `T.root` to `n` (inclusive). -/
def pathNodes (n : N) : Finset N :=
  (Finset.range ((T.stage n).val + 1)).image (T.ancAt n)

/-- Definitional unfolding of `pathNodes`. -/
theorem pathNodes_def (n : N) :
    T.pathNodes n = (Finset.range ((T.stage n).val + 1)).image (T.ancAt n) := rfl

@[simp, grind =]
theorem mem_pathNodes {n m : N} :
    m ∈ T.pathNodes n ↔ (T.stage m).val ≤ (T.stage n).val ∧ T.ancAt n (T.stage m).val = m := by
  simp only [pathNodes, Finset.mem_image, Finset.mem_range, Nat.lt_succ_iff]
  exact ⟨fun ⟨τ, hτ, h⟩ ↦ h ▸ ⟨by rw [T.stage_ancAt hτ]; exact hτ, by rw [T.stage_ancAt hτ]⟩,
    fun ⟨hle, hanc⟩ ↦ ⟨(T.stage m).val, hle, hanc⟩⟩

/-- Exact cardinality of the root-to-`n` path: $|\mathcal{P}(n)| = t(n)$. -/
@[simp]
theorem card_pathNodes (n : N) : (T.pathNodes n).card = (T.stage n).val + 1 := by
  rw [pathNodes, Finset.card_image_of_injOn]
  · simp
  · intro τ₁ h₁ τ₂ h₂ heq
    rw [Finset.mem_coe, Finset.mem_range, Nat.lt_succ_iff] at h₁ h₂
    have hst := congrArg (fun m ↦ (T.stage m).val) heq
    rwa [T.stage_ancAt h₁, T.stage_ancAt h₂] at hst

/-- The root node belongs to the root-to-`n` path of every node `n`. -/
theorem root_mem_pathNodes (n : N) : T.root ∈ T.pathNodes n := by
  rw [mem_pathNodes, T.stage_root_val]; exact ⟨Nat.zero_le _, T.ancAt_zero_eq_root n⟩

/-- Every node belongs to its own root-to-node path. -/
theorem self_mem_pathNodes (n : N) : n ∈ T.pathNodes n :=
  T.mem_pathNodes.mpr ⟨le_rfl, T.ancAt_stage_eq_self n⟩

@[simp]
theorem pathNodes_root : T.pathNodes T.root = {T.root} := by simp [pathNodes]

/-- For every non-root node `n`, `T.pathNodes (T.parent n) = T.pathNodes n \ {n}`. -/
theorem pathNodes_parent_eq_sdiff {n : N} (hn : n ≠ T.root) :
    T.pathNodes (T.parent n) = T.pathNodes n \ {n} := by
  have hpar := T.stage_parent n hn
  ext m
  simp only [Finset.mem_sdiff, Finset.mem_singleton, mem_pathNodes]
  constructor
  · rintro ⟨hle, hanc⟩
    exact ⟨⟨by omega, (T.ancAt_parent hn hle).symm.trans hanc⟩, fun hmn ↦ by subst hmn; omega⟩
  · rintro ⟨⟨hle, hanc⟩, hne⟩
    have hlt : (T.stage m).val < (T.stage n).val := hle.lt_of_ne fun heq ↦
      hne (by rw [← hanc, heq, T.ancAt_stage_eq_self])
    have hle' : (T.stage m).val ≤ (T.stage (T.parent n)).val := by omega
    exact ⟨hle', (T.ancAt_parent hn hle').trans hanc⟩

/-- Set $\mathcal{T}(n)$ of nodes in the subtree rooted at `n` (all descendants of `n`, including
`n` itself). -/
def subtreeNodes (n : N) : Finset N := Finset.univ.filter (fun m ↦ n ∈ T.pathNodes m)

/-- Definitional unfolding of `subtreeNodes`. -/
theorem subtreeNodes_def (n : N) :
    T.subtreeNodes n = Finset.univ.filter (fun m ↦ n ∈ T.pathNodes m) := rfl

@[simp, grind =]
theorem mem_subtreeNodes {n m : N} : m ∈ T.subtreeNodes n ↔ n ∈ T.pathNodes m := by
  simp [subtreeNodes]

/-- Every node belongs to the subtree rooted at itself. -/
theorem self_mem_subtreeNodes (n : N) : n ∈ T.subtreeNodes n := by simp

@[simp]
theorem subtreeNodes_root : T.subtreeNodes T.root = Finset.univ := by ext m; simp

/-- Decomposition of the subtree rooted at `n` into `n` and the subtrees of its children. -/
theorem subtreeNodes_eq_insert_biUnion_children (n : N) :
    T.subtreeNodes n = insert n ((T.children n).biUnion T.subtreeNodes) := by
  ext m
  simp only [mem_subtreeNodes, Finset.mem_insert, Finset.mem_biUnion, mem_children, mem_pathNodes]
  constructor
  · rintro ⟨hle, hanc⟩
    rcases hle.eq_or_lt with heq | hlt
    · left; rw [← hanc, heq, T.ancAt_stage_eq_self]
    · right
      let n' := T.ancAt m ((T.stage n).val + 1)
      have hle' : (T.stage n).val + 1 ≤ (T.stage m).val := hlt
      have hstn' : (T.stage n').val = (T.stage n).val + 1 := T.stage_ancAt hle'
      have hnen' : n' ≠ T.root := fun hr ↦ by rw [hr, T.stage_root_val] at hstn'; omega
      have hparn' : T.parent n' = n := by
        have hpred := T.ancAt_pred_stage_eq_parent hnen'
        have hsub : (T.stage n').val - 1 = (T.stage n).val := by omega
        rw [hsub] at hpred
        rw [← hpred, T.ancAt_ancAt (by omega) hle', hanc]
      exact ⟨n', ⟨hnen', hparn'⟩, hstn' ▸ hle', by rw [hstn']⟩
  · rintro (rfl | ⟨n', ⟨hnen', hparn'⟩, hle', hanc'⟩)
    · exact ⟨le_rfl, T.ancAt_stage_eq_self m⟩
    · have hstn' := T.stage_of_mem_children (T.mem_children.mpr ⟨hnen', hparn'⟩)
      refine ⟨by omega, ?_⟩
      have hpred := T.ancAt_pred_stage_eq_parent hnen'
      have hsub : (T.stage n').val - 1 = (T.stage n).val := by omega
      rw [hsub, hparn'] at hpred
      rw [← T.ancAt_ancAt (by omega : (T.stage n).val ≤ (T.stage n').val) hle', hanc', hpred]

/-- Node `n` does not belong to the subtree of any of its children. -/
theorem notMem_biUnion_children_subtreeNodes (n : N) :
    n ∉ (T.children n).biUnion T.subtreeNodes := by
  simp only [Finset.mem_biUnion, mem_children, mem_subtreeNodes, mem_pathNodes]
  rintro ⟨n', ⟨hnen', hparn'⟩, hle, _⟩
  have hstn' := T.stage_of_mem_children (T.mem_children.mpr ⟨hnen', hparn'⟩)
  omega

/-- Subtrees rooted at distinct children of `n` are pairwise disjoint. -/
theorem pairwiseDisjoint_children_subtreeNodes (n : N) :
    Set.PairwiseDisjoint (T.children n : Set N) T.subtreeNodes := by
  intro n₁ hn₁ n₂ hn₂ hne
  change Disjoint (T.subtreeNodes n₁) (T.subtreeNodes n₂)
  rw [Finset.disjoint_left]
  intro m hm₁ hm₂
  rw [mem_subtreeNodes, mem_pathNodes] at hm₁ hm₂
  have heq := (T.stage_of_mem_children hn₁).trans (T.stage_of_mem_children hn₂).symm
  exact hne (hm₁.2.symm.trans (heq ▸ hm₂.2))

theorem subtreeNodes_subset_of_mem_children {n n' : N} (hn' : n' ∈ T.children n) :
    T.subtreeNodes n' ⊆ T.subtreeNodes n := by
  intro m hm
  rw [T.subtreeNodes_eq_insert_biUnion_children]
  exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨n', hn', hm⟩)

theorem parent_mem_subtreeNodes_of_ne {n' m : N} (hm : m ∈ T.subtreeNodes n')
    (hne : m ≠ n') : T.parent m ∈ T.subtreeNodes n' := by
  rw [mem_subtreeNodes] at hm ⊢
  have hmne : m ≠ T.root := fun hr ↦ by
    rw [hr, pathNodes_root, Finset.mem_singleton] at hm
    exact hne (hr.trans hm.symm)
  rw [T.pathNodes_parent_eq_sdiff hmne, Finset.mem_sdiff, Finset.mem_singleton]
  exact ⟨hm, hne.symm⟩

theorem sum_subtreeNodes_prob_div (n : N) (w : N → ℝ) :
    ∑ m ∈ T.subtreeNodes n, (T.prob m / T.prob n) * w m =
      w n + ∑ n' ∈ T.children n, T.transProb n n' *
        ∑ m ∈ T.subtreeNodes n', (T.prob m / T.prob n') * w m := by
  rw [T.subtreeNodes_eq_insert_biUnion_children n,
    Finset.sum_insert (T.notMem_biUnion_children_subtreeNodes n),
    div_self (T.prob_pos n).ne', one_mul,
    Finset.sum_biUnion (T.pairwiseDisjoint_children_subtreeNodes n)]
  congr 1
  refine Finset.sum_congr rfl fun n' _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hpn : T.prob n ≠ 0 := (T.prob_pos n).ne'
  have hpn' : T.prob n' ≠ 0 := (T.prob_pos n').ne'
  simp only [transProb_apply]
  field_simp

/-- Combines a root value `valN` at `n` with child-subtree policies `fam n'` across disjoint child
subtrees of `n`. -/
noncomputable def glueSubtree {α : Type*} (n : N) (valN : α) (fam : N → N → α) (m : N) : α :=
  if m = n then valN
  else if h : ∃ n' ∈ T.children n, m ∈ T.subtreeNodes n' then fam h.choose m
  else valN

theorem glueSubtree_self {α : Type*} (n : N) (valN : α) (fam : N → N → α) :
    T.glueSubtree n valN fam n = valN := by simp [glueSubtree]

theorem glueSubtree_of_mem_child {α : Type*} (n : N) (valN : α) (fam : N → N → α)
    {n' m : N} (hn' : n' ∈ T.children n) (hm : m ∈ T.subtreeNodes n') :
    T.glueSubtree n valN fam m = fam n' m := by
  have hmn : m ≠ n := fun h ↦
    T.notMem_biUnion_children_subtreeNodes n (Finset.mem_biUnion.mpr ⟨n', hn', h ▸ hm⟩)
  have hex : ∃ c ∈ T.children n, m ∈ T.subtreeNodes c := ⟨n', hn', hm⟩
  simp only [glueSubtree, hmn, ↓reduceIte, hex, ↓reduceDIte]
  obtain ⟨hc, hmc⟩ := hex.choose_spec
  have heq : hex.choose = n' := by
    by_contra hne
    exact Finset.disjoint_left.mp (T.pairwiseDisjoint_children_subtreeNodes n hc hn' hne) hmc hm
  rw [heq]

end Basic

end ScenarioTree

/-! ### 2. MSILP Formulation `(P)`, Extensive Form, and Partially Extended Formulation `(P^R)` -/

/-- Canonical embedding of an integer decision vector `z : Fin ℓ → ℤ` into `Fin ℓ → ℝ`. -/
def intVecToReal {ℓ : ℕ} (z : Fin ℓ → ℤ) : Fin ℓ → ℝ := fun i ↦ (z i : ℝ)

/-- Definitional unfolding of `intVecToReal`. -/
theorem intVecToReal_def {ℓ : ℕ} (z : Fin ℓ → ℤ) : intVecToReal z = fun i ↦ (z i : ℝ) := rfl

@[simp, grind =]
theorem intVecToReal_apply {ℓ : ℕ} (z : Fin ℓ → ℤ) (i : Fin ℓ) :
    intVecToReal z i = (z i : ℝ) := rfl

/-- Multi-stage stochastic integer linear programming problem `(P)` over a finite scenario tree `T`,
with `k` continuous state variables $x_n \in \mathbb{R}^k$, `r` continuous local variables
$y_n \in \mathbb{R}^r$, and `ℓ` integer state variables $z_n \in \mathbb{Z}^\ell$ per node. -/
structure MSILP (N : Type*) [Fintype N] [DecidableEq N] (T : ScenarioTree N) (k r ℓ : ℕ) where
  /-- Number of pure integer-state constraints at each node. -/
  mZ : N → ℕ
  /-- Number of pure continuous-state constraints at each node. -/
  mX : N → ℕ
  /-- Number of state-and-local linking constraints at each node. -/
  mAll : N → ℕ
  /-- Integer-state objective cost vector $c_n \in \mathbb{R}^\ell$ at node $n$. -/
  c : N → Fin ℓ → ℝ
  /-- Continuous-state objective cost vector $d_n \in \mathbb{R}^k$ at node $n$. -/
  d : N → Fin k → ℝ
  /-- Continuous-local objective cost vector $h_n \in \mathbb{R}^r$ at node $n$. -/
  h : N → Fin r → ℝ
  /-- Current-stage integer-state constraint matrix $H_n$ at node $n$. -/
  H : ∀ n, Matrix (Fin (mZ n)) (Fin ℓ) ℝ
  /-- Parent-stage integer-state transition matrix $G_n$ at node $n$. -/
  G : ∀ n, Matrix (Fin (mZ n)) (Fin ℓ) ℝ
  /-- Integer-state right-hand side vector $g_n$ at node $n$. -/
  g : ∀ n, Fin (mZ n) → ℝ
  /-- Current-stage continuous-state constraint matrix $J_n$ at node $n$. -/
  J : ∀ n, Matrix (Fin (mX n)) (Fin k) ℝ
  /-- Parent-stage continuous-state transition matrix $F_n$ at node $n$. -/
  F : ∀ n, Matrix (Fin (mX n)) (Fin k) ℝ
  /-- Continuous-state right-hand side vector $f_n$ at node $n$. -/
  f : ∀ n, Fin (mX n) → ℝ
  /-- Current-stage continuous-state linking matrix $C_n$ at node $n$. -/
  C : ∀ n, Matrix (Fin (mAll n)) (Fin k) ℝ
  /-- Parent-stage continuous-state linking matrix $A_n$ at node $n$. -/
  A : ∀ n, Matrix (Fin (mAll n)) (Fin k) ℝ
  /-- Current-stage integer-state linking matrix $D_n$ at node $n$. -/
  D : ∀ n, Matrix (Fin (mAll n)) (Fin ℓ) ℝ
  /-- Parent-stage integer-state linking matrix $B_n$ at node $n$. -/
  B : ∀ n, Matrix (Fin (mAll n)) (Fin ℓ) ℝ
  /-- Local-variable linking matrix $E_n$ at node $n$. -/
  E : ∀ n, Matrix (Fin (mAll n)) (Fin r) ℝ
  /-- Linking constraint right-hand side vector $b_n$ at node $n$. -/
  b : ∀ n, Fin (mAll n) → ℝ

/-- Complete node-indexed MSILP decision policy $(x_n, y_n, z_n)_{n \in \mathcal{N}}$. -/
@[ext]
structure MSILPPolicy (N : Type*) (k r ℓ : ℕ) where
  /-- Continuous state decision vector $x_n \in \mathbb{R}^k$ at each node $n$. -/
  x : N → Fin k → ℝ
  /-- Continuous local decision vector $y_n \in \mathbb{R}^r$ at each node $n$. -/
  y : N → Fin r → ℝ
  /-- Integer state decision vector $z_n \in \mathbb{Z}^\ell$ at each node $n$. -/
  z : N → Fin ℓ → ℤ

namespace MSILP

section Formulations

variable {N : Type*} [Fintype N] [DecidableEq N] {T : ScenarioTree N} {k r ℓ : ℕ}
  (P : MSILP N T k r ℓ)

/-- Continuous-relaxation root feasibility $H_{\mathsf{r}} z_{\mathsf{r}} \ge g_{\mathsf{r}}$,
$J_{\mathsf{r}} x_{\mathsf{r}} \ge f_{\mathsf{r}}$, and
$C_{\mathsf{r}} x_{\mathsf{r}} + D_{\mathsf{r}} z_{\mathsf{r}} + E_{\mathsf{r}} y_{\mathsf{r}}
\ge b_{\mathsf{r}}$. -/
def IsRootFeasibleReal (xRoot : Fin k → ℝ) (yRoot : Fin r → ℝ) (zRoot : Fin ℓ → ℝ) : Prop :=
  P.g T.root ≤ P.H T.root *ᵥ zRoot ∧
    P.f T.root ≤ P.J T.root *ᵥ xRoot ∧
    P.b T.root ≤ P.C T.root *ᵥ xRoot + P.D T.root *ᵥ zRoot + P.E T.root *ᵥ yRoot

/-- Definitional unfolding of `IsRootFeasibleReal`. -/
theorem isRootFeasibleReal_def (xRoot : Fin k → ℝ) (yRoot : Fin r → ℝ) (zRoot : Fin ℓ → ℝ) :
    P.IsRootFeasibleReal xRoot yRoot zRoot ↔
      P.g T.root ≤ P.H T.root *ᵥ zRoot ∧
        P.f T.root ≤ P.J T.root *ᵥ xRoot ∧
        P.b T.root ≤ P.C T.root *ᵥ xRoot + P.D T.root *ᵥ zRoot + P.E T.root *ᵥ yRoot := Iff.rfl

/-- Root-stage mixed-integer feasibility constraints for `(P)`. -/
def IsRootFeasible (xRoot : Fin k → ℝ) (yRoot : Fin r → ℝ) (zRoot : Fin ℓ → ℤ) : Prop :=
  P.IsRootFeasibleReal xRoot yRoot (intVecToReal zRoot)

/-- Definitional unfolding of `IsRootFeasible`. -/
theorem isRootFeasible_def (xRoot : Fin k → ℝ) (yRoot : Fin r → ℝ) (zRoot : Fin ℓ → ℤ) :
    P.IsRootFeasible xRoot yRoot zRoot ↔
      P.IsRootFeasibleReal xRoot yRoot (intVecToReal zRoot) := Iff.rfl

/-- Non-root integer-state transition constraint $H_n z_n \ge G_n z_{a(n)} + g_n$ on real-cast
state vectors. -/
def IsNodeZFeasibleReal (n : N) (zParent zNode : Fin ℓ → ℝ) : Prop :=
  P.G n *ᵥ zParent + P.g n ≤ P.H n *ᵥ zNode

/-- Definitional unfolding of `IsNodeZFeasibleReal`. -/
theorem isNodeZFeasibleReal_def (n : N) (zParent zNode : Fin ℓ → ℝ) :
    P.IsNodeZFeasibleReal n zParent zNode ↔ P.G n *ᵥ zParent + P.g n ≤ P.H n *ᵥ zNode := Iff.rfl

/-- Non-root continuous-state and linking constraints $J_n x_n \ge F_n x_{a(n)} + f_n$ and
$C_n x_n + D_n z_n + E_n y_n \ge A_n x_{a(n)} + B_n z_{a(n)} + b_n$. -/
def IsNodeContFeasible (n : N) (xParent : Fin k → ℝ) (zParent zNode : Fin ℓ → ℝ)
    (xNode : Fin k → ℝ) (yNode : Fin r → ℝ) : Prop :=
  P.F n *ᵥ xParent + P.f n ≤ P.J n *ᵥ xNode ∧
    P.A n *ᵥ xParent + P.B n *ᵥ zParent + P.b n ≤
      P.C n *ᵥ xNode + P.D n *ᵥ zNode + P.E n *ᵥ yNode

/-- Definitional unfolding of `IsNodeContFeasible`. -/
theorem isNodeContFeasible_def (n : N) (xParent : Fin k → ℝ) (zParent zNode : Fin ℓ → ℝ)
    (xNode : Fin k → ℝ) (yNode : Fin r → ℝ) :
    P.IsNodeContFeasible n xParent zParent zNode xNode yNode ↔
      P.F n *ᵥ xParent + P.f n ≤ P.J n *ᵥ xNode ∧
        P.A n *ᵥ xParent + P.B n *ᵥ zParent + P.b n ≤
          P.C n *ᵥ xNode + P.D n *ᵥ zNode + P.E n *ᵥ yNode := Iff.rfl

/-- Complete non-root node feasibility constraints for `(P)`. -/
def IsNodeFeasible (n : N) (xParent : Fin k → ℝ) (zParent : Fin ℓ → ℤ)
    (xNode : Fin k → ℝ) (yNode : Fin r → ℝ) (zNode : Fin ℓ → ℤ) : Prop :=
  P.IsNodeZFeasibleReal n (intVecToReal zParent) (intVecToReal zNode) ∧
    P.IsNodeContFeasible n xParent (intVecToReal zParent) (intVecToReal zNode) xNode yNode

/-- Definitional unfolding of `IsNodeFeasible`. -/
theorem isNodeFeasible_def (n : N) (xParent : Fin k → ℝ) (zParent : Fin ℓ → ℤ)
    (xNode : Fin k → ℝ) (yNode : Fin r → ℝ) (zNode : Fin ℓ → ℤ) :
    P.IsNodeFeasible n xParent zParent xNode yNode zNode ↔
      P.IsNodeZFeasibleReal n (intVecToReal zParent) (intVecToReal zNode) ∧
        P.IsNodeContFeasible n xParent (intVecToReal zParent) (intVecToReal zNode)
          xNode yNode := Iff.rfl

/-- Continuous stage cost $d_n^\top x_n + h_n^\top y_n$ at node `n`. -/
def nodeContCost (n : N) (xNode : Fin k → ℝ) (yNode : Fin r → ℝ) : ℝ :=
  P.d n ⬝ᵥ xNode + P.h n ⬝ᵥ yNode

/-- Definitional unfolding of `nodeContCost`. -/
theorem nodeContCost_def (n : N) (xNode : Fin k → ℝ) (yNode : Fin r → ℝ) :
    P.nodeContCost n xNode yNode = P.d n ⬝ᵥ xNode + P.h n ⬝ᵥ yNode := rfl

/-- Total stage cost $c_n^\top z_n + d_n^\top x_n + h_n^\top y_n$ at node `n`. -/
def nodeStageCost (n : N) (xNode : Fin k → ℝ) (yNode : Fin r → ℝ) (zNode : Fin ℓ → ℤ) : ℝ :=
  P.c n ⬝ᵥ intVecToReal zNode + P.nodeContCost n xNode yNode

/-- Definitional unfolding of `nodeStageCost`. -/
theorem nodeStageCost_def (n : N) (xNode : Fin k → ℝ) (yNode : Fin r → ℝ) (zNode : Fin ℓ → ℤ) :
    P.nodeStageCost n xNode yNode zNode =
      P.c n ⬝ᵥ intVecToReal zNode + P.nodeContCost n xNode yNode := rfl

/-- Extensive-form feasibility of a full scenario-tree policy `pol` for `(P)`. -/
def IsExtensiveFeasible (pol : MSILPPolicy N k r ℓ) : Prop :=
  P.IsRootFeasible (pol.x T.root) (pol.y T.root) (pol.z T.root) ∧
    ∀ n, n ≠ T.root →
      P.IsNodeFeasible n (pol.x (T.parent n)) (pol.z (T.parent n)) (pol.x n) (pol.y n) (pol.z n)

/-- Definitional unfolding of `IsExtensiveFeasible`. -/
theorem isExtensiveFeasible_def (pol : MSILPPolicy N k r ℓ) :
    P.IsExtensiveFeasible pol ↔
      P.IsRootFeasible (pol.x T.root) (pol.y T.root) (pol.z T.root) ∧
        ∀ n, n ≠ T.root → P.IsNodeFeasible n (pol.x (T.parent n)) (pol.z (T.parent n))
          (pol.x n) (pol.y n) (pol.z n) := Iff.rfl

/-- Expected total cost $\sum_{n \in \mathcal{N}} p_n (c_n^\top z_n + d_n^\top x_n + h_n^\top y_n)$
of a policy `pol`. -/
def extensiveObj (pol : MSILPPolicy N k r ℓ) : ℝ :=
  ∑ n : N, T.prob n * P.nodeStageCost n (pol.x n) (pol.y n) (pol.z n)

/-- Definitional unfolding of `extensiveObj`. -/
theorem extensiveObj_def (pol : MSILPPolicy N k r ℓ) :
    P.extensiveObj pol = ∑ n : N, T.prob n * P.nodeStageCost n (pol.x n) (pol.y n) (pol.z n) := rfl

/-- Optimal value of the extensive form `Ex` of `(P)` in `EReal`. -/
noncomputable def extensiveVal : EReal :=
  sInf { v : EReal | ∃ pol : MSILPPolicy N k r ℓ,
    P.IsExtensiveFeasible pol ∧ v = (P.extensiveObj pol : EReal) }

/-- Definitional unfolding of `extensiveVal`. -/
theorem extensiveVal_def :
    P.extensiveVal = sInf { v : EReal | ∃ pol : MSILPPolicy N k r ℓ,
      P.IsExtensiveFeasible pol ∧ v = (P.extensiveObj pol : EReal) } := rfl

end Formulations

/-- Nested Bellman cost-to-go value function $Q_n(x_{a(n)}, z_{a(n)}) \in [-\infty, +\infty]$ of
formulation `(P)` at node `n`. -/
noncomputable def nestedCostToGo {N : Type*} [Fintype N] [DecidableEq N] {T : ScenarioTree N}
    {k r ℓ : ℕ} (P : MSILP N T k r ℓ) (n : N) (xParent : Fin k → ℝ)
    (zParent : Fin ℓ → ℤ) : EReal :=
  sInf { v : EReal | ∃ (xNode : Fin k → ℝ) (yNode : Fin r → ℝ) (zNode : Fin ℓ → ℤ),
    P.IsNodeFeasible n xParent zParent xNode yNode zNode ∧
    v = upperAdd (P.nodeStageCost n xNode yNode zNode : EReal)
      (upperSum (T.children n).attach (fun ⟨n', hn'⟩ ↦
        have : T.horizon - 1 - (T.stage n').val < T.horizon - 1 - (T.stage n).val := by
          have h1 := T.stage_of_mem_children hn'
          have h2 := T.stage_lt_horizon_of_mem_children hn'
          omega
        (T.transProb n n' : EReal) * P.nestedCostToGo n' xNode zNode)) }
termination_by T.horizon - 1 - (T.stage n).val

/-- Bellman recursion equation for `nestedCostToGo`. -/
theorem nestedCostToGo_def {N : Type*} [Fintype N] [DecidableEq N] {T : ScenarioTree N}
    {k r ℓ : ℕ} (P : MSILP N T k r ℓ) (n : N) (xParent : Fin k → ℝ) (zParent : Fin ℓ → ℤ) :
    P.nestedCostToGo n xParent zParent =
      sInf { v : EReal | ∃ (xNode : Fin k → ℝ) (yNode : Fin r → ℝ) (zNode : Fin ℓ → ℤ),
        P.IsNodeFeasible n xParent zParent xNode yNode zNode ∧
        v = upperAdd (P.nodeStageCost n xNode yNode zNode : EReal)
          (upperSum (T.children n) (fun n' ↦
            (T.transProb n n' : EReal) * P.nestedCostToGo n' xNode zNode)) } := by
  rw [nestedCostToGo]
  congr 1; ext v; simp only [Set.mem_ofPred_eq]
  refine exists₃_congr fun xNode yNode zNode ↦ and_congr_right fun _ ↦ ?_
  rw [upperSum_attach (s := T.children n)
    (f := fun n' ↦ (T.transProb n n' : EReal) * P.nestedCostToGo n' xNode zNode)]

/-- Optimal root value $Q_{\mathsf{r}}$ of the nested MSILP formulation `(P)`. -/
noncomputable def nestedRootVal {N : Type*} [Fintype N] [DecidableEq N] {T : ScenarioTree N}
    {k r ℓ : ℕ} (P : MSILP N T k r ℓ) : EReal :=
  sInf { v : EReal | ∃ (xRoot : Fin k → ℝ) (yRoot : Fin r → ℝ) (zRoot : Fin ℓ → ℤ),
    P.IsRootFeasible xRoot yRoot zRoot ∧
    v = upperAdd (P.nodeStageCost T.root xRoot yRoot zRoot : EReal)
      (upperSum (T.children T.root) (fun n ↦
        (T.transProb T.root n : EReal) * P.nestedCostToGo n xRoot zRoot)) }

/-- Definitional unfolding of `nestedRootVal`. -/
theorem nestedRootVal_def {N : Type*} [Fintype N] [DecidableEq N] {T : ScenarioTree N}
    {k r ℓ : ℕ} (P : MSILP N T k r ℓ) :
    P.nestedRootVal =
      sInf { v : EReal | ∃ (xRoot : Fin k → ℝ) (yRoot : Fin r → ℝ) (zRoot : Fin ℓ → ℤ),
        P.IsRootFeasible xRoot yRoot zRoot ∧
        v = upperAdd (P.nodeStageCost T.root xRoot yRoot zRoot : EReal)
          (upperSum (T.children T.root) (fun n ↦
            (T.transProb T.root n : EReal) * P.nestedCostToGo n xRoot zRoot)) } := rfl

/-- Partially extended continuous-recourse cost-to-go function $Q^R_n(x_{a(n)}, z)$ of formulation
`(P^R)`, parameterized over real-valued integer-state trajectories `zReal : N → Fin ℓ → ℝ`. -/
noncomputable def partiallyExtendedCostToGo {N : Type*} [Fintype N] [DecidableEq N]
    {T : ScenarioTree N} {k r ℓ : ℕ} (P : MSILP N T k r ℓ) (n : N) (xParent : Fin k → ℝ)
    (zReal : N → Fin ℓ → ℝ) : EReal :=
  sInf { v : EReal | ∃ (xNode : Fin k → ℝ) (yNode : Fin r → ℝ),
    P.IsNodeContFeasible n xParent (zReal (T.parent n)) (zReal n) xNode yNode ∧
    v = upperAdd (P.nodeContCost n xNode yNode : EReal)
      (upperSum (T.children n).attach (fun ⟨n', hn'⟩ ↦
        have : T.horizon - 1 - (T.stage n').val < T.horizon - 1 - (T.stage n).val := by
          have h1 := T.stage_of_mem_children hn'
          have h2 := T.stage_lt_horizon_of_mem_children hn'
          omega
        (T.transProb n n' : EReal) * P.partiallyExtendedCostToGo n' xNode zReal)) }
termination_by T.horizon - 1 - (T.stage n).val

/-- Bellman recursion equation for `partiallyExtendedCostToGo`. -/
theorem partiallyExtendedCostToGo_def {N : Type*} [Fintype N] [DecidableEq N]
    {T : ScenarioTree N} {k r ℓ : ℕ} (P : MSILP N T k r ℓ) (n : N) (xParent : Fin k → ℝ)
    (zReal : N → Fin ℓ → ℝ) :
    P.partiallyExtendedCostToGo n xParent zReal =
      sInf { v : EReal | ∃ (xNode : Fin k → ℝ) (yNode : Fin r → ℝ),
        P.IsNodeContFeasible n xParent (zReal (T.parent n)) (zReal n) xNode yNode ∧
        v = upperAdd (P.nodeContCost n xNode yNode : EReal)
          (upperSum (T.children n) (fun n' ↦
            (T.transProb n n' : EReal) * P.partiallyExtendedCostToGo n' xNode zReal)) } := by
  rw [partiallyExtendedCostToGo]
  congr 1; ext v; simp only [Set.mem_ofPred_eq]
  refine exists₂_congr fun xNode yNode ↦ and_congr_right fun _ ↦ ?_
  rw [upperSum_attach (s := T.children n)
    (f := fun n' ↦ (T.transProb n n' : EReal) * P.partiallyExtendedCostToGo n' xNode zReal)]

/-- Optimal root value $Q^R_{\mathsf{r}}$ of the partially extended formulation `(P^R)`. -/
noncomputable def partiallyExtendedRootVal {N : Type*} [Fintype N] [DecidableEq N]
    {T : ScenarioTree N} {k r ℓ : ℕ} (P : MSILP N T k r ℓ) : EReal :=
  sInf { v : EReal | ∃ (xRoot : Fin k → ℝ) (yRoot : Fin r → ℝ) (z : N → Fin ℓ → ℤ),
    P.IsRootFeasible xRoot yRoot (z T.root) ∧
    (∀ n, n ≠ T.root →
      P.IsNodeZFeasibleReal n (intVecToReal (z (T.parent n))) (intVecToReal (z n))) ∧
    v = upperAdd
      ((∑ n : N, T.prob n * (P.c n ⬝ᵥ intVecToReal (z n)) +
        P.nodeContCost T.root xRoot yRoot : ℝ) : EReal)
      (upperSum (T.children T.root) (fun n ↦
        (T.transProb T.root n : EReal) *
          P.partiallyExtendedCostToGo n xRoot (fun m ↦ intVecToReal (z m)))) }

/-- Definitional unfolding of `partiallyExtendedRootVal`. -/
theorem partiallyExtendedRootVal_def {N : Type*} [Fintype N] [DecidableEq N]
    {T : ScenarioTree N} {k r ℓ : ℕ} (P : MSILP N T k r ℓ) :
    P.partiallyExtendedRootVal =
      sInf { v : EReal | ∃ (xRoot : Fin k → ℝ) (yRoot : Fin r → ℝ) (z : N → Fin ℓ → ℤ),
        P.IsRootFeasible xRoot yRoot (z T.root) ∧
        (∀ n, n ≠ T.root →
          P.IsNodeZFeasibleReal n (intVecToReal (z (T.parent n))) (intVecToReal (z n))) ∧
        v = upperAdd
          ((∑ n : N, T.prob n * (P.c n ⬝ᵥ intVecToReal (z n)) +
            P.nodeContCost T.root xRoot yRoot : ℝ) : EReal)
          (upperSum (T.children T.root) (fun n ↦
            (T.transProb T.root n : EReal) *
              P.partiallyExtendedCostToGo n xRoot (fun m ↦ intVecToReal (z m)))) } := rfl

section BellmanHelpers

private theorem bellman_equiv_gen {N : Type*} [Fintype N] [DecidableEq N] {T : ScenarioTree N}
    {α β Pol : Type*} [Nonempty Pol]
    (Q : N → α → EReal)
    (FeasNode : N → α → β → Prop) (stageCost : N → β → ℝ) (nextState : β → α)
    (hrec : ∀ n a, Q n a = sInf { v : EReal | ∃ b : β, FeasNode n a b ∧
      v = upperAdd (stageCost n b : EReal)
        (upperSum (T.children n) (fun n' ↦ (T.transProb n n' : EReal) * Q n' (nextState b))) })
    (evalPol : Pol → N → β) (glue : N → β → (N → Pol) → Pol)
    (hglue_self : ∀ n b fam, evalPol (glue n b fam) n = b)
    (hglue_child : ∀ n b fam n' m, n' ∈ T.children n → m ∈ T.subtreeNodes n' →
      evalPol (glue n b fam) m = evalPol (fam n') m)
    (FeasFull : N → α → Pol → Prop)
    (hfeas_node : ∀ n a pol, FeasFull n a pol → FeasNode n a (evalPol pol n))
    (hfeas_child : ∀ n a pol n', n' ∈ T.children n →
      FeasFull n a pol → FeasFull n' (nextState (evalPol pol n)) pol)
    (hfeas_glue : ∀ n a b fam, FeasNode n a b →
      (∀ n' ∈ T.children n, FeasFull n' (nextState b) (fam n')) →
      FeasFull n a (glue n b fam)) :
    ∀ d : ℕ, ∀ n : N, T.horizon - 1 - (T.stage n).val = d → ∀ a : α,
      Q n a = sInf (Real.toEReal '' { val : ℝ | ∃ pol : Pol, FeasFull n a pol ∧
        val = ∑ m ∈ T.subtreeNodes n, (T.prob m / T.prob n) * stageCost m (evalPol pol m) }) := by
  classical
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro n hd a
    rw [hrec n a]
    let obj (m : N) (pol : Pol) : ℝ :=
      ∑ u ∈ T.subtreeNodes m, (T.prob u / T.prob m) * stageCost u (evalPol pol u)
    let childSet (b : β) (n' : N) : Set ℝ :=
      { val : ℝ | ∃ pol : Pol, FeasFull n' (nextState b) pol ∧ val = T.transProb n n' * obj n' pol }
    have hchild : ∀ (b : β) (n' : N), n' ∈ T.children n →
        (T.transProb n n' : EReal) * Q n' (nextState b) =
          sInf (Real.toEReal '' childSet b n') := by
      intro b n' hn'
      have hlt : T.horizon - 1 - (T.stage n').val < d := by
        have h1 := T.stage_of_mem_children hn'
        have h2 := T.stage_lt_horizon_of_mem_children hn'
        omega
      rw [ih _ hlt n' rfl (nextState b), mul_sInf_coe_image_of_pos (T.transProb_pos n n')]
      congr 1; ext v; simp only [Set.mem_image, Set.mem_ofPred_eq, childSet, obj]
      exact ⟨fun ⟨_, ⟨pol, hp, rfl⟩, h⟩ ↦ ⟨_, ⟨pol, hp, rfl⟩, h⟩,
        fun ⟨_, ⟨pol, hp, rfl⟩, h⟩ ↦ ⟨_, ⟨pol, hp, rfl⟩, h⟩⟩
    have hstep : ∀ b : β,
        upperAdd (stageCost n b : EReal)
          (upperSum (T.children n) (fun n' ↦ (T.transProb n n' : EReal) * Q n' (nextState b))) =
        sInf { w : EReal | ∃ fam : N → Pol,
          (∀ n' ∈ T.children n, FeasFull n' (nextState b) (fam n')) ∧
          w = ((stageCost n b + ∑ n' ∈ T.children n, T.transProb n n' * obj n' (fam n') : ℝ) :
            EReal) } := by
      intro b
      rw [upperSum_congr rfl (fun n' hn' ↦ hchild b n' hn'),
        upperSum_sInf_coe_image, upperAdd_coe_left, coe_add_sInf]
      congr 1; ext w; simp only [Set.mem_image, Set.mem_ofPred_eq, childSet]
      constructor
      · rintro ⟨_, ⟨g, hg, rfl⟩, rfl⟩
        have hch : ∀ n' : N, ∃ pol : Pol, n' ∈ T.children n →
            FeasFull n' (nextState b) pol ∧ g n' = T.transProb n n' * obj n' pol := fun n' ↦
          if hn' : n' ∈ T.children n then let ⟨pol, hp, heq⟩ := hg n' hn'; ⟨pol, fun _ ↦ ⟨hp, heq⟩⟩
          else ⟨Classical.arbitrary Pol, fun h ↦ (hn' h).elim⟩
        choose fam hfam using hch
        refine ⟨fam, fun n' hn' ↦ (hfam n' hn').1, ?_⟩
        rw [← EReal.coe_add]; congr 1; congr 1
        exact Finset.sum_congr rfl fun n' hn' ↦ (hfam n' hn').2
      · rintro ⟨fam, hfam, rfl⟩
        refine ⟨_, ⟨fun n' ↦ T.transProb n n' * obj n' (fam n'),
          fun n' hn' ↦ ⟨fam n', hfam n' hn', rfl⟩, rfl⟩, ?_⟩
        rw [← EReal.coe_add]
    have hset :
        { v : EReal | ∃ b : β, FeasNode n a b ∧ v = upperAdd (stageCost n b : EReal)
          (upperSum (T.children n) (fun n' ↦ (T.transProb n n' : EReal) * Q n' (nextState b))) } =
        { v : EReal | ∃ b : β, FeasNode n a b ∧
          v = sInf { w : EReal | ∃ fam : N → Pol,
            (∀ n' ∈ T.children n, FeasFull n' (nextState b) (fam n')) ∧
            w = ((stageCost n b +
              ∑ n' ∈ T.children n, T.transProb n n' * obj n' (fam n') : ℝ) : EReal) } } := by
      ext v; simp only [Set.mem_ofPred_eq]
      exact exists_congr fun b ↦ and_congr_right fun _ ↦
        ⟨fun h ↦ h.trans (hstep b), fun h ↦ h.trans (hstep b).symm⟩
    rw [hset, sInf_nested]
    congr 1; ext w; simp only [Set.mem_ofPred_eq, Set.mem_image]
    constructor
    · rintro ⟨b, hb, fam, hfam, rfl⟩
      let pol := glue n b fam
      refine ⟨obj n pol, ⟨pol, hfeas_glue n a b fam hb hfam, rfl⟩, ?_⟩
      congr 1
      have hobj : obj n pol =
          ∑ u ∈ T.subtreeNodes n, (T.prob u / T.prob n) * stageCost u (evalPol pol u) := rfl
      rw [hobj, T.sum_subtreeNodes_prob_div n (fun u ↦ stageCost u (evalPol pol u)), hglue_self]
      congr 1
      refine Finset.sum_congr rfl fun n' hn' ↦ ?_
      congr 1
      refine (Finset.sum_congr rfl fun m hm ↦ ?_).symm
      rw [hglue_child n b fam n' m hn' hm]
    · rintro ⟨_, ⟨pol, hpol, rfl⟩, rfl⟩
      refine ⟨evalPol pol n, hfeas_node n a pol hpol, fun _ ↦ pol,
        fun n' hn' ↦ hfeas_child n a pol n' hn' hpol, ?_⟩
      congr 1
      exact T.sum_subtreeNodes_prob_div n (fun u ↦ stageCost u (evalPol pol u))

private theorem bellman_root_equiv_gen {N : Type*} [Fintype N] [DecidableEq N] {T : ScenarioTree N}
    {α β Pol RootData : Type*} [Nonempty Pol]
    (Q : N → α → EReal)
    (FeasFull : N → α → Pol → Prop) (stageCost : N → β → ℝ)
    (evalPol : Pol → N → β)
    (hQ : ∀ n a, Q n a = sInf (Real.toEReal '' { val : ℝ | ∃ pol : Pol, FeasFull n a pol ∧
      val = ∑ m ∈ T.subtreeNodes n, (T.prob m / T.prob n) * stageCost m (evalPol pol m) }))
    (bState : β → α) (FeasRoot : RootData → Prop)
    (rootBase : RootData → β) (rootCost : RootData → ℝ)
    (glueRoot : RootData → (N → Pol) → Pol)
    (extractRoot : Pol → RootData) (FullFeas : Pol → Prop) (fullObj : Pol → ℝ)
    (hfull_extract : ∀ pol, FullFeas pol → FeasRoot (extractRoot pol))
    (hfull_base : ∀ pol, evalPol pol T.root = rootBase (extractRoot pol))
    (hfull_child : ∀ pol n, n ∈ T.children T.root →
      FullFeas pol → FeasFull n (bState (evalPol pol T.root)) pol)
    (hfull_glue : ∀ rd fam, FeasRoot rd →
      (∀ n ∈ T.children T.root, FeasFull n (bState (rootBase rd)) (fam n)) →
      FullFeas (glueRoot rd fam))
    (hobj_eq_root : ∀ rd fam, fullObj (glueRoot rd fam) =
      rootCost rd + ∑ n ∈ T.children T.root, T.prob n *
        ∑ m ∈ T.subtreeNodes n, (T.prob m / T.prob n) * stageCost m (evalPol (fam n) m))
    (hobj_eq_pol : ∀ pol, fullObj pol =
      rootCost (extractRoot pol) + ∑ n ∈ T.children T.root, T.prob n *
        ∑ m ∈ T.subtreeNodes n, (T.prob m / T.prob n) * stageCost m (evalPol pol m)) :
    sInf { v : EReal | ∃ rd : RootData, FeasRoot rd ∧
      v = upperAdd (rootCost rd : EReal) (upperSum (T.children T.root)
        (fun n ↦ (T.transProb T.root n : EReal) * Q n (bState (rootBase rd)))) } =
    sInf { v : EReal | ∃ pol : Pol, FullFeas pol ∧ v = (fullObj pol : EReal) } := by
  classical
  let obj (m : N) (pol : Pol) : ℝ :=
    ∑ u ∈ T.subtreeNodes m, (T.prob u / T.prob m) * stageCost u (evalPol pol u)
  let childSet (rd : RootData) (n : N) : Set ℝ :=
    { val : ℝ | ∃ pol : Pol, FeasFull n (bState (rootBase rd)) pol ∧
      val = T.prob n * obj n pol }
  have hstep : ∀ rd : RootData,
      upperAdd (rootCost rd : EReal)
        (upperSum (T.children T.root) (fun n ↦
          (T.transProb T.root n : EReal) * Q n (bState (rootBase rd)))) =
      sInf { w : EReal | ∃ fam : N → Pol,
        (∀ n ∈ T.children T.root, FeasFull n (bState (rootBase rd)) (fam n)) ∧
        w = ((rootCost rd + ∑ n ∈ T.children T.root, T.prob n * obj n (fam n) : ℝ) : EReal) } := by
    intro rd
    have hch : ∀ n ∈ T.children T.root,
        (T.transProb T.root n : EReal) * Q n (bState (rootBase rd)) =
          sInf (Real.toEReal '' childSet rd n) := by
      intro n _
      rw [T.transProb_root, hQ, mul_sInf_coe_image_of_pos (T.prob_pos n)]
      congr 1; ext v; simp only [Set.mem_image, Set.mem_ofPred_eq, childSet, obj]
      exact ⟨fun ⟨_, ⟨pol, hp, rfl⟩, h⟩ ↦ ⟨_, ⟨pol, hp, rfl⟩, h⟩,
        fun ⟨_, ⟨pol, hp, rfl⟩, h⟩ ↦ ⟨_, ⟨pol, hp, rfl⟩, h⟩⟩
    rw [upperSum_congr rfl hch, upperSum_sInf_coe_image, upperAdd_coe_left, coe_add_sInf]
    congr 1; ext w; simp only [Set.mem_image, Set.mem_ofPred_eq, childSet]
    constructor
    · rintro ⟨_, ⟨g, hg, rfl⟩, rfl⟩
      have hsel : ∀ n : N, ∃ pol : Pol, n ∈ T.children T.root →
          FeasFull n (bState (rootBase rd)) pol ∧ g n = T.prob n * obj n pol := fun n ↦
        if hn : n ∈ T.children T.root then
          let ⟨pol, hp, heq⟩ := hg n hn; ⟨pol, fun _ ↦ ⟨hp, heq⟩⟩
        else ⟨Classical.arbitrary Pol, fun h ↦ (hn h).elim⟩
      choose fam hfam using hsel
      refine ⟨fam, fun n hn ↦ (hfam n hn).1, ?_⟩
      rw [← EReal.coe_add]; congr 1; congr 1
      exact Finset.sum_congr rfl fun n hn ↦ (hfam n hn).2
    · rintro ⟨fam, hfam, rfl⟩
      refine ⟨_, ⟨fun n ↦ T.prob n * obj n (fam n),
        fun n hn ↦ ⟨fam n, hfam n hn, rfl⟩, rfl⟩, ?_⟩
      rw [← EReal.coe_add]
  have hset :
      { v : EReal | ∃ rd : RootData, FeasRoot rd ∧
        v = upperAdd (rootCost rd : EReal) (upperSum (T.children T.root)
          (fun n ↦ (T.transProb T.root n : EReal) * Q n (bState (rootBase rd)))) } =
      { v : EReal | ∃ rd : RootData, FeasRoot rd ∧
        v = sInf { w : EReal | ∃ fam : N → Pol,
          (∀ n ∈ T.children T.root, FeasFull n (bState (rootBase rd)) (fam n)) ∧
          w = ((rootCost rd + ∑ n ∈ T.children T.root,
            T.prob n * obj n (fam n) : ℝ) : EReal) } } := by
    ext v; simp only [Set.mem_ofPred_eq]
    exact exists_congr fun rd ↦ and_congr_right fun _ ↦
      ⟨fun h ↦ h.trans (hstep rd), fun h ↦ h.trans (hstep rd).symm⟩
  rw [hset, sInf_nested]
  congr 1; ext w; simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨rd, hrd, fam, hfam, rfl⟩
    refine ⟨glueRoot rd fam, hfull_glue rd fam hrd hfam, ?_⟩
    congr 1; exact (hobj_eq_root rd fam).symm
  · rintro ⟨pol, hpol, rfl⟩
    refine ⟨extractRoot pol, hfull_extract pol hpol, fun _ ↦ pol, fun n hn ↦ ?_, ?_⟩
    · simpa only [← hfull_base pol] using hfull_child pol n hn hpol
    · congr 1; exact hobj_eq_pol pol

end BellmanHelpers

section Proofs

variable {N : Type*} [Fintype N] [DecidableEq N] {T : ScenarioTree N} {k r ℓ : ℕ}
  (P : MSILP N T k r ℓ)

private def IsSubtreeFeasible (n : N) (xParent : Fin k → ℝ) (zParent : Fin ℓ → ℤ)
    (pol : MSILPPolicy N k r ℓ) : Prop :=
  P.IsNodeFeasible n xParent zParent (pol.x n) (pol.y n) (pol.z n) ∧
    ∀ m ∈ T.subtreeNodes n, m ≠ n →
      P.IsNodeFeasible m (pol.x (T.parent m)) (pol.z (T.parent m)) (pol.x m) (pol.y m) (pol.z m)

private noncomputable def subtreeObj (n : N) (pol : MSILPPolicy N k r ℓ) : ℝ :=
  ∑ m ∈ T.subtreeNodes n, (T.prob m / T.prob n) * P.nodeStageCost m (pol.x m) (pol.y m) (pol.z m)

private theorem nestedCostToGo_eq_sInf_subtree (n : N) (xParent : Fin k → ℝ)
    (zParent : Fin ℓ → ℤ) :
    P.nestedCostToGo n xParent zParent =
      sInf (Real.toEReal '' { val : ℝ | ∃ pol : MSILPPolicy N k r ℓ,
        P.IsSubtreeFeasible n xParent zParent pol ∧ val = P.subtreeObj n pol }) := by
  let : Nonempty (MSILPPolicy N k r ℓ) := ⟨⟨fun _ _ ↦ 0, fun _ _ ↦ 0, fun _ _ ↦ 0⟩⟩
  let α := (Fin k → ℝ) × (Fin ℓ → ℤ)
  let β := (Fin k → ℝ) × (Fin r → ℝ) × (Fin ℓ → ℤ)
  let Q : N → α → EReal := fun m a ↦ P.nestedCostToGo m a.1 a.2
  let FeasNode : N → α → β → Prop := fun m a b ↦ P.IsNodeFeasible m a.1 a.2 b.1 b.2.1 b.2.2
  let stageCost : N → β → ℝ := fun m b ↦ P.nodeStageCost m b.1 b.2.1 b.2.2
  let nextState : β → α := fun b ↦ (b.1, b.2.2)
  let evalPol : MSILPPolicy N k r ℓ → N → β := fun pol m ↦ (pol.x m, pol.y m, pol.z m)
  let glue : N → β → (N → MSILPPolicy N k r ℓ) → MSILPPolicy N k r ℓ := fun m b fam ↦
    { x := T.glueSubtree m b.1 (fun n' u ↦ (fam n').x u)
      y := T.glueSubtree m b.2.1 (fun n' u ↦ (fam n').y u)
      z := T.glueSubtree m b.2.2 (fun n' u ↦ (fam n').z u) }
  let FeasFull : N → α → MSILPPolicy N k r ℓ → Prop := fun m a pol ↦
    P.IsSubtreeFeasible m a.1 a.2 pol
  have hrec : ∀ m a, Q m a = sInf { v : EReal | ∃ b : β, FeasNode m a b ∧
      v = upperAdd (stageCost m b : EReal)
        (upperSum (T.children m) (fun n' ↦ (T.transProb m n' : EReal) * Q n' (nextState b))) } :=
    fun m a ↦ by
      change P.nestedCostToGo m a.1 a.2 = _
      rw [P.nestedCostToGo_def]
      congr 1; ext v; simp only [Set.mem_ofPred_eq, FeasNode, stageCost, nextState, Q]
      exact ⟨fun ⟨xN, yN, zN, h⟩ ↦ ⟨(xN, yN, zN), h⟩, fun ⟨b, h⟩ ↦ ⟨b.1, b.2.1, b.2.2, h⟩⟩
  exact bellman_equiv_gen (T := T) Q FeasNode stageCost nextState hrec evalPol glue
    (fun m b fam ↦ by simp [evalPol, glue, T.glueSubtree_self])
    (fun m b fam n' u hn' hu ↦ by
      simp only [evalPol, glue]
      rw [T.glueSubtree_of_mem_child m _ _ hn' hu, T.glueSubtree_of_mem_child m _ _ hn' hu,
        T.glueSubtree_of_mem_child m _ _ hn' hu])
    FeasFull
    (fun m a pol hpol ↦ hpol.1)
    (fun m a pol n' hn' hpol ↦ by
      obtain ⟨_, hpar⟩ := T.mem_children.mp hn'
      have hn'sub := T.subtreeNodes_subset_of_mem_children hn' (T.self_mem_subtreeNodes n')
      have hn'ne : n' ≠ m := fun h ↦ T.notMem_biUnion_children_subtreeNodes m
        (Finset.mem_biUnion.mpr ⟨n', hn', h ▸ T.self_mem_subtreeNodes n'⟩)
      refine ⟨by simpa [evalPol, nextState, hpar] using hpol.2 n' hn'sub hn'ne, fun u hu _ ↦ ?_⟩
      have husub := T.subtreeNodes_subset_of_mem_children hn' hu
      have hum : u ≠ m := fun h ↦ T.notMem_biUnion_children_subtreeNodes m
        (Finset.mem_biUnion.mpr ⟨n', hn', h ▸ hu⟩)
      exact hpol.2 u husub hum)
    (fun m a b fam hb hfam ↦ by
      refine ⟨by simpa [glue, T.glueSubtree_self] using hb, fun u hu hum ↦ ?_⟩
      rw [T.subtreeNodes_eq_insert_biUnion_children, Finset.mem_insert,
        Finset.mem_biUnion] at hu
      rcases hu with rfl | ⟨n', hn', hun'⟩
      · exact (hum rfl).elim
      · rcases eq_or_ne u n' with rfl | hun''
        · obtain ⟨_, hpar⟩ := T.mem_children.mp hn'
          simpa [glue, nextState, hpar, T.glueSubtree_self,
            T.glueSubtree_of_mem_child m _ _ hn' (T.self_mem_subtreeNodes u)] using
            (hfam u hn').1
        · have hpu := T.parent_mem_subtreeNodes_of_ne hun' hun''
          simpa [glue, T.glueSubtree_of_mem_child m _ _ hn' hun',
            T.glueSubtree_of_mem_child m _ _ hn' hpu] using (hfam n' hn').2 u hun' hun'')
    _ n rfl (xParent, zParent)

/-- Bellman-extensive equivalence: the root value $Q_{\mathsf{r}}$ of the nested Bellman MSILP `(P)`
equals the extensive-form optimal value `P.extensiveVal`. -/
theorem nestedRootVal_eq_extensiveVal : P.nestedRootVal = P.extensiveVal := by
  let : Nonempty (MSILPPolicy N k r ℓ) := ⟨⟨fun _ _ ↦ 0, fun _ _ ↦ 0, fun _ _ ↦ 0⟩⟩
  rw [P.nestedRootVal_def, P.extensiveVal_def]
  let α := (Fin k → ℝ) × (Fin ℓ → ℤ)
  let β := (Fin k → ℝ) × (Fin r → ℝ) × (Fin ℓ → ℤ)
  let Q : N → α → EReal := fun m a ↦ P.nestedCostToGo m a.1 a.2
  let FeasFull : N → α → MSILPPolicy N k r ℓ → Prop := fun m a pol ↦
    P.IsSubtreeFeasible m a.1 a.2 pol
  let stageCost : N → β → ℝ := fun m b ↦ P.nodeStageCost m b.1 b.2.1 b.2.2
  let evalPol : MSILPPolicy N k r ℓ → N → β := fun pol m ↦ (pol.x m, pol.y m, pol.z m)
  let bState : β → α := fun b ↦ (b.1, b.2.2)
  let FeasRoot : β → Prop := fun rd ↦ P.IsRootFeasible rd.1 rd.2.1 rd.2.2
  let rootBase : β → β := id
  let rootCost : β → ℝ := fun rd ↦ P.nodeStageCost T.root rd.1 rd.2.1 rd.2.2
  let glueRoot : β → (N → MSILPPolicy N k r ℓ) → MSILPPolicy N k r ℓ := fun rd fam ↦
    { x := T.glueSubtree T.root rd.1 (fun n m ↦ (fam n).x m)
      y := T.glueSubtree T.root rd.2.1 (fun n m ↦ (fam n).y m)
      z := T.glueSubtree T.root rd.2.2 (fun n m ↦ (fam n).z m) }
  let extractRoot : MSILPPolicy N k r ℓ → β := fun pol ↦ evalPol pol T.root
  have hQ : ∀ m a, Q m a = sInf (Real.toEReal '' { val : ℝ | ∃ pol : MSILPPolicy N k r ℓ,
      FeasFull m a pol ∧
      val = ∑ u ∈ T.subtreeNodes m, (T.prob u / T.prob m) * stageCost u (evalPol pol u) }) :=
    fun m a ↦ P.nestedCostToGo_eq_sInf_subtree m a.1 a.2
  have hgen := bellman_root_equiv_gen (T := T) Q FeasFull stageCost evalPol hQ bState
    FeasRoot rootBase rootCost glueRoot extractRoot P.IsExtensiveFeasible P.extensiveObj
    (fun pol hpol ↦ hpol.1)
    (fun _ ↦ rfl)
    (fun pol n hn hpol ↦ by
      obtain ⟨hne, hpar⟩ := T.mem_children.mp hn
      refine ⟨by simpa [evalPol, bState, hpar] using hpol.2 n hne, fun m hm _ ↦ hpol.2 m ?_⟩
      intro hmr
      exact T.notMem_biUnion_children_subtreeNodes T.root
        (Finset.mem_biUnion.mpr ⟨n, hn, hmr ▸ hm⟩))
    (fun rd fam hroot hfam ↦ by
      refine ⟨by simpa [glueRoot, T.glueSubtree_self] using hroot, fun m hm ↦ ?_⟩
      have hmem : m ∈ T.subtreeNodes T.root := by simp
      rw [T.subtreeNodes_eq_insert_biUnion_children, Finset.mem_insert,
        Finset.mem_biUnion] at hmem
      rcases hmem with rfl | ⟨n, hn, hmn⟩
      · exact (hm rfl).elim
      · rcases eq_or_ne m n with rfl | hmn'
        · obtain ⟨_, hpar⟩ := T.mem_children.mp hn
          simpa [glueRoot, bState, rootBase, hpar, T.glueSubtree_self,
            T.glueSubtree_of_mem_child T.root _ _ hn (T.self_mem_subtreeNodes m)] using
            (hfam m hn).1
        · have hpm := T.parent_mem_subtreeNodes_of_ne hmn hmn'
          simpa [glueRoot, T.glueSubtree_of_mem_child T.root _ _ hn hmn,
            T.glueSubtree_of_mem_child T.root _ _ hn hpm] using (hfam n hn).2 m hmn hmn')
    (fun rd fam ↦ by
      have hsum := T.sum_subtreeNodes_prob_div T.root
        (fun m ↦ P.nodeStageCost m ((glueRoot rd fam).x m)
          ((glueRoot rd fam).y m) ((glueRoot rd fam).z m))
      rw [T.subtreeNodes_root, T.prob_root] at hsum
      simp only [div_one, T.transProb_root, extensiveObj, glueRoot, T.glueSubtree_self,
        rootCost, stageCost, evalPol] at hsum ⊢
      rw [hsum]; congr 1
      refine Finset.sum_congr rfl fun n hn ↦ ?_; congr 1
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      rw [T.glueSubtree_of_mem_child T.root _ _ hn hm,
        T.glueSubtree_of_mem_child T.root _ _ hn hm,
        T.glueSubtree_of_mem_child T.root _ _ hn hm])
    (fun pol ↦ by
      have hsum := T.sum_subtreeNodes_prob_div T.root
        (fun m ↦ P.nodeStageCost m (pol.x m) (pol.y m) (pol.z m))
      rw [T.subtreeNodes_root, T.prob_root] at hsum
      simp only [div_one, T.transProb_root, extensiveObj, evalPol, extractRoot, rootCost,
        stageCost] at hsum ⊢
      exact hsum)
  have hL :
      sInf { v : EReal | ∃ xRoot yRoot zRoot, P.IsRootFeasible xRoot yRoot zRoot ∧
        v = upperAdd (P.nodeStageCost T.root xRoot yRoot zRoot : EReal)
          (upperSum (T.children T.root) (fun n ↦
            (T.transProb T.root n : EReal) * P.nestedCostToGo n xRoot zRoot)) } =
      sInf { v : EReal | ∃ rd : β, FeasRoot rd ∧
        v = upperAdd (rootCost rd : EReal) (upperSum (T.children T.root)
          (fun n ↦ (T.transProb T.root n : EReal) * Q n (bState (rootBase rd)))) } := by
    congr 1; ext v
    simp only [Set.mem_ofPred_eq, Prod.exists, β, FeasRoot, rootCost, Q, bState, rootBase]
    rfl
  exact hL.trans hgen

private def IsSubtreeContFeasible (n : N) (xParent : Fin k → ℝ) (zReal : N → Fin ℓ → ℝ)
    (x : N → Fin k → ℝ) (y : N → Fin r → ℝ) : Prop :=
  P.IsNodeContFeasible n xParent (zReal (T.parent n)) (zReal n) (x n) (y n) ∧
    ∀ m ∈ T.subtreeNodes n, m ≠ n →
      P.IsNodeContFeasible m (x (T.parent m)) (zReal (T.parent m)) (zReal m) (x m) (y m)

private noncomputable def subtreeContObj (n : N) (x : N → Fin k → ℝ) (y : N → Fin r → ℝ) : ℝ :=
  ∑ m ∈ T.subtreeNodes n, (T.prob m / T.prob n) * P.nodeContCost m (x m) (y m)

private theorem partiallyExtendedCostToGo_eq_sInf_subtree (n : N) (xParent : Fin k → ℝ)
    (zReal : N → Fin ℓ → ℝ) :
    P.partiallyExtendedCostToGo n xParent zReal =
      sInf (Real.toEReal '' { val : ℝ | ∃ (x : N → Fin k → ℝ) (y : N → Fin r → ℝ),
        P.IsSubtreeContFeasible n xParent zReal x y ∧ val = P.subtreeContObj n x y }) := by
  let Pol := (N → Fin k → ℝ) × (N → Fin r → ℝ)
  let : Nonempty Pol := ⟨(fun _ _ ↦ 0, fun _ _ ↦ 0)⟩
  let α := Fin k → ℝ
  let β := (Fin k → ℝ) × (Fin r → ℝ)
  let Q : N → α → EReal := fun m a ↦ P.partiallyExtendedCostToGo m a zReal
  let FeasNode : N → α → β → Prop :=
    fun m a b ↦ P.IsNodeContFeasible m a (zReal (T.parent m)) (zReal m) b.1 b.2
  let stageCost : N → β → ℝ := fun m b ↦ P.nodeContCost m b.1 b.2
  let nextState : β → α := fun b ↦ b.1
  let evalPol : Pol → N → β := fun xy m ↦ (xy.1 m, xy.2 m)
  let glue : N → β → (N → Pol) → Pol := fun m b fam ↦
    (T.glueSubtree m b.1 (fun n' u ↦ (fam n').1 u),
     T.glueSubtree m b.2 (fun n' u ↦ (fam n').2 u))
  let FeasFull : N → α → Pol → Prop := fun m a xy ↦ P.IsSubtreeContFeasible m a zReal xy.1 xy.2
  have hrec : ∀ m a, Q m a = sInf { v : EReal | ∃ b : β, FeasNode m a b ∧
      v = upperAdd (stageCost m b : EReal)
        (upperSum (T.children m) (fun n' ↦ (T.transProb m n' : EReal) * Q n' (nextState b))) } :=
    fun m a ↦ by
      change P.partiallyExtendedCostToGo m a zReal = _
      rw [P.partiallyExtendedCostToGo_def]
      congr 1; ext v; simp only [Set.mem_ofPred_eq, FeasNode, stageCost, nextState, Q]
      exact ⟨fun ⟨xN, yN, h⟩ ↦ ⟨(xN, yN), h⟩, fun ⟨b, h⟩ ↦ ⟨b.1, b.2, h⟩⟩
  have hgen := bellman_equiv_gen (T := T) Q FeasNode stageCost nextState hrec evalPol glue
    (fun m b fam ↦ by simp [evalPol, glue, T.glueSubtree_self])
    (fun m b fam n' u hn' hu ↦ by
      simp only [evalPol, glue]
      rw [T.glueSubtree_of_mem_child m _ _ hn' hu, T.glueSubtree_of_mem_child m _ _ hn' hu])
    FeasFull
    (fun m a xy hxy ↦ hxy.1)
    (fun m a xy n' hn' hxy ↦ by
      obtain ⟨_, hpar⟩ := T.mem_children.mp hn'
      have hn'sub := T.subtreeNodes_subset_of_mem_children hn' (T.self_mem_subtreeNodes n')
      have hn'ne : n' ≠ m := fun h ↦ T.notMem_biUnion_children_subtreeNodes m
        (Finset.mem_biUnion.mpr ⟨n', hn', h ▸ T.self_mem_subtreeNodes n'⟩)
      refine ⟨by simpa [evalPol, nextState, hpar] using hxy.2 n' hn'sub hn'ne, fun u hu _ ↦ ?_⟩
      have husub := T.subtreeNodes_subset_of_mem_children hn' hu
      have hum : u ≠ m := fun h ↦ T.notMem_biUnion_children_subtreeNodes m
        (Finset.mem_biUnion.mpr ⟨n', hn', h ▸ hu⟩)
      exact hxy.2 u husub hum)
    (fun m a b fam hb hfam ↦ by
      refine ⟨by simpa [glue, T.glueSubtree_self] using hb, fun u hu hum ↦ ?_⟩
      rw [T.subtreeNodes_eq_insert_biUnion_children, Finset.mem_insert,
        Finset.mem_biUnion] at hu
      rcases hu with rfl | ⟨n', hn', hun'⟩
      · exact (hum rfl).elim
      · rcases eq_or_ne u n' with rfl | hun''
        · obtain ⟨_, hpar⟩ := T.mem_children.mp hn'
          simpa [glue, nextState, hpar, T.glueSubtree_self,
            T.glueSubtree_of_mem_child m _ _ hn' (T.self_mem_subtreeNodes u)] using
            (hfam u hn').1
        · have hpu := T.parent_mem_subtreeNodes_of_ne hun' hun''
          simpa [glue, T.glueSubtree_of_mem_child m _ _ hn' hun',
            T.glueSubtree_of_mem_child m _ _ hn' hpu] using (hfam n' hn').2 u hun' hun'')
    _ n rfl xParent
  change P.partiallyExtendedCostToGo n xParent zReal = _ at hgen
  rw [hgen]
  congr 1; ext v; simp only [Set.mem_image, Set.mem_ofPred_eq]
  exact ⟨fun ⟨_, ⟨xy, hxy, rfl⟩, h⟩ ↦ ⟨_, ⟨xy.1, xy.2, hxy, rfl⟩, h⟩,
    fun ⟨_, ⟨x, y, hxy, rfl⟩, h⟩ ↦ ⟨_, ⟨(x, y), hxy, rfl⟩, h⟩⟩

/-- Validity of the partially extended reformulation `(P^R)` relative to the extensive form `Ex`. -/
theorem partiallyExtendedRootVal_eq_extensiveVal :
    P.partiallyExtendedRootVal = P.extensiveVal := by
  let : Nonempty (MSILPPolicy N k r ℓ) := ⟨⟨fun _ _ ↦ 0, fun _ _ ↦ 0, fun _ _ ↦ 0⟩⟩
  rw [P.partiallyExtendedRootVal_def, P.extensiveVal_def]
  let childSet (xR : Fin k → ℝ) (z : N → Fin ℓ → ℤ) (n : N) : Set ℝ :=
    { val : ℝ | ∃ (x : N → Fin k → ℝ) (y : N → Fin r → ℝ),
      P.IsSubtreeContFeasible n xR (fun m ↦ intVecToReal (z m)) x y ∧
        val = T.prob n * P.subtreeContObj n x y }
  have hstep : ∀ (xR : Fin k → ℝ) (yR : Fin r → ℝ) (z : N → Fin ℓ → ℤ),
      upperAdd
        ((∑ n : N, T.prob n * (P.c n ⬝ᵥ intVecToReal (z n)) +
          P.nodeContCost T.root xR yR : ℝ) : EReal)
        (upperSum (T.children T.root) (fun n ↦
          (T.transProb T.root n : EReal) *
            P.partiallyExtendedCostToGo n xR (fun m ↦ intVecToReal (z m)))) =
      sInf { w : EReal | ∃ (famX : N → N → Fin k → ℝ) (famY : N → N → Fin r → ℝ),
        (∀ n ∈ T.children T.root,
          P.IsSubtreeContFeasible n xR (fun m ↦ intVecToReal (z m)) (famX n) (famY n)) ∧
        w = (((∑ n : N, T.prob n * (P.c n ⬝ᵥ intVecToReal (z n)) +
            P.nodeContCost T.root xR yR) +
          ∑ n ∈ T.children T.root,
            T.prob n * P.subtreeContObj n (famX n) (famY n) : ℝ) : EReal) } := by
    classical
    intro xR yR z
    have hch : ∀ n ∈ T.children T.root,
        (T.transProb T.root n : EReal) *
          P.partiallyExtendedCostToGo n xR (fun m ↦ intVecToReal (z m)) =
          sInf (Real.toEReal '' childSet xR z n) := by
      intro n _
      rw [T.transProb_root, P.partiallyExtendedCostToGo_eq_sInf_subtree,
        mul_sInf_coe_image_of_pos (T.prob_pos n)]
      congr 1; ext v; simp only [Set.mem_image, Set.mem_ofPred_eq, childSet]
      exact ⟨fun ⟨_, ⟨x, y, hp, rfl⟩, h⟩ ↦ ⟨_, ⟨x, y, hp, rfl⟩, h⟩,
        fun ⟨_, ⟨x, y, hp, rfl⟩, h⟩ ↦ ⟨_, ⟨x, y, hp, rfl⟩, h⟩⟩
    rw [upperSum_congr rfl hch, upperSum_sInf_coe_image, upperAdd_coe_left, coe_add_sInf]
    congr 1; ext w; simp only [Set.mem_image, Set.mem_ofPred_eq, childSet]
    constructor
    · rintro ⟨_, ⟨g, hg, rfl⟩, rfl⟩
      have hsel : ∀ n : N, ∃ xy : (N → Fin k → ℝ) × (N → Fin r → ℝ), n ∈ T.children T.root →
          P.IsSubtreeContFeasible n xR (fun m ↦ intVecToReal (z m)) xy.1 xy.2 ∧
            g n = T.prob n * P.subtreeContObj n xy.1 xy.2 := fun n ↦
        if hn : n ∈ T.children T.root then
          let ⟨x, y, hp, heq⟩ := hg n hn; ⟨(x, y), fun _ ↦ ⟨hp, heq⟩⟩
        else ⟨(fun _ _ ↦ 0, fun _ _ ↦ 0), fun h ↦ (hn h).elim⟩
      choose fam hfam using hsel
      refine ⟨fun n ↦ (fam n).1, fun n ↦ (fam n).2, fun n hn ↦ (hfam n hn).1, ?_⟩
      rw [← EReal.coe_add]; congr 1; congr 1
      exact Finset.sum_congr rfl fun n hn ↦ (hfam n hn).2
    · rintro ⟨famX, famY, hfam, rfl⟩
      refine ⟨_, ⟨fun n ↦ T.prob n * P.subtreeContObj n (famX n) (famY n),
        fun n hn ↦ ⟨famX n, famY n, hfam n hn, rfl⟩, rfl⟩, ?_⟩
      rw [← EReal.coe_add]
  have hset :
      { v : EReal | ∃ (xR : Fin k → ℝ) (yR : Fin r → ℝ) (z : N → Fin ℓ → ℤ),
        P.IsRootFeasible xR yR (z T.root) ∧
        (∀ n, n ≠ T.root →
          P.IsNodeZFeasibleReal n (intVecToReal (z (T.parent n))) (intVecToReal (z n))) ∧
        v = upperAdd
          ((∑ n : N, T.prob n * (P.c n ⬝ᵥ intVecToReal (z n)) +
            P.nodeContCost T.root xR yR : ℝ) : EReal)
          (upperSum (T.children T.root) (fun n ↦
            (T.transProb T.root n : EReal) *
              P.partiallyExtendedCostToGo n xR (fun m ↦ intVecToReal (z m)))) } =
      { v : EReal | ∃ tup : (Fin k → ℝ) × (Fin r → ℝ) × (N → Fin ℓ → ℤ),
        (P.IsRootFeasible tup.1 tup.2.1 (tup.2.2 T.root) ∧
          ∀ n, n ≠ T.root → P.IsNodeZFeasibleReal n
            (intVecToReal (tup.2.2 (T.parent n))) (intVecToReal (tup.2.2 n))) ∧
        v = sInf { w : EReal | ∃ (famX : N → N → Fin k → ℝ) (famY : N → N → Fin r → ℝ),
          (∀ n ∈ T.children T.root,
            P.IsSubtreeContFeasible n tup.1 (fun m ↦ intVecToReal (tup.2.2 m))
              (famX n) (famY n)) ∧
          w = (((∑ n : N, T.prob n * (P.c n ⬝ᵥ intVecToReal (tup.2.2 n)) +
              P.nodeContCost T.root tup.1 tup.2.1) +
            ∑ n ∈ T.children T.root,
              T.prob n * P.subtreeContObj n (famX n) (famY n) : ℝ) : EReal) } } := by
    ext v; simp only [Set.mem_ofPred_eq, Prod.exists]
    exact ⟨fun ⟨xR, yR, z, hr, hz, hv⟩ ↦ ⟨xR, yR, z, ⟨hr, hz⟩, hv.trans (hstep xR yR z)⟩,
      fun ⟨xR, yR, z, ⟨hr, hz⟩, hv⟩ ↦ ⟨xR, yR, z, hr, hz, hv.trans (hstep xR yR z).symm⟩⟩
  rw [hset, sInf_nested]
  congr 1; ext w; simp only [Set.mem_ofPred_eq, Prod.exists]
  constructor
  · rintro ⟨xR, yR, z, ⟨hroot, hz⟩, famX, famY, hfam, rfl⟩
    let pol : MSILPPolicy N k r ℓ :=
      { x := T.glueSubtree T.root xR famX
        y := T.glueSubtree T.root yR famY
        z := z }
    refine ⟨pol, ⟨by simpa [pol, T.glueSubtree_self] using hroot, fun m hm ↦ ⟨hz m hm, ?_⟩⟩, ?_⟩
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
      simp only [div_one, T.transProb_root] at hcont
      have hsplit : P.extensiveObj pol =
          ∑ m : N, T.prob m * (P.c m ⬝ᵥ intVecToReal (z m)) +
            ∑ m : N, T.prob m * P.nodeContCost m (pol.x m) (pol.y m) := by
        simp only [extensiveObj, nodeStageCost, mul_add, Finset.sum_add_distrib, pol]
      rw [hsplit, hcont, add_assoc]
      congr 1
      simp only [pol, T.glueSubtree_self]
      congr 1
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      congr 1
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      rw [T.glueSubtree_of_mem_child T.root _ _ hn hm,
        T.glueSubtree_of_mem_child T.root _ _ hn hm]
  · rintro ⟨pol, ⟨hroot, hnodes⟩, rfl⟩
    refine ⟨pol.x T.root, pol.y T.root, pol.z,
      ⟨hroot, fun n hn ↦ (hnodes n hn).1⟩, fun _ ↦ pol.x, fun _ ↦ pol.y, fun n hn ↦ ?_, ?_⟩
    · obtain ⟨hne, hpar⟩ := T.mem_children.mp hn
      refine ⟨by simpa [hpar] using (hnodes n hne).2, fun m hm _ ↦ (hnodes m ?_).2⟩
      intro hmr
      exact T.notMem_biUnion_children_subtreeNodes T.root
        (Finset.mem_biUnion.mpr ⟨n, hn, hmr ▸ hm⟩)
    · congr 1
      have hcont := T.sum_subtreeNodes_prob_div T.root
        (fun m ↦ P.nodeContCost m (pol.x m) (pol.y m))
      rw [T.subtreeNodes_root, T.prob_root] at hcont
      simp only [div_one, T.transProb_root] at hcont
      have hsplit : P.extensiveObj pol =
          ∑ m : N, T.prob m * (P.c m ⬝ᵥ intVecToReal (pol.z m)) +
            ∑ m : N, T.prob m * P.nodeContCost m (pol.x m) (pol.y m) := by
        simp only [extensiveObj, nodeStageCost, mul_add, Finset.sum_add_distrib]
      rw [hsplit, hcont, add_assoc]
      rfl

/-- Exact equivalence of the partially extended formulation `(P^R)` and the nested formulation
`(P)`: $Q^R_{\mathsf{r}} = Q_{\mathsf{r}}$. -/
theorem partiallyExtendedRootVal_eq_nestedRootVal :
    P.partiallyExtendedRootVal = P.nestedRootVal :=
  P.partiallyExtendedRootVal_eq_extensiveVal.trans P.nestedRootVal_eq_extensiveVal.symm

/-- Joint Jensen convexity of `partiallyExtendedCostToGo` in `(xParent, zReal)` on `EReal`. -/
theorem partiallyExtendedCostToGo_jensen (n : N) {x₁ x₂ : Fin k → ℝ} {z₁ z₂ : N → Fin ℓ → ℝ}
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) :
    P.partiallyExtendedCostToGo n (a • x₁ + b • x₂) (a • z₁ + b • z₂) ≤
      upperAdd ((a : EReal) * P.partiallyExtendedCostToGo n x₁ z₁)
        ((b : EReal) * P.partiallyExtendedCostToGo n x₂ z₂) := by
  rw [P.partiallyExtendedCostToGo_eq_sInf_subtree n (a • x₁ + b • x₂) (a • z₁ + b • z₂),
    P.partiallyExtendedCostToGo_eq_sInf_subtree n x₁ z₁,
    P.partiallyExtendedCostToGo_eq_sInf_subtree n x₂ z₂,
    mul_sInf_coe_image_of_pos ha, mul_sInf_coe_image_of_pos hb]
  let S₁ : Set ℝ :=
    { u | ∃ x y, P.IsSubtreeContFeasible n x₁ z₁ x y ∧ u = a * P.subtreeContObj n x y }
  let S₂ : Set ℝ :=
    { u | ∃ x y, P.IsSubtreeContFeasible n x₂ z₂ x y ∧ u = b * P.subtreeContObj n x y }
  have hS₁ : ((fun t : ℝ ↦ ((a * t : ℝ) : EReal)) '' { t : ℝ | ∃ x y,
      P.IsSubtreeContFeasible n x₁ z₁ x y ∧ t = P.subtreeContObj n x y }) =
      Real.toEReal '' S₁ := by
    ext v; simp only [Set.mem_image, Set.mem_ofPred_eq, S₁]
    exact ⟨fun ⟨_, ⟨x, y, hp, rfl⟩, h⟩ ↦ ⟨_, ⟨x, y, hp, rfl⟩, h⟩,
      fun ⟨_, ⟨x, y, hp, rfl⟩, h⟩ ↦ ⟨_, ⟨x, y, hp, rfl⟩, h⟩⟩
  have hS₂ : ((fun t : ℝ ↦ ((b * t : ℝ) : EReal)) '' { t : ℝ | ∃ x y,
      P.IsSubtreeContFeasible n x₂ z₂ x y ∧ t = P.subtreeContObj n x y }) =
      Real.toEReal '' S₂ := by
    ext v; simp only [Set.mem_image, Set.mem_ofPred_eq, S₂]
    exact ⟨fun ⟨_, ⟨x, y, hp, rfl⟩, h⟩ ↦ ⟨_, ⟨x, y, hp, rfl⟩, h⟩,
      fun ⟨_, ⟨x, y, hp, rfl⟩, h⟩ ↦ ⟨_, ⟨x, y, hp, rfl⟩, h⟩⟩
  rw [hS₁, hS₂, upperAdd_sInf_coe_image]
  refine le_sInf ?_
  rintro _ ⟨⟨_, _⟩, ⟨⟨xA, yA, hfA, rfl⟩, ⟨xB, yB, hfB, rfl⟩⟩, rfl⟩
  have hlin_node : ∀ (m : N) (xPA xPB xMA xMB : Fin k → ℝ) (zPA zPB zMA zMB : Fin ℓ → ℝ)
      (yMA yMB : Fin r → ℝ),
      P.IsNodeContFeasible m xPA zPA zMA xMA yMA →
      P.IsNodeContFeasible m xPB zPB zMB xMB yMB →
      P.IsNodeContFeasible m (a • xPA + b • xPB) (a • zPA + b • zPB) (a • zMA + b • zMB)
        (a • xMA + b • xMB) (a • yMA + b • yMB) := by
    rintro m xPA xPB xMA xMB zPA zPB zMA zMB yMA yMB ⟨hJA, hCA⟩ ⟨hJB, hCB⟩
    constructor
    · intro i
      have h1 := hJA i; have h2 := hJB i
      have h1a := mul_le_mul_of_nonneg_left h1 ha.le
      have h2b := mul_le_mul_of_nonneg_left h2 hb.le
      simp only [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul] at h1a h2b ⊢
      have hf : a * P.f m i + b * P.f m i = P.f m i := by rw [← add_mul, hab, one_mul]
      linarith
    · intro i
      have h1 := hCA i; have h2 := hCB i
      have h1a := mul_le_mul_of_nonneg_left h1 ha.le
      have h2b := mul_le_mul_of_nonneg_left h2 hb.le
      simp only [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul] at h1a h2b ⊢
      have hb' : a * P.b m i + b * P.b m i = P.b m i := by rw [← add_mul, hab, one_mul]
      linarith
  have hcomb_feas : P.IsSubtreeContFeasible n (a • x₁ + b • x₂) (a • z₁ + b • z₂)
      (a • xA + b • xB) (a • yA + b • yB) :=
    ⟨hlin_node n x₁ x₂ (xA n) (xB n) (z₁ (T.parent n)) (z₂ (T.parent n)) (z₁ n) (z₂ n)
        (yA n) (yB n) hfA.1 hfB.1,
      fun m hm hmn ↦ hlin_node m (xA (T.parent m)) (xB (T.parent m)) (xA m) (xB m)
        (z₁ (T.parent m)) (z₂ (T.parent m)) (z₁ m) (z₂ m) (yA m) (yB m)
        (hfA.2 m hm hmn) (hfB.2 m hm hmn)⟩
  have hcomb_obj : P.subtreeContObj n (a • xA + b • xB) (a • yA + b • yB) =
      a * P.subtreeContObj n xA yA + b * P.subtreeContObj n xB yB := by
    simp only [subtreeContObj, nodeContCost, Pi.add_apply, Pi.smul_apply, dotProduct_add,
      dotProduct_smul, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    ring
  refine sInf_le ⟨P.subtreeContObj n (a • xA + b • xB) (a • yA + b • yB),
    ⟨a • xA + b • xB, a • yA + b • yB, hcomb_feas, rfl⟩, ?_⟩
  rw [hcomb_obj]

/-- Real-valued convexity (`ConvexOn ℝ`) of the continuous-recourse cost-to-go function
`fun p ↦ (P.partiallyExtendedCostToGo n p.1 p.2).toReal` on any convex domain where
`P.partiallyExtendedCostToGo` is finite (`≠ ⊤` and `≠ ⊥`). -/
theorem convexOn_partiallyExtendedCostToGo (n : N)
    {S : Set ((Fin k → ℝ) × (N → Fin ℓ → ℝ))} (hS : Convex ℝ S)
    (hfin : ∀ p ∈ S, P.partiallyExtendedCostToGo n p.1 p.2 ≠ ⊤ ∧
      P.partiallyExtendedCostToGo n p.1 p.2 ≠ ⊥) :
    ConvexOn ℝ S (fun p ↦ (P.partiallyExtendedCostToGo n p.1 p.2).toReal) := by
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
      have hj := P.partiallyExtendedCostToGo_jensen n (x₁ := p₁.1) (x₂ := p₂.1)
        (z₁ := p₁.2) (z₂ := p₂.2) ha_pos hb_pos hab
      have hp1 : (a • p₁ + b • p₂).1 = a • p₁.1 + b • p₂.1 := rfl
      have hp2 : (a • p₁ + b • p₂).2 = a • p₁.2 + b • p₂.2 := rfl
      rw [← hp1, ← hp2, ← hvc, ← hv₁, ← hv₂, ← EReal.coe_mul, ← EReal.coe_mul, upperAdd_coe,
        EReal.coe_le_coe_iff] at hj
      simpa only [← hvc, ← hv₁, ← hv₂, EReal.toReal_coe, smul_eq_mul] using hj

end Proofs

end MSILP

end Papers.arxiv_2207_14779
