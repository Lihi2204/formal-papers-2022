module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rajni Dabas, Neelima Gupta, "Locating
   Charging Stations: Connected, Capacitated and Prize- Collecting", arXiv:2202.06262,
   https://arxiv.org/abs/2202.06262. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Subgraph
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Papers.arxiv_2202_06262.Defs
public import Papers.arxiv_2202_06262.Steiner

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Combining Connectivity and Capacities (Section 2: Theorems 1 and 2)

Formalizes Section 2 (, Algorithm 1 ,
Theorem 1 , and Theorem 2 ) of Dabas and Gupta
(`arXiv:2202.06262`).

## Main definitions

- `Papers.arxiv_2202_06262.combineConCap`: combines a connected solution `S₁` and a capacitated
  solution `S₂` by opening the active facilities of `S₂`, keeping `S₂`'s client assignment, and
  connecting each active facility outside `S₁.tree` as a pendant leaf via a shared served client.
- `Papers.arxiv_2202_06262.StarLoc`: concrete 8-point pseudometric star used in the
  sum-of-edges `ConCkC` sharpness counterexample.

## Main results

- `Papers.arxiv_2202_06262.combineConCap_isSteinerTree`,
  `Papers.arxiv_2202_06262.combineConCap_steinerSumCost_le`,
  `Papers.arxiv_2202_06262.combineConCap_cost_le`: Section 2.1 structural and cost bounds.
- `Papers.arxiv_2202_06262.thm_ConCFL`, `Papers.arxiv_2202_06262.thm_ConCkM`,
  `thm_ConCkFL` (and `ConkM`/`ConkFL` variants): Theorem 1, giving `(\alpha +
  2\beta)`-approximations preserving capacity and
  cardinality violations.
- `thm_ConCkC` (and `thm_ConCkC_maxObj`): Theorem 2, giving a `(2\alpha + \beta)`-approximation
  for `ConCkC` under
  bottleneck Steiner-tree connectivity cost.
- `Papers.arxiv_2202_06262.counterexample_ConCkC_sumEdgeCost`: proves that under summed
  Steiner-tree edge weights (`radius + ∑ c(e)`), even optimal `C4C` and `Con4C` solutions
  (`α = β = 1`) cannot be combined on the `C4C` opened facilities within cost `2α + β = 3`.
-/

public section

namespace Papers.arxiv_2202_06262

open SimpleGraph

/-! ### Core combining construction (Section 2.1, Algorithm 1) -/

section CoreCombine

variable {V : Type*}

/-- Choose a representative client in `served` assigned to facility `i` by `assign₂`, when one
exists. -/
private noncomputable def repClient (served : Finset V) (assign₂ : V → V) (i : V) : V := by
  classical
  exact if h : ∃ j ∈ served, assign₂ j = i then h.choose else i

private lemma repClient_mem {served : Finset V} {assign₂ : V → V} {i : V}
    (hi : ∃ j ∈ served, assign₂ j = i) : repClient served assign₂ i ∈ served := by
  classical
  unfold repClient
  simp only [hi, ↓reduceDIte]
  exact hi.choose_spec.1

private lemma repClient_assign {served : Finset V} {assign₂ : V → V} {i : V}
    (hi : ∃ j ∈ served, assign₂ j = i) : assign₂ (repClient served assign₂ i) = i := by
  classical
  unfold repClient
  simp only [hi, ↓reduceDIte]
  exact hi.choose_spec.2

/-- Combine a connected solution `S₁` and a capacitated solution `S₂` on client set `served`
(Section 2.1, ):
- open `opened' = served.image S₂.assign` (closing facilities of `S₂` serving no client),
- keep `assign = S₂.assign`,
- when `served = ∅`, use the empty tree `⊥`; otherwise attach every facility
  `i ∈ opened' \ S₁.tree.verts` as a pendant leaf to `S₁.assign (repClient served S₂.assign i)`. -/
noncomputable def combineConCap (served : Finset V) (S₁ : ConFLSolution V) (S₂ : FLSolution V)
    (hassign₁ : ∀ j ∈ served, S₁.assign j ∈ S₁.opened) (hT₁ : IsSteinerTree S₁.opened S₁.tree) :
    ConFLSolution V := by
  classical
  let opened' := served.image S₂.assign
  let L := opened'.filter fun i => i ∉ S₁.tree.verts
  let attach := fun i => S₁.assign (repClient served S₂.assign i)
  have hdisj : Disjoint (L : Set V) S₁.tree.verts := by
    rw [Set.disjoint_left]
    intro i hi
    exact (Finset.mem_filter.1 hi).2
  have hattach : ∀ i ∈ L, attach i ∈ S₁.tree.verts := by
    intro i hi
    have hi_im : i ∈ opened' := (Finset.mem_filter.1 hi).1
    have hex : ∃ j ∈ served, S₂.assign j = i := Finset.mem_image.1 hi_im
    exact hT₁.subset_verts (hassign₁ _ (repClient_mem hex))
  exact
    { opened := opened'
      assign := S₂.assign
      tree := if served.Nonempty then attachLeaves S₁.tree L attach hdisj hattach else ⊥ }

theorem mem_combineConCap_opened_iff {served : Finset V} {S₁ : ConFLSolution V}
    {S₂ : FLSolution V} {hassign₁ : ∀ j ∈ served, S₁.assign j ∈ S₁.opened}
    {hT₁ : IsSteinerTree S₁.opened S₁.tree} {i : V} :
    i ∈ (combineConCap served S₁ S₂ hassign₁ hT₁).opened ↔ ∃ j ∈ served, S₂.assign j = i := by
  classical
  unfold combineConCap
  simp

theorem combineConCap_opened [DecidableEq V] (served : Finset V) (S₁ : ConFLSolution V)
    (S₂ : FLSolution V) (hassign₁ : ∀ j ∈ served, S₁.assign j ∈ S₁.opened)
    (hT₁ : IsSteinerTree S₁.opened S₁.tree) :
    (combineConCap served S₁ S₂ hassign₁ hT₁).opened = served.image S₂.assign := by
  ext i
  simp [mem_combineConCap_opened_iff]

theorem combineConCap_assign (served : Finset V) (S₁ : ConFLSolution V) (S₂ : FLSolution V)
    (hassign₁ : ∀ j ∈ served, S₁.assign j ∈ S₁.opened) (hT₁ : IsSteinerTree S₁.opened S₁.tree) :
    (combineConCap served S₁ S₂ hassign₁ hT₁).assign = S₂.assign := by
  classical
  unfold combineConCap
  rfl

theorem combineConCap_opened_subset {served : Finset V} {S₁ : ConFLSolution V} {S₂ : FLSolution V}
    {hassign₁ : ∀ j ∈ served, S₁.assign j ∈ S₁.opened} {hT₁ : IsSteinerTree S₁.opened S₁.tree}
    (hassign₂ : ∀ j ∈ served, S₂.assign j ∈ S₂.opened) :
    (combineConCap served S₁ S₂ hassign₁ hT₁).opened ⊆ S₂.opened := by
  intro i hi
  rcases mem_combineConCap_opened_iff.1 hi with ⟨j, hj, rfl⟩
  exact hassign₂ j hj

theorem combineConCap_assign_mem {served : Finset V} {S₁ : ConFLSolution V} {S₂ : FLSolution V}
    {hassign₁ : ∀ j ∈ served, S₁.assign j ∈ S₁.opened} {hT₁ : IsSteinerTree S₁.opened S₁.tree}
    {j : V} (hj : j ∈ served) :
    (combineConCap served S₁ S₂ hassign₁ hT₁).assign j ∈
      (combineConCap served S₁ S₂ hassign₁ hT₁).opened := by
  rw [combineConCap_assign, mem_combineConCap_opened_iff]
  exact ⟨j, hj, rfl⟩

/-- The combined Steiner tree connects all opened facilities of `combineConCap`. -/
theorem combineConCap_isSteinerTree (served : Finset V) (S₁ : ConFLSolution V)
    (S₂ : FLSolution V) (hassign₁ : ∀ j ∈ served, S₁.assign j ∈ S₁.opened)
    (hT₁ : IsSteinerTree S₁.opened S₁.tree) :
    IsSteinerTree (combineConCap served S₁ S₂ hassign₁ hT₁).opened
      (combineConCap served S₁ S₂ hassign₁ hT₁).tree := by
  classical
  unfold combineConCap
  dsimp only
  split_ifs with hne
  · set opened' := served.image S₂.assign
    set L := opened'.filter fun i => i ∉ S₁.tree.verts
    have htree := attachLeaves_isSteinerTree hT₁ L
      (fun i => S₁.assign (repClient served S₂.assign i))
      (by
        rw [Set.disjoint_left]
        intro i hi
        exact (Finset.mem_filter.1 hi).2)
      (by
        intro i hi
        exact hT₁.subset_verts
          (hassign₁ _ (repClient_mem (Finset.mem_image.1 (Finset.mem_filter.1 hi).1))))
    refine ⟨?_, htree.preconnected, htree.isAcyclic⟩
    intro i hi
    rw [attachLeaves_verts]
    by_cases hmem : i ∈ S₁.tree.verts
    · exact Or.inl hmem
    · exact Or.inr (Finset.mem_filter.2 ⟨hi, hmem⟩)
  · have hemp : served = ∅ := Finset.not_nonempty_iff_eq_empty.1 hne
    subst hemp
    simpa using isSteinerTree_bot

/-- Section 2.1 connection-cost bound: the Steiner tree cost of
`combineConCap` is at most `steinerSumCost S₁.tree + serviceCost served S₁.assign +
serviceCost served S₂.assign`. -/
theorem combineConCap_steinerSumCost_le [PseudoMetricSpace V] [Fintype V]
    (served : Finset V) (S₁ : ConFLSolution V) (S₂ : FLSolution V)
    (hassign₁ : ∀ j ∈ served, S₁.assign j ∈ S₁.opened) (hT₁ : IsSteinerTree S₁.opened S₁.tree) :
    steinerSumCost (combineConCap served S₁ S₂ hassign₁ hT₁).tree ≤
      steinerSumCost S₁.tree + serviceCost served S₁.assign + serviceCost served S₂.assign := by
  classical
  unfold combineConCap
  dsimp only
  split_ifs with hne
  · rw [steinerSumCost_attachLeaves]
    set opened' := served.image S₂.assign
    set L := opened'.filter fun i => i ∉ S₁.tree.verts
    set rep := repClient served S₂.assign
    have htri : ∑ i ∈ L, dist i (S₁.assign (rep i)) ≤
        ∑ i ∈ L, (dist (S₁.assign (rep i)) (rep i) + dist (S₂.assign (rep i)) (rep i)) := by
      apply Finset.sum_le_sum
      intro i hi
      have hex : ∃ j ∈ served, S₂.assign j = i := Finset.mem_image.1 (Finset.mem_filter.1 hi).1
      have hrep : S₂.assign (rep i) = i := repClient_assign hex
      calc
        dist i (S₁.assign (rep i)) ≤ dist i (rep i) + dist (rep i) (S₁.assign (rep i)) :=
          _root_.dist_triangle _ _ _
        _ = dist (S₁.assign (rep i)) (rep i) + dist (S₂.assign (rep i)) (rep i) := by
          rw [hrep, _root_.dist_comm (rep i) (S₁.assign (rep i)), add_comm]
    have hinj : Set.InjOn rep (L : Set V) := by
      intro i₁ hi₁ i₂ hi₂ heq
      have h1 := repClient_assign (Finset.mem_image.1 (Finset.mem_filter.1 hi₁).1)
      have h2 := repClient_assign (Finset.mem_image.1 (Finset.mem_filter.1 hi₂).1)
      calc
        i₁ = S₂.assign (rep i₁) := h1.symm
        _ = S₂.assign (rep i₂) := congrArg S₂.assign heq
        _ = i₂ := h2
    have hsub : L.image rep ⊆ served := by
      intro j hj
      rcases Finset.mem_image.1 hj with ⟨i, hi, rfl⟩
      exact repClient_mem (Finset.mem_image.1 (Finset.mem_filter.1 hi).1)
    have hsum_img :
        ∑ i ∈ L, (dist (S₁.assign (rep i)) (rep i) + dist (S₂.assign (rep i)) (rep i)) =
        ∑ j ∈ L.image rep, (dist (S₁.assign j) j + dist (S₂.assign j) j) := by
      symm
      exact Finset.sum_image fun i₁ hi₁ i₂ hi₂ heq => hinj hi₁ hi₂ heq
    have hsum_le :
        ∑ j ∈ L.image rep, (dist (S₁.assign j) j + dist (S₂.assign j) j) ≤
        ∑ j ∈ served, (dist (S₁.assign j) j + dist (S₂.assign j) j) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => add_nonneg dist_nonneg dist_nonneg
    have hsplit :
        ∑ j ∈ served, (dist (S₁.assign j) j + dist (S₂.assign j) j) =
        serviceCost served S₁.assign + serviceCost served S₂.assign := by
      rw [serviceCost_eq, serviceCost_eq, Finset.sum_add_distrib]
    linarith
  · rw [steinerSumCost_bot]
    linarith [steinerSumCost_nonneg S₁.tree, serviceCost_nonneg served S₁.assign,
      serviceCost_nonneg served S₂.assign]

/-- Section 2.1 bottleneck connection-cost bound for `ConCkC`: every edge of the combined Steiner
tree has length at most `max (steinerMaxCost S₁.tree) (serviceRadius served S₁.assign +
serviceRadius served S₂.assign)`. -/
theorem combineConCap_steinerMaxCost_le [PseudoMetricSpace V] [Fintype V]
    (served : Finset V) (S₁ : ConFLSolution V) (S₂ : FLSolution V)
    (hassign₁ : ∀ j ∈ served, S₁.assign j ∈ S₁.opened) (hT₁ : IsSteinerTree S₁.opened S₁.tree) :
    steinerMaxCost (combineConCap served S₁ S₂ hassign₁ hT₁).tree ≤
      max (steinerMaxCost S₁.tree)
        (serviceRadius served S₁.assign + serviceRadius served S₂.assign) := by
  classical
  unfold combineConCap
  dsimp only
  split_ifs with hne
  · apply steinerMaxCost_attachLeaves_le
    · exact le_max_left _ _
    · intro i hi
      have hex : ∃ j ∈ served, S₂.assign j = i := Finset.mem_image.1 (Finset.mem_filter.1 hi).1
      have hmem : repClient served S₂.assign i ∈ served := repClient_mem hex
      have hrep : S₂.assign (repClient served S₂.assign i) = i := repClient_assign hex
      refine le_max_of_le_right ?_
      calc
        dist i (S₁.assign (repClient served S₂.assign i))
            ≤ dist i (repClient served S₂.assign i) +
              dist (repClient served S₂.assign i) (S₁.assign (repClient served S₂.assign i)) :=
          _root_.dist_triangle _ _ _
        _ = dist (S₁.assign (repClient served S₂.assign i)) (repClient served S₂.assign i) +
            dist (S₂.assign (repClient served S₂.assign i)) (repClient served S₂.assign i) := by
          rw [hrep, _root_.dist_comm (repClient served S₂.assign i), add_comm]
        _ ≤ serviceRadius served S₁.assign + serviceRadius served S₂.assign :=
          add_le_add (dist_le_serviceRadius hmem) (dist_le_serviceRadius hmem)
  · rw [steinerMaxCost_bot]
    exact le_max_of_le_left (steinerMaxCost_nonneg S₁.tree)

/-- Combined total facility-location cost bound (Section 2.1, line 709):
`Cost(AS_concfl) ≤ Cost(AS_confl) + 2 · Cost(AS_cfl)`. -/
theorem combineConCap_cost_le [PseudoMetricSpace V] [Fintype V] (I : FLInstance V)
    (S₁ : ConFLSolution V) (S₂ : FLSolution V)
    (h₁ : S₁.IsConFLFeasible I) (h₂ : S₂.IsFLFeasible I) :
    (combineConCap I.clients S₁ S₂ h₁.toFL.assign_mem h₁.isSteinerTree).cost I ≤
      S₁.cost I + 2 * S₂.cost I := by
  have hsub := combineConCap_opened_subset (hassign₁ := h₁.toFL.assign_mem)
    (hT₁ := h₁.isSteinerTree) h₂.assign_mem
  have hfac_le : facilityCost I.openCost
      (combineConCap I.clients S₁ S₂ h₁.toFL.assign_mem h₁.isSteinerTree).opened ≤
      facilityCost I.openCost S₂.opened :=
    facilityCost_mono hsub fun i hi => I.openCost_nonneg i (h₂.opened_subset hi)
  have hfac₁_nonneg : 0 ≤ facilityCost I.openCost S₁.opened :=
    facilityCost_nonneg fun i hi => I.openCost_nonneg i (h₁.toFL.opened_subset hi)
  have hfac₂_nonneg : 0 ≤ facilityCost I.openCost S₂.opened :=
    facilityCost_nonneg fun i hi => I.openCost_nonneg i (h₂.opened_subset hi)
  have htree_le := combineConCap_steinerSumCost_le I.clients S₁ S₂ h₁.toFL.assign_mem
    h₁.isSteinerTree
  have hassign_eq := combineConCap_assign I.clients S₁ S₂ h₁.toFL.assign_mem h₁.isSteinerTree
  rw [ConFLSolution.cost_eq, ConFLSolution.cost_eq, FLSolution.cost_eq, FLSolution.cost_eq,
    FLSolution.cost_eq, hassign_eq]
  linarith

end CoreCombine

/-! ### Theorem 1: ConCFL, ConCkM, and ConCkFL -/

section Theorem1

variable {V : Type*} [PseudoMetricSpace V] [Fintype V]

/-- **Theorem 1 (, ConCFL case)** and **Algorithm 1**:
Given an `α`-approximate solution `S₁` for the relaxed `ConFL` instance and a `β`-approximate
solution `S₂` for the relaxed `CFL` instance with capacity violation `γ_u`, `combineConCap`
produces a `ConCFL` solution preserving capacity violation `γ_u` with cost at most
`(α + 2β) · Cost(opt)` for every exact feasible `ConCFL` solution `opt`. -/
theorem thm_ConCFL (I : CFLInstance V) {α β γ_u : ℝ} (hβ : 0 ≤ β)
    (S₁ : ConFLSolution V) (S₂ : FLSolution V)
    (hS₁_feas : S₁.IsConFLFeasible I.toFLInstance)
    (hS₁_approx : ∀ T : ConFLSolution V, T.IsConFLFeasible I.toFLInstance →
      S₁.cost I.toFLInstance ≤ α * T.cost I.toFLInstance)
    (hS₂_feas : S₂.IsCFLFeasibleWith I γ_u)
    (hS₂_approx : ∀ T : FLSolution V, T.IsCFLFeasible I →
      S₂.cost I.toFLInstance ≤ β * T.cost I.toFLInstance) :
    let S := combineConCap I.clients S₁ S₂ hS₁_feas.toFL.assign_mem hS₁_feas.isSteinerTree
    S.IsConCFLFeasibleWith I γ_u ∧
      ∀ opt : ConFLSolution V, opt.IsConCFLFeasible I →
        S.cost I.toFLInstance ≤ (α + 2 * β) * opt.cost I.toFLInstance := by
  dsimp only
  set S := combineConCap I.clients S₁ S₂ hS₁_feas.toFL.assign_mem hS₁_feas.isSteinerTree
  have hsub : S.opened ⊆ S₂.opened := combineConCap_opened_subset hS₂_feas.toFL.assign_mem
  refine ⟨⟨⟨⟨hsub.trans hS₂_feas.toFL.opened_subset, fun j hj => combineConCap_assign_mem hj⟩,
      ?_⟩, combineConCap_isSteinerTree _ _ _ _ _⟩, ?_⟩
  · intro i hi
    rw [combineConCap_assign]
    exact hS₂_feas.cap_le i (hsub hi)
  · intro opt hopt
    have hopt_confl : opt.IsConFLFeasible I.toFLInstance := ⟨hopt.toCFL.toFL, hopt.isSteinerTree⟩
    have h1 := hS₁_approx opt hopt_confl
    have h2 := hS₂_approx opt.toFLSolution hopt.toCFL
    have h2_le : opt.toFLSolution.cost I.toFLInstance ≤ opt.cost I.toFLInstance := by
      rw [ConFLSolution.cost_eq]
      linarith [steinerSumCost_nonneg opt.tree]
    have hcomb := combineConCap_cost_le I.toFLInstance S₁ S₂ hS₁_feas hS₂_feas.toFL
    have h2' : S₂.cost I.toFLInstance ≤ β * opt.cost I.toFLInstance :=
      h2.trans (mul_le_mul_of_nonneg_left h2_le hβ)
    nlinarith

/-- **Theorem 1 (, ConCkFL case)**:
Given an `α`-approximate solution `S₁` for `ConFL` and a `β`-approximate solution `S₂` for `CkFL`
with capacity violation `γ_u` and cardinality violation `γ_k`, `combineConCap` produces a
`ConCkFL` solution preserving both violations with approximation factor `α + 2β`. -/
theorem thm_ConCkFL (I : CkFLInstance V) {α β γ_u γ_k : ℝ} (hβ : 0 ≤ β)
    (S₁ : ConFLSolution V) (S₂ : FLSolution V)
    (hS₁_feas : S₁.IsConFLFeasible I.toFLInstance)
    (hS₁_approx : ∀ T : ConFLSolution V, T.IsConFLFeasible I.toFLInstance →
      S₁.cost I.toFLInstance ≤ α * T.cost I.toFLInstance)
    (hS₂_feas : S₂.IsCkFLFeasibleWith I γ_u γ_k)
    (hS₂_approx : ∀ T : FLSolution V, T.IsCkFLFeasible I →
      S₂.cost I.toFLInstance ≤ β * T.cost I.toFLInstance) :
    let S := combineConCap I.clients S₁ S₂ hS₁_feas.toFL.assign_mem hS₁_feas.isSteinerTree
    S.IsConCkFLFeasibleWith I γ_u γ_k ∧
      ∀ opt : ConFLSolution V, opt.IsConCkFLFeasible I →
        S.cost I.toFLInstance ≤ (α + 2 * β) * opt.cost I.toFLInstance := by
  dsimp only
  set S := combineConCap I.clients S₁ S₂ hS₁_feas.toFL.assign_mem hS₁_feas.isSteinerTree
  have hsub : S.opened ⊆ S₂.opened := combineConCap_opened_subset hS₂_feas.toCFL.toFL.assign_mem
  refine ⟨⟨⟨⟨⟨hsub.trans hS₂_feas.toCFL.toFL.opened_subset,
      fun j hj => combineConCap_assign_mem hj⟩, ?_⟩, ?_⟩,
      combineConCap_isSteinerTree _ _ _ _ _⟩, ?_⟩
  · intro i hi
    rw [combineConCap_assign]
    exact hS₂_feas.toCFL.cap_le i (hsub hi)
  · exact le_trans (by exact_mod_cast Finset.card_le_card hsub) hS₂_feas.card_le
  · intro opt hopt
    have hopt_confl : opt.IsConFLFeasible I.toFLInstance :=
      ⟨hopt.toCkFL.toCFL.toFL, hopt.isSteinerTree⟩
    have h1 := hS₁_approx opt hopt_confl
    have h2 := hS₂_approx opt.toFLSolution hopt.toCkFL
    have h2_le : opt.toFLSolution.cost I.toFLInstance ≤ opt.cost I.toFLInstance := by
      rw [ConFLSolution.cost_eq]
      linarith [steinerSumCost_nonneg opt.tree]
    have hcomb := combineConCap_cost_le I.toFLInstance S₁ S₂ hS₁_feas hS₂_feas.toCFL.toFL
    have h2' := h2.trans (mul_le_mul_of_nonneg_left h2_le hβ)
    nlinarith

/-- Section 2 variant of `thm_ConCkFL` using `ConkFL` (rather than
`ConFL`) as Sub-Problem 1. -/
theorem thm_ConCkFL_of_ConkFL (I : CkFLInstance V) {α β γ_u γ_k : ℝ} (hβ : 0 ≤ β)
    (S₁ : ConFLSolution V) (S₂ : FLSolution V)
    (hS₁_feas : S₁.IsConkFLFeasible I)
    (hS₁_approx : ∀ T : ConFLSolution V, T.IsConkFLFeasible I →
      S₁.cost I.toFLInstance ≤ α * T.cost I.toFLInstance)
    (hS₂_feas : S₂.IsCkFLFeasibleWith I γ_u γ_k)
    (hS₂_approx : ∀ T : FLSolution V, T.IsCkFLFeasible I →
      S₂.cost I.toFLInstance ≤ β * T.cost I.toFLInstance) :
    let S := combineConCap I.clients S₁ S₂
      hS₁_feas.toConFL.toFL.assign_mem hS₁_feas.toConFL.isSteinerTree
    S.IsConCkFLFeasibleWith I γ_u γ_k ∧
      ∀ opt : ConFLSolution V, opt.IsConCkFLFeasible I →
        S.cost I.toFLInstance ≤ (α + 2 * β) * opt.cost I.toFLInstance := by
  dsimp only
  set S := combineConCap I.clients S₁ S₂
    hS₁_feas.toConFL.toFL.assign_mem hS₁_feas.toConFL.isSteinerTree
  have hsub : S.opened ⊆ S₂.opened := combineConCap_opened_subset hS₂_feas.toCFL.toFL.assign_mem
  refine ⟨⟨⟨⟨⟨hsub.trans hS₂_feas.toCFL.toFL.opened_subset,
      fun j hj => combineConCap_assign_mem hj⟩, ?_⟩, ?_⟩,
      combineConCap_isSteinerTree _ _ _ _ _⟩, ?_⟩
  · intro i hi
    rw [combineConCap_assign]
    exact hS₂_feas.toCFL.cap_le i (hsub hi)
  · exact le_trans (by exact_mod_cast Finset.card_le_card hsub) hS₂_feas.card_le
  · intro opt hopt
    have hcard : opt.opened.card ≤ I.cardBound := by
      have h := hopt.toCkFL.card_le
      rw [one_mul] at h
      exact_mod_cast h
    have hopt_conkfl : opt.IsConkFLFeasible I :=
      ⟨⟨hopt.toCkFL.toCFL.toFL, hopt.isSteinerTree⟩, hcard⟩
    have h1 := hS₁_approx opt hopt_conkfl
    have h2 := hS₂_approx opt.toFLSolution hopt.toCkFL
    have h2_le : opt.toFLSolution.cost I.toFLInstance ≤ opt.cost I.toFLInstance := by
      rw [ConFLSolution.cost_eq]
      linarith [steinerSumCost_nonneg opt.tree]
    have hcomb := combineConCap_cost_le I.toFLInstance S₁ S₂ hS₁_feas.toConFL hS₂_feas.toCFL.toFL
    have h2' := h2.trans (mul_le_mul_of_nonneg_left h2_le hβ)
    nlinarith

/-- **Theorem 1 (, ConCkM case)**:
Given an `α`-approximate solution `S₁` for `ConFL` (with zero opening costs) and a `β`-approximate
solution `S₂` for `CkM` with capacity violation `γ_u` and cardinality violation `γ_k`,
`combineConCap` produces a `ConCkM` solution preserving both violations with approximation factor
`α + 2β`. -/
theorem thm_ConCkM (I : CkMInstance V) {α β γ_u γ_k : ℝ} (hβ : 0 ≤ β)
    (S₁ : ConFLSolution V) (S₂ : FLSolution V)
    (hS₁_feas : S₁.IsConFLFeasible I.toFLInstance)
    (hS₁_approx : ∀ T : ConFLSolution V, T.IsConFLFeasible I.toFLInstance →
      S₁.medianCost I ≤ α * T.medianCost I)
    (hS₂_feas : S₂.IsCkMFeasibleWith I γ_u γ_k)
    (hS₂_approx : ∀ T : FLSolution V, T.IsCkMFeasible I →
      S₂.medianCost I ≤ β * T.medianCost I) :
    let S := combineConCap I.clients S₁ S₂ hS₁_feas.toFL.assign_mem hS₁_feas.isSteinerTree
    S.IsConCkMFeasibleWith I γ_u γ_k ∧
      ∀ opt : ConFLSolution V, opt.IsConCkMFeasible I →
        S.medianCost I ≤ (α + 2 * β) * opt.medianCost I := by
  have h := thm_ConCkFL I.toCkFLInstance hβ S₁ S₂ hS₁_feas
    (fun T hT => by
      change S₁.cost I.toFLInstance ≤ α * T.cost I.toFLInstance
      rw [← ConFLSolution.medianCost_eq_cost, ← ConFLSolution.medianCost_eq_cost]
      exact hS₁_approx T hT)
    hS₂_feas
    (fun T hT => by
      change S₂.cost I.toFLInstance ≤ β * T.cost I.toFLInstance
      rw [← FLSolution.medianCost_eq_cost, ← FLSolution.medianCost_eq_cost]
      exact hS₂_approx T hT)
  refine ⟨h.1, fun opt hopt => ?_⟩
  rw [ConFLSolution.medianCost_eq_cost, ConFLSolution.medianCost_eq_cost]
  exact h.2 opt hopt

/-- Section 2 variant of `thm_ConCkM` using `ConkM` as Sub-Problem 1. -/
theorem thm_ConCkM_of_ConkM (I : CkMInstance V) {α β γ_u γ_k : ℝ} (hβ : 0 ≤ β)
    (S₁ : ConFLSolution V) (S₂ : FLSolution V)
    (hS₁_feas : S₁.IsConkMFeasible I)
    (hS₁_approx : ∀ T : ConFLSolution V, T.IsConkMFeasible I →
      S₁.medianCost I ≤ α * T.medianCost I)
    (hS₂_feas : S₂.IsCkMFeasibleWith I γ_u γ_k)
    (hS₂_approx : ∀ T : FLSolution V, T.IsCkMFeasible I →
      S₂.medianCost I ≤ β * T.medianCost I) :
    let S := combineConCap I.clients S₁ S₂
      hS₁_feas.toConFL.toFL.assign_mem hS₁_feas.toConFL.isSteinerTree
    S.IsConCkMFeasibleWith I γ_u γ_k ∧
      ∀ opt : ConFLSolution V, opt.IsConCkMFeasible I →
        S.medianCost I ≤ (α + 2 * β) * opt.medianCost I := by
  have h := thm_ConCkFL_of_ConkFL I.toCkFLInstance hβ S₁ S₂ hS₁_feas
    (fun T hT => by
      change S₁.cost I.toFLInstance ≤ α * T.cost I.toFLInstance
      rw [← ConFLSolution.medianCost_eq_cost, ← ConFLSolution.medianCost_eq_cost]
      exact hS₁_approx T hT)
    hS₂_feas
    (fun T hT => by
      change S₂.cost I.toFLInstance ≤ β * T.cost I.toFLInstance
      rw [← FLSolution.medianCost_eq_cost, ← FLSolution.medianCost_eq_cost]
      exact hS₂_approx T hT)
  refine ⟨h.1, fun opt hopt => ?_⟩
  rw [ConFLSolution.medianCost_eq_cost, ConFLSolution.medianCost_eq_cost]
  exact h.2 opt hopt

end Theorem1

/-! ### Theorem 2: Connected Capacitated `k`-Center -/

section Theorem2

variable {V : Type*} [PseudoMetricSpace V] [Fintype V]

/-- **Theorem 2 (, bottleneck Steiner-tree objective)**:
Given an `α`-approximate solution `S_ckc` for `CkC` (with violations `γ_u, γ_k`) and a
`β`-approximate solution `S_conkc` for `ConkC`, `combineConCap` produces a `ConCkC` solution
preserving violations `γ_u, γ_k` whose bottleneck objective `radius + max_{e ∈ E(T)} c(e)` is
bounded by `(2α + β) · Cost(opt)` for every exact feasible `ConCkC` solution `opt`. -/
theorem thm_ConCkC (I : KCenterInstance V) {α β γ_u γ_k : ℝ} (hα : 0 ≤ α)
    (S_ckc : FLSolution V) (S_conkc : ConFLSolution V)
    (hS_ckc_feas : S_ckc.IsCkCFeasibleWith I γ_u γ_k)
    (hS_ckc_approx : ∀ T : FLSolution V, T.IsCkCFeasible I →
      S_ckc.kCenterCost I ≤ α * T.kCenterCost I)
    (hS_conkc_feas : S_conkc.IsConkCFeasible I)
    (hS_conkc_approx : ∀ T : ConFLSolution V, T.IsConkCFeasible I →
      S_conkc.kCenterBottleneckCost I ≤ β * T.kCenterBottleneckCost I) :
    let S := combineConCap I.clients S_conkc S_ckc hS_conkc_feas.assign_mem
      hS_conkc_feas.isSteinerTree
    S.IsConCkCFeasibleWith I γ_u γ_k ∧
      ∀ opt : ConFLSolution V, opt.IsConCkCFeasible I →
        S.kCenterBottleneckCost I ≤ (2 * α + β) * opt.kCenterBottleneckCost I := by
  dsimp only
  set S := combineConCap I.clients S_conkc S_ckc hS_conkc_feas.assign_mem
    hS_conkc_feas.isSteinerTree
  have hsub : S.opened ⊆ S_ckc.opened := combineConCap_opened_subset hS_ckc_feas.assign_mem
  refine ⟨⟨⟨hsub.trans hS_ckc_feas.opened_subset, fun j hj => combineConCap_assign_mem hj, ?_, ?_⟩,
      combineConCap_isSteinerTree _ _ _ _ _⟩, ?_⟩
  · intro i hi
    rw [combineConCap_assign]
    exact hS_ckc_feas.cap_le i (hsub hi)
  · exact le_trans (by exact_mod_cast Finset.card_le_card hsub) hS_ckc_feas.card_le
  · intro opt hopt
    have hcard : opt.opened.card ≤ I.cardBound := by
      have h := hopt.toCkC.card_le
      rw [one_mul] at h
      exact_mod_cast h
    have hopt_conkc : opt.IsConkCFeasible I :=
      ⟨hopt.toCkC.opened_subset, hopt.toCkC.assign_mem, hcard, hopt.isSteinerTree⟩
    have h1 := hS_ckc_approx opt.toFLSolution hopt.toCkC
    have h2 := hS_conkc_approx opt hopt_conkc
    have hmax := combineConCap_steinerMaxCost_le I.clients S_conkc S_ckc
      hS_conkc_feas.assign_mem hS_conkc_feas.isSteinerTree
    have hmax_sum : steinerMaxCost S.tree ≤
        steinerMaxCost S_conkc.tree +
          (serviceRadius I.clients S_conkc.assign + serviceRadius I.clients S_ckc.assign) := by
      have h0a := steinerMaxCost_nonneg S_conkc.tree
      have h0b := add_nonneg (serviceRadius_nonneg I.clients S_conkc.assign)
        (serviceRadius_nonneg I.clients S_ckc.assign)
      exact hmax.trans (max_le (by linarith) (by linarith))
    have hrad_le : opt.toFLSolution.kCenterCost I ≤ opt.kCenterBottleneckCost I := by
      rw [FLSolution.kCenterCost_eq, ConFLSolution.kCenterBottleneckCost_eq]
      linarith [steinerMaxCost_nonneg opt.tree]
    have h1' : S_ckc.kCenterCost I ≤ α * opt.kCenterBottleneckCost I :=
      h1.trans (mul_le_mul_of_nonneg_left hrad_le hα)
    have hassign_eq := combineConCap_assign I.clients S_conkc S_ckc
      hS_conkc_feas.assign_mem hS_conkc_feas.isSteinerTree
    rw [ConFLSolution.kCenterBottleneckCost_eq, hassign_eq]
    rw [ConFLSolution.kCenterBottleneckCost_eq] at h2
    rw [FLSolution.kCenterCost_eq] at h1'
    linarith

/-- Companion variant of Theorem 2 under the pure min-max objective
`max (radius, maxEdgeCost)`, achieving factor `α + β` (hence also `≤ 2α + β` when `0 ≤ α`). -/
theorem thm_ConCkC_maxObj (I : KCenterInstance V) {α β γ_u γ_k : ℝ} (hα : 0 ≤ α)
    (S_ckc : FLSolution V) (S_conkc : ConFLSolution V)
    (hS_ckc_feas : S_ckc.IsCkCFeasibleWith I γ_u γ_k)
    (hS_ckc_approx : ∀ T : FLSolution V, T.IsCkCFeasible I →
      S_ckc.kCenterCost I ≤ α * T.kCenterCost I)
    (hS_conkc_feas : S_conkc.IsConkCFeasible I)
    (hS_conkc_approx : ∀ T : ConFLSolution V, T.IsConkCFeasible I →
      S_conkc.kCenterMaxCost I ≤ β * T.kCenterMaxCost I) :
    let S := combineConCap I.clients S_conkc S_ckc hS_conkc_feas.assign_mem
      hS_conkc_feas.isSteinerTree
    S.IsConCkCFeasibleWith I γ_u γ_k ∧
      ∀ opt : ConFLSolution V, opt.IsConCkCFeasible I →
        S.kCenterMaxCost I ≤ (α + β) * opt.kCenterMaxCost I := by
  dsimp only
  set S := combineConCap I.clients S_conkc S_ckc hS_conkc_feas.assign_mem
    hS_conkc_feas.isSteinerTree
  have hsub : S.opened ⊆ S_ckc.opened := combineConCap_opened_subset hS_ckc_feas.assign_mem
  refine ⟨⟨⟨hsub.trans hS_ckc_feas.opened_subset, fun j hj => combineConCap_assign_mem hj, ?_, ?_⟩,
      combineConCap_isSteinerTree _ _ _ _ _⟩, ?_⟩
  · intro i hi
    rw [combineConCap_assign]
    exact hS_ckc_feas.cap_le i (hsub hi)
  · exact le_trans (by exact_mod_cast Finset.card_le_card hsub) hS_ckc_feas.card_le
  · intro opt hopt
    have hcard : opt.opened.card ≤ I.cardBound := by
      have h := hopt.toCkC.card_le
      rw [one_mul] at h
      exact_mod_cast h
    have hopt_conkc : opt.IsConkCFeasible I :=
      ⟨hopt.toCkC.opened_subset, hopt.toCkC.assign_mem, hcard, hopt.isSteinerTree⟩
    have h1 := hS_ckc_approx opt.toFLSolution hopt.toCkC
    have h2 := hS_conkc_approx opt hopt_conkc
    have hmax := combineConCap_steinerMaxCost_le I.clients S_conkc S_ckc
      hS_conkc_feas.assign_mem hS_conkc_feas.isSteinerTree
    have hrad_le : opt.toFLSolution.kCenterCost I ≤ opt.kCenterMaxCost I := by
      rw [FLSolution.kCenterCost_eq, ConFLSolution.kCenterMaxCost_eq]
      exact le_max_left _ _
    have h1' : serviceRadius I.clients S_ckc.assign ≤ α * opt.kCenterMaxCost I := by
      rw [← FLSolution.kCenterCost_eq]
      exact h1.trans (mul_le_mul_of_nonneg_left hrad_le hα)
    have h2a : serviceRadius I.clients S_conkc.assign ≤ β * opt.kCenterMaxCost I := by
      rw [ConFLSolution.kCenterMaxCost_eq] at h2
      exact (le_max_left _ _).trans h2
    have h2b : steinerMaxCost S_conkc.tree ≤ β * opt.kCenterMaxCost I := by
      rw [ConFLSolution.kCenterMaxCost_eq] at h2
      exact (le_max_right _ _).trans h2
    have hassign_eq := combineConCap_assign I.clients S_conkc S_ckc
      hS_conkc_feas.assign_mem hS_conkc_feas.isSteinerTree
    have h0a : 0 ≤ α * opt.kCenterMaxCost I := (serviceRadius_nonneg _ _).trans h1'
    have h0b : 0 ≤ β * opt.kCenterMaxCost I := (serviceRadius_nonneg _ _).trans h2a
    rw [ConFLSolution.kCenterMaxCost_eq, hassign_eq]
    refine max_le (by linarith) ?_
    exact hmax.trans (max_le (by linarith) (by linarith))

end Theorem2

/-! ### Sharpness counterexample for `ConCkC` under summed Steiner-tree edge cost -/

section SumEdgeCounterexample

/-- Concrete 8-point star location space: four collocated center sites (`0, 1, 2, 3`, pairwise
distance `0`) and four leaf sites (`4, 5, 6, 7`, distance `1` from each center and `2` from each
other). -/
@[ext]
structure StarLoc where
  /-- Index in `Fin 8`. -/
  idx : Fin 8
  deriving DecidableEq

instance : Fintype StarLoc :=
  Fintype.ofEquiv (Fin 8) ⟨StarLoc.mk, StarLoc.idx, fun _ => rfl, fun _ => rfl⟩

/-- Star pseudometric distance on `StarLoc`: `0` among center copies `{0, 1, 2, 3}`, `1` between
a center copy and a leaf `{4, 5, 6, 7}`, and `2` between distinct leaves. -/
def starDist (a b : StarLoc) : ℝ :=
  if a = b then 0
  else if a.idx.val < 4 ∧ b.idx.val < 4 then 0
  else if a.idx.val < 4 ∨ b.idx.val < 4 then 1
  else 2

private lemma starDist_self (a : StarLoc) : starDist a a = 0 := by
  simp [starDist]

private lemma starDist_comm (a b : StarLoc) : starDist a b = starDist b a := by
  unfold starDist
  by_cases hab : a = b
  · subst hab; simp
  · have hba : b ≠ a := Ne.symm hab
    simp only [hab, hba, ↓reduceIte, and_comm, or_comm]

private lemma starDist_nonneg (a b : StarLoc) : 0 ≤ starDist a b := by
  unfold starDist
  split_ifs <;> norm_num

private lemma starDist_triangle (a b c : StarLoc) : starDist a c ≤ starDist a b + starDist b c := by
  by_cases hac : a = c
  · subst hac; rw [starDist_self]; exact add_nonneg (starDist_nonneg _ _) (starDist_nonneg _ _)
  by_cases hab : a = b
  · subst hab; rw [starDist_self, zero_add]
  by_cases hbc : b = c
  · subst hbc; rw [starDist_self, add_zero]
  by_cases ha : a.idx.val < 4 <;> by_cases hb : b.idx.val < 4 <;> by_cases hc : c.idx.val < 4 <;>
    · unfold starDist
      simp only [hac, hab, hbc, ha, hb, hc, and_self, and_false, and_true, or_self, or_false,
        or_true, ↓reduceIte]
      norm_num

instance : PseudoMetricSpace StarLoc where
  dist := starDist
  dist_self := by exact starDist_self
  dist_comm := by exact starDist_comm
  dist_triangle := by exact starDist_triangle

/-- Concrete `ConC4C` instance on `StarLoc`: all 8 locations are facilities with capacity `1`,
the 4 leaves `{4, 5, 6, 7}` are clients, and `k = 4`. -/
def starConCkCInstance : KCenterInstance StarLoc where
  facilities := Finset.univ
  clients := {⟨4⟩, ⟨5⟩, ⟨6⟩, ⟨7⟩}
  capacity := fun _ => 1
  cardBound := 4

/-- Under the summed Steiner-tree edge-weight objective `radius + ∑_{e ∈ E(T)} c(e)`, the
combining construction of Theorem 2 fails to achieve factor `2α + β`:
on `starConCkCInstance` (`k = 4`), optimal `C4C` (`α = 1`, radius `0`) and optimal `Con4C`
(`β = 1`, cost `1`) combine into a `ConC4C` solution of summed cost `4 > 3 = (2·1 + 1)·1`,
whereas an exact feasible `ConC4C` solution exists with summed cost `1`. -/
theorem counterexample_ConCkC_sumEdgeCost :
    ∃ (opt S_conkc : ConFLSolution StarLoc) (S_ckc : FLSolution StarLoc)
      (hS_conkc : S_conkc.IsConkCFeasible starConCkCInstance),
      opt.IsConCkCFeasible starConCkCInstance ∧
      opt.kCenterSumCost starConCkCInstance = 1 ∧
      S_ckc.IsCkCFeasible starConCkCInstance ∧
      (∀ T : FLSolution StarLoc, T.IsCkCFeasible starConCkCInstance →
        S_ckc.kCenterCost starConCkCInstance ≤ 1 * T.kCenterCost starConCkCInstance) ∧
      (∀ T : ConFLSolution StarLoc, T.IsConkCFeasible starConCkCInstance →
        S_conkc.kCenterSumCost starConCkCInstance ≤ 1 * T.kCenterSumCost starConCkCInstance) ∧
      (combineConCap starConCkCInstance.clients S_conkc S_ckc
        hS_conkc.assign_mem hS_conkc.isSteinerTree).kCenterSumCost starConCkCInstance = 4 ∧
      (2 * (1 : ℝ) + 1) * opt.kCenterSumCost starConCkCInstance <
        (combineConCap starConCkCInstance.clients S_conkc S_ckc
          hS_conkc.assign_mem hS_conkc.isSteinerTree).kCenterSumCost starConCkCInstance := by
  classical
  let T0 : (⊤ : SimpleGraph StarLoc).Subgraph :=
    (⊤ : SimpleGraph StarLoc).singletonSubgraph (⟨0⟩ : StarLoc)
  let L0 : Finset StarLoc := {⟨1⟩, ⟨2⟩, ⟨3⟩}
  have hdisj0 : Disjoint (L0 : Set StarLoc) T0.verts := by
    rw [Set.disjoint_left]
    intro x hx hmem
    have h0 : x = ⟨0⟩ := hmem
    subst h0
    simp [L0] at hx
  have hattach0 : ∀ i ∈ L0, (fun _ => (⟨0⟩ : StarLoc)) i ∈ T0.verts := fun _ _ => rfl
  let optTree := attachLeaves T0 L0 (fun _ => ⟨0⟩) hdisj0 hattach0
  let optAssign : StarLoc → StarLoc := fun j =>
    if j = ⟨4⟩ then ⟨0⟩ else if j = ⟨5⟩ then ⟨1⟩ else if j = ⟨6⟩ then ⟨2⟩ else ⟨3⟩
  let opt : ConFLSolution StarLoc :=
    { opened := {⟨0⟩, ⟨1⟩, ⟨2⟩, ⟨3⟩}
      assign := optAssign
      tree := optTree }
  let S_ckc : FLSolution StarLoc :=
    { opened := {⟨4⟩, ⟨5⟩, ⟨6⟩, ⟨7⟩}
      assign := id }
  let S_conkc : ConFLSolution StarLoc :=
    { opened := {⟨0⟩}
      assign := fun _ => ⟨0⟩
      tree := T0 }
  have hT0 : IsSteinerTree ({⟨0⟩} : Finset StarLoc) T0 :=
    isSteinerTree_singleton (⟨0⟩ : StarLoc)
  have hS_conkc : S_conkc.IsConkCFeasible starConCkCInstance := by
    refine ⟨Finset.subset_univ _, ?_, by decide, hT0⟩
    intro j _
    simp [S_conkc]
  have hT0_cost : steinerSumCost T0 = 0 := steinerSumCost_singleton (⟨0⟩ : StarLoc)
  have hopt_cost : opt.kCenterSumCost starConCkCInstance = 1 := by
    have hrad : serviceRadius starConCkCInstance.clients optAssign = 1 := by
      apply le_antisymm
      · rw [serviceRadius_le_iff (by norm_num)]
        intro j hj
        simp only [starConCkCInstance, Finset.mem_insert, Finset.mem_singleton] at hj
        rcases hj with rfl | rfl | rfl | rfl <;>
          · change starDist _ _ ≤ 1; simp [optAssign, starDist]
      · have hmem : (⟨4⟩ : StarLoc) ∈ starConCkCInstance.clients := by
          simp [starConCkCInstance]
        have hle := dist_le_serviceRadius (assign := optAssign) hmem
        have hd : dist (optAssign ⟨4⟩) ⟨4⟩ = 1 := by
          change starDist _ _ = 1; simp [optAssign, starDist]
        linarith
    have htree : steinerSumCost optTree = 0 := by
      rw [steinerSumCost_attachLeaves, hT0_cost]
      have hL0_cost : ∑ i ∈ L0, dist i (⟨0⟩ : StarLoc) = 0 := by
        apply Finset.sum_eq_zero
        intro i hi
        simp only [L0, Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl | rfl <;>
          · change starDist _ _ = 0; simp [starDist]
      linarith
    rw [ConFLSolution.kCenterSumCost_eq]
    dsimp [opt]
    linarith
  have hcomb_cost :
      (combineConCap starConCkCInstance.clients S_conkc S_ckc
        hS_conkc.assign_mem hS_conkc.isSteinerTree).kCenterSumCost starConCkCInstance = 4 := by
    have hrad0 : serviceRadius starConCkCInstance.clients
        (combineConCap starConCkCInstance.clients S_conkc S_ckc
          hS_conkc.assign_mem hS_conkc.isSteinerTree).assign = 0 := by
      rw [combineConCap_assign]
      apply le_antisymm _ (serviceRadius_nonneg _ _)
      rw [serviceRadius_le_iff le_rfl]
      intro j _; simp [S_ckc]
    have htree4 : steinerSumCost
        (combineConCap starConCkCInstance.clients S_conkc S_ckc
          hS_conkc.assign_mem hS_conkc.isSteinerTree).tree = 4 := by
      unfold combineConCap
      dsimp only
      have hne : starConCkCInstance.clients.Nonempty := ⟨⟨4⟩, by simp [starConCkCInstance]⟩
      simp only [hne, ↓reduceIte]
      rw [steinerSumCost_attachLeaves, hT0_cost, zero_add]
      have hL_eq : ∀ s : Finset StarLoc,
          (∀ x, x ∈ s ↔ x ∈ ({⟨4⟩, ⟨5⟩, ⟨6⟩, ⟨7⟩} : Finset StarLoc)) →
          ∑ i ∈ s, dist i (S_conkc.assign (repClient starConCkCInstance.clients S_ckc.assign i)) =
            4 := by
        intro s hs
        have hseq : s = {⟨4⟩, ⟨5⟩, ⟨6⟩, ⟨7⟩} := Finset.ext hs
        rw [hseq]
        simp only [S_conkc]
        rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
          Finset.sum_insert (by decide), Finset.sum_singleton]
        have h4 : dist (⟨4⟩ : StarLoc) ⟨0⟩ = 1 := by change starDist _ _ = 1; simp [starDist]
        have h5 : dist (⟨5⟩ : StarLoc) ⟨0⟩ = 1 := by change starDist _ _ = 1; simp [starDist]
        have h6 : dist (⟨6⟩ : StarLoc) ⟨0⟩ = 1 := by change starDist _ _ = 1; simp [starDist]
        have h7 : dist (⟨7⟩ : StarLoc) ⟨0⟩ = 1 := by change starDist _ _ = 1; simp [starDist]
        linarith
      apply hL_eq
      intro x
      simp only [starConCkCInstance, S_ckc, S_conkc, T0, Finset.image_id, Finset.mem_filter,
        Finset.mem_insert, Finset.mem_singleton, SimpleGraph.singletonSubgraph_verts,
        Set.mem_singleton_iff]
      constructor
      · exact fun h => h.1
      · intro hx
        refine ⟨hx, ?_⟩
        rcases hx with rfl | rfl | rfl | rfl <;> decide
    rw [ConFLSolution.kCenterSumCost_eq]
    linarith
  refine ⟨opt, S_conkc, S_ckc, hS_conkc, ?_, hopt_cost, ?_, ?_, ?_, hcomb_cost, ?_⟩
  · refine ⟨⟨Finset.subset_univ _, ?_, ?_, ?_⟩, ?_⟩
    · intro j hj
      simp only [starConCkCInstance, Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl | rfl | rfl <;> simp [opt, optAssign]
    · intro i hi
      simp only [opt, Finset.mem_insert, Finset.mem_singleton] at hi
      have hcard : clientLoad starConCkCInstance.clients optAssign i = 1 := by
        rw [clientLoad_eq]
        rcases hi with rfl | rfl | rfl | rfl <;> decide
      change (clientLoad starConCkCInstance.clients optAssign i : ℝ) ≤
        1 * (starConCkCInstance.capacity i : ℝ)
      rw [hcard]
      simp [starConCkCInstance]
    · have hcard : opt.opened.card = 4 := by dsimp only [opt]; decide
      rw [hcard]
      simp [starConCkCInstance]
    · have hst := attachLeaves_isSteinerTree hT0 L0 (fun _ => ⟨0⟩) hdisj0 hattach0
      have hunion : ({⟨0⟩} : Finset StarLoc) ∪ L0 = opt.opened := by dsimp only [opt, L0]; decide
      rwa [hunion] at hst
  · refine ⟨Finset.subset_univ _, ?_, ?_, ?_⟩
    · intro j hj; exact hj
    · intro i hi
      simp only [S_ckc, Finset.mem_insert, Finset.mem_singleton] at hi
      have hcard : clientLoad starConCkCInstance.clients id i = 1 := by
        rw [clientLoad_eq]
        rcases hi with rfl | rfl | rfl | rfl <;> decide
      change (clientLoad starConCkCInstance.clients id i : ℝ) ≤
        1 * (starConCkCInstance.capacity i : ℝ)
      rw [hcard]
      simp [starConCkCInstance]
    · have hcard : S_ckc.opened.card = 4 := by decide
      rw [hcard]
      simp [starConCkCInstance]
  · intro T _
    have hrad0 : S_ckc.kCenterCost starConCkCInstance = 0 := by
      rw [FLSolution.kCenterCost_eq]
      apply le_antisymm _ (serviceRadius_nonneg _ _)
      rw [serviceRadius_le_iff le_rfl]
      intro j _
      simp [S_ckc]
    rw [hrad0, one_mul, FLSolution.kCenterCost_eq]
    exact serviceRadius_nonneg _ _
  · intro T hT
    have hcost1 : S_conkc.kCenterSumCost starConCkCInstance = 1 := by
      have hrad : serviceRadius starConCkCInstance.clients S_conkc.assign = 1 := by
        apply le_antisymm
        · rw [serviceRadius_le_iff (by norm_num)]
          intro j hj
          simp only [starConCkCInstance, Finset.mem_insert, Finset.mem_singleton] at hj
          rcases hj with rfl | rfl | rfl | rfl <;>
            · change starDist _ _ ≤ 1; simp [S_conkc, starDist]
        · have hmem : (⟨4⟩ : StarLoc) ∈ starConCkCInstance.clients := by
            simp [starConCkCInstance]
          have hle := dist_le_serviceRadius (assign := S_conkc.assign) hmem
          have hd : dist (S_conkc.assign ⟨4⟩) ⟨4⟩ = 1 := by
            change starDist _ _ = 1; simp [S_conkc, starDist]
          linarith
      rw [ConFLSolution.kCenterSumCost_eq]
      dsimp [S_conkc]
      linarith
    rw [hcost1, one_mul]
    by_cases hrad : 1 ≤ serviceRadius starConCkCInstance.clients T.assign
    · rw [ConFLSolution.kCenterSumCost_eq]
      linarith [steinerSumCost_nonneg T.tree]
    · push Not at hrad
      have hleaf_self : ∀ k : Fin 8, 4 ≤ k.val → (⟨k⟩ : StarLoc) ∈ starConCkCInstance.clients →
          T.assign ⟨k⟩ = ⟨k⟩ := by
        intro k hk hmem
        have hlt : dist (T.assign ⟨k⟩) ⟨k⟩ < 1 :=
          (dist_le_serviceRadius hmem).trans_lt hrad
        by_contra hne
        have hge : 1 ≤ dist (T.assign ⟨k⟩) ⟨k⟩ := by
          change 1 ≤ starDist _ _
          unfold starDist
          simp only [hne, ↓reduceIte]
          split_ifs with h1 h2
          · exact False.elim (by omega : False)
          · exact le_rfl
          · norm_num
        linarith
      have h4_op : (⟨4⟩ : StarLoc) ∈ T.opened := by
        rw [← hleaf_self 4 (by omega) (by simp [starConCkCInstance])]
        exact hT.assign_mem ⟨4⟩ (by simp [starConCkCInstance])
      have h5_op : (⟨5⟩ : StarLoc) ∈ T.opened := by
        rw [← hleaf_self 5 (by omega) (by simp [starConCkCInstance])]
        exact hT.assign_mem ⟨5⟩ (by simp [starConCkCInstance])
      obtain ⟨e, heT, hecut⟩ := exists_cut_edge_of_isSteinerTree hT.isSteinerTree
        (S := {⟨4⟩}) h4_op h5_op (by simp) (by simp)
      have he_ge : 1 ≤ edgeDist e := by
        induction e using Sym2.ind with
        | _ u v =>
          rw [edgeDist_mk]
          rw [mem_cutEdges_mk_iff] at hecut
          have hne : u ≠ v := by
            rintro rfl
            rcases hecut with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact h2 h1
          have h4_end : u = ⟨4⟩ ∨ v = ⟨4⟩ := by
            rcases hecut with ⟨h1, _⟩ | ⟨h1, _⟩
            · exact Or.inl (Finset.mem_singleton.1 h1)
            · exact Or.inr (Finset.mem_singleton.1 h1)
          change 1 ≤ starDist u v
          unfold starDist
          simp only [hne, ↓reduceIte]
          split_ifs with h1 h2
          · rcases h4_end with rfl | rfl <;> exact False.elim (by simp at h1)
          · exact le_rfl
          · norm_num
      have htree_ge : 1 ≤ steinerSumCost T.tree := he_ge.trans (edgeDist_le_steinerSumCost heT)
      rw [ConFLSolution.kCenterSumCost_eq]
      linarith [serviceRadius_nonneg starConCkCInstance.clients T.assign]
  · linarith

end SumEdgeCounterexample

end Papers.arxiv_2202_06262
