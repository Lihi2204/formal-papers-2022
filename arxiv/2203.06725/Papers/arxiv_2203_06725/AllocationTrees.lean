module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Changpeng Yang, Jintao You, Xiaoming Yuan,
   Pengxiang Zhao, "Network Bandwidth Allocation Problem For Cloud Computing", arXiv:2203.06725
   (v1), https://arxiv.org/abs/2203.06725. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_06725.BandwidthModel
public import PaperLib.Combinatorics.Digraph.RootedForest
public import PaperLib.Combinatorics.Digraph.OutForest

import Mathlib.Tactic.NormNum

/-!
# Optimal Subplan Reductions and Allocation Tree Structure

This module formalizes under standard Lean axioms the structural analysis of Network Bandwidth
Allocation (NBA) plans from Section 3 of Changpeng Yang, Jintao You, Xiaoming Yuan, and
Pengxiang Zhao, *Network Bandwidth Allocation Problem For Cloud Computing* (`arXiv:2203.06725v1`):

1. **In-degree and source-reachability predicates**:
   the zero source-in-degree property `HasZeroSourceInDegree`, the at-most-one non-source in-degree
   property `HasAtMostOneInDegree`, active-node reachability from the source
   `IsSourceReachablePlan`, and nonempty destination reachability `RoutesDestsFromSource`.
2. **Sharp repaired reductions and objective equivalence**:
   - unconditional IP-feasible subplan reduction `exists_nbaIpFeasible_subplan_of_isNbaFeasible`
     establishing `HasAtMostOneInDegree` and non-increasing `nbaTotalCost` without reachability
     hypotheses, yielding equivalence of the Section 3.1 and Section 3.2 optimal objectives
     (`nbaIpOptimal_cost_eq_nbaOptimal_cost`);
   - source-reachable out-tree subplan reduction
     `exists_rootedTree_subplan_of_routesDestsFromSource` satisfying both in-degree bounds,
     `IsSourceReachablePlan`, and `RoutesDestsFromSource` whenever every active source reaches its
     nonempty destination set.
3. **Acyclicity and tree structure of allocation digraphs**:
   under `IsBinaryPlan`, `HasZeroSourceInDegree`, `HasAtMostOneInDegree`, and
   `IsSourceReachablePlan`, both `nbaPlanDigraph f t s` and `nbaActiveDigraph f t s` are rooted
   forests (`isRootedForest_nbaActiveDigraph`, `isAcyclic_toSimpleGraphInclusive_nbaActiveDigraph`),
   and when `s` has at least one outgoing arc, `nbaActiveDigraph f t s` is a rooted tree
   (`isRootedTree_nbaActiveDigraph`).
4. **Counterexamples documenting omitted hypotheses**:
   standing-assumption-compliant finite counterexamples demonstrating why `IsSourceReachablePlan`
   and `HasAtMostOneInDegree` / single-arc deletion arguments require care in the compiled source.

## Main declarations

- `Papers.arxiv_2203_06725.HasZeroSourceInDegree`,
  `Papers.arxiv_2203_06725.HasAtMostOneInDegree`,
  `Papers.arxiv_2203_06725.IsSourceReachablePlan`,
  `Papers.arxiv_2203_06725.RoutesDestsFromSource`
- `Papers.arxiv_2203_06725.exists_optimal_nba_violating_zeroSourceInDegree`,
  `Papers.arxiv_2203_06725.exists_unique_optimal_nba_violating_zeroSourceInDegree`,
  `Papers.arxiv_2203_06725.exists_optimal_nba_violating_atMostOneInDegree`
- `Papers.arxiv_2203_06725.exists_nbaIpFeasible_subplan_of_isNbaFeasible`,
  `Papers.arxiv_2203_06725.IsNbaIpOptimal.isNbaOptimal`,
  `Papers.arxiv_2203_06725.exists_isNbaIpOptimal_and_isNbaOptimal_of_feasible`,
  `Papers.arxiv_2203_06725.nbaIpOptimal_cost_eq_nbaOptimal_cost`,
  `Papers.arxiv_2203_06725.exists_rootedTree_subplan_of_routesDestsFromSource`
- `Papers.arxiv_2203_06725.exists_optimal_nbaIp_cycle_despite_inDegree_bounds`,
  `Papers.arxiv_2203_06725.exists_unique_optimal_nbaIp_disconnected_despite_inDegree_bounds`
- `Papers.arxiv_2203_06725.isOutForest_nbaPlanDigraph`,
  `Papers.arxiv_2203_06725.isRootedForest_nbaPlanDigraph`,
  `Papers.arxiv_2203_06725.isOutForest_nbaActiveDigraph`,
  `Papers.arxiv_2203_06725.isRootedForest_nbaActiveDigraph`,
  `Papers.arxiv_2203_06725.isOriented_nbaActiveDigraph`,
  `Papers.arxiv_2203_06725.isAcyclic_nbaActiveDigraph`,
  `Papers.arxiv_2203_06725.isAcyclic_toSimpleGraphInclusive_nbaActiveDigraph`,
  `Papers.arxiv_2203_06725.connected_toSimpleGraphInclusive_nbaActiveDigraph`,
  `Papers.arxiv_2203_06725.isTree_toSimpleGraphInclusive_nbaActiveDigraph`,
  `Papers.arxiv_2203_06725.isRootedTree_nbaActiveDigraph`,
  `Papers.arxiv_2203_06725.isRootedTree_nbaActiveDigraph_of_isNbaIpFeasible`

## Source correspondence

- `main.tex` (`arXiv:2203.06725v1`):
  - Section 3.1 (Observation 1, `main.tex:245–292`, Eqs. (9)–(15)): in-degree predicates
    `HasZeroSourceInDegree` and `HasAtMostOneInDegree`, subplan reduction
    `exists_nbaIpFeasible_subplan_of_isNbaFeasible`, and source-reachable out-tree reduction
    `exists_rootedTree_subplan_of_routesDestsFromSource`.
  - Section 3.2 (Proposition 1, `main.tex:308–331`): `isRootedForest_nbaPlanDigraph`,
    `isRootedForest_nbaActiveDigraph`, `isAcyclic_nbaActiveDigraph`, and
    `isAcyclic_toSimpleGraphInclusive_nbaActiveDigraph`.
  - Section 3.2 (Proposition 2, `main.tex:332–341`):
    `isTree_toSimpleGraphInclusive_nbaActiveDigraph` and `isRootedTree_nbaActiveDigraph`.

## Formalization Notes

In `arXiv:2203.06725v1` (Section 3.1–3.2, lines 245–341):
- The feasibility constraints alone do not force `s` to reach intermediate or destination nodes, so
  disconnected cycles (e.g., on `Fin 3` or `Fin 4` with `avail` restricting arcs from `s`) can
  enter `s` even on every optimal plan, violating `HasZeroSourceInDegree`.
- Under 95th-percentile billing (`p = 20`), dropping peak slots can leave a plan with in-degree `2`
  at a destination at zero total cost (`HasAtMostOneInDegree` fails on some optimal plans), and
  arbitrarily deleting one incoming arc to a destination may break flow conservation at an
  intermediate relay node unless arcs along a source-to-destination walk or cycle are preserved
  together.
- Even when an IP-optimal plan satisfies both `HasZeroSourceInDegree` and `HasAtMostOneInDegree`,
  isolated directed cycles disjoint from `s` (on `Fin 5`) or disconnected forests (on `Fin 4`) can
  occur unless active nodes are assumed reachable from `s` (`IsSourceReachablePlan`).
-/

public section

open Finset Function Relation

namespace Papers.arxiv_2203_06725

/-! ### 1. In-Degree and Source-Reachability Predicates -/

section Predicates

variable {V : Type*} {p : ℕ}

/-- Every active source `s ∈ sources t` has zero incoming arcs in slot `t` under plan `f`. -/
@[expose] def HasZeroSourceInDegree [Fintype V] (sources : Fin p → Set V)
    (f : Fin p → V → V → V → ℕ) : Prop :=
  ∀ t, ∀ s ∈ sources t, ∑ i : V, f t s i s = 0

/-- Definitional unfolding of `HasZeroSourceInDegree`. -/
lemma hasZeroSourceInDegree_def [Fintype V] (sources : Fin p → Set V)
    (f : Fin p → V → V → V → ℕ) :
    HasZeroSourceInDegree sources f =
      ∀ t, ∀ s ∈ sources t, ∑ i : V, f t s i s = 0 := rfl

/-- Characterization of `HasZeroSourceInDegree`. -/
@[simp, grind =]
theorem hasZeroSourceInDegree_iff [Fintype V] {sources : Fin p → Set V}
    {f : Fin p → V → V → V → ℕ} :
    HasZeroSourceInDegree sources f ↔
      ∀ t, ∀ s ∈ sources t, ∑ i : V, f t s i s = 0 := .rfl

/-- Every node `j ≠ s` receives at most one incoming arc from source `s` in slot `t` under `f`. -/
@[expose]
def HasAtMostOneInDegree [Fintype V] (sources : Fin p → Set V)
    (f : Fin p → V → V → V → ℕ) : Prop :=
  ∀ t, ∀ s ∈ sources t, ∀ j, j ≠ s → ∑ i : V, f t s i j ≤ 1

/-- Definitional unfolding of `HasAtMostOneInDegree`. -/
lemma hasAtMostOneInDegree_def [Fintype V] (sources : Fin p → Set V)
    (f : Fin p → V → V → V → ℕ) :
    HasAtMostOneInDegree sources f =
      ∀ t, ∀ s ∈ sources t, ∀ j, j ≠ s → ∑ i : V, f t s i j ≤ 1 := rfl

/-- Characterization of `HasAtMostOneInDegree`. -/
@[simp, grind =]
theorem hasAtMostOneInDegree_iff [Fintype V] {sources : Fin p → Set V}
    {f : Fin p → V → V → V → ℕ} :
    HasAtMostOneInDegree sources f ↔
      ∀ t, ∀ s ∈ sources t, ∀ j, j ≠ s → ∑ i : V, f t s i j ≤ 1 := .rfl

/-- Every non-isolated vertex of `nbaPlanDigraph f t s` is reachable by a directed walk from `s`
for each `t` and `s ∈ sources t`. -/
@[expose]
def IsSourceReachablePlan (sources : Fin p → Set V) (f : Fin p → V → V → V → ℕ) : Prop :=
  ∀ t, ∀ s ∈ sources t, ∀ v : V, (nbaPlanDigraph f t s).IsActive v →
    ReflTransGen (nbaPlanDigraph f t s).Adj s v

/-- Definitional unfolding of `IsSourceReachablePlan`. -/
lemma isSourceReachablePlan_def (sources : Fin p → Set V) (f : Fin p → V → V → V → ℕ) :
    IsSourceReachablePlan sources f =
      ∀ t, ∀ s ∈ sources t, ∀ v : V, (nbaPlanDigraph f t s).IsActive v →
        ReflTransGen (nbaPlanDigraph f t s).Adj s v := rfl

/-- Characterization of `IsSourceReachablePlan`. -/
@[simp, grind =]
theorem isSourceReachablePlan_iff {sources : Fin p → Set V} {f : Fin p → V → V → V → ℕ} :
    IsSourceReachablePlan sources f ↔
      ∀ t, ∀ s ∈ sources t, ∀ v : V, (nbaPlanDigraph f t s).IsActive v →
        ReflTransGen (nbaPlanDigraph f t s).Adj s v := .rfl

/-- Every active source `s ∈ sources t` has a nonempty destination set `dests t s`, all of whose
members are reachable from `s` by directed walks in `nbaPlanDigraph f t s`. -/
@[expose]
def RoutesDestsFromSource (sources : Fin p → Set V) (dests : Fin p → V → Set V)
    (f : Fin p → V → V → V → ℕ) : Prop :=
  ∀ t, ∀ s ∈ sources t, (dests t s).Nonempty ∧
    ∀ d ∈ dests t s, ReflTransGen (nbaPlanDigraph f t s).Adj s d

/-- Definitional unfolding of `RoutesDestsFromSource`. -/
lemma routesDestsFromSource_def (sources : Fin p → Set V) (dests : Fin p → V → Set V)
    (f : Fin p → V → V → V → ℕ) :
    RoutesDestsFromSource sources dests f =
      ∀ t, ∀ s ∈ sources t, (dests t s).Nonempty ∧
        ∀ d ∈ dests t s, ReflTransGen (nbaPlanDigraph f t s).Adj s d := rfl

/-- Characterization of `RoutesDestsFromSource`. -/
@[simp, grind =]
theorem routesDestsFromSource_iff {sources : Fin p → Set V} {dests : Fin p → V → Set V}
    {f : Fin p → V → V → V → ℕ} :
    RoutesDestsFromSource sources dests f ↔
      ∀ t, ∀ s ∈ sources t, (dests t s).Nonempty ∧
        ∀ d ∈ dests t s, ReflTransGen (nbaPlanDigraph f t s).Adj s d := .rfl

end Predicates

/-! ### 2. Counterexamples for In-Degree Bounds Without Reachability -/

section ObservationCounterexamples

private lemma nbaEgress_eq_nat_sum_of_only_zero {n p : ℕ} [NeZero n]
    {f : Fin p → Fin n → Fin n → Fin n → ℕ}
    (hz : ∀ t s, s ≠ 0 → ∀ i j, f t s i j = 0) (i : Fin n) (t : Fin p) :
    nbaEgress (fun _ _ ↦ 1) f i t = ((∑ j : Fin n, f t 0 i j : ℕ) : ℝ) := by
  rw [nbaEgress_apply, Finset.sum_eq_single (0 : Fin n)]
  · simp
  · intro s _ hs0; simp [hz t s hs0 i]
  · simp

private lemma nbaIngress_eq_nat_sum_of_only_zero {n p : ℕ} [NeZero n]
    {f : Fin p → Fin n → Fin n → Fin n → ℕ}
    (hz : ∀ t s, s ≠ 0 → ∀ i j, f t s i j = 0) (i : Fin n) (t : Fin p) :
    nbaIngress (fun _ _ ↦ 1) f i t = ((∑ j : Fin n, f t 0 j i : ℕ) : ℝ) := by
  rw [nbaIngress_apply, Finset.sum_eq_single (0 : Fin n)]
  · simp
  · intro s _ hs0; simp [hz t s hs0]
  · simp

private lemma nbaTotalCost_eq_zero_of_only_slot_zero {V : Type*} [Fintype V]
    {avail : Fin 20 → Digraph V} {sources : Fin 20 → Set V} {u : V → ℝ}
    {w : Fin 20 → V → ℝ} {f : Fin 20 → V → V → V → ℕ}
    (hbin : IsBinaryPlan avail sources f) (hw : ∀ t, ∀ s ∈ sources t, 0 ≤ w t s)
    (hz : ∀ t : Fin 20, t ≠ 0 → ∀ s i j, f t s i j = 0) :
    nbaTotalCost u w f = 0 := by
  have hp_e : ∀ i : V, percentile95 (nbaEgress w f i) = 0 := fun i ↦ by
    refine percentile95_eq_zero_of_card_pos_le (fun t ↦ nbaEgress_nonneg hbin (hw t) i) ?_
    have hsub : (Finset.univ.filter fun t : Fin 20 ↦ 0 < nbaEgress w f i t) ⊆ {0} := by
      intro t ht
      simp only [mem_filter, mem_univ, true_and] at ht
      by_contra hne
      simp only [mem_singleton] at hne
      have h0 : nbaEgress w f i t = 0 := by simp [nbaEgress_apply, hz t hne]
      linarith
    exact (Finset.card_le_card hsub).trans (by decide)
  have hp_i : ∀ i : V, percentile95 (nbaIngress w f i) = 0 := fun i ↦ by
    refine percentile95_eq_zero_of_card_pos_le (fun t ↦ nbaIngress_nonneg hbin (hw t) i) ?_
    have hsub : (Finset.univ.filter fun t : Fin 20 ↦ 0 < nbaIngress w f i t) ⊆ {0} := by
      intro t ht
      simp only [mem_filter, mem_univ, true_and] at ht
      by_contra hne
      simp only [mem_singleton] at hne
      have h0 : nbaIngress w f i t = 0 := by simp [nbaIngress_apply, hz t hne]
      linarith
    exact (Finset.card_le_card hsub).trans (by decide)
  rw [nbaTotalCost_apply]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  simp [nbaNodeCost_apply, hp_e i, hp_i i]

private lemma not_acyclic_of_three_cycle {V : Type*} {p : ℕ} [NeZero p]
    {f : Fin p → V → V → V → ℕ} {s a b c : V}
    (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a)
    (f1 : f 0 s a b = 1) (f2 : f 0 s b c = 1) (f3 : f 0 s c a = 1) :
    ¬ (nbaActiveDigraph f 0 s).IsAcyclic ∧
      ¬ (nbaActiveDigraph f 0 s).toSimpleGraphInclusive.IsAcyclic := by
  have ha : (nbaPlanDigraph f 0 s).IsActive a := ⟨b, .inl f1⟩
  have hb : (nbaPlanDigraph f 0 s).IsActive b := ⟨c, .inl f2⟩
  have hc : (nbaPlanDigraph f 0 s).IsActive c := ⟨a, .inl f3⟩
  let va : {v : V // (nbaPlanDigraph f 0 s).IsActive v} := ⟨a, ha⟩
  let vb : {v : V // (nbaPlanDigraph f 0 s).IsActive v} := ⟨b, hb⟩
  let vc : {v : V // (nbaPlanDigraph f 0 s).IsActive v} := ⟨c, hc⟩
  have h1 : (nbaActiveDigraph f 0 s).Adj va vb := Digraph.induce_adj.mpr f1
  have h2 : (nbaActiveDigraph f 0 s).Adj vb vc := Digraph.induce_adj.mpr f2
  have h3 : (nbaActiveDigraph f 0 s).Adj vc va := Digraph.induce_adj.mpr f3
  refine ⟨fun hacyc ↦ hacyc va (((TransGen.single h1).tail h2).tail h3), fun hacyc ↦ ?_⟩
  have hw1 : (nbaActiveDigraph f 0 s).toSimpleGraphInclusive.Adj va vb :=
    ⟨fun h ↦ hab (congrArg Subtype.val h), .inl h1⟩
  have hw2 : (nbaActiveDigraph f 0 s).toSimpleGraphInclusive.Adj vb vc :=
    ⟨fun h ↦ hbc (congrArg Subtype.val h), .inl h2⟩
  have hw3 : (nbaActiveDigraph f 0 s).toSimpleGraphInclusive.Adj vc va :=
    ⟨fun h ↦ hca (congrArg Subtype.val h), .inl h3⟩
  let cyc := SimpleGraph.Walk.cons hw1 (SimpleGraph.Walk.cons hw2 (SimpleGraph.Walk.cons hw3 .nil))
  exact hacyc cyc (SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length.mpr
    ⟨SimpleGraph.Walk.IsPath.mk' (by simp [cyc, va, vb, vc, hbc, hca, hab.symm]), by simp [cyc]⟩)

/-- Standing-assumption-compliant counterexample on `Fin 3` (`p = 1`) to zero source in-degree
under optimality: the directed 3-cycle `0 → 1 → 2 → 0` is both `IsNbaOptimal` and `IsNbaIpOptimal`
with cost `3`, yet enters source `0` (`¬ HasZeroSourceInDegree`) and contains a 3-cycle in
`nbaActiveDigraph`. -/
theorem exists_optimal_nba_violating_zeroSourceInDegree :
    ∃ (u cIn cOut : Fin 3 → ℝ) (avail : Fin 1 → Digraph (Fin 3))
      (sources : Fin 1 → Set (Fin 3)) (dests : Fin 1 → Fin 3 → Set (Fin 3))
      (w : Fin 1 → Fin 3 → ℝ) (f : Fin 1 → Fin 3 → Fin 3 → Fin 3 → ℕ),
      (∀ i, 0 < u i) ∧ (∀ i, 0 < cIn i) ∧ (∀ i, 0 < cOut i) ∧
        (∀ t, ∀ s ∈ sources t, 0 < w t s) ∧ (∀ t, (avail t).IsLoopless) ∧
        (∀ t, ∀ s ∈ sources t, s ∉ dests t s) ∧
        (∀ t, ∀ s ∈ sources t, (dests t s).Nonempty) ∧
        IsNbaOptimal u avail sources dests w cIn cOut f ∧
        IsNbaIpOptimal u avail sources dests w cIn cOut f ∧
        ¬ HasZeroSourceInDegree sources f ∧
        ¬ (nbaActiveDigraph f 0 0).IsAcyclic ∧
        ¬ (nbaActiveDigraph f 0 0).toSimpleGraphInclusive.IsAcyclic := by
  let u : Fin 3 → ℝ := fun _ ↦ 1
  let cIn : Fin 3 → ℝ := fun _ ↦ 10
  let cOut : Fin 3 → ℝ := fun _ ↦ 10
  let avail : Fin 1 → Digraph (Fin 3) := fun _ ↦ (⊤ : Digraph (Fin 3)).loopless
  let sources : Fin 1 → Set (Fin 3) := fun _ ↦ {0}
  let dests : Fin 1 → Fin 3 → Set (Fin 3) := fun _ s ↦ if s = 0 then {1, 2} else ∅
  let w : Fin 1 → Fin 3 → ℝ := fun _ _ ↦ 1
  let f : Fin 1 → Fin 3 → Fin 3 → Fin 3 → ℕ :=
    fun _ s i j ↦
      if s = 0 ∧ ((i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 0)) then 1 else 0
  have hfz : ∀ t s, s ≠ 0 → ∀ i j, f t s i j = 0 := fun _ _ hs0 _ _ ↦ by simp [f, hs0]
  have hnat_out : ∀ i : Fin 3, ∑ j : Fin 3, f 0 0 i j = 1 := by decide
  have hnat_in : ∀ i : Fin 3, ∑ j : Fin 3, f 0 0 j i = 1 := by decide
  have hf_ip : IsNbaIpFeasible avail sources dests w cIn cOut f := by
    refine ⟨⟨fun _ _ _ _ ↦ by dsimp [f]; split_ifs <;> omega, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
    · intro t s i j hne
      dsimp [f] at hne
      split_ifs at hne with h
      · refine ⟨h.1, ?_⟩
        simp only [avail, Digraph.loopless_adj, Digraph.top_adj, true_and]
        rcases h.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
      · exact (hne rfl).elim
    · intro t s hs; rcases Set.mem_singleton_iff.mp hs with rfl; decide
    · intro t s hs j hj
      rcases Set.mem_singleton_iff.mp hs with rfl
      simp only [dests, ↓reduceIte, Set.mem_insert_iff, Set.mem_singleton_iff] at hj
      rcases hj with rfl | rfl <;> decide
    · intro t i; rcases Fin.eq_zero t with rfl
      rw [nbaEgress_eq_nat_sum_of_only_zero hfz, hnat_out i]; dsimp [cOut]; norm_num
    · intro t i; rcases Fin.eq_zero t with rfl
      rw [nbaIngress_eq_nat_sum_of_only_zero hfz, hnat_in i]; dsimp [cIn]; norm_num
    · intro t s hs j hj
      rcases Set.mem_singleton_iff.mp hs with rfl
      simp only [dests, ↓reduceIte, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hj
      rcases Fin.eq_zero t with rfl
      exact (by decide : ∀ j : Fin 3, j ≠ 1 → j ≠ 2 →
        ∑ i : Fin 3, f 0 0 i j ≤ ∑ k : Fin 3, f 0 0 j k) j hj.1 hj.2
  have hcost_f : nbaTotalCost u w f = 3 := by
    have he : ∀ i : Fin 3, nbaEgress w f i = fun _ ↦ 1 := fun i ↦ funext fun t ↦ by
      rcases Fin.eq_zero t with rfl
      rw [nbaEgress_eq_nat_sum_of_only_zero hfz, hnat_out i]; norm_num
    have hi : ∀ i : Fin 3, nbaIngress w f i = fun _ ↦ 1 := fun i ↦ funext fun t ↦ by
      rcases Fin.eq_zero t with rfl
      rw [nbaIngress_eq_nat_sum_of_only_zero hfz, hnat_in i]; norm_num
    rw [nbaTotalCost_apply, Fin.sum_univ_three]
    simp only [nbaNodeCost_apply, u, he, hi, percentile95_const]; norm_num
  have hcost_ge : ∀ f', IsNbaFeasible avail sources dests w cIn cOut f' →
      3 ≤ nbaTotalCost u w f' := fun f' hf' ↦ by
    have h0out : (1 : ℝ) ≤ nbaEgress w f' 0 0 := by
      rw [nbaEgress_apply, Fin.sum_univ_three]
      have h0le : (1 : ℝ) ≤ ∑ j : Fin 3, (f' 0 0 0 j : ℝ) := by
        exact_mod_cast hf'.source_out 0 (Set.mem_singleton 0)
      have hnn : ∀ s : Fin 3, 0 ≤ w 0 s * ∑ j : Fin 3, (f' 0 s 0 j : ℝ) := fun s ↦
        mul_nonneg zero_le_one (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)
      have h1nn := hnn 1; have h2nn := hnn 2; dsimp [w] at h1nn h2nn ⊢; linarith
    have hin_ge : ∀ d : Fin 3, d = 1 ∨ d = 2 → (1 : ℝ) ≤ nbaIngress w f' d 0 := fun d hd ↦ by
      rw [nbaIngress_apply, Fin.sum_univ_three]
      have hmem : d ∈ dests 0 0 := by rcases hd with rfl | rfl <;> simp [dests]
      have hdle : (1 : ℝ) ≤ ∑ i : Fin 3, (f' 0 0 i d : ℝ) := by
        exact_mod_cast hf'.dest_in 0 (Set.mem_singleton 0) hmem
      have hnn : ∀ s : Fin 3, 0 ≤ w 0 s * ∑ i : Fin 3, (f' 0 s i d : ℝ) := fun s ↦
        mul_nonneg zero_le_one (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)
      have h1nn := hnn 1; have h2nn := hnn 2; dsimp [w] at h1nn h2nn ⊢; linarith
    have hc0 : 1 ≤ nbaNodeCost u w f' 0 := by
      rw [nbaNodeCost_apply]; dsimp [u]; rw [one_mul, le_max_iff]
      exact .inl (by simpa [percentile95_fin_one] using h0out)
    have hc1 : 1 ≤ nbaNodeCost u w f' 1 := by
      rw [nbaNodeCost_apply]; dsimp [u]; rw [one_mul, le_max_iff]
      exact .inr (by simpa [percentile95_fin_one] using hin_ge 1 (.inl rfl))
    have hc2 : 1 ≤ nbaNodeCost u w f' 2 := by
      rw [nbaNodeCost_apply]; dsimp [u]; rw [one_mul, le_max_iff]
      exact .inr (by simpa [percentile95_fin_one] using hin_ge 2 (.inr rfl))
    rw [nbaTotalCost_apply, Fin.sum_univ_three]; linarith
  have hcyc := not_acyclic_of_three_cycle (f := f) (s := 0) (a := (0 : Fin 3)) (b := 1) (c := 2)
    (by decide) (by decide) (by decide) (by simp [f]) (by simp [f]) (by simp [f])
  refine ⟨u, cIn, cOut, avail, sources, dests, w, f,
    fun _ ↦ zero_lt_one, fun _ ↦ by norm_num, fun _ ↦ by norm_num,
    fun _ _ _ ↦ zero_lt_one, fun _ ↦ Digraph.isLoopless_loopless _,
    fun _ s hs ↦ ?_, fun _ s hs ↦ ?_,
    ⟨hf_ip.isNbaFeasible, fun f' hf' ↦ hcost_f.symm ▸ hcost_ge f' hf'⟩,
    ⟨hf_ip, fun f' hf' ↦ hcost_f.symm ▸ hcost_ge f' hf'.isNbaFeasible⟩,
    ?_, hcyc.1, hcyc.2⟩
  · rcases Set.mem_singleton_iff.mp hs with rfl; simp [dests]
  · rcases Set.mem_singleton_iff.mp hs with rfl; exact ⟨1, by simp [dests]⟩
  · intro h0; have hsum := h0 0 0 (Set.mem_singleton 0); rw [Fin.sum_univ_three] at hsum
    simp [f] at hsum

/-- Standing-assumption-compliant counterexample on `Fin 4` (`p = 1`) showing that without
source reachability, zero source in-degree fails even existentially: an IP-feasible plan exists,
yet every NBA-feasible (hence every optimal and IP-optimal) plan has `f 0 0 1 0 = 1`, violating
`HasZeroSourceInDegree`. -/
theorem exists_unique_optimal_nba_violating_zeroSourceInDegree :
    ∃ (u cIn cOut : Fin 4 → ℝ) (avail : Fin 1 → Digraph (Fin 4))
      (sources : Fin 1 → Set (Fin 4)) (dests : Fin 1 → Fin 4 → Set (Fin 4))
      (w : Fin 1 → Fin 4 → ℝ),
      (∀ i, 0 < u i) ∧ (∀ i, 0 < cIn i) ∧ (∀ i, 0 < cOut i) ∧
        (∀ t, ∀ s ∈ sources t, 0 < w t s) ∧ (∀ t, (avail t).IsLoopless) ∧
        (∀ t, ∀ s ∈ sources t, s ∉ dests t s) ∧
        (∀ t, ∀ s ∈ sources t, (dests t s).Nonempty) ∧
        (∃ f, IsNbaIpOptimal u avail sources dests w cIn cOut f) ∧
        (∃ f, IsNbaOptimal u avail sources dests w cIn cOut f) ∧
        (∀ f, IsNbaFeasible avail sources dests w cIn cOut f →
          ¬ HasZeroSourceInDegree sources f) := by
  let u : Fin 4 → ℝ := fun _ ↦ 1
  let cIn : Fin 4 → ℝ := fun _ ↦ 10
  let cOut : Fin 4 → ℝ := fun _ ↦ 10
  let avail : Fin 1 → Digraph (Fin 4) := fun _ ↦ Digraph.ofArcSet {(0, 1), (1, 0), (2, 3)}
  let sources : Fin 1 → Set (Fin 4) := fun _ ↦ {0}
  let dests : Fin 1 → Fin 4 → Set (Fin 4) := fun _ s ↦ if s = 0 then {3} else ∅
  let w : Fin 1 → Fin 4 → ℝ := fun _ _ ↦ 1
  let f₀ : Fin 1 → Fin 4 → Fin 4 → Fin 4 → ℕ :=
    fun _ s i j ↦
      if s = 0 ∧ ((i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 2 ∧ j = 3)) then 1 else 0
  have hfz : ∀ t s, s ≠ 0 → ∀ i j, f₀ t s i j = 0 := fun _ _ hs0 _ _ ↦ by simp [f₀, hs0]
  have hf₀_ip : IsNbaIpFeasible avail sources dests w cIn cOut f₀ := by
    refine ⟨⟨fun _ _ _ _ ↦ by dsimp [f₀]; split_ifs <;> omega, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
    · intro t s i j hne
      dsimp [f₀] at hne
      split_ifs at hne with h
      · refine ⟨h.1, ?_⟩
        rcases h.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [avail]
      · exact (hne rfl).elim
    · intro t s hs; rcases Set.mem_singleton_iff.mp hs with rfl; decide
    · intro t s hs j hj
      rcases Set.mem_singleton_iff.mp hs with rfl
      simp only [dests, ↓reduceIte, Set.mem_singleton_iff] at hj; subst hj; decide
    · intro t i; rcases Fin.eq_zero t with rfl
      rw [nbaEgress_eq_nat_sum_of_only_zero hfz]; dsimp [cOut]
      exact_mod_cast (by decide : ∀ i : Fin 4, ∑ j : Fin 4, f₀ 0 0 i j ≤ 10) i
    · intro t i; rcases Fin.eq_zero t with rfl
      rw [nbaIngress_eq_nat_sum_of_only_zero hfz]; dsimp [cIn]
      exact_mod_cast (by decide : ∀ i : Fin 4, ∑ j : Fin 4, f₀ 0 0 j i ≤ 10) i
    · intro t s hs j hj
      rcases Set.mem_singleton_iff.mp hs with rfl; rcases Fin.eq_zero t with rfl
      simp only [dests, ↓reduceIte, Set.mem_singleton_iff] at hj
      exact (by decide : ∀ j : Fin 4, j ≠ 3 →
        ∑ i : Fin 4, f₀ 0 0 i j ≤ ∑ k : Fin 4, f₀ 0 0 j k) j hj
  refine ⟨u, cIn, cOut, avail, sources, dests, w,
    fun _ ↦ zero_lt_one, fun _ ↦ by norm_num, fun _ ↦ by norm_num,
    fun _ _ _ ↦ zero_lt_one, fun _ v hvv ↦ ?_,
    fun _ s hs ↦ ?_, fun _ s hs ↦ ?_,
    exists_isNbaIpOptimal_of_feasible u avail sources dests w cIn cOut ⟨f₀, hf₀_ip⟩,
    exists_isNbaOptimal_of_feasible u avail sources dests w cIn cOut ⟨f₀, hf₀_ip.isNbaFeasible⟩,
    fun f hf h0 ↦ ?_⟩
  · simp only [avail, Digraph.ofArcSet_adj, Set.mem_insert_iff, Set.mem_singleton_iff,
      Prod.mk.injEq] at hvv
    rcases hvv with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> exact absurd h (by decide)
  · rcases Set.mem_singleton_iff.mp hs with rfl; simp [dests]
  · rcases Set.mem_singleton_iff.mp hs with rfl; exact ⟨3, by simp [dests]⟩
  · have hbin := hf.isBinaryPlan
    have h00 : f 0 0 0 0 = 0 := hbin.eq_zero_of_not_adj 0 (by simp [avail])
    have h02 : f 0 0 0 2 = 0 := hbin.eq_zero_of_not_adj 0 (by simp [avail])
    have h03 : f 0 0 0 3 = 0 := hbin.eq_zero_of_not_adj 0 (by simp [avail])
    have h11 : f 0 0 1 1 = 0 := hbin.eq_zero_of_not_adj 0 (by simp [avail])
    have h12 : f 0 0 1 2 = 0 := hbin.eq_zero_of_not_adj 0 (by simp [avail])
    have h13 : f 0 0 1 3 = 0 := hbin.eq_zero_of_not_adj 0 (by simp [avail])
    have hsrc_out := hf.source_out 0 (Set.mem_singleton 0)
    have hflow1 := hf.flow_le 0 (Set.mem_singleton 0) (j := 1) (by simp [dests])
    have hsum0 := h0 0 0 (Set.mem_singleton 0)
    rw [Fin.sum_univ_four, h00, h02, h03] at hsrc_out
    rw [Fin.sum_univ_four, Fin.sum_univ_four, h11, h12, h13] at hflow1
    rw [Fin.sum_univ_four] at hsum0; omega

/-- Standing-assumption-compliant counterexample on `Fin 3` (`p = 20`, 95th-percentile billing)
showing that an `IsNbaOptimal` plan can violate `HasAtMostOneInDegree` at zero total cost
(arcs `{(0,1), (1,2), (0,2)}` in slot `0`), and naively deleting the incoming destination arc
`(1, 2)` leaves relay `1 ∉ dests 0 0` violating flow conservation (`¬ IsNbaFeasible`). -/
theorem exists_optimal_nba_violating_atMostOneInDegree :
    ∃ (u cIn cOut : Fin 3 → ℝ) (avail : Fin 20 → Digraph (Fin 3))
      (sources : Fin 20 → Set (Fin 3)) (dests : Fin 20 → Fin 3 → Set (Fin 3))
      (w : Fin 20 → Fin 3 → ℝ) (f : Fin 20 → Fin 3 → Fin 3 → Fin 3 → ℕ),
      (∀ i, 0 < u i) ∧ (∀ i, 0 < cIn i) ∧ (∀ i, 0 < cOut i) ∧
        (∀ t, ∀ s ∈ sources t, 0 < w t s) ∧ (∀ t, (avail t).IsLoopless) ∧
        (∀ t, ∀ s ∈ sources t, s ∉ dests t s) ∧
        (∀ t, ∀ s ∈ sources t, (dests t s).Nonempty) ∧
        IsNbaOptimal u avail sources dests w cIn cOut f ∧
        ¬ HasAtMostOneInDegree sources f ∧
        ¬ IsNbaFeasible avail sources dests w cIn cOut
          (fun t s i j ↦ if t = 0 ∧ s = 0 ∧ i = 1 ∧ j = 2 then 0 else f t s i j) := by
  let u : Fin 3 → ℝ := fun _ ↦ 1
  let cIn : Fin 3 → ℝ := fun _ ↦ 10
  let cOut : Fin 3 → ℝ := fun _ ↦ 10
  let avail : Fin 20 → Digraph (Fin 3) := fun _ ↦ (⊤ : Digraph (Fin 3)).loopless
  let sources : Fin 20 → Set (Fin 3) := fun t ↦ if t = 0 then {0} else ∅
  let dests : Fin 20 → Fin 3 → Set (Fin 3) := fun t s ↦ if t = 0 ∧ s = 0 then {2} else ∅
  let w : Fin 20 → Fin 3 → ℝ := fun _ _ ↦ 1
  let f : Fin 20 → Fin 3 → Fin 3 → Fin 3 → ℕ :=
    fun t s i j ↦
      if t = 0 ∧ s = 0 ∧ ((i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 0 ∧ j = 2)) then 1 else 0
  have hfz : ∀ t s, s ≠ 0 → ∀ i j, f t s i j = 0 := fun _ _ hs0 _ _ ↦ by simp [f, hs0]
  have hf_feas : IsNbaFeasible avail sources dests w cIn cOut f := by
    refine ⟨⟨fun _ _ _ _ ↦ by dsimp [f]; split_ifs <;> omega, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
    · intro t s i j hne
      dsimp [f] at hne
      split_ifs at hne with h
      · refine ⟨by simp [sources, h.1, h.2.1], ?_⟩
        simp only [avail, Digraph.loopless_adj, Digraph.top_adj, true_and]
        rcases h.2.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
      · exact (hne rfl).elim
    · intro t s hs
      rcases eq_or_ne t 0 with rfl | ht; swap; · exact absurd hs (by simp [sources, ht])
      simp only [sources, ↓reduceIte, Set.mem_singleton_iff] at hs; subst hs; decide
    · intro t s hs j hj
      rcases eq_or_ne t 0 with rfl | ht; swap; · exact absurd hs (by simp [sources, ht])
      simp only [sources, ↓reduceIte, Set.mem_singleton_iff] at hs; subst hs
      simp only [dests, ↓reduceIte, and_self, Set.mem_singleton_iff] at hj; subst hj; decide
    · intro t i
      rcases eq_or_ne t 0 with rfl | ht; swap; · simp [nbaEgress_apply, f, ht, cOut]
      rw [nbaEgress_eq_nat_sum_of_only_zero hfz]; dsimp [cOut]
      exact_mod_cast (by decide : ∀ i : Fin 3, ∑ j : Fin 3, f 0 0 i j ≤ 10) i
    · intro t i
      rcases eq_or_ne t 0 with rfl | ht; swap; · simp [nbaIngress_apply, f, ht, cIn]
      rw [nbaIngress_eq_nat_sum_of_only_zero hfz]; dsimp [cIn]
      exact_mod_cast (by decide : ∀ i : Fin 3, ∑ j : Fin 3, f 0 0 j i ≤ 10) i
    · intro t s hs j hj
      rcases eq_or_ne t 0 with rfl | ht; swap; · exact absurd hs (by simp [sources, ht])
      simp only [sources, ↓reduceIte, Set.mem_singleton_iff] at hs; subst hs
      simp only [dests, ↓reduceIte, and_self, Set.mem_singleton_iff] at hj
      exact (by decide : ∀ j : Fin 3, j ≠ 2 →
        ∑ i : Fin 3, f 0 0 i j ≤ ∑ k : Fin 3, f 0 0 j k) j hj
  have hcost_f : nbaTotalCost u w f = 0 :=
    nbaTotalCost_eq_zero_of_only_slot_zero hf_feas.isBinaryPlan (fun _ _ _ ↦ zero_le_one)
      fun t ht s i j ↦ by simp [f, ht]
  refine ⟨u, cIn, cOut, avail, sources, dests, w, f,
    fun _ ↦ zero_lt_one, fun _ ↦ by norm_num, fun _ ↦ by norm_num,
    fun _ _ _ ↦ zero_lt_one, fun _ ↦ Digraph.isLoopless_loopless _,
    fun t s hs ↦ ?_, fun t s hs ↦ ?_,
    ⟨hf_feas, fun f' hf' ↦ hcost_f.symm ▸
      nbaTotalCost_nonneg hf'.isBinaryPlan (fun _ ↦ zero_le_one) (fun _ _ _ ↦ zero_le_one)⟩,
    ?_, ?_⟩
  · rcases eq_or_ne t 0 with rfl | ht; swap; · exact absurd hs (by simp [sources, ht])
    simp only [sources, ↓reduceIte, Set.mem_singleton_iff] at hs; subst hs; simp [dests]
  · rcases eq_or_ne t 0 with rfl | ht; swap; · exact absurd hs (by simp [sources, ht])
    simp only [sources, ↓reduceIte, Set.mem_singleton_iff] at hs; subst hs
    exact ⟨2, by simp [dests]⟩
  · intro h1; have hsum := h1 0 0 (by simp [sources]) 2 (by decide)
    rw [Fin.sum_univ_three] at hsum; simp [f] at hsum
  · intro hdel
    have hflow1 := hdel.flow_le 0 (s := 0) (by simp [sources]) (j := 1) (by simp [dests])
    rw [Fin.sum_univ_three, Fin.sum_univ_three] at hflow1; simp [f] at hflow1

end ObservationCounterexamples

/-! ### 3. Sharp Repaired Observation 1 and Objective Equivalence -/

section ObservationRepairs

private def walkDigraph {V : Type*} (D : Digraph V) {a b : V}
    (q : TauCeti.ArrowWalk D.AdjHom a b) : Digraph V where
  Adj x y := ∃ e : D.AdjHom x y, ⟨x, y, e⟩ ∈ q.arrows

private lemma walkDigraph_le {V : Type*} (D : Digraph V) {a b : V}
    (q : TauCeti.ArrowWalk D.AdjHom a b) : walkDigraph D q ≤ D :=
  fun _ _ ⟨e, _⟩ ↦ e.down

private lemma eq_of_mem_list_nodup_target {V : Type*} {D : Digraph V}
    {L : List (Σ x y, D.AdjHom x y)} (hnodup : (L.map (·.2.1)).Nodup)
    {a b : Σ x y, D.AdjHom x y} (ha : a ∈ L) (hb : b ∈ L) (heq : a.2.1 = b.2.1) : a = b := by
  induction L with
  | nil => simp at ha
  | cons c cs ih =>
    rw [List.map_cons, List.nodup_cons] at hnodup
    rw [List.mem_cons] at ha hb
    rcases ha with rfl | ha <;> rcases hb with rfl | hb
    · rfl
    · exact absurd (heq ▸ List.mem_map_of_mem (f := fun z ↦ z.2.1) hb) hnodup.1
    · exact absurd (heq.symm ▸ List.mem_map_of_mem (f := fun z ↦ z.2.1) ha) hnodup.1
    · exact ih hnodup.2 ha hb

private lemma walkDigraph_inDegree_le_one {V : Type*} [Fintype V] {D : Digraph V} {a b : V}
    {q : TauCeti.ArrowWalk D.AdjHom a b} (hq : q.vertices.tail.Nodup) (j : V) :
    (walkDigraph D q).inDegree j ≤ 1 := by
  rw [Digraph.inDegree_def, Set.ncard_le_one_iff (Set.toFinite _)]
  intro x₁ x₂ hx₁ hx₂
  obtain ⟨e₁, h₁⟩ := hx₁
  obtain ⟨e₂, h₂⟩ := hx₂
  have hmap : (q.arrows.map (·.2.1)).Nodup := by
    rw [TauCeti.ArrowWalk.map_target_arrows]
    exact hq
  have heq := eq_of_mem_list_nodup_target hmap h₁ h₂ rfl
  exact (Sigma.mk.inj_iff.mp heq).1

private lemma walkDigraph_exists_adj_out_of_ne {V : Type*} {D : Digraph V} {a b : V}
    (p : TauCeti.ArrowWalk D.AdjHom a b) (hne : a ≠ b) :
    ∃ y, (walkDigraph D p).Adj a y := by
  obtain ⟨x, y, e, he, hx, _⟩ :=
    TauCeti.ArrowWalk.exists_mem_arrows_source_mem_target_notMem (C := {a}) p rfl
      (by simpa using hne.symm)
  rcases Set.mem_singleton_iff.mp hx with rfl
  exact ⟨y, e, he⟩

private lemma walkDigraph_exists_adj_out_of_length_pos {V : Type*} {D : Digraph V} {a b : V}
    (p : TauCeti.ArrowWalk D.AdjHom a b) (hlen : 0 < p.length) :
    ∃ y, (walkDigraph D p).Adj a y := by
  cases p with
  | nil => simp at hlen
  | @cons u _ q e =>
    by_cases hau : a = u
    · subst hau
      exact ⟨b, e, by simp⟩
    · obtain ⟨y, e', he'⟩ := walkDigraph_exists_adj_out_of_ne q hau
      exact ⟨y, e', by simp [he']⟩

private lemma walkDigraph_inDegree_le_outDegree {V : Type*} [Fintype V] {D : Digraph V} {a b : V}
    {q : TauCeti.ArrowWalk D.AdjHom a b} (hq : q.vertices.tail.Nodup) {j : V}
    (hjb : j ≠ b ∨ a = b) :
    (walkDigraph D q).inDegree j ≤ (walkDigraph D q).outDegree j := by
  by_cases hin0 : (walkDigraph D q).inDegree j = 0
  · rw [hin0]; exact Nat.zero_le _
  · obtain ⟨x, e, he⟩ := Digraph.inDegree_pos_iff.mp (Nat.pos_of_ne_zero hin0)
    obtain ⟨p₁, p₂, hp⟩ := TauCeti.ArrowWalk.exists_eq_comp_cons_comp_of_mem_arrows he
    have hpos : 0 < q.length := by
      cases q with
      | nil => simp at he
      | cons _ _ => exact Nat.succ_pos _
    obtain ⟨y, hy⟩ : ∃ y, (walkDigraph D q).Adj j y := by
      by_cases hj : j = b
      · subst hj
        have hba : j = a := hjb.elim (fun h ↦ (h rfl).elim) (·.symm)
        subst hba; exact walkDigraph_exists_adj_out_of_length_pos q hpos
      · obtain ⟨y, e', he'⟩ := walkDigraph_exists_adj_out_of_ne p₂ hj
        have he'' : ⟨j, y, e'⟩ ∈ q.arrows := by
          rw [hp, TauCeti.ArrowWalk.arrows_comp, TauCeti.ArrowWalk.arrows_comp]
          exact List.mem_append_right _ (List.mem_append_right _ he')
        exact ⟨y, e', he''⟩
    exact (walkDigraph_inDegree_le_one hq j).trans (Digraph.outDegree_pos_iff.mpr ⟨y, hy⟩)

private lemma exists_subdigraph_ip_of_feasible {V : Type*} [Fintype V]
    {D : Digraph V} {s : V} {B : Set V}
    (hsB : s ∉ B) (hs_out : 1 ≤ D.outDegree s)
    (hB_in : ∀ d ∈ B, 1 ≤ D.inDegree d)
    (hflow : ∀ j, j ∉ B → D.inDegree j ≤ D.outDegree j) :
    ∃ E : Digraph V, E ≤ D ∧ 1 ≤ E.outDegree s ∧
      (∀ d ∈ B, E.inDegree d = 1) ∧
      (∀ j, j ∉ B → E.inDegree j ≤ E.outDegree j) ∧
      (∀ j, E.inDegree j ≤ 1) := by
  classical
  have hpar : ∀ d ∈ B, ∃ i, D.Adj i d := fun d hd ↦
    Digraph.inDegree_pos_iff.mp (by have := hB_in d hd; omega)
  let parent : V → V := fun d ↦ if hd : d ∈ B then (hpar d hd).choose else s
  have hparent_adj : ∀ d ∈ B, D.Adj (parent d) d := fun d hd ↦ by
    dsimp [parent]; split_ifs; exact (hpar d hd).choose_spec
  let E₀ : Digraph V := ⟨fun i j ↦ j ∈ B ∧ i = parent j⟩
  have hE₀_le : E₀ ≤ D := fun _ _ ⟨hj, hi⟩ ↦ hi ▸ hparent_adj _ hj
  have hE₀_in : ∀ d ∈ B, E₀.inDegree d = 1 := fun d hd ↦ by
    have hset : E₀.inNeighborSet d = {parent d} := by
      ext i; simp [Digraph.mem_inNeighborSet_iff, E₀, hd]
    rw [Digraph.inDegree_def, hset, Set.ncard_singleton]
  have hE₀_notB : ∀ j, j ∉ B → E₀.inDegree j = 0 := fun j hj ↦
    Digraph.inDegree_eq_zero_iff.mpr fun _ ⟨hj', _⟩ ↦ hj hj'
  by_cases hs_E₀ : ∃ d₀ ∈ B, parent d₀ = s
  · obtain ⟨d₀, hd₀, hp⟩ := hs_E₀
    refine ⟨E₀, hE₀_le, Digraph.outDegree_pos_iff.mpr ⟨d₀, hd₀, hp.symm⟩, hE₀_in,
      fun j hj ↦ by rw [hE₀_notB j hj]; exact Nat.zero_le _, fun j ↦ ?_⟩
    by_cases hj : j ∈ B
    · rw [hE₀_in j hj]
    · rw [hE₀_notB j hj]; exact Nat.zero_le _
  · push Not at hs_E₀
    by_cases hreachB : ∃ d₁ ∈ B, TransGen D.Adj s d₁
    · obtain ⟨d₁, hd₁, hsd₁⟩ := hreachB
      obtain ⟨p⟩ := Digraph.nonempty_arrowWalk_iff_reflTransGen.mpr hsd₁.to_reflTransGen
      obtain ⟨a, ha, b, hb, q, hq, _, _, hint⟩ :=
        TauCeti.ArrowWalk.exists_isPath_interior_notMem (A := {s}) (B := B) p rfl hd₁
      have has : a = s := Set.mem_singleton_iff.mp ha
      subst has
      have hsb : a ≠ b := fun heq ↦ hsB (heq ▸ hb)
      have hq_tail : q.vertices.tail.Nodup := ((TauCeti.ArrowWalk.isPath_def q).mp hq).tail
      let Q := walkDigraph D q
      let E : Digraph V := ⟨fun x y ↦ Q.Adj x y ∨ (y ∈ B ∧ y ≠ b ∧ x = parent y)⟩
      have hQ_not_B : ∀ {x j : V}, Q.Adj x j → j ∈ B → j = b := by
        intro x j ⟨_, he⟩ hjB; by_contra hjb
        have hjv : j ∈ q.vertices := List.mem_of_mem_tail <| by
          rw [← TauCeti.ArrowWalk.map_target_arrows]; exact List.mem_map_of_mem (f := (·.2.1)) he
        exact (hint j hjv (fun h ↦ hsB (h ▸ hjB)) hjb).2 hjB
      have hQ_in_b : Q.inDegree b = 1 := by
        have hle : Q.inDegree b ≤ 1 := walkDigraph_inDegree_le_one hq_tail b
        have hpos : 0 < Q.inDegree b := by
          cases q with
          | nil => exact (hsb rfl).elim
          | @cons z _ _ e => exact Digraph.inDegree_pos_iff.mpr ⟨z, e, by simp⟩
        omega
      have hE_in_b : E.inDegree b = 1 := by
        have heq : E.inNeighborSet b = Q.inNeighborSet b := by
          ext x; simp only [Digraph.mem_inNeighborSet_iff, E]
          exact ⟨fun h ↦ h.elim id fun h' ↦ (h'.2.1 rfl).elim, .inl⟩
        rw [Digraph.inDegree_def, heq, ← Digraph.inDegree_def, hQ_in_b]
      have hE_in_otherB : ∀ d ∈ B, d ≠ b → E.inDegree d = 1 := fun d hd hdb ↦ by
        have heq : E.inNeighborSet d = {parent d} := by
          ext x; simp only [Digraph.mem_inNeighborSet_iff, E, Set.mem_singleton_iff]
          exact ⟨fun h ↦ h.elim (fun hx ↦ (hdb (hQ_not_B hx hd)).elim) fun h' ↦ h'.2.2,
            fun hx ↦ .inr ⟨hd, hdb, hx⟩⟩
        rw [Digraph.inDegree_def, heq, Set.ncard_singleton]
      have hE_in_notB : ∀ {j}, j ∉ B → E.inNeighborSet j = Q.inNeighborSet j := fun {j} hj ↦ by
        ext x; simp only [Digraph.mem_inNeighborSet_iff, E]
        exact ⟨fun h ↦ h.elim id fun h' ↦ (hj h'.1).elim, .inl⟩
      have hQE : Q ≤ E := fun _ _ h ↦ .inl h
      refine ⟨E, fun _ _ h ↦ h.elim (fun hx ↦ walkDigraph_le D q hx) fun h' ↦
          h'.2.2 ▸ hparent_adj _ h'.1, ?_, fun d hd ↦ ?_, fun j hj ↦ ?_, fun j ↦ ?_⟩
      · obtain ⟨y, hy⟩ := walkDigraph_exists_adj_out_of_ne q hsb
        exact Digraph.outDegree_pos_iff.mpr ⟨y, .inl hy⟩
      · by_cases hdb : d = b
        · exact hdb ▸ hE_in_b
        · exact hE_in_otherB d hd hdb
      · rw [Digraph.inDegree_def, hE_in_notB hj, ← Digraph.inDegree_def]
        exact (walkDigraph_inDegree_le_outDegree hq_tail (j := j)
          (.inl fun h ↦ hj (h ▸ hb))).trans (Digraph.outDegree_mono hQE j)
      · by_cases hj : j ∈ B
        · by_cases hjb : j = b
          · exact (hjb ▸ hE_in_b).le
          · exact (hE_in_otherB j hj hjb).le
        · rw [Digraph.inDegree_def, hE_in_notB hj, ← Digraph.inDegree_def]
          exact walkDigraph_inDegree_le_one hq_tail j
    · push Not at hreachB
      have hss : TransGen D.Adj s s := by
        by_contra hs_not
        let Rfin : Finset V := Finset.univ.filter fun v ↦ TransGen D.Adj s v
        obtain ⟨v₁, hsv₁⟩ := Digraph.outDegree_pos_iff.mp hs_out
        have hv₁R : v₁ ∈ Rfin := by simp [Rfin, TransGen.single hsv₁]
        have hsR : s ∉ Rfin := by simp [Rfin, hs_not]
        let A_out : Finset (V × V) := Finset.univ.filter fun p : V × V ↦ p.1 ∈ Rfin ∧ D.Adj p.1 p.2
        let A_in : Finset (V × V) := Finset.univ.filter fun p : V × V ↦ p.2 ∈ Rfin ∧ D.Adj p.1 p.2
        have hsub : A_out ⊂ A_in := by
          rw [Finset.ssubset_iff_of_subset]
          · refine ⟨(s, v₁), by simp [A_in, hv₁R, hsv₁], by simp [A_out, hsR]⟩
          · intro ⟨u, v⟩ hp
            simp only [A_out, A_in, Finset.mem_filter, Finset.mem_univ, true_and, Rfin] at hp ⊢
            exact ⟨hp.1.tail hp.2, hp.2⟩
        have hcard_lt : A_out.card < A_in.card := Finset.card_lt_card hsub
        have hout_eq : ∑ u ∈ Rfin, D.outDegree u = A_out.card := by
          symm; dsimp only [A_out]
          rw [Finset.card_filter, Fintype.sum_prod_type, Finset.sum_filter]
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          split_ifs with hu
          · rw [Digraph.outDegree_eq_card_filter, Finset.card_filter]; simp [Rfin, hu]
          · simp [Rfin, hu]
        have hin_eq : ∑ v ∈ Rfin, D.inDegree v = A_in.card := by
          symm; dsimp only [A_in]
          rw [Finset.card_filter, Fintype.sum_prod_type_right, Finset.sum_filter]
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          split_ifs with hv
          · rw [Digraph.inDegree_eq_card_filter, Finset.card_filter]; simp [Rfin, hv]
          · simp [Rfin, hv]
        have hle_sum : ∑ v ∈ Rfin, D.inDegree v ≤ ∑ u ∈ Rfin, D.outDegree u :=
          Finset.sum_le_sum fun v hv ↦ hflow v fun hvB ↦ by
            simp only [Rfin, Finset.mem_filter, Finset.mem_univ, true_and] at hv
            exact hreachB v hvB hv
        omega
      obtain ⟨u, hsu, hus⟩ := TransGen.head'_iff.mp hss
      obtain ⟨p⟩ := Digraph.nonempty_arrowWalk_iff_reflTransGen.mpr hus
      let _ : Quiver V := ⟨D.AdjHom⟩
      let walk_ss : TauCeti.ArrowWalk D.AdjHom s s :=
        ((TauCeti.ArrowWalk.nil s : TauCeti.ArrowWalk D.AdjHom s s).cons ⟨hsu⟩).comp p
      have hlen_pos : 0 < walk_ss.length := by
        change 0 < (Quiver.Path.comp
          (Quiver.Path.cons (TauCeti.ArrowWalk.nil s : TauCeti.ArrowWalk D.AdjHom s s) ⟨hsu⟩)
          p).length
        rw [Quiver.Path.length_comp, Quiver.Path.length_cons, Quiver.Path.length_nil]; omega
      obtain ⟨c, hc, -⟩ := walk_ss.exists_isCycle_arrows_subset hlen_pos
      have hc_pos : 0 < c.length := ((TauCeti.ArrowWalk.isCycle_def c).mp hc).1
      have hc_nodup : c.vertices.tail.Nodup := ((TauCeti.ArrowWalk.isCycle_def c).mp hc).2
      let C := walkDigraph D c
      let E : Digraph V := C ⊔ E₀
      have hC_notB : ∀ {x j : V}, C.Adj x j → j ∉ B := fun {x j} ⟨e, he⟩ hjB ↦ by
        obtain ⟨p₁, _, _⟩ := TauCeti.ArrowWalk.exists_eq_comp_cons_comp_of_mem_arrows he
        exact hreachB j hjB (TransGen.tail' (Digraph.nonempty_arrowWalk_iff_reflTransGen.mp ⟨p₁⟩)
          e.down)
      have hE_in_B : ∀ d ∈ B, E.inDegree d = 1 := fun d hd ↦ by
        have heq : E.inNeighborSet d = {parent d} := by
          ext x; simp only [Digraph.mem_inNeighborSet_iff, E, Digraph.sup_adj, E₀,
            Set.mem_singleton_iff]
          exact ⟨fun h ↦ h.elim (fun hx ↦ (hC_notB hx hd).elim) fun h' ↦ h'.2,
            fun hx ↦ .inr ⟨hd, hx⟩⟩
        rw [Digraph.inDegree_def, heq, Set.ncard_singleton]
      have hE_in_notB : ∀ {j}, j ∉ B → E.inNeighborSet j = C.inNeighborSet j := fun {j} hj ↦ by
        ext x; simp only [Digraph.mem_inNeighborSet_iff, E, Digraph.sup_adj, E₀]
        exact ⟨fun h ↦ h.elim id fun h' ↦ (hj h'.1).elim, .inl⟩
      refine ⟨E, sup_le (walkDigraph_le D c) hE₀_le, ?_, hE_in_B, fun j hj ↦ ?_, fun j ↦ ?_⟩
      · obtain ⟨y, hy⟩ := walkDigraph_exists_adj_out_of_length_pos c hc_pos
        exact Digraph.outDegree_pos_iff.mpr ⟨y, .inl hy⟩
      · rw [Digraph.inDegree_def, hE_in_notB hj, ← Digraph.inDegree_def]
        exact (walkDigraph_inDegree_le_outDegree hc_nodup (.inr rfl)).trans
          (Digraph.outDegree_mono le_sup_left j)
      · by_cases hj : j ∈ B
        · exact (hE_in_B j hj).le
        · rw [Digraph.inDegree_def, hE_in_notB hj, ← Digraph.inDegree_def]
          exact walkDigraph_inDegree_le_one hc_nodup j

private lemma subplan_of_subdigraph {V : Type*} [Fintype V] {p : ℕ} [NeZero p]
    {u : V → ℝ} {avail : Fin p → Digraph V} {sources : Fin p → Set V}
    {dests : Fin p → V → Set V} {w : Fin p → V → ℝ} {cIn cOut : V → ℝ}
    {f : Fin p → V → V → V → ℕ}
    (hf : IsNbaFeasible avail sources dests w cIn cOut f)
    (hw : ∀ t, ∀ s ∈ sources t, 0 ≤ w t s) (hu : ∀ i, 0 ≤ u i)
    (E : ∀ t s, s ∈ sources t → Digraph V)
    (hE_le : ∀ t s (hs : s ∈ sources t), E t s hs ≤ nbaPlanDigraph f t s)
    (hE_out : ∀ t s (hs : s ∈ sources t), 1 ≤ (E t s hs).outDegree s)
    (hE_inB : ∀ t s (hs : s ∈ sources t), ∀ d ∈ dests t s, (E t s hs).inDegree d = 1)
    (hE_flow : ∀ t s (hs : s ∈ sources t), ∀ j ∉ dests t s,
      (E t s hs).inDegree j ≤ (E t s hs).outDegree j) :
    ∃ f' : Fin p → V → V → V → ℕ,
      (∀ t s i j, f' t s i j ≤ f t s i j) ∧
      IsNbaIpFeasible avail sources dests w cIn cOut f' ∧
      (∀ t s (hs : s ∈ sources t), nbaPlanDigraph f' t s = E t s hs) ∧
      nbaTotalCost u w f' ≤ nbaTotalCost u w f := by
  classical
  let f' : Fin p → V → V → V → ℕ :=
    fun t s i j ↦ if hs : s ∈ sources t then (if (E t s hs).Adj i j then 1 else 0) else 0
  have hle : ∀ t s i j, f' t s i j ≤ f t s i j := fun t s i j ↦ by
    dsimp [f']; split_ifs with hs hadj
    · rw [← (nbaPlanDigraph_adj f t s i j).mp (hE_le t s hs hadj)]
    · exact Nat.zero_le _
    · exact Nat.zero_le _
  have hbin : IsBinaryPlan avail sources f' := hf.isBinaryPlan.mono hle
  have hdig : ∀ t s (hs : s ∈ sources t), nbaPlanDigraph f' t s = E t s hs := fun t s hs ↦ by
    ext i j; simp only [nbaPlanDigraph_adj, f']; split_ifs <;> simp_all
  refine ⟨f', hle, ⟨hbin, fun t s hs ↦ ?_, fun t s hs j hj ↦ ?_,
      fun t i ↦ (nbaEgress_le_of_le hf.isBinaryPlan hle hw i t).trans (hf.egress_le t i),
      fun t i ↦ (nbaIngress_le_of_le hf.isBinaryPlan hle hw i t).trans (hf.ingress_le t i),
      fun t s hs j hj ↦ ?_⟩, hdig, nbaTotalCost_le_of_le hf.isBinaryPlan hle hw hu⟩
  · rw [← outDegree_nbaPlanDigraph_eq_sum hbin, hdig t s hs]; exact hE_out t s hs
  · rw [← inDegree_nbaPlanDigraph_eq_sum hbin, hdig t s hs]; exact hE_inB t s hs j hj
  · rw [← inDegree_nbaPlanDigraph_eq_sum hbin, ← outDegree_nbaPlanDigraph_eq_sum hbin,
      hdig t s hs]; exact hE_flow t s hs j hj

/-- **Unconditional IP-feasible subplan reduction (repaired Observation 1 without reachability)**:
every NBA-feasible plan `f` (with `s ∉ dests t s` and nonnegative weights and unit prices)
dominates a subplan `f' ≤ f` that is `IsNbaIpFeasible`, satisfies `∑ i, f' t s i j ≤ 1` for
every vertex `j` (hence `HasAtMostOneInDegree`), and incurs no greater `nbaTotalCost`. -/
theorem exists_nbaIpFeasible_subplan_of_isNbaFeasible {V : Type*} [Fintype V] {p : ℕ} [NeZero p]
    {u : V → ℝ} {avail : Fin p → Digraph V} {sources : Fin p → Set V}
    {dests : Fin p → V → Set V} {w : Fin p → V → ℝ} {cIn cOut : V → ℝ}
    {f : Fin p → V → V → V → ℕ}
    (hf : IsNbaFeasible avail sources dests w cIn cOut f)
    (hsd : ∀ t, ∀ s ∈ sources t, s ∉ dests t s)
    (hw : ∀ t, ∀ s ∈ sources t, 0 ≤ w t s) (hu : ∀ i, 0 ≤ u i) :
    ∃ f' : Fin p → V → V → V → ℕ,
      (∀ t s i j, f' t s i j ≤ f t s i j) ∧
      IsNbaIpFeasible avail sources dests w cIn cOut f' ∧
      (∀ t, ∀ s ∈ sources t, ∀ j : V, ∑ i : V, f' t s i j ≤ 1) ∧
      HasAtMostOneInDegree sources f' ∧
      nbaTotalCost u w f' ≤ nbaTotalCost u w f := by
  classical
  have hex : ∀ (t : Fin p) (s : V), s ∈ sources t →
      ∃ E : Digraph V, E ≤ nbaPlanDigraph f t s ∧ 1 ≤ E.outDegree s ∧
        (∀ d ∈ dests t s, E.inDegree d = 1) ∧
        (∀ j, j ∉ dests t s → E.inDegree j ≤ E.outDegree j) ∧
        (∀ j, E.inDegree j ≤ 1) := fun t s hs ↦ by
    refine exists_subdigraph_ip_of_feasible (hsd t s hs) ?_ (fun d hd ↦ ?_) (fun j hj ↦ ?_)
    · rw [outDegree_nbaPlanDigraph_eq_sum hf.isBinaryPlan]; exact hf.source_out t hs
    · rw [inDegree_nbaPlanDigraph_eq_sum hf.isBinaryPlan]; exact hf.dest_in t hs hd
    · rw [inDegree_nbaPlanDigraph_eq_sum hf.isBinaryPlan,
        outDegree_nbaPlanDigraph_eq_sum hf.isBinaryPlan]; exact hf.flow_le t hs hj
  obtain ⟨f', hle, hf'_ip, hdig, hcost⟩ := subplan_of_subdigraph hf hw hu
    (fun t s hs ↦ (hex t s hs).choose) (fun t s hs ↦ (hex t s hs).choose_spec.1)
    (fun t s hs ↦ (hex t s hs).choose_spec.2.1) (fun t s hs ↦ (hex t s hs).choose_spec.2.2.1)
    (fun t s hs ↦ (hex t s hs).choose_spec.2.2.2.1)
  have hdeg1 : ∀ t, ∀ s ∈ sources t, ∀ j : V, ∑ i : V, f' t s i j ≤ 1 := fun t s hs j ↦ by
    rw [← inDegree_nbaPlanDigraph_eq_sum hf'_ip.isBinaryPlan, hdig t s hs]
    exact (hex t s hs).choose_spec.2.2.2.2 j
  exact ⟨f', hle, hf'_ip, hdeg1, fun t s hs j _ ↦ hdeg1 t s hs j, hcost⟩

/-- Every IP-optimal NBA plan is also optimal for the initial NBA formulation when `s ∉ dests t s`,
active source weights are nonnegative, and unit prices are nonnegative. -/
theorem IsNbaIpOptimal.isNbaOptimal {V : Type*} [Fintype V] {p : ℕ} [NeZero p]
    {u : V → ℝ} {avail : Fin p → Digraph V} {sources : Fin p → Set V}
    {dests : Fin p → V → Set V} {w : Fin p → V → ℝ} {cIn cOut : V → ℝ}
    {f : Fin p → V → V → V → ℕ}
    (hf : IsNbaIpOptimal u avail sources dests w cIn cOut f)
    (hsd : ∀ t, ∀ s ∈ sources t, s ∉ dests t s)
    (hw : ∀ t, ∀ s ∈ sources t, 0 ≤ w t s) (hu : ∀ i, 0 ≤ u i) :
    IsNbaOptimal u avail sources dests w cIn cOut f := by
  refine ⟨hf.isNbaIpFeasible.isNbaFeasible, fun f' hf' ↦ ?_⟩
  obtain ⟨f'', -, hf''_ip, -, -, hcost⟩ :=
    exists_nbaIpFeasible_subplan_of_isNbaFeasible hf' hsd hw hu
  exact (hf.totalCost_le hf''_ip).trans hcost

/-- Whenever an NBA-feasible plan exists (with `s ∉ dests t s` and nonnegative weights/prices),
there exists a plan that is simultaneously `IsNbaIpOptimal`, `IsNbaOptimal`, and satisfies
`HasAtMostOneInDegree`. -/
theorem exists_isNbaIpOptimal_and_isNbaOptimal_of_feasible {V : Type*} [Fintype V] {p : ℕ}
    [NeZero p] (u : V → ℝ) (avail : Fin p → Digraph V) (sources : Fin p → Set V)
    (dests : Fin p → V → Set V) (w : Fin p → V → ℝ) (cIn cOut : V → ℝ)
    (hfeas : ∃ f, IsNbaFeasible avail sources dests w cIn cOut f)
    (hsd : ∀ t, ∀ s ∈ sources t, s ∉ dests t s)
    (hw : ∀ t, ∀ s ∈ sources t, 0 ≤ w t s) (hu : ∀ i, 0 ≤ u i) :
    ∃ f, IsNbaIpOptimal u avail sources dests w cIn cOut f ∧
      IsNbaOptimal u avail sources dests w cIn cOut f ∧ HasAtMostOneInDegree sources f := by
  obtain ⟨f₀, hf₀⟩ := exists_isNbaOptimal_of_feasible u avail sources dests w cIn cOut hfeas
  obtain ⟨f, -, hf_ip, -, hf_deg, hcost⟩ :=
    exists_nbaIpFeasible_subplan_of_isNbaFeasible hf₀.isNbaFeasible hsd hw hu
  have hf_opt : IsNbaOptimal u avail sources dests w cIn cOut f :=
    ⟨hf_ip.isNbaFeasible, fun g hg ↦ hcost.trans (hf₀.totalCost_le hg)⟩
  exact ⟨f, ⟨hf_ip, fun g hg ↦ hf_opt.totalCost_le hg.isNbaFeasible⟩, hf_opt, hf_deg⟩

/-- The optimal objective values of the initial NBA formulation and the IP formulation coincide. -/
theorem nbaIpOptimal_cost_eq_nbaOptimal_cost {V : Type*} [Fintype V] {p : ℕ} [NeZero p]
    {u : V → ℝ} {avail : Fin p → Digraph V} {sources : Fin p → Set V}
    {dests : Fin p → V → Set V} {w : Fin p → V → ℝ} {cIn cOut : V → ℝ}
    {f₁ f₂ : Fin p → V → V → V → ℕ}
    (hf₁ : IsNbaIpOptimal u avail sources dests w cIn cOut f₁)
    (hf₂ : IsNbaOptimal u avail sources dests w cIn cOut f₂)
    (hsd : ∀ t, ∀ s ∈ sources t, s ∉ dests t s)
    (hw : ∀ t, ∀ s ∈ sources t, 0 ≤ w t s) (hu : ∀ i, 0 ≤ u i) :
    nbaTotalCost u w f₁ = nbaTotalCost u w f₂ :=
  le_antisymm ((hf₁.isNbaOptimal hsd hw hu).totalCost_le hf₂.isNbaFeasible)
    (hf₂.totalCost_le hf₁.isNbaIpFeasible.isNbaFeasible)

private lemma exists_subdigraph_tree_of_reachable {V : Type*} [Fintype V]
    {D : Digraph V} {s : V} {B : Set V}
    (hsB : s ∉ B) (hBne : B.Nonempty) (hBreach : ∀ d ∈ B, ReflTransGen D.Adj s d) :
    ∃ T : Digraph V, T ≤ D ∧ 1 ≤ T.outDegree s ∧ T.inDegree s = 0 ∧
      (∀ d ∈ B, T.inDegree d = 1) ∧
      (∀ j, j ∉ B → T.inDegree j ≤ T.outDegree j) ∧
      (∀ j, j ≠ s → T.inDegree j ≤ 1) ∧
      (∀ v, T.IsActive v → ReflTransGen T.Adj s v) ∧
      (∀ d ∈ B, ReflTransGen T.Adj s d) := by
  classical
  have hdist_ex : ∀ {v : V}, ReflTransGen D.Adj s v →
      ∃ n : ℕ, ∃ q : TauCeti.ArrowWalk D.AdjHom s v, q.length = n := fun hv ↦ by
    obtain ⟨q⟩ := Digraph.nonempty_arrowWalk_iff_reflTransGen.mpr hv; exact ⟨q.length, q, rfl⟩
  let dist : V → ℕ := fun v ↦
    if hv : ReflTransGen D.Adj s v then Nat.find (hdist_ex hv) else 0
  have hdist_spec : ∀ {v : V} (hv : ReflTransGen D.Adj s v),
      ∃ q : TauCeti.ArrowWalk D.AdjHom s v, q.length = dist v := fun hv ↦ by
    dsimp [dist]; split_ifs; exact Nat.find_spec (hdist_ex hv)
  have hdist_min : ∀ {v : V} (hv : ReflTransGen D.Adj s v)
      (q : TauCeti.ArrowWalk D.AdjHom s v), dist v ≤ q.length := fun hv q ↦ by
    dsimp [dist]; split_ifs; exact Nat.find_min' (hdist_ex hv) ⟨q, rfl⟩
  have hpar_ex : ∀ {v : V}, v ≠ s → ReflTransGen D.Adj s v →
      ∃ u : V, D.Adj u v ∧ ReflTransGen D.Adj s u ∧ dist u < dist v := by
    intro v hvs hv
    let _ : Quiver V := ⟨D.AdjHom⟩
    obtain ⟨q, hq⟩ := hdist_spec hv
    cases q with
    | nil => exact (hvs rfl).elim
    | @cons u _ q' e =>
      have hsu : ReflTransGen D.Adj s u := Digraph.nonempty_arrowWalk_iff_reflTransGen.mp ⟨q'⟩
      have hdu : dist u ≤ q'.length := hdist_min hsu q'
      change q'.length + 1 = dist v at hq
      exact ⟨u, e.down, hsu, by omega⟩
  let parent : V → V := fun v ↦
    if h : v ≠ s ∧ ReflTransGen D.Adj s v then (hpar_ex h.1 h.2).choose else s
  let T₀ : Digraph V := ⟨fun u v ↦ v ≠ s ∧ ReflTransGen D.Adj s v ∧ u = parent v⟩
  have hT₀_le : T₀ ≤ D := fun u v ⟨hvs, hv, hu⟩ ↦ by
    rw [hu]; dsimp [parent]; split_ifs with hp
    exacts [(hpar_ex hvs hv).choose_spec.1, (hp ⟨hvs, hv⟩).elim]
  have hT₀_reach : ∀ {v : V}, ReflTransGen D.Adj s v → ReflTransGen T₀.Adj s v := by
    intro v hv
    suffices h : ∀ n : ℕ, ∀ v : V, ReflTransGen D.Adj s v → dist v = n →
        ReflTransGen T₀.Adj s v from h (dist v) v hv rfl
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro v hv hn
      by_cases hvs : v = s
      · subst hvs; exact .refl
      · have hspec := (hpar_ex hvs hv).choose_spec
        have hlt : dist (parent v) < n := by
          dsimp [parent]; split_ifs with hp
          exacts [by rw [← hn]; exact hspec.2.2, (hp ⟨hvs, hv⟩).elim]
        have hsu : ReflTransGen D.Adj s (parent v) := by
          dsimp [parent]; split_ifs with hp
          exacts [hspec.2.1, (hp ⟨hvs, hv⟩).elim]
        exact (ih (dist (parent v)) hlt (parent v) hsu rfl).tail ⟨hvs, hv, rfl⟩
  let Keep : Set V := {v : V | ∃ d ∈ B, ReflTransGen T₀.Adj v d}
  let T : Digraph V := ⟨fun u v ↦ T₀.Adj u v ∧ v ∈ Keep⟩
  have hKeep_closed : ∀ {u v : V}, T₀.Adj u v → v ∈ Keep → u ∈ Keep := by
    rintro u v huv ⟨d, hd, hvd⟩; exact ⟨d, hd, .head huv hvd⟩
  have hs_Keep : s ∈ Keep := by
    obtain ⟨d₀, hd₀⟩ := hBne; exact ⟨d₀, hd₀, hT₀_reach (hBreach d₀ hd₀)⟩
  have hT_reach_of_Keep : ∀ {v : V}, ReflTransGen T₀.Adj s v → v ∈ Keep →
      ReflTransGen T.Adj s v := by
    intro v hsv hvK; induction hsv with
    | refl => exact .refl
    | @tail x y hxs hxy ih => exact (ih (hKeep_closed hxy hvK)).tail ⟨hxy, hvK⟩
  have hT_in_s : T.inDegree s = 0 :=
    Digraph.inDegree_eq_zero_iff.mpr fun u ⟨hu, _⟩ ↦ hu.1 rfl
  have hT_in_le_one : ∀ j, j ≠ s → T.inDegree j ≤ 1 := fun j _ ↦ by
    rw [Digraph.inDegree_def, Set.ncard_le_one_iff (Set.toFinite _)]
    intro x₁ x₂ hx₁ hx₂; exact hx₁.1.2.2.trans hx₂.1.2.2.symm
  have hT_in_B : ∀ d ∈ B, T.inDegree d = 1 := fun d hd ↦ by
    have heq : T.inNeighborSet d = {parent d} := by
      ext u; simp only [Digraph.mem_inNeighborSet_iff, T, T₀, Set.mem_singleton_iff]
      exact ⟨fun h ↦ h.1.2.2,
        fun hu ↦ ⟨⟨fun h ↦ hsB (h ▸ hd), hBreach d hd, hu⟩, ⟨d, hd, .refl⟩⟩⟩
    rw [Digraph.inDegree_def, heq, Set.ncard_singleton]
  have hT_out_Keep : ∀ {v : V}, v ∈ Keep → v ∉ B → ∃ w, T.Adj v w := by
    rintro v ⟨d, hd, hvd⟩ hvB
    rcases ReflTransGen.cases_head hvd with rfl | ⟨w, hvw, hwd⟩
    exacts [(hvB hd).elim, ⟨w, hvw, d, hd, hwd⟩]
  refine ⟨T, fun _ _ h ↦ hT₀_le h.1, ?_, hT_in_s, hT_in_B, fun j hjB ↦ ?_, hT_in_le_one,
    fun v hv ↦ ?_, fun d hd ↦ hT_reach_of_Keep (hT₀_reach (hBreach d hd)) ⟨d, hd, .refl⟩⟩
  · obtain ⟨w, hw⟩ := hT_out_Keep hs_Keep hsB; exact Digraph.outDegree_pos_iff.mpr ⟨w, hw⟩
  · by_cases hjs : j = s
    · subst hjs; rw [hT_in_s]; exact Nat.zero_le _
    · by_cases hin0 : T.inDegree j = 0
      · rw [hin0]; exact Nat.zero_le _
      · obtain ⟨_, _, hjK⟩ := Digraph.inDegree_pos_iff.mp (Nat.pos_of_ne_zero hin0)
        obtain ⟨w, hw⟩ := hT_out_Keep hjK hjB
        exact (hT_in_le_one j hjs).trans (Digraph.outDegree_pos_iff.mpr ⟨w, hw⟩)
  · rcases hv with ⟨w, hw | hw⟩
    · have hsw : ReflTransGen D.Adj s (parent w) := by
        have hp := (hpar_ex hw.1.1 hw.1.2.1).choose_spec.2.1
        dsimp [parent]; split_ifs with hpw; exacts [hp, (hpw ⟨hw.1.1, hw.1.2.1⟩).elim]
      exact hT_reach_of_Keep (hT₀_reach (hw.1.2.2 ▸ hsw)) (hKeep_closed hw.1 hw.2)
    · exact hT_reach_of_Keep (hT₀_reach hw.1.2.1) hw.2

/-- **Sharp repaired Observation 1 (with both in-degree bounds)**: whenever an NBA-feasible plan
`f` already routes every active source `s` to its nonempty destination set `dests t s`
(`RoutesDestsFromSource`), there exists a subplan `f' ≤ f` that is `IsNbaIpFeasible`, satisfies
both `HasZeroSourceInDegree` and `HasAtMostOneInDegree`, is source-reachable
(`IsSourceReachablePlan` and `RoutesDestsFromSource`), and incurs no greater `nbaTotalCost`. -/
theorem exists_rootedTree_subplan_of_routesDestsFromSource {V : Type*} [Fintype V] {p : ℕ}
    [NeZero p] {u : V → ℝ} {avail : Fin p → Digraph V} {sources : Fin p → Set V}
    {dests : Fin p → V → Set V} {w : Fin p → V → ℝ} {cIn cOut : V → ℝ}
    {f : Fin p → V → V → V → ℕ}
    (hf : IsNbaFeasible avail sources dests w cIn cOut f)
    (hroute : RoutesDestsFromSource sources dests f)
    (hsd : ∀ t, ∀ s ∈ sources t, s ∉ dests t s)
    (hw : ∀ t, ∀ s ∈ sources t, 0 ≤ w t s) (hu : ∀ i, 0 ≤ u i) :
    ∃ f' : Fin p → V → V → V → ℕ,
      (∀ t s i j, f' t s i j ≤ f t s i j) ∧
      IsNbaIpFeasible avail sources dests w cIn cOut f' ∧
      HasZeroSourceInDegree sources f' ∧
      HasAtMostOneInDegree sources f' ∧
      IsSourceReachablePlan sources f' ∧
      RoutesDestsFromSource sources dests f' ∧
      nbaTotalCost u w f' ≤ nbaTotalCost u w f := by
  classical
  have hex : ∀ (t : Fin p) (s : V), s ∈ sources t →
      ∃ T : Digraph V, T ≤ nbaPlanDigraph f t s ∧ 1 ≤ T.outDegree s ∧ T.inDegree s = 0 ∧
        (∀ d ∈ dests t s, T.inDegree d = 1) ∧
        (∀ j, j ∉ dests t s → T.inDegree j ≤ T.outDegree j) ∧
        (∀ j, j ≠ s → T.inDegree j ≤ 1) ∧
        (∀ v, T.IsActive v → ReflTransGen T.Adj s v) ∧
        (∀ d ∈ dests t s, ReflTransGen T.Adj s d) := fun t s hs ↦
    exists_subdigraph_tree_of_reachable (hsd t s hs) (hroute t s hs).1 (hroute t s hs).2
  obtain ⟨f', hle, hf'_ip, hdig, hcost⟩ := subplan_of_subdigraph hf hw hu
    (fun t s hs ↦ (hex t s hs).choose) (fun t s hs ↦ (hex t s hs).choose_spec.1)
    (fun t s hs ↦ (hex t s hs).choose_spec.2.1) (fun t s hs ↦ (hex t s hs).choose_spec.2.2.2.1)
    (fun t s hs ↦ (hex t s hs).choose_spec.2.2.2.2.1)
  refine ⟨f', hle, hf'_ip, fun t s hs ↦ ?_, fun t s hs j hjs ↦ ?_, fun t s hs v hv ↦ ?_,
    fun t s hs ↦ ⟨(hroute t s hs).1, fun d hd ↦ ?_⟩, hcost⟩
  · rw [← inDegree_nbaPlanDigraph_eq_sum hf'_ip.isBinaryPlan, hdig t s hs]
    exact (hex t s hs).choose_spec.2.2.1
  · rw [← inDegree_nbaPlanDigraph_eq_sum hf'_ip.isBinaryPlan, hdig t s hs]
    exact (hex t s hs).choose_spec.2.2.2.2.2.1 j hjs
  · rw [hdig t s hs] at hv ⊢; exact (hex t s hs).choose_spec.2.2.2.2.2.2.1 v hv
  · rw [hdig t s hs]; exact (hex t s hs).choose_spec.2.2.2.2.2.2.2 d hd

end ObservationRepairs

/-! ### 4. Allocation Forest and Tree Structure (Propositions 1 and 2) -/

section PropositionCounterexamples

/-- Standing-assumption-compliant counterexample on `Fin 5` (`p = 20`, 95th-percentile billing)
showing that an `IsNbaIpOptimal` plan can satisfy both `HasZeroSourceInDegree` and
`HasAtMostOneInDegree` yet contain a disconnected directed 3-cycle `1 → 2 → 3 → 1` in
`nbaActiveDigraph f 0 0`. -/
theorem exists_optimal_nbaIp_cycle_despite_inDegree_bounds :
    ∃ (u cIn cOut : Fin 5 → ℝ) (avail : Fin 20 → Digraph (Fin 5))
      (sources : Fin 20 → Set (Fin 5)) (dests : Fin 20 → Fin 5 → Set (Fin 5))
      (w : Fin 20 → Fin 5 → ℝ) (f : Fin 20 → Fin 5 → Fin 5 → Fin 5 → ℕ),
      (∀ i, 0 < u i) ∧ (∀ i, 0 < cIn i) ∧ (∀ i, 0 < cOut i) ∧
        (∀ t, ∀ s ∈ sources t, 0 < w t s) ∧ (∀ t, (avail t).IsLoopless) ∧
        (∀ t, ∀ s ∈ sources t, s ∉ dests t s) ∧
        (∀ t, ∀ s ∈ sources t, (dests t s).Nonempty) ∧
        IsNbaIpOptimal u avail sources dests w cIn cOut f ∧
        HasZeroSourceInDegree sources f ∧
        HasAtMostOneInDegree sources f ∧
        ¬ (nbaActiveDigraph f 0 0).IsAcyclic ∧
        ¬ (nbaActiveDigraph f 0 0).toSimpleGraphInclusive.IsAcyclic := by
  let u : Fin 5 → ℝ := fun _ ↦ 1
  let cIn : Fin 5 → ℝ := fun _ ↦ 10
  let cOut : Fin 5 → ℝ := fun _ ↦ 10
  let avail : Fin 20 → Digraph (Fin 5) := fun _ ↦ (⊤ : Digraph (Fin 5)).loopless
  let sources : Fin 20 → Set (Fin 5) := fun t ↦ if t = 0 then {0} else ∅
  let dests : Fin 20 → Fin 5 → Set (Fin 5) := fun t s ↦ if t = 0 ∧ s = 0 then {4} else ∅
  let w : Fin 20 → Fin 5 → ℝ := fun _ _ ↦ 1
  let f : Fin 20 → Fin 5 → Fin 5 → Fin 5 → ℕ :=
    fun t s i j ↦
      if t = 0 ∧ s = 0 ∧
          ((i = 0 ∧ j = 4) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 1)) then
        1 else 0
  have hfz : ∀ t s, s ≠ 0 → ∀ i j, f t s i j = 0 := fun _ _ hs0 _ _ ↦ by simp [f, hs0]
  have hf_ip : IsNbaIpFeasible avail sources dests w cIn cOut f := by
    refine ⟨⟨fun _ _ _ _ ↦ by dsimp [f]; split_ifs <;> omega, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
    · intro t s i j hne
      dsimp [f] at hne
      split_ifs at hne with h
      · refine ⟨by simp [sources, h.1, h.2.1], ?_⟩
        simp only [avail, Digraph.loopless_adj, Digraph.top_adj, true_and]
        rcases h.2.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
      · exact (hne rfl).elim
    · intro t s hs
      rcases eq_or_ne t 0 with rfl | ht; swap; · exact absurd hs (by simp [sources, ht])
      simp only [sources, ↓reduceIte, Set.mem_singleton_iff] at hs; subst hs; decide
    · intro t s hs j hj
      rcases eq_or_ne t 0 with rfl | ht; swap; · exact absurd hs (by simp [sources, ht])
      simp only [sources, ↓reduceIte, Set.mem_singleton_iff] at hs; subst hs
      simp only [dests, ↓reduceIte, and_self, Set.mem_singleton_iff] at hj; subst hj; decide
    · intro t i
      rcases eq_or_ne t 0 with rfl | ht; swap; · simp [nbaEgress_apply, f, ht, cOut]
      rw [nbaEgress_eq_nat_sum_of_only_zero hfz]; dsimp [cOut]
      exact_mod_cast (by decide : ∀ i : Fin 5, ∑ j : Fin 5, f 0 0 i j ≤ 10) i
    · intro t i
      rcases eq_or_ne t 0 with rfl | ht; swap; · simp [nbaIngress_apply, f, ht, cIn]
      rw [nbaIngress_eq_nat_sum_of_only_zero hfz]; dsimp [cIn]
      exact_mod_cast (by decide : ∀ i : Fin 5, ∑ j : Fin 5, f 0 0 j i ≤ 10) i
    · intro t s hs j hj
      rcases eq_or_ne t 0 with rfl | ht; swap; · exact absurd hs (by simp [sources, ht])
      simp only [sources, ↓reduceIte, Set.mem_singleton_iff] at hs; subst hs
      simp only [dests, ↓reduceIte, and_self, Set.mem_singleton_iff] at hj
      exact (by decide : ∀ j : Fin 5, j ≠ 4 →
        ∑ i : Fin 5, f 0 0 i j ≤ ∑ k : Fin 5, f 0 0 j k) j hj
  have hcost_f : nbaTotalCost u w f = 0 :=
    nbaTotalCost_eq_zero_of_only_slot_zero hf_ip.isBinaryPlan (fun _ _ _ ↦ zero_le_one)
      fun t ht s i j ↦ by simp [f, ht]
  have hcyc := not_acyclic_of_three_cycle (f := f) (s := 0) (a := (1 : Fin 5)) (b := 2) (c := 3)
    (by decide) (by decide) (by decide) (by simp [f]) (by simp [f]) (by simp [f])
  refine ⟨u, cIn, cOut, avail, sources, dests, w, f,
    fun _ ↦ zero_lt_one, fun _ ↦ by norm_num, fun _ ↦ by norm_num,
    fun _ _ _ ↦ zero_lt_one, fun _ ↦ Digraph.isLoopless_loopless _,
    fun t s hs ↦ ?_, fun t s hs ↦ ?_,
    ⟨hf_ip, fun f' hf' ↦ hcost_f.symm ▸
      nbaTotalCost_nonneg hf'.isBinaryPlan (fun _ ↦ zero_le_one) (fun _ _ _ ↦ zero_le_one)⟩,
    ?_, ?_, hcyc.1, hcyc.2⟩
  · rcases eq_or_ne t 0 with rfl | ht; swap; · exact absurd hs (by simp [sources, ht])
    simp only [sources, ↓reduceIte, Set.mem_singleton_iff] at hs; subst hs; simp [dests]
  · rcases eq_or_ne t 0 with rfl | ht; swap; · exact absurd hs (by simp [sources, ht])
    simp only [sources, ↓reduceIte, Set.mem_singleton_iff] at hs; subst hs
    exact ⟨4, by simp [dests]⟩
  · intro t s hs
    rcases eq_or_ne t 0 with rfl | ht; swap; · exact absurd hs (by simp [sources, ht])
    simp only [sources, ↓reduceIte, Set.mem_singleton_iff] at hs; subst hs; decide
  · intro t s hs j _
    rcases eq_or_ne t 0 with rfl | ht; swap; · exact absurd hs (by simp [sources, ht])
    simp only [sources, ↓reduceIte, Set.mem_singleton_iff] at hs; subst hs
    exact (by decide : ∀ j : Fin 5, ∑ i : Fin 5, f 0 0 i j ≤ 1) j

/-- Standing-assumption-compliant counterexample on `Fin 4` (`p = 1`) showing that even when
every IP-feasible plan satisfies both `HasZeroSourceInDegree` and `HasAtMostOneInDegree` and
forms a rooted forest, `nbaActiveDigraph f 0 0` can fail to be connected (or a rooted tree) when
active vertices are not reachable from `s`. -/
theorem exists_unique_optimal_nbaIp_disconnected_despite_inDegree_bounds :
    ∃ (u cIn cOut : Fin 4 → ℝ) (avail : Fin 1 → Digraph (Fin 4))
      (sources : Fin 1 → Set (Fin 4)) (dests : Fin 1 → Fin 4 → Set (Fin 4))
      (w : Fin 1 → Fin 4 → ℝ),
      (∀ i, 0 < u i) ∧ (∀ i, 0 < cIn i) ∧ (∀ i, 0 < cOut i) ∧
        (∀ t, ∀ s ∈ sources t, 0 < w t s) ∧ (∀ t, (avail t).IsLoopless) ∧
        (∀ t, ∀ s ∈ sources t, s ∉ dests t s) ∧
        (∀ t, ∀ s ∈ sources t, (dests t s).Nonempty) ∧
        (∃ f, IsNbaIpOptimal u avail sources dests w cIn cOut f) ∧
        (∀ f, IsNbaIpFeasible avail sources dests w cIn cOut f →
          HasZeroSourceInDegree sources f ∧ HasAtMostOneInDegree sources f ∧
            (nbaActiveDigraph f 0 0).IsRootedForest ∧
            ¬ (nbaActiveDigraph f 0 0).toSimpleGraphInclusive.Connected ∧
            ¬ (nbaActiveDigraph f 0 0).IsRootedTree) := by
  let u : Fin 4 → ℝ := fun _ ↦ 1
  let cIn : Fin 4 → ℝ := fun _ ↦ 10
  let cOut : Fin 4 → ℝ := fun _ ↦ 10
  let avail : Fin 1 → Digraph (Fin 4) := fun _ ↦ Digraph.ofArcSet {(0, 1), (2, 3)}
  let sources : Fin 1 → Set (Fin 4) := fun _ ↦ {0}
  let dests : Fin 1 → Fin 4 → Set (Fin 4) := fun _ s ↦ if s = 0 then {1, 3} else ∅
  let w : Fin 1 → Fin 4 → ℝ := fun _ _ ↦ 1
  let f₀ : Fin 1 → Fin 4 → Fin 4 → Fin 4 → ℕ :=
    fun _ s i j ↦ if s = 0 ∧ ((i = 0 ∧ j = 1) ∨ (i = 2 ∧ j = 3)) then 1 else 0
  have hfz : ∀ t s, s ≠ 0 → ∀ i j, f₀ t s i j = 0 := fun _ _ hs0 _ _ ↦ by simp [f₀, hs0]
  have hf₀_ip : IsNbaIpFeasible avail sources dests w cIn cOut f₀ := by
    refine ⟨⟨fun _ _ _ _ ↦ by dsimp [f₀]; split_ifs <;> omega, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
    · intro t s i j hne
      dsimp [f₀] at hne
      split_ifs at hne with h
      · refine ⟨h.1, ?_⟩
        rcases h.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [avail]
      · exact (hne rfl).elim
    · intro t s hs; rcases Set.mem_singleton_iff.mp hs with rfl; decide
    · intro t s hs j hj
      rcases Set.mem_singleton_iff.mp hs with rfl
      simp only [dests, ↓reduceIte, Set.mem_insert_iff, Set.mem_singleton_iff] at hj
      rcases hj with rfl | rfl <;> decide
    · intro t i; rcases Fin.eq_zero t with rfl
      rw [nbaEgress_eq_nat_sum_of_only_zero hfz]; dsimp [cOut]
      exact_mod_cast (by decide : ∀ i : Fin 4, ∑ j : Fin 4, f₀ 0 0 i j ≤ 10) i
    · intro t i; rcases Fin.eq_zero t with rfl
      rw [nbaIngress_eq_nat_sum_of_only_zero hfz]; dsimp [cIn]
      exact_mod_cast (by decide : ∀ i : Fin 4, ∑ j : Fin 4, f₀ 0 0 j i ≤ 10) i
    · intro t s hs j hj
      rcases Set.mem_singleton_iff.mp hs with rfl; rcases Fin.eq_zero t with rfl
      simp only [dests, ↓reduceIte, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hj
      exact (by decide : ∀ j : Fin 4, j ≠ 1 → j ≠ 3 →
        ∑ i : Fin 4, f₀ 0 0 i j ≤ ∑ k : Fin 4, f₀ 0 0 j k) j hj.1 hj.2
  refine ⟨u, cIn, cOut, avail, sources, dests, w,
    fun _ ↦ zero_lt_one, fun _ ↦ by norm_num, fun _ ↦ by norm_num,
    fun _ _ _ ↦ zero_lt_one, fun _ v hvv ↦ ?_,
    fun _ s hs ↦ ?_, fun _ s hs ↦ ?_,
    exists_isNbaIpOptimal_of_feasible u avail sources dests w cIn cOut ⟨f₀, hf₀_ip⟩,
    fun f hf ↦ ?_⟩
  · simp only [avail, Digraph.ofArcSet_adj, Set.mem_insert_iff, Set.mem_singleton_iff,
      Prod.mk.injEq] at hvv
    rcases hvv with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> exact absurd h (by decide)
  · rcases Set.mem_singleton_iff.mp hs with rfl; simp [dests]
  · rcases Set.mem_singleton_iff.mp hs with rfl; exact ⟨1, by simp [dests]⟩
  · have hbin := hf.isBinaryPlan
    have hzero : ∀ i j : Fin 4, ¬ ((i = 0 ∧ j = 1) ∨ (i = 2 ∧ j = 3)) → f 0 0 i j = 0 :=
      fun i j hnot ↦ hbin.eq_zero_of_not_adj 0 (by simpa [avail, Prod.mk.injEq] using hnot)
    have h01 : f 0 0 0 1 = 1 := by
      have h1 := hf.2.2.1 0 0 (Set.mem_singleton 0) 1 (by simp [dests])
      rw [Fin.sum_univ_four, hzero 1 1 (by decide), hzero 2 1 (by decide),
        hzero 3 1 (by decide)] at h1; omega
    have h23 : f 0 0 2 3 = 1 := by
      have h3 := hf.2.2.1 0 0 (Set.mem_singleton 0) 3 (by simp [dests])
      rw [Fin.sum_univ_four, hzero 0 3 (by decide), hzero 1 3 (by decide),
        hzero 3 3 (by decide)] at h3; omega
    have hadj : ∀ i j : Fin 4,
        (nbaPlanDigraph f 0 0).Adj i j ↔ (i = 0 ∧ j = 1) ∨ (i = 2 ∧ j = 3) := fun i j ↦ by
      rw [nbaPlanDigraph_adj]
      refine ⟨fun heq ↦ by by_contra hnot; rw [hzero i j hnot] at heq; omega, ?_⟩
      rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> assumption
    have h0 : HasZeroSourceInDegree sources f := fun t s hs ↦ by
      rcases Fin.eq_zero t with rfl; rcases Set.mem_singleton_iff.mp hs with rfl
      rw [Fin.sum_univ_four, hzero 0 0 (by decide), hzero 1 0 (by decide),
        hzero 2 0 (by decide), hzero 3 0 (by decide)]
    have h1 : HasAtMostOneInDegree sources f := fun t s hs j _ ↦ by
      rcases Fin.eq_zero t with rfl; rcases Set.mem_singleton_iff.mp hs with rfl
      by_cases hj1 : j = 1
      · subst hj1; rw [Fin.sum_univ_four, hzero 1 1 (by decide), hzero 2 1 (by decide),
          hzero 3 1 (by decide), h01]
      · by_cases hj3 : j = 3
        · subst hj3; rw [Fin.sum_univ_four, hzero 0 3 (by decide), hzero 1 3 (by decide),
            hzero 3 3 (by decide), h23]
        · have hz : ∀ i : Fin 4, f 0 0 i j = 0 := fun i ↦
            hzero i j (by rintro (⟨_, rfl⟩ | ⟨_, rfl⟩) <;> contradiction)
          simp [hz]
    have hout : (nbaPlanDigraph f 0 0).IsOutForest := by
      refine ⟨fun v hv ↦ ?_, fun u₁ u₂ v hu₁ hu₂ ↦ ?_⟩
      · obtain ⟨u, hvu, huv⟩ := TransGen.head'_iff.mp hv
        have hleaf : ∀ x y : Fin 4, (nbaPlanDigraph f 0 0).Adj x y →
            ∀ z, ¬ (nbaPlanDigraph f 0 0).Adj y z := fun x y hxy z hyz ↦ by
          rw [hadj] at hxy hyz
          rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            rcases hyz with ⟨h, _⟩ | ⟨h, _⟩ <;> exact absurd h (by decide)
        rcases ReflTransGen.cases_head huv with rfl | ⟨w, hxw, _⟩
        · rw [hadj] at hvu
          rcases hvu with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> exact absurd (h₁.symm.trans h₂) (by decide)
        · exact hleaf v u hvu w hxw
      · rw [hadj] at hu₁ hu₂
        rcases hu₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          rcases hu₂ with ⟨rfl, h⟩ | ⟨rfl, h⟩
        · rfl
        · exact absurd h (by decide)
        · exact absurd h (by decide)
        · rfl
    have hact_out : (nbaActiveDigraph f 0 0).IsOutForest := hout.induce _
    have hrf : (nbaActiveDigraph f 0 0).IsRootedForest :=
      ⟨⟨hact_out.isOriented, hact_out.isAcyclic_toSimpleGraphInclusive⟩,
        hact_out.inNeighborSet_subsingleton⟩
    have hact0 : (nbaPlanDigraph f 0 0).IsActive 0 := ⟨1, .inl ((hadj 0 1).mpr (.inl ⟨rfl, rfl⟩))⟩
    have hact2 : (nbaPlanDigraph f 0 0).IsActive 2 := ⟨3, .inl ((hadj 2 3).mpr (.inr ⟨rfl, rfl⟩))⟩
    have hnot_conn : ¬ (nbaActiveDigraph f 0 0).toSimpleGraphInclusive.Connected := by
      intro hconn
      obtain ⟨p⟩ := hconn ⟨0, hact0⟩ ⟨2, hact2⟩
      have hinv : ∀ {a b : {v : Fin 4 // (nbaPlanDigraph f 0 0).IsActive v}},
          (nbaActiveDigraph f 0 0).toSimpleGraphInclusive.Walk a b →
          (a.1 = 0 ∨ a.1 = 1) → (b.1 = 0 ∨ b.1 = 1) := by
        intro a b q
        induction q with
        | nil => exact id
        | @cons x y z hxy _ ih =>
          intro hx
          apply ih
          rcases hxy.2 with hdir | hrev
          · have hxy' := (hadj x.1 y.1).mp (Digraph.induce_adj.mp hdir)
            rcases hxy' with ⟨_, hy⟩ | ⟨hx2, _⟩
            · exact .inr hy
            · rcases hx with h0' | h1'
              · exact absurd (hx2.symm.trans h0') (by decide)
              · exact absurd (hx2.symm.trans h1') (by decide)
          · have hyx' := (hadj y.1 x.1).mp (Digraph.induce_adj.mp hrev)
            rcases hyx' with ⟨hy, _⟩ | ⟨_, hx3⟩
            · exact .inl hy
            · rcases hx with h0' | h1'
              · exact absurd (hx3.symm.trans h0') (by decide)
              · exact absurd (hx3.symm.trans h1') (by decide)
      have h2 : (2 : Fin 4) = 0 ∨ (2 : Fin 4) = 1 := hinv p (.inl rfl)
      rcases h2 with h | h <;> exact absurd h (by decide)
    exact ⟨h0, h1, hrf, hnot_conn, fun ht ↦ hnot_conn ht.1.2.connected⟩

end PropositionCounterexamples

section AllocationTreesSection

variable {V : Type*}

private lemma reflTransGen_nbaActiveDigraph_of_reflTransGen {D : Digraph V} {a b : V}
    (ha : D.IsActive a) (hb : D.IsActive b) (hab : ReflTransGen D.Adj a b) :
    ReflTransGen (D.induce {v | D.IsActive v}).Adj ⟨a, ha⟩ ⟨b, hb⟩ := by
  induction hab with
  | refl => exact .refl
  | @tail x y _ hxy ih =>
    have hx : D.IsActive x := ⟨y, .inl hxy⟩
    exact (ih hx).tail (Digraph.induce_adj.mpr hxy)

/-- **Sharp repaired Proposition 1 (`nbaPlanDigraph` out-forest)**: under `IsBinaryPlan`,
`HasZeroSourceInDegree`, `HasAtMostOneInDegree`, and `IsSourceReachablePlan`, the plan digraph
`nbaPlanDigraph f t s` is an out-forest for every `s ∈ sources t`. -/
theorem isOutForest_nbaPlanDigraph [Fintype V] {p : ℕ} {avail : Fin p → Digraph V}
    {sources : Fin p → Set V} {f : Fin p → V → V → V → ℕ}
    (hf : IsBinaryPlan avail sources f) (h0 : HasZeroSourceInDegree sources f)
    (h1 : HasAtMostOneInDegree sources f) (hreach : IsSourceReachablePlan sources f)
    {t : Fin p} {s : V} (hs : s ∈ sources t) :
    (nbaPlanDigraph f t s).IsOutForest := by
  let D := nbaPlanDigraph f t s
  have hD_in_s : D.inDegree s = 0 := by
    rw [inDegree_nbaPlanDigraph_eq_sum hf]; exact h0 t s hs
  have hD_in_le : ∀ j, j ≠ s → D.inDegree j ≤ 1 := fun j hjs ↦ by
    rw [inDegree_nbaPlanDigraph_eq_sum hf]; exact h1 t s hs j hjs
  refine ⟨fun u huu ↦ ?_, fun u₁ u₂ v h₁ h₂ ↦ ?_⟩
  · obtain ⟨z, hzu, huz⟩ := TransGen.head'_iff.mp huu
    obtain ⟨q⟩ := Digraph.nonempty_arrowWalk_iff_reflTransGen.mpr huz
    let _ : Quiver V := ⟨D.AdjHom⟩
    let walk_uu : TauCeti.ArrowWalk D.AdjHom u u :=
      ((TauCeti.ArrowWalk.nil u : TauCeti.ArrowWalk D.AdjHom u u).cons ⟨hzu⟩).comp q
    have hlen_pos : 0 < walk_uu.length := by
      change 0 < (Quiver.Path.comp
        (Quiver.Path.cons (TauCeti.ArrowWalk.nil u : TauCeti.ArrowWalk D.AdjHom u u) ⟨hzu⟩)
        q).length
      rw [Quiver.Path.length_comp, Quiver.Path.length_cons, Quiver.Path.length_nil]
      omega
    obtain ⟨c, hc, -⟩ := walk_uu.exists_isCycle_arrows_subset hlen_pos
    have hc_pos : 0 < c.length := ((TauCeti.ArrowWalk.isCycle_def c).mp hc).1
    have hc_in : ∀ w ∈ c.vertices, ∃ x ∈ c.vertices, D.Adj x w := by
      intro w hw
      rw [TauCeti.ArrowWalk.vertices_eq_cons_map_target_arrows] at hw
      rcases List.mem_cons.mp hw with rfl | hw'
      · cases c with
        | nil => simp at hc_pos
        | @cons x _ c' e =>
          have hmem : ⟨x, w, e⟩ ∈ (TauCeti.ArrowWalk.cons c' e).arrows := by simp
          exact ⟨x, TauCeti.ArrowWalk.source_mem_vertices_of_mem_arrows
            (Q := D.AdjHom) (TauCeti.ArrowWalk.cons c' e) hmem, e.down⟩
      · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hw'
        exact ⟨a.1, TauCeti.ArrowWalk.source_mem_vertices_of_mem_arrows c ha, a.2.2.down⟩
    have hs_not_c : s ∉ c.vertices := fun hsc ↦ by
      obtain ⟨x, -, hxs⟩ := hc_in s hsc
      exact absurd hxs ((Digraph.inDegree_eq_zero_iff.mp hD_in_s) x)
    have hu_act : D.IsActive u := ⟨z, .inl hzu⟩
    obtain ⟨p_su⟩ := Digraph.nonempty_arrowWalk_iff_reflTransGen.mpr (hreach t s hs u hu_act)
    have hu_mem : u ∈ c.vertices := @Quiver.Path.start_mem_vertices V ⟨D.AdjHom⟩ u u c
    obtain ⟨x, y, e, -, hx, hy⟩ :=
      TauCeti.ArrowWalk.exists_mem_arrows_source_mem_target_notMem
        (C := {w | w ∉ c.vertices}) p_su hs_not_c (by simp [hu_mem])
    have hy_mem : y ∈ c.vertices := by simpa using hy
    obtain ⟨x', hx', hx'y⟩ := hc_in y hy_mem
    have hne : x ≠ x' := fun heq ↦ hx (heq ▸ hx')
    have hys : y ≠ s := fun heq ↦ hs_not_c (heq ▸ hy_mem)
    have hle : (D.inNeighborSet y).ncard ≤ 1 := by
      rw [← Digraph.inDegree_def]; exact hD_in_le y hys
    exact hne ((Set.ncard_le_one_iff (Set.toFinite _)).mp hle e.down hx'y)
  · by_cases hvs : v = s
    · subst hvs
      exact absurd h₁ ((Digraph.inDegree_eq_zero_iff.mp hD_in_s) u₁)
    · have hle : (D.inNeighborSet v).ncard ≤ 1 := by
        rw [← Digraph.inDegree_def]; exact hD_in_le v hvs
      exact (Set.ncard_le_one_iff (Set.toFinite _)).mp hle h₁ h₂

/-- Under `IsBinaryPlan`, `HasZeroSourceInDegree`, `HasAtMostOneInDegree`, and
`IsSourceReachablePlan`, `nbaPlanDigraph f t s` is a rooted forest. -/
theorem isRootedForest_nbaPlanDigraph [Fintype V] {p : ℕ} {avail : Fin p → Digraph V}
    {sources : Fin p → Set V} {f : Fin p → V → V → V → ℕ}
    (hf : IsBinaryPlan avail sources f) (h0 : HasZeroSourceInDegree sources f)
    (h1 : HasAtMostOneInDegree sources f) (hreach : IsSourceReachablePlan sources f)
    {t : Fin p} {s : V} (hs : s ∈ sources t) :
    (nbaPlanDigraph f t s).IsRootedForest :=
  let h := isOutForest_nbaPlanDigraph hf h0 h1 hreach hs
  ⟨⟨h.isOriented, h.isAcyclic_toSimpleGraphInclusive⟩, h.inNeighborSet_subsingleton⟩

/-- Under `IsBinaryPlan`, `HasZeroSourceInDegree`, `HasAtMostOneInDegree`, and
`IsSourceReachablePlan`, the active allocation digraph `nbaActiveDigraph f t s` is an out-forest.
-/
theorem isOutForest_nbaActiveDigraph [Fintype V] {p : ℕ} {avail : Fin p → Digraph V}
    {sources : Fin p → Set V} {f : Fin p → V → V → V → ℕ}
    (hf : IsBinaryPlan avail sources f) (h0 : HasZeroSourceInDegree sources f)
    (h1 : HasAtMostOneInDegree sources f) (hreach : IsSourceReachablePlan sources f)
    {t : Fin p} {s : V} (hs : s ∈ sources t) :
    (nbaActiveDigraph f t s).IsOutForest :=
  (isOutForest_nbaPlanDigraph hf h0 h1 hreach hs).induce _

/-- **Sharp repaired Proposition 1 (`nbaActiveDigraph` rooted forest)**: under `IsBinaryPlan`,
`HasZeroSourceInDegree`, `HasAtMostOneInDegree`, and `IsSourceReachablePlan`,
`nbaActiveDigraph f t s` is a rooted forest for every `s ∈ sources t`. -/
theorem isRootedForest_nbaActiveDigraph [Fintype V] {p : ℕ} {avail : Fin p → Digraph V}
    {sources : Fin p → Set V} {f : Fin p → V → V → V → ℕ}
    (hf : IsBinaryPlan avail sources f) (h0 : HasZeroSourceInDegree sources f)
    (h1 : HasAtMostOneInDegree sources f) (hreach : IsSourceReachablePlan sources f)
    {t : Fin p} {s : V} (hs : s ∈ sources t) :
    (nbaActiveDigraph f t s).IsRootedForest :=
  let h := isOutForest_nbaActiveDigraph hf h0 h1 hreach hs
  ⟨⟨h.isOriented, h.isAcyclic_toSimpleGraphInclusive⟩, h.inNeighborSet_subsingleton⟩

/-- Under `IsBinaryPlan`, `HasZeroSourceInDegree`, `HasAtMostOneInDegree`, and
`IsSourceReachablePlan`, `nbaActiveDigraph f t s` is oriented (asymmetric). -/
theorem isOriented_nbaActiveDigraph [Fintype V] {p : ℕ} {avail : Fin p → Digraph V}
    {sources : Fin p → Set V} {f : Fin p → V → V → V → ℕ}
    (hf : IsBinaryPlan avail sources f) (h0 : HasZeroSourceInDegree sources f)
    (h1 : HasAtMostOneInDegree sources f) (hreach : IsSourceReachablePlan sources f)
    {t : Fin p} {s : V} (hs : s ∈ sources t) :
    (nbaActiveDigraph f t s).IsOriented :=
  (isOutForest_nbaActiveDigraph hf h0 h1 hreach hs).isOriented

/-- Under `IsBinaryPlan`, `HasZeroSourceInDegree`, `HasAtMostOneInDegree`, and
`IsSourceReachablePlan`, `nbaActiveDigraph f t s` is directed-acyclic. -/
theorem isAcyclic_nbaActiveDigraph [Fintype V] {p : ℕ} {avail : Fin p → Digraph V}
    {sources : Fin p → Set V} {f : Fin p → V → V → V → ℕ}
    (hf : IsBinaryPlan avail sources f) (h0 : HasZeroSourceInDegree sources f)
    (h1 : HasAtMostOneInDegree sources f) (hreach : IsSourceReachablePlan sources f)
    {t : Fin p} {s : V} (hs : s ∈ sources t) :
    (nbaActiveDigraph f t s).IsAcyclic :=
  (isOutForest_nbaActiveDigraph hf h0 h1 hreach hs).isAcyclic

/-- Under `IsBinaryPlan`, `HasZeroSourceInDegree`, `HasAtMostOneInDegree`, and
`IsSourceReachablePlan`, the inclusive underlying simple graph of `nbaActiveDigraph f t s` is
acyclic. -/
theorem isAcyclic_toSimpleGraphInclusive_nbaActiveDigraph [Fintype V] {p : ℕ}
    {avail : Fin p → Digraph V} {sources : Fin p → Set V} {f : Fin p → V → V → V → ℕ}
    (hf : IsBinaryPlan avail sources f) (h0 : HasZeroSourceInDegree sources f)
    (h1 : HasAtMostOneInDegree sources f) (hreach : IsSourceReachablePlan sources f)
    {t : Fin p} {s : V} (hs : s ∈ sources t) :
    (nbaActiveDigraph f t s).toSimpleGraphInclusive.IsAcyclic :=
  (isOutForest_nbaActiveDigraph hf h0 h1 hreach hs).isAcyclic_toSimpleGraphInclusive

/-- Under `IsBinaryPlan`, `IsSourceReachablePlan`, and `1 ≤ ∑ j, f t s s j`, the inclusive
underlying simple graph of `nbaActiveDigraph f t s` is connected. -/
theorem connected_toSimpleGraphInclusive_nbaActiveDigraph [Fintype V] {p : ℕ}
    {avail : Fin p → Digraph V} {sources : Fin p → Set V} {f : Fin p → V → V → V → ℕ}
    (hf : IsBinaryPlan avail sources f) (hreach : IsSourceReachablePlan sources f)
    {t : Fin p} {s : V} (hs : s ∈ sources t) (hs_out : 1 ≤ ∑ j : V, f t s s j) :
    (nbaActiveDigraph f t s).toSimpleGraphInclusive.Connected := by
  rw [← outDegree_nbaPlanDigraph_eq_sum hf] at hs_out
  obtain ⟨j, hj⟩ := Digraph.outDegree_pos_iff.mp hs_out
  have hs_act : (nbaPlanDigraph f t s).IsActive s := ⟨j, .inl hj⟩
  let root : {v : V // (nbaPlanDigraph f t s).IsActive v} := ⟨s, hs_act⟩
  have hroot_reach : ∀ v : {v : V // (nbaPlanDigraph f t s).IsActive v},
      (nbaActiveDigraph f t s).toSimpleGraphInclusive.Reachable root v := fun v ↦
    Digraph.reflTransGen_imp_reachable
      (reflTransGen_nbaActiveDigraph_of_reflTransGen hs_act v.2 (hreach t s hs v.1 v.2))
  have : Nonempty {v : V // (nbaPlanDigraph f t s).IsActive v} := ⟨root⟩
  exact ⟨fun u v ↦ (hroot_reach u).symm.trans (hroot_reach v)⟩

/-- **Sharp repaired Proposition 2 (undirected tree)**: under `IsBinaryPlan`,
`HasZeroSourceInDegree`, `HasAtMostOneInDegree`, `IsSourceReachablePlan`, and `1 ≤ ∑ j, f t s s j`,
the inclusive underlying simple graph of `nbaActiveDigraph f t s` is a tree. -/
theorem isTree_toSimpleGraphInclusive_nbaActiveDigraph [Fintype V] {p : ℕ}
    {avail : Fin p → Digraph V} {sources : Fin p → Set V} {f : Fin p → V → V → V → ℕ}
    (hf : IsBinaryPlan avail sources f) (h0 : HasZeroSourceInDegree sources f)
    (h1 : HasAtMostOneInDegree sources f) (hreach : IsSourceReachablePlan sources f)
    {t : Fin p} {s : V} (hs : s ∈ sources t) (hs_out : 1 ≤ ∑ j : V, f t s s j) :
    (nbaActiveDigraph f t s).toSimpleGraphInclusive.IsTree :=
  ⟨connected_toSimpleGraphInclusive_nbaActiveDigraph hf hreach hs hs_out,
    isAcyclic_toSimpleGraphInclusive_nbaActiveDigraph hf h0 h1 hreach hs⟩

/-- **Sharp repaired Proposition 2 (rooted tree / arborescence)**: under `IsBinaryPlan`,
`HasZeroSourceInDegree`, `HasAtMostOneInDegree`, `IsSourceReachablePlan`, and `1 ≤ ∑ j, f t s s j`,
`nbaActiveDigraph f t s` is a rooted tree. -/
theorem isRootedTree_nbaActiveDigraph [Fintype V] {p : ℕ} {avail : Fin p → Digraph V}
    {sources : Fin p → Set V} {f : Fin p → V → V → V → ℕ}
    (hf : IsBinaryPlan avail sources f) (h0 : HasZeroSourceInDegree sources f)
    (h1 : HasAtMostOneInDegree sources f) (hreach : IsSourceReachablePlan sources f)
    {t : Fin p} {s : V} (hs : s ∈ sources t) (hs_out : 1 ≤ ∑ j : V, f t s s j) :
    (nbaActiveDigraph f t s).IsRootedTree :=
  let hrf := isRootedForest_nbaActiveDigraph hf h0 h1 hreach hs
  ⟨⟨hrf.isOriented, isTree_toSimpleGraphInclusive_nbaActiveDigraph hf h0 h1 hreach hs hs_out⟩,
    hrf.2⟩

/-- IP-feasible form of Proposition 2: for any `IsNbaIpFeasible` plan satisfying
`HasZeroSourceInDegree`, `HasAtMostOneInDegree`, and `IsSourceReachablePlan`, the active
allocation digraph `nbaActiveDigraph f t s` is a rooted tree for every active source
`s ∈ sources t`. -/
theorem isRootedTree_nbaActiveDigraph_of_isNbaIpFeasible [Fintype V] {p : ℕ}
    {avail : Fin p → Digraph V} {sources : Fin p → Set V} {dests : Fin p → V → Set V}
    {w : Fin p → V → ℝ} {cIn cOut : V → ℝ} {f : Fin p → V → V → V → ℕ}
    (hf : IsNbaIpFeasible avail sources dests w cIn cOut f)
    (h0 : HasZeroSourceInDegree sources f) (h1 : HasAtMostOneInDegree sources f)
    (hreach : IsSourceReachablePlan sources f) {t : Fin p} {s : V} (hs : s ∈ sources t) :
    (nbaActiveDigraph f t s).IsRootedTree :=
  isRootedTree_nbaActiveDigraph hf.isBinaryPlan h0 h1 hreach hs (hf.source_out t hs)

end AllocationTreesSection

end Papers.arxiv_2203_06725
