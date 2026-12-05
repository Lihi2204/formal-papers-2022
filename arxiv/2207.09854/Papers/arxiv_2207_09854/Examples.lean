module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Castanho, Mário Pereira,
   "Auto-active Verification of Graph Algorithms, Written in OCaml", arXiv:2207.09854,
   https://arxiv.org/abs/2207.09854. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.Rat
public import Papers.arxiv_2207_09854.CycleFinding
public import Papers.arxiv_2207_09854.GraphStructures
public import Papers.arxiv_2207_09854.PathChecking

import Mathlib.Tactic.NormNum

/-!
# Concrete Intended-Domain Witnesses and Behavioral Contrasts

This module provides concrete, non-degenerate witnesses on multi-vertex graphs demonstrating
joint non-vacuity of all structures, invariants, and headline theorems from Daniel Castanho
and Mário Pereira, *Auto-active Verification of Graph Algorithms, Written in OCaml*
(`arXiv:2207.09854`):

1. Fast exponentiation witness on `ℤ` and `ℚ` (§2, `main.tex:353-360`).
2. The Section 3 `IntComparable` persistent labeled graph example (`main.tex:396-417`),
   including parallel labeled edges, `findAllEdges`, `isPathFunc`, `isCycleFunc`,
   `PathChecker.checkPath`, and `alteredCheckPath`.
3. Cyclic and acyclic `ImperativeUnlabeledDigraph` witnesses exercising `findCycle`,
   `certifyCycleOrTopoSort`, `IsDomTopologicalOrder`, and `intermediate_value`.
4. A concrete 3-vertex complete digraph trace contrasting `bfsStep` (whose queue overlaps
   `visited`, contains duplicate vertices, and exceeds `g.dom.card`) with `alteredBfsStep`
   (which preserves disjointness, distinctness, and `q.length ≤ g.dom.card`; `main.tex:763`).

## Main definitions

* `section3Graph`: 4-vertex `PersistentLabeledGraph ℤ ℤ` with parallel edges `(1, 10, 2)`,
  `(1, 20, 2)`, edge `(2, 30, 3)`, and isolated vertex `4`.
* `cycleDigraph`: 3-vertex directed cycle `0 → 1 → 2 → 0` in `ImperativeUnlabeledDigraph ℤ`.
* `diamondDag`: 4-vertex diamond DAG `0 → 1, 0 → 2, 1 → 3, 2 → 3` in
  `ImperativeUnlabeledDigraph ℤ`.
* `complete3Ops`: concrete computable `GraphOps ℤ Unit` for the 3-vertex complete loopless
  digraph on `{0, 1, 2}`.

## Main results

* `fastExp_witness`: concrete verification of `fastExp` and `fastExpInt`.
* `section3_path_example`: joint witness for `PersistentLabeledGraph`, `findAllEdges`,
  `isPathFunc`, `isCycleFunc`, `PathChecker`, `checkPath`, and `alteredCheckPath`.
* `cycleDigraph_findCycle_witness`, `diamondDag_acyclic_witness`: joint witnesses for
  `findCycle`, `certifyCycleOrTopoSort`, `IsDomTopologicalOrder`, `checkPath`, and
  `intermediate_value`.
* `bfs_overlap_vs_altered_disjoint`: formal contrast proving queue/visited overlap,
  duplicate entries, and `q.length > g.dom.card` in original BFS vs. disjointness,
  distinctness, and `q.length ≤ g.dom.card` in altered BFS (`main.tex:763`).
-/

public section

namespace Papers.arxiv_2207_09854

open scoped List

/-! ### Section 2 Witness: `fast_exp` -/

/-- Concrete evaluation of `fastExp` on `ℤ` and `fastExpInt` on `ℚ` (`main.tex:353-360`). -/
theorem fastExp_witness :
    fastExp (3 : ℤ) 10 = 59049 ∧ fastExpInt (2 : ℚ) (5 : ℤ) = 32 := by
  rw [fastExp_eq_pow, fastExpInt_eq_zpow (2 : ℚ) (by norm_num : (0 : ℤ) ≤ 5)]
  norm_num

/-! ### Section 3 & 4.1 Witness: Persistent Labeled Graph with Parallel Edges -/

/-- Four-vertex `PersistentLabeledGraph ℤ ℤ` extending the Section 3 example (`main.tex:409-416`):
vertices `{1, 2, 3, 4}`, parallel labeled undirected edges `(1, 10, 2)` and `(1, 20, 2)`,
labeled edge `(2, 30, 3)`, and isolated vertex `4`. -/
def section3Graph : PersistentLabeledGraph ℤ ℤ :=
  ((((PersistentLabeledGraph.empty.addEdgeE 1 10 2).addEdgeE 1 20 2).addEdgeE 2 30 3).addVertex 4)

/-- Non-degenerate joint witness for `PersistentLabeledGraph`, `findAllEdges`, `isPathFunc`,
`isCycleFunc`, `PathChecker.checkPath`, `checkPath`, and `alteredCheckPath`
(`main.tex:396-417, 492-508`). -/
theorem section3_path_example :
    let ops := PersistentLabeledGraph.persistentLabeledGraphOps (E := ℤ) intComparable
    let g := section3Graph
    (1 : ℤ) ∈ (ops.model g).dom ∧
    (1, 10, 2) ∈ g.findAllEdges 1 2 ∧
    (1, 20, 2) ∈ g.findAllEdges 1 2 ∧
    isPathFunc ops 1 [2, 3] 3 g = true ∧
    isPathFunc ops 1 [3] 3 g = false ∧
    isCycleFunc ops [2, 1] g = true ∧
    (∃ hv₁ : (1 : ℤ) ∈ (ops.model g).dom,
      ∃ hv₁pc : (1 : ℤ) ∈ (ops.model (PathChecker.create ops g).graph).dom,
        ((PathChecker.create ops g).checkPath 1 3 hv₁pc).2 = true ∧
        alteredCheckPath ops g 1 3 hv₁ = true ∧
        checkPath ops g 1 4 hv₁ = false ∧
        alteredCheckPath ops g 1 4 hv₁ = false) := by
  let ops := PersistentLabeledGraph.persistentLabeledGraphOps (E := ℤ) intComparable
  let g := section3Graph
  have hdomIff : ∀ v : ℤ, v ∈ g.dom ↔ v = 4 ∨ v = 2 ∨ v = 3 ∨ v = 1 := by
    intro v
    simp only [g, section3Graph, PersistentLabeledGraph.addVertex_dom,
      PersistentLabeledGraph.addEdgeE_dom, PersistentLabeledGraph.empty_dom,
      Finset.mem_insert, Finset.notMem_empty, or_false]
    omega
  have h1dom : (1 : ℤ) ∈ g.dom := (hdomIff 1).mpr (by omega)
  have h2dom : (2 : ℤ) ∈ g.dom := (hdomIff 2).mpr (by omega)
  have h3dom : (3 : ℤ) ∈ g.dom := (hdomIff 3).mpr (by omega)
  have h12_10 : ((2 : ℤ), (10 : ℤ)) ∈ g.adj 1 := by
    simp [g, section3Graph, PersistentLabeledGraph.mem_adj_addEdgeE_iff]
  have h12_20 : ((2 : ℤ), (20 : ℤ)) ∈ g.adj 1 := by
    simp [g, section3Graph, PersistentLabeledGraph.mem_adj_addEdgeE_iff]
  have h21_10 : ((1 : ℤ), (10 : ℤ)) ∈ g.adj 2 := by
    simp [g, section3Graph, PersistentLabeledGraph.mem_adj_addEdgeE_iff]
  have h23_30 : ((3 : ℤ), (30 : ℤ)) ∈ g.adj 2 := by
    simp [g, section3Graph, PersistentLabeledGraph.mem_adj_addEdgeE_iff]
  have hno13 : ∀ l : ℤ, ((3 : ℤ), l) ∉ g.adj 1 := by
    intro l
    simp [g, section3Graph, PersistentLabeledGraph.mem_adj_addEdgeE_iff]
  have hno4 : ∀ u w l : ℤ, (w, l) ∈ g.adj u → w ≠ 4 := by
    intro u w l hmem
    simp only [g, section3Graph, PersistentLabeledGraph.addVertex_adj,
      PersistentLabeledGraph.mem_adj_addEdgeE_iff, PersistentLabeledGraph.empty_adj,
      Finset.notMem_empty, false_or] at hmem
    omega
  have hopsDom : (ops.model g).dom = g.dom :=
    PersistentLabeledGraph.persistentLabeledGraphOps_model_dom intComparable g
  have hopsEdge : ∀ u v, (ops.model g).Edge u v ↔ ∃ l, (v, l) ∈ g.adj u :=
    PersistentLabeledGraph.persistentLabeledGraphOps_model_edge_iff intComparable g
  have h1m : (1 : ℤ) ∈ (ops.model g).dom := hopsDom.symm ▸ h1dom
  have h2m : (2 : ℤ) ∈ (ops.model g).dom := hopsDom.symm ▸ h2dom
  have h3m : (3 : ℤ) ∈ (ops.model g).dom := hopsDom.symm ▸ h3dom
  have he12 : (ops.model g).Edge 1 2 := (hopsEdge 1 2).mpr ⟨10, h12_10⟩
  have he21 : (ops.model g).Edge 2 1 := (hopsEdge 2 1).mpr ⟨10, h21_10⟩
  have he23 : (ops.model g).Edge 2 3 := (hopsEdge 2 3).mpr ⟨30, h23_30⟩
  have hpath13 : (ops.model g).IsPath 1 [2, 3] 3 := by
    rw [GraphModel.isPath_cons_iff, GraphModel.isPath_singleton_iff]
    exact ⟨he12, h1m, he23, h2m⟩
  have hnotPath13 : ¬ (ops.model g).IsPath 1 [3] 3 := by
    rw [GraphModel.isPath_singleton_iff, hopsEdge]
    rintro ⟨⟨l, hl⟩, _⟩
    exact hno13 l hl
  have hcyc21 : (ops.model g).IsCycle [2, 1] := by
    rw [GraphModel.isCycle_of_ne_nil_iff _ (by decide)]
    simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.add_one_sub_one,
      List.getElem_cons_succ, List.getElem_cons_zero]
    rw [GraphModel.isPath_cons_iff, GraphModel.isPath_singleton_iff]
    exact ⟨he12, h1m, he21, h2m⟩
  have hnotHas14 : ¬ (ops.model g).HasPath 1 4 := by
    intro hhas
    obtain ⟨p, hp⟩ := (GraphModel.hasPath_iff _ 1 4).mp hhas
    have hlastNe : ∀ (u : ℤ) (l : List ℤ), (ops.model g).IsPath u l 4 → u ≠ 4 → False := by
      intro u l hl hu
      induction l generalizing u with
      | nil =>
        rw [GraphModel.isPath_nil_iff] at hl
        exact hu hl
      | cons y ys ihl =>
        rw [GraphModel.isPath_cons_iff] at hl
        obtain ⟨l', hl'⟩ := (hopsEdge u y).mp hl.1
        exact ihl y hl.2.2 (hno4 u y l' hl')
    exact hlastNe 1 p hp (by decide)
  have h1pc : (1 : ℤ) ∈ (ops.model (PathChecker.create ops g).graph).dom := by
    simpa [PathChecker.create_graph] using h1m
  refine ⟨h1m, (g.mem_findAllEdges_iff 1 2 _).mpr ⟨rfl, rfl, h12_10⟩,
    (g.mem_findAllEdges_iff 1 2 _).mpr ⟨rfl, rfl, h12_20⟩, ?_, ?_, ?_, h1m, h1pc, ?_, ?_, ?_, ?_⟩
  · refine (isPathFunc_eq_true_iff ops 1 [2, 3] 3 g h1m ?_).mpr hpath13
    intro v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl <;> assumption
  · rw [Bool.eq_false_iff, ne_eq]
    intro htrue
    exact hnotPath13 ((isPathFunc_eq_true_iff ops 1 [3] 3 g h1m (by
      intro v hv
      rcases List.mem_singleton.mp hv with rfl
      exact h3m)).mp htrue)
  · refine (isCycleFunc_eq_true_iff ops [2, 1] g ?_).mpr hcyc21
    intro v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl <;> assumption
  · rw [PathChecker.checkPath_snd_eq_true_iff, PathChecker.create_graph]
    exact (GraphModel.hasPath_iff _ 1 3).mpr ⟨[2, 3], hpath13⟩
  · rw [alteredCheckPath_eq_true_iff]
    exact (GraphModel.hasPath_iff _ 1 3).mpr ⟨[2, 3], hpath13⟩
  · rw [Bool.eq_false_iff, ne_eq, checkPath_eq_true_iff]
    exact hnotHas14
  · rw [Bool.eq_false_iff, ne_eq, alteredCheckPath_eq_true_iff]
    exact hnotHas14

/-! ### Section 4.2 Witnesses: Directed Cycle vs. Acyclic Diamond DAG -/

/-- Three-vertex directed cycle `0 → 1 → 2 → 0` in `ImperativeUnlabeledDigraph ℤ`. -/
def cycleDigraph : ImperativeUnlabeledDigraph ℤ :=
  ((ImperativeUnlabeledDigraph.empty.addEdge 0 1).addEdge 1 2).addEdge 2 0

/-- Four-vertex diamond DAG `0 → 1, 0 → 2, 1 → 3, 2 → 3` in `ImperativeUnlabeledDigraph ℤ`. -/
def diamondDag : ImperativeUnlabeledDigraph ℤ :=
  (((ImperativeUnlabeledDigraph.empty.addEdge 0 1).addEdge 0 2).addEdge 1 3).addEdge 2 3

/-- Non-degenerate cyclic witness for `ImperativeUnlabeledDigraph`, `isCycleFunc`, `findCycle`,
and `certifyCycleOrTopoSort` (`main.tex:534-556, 641-665`). -/
theorem cycleDigraph_findCycle_witness :
    let ops := ImperativeUnlabeledDigraph.imperativeDigraphOps intComparable
    let g := cycleDigraph
    isCycleFunc ops [1, 2, 0] g = true ∧
    findCycle ops g ≠ [] ∧
    isCycleFunc ops (findCycle ops g) g = true ∧
    (ops.model g).IsCycle (findCycle ops g) := by
  let ops := ImperativeUnlabeledDigraph.imperativeDigraphOps intComparable
  let g := cycleDigraph
  have hmodel : ops.model g = g.toGraphModel :=
    ImperativeUnlabeledDigraph.imperativeDigraphOps_model intComparable g
  have hdom : ∀ v ∈ ([1, 2, 0] : List ℤ), v ∈ (ops.model g).dom := by
    intro v hv
    rw [hmodel, ImperativeUnlabeledDigraph.toGraphModel_dom]
    simp only [g, cycleDigraph, ImperativeUnlabeledDigraph.addEdge_dom,
      ImperativeUnlabeledDigraph.empty_dom, Finset.mem_insert, Finset.notMem_empty, or_false]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    omega
  have hedge : ∀ u v, (ops.model g).Edge u v ↔
      (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 0) := by
    intro u v
    rw [hmodel, g.toGraphModel_edge_iff]
    simp only [g, cycleDigraph, ImperativeUnlabeledDigraph.mem_adj_addEdge_iff,
      ImperativeUnlabeledDigraph.empty_adj, Finset.notMem_empty, false_or]
    tauto
  have hcyc : (ops.model g).IsCycle [1, 2, 0] := by
    rw [GraphModel.isCycle_of_ne_nil_iff _ (by decide)]
    simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.add_one_sub_one,
      List.getElem_cons_succ, List.getElem_cons_zero]
    rw [GraphModel.isPath_cons_iff, GraphModel.isPath_cons_iff, GraphModel.isPath_singleton_iff]
    refine ⟨(hedge 0 1).mpr (Or.inl ⟨rfl, rfl⟩), hdom 0 (by simp),
      (hedge 1 2).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩)), hdom 1 (by simp),
      (hedge 2 0).mpr (Or.inr (Or.inr ⟨rfl, rfl⟩)), hdom 2 (by simp)⟩
  have hne : findCycle ops g ≠ [] := (findCycle_ne_nil_iff ops g).mpr ⟨[1, 2, 0], hcyc⟩
  exact ⟨(isCycleFunc_eq_true_iff ops [1, 2, 0] g hdom).mpr hcyc, hne,
    findCycle_isCycleFunc ops g hne, findCycle_isCycle ops g hne⟩

/-- Non-degenerate acyclic witness for `diamondDag`: topological order `[0, 1, 2, 3]` certifies
acyclicity, `findCycle` returns `[]`, `checkPath`/`alteredCheckPath` decide reachability, and
`intermediateValue` finds the boundary edge `1 → 3` (`main.tex:670, 728-763`). -/
theorem diamondDag_acyclic_witness :
    let ops := ImperativeUnlabeledDigraph.imperativeDigraphOps intComparable
    let g := diamondDag
    IsDomTopologicalOrder (ops.model g) [0, 1, 2, 3] ∧
    findCycle ops g = [] ∧
    (∃ hv₀ : (0 : ℤ) ∈ (ops.model g).dom, ∃ hv₃ : (3 : ℤ) ∈ (ops.model g).dom,
      checkPath ops g 0 3 hv₀ = true ∧
      alteredCheckPath ops g 0 3 hv₀ = true ∧
      checkPath ops g 3 0 hv₃ = false ∧
      alteredCheckPath ops g 3 0 hv₃ = false) ∧
    (∃ (hpath : (ops.model g).IsPath 0 [1, 3] 3),
      let p : ℤ → Bool := fun x => decide (x = 0 ∨ x = 1)
      intermediateValue (ops.model g) p 0 3 [1, 3] (by decide) (by decide) hpath =
        ⟨1, 3, [1], []⟩) := by
  let ops := ImperativeUnlabeledDigraph.imperativeDigraphOps intComparable
  let g := diamondDag
  have hmodel : ops.model g = g.toGraphModel :=
    ImperativeUnlabeledDigraph.imperativeDigraphOps_model intComparable g
  have hdomIff : ∀ v : ℤ, v ∈ (ops.model g).dom ↔ v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 := by
    intro v
    rw [hmodel, ImperativeUnlabeledDigraph.toGraphModel_dom]
    simp only [g, diamondDag, ImperativeUnlabeledDigraph.addEdge_dom,
      ImperativeUnlabeledDigraph.empty_dom, Finset.mem_insert, Finset.notMem_empty, or_false]
    omega
  have hedge : ∀ u v : ℤ, (ops.model g).Edge u v ↔
      (u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 2) ∨ (u = 1 ∧ v = 3) ∨ (u = 2 ∧ v = 3) := by
    intro u v
    rw [hmodel, g.toGraphModel_edge_iff]
    simp only [g, diamondDag, ImperativeUnlabeledDigraph.mem_adj_addEdge_iff,
      ImperativeUnlabeledDigraph.empty_adj, Finset.notMem_empty, false_or]
    tauto
  have htopo : IsDomTopologicalOrder (ops.model g) [0, 1, 2, 3] := by
    refine ⟨by decide, fun v => ?_, fun u v _ huv => ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, hdomIff]
    · rcases (hedge u v).mp huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact List.Sublist.cons_cons 0 (List.Sublist.cons_cons 1 (List.nil_sublist _))
      · exact List.Sublist.cons_cons 0 (List.Sublist.cons 1
          (List.Sublist.cons_cons 2 (List.nil_sublist _)))
      · exact List.Sublist.cons 0 (List.Sublist.cons_cons 1 (List.Sublist.cons 2
          (List.Sublist.cons_cons 3 List.Sublist.slnil)))
      · exact List.Sublist.cons 0 (List.Sublist.cons 1 (List.Sublist.cons_cons 2
          (List.Sublist.cons_cons 3 List.Sublist.slnil)))
  have hfindNil : findCycle ops g = [] := by
    by_contra hne
    obtain ⟨c, hc⟩ := (findCycle_ne_nil_iff ops g).mp hne
    exact htopo.no_cycle c hc
  have hv₀ : (0 : ℤ) ∈ (ops.model g).dom := (hdomIff 0).mpr (Or.inl rfl)
  have hv₁ : (1 : ℤ) ∈ (ops.model g).dom := (hdomIff 1).mpr (Or.inr (Or.inl rfl))
  have hv₃ : (3 : ℤ) ∈ (ops.model g).dom := (hdomIff 3).mpr (Or.inr (Or.inr (Or.inr rfl)))
  have hpath03 : (ops.model g).IsPath 0 [1, 3] 3 := by
    rw [GraphModel.isPath_cons_iff, GraphModel.isPath_singleton_iff]
    exact ⟨(hedge 0 1).mpr (Or.inl ⟨rfl, rfl⟩), hv₀,
      (hedge 1 3).mpr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))), hv₁⟩
  have hnot30 : ¬ (ops.model g).HasPath 3 0 := by
    intro hhas
    obtain ⟨p, hp⟩ := (GraphModel.hasPath_iff _ 3 0).mp hhas
    cases p with
    | nil =>
      rw [GraphModel.isPath_nil_iff] at hp
      omega
    | cons x xs =>
      rw [GraphModel.isPath_cons_iff] at hp
      have h3x := (hedge 3 x).mp hp.1
      omega
  refine ⟨htopo, hfindNil, ⟨hv₀, hv₃, ?_, ?_, ?_, ?_⟩, hpath03, ?_⟩
  · rw [checkPath_eq_true_iff]
    exact (GraphModel.hasPath_iff _ 0 3).mpr ⟨[1, 3], hpath03⟩
  · rw [alteredCheckPath_eq_true_iff]
    exact (GraphModel.hasPath_iff _ 0 3).mpr ⟨[1, 3], hpath03⟩
  · rw [Bool.eq_false_iff, ne_eq, checkPath_eq_true_iff]
    exact hnot30
  · rw [Bool.eq_false_iff, ne_eq, alteredCheckPath_eq_true_iff]
    exact hnot30
  · dsimp only
    rw [intermediateValue_cons_of_eq_true (ops.model g) _ 0 3 1 [3] _ _ hpath03 (by decide)]
    rw [intermediateValue_cons_of_eq_false (ops.model g) _ 1 3 3 [] _ _ _ (by decide)]

/-! ### Section 4.3 Contrast: Original BFS vs. Altered BFS (`main.tex:763`) -/

/-- Concrete computable `GraphOps ℤ Unit` for the 3-vertex complete loopless digraph on
`{0, 1, 2}`: `succ 0 = [1, 2]`, `succ 1 = [0, 2]`, `succ 2 = [0, 1]`. -/
def complete3Ops : GraphOps ℤ Unit where
  isDirected := true
  vertex := intComparable
  model _ :=
    { isDirected := true
      dom := {0, 1, 2}
      suc v := if v = 0 then {1, 2} else if v = 1 then {0, 2} else if v = 2 then {0, 1} else ∅
      mem_dom_of_mem_suc := by
        intro v₁ v₂ _ hv₂
        split_ifs at hv₂ <;> simp only [Finset.mem_insert, Finset.mem_singleton,
          Finset.notMem_empty] at hv₂ ⊢ <;> omega }
  is_directed_eq _ := rfl
  succ _ v := if v = 0 then [1, 2] else if v = 1 then [0, 2] else if v = 2 then [0, 1] else []
  mem_succ_iff _ v _ v' := by
    by_cases h0 : v = 0
    · simp [h0]
    · by_cases h1 : v = 1
      · simp [h1]
      · by_cases h2 : v = 2
        · simp [h2]
        · simp [h0, h1, h2]
  all _ := [0, 1, 2]
  mem_all_iff _ v := by simp

/-- **Behavioral contrast (`main.tex:763`)**: on the 3-vertex complete digraph (`complete3Ops`),
searching for an unreachable target `99` from `0`:
1. In the original BFS (`bfsStep`), after 3 steps `q₃ = [0, 2, 0, 1]` and `visited₃ = {0, 1, 2}`:
   `q₃` overlaps `visited₃` (`0 ∈ q₃ ∧ 0 ∈ visited₃`), contains duplicate entries (`¬ q₃.Nodup`),
   and strictly exceeds the graph's vertex count (`q₃.length = 4 > 3 = dom.card`).
2. In the altered BFS (`alteredBfsStep`), every step keeps `visited` and `q` disjoint, keeps
   `q` duplicate-free, and satisfies `q.length ≤ 3 = dom.card`, reaching `q₃ = []` after 3 steps. -/
theorem bfs_overlap_vs_altered_disjoint :
    (∃ q₁ v₁ q₂ v₂ q₃ v₃,
      bfsStep complete3Ops () 99 [0] ∅ = Sum.inr (q₁, v₁) ∧
      bfsStep complete3Ops () 99 q₁ v₁ = Sum.inr (q₂, v₂) ∧
      bfsStep complete3Ops () 99 q₂ v₂ = Sum.inr (q₃, v₃) ∧
      (0 : ℤ) ∈ q₃ ∧ (0 : ℤ) ∈ v₃ ∧
      ¬ q₃.Nodup ∧
      (complete3Ops.model ()).dom.card < q₃.length) ∧
    (∃ q₁ m₁ v₁ q₂ m₂ v₂ q₃ m₃ v₃,
      alteredBfsStep complete3Ops () 99 [0] {0} ∅ = Sum.inr (q₁, m₁, v₁) ∧
      alteredBfsStep complete3Ops () 99 q₁ m₁ v₁ = Sum.inr (q₂, m₂, v₂) ∧
      alteredBfsStep complete3Ops () 99 q₂ m₂ v₂ = Sum.inr (q₃, m₃, v₃) ∧
      q₃ = [] ∧
      (∀ x ∈ q₁, x ∉ v₁) ∧ q₁.Nodup ∧ q₁.length ≤ (complete3Ops.model ()).dom.card ∧
      (∀ x ∈ q₂, x ∉ v₂) ∧ q₂.Nodup ∧ q₂.length ≤ (complete3Ops.model ()).dom.card ∧
      (∀ x ∈ q₃, x ∉ v₃) ∧ q₃.Nodup ∧ q₃.length ≤ (complete3Ops.model ()).dom.card) := by
  have heq0 : complete3Ops.vertex.equal 0 99 = false :=
    (complete3Ops.vertex.equal_eq_false_iff 0 99).mpr (by decide)
  have heq1 : complete3Ops.vertex.equal 1 99 = false :=
    (complete3Ops.vertex.equal_eq_false_iff 1 99).mpr (by decide)
  have heq2 : complete3Ops.vertex.equal 2 99 = false :=
    (complete3Ops.vertex.equal_eq_false_iff 2 99).mpr (by decide)
  have hs0 : complete3Ops.succ () 0 = [1, 2] := by rfl
  have hs1 : complete3Ops.succ () 1 = [0, 2] := by rfl
  have hs2 : complete3Ops.succ () 2 = [0, 1] := by rfl
  have hcard : (complete3Ops.model ()).dom.card = 3 := by decide
  constructor
  · refine ⟨[1, 2], {0}, [2, 0, 2], {1, 0}, [0, 2, 0, 1], {2, 1, 0},
      ?_, ?_, ?_, by simp, by simp, by decide, by simp [hcard]⟩
    · rw [bfsStep_cons, heq0, hs0]
      simp
    · rw [bfsStep_cons, heq1, hs1]
      simp
    · rw [bfsStep_cons, heq2, hs2]
      simp
  · refine ⟨[1, 2], {2, 1, 0}, {0}, [2], {2, 1, 0}, {1, 0}, [], {2, 1, 0}, {2, 1, 0},
      ?_, ?_, ?_, rfl, ?_, by decide, by simp [hcard], ?_, by decide, by simp [hcard],
      by simp, by decide, by simp [hcard]⟩
    · rw [alteredBfsStep_cons, heq0, hs0]
      simp only [Bool.false_eq_true, ↓reduceIte, enqueueUnmarked_cons, enqueueUnmarked_nil]
      have h10 : (1 : ℤ) ∉ ({0} : Finset ℤ) := by decide
      have h210 : (2 : ℤ) ∉ insert (1 : ℤ) ({0} : Finset ℤ) := by decide
      simp [h10, h210]
    · rw [alteredBfsStep_cons, heq1, hs1]
      simp only [Bool.false_eq_true, ↓reduceIte, enqueueUnmarked_cons, enqueueUnmarked_nil]
      have h0m : (0 : ℤ) ∈ ({2, 1, 0} : Finset ℤ) := by decide
      have h2m : (2 : ℤ) ∈ ({2, 1, 0} : Finset ℤ) := by decide
      simp [h0m, h2m]
    · rw [alteredBfsStep_cons, heq2, hs2]
      simp only [Bool.false_eq_true, ↓reduceIte, enqueueUnmarked_cons, enqueueUnmarked_nil]
      have h0m : (0 : ℤ) ∈ ({2, 1, 0} : Finset ℤ) := by decide
      have h1m : (1 : ℤ) ∈ ({2, 1, 0} : Finset ℤ) := by decide
      simp [h0m, h1m]
    · intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> decide
    · intro x hx
      rcases List.mem_singleton.mp hx with rfl
      decide

end Papers.arxiv_2207_09854
