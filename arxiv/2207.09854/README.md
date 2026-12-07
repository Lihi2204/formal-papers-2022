# Lean 4 Formalization of *Auto-active Verification of Graph Algorithms, Written in OCaml*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This package formalizes the graph data structures, specifications, invariants, and verified
algorithms presented in Daniel Castanho and Mário Pereira, *Auto-active Verification of Graph
Algorithms, Written in OCaml* (`arXiv:2207.09854`), completely under standard Lean axioms.

## Source & Attribution

- **Title**: *Auto-active Verification of Graph Algorithms, Written in OCaml*
- **Author(s)**: Daniel Castanho, Mário Pereira
- **Copyright**: Copyright © 2022 Daniel Castanho, Mário Pereira (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2207.09854 (`arXiv:2207.09854v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Upstream Reuse

All formal mathematical definitions, GOSPEL specifications, invariants, auxiliary lemmas, and
algorithmic correctness/completeness/termination results from Sections 2–4 of
`main.tex` are formalized under `namespace Papers.arxiv_2207_09854`
and re-exported from `Papers/arxiv_2207_09854.lean`.

The formalization builds directly on canonical upstream carriers and results:

- `Mathlib.Combinatorics.Digraph.Basic` (`Digraph`) and `Mathlib.Logic.Relation`
  (`Relation.ReflTransGen`, `Relation.TransGen`)
- `Cslib.Foundations.Data.List.IsChainFromTo` (`List.IsChainFromTo`, bridged to `GraphModel.IsPath`)
- `Cslib.Foundations.Relation.Defs` (`Relation.Acyclic`)
- `CslibFrontier.Algorithms.Lean.DFS.TopologicalSort`
  (`Cslib.Algorithms.Lean.DFS.IsTopologicalOrder`, `IsTopologicalOrder.acyclic`,
  `acyclic_iff_exists_isTopologicalOrder`)

## Module Structure

- [Papers/arxiv_2207_09854.lean](Papers/arxiv_2207_09854/): top-level umbrella re-exporting all
  submodules.
- [Defs.lean](Papers/arxiv_2207_09854/Defs.lean): fast exponentiation (`fastExp`, `fastExpInt`), GOSPEL preorder
  comparators (`IsPreOrder`, `Comparable`, `OrderedTypeDft`, `intComparable`, `veCompare`),
  `eq_seq_list`, the abstract graph model `GraphModel` and functor interface `GraphOps` (`T`),
  and predicates `Edge`, `IsPath`, `IsCycle`, `HasPath` with bridges to `Digraph`,
  `List.IsChainFromTo`, `Relation.ReflTransGen`, and `Relation.Acyclic`.
- [GraphStructures.lean](Papers/arxiv_2207_09854/GraphStructures.lean): `PersistentLabeledGraph` (undirected labeled
  persistent graph with closure and symmetry invariants, `findAllEdges`, and `GraphOps`
  instantiation) and `ImperativeUnlabeledDigraph` (directed unlabeled state-transition graph with
  closure invariant and `GraphOps` instantiation).
- [CycleFinding.lean](Papers/arxiv_2207_09854/CycleFinding.lean): executable path and cycle certificate validators
  (`isSucc`, `iterPath`, `isPathFunc`, `getLastVertex`, `isCycleFunc`), certifying three-color DFS
  cycle finder (`findCycle`, `certifyCycleOrTopoSort`), and topological-sort acyclicity
  certification via `CslibFrontier`.
- [PathChecking.lean](Papers/arxiv_2207_09854/PathChecking.lean): ghost function and lemma `intermediate_value`
  (`intermediateValue`, `intermediateValue_spec`, `intermediate_value`), original BFS path checker
  (`BfsInv`, `BfsInv.completeness_invariant`, `checkPath`, cached `PathChecker`), and alternative
  disjoint-queue BFS (`AlteredBfsInv`, `AlteredBfsInv.queue_length_le_card`, `alteredCheckPath`,
  `alteredCheckPath_eq_checkPath`).
- [Examples.lean](Papers/arxiv_2207_09854/Examples.lean): concrete non-degenerate intended-domain witnesses (including the
  Section 3 `IntComparable` graph example, labeled parallel-edge graphs, cyclic and acyclic
  digraphs, and a concrete queue-overlap contrast between `bfsStep` and `alteredBfsStep`).

## Source-to-Lean Correspondence

| Source item (`main.tex`) | Lean declaration(s) (`Papers.arxiv_2207_09854`) |
| :--- | :--- |
| §2 `fast_exp` (`main.tex:353-360`) | `fastExp`, `fastExp_eq_pow`, `fastExpInt`, `fastExpInt_eq_pow`, `fastExpInt_eq_zpow` |
| §3 `IntComparable` & example (`main.tex:396-417`) | `intComparable`, `intOrderedTypeDft`, `section3_path_example` |
| §4.1 `COMPARABLE`, `ORDERED_TYPE_DFT`, `VE.compare` (`main.tex:459-488`) | `IsPreOrder`, `Comparable`, `OrderedTypeDft`, `veCompare`, `isPreOrder_veCompare` |
| §4.1 `PersistentLabeledGraph` & invariants (`main.tex:492-505`) | `PersistentLabeledGraph`, `PersistentLabeledGraph.addVertex`, `PersistentLabeledGraph.addEdgeE`, `PersistentLabeledGraph.addEdge`, `PersistentLabeledGraph.removeEdgeE`, `PersistentLabeledGraph.removeEdge`, `PersistentLabeledGraph.removeVertex`, `PersistentLabeledGraph.persistentLabeledGraphOps` |
| §4.1 `find_all_edges` successor membership (`main.tex:507-508`) | `PersistentLabeledGraph.mem_dom_of_mem_succEList`, `PersistentLabeledGraph.mem_findAllEdges_iff`, `PersistentLabeledGraph.endpoints_mem_dom_of_mem_findAllEdges` |
| §4.1 `eq_seq_list` (`main.tex:522-523`) | `eq_seq_list` |
| §1 & §4 `imperative_unlabeled_digraph.ml` (`main.tex:304, 425-427`) | `ImperativeUnlabeledDigraph`, `ImperativeUnlabeledDigraph.addVertex`, `ImperativeUnlabeledDigraph.addEdge`, `ImperativeUnlabeledDigraph.removeEdge`, `ImperativeUnlabeledDigraph.removeVertex`, `ImperativeUnlabeledDigraph.clear`, `ImperativeUnlabeledDigraph.imperativeDigraphOps` |
| §4.2 Graph signature `T` (`main.tex:563-579`) | `GraphModel`, `GraphOps`, `GraphOps.mem_dom_of_mem_succ` |
| §4.2 `edge`, `is_path` predicate & function (`main.tex:589-635`) | `GraphModel.Edge`, `GraphModel.IsPath`, `isSucc`, `iterPath`, `isPathFunc`, `isSucc_eq_true_iff`, `iterPath_eq_true_iff`, `isPathFunc_eq_true_iff` |
| §4.2 `get_last`, `is_cycle` predicate & function (`main.tex:641-665`) | `GraphModel.IsCycle`, `getLastVertex`, `getLastVertex_mem`, `getLastVertex_eq_getElem`, `isCycleFunc`, `isCycleFunc_eq_true_iff` |
| §4.2 `find_cycle` & topological-sort acyclicity certificate (`main.tex:534-556, 670`) | `certifyCycleOrTopoSort`, `certifyCycleOrTopoSort_spec`, `findCycle`, `findCycle_isCycleFunc`, `findCycle_ne_nil_iff`, `IsDomTopologicalOrder.no_cycle`, `not_exists_isCycle_iff_exists_topologicalOrder` |
| §4.3 `has_path`, BFS invariants & `check_path` (`main.tex:674-722`) | `GraphModel.HasPath`, `BfsInv`, `BfsInv.completeness_invariant`, `bfsStep`, `checkPath`, `checkPath_eq_true_iff`, `PathChecker`, `PathChecker.checkPath_snd_eq_true_iff` |
| §4.3 Ghost `intermediate_value` & lemma (`main.tex:728-760`) | `PathBoundary`, `intermediateValue`, `intermediateValue_spec`, `intermediate_value` |
| §4.3 Alternative BFS (`altered_path.ml`, `main.tex:763`) | `enqueueUnmarked`, `AlteredBfsInv`, `AlteredBfsInv.queue_length_le_card`, `alteredBfsStep`, `alteredCheckPath`, `alteredCheckPath_eq_true_iff`, `alteredCheckPath_eq_checkPath` |

## Formalization Notes

- **Imperative graph modeling**: Consistent with Cameleer's translation of OCaml programs into
  pure WhyML state transitions, `ImperativeUnlabeledDigraph` models the mutable hash-table graph
  operations (`imperative_unlabeled_digraph.ml`) as functional state transformers preserving the
  domain-closure invariant.
- **Generality of specifications**: `fastExp_eq_pow` generalizes `fast_exp` (`main.tex:353-360`)
  from `ℤ` to an arbitrary monoid `M`, paired with `fastExpInt_eq_zpow` retaining the explicit
  `0 ≤ n` precondition for `zpow` over a `GroupWithZero`. Likewise, `isPathFunc_eq_true_iff`
  omits the redundant `v₂ ∈ g.dom` precondition from `main.tex:613`, since it is not needed for
  the equivalence with `GraphModel.IsPath`.
- **Empirical appendix**: Appendix A (`main.tex:821-1010`) reports hardware specifications, Why3
  replay timings, and SMT solver proof counts; as purely empirical benchmark measurements, those
  tables have no theorem statements to formalize.
