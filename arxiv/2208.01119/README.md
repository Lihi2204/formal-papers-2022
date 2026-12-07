# Reduction Rules and ILP Are All You Need: Minimal Directed Feedback Vertex Set

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Alex Meiburg's PACE 2022 solver paper, *Reduction Rules and ILP Are All You Need: Minimal Directed Feedback Vertex Set* (`arXiv:2208.01119`).

## Source & Attribution

- **Title**: *Reduction Rules and ILP Are All You Need: Minimal Directed Feedback Vertex Set*
- **Author(s)**: Alex Meiburg
- **Copyright**: Copyright © 2022 Alex Meiburg (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2208.01119 (`arXiv:2208.01119v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

The paper presents an exact reduction-and-ILP solver for the **Directed Feedback Vertex Set (DFVS)** problem, decomposing DFVS into a mixed hitting-set problem combining size-2 edges (vertex cover), larger chordless cycle constraints ("big sets"), and residual digraph DFVS constraints, together with an executable block-counting DFS chordless-cycle enumerator (Appendix B, Algorithm 1) and a generalization of the Xiao–Nagamochi desk reduction (Appendix C).

All declarations live in `namespace Papers.arxiv_2208_01119`, build on canonical `Mathlib` (`Digraph`, `SimpleGraph`, `SimpleGraph.IsVertexCover`, `SimpleGraph.vertexCoverNum`) and `CslibFrontier` (`Relation.Acyclic`, `Relation.acyclic_iff_forall_nodup_not_cycle_chain`) carriers, and are verified with zero `sorry`s under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Module Structure & Source Correspondence

| Module | Paper Section (`main.tex`) | Key Definitions & Theorems |
| --- | --- | --- |
| `Defs.lean` | §2 (`main.tex:60-89`), §3.3 (`main.tex:129-133`) | `IsDirCycle`, `IsChordlessCycle`, `exists_chordlessCycle_subset`, `IsDFVS`, `dfvsNum`, `isDFVS_iff_hits_cycles`, `isDFVS_iff_hits_chordlessCycles`, `isMILPFeasible_iff_isDFVS`, `isMILPFeasible_iff_chordlessMILPFeasible`, `cutting_plane_optimal`, `cutting_plane_progress`, `MixedCoverProblem`, `MixedCoverProblem.coverNum_eq_fixInCover_add` |
| `GraphRules.lean` | §3.1 (`main.tex:93-109`) | SCC splitting (`dfvsNum_eq_sum_scc`), degree-0 removal (`dfvsNum_deleteVerts_of_inDeg_zero_or_outDeg_zero`), self-loops (`dfvsNum_of_selfLoop`), in-/out-degree `≤ 1` bypass (`dfvsNum_bypass_of_inDeg_le_one`, `dfvsNum_bypass_of_outDeg_le_one`), twins (`twins_mem_iff_of_minimal_dfvs`), vertex domination (`vertexDomination_dfvsNum_bypass`, `vertexDomination_literal_delete_counterexample`), pairwise exclusion (`pairwiseExclusion_dfvsNum`) |
| `MinimalCycleRules.lean` | §3.2 Rules 1–8 (`main.tex:111-125`) | `C₂` removal (`c2_rule_isDFVS_iff`), SCC chordless decomposition (`isChordlessCycle_iff_exists_scc`), simple cycle component (`simpleCycleComponent_dfvsNum`), chorded degree-`(1,1)` path (`chorded_path_dfvsNum`), unique in-/out-degree `≥ 2` (`unique_inDeg_ge_two_all_cycles_hit`, `unique_inDeg_ge_two_cycle_unique_of_last`, `unique_inDeg_ge_two_chordless_iff`, `unique_outDeg_ge_two_all_cycles_hit`), weak articulation point (`wap_isDFVS_iff`), edge cut-pair (`edge_cut_pair_isDFVS_iff`) |
| `CycleEnum.lean` | §3.2 Rule 9 & Appendix B Algorithm 1 (`main.tex:127, 177-241`) | `updateBlocks_restore`, `enumChordlessCycles`, `enumChordlessCycles_sound`, `enumChordlessCycles_complete`, `enumChordlessCycles_complete_rotated`, `enumChordlessCycles_nodup`, `enumChordlessCyclesBudgeted`, `enumChordlessCyclesBudgeted_spec`, `enumChordlessCycles_chorded_four_cycle_witness` |
| `CoverRules.lean` | §3.3 Rules 1–9 (`main.tex:129-144`) | `subsumption_bigSet_coverNum`, `subsumption_edge_coverNum`, `dropDegreeZeroFromBigSet_coverNum`, `bare_degree_one_coverNum`, `bare_degree_two_simplicial_coverNum`, `bare_degree_two_fold_coverNum`, `bare_simplicial_coverNum`, `mixed_domination_coverNum`, `funnel_reduction_coverNum`, `bare_unconfined_coverNum`, `bare_generalizedDesk_coverNum`, `mixedCoverProblem_funnel_nonvacuity_witness` |
| `GeneralizedDesk.lean` | Appendix C (`main.tex:243-264`) | `IsGeneralizedDesk`, `IsDesk.isGeneralizedDesk`, `generalizedDesk_normalize_cover`, `generalizedDesk_isAlternativeSets`, `alternativeSets_vertexCoverNum_eq`, `generalizedDesk_reduction`, `generalizedDesk_reduction_of_disjoint`, `generalizedDesk_literal_reduction_counterexample`, `generalizedDesk_bipartite_without_common_counterexample`, `generalizedDesk_strict_generalization_witness` |

## Formalization Notes

During formalization of `arXiv:2208.01119`, two statements in the source preprint required slight refinements to hold unconditionally, and three algorithmic/notational points were made explicit:

1. **Appendix C Proposition, second sentence (`main.tex:262-264`)**:
   - The first sentence of the proposition — that `{a, c}` and `{b, d}` form alternative sets in any generalized desk — holds as stated (even on arbitrary infinite simple graphs) and is proved in `Papers.arxiv_2208_01119.generalizedDesk_isAlternativeSets`.
   - The literal second sentence writes *"We can thus reduce the graph by removing `{a, b, c, d}`, adding edges between all `u ∈ N({a, c})` and `v ∈ N({a, c})`, and shifting the minimum vertex cover size by 2."* This involves two small discrepancies relative to standard Xiao–Nagamochi alternative-set reduction:
     1. The second set is printed as `N({a, c})` rather than `N({b, d})` (a typographical repetition), and external neighborhoods must exclude `{b, d}` and `{a, c}` respectively. Adding a clique on `N({a, c}) \ {b, d}` instead of a biclique between `N({a, c}) \ {b, d}` and `N({b, d}) \ {a, c}` does not preserve the cover-size shift by 2, even when external neighborhoods are disjoint; this is witnessed on an 8-vertex graph (`4 ≠ 3`) in `Papers.arxiv_2208_01119.generalizedDesk_literal_reduction_counterexample`.
     2. When `{a, c}` and `{b, d}` share common external neighbors `C = (N({a, c}) \ {b, d}) ∩ (N({b, d}) \ {a, c})`, every alternative-respecting cover must contain `C`, so `C` must also be removed and added to the cover, shifting `vertexCoverNum` by `2 + |C|` rather than `2`. Removing only `{a, b, c, d}` and adding edges between `N({a, c}) \ {b, d}` and `N({b, d}) \ {a, c}` without removing `C` fails on the 5-vertex wheel `W₄` (`3 ≠ 2`), witnessed in `Papers.arxiv_2208_01119.generalizedDesk_bipartite_without_common_counterexample`.
   - The sharp alternative-set reduction (`G.vertexCoverNum = (alternativeReducedGraph G {a, c} {b, d}).vertexCoverNum + 2 + |C|`) is proved in `Papers.arxiv_2208_01119.alternativeSets_vertexCoverNum_eq`, `Papers.arxiv_2208_01119.generalizedDesk_reduction`, and (in the disjoint-neighborhood special case with shift `2`) `Papers.arxiv_2208_01119.generalizedDesk_reduction_of_disjoint`, and lifted to mixed cover problems in `Papers.arxiv_2208_01119.bare_generalizedDesk_coverNum`.

2. **Section 3.1 Considered Rule 2 — Vertex Domination (`main.tex:106`)**:
   - The text states that if `u` and `v` satisfy the stated in-/out-neighborhood dominance condition, *"then `u` can be removed from the graph"*, justified by exchanging `u` for `v` in any DFVS.
   - Literally deleting `u` from `G` destroys cycles that pass through both `u` and `v`; on the directed 2-cycle `0 ↔ 1`, both `u = 0` and `v = 1` satisfy the condition (`N⁻(0) = {1} ⊆ {1} = {v}` and `N⁺(0) = {1} ⊆ {1}`), yet `dfvsNum G = 1 ≠ 0 = dfvsNum (deleteVerts G {0})`. This is proved in `Papers.arxiv_2208_01119.vertexDomination_literal_delete_counterexample`.
   - The sound reduction matching the author's exchange argument (when `u ≠ v` and `u` is loopless) is **bypassing** `u` (replacing `u` by arcs from `N⁻(u)` to `N⁺(u)`), which preserves `dfvsNum` exactly (`Papers.arxiv_2208_01119.vertexDomination_dfvsNum_bypass`).

3. **Additional formalization clarifications**:
   - **Section 3.2 Rule 5 (`main.tex:118`)**: When `v` is the unique vertex with in-degree `≥ 2`, every simple cycle visits `v` (`unique_inDeg_ge_two_all_cycles_hit`), and each in-neighbor `w` of `v` determines at most one simple cycle ending at `w` (`unique_inDeg_ge_two_cycle_unique_of_last`), bounding the number of simple cycles by `|V|`. Stopping the traversal as soon as it reaches an in-neighbor of `v` isolates precisely the *chordless* cycles (`unique_inDeg_ge_two_chordless_iff`), avoiding chorded extensions that continue past an in-neighbor of `v`.
   - **Section 3.3 Rule 7 (`main.tex:141`)**: The expression `N(v) \ N(u) ∪ {u}` is read with standard parenthesization `N(v) \ (N(u) ∪ {u})`, and common neighbors `K = N(u) ∩ N(v)` are explicitly fixed in the cover, giving the exact shift `1 + |K|` (`funnel_reduction_coverNum`).
   - **Appendix B Algorithm 1 (`main.tex:179-241`)**: Soundness and completeness assume a loopless digraph (ensured by Graph Rule 4, self-loop inclusion), and the early-close lookup `v = Path[1]` (`main.tex:202`) applies only on nonempty `Path` (guarded by `match path` in `cycleHelper` and `cycleHelperBudgeted`).
