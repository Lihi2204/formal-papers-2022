# Data Synchronization: A Complete Theoretical Solution for Filesystems (`arXiv:2210.04565v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Elod P. Csirmaz and Laszlo Csirmaz, *Data Synchronization: A Complete Theoretical Solution for Filesystems* (`arXiv:2210.04565v2`, `data-sync.tex`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

This document records statement discrepancies discovered during formalization of Elod P. Csirmaz and Laszlo Csirmaz, *Data Synchronization: A Complete Theoretical Solution for Filesystems* (`arXiv:2210.04565v2`, `data-sync.tex`).

### 1. General Isolation of Content Conflicts (Section 6.3, `subsec:sp`)

- **Source reference**: `data-sync.tex:1885-1894` (`arXiv:2210.04565v2`).
- **Source statement**: A conflict between `σ ∈ A` and `τ ∈ B` is called *structural* if the output types of `σ` and `τ` differ, and a *content conflict* otherwise (`σ.post.type = τ.post.type`). The text then asserts:
  > *"Fortunately, content conflicts are represented in the conflict graph as isolated edges. It means that all of these conflicts must (and can) be resolved independently of all the other conflicts."*
- **Note**: Under the literal definition `IsContentConflict ns σ τ ↔ InConflict ns σ τ ∧ σ.post.type = τ.post.type` (with all standing assumptions of Section 6: `IsCanonicalSet ns A`, `IsCanonicalSet ns B`, `Disjoint A B`, `Refluent ns A B`), a content conflict need not form an isolated edge in `conflictGraph ns A B`. Specifically, a command on an ancestor directory replacing that directory with a file can conflict simultaneously with multiple file-creation commands at distinct empty child nodes, producing commands with identical output type `.file` on both sides while giving the parent command vertex degree `≥ 2` in the conflict graph.
- **Formal counterexample**: `Papers.arxiv_2210_04565.not_contentConflict_isolated_edge` (in `Papers/arxiv-2210.04565/ConflictTheory.lean`, proved under standard Lean axioms; non-vacuity of the standing hypotheses verified by `Papers.arxiv_2210_04565.standing_hypotheses_inhabited`).
  - **Namespace**: `ceNs` on `Fin 3` with root `0` and children `1, 2` (`parent 1 = some 0`, `parent 2 = some 0`).
  - **Original filesystem**: `ceΦ` with `ceΦ(0) = .dir` and `ceΦ(1) = ceΦ(2) = .empty`.
  - **Disjoint refluent canonical sets**: `ceA = {⟨0, .dir, .file ()⟩}` and `ceB = {⟨1, .empty, .file ()⟩, ⟨2, .empty, .file ()⟩}`.
  - **Witness**: `(⟨0, .dir, .file ()⟩, ⟨1, .empty, .file ()⟩)` is a content conflict (`σ.post.type = .file = τ₁.post.type`), yet `⟨0, .dir, .file ()⟩` is also adjacent in `conflictGraph` to `⟨2, .empty, .file ()⟩`, so the edge is not isolated.
- **Formalization**:
  - `Papers.arxiv_2210_04565.sameNode_contentConflict_isolated_edge`: When two conflicting commands `σ ∈ A` and `τ ∈ B` from disjoint refluent canonical sets share both the same node and the same output type (`σ.node = τ.node` and `σ.post.type = τ.post.type`), they must both have output type `.file` and `(σ, τ)` forms an isolated edge in `conflictGraph ns A B`.
  - `Papers.arxiv_2210_04565.fileToFile_contentConflict_isolated_edge`: In particular, whenever `σ ∈ A` and `τ ∈ B` are conflicting file-to-file edits (`σ.pre.type = .file`, `τ.pre.type = .file`, `σ.post.type = τ.post.type`), they necessarily act on the same node and form an isolated edge in `conflictGraph ns A B`.
- **Impact**: Local to the prose remark in Section 6.3 (`data-sync.tex:1890-1891`). None of the numbered propositions, theorems, corollaries, or synchronization algorithms (`alg:1`, `alg:2`) depend on this assertion, and all numbered results in the paper are proved in full.

## Source & Attribution

- **Title**: *Data Synchronization: A Complete Theoretical Solution for Filesystems*
- **Author(s)**: Elod P. Csirmaz, Laszlo Csirmaz
- **Copyright**: `\copyrightyear{2022}` (Copyright © 2022 Elod P. Csirmaz, Laszlo Csirmaz)
- **Source**: https://arxiv.org/abs/2210.04565 (`arXiv:2210.04565v2`); arXiv cs.IT / math.IT (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers all definitions, propositions, theorems, corollaries, algorithms, and concrete 9-node examples across Sections 2–6 of `arXiv:2210.04565v2` (`data-sync.tex`) under standard Lean axioms, building on `PaperLib.Combinatorics.LabeledTree.RootedForest` (`SimpleGraph.IsRootedForest`) and `Mathlib` graphs, finite sets, and order extensions (`SimpleGraph`, `SimpleGraph.IsBipartiteWith`, `Mathlib.Order.Extension.Well`).

- **Section 2 (`sec:methods`)**: Formalized the declaration-based synchronization conditions `C0`–`C2` and their equivalence with `IsMerger` (`Papers.arxiv_2210_04565.isMerger_satisfies_C0_C1_C2`), along with non-vacuity (`not_isMerger_empty_of_nonempty`).
- **Section 3 (`sec:definitions`)**: Formalized rooted-forest namespaces (`Namespace`, bridged to `SimpleGraph.IsRootedForest` via `Namespace.isRootedForest`), filesystems (`Filesystem` with the tree property and finite visible support), internal commands (`Cmd`), sequential semantics (`applyCmd`, `applySeq`, `SemEquiv`, `SemLe`, `NonBreaking`), command inverses (`Cmd.inv`, `invSeq`, `applySeq_inv`), command type classification (`isNull_iff_semLe_nil`), and the execution order `≪` (`ExecOrder`, `ExecChain`).
- **Section 4 (`sec:canonical`)**: Formalized command-pair algebra (`prop1_same_node`, `comm_of_incomp`, `prop2`, `prop2_comp`), canonical sequences (`IsCanonicalSeq`, `prop3_exists_canonical`, `thm_canonical`), canonical sets and topological execution order (`IsCanonicalSet`, `prop_canonical_set`, `execSort`, `applySet`, `SubCanonical`, `prop5_subCanonical_iff`, `prop5_canonical_of_subCanonical`), `≪`-clusters (`clusterGraph`, `ClusterKind`, `IsClusterKind`, `cluster_classification`, `cluster_existsUnique_kind`, `cluster_subtree_topmost`, `cluster_subtree_connected`, `cluster_subtree_convex`, `distinct_clusters_incomp`, `cluster_constructor_execOrder_iff`, `cluster_destructor_execOrder_iff`, `subCanonical_of_cluster`), and both the state-based (`prop6_state_update_detector`) and command-based (`prop7_cmd_update_detector`) update detectors.
- **Section 5 (`sec:reconciler`)**: Formalized mergers (`IsMerger`, `exists_isMerger`), refluence (`Refluent`), downward-closure lemmas (`prop_meet`, `prop_toM`, `prop_thm_bc`), union under node-incomparability (`prop_indepAB`), and the Fundamental Synchronization Theorem (`thm_merge_a`, `thm_merge_b`, `thm_merge_c`).
- **Section 6 (`sec:conflict`)**: Formalized common-intersection reduction (`prop_intersectionM`, `disjoint_reduction_refluent`, `isMerger_sdiff_inter`, `isMerger_union_inter_of_sdiff`), the bipartite conflict graph (`InConflict`, `conflictGraph`, `conflictGraph_isBipartiteWith`), conflict propagation and termination (`prop_conflict_AB`, `prop_orel`, `conflictFree`, `conflictSet`, `prop_indep`, `corr_termination`), Algorithms 1 and 2 with Invariants 1–3, soundness, completeness, and termination (`Alg2Invariants`, `Alg2Step`, `alg2_soundness`, `alg2_completeness`, `alg2_exists_run`, `alg2_guided_exists_run`, `runAlg2Guided_eq`, `alg1_soundness`, `alg1_completeness`, `runAlg1_eq`), and the concrete 9-node model of Figures 3–5 (`figNs`, `figPhi`, `figPhi1`, `figPhi2`, `figA`, `figB`, `figM1`–`figM3`, `fig_alg2_trace`).
- **Section 6.3 statement discrepancy (`## Formalization Notes`)**: Section 6.3 (`data-sync.tex:1885-1894`) defines content conflicts as conflicts with equal output types and asserts in prose that all content conflicts form isolated edges in the conflict graph. Theorem `Papers.arxiv_2210_04565.not_contentConflict_isolated_edge` provides a three-node counterexample (with standing-hypothesis witness `standing_hypotheses_inhabited`), while `sameNode_contentConflict_isolated_edge` and `fileToFile_contentConflict_isolated_edge` prove the sharp repaired isolation statements. All numbered definitions, propositions, theorems, corollaries, and algorithms of the paper hold as stated and are proved in full.
- **Section 7 (`sec:conclusion`)**: Concluding summary prose and informal future-work questions (3-way synchronization, sub-quadratic runtime conjecture, directory attributes, and link manipulation); no formal theorems appear in this section.

## Module Map

| Module | Source Coverage | Key Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv-2210.04565.lean` | Umbrella | Re-exports all 8 formalization modules |
| `Papers/arxiv-2210.04565/Defs.lean` | §3 (`subsec:filesystem`, `subsec:commands`, `def:ex-order`) | `Namespace`, `Namespace.isRootedForest`, `Filesystem`, `Cmd`, `applySeq`, `SemEquiv`, `SemLe`, `NonBreaking`, `invSeq`, `isNull_iff_semLe_nil`, `ExecOrder` |
| `Papers/arxiv-2210.04565/SeqPairs.lean` | §4 (`prop:1`, `prop:2`) | `BreaksAll`, `prop1_same_node`, `comm_of_incomp`, `prop2`, `prop2_comp`, `exists_filesystem_at_node` |
| `Papers/arxiv-2210.04565/CanonicalSeq.lean` | §4.1 (`def:canonical`, `prop:3`, `thm:canonical`) | `IsCanonicalSeq`, `prop3_exists_canonical`, `HonorsExecOrder`, `ChainConnected`, `ExecConnected`, `thm_canonical` |
| `Papers/arxiv-2210.04565/CanonicalSet.lean` | §4.2 (`prop:canonical-set`, `def:canonical-set`, `def:subc`, `prop:5`, clusters) | `prop_canonical_set`, `IsCanonicalSet`, `execSort`, `applySet`, `SubCanonical`, `prop5_subCanonical_iff`, `prop5_canonical_of_subCanonical`, `clusterGraph`, `ClusterKind`, `cluster_existsUnique_kind`, `cluster_subtree_topmost`, `distinct_clusters_incomp`, `subCanonical_of_cluster` |
| `Papers/arxiv-2210.04565/UpdateDetector.lean` | §4.3 (`prop:6`, `prop:7`) | `stateDiffCmds`, `prop6_state_update_detector`, `cmdUpdateSet`, `cmdUpdateSet_eq_stateDiffCmds`, `prop7_cmd_update_detector` |
| `Papers/arxiv-2210.04565/Reconciler.lean` | §5 (`def:merger`, `prop:meet`, `prop:toM`, `prop:thm-bc`, `prop:indepAB`, `thm:merge`) | `IsMerger`, `exists_isMerger`, `Refluent`, `SetIncomp`, `prop_meet`, `prop_toM`, `prop_thm_bc`, `prop_indepAB`, `thm_merge_a`, `thm_merge_b`, `thm_merge_c` |
| `Papers/arxiv-2210.04565/ConflictTheory.lean` | §6.1, §6.3 (`prop:intersectionM`, `def:conflict`, `prop:conflict-AB`, `prop:orel`, `prop:indep`, `corr:termination`, §6.3) | `prop_intersectionM`, `disjoint_reduction_refluent`, `InConflict`, `conflictGraph`, `conflictGraph_isBipartiteWith`, `prop_conflict_AB`, `prop_orel`, `conflictFree`, `conflictSet`, `prop_indep`, `corr_termination`, `constructor_cluster_inConflict_iff`, `not_contentConflict_isolated_edge`, `sameNode_contentConflict_isolated_edge`, `fileToFile_contentConflict_isolated_edge` |
| `Papers/arxiv-2210.04565/SyncAlgorithm.lean` | §2 (`C0`–`C2`), §6.2 (`alg:1`, `alg:2`), Figs. 3–5 | `Alg2Invariants`, `Alg2Step`, `conflictCount`, `alg2_soundness`, `alg2_completeness`, `alg2_exists_run`, `alg2_guided_exists_run`, `runAlg2Guided_eq`, `runAlg1`, `alg1_soundness`, `alg1_completeness`, `runAlg1_eq`, `isMerger_satisfies_C0_C1_C2`, `not_isMerger_empty_of_nonempty`, `figNs`, `figM1`–`figM3`, `fig_alg2_trace` |
