# An Improved Algorithm for Finding the Shortest Synchronizing Words (`arXiv:2207.05495`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Marek Szykuła and Adam Zyzik, *An Improved Algorithm for Finding the Shortest Synchronizing Words* (`arXiv:2207.05495`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *An Improved Algorithm for Finding the Shortest Synchronizing Words*
- **Author(s)**: Marek Szykuła, Adam Zyzik
- **Copyright**: Copyright © 2022 Marek Szykuła and Adam Zyzik (`\Copyright{Marek Szyku{\l}a and Adam Zyzik}`, `main.tex:74`)
- **Source**: https://arxiv.org/abs/2207.05495 (`arXiv:2207.05495v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all mathematical definitions, algorithmic procedures, data structures, complexity bounds, and structural remarks in `main.tex` under standard Lean axioms:

- **Synchronizing automata foundations** (`Defs.lean`, `main.tex:125-137, 249-267, 679-680`): built directly on `Cslib.FLTS` and `Cslib.FLTS.SyncTrace`, proving the image/preimage Galois adjunction, equivalence of `|δ(Q, w)| = 1` with `Cslib.FLTS.IsSyncTrace`, reset threshold characterization, the bidirectional meet theorem, BFS/IBFS level cardinality bounds (`k^b`, `n · k^i`), the Orthogonal Vectors reduction of subset checking, sink-state uniqueness and synchronization target, and state/alphabet reindexing.
- **Algorithm 2 — `MarkSupersets` and variants** (`MarkSupersets.lean`, `main.tex:355-393`): lexicographic characteristic-vector ordering, prefix-splitting via contiguous segments (`span_bit_spec`), recursive `MarkSupersets` and `MarkProperSupersets` with exact permutation and membership specifications, complementation-based `MarkSubsets` and `MarkProperSubsets`, and minimal/maximal extremal-set self-reductions.
- **Static Radix Trie** (`StaticRadixTrie.lean`, `main.tex:536-568`): variable state ordering maximizing splitting frequency while excluding universal states (path compression), leaf threshold `MIN`, subtree minimum-cardinality size elimination, single-set (`containsSubset`) and cardinality-grouped joint queries (`jointContainsSubset`), the `< n` height bound for duplicate-free lists with `MIN ≥ 2`, and the `O(|L_BFS| · n²)` construction work bound.
- **Algorithm 3 — Recursive `DFS`** (`DFS.lean`, `main.tex:569-613`): preimage computation, decreasing-cardinality sorting, optional deduplication, top-`C` subset reduction via `MarkSubsets`, cardinality-grouped joint trie queries, memory-bounded chunked splitting, and exact reset-threshold proofs for both the literal cardinality range `c ∈ {2, ..., n - 1}` (`dfsLiteral`, for `b ≥ 1`) and the extended range `c ∈ {2, ..., n}` (`dfs`, for all `b ≥ 0`).
- **Section 2.1.2 Decision Cost Model** (`DecisionCost.lean`, `main.tex:395-517`): list density (including the complement identity `density(Lᶜ) = 1 - density(L)`), `ExpMark` well-definedness and positivity, single-step and predicted full costs for all five step choices (`BFS`, `BFS^NH`, `IBFS`, `IBFS^NH`, `DFS`), `⊤` (`∞`) feasibility masking, and `CalculateBestStep`.
- **Algorithm 1 — Bidirectional BFS & End-to-End Correctness** (`BiBFS.lean`, `main.tex:286-352`): full state transitions for all five step types, history pruning and three-stage reduction, meet checking via `MarkSupersets`, Phase 2 trie construction and DFS handoff, exact reset-threshold theorems (`biBFSLiteral_eq_resetThreshold`, `biBFS_eq_resetThreshold`, and arbitrary-`Fintype` lift `biBFS_general_eq_resetThreshold`), and non-degenerate witnesses on the 3-state Černý automaton `C₃` (reset threshold `4`) and a 3-state synchronizing sink automaton.

Section 3 (`main.tex:616-713`) consists of empirical CPU/GPU running-time benchmarks and statistical curve fits for random binary automata; those empirical measurements are outside formal proof scope, while the mathematical remark on sink states (`main.tex:679-680`) is formalized in full.

## Main Formalized Results

| Source item (`main.tex`) | Lean declaration (`Papers.arxiv_2207_05495.*`) |
| :--- | :--- |
| Automaton & reset word (`127-136`) | `Cslib.FLTS`, `isSyncTrace_iff_card_image_eq_one`, `resetThreshold`, `resetThreshold_eq_iff` |
| Pairwise criterion (`251`) | `isSynchronizing_iff_pairwise` (recalling `Cslib.FLTS.hasSyncTrace_iff_pairwiseHasSyncTrace`) |
| Bidirectional meet & size bounds (`256-263`) | `image_subset_iff_subset_preimage`, `exists_syncTrace_length_add_iff_meet`, `card_reachableImages_le`, `card_reachablePreimages_le`, `card_bidirectional_half_le` |
| OV reduction of subset checking (`264` fn.) | `subset_iff_vecDot_compl_eq_zero`, `exists_subset_iff_orthogonalVectors` |
| Algorithm 1 (`alg:bibfs`, `309-352`) | `biBFSLiteral`, `biBFS`, `biBFSLiteral_eq_resetThreshold`, `biBFS_eq_resetThreshold`, `biBFS_general_eq_resetThreshold` |
| Algorithm 2 (`alg:marksuper`, `370-391`) | `span_bit_spec`, `markSupersets`, `markSupersets_perm`, `mem_markSupersets_kept_iff`, `markSupersets_hasMarked_iff`, `markProperSupersets`, `markSubsets`, `mem_markSubsets_kept_iff`, `selfReduceMinimal`, `selfReduceMaximal` |
| Decision procedure cost model (`395-517`) | `listDensity`, `listDensity_compl`, `expMark`, `one_lt_expMarkBase`, `expMark_pos`, `CostStats.bfsCost`, `CostStats.ibfsCost`, `CostStats.dfsPred`, `CostStats.calculateBestStep` |
| Static radix trie (`536-568`) | `StaticRadixTrie`, `buildStaticTrie`, `buildStaticTrie_wf`, `containsSubset_eq_true_iff`, `jointContainsSubset_eq_true_iff`, `buildStaticTrie_height_lt`, `buildStaticTrie_internalWork_le`, `buildStaticTrie_buildWork_le` |
| Algorithm 3 (`alg:dfs`, `580-613`) | `dfsLiteral`, `dfs`, `dfsCore_sound`, `dfsCore_complete`, `dfsLiteral_eq_resetThreshold`, `dfs_eq_resetThreshold`, `dfsLiteral_fails_when_zero_bfs_steps` |
| Sink state uniqueness (`679-680`) | `IsSinkState`, `sinkState_unique_of_hasSyncTrace`, `mtr_eq_sinkState_of_isSyncTrace` |
| Intended-domain witnesses (`143, 677-680`) | `cernyAutomaton`, `cerny3_resetThreshold`, `nonvacuity_biBFS_cerny3`, `nonvacuity_sinkAutomaton3` |

## Upstream Library Reuse

- `Cslib.Foundations.Semantics.FLTS.Basic` (`Cslib.FLTS`, `Cslib.FLTS.mtr`, `Cslib.FLTS.mtr_concat_eq`, `Cslib.FLTS.mtr_append_eq`)
- `Cslib.Foundations.Semantics.FLTS.SyncTrace` (`Cslib.FLTS.IsSyncTrace`, `Cslib.FLTS.HasSyncTrace`, `Cslib.FLTS.PairwiseHasSyncTrace`, `Cslib.FLTS.hasSyncTrace_iff_pairwiseHasSyncTrace`)
- Standard `Mathlib` finite sets, permutations, `Fintype`, `WithTop`, and real logarithm/power APIs.

## Formalization Notes

1. **Cardinality loop upper bound in Algorithm 3 (`alg:dfs`, `main.tex:596`, `arXiv:2207.05495`)**:
   Line 596 of Algorithm 3 iterates over cardinalities `c ∈ {2, ..., N - 1}` when querying the static radix trie `T` built over `L_BFS`. When Phase 2 DFS is entered after at least one forward BFS step (`1 ≤ bfsSteps`), every subset in `L_BFS` has cardinality at least `2` (before a reset word is found) and every preimage generated at length at most the reset threshold has cardinality strictly below `N`, so the literal loop `{2, ..., N - 1}` is exact (`Papers.arxiv_2207_05495.dfsLiteral_eq_resetThreshold` and `Papers.arxiv_2207_05495.biBFSLiteral_eq_resetThreshold`). However, if `DFS` is called with `bfsSteps = 0` (`L_BFS = {Q}`), any matching preimage `Y ⊇ Q` has cardinality `N` and is missed by `{2, ..., N - 1}`, as verified on a concrete 3-state synchronizing automaton in `Papers.arxiv_2207_05495.dfsLiteral_fails_when_zero_bfs_steps`. Extending the loop to `c ∈ {2, ..., N}` (`Papers.arxiv_2207_05495.dfs` and `Papers.arxiv_2207_05495.biBFS`) yields exactness for all step-selection policies including `bfsSteps = 0` (`Papers.arxiv_2207_05495.biBFS_eq_resetThreshold`).
2. **Clarified pseudocode conventions**:
   - Algorithm 1 (`main.tex:316`) iterates `r` from `1` to `R - 1`, which implicitly assumes `|Q| ≥ 2` (for 1-state automata the reset threshold is `0`, proved separately in `Papers.arxiv_2207_05495.resetThreshold_eq_zero_of_subsingleton`).
   - In Algorithm 3 line 594 (`main.tex:594`), deleting subsets of the `C` largest sets in `L_next` via `MarkSubsets` is formalized as retaining the `C` leading (largest) sets and filtering the remaining tail `L_next.drop C` against `L_next.take C` (`Papers.arxiv_2207_05495.reduceByTopC`), preserving dominance without deleting the `C` largest sets themselves.
