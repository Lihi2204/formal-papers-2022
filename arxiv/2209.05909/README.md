# TDB: Breaking All Hop-Constrained Cycles in Billion-Scale Directed Graphs

Lean 4 formalization of *TDB: Breaking All Hop-Constrained Cycles in Billion-Scale Directed Graphs*
by You Peng, Xuemin Lin, Michael Yu, Wenjie Zhang, and Lu Qin (`arXiv:2209.05909`).

## Source & Attribution

- **Title**: *TDB: Breaking All Hop-Constrained Cycles in Billion-Scale Directed Graphs*
- **Author(s)**: You Peng, Xuemin Lin, Michael Yu, Wenjie Zhang, Lu Qin
- **Copyright**: Copyright © 2022 You Peng, Xuemin Lin, Michael Yu, Wenjie Zhang, Lu Qin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2209.05909 (`arXiv:2209.05909`); arXiv:2209.05909
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

| Module | Contents |
| --- | --- |
| `Papers.arxiv_2209_05909.Defs` | Definitions 1–5, `lineDigraph` (`DARC-DV`), `sdAvoiding`, Theorem 1, Remark counterexample, SCC lemma |
| `Papers.arxiv_2209_05909.NPHardness` | Triangle-subdivision reduction from `VertexCover`, Theorem 2 (NP-hardness for all `k ≥ 3`), exact `ρ ↦ ρ` approximation reduction, PCP-based gap NP-hardness |
| `Papers.arxiv_2209_05909.Inapproximability` | 2-cycle matching decomposition, repaired Theorem 3 approximation-preserving (`k ≥ 4`) and gap promise reductions (`r > 2`), `|V₂₃| ≤ 2 · |Opt|` counterexample |
| `Papers.arxiv_2209_05909.BottomUp` | `AdjDigraph`, Algorithms 4–7 (`bottomUp`, `findCycle`, `findCoverNode`, `findMinimalCover`), `O(n^k)`/`O(n^{k+1})` bounds, Theorem 4 |
| `Papers.arxiv_2209_05909.Unblock` | Definitions 6–7 (`BlockCorrect`, `stackBudget`), Lemmas 1–2, `BlockInvariant`, Algorithm 10 (`unblock`), Edge-Lipschitz & potential amortization |
| `Papers.arxiv_2209_05909.BlockDFS` | Repaired Algorithm 9 (`nodeNecessary`), Theorems 5–6 (`BlockCorrect`, soundness, completeness, `≤ (3k+1)m`), literal Algorithm 9 counterexample |
| `Papers.arxiv_2209_05909.TopDown` | Algorithm 8 (`topDown`), Theorem 7 (`O(kmn)` minimal cover), unconstrained `k = |V|` corollary, Algorithm 11 (`bfsFilter`), Example 2 witness, `TDB++` |

## Source-to-Lean Correspondence

All declarations live in `namespace Papers.arxiv_2209_05909`.

| Paper Item (`main.tex`) | Lean Declaration |
| --- | --- |
| Definition 1 (Constrained Cycle, L405–407) | `IsConstrainedCycle` (`Defs.lean`) |
| Definition 2 (Hop-Constrained Cycle Cover, L409–410) | `IsHopConstrainedCycleCover` (`Defs.lean`) |
| Definition 3 (Optimal Cycle Cover, L419–422) | `IsOptimalCycleCover` (`Defs.lean`) |
| Definition 4 (Minimal Cycle Cover, L424–426) | `IsMinimalCycleCover` (`Defs.lean`) |
| Theorem 1 (`the:simpleCycle`, L431–438) | `cover_circuits_of_cover_simpleCycles` (`Defs.lean`) |
| Remark after Theorem 1 (L439) | `cover_le_k_circuits_of_cover_le_k_simpleCycles`, `cover_constrained_circuits_of_girth_ge_three`, `remark_simpleCycle_counterexample` (`Defs.lean`) |
| Definition 5 (`K`-Cycle Edge Cover, L479–481) | `IsKCycleEdgeCover` (`Defs.lean`) |
| `DARC-DV` Line Digraph (L608) | `lineDigraph`, `lineDigraph_cycle_of_isSimpleCycle` (`Defs.lean`) |
| Theorem 2 (`the:np_opt`, L785–796) | `hopConstrainedCycleCover_npHard`, `optCycleCoverSize_triangleSubdivide` (`NPHardness.lean`) |
| Theorem 3 (L825–887) | `approxPreservingReducible_vertexCover_hopConstrained`, `gapHopConstrainedCycleCover_npHard` (`NPHardness.lean`); `approxPreservingReducible_boundedCycleFVS_hopConstrained`, `approxPreservingReducible_allBoundedCycleFVS_hopConstrained`, `exists_boundedCycleFVS_approx_of_hopConstrained_approx`, `polyTimeReducible_gapBoundedCycleFVS_gapHopConstrained`, `theorem_inapprox_V23_counterexample` (`Inapproximability.lean`) |
| Algorithm 4 (`alg:adp`, L984–1031) | `bottomUp`, `bottomUp_isCover` (`BottomUp.lean`) |
| Algorithm 5 (`alg:findCycle`, L1055–1099) | `findCycle`, `findCycle_sound`, `findCycle_complete`, `findCycle_steps_le` (`BottomUp.lean`) |
| Algorithm 6 (`alg:findCoverNode`, L1115–1143) | `findCoverNode`, `findCoverNode_mem`, `findCoverNode_max` (`BottomUp.lean`) |
| Algorithm 7 (`alg:minimal`, L1174–1206) & Theorem 4 (`theorem:min`, L1213–1222) | `findMinimalCover`, `findMinimalCover_isMinimalCover`, `bottomUpMinimal_isMinimalCover` (`BottomUp.lean`) |
| Algorithm 8 (`alg:top_down`, L1272–1311) & Theorem 7 (L1634–1636) | `topDown`, `topDown_isMinimalCover`, `topDown_steps_le`, `topDown_steps_le_card`, `topDown_card_covers_all_ge_three_cycles` (`TopDown.lean`) |
| Example 2 (`exam:mBFS`, L1320–1325) & Algorithm 11 (`alg:bfs_filter`, L1659–1693) | `bfsReachable`, `bfsFilter`, `bfsFilter_sound`, `bfsFilter_incomplete_example`, `topDownPlusPlus`, `topDownPlusPlus_isMinimalCover`, `topDownPlusPlus_steps_le` (`TopDown.lean`) |
| Definition 6 (`def:cor_blocks`, L1356–1360) | `BlockCorrect` (`Unblock.lean`) |
| Algorithm 9 (`alg:node_blocks`, L1397–1463) | `nodeNecessary`, `literalNodeNecessary`, `literalNodeNecessary_counterexample` (`BlockDFS.lean`) |
| Algorithm 10 (`alg:unblock`, L1468–1489) | `unblockAux`, `unblock`, `unblockAux_lipschitz`, `unblockAux_inPot_le` (`Unblock.lean`) |
| Lemma 1 (`lemma:cor_blocks`, L1520–1523) | `blockCorrect_iff_le_sdAvoiding` (`Unblock.lean`) |
| Definition 7 (`def:budget`, L1532–1538) | `stackBudget` (`Unblock.lean`) |
| Lemma 2 (`lemm:c`, L1542–1551) | `block_guard_passes_along_path` (`Unblock.lean`) |
| Theorem 5 (`the:value`, L1556–1599) | `nodeNecessary_preserves_blockCorrect` (`BlockDFS.lean`) |
| Theorem 6 (L1611–1629) | `nodeNecessary_sound`, `nodeNecessary_complete`, `nodeNecessary_steps_le` (`BlockDFS.lean`) |
| Graph Reduction SCC Theorem (`lemma:pre`, `\reat`-elided L1725–1731) | `same_scc_of_isSimpleCycle` (`Defs.lean`) |

## Upstream Declarations Reused

- **Mathlib**: `Digraph`, `Cycle.Chain`, `List.IsChain`, `Finset.card`, `ENat` lattice operations.
- **CslibFrontier**:
  - `Relation.exists_nodup_of_cycle_chain` (`CslibFrontier.Foundations.Relation.Acyclic`)
  - `Cslib.Complexity.Graph`, `Graph.DirAdj`, `Graph.IsDirCycle`, `Graph.IsDirAcyclic`, `Graph.deleteVerts`
  - `Cslib.Complexity.VertexCover`, `VertexCover_npHard`, `Graph.vertexCoverNum`
  - `Cslib.Complexity.VertexCover.approxCover`, `computableInPolyTime_approxCover`, `Cslib.Algorithms.Lean.VertexCover.greedyMatching`
  - `Cslib.Complexity.FeedbackVertexSetInstance`, `encFeedbackVertexSet`
  - `Cslib.Complexity.MinOptProblem`, `ApproxPreservingReducible`, `IsApprox`
  - `Cslib.Complexity.GapVertexCover`, `GapVertexCover_npHard`, `PromiseProblem.PolyTimeReducible`, `PromiseProblem.gapMin`

## Formalization Notes

1. **Algorithm 9 (`alg:node_blocks`, `main.tex:1397-1463`, `arXiv:2209.05909`) — Immediate vs. Deferred `Unblock` on 2-Cycles**:
   In Algorithm 9 (`main.tex:1431`), `Unblock(S.top(), S, 1)` is called immediately when DFS traverses a 2-cycle return arc `(a, s)`, before exploring the remaining out-neighbors of `a`. Even after resolving minor pseudocode indexing and pop-order slips (`u.block` assignment before `S.push(u)` at Line 1424, root `s.block`, and double-unstacking on 2-cycles at Lines 1430/1457), executing `Unblock` immediately at Line 1431 does not maintain `BlockCorrect`: as verified in `Papers.arxiv_2209_05909.literalNodeNecessary_counterexample` on a 4-vertex digraph (`Fin 4`, `k = 4`, arcs `0 ↔ 1`, `1 ↔ 2`, `0 → 3`, `3 → 2`), immediate unblocking lowers `1.block` to `1`, then explores `1 → 2` setting `2.block = 3`, and upon popping `1` leaves `2.block = 3 > 2 = sd(2, 0 | [0])` (violating Theorem 5, `main.tex:1556-1599`); the subsequent branch `0 → 3` then prunes `2` and returns `none`, missing the constrained 4-cycle `[0, 3, 2, 1]` (violating Theorem 6, `main.tex:1611-1629`).
   **Repair**: Deferring `Unblock(a, [s], 1)` until the depth-1 vertex `a` is popped without finding a constrained cycle (and initializing `block v = 1` for `v ≠ s`) preserves the Edge-Lipschitz + Return-Base invariant (`BlockInvariant`), yielding unconditional proofs of Theorem 5 (`nodeNecessary_preserves_blockCorrect`), Theorem 6 soundness and completeness (`nodeNecessary_sound`, `nodeNecessary_complete`), and the exact `(3 * k + 1) * m` edge-inspection bound (`nodeNecessary_steps_le`), as well as Theorem 7 (`topDown_isMinimalCover`, `topDown_steps_le`).

2. **Theorem 3 (`main.tex:825-887`, `arXiv:2209.05909`) — Intermediate Bound `|V₂₃| ≤ 2 · |Opt|` and Inapproximability Scope**:
   In the proof of Theorem 3 (`main.tex:872`), the set `V₂₃` of vertices participating in both 2-cycles and longer constrained cycles is asserted to satisfy `|V₂₃| ≤ 2 · |Opt|`. As verified by `Papers.arxiv_2209_05909.theorem_inapprox_V23_counterexample`, on a 5-vertex digraph with center `0`, bidirectional leaves `1, 2, 3` (`0 ↔ i`), and a collector `4` (`i → 4 → 0`), all four vertices `{0, 1, 2, 3}` lie on both a 2-cycle and a 3-cycle (`|V₂₃| = 4`), whereas `{0}` covers every cycle of length `2` or `3` (`opt = 1`), giving `|V₂₃| = 4 > 2 · 1`. In addition, for `k = 3`, a 2-approximation for 2-cycles alone cannot yield a `(2 - ε)`-approximation.
   **Repair and scope**: For every `k ≥ 4`, replacing `V₂₃` with the endpoints `S₂` of a polynomial-time greedy maximal matching of bidirectional 2-cycles (`Cslib.Complexity.VertexCover.approxCover (twoCycleGraph G)`) gives `|S₂| ≤ 2 · |O ∩ S₂|` with `O \ S₂` covering all `(3, k)`-cycles in `G - S₂` (`twoCycleMatchingCover_partition_bounds`). This yields an unconditional polynomial-time approximation-preserving reduction from bounded-cycle FVS (`2 ≤ |c| ≤ k` and `1 ≤ |c| ≤ k`) to hop-constrained cycle cover with factor `ρ ↦ max 2 ρ` (`approxPreservingReducible_boundedCycleFVS_hopConstrained`, `approxPreservingReducible_allBoundedCycleFVS_hopConstrained`, preserving `k - 1 - ε` whenever `ε ≤ k - 3`), as well as an exact polynomial-time gap promise reduction `GapBoundedCycleFVS k r ≤_p GapHopConstrainedCycleCover k r` for every `r > 2` (`polyTimeReducible_gapBoundedCycleFVS_gapHopConstrained`). For `k = 3` (and all `k ≥ 3`), the triangle-subdivision reduction from `VertexCover` yields an exact `ρ ↦ ρ` approximation-preserving reduction (`approxPreservingReducible_vertexCover_hopConstrained`) and unconditional PCP-based gap NP-hardness (`gapHopConstrainedCycleCover_npHard` from `GapVertexCover_npHard`). The external UGC-hardness results of Guruswami–Lee (2014) and Khot–Regev (2008) cited by the paper are not presently in `CslibFrontier` and are not axiomatized here, so our Theorem 3 formalization establishes the relative approximation-preserving and gap reductions unconditionally under standard Lean axioms.

3. **Remark after Theorem 1 (`main.tex:439`, `arXiv:2209.05909`)**:
   The Remark states that Theorem 1 extends to hop-constrained cycles. This holds unconditionally for cycles of length `1 ≤ |c| ≤ k` (`cover_le_k_circuits_of_cover_le_k_simpleCycles`) and for constrained cycles (`3 ≤ |c| ≤ k`) in digraphs without self-loops or 2-cycles (`cover_constrained_circuits_of_girth_ge_three`). When bidirectional 2-cycles are allowed, a circuit of length `3 ≤ |w| ≤ k` need not contain any simple cycle of length `≥ 3`, as verified in `Papers.arxiv_2209_05909.remark_simpleCycle_counterexample` (the 2-cycle `0 ↔ 1` admits the 4-circuit `[0, 1, 0, 1]` while `∅` covers all constrained cycles).

4. **Algorithm 5 (`alg:findCycle`, `main.tex:1055-1099`, `arXiv:2209.05909`)**:
   The pseudocode omits explicit checks `u ∉ CP`, `CD ≥ 3` (Line 1072 writes `CD > 0`), and `CD < k` before recursion (Line 1084 writes `CD ≤ k`). Following the prose specification (`main.tex:1033, 1040`), `findCycle` enforces simple-path visitation and cycle length `3 ≤ |c| ≤ k`.

5. **Lemma 2 (`lemm:c`, `main.tex:1542-1551`, `arXiv:2209.05909`)**:
   The statement at `main.tex:1544` writes "only if", while the proof (`main.tex:1546-1551`) proves sufficiency ("if": sufficient remaining budget and avoiding `S` imply every block guard along the path holds). We formalize the proved sufficiency direction in `block_guard_passes_along_path`.

6. **Elided Graph Reduction Subsection (`\reat`, `main.tex:1719-1752`, `arXiv:2209.05909`)**:
   The Graph Reduction subsection (Theorem 8, `lemma:pre` in `main.tex`) is wrapped in `\reat{...}` (expanding to empty) and thus does not appear in the compiled paper; we nevertheless formalize it as `same_scc_of_isSimpleCycle` in `Defs.lean`.
