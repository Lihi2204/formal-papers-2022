# A Strengthened Branch and Bound Algorithm for the Maximum Common (Connected) Subgraph Problem

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *A Strengthened Branch and Bound Algorithm for the Maximum Common (Connected) Subgraph Problem*
- **Author(s)**: Jianrong Zhou, Kun He, Jiongzhi Zheng, Chu-Min Li, Yanli Liu
- **Copyright**: Copyright © 2022 Jianrong Zhou, Kun He, Jiongzhi Zheng, Chu-Min Li, Yanli Liu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2201.06252v1 (`arXiv:2201.06252v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory contains a Lean 4 formalization of the mathematical definitions, branch-and-bound
invariants, branching heuristics, and Leaf Vertex Union Match (LUM) optimality theory from
`arXiv:2201.06252v1`, proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

- **Section 2 (Problem Definitions)**: Common induced subgraphs (`CommonSubgraph`), induced graph
  isomorphism equivalence with Mathlib's `SimpleGraph.induce` and `SimpleGraph.Iso` (`≃g`),
  connectivity via `SimpleGraph.Connected`, and the Maximum Common induced Subgraph (MCS) and
  Maximum Common Connected induced Subgraph (MCCS) optimization objectives.
- **Section 3 (Branch-and-Bound Framework & Heuristics)**: Bidomains, `"01"`-string label classes
  (Figure 1), soundness of the McSplit upper bound (Equation 1), the bound-reduction reward
  (Equation 2), exactness of Algorithm 1 (`MCS_BnB`) under arbitrary stateful branching heuristics,
  and instantiations for `McSplit` and `McSplit+RL` (Equation 3).
- **Section 4.2 (Long-Short Memory Branching Heuristic)**: The LSM short-term (`S₀`) and
  independent row-wise long-term (`S_t`) score updates (Equation 4), threshold halving decay
  (`T_s = 10^5`, `T_l = 10^9`), strict order-preservation properties, and exactness of `McSplit+LSM`.
- **Section 4.3 (Leaf Vertex Union Match — Theorem 1 & Directed Extension)**: Exact proof of
  **Theorem 1** showing that whenever a pair `⟨p, q⟩` is matched, matching any collection of leaf
  vertices of `p` in `G₀` and `q` in `G₁` preserves global MCS and MCCS optimality without
  splitting any bidomain; exactness of the full **`McSplit+LL`** algorithm combining LSM and LUM;
  and the extension of Theorem 1 to directed vertex- and arc-labelled graphs (Figure 2), built on
  Mathlib's `Digraph` and `TauCeti.Combinatorics.Digraph.Basic`'s `Digraph.induce`.
- **Section 5 (Experimental Evaluation)**: Section 5 reports empirical runtime and cactus-plot
  benchmarks across 25,552 instances and contains no mathematical theorems to formalize.

## Module Structure

- [`Papers/arxiv_2201_06252.lean`](Papers/arxiv_2201_06252/): Top-level re-export umbrella.
- [`Papers/arxiv_2201_06252/Defs.lean`](Papers/arxiv_2201_06252/Defs.lean): Common induced subgraphs, MCS/MCCS, bidomains,
  label classes, `overEstimate`, and bidomain division/removal operations.
- [`Papers/arxiv_2201_06252/BnB.lean`](Papers/arxiv_2201_06252/BnB.lean): Bidomain invariants, Equation (1) soundness,
  Equation (2) reward, Algorithm 1 exactness, McSplit, McSplit+RL, and Long-Short Memory (LSM).
- [`Papers/arxiv_2201_06252/LeafUnionMatch.lean`](Papers/arxiv_2201_06252/LeafUnionMatch.lean): Leaf vertices, Theorem 1
  for MCS and MCCS, bidomain non-splitting, maximal leaf pairings, and `McSplit+LL` exactness.
- [`Papers/arxiv_2201_06252/DirectedLUM.lean`](Papers/arxiv_2201_06252/DirectedLUM.lean): Directed vertex- and
  arc-labelled graphs, attributed leaf union matching, and Figure 2's attributed-group optimality.
- [`Papers/arxiv_2201_06252/Witnesses.lean`](Papers/arxiv_2201_06252/Witnesses.lean): Concrete non-degenerate witnesses for
  Figure 1, Theorem 1 and `McSplit+LL`, LSM threshold decay, and Figure 2.

## Main Results & Source Mapping

All declarations live in `namespace Papers.arxiv_2201_06252`.

| Source reference (`main.tex`) | Lean declaration(s) | Module |
| :--- | :--- | :--- |
| Section 2 (`L200–217`): Common induced subgraph, MCS, MCCS | `CommonSubgraph`, `CommonSubgraph.toIso`, `CommonSubgraph.exists_commonSubgraph_of_size_iff_exists_iso_induce`, `CommonSubgraph.IsConnected`, `CommonSubgraph.IsMCS`, `CommonSubgraph.IsMCCS`, `CommonSubgraph.mcsSize`, `CommonSubgraph.mccsSize` | `Defs.lean` |
| Section 3.1 (`L279–309`, Fig. 1): Bidomains, `"01"`-string label classes, `divideBidomains` | `Bidomain`, `Bidomain.IsValid`, `leftLabel`, `rightLabel`, `initBidomains`, `divideBidomain`, `divideBidomains`, `removeLeftVertex`, `IsBidomainPartition`, `IsCandidateExtension` | `Defs.lean`, `BnB.lean` |
| Equation (1) (`L302–305`): Upper bound `overEstimate(D)` | `overEstimate`, `size_le_add_overEstimate` | `Defs.lean`, `BnB.lean` |
| Algorithm 1 (`L233–261`, `L307`): `MCS_BnB` exactness | `StatefulHeuristics`, `mcsBnB`, `mcsSolve`, `mcsBnB_mono`, `mcsBnB_spec`, `mcsSolve_isMCS` | `BnB.lean` |
| Section 3.2 (`L319–341`, Eq. 2–3): McSplit & McSplit+RL | `mcSplitSelectBidomain`, `mcSplitHeuristics`, `mcSplitSolve_isMCS`, `boundReward`, `one_le_boundReward`, `RLState`, `rlUpdate`, `mcSplitRLHeuristics`, `mcSplitRLSolve_isMCS` | `BnB.lean` |
| Section 4.2 (`L418–429`, Eq. 4): Long-Short Memory (LSM) | `LSMParams`, `LSMParams.default`, `LSMState`, `lsmUpdate`, `lsmUpdate_nonneg`, `lsmUpdate_st_of_ne`, `lsmUpdate_s0_le_iff_of_ne`, `lsmUpdate_st_le_iff_of_ne`, `lsmHeuristics`, `mcSplitLSMSolve`, `mcSplitLSMSolve_isMCS` | `BnB.lean` |
| Section 4.3 (`L431–443`), **Theorem 1** (LUM for MCS & MCCS) | `IsLeaf`, `isLeaf_iff_degree_eq_one`, `IsLeafOf`, `leaves_same_bidomain`, `divideBidomains_leaf_eq_erasePair`, `lum_single_step_exchange`, `IsValidLeafPairing`, `insertLeafPairs`, `theorem1_lum_optimality`, `theorem1_lum_bnb_optimality`, `exists_maximal_leaf_pairing` | `LeafUnionMatch.lean` |
| Section 4 (`L137`, `L384`, `L588`): `McSplit+LL` (LSM + LUM) | `lumMatchLeaves`, `applyLUM`, `mcsBnBLUM`, `mcsSolveLUM`, `mcsBnBLUM_spec`, `mcsSolveLUM_isMCS`, `mcSplitLLSolve`, `mcSplitLLSolve_isMCS` | `LeafUnionMatch.lean` |
| Section 4.3 (`L445–458`, Fig. 2): Directed vertex/arc-labelled LUM | `LabelledDigraph`, `CommonLabelledDigraph`, `CommonLabelledDigraph.toInducedEquiv`, `ArcDir`, `LeafAttr`, `IsDirectedLeafOf`, `directed_lum_single_step_exchange`, `IsValidDirectedLeafPairing`, `directed_lum_optimality`, `exists_maximal_attributed_leaf_pairing` | `DirectedLUM.lean` |
| Concrete non-degenerate witnesses (Figs. 1–2, Thm. 1, LSM) | `fig1_bidomain_partition_witness`, `lum_undirected_nonvacuity_witness`, `lsm_decay_witness`, `fig2_directed_lum_nonvacuity_witness` | `Witnesses.lean` |

## Upstream Carriers Reused

- **Mathlib**: `SimpleGraph`, `SimpleGraph.induce`, `SimpleGraph.Iso` (`≃g`), `SimpleGraph.Connected`, `SimpleGraph.degree`, `Digraph`, `Finset`, `ℚ`.
- **TauCeti**: `Digraph.induce` (`TauCeti.Combinatorics.Digraph.Basic`).

## Scope & Modeling Conventions

- **MCCS connectivity**: `CommonSubgraph.IsConnected` is defined directly via Mathlib's
  `SimpleGraph.Connected` on the induced subgraph `G₀.induce S.dom` (proved equivalent to
  connectivity of `G₁.induce S.ran` in `CommonSubgraph.isConnected_iff_ran`), which carries the
  standard graph-theoretic convention that connected graphs are nonempty.
- **LSM arithmetic**: Short-term and long-term branching scores (`S₀` and `S_t`) are modeled over
  exact rational numbers `ℚ` so that threshold halving (`÷ 2`) is exact and strictly order-preserving
  without floating-point rounding artifacts.
- **Algorithm 1 heuristics**: Algorithm 1 (`mcsBnB`) and `McSplit+LL` (`mcsBnBLUM`) are parameterized
  over an arbitrary `StatefulHeuristics` record selecting a bidomain (`α`), a left vertex (`β`), and
  a right-vertex ordering (`γ`, matching Algorithm 1 lines 5–8 and Section 3.2; note that one prose
  sentence in `main.tex:309` writes `γ` where Algorithm 1 line 6 and Section 3.2 use `β`).
- **Directed graphs**: Following Section 4.3 (`main.tex:445–458`) and Figure 2, directed leaves are
  vertices of total in-degree plus out-degree equal to `1`, grouped by the tuple
  `(vertex label, arc direction ±, arc label)`.
