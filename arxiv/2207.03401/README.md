# Minimum $2$-Edge Strongly Biconnected Spanning Directed Subgraph Problem (`arXiv:2207.03401`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free Lean 4 (`v4.36.0`) formalization of Raed Jaberi, *Minimum $2$-edge strongly biconnected spanning directed subgraph problem* (`arXiv:2207.03401`), verified unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero external axioms or megatheorems.

## Source & Attribution

- **Title**: *Minimum $2$-edge strongly biconnected spanning directed subgraph problem*
- **Author(s)**: Raed Jaberi
- **Copyright**: Copyright © 2022 Raed Jaberi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2207.03401 (`arXiv:2207.03401v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Main Results

Every compiled definition, figure example, lemma, algorithm, and theorem in `main.tex` (as well as every cited external theorem used in the proofs, including Wu–Grumbach's SBC–block correspondence, Edmonds' disjoint branchings theorem, Lovász's peeling lemma, the Edmonds–Mader $2kn$ bound for minimal $k$-edge-connected digraphs, and Tarjan's linear-time lowlink biconnectivity algorithm) is proved unconditionally in `namespace Papers.arxiv_2207_03401` on canonical `Mathlib`, `TauCeti`, and `Cslib` carriers (`TauCeti.Digraph`, `TauCeti.IsArcStrong`, `SimpleGraph.IsBlock`, `SimpleGraph.IsCutVertex`, and `Cslib.Algorithms.Lean.TimeM`).

| Source Item (`main.tex`) | Lean Declaration(s) (`Papers.arxiv_2207_03401.*`) |
| :--- | :--- |
| Abstract & §1: Strongly biconnected digraph, b-bridge, $k$- and $2$-edge-strongly biconnected digraph, M2ESBSS / M2ECSS (`main.tex:61, 68–70`) | `IsStronglyBiconnected`, `IsBBridge`, `IsKEdgeStronglyBiconnected`, `IsTwoEdgeStronglyBiconnected`, `isTwoEdgeStronglyBiconnected_iff_isKEdgeStronglyBiconnected_two`, `isTwoEdgeStronglyBiconnected_iff_no_bBridges`, `IsStronglyBiconnectedComponent`, `IsTwoEdgeConnected`, `IsMinimalTwoEdgeConnectedSubgraph`, `IsOptimalM2ESBSS`, `IsOptimalM2ECSS` |
| §1 & Figure 1 (, `main.tex:71–247`): Optimal M2ECSS need not be a feasible M2ESBSS solution | `fig1Graph` (29 arcs), `fig1M2ECSS` (26 arcs), `fig1M2ESBSS` (28 arcs), `fig1Graph_isTwoEdgeStronglyBiconnected`, `fig1M2ECSS_isOptimalM2ECSS`, `fig1M2ECSS_not_isTwoEdgeStronglyBiconnected`, `fig1M2ESBSS_isOptimalM2ESBSS`, `exists_optimalM2ECSS_not_isTwoEdgeStronglyBiconnected` |
| §1 & §3 (`main.tex:249, 319, 333`): Edmonds–Mader bound ($\le 2kn$ edges in any minimal $k$-edge-connected digraph; $\le 4n$ for $k = 2$) | `exists_arcDisjoint_outArborescences`, `arcCount_le_two_mul_k_mul_card_sub_one_of_isMinimalKEdgeConnected`, `arcCount_le_four_mul_card_of_isMinimalTwoEdgeConnected` |
| **Lemma 2.1** (, `main.tex:258–263`): Adding a cross-SBC arc strictly decreases the number of SBCs | `sbcCount_addEdge_lt`, `exists_cross_sbc_edge` |
| **Algorithm 2.2** (, `main.tex:266–296`): Relational specification & executable `TimeM ℕ` implementation | `AugmentToBiconnected`, `AugmentForBridge`, `AugmentBBridges`, `Algo22Trace`, `exists_algo22Trace`, `algo22M`, `algo22M_trace` |
| **Lemma 2.3** (`main.tex:298–303`): Output of Algorithm 2.2 is $2$-edge-strongly biconnected | `Algo22Trace.output_isTwoEdgeStronglyBiconnected`, `Algo22Trace.output_le`, `algo22M_output_isTwoEdgeStronglyBiconnected` |
| **Lemma 2.4** (, `main.tex:306–312`): Any $2$-edge-strongly biconnected (or optimal M2ESBSS) subgraph has at least $2n$ edges | `two_mul_card_le_arcCount_of_isTwoEdgeStronglyBiconnected`, `two_mul_card_le_arcCount_of_isOptimalM2ESBSS`, `exists_isOptimalM2ESBSS` |
| **Theorem 2.5** (`main.tex:314–322`): Edge bound $\lvert E_{2e} \rvert \le i(n - 1) + 5n$ and approximation factor $(5 + i)/2$ | `bBridgeCount_le_of_augmentToBiconnected`, `Algo22Trace.arcCount_le_mid_bBridgeCount`, `Algo22Trace.arcCount_le_bBridgeCount`, `Algo22Trace.approx_factor`, `Algo22Trace.approx_factor_real` |
| **Theorem 2.6** (`main.tex:323–330`): Algorithm 2.2 runs in $O(n^2 m)$ time | `algo22M_time_bound` (`∃ C : ℕ, ∀ n G rep, IsTwoEdgeStronglyBiconnected G → (algo22M rep).time ≤ C * n ^ 2 * arcCount G`) |

## Module Structure

| Module | Contents |
| :--- | :--- |
| `Papers.arxiv_2207_03401` | Top-level umbrella importing all 10 submodules below. |
| `Papers.arxiv_2207_03401.Defs` | Core digraph connectivity definitions, `TauCeti.Digraph` / `IsArcStrong` bridges, optimality predicates, and Lemma 2.4. |
| `Papers.arxiv_2207_03401.StronglyBiconnectedComponents` | Wu–Grumbach SBC–block equivalence, Lemma 2.1, and the Pósa chordless-cycle b-bridge bound `bBridgeCount D ≤ 2 * |V| - 3`. |
| `Papers.arxiv_2207_03401.MinimalTwoEdgeConnected` | Lovász's peeling lemma, Edmonds' disjoint branchings theorem, and the Edmonds–Mader `2k(n - 1) ≤ 2kn` bound for minimal `k`-edge-connected digraphs. |
| `Papers.arxiv_2207_03401.AlgorithmSpec` | Relational trace `Algo22Trace`, Lemma 2.3, and Theorem 2.5 (both `bBridgeCount G_mid` and `bBridgeCount H` bounds, plus `(5 + i) / 2` approximation ratio). |
| `Papers.arxiv_2207_03401.DfsTree` | Linear-time (`O(n + m)`) verified directed DFS spanning out-tree in `Cslib.Algorithms.Lean.TimeM ℕ`. |
| `Papers.arxiv_2207_03401.TarjanLowlinkDefs` | Data structures (`CutSep`, `TarjanState`) and linear-time Tarjan lowlink DFS `findCutSepM` in `TimeM ℕ`. |
| `Papers.arxiv_2207_03401.TarjanLowlink` | Soundness and completeness of `findCutSepM` for undirected biconnectivity testing and cut-vertex separation. |
| `Papers.arxiv_2207_03401.MinimalSubgraphAlgo` | Concrete `GraphRep`, linear-time list/adjacency primitives, constructive `O(n^2 m)` Lovász peeling, and `findMinimal2ECM`. |
| `Papers.arxiv_2207_03401.AlgorithmTime` | Full executable Algorithm 2.2 (`algo22M`), trace soundness (`algo22M_trace`), and Theorem 2.6 (`algo22M_time_bound`). |
| `Papers.arxiv_2207_03401.Examples` | Exact 12-vertex Figure 1 formalization (`fig1Graph`, `fig1M2ECSS`, `fig1M2ESBSS`), optimality proofs, and joint non-vacuity witnesses. |

## Architecture & Proof Highlights

* **Bridging `bBridgeCount H` and `bBridgeCount G_mid` in Theorem 2.5**: In Algorithm 2.2, lines 14–20 iterate over the b-bridges of `G_mid` (the strongly biconnected graph obtained after lines 8–13), whereas Theorem 2.5 states the bound in terms of `i = bBridgeCount H`. We prove both the tighter `Algo22Trace.arcCount_le_mid_bBridgeCount` and the exact Theorem 2.5 statement `Algo22Trace.arcCount_le_bBridgeCount` unconditionally via `bBridgeCount_le_of_augmentToBiconnected`: if `H` is already biconnected then `G_mid = H`, while otherwise every arc of `H` is a b-bridge (`bBridgeCount H = arcCount H ≥ 2n`) whereas any strongly biconnected `2`-edge-connected digraph satisfies `bBridgeCount G_mid ≤ 2n - 3` (proved via Pósa's chordless-cycle critical-edge bound).
* **Executable `O(n^2 m)` Cost Accounting (Theorem 2.6)**: Using `Cslib.Algorithms.Lean.TimeM ℕ`, `algo22M` executes constructive `O(n^2 m)` Lovász peeling + pruning (`findMinimal2ECM`), `O(n^2)` b-bridge checking (`is2ESBFor2ECM`, `findBBridgesM`), and single-pass `O(n + m)` Tarjan lowlink DFS (`findCutSepM`) for cut-vertex separation in Phases 1 and 2, proving both trace soundness (`algo22M_trace`) and `(algo22M rep).time ≤ 2000 * n ^ 2 * arcCount G` (`algo22M_time_bound`).
* **Open Problems (Section 3)**: Section 3 poses two open questions (whether every minimal $2$-edge-strongly biconnected digraph has at most $7n$ edges, and whether modifying Cheriyan–Thurimella's algorithm yields a good approximation factor for M2ESBSS); these are open questions rather than claimed theorems, while the cited Edmonds–Mader $2kn$ bound is proved unconditionally in `MinimalTwoEdgeConnected.lean`.
