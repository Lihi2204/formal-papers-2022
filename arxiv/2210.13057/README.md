# Certifying Induced Subgraphs in Large Graphs (`arXiv:2210.13057`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Ulrich Meyer, Hung Tran, and Konstantinos Tsakalidis,
*"Certifying Induced Subgraphs in Large Graphs"* (`arXiv:2210.13057`, 2022).

## Overview

This package formalizes all Propositions, Lemmas, and Corollaries of `arXiv:2210.13057`—both the
main body (Sections 2–3) and the certificate-authentication Appendix—on top of a first-order
operational model of the Aggarwal–Vitter (1988) external-memory (I/O) machine (`EMModel.lean`).
Every algorithm is constructed as an explicit first-order block-transfer program (`EMProg W M B`)
operating on bounded `O(log W)`-bit records (`EMElem W`), `M / B` internal block frames of
capacity `B ≥ 1`, and an external disk, with exact I/O counts bounded in `scanIO B N` and
`sortIO M B N` (without tall-cache assumptions). All declarations live in
`namespace Papers.arxiv_2210_13057` and are re-exported from `Papers/arxiv_2210_13057.lean`.

## Source & Attribution

- **Title**: *Certifying Induced Subgraphs in Large Graphs*
- **Author(s)**: Ulrich Meyer, Hung Tran, Konstantinos Tsakalidis
- **Copyright**: Copyright © 2022 Ulrich Meyer, Hung Tran, Konstantinos Tsakalidis (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2210.13057 (`arXiv:2210.13057v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Upstream Carriers Reused

- **`Mathlib`**: `SimpleGraph`, `SimpleGraph.IsBipartite`, `SimpleGraph.IsBipartiteWith`,
  `SimpleGraph.IsAcyclic`, `SimpleGraph.cycleGraph`, `SimpleGraph.cliqueNum`, `SimpleGraph.comap`,
  `SimpleGraph.induce`, `SimpleGraph.Walk`.
- **`PaperLib`**:
  - `PaperLib.Combinatorics.StructuralDecomposition.Split` (`SimpleGraph.IsSplitPartition`,
    `SimpleGraph.IsSplit`, `SimpleGraph.twoK2Graph`)
  - `PaperLib.Combinatorics.SimpleGraph.ThresholdGraph` (`SimpleGraph.IsThresholdGraph`,
    `SimpleGraph.weightedThresholdGraph`)
  - `PaperLib.Combinatorics.StructuralDecomposition.Cograph` (`SimpleGraph.IsCograph`)
  - `PaperLib.Combinatorics.SimpleGraph.Chordal.Defs` (`SimpleGraph.IsPerfectElimination`)
  - `PaperLib.Combinatorics.SimpleGraph.SmallInducedCycle` (`SimpleGraph.IsC3C5Free`)

## Claim Correspondence Table

Every compiled Proposition, Lemma, and Corollary in `main.tex`
is formalized 1:1 under standard Lean axioms, with concrete nontrivial joint non-vacuity witnesses
in `Papers/arxiv_2210_13057/Witnesses.lean`:

| Paper Claim | Source Location | Lean Declaration (`Papers.arxiv_2210_13057.*`) | Module | Summary |
| --- | --- | --- | --- | --- |
| Proposition 1 (`prop:peo`) | `main.tex:208-226` | `prop_peo` | `SplitPEO.lean` | Verifies PEO `σ` in `≤ 36 · sortIO(n + 2m + 1)` I/Os (`emVerifyPEO`); relabeled `O(sort(m))` core `emVerifyPEORelabeled_run` |
| Proposition 2 (`prop:maximumclique`) | `main.tex:252-264` | `prop_maximumclique` | `SplitMaxClique.lean` | Computes `G.cliqueNum` from PEO-relabeled edges in `≤ 7 · sortIO(2m)` I/Os (`emMaxClique`, repaired Algorithm 2) |
| Lemma 1 (`lem:split`) | `main.tex:266-284` | `lem_split` | `Split.lean` | Certifies split graphs (split partition or induced `C_4`/`C_5`/`2K_2`) in `≤ 110 · sortIO(n + 2m + 1)` I/Os (`emCertifySplit`) |
| Proposition 3 (`prop:universal-isolated`) | `main.tex:317-330` | `prop_universal_isolated` | `ThresholdPeel.lean` | Verifies threshold graphs by universal/isolated peeling in `≤ 20 · sortIO(n) + scanIO(2m)` I/Os (`emThresholdPeel`, repaired Algorithm 4) |
| Lemma 2 (`lem:threshold`) | `main.tex:332-342` | `lem_threshold` | `Threshold.lean` | Certifies threshold graphs (NNO `β` on `I` or induced `P_4`/`C_4`/`2K_2`) in `≤ 155 · sortIO(n + 2m + 1)` I/Os (`emCertifyThreshold`) |
| Proposition 4 (`prop:uco`) | `main.tex:431-442` | `prop_uco` | `TriviallyPerfectUCO.lean` | Verifies UCO `γ` from relabeled edges in `≤ 9 · sortIO(2m)` I/Os (`emVerifyUCO`, repaired Algorithm 3) |
| Lemma 3 (`lem:triviallyperfect`) | `main.tex:444-452` | `lem_triviallyperfect` | `TriviallyPerfect.lean` | Certifies trivially perfect graphs (UCO `γ` or induced `P_4`/`C_4`) in `≤ 95 · sortIO(n + 2m + 1)` I/Os (`emCertifyTriviallyPerfect`) |
| Lemma 4 (`lem:cycle`) | `main.tex:480-500` | `lem_cycle` | `Bipartite.lean` | Given spanning forest `T` of `G`, certifies bipartiteness (2-coloring written in `≤ 2 · scanIO(n)` I/Os, or simple odd cycle) in `≤ 1500 · sortIO(n + 1 + 2m)` I/Os via deterministic EM Euler-tour cycle ranking (`emCertifyBipartite`) |
| Corollary 1 (`cor:cycle2`) | `main.tex:502-522` | `cor_cycle2` | `Chain.lean` | Deterministically extracts an induced `C_3`, `C_5`, or `2K_2` from any graph containing one in `≤ 120 · sortIO(n + 2m + 1)` I/Os (`emCertifyChain`) |
| Lemma 5 (`lem:chain`) | `main.tex:524-533` | `lem_chain` | `Chain.lean` | Certifies bipartite chain graphs (nested bipartition + dual NNOs or induced `C_3`/`C_5`/`2K_2`) in `≤ 120 · sortIO(n + 2m + 1)` I/Os (`emCertifyChain`) |
| Appendix Prop. (`prop:auth-split`) | `main.tex:592-600` | `prop_auth_split` | `AuthSplitTP.lean` | Authenticates split YES-certificate `(K, I)` in `≤ 25 · sortIO(n + 1 + 2m)` I/Os (`emAuthSplit`) |
| Appendix Prop. (`prop:auth-threshold`) | `main.tex:602-611` | `prop_auth_threshold` | `Authentication.lean` | Authenticates threshold YES-certificate `β` (including `nnoCertArray`) in `≤ 45 · sortIO(n + 1 + 2m)` I/Os (`emAuthThreshold`) |
| Appendix Prop. (Trivially Perfect Auth.) | `main.tex:613-618` | `prop_auth_triviallyperfect` | `AuthSplitTP.lean` | Authenticates trivially perfect YES-certificate `γ` (including `ucoCertArray`) in `≤ 45 · sortIO(n + 1 + 2m)` I/Os (`emAuthTriviallyPerfect`) |
| Appendix Prop. (Bipartite Chain Auth.) | `main.tex:620-626` | `prop_auth_chain` | `Authentication.lean` | Authenticates bipartite chain YES-certificate `(U, W, β_W, β_U)` (including `chainCertArray`) in `≤ 45 · sortIO(n + 1 + 2m)` I/Os (`emAuthChain`) |

## Module Architecture

- **Operational External-Memory Foundation**: `EMModel.lean`, `EMScan.lean`, `EMReverse.lean`,
  `EMScanExtra.lean`, `EMExtractRange.lean`, `EMSortCore.lean`, `EMSortMerge.lean`, `EMSort.lean`,
  `EMCompact.lean`, `EMDistribute.lean`.
- **Deterministic External-Memory Graph Coloring, Independent Set & Cycle Ranking**
  (Cole–Vishkin / Chiang et al. deterministic cycle ranking with zero tall-cache assumption):
  `EMMonoSpec.lean`, `EMMonoStep.lean`, `EMMonoColor.lean`, `EMIndepSet.lean`,
  `EMCycleRankCore.lean`, `EMCycleRankSteps.lean`, `EMCycleRankContract.lean`, `EMCycleRank.lean`.
- **Combinatorial Graph-Class Characterizations**: `GraphClassesSplit.lean`,
  `GraphClassesThreshold.lean`, `GraphClassesChain.lean`.
- **External-Memory Graph Primitives**: `EMGraphOps.lean`, `EMGraphRelabel.lean`,
  `EMGraphQueries.lean`.
- **Certifying Algorithms (Sections 3.1–3.4)**:
  - Split: `SplitPEO.lean`, `SplitMaxClique.lean`, `SplitCert.lean`, `SplitCertIndep.lean`,
    `Split.lean`.
  - Threshold & Trivially Perfect: `TriviallyPerfectUCO.lean`, `ThresholdPeel.lean`,
    `TriviallyPerfect.lean`, `Threshold.lean`.
  - Bipartite & Bipartite Chain: `BipartiteEulerCore.lean`, `BipartiteEuler.lean`,
    `BipartiteSteps.lean`, `Bipartite.lean`, `ChainBip.lean`, `ChainNoCert.lean`,
    `ChainOrder.lean`, `Chain.lean`.
- **Certificate Authentication (Appendix)**: `AuthCore.lean`, `AuthSplitTP.lean`,
  `Authentication.lean`.
- **Joint Non-Vacuity Witnesses**: `Witnesses.lean` (verifies concrete nontrivial YES and NO
  executions at `B = 2, M = 16, W = 4096` for all 14 headline theorems).

## Formalization Notes

During formalization of `arXiv:2210.13057`, we identified four small discrepancies in the literal
pseudocode or intermediate proof arguments of the preprint, together with one minor typo in the
Appendix proof text. In each case, the headline Proposition, Lemma, or Corollary statement holds as
claimed after repairing the pseudocode or proof construction; below we record each compiling
counterexample to the literal formulation and the verified repair proved in this package:

1. **Algorithm 2 (`algo:maximumclique`, `main.tex:228-250`)**:
   The literal pseudocode initializes `χ ← 0` and pushes `⟨u, |H(v_i)| - 1⟩` whenever `H(v_i) ≠ ∅`,
   returning `max_i (|H(v_i)| - 1)` instead of `max_i (|H(v_i)| + 1)` (which undercounts the maximum
   clique size by `2` on every nonempty edge and returns `0` on edgeless nonempty graphs). The
   compiling counterexample `Papers.arxiv_2210_13057.algo_maximumclique_literal_counterexample`
   (`GraphClassesSplit.lean`) demonstrates this on `K_2` (a split graph with `cliqueNum = 2` where
   `literalAlgo2Output = 0`). Our `emMaxClique` (`SplitMaxClique.lean`) computes
   `max_i (|H(v_i)| + 1)` directly by scanning the sorted PEO-relabeled directed edges (handling
   `m = 0` with `cliqueNum = 1` for `n > 0` and `0` for `n = 0`), establishing Proposition 2
   (`prop_maximumclique`) in `≤ 7 · sortIO(2m)` I/Os.

2. **Algorithm 3 (`algo:uco`, `main.tex:351-376`)**:
   For each vertex `v_i`, the literal pseudocode constructs a 1-indexed list `L` starting with `0`
   and appending `(ℓ(v_j), j + 1)` for each lower neighbor `j ∈ L(v_i)` (odd length `2|L(v_i)| + 1`),
   then checks 1-based pairs `L[2t] = L[2t + 1]` (which compares `ℓ(v_j)` against `j + 1` instead
   of comparing the previous lower neighbor's 1-based index against `ℓ(v_j)`). The compiling
   counterexample `Papers.arxiv_2210_13057.algo_uco_literal_counterexample`
   (`TriviallyPerfectUCO.lean`) exhibits the valid 2-vertex trivially perfect graph `K_2` with
   valid UCO `γ = id`, where `L = [0, 0, 1]` for vertex `1` causes `L[2] = L[3]` (`0 = 1`) to
   falsely reject. Our `emVerifyUCO` (`TriviallyPerfectUCO.lean`) computes each vertex's UCO label
   `ucoLabel(i)` (1-based index of its largest lower neighbor, or `0`), emits `(j, i, ucoLabel(i))`
   for forward edges `i < j`, sorts by `(j, i)`, and checks `ucoLabel(i) = ucoPrevLabel(i, j)`
   across each `j`'s lower neighbors in ascending `i` order, proving Proposition 4 (`prop_uco`) in
   `≤ 9 · sortIO(2m)` I/Os and returning an explicit witness `(k, b, c)` whenever `γ` is not a UCO.

3. **Algorithm 4 (`algo:p4threshold`, `main.tex:402-429`)**:
   The literal pseudocode initializes `n_del ← 0` and only increments `n_del` for peeled vertices
   with nonempty lower neighborhoods and vertices newly isolated during peeling, omitting vertices
   that are already isolated at the start of the algorithm. On the 3-vertex threshold graph
   `K_2 ⊕g K_1`, this undercounts `n_del` by `1` and falsely rejects the valid non-decreasing
   degree ordering `id`, as verified by the compiling counterexample
   `Papers.arxiv_2210_13057.algo_p4threshold_literal_counterexample`
   (`GraphClassesThreshold.lean`). Our `emThresholdPeel` (`ThresholdPeel.lean`) initializes the
   deleted count with `initialIsolatedCount` and adds `newlyIsolatedCount` keyed by each vertex's
   minimum higher neighbor, proving Proposition 3 (`prop_universal_isolated`) in
   `≤ 20 · sortIO(n) + scanIO(2m)` I/Os.

4. **Proof construction of Corollary 1 (`cor:cycle2`, `main.tex:502-522`)**:
   The proof of Corollary 1 in `main.tex:506-515` takes a fundamental odd cycle returned by
   `lem:cycle` on a spanning tree `T` and claims that when its length is `≥ 7` the two non-adjacent
   cycle edges `{u_1, u_{2k+1}}` and `{u_k, u_{k+1}}` induce `2K_2`, and when its length is `5` it
   induces `C_5`. When the fundamental cycle has chords, both claims can fail: the compiling
   counterexamples `Papers.arxiv_2210_13057.cor_cycle2_proof_counterexample_c7` and
   `Papers.arxiv_2210_13057.cor_cycle2_proof_counterexample_c5` (`GraphClassesChain.lean`)
   construct connected graphs `G_7` and `G_5` with spanning paths where chord `{0, 3}` invalidates
   both constructions (and `G_5` contains no induced `C_5` at all). The statement of Corollary 1
   itself is true—and holds deterministically without requiring connectedness or a spanning tree—by
   starting from a maximum-degree vertex `v` (`ChainBip.lean`, `ChainNoCert.lean`, `Chain.lean`):
   either `N(v)` contains an edge (giving `C_3`), or `V \ N(v)` contains an edge `{x, y}` from
   which our EM routine deterministically extracts an induced `C_3`, `C_5`, or `2K_2`
   (`cor_cycle2`, `lem_chain`) in `≤ 120 · sortIO(n + 2m + 1)` I/Os.

5. **Minor proof-text slip in Appendix `prop:auth-split` (`main.tex:598`)**:
   Line 598 writes *"we check that no edge between `I` and `K` exists"*, whereas a split partition
   `(K, I)` allows arbitrary edges between `I` and `K` and instead forbids edges *within* `I`
   (while requiring all `|K|(|K| - 1)` directed edges within `K`). The proposition statement itself
   (`main.tex:592-595`) is completely sound; `prop_auth_split` (`AuthSplitTP.lean`) verifies both
   zero edges within `I` and `|K|(|K| - 1)` directed edges within `K` in
   `≤ 25 · sortIO(n + 1 + 2m)` I/Os.
