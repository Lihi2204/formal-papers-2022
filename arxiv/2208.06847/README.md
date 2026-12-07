# Exact Exponential Algorithms for Clustering Problems (`arXiv:2208.06847`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Fedor V. Fomin, Petr A. Golovach, Tanmay Inamdar, Nidhi Purohit, and Saket
Saurabh, *Exact Exponential Algorithms for Clustering Problems* (`arXiv:2208.06847`).

All definitions, reductions, combinatorial equivalences, Edmonds' minimum-weight perfect matching
algorithm, fast subset convolution dynamic programming, Multi-Tape Turing Machine time bounds, and
conditional lower bounds are formally proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with `Cslib.Complexity.ETH` (Proposition 1 and Theorem 2) and
`Papers.arxiv_2208_06847.SetCoverConjecture` (Conjecture 1 / Theorem 3) carried as explicit
`Prop` hypotheses rather than kernel axioms.

## Source & Attribution

- **Title**: *Exact Exponential Algorithms for Clustering Problems*
- **Author(s)**: Fedor V. Fomin, Petr A. Golovach, Tanmay Inamdar, Nidhi Purohit, Saket Saurabh
- **Copyright**: Copyright (c) 2022 Fedor V. Fomin, Petr A. Golovach, Tanmay Inamdar, Nidhi Purohit, Saket Saurabh
- **Source**: https://arxiv.org/abs/2208.06847 (`arXiv:2208.06847v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Conditional Hypotheses

- **Explicit conjecture/preprint hypotheses (not kernel axioms):**
  - `Cslib.Complexity.ETH` — Exponential Time Hypothesis, passed as an explicit `Prop` hypothesis to
    `Papers.arxiv_2208_06847.dominatingSet_not_subexp_of_ETH`,
    `Papers.arxiv_2208_06847.metricKMedian_not_subexp_of_ETH`,
    `Papers.arxiv_2208_06847.kMedian_not_subexp_of_ETH`,
    `Papers.arxiv_2208_06847.metricKMeans_not_subexp_of_ETH`, and
    `Papers.arxiv_2208_06847.kMeans_not_subexp_of_ETH`.
  - `Papers.arxiv_2208_06847.SetCoverConjecture` — Set Cover Conjecture (Conjecture 1,
    `main.tex:921-923`), passed as an explicit `Prop` hypothesis to
    `Papers.arxiv_2208_06847.metricKMedianFacility_not_solvesWithError_of_SeCoCo`,
    `Papers.arxiv_2208_06847.metricKMedianFacility_not_decidableInExpTime_of_SeCoCo`,
    `Papers.arxiv_2208_06847.kMedianFacility_not_solvesWithError_of_SeCoCo`,
    `Papers.arxiv_2208_06847.metricKMeansFacility_not_solvesWithError_of_SeCoCo`, and
    `Papers.arxiv_2208_06847.metricKMeansFacility_not_decidableInExpTime_of_SeCoCo`.

## Claim-to-Lean Mapping

Every compiled theorem, lemma, proposition, observation, conjecture, and remark in
`main.tex` is formalized 1:1 under `namespace Papers.arxiv_2208_06847`:

| Source claim (`main.tex`) | Lean declaration(s) | Module |
| :--- | :--- | :--- |
| **Theorem 1** (`thm:kmed-exp`, lines 480–482): `O((1.89)^n · poly(n))` exact algorithm for `$k$-median` & `$k$-means` | `kMedian_decidableInTimeO_189`, `metricKMedian_decidableInTimeO_189`, `kMeans_decidableInTimeO_189`, `metricKMeans_decidableInTimeO_189`, `kMedian_decidableInExpTime_logb_189`, `metricKMedian_decidableInExpTime_logb_189`, `kMeans_decidableInExpTime_logb_189`, `metricKMeans_decidableInExpTime_logb_189` | `ExactKMedian.lean` |
| **Lemma 1** (lines 653–699): Extracting a `$k$-clustering` of equal cost from a perfect matching in the auxiliary graph `G` | `extractClustering_of_perfectMatching`, `auxGraph_exists_perfectMatching` | `AuxGraph.lean` |
| **Lemma 2** (lines 701–795): Equivalence between minimum-weight perfect matchings in `G` and optimal `$k$-median` cost | `exists_perfectMatching_of_clustering`, `auxGraph_optMatching_eq_optKMedian` | `AuxGraph.lean` |
| **Remark** (lines 796–798): Generalization to `$z$-th` powers of distances (`$k$-means` at `z = 2`) | `auxGraph_optMatching_eq_optPow`, `kMeans_decidableInTimeO_189`, `metricKMeans_decidableInTimeO_189` | `AuxGraph.lean`, `ExactKMedian.lean` |
| **Proposition 1** (`proposition:EthlowerboundforDom`, lines 814–818): No `2^{o(n)}` algorithm for `Dominating Set` under ETH | `dominatingSet_not_subexp_of_ETH` (proved from `Cslib.Complexity.ETH` via `threeSATToDomSet`) | `EthHardness.lean` |
| **Theorem 2** (`thm:k-median-eth`, lines 823–893): No `2^{o(n)}` algorithm for `Metric $k$-Median` / `$k$-Means` under ETH | `metricKMedian_not_subexp_of_ETH`, `kMedian_not_subexp_of_ETH`, `metricKMeans_not_subexp_of_ETH`, `kMeans_not_subexp_of_ETH` | `EthHardness.lean` |
| **Observation 1** (`obs:domset-metric`, lines 833–848): Shortest-path metric of the `Dominating Set` graph | `obs_domset_edist`, `obs_domset_dist_connected`, `isMetricDist_domMetricMatrix` | `EthHardness.lean` |
| **Conjecture 1** (lines 921–923): Set Cover Conjecture (SeCoCo) | `SetCoverConjecture`, `DeltaSetCover` | `SeCoCoHardness.lean` |
| **Theorem 3** (lines 928–973): No `O(2^{(1-ε)n} · poly(m))` (even randomized) algorithm for `$k$-Median Facility Location` (and `$k$-Means Facility Location`) under SeCoCo | `metricKMedianFacility_not_solvesWithError_of_SeCoCo`, `metricKMedianFacility_not_decidableInExpTime_of_SeCoCo`, `kMedianFacility_not_solvesWithError_of_SeCoCo`, `metricKMeansFacility_not_solvesWithError_of_SeCoCo`, `metricKMeansFacility_not_decidableInExpTime_of_SeCoCo` | `SeCoCoHardness.lean` |
| **Observation 2** (`obs:fl-dp`, lines 1084–1086): Subset-convolution DP recurrence for `cost_i(Y)` | `obs_fl_dp`, `facilityOptCost_eq_min_card` | `SubsetConvMath.lean` |
| **Proposition 2** (`lem:subset-conv`, lines 1094–1096): Computing `cost_i` from `cost_{i-1}` and `cost_1` via fast subset convolution | `subsetConv_eq_mobius_zeta`, `minSumConv_eq_minNonzeroCoeff_subsetConv`, `prop_subset_conv_fft_complex`, `convStage_eq`, `computableInO_convStage` | `SubsetConvMath.lean`, `SubsetConvDP.lean`, `SubsetConvPolyTime.lean` |
| **Theorem 4** (`thm:`, lines 1098–1101): `2^n · poly(m, n)` exact algorithm for `$k$-Median Facility Location` (and `$k$-Means Facility Location`) with polynomially bounded integer distances | `kMedianFacility_decidableInTimeO`, `kMedianFacility_polyDist_decidableInExpTime`, `metricKMedianFacility_polyDist_decidableInExpTime`, `metricKMeansFacility_polyDist_decidableInExpTime` | `SubsetConvFacility.lean` |

Note on scope: At `main.tex:973` and `main.tex:1101`, the paper also mentions the `$k$-supplier`
(`$k$-center`) variant informally ("We omit the details"); all compiled formal statements and
proofs for `$k$-median`, `$k$-means`, and their facility-location variants are formalized in full.

## Module Structure

| Module | Summary |
| :--- | :--- |
| `Papers/arxiv_2208_06847.lean` | Umbrella re-exporting all 19 submodules. |
| `Defs.lean` | `KClustering`, `FacilityClustering`, distance matrices, `IsValidDist`, `IsMetricDist`, `KMedian`, `MetricKMedian`, `KMeans`, `MetricKMeans`, `KMedianFacility`, `MetricKMedianFacility`, `MetricKMeansFacility`, TM encodings, and the `∑_{i ≤ ⌊n/3⌋} C(n, i) ≤ (1.89)^n` bound. |
| `AuxGraph.lean` | Abstract `GraphPM`, `AuxVertex`, `auxGraph`, `auxWeight`, **Lemma 1**, **Lemma 2**, and the `$d^z$` remark. |
| `EthHardness.lean` | Linear-size reduction `3SAT → Dominating Set` (**Proposition 1**), **Observation 1**, reduction `Dominating Set → Metric k-Median / k-Means` (**Theorem 2**), and non-degenerate witness `witness_domSetToKMedian_nondegenerate`. |
| `SeCoCoHardness.lean` | `DeltaSetCover`, **Conjecture 1 (`SetCoverConjecture`)**, bipartite shortest-path reduction to `MetricKMedianFacility` / `MetricKMeansFacility`, **Theorem 3** (randomized & deterministic), and witness `witness_setCoverToKMedianFacility_nondegenerate`. |
| `SubsetConvMath.lean` | Min-sum subset convolution, **Observation 2 (`obs_fl_dp`)**, Möbius/zeta identity, polynomial embedding, Yates transform query complexity, and **Proposition 2** FFT complexity (`prop_subset_conv_fft_complex`). |
| `StreamingButterfly.lean` | Linear-time streaming butterfly passes (`passStep`, `computableInO_passStep`) over LSB-indexed bitmask tables for Multi-Tape TMs. |
| `SubsetConvDP.lean` | Executable subset-convolution DP (`buildCost1Table`, `convStage`, `tmFacilityDecide`), clustering reconstruction (`reconstructFacilityClustering`), and exact correctness (`tmFacilityDecide_eq_true_iff`). |
| `SubsetConvPolyTime.lean` | Multi-Tape TM `ComputableInO` complexity bounds for `buildCost1Table` and `convStage`. |
| `SubsetConvFacility.lean` | Top-level Multi-Tape TM complexity for `tmFacilityDecide`, **Theorem 4** for general/metric `$k$-median` and `$k$-means` facility location, and witness `witness_facility_subsetConv_nondegenerate`. |
| `GallaiEdmondsExec.lean` | `WeightedGraph` representation and executable Gallai–Edmonds decomposition on top of `Cslib.Complexity.Graph.maximumMatching` and `PaperLib.Combinatorics.SimpleGraph.GallaiEdmonds`. |
| `WeightedMatchingBase.lean` | `DualState`, laminar blossom families, contraction (`contractedTightGraph`), laminar cardinality bound, weak LP duality, and complementary slackness. |
| `WeightedMatchingDualCore.lean` | Primal-dual invariant `DualInv`, `dualStep` (Operations 1–3), termination potential `potentialPsi`, parity lemmas, and dual magnitude growth bounds. |
| `WeightedMatchingOps12.lean` | Preservation and strict progress proofs for Operations 1 and 2 of `dualStep`. |
| `WeightedMatchingOp3.lean` | Preservation and strict progress proof for Operation 3 of `dualStep` (`dualStep_spec`). |
| `WeightedMatching.lean` | Termination of `runDualLoop`, recursive blossom lifting (`liftMatching`), `edmondsMWPM`, and full optimality specification `edmondsMWPM_spec`. |
| `WeightedMatchingDualPolyTime.lean` | Multi-Tape TM `ComputableInPolyTime` certificates for `isValidBool`, Gallai–Edmonds decomposition, blossom contraction, `dualStep`, and `runDualLoop`. |
| `WeightedMatchingPolyTime.lean` | Multi-Tape TM `ComputableInPolyTime` certificates for `liftMatching`, `matchingWeight`, and `edmondsMWPM`. |
| `ExactKMedianAux.lean` | Pascal-table subset unranking (`unrankSmallSubset`), executable auxiliary graph (`buildAuxWeightedGraph`), isomorphism to `auxGraph`, `exactKMedianOpt`, `exactKMedianDecide`, and exact correctness (`exactKMedianDecide_eq_true_iff`). |
| `ExactKMedian.lean` | Multi-Tape TM `ComputableInPolyTime` / `ComputableInO` certificates for unranking and per-guess matching evaluation, **Theorem 1** (`(1.89)^n · poly(L)`), and non-degenerate witness `witness_exactKMedian_nondegenerate`. |

## Upstream Libraries Reused

- **`Mathlib`**: `SimpleGraph`, `SimpleGraph.Subgraph.IsPerfectMatching`, `Finset`, `Polynomial`,
  `Complex`, `Real.logb`, `Nat.choose`, `WithTop`.
- **`PaperLib`**: `PaperLib.Combinatorics.SimpleGraph.GallaiEdmonds` (Gallai–Edmonds decomposition
  and factor-criticality).
- **`Cslib` & `CslibFrontier`**: Multi-Tape Turing Machines (`Turing.MultiTapeTM`),
  `ComputableInPolyTime`, `ComputableInO`, `DecidableInTimeO`, `DecidableInExpTime`,
  `DecidableInSubexpTime`, `Cslib.Complexity.ETH`, `Cslib.Complexity.Graph` &
  `Graph.maximumMatching` / `Graph.perfectMatching` (polynomial-time unweighted matching),
  `Cslib.Complexity.DominatingSet`, `Cslib.Complexity.SetCover`, `Cslib.Complexity.ThreeSAT`,
  randomized complexity (`SolvesWithError`), and polynomial-time combinators / `enc_structure`.
