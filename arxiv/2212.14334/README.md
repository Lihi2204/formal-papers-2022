# Constant Approximation for Normalized Modularity and Associations Clustering

Lean 4 formalization of Jakub Łącki, Vahab Mirrokni, and Christian Sohler, *Constant Approximation for Normalized Modularity and Associations Clustering* (`arXiv:2212.14334`).

## Source & Attribution

- **Title**: *Constant Approximation for Normalized Modularity and Associations Clustering*
- **Author(s)**: Jakub Łącki, Vahab Mirrokni, Christian Sohler
- **Copyright**: Copyright © 2022 Jakub Łącki, Vahab Mirrokni, Christian Sohler (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2212.14334 (`arXiv:2212.14334`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

- `Papers/arxiv_2212_14334.lean`: Public re-export umbrella for the package.
- `Papers/arxiv_2212_14334/Defs.lean`: Finite simple-graph clusterings (`Finpartition Finset.univ`), partial clusterings (`PartialClustering`), volume/edge statistics, handshaking identity, `Q_w^λ`, `Q^λ` (`clusteringQualityDeg`), `NAssoc`, `NCut`, duality identity (`eq:ncut`), and unit-weight edge-density identity.
- `Papers/arxiv_2212_14334/BasicProperties.lean`: Extremal interpolation regimes for general weights (`lem:interpol`) and degree weights (`lem:interpolate`), and the maximum spanning forest two-sided bound (`thm:ub`).
- `Papers/arxiv_2212_14334/BipartiteReduction.lean`: Finite-PMF expectation helpers, `TimeM ℕ`-instrumented randomized bipartite orientation (`lem:bipartite`), prefix-maximum star extraction (`lem:choosec`), bounded-weight subcluster (`cor:boundweight`), cluster splitting (`lem:splitcluster`), and star partial clustering decomposition (`lem:stars`).
- `Papers/arxiv_2212_14334/CVWAP.lean`: Capacitated Vertex-Weighted Assignment Problem (CVWAP), star-clustering correspondence, greedy `1/2`-approximation (`cvwapapx`), `TimeM ℕ`-instrumented `O(|E| log |V|)` merge-sort algorithm (via `Cslib.Algorithms.Lean.TimeM.mergeSort`), and linear-time LSD radix-sort algorithm (via `Cslib.Algorithms.CountingSort`).
- `Papers/arxiv_2212_14334/MainAlgorithm.lean`: Randomized reduction from `Q_w^0` to CVWAP (`lem:apxr`), constructive `λ = 0` to `λ ≥ 0` lifting (`lem:gt`), and the main `1/168`- and `1/169`-approximation algorithms for general and polynomially bounded integer vertex weights (`thm:main-result`).
- `Papers/arxiv_2212_14334/NormalizedModularity.lean`: Standard Newman modularity and normalized modularity, linear-time `1/336`-approximation under `NCut(𝒞') ≤ k - 336` (Section 3.2 Lemma and normalized modularity theorem), Case-1 counterexamples for the literal printed expressions at `main.tex:597, 606`, and joint non-vacuity witnesses on connected graphs.

## Theorem-to-Source Mapping

| Source Item (`main.tex`) | Lean Declaration (`Papers.arxiv_2212_14334.*`) |
| --- | --- |
| Def. `def:quality` (`L218–225`) | `clusterQuality`, `clusteringQuality`, `clusteringQualityDeg`, `optQuality`, `optQualityDeg` |
| Eq. `eq:ncut` (`L201–203`) & `NAssoc + NCut = k` (`L198`) | `clusteringQualityDeg_eq_sub_normCut`, `normCut_add_normAssoc` |
| Edge-density special case (`L228–235`) | `clusteringQuality_unitWeight_eq_two_mul_sum_edgeDensity` |
| Lemma `lem:interpol` (`L240–254`) | `unique_max_clusteringQuality_of_lt_neg_bound`, `unique_max_clusteringQuality_of_gt_bound` |
| Lemma `lem:interpolate` (`L258–291`) | `unique_max_clusteringQualityDeg_of_le_neg_one`, `unique_max_clusteringQualityDeg_of_ge_one` |
| Theorem `thm:ub` (`L295–302`, `L660–699`) | `maxSpanningForest_bounds_optQualityDeg`, `optQualityDeg_le_two_mul_maxSpanningForestWeight` |
| Lemma `lem:bipartite` (`L336–346`, `L701–729`) | `bipartiteRandomAlgM`, `bipartiteRandom_guarantees` |
| Lemma `lem:stars` (`L357–366`, `L468–486`) | `exists_star_partialClustering` |
| Lemma `lem:choosec` (`L370–404`) | `star_greedy_cluster_bounds` |
| Corollary `cor:boundweight` (`L408–421`) | `exists_bounded_weight_subcluster` |
| Lemma `lem:splitcluster` (`L425–462`) | `exists_split_cluster` |
| Lemma `lem:apxr` (`L495–502`, `L731–759`) | `partialAlgFromCVWAPM`, `approx_from_cvwap_alg` |
| Lemma `cvwapapx` (`L518–553`) | `greedyCVWAPScan_half_approx`, `greedyCVWAPMergeSortM_correct`, `greedyCVWAPRadixSortM_correct` |
| Lemma `lem:gt` (`L557–572`) | `approx_pos_lambda_of_zero`, `expected_approx_pos_lambda_of_zero` |
| Theorem `thm:main-result` (`L165–168`, `L577–592`) | `main_approx_zero_general`, `main_approx_general`, `main_approx_zero_polyInt`, `main_approx_polyInt` |
| Eq. `eq:nmod` (`L604–607`, Newman normalization) | `normModularity_eq`, `optNormModularity_eq` |
| Section 3.2 Lemma (`L609–630`) | `normModularity_approx_of_qualityDeg_approx`, `expected_normModularity_approx_of_qualityDeg_approx` |
| Normalized Modularity Theorem (`L184–188`) | `normModularityAlgM`, `normModularity_const_approx` |

## Formalization Notes

### Section 3.2 Newman Modularity Normalization Factor (`main.tex:597, 605–606, 609–613, 628`, `arXiv:2212.14334`)

In Section 3.2, the paper cites Newman's modularity (`[newman]`, `main.tex:595`), whose standard definition for a cluster $C$ in a graph with $m = |E|$ edges is
$$
M(C) = \frac{|E(C)|}{m} - \left(\frac{\mathrm{vol}(C)}{2m}\right)^2 = \frac{1}{m}\left(|E(C)| - \frac{\mathrm{vol}^2(C)}{4m}\right).
$$
However, `main.tex:597` prints $M_{\mathrm{lit}}(C) = \frac{1}{m}\left(|E(C)| - \frac{\mathrm{vol}^2(C)}{m}\right)$, omitting the factor of $4$ in the denominator of $\mathrm{vol}^2(C) / (4m)$, and `main.tex:606` prints $\mathrm{NMod}(\mathcal{C}) = \frac{1}{m}\left(\frac{Q^0_\deg(\mathcal{C})}{2} - 1\right)$.

Two mathematical consequences arise from the literal printed expressions:

1. Because $\sum_{C \in \mathcal{C}} \mathrm{vol}(C) = 2m$, normalizing $M_{\mathrm{lit}}(C)$ by $\mathrm{vol}(C)$ yields $\frac{1}{m}\left(\frac{Q^0_\deg(\mathcal{C})}{2} - 2\right)$ (`Papers.arxiv_2212_14334.normModularityPrintedL597_eq`), which disagrees with the right-hand side printed at `main.tex:606` on every graph with $m > 0$ and no isolated vertices; this is witnessed on the connected graph $K_2$ in `Papers.arxiv_2212_14334.literal_eq_nmod_false`.
2. Under **both** literal expressions (`normModularityPrintedL597` from `main.tex:597` and `normModularityPrintedRHS` from `main.tex:606`), the literal Section 3.2 Lemma (`main.tex:609–613`) does not hold. On the connected 16-vertex path graph $P_{16}$ (`Papers.arxiv_2212_14334.literal_nmod_lemma_false`), the optimal $Q^0_\deg$ value is $13/3$ (attained by the 8-pair clustering $\mathcal{C}' = \{\{0,1\}, \{2,3\}, \dots, \{14,15\}\}$), while the 2-cluster partition $\mathcal{C} = \{\{0,1\}, \{2,\dots,15\}\}$ has $Q^0_\deg = 44/27 \in (1, 2)$, giving an exact $\alpha = 44/117$-approximation with $\epsilon = 17/27 > 0$ and $(1 + \epsilon)/\alpha = 13/3 = k - \mathrm{NCut}(\mathcal{C}')$. Under both literal formulas, the score of $\mathcal{C}$ is strictly negative while the optimal score is strictly positive.

Using standard Newman modularity $M(C) = \frac{|E(C)|}{m} - \left(\frac{\mathrm{vol}(C)}{2m}\right)^2$ (`Papers.arxiv_2212_14334.clusterModularity`), normalizing by $\mathrm{vol}(C)$ gives
$$
\mathrm{NMod}(\mathcal{C}) = \sum_{C \in \mathcal{C}} \frac{M(C)}{\mathrm{vol}(C)} = \frac{Q^0_\deg(\mathcal{C}) - 1}{2m}
$$
(`Papers.arxiv_2212_14334.normModularity_eq`), which matches the ratio $\frac{Q^0_\deg(\mathcal{C}) - 1}{Q^0_\deg(\mathrm{Opt}_{\mathrm{NMod}}) - 1}$ used in the source proof at `main.tex:628`. Under this standard Newman definition, both the Section 3.2 Lemma (`normModularity_approx_of_qualityDeg_approx`, `expected_normModularity_approx_of_qualityDeg_approx`) and the main linear-time normalized modularity theorem (`normModularity_const_approx`, with explicit constant $T = 336$ and approximation ratio $1/336$) hold unconditionally and are proved in `NormalizedModularity.lean`.

### Formalization Scope and Conventions

- **CVWAP star representation**: Following the algorithmic explanation at `main.tex:508–511` ("represent clusters by its edges") and the proof of Lemma `lem:apxr` at `main.tex:749–754`, CVWAP solutions are formalized as subsets of oriented bipartite edges `M ⊆ cvwapEdges H S T`, and Lemmas `lem:choosec`, `cor:boundweight`, `lem:splitcluster`, and `lem:stars` explicitly track star adjacency (`∀ s ∈ C ∩ S, ∀ t ∈ C ∩ T, H.Adj s t`) so the reduction chain is gap-free.
- **Minor typographical indices**: In `main.tex:260` (`lem:interpolate` part (b)), `main.tex:564, 570` (`lem:gt` proof), and `main.tex:696` (`thm:ub` proof), the source prints $Q^1$ where $Q^\lambda$ or $Q^0$ is intended; `main.tex:707` flips $w(s) < w(t)$ in the appendix proof of `lem:bipartite`, and `main.tex:758` writes $84 \cdot \alpha$ for $\alpha / 84$ at the end of the appendix proof of `lem:apxr`. All formal theorem statements match the intended mathematical claims.
- **Non-vacuity witnesses**: `exists_connected_clusterable_witness` constructs a connected 2000-vertex clique-chain graph (`cliqueChainGraph 400 5`) with no isolated vertices satisfying $\mathrm{NCut}(\mathcal{C}') \le |\mathcal{C}'| - 336$ and $\mathrm{NMod}(\mathrm{Opt}) > 0$; `exists_nondegenerate_main_witness` exhibits a connected non-constant-weight instance (`pathGraph 4`) jointly inhabiting the hypotheses of `maxSpanningForest_bounds_optQualityDeg`, `main_approx_general`, and `main_approx_polyInt`.

## Upstream Libraries Reused

- **Mathlib**: `SimpleGraph`, `SimpleGraph.IsAcyclic`, `SimpleGraph.IsTree`, `SimpleGraph.Connected`, `SimpleGraph.sum_degrees_eq_twice_card_edges`, `Finpartition`, `Tuple.sort`, `Real.sqrt`.
- **CSLib**: `Cslib.Algorithms.Lean.TimeM`, `Cslib.Algorithms.Lean.TimeM.mergeSort` (`mergeSort_correct`, `mergeSort_time`), `Cslib.Probability.PMF.uniformOfFintype`.
- **cslib-frontier**: `Cslib.Probability.PMF.sum_map_mul` (`CslibFrontier.Probability.PMF.Expect`), `Cslib.Algorithms.CountingSort` (`CslibFrontier.Algorithms.Sorting.Counting`).
