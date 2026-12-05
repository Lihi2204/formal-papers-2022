# Computing (1+epsilon)-Approximate Degeneracy in Sublinear Time (`arXiv:2211.04627`)

Lean 4 formalization of Valerie King, Alex Thomo, and Quinton Yong, *"Computing (1+epsilon)-Approximate Degeneracy in Sublinear Time"* (`arXiv:2211.04627`). All definitions, algorithms, correctness bounds, running-time bounds, and Section 8 extensions to full $k$-core decomposition are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with two scope clarifications documented in [`## Formalization Notes`](#formalization-notes) together with compiling counterexamples and sharp repairs.

## Source & Attribution

- **Title**: *Computing (1+epsilon)-Approximate Degeneracy in Sublinear Time*
- **Author(s)**: Valerie King, Alex Thomo, Quinton Yong
- **Copyright**: Copyright © 2022 Valerie King, Alex Thomo, Quinton Yong (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2211.04627 (`arXiv:2211.04627`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Overview

- [`Papers/arxiv_2211_04627.lean`](Papers/arxiv_2211_04627/): Top-level umbrella re-exporting all seven submodules.
- [`CorePreliminaries.lean`](Papers/arxiv_2211_04627/CorePreliminaries.lean): Incident-list graph representation (`IncidenceListGraph`), $k$-cores (`kCoreVerts`), core numbers (`coreNumber`), degeneracy characterization (`degeneracy_eq_sup_coreNumber`), Lemmas `lem:outcore` and `lem:corenolabel`, Section 6 $h$-index bound (`degeneracy_le_of_card_degree_ge_le`), reciprocal core-weight degree bound (`sum_degree_div_weight_le`), and deterministic pinned peeling (`pinnedCoreNumber`).
- [`SamplingModel.lean`](Papers/arxiv_2211_04627/SamplingModel.lean): Algorithm 1 parameter schedule (`eps1`, `thresholdAt`, `probAt`, `lpProduct`, `maxIters`), uniform with-replacement incident-list neighbor sampling (Lemmas `lem:uniformsample` and `lem:expectedt(v)`), and calibrated multiplicative Chernoff tail bounds (`chernoff_lower_tail`, `chernoff_upper_tail`, `exp_lpProduct_eq`).
- [`PeelingIteration.lean`](Papers/arxiv_2211_04627/PeelingIteration.lean): Single-iteration sampled peeling (`sampledPeelSeq`, `sampledPeelFinal`), Conditions (1)–(2) (`SatisfiesPeelingConditions`), Lemma `lem:hconditions` (`hconditions_final_H`, `hconditions_final_L`), and vertex-pinning monotonicity coupling (`prob_not_satisfiesPeelingConditions_le`).
- [`QueueImplementation.lean`](Papers/arxiv_2211_04627/QueueImplementation.lean): Executable two-phase FIFO queue implementation of Lines 4–25 (`runQueuePhase1`, `runQueuePhase2`, `runQueueIter`), Lemma `lem:t(v)value` (`runQueueIter_tVal_eq`), equivalence with synchronized sampled peeling (`runQueueIter_H_eq_sampledPeelFinal`), and the sample-proportional work bound (`runQueueIter_work_le`).
- [`DegeneracyAlgorithm.lean`](Papers/arxiv_2211_04627/DegeneracyAlgorithm.lean): Exact incidence-list peeling (`incidenceDegeneracy`), full multi-iteration Algorithm 1 (`approxDegeneracyPMF`), Lemmas `lem:probbounds` and `lem:preconditionsproof` (`prob_approxDegeneracyPMF_good`), Lemma `lem:delta` (`approxDegeneracy_lemma_delta`), Lemma `lem:correctness` (`approxDegeneracyPMF_correct`), and the $O(n \log n)$ running-time lemma (`approxDegeneracyPMF_correct_and_nlogn`).
- [`TotalSamplesSpeedup.lean`](Papers/arxiv_2211_04627/TotalSamplesSpeedup.lean): Lemma `lem:totalsamples` (`approxDegeneracyPMF_samplingWork_totalsamples` and `approxDegeneracyPMF_totalWork_totalsamples`), the disjoint-cliques speedup example (`disjointCliquesGraph_degeneracy_and_highDegSum`), and the Line 32 fallback counterexample (`lem_totalsamples_fallback_counterexample`).
- [`KCoreDecomposition.lean`](Papers/arxiv_2211_04627/KCoreDecomposition.lean): Section 8 modified Algorithm 1 (`approxKCorePMF`), Lemma 13 (`pinned_peeling_approx_core_numbers`), the naive-deletion counterexample (`deleted_labelled_peeling_counterexample`), the hybrid $O(\min\{m, n \log n\})$ algorithm (`kCoreDecompMinPMF`), Theorem 1 (`theorem_main_kcore_decomposition` and `theorem_main_kcore_decomposition_of_le_edges`), and a concrete joint non-vacuity witness on $K_4$ (`main_theorems_nonvacuous_witness`).

## Source-to-Lean Correspondence

| Source Reference (`main.tex`) | Lean Declaration(s) (`Papers.arxiv_2211_04627.*`) |
| :--- | :--- |
| Theorem 1 (`t:main`, lines 132–135) | `kCoreDecompMinPMF`, `theorem_main_kcore_decomposition`, `theorem_main_kcore_decomposition_of_le_edges` |
| Section 2 definitions & degeneracy = max core number (lines 139–150) | `IncidenceListGraph`, `IncidenceListGraph.Represents`, `kCoreVerts`, `coreNumber`, `degeneracy_eq_sup_coreNumber` |
| Algorithm 1 (`alg:approxalgorithm`, lines 182–215) | `runQueueIter`, `approxDegeneracyPMF`, `incidenceDegeneracy` |
| Lemma `lem:uniformsample` (lines 240–251) | `prob_singleNeighborPMF_mem`, `prob_vertexSamplePMF_eval_mem`, `iIndepFun_vertexSamplePMF_mem` |
| Lemma `lem:t(v)value` (lines 255–261) | `runQueueIter_tVal_eq`, `runQueueIter_H_eq_sampledPeelFinal` |
| Lemma `lem:expectedt(v)` (lines 265–268) | `expected_sampledInCount` |
| Lemma `lem:hconditions` (lines 272–280) | `SatisfiesPeelingConditions`, `hconditions_final_H`, `hconditions_final_L` |
| Lemma `lem:probbounds` (lines 284–314) | `chernoff_lower_tail`, `chernoff_upper_tail`, `exp_upper_tail_le_lower_tail`, `exp_lpProduct_eq`, `prob_not_satisfiesPeelingConditions_le`, `prob_approxDegeneracyPMF_good` |
| Lemma `lem:preconditionsproof` (lines 318–329) | `prob_approxDegeneracyPMF_good` |
| Lemma `lem:delta` (lines 333–339) | `approxDegeneracy_lemma_delta` |
| Lemma `lem:correctness` (lines 343–346) | `approxDegeneracy_estimate_approx`, `approxDegeneracyPMF_correct` |
| Section 5.2 work proportionality (line 367) | `runQueueIter_work_le` |
| Lemma `lem:outcore` (lines 371–378) | `coreShell`, `outCoreEdges`, `card_outCoreEdges_le` |
| Lemma `lem:corenolabel` (lines 382–385) | `card_incidentEdges_coreNumber_le`, `sum_degree_coreNumber_le` |
| Running Time Lemma: $O(n \log n)$ (lines 389–391) | `approxDegeneracy_totalWork_le`, `approxDegeneracyPMF_correct_and_nlogn` |
| Lemma `lem:totalsamples` (lines 398–414) | `highDegVerts`, `highDegSum`, `approxDegeneracyPMF_samplingWork_totalsamples`, `approxDegeneracyPMF_totalWork_totalsamples`, `lem_totalsamples_fallback_counterexample` |
| Disjoint-cliques speedup example (line 416) | `disjointCliquesGraph`, `disjointCliquesGraph_degeneracy_and_highDegSum` |
| Section 6 lower starting threshold (line 423) | `degeneracy_le_of_card_degree_ge_le` |
| Section 8.1 modified algorithm (lines 591–594) | `approxKCorePMF` |
| Section 8.2 Lemma 13 (lines 599–607) | `pinnedCoreNumber_eq_of_le`, `le_coreNumber_of_lt_pinnedCoreNumber`, `pinned_peeling_approx_core_numbers`, `deleted_labelled_peeling_counterexample` |
| Section 8.3 $O(n \log n)$ $k$-core runtime (lines 608–615) | `sum_degree_div_weight_le`, `approxKCorePMF_correct_and_nlogn` |

## Upstream Reuse

- `PaperLib.Combinatorics.SimpleGraph.Degeneracy`: canonical `SimpleGraph.degeneracy` and `degeneracy_le_iff_of_finite`.
- `CslibFrontier.Probability.Chernoff`, `CslibFrontier.Probability.Product`, and `CslibFrontier.Probability.PMF.{Uniform,Event,Expect,EventBind}`: finite product distributions, uniform draws, expectations, multiplicative Chernoff bounds (`pi_sum_le_one_sub_mul`, `pi_sum_ge_one_add_mul`), and sequential `PMF.bind` failure composition (`toOuterMeasure_bind_failure_toReal_le`).

## Proof Architecture

- **Adaptive peeling via vertex-pinning coupling (`PeelingIteration.lean`)**: Because the surviving set $H$ evolves randomly during peeling, applying fixed-$H$ Chernoff bounds directly to $t_H(v)$ requires decoupling $H$ from vertex $v$'s own samples. For each active vertex $w$, we consider the $w$-pinned peeling trajectory (`pinnedSampledSeq`), which never inspects $w$'s draws and agrees with `sampledPeelSeq` at every step prior to $w$'s removal. Monotonicity collapses all stopping times for $w$ to two critical sets (`critHighSet w`, `critLowSet w`), recovering the exact $2n \cdot \exp(-\varepsilon_1^2 l p / (2(1+\varepsilon_1)))$ per-iteration bound and $1 - 2/n^c$ overall probability guarantee without extra logarithmic factors.
- **Explicit finite-$n$ constants**: All asymptotic $O(n \log n)$, $O(n + (D_s/\delta) \log n)$, and $O(n + \min\{m, n \log n\})$ statements are proved with explicit positive constants valid uniformly for all $n \ge 2$, $\varepsilon \in (0, 1]$, and $c \ge 0$.

## Formalization Notes

1. **Line 32 fallback peeling in Lemma `lem:totalsamples` (`main.tex:398-414`, `arXiv:2211.04627`)**:
   The proof on lines 404–414 analyzes the while-loop sampling phase and bounds the work spent in Lines 1–31 by $O(n + (D_s / \delta) \log n)$. Our formalization proves this sampling-phase bound unconditionally for every graph with $\delta \ge 1$ (`Papers.arxiv_2211_04627.approxDegeneracyPMF_samplingWork_totalsamples`) and proves the full total-work bound whenever Line 31 returns before $p \ge 1$—in particular whenever $\delta \ge l_i p_i (1 + \varepsilon_1)^2$ (`Papers.arxiv_2211_04627.approxDegeneracyPMF_totalWork_totalsamples`). When $\delta < l_i p_i / (1 + \frac{3}{2}\varepsilon_1)$, however, Algorithm 1 falls through to exact peeling on the entire graph at Line 32, whose cost scales with $|E|$ rather than $n + (D_s / \delta)\log n$. This is witnessed by `Papers.arxiv_2211_04627.lem_totalsamples_fallback_counterexample`, which constructs a disjoint-cliques graph for every $\varepsilon \in (0, 1]$, $c \ge 0$, and $C > 0$ on which Algorithm 1's full `totalWork` strictly exceeds $C \cdot (n + (D_s / \delta) \log n)$ with probability at least $1 - 2/n^c$.

2. **Preserving edges into already-labelled vertices in Section 8.1–8.2 (`main.tex:591-607`, `arXiv:2211.04627`)**:
   The description on lines 592–594 sets $V \leftarrow L$ after labelling surviving vertices $S_{\mathrm{lab}}$ and then runs peeling on the remaining unlabelled nodes $V'$. If edges between $V'$ and $S_{\mathrm{lab}}$ are dropped when restricting to the induced subgraph $G[V']$, an unlabelled vertex whose neighbors lie in $S_{\mathrm{lab}}$ loses those incident edges and can receive a strictly smaller core estimate than its true core number, breaking Lemma 13. This is witnessed by `Papers.arxiv_2211_04627.deleted_labelled_peeling_counterexample` on `k5PlusEarGraph` ($K_5$ on $\{0,\dots,4\}$ plus vertex $5$ adjacent to $\{0,1\}$): here $S_{\mathrm{lab}} = \{0,\dots,4\}$ with $l' = 4$ satisfies all hypotheses of Lemma 13 and $c(5) = 2$, yet peeling on $G[V'] = G[\{5\}]$ assigns core number $0$. Keeping $S_{\mathrm{lab}}$ permanently pinned in $H$ (never resampling or peeling vertices in $S_{\mathrm{lab}}$, while retaining edges from $V'$ into $S_{\mathrm{lab}}$ during both the while-loop and Line 32 peeling) makes Lemma 13 hold verbatim (`Papers.arxiv_2211_04627.pinned_peeling_approx_core_numbers`), matches the remark on line 597 that unlabelled vertices can only be over-estimated before capping at $l'$, and preserves the $O(n \log n)$ and $O(\min\{m, n \log n\})$ running-time guarantees (`Papers.arxiv_2211_04627.approxKCorePMF_correct_and_nlogn`, `Papers.arxiv_2211_04627.theorem_main_kcore_decomposition`).
