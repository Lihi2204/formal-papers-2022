# PAGE: Prototype-Based Model-Level Explanations for Graph Neural Networks

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Yong-Min Shin, Sun-Woo Kim, and Won-Yong Shin, *"PAGE: Prototype-Based Model-Level Explanations for Graph Neural Networks"* (`arXiv:2210.17159`, revised 2024-03-19, compiled source `main_ieee.tex`).

## Formalization Notes

All formalized theorems, propositions, definitions, and worked examples in `main_ieee.tex` (`arXiv:2210.17159`, revised 2024-03-19, up to `\end{document}` at line 1229) hold mathematically as stated when minor typographical or notational conventions are resolved per standard intent (for instance, in Section 4.1.1 at line 486, the prose describes sorting embeddings by Mahalanobis distance in "descending order" immediately before selecting the `k` closest embeddings to the centroid, which `selectKNNClosest` formalizes cleanly via ascending distance; and in Section 4.2.1 Remark 2 at line 571, the text mentions comparing with the average of inner products between each vector and the arithmetic mean while noting `O(k²)` pairwise comparisons, matching the explicit `s_AM` pairwise-average formula evaluated in Section 5.4.6). No compiled claim requires a mathematical correction or falsifying counterexample.

## Source & Attribution

- **Title**: *PAGE: Prototype-Based Model-Level Explanations for Graph Neural Networks*
- **Author(s)**: Yong-Min Shin, Sun-Woo Kim, Won-Yong Shin
- **Copyright**: Copyright © 2022 Yong-Min Shin, Sun-Woo Kim, Won-Yong Shin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2210.17159 (`arXiv:2210.17159v2`, submitted 2022-10-31, revised 2024-03-19); arXiv cs.LG
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All theorems, propositions, definitions, worked examples, and concrete witnesses across `Papers.arxiv_2210_17159` and the supporting `PaperLib` modules (`PaperLib.Combinatorics.SimpleGraph.WeisfeilerLehman` and `PaperLib.NumericalAnalysis.NeuralNetwork.MessagePassing`) are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no custom axioms or external `megatheorem`s.

This formalization covers all mathematical definitions, algorithmic invariants, evaluation-metric properties, operation-count complexity envelopes, and theoretical statements in Sections 3–5 (Theorem 1, Corollary 2, Definition 1 with Remarks 2–3 and Example 2, and Definitions 2–3), together with concrete graph-model witnesses. Section 5 also reports empirical benchmarks on six datasets (BA-house, BA-grid, Benzene, MUTAG, Solubility, MNIST-sp) and Graph-SST2.

## Module Map

- [`Papers/arxiv_2210_17159.lean`](Papers/arxiv_2210_17159/): umbrella module re-exporting `.Algorithm`, `.Evaluation`, and `.Theory`.
- [`Papers/arxiv_2210_17159/Algorithm.lean`](Papers/arxiv_2210_17159/Algorithm.lean):
  - Phase 1 GMM density built on `TauCeti.Probability.multivariateGaussianPDFReal` and `ProbabilityTheory.mixtureDensity` (`gmmMixtureDensity_eq_tauCeti` matching `TauCeti.Probability.multivariateGaussianMixturePDFReal` on `StdSimplex ℝ≥0`), E-step responsibilities via `ProbabilityTheory.normalizeWeights` summing to `1`, M-step updates (`gmmWeightUpdate`, `gmmMeanUpdate`, `gmmCovUpdate` with `gmmCovUpdate_posSemidef`), iterative EM loop (`GMMParams`, `gmmEMStep`, `runGMMEM`), argmax cluster assignment (`IsAssignedCluster`, `gmmAssignCluster`), and `selectKNNClosest` over `ProbabilityTheory.mahalanobisDist`.
  - Phase 2 prototype scoring function `prototypeScore` (`k = 2` Euclidean dot product, permutation invariance, nonnegativity, exact multiplication counts `prototypeScoreMulCount_lt_pairwise` vs. `pairwiseInnerProdMulCount`), matching tensor normalization (`sliceSoftmax`, `sliceSigmoidAvg`, `normMatchingTensor` bounds in `(0, 1)`), feature-coincidence masking (`maskedMatchingTensor`), iterative neighbor-tuple search (`runSearchSession`), connectedness (`inducedSubgraph_connected_of_isChain`, `runSearchSession_connected`), prototype retrieval (`retrieveSessionCandidate`, `selectBestPrototype`), and exact verification of Example 2 (`example_mainiteration_candidates`).
- [`Papers/arxiv_2210_17159/Evaluation.lean`](Papers/arxiv_2210_17159/Evaluation.lean):
  - Quantitative metrics (`explanationAccuracy` and Jaccard equivalence, `explanationDensity` `< 1 / 2` bound, `explanationConsistency` wrapping `ProbabilityTheory.unbiasedSampleStdDev` with zero-variance characterization and `≤ 1 / √2` bound, `explanationFaithfulness` via `ProbabilityTheory.kendallUStat` with `|τ| ≤ 1` and comonotone attainment).
  - Instance-level attribution concentration `concentrationScore` in `[0, 1]`, `relativeTrainingGain`, alternative pairwise scores `arithMeanPairwiseScore` and `geomMeanPairwiseScore` (AM-GM inequality), and Phase 1 / Phase 2 complexity envelopes (`phase1_ops_le_bound`, `phase2_evalCount_le`, `phase2_sortOps_le_bound`, `total_ops_le_bound`).
- [`Papers/arxiv_2210_17159/Theory.lean`](Papers/arxiv_2210_17159/Theory.lean):
  - Attributed graph model (`AttributedGraph`), `P`-layer MPNN graph classifier (`gnnLayerDim`, `GNNGraphModel` sharing a single `classLogits` head across `classProb`, `predict`, and `subgraphProb`, plus `sumGraphEmbed`/`avgGraphEmbed`), training dataset (`GNNDataset`), and the composed pipeline (`phase1GMMParams` running `runGMMEM`, `gmmClusterMemberIndices` via `gmmAssignCluster`, `pageClusterPhase1`, `phase1SelectedIndex`, `pageClusterPhase2`, `pageExplainClass`, `pageExplainClass_connected`).
  - Theorem 1 (`morris_gnn_wl_equivalence`, `morris_relu_gnn_wl_equivalence`) proved from `PaperLib.NumericalAnalysis.NeuralNetwork.MessagePassing` under standard Lean axioms, Corollary 2 (`graph_embedding_eq_of_wl_feature_eq`, `sum_avg_graphEmbed_eq_of_wl_feature_eq`, `gnn_wl_sum_avg_readout_eq`), and concrete non-vacuity witnesses (`attributedGraph_wl_joint_witness`, `page_pipeline_nonvacuity_witness`).
- Shared reusable library extensions (proved under standard Lean axioms):
  - `PaperLib.Combinatorics.SimpleGraph.WeisfeilerLehman`: canonical `p`-round 1-WL color refinement, color-count histograms, abstract injective-hash uniqueness (`IsWLColoring.eq_iff_wlColor_eq`), isomorphism invariance, and `C₆` vs. `K₃ ⊔ K₃` witness.
  - `PaperLib.NumericalAnalysis.NeuralNetwork.MessagePassing`: general `MPNN` architecture, sum/average readouts, finite-set exact depth-2 ReLU ANN interpolation, base-`B` multiset uniqueness, constructive 1-WL expressive-power equivalence (Morris et al., 2019, Theorem 1), and histogram readout invariance.
