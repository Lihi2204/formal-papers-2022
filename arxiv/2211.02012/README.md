# Optimal Compression for Minimizing Classification Error Probability (`arXiv:2211.02012v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Jingchao Gao, Ao Tang, and Weiyu Xu, *"Optimal Compression for Minimizing Classification Error Probability: an Information-Theoretic Approach"* (`arXiv:2211.02012v1`).

## Overview & Scope

This formalization covers all mathematical definitions, constructions, analytical theorems, optimization decompositions, and attainment properties in `Template.tex` (`arXiv:2211.02012v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Classification-aware compression model (`Model.lean`)**: Formalizes the finite-alphabet Markov cascade $Y \xrightarrow{W_{Y \to X}} X \xrightarrow{W_{X \to \tilde{X}}} \tilde{X} \xrightarrow{\delta} \hat{Y}$ (`Template.tex:332–343`, Figure 1), the induced data marginal $P(X)$ (`dataPrior`), composite channel $W_{Y \to \tilde{X}}$ (`labelToCompressedChannel`), joint distribution $P(Y, \tilde{X})$ (`labelCompressedJointPMF`), classification error probability $P_e(W_{X \to \tilde{X}}, \delta)$ (`classificationErrorProb`), asymmetric expected classification cost (`classificationExpectedCost`), MAP optimality (`IsMAPDecoder`), and minimum-cost decoding (`IsMinCostDecoder`).
- **Binary symmetric channel analytical optimality (`BinarySymmetric.lean`)**: Formalizes Section 3 (, `Template.tex:344–488`, Figure 2), deriving the exact posterior distributions $P(Y=1 \mid \tilde{X}=0)$, $P(Y=0 \mid \tilde{X}=1)$, $P(Y=0 \mid \tilde{X}=0)$, and $P(Y=1 \mid \tilde{X}=1)$ for general binary compression channels `InformationTheory.binaryAsymmetricChannel p₂ p₃`, piecewise MAP error probability formulas across $p_2 + p_3 \le 1$ and $p_2 + p_3 \ge 1$, invariance of $P_e$ under channel symmetrization $(p_2, p_3) \mapsto ((p_2+p_3)/2, (p_2+p_3)/2)$, monotonicity of mutual information via convexity in the transition channel, **Theorem 1** (`theorem_1_binary_symmetric_optimal_compression`), the explicit optimal $(P_e, I)$ tradeoff curve (`binary_optimal_tradeoff_curve`), the $p_1 = 0.3$ analytical benchmark (`binary_bsc_example_p1_three_tenths`), and the disproof, concrete witness, and repaired identity for the typographical omission at `Template.tex:386` (see `## Formalization Notes` below).
- **Convex optimization decomposition (`ConvexOptimization.lean`)**: Formalizes Section 4 (, `Template.tex:489–513`), proving that minimizing mutual information $I(X; \tilde{X})$ subject to MAP error probability $P_e^{\mathrm{MAP}}(W) \le \epsilon$ (or asymmetric expected classification cost $\le \epsilon$) decomposes into $|\mathcal{Y}|^{|\tilde{\mathcal{X}}|} = m^l$ convex subproblems indexed by fixed decision rules $\delta : \tilde{\mathcal{X}} \to \mathcal{Y}$, each minimizing a convex objective over a convex feasible set (`channelMix_mem_decoderErrorFeasibleChannels`, `channelMutualInfo_convex_on_decoderSubproblem`, `channelMutualInfo_convex_on_decoderCostSubproblem`), with the finite minimum across decoders attaining the exact global infimum (`exists_decoder_achieving_optimalCompressionInfo`, `exists_decoder_achieving_optimalCostCompressionInfo`), plus non-vacuity verification on the Section 5 multi-label setups (`multilabel_fin3_fin2_nonempty`, `multilabel_fin3_fin4_fin3_asymmetric_nonempty`, `multilabel_fin3_fin2_asymmetric_nonempty`).
- **Compactness, attainment, non-convexity, and binary-to-general bridge (`Attainment.lean`)**: Proves compactness of the transition-channel simplex and closed feasible sets, establishing attainment (`min` vs `sInf`) of optimal compression channels over both fixed-decoder convex subproblems and global feasible sets (`exists_optimal_channel_decoderSubproblem`, `exists_optimal_channel_globalError`, `exists_optimal_channel_decoderCostSubproblem`, `exists_optimal_channel_globalCost`), proves non-convexity of the global feasible sets (`globalErrorFeasibleChannels_not_convex`, `globalCostFeasibleChannels_not_convex`, `Template.tex:495`), and bridges Section 3 Theorem 1 directly to Section 4's `optimalCompressionInfo` (`optimalCompressionInfo_binary_eq`).

The numerical grid-search simulation figures in Section 5 (`untitled.png`, `general_cost_1_2_100_grid.png`, `OurApproachverIB.png`) are empirical plots rather than mathematical theorem statements and are outside the theorem scope.

## Formalization Notes

1. **Typographical omission in posterior identity (`Template.tex:386`, `arXiv:2211.02012v1`)**:
   - **Compiled statement**: In the proof of Theorem 1 (Section 3, , line 386), immediately after $\mathrm{P}(Y=0 \mid \tilde{X}=0) = 1 - \mathrm{P}(Y=1 \mid \tilde{X}=0)$, the paper prints
     $$\mathrm{P}(Y=1 \mid \tilde{X}=1) = \mathrm{P}(Y=0 \mid \tilde{X}=1),$$
     omitting the complement `1 -`.
   - **Formal disproof and counterexample**: Under all standing hypotheses of Section 3 ($0 \le p_1 < 1/2$, $0 \le p_2, p_3 \le 1$, uniform binary label prior), whenever $p_2 + p_3 \neq 1$, we have $1 + p_2 - p_3 \neq 0$ and $\mathrm{P}(Y=1 \mid \tilde{X}=1) \neq \mathrm{P}(Y=0 \mid \tilde{X}=1)$. Formalized under standard Lean axioms in `Papers.arxiv_2211_02012.binaryPosterior_true_given_true_ne_false_given_true`, with concrete witness `Papers.arxiv_2211_02012.binaryPosterior_true_given_true_counterexample` at $p_1 = 3/10$, $p_2 = 1/5$, $p_3 = 1/5$ yielding $\mathrm{P}(Y=1 \mid \tilde{X}=1) = 31/50 \neq 19/50 = \mathrm{P}(Y=0 \mid \tilde{X}=1)$.
   - **Sharp repair and downstream preservation**: The corrected identity is
     $$\mathrm{P}(Y=1 \mid \tilde{X}=1) = 1 - \mathrm{P}(Y=0 \mid \tilde{X}=1)$$
     (when $1 + p_2 - p_3 \neq 0$), proved in `Papers.arxiv_2211_02012.binaryPosterior_true_given_true`. With this correction, the strict posterior dominance inequalities (`Template.tex:388`, `Papers.arxiv_2211_02012.binaryPosterior_gt_of_sum_lt_one`) and all downstream results including Theorem 1 hold as stated.

## Module Map

| Module | Source Section | Summary |
| :--- | :--- | :--- |
| `Papers.arxiv_2211_02012` (`Papers/arxiv_2211_02012.lean`) | All | Root module importing all formalization components. |
| `Papers.arxiv_2211_02012.Model` (`Papers/arxiv_2211_02012/Model.lean`) | Section 2, Section 4 | Markov cascade distributions, classification error probability, expected cost, MAP and minimum-cost decoders. |
| `Papers.arxiv_2211_02012.BinarySymmetric` (`Papers/arxiv_2211_02012/BinarySymmetric.lean`) | Section 3, Section 5 (Fig. 3) | Posterior formulas, disproof and sharp repair for `Template.tex:386`, symmetrization argument, Theorem 1, and optimal binary tradeoff curve. |
| `Papers.arxiv_2211_02012.ConvexOptimization` (`Papers/arxiv_2211_02012/ConvexOptimization.lean`) | Section 4, Section 5 | Convexity of fixed-decoder subproblems, exact global-to-local union decomposition for error probability and asymmetric costs, and Section 5 non-vacuity witnesses. |
| `Papers.arxiv_2211_02012.Attainment` (`Papers/arxiv_2211_02012/Attainment.lean`) | Section 3, Section 4 | Compactness and attainment of optimal compression channels, global non-convexity, and direct bridge between Theorem 1 and `optimalCompressionInfo`. |

## Source & Attribution

- **Title**: *Optimal Compression for Minimizing Classification Error Probability: an Information-Theoretic Approach*
- **Author(s)**: Jingchao Gao, Ao Tang, Weiyu Xu
- **Copyright**: Copyright © 2022 Jingchao Gao, Ao Tang, Weiyu Xu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2211.02012 (`arXiv:2211.02012v1`); arXiv eess.SP (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
