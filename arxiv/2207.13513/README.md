# Formalization of `arXiv:2207.13513v2` (*Learning with Combinatorial Optimization Layers: a Probabilistic Approach*)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record two statement discrepancies in the compiled source `inferopt_paper_v2.tex` (`arXiv:2207.13513v2`, *Learning with Combinatorial Optimization Layers: a Probabilistic Approach*, by Guillaume Dalle, Léo Baty, Louis Bouvier, and Axel Parmentier), along with compiling Lean 4 counterexamples to the printed statements and formalized amended versions.

### 1. Proposition 3.5 (`prop:inexact_oracles`, lines 868–878) vs. Appendix A.3 (lines 1441–1467)

- **Compiled location**: `inferopt_paper_v2.tex`, Proposition  (lines 868–878) and proof  (lines 1455–1466).
- **Note**: The displayed statement of Proposition 3.5 writes the squared spectral norm $\lVert J_\theta \widehat{g}_\varepsilon^+(\theta) - J_\theta \widehat{f}_\varepsilon^+(\theta) \rVert^2$ bounded on the right-hand side by the unsquared expression $\frac{\sqrt{d}}{\varepsilon} \lVert g - f \rVert_\infty$, and analogously writes
  $$\left\lVert J_\theta \widehat{g}_\varepsilon^\odot(\theta) - J_\theta \widehat{f}_\varepsilon^\odot(\theta) \right\rVert^2 \leq \frac{\sqrt{d}}{\varepsilon \min_i \lvert \theta_i \rvert} \lVert g - f \rVert_\infty.$$
  However, Appendix A.3 derives the dimensionally homogeneous squared inequalities:
  $$\left\lVert J_\theta \widehat{g}_\varepsilon^+(\theta) - J_\theta \widehat{f}_\varepsilon^+(\theta) \right\rVert^2 \leq \frac{d}{\varepsilon^2} \lVert g - f \rVert_\infty^2, \qquad \left\lVert J_\theta \widehat{g}_\varepsilon^\odot(\theta) - J_\theta \widehat{f}_\varepsilon^\odot(\theta) \right\rVert^2 \leq \frac{d}{\varepsilon^2 \min_i \lvert \theta_i \rvert^2} \lVert g - f \rVert_\infty^2$$
  (equivalently, taking square roots yields the unsquared spectral norm $\lVert J_\theta \widehat{g} - J_\theta \widehat{f} \rVert$ bounded by the printed right-hand sides).
- **Counterexamples**: [`inexact_oracles_additive_printed_counterexample`](Papers/arxiv_2207_13513/InexactOracles.lean) and [`inexact_oracles_multiplicative_printed_counterexample`](Papers/arxiv_2207_13513/InexactOracles.lean) construct the two-vertex simplex $\mathcal{V} = \{\mathrm{e}_1, \mathrm{e}_2\} \subset \mathbb{R}^2$, an exact oracle $f$, the vertex-flipping inexact oracle $g$, $\theta = (1, 1)$, and $\varepsilon = 1/10$ (where the printed right-hand side equals $20$), and prove $\lVert J_\theta \widehat{g} - J_\theta \widehat{f} \rVert^2 > 20$ in both the additive and multiplicative settings.
- **Formalized repairs**: [`InexactOracles.lean`](Papers/arxiv_2207_13513/InexactOracles.lean) proves both the unsquared bounds ([`norm_fderiv_perturbedAdditiveLayer_sub_le`](Papers/arxiv_2207_13513/InexactOracles.lean), [`norm_fderiv_perturbedMultiplicativeLayer_sub_le`](Papers/arxiv_2207_13513/InexactOracles.lean)) and the squared bounds matching Appendix A.3 ([`norm_sq_fderiv_perturbedAdditiveLayer_sub_le`](Papers/arxiv_2207_13513/InexactOracles.lean), [`norm_sq_fderiv_perturbedMultiplicativeLayer_sub_le`](Papers/arxiv_2207_13513/InexactOracles.lean)).

### 2. Proposition 3.3 (`prop:multiplicative_perturbation`, lines 763, 1391) and Remark 4.2 (line 1010) — Column- vs. Row-Scaling Notation

- **Compiled location**: `inferopt_paper_v2.tex`, Proposition  (line 763), Appendix A.2 (line 1391), and Section 4.2 Remark (line 1010).
- **Note**: The Jacobian displays write $\frac{1}{\varepsilon \theta} \odot \mathbb{E}[f(\theta \odot e^{\varepsilon Z - \varepsilon^2 \mathbf{1}/2}) Z^\top]$ (and $\frac{1}{\varepsilon \theta} \odot \mathbb{E}[(c \circ f)(\theta \odot e^{\varepsilon Z - \varepsilon^2 \mathbf{1}/2}) Z^\top]$), placing the vector factor $(\varepsilon \theta)^{-1}$ to the left of the rank-one outer product $f(\cdot) Z^\top$. Because differentiation with respect to $\theta_j$ scales the $j$-th coordinate of $Z$ (the column index of the Jacobian $J_\theta \widehat{f}_\varepsilon^\odot(\theta)_{ij} = \partial_{\theta_j} \widehat{f}_\varepsilon^\odot(\theta)_i$), the exact Jacobian is the right column-scaled matrix
  $$J_\theta \widehat{f}_\varepsilon^\odot(\theta) = \mathbb{E}\!\left[f\!\left(\theta \odot e^{\varepsilon Z - \varepsilon^2 \mathbf{1}/2}\right) \left(\frac{1}{\varepsilon \theta} \odot Z\right)^\top\right] = \mathbb{E}\!\left[f\!\left(\theta \odot e^{\varepsilon Z - \varepsilon^2 \mathbf{1}/2}\right) Z^\top\right] \mathrm{diag}\!\left(\frac{1}{\varepsilon \theta}\right),$$
  rather than left row-scaling $\mathrm{diag}((\varepsilon \theta)^{-1}) \mathbb{E}[f(\cdots) Z^\top]$.
- **Counterexample**: [`multiplicative_jacobian_left_row_scaling_counterexample`](Papers/arxiv_2207_13513/MultiplicativePerturbation.lean) exhibits $\mathcal{V} = \{\mathrm{e}_1, \mathrm{e}_2\} \subset \mathbb{R}^2$, an exact oracle $f$, $\theta = (1, 2)$, and $\varepsilon = 1$, proving $\mathrm{diag}((\varepsilon \theta)^{-1}) \mathbb{E}[f(\tilde{\theta}) Z^\top] \neq J_\theta \widehat{f}_1^\odot(\theta)$.
- **Formalized repairs**: [`hasFDerivAt_perturbedMultiplicativeLayer`](Papers/arxiv_2207_13513/MultiplicativePerturbation.lean) and [`fderiv_perturbedMultiplicativeLayer_eq_comp_diagCLM`](Papers/arxiv_2207_13513/MultiplicativePerturbation.lean) (and [`hasFDerivAt_perturbedMultiplicativePushforward`](Papers/arxiv_2207_13513/ExperienceLearning.lean) / [`fderiv_perturbedMultiplicativePushforward_eq_comp_diagCLM`](Papers/arxiv_2207_13513/ExperienceLearning.lean) for Remark 4.2) prove the exact right column-scaled Jacobian formulas.

## Source & Attribution

- **Title**: *Learning with Combinatorial Optimization Layers: a Probabilistic Approach*
- **Author(s)**: Guillaume Dalle, Léo Baty, Louis Bouvier, Axel Parmentier
- **Copyright**: Copyright © 2022 Guillaume Dalle, Léo Baty, Louis Bouvier, Axel Parmentier (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2207.13513 (`arXiv:2207.13513v2`); arXiv stat.ML (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all mathematical definitions, structural characterizations, propositions (Propositions 3.1, 3.2, 3.3, 3.4, 3.5, 4.1, and 5.1), specialized loss properties, and finite-dimensional polytope witnesses in `inferopt_paper_v2.tex` (`arXiv:2207.13513v2`, Sections 1–5 and Appendix A). All declarations live in `namespace Papers.arxiv_2207_13513` and are proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), without additional axioms.

- **Non-theorem experimental & Julia software sections**: Section 6 (Applications, `\subfile`s `applications/warcraft/warcraft.tex`, `applications/approx.tex`, `applications/vsp/main/vsp.tex`, `applications/scheduling/scheduling.tex`, and `applications/spanning_tree/main/spanning_tree.tex`), Appendix B (`More details on applications`, `\subfile`s `applications/vsp/appendix/vsp_appendix.tex` and `applications/spanning_tree/appendix/spanning_tree_appendix.tex`), and the 14 Julia code snippets in `code/*.jl` describe `InferOpt.jl` syntax, ML architectures, heuristics, and empirical benchmarks with zero mathematical theorems or proofs, and therefore have no formal claims to prove.
- **Verified statement discrepancies**: Two minor notation/exponent discrepancies between proposition statements and derivations in `arXiv:2207.13513v2` are documented with compiling Lean counterexamples and amended formulations in `## Formalization Notes`.

## Module Map

| Module | Contents |
|:--- |:--- |
| [`Papers/arxiv_2207_13513.lean`](Papers/arxiv_2207_13513/) | Public root module re-exporting all submodules |
| [`Defs.lean`](Papers/arxiv_2207_13513/Defs.lean) | Euclidean operators (`hadamard`, `invScaledVec`, paired with `Optimization.diagCLM`, `Optimization.rankOneCLM`, and `InnerProductSpace.rankOne`), exact linear maximization oracles (`IsMaxOracle`, `canonicalMaxOracle`), probabilistic and regularized CO layers (`Finset.IsSimplexWeightOn`, `Convex.effectiveDomain`), additive and multiplicative perturbation layers |
| [`SimplexAndRegularization.lean`](Papers/arxiv_2207_13513/SimplexAndRegularization.lean) | Unit simplex (`Optimization.stdSimplex` / `Convexity.StdSimplex`), Boltzmann distribution and `softmaxVec` (`Finset.softmax`), negative Shannon entropy regularization (via `VariationalAnalysis.extendedIndicatorCost`) and log-sum-exp Fenchel conjugate, square-polytope non-uniqueness witness |
| [`SparseMAPProjection.lean`](Papers/arxiv_2207_13513/SparseMAPProjection.lean) | SparseMAP quadratic regularizer `halfSqNormOmega` (via `VariationalAnalysis.extendedIndicatorCost`), $\Delta^d$ identification with `Optimization.projSimplex`, active-set piecewise Jacobians (`Optimization.simplexPieceJacobian`, `Optimization.hsJacobianSimplex`, `VariationalAnalysis.clarkeJacobian`) and strong semismoothness, Blondel et al. (2022, App. C) simplex projected-gradient fixed-point characterization (`Optimization.eq_projSimplex_iff`) |
| [`FrankWolfeAndSparseMAP.lean`](Papers/arxiv_2207_13513/FrankWolfeAndSparseMAP.lean) | §3.3.3 Frank–Wolfe iterates and sparse vertex weights (`frankWolfeIterate`, `frankWolfeProb`), equivalence with `Optimization.IsLinearMinOracle` and `TauCeti.IsFrankWolfeSeqOn`, $\le k + 1$ sparsity, Jaggi $O(1/k)$ suboptimality (`TauCeti.sub_le_of_isFrankWolfeSeqOn`), exact line-search monotonicity (`Optimization.IsExactLineSearchFW`), sparse Jacobian reduction (eq. `(821)`), and joint $\Delta^2$ witness |
| [`AdditivePerturbation.lean`](Papers/arxiv_2207_13513/AdditivePerturbation.lean) | Gaussian shift differentiation, Proposition 3.1, Fenchel conjugate regularizer $\Omega_\varepsilon^+$ and Proposition 3.2, oracle tie-breaking invariance |
| [`MultiplicativePerturbation.lean`](Papers/arxiv_2207_13513/MultiplicativePerturbation.lean) | Log-normal perturbation properties, signed log-parameterization derivatives (Proposition 3.3 + left row-scaling counterexample), $\Omega_\varepsilon^\odot$ (Proposition 3.4 + non-inclusion witness), perturbed Fenchel–Young subgradients |
| [`InexactOracles.lean`](Papers/arxiv_2207_13513/InexactOracles.lean) | Gaussian second moment, sharp squared/unsquared spectral-norm Jacobian bounds for inexact CO oracles (amended Proposition 3.5), counterexamples to printed inequalities |
| [`ExperienceLearning.lean`](Papers/arxiv_2207_13513/ExperienceLearning.lean) | True and expected regrets, vertex decompositions, affine coincidence and convex Jensen bounds, Proposition 4.1 regret gradients with zero-mean baselines, Remark 4.2 vector-valued pushforward Jacobians, sparse Frank–Wolfe regret gradient (eq. `(1000)`) and pushforward Jacobian (eq. `(1012)`), joint witness |
| [`ImitationLosses.lean`](Papers/arxiv_2207_13513/ImitationLosses.lean) | Generic imitation loss, Proposition 5.1 (convexity and Danskin subgradients), S-SVM (via `VariationalAnalysis.charIndicator`), SPO+, Fenchel–Young losses (via `VariationalAnalysis.fenchelYoungGap`), base-loss upper bound, four-edge diamond shortest-path polytope witness |

## Correspondence with `inferopt_paper_v2.tex`

| Paper Item | Location (`inferopt_paper_v2.tex`) | Primary Lean Declarations |
|:--- |:--- |:--- |
| CO oracle & convex hull | §1.2, §1.5 (`eq:co_oracle`, `eq:conv`) | `IsMaxOracle`, `canonicalMaxOracle`, `sSup_inner_convexHull_eq_linMaxObj`, `convexHull_eq_setOf_expectation` |
| Probabilistic CO layer & Jacobian | §3.1 (`eq:probabilistic_co_layer`, `eq:probabilistic_co_layer_jacobian`) | `Finset.IsSimplexWeightOn`, `probLayerExpectation`, `hasFDerivAt_probLayerExpectation` |
| Unit simplex, softmax & Shannon entropy | §3.1–3.2 | `convexHull_basisVertices_eq_stdSimplex`, `existsUnique_simplexWeight_basisVertices`, `probLayerExpectation_boltzmannProb`, `isUniqueRegularizedMaximizer_negShannonEntropyOmega`, `fenchelConjugate_negShannonEntropyOmega`, `non_unique_simplexWeight_square_witness` |
| Regularized CO layer | §3.2 (`eq:regularized_co_layer`) | `regularizedObj`, `IsRegularizedMaximizer`, `IsUniqueRegularizedMaximizer` |
| Additive perturbation & Prop 3.1 | §3.3.1, App. A.1 (`prop:additive_perturbation`) | `hasGradientAt_perturbedAdditiveProb`, `hasFDerivAt_perturbedAdditiveLayer`, `perturbedAdditiveLayer_eq_of_isMaxOracle` |
| Conjugate regularizer $\Omega_\varepsilon^+$ & Prop 3.2 | §3.3.1, App. A.1 (`prop:additive_perturbation_omega`) | `convex_epigraph_perturbedAdditiveOmega`, `effectiveDomain_perturbedAdditiveOmega_eq_convexHull`, `hasGradientAt_perturbedAdditiveMaxObj`, `isUniqueMaximizer_convexHull_perturbedAdditiveLayer` |
| Multiplicative perturbation & Prop 3.3 | §3.3.2, App. A.2 (`prop:multiplicative_perturbation`) | `integral_multPerturb`, `hasGradientAt_perturbedMultiplicativeProb`, `fderiv_perturbedMultiplicativeLayer_eq_comp_diagCLM`, `multiplicative_jacobian_left_row_scaling_counterexample` |
| Conjugate regularizer $\Omega_\varepsilon^\odot$ & Prop 3.4 | §3.3.2, App. A.2 (`prop:multiplicative_perturbation_omega`) | `convex_epigraph_perturbedMultiplicativeOmega`, `isRegularizedMaximizer_perturbedMultiplicativeScaled`, `hasGradientAt_perturbedMultiplicativeMaxObj`, `isUniqueRegularizedMaximizer_perturbedMultiplicativeScaled`, `exists_effectiveDomain_perturbedMultiplicativeOmega_not_subset_convexHull` |
| Frank–Wolfe, Blondel App. C & SparseMAP | §3.3.3 (`sec:frank_wolfe`), eq. `(821)` | `halfSqNormOmega`, `isRegularizedMaximizer_halfSqNormOmega_basisVertices_iff`, `isStronglySemismooth_projSimplex_sparseMAP`, `isMinOn_stdSimplex_iff_eq_projSimplex`, `isRegularizedMaximizer_iff_eq_projSimplex_simplexExpectationMap`, `isFrankWolfeSeqOn_frankWolfeIterate`, `frankWolfeIterate_suboptimality_le_of_hasLipschitzGrad`, `antitone_exactLineSearchFW_regularized`, `card_support_frankWolfeProb_le`, `hasFDerivAt_probLayerExpectation_frankWolfeWeightsParam` |
| Inexact CO oracles & Prop 3.5 | §3.4, App. A.3 (`prop:inexact_oracles`) | `norm_fderiv_perturbedAdditiveLayer_sub_le`, `norm_sq_fderiv_perturbedAdditiveLayer_sub_le`, `norm_fderiv_perturbedMultiplicativeLayer_sub_le`, `norm_sq_fderiv_perturbedMultiplicativeLayer_sub_le`, `inexact_oracles_additive_printed_counterexample`, `inexact_oracles_multiplicative_printed_counterexample` |
| Expected regret, Jensen, Prop 4.1 & Remark 4.2 | §4 (`eq:regret`, `eq:expected_regret`, `prop:perturbation_regret_gradient`), eqs. `(1000)`, `(1012)` | `expectedRegret_eq_eval_probLayerExpectation`, `eval_probLayerExpectation_le_expectedRegret`, `hasGradientAt_perturbedAdditiveRegret`, `gradient_perturbedAdditiveRegret_sub_baseline`, `hasGradientAt_perturbedMultiplicativeRegret`, `gradient_perturbedMultiplicativeRegret_sub_baseline`, `hasGradientAt_expectedRegret_frankWolfeWeightsParam`, `hasFDerivAt_perturbedAdditivePushforward`, `hasFDerivAt_perturbedMultiplicativePushforward`, `hasFDerivAt_probPushforward_frankWolfeWeightsParam` |
| Generic imitation loss & Prop 5.1 | §5.1 (`eq:loss_aux`, `eq:loss_decomposition`, `prop:properties_loss_imitation`) | `genericImitationLoss`, `convex_epigraph_genericImitationLoss`, `convexOn_genericImitationLossReal`, `mem_subdifferential_genericImitationLoss`, `baseLoss_le_genericImitationLossReal` |
| S-SVM, SPO+ & Fenchel–Young losses | §5.2 (`sec:ssvm`, `sec:spo`, `sec:fyl`) | `coe_ssvmLoss_eq_genericImitationLoss`, `mem_subdifferential_ssvmLoss`, `spoPlusLoss_eq_ssvmLoss`, `mem_subdifferential_spoPlusLoss`, `fenchelYoungLoss_eq_genericImitationLoss`, `mem_subdifferential_fenchelYoungLoss`, `mem_subdifferential_fenchelYoungLoss_perturbedAdditiveOmega`, `mem_subdifferential_fenchelYoungLoss_perturbedMultiplicativeOmega`, `diamondShortestPath_joint_witness` |

## Verification

```bash
lake build
lake exe axioms --module 'Papers.arxiv_2207_13513'
```
