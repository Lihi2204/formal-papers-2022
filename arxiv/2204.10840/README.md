# Probabilistic Methods in the Study of Topological Indices on Random Spider Trees (`arXiv:2204.10840`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Saylé C. Sigarreta, Saylí M. Sigarreta, and Hugo Cruz-Suárez, *"Probabilistic Methods in the Study of Topological Indices on Random Spider Trees"*, `arXiv:2204.10840`.

## Source & Attribution

- **Title**: *Probabilistic Methods in the Study of Topological Indices on Random Spider Trees*
- **Author(s)**: Saylé C. Sigarreta, Saylí M. Sigarreta, Hugo Cruz-Suárez
- **Copyright**: Copyright © 2022 Saylé C. Sigarreta, Saylí M. Sigarreta, Hugo Cruz-Suárez (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2204.10840v1 (`arXiv:2204.10840v1`, submitted 2022-04-22); arXiv math.PR (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

- [`Papers/arxiv_2204_10840.lean`](Papers/arxiv_2204_10840/): Root umbrella importing all five modules below under the `Papers.arxiv_2204_10840` namespace.
- [`Papers/arxiv_2204_10840/Defs.lean`](Papers/arxiv_2204_10840/Defs.lean): Finite spider tree leg configurations (`SpiderLegConfig` on `SimpleGraph.spiderGraph`), degree-based graph topological indices (`generalizedDegreeIndex`, `generalizedZagrebIndex`, `gordonScantleburyIndex`, `plattIndex`, `degreeGiniIndex`, `degreeHooverIndex`), closed-form evaluations on spider trees, preferential attachment transition weights (`preferential_centroid_prob`, `preferential_leaf_prob`), and the random spider tree leaf process (`IsRSTLeafProcess`, canonical product-Bernoulli space `(rstMeasure p, rstLeafCount)`, and explicit configurations `rstConfig`).
- [`Papers/arxiv_2204_10840/Leaves.lean`](Papers/arxiv_2204_10840/Leaves.lean): Exact mean, variance, moment generating function, and central limit theorem for the leaf count $L_n$ (`rst_mean_leaves`, `rst_variance_leaves`, `rst_mgf_leaves`, `rst_clt_leaves_cdf`), general topological index expectation and variance (`rst_general_index_mean`, `rst_general_index_variance`), affine moment generating function (`rst_affine_mgf`), and dominated $L^r$ and Slutsky CDF convergence bridges.
- [`Papers/arxiv_2204_10840/GeneralizedZagreb.lean`](Papers/arxiv_2204_10840/GeneralizedZagreb.lean): Iterated derivative chain rule via Stirling numbers of the second kind (`mgf_iteratedDeriv_chain`, `mgf_iteratedDeriv_zero`), asymptotic moment expansion (`mgf_iteratedDeriv_zero_asymptotic`), first two moments and variance asymptotics for the generalized Zagreb index $Z_n^g$, convergence in probability (`generalizedZagreb_tendstoInMeasure`), and $L^r$ convergence (`generalizedZagreb_tendsto_Lp`).
- [`Papers/arxiv_2204_10840/ZagrebAndForgotten.lean`](Papers/arxiv_2204_10840/ZagrebAndForgotten.lean): Exact means, variances, central limit theorems, and $L^r$ limits for the Zagreb index $Z_n$, Gordon–Scantlebury index $S_n$, and Platt index $P_n$, as well as exact mean, variance, and $L^r$ convergence for the Forgotten topological index $F_n$.
- [`Papers/arxiv_2204_10840/GiniAndHoover.lean`](Papers/arxiv_2204_10840/GiniAndHoover.lean): Exact mean, variance, mean limit, convergence in probability, and $L^r$ convergence for the degree-based Gini index $G_n$, together with the closed-form leaf expression, mean, variance, $L^r$ convergence, and preferential attachment ($p = 1/2$) specialization for the degree-based Hoover index $H_n$.

## Formalization Notes

All 17 propositions, theorems, and corollaries of `arXiv:2204.10840v1` (Propositions 1–9, Theorems 1–3, and Corollaries 1–5), together with the supporting exact polynomial moments and variances, are formalized faithfully with zero `sorry`s and depend only on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). There are no material mathematical divergences from the source paper.

- **Convergence in distribution**: In Proposition 1(3) (`rst_clt_leaves_cdf`), Proposition 5(1) (`zagreb_clt_cdf`), Proposition 6(1) (`gordonScantlebury_clt_cdf`), and Proposition 7(1) (`platt_clt_cdf`), convergence in distribution to $N(0, 1)$ is expressed as pointwise convergence of cumulative distribution functions to `cdf (gaussianReal 0 1)` at every $x \in \mathbb{R}$, which is equivalent to weak convergence since the standard Gaussian CDF is continuous everywhere.
- **Zagreb CLT proof technique**: For Proposition 5(1) (`zagreb_clt_cdf`), asymptotic normality is derived directly from `rst_clt_leaves_cdf` via a quadratic Slutsky perturbation (`tendsto_cdf_gaussian_of_affine_perturbation`) rather than via a non-central $\chi^2$ normal approximation, proving the exact theorem statement for every $k \in \mathbb{R}$.
- **Preferential attachment model**: Following Section 2.2, Corollary 5 (`hoover_preferential_tendsto_Lp`, `hoover_preferential_mean_tendsto`, and `hoover_preferential_canonical`) specializes the random spider tree process to `preferentialParam` ($p = 1/2$), supported by `preferential_centroid_prob` and `preferential_leaf_prob`.
- **Source notation alignment**: In Section 3.2 (Degree-based Gini Index), `degreeGiniIndex` formalizes the unordered vertex-pair difference sum $\sum_{u, v \in V} |\deg_u - \deg_v|$ matching the paper's evaluated identity (`SpiderLegConfig.degreeGiniIndex_eq`), so all finite-$n$ and asymptotic theorems match verbatim.
