# Enabling Imitation-Based Cooperation in Dynamic Social Networks (`arXiv:2202.03972v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record statement and algebraic discrepancies encountered while formalizing the
compiled LaTeX source `main.tex` (`arXiv:2202.03972v1`), together
with the amended statements and machine-checked counterexamples in
`namespace Papers.arxiv_2202_03972`.

### 1. Conditional Cooperation Second-Order Taylor Term (`main.tex:290`)

- **Source statement (`arXiv:2202.03972v1`, Section 4, `main.tex:289-291`)**: In the second-order
  Taylor approximation of $\sigma_i(A, \bm{s}) = \frac{\sum_j a_{ij} s_j}{\sum_j a_{ij}}$, the
  variance correction from $\frac{1}{2} \mathrm{Var}(a_{ij}) \frac{\partial^2 \sigma_i}{\partial a_{ij}^2}$
  is displayed as
  $$\sum_j \frac{\tilde{a}_{ij}(1 - \tilde{a}_{ij})}{(\sum_k \tilde{a}_{ik})^2}
    \left(\frac{\sum_k \tilde{a}_{ik} \tilde{s}_k}{\sum_k \tilde{a}_{ik}} - \tilde{a}_{ij}\right).$$
- **Note**: Differentiating $\sigma_i$ twice with respect to $a_{ij}$ gives
  $\frac{\partial^2 \sigma_i}{\partial a_{ij}^2} = \frac{2(\sigma_i - s_j)}{(\sum_k a_{ik})^2}$,
  so the factor inside the parentheses at $(\tilde{A}, \tilde{\bm{s}})$ is
  $\sigma_i(\tilde{A}, \tilde{\bm{s}}) - \tilde{s}_j$ rather than
  $\sigma_i(\tilde{A}, \tilde{\bm{s}}) - \tilde{a}_{ij}$.
- **Lean formalization & counterexample**: `hasDerivAt_condCoopSlice` in `UpdateRules.lean`
  proves the exact first and second partial derivatives, and
  `errata_condCoop_taylor_second_term_counterexample` exhibits a 2-vertex state in `[0, 1]` where
  the exact term is `0` while the displayed expression evaluates to `1/2`.

### 2. Pairwise Comparison Payoff-Difference Substitution (`main.tex:306, 310`, `eq:f_s-I3`)

- **Source statement (`arXiv:2202.03972v1`, Section 4, `main.tex:306` and Eq. `eq:f_s-I3`)**:
  Substituting $\pi_i = -\sum_{k \in V} L'_{ik} s_k$ into $\pi_j - \pi_i$ is written as
  $\pi_j - \pi_i = \sum_{k \in V} (b s_k - c)(a_{jk} - a_{ik})$.
- **Note**: Because $L' = c K - b A$ has diagonal degree matrix $K = \mathrm{diag}(k_i)$,
  $(K \bm{s})_i = k_i s_i = \sum_k a_{ik} s_i$ multiplies $c$ by the focal agent's own strategy
  $s_i$ rather than the neighbor's strategy $s_k$. A defector ($s_i = 0$) pays zero cooperation
  cost regardless of degree, whereas $\sum_k (b s_k - c)(a_{jk} - a_{ik}) =
  b \sum_k s_k(a_{jk} - a_{ik}) - c(k_j - k_i)$ subtracts $c k_i$ even when $s_i = 0$.
- **Lean formalization & counterexample**: `payoffVec_sub_payoffVec_eq` and
  `pairwiseCompField_graph_eq` in `UpdateRules.lean` establish the exact identity
  $\pi_j - \pi_i = b \sum_{k \in V} s_k (a_{jk} - a_{ik}) - c (k_j s_j - k_i s_i)$, and
  `errata_pairwise_payoff_diff_counterexample` verifies on $K_2$ with $(b, c) = (100, 50)$ and
  $s = (0, 1)$ that $\pi_1 - \pi_0 = -150$ while $\sum_k (b s_k - c)(a_{1k} - a_{0k}) = -100$.

### 3. `CClique` Intermediate-Time Sigmoid Exponent (`main.tex:425-428`)

- **Source statement (`arXiv:2202.03972v1`, Section 5.2, `main.tex:425-428`)**: For $N = 20$,
  $C_0 = 15$, $(b, c) = (100, 50)$, and $\beta = 1$, with cooperator payoff
  $\pi_i = 50(C_0 - 1 - d)$ and defector payoff $\pi_j = 100 C_0 d / (N - C_0)$, substituting into
  Eq. `eq:pairwise_comparison` is displayed as
  $p_{ij} = \frac{1}{1 + \exp[-200(d - 2)]}$.
- **Note**: At $N = 20$ and $C_0 = 15$, $\pi_j = 100 \cdot 15 \cdot d / 5 = 300 d$ and
  $\pi_i = 50(14 - d) = 700 - 50 d$, so $\pi_j - \pi_i = 350 d - 700 = 350(d - 2)$ (adding $-50 d$
  instead of subtracting it gives $250 d$ or $200(d - 2)$). Note that the qualitative crossover
  point $d = 2$ discussed in `main.tex:429` remains unchanged.
- **Lean formalization & counterexample**: `ccliquePayoffDiff_experiment` and
  `ccliqueFermiProb_experiment` in `CoevolutionAndProbability.lean` prove the exact formula
  $(1 + \exp[-350(d - 2)])^{-1}$ and the $d \ge 2$ threshold, while
  `errata_cclique_exponent_counterexample` checks $d = 3$.

### 4. Product of Independent Poisson Binomial Distributions (`main.tex:476-486`, `thm:PB_product`)

- **Source statement (`arXiv:2202.03972v1`, Appendix A, Proposition `thm:Bernoulli_product` and
  Proposition `thm:PB_product`)**:
  1. `thm:Bernoulli_product` omits the word "independent" inside the proposition environment
     (stated in the preceding paragraph at `main.tex:473`).
  2. `thm:PB_product` asserts that if $Z_X \sim \mathrm{PB}(\bm{p}^X)$ and
     $Z_Y \sim \mathrm{PB}(\bm{p}^Y)$ are formed from $n$ independent Bernoulli random variables,
     their product $Z = Z_X Z_Y = \sum_{i,j} X_i Y_j$ is Poisson binomial
     $Z \sim \mathrm{PB}(\bm{p}^X, \bm{p}^Y)$.
- **Note**: First, for `thm:Bernoulli_product`, independence is required (e.g., if
  $X \sim \mathrm{Bern}(1/2)$ and $Y = X$, then $X Y = X \sim \mathrm{Bern}(1/2) \neq
  \mathrm{Bern}(1/4)$). Second, `thm:PB_product` does not hold even when all $2n$ underlying
  Bernoulli variables are mutually independent: the indicators $X_i Y_j$ share factors across
  rows and columns and are not mutually independent, and the support of $Z_X Z_Y$ has arithmetic
  gaps (such as primes $> n$) whereas every Poisson binomial distribution has contiguous integer
  support $\{m_{\min}, \dots, m_{\max}\}$ (`poissonBinomialMeasure_singleton_ne_zero_iff`). The
  only downstream use of `thm:PB_product` in the paper (`main.tex:488`, computing $\mathbb{E}[\bar{\pi}]$)
  needs only linearity of expectation and pairwise independence $a_{ij} \perp s_j$.
- **Lean formalization & counterexample**: `bernoulli_product_hasLaw` and
  `bernoulli_product_nat_hasLaw` include explicit `X ⟂ᵢ[P] Y`; `errata_pb_product_counterexample`
  proves that for independent $Z_X, Z_Y \sim \mathrm{PB}(1/2, 1/2)$, $Z_X Z_Y$ cannot have
  `poissonBinomialMeasure q` for any finite parameter family `q`; and
  `expectation_sum_mul_eq_of_indepFun` and `expectation_avgPayoff_eq` prove the exact expectation
  identities used in `main.tex:488`.

### 5. Flow Identity Axiom (`main.tex:493-499`)

- **Source statement (`arXiv:2202.03972v1`, Appendix B, Definition of Flow)**: The identity
  condition of a continuous flow $\Phi : X \times \mathbb{R} \to X$ is printed as $\Phi(x, 0) = 0$
  alongside $\Phi(\Phi(x, t), s) = \Phi(x, t + s)$.
- **Note**: In a general space $X$ there is no distinguished `0`, and on $\mathbb{R}$ the
  condition $\Phi(x, 0) = 0$ combined with $\Phi(\Phi(x, 0), t) = \Phi(x, t)$ forces
  $\Phi(x, t) = \Phi(0, t)$ independent of the initial condition $x$ (note that the commented
  draft line `main.tex:509` writes the standard identity $\Phi(A, \bm{s}, 0) = (A, \bm{s})$).
- **Lean formalization & counterexample**: `extremePopFlow` and `activeLinkingFlow` in
  `FixedStrategy.lean` use `Mathlib.Dynamics.Flow` (`map_zero' : ∀ x, ϕ 0 x = x`), and
  `errata_flow_zero_axiom_collapses` proves that $\Phi(x, 0) = 0$ collapses initial-state
  dependence and excludes the linear relaxation flow $x \mapsto x e^{-t}$.

## Source & Attribution

- **Title**: *Enabling Imitation-Based Cooperation in Dynamic Social Networks*
- **Author(s)**: Jacques Bara, Paolo Turrini, Giulia Andrighetto
- **Copyright**: Copyright © 2022 Jacques Bara, Paolo Turrini, Giulia Andrighetto (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2202.03972 (`arXiv:2202.03972v1`); arXiv physics.soc-ph (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This directory formalizes the mathematical definitions, identities, continuous-time differential
equations, closed-form trajectories, steady-state characterizations, probability-distribution
propositions, and dynamical-systems structures of `arXiv:2202.03972v1` in Lean 4 inside
`namespace Papers.arxiv_2202_03972`.

- **Canonical shared carriers**: Graphs and spectral/payoff operators are formalized on
  `SimpleGraph V`, `G.adjMatrix ℝ`, `G.degMatrix ℝ`, and `G.lapMatrix ℝ`; continuous-time CANDY
  dynamics on `HasDerivAt`, `IsIntegralCurve`, and `Flow ℝ α`; and random-variable laws on
  `MeasureTheory.Measure`, `ProbabilityTheory.bernoulliMeasure`, `ProbabilityTheory.HasLaw`,
  `ProbabilityTheory.IndepFun`, `ProbabilityTheory.iIndepFun`, and
  `TauCeti.Probability.poissonBinomialMeasure`.
- **Empirical simulation scope**: Multi-agent Monte Carlo plots (`Figures 1–5`, 100 simulation runs
  over finite time horizons) are computational illustrations rather than deductive theorems. The
  analytic curves, `CClique` benchmark network (`N = 20, C₀ = 15, b = 100, c = 50, τ_g = 190`),
  steady-state payoff $\bar{\pi}_* = 618.75$, and complete-graph baseline $\bar{\pi} = 950$
  underlying those figures are formalized and verified in `CoevolutionAndProbability.lean`.
- **Statement discrepancies**: Five formula or statement discrepancies in `arXiv:2202.03972v1`
  (including Proposition `thm:PB_product` in Appendix A) are documented with amended theorems and
  machine-checked counterexamples in `## Formalization Notes`.

## Module Overview

| Module | Paper Sections | Key Formalized Results |
|:--- |:--- |:--- |
| `Basic.lean` | Section 2 (`sec:theory`) | `modifiedLaplacian`, `payoffVec`, `cooperatorCount`, `avgPayoff_eq_dotProduct_deg`, `avgPayoff_eq_sum_adjMatrix`, `rateField_ode_mem_Icc`, `hasDerivAt_cooperatorCount`, `hasDerivAt_expectedAvgPayoff_of_symm` |
| `UpdateRules.lean` | Sections 3–4 (`sec:partner`, `sec:strategy`) | `extremePopFormRate_eq`, `extremePopBreakRate_eq`, `extremePopField_eq_rateField`, `activeLinkingField_eq_rateField`, `imitatePayoffUpdate`, `condCoopThresholdSwitch`, `condCoopProbField_eq_rateField`, `hasDerivAt_condCoopSlice`, `fermiProb`, `pairwiseCompField_eq_rateField`, `payoffVec_sub_payoffVec_eq` |
| `FixedStrategy.lean` | Section 5.1 & Appendix B | `extremePopAdjSol`, `hasDerivAt_extremePopAdjSol`, `extremePopAdjSol_unique`, `extremePopDegSol_eq`, `extremePopAvgPayoff_eq`, `tendsto_extremePopAvgPayoff`, `avgPayoff_eq_steady_iff`, `extremePopFlow`, `extremePopFlow_isForwardInvariant`, `activeLinking_hasDerivAt_X` / `Y` / `Z`, `activeLinkingSteadyCount`, `activeLinkingFlow` |
| `CoevolutionAndProbability.lean` | Section 5.2 & Appendix A | `imitatePayoffUpdate_const`, `condCoopProbField_const_zero`, `condCoopProbField_const_one`, `pairwiseCompField_const`, `ccliqueGraph`, `ccliqueGraph_coop_payoff`, `ccliqueFermiProb_experiment`, `ccliqueExpectedDefectorDeg_eq`, `bernoulli_product_hasLaw`, `cooperatorCount_hasLaw_poissonBinomial`, `expectation_cooperatorCount`, `expectation_sum_mul_eq_of_indepFun`, `expectation_avgPayoff_eq`, `experimentCCliqueWitness` |
