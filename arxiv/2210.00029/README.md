# Defining a credible interval is not always possible with "point-null" priors

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

1. **Swapped posterior model label in Figure 3 caption (`main.tex`, Section 2, line 293)**:
   - **Original statement**: For the two-Normal mixture model with $g_0 = 0.02$, $g_1 = 1$, and prior model probabilities $\mathrm{Pr}(M_0) = \mathrm{Pr}(M_1) = 0.5$, the caption of Figure 3 states that *"the $\mathrm{Pr}(M_1 \mid \mathrm{data})$ (blue curve) increases towards $0.876$ with increasing $n$"*.
   - **Mathematical issue**: As stated earlier in the main text (`main.tex`, line 275) and plotted in the figure graphic (`credibleplot4a.pdf`, whose legend and curve label read $\mathrm{Pr}(M_0 \mid \mathrm{data})$), it is $\mathrm{Pr}(M_0 \mid \mathrm{data})$ that increases toward $(1 + \sqrt{g_0 / g_1})^{-1} = (1 + \sqrt{0.02})^{-1} \approx 0.876$, whereas $\mathrm{Pr}(M_1 \mid \mathrm{data})$ decreases toward $(1 + \sqrt{g_1 / g_0})^{-1} = (1 + \sqrt{50})^{-1} \approx 0.124$.
   - **Formal counterexample and repair**:
     - Counterexample: [`Papers.arxiv_2210_00029.not_tendsto_postModelProb₁_example_eq_upper`](Papers/arxiv_2210_00029/NormalMixture.lean#L816-L830) proves that for every $z \in \mathbb{R}$, $\mathrm{Pr}(M_1 \mid \mathrm{data})$ does not converge to $(1 + \sqrt{0.02})^{-1}$.
     - Repaired limits: [`Papers.arxiv_2210_00029.tendsto_postModelProb₁_twoNormal`](Papers/arxiv_2210_00029/NormalMixture.lean#L748-L766) and [`Papers.arxiv_2210_00029.tendsto_postModelProb₀_twoNormal`](Papers/arxiv_2210_00029/NormalMixture.lean#L770-L790) establish the true asymptotic limits $(1 + \sqrt{g_1 / g_0})^{-1}$ for $\mathrm{Pr}(M_1 \mid \mathrm{data})$ and $(1 + \sqrt{g_0 / g_1})^{-1}$ for $\mathrm{Pr}(M_0 \mid \mathrm{data})$.

## Source & Attribution

- **Title**: *Defining a credible interval is not always possible with "point-null'' priors: A lesser-known correlate of the Jeffreys-Lindley paradox*
- **Author(s)**: Harlan Campbell, Paul Gustafson
- **Copyright**: Copyright © 2022 Harlan Campbell, Paul Gustafson (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2210.00029 (`arXiv:2210.00029v2`); arXiv math.ST (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory formalizes the mathematical definitions, identities, asymptotic theorems, non-existence results, randomized credible intervals, and quantitative benchmarks of Campbell and Gustafson (`arXiv:2210.00029v2`) in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

All declarations live inside `namespace Papers.arxiv_2210_00029` and represent probability distributions directly as measures on `ℝ` (`MeasureTheory.Measure ℝ`), using `MeasureTheory.Measure.dirac 0` for the point-null prior, `ProbabilityTheory.gaussianReal` and `ProbabilityTheory.gaussianPDFReal` for Normal priors and conjugate posteriors, `ProbabilityTheory.cdf` for cumulative distribution functions, and `MeasureTheory.Measure.quantile` for quantile-based credible and frequentist interval endpoints.

## Module Map

- [`Papers/arxiv-2210.00029.lean`](Papers/arxiv_2210_00029/): top-level umbrella module re-exporting all five submodules.
- [`Papers/arxiv-2210.00029/NormalMixture.lean`](Papers/arxiv_2210_00029/NormalMixture.lean): Section 2 two-model mixture prior `p₀ π₀ + p₁ π₁`, Normal-Normal conjugate posteriors, Bayes factor `BF₀₁`, Bayes' integral ratio identity, upper one-sided and equal-tailed two-sided credible intervals (`IsUpperCredibleLevel`, `IsTwoSidedCredibleLevel`), frequentist lower bounds `freqLowerBound`, asymptotic model selection limits, and disproof of the Figure 3 caption's swapped model label (see `## Formalization Notes`).
- [`Papers/arxiv-2210.00029/AsymptoticPosterior.lean`](Papers/arxiv_2210_00029/AsymptoticPosterior.lean): Section 2 and Appendix asymptotic convergence of posterior left-tail probabilities under `ȳ_n = a + b n⁻¹/²` to `Φ(-k)` for continuous positive priors, specialized to the two-Normal mixture posterior (`Pr(θ < CI_A | data) → A` and `Pr(θ < 0 | data) → Φ(-b)`).
- [`Papers/arxiv-2210.00029/PointNullCredible.lean`](Papers/arxiv_2210_00029/PointNullCredible.lean): Section 3 spike-and-slab point-null prior `p₀ δ₀ + p₁ N(0, g₁)`, point-null Bayes factor `BF₀₁ = √(1 + n g₁) exp(-n g₁ z² / (2 (1 + n g₁)))` and its `g₀ → 0⁺` limit, posterior point mass `Pr(θ = 0 | data) = Pr(M₀ | data)`, the incredibility interval `[L, U] = [Pr(θ < 0 | data), Pr(θ ≤ 0 | data)]` of width `Pr(M₀ | data)`, the sharp existence/non-existence dichotomy across `(0, L]`, `(L, U]`, `[L, U)`, `(L, U)`, and `(U, 1)`, and large-sample Jeffreys–Lindley asymptotics showing that deterministic one-sided and equal-tailed two-sided credible intervals eventually fail to exist for every level `α ∈ (0, 1)`.
- [`Papers/arxiv-2210.00029/StochasticCredible.lean`](Papers/arxiv_2210_00029/StochasticCredible.lean): Section 3 randomized one-sided mixing weight `γ = (α - U) / (L - U)` and randomized two-sided singleton mixing weight `ψ = (q - α) / (2 q - 1)`, finite-sample boundary calibration `γ L + (1 - γ) U = α`, `ε`-shifted expected left-tail limit `α` as `ε → 0⁺`, and large-sample convergence `γ → 1 - α` and `ψ → 1 - α` independent of `z`.
- [`Papers/arxiv-2210.00029/Benchmarks.lean`](Papers/arxiv_2210_00029/Benchmarks.lean): Quantitative numerical bounds for the Section 2 `g₀ = 0.02, g₁ = 1` example, the Section 3 `n = 2` existence benchmark and `n ≥ 3` universal non-existence phase transition at `z = 1.645, α = 0.05`, and the `n = 100, z = 2.054, α = 0.05` incredibility interval and stochastic weight benchmark.

## Scope

All statements and proofs in this formalization are proved completely without `sorry` and depend only on the standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Every mathematical definition, equation, asymptotic theorem, non-existence dichotomy, stochastic interval formula, and numerical example in Sections 2, 3, and the Appendix of `arXiv:2210.00029v2` is formalized; Section 1 and Section 4 consist of literature review and philosophical discussion.
