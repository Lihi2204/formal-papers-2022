# Formalization of *The Average AMS fellow who died before Aug. 2022 lived 83.36 years, published 98.53 papers, and was cited 2473.23 times* (`arXiv:2209.15083v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *The Average AMS fellow who died before Aug. 2022 lived 83.36 years, published 98.53 papers, and was cited 2473.23 times*
- **Author(s)**: Livia A. Stone, Doron Zeilberger
- **Copyright**: Copyright © 2022 Livia A. Stone, Doron Zeilberger (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2209.15083 (`arXiv:2209.15083v1`); arXiv math.HO (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization verifies all mathematical statements, generating-function identities, rational moments, numerical summary bounds, and tabular appendices of Livia A. Stone and Doron Zeilberger (`arXiv:2209.15083v1`) in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Dataset and Appendices I–III (`Papers/arxiv-2209.15083/Dataset.lean`)**: encodes the 145 deceased AMS Fellows listed in Appendix I together with mechanical verification of cohort counts, birth/death consistency, and the publication and citation rankings of Appendices II and III.
- **Weight-Enumerator Lemma (`Papers/arxiv-2209.15083/WeightEnumerator.lean`)**: defines the trivariate weight-enumerator $F(a, p, c) = \sum_i a^{\mathrm{age}_i} p^{\mathrm{pub}_i} c^{\mathrm{cit}_i}$ in `MvPolynomial (Fin 3) ℤ`, proves equality with the displayed 145-term polynomial grouped by powers of $a$, verifies $F(1, 1, 1) = 145$ and partial degrees $(100, 453, 27492)$, and connects $F(a, p, c) / 145$ to `ProbabilityTheory.trivariatePowerGeneratingFunction`.
- **Generating-Function Central Moments (`Papers/arxiv-2209.15083/Moments.lean`)**: defines the normalized generating function $\bar{f}(a, p, c) = f(a, p, c) / (a^{\mu_{age}} p^{\mu_{pub}} c^{\mu_{cit}})$, proves that the iterated Euler derivatives $(a \partial_a)^r (p \partial_p)^s (c \partial_c)^t \bar{f}(1, 1, 1)$ recover the empirical mixed central moments $M_{r,s,t}$, and computes the exact rational values of all fifteen means, variances, third and fourth central moments, and covariances.
- **Main Statistical Theorem (`Papers/arxiv-2209.15083/MainTheorem.lean`)**: proves the algebraic identities relating the scaled moments $\alpha_{r,s,t}$ to standard deviation, skewness, kurtosis, and Pearson correlation (`ProbabilityTheory.{sampleStdDev, sampleSkewness, sampleExcessKurtosis, empiricalCorrelation}`), and certifies rational interval bounds matching all fifteen decimal figures stated in the paper's Theorem.

## Module Map

- `Papers/arxiv-2209.15083.lean`: top-level umbrella export.
- `Papers/arxiv-2209.15083/Dataset.lean`: biographical/bibliometric records and Appendices I–III.
- `Papers/arxiv-2209.15083/WeightEnumerator.lean`: trivariate weight-enumerator polynomial and Lemma.
- `Papers/arxiv-2209.15083/Moments.lean`: probability generating function, Euler-operator moments, and exact rational moments.
- `Papers/arxiv-2209.15083/MainTheorem.lean`: scaled moments, correlations, and certified numerical bounds for the Theorem.

## Formalization Notes

- **Variable naming in the normalized PGF (`WeightEnumerator.lean`)**: In the source paper (`main.tex`, line 140), the normalized probability generating function is written $f(a, b, c) := F(a, b, c) / F(1, 1, 1)$ using $b$ in place of the second variable $p$. The formalization uses the variable order $(a, p, c)$ uniformly.
- **Variable order in the central-moment operator (`Moments.lean`)**: In the source paper (`main.tex`, line 189), the differential operator for $M_{r,s,t}$ writes $\bar{f}(p, a, c)$ in place of $\bar{f}(a, p, c)$. The formalization evaluates $\bar{f}(a, p, c)$ in the consistent variable order $(a, p, c)$.
