# Formalization of `arXiv:2210.16515`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Fu-Bo Li, Kun Xu, and Ze-Chun Hu, *A study on the Poisson, geometric and Pascal distributions motivated by Chv\'{a}tal's conjecture* (`arXiv:2210.16515`).

## Formalization Notes

1. **Intermediate rational evaluation in the proof of Proposition 4.2 (`main.tex:391`)**:
   - **Compiled statement**: In the proof of Proposition 4.2 (`r = 3`), the display equation at `main.tex:391` writes
     $$\min_{n \ge 4} a_3(n) = a_3(4) = 1 - \frac{328}{390625} > \frac{27}{64}.$$
   - **Note**: Substituting $n = 4$ into the formula for $b_3(n)$ (`main.tex:382`) yields
     $$b_3(4) = \frac{17 \cdot 4^2 - 29 \cdot 4 + 8}{2 \cdot (4 + 1)^2} \left(\frac{4 - 2}{4 + 1}\right)^{4 - 2} = \frac{164}{50} \cdot \frac{4}{25} = \frac{656}{1250} = \frac{328}{625},$$
     so $a_3(4) = 1 - b_3(4) = 1 - \frac{328}{625} = \frac{297}{625} \ne 1 - \frac{328}{390625}$ (the denominator $625 = 5^4$ was miswritten as $390625 = 5^8$). Since $\frac{297}{625} > \frac{27}{64}$ ($297 \cdot 64 = 19008 > 16875 = 27 \cdot 625$), Proposition 4.2 ($\min_{n \ge 3} a_3(n) = a_3(3) = \frac{27}{64}$) holds unchanged.
   - **Lean verification**: [`PascalCaseTwoThree.lean`](Papers/arxiv_2210_16515/PascalCaseTwoThree.lean) proves `pascalEndpointSeq_three_four_ne_source_typo` (`pascalEndpointSeq 3 4 ≠ 1 - 328 / 390625`), the corrected identity `pascalEndpointSeq_three_four_eq` (`pascalEndpointSeq 3 4 = 1 - 328 / 625`), `pascalEndpointSeq_three_three_lt_four` (`pascalEndpointSeq 3 3 < pascalEndpointSeq 3 4`), and `proposition_4_2`.

## Source & Attribution

- **Title**: *A study on the Poisson, geometric and Pascal distributions motivated by Chv\'{a}tal's conjecture*
- **Author(s)**: Fu-Bo Li, Kun Xu, Ze-Chun Hu
- **Copyright**: Copyright © 2022 Fu-Bo Li, Kun Xu, Ze-Chun Hu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2210.16515 (`arXiv:2210.16515v2`); arXiv math.PR (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Conditional Hypotheses

- **Conjectures defined as `Prop` predicates (not assumed in any proved theorem):** `chvatalBinomialConjecture` (Section 1, Chvátal's binomial conjecture) and `pascalInfConjecture` (Section 4, the referee's general-$r$ Pascal infimum conjecture).

## Module Map

- [`Papers/arxiv-2210.16515.lean`](Papers/arxiv_2210_16515/): Root umbrella importing all submodules in `Papers.arxiv_2210_16515`.
- [`Basic.lean`](Papers/arxiv_2210_16515/Basic.lean): Shared definitions and `@[simp]`/`_def` API for `chvatalBinomialConjecture`, `poissonProbLeMean`, `shiftedGeometricMeasure` (aliasing canonical `ProbabilityTheory.shiftedGeometricMeasure`), `geomProbLeMean`, `shiftedPascalMeasure`, `pascalProbLeMean`, `pascalEndpointSeq`, and `pascalInfConjecture`.
- [`Poisson.lean`](Papers/arxiv_2210_16515/Poisson.lean): Section 2 (`pro-2.1`, `pro-2.1-a`, `pro-2.1-b`) — expectation of `Poisson(λ)`, finite sum formula for `P(X_λ ≤ λ)`, left-hand limit `1 / e` at `1`, strict bound `P(X_λ ≤ λ) > 1 / e` on `(0, ∞)`, absence of a minimum on `(0, ∞)`, and `inf_{λ > 0} P(X_λ ≤ λ) = 1 / e`.
- [`Geometric.lean`](Papers/arxiv_2210_16515/Geometric.lean): Section 3 (`sec-3-a`, `pro-3.1`, `pro-3.1-a`) — 1-indexed geometric distribution `Y_p`, expectation `1 / p`, closed form `f(p) = 1 - (1 - p)^{⌊1 / p⌋₊}`, piecewise strict monotonicity on `(1 / (x + 1), 1 / x]`, endpoint sequence `a_n`, absence of a minimum on `(0, 1]`, and `inf_{p ∈ (0, 1]} f(p) = lim_{p ↓ 1 / 2} f(p) = 1 / 2`.
- [`PascalReduction.lean`](Papers/arxiv_2210_16515/PascalReduction.lean): Section 4 setup (`4.1`, `4.4`, `4.5`, `4.6`) — shifted negative-binomial law `B^*(r, p)` on `{r, r + 1, ...}`, expectation `r / p`, Pascal–binomial tail identity `P(B^*(r, p) ≤ m) = P(B(m, p) ≥ r)`, the referee's binomial infimum reformulation and reindexing, piecewise strict monotonicity of `g_k` and `f_r` in `p`, and reduction `inf_{p ∈ (0, 1]} f_r(p) = inf_{n ≥ r} a_r(n)`.
- [`PascalCaseTwoThree.lean`](Papers/arxiv_2210_16515/PascalCaseTwoThree.lean): Subsections 4.1 and 4.2 (`r=2-a`–`r=2-e`, `pro-4.1`, `r=3-a`–`r=3-f`, `pro-4.2`) — closed forms, derivative and asymptotic analyses, and exact minima `min_{n ≥ 2} a_2(n) = a_2(2) = 4 / 9` and `min_{n ≥ 3} a_3(n) = a_3(3) = 27 / 64`.
- [`PascalExtrema.lean`](Papers/arxiv_2210_16515/PascalExtrema.lean): End-to-end corollaries combining `PascalReduction` and `PascalCaseTwoThree` to establish `inf_{0 < p ≤ 1} P(B^*(2, p) ≤ 2 / p) = 4 / 9` and `inf_{0 < p ≤ 1} P(B^*(3, p) ≤ 3 / p) = 27 / 64`.
- `## Formalization Notes`: Formalization notes on compiled text discrepancies in `arXiv:2210.16515`.
