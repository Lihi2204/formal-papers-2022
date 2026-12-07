# A New Approach to Fully Degenerate Bernoulli Numbers and Polynomials

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Taekyun Kim and Dae San Kim, *"A new Approach to fully degenerate Bernoulli numbers and polynomials"* (`arXiv:2203.03855v1`, 2022).

## Formalization Notes

### 1. Limit Subscript in Section 1 Following Equation `(3)`

- **Source location**: `main.tex` (`arXiv:2203.03855v1`), Section 1, line 106 (immediately after equation `(3)`).
- **Printed statement**:
  $$\lim_{n \to \infty} S_{1, \lambda}(n, k) = S_1(n, k), \qquad \lim_{\lambda \to 0} S_{2, \lambda}(n, k) = S_2(n, k).$$
- **Formalization note**: In the first limit, the subscript $n \to \infty$ is a typographical slip for $\lambda \to 0$ (matching the companion limit $\lim_{\lambda \to 0} S_{2, \lambda}(n, k) = S_2(n, k)$ and keeping $n$ free on the right-hand side). Under definition `(2)`, $(x)_n = \sum_{k=0}^{n} S_{1, \lambda}(n, k) (x)_{k, \lambda}$, taking the real parameter $\lambda = 1$ ($\lambda \neq 0$) yields $(x)_{k, 1} = (x)_k$ and hence $S_{1, 1}(n, k) = \delta_{n, k}$. In particular, for $k = 1$, $S_{1, 1}(n, 1) = 0$ for every $n \ge 2$, so $\lim_{n \to \infty} S_{1, 1}(n, 1) = 0$, whereas $S_1(m, 1) = (-1)^{m - 1} (m - 1)! \neq 0$ for every integer $m \ge 1$.
- **Lean counterexample (`Papers/arxiv_2203_03855/DegeneratePolynomials.lean`)**:
  - `Papers.arxiv_2203_03855.tendsto_degStirlingFirst_one_atTop`
  - `Papers.arxiv_2203_03855.not_tendsto_degStirlingFirst_one_atTop_signedStirlingFirst`
- **Amended Lean statement (`Papers/arxiv_2203_03855/DegeneratePolynomials.lean`)**:
  - `Papers.arxiv_2203_03855.tendsto_degStirlingFirst_zero`: proves $\lim_{\lambda \to 0} S_{1, \lambda}(n, k) = S_1(n, k)$ in $\mathbb{R}$ for all $n, k \in \mathbb{N}$ (alongside `Papers.arxiv_2203_03855.tendsto_degenerateStirlingSecond_zero`).

## Source & Attribution

- **Title**: *A new Approach to fully degenerate Bernoulli numbers and polynomials*
- **Author(s)**: Taekyun Kim, Dae San Kim
- **Copyright**: Copyright © 2022 Taekyun Kim, Dae San Kim (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2203.03855 (`arXiv:2203.03855v1`, submitted 2022-03-08); arXiv math.NT (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification

All definitions, identities, lemmas, theorems, and specializations across Sections 1–3 of `arXiv:2203.03855v1` are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms, zero external megatheorems, and zero `sorry`s.

- **Formal power series, operator algebras, and real analysis**: Generating series and differential operator recurrences are formalized algebraically over commutative rings and commutative $\mathbb{Q}$-algebras on univariate formal power series $R\llbracket X \rrbracket$ (`PowerSeries`) and linear endomorphism algebras $\mathrm{End}_R(R\llbracket X \rrbracket)$, accompanied by smooth calculus operator expansions on $C^\infty(\mathbb{R}, \mathbb{R})$ and convergent real-analytic `HasSum` Taylor/Fubini identities on $\mathbb{R}$.
- **Doubly indexed recurrence sequences**: Both constructive definitions (`seqA`, `seqB`, `seqAR`) and relational characterizations (`degSeq_zero_of_recA`, `degSeq_zero_of_recB`, `degSeq_zero_of_recAR`, `degExp_mul_subst_of_recAR`) are provided so theorem statements apply directly to any doubly indexed sequence satisfying the paper's recurrences.

## Module Structure

| Module | Paper Coverage (`arXiv:2203.03855v1`) | Main Formalized Content |
|:--- |:--- |:--- |
| `Papers/arxiv_2203_03855/DegeneratePolynomials.lean` | Section 1 (`(1)`–`(11)`) | Kim–Kim degenerate Stirling numbers of the first kind `degStirlingFirst` and orthogonality with `degenerateStirlingSecond`; $\lambda \to 0$ limits and line-106 limit note; degenerate $r$-Stirling numbers `degRStirlingSecond` (falling-Pochhammer basis characterization, binomial convolution, classical $r = 0$ and $\lambda = 0$ specializations, formal and real `HasSum` exponential generating functions); degenerate Euler polynomials `degEulerPoly` (`degEulerSeries`, `degEulerGenFun`); fully degenerate Bernoulli polynomials and numbers `fullyDegBernoulliPoly` / `fullyDegBernoulliNum` and their degenerate $r$-Stirling expansion. |
| `Papers/arxiv_2203_03855/DifferentialOperators.lean` | Section 2 (`(12)`–`(20)`, Lemma 1, Theorem 2, `(22)`–`(26)`, `(29)`–`(31)`) | Shifted differential operators `shiftDerivOp`, `shiftDerivAddOp`, `mulShiftIterDerivOp`, and operator degenerate falling factorials `opDegDescFactorial` on $R\llbracket X \rrbracket$; commutation of linear shift factors and Chu–Vandermonde operator shift; normal-ordered Stirling expansion on $R\llbracket X \rrbracket$ and smooth real functions (`realShiftDerivDegDesc_eq_sum_iteratedDeriv`); doubly indexed sequences `seqA`, `seqB`, `seqAR`, row generating series `genFunA`, `genFunB`, `genFunAR`, and closed-form evaluation of $a_\lambda(n, 0)$ (`seqA_zero_right`, `degSeq_zero_of_recA`). |
| `Papers/arxiv_2203_03855/GeneratingIdentities.lean` | Section 2 (`(21)`, `(27)`–`(28)`, Theorem 3, `(31)`–`(35)`, Theorems 4–5) & Section 3 | Degenerate $r$-Stirling operator expansions and column-$0$ closed forms for $b_\lambda(n, 0)$ (`seqB_zero_right`, `degSeq_zero_of_recB`) and $a_\lambda^{(r)}(n, 0)$ (`seqAR_zero_right`, `degSeq_zero_of_recAR`); unconditional formal power-series substitution identity $e_\lambda^r(X)\, F(1 - e_\lambda(X)) = \sum_{n=0}^{\infty} a_\lambda^{(r)}(n, 0) \frac{X^n}{n!}$ (`degExp_mul_subst_genFunAR`, `degExp_mul_subst_of_recAR`) and convergent real `HasSum` counterpart (`hasSum_seqAR_zero_div_factorial`); specializations at $\frac{1}{m + 1}$ to $\beta_{n, \lambda}$, $\beta_{n, \lambda}(1)$, $\beta_{n, \lambda}(r)$ and at $\left(\frac{1}{2}\right)^m$ to $\mathcal{E}_{n, \lambda}(r)$; Section 3 summary and joint non-vacuity benchmarks. |
| `Papers/arxiv_2203_03855.lean` | Full paper umbrella | Re-exports all three section modules under `Papers.arxiv_2203_03855`. |
