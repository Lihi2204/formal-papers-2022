# Extrema of Multinomial Assignment Process (`arXiv:2209.05028v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Mikhail Lifshits and Gilles Mordant, *Extrema of multinomial assignment
process* (`arXiv:2209.05028v1`).

## Source & Attribution

- **Title**: *Extrema of multinomial assignment process*
- **Author(s)**: Mikhail Lifshits, Gilles Mordant
- **Copyright**: Copyright © 2022 Mikhail Lifshits, Gilles Mordant (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2209.05028 (`arXiv:2209.05028v1`); arXiv math.PR (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All definitions, intermediate lemmas, propositions, and theorems in `main.tex` are formalized and proved in Lean under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero external megatheorems:

- **Core definitions, Hamming coding, and negative association**: joint multinomial matrix law $\mathcal{M}(m, n^2)$ (`multinomialMatrixMeasure` and `HasMultinomialMatrixLaw`), assignment extrema `assignmentSum`, `maxAssignment`, and `minAssignment`, Section 1.2 word-pair Hamming distance and unknown-coding identity $\min_\sigma d_H(\sigma \circ u, v) = m - \max_\sigma \sum_i X_{i, \sigma(i)}$, negative association of multinomial laws (Joag-Dev and Proschan, 1983), and expected-extrema comparison against independent binomial variables (Christofides and Vaggelatou, 2004).
- **Random-subset equidistribution, greedy method, and Binomial-to-Poisson asymptotics**: Lemma 9 on conditional exchangeability of random-subset maxima, greedy permutation construction $\sigma^*$ and expectation bounds (`\eqref{greedy}` and its dual minimum bound), binomial exponential-moment and Chernoff tail bounds (`\eqref{Eexp}`), and Binomial-to-Poisson point-mass asymptotics (`Step 1`).
- **Erdős–Rényi bipartite matching and subcritical / very sparse regimes**: uniform $\{0, 1\}$-matrix law `uniformBinaryMatrixMeasure`, stochastic monotonicity in the edge count, Hall marriage characterization, the Erdős–Rényi (1964) bipartite perfect matching limit, empty-cell matrix reduction, Theorem 3 for $\limsup m_n p_n / \log n \le c < 1$, Remark 4 logarithmic threshold refinement at $c = 1$, and Theorem 8 for $1 \ll m_n \ll n$.
- **Quasi-Gaussian and critical regimes**: Theorem 1 proving $\mathbb{E}[\max_\sigma S(\sigma)] \sim m_n / n$ and $\mathbb{E}[\min_\sigma S(\sigma)] \sim m_n / n$ under $m_n p_n / \log n \to \infty$; Cramér rate roots $H_*(c) > 1$ ($c > 0$) and $\widetilde{H}_*(c) \in (0, 1)$ ($c > 1$); and Theorem 2 proving $\mathbb{E}[\max_\sigma S(\sigma)] \sim c H_*(c) n \log n$ and $\mathbb{E}[\min_\sigma S(\sigma)] \sim c \widetilde{H}_*(c) n \log n$ under $m_n p_n / \log n \to c$.
- **Quasi-Poissonian, rather sparse, and irregular regimes**: Theorem 5 and Remark 6 for $m_n p_n / \log n \to 0$ with $m_n p_n n^\delta \to \infty$ ($\forall \delta > 0$), Theorem 7 proving $\mathbb{E}[\max_\sigma S(\sigma)] \sim k n$ for $m_n p_n \sim c n^{-a}$ with $\frac{1}{k+1} < a < \frac{1}{k}$, unconditional sandwich bounds $((k - 1) - \varepsilon) n \le \mathbb{E}[\max_\sigma S(\sigma)] \le (k + \varepsilon) n$ in the irregular case $a = 1 / k$ ($k \ge 2$), and the open scaling conjecture predicate `IrregularMultinomialAssignmentConjecture` (formalized as an explicit `Prop` definition).

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2209_05028.lean` | Public umbrella module re-exporting all formalization modules |
| `Papers/arxiv_2209_05028/Defs.lean` | Multinomial matrix law, assignment extrema, Section 1.2 Hamming coding identity, negative association, and extrema comparison |
| `Papers/arxiv_2209_05028/BinomialAndGreedy.lean` | Lemma 9 random-subset equidistribution, greedy permutations $\sigma^*$, binomial MGF/Chernoff bounds, and Binomial-to-Poisson approximation |
| `Papers/arxiv_2209_05028/BinaryMatrixMatching.lean` | Uniform $\{0, 1\}$-matrix law, monotonicity, Hall characterization, and Erdős–Rényi (1964) bipartite perfect-matching limit |
| `Papers/arxiv_2209_05028/SubcriticalAndVerySparse.lean` | Empty-cell matrix reduction, Theorem 3, Remark 4 ($c = 1$), and Theorem 8 |
| `Papers/arxiv_2209_05028/QuasiGaussian.lean` | Shared row-extrema bounds and Theorem 1 |
| `Papers/arxiv_2209_05028/Critical.lean` | Cramér rate function, characteristic roots $H_*(c)$ and $\widetilde{H}_*(c)$, and Theorem 2 |
| `Papers/arxiv_2209_05028/QuasiPoisson.lean` | Theorem 5 and Remark 6 |
| `Papers/arxiv_2209_05028/RatherSparse.lean` | Theorem 7, irregular $a = 1/k$ sandwich bounds, and `IrregularMultinomialAssignmentConjecture` |
