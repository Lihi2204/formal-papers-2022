# Probabilistic Parking Functions (`arXiv:2211.00536v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of *Probabilistic Parking Functions* (`arXiv:2211.00536v1`) under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The following discrepancies in `ms.tex` (`arXiv:2211.00536v1`)
were identified during formalization, verified via compiling counterexamples in Lean 4, and
paired with sharp amended statements.

1. **One-way unlucky-car formula (`\label{coral:generating-one-way}`, `\eqref{eqn:generating-one-way}`, lines 765–774)**:
   Corollary 1 states that when $n$ cars park on a one-way street with $n$ spots, the expected
   number of preference vectors in $[n]^n$ containing $0 \le k < n$ unlucky cars is
   $$\mathcal{U}_n(k) = n! \sum_{C_k \vdash \{2,\dots,n\}} \prod_{i \in C_k} \frac{i - 1}{n - (i - 1)}.$$
   On a one-way street $[n]$, cars that fail to find a vacant spot in their coin-chosen direction
   exit the street without occupying a spot (so fewer than $i - 1$ spots need be occupied when
   car $i$ arrives), and vectors in $[n]^n$ need not park all $n$ cars.
   * *Counterexample* (`Papers.arxiv_2211_00536.oneWayUnluckyFormula_counterexample_fin3` in
     [LuckyCars.lean](Papers/arxiv_2211_00536/LuckyCars.lean)): For $n = 3$ and $k = 2$, $\mathcal{U}_3(2) = 6$, whereas
     for every $p \in [0, 1]$, the exact expected number of vectors in $[3]^3$ with $2$ unlucky
     cars on the one-way street is $5$ (`sum_oneWayUnluckyCount_fin3_two`), and the expected
     number of full-parking configurations (`OneWayAllPark`) in $[3]^3$ with $2$ unlucky cars is
     $2$ (`sum_oneWayAllPark_unluckyCount_fin3_two`).
   * *Adjusted formulations* ([LuckyCars.lean](Papers/arxiv_2211_00536/LuckyCars.lean)): Placing $n$ cars on the circular street
     with $n$ spots (without fixing car $1$'s preference) gives exact expected count
     $\mathcal{U}_n(k)$ (`sum_circle_fin_unluckyCount_eq`); restricting the one-way street $[n]$ to
     full-parking configurations (`OneWayAllPark`) gives $U_n(k)$ with denominator
     $(n + 1) - (i - 1)$ (`sum_oneWayAllPark_unluckyCount_eq`).

2. **Statistical interpretation sample space and indicator notation (`\label{subsec:stats}`, lines 701–708)**:
   Section 2.3 samples $\alpha = (a_1, \dots, a_n)$ uniformly with replacement from $[n + 1]^n$,
   writes $Z = \mathbb{I}(\alpha \in S_{n+1}) = \mathbb{I}(T_i \ne n + 1)$ (where $T$ is the
   unique vacant spot on the circle $[n + 1]$), and states $Z \sim \mathrm{Bernoulli}(\theta)$ with
   $\theta = (n + 1)^{n - 1} / n^n$, while the immediately following sentence evaluates the expected
   count over $[n + 1]^n$ as $(n + 1)^{n - 1}$. Here $T_i \ne n + 1$ is a typographical inversion
   of $T = n + 1$, and $\theta = (n + 1)^{n - 1} / n^n$ is the conditional probability given
   $\alpha \in [n]^n$, whereas unconditionally on $[n + 1]^n$ one has
   $\mathrm{P}(Z = 1) = 1 / (n + 1)$.
   * *Counterexample* (`Papers.arxiv_2211_00536.circleParkingMeasure_indicator_eq_one_ne_theta`
     in [CoinGeneralizations.lean](Papers/arxiv_2211_00536/CoinGeneralizations.lean)): For every $n \ge 1$ and every
     $p \in [0, 1]$, under `circleParkingMeasure (n + 1) n p` on $[n + 1]^n \times \{0, 1\}^n$,
     $\mathrm{P}(Z = 1) = 1 / (n + 1) \ne (n + 1)^{n - 1} / n^n$.
   * *Adjusted formulations* ([CoinGeneralizations.lean](Papers/arxiv_2211_00536/CoinGeneralizations.lean)):
     `mem_circleVacantEvent_last_iff_vacantSpotRV` ($x \in S_{n+1} \iff T(x) = n + 1$),
     `circleParkingMeasure_indicator_eq_one` (unconditional law $1 / (n + 1)$ on $[n + 1]^n$),
     `sum_circleVacantPMF_last_eq_expected` (expected count $(n + 1)^{n - 1}$), and
     `circleParkingMeasure_cond_indicator_eq_one` (conditional law $(n + 1)^{n - 1} / n^n$ given
     $\alpha \in [n]^n$).

3. **Reduction of the weighted Pascal recurrence (`\label{subsection:pascal}`, line 838)**:
   Section 3.3 states that `\eqref{eqn:weightedpascal}`,
   $E_n(i, k) = ((n + 1) - (i - 1)) E_n(i - 1, k) + (i - 1) E_n(i - 1, k - 1)$, reduces to
   Pascal's recurrence `\eqref{eqn:pascal}` when both $n - i = 1$ and $i = 2$. At $n - i = 1$ and
   $i = 2$ (i.e., $n = 3, i = 2$), the first weight is $(n + 1) - (i - 1) = 3 \ne 1$. Both weights
   equal $1$ if and only if $n = 1$ and $i = 2$, which lies outside $0 \le k < i \le n$.
   * *Counterexample & sharp characterization*
     (`Papers.arxiv_2211_00536.weightedPascal_weights_eq_one_iff` in
     [LuckyCars.lean](Papers/arxiv_2211_00536/LuckyCars.lean)):
     $((n + 1 - (i - 1) = 1 \land i - 1 = 1) \iff n = 1 \land i = 2)$ and
     $E_3(2, 0) = 3 \ne 1$.

## Source & Attribution

- **Title**: *Probabilistic Parking Functions*
- **Author(s)**: Irfan Durmić, Alex Han, Pamela E. Harris, Rodrigo Ribeiro, Mei Yin
- **Copyright**: Copyright © 2022 Irfan Durmić, Alex Han, Pamela E. Harris, Rodrigo Ribeiro, Mei Yin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2211.00536 (`arXiv:2211.00536v1`, `arXiv:2211.00536v1`); arXiv math.CO
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All compiled definitions, constructions, lemmas, propositions, theorems, corollaries, examples,
and tables from `ms.tex` (`arXiv:2211.00536v1`) and its `\input`
tables (`probability_table.tex`, `triangular.tex`, `pascals.tex`, `weightedpascal.tex`) are
formalized inside `namespace Papers.arxiv_2211_00536` and verified under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), with zero extra axioms and zero open hypotheses.
Simulation plots (`Figures 1` and `3`, empirical Monte Carlo histograms and mean plots) are
illustrative empirical figures rather than mathematical theorems; the structural schematic
(`Figure 2`) accompanies Example 1, whose full steps
and probabilities are formalized. Verified discrepancies in the compiled source are documented
with compiling counterexamples and adjusted formulations in `## Formalization Notes`.

## Module Map

- [Papers/arxiv_2211_00536.lean](Papers/arxiv_2211_00536/): Root export module for the formalization.
- [Protocol.lean](Papers/arxiv_2211_00536/Protocol.lean): Operational one-way probabilistic parking protocol, lucky and
  unlucky car predicates and counts, reduction to `Combinatorics.IsParkingFunction` at $p = 1$, and
  street-reversal symmetry.
- [CircularProtocol.lean](Papers/arxiv_2211_00536/CircularProtocol.lean): Operational circular probabilistic parking
  protocol on `Fin N`, modular shift equivariance, and Pollak's circular-to-one-way coupling.
- [ParkingMeasures.lean](Papers/arxiv_2211_00536/ParkingMeasures.lean): Product coin-flip and uniform preference
  probability measures, `oneWayParkProb`, `circleVacantPMF`, Example 1 (`(1, 2, 2)` vs. `(2, 2, 1)`),
  and all 27 entries of Table 1.
- [Invariance.lean](Papers/arxiv_2211_00536/Invariance.lean): Pollak's classical count, circular vacancy buckets, leading-
  preference fibers, the circulant shift matrix, and forward-probability invariance (`Theorem 1`).
- [CoinGeneralizations.lean](Papers/arxiv_2211_00536/CoinGeneralizations.lean): Circular parking random variables ($Y_j$,
  $T$, $Z$) with unconditional vs. conditional Bernoulli laws, and the $m \le n$ Coin Problem
  (`Theorem 2`).
- [AbelPoisson.lean](Papers/arxiv_2211_00536/AbelPoisson.lean): Abel's binomial identities, continuity-corrected Edgeworth
  median asymptotic for i.i.d. `Poisson(1)` sums, shifted factorial-sum limit, and the
  variational formula for `probTvDist` (`Proposition 2`).
- [ShuffleComponent.lean](Papers/arxiv_2211_00536/ShuffleComponent.lean): Parking function shuffles (`Definition 5`),
  operational no-jump decomposition, and the closed-form last-car conditional distribution
  $Q_{n, p}$ (`Theorem 3`), street-reversal symmetry, convex-combination form, and $p = 1$ bridge
  to `Combinatorics.parkingMarginal`.
- [MeanAndRate.lean](Papers/arxiv_2211_00536/MeanAndRate.lean): Last-car conditional expectation asymptotic (`Theorem 4`)
  and reversal symmetry, exact $\Theta(1 / n)$ total-variation rate at $p = 1 / 2$ (`Theorem 5`),
  convexity comparison (`Proposition 1`), and exact $\Theta(1 / \sqrt{n})$ total-variation rate
  for $p \ne 1 / 2$ (`Theorem 6`).
- [LuckyCars.lean](Papers/arxiv_2211_00536/LuckyCars.lean): Circular and one-way unlucky-car expectations (`Theorem 7`
  and repaired `Corollary 1`), OEIS A220884 generating polynomial (`Theorem 8`, Table 2), OEIS
  A071208 / Stirling connection, weighted Pascal recurrence (`Definition 6`, Tables 3–4), and
  the Diaconis–Hicks lucky-car generating polynomial.
