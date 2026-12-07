# Classification Under Partial Reject Options (`arXiv:2202.14011v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of Måns Karlsson and Ola Hössjer,
*Classification Under Partial Reject Options* (`arXiv:2202.14011v1`, 28 February 2022), proved in
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

Statement discrepancies identified between the compiled source text
`Class_part_reject_6.tex` (`arXiv:2202.14011v1`, 28 February 2022)
and the formal Lean 4 statements, together with compiling counterexamples and adjusted formulations.

### 1. Known-block specialization (`b = 0`) in Section 4 (`Class_part_reject_6.tex`, lines 522--528)

* **Compiled source statement (`arXiv:2202.14011v1`, Section 4, lines 522--528)**: Definition 6
  (line 455) allows cost parameters $0 \le a \le b$. For the special case $P_k(z) = 1$, the source
  states that $\mathbf{m}(z) = (m_1(z), \ldots, m_K(z))$ in (41)--(42) simplifies to $m_l(z) = 0$
  for all $l \ne k$ (while $m_k(z)$ satisfies the single-block threshold formula).
* **Note**: When $b = 0$ and $P_k = 1$, every other block $l \ne k$ satisfies $P_l = 0$ and
  $p_{(l N_l)} = 0 = (1 - P_l) b$, so the indicator $m_l'(z) = 1(p_{(l N_l)} \ge (1 - P_l) b)$
  evaluates to $1$ (and $m_l''(z)$ evaluates to $N_l$ when $N_l \ge 2$). Every $m_l \in \{0, \ldots,
  N_l\}$ achieves the same conditional objective value $0$ on block $l$, so the formula in (41)--(42)
  does not yield $m_l(z) = 0$ at $b = 0$.
* **Lean counterexample**: `Papers.arxiv_2202_14011.compositePropOptCount_ne_zero_of_blockProb_eq_one_of_b_eq_zero`
  and the explicit two-block witness `Papers.arxiv_2202_14011.exists_compositePropOptCount_ne_zero_of_b_eq_zero`
  in `Papers/arxiv_2202_14011/MultiBlock.lean` prove that whenever `blockSizes l > 0` for all
  `l`, `blockProb blockSizes p k = 1`, and `l ≠ k`, evaluating `compositePropOptCount blockSizes p a 0 l`
  yields a strictly positive integer (`≠ 0`).
* **Formalization**: Requiring `b > 0` (`hb : 0 < b`) makes the formula (41)--(42) evaluate to `0`
  on every $l \ne k$ (`Papers.arxiv_2202_14011.compositePropOptCount_eq_of_blockProb_eq_one`), while
  setting `m_l = 0` for `l ≠ k` remains Bayes optimal for all `0 ≤ a` and `0 ≤ b`
  (`Papers.arxiv_2202_14011.isBayesOptimalAt_compositePropReward_knownBlock`).

### 2. Indifference-zone penalty formula $g_2$ in Section 6 (`Class_part_reject_6.tex`, line 822)

* **Compiled source statement (`arXiv:2202.14011v1`, Section 6, lines 815--824)**: Equation (59)
  defines
  $$R(\mathcal{I}, i) = 1(i \in \mathcal{I}) - g_{k(i)}\left(|\mathcal{I}_{k(i), (-i)}|,\; |\mathcal{I}| - |\mathcal{I}_{k(i)}|,\; |\mathcal{I}|\right),$$
  and for the two-block indifference-zone reward (50) with $\mathcal{N}_1 = \{1, \ldots, N\}$
  and $\mathcal{N}_2 = \{N + 1\}$, the source prints on line 822:
  $$g_2(0, m_1, m) = 1(m = m_1 + 1) - r\, 1(m = m_1 \text{ and } m_2 = 0).$$
* **Note**: Here $m_2 = |\mathcal{I}_{2, (-i)}|$ is the first argument ($0$, because category
  $N + 1$ is the sole member of $\mathcal{N}_2$), $m_1 = |\mathcal{I}| - |\mathcal{I}_2|$ is the
  number of categories from block 1 in $\mathcal{I}$, and $m = |\mathcal{I}|$ is the total size
  of $\mathcal{I}$. The condition $m = m_1 \text{ and } m_2 = 0$ holds whenever $\mathcal{I} \subseteq \mathcal{N}_1$
  of *any* size ($|\mathcal{I}| = m_1$, including nonempty subsets of $\mathcal{N}_1$), rather than
  holding only when $\mathcal{I} = \emptyset$ ($m = 0$). Consequently, for every nonempty subset
  $\mathcal{I} \subseteq \{1, \ldots, N\}$ and true category $i = N + 1$, the compiled formula
  returns $0 - (0 - r) = r$ instead of $0$.
* **Lean counterexample**: `Papers.arxiv_2202_14011.exists_wrongCountReward_indiffPenaltyTwoCompiled_ne`
  in `Papers/arxiv_2202_14011/DiscussionExtensions.lean` proves that for any `N ≥ 1` and `r ≠ 0`,
  `wrongCountReward (indiffBlockOf N) (indiffPenaltyPair (indiffPenaltyTwoCompiled r)) {0} (Fin.last N) ≠ indiffReward N r {0} (Fin.last N)`.
* **Formalization**: Replacing the second indicator condition in $g_2$ with $m = 0$ (equivalently
  $m = 0 \land m_1 = 0 \land m_2 = 0$, implemented in `Papers.arxiv_2202_14011.indiffPenaltyTwo`) yields exact
  functional equality with the indifference-zone reward
  (`Papers.arxiv_2202_14011.wrongCountReward_eq_indiffReward`).

### 3. Ripley's reject-option reward equivalence in Section 3, Example 1 (`Class_part_reject_6.tex`, lines 208--237)

* **Compiled source statement (`arXiv:2202.14011v1`, Section 3, Example 1, lines 208--237)**:
  With $1/N < r < 1$, equation `(15)` defines Ripley's reward function
  $R(\mathcal{I}, i) = 1(i = j)$ for $\mathcal{I} = \{j\}$, $r$ for $\mathcal{I} = \mathcal{N}$,
  and $0$ for $|\mathcal{I}| \in \{0, 2, 3, \ldots, N - 1\}$. Line 218 states that `(15)` is
  equivalent to `(10)` ($R(\mathcal{I}, i) = 1(i \in \mathcal{I}) - g(|\mathcal{I}|)$) with
  penalty `(16)`: $g(1) = 0$, $g(m) = 1$ for $m = 2, \ldots, N - 1$, and $g(N) = 1 - r$.
* **Note**: Three clarifications are needed:
  1. Equation `(16)` omits $g(0)$; setting $g(0) = 0$ (matching Corollary 1, line 242) gives
     agreement at $|\mathcal{I}| = 0$, where $R(\emptyset, i) = 0 = 1(i \in \emptyset) - g(0)$.
  2. When $N = 1$, the branches $m = 1$ and $m = N$ in `(16)` collide and $1/N < r < 1$ is empty;
     requiring $N \ge 2$ excludes this degenerate case.
  3. When $N \ge 3$ and $2 \le |\mathcal{I}| \le N - 1$, equation `(15)` evaluates to $0$, whereas
     `(10)` with `(16)` evaluates to $1(i \in \mathcal{I}) - 1$ (which equals $-1$ whenever
     $i \notin \mathcal{I}$). Hence the two reward functions are not pointwise equal for $N \ge 3$,
     although they agree pointwise for $|\mathcal{I}| \in \{0, 1, N\}$ ($N \ge 2$) and identically
     for $N = 2$, and induce the exact same Bayes-optimal classifiers for $N \ge 2$ and $1/N < r$.
* **Lean counterexample**: `Papers.arxiv_2202_14011.exists_ne_ripleyReward_sizePenalizedReward` in
  `Papers/arxiv_2202_14011/OneBlock.lean` proves that for $N = 3$ and any `r : ℝ`,
  `ripleyReward r {0, 1} 2 ≠ sizePenalizedReward (ripleyPenalty 3 r) {0, 1} 2`.
* **Formalization**: `Papers.arxiv_2202_14011.ripleyPenalty` sets `ripleyPenalty N r 0 = 0`;
  `Papers.arxiv_2202_14011.ripleyReward_eq_sizePenalizedReward_of_card_mem` and
  `Papers.arxiv_2202_14011.ripleyReward_eq_sizePenalizedReward_two` prove pointwise equality on
  $|\mathcal{I}| \in \{0, 1, N\}$ ($2 \le N$) and at $N = 2$;
  `Papers.arxiv_2202_14011.sizePenalizedReward_ripleyPenalty_le_ripleyReward` gives
  `sizePenalizedReward (ripleyPenalty N r) ≤ ripleyReward r`; and
  `Papers.arxiv_2202_14011.isBayesOptimalAt_ripleyReward_iff_sizePenalizedReward` establishes
  exact equivalence at the level of Bayes optimality for `2 ≤ N` and `1 / N < r`.

## Source & Attribution

- **Title**: *Classification Under Partial Reject Options*
- **Author(s)**: Måns Karlsson, Ola Hössjer
- **Copyright**: Copyright © 2022 Måns Karlsson, Ola Hössjer (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2202.14011 (`arXiv:2202.14011v1`); arXiv math.ST (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, theorems, propositions, lemmas, corollaries, and theoretical examples
from Sections 2–6 of `Class_part_reject_6.tex` (`arXiv:2202.14011v1`)
are formalized under standard Lean axioms under `namespace Papers.arxiv_2202_14011`, together
with the species sample counts (`warblerCounts`, Table 1 `datatab`) and the four binary evaluation
rewards (`binaryPointReward`, `binaryBlockExactReward`, `binaryInclReward`, `binaryBlockInclReward`,
Table 2 `tab:reward`).

The empirical ornithological data-analysis computations in Section 5 and Appendix A (*Optimising
$\tilde{R}_1$ and $\tilde{R}_2$*) — namely raw `warbler` trait measurements, MCMC runs
and `optim` Nelder–Mead optimization in `R`/`mvtnorm`, numerical result tables (Tables 3–4:
`Tab:bdelta`, `Tab:bopt`), and empirical figures (Figure 1 `bbig`: `w1.pdf`, `w2.pdf`, `w3.pdf`;
Figure 2 `abig`: `w12.pdf`, `w22.pdf`, `w32.pdf`; Figure 3 `fig:2d`: `cp.pdf`) — are external
empirical computations outside the formalized theorem scope; the mathematical definitions and theorems
in Section 5 (`warblerCounts`, `warblerBlockSizes`, multivariate normal predictive densities,
almost-sure Monte Carlo convergence, leave-one-out cross-validation rates, binary reward
monotonicity/non-monotonicity, and CV weighting normalizations) are formalized in full.

## Section-to-Module Mapping

| Source Section | Module | Summary of Contents |
|:--- |:--- |:--- |
| Sections 2–6 | [`Papers/arxiv_2202_14011/`](Papers/arxiv_2202_14011/) | Six standalone section modules (no umbrella file) |
| Section 2 | [`StatisticalModel.lean`](Papers/arxiv_2202_14011/StatisticalModel.lean) | Bayesian finite-class model, simplex bounds on `bayesPosterior`, descending order statistics `orderedDesc`, value function `condValue`, expected reward disintegration, MAP optimality and $p_{(N)} < 1/2$ error dominance, and concrete 3-class witness |
| Section 3 (Examples 1–3) | [`OneBlock.lean`](Papers/arxiv_2202_14011/OneBlock.lean) | Permutation-invariant and size-penalized rewards, $m$-MP classifiers, top-$m$ majorization and Bayes optimality, Ripley reject option, discrete-convex penalty simplification, proportion-based rules, and conformal mixture score CDF / quantile coverage guarantees |
| Section 4 (Example 4) | [`MultiBlock.lean`](Papers/arxiv_2202_14011/MultiBlock.lean) | Block-partition projections, adjacent block intervals, block-invariant/block-penalized rewards, composite classifiers $\hat{I}_{\mathbf{m}}$, composite proportion-based rules, nonemptiness criteria, equal-cost reduction, and known-block ($P_k = 1$) behavior |
| Section 4 (Example 5) | [`IndifferenceZones.lean`](Papers/arxiv_2202_14011/IndifferenceZones.lean) | Normal unit-variance product likelihood and normalization, margin/indifference-zone Borel partition of $\mathbb{R}^N$, conditional class densities and Fubini unit-integral proof, non-membership of `indiffReward` in `blockPenalizedReward` ($N \ge 2$), Bayes optimality of `indiffOptClassifier`, and 3-block 4-category Bayesian witness |
| Section 5 | [`OrnithologicalCaseStudy.lean`](Papers/arxiv_2202_14011/OrnithologicalCaseStudy.lean) | Warbler counts (`409, 414, 41, 18`) and block partition (`![2, 1, 1]`), posterior tilted priors, MVN likelihood integrability, simultaneous SLLN Monte Carlo predictive and Bayes posterior convergence, LOO CV rates, binary reward chain $\tilde{R}_1 \le \dots \le \tilde{R}_4$, monotonicity for $\tilde{R}_3, \tilde{R}_4$, non-monotonicity counterexamples for $\tilde{R}_1, \tilde{R}_2$, $K = 1$ conformal link, $a = 0$ optimality for $\tilde{R}_2$, and CV weights |
| Section 6 | [`DiscussionExtensions.lean`](Papers/arxiv_2202_14011/DiscussionExtensions.lean) | Covariate-dependent quantile-regression cost monotonicity, wrong-category-count rewards with repaired indifference penalty `indiffPenaltyTwo` and compiling disproof of compiled line-822 `g₂`, multi-label MAP/inclusion Bayes optimality, and concrete witness |
| Appendix A | External empirical artifact (`fig:2d`, `cp.pdf`) | Empirical `R` `optim` Nelder–Mead contour plots of $\tilde{R}_1, \tilde{R}_2$ (theoretical $a = 0$ optimality for $\tilde{R}_2$ formalized in [`OrnithologicalCaseStudy.lean`](Papers/arxiv_2202_14011/OrnithologicalCaseStudy.lean)) |
| Formalization notes | `## Formalization Notes` | Documented discrepancies (Ripley reward in Section 3 Example 1; $b = 0$ known-block case in Section 4; $g_2$ indicator in Section 6) with Lean counterexamples and adjusted formulations |
