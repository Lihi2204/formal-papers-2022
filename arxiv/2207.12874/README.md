# A Bipartite Version of the Erdős–McKay Conjecture (`arxiv-2207.12874`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *A bipartite version of the Erd\H{o}s $-$ McKay conjecture*
- **Author(s)**: Eoin Long, Laurentiu Ploscaru
- **Copyright**: Copyright © 2022 Eoin Long, Laurentiu Ploscaru (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2207.12874 (`arXiv:2207.12874v2`); arXiv math.CO (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, intermediate lemmas, propositions, and theorems from the compiled manuscript
(`main.tex`, `arXiv:2207.12874v2`) are formalized strictly inside
`namespace Papers.arxiv_2207_12874`.

Because the unbalanced small-part regime (e.g., `Fin N ⊕ Fin 3` with empty graph `⊥` and `C = 2`)
admits counterexamples to the literal unguarded statement of Theorem 1.2 and
Section 2 Observation 2 in the source preprint (documented with compiling Lean counterexamples
in [`Errata.lean`](Papers/arxiv_2207_12874/Errata.lean) and [Formalization Notes](#formalization-notes)), the formalization provides:

- [`main_theorem_balanced`](Papers/arxiv_2207_12874/MainTheorem.lean): the unconditional balanced bipartite theorem
  (`|V₁| = |V₂|`, matching the abstract of the preprint) for all part sizes;
- [`main_theorem`](Papers/arxiv_2207_12874/MainTheorem.lean) / [`main_theorem_large`](Papers/arxiv_2207_12874/MainTheorem.lean): the general
  bipartite theorem with the required lower-part threshold `n₀ ≤ |V₁|, |V₂|`;
- [`rich_lemma`](Papers/arxiv_2207_12874/RichnessDiversity.lean) and [`rich_properties`](Papers/arxiv_2207_12874/RichnessDiversity.lean): using
  the repaired `(δ, ε)`-bipartite-richness threshold `ε |W|` rather than `ε |V_{3-i}|`;
- [`lem_interval_of_sizes`](Papers/arxiv_2207_12874/IntervalOfSizes.lean): proved with the corrected negative replacement
  sign `-deg-diff^W(p)` for pair-matchings.

## Module Map

| Module | Source Coverage | Key Declarations |
| :--- | :--- | :--- |
| [`Defs.lean`](Papers/arxiv_2207_12874/Defs.lean) | Sec. 1 defs & notation | `homNum`, `IsBipartiteHomoFree`, `IsBipartiteRamsey`, `bipartiteInduce`, `inducedEdgeSizes` |
| [`Neighborhoods.lean`](Papers/arxiv_2207_12874/Neighborhoods.lean) | Sec. 1 bipartite quantities | `bipartiteEdgeCount`, `bipartiteEdgeDensity`, `bipDeg`, `bipDiv`, `bipDivb`, `bipDegDiff` |
| [`Observations.lean`](Papers/arxiv_2207_12874/Observations.lean) | Sec. 2 Observations 1–2 | `IsBipartiteRamsey.bipartiteInduce_rpow`, `IsBipartiteRamsey.card_le_of_card_le`, `exists_card_le_rpow_of_isBipartiteRamsey`, `exists_card_le_mul_rpow_of_isBipartiteRamsey`, `bipartiteRamseyWitness` |
| [`MarkovModular.lean`](Papers/arxiv_2207_12874/MarkovModular.lean) | Sec. 2.3 Markov chain & modular sets | `markovChain_tendsto_stationary`, `exists_card_uniformSubset_finset_modEq_bounds` |
| [`BiasedLittlewoodOfford.lean`](Papers/arxiv_2207_12874/BiasedLittlewoodOfford.lean) | Sec. 2.3 Theorem 2.9 | `biasedBoolCubeMeasure`, `biased_littlewood_offord_le`, `biased_littlewood_offord_le_of_iIndepFun` |
| [`SumsetTools.lean`](Papers/arxiv_2207_12874/SumsetTools.lean) & [`Sumsets.lean`](Papers/arxiv_2207_12874/Sumsets.lean) | Sec. 2.4 Lemma 2.12 | `exists_arithProg_subset_sumset`, `exists_arithProg_subset_sumset_of_two_le` |
| [`DensityControl.lean`](Papers/arxiv_2207_12874/DensityControl.lean) | Sec. 2.1 density & private neighborhoods | `density_lemma`, `increasing_set_corr`, `private_ngh_lemma` |
| [`RichnessDiversity.lean`](Papers/arxiv_2207_12874/RichnessDiversity.lean) | Sec. 2.2 richness & diversity | `IsBipartiteRich`, `rich_lemma`, `IsBipartiteDiverse`, `IsPairDiverse`, `rich_properties` |
| [`PairStructures.lean`](Papers/arxiv_2207_12874/PairStructures.lean) | Sec. 3.1 pair-stars & pair-matchings | `PairStar`, `PairMatching`, `exists_pairStar_or_pairMatching` |
| [`SmallDegreeProb.lean`](Papers/arxiv_2207_12874/SmallDegreeProb.lean) | Sec. 3.2 Lemma 3.2 | `small_prob_same_degree_pair`, `small_prob_same_degree_orderedPair` |
| [`DegreeControl.lean`](Papers/arxiv_2207_12874/DegreeControl.lean) | Sec. 3.2 random-subset windows | `pairStarWindow`, `pairMatchingWindow`, `lemma_good_star`, `lemma_good_matching` |
| [`ModularObstructions.lean`](Papers/arxiv_2207_12874/ModularObstructions.lean) | Sec. 3.3 Lemma 3.5 | `modular_lem` |
| [`IntervalOfSizes.lean`](Papers/arxiv_2207_12874/IntervalOfSizes.lean) | Sec. 3.4 Lemma 3.6 | `lem_interval_of_sizes` |
| [`MainTheorem.lean`](Papers/arxiv_2207_12874/MainTheorem.lean) | Sec. 1 & 3.4 Theorem 1.2 | `main_theorem_large`, `main_theorem_balanced`, `main_theorem`, `main_theorem_witness_check` |
| [`Errata.lean`](Papers/arxiv_2207_12874/Errata.lean) | Source discrepancy counterexamples | `erratum_main_theorem_counterexample`, `erratum_observation_two_counterexample`, `erratum_literal_richness_counterexample`, `erratum_pairMatching_replace_sign` |

## Formalization Notes

This section records three statement/sign discrepancies identified while formalizing Eoin Long and
Laurențiu Ploscaru, *A bipartite version of the Erdős–McKay conjecture*
(`main.tex`, `arXiv:2207.12874v2`; each remains unchanged in the
`v2` revision). Each item below is accompanied by compiling counterexamples on canonical
bipartite-graph carriers in [`Errata.lean`](Papers/arxiv_2207_12874/Errata.lean) and a repaired theorem or definition
proved under standard Lean axioms.

---

### 1. Small-Part Threshold in Theorem 1.2 and Observation 2

- **Compiled source location**: `main.tex` (`arXiv:2207.12874v2`),
  Theorem 1.2 (lines 189–191) and Section 2 Observation 2 (lines 215–220; moved
  from the introduction in `v1`).
- **Discrepancy**: Theorem 1.2 is stated for any $C$-bipartite-Ramsey graph
  $G = (V_1, V_2, E)$ without a lower bound on $\min(|V_1|, |V_2|)$ or a balance assumption
  $|V_1| = |V_2|$ (whereas the abstract restricts to balanced $n \times n$ bipartite graphs and the
  proof assumes $|V_1| \ge |V_2|$ with $|V_2|$ sufficiently large). Similarly, Observation 2 asserts
  $|V_1| \le |V_2|^{O_C(1)}$ whenever $|V_1| \ge |V_2|$ without guarding the range where
  $2 C \log_2 |V_2| > |V_2|$.
- **Counterexample**: Fix $C = 2$ and $V_2 = \mathrm{Fin}\ 3$. Since $2 \log_2 3 > 3$, any
  $t_2 \ge 2 \log_2 3$ satisfies $t_2 > 3 = |V_2|$, so the empty bipartite graph
  $\bot$ on $\mathrm{Fin}\ N \oplus \mathrm{Fin}\ 3$ is $2$-bipartite-Ramsey for every $N \in \mathbb{N}$
  (`bot_fin_three_isBipartiteRamsey` in [`Errata.lean`](Papers/arxiv_2207_12874/Errata.lean)), while
  $\{e(\bot[U]) : U \subset V(\bot)\} = \{0\}$ (`inducedEdgeSizes_bot`). For any $\alpha > 0$,
  taking $N = \lceil (3\alpha)^{-1} \rceil$ satisfies $1 \le \alpha |V_1| |V_2|$ while
  $1 \notin \{0\}$ (`erratum_main_theorem_counterexample`), and $N$ grows arbitrarily faster than
  any power $|V_2|^K = 3^K$ (`erratum_observation_two_counterexample`).
- **Resolution**: [`main_theorem_balanced`](Papers/arxiv_2207_12874/MainTheorem.lean) proves the balanced case
  ($|V_1| = |V_2|$) for all vertex sizes, [`main_theorem`](Papers/arxiv_2207_12874/MainTheorem.lean) /
  [`main_theorem_large`](Papers/arxiv_2207_12874/MainTheorem.lean) prove the general theorem under the threshold
  $n_0 \le |V_1|, |V_2|$, and [`IsBipartiteRamsey.card_le_of_card_le`](Papers/arxiv_2207_12874/Observations.lean) proves
  Observation 2 under the threshold $2 \le |V_2| \implies 2 \lceil C \log_2 |V_2| \rceil \le |V_2|$.

---

### 2. Threshold in the Definition of $(\delta, \varepsilon)$-Bipartite-Richness

- **Compiled source location**: `main.tex` (`arXiv:2207.12874v2`),
  Section 2.2, Definition 2.4 of $(\delta, \varepsilon)$-bipartite-richness (lines 276–278), compared
  with Lemma 2.5 (lines 282–290) and Lemma 2.8 (lines 306–322).
- **Discrepancy**: In lines 276–278, the printed definition checks whether
  $|N(v) \cap W| \le \varepsilon |V_{3-i}|$ or $|\overline{N}(v) \cap W| < \varepsilon |V_{3-i}|$
  rather than $\varepsilon |W|$. The proofs of Lemma 2.5 (line 287:
  $|N(v) \cap U_1| < \varepsilon |U_1|$) and Lemma 2.8 (line 318:
  $\varepsilon |N(v)|$; line 321: $\varepsilon |\mathrm{divb}(\mathbf{p})|$, where `v2` also
  corrected $|V_1|^{0.5}$ to $|V_1|^{1/5}$) use $\varepsilon |W|$.
  Moreover, under the literal threshold $\varepsilon |V_{3-i}|$, an unbalanced bipartite graph
  with $|V_1| \ll |V_2|$ makes $\varepsilon |V_2| \ge |W|$ for subsets $W \subseteq V_1$ of size
  $\lceil \delta |V_1| \rceil$, so no graph can satisfy the literal condition.
- **Counterexample**: [`not_isLiteralBipartiteRich_of_ceil_le`](Papers/arxiv_2207_12874/Errata.lean) proves that whenever
  $2 \le |V_2|$, $\delta \le 1$, and $\lceil \delta |V_1| \rceil \le \varepsilon |V_2|$, no graph
  on $V_1 \oplus V_2$ satisfies `IsLiteralBipartiteRich G δ ε`; [`erratum_literal_richness_counterexample`](Papers/arxiv_2207_12874/Errata.lean)
  instantiates this on $\mathrm{Fin}\ 2 \oplus \mathrm{Fin}\ 32$ with $\delta = 1/2$ and
  $\varepsilon = 1/10$.
- **Resolution**: [`IsBipartiteRichOneSide`](Papers/arxiv_2207_12874/RichnessDiversity.lean) and [`IsBipartiteRich`](Papers/arxiv_2207_12874/RichnessDiversity.lean)
  use the threshold $\varepsilon |W|$ with symmetric non-strict inequality ($\le$) on both $G$ and its
  bipartite complement, matching Lemma 2.5 (`rich_lemma`) and Lemma 2.8
  (`rich_properties`).

---

### 3. Replacement Sign for Pair-Matchings in Lemma 3.6

- **Compiled source location**: `main.tex` (`arXiv:2207.12874v2`),
  Section 3.1 (lines 449–455) and Section 3.4, proof of Lemma 3.6
  (lines 620–630).
- **Discrepancy**: In lines 451–455, an $\varepsilon$-pair-matching consists of ordered pairs
  $\mathbf{p}_i = (x_i, y_i)$ with $d_G(x_i) \ge d_G(y_i)$, head $H(\mathcal{P}_M) = \{x_i\}$, and
  $\operatorname{deg-diff}^W(\mathbf{p}_i) = d_G^W(x_i) - d_G^W(y_i)$. In lines 624–627,
  removing $x$ from $V_1^{\mathrm{init}}$ and adding $y$ actually shifts the edge count into $W$ by
  $d_G^W(y) - d_G^W(x) = -\operatorname{deg-diff}^W(\mathbf{p})$ rather than
  $+\operatorname{deg-diff}^W(\mathbf{p})$ (the formula holds if $y$ replaces $x$ via $-\mathbf{A}_i$,
  or equivalently if $\mathbf{p}$ is oriented in the opposite direction or $y_i$ lies in the head).
- **Counterexample**: [`bipartiteEdgeCount_pairMatching_head_replace`](Papers/arxiv_2207_12874/Errata.lean) proves that
  replacing $(P.\mathrm{pairs}\ i).1 \in P.\mathrm{head}$ by $(P.\mathrm{pairs}\ i).2$ changes the
  edge count by $-\mathrm{bipDegDiff}\ G\ W\ x_i\ y_i$. Concrete witnesses on
  $\mathrm{Fin}\ 2 \oplus \mathrm{Fin}\ 2$ (`erratum_pairMatching_replace_sign`, degree difference
  $1$) and $\mathrm{Fin}\ 2 \oplus \mathrm{Fin}\ 4$ (`erratum_pairMatching_replace_sign_degDiff_two`,
  degree difference $2$) show that the replaced edge count differs from the $+$-signed expression.
- **Resolution**: [`IntervalOfSizes.lean`](Papers/arxiv_2207_12874/IntervalOfSizes.lean) negates the window set (`(pairMatchingWindow G P W).image Neg.neg` via `BlockStruct.signedWindow`,
  using $-a$ for $a \in A_{\mathcal{P}_i}^W$) so that every additive shift matches the exact change in
  `bipartiteEdgeCount`.
