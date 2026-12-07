# A Strengthening of Freiman's $3k-4$ Theorem (`arXiv:2204.09816`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *A strengthening of Freiman's 3k-4 theorem*
- **Author(s)**: Bela Bollobas, Imre Leader, Marius Tiba
- **Copyright**: Copyright © 2022 Bela Bollobas, Imre Leader, Marius Tiba (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2204.09816 (`arXiv:2204.09816v1`); arXiv math.CO (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This repository contains a Lean 4 formalization of Béla Bollobás, Imre Leader, and Marius Tiba, *A Strengthening of Freiman's $3k-4$ Theorem* ([arXiv:2204.09816v1](https://arxiv.org/abs/2204.09816)).

Freiman's $3k-4$ theorem characterizes pairs of finite subsets $A, B \subseteq \mathbb{Z}$ of equal size whose full sumset $A + B$ has cardinality close to $2|A| - 1$. Bollobás, Leader, and Tiba proved that the global hypothesis on $A + B$ can be replaced by a uniform bound on sumsets with four-element subsets of $B$: there exist absolute constants $c, \varepsilon_0 > 0$ such that for every $\varepsilon < \varepsilon_0$, if $A, B \subseteq \mathbb{Z}$ are finite nonempty subsets with $n = |A| = |B|$ satisfying
$$
  |A + \{b_1, b_2, b_3, b_4\}| \le (2 + \varepsilon)n - 1
$$
for all $b_1, b_2, b_3, b_4 \in B$, then there exist integer arithmetic progressions $P$ and $Q$ of the same common difference and cardinality $\lfloor (1 + \varepsilon + c\varepsilon^2)n \rfloor$ such that $B \subseteq Q$ and $|A \triangle P| \le c\varepsilon n$.

## Modules

- [`Papers.arxiv_2204_09816`](Papers/arxiv_2204_09816/): Umbrella module exporting the full paper formalization.
- [`Papers.arxiv_2204_09816.Prerequisites`](Papers/arxiv_2204_09816/Prerequisites.lean): Modular projections `projZMod`, residue-class fibres `fibre`, the two-translate projection lower bound Eq. (1) (`card_add_pair_zero_ge`), Lemma 5 (`lem8_2`), Theorem 4 (`technical_three_translates_Z`), Lemma 6 (`residue_vs2`), expectation identity Eq. (2) (`intro_three_translates_Z_expectation`), Theorem 1 (`intro_three_translates_Z`), Theorem 7 (`strengthening_of_three_translates`), and Theorem 3 (`equality_four_translates_expectation`, `equality_four_translates`).
- [`Papers.arxiv_2204_09816.WeakStability`](Papers/arxiv_2204_09816/WeakStability.lean): Lemma 10 (`lemma10_claimA`, `lemma10_claimB`, `lemma10_proj_lower_tight`, `lemma10_proj_lower`), Lemma 11 (`lemma11_claimA`, `lemma11_claimB`, `lemma11_Q_approx`), Lemma 12 (`lemma12_A_approx`), and Theorem 8 (`weak_linear_stability_four_translates`).
- [`Papers.arxiv_2204_09816.TechnicalStability`](Papers/arxiv_2204_09816/TechnicalStability.lean): Case 1 and Case 2 expectation bounds (`technicalStability_claimA`, `technicalStability_claimB`) and the quantitative boosting theorem, Theorem 9 (`stab_technical`).
- [`Papers.arxiv_2204_09816.MainResult`](Papers/arxiv_2204_09816/MainResult.lean): Theorem 2 (`linear_stability_four_translates`), its positive-step symmetric-difference strengthening (`linear_stability_four_translates_pos_step`), Conjecture 13 (`three_translates_stability_conjecture`, recalled from `Finset.ThreeTranslatesStabilityConjecture`), and a joint non-vacuity witness (`linear_stability_four_translates_nonvacuous`).
- Supporting reusable integer arithmetic progression, minimal sumset rigidity, `ZMod m` subgroup lifting, balanced tail shift, and three-translate stability conjecture infrastructure in [`PaperLib.Combinatorics.Additive.IntProgression`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/Additive/IntProgression.lean) (extending `Finset.intArithProg` from `PaperLib.Combinatorics.Additive.InverseLittlewood`).

## Conditional Hypotheses

- **Explicit conjecture/preprint hypotheses (not kernel axioms):** `Papers.arxiv_2204_09816.three_translates_stability_conjecture` (`Finset.ThreeTranslatesStabilityConjecture`) defines the open three-translates stability conjecture (Conjecture 13) as a `Prop` rather than asserting an axiom.

## Formalization Notes

- **Proof structure for Theorem 2 (`linear_stability_four_translates`)**: In the informal proof sketch of Theorem 2, the paper outlines applying Theorem 9 twice after Theorem 8. Because Theorem 8 yields $\delta(\varepsilon) = \Theta(\varepsilon^{1/8})$, two applications give $\nu_2 = \varepsilon + O(\varepsilon^{9/8})$, whereas three applications of Theorem 9 yield $\mu_3 \le c\varepsilon$ and $\nu_3 \le \varepsilon + c\varepsilon^2$ directly without altering any theorem statement or hypothesis.
- **Explicit non-degeneracy hypotheses**: In Theorem 4 (`technical_three_translates_Z`), Lemma 5 (`lem8_2`), and Theorem 7 (`strengthening_of_three_translates`), the formalization makes explicit the paper's implicit assumption `2 ≤ #B` (ensuring `B \ {m}` is nonempty and `#B - 1 ≠ 0` in the expectation denominator); similarly, the expectation part of Theorem 3 (`equality_four_translates_expectation`) makes explicit `3 ≤ #B` so `B \ {0, m}` is nonempty.
