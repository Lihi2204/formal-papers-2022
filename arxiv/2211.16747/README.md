# Approximate Minimum Cuts and Their Enumeration (`arXiv:2211.16747`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Approximate minimum cuts and their enumeration*
- **Author(s)**: Calvin Beideman, Karthekeyan Chandrasekaran, Weihang Wang
- **Copyright**: Copyright © 2022 Calvin Beideman, Karthekeyan Chandrasekaran, Weihang Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2211.16747 (`arXiv:2211.16747v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This package formalizes Calvin Beideman, Karthekeyan Chandrasekaran, and Weihang Wang, *Approximate minimum cuts and their enumeration* (`arXiv:2211.16747`) unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external axioms.

Every $\alpha$-approximate minimum cut $(U, \overline{U})$ ($\alpha \ge 1$) in a finite connected simple graph $G = (V, E)$ with positive edge costs $c : E \to \mathbb{R}_{>0}$ is proved to be the **unique** minimum $(S, T)$-terminal cut for some disjoint nonempty subsets $S \subseteq U$ and $T \subseteq \overline{U}$ of cardinalities $|S|, |T| \le \lfloor 2\alpha \rfloor + 1$. Consequently, the number of $\alpha$-approximate minimum cuts in an $n$-vertex connected graph is at most $n^{2\lfloor 2\alpha \rfloor + 2} \le n^{4\alpha + 2}$, and they are all enumerated by iterating over at most $n^{4\alpha + 2}$ minimum $(S, T)$-terminal cut problems.

The formalization reuses Mathlib's `SimpleGraph` and `SimpleGraph.cycleGraph` together with TauCeti's symmetric submodular cut-capacity and terminal-cut API (`TauCeti.pairCutCapacity`, `TauCeti.isSymmSubmodular_pairCutCapacity`, and `TauCeti.TerminalCut`). Lemma 1.1 (Kamidoi–Yoshida–Nagamochi / Chandrasekaran–Chekuri uncrossing) is proved directly under standard Lean axioms via multiplicity level-set edge counting.

## Module Structure

- `Papers/arxiv_2211_16747.lean`: root module re-exporting all submodules.
- `Papers/arxiv_2211_16747/Defs.lean`: cut edges `cutEdges`, cut value `cutVal`, minimum cut value `minCutVal`, `IsApproxMinCut`, `(S, T)`-terminal cuts (`IsTerminalCut`, `IsMinTerminalCut`, `IsUniqueMinTerminalCut`), and source-minimal minimum terminal cuts (`sourceMinimalMinTerminalCut`, `existsUnique_isSourceMinimalMinTerminalCut`).
- `Papers/arxiv_2211_16747/Uncrossing.lean`: partition functional `sigmaVal`, Inequality `(1)` (`sum_cutVal_le_sigmaVal`), and Lemma 1.1 (`uncrossing_lemma`, `uncrossing_lemma_inf`).
- `Papers/arxiv_2211_16747/MainTheorem.lean`: Proposition 2.1, Claim 2.1, Lemma 2.1, Theorem 2.1, Corollary 2.1, Theorem 1.1, and Remark 1.1 counting and enumeration bounds.
- `Papers/arxiv_2211_16747/Tightness.lean`: Remark 1.2 tightness analysis on `SimpleGraph.cycleGraph n` (`n ≥ 4α`), explicit tight cut family `tightCycleCut`, formalization-note counterexample on `cycleGraph 6`, and non-vacuity witnesses.

## Main Results

All declarations live in `namespace Papers.arxiv_2211_16747`.

| Source item (`main.tex`) | Lean declaration(s) |
| :--- | :--- |
| Section 1.1 (source-minimal min terminal cut, lines 200–203) | `existsUnique_isSourceMinimalMinTerminalCut` |
| Section 1.1 (symmetry & submodularity, line 205) | `cutVal_compl`, `isSymmSubmodular_cutVal`, `cutVal_union_add_cutVal_inter_le` |
| Inequality `(1)` (`\eqref{eq:sigma-lower-bound}`, lines 219–222) | `sum_cutVal_le_sigmaVal` |
| Lemma 1.1 (, lines 226–243) | `uncrossing_lemma`, `uncrossing_lemma_inf` |
| Theorem 2.1 (, lines 259–270) | `exists_source_terminals_unique_min_cut` |
| Proposition 2.1 (, lines 272–278) | `unique_min_terminal_cut_of_transversal` |
| Claim 2.1 (, lines 290–304) | `cutVal_le_and_mem_of_sourceMinimal` |
| Lemma 2.1 (, lines 280–326) | `card_minimal_transversal_le` |
| Corollary 2.1 (, lines 330–334) | `exists_sink_terminals_unique_min_cut` |
| Theorem 1.1 (, lines 124–134, 338–364) | `exists_terminals_unique_min_cut` |
| Remark 1.1 (count & enumeration bound, lines 139–141) | `card_approxMinCuts_le_nat_pow`, `card_approxMinCuts_le_rpow`, `card_smallTerminalPairs_le_rpow`, `enumeratedApproxMinCuts_eq_approxMinCuts` |
| Remark 1.2 (cycle tightness, lines 143–155) | `minCutVal_cycleGraph`, `isUniqueMinTerminalCut_cycleGraph_iff`, `two_mul_le_card_of_isUniqueMinTerminalCut_cycleGraph`, `isUniqueMinTerminalCut_cycleGraph_eq_of_card_eq`, `tightCycleCut_spec` |

## Formalization Notes

- **Remark 1.2 (`main.tex:146-154`, `arXiv:2211.16747`)**: For an $n$-vertex cycle graph $C_n$ ($n \ge 4\alpha$, $\alpha \in \mathbb{Z}_{>0}$) with unit edge costs and a cut $(U, \overline{U})$ of value $2\alpha$ whose $G - \delta(U)$ components each have at least $2$ vertices, Remark 1.2 states that the endpoint sets $S_0 = \{v \in U : v \text{ is an end vertex of an edge in } \delta(U)\}$ and $T_0 = \{v \in \overline{U} : v \text{ is an end vertex of an edge in } \delta(U)\}$ are "the only choice of $S$ and $T$" for which $(U, \overline{U})$ is the unique minimum $(S, T)$-terminal cut. When $n > 4\alpha$, at least one component of $G - \delta(U)$ has $\ge 3$ vertices, so any pair $(S, T)$ satisfying $S_0 \subseteq S \subseteq U$ and $T_0 \subseteq T \subseteq \overline{U}$ also uniquely recovers $(U, \overline{U})$:
  - **Counterexample witness**: `Papers.arxiv_2211_16747.cycleGraph_six_nonunique_terminal_choice` proves on `SimpleGraph.cycleGraph 6` with $\alpha = 1$ and $U = \{0, 1, 2\}$ that all hypotheses of Remark 1.2 hold, $S_0 = \{0, 2\}$ and $T_0 = \{3, 5\}$, yet $S = U = \{0, 1, 2\} \neq S_0$ with $T = T_0$ also makes $(U, \overline{U})$ the unique minimum $(S, T)$-terminal cut.
  - **Sharp characterization and tightness**: `Papers.arxiv_2211_16747.isUniqueMinTerminalCut_cycleGraph_iff` proves that $(U, \overline{U})$ is the unique minimum $(S, T)$-terminal cut if and only if $S_0 \subseteq S \subseteq U$ and $T_0 \subseteq T \subseteq \overline{U}$ (so $(S_0, T_0)$ is the unique inclusion-minimal choice, and literally unique when $n = 4\alpha$, proved in `isUniqueMinTerminalCut_cycleGraph_eq_of_card_eq`). Remark 1.2's intended conclusion $|S|, |T| \ge 2\alpha$ holds for all $n \ge 4\alpha$ (`two_mul_le_card_of_isUniqueMinTerminalCut_cycleGraph`), with an explicit cut family proved for every $\alpha \ge 1$ and $n \ge 4\alpha$ (`tightCycleCut_spec`).
