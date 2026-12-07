# Online and Semi-Online Scheduling on Two Hierarchical Machines with a Common Due Date to Maximize the Total Early Work

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Online and semi-online scheduling on two hierarchical machines with a common due date to maximize the total early work* (`arXiv:2209.08704v1`).

## Source & Attribution

- **Title**: *Online and semi-online scheduling on two hierarchical machines with a common due date to maximize the total early work*
- **Author(s)**: Man Xiao, Xiaoqiao Liu, Weidong Li, Xin Chen, Malgorzata Sterna, Jacek Blazewicz
- **Copyright**: Copyright © 2022 Man Xiao, Xiaoqiao Liu, Weidong Li, Xin Chen, Malgorzata Sterna, Jacek Blazewicz (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2209.08704 (`arXiv:2209.08704v1`); arXiv cs.DS (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, algorithms, lower bounds, competitive-ratio upper bounds, and tightness/non-vacuity witnesses across Sections 2–5 of `arXiv:2209.08704v1` are formalized and proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), building on `PaperLib.Optimization.Scheduling.EarlyWork` for parallel-machine early work foundations.

## Module Structure

- [`Papers/arxiv_2209_08704.lean`](Papers/arxiv_2209_08704/): Root umbrella importing all submodules.
- [`Papers/arxiv_2209_08704/Defs.lean`](Papers/arxiv_2209_08704/Defs.lean): Two-machine grade-of-service scheduling model ($M_1$ general, $M_2$ high-hierarchy only), machine loads $L_1, L_2$, total early work $X = \min\{L_1, d\} + \min\{L_2, d\}$ bridged to `Scheduling.parallelEarlyWork`, optimal offline criterion value $C^{OPT}$, **Lemma 1** ($C^{OPT} \le \min\{T, 2d\} \le d + T/2$), non-anticipative online and semi-online algorithm structures, and competitive-ratio predicates.
- [`Papers/arxiv_2209_08704/PureOnline.lean`](Papers/arxiv_2209_08704/PureOnline.lean): Section 3 ($P2 \mid GoS, online, d_j = d \mid \max(X)$) — **Theorem 2** ($\sqrt{2}$ lower bound), **Algorithm 1**, and **Theorem 3** ($\sqrt{2}$ upper bound).
- [`Papers/arxiv_2209_08704/TotalTime.lean`](Papers/arxiv_2209_08704/TotalTime.lean): Section 4 ($P2 \mid GoS, online, d_j = d, T \mid \max(X)$) — **Theorem 4** ($4/3$ lower bound), **Algorithm 2**, and **Theorem 5** ($4/3$ upper bound).
- [`Papers/arxiv_2209_08704/MaxJob.lean`](Papers/arxiv_2209_08704/MaxJob.lean): Section 5 ($P2 \mid GoS, online, d_j = d, \Delta \mid \max(X)$ for $\Delta \in \{p_{\max}, p_{\max,1}, p_{\max,2}\}$) — general $p_{\max}$ lower bound ($\sqrt{2}$), **Theorem 6** ($6/5$ lower bound for $p_{\max,1}$), **Algorithm 3**, **Theorem 7** ($6/5$ upper bound), **Theorem 8** ($\sqrt{5}-1$ lower bound for $p_{\max,2}$), **Algorithm 4**, and **Theorem 9** ($\sqrt{5}-1$ upper bound).
- `## Formalization Notes`: Formalization formalization notes (`None.`).

## Result Correspondence

| Paper Item (`arXiv:2209.08704v1`) | Lean 4 Declaration (`namespace Papers.arxiv_2209_08704`) |
|:--- |:--- |
| Lemma 1 ($C^{OPT} \le \min\{T, 2d\} \le d + T/2$) | `lemma1_optEarlyWork_le_min`, `lemma1_min_le_d_add_half_total`, `lemma1` |
| Theorem 2 (pure online lower bound $\sqrt{2}$) | `theorem2_pureOnline_witness`, `theorem2_pureOnline_lower_bound` |
| Algorithm 1 | `alg1Step`, `alg1` |
| Theorem 3 (Algorithm 1 upper bound $\sqrt{2}$) | `theorem3_alg1_competitive_ratio`, `theorem3_alg1_competitive_ratio_div` |
| Theorem 4 (known $T$ lower bound $4/3$) | `theorem4_totalTime_witness`, `theorem4_totalTime_lower_bound` |
| Algorithm 2 | `alg2Step`, `alg2` |
| Theorem 5 (Algorithm 2 upper bound $4/3$) | `theorem5_alg2_competitive_ratio`, `theorem5_alg2_competitive_ratio_div` |
| Section 5 remark (known $p_{\max}$ lower bound $\sqrt{2}$) | `section5_maxProc_witness`, `section5_maxProc_lower_bound` |
| Theorem 6 (known $p_{\max,1}$ lower bound $6/5$) | `theorem6_maxLow_witness`, `theorem6_maxLow_lower_bound` |
| Algorithm 3 | `alg3Step`, `alg3` |
| Theorem 7 (Algorithm 3 upper bound $6/5$) | `theorem7_alg3_competitive_ratio`, `theorem7_alg3_competitive_ratio_div` |
| Theorem 8 (known $p_{\max,2}$ lower bound $\sqrt{5}-1$) | `theorem8_maxHigh_witness`, `theorem8_maxHigh_lower_bound` |
| Algorithm 4 | `alg4Step`, `alg4` |
| Theorem 9 (Algorithm 4 upper bound $\sqrt{5}-1$) | `theorem9_alg4_competitive_ratio`, `theorem9_alg4_competitive_ratio_div` |
