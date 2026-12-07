# Isometries of Combinatorial Tsirelson Spaces (`arXiv:2209.00113v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Isometries of combinatorial Tsirelson spaces*
- **Author(s)**: Natalia Maślany
- **Copyright**: Copyright © 2023 Natalia Maślany (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2209.00113 (`arXiv:2209.00113v3`); DOI: [`10.1090/proc/16465`](https://doi.org/10.1090/proc/16465); *Proceedings of the American Mathematical Society*
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

This repository formalizes all results of `arXiv:2209.00113v3` unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero additional axioms.

The formalization is built on canonical carriers from `Mathlib`, `TauCeti` (`UnconditionalSchauderBasis`), and the general combinatorial Tsirelson library in `PaperLib.Analysis.CombinatorialTsirelson`:

- `PaperLib.Analysis.CombinatorialTsirelson.RegularFamily`: hereditary, spreading, and compact (regular) families of finite subsets of $\mathbb{N}_+$, maximal sets, and $\mathcal{S}_1$.
- `PaperLib.Analysis.CombinatorialTsirelson.SchreierFamily`: countable-ordinal Schreier families $\mathcal{S}_\alpha$ ($\alpha < \omega_1$) with nested fundamental sequence systems, regularity, and unique maximal initial segments.
- `PaperLib.Analysis.CombinatorialTsirelson.SchreierAverages`: convex-average separation for higher-order Schreier families $\mathcal{S}_\alpha$ ($2 \le \alpha < \omega_1$) along strict monotone sequences.
- `PaperLib.Analysis.CombinatorialTsirelson.Space`: combinatorial Tsirelson Banach spaces $T[\theta, \mathcal{F}]$, canonical unit vector basis $(e_i)_{i \ge 1}$, coordinate functionals, block projections, implicit norm identity $\|x\| = \max\{\|x\|_\infty, \|x\|_T\}$, block lower bounds, and 1-unconditional Schauder basis structure.
- `PaperLib.Analysis.CombinatorialTsirelson.WeakNull`: weak nullity of $(e_i)_{i \ge 1}$ and $(U e_i)_{i \ge 1}$ in $T[\theta, \mathcal{S}_\alpha]$, and finitely supported block approximations.

## Paper-to-Module Mapping (`namespace Papers.arxiv_2209_00113`)

| Paper Reference | Mathematical Content | Lean Module & Declarations |
|---|---|---|
| Section 1, Theorem A & Section 3 | Characterization of linear isometries on $T[\theta, \mathcal{S}_1]$ ($\theta \in (0, 1/2]$) as signed permutations on $\{1, \dots, \lceil \theta^{-1} \rceil\}$ and signed diagonal operators on $\{i > \lceil \theta^{-1} \rceil\}$ | `Papers.arxiv_2209_00113.SchreierOneIsometries`: `schreierOne_isometry_preserves_initial_span`, `schreierOne_isometry_initial_perm`, `schreierOne_isometry_tail_sign`, `theorem_A`, `theorem_A_linearIsometry` |
| Section 4 (Schreier-family combinatorics) | Maximal-set exclusion in $\mathcal{F}[1]$, intermediate ordinal bridge $\mathcal{S}_\alpha \leftrightarrow \mathcal{S}_\gamma[1]$, and block-minima regrouping | `Papers.arxiv_2209_00113.SchreierCombinatorics`: `not_insert_lt_of_union_maximal_schreierSucc`, `exists_intermediate_schreier_ordinal`, `bmin_image_mem_schreierSucc` |
| Section 1, Theorem B & Section 4 | Characterization of linear isometries on $T[\theta, \mathcal{S}_\alpha]$ ($\theta \in (0, 1/2]$, $2 \le \alpha < \omega_1$) as coordinatewise sign changes $U e_i = \varepsilon_i e_i$ ($\varepsilon_i \in \{-1, 1\}$) | `Papers.arxiv_2209_00113.HigherOrderIsometries`: `signChangeOp`, `signChangeLinearIsometryEquiv`, `higherOrder_isometry_preserves_initial_span`, `higherOrder_isometry_basis_sign`, `theorem_B` |
| Section 1, Remark 1 | Surjectivity of every linear isometry on $T[\theta, \mathcal{S}_\alpha]$ ($\theta \in (0, 1/2]$, $1 \le \alpha < \omega_1$) | `Papers.arxiv_2209_00113.HigherOrderIsometries`: `schreierOne_isometry_surjective`, `isometry_surjective` |
| Section 2, Preliminaries (Equations (2.3)–(2.4)) | Space specialization $T[\theta, \mathcal{S}_\alpha]$ and block lower bounds | `Papers.arxiv_2209_00113.Preliminaries`: `CTSpace`, `CTSpaceOne`, `norm_ge_theta_sum_restrict_schreierOne`, `norm_sum_block_ge_schreierOne` |
| Section 2, Lemma 4 | Norm bound for $k$-element sets vs. $k - 1$ singleton projections on $\{0, 1\}$-valued vectors | `Papers.arxiv_2209_00113.Preliminaries`: `theta_norm_restrict_le_of_zero_one` |
| Section 2, Lemma 5 | Exact norm $\|e_i + \sum_{j \in A} e_j\| = \theta |A|$ when $A \in \mathcal{S}_\alpha$, $A > i$, $|A| \ge \lceil \theta^{-1} \rceil$, and $A \cup \{i\} \notin \mathcal{S}_\alpha$ | `Papers.arxiv_2209_00113.Preliminaries`: `norm_single_add_sum_eq` |
| Section 3, Remark 6 | Counterexample showing permutations on $\{1, \dots, \lceil \theta^{-1} \rceil\}$ need not be isometries when $\theta^{-1} \notin \mathbb{N}$ ($\theta = 10/21$, transposition $(1\ 3)$) | `Papers.arxiv_2209_00113.SchreierOneIsometries`: `remark_5_counterexample` |
