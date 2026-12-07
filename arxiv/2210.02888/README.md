# A Mathematical Foundation for the Numberlink Game (`arXiv:2210.02888v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *A Mathematical Foundation for the Numberlink Game*
- **Author(s)**: Andrea Arauza Rivera, Matt McClinton, David Smith
- **Copyright**: Copyright © 2022 Andrea Arauza Rivera, Matt McClinton, David Smith (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2210.02888 (`arXiv:2210.02888v1`); arXiv math.GM (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all definitions, propositions, theorems, enumerative identities, and puzzle examples in `main.tex` (`arXiv:2210.02888v1`), proved entirely under standard Lean axioms with zero `sorry`s.

Numbered $k$-grids are represented on `ℕ × ℕ` with multigraph structure `Graph (ℕ × ℕ) (Sym2 (ℕ × ℕ) × ℕ)` reusing `Mathlib.Combinatorics.Graph`, `TauCeti.Combinatorics.Graph.Connectivity`, `TauCeti.Combinatorics.Graph.Incidence`, `PaperLib.Combinatorics.Bisnomial`, `Multiset`, `Sym2`, and `openSegment ℝ`. Non-crossing of grid edges is verified equivalent to disjointness of open Euclidean line segments in `ℝ × ℝ`. All statements hold unconditionally under standard Lean axioms; the three sample puzzles pictured in Figure 1 (introductory illustration without solutions or numbered claims) and the informal open questions in Section 4 ("Future Work") are non-theorem prose/illustrations outside the formal theorem inventory.

## Formalization Notes

- **Minor prose count typo in Section 2.2 (`main.tex:398`, `arXiv:2210.02888v1`)**: The prose states *"A node of magnitude 3 with four neighbors in a 2-grid has only 4 ways of creating connections."* As verified formally in `Papers.arxiv_2210_02888.card_phi_two_three` and `Papers.arxiv_2210_02888.card_phi_two_three_ne_four` (and consistent with the paper's own table in Figure 5, `pics/where2start_table.png`), $|\Phi_2[p]| = 16 \neq 4$ when `k = 2` and `n = 3`. The 4-configuration count holds instead at magnitude `n = 7` for `k = 2` (`Papers.arxiv_2210_02888.card_phi_two_seven`, matching `main.tex:502`) and at magnitude `n = 3` for `k = 1` (`Papers.arxiv_2210_02888.card_phi_one_three`).
- **Standing scope details in Section 2.1 (`main.tex:353, 358`)**: In Definition 1 (`main.tex:236`), initial puzzle nodes carry positive magnitudes $n \in \mathbb{N}_{\ge 1}$ (`NumberedGrid.IsInitial`), under which any neighborless node renders the grid unsolvable (`NumberedGrid.IsInitial.unsolvable_of_isolated_node`); for general partially reduced grids (where magnitudes may reach `0`), the isolated-node criterion holds whenever the isolated node has positive magnitude (`unsolvable_of_isolated_node`) or the grid has at least two nodes (`unsolvable_of_isolated_node_of_two_le_card`). Proposition Part 4 (`unsolvable_of_all_completions_disconnected`) is stated faithfully on local configurations $\omega \in \Phi_k[p]$ via `applyBuilder`, with explicit non-vacuous witness `bottleneckLineGrid_local_config_exists`.

## Module Map

| Module | Source Coverage (`main.tex`) | Key Declarations |
| :--- | :--- | :--- |
| [Papers/arxiv_2210_02888.lean](Papers/arxiv_2210_02888/) | Root module | Exports all submodules |
| [Papers/arxiv_2210_02888/Grid.lean](Papers/arxiv_2210_02888/Grid.lean) | Sec. 2, Defs. 1–3, Sec. 2.1 | `Dir`, `neighbor?`, `EdgesCross`, `edgesCross_iff_not_disjoint_openSegment`, `NumberedGrid`, `NumberedGrid.toGraph`, `NumberedGrid.Solves`, `NumberedGrid.IsSolved`, `NumberedGrid.IsSolvable`, `NumberedGrid.IsUniquelySolved`, `NumberedGrid.isSolvable_mono_k` |
| [Papers/arxiv_2210_02888/Unsolvability.lean](Papers/arxiv_2210_02888/Unsolvability.lean) | Fig. 2, Sec. 2.1 Prop. (parts 1–6), Fig. 3 | `unsolvable_of_isolated_node`, `unsolvable_of_isolated_node_of_two_le_card`, `unsolvable_of_odd_sum_magn`, `unsolvable_of_neighbor_magn_sum_lt`, `unsolvable_of_all_completions_disconnected`, `unsolvable_of_magn_gt_mul_k`, `unsolvable_of_incompatible_nodes`, `unsolvable_of_proposition`, `bottleneckLineGrid_local_config_exists`, `solves_twoByTwoGrid_iff`, `example1Solution_solves` |
| [Papers/arxiv_2210_02888/Configurations.lean](Papers/arxiv_2210_02888/Configurations.lean) | Sec. 2.2–2.3, Defs. 4–5, Sec. 3.1 | `Phi`, `PhiOn`, `availDirs`, `nodePhi`, `nodeAvailPhi`, `card_phi_eq_bisnomial`, `card_phiOn_eq_bisnomial`, `card_phi_symm`, `card_phi_le_two_mul`, `card_phiOn_eq_choose_of_le`, `bisnomial_four_tail`, `card_phi_two_three`, `card_phi_two_three_ne_four`, `phi_two_two`, `applyBuilder`, `FeasibleConfig`, `phiFeasible`, `omegaStar`, `solutionConfig_mem_phiFeasible`, `omegaStar_le_solutionConfig`, `omegaStar_defofphiGrid`, `omegaStar_defofphiGrid'`, `defofphiGrid'_sol_contains`, `defofphiSolution_solves_defofphiGrid'` |
| [Papers/arxiv_2210_02888/TauAlgorithm.lean](Papers/arxiv_2210_02888/TauAlgorithm.lean) | Sec. 3.2, Def. 6, $\tau$ Algorithm, Main Theorem, Fig. 7 | `builder`, `count_omegaStar_step1`, `omegaStar_step2`, `omegaStar_step3`, `TauStep`, `TauReach`, `tau`, `tauReach_tau`, `isUniquelySolved_of_tauReach_solves`, `isUniquelySolved_of_tau_solves`, `tau_tauExGrid_solves`, `tauExGrid_isUniquelySolved` |
| [Papers/arxiv_2210_02888/Pinwheel.lean](Papers/arxiv_2210_02888/Pinwheel.lean) | Sec. 3.2, Fig. 6 (Pinwheel) | `pinwheelGrid`, `pinwheelGrid_neighborCount_gt_one_and_magn_lt`, `omegaStar_pinwheelGrid_eq_zero`, `tau_pinwheelGrid_eq`, `not_solves_tau_pinwheelGrid`, `pinwheelSolution_solves`, `pinwheelGrid_isUniquelySolved`, `pinwheelGrid_converse_counterexample` |
