# The choosability version of Brooks' theorem — a short proof (`arXiv:2205.08326`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Michael Krivelevich's proof of the choosability version of Brooks' theorem (originally due to Vizing and Erdős–Rubin–Taylor), following Zajac's longest-path/Hamiltonian-ordering argument in `main.tex`.

## Formalization Notes

No mathematical divergences or source discrepancies were encountered during formalization. Every definition, intermediate step, and theorem in `main.tex` (lines 30–56) is formalized faithfully under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), representing finite simple graphs with `[Fintype V]` and `SimpleGraph V` and non-isomorphism to $K_{\Delta + 1}$ via `¬ Nonempty (G ≃g completeGraph (Fin (Δ + 1)))`.

## Source & Attribution

- **Title**: *The choosability version of Brooks' theorem -- a short proof*
- **Author(s)**: Michael Krivelevich
- **Copyright**: Copyright © 2022 Michael Krivelevich (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2205.08326 (`arXiv:2205.08326v1`); arXiv math.CO (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every definition, intermediate step, and theorem in `main.tex` (lines 30–56) is formalized in `Papers/arxiv_2205_08326/` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) on canonical `SimpleGraph`, `SimpleGraph.HasListColoring`, `SimpleGraph.IsChoosable`, and `SimpleGraph.listChromaticNumber` carriers.

## Modules

- [Papers/arxiv_2205_08326.lean](Papers/arxiv_2205_08326/): root export module.
- [Papers/arxiv_2205_08326/ListColoringExtension.lean](Papers/arxiv_2205_08326/ListColoringExtension.lean): carrier bridges, list trimming, base case `|V| ≤ Δ`, componentwise and non-regular vertex extension, the three-case list-intersection lemma (equations (1) and (2)), greedy extension along an ordering ending at `u`, and the non-Hamiltonian cycle with an internal vertex case.
- [Papers/arxiv_2205_08326/BrooksChoosable.lean](Papers/arxiv_2205_08326/BrooksChoosable.lean): component inheritance, non-clique cherry extraction, longest-path and farthest-neighbor cycle decomposition, Hamiltonian ordering `σ`, the main choosability Brooks theorem and corollaries, and concrete non-vacuity and sharpness witnesses (`K_{3,3}`, `K₄`, `C₅`).

## Source Correspondence

| Source (`main.tex`) | Lean declaration(s) |
|:--- |:--- |
| Theorem (lines 30–31) | `Papers.arxiv_2205_08326.hasListColoring_of_connected_of_forall_degree_le`, `hasListColoring_of_connected_of_maxDegree_le`, `isChoosable_of_connected_of_forall_degree_le`, `isChoosable_of_connected_of_maxDegree_le`, `listChromaticNumber_le_of_connected_of_maxDegree_le`, `isChoosable_of_maxDegree_le_of_cliqueFree` |
| Remark on $\Delta = 2$ (line 34) | `Papers.arxiv_2205_08326.not_isChoosable_two_cycleGraph_five` |
| Base case $\lvert V(G)\rvert \le \Delta$ (line 39) | `Papers.arxiv_2205_08326.hasListColoring_of_card_le` |
| Trimming lists to size $\Delta$ (line 41) | `Papers.arxiv_2205_08326.exists_sublist_card_eq` |
| Non-regular reduction $d(v) < \Delta$ (line 43) | `Papers.arxiv_2205_08326.hasListColoring_induce_of_components`, `hasListColoring_of_induce_compl_singleton_of_deg_lt` |
| Equations (1) and (2) bound & greedy ordering extension (lines 46–50, 53–56) | `Papers.arxiv_2205_08326.exists_color_inter_pair_le_one`, `hasListColoring_extend_last_vertex_of_inter_le_one`, `hasListColoring_extend_list_and_final` |
| Non-Hamiltonian cycle case (lines 45–50) | `Papers.arxiv_2205_08326.hasListColoring_of_nonHamCycle_with_internal_vertex` |
| Witnesses (`K_{3,3}`, `K₄`, `C₅`) | `Papers.arxiv_2205_08326.isChoosable_three_completeBipartiteGraph_fin_three_three`, `not_isChoosable_three_completeGraph_fin_four`, `not_isChoosable_two_cycleGraph_five` |
