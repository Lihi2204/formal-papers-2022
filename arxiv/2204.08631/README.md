# Coloring $(P_5, \mathrm{kite})$-Free Graphs (`arXiv:2204.08631v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Shenwei Huang, Yiao Ju, and T. Karthick, *"Coloring ($P_5$, kite)-free graphs"* (`arXiv:2204.08631v1`, 2022-04-18).

## Formalization Notes

None affecting mathematical fidelity. A minor index typo in `main.tex` (Section 2.2, Case 1.2, line 726: printing `$B \cap B'_2 \ne \emptyset$` instead of `$B \cap B'_4 \ne \emptyset$`) is handled directly via Claim `(iv)` in `Papers/arxiv_2204_08631/C5Case1.lean`.

## Source & Attribution

- **Title**: *Coloring ($P_5$, kite)-free graphs*
- **Author(s)**: Shenwei Huang, Yiao Ju, T. Karthick
- **Copyright**: Copyright © 2022 Shenwei Huang, Yiao Ju, T. Karthick (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2204.08631 (`arXiv:2204.08631v1`); arXiv math.CO (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All compiled definitions, observations `(O1)`–`(O4)`, intermediate lemmas, structural decompositions, main theorems, corollaries, and tightness constructions in `main.tex` are formalized inside `namespace Papers.arxiv_2204_08631` on canonical `SimpleGraph` and hereditary-class carriers from `Mathlib`, `TauCeti`, and `PaperLib`.

- **Open conjecture**:
  `SimpleGraph.P5KiteChiBoundConjecture` (`\chi(G) \le \lfloor 3\omega(G)/2 \rfloor` for all finite `(P_5, kite)`-free graphs) is proved here for `\omega(G) \le 6` (`p5KiteChiBoundConjecture_holds_for_cliqueNum_le_six`), with matching lower-bound optimality `optimal_chiBindingFunction_p5Kite_ge`.

## Axioms

All 968 declarations in `Papers.arxiv_2204_08631` use only the standard Lean 4 axioms (`propext`, `Classical.choice`, `Quot.sound`) together with one upstream `PaperLib` `@[megatheorem]` declaration:

- `PaperLib.SimpleGraph.IsBerge.isPerfect_of_finite`: the Strong Perfect Graph Theorem (Chudnovsky–Robertson–Seymour–Thomas, *Annals of Mathematics* 2006), explicitly cited as Theorem B in Section 1 of the source paper (and also used inside `PaperLib` to prove the cited Gaspers–Huang 2019 theorem; the cited Brause–Geißer 2021 reduction is proved unconditionally in `PaperLib`).

## Module Map & Paper Correspondence

| Module | Source Reference | Key Lean Declarations |
|:--- |:--- |:--- |
| `Papers.arxiv_2204_08631.Defs` | §1, `(O1)`, `(O3)`, `(O4)` | `IsReducedP5KiteFree`, `IsP5KiteFree`, `isReducedP5KiteFree_imp_isP5KiteFree`, `cliqueFree_pred_induce_neighborSet`, `triangle_dominating`, `c5_dominating` |
| `Papers.arxiv_2204_08631.BipartiteObs` | §1, `(O2)` | `nonNeighborSet`, `isBipartite_of_twoK2_free_of_cliqueFree_three_of_c5_free`, `isBipartite_induce_insert_nonNeighborSet`, `colorable_three_of_twoK2_free_of_cliqueFree_three` |
| `Papers.arxiv_2204_08631.OmegaPlusTwo` | §2, Lemma 1, §1 | `omega_plus_two_colorable`, `colorable_add_two_of_isReducedP5KiteFree_of_cliqueFree`, `colorable_six_of_isReducedP5KiteFree_of_cliqueFree_five`, `colorable_linear_two_omega_minus_two_of_isReducedP5KiteFree` |
| `Papers.arxiv_2204_08631.C9BarFree` | §2.1, Lemma 5 | `colorable_five_of_twoK2_k3P1_c5_k5_hasC9Bar` |
| `Papers.arxiv_2204_08631.C7BarFree` | §2.1, Lemmas 6, 4, and 2 | `colorable_five_of_twoK2_k3P1_c5_k5_c9BarFree`, `colorable_five_of_twoK2_k3P1_c5_k5`, `colorable_seven_of_twoK2_k3P1_c5_k6` |
| `Papers.arxiv_2204_08631.C5Partition` | §2.2, `(1)`–`(15)` | `C5Blowup`, `exists_maximal_c5Blowup`, `colorable_seven_of_D_empty`, `colorable_seven_of_B_anticomplete` |
| `Papers.arxiv_2204_08631.C5Case1` | §2.2, Case 1 | `C5Blowup.colorable_seven_of_case1` |
| `Papers.arxiv_2204_08631.C5Case2` | §2.2, Case 2 | `C5Blowup.colorable_seven_of_case2` |
| `Papers.arxiv_2204_08631.C5Case3` | §2.2, Case 3, Lemma 3 | `C5Blowup.colorable_seven_of_case3`, `colorable_seven_of_ghasc5` |
| `Papers.arxiv_2204_08631.MainTheorems` | §1–§2, Theorem 4, Theorems 1–3, Corollary 1, Conjecture 1 | `colorable_seven_of_twoK2_k3P1_c5K1_k6`, `chiBoundP5Kite`, `isChiBindingFunction_p5Kite_chiBoundP5Kite`, `colorable_seven_of_p5KiteFree_of_cliqueFree_six`, `colorable_nine_of_p5KiteFree_of_cliqueFree_seven`, `chromaticNumber_le_three_halves_cliqueNum_of_p5KiteFree`, `chromaticNumber_le_two_mul_cliqueNum_sub_three_of_p5KiteFree` |
| `Papers.arxiv_2204_08631.Sharpness` | Abstract & §1 (Conjecture 1) | `exists_isP5KiteFree_cliqueNum_eq_chromaticNumber_eq`, `optimal_chiBindingFunction_p5Kite_ge`, `tightness_p5Kite_cliqueFree_six`, `tightness_p5Kite_cliqueFree_seven`, `nonvacuous_reducedP5KiteFree_hasC5_cliqueFree_six` |

## Upstream `PaperLib` Modules Used

- `PaperLib.Combinatorics.HereditaryGraph.P5Kite`
- `PaperLib.Combinatorics.HereditaryGraph.TwoK2Coloring`
- `PaperLib.Combinatorics.HereditaryGraph.P5KiteReduction`
- `PaperLib.Combinatorics.HereditaryGraph.ChiBounded`
- `PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph`
- `PaperLib.Combinatorics.SimpleGraph.VertexCritical`
- `PaperLib.Combinatorics.SimpleGraph.OddGirth`
- `PaperLib.Combinatorics.SimpleGraph.SmallInducedCycle`
