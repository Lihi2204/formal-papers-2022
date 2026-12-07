# A Bijection Between $K$-Kohnert Diagrams and Reverse Set-Valued Tableaux (`arXiv:2206.08993`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All references below refer to the compiled LaTeX source `main.tex` (as staged in `NOTICE` for `arXiv:2206.08993`, *The Electronic Journal of Combinatorics*, 2023).

1. **Subsection 6.3 (`main.tex` lines 2525–2536, specifically line 2534): Second component of $\flat_k(D)$**
   - **Compiled statement**: For $k \in [n]$ and $D = (K_1, \emptyset, d) \in \mathrm{KD}(\alpha)$, after selecting the smallest $g \in K_1 \cap [k, n]$ such that $D' = ((K_1 - \{g\}) \sqcup \{k\}, \emptyset, d) \in \mathrm{KD}(\alpha)$, line 2534 defines $\flat_k(D) := (D', k)$.
   - **Note**: Returning $k$ instead of the displaced row $g$ in the second component contradicts Lemma 6.12 (`main.tex` lines 2538–2551, *"If $\sharp_g(D) = (D', k)$, then $\flat_k(D') = (D, g)$"*) as well as Lemma 6.13 (line 2581) and Lemma 6.16 (line 2708) whenever $g \neq k$.
   - **Mechanized counterexample**: `Papers.arxiv_2206_08993.flatOp_line2534_second_component_ne` in [`Papers/arxiv_2206_08993/FlatOp.lean`](Papers/arxiv_2206_08993/FlatOp.lean) exhibits the weak composition $\alpha = (0, 2, 1)$ (`![0, 2, 1]`), diagrams $D = \{(0, 0), (1, 0), (1, 1)\} \in \mathrm{KD}(\alpha)$ and $D' = \{(1, 0), (1, 1), (2, 0)\} \in \mathrm{KD}(\alpha)$, and 0-indexed rows $g = 2$, $k = 0$ (corresponding in 1-indexed paper coordinates to $g = 3$, $k = 1$), where $\sharp_2(D) = (D', 0)$ moves the column-`0` cell from row `0` up to row `2`, the unique candidate in column `0` of $D'$ restoring a diagram in $\mathrm{KD}(\alpha)$ at row `0` is $g = 2$ (yielding $D$), and $(D, 0) \neq (D, 2)$.
   - **Formalization**: `Papers.arxiv_2206_08993.flatOp` in [`Papers/arxiv_2206_08993/FlatOp.lean`](Papers/arxiv_2206_08993/FlatOp.lean) returns `some (replaceColZero D g k, g)`, under which `flatOp_of_sharpOp`, `sharpOp_of_flatOp`, `isSome_flatOp_iff`, and `flatOp_comm_of_gt_lt` hold as stated.

## Source & Attribution

- **Title**: *A Bijection Between K-Kohnert Diagrams and Reverse Set-Valued Tableaux*
- **Author(s)**: Jianping Pan, Tianyi Yu
- **Copyright**: Copyright © 2023 Jianping Pan, Tianyi Yu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2206.08993 (`arXiv:2206.08993v1`); DOI: https://doi.org/10.37236/11434; *The Electronic Journal of Combinatorics* (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Mathematical Scope

This directory formalizes Jianping Pan and Tianyi Yu's paper *"A Bijection Between $K$-Kohnert Diagrams and Reverse Set-Valued Tableaux"* (`arXiv:2206.08993`, compiled source `main.tex` as staged in `NOTICE`). All declarations in `Papers/arxiv_2206_08993/` live in `namespace Papers.arxiv_2206_08993` and are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero external megatheorem axioms or open-conjecture hypotheses.

Reusable prior-literature carriers from Lascoux (2001), Willis (2013), Ross–Yong (2015), Assaf–Searles (2018), and Shimozono–Yu (2021) (reverse semistandard and set-valued tableaux, left keys, Lascoux polynomials, $K$-Kohnert diagrams and polynomials, and Kohnert tableaux) are defined in `PaperLib/Combinatorics/KeyPolynomial/{ReverseTableau,Lascoux,KKohnert,KohnertTableau}.lean`.

## Indexing Convention

- **Rows**: 1-indexed rows $r \in \{1, \dots, n\}$ (numbered from bottom to top) are represented by 0-indexed `r : Fin n` (`0` = bottom row, `n - 1` = top row).
- **Columns**: 1-indexed columns $c \ge 1$ (numbered from left to right) are represented by 0-indexed `c : ℕ` (`0` = leftmost column).
- **Compositions**: weak compositions $\alpha = (\alpha_1, \dots, \alpha_n) \in \mathbb{N}^n$ are represented by `α : Fin n → ℕ`.

## Module Inventory

| Module | Paper Sections | Key Formalized Results |
|:--- |:--- |:--- |
| [`Papers/arxiv_2206_08993/DiagramPairEmbedding.lean`](Papers/arxiv_2206_08993/DiagramPairEmbedding.lean) | Section 2.2, Examples 2.2, 2.4, 2.12 | `toDiagramPair`, `entry_eq_recover_toDiagramPair`, `toDiagramPair_injOn`, `weight_toDiagramPair`, `excess_toDiagramPair`, `rsvtEquivDiagramPair`, `lascouxPolynomial_eq_sum_image_toDiagramPair`, `toDiagramPair_witnessRsvtSix`, `witnessRsvtZeroTwoOne_mem_rsvtOfComp` |
| [`Papers/arxiv_2206_08993/BruhatOrder.lean`](Papers/arxiv_2206_08993/BruhatOrder.lean) | Section 4.1 | `CompBruhatLe`, `SubsetBruhatLe`, `subsetBruhatLe_tfae` (Lemma 4.4), `compMinAboveOpt`, `colSet_keyTableau_compMinAbove` (Lemma 4.6), `compMinAboveOpt_spec` (Lemma 4.8), `compMinAboveOpt_isSome_iff` (Corollary 4.9), `compMaxBelowOpt_spec` (Corollary 4.10), `compMinAboveOpt_add_iff_compMaxBelowOpt_peel` (Lemma 4.11) |
| [`Papers/arxiv_2206_08993/LeftSwap.lean`](Papers/arxiv_2206_08993/LeftSwap.lean) | Section 4.2 | `kohnertDiagrams_subset_of_isLeftSwap`, `skylineDiagram_mem_kohnertDiagrams_iff_isLeftSwap` (Proposition 4.13), `compMinAboveOpt_drop`, `compMaxBelowOpt_lift`, `compMaxBelow_lift` (Lemma 4.14), `isLeftSwap_compMaxBelow` (Lemma 4.15), `compBruhatLe_peelComp_iff`, `isLeftSwap_peelComp_iff` (Lemma 4.16), `isLeftSwap_iff_compBruhatLe` (Proposition 4.17), `compBruhatLe_tfae` (Corollary 4.18) |
| [`Papers/arxiv_2206_08993/SharpOp.lean`](Papers/arxiv_2206_08993/SharpOp.lean) | Section 6.1–6.2 | `sharpOp`, `sharpOp_isSome_imp_card_lt` (Lemma 6.2), `sharpAlgo_exists_of_notMem`, `isSome_sharpOp_iff` (Lemma 6.6), `sharpOp_label_properties` (Corollary 6.7), `sharpOp_comm_of_lt_gt` (Lemma 6.9), `sharpOp_comm_rev_of_lt_gt` (Lemma 6.10) |
| [`Papers/arxiv_2206_08993/FlatOp.lean`](Papers/arxiv_2206_08993/FlatOp.lean) | Section 6.3–6.4 | `flatOp`, `flatOp_of_sharpOp`, `sharpOp_of_flatOp` (Lemma 6.12), `isSome_flatOp_iff` (Lemma 6.13), `flatOp_comm_of_gt_lt` (Lemma 6.16), `flatList_after_sharpList` (Lemma 6.17), `sharpList_after_flatList` (Lemma 6.19), `flatOp_line2534_second_component_ne` |
| [`Papers/arxiv_2206_08993/RecursiveKKD.lean`](Papers/arxiv_2206_08993/RecursiveKKD.lean) | Section 5.1 | `reverseKKohnert_of_conds` (Lemma 5.2), `mem_kKohnertDiagrams_consColZero_iff`, `mem_kKohnertDiagrams_iff_peel` (Theorem 5.1), `mem_kohnertDiagrams_iff_peel` |
| [`Papers/arxiv_2206_08993/RecursiveDescription.lean`](Papers/arxiv_2206_08993/RecursiveDescription.lean) | Section 2.2, Section 5.2 | `compWeight_leftKey_consColZero` (Lemma 5.3), `mem_image_toDiagramPair_rsvtOfComp_iff_peel` (Theorem 5.4), `image_toDiagramPair_rssytOfComp_eq_kohnertDiagrams` ($\mathrm{RSSYT}(\alpha) = \mathrm{KD}(\alpha)$), `mem_rsvtOfComp_of_kohnertDiagrams` (Lemma 5.6) |
| [`Papers/arxiv_2206_08993/Maps.lean`](Papers/arxiv_2206_08993/Maps.lean) | Section 3, Section 7.1–7.2 | `sharpDiagOp`, `flatDiagOp`, `psiMapOpt`, `psiMap`, `phiMapOpt`, `phiMap`, `sharpDiagRec_eq_sharpDiagOp`, `flatDiagRec_eq_flatDiagOp`, `psiRec_eq_psiMapOpt`, `phiRec_eq_phiMapOpt` |
| [`Papers/arxiv_2206_08993/MainBijection.lean`](Papers/arxiv_2206_08993/MainBijection.lean) | Section 1, Section 3, Section 7.1–7.3 | `psiMap_mem_image_rsvtOfComp` (Lemma 3.3), `phiMap_mem_kKohnertDiagrams` (Lemma 3.6), `phiMap_psiMap`, `psiMap_phiMap`, `weight_psiMap`, `excess_psiMap`, `kKohnertDiagramsEquivRsvt`, `compWeight_kKohnertDiagramsEquivRsvt`, `excess_kKohnertDiagramsEquivRsvt` (Theorem 1.3), `psiMap_ofDiagram_eq_self`, `phiMap_ofDiagram_eq_self`, `kKohnertPolynomial_eq_lascouxPolynomial` (Ross–Yong conjecture), `witness_zero_two_one_bijection`, `kKohnertDiagrams_ne_image_rsvtOfComp_zero_two_one` |
| [`Papers/arxiv_2206_08993.lean`](Papers/arxiv_2206_08993/) | All | Root module re-exporting all formalization modules |

## Verification

- **Axioms**: Every theorem in `Papers.arxiv_2206_08993` depends solely on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- **Formalization notes**: Statement discrepancies identified during formalization (together with mechanized witnesses) are documented in `## Formalization Notes`.
