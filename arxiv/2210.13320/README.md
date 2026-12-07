# Edge-Cuts and Rooted Spanning Trees (`arXiv:2210.13320`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Mohit Daga's preprint *"Edge-Cuts and Rooted Spanning Trees"*
(`arXiv:2210.13320v1`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) with zero `sorry`s.

## Source & Attribution

- **Title**: *Edge-Cuts and Rooted Spanning Trees*
- **Author(s)**: Mohit Daga
- **Copyright**: Copyright © 2022 Mohit Daga (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2210.13320 (`arXiv:2210.13320v1`); arXiv math.CO (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all compiled mathematical definitions, propositions, lemmas, and
theorems in `main-charec-lemma.tex` (spanning `sub_parts/intro.tex`, `sub_parts/prelim.tex`,
`sub_parts/charac.tex`, and the TikZ case-analysis diagrams `sub_parts/tex-image-cases.tex` and
`sub_parts/case1.tex`–`case4.tex`):

1. **Core Rooted-Tree & Cut Definitions (`Defs.lean`)**:
   - Descendant finsets $v^{\downarrow T}$ (`descFinset`), tree independence $u \perp_T v$
     (`TreeIndep`), parent tree edges $e_T(v) = \{\pi_T(v), v\}$ (`treeEdge`, injective on
     $V \setminus \{r\}$), and $k$-wise / $1$-wise / $2$-wise subtree cut intersection counts
     (`treeGamma`, `singleGamma`, `pairGamma`).
   - Built directly on canonical `Mathlib` and `PaperLib` carriers (`SimpleGraph`,
     `SimpleGraph.IsTree`, `SimpleGraph.IsSpanningTree`, `SimpleGraph.edgeBoundaryFinset`, and
     `Finset.symmDiffFold` in `PaperLib.Data.Finset.SymmDiffFold`).

2. **Cut-Space & Inclusion–Exclusion Preliminaries (`Preliminaries.lean`)**:
   - Disjoint/subset symmetric-difference identities (`symmDiff_eq_union_of_disjoint`,
     `symmDiff_eq_sdiff_of_subset` — `Proposition \ref{simple-prop}`) and the alternating
     inclusion–exclusion cardinality identity (`card_symmDiffFold_eq`, `card_symmDiffFold_eq_inf'`,
     `card_symmDiffFold_fin_eq` — `Proposition \ref{set-theory-result}`).
   - Cut-space linearity over $\oplus$ (`edgeBoundaryFinset_symmDiff`,
     `edgeBoundaryFinset_symmDiffFold` — `Lemma \ref{cutspace-vector-space}`).
   - Exact characterization of $k$-respecting cuts: single-vertex child decomposition
     (`descFinset_symmDiff_children`), symmetric-difference representation of any $A \subseteq V$
     or $V \setminus A$ (`exists_eq_symmDiffFold_descFinset` — `Proposition \ref{prop-A-can-be-written}`),
     parent containment (`treeParent_mem_descFinset` — `Proposition \ref{prop-both-u-parent-u-in-desc-v}`),
     unique tree edge in $\delta(v^{\downarrow T})$ (`edgeBoundaryFinset_descFinset_inter_tree_edgeFinset`
     — `Proposition \ref{prop-only-tree-edge}`), tree-edge characterization of $\bigoplus_{v \in S}
     v^{\downarrow T}$ (`tree_edgeFinset_inter_edgeBoundaryFinset_symmDiffFold` — `Proposition \ref{claim-8a}`),
     and unique recovery of $A$ or $V \setminus A$ (`eq_symmDiffFold_descFinset_of_inter_tree_edgeFinset`
     — `Proposition \ref{prop-sec3-main}`).
   - Closed-form cardinality formula for $k$-respecting cuts (`card_edgeBoundaryFinset_eq_of_inter_tree_edgeFinset`,
     `card_edgeBoundaryFinset_eq_of_inter_tree_edgeFinset_inf'`,
     `card_edgeBoundaryFinset_eq_of_inter_tree_edgeFinset_fin`, and
     `card_edgeBoundaryFinset_eq_of_isSpanningTree` — `Theorem \ref{thm:main_charac_lemma}`).

3. **Pairwise Reduction (`PairwiseReduction.lean`)**:
   - Ancestor–descendant dichotomy for $x \not\perp_T y$ (`descFinset_subset_or_subset_of_not_treeIndep`,
     `descFinset_ssubset_or_ssubset_of_not_treeIndep`,
     `descFinset_ssubset_of_not_treeIndep_of_vertexLength_lt`, `pairwise_treeIndep_iff_no_ancestor`
     — `Proposition \ref{prop-simple}`).
   - Exhaustive four-case analysis of $\gamma(x_1^{\downarrow T}, \ldots, x_k^{\downarrow T})$:
     - **CASE-1** (pairwise tree-independent): `treeGamma_eq_zero_of_pairwise_treeIndep` (`Proposition \ref{obs:gamma_1}`, $\gamma = 0$).
     - **CASE-2** (chain / common descendant): `treeGamma_eq_pairGamma_of_exists_common_descendant`, `treeGamma_eq_pairGamma_argmax_argmin` (`Proposition \ref{obs:gamma_2}`, $\gamma = \gamma(p^{\downarrow T}, q^{\downarrow T})$ for depth-extremal $p, q \in S$).
     - **CASE-3** (common ancestor, non-chain): `treeGamma_eq_zero_of_exists_top_not_chain` (`Proposition \ref{obs:gamma_3}`, $\gamma = 0$).
     - **CASE-4** (general non-independent): `treeGamma_eq_erase_of_minimal_ancestor`, `treeGamma_eq_exists_erase` (`Proposition \ref{obs:gamma_4}`, reduction to $S \setminus \{a\}$).
   - Pairwise reduction theorem `treeGamma_eq_zero_or_exists_pairGamma` (`Lemma \ref{lemma:pair_wise_info_is_enough}`)
     and the symmetric-difference identity `two_mul_pairGamma_add_card_edgeBoundaryFinset_symmDiff`
     connecting $\gamma(x^{\downarrow T}, y^{\downarrow T})$ to $2$-respecting cuts $\delta(x^{\downarrow T} \triangle y^{\downarrow T})$.

4. **Constructive Evaluation & Cut Determination (`CutDetermination.lean`)**:
   - Constructive recursive evaluators `kWayGammaEval` and `cutSizeEval` with correctness
     theorems `kWayGammaEval_eq_treeGamma` (unlabeled lemma at `sub_parts/charac.tex:116–118`) and
     `card_edgeBoundaryFinset_eq_cutSizeEval`.
   - $2$-respecting cut property `twoRespecting_symmDiff_descFinset` and determination from
     $1$- and $2$-respecting cuts (`card_edgeBoundaryFinset_eq_cutSizeEval_twoRespecting_of_eq_on`,
     `card_edgeBoundaryFinset_eq_of_twoRespecting_equiv`, `card_edgeBoundaryFinset_eq_of_equiv`,
     `card_edgeBoundaryFinset_eq_of_eq_on` — `Theorem \ref{thm:main_sec_2}`).

5. **Concrete Intended-Domain Witnesses (`Witnesses.lean`)**:
   - Explicit finite graph and spanning-tree witnesses on `Fin 4` ($K_4$), `Fin 6`, and `Fin 7`
     realizing all four branch cases (`obs:gamma_1`–`obs:gamma_4`), $2$-respecting cuts,
     cross-graph equivalence, and both main theorems.

## Module Map

| Module | Source Correspondence |
| :--- | :--- |
| [`Papers/arxiv_2210_13320.lean`](Papers/arxiv_2210_13320/) | Umbrella export for `Papers.arxiv_2210_13320` |
| [`Papers/arxiv_2210_13320/Defs.lean`](Papers/arxiv_2210_13320/Defs.lean) | `intro.tex`, `prelim.tex` (rooted-tree & cut definitions) |
| [`Papers/arxiv_2210_13320/Preliminaries.lean`](Papers/arxiv_2210_13320/Preliminaries.lean) | `prelim.tex`, `charac.tex` §2, `intro.tex` (`thm:main_charac_lemma`) |
| [`Papers/arxiv_2210_13320/PairwiseReduction.lean`](Papers/arxiv_2210_13320/PairwiseReduction.lean) | `charac.tex` §3 (`prop-simple`, `obs:gamma_1`–`obs:gamma_4`, `lemma:pair_wise_info_is_enough`) |
| [`Papers/arxiv_2210_13320/CutDetermination.lean`](Papers/arxiv_2210_13320/CutDetermination.lean) | `charac.tex` §3 (lines 116–118), `intro.tex` (`thm:main_sec_2`) |
| [`Papers/arxiv_2210_13320/Witnesses.lean`](Papers/arxiv_2210_13320/Witnesses.lean) | Concrete `Fin 4`, `Fin 6`, and `Fin 7` graph/tree witnesses |

## Formalization Notes

None.
