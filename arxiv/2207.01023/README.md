# Lean 4 Formalization: On the achromatic number of the Cartesian product of two complete graphs

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`) of Mirko Horňák, *"On the achromatic number of the Cartesian product of two complete graphs"* (`arXiv:2207.01023`), proved from `Mathlib` and `PaperLib` under standard Lean axioms.

## Source & Attribution

- **Title**: *On the achromatic number of the Cartesian product of two complete graphs*
- **Author(s)**: Mirko Horňák
- **Copyright**: Copyright © 2022 Mirko Horňák (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2207.01023 (`arXiv:2207.01023v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Conditional Hypotheses

- **Explicit conjecture/preprint hypotheses (not kernel axioms):** `Papers.arxiv_2207_01023.conjecture_limit` (re-exporting `SimpleGraph.CompleteBoxProductAchromaticLimitConjecture`) formulates Conjecture 1 as an explicit `Prop` definition without assuming any axiom.

## Formalization Notes

None.

## Overview & Mathematical Content

For finite simple graphs $K_p$ and $K_q$, the Cartesian product $K_p \square K_q$ has vertex set $\mathrm{Fin}\,p \times \mathrm{Fin}\,q$, with distinct vertices adjacent when they agree in one coordinate. Complete proper vertex colorings of $K_p \square K_q$ correspond to proper box matrices in $\mathcal{M}(p, q, C)$ (where every pair of distinct colors shares a row or column), and the achromatic number $\mathrm{achr}(K_p \square K_q)$ is the maximum number of colors in such a coloring.

The formalization proves every numbered and unnumbered result from `main.tex`, including full proofs of all six exact formulas in Theorem 1, the projective-plane row-complete matrix construction in Lemma 5, the main two-sided bounds in Theorem 6, the exact formula at multiples of $r + 1$ in Corollary 7, the asymptotic limit $\frac{r^2 + r + 1}{r + 1}$ in Theorem 8, the small-$p$ limits $l_1, \dots, l_6$, and the rational-limit formulation of Conjecture 1.

### Source-to-Lean Correspondence

| Paper Item (`main.tex`) | Lean Declaration(s) (`Papers.arxiv_2207_01023.*`) | Module |
| --- | --- | --- |
| $K_p \square K_q$, $\mathrm{achr}(K_p \square K_q)$, symmetry (`main.tex:45-49`) | `completeGraphBoxProd`, `achrCompleteProd`, `achrCompleteProd_comm` | `Defs.lean` |
| Trivial case $p = 1$: $\mathrm{achr}(K_1 \square K_q) = q$ (`main.tex:59`) | `completeGraphBoxProdOneLeftIso`, `achrCompleteProd_one_left` | `KnownValues.lean` |
| Theorem 1, Parts 1–3 (`\label{known}`, `main.tex:61-67`) | `theorem_known_part1`, `theorem_known_part2`, `theorem_known_part3` | `KnownValuesSmall.lean` |
| Theorem 1, Part 4 (`\label{known}`, `main.tex:68`) | `theorem_known_part4` | `KnownValuesFive.lean` |
| Theorem 1, Parts 5–6 (`\label{known}`, `main.tex:70-72`) | `theorem_known_part5`, `theorem_known_part6` | `KnownValuesSix.lean` |
| Theorem 1, combined (`\label{known}`, `main.tex:61-73`) | `theorem_known_part5_mod`, `theorem_known_part6_mod`, `theorem_known` | `KnownValues.lean` |
| $\mathcal{M}(p, q, C)$, $\mathcal{M}^*(p, q, C)$ (`main.tex:77-89`) | `MatClass`, `MatStarClass` | `Defs.lean` |
| Proposition 2 (`\label{mat}`, `main.tex:81-87`) | `proposition_mat` | `MatrixAux.lean` |
| Finite projective plane order (`main.tex:91-115`) | `IsProjectivePlaneOrder`, `two_le_of_isProjectivePlaneOrder`, `fano_isProjectivePlaneOrder` | `Defs.lean`, `ProjectivePlaneColoring.lean` |
| Lemma 3 (`\label{opt}`, `main.tex:123-131`) | `IsMinColorFreq`, `lemma_opt`, `lemma_opt_part1`, `lemma_opt_part2`, `lemma_opt_part3` | `Defs.lean`, `MatrixAux.lean` |
| Lemma 4 (`\label{+1}`, `main.tex:141-144`) | `matStarClass_succ_insert`, `lemma_plus_one_achr`, `lemma_plus_one`, `le_achrCompleteProd_add_of_matStarClass` | `MatrixAux.lean` |
| Lemma 5 (`\label{fppl}`, `main.tex:157-163`) | `lemma_fppl_part1`, `lemma_fppl_part2`, `lemma_fppl` | `ProjectivePlaneColoring.lean` |
| Theorem 6 (`\label{main}`, `main.tex:232-237`) | `theorem_main_lower`, `theorem_main_upper`, `theorem_main`, `theorem_main_nonvacuity` | `MainTheorem.lean` |
| Corollary 7 (`main.tex:284-289`) | `corollary_even_block` | `MainTheorem.lean` |
| Theorem 8 (`\label{as}`, `main.tex:297-302`) | `theorem_as`, `theorem_as_rat`, `theorem_as_nonvacuity` | `MainTheorem.lean` |
| Small-$p$ limits $l_1, \dots, l_6$ (`main.tex:314-315`) | `limit_p1`, `limit_p2`, `limit_p3`, `limit_p4`, `limit_p5`, `limit_p6`, `theorem_known_limits` | `KnownValues.lean` |
| Conjecture 1 (`\label{cj}`, `main.tex:316-318`) | `conjecture_limit`, `conjecture_limit_iff` | `MainTheorem.lean` |

## Repository Structure

- `PaperLib/Combinatorics/SimpleGraph/BoxProductAchromatic.lean`: reusable matrix predicates (`IsProperBoxMatrix`, `IsCompleteBoxMatrix`, `IsRowCompleteBoxMatrix`), coloring correspondence, color-frequency and neighborhood bounds, row-complete column extension, and `SimpleGraph.CompleteBoxProductAchromaticLimitConjecture`.
- `Papers/arxiv_2207_01023.lean`: top-level umbrella re-exporting all modules in the formalization.
- `Papers/arxiv_2207_01023/Defs.lean`: paper-level definitions and characterisations on canonical `Mathlib` and `PaperLib` carriers.
- `Papers/arxiv_2207_01023/MatrixAux.lean`: Proposition 2, Lemma 3, and Lemma 4.
- `Papers/arxiv_2207_01023/ProjectivePlaneColoring.lean`: Lemma 5, projective-plane order lower bound $r \ge 2$, and Fano plane witness ($r = 2$) via `PaperLib.Combinatorics.Configuration.MOLS`.
- `Papers/arxiv_2207_01023/MainTheorem.lean`: Theorem 6, Corollary 7, Theorem 8, Conjecture 1, and Fano-plane non-vacuity witnesses.
- `Papers/arxiv_2207_01023/RowSupportAux.lean`: row-support multiplicities, double counting, disjoint-support upper bounds, and horizontal block builders.
- `Papers/arxiv_2207_01023/KnownValuesSmall.lean`: proofs of Theorem 1 Parts 1–3 ($p \in \{2, 3, 4\}$).
- `Papers/arxiv_2207_01023/KnownValuesFive.lean`: proof of Theorem 1 Part 4 ($p = 5$, $q \ge 43$).
- `Papers/arxiv_2207_01023/KnownValuesSixBase.lean`, `KnownValuesSixBipart.lean`, `KnownValuesSix.lean`: proofs of Theorem 1 Parts 5–6 ($p = 6$, odd $q \ge 41$ and even $q \ge 42$).
- `Papers/arxiv_2207_01023/KnownValues.lean`: $p = 1$ identity, combined Theorem 1 (`theorem_known`), exact small-$p$ asymptotic limits $l_1, \dots, l_6$, and non-vacuity witnesses for `lemma_opt`, `lemma_fppl`, and `lemma_plus_one`.
- `Papers/arxiv_2207_01023/formalization.yaml`: project provenance and verification metadata (`v0.4`).
