# Valid Widgets Contain Legal Subwidgets (`arXiv:2208.03866v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Nathan Donagi, *Valid Widgets Contain Legal Subwidgets* (`arXiv:2208.03866v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Valid Widgets Contain Legal Subwidgets*
- **Author(s)**: Nathan Donagi
- **Copyright**: Copyright © 2022 Nathan Donagi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2208.03866 (`arXiv:2208.03866v1`); DOI: https://doi.org/10.1016/j.geomphys.2023.104766; arXiv math.AG (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

None.

## Mathematical Scope

Given a vector space $V$ over a field $K$ and a widget $w = (p_1, \dots, p_n)$ of $n$ pairs of vectors $p_i = (p_i^+, p_i^-)$ in $V$:

- A **section** is a subset containing at most one point from each pair.
- $w$ is **legal** if every section spans a subspace of dimension at most $n - 1$.
- $w$ is **full** if the union of all $2n$ points spans a subspace of dimension at least $n$.
- $w$ is **valid** if it is both legal and full.
- A **subwidget** is the restriction of $w$ to a proper subset of $k < n$ pairs.

All results and proof arguments of `arXiv:2208.03866v1` are formalized (following the compiled LaTeX numbering in `main.tex`: Theorem 1, Corollary 1.1, Corollary 1.2, and Lemma 2):

1. **General-field main results (`MainTheorems.lean`)**: Theorem 1 (every valid widget contains a legal subwidget), Corollary 1.1 (a widget is valid if and only if it is full and contains a legal subwidget), and Corollary 1.2 (every valid widget contains a subwidget that is legal but not full, including the ambient-dimension-$n$ specialization from Section 1) are proved over an **arbitrary** field `K` (including finite fields) via Rado's linear transversal theorem.
2. **Shear invariance (`Perturbation.lean`)**: Lemma 2 (replacing $p_i^+$ by $p_i^+ + c \cdot p_i^-$ preserves total span, fullness, legality, and validity in both directions over any field `K`).
3. **Section 4 inductive reduction (`PerturbationAvoid.lean`, `PerturbationSupport.lean`, `PerturbationProof.lean`)**: The inductive shear-perturbation reduction on the count $k$ of deficient punctured positive sections $g_i$ and the hyperplane-collapse argument at $k = 0$ over infinite fields `[Infinite K]`. When every vector in the linear-dependence support of a deficient section $g_i$ has its opposite inside $\operatorname{span}(g_i)$, `PerturbationSupport.lean` completes the Section 4 line 117 argument using a finite sequence of generic shears before decreasing $k$.

## Section-to-Module Mapping

| Source Section (`main.tex`) | Lean Module | Key Declarations |
| :--- | :--- | :--- |
| Section 1 (`\section{Introduction}`, line 18) | `Papers/arxiv_2208_03866/MainTheorems.lean` | `valid_exists_legal_not_full_subwidget_of_finrank_eq` |
| Section 2 (`\section{Notation}`, lines 22–45) | `Papers/arxiv_2208_03866/Defs.lean` | `Widget`, `points`, `IsSection`, `IsLegal`, `IsFull`, `IsValid`, `subwidget`, `subwidgetFin`, `IsLegal.card_pos`, `IsValid.two_le_card`, `witnessThreeRat`, `witnessThreeRat_finrank_and_span_top`, `witnessThreeRat_deficientPosCount` |
| Section 3 (`\section{Results}`, Theorem 1, lines 54–56) | `Papers/arxiv_2208_03866/MainTheorems.lean` | `valid_exists_legal_subwidget`, `valid_exists_legal_subwidget_fin`, `valid_exists_legal_subwidget_of_fintype` |
| Section 3 (`\section{Results}`, Corollary 1.1, lines 58–64) | `Papers/arxiv_2208_03866/MainTheorems.lean` | `isLegal_of_exists_legal_subwidget`, `isValid_iff_isFull_and_exists_legal_subwidget` |
| Section 3 (`\section{Results}`, Corollary 1.2, lines 66–75) | `Papers/arxiv_2208_03866/MainTheorems.lean` | `valid_exists_legal_not_full_subwidget`, `valid_exists_legal_not_full_subwidget_fin`, `valid_exists_legal_not_full_subwidget_of_fintype` |
| Section 4 (`\section{Proof}`, Lemma 2, lines 97–105) | `Papers/arxiv_2208_03866/Perturbation.lean` | `span_points_replacePos`, `isFull_replacePos_iff`, `isLegal_replacePos`, `isLegal_replacePos_iff`, `isValid_replacePos`, `isValid_replacePos_iff` |
| Section 4 (`\section{Proof}`, avoidance & basis, lines 109–117) | `Papers/arxiv_2208_03866/PerturbationAvoid.lean` | `finrank_puncturedPosSection_ge_of_not_all_deficient`, `exists_replacePos_deficientPosCount_lt`, `exists_replacePos_avoiding`, `witnessFourRat_replacePos_hypotheses` |
| Section 4 (`\section{Proof}`, inductive step, lines 109–121) | `Papers/arxiv_2208_03866/PerturbationSupport.lean` | `exists_legal_subwidget_or_replacePos_step` |
| Section 4 (`\section{Proof}`, reduction, lines 109–127) | `Papers/arxiv_2208_03866/PerturbationProof.lean` | `deficientPosCount_pos_of_isValid`, `valid_exists_legal_subwidget_via_perturbation` |
| Umbrella re-export | `Papers/arxiv_2208_03866.lean` | Re-exports `Defs`, `MainTheorems`, `Perturbation`, `PerturbationAvoid`, `PerturbationSupport`, and `PerturbationProof` |
