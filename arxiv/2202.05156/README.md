# A simple sum for simplices (`arXiv:2202.05156v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

None. All compiled mathematical definitions, lemmas, theorems, corollaries, and concrete examples in `arXiv:2202.05156v1` (`higherdims.tex`) formalize cleanly under their stated hypotheses.

## Source & Attribution

- **Title**: *A simple sum for simplices*
- **Author(s)**: Christian Aebi, Grant Cairns
- **Copyright**: Copyright © 2022 Christian Aebi, Grant Cairns (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2202.05156 (`arXiv:2202.05156v1`); arXiv math.GM (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This folder contains a complete, unconditional Lean 4 formalization of every mathematical definition, intermediate lemma, proposition, theorem, corollary, and concrete geometric example in Christian Aebi and Grant Cairns, *"A simple sum for simplices"* (`arXiv:2202.05156v1`, `higherdims.tex`). Every theorem and lemma is verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

The formalization proves the main vector identity for any $n + 2$ points $A_0, \dots, A_{n+1} \in \mathbb{R}^n$ (all $n \in \mathbb{N}$, including $n = 0$):
$$\sum_{i=0}^{n+1} (-1)^{i(n+1)} \Delta_i A_i = 0,$$
where $\Delta_i = \det [A_{i+2} - A_{i+1} \mid \dots \mid A_{i+n+1} - A_{i+1}]$ (indices modulo $n + 2$), together with its translation-invariance corollary $\sum_{i=0}^{n+1} (-1)^{i(n+1)} \Delta_i = 0$, the odd-$n$ and even-$n$ signed-volume specializations, the planar quadrilateral identities in $\mathbb{R}^2$, and the 3-dimensional triangular bipyramid example.

## Module Map

- `Papers/arxiv_2202_05156.lean` — Top-level umbrella importing all modules below.
- `Papers/arxiv_2202_05156/Defs.lean` — Cyclic indexing (`cyclicPoint`), edge matrices (`simplexEdgeMatrix`), determinants $\Delta_i$ (`simplexDet`), signed simplex volumes (`signedSimplexVolume`), omitted-vertex matrices (`simplexOmittedMatrix`), the alternating vector sum $f$ (`simplexVectorSum`), and translation invariance (`simplexDet_translate`).
- `Papers/arxiv_2202_05156/AlternatingCriteria.lean` — Section 2 multilinear-algebra criteria: cyclic shift equivariance `(a)` (`IsCyclicEquivariant`), swap sign-reversal `(b)` (`IsSwapZeroOneNeg`), equality vanishing `(b')` (`VanishesOfEqZeroOne`), equivalence `(b) ↔ (b')`, generation of $S_k$ by `(0, 1, ..., k-1)` and `(0, 1)` (`subgroupClosure_finRotate_swap_eq_top`), construction of alternating maps from `(a)` and `(b')` (`toAlternatingMapOfCyclic`), and vanishing for $k > \dim V$ (`eq_zero_of_cyclic_and_eqZeroOne_of_finrank_lt`, `eq_zero_of_cyclic_and_eqZeroOne_of_card_basis_lt`).
- `Papers/arxiv_2202_05156/CofactorExpansion.lean` — Section 3 omitted-vertex cofactor expansion of $\Delta_i$ (`simplexDet_eq_sum_omitted`) and independence of $\Delta_i$ from $A_i$ (`simplexDet_update_self`).
- `Papers/arxiv_2202_05156/CofactorMultilinearity.lean` — Section 3 proof that $f$ vanishes when $A_m = 0$ (`simplexVectorSum_update_zero`) and is $(n+2)$-linear (`simplexVectorSumMultilinear`).
- `Papers/arxiv_2202_05156/SimplexIdentity.lean` — Section 3 verification of conditions `(a)` (`simplexVectorSum_isCyclicEquivariant`) and `(b')` (`simplexDet_eq_zero_of_two_le_of_eq_zero_one`, `simplexDet_zero_add_eq_zero_of_eq_zero_one`, `simplexVectorSum_vanishesOfEqZeroOne`), bundling into an alternating $(n+2)$-linear map (`simplexVectorSumAlternating`), the Main Theorem (`simplex_vector_sum_eq_zero`), the Corollary (`simplex_det_alternating_sum_eq_zero`), odd/even specializations (`simplex_det_sum_eq_zero_of_odd`, `simplex_det_alternating_sum_eq_zero_of_even`), and the signed-volume corollary (`signedSimplexVolume_alternating_sum_eq_zero`).
- `Papers/arxiv_2202_05156/SpecialCases.lean` — Low-dimensional specializations for $n = 1$ (`simplex_vector_sum_one_eq_zero`), $n = 2$ planar triangles/quadrilaterals (`planarTriangleArea`, `quadrilateral_det_identity`, `quadrilateral_area_identity`), $n = 3$ (`simplex_vector_sum_three_eq_zero`), and the triangular bipyramid computation (`triangularBipyramidPoints`, `triangularBipyramid_simplexDet_zero`–`four`, `triangularBipyramid_vector_sum_eq_zero`).
