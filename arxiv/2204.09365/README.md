# A Construction for Variable Dimension Strong Non-Overlapping Matrices (`arXiv:2204.09365`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Elena Barcucci, Antonio Bernini, Stefano Bilotta, and Renzo Pinzani's *A Construction for Variable Dimension Strong Non-Overlapping Matrices* (`arXiv:2204.09365`, *EPTCS* 386, 2023, pp. 25–34), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

Statement discrepancies and formalization notes for Elena Barcucci, Antonio Bernini, Stefano Bilotta, and Renzo Pinzani, *A Construction for Variable Dimension Strong Non-Overlapping Matrices* (`arXiv:2204.09365`, `Revision_for_AFL_2023.tex`):

1. **Cardinality formula Eq. (2) (`Revision_for_AFL_2023.tex`, lines 595–598)**:
   Equation (2) states the cardinality of $\mathcal{V}_{m \times n}^{(\leq)}$ as
   $$
     \lvert \mathcal{V}_{m \times n}^{(\leq)} \rvert
     = \sum_{h \leq m} \sum_{s \leq n} (\lvert V^s \rvert - 2)^{h - 2}
   $$
   (ranging over $2 \leq h \leq m$ and $s_0 \leq s \leq n$ as in Definition 7). Because every matrix in the slice $\mathcal{M}_{h \times s}$ has distinct designated top and bottom rows $T^s \neq B^s$ chosen from $V^s$, any width $s$ with $\lvert V^s \rvert < 2$ produces an empty slice (`Papers.arxiv_2204_09365.fixedDimMatricesFinset_eq_empty_of_lt_two`). However, at $h = 2$ the summand $(\lvert V^s \rvert - 2)^0$ evaluates to $1$, and when $\lvert V^s \rvert = 0$ the integer summand $(-2)^{h - 2}$ is nonzero for every $h \geq 2$.
   - **Counterexamples**:
     - On the paper's own quaternary worked example (`s₀ = 3`, `m = 4`, `n = 5`, with $\lvert V^3 \rvert = 4$, $\lvert V^4 \rvert = 0$, $\lvert V^5 \rvert = 3$), the constructed set has cardinality $10$, whereas the unfiltered double sum over $2 \leq h \leq 4$ and $3 \leq s \leq 5$ evaluates to $13$ over $\mathbb{Z}$ (`Papers.arxiv_2204_09365.unfiltered_card_discrepancy_exampleWordFamily`).
     - Even if every width $s \in [s_0, n]$ is required to be nonempty, extending the worked example by the strong non-overlapping singleton $V^4 = \{1300\}$ ($\lvert V^4 \rvert = 1$) still leaves $\lvert \mathcal{V}_{4 \times 5}^{(\leq)} \rvert = 10$, while the unfiltered integer sum evaluates to $11$ due to the $h = 2, s = 4$ term $(-1)^0 = 1$ (`Papers.arxiv_2204_09365.unfiltered_card_discrepancy_exampleNonemptyWordFamily`).
   - **Formalized statement**: Filtering the inner width sum to widths satisfying $\lvert V^s \rvert \geq 2$ yields the exact cardinality for all families (`Papers.arxiv_2204_09365.card_varDimMatricesFinset`), and coincides with the unfiltered sum in both $\mathbb{N}$ and $\mathbb{Z}$ whenever $\lvert V^s \rvert \geq 2$ for every $s \in [s_0, n]$ (`Papers.arxiv_2204_09365.card_varDimMatricesFinset_of_two_le_card`, `Papers.arxiv_2204_09365.card_varDimMatricesFinset_int_of_two_le_card`).

2. **Border-row pair selection in the Section 4 Gray code (`Revision_for_AFL_2023.tex`, lines 736–743 and 845–846)**:
   Given a Gray code $GV^s = \{w_1, w_2, \ldots, w_t, w_{t+1}, w_{t+2}\}$ ($t > 0$) for a non-overlapping set $V^s$ of length-$s$ strings ($\lvert V^s \rvert \geq 3$), Section 4 states: *"We choose two strings from $GV^s$. Without loss of generality, we choose $w_{t+1}$ and $w_{t+2}$"*, and later justifies the recursive reflected code $GN_{h+1, s}$ on $N_{h, s}$ because *"the lists $A_1, A_2, \ldots, A_q$ and $w_1, w_2, \ldots, w_t$ are Gray codes for hypothesis"*. Removing two arbitrary interior words from a strict $1$-Gray code $GV^s$ need not leave a $1$-Gray code on the remaining $t$ words.
   - **Counterexample**: For the quaternary non-overlapping set $V^3 = \{110, 210, 310, 320\}$ ordered as the strict $1$-Gray code $GV^3 = [210, 110, 310, 320]$, choosing $w_{\mathrm{top}} = 210$ and $w_{\mathrm{bot}} = 310$ leaves $V^3 \setminus \{210, 310\} = \{110, 320\}$ at Hamming distance $2$, so the $3 \times 3$ slice $M_{3, 3}$ admits no strict $1$-Gray code (`Papers.arxiv_2204_09365.not_exists_isMatrixGrayCode_quaternary_bad_pair`).
   - **Formalized statement**: Writing the word Gray code as `words ++ [wTop, wBot]` (`0 < words.length`), i.e., choosing the trailing pair $w_{t+1}, w_{t+2}$ so that the prefix $w_1, \ldots, w_t$ remains a Gray code, makes $GN_{h, s}$ and $GM_{h+2, s}$ genuine Gray codes for every $h$ (`Papers.arxiv_2204_09365.isMatrixKGrayCode_grayCodeInner`, `Papers.arxiv_2204_09365.isMatrixGrayCode_grayCodeInner`, `Papers.arxiv_2204_09365.isMatrixKGrayCode_grayCodeFramed`, `Papers.arxiv_2204_09365.isMatrixGrayCode_grayCodeFramed`).

### Minor Expository Notes

- **Proof of Proposition 1 (`Revision_for_AFL_2023.tex`, lines 561–585)**: The proof derives a row-by-row factorization of an overlapping block $E$ across rows $C_i, D_j \in \mathcal{V}_n$, noting that a proper prefix-suffix or proper infix overlap contradicts strong non-overlappingness of $\mathcal{V}_n$. When $c = s = t$, the first bullet ($C_i = u e_\ell v$ and $D_j = e_\ell$ with $u = v = \varepsilon$) also permits full-row equality $C_i = D_j = e_\ell$; in that case, the top/bottom frame coverage $fr(C_{i,j}) \cup fr(D_{i',j'}) = \{l, t, r, b\}$ together with the border-row constraints ($T^s \neq B^s$ occurring exclusively at the first and last rows, as motivated in lines 475–482) forces both blocks to span all rows and columns of $C$ and $D$, giving $(h_1, s_1, C) = (h_2, s_2, D)$ with zero shift (`eq_and_full_window_of_windowOverlaps_varDimMatrices`).
- **Typography (`Revision_for_AFL_2023.tex`, lines 290, 361, 607)**: Line 290 contains a prose slip ("equal to a proper *prefix* of the other" in place of *suffix*, stated accurately in line 359); line 361 spells "slef non-overlapping"; line 607 writes $\mathcal{M}_{h \times s}^{(\leq)}$ in the union display and $\mathcal{M}_{h \times s}$ in lines 610–700 for the fixed-dimension slices.

## Source & Attribution

- **Title**: *A Construction for Variable Dimension Strong Non-Overlapping Matrices*
- **Author(s)**: Elena Barcucci, Antonio Bernini, Stefano Bilotta, Renzo Pinzani
- **Copyright**: Copyright © 2022 Elena Barcucci, Antonio Bernini, Stefano Bilotta, Renzo Pinzani (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2204.09365 (`arXiv:2204.09365v3`); DOI: https://doi.org/10.4204/EPTCS.386.4; EPTCS 386, 2023, pp. 25-34
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every mathematical definition, construction, proposition, proof argument, enumeration formula, worked quaternary example, and reflected matrix Gray code construction in `Revision_for_AFL_2023.tex` is formalized in `namespace Papers.arxiv_2204_09365` and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with reusable finite-word cross-bifix-freeness, strong non-overlapping word-set theory, and canonical word Gray code predicates imported from `PaperLib.Combinatorics.Words.NonOverlapping` and `PaperLib.Combinatorics.Words.GrayCode`. Two statement discrepancies (widths with $|V^s| < 2$ in the cardinality double sum Eq. (2) and interior-pair removal in the Section 4 Gray code construction) are documented with concrete counterexamples and exact formulations in `## Formalization Notes`.

## Module Structure

- [`Papers/arxiv_2204_09365.lean`](Papers/arxiv_2204_09365/): root module exporting all paper submodules.
- [`Papers/arxiv_2204_09365/Defs.lean`](Papers/arxiv_2204_09365/Defs.lean): matrix border sides (`FrameSide`), rectangular block partitions (`BlockPartition`), submatrix blocks and border frames (`BlockPartition.block`, `BlockPartition.frame`), dimension-heterogeneous block equality (`EqualBlock`), matrix overlap, self-overlap, and strong non-overlapping pairs and variable-dimension sets (`IsOverlapping`, `IsSelfOverlapping`, `IsStrongNonOverlapping`, `IsStrongNonOverlappingSet`), and row-word bridges (`rowWord`, `ofRowWords`).
- [`Papers/arxiv_2204_09365/Overlapping.lean`](Papers/arxiv_2204_09365/Overlapping.lean): coordinate-window overlap (`WindowOverlaps`), equivalence with $\le 3 \times \le 3$ block partitions (`isOverlapping_iff_exists_threeByThree`), proper-partition self-overlap characterization (`isSelfOverlapping_iff_proper_block`), submatrix containment overlap (`isOverlapping_of_contained`, `isOverlapping_of_submatrix`), computable decidability instances, and the quaternary frame and overlap examples of Section 2.
- [`Papers/arxiv_2204_09365/Construction.lean`](Papers/arxiv_2204_09365/Construction.lean): unequal-width non-overlap (`isStrongNonOverlapping_of_col_ne`), vertical overlap modes without top/bottom row constraints (`isOverlapping_of_row_submatrix`, `isOverlapping_of_row_prefix_suffix`), fixed- and variable-dimension matrix constructions (`fixedDimMatrices`, `varDimMatrices`, `fixedDimMatricesFinset`, `varDimMatricesFinset`), row-slice overlap factorization (`rowWord_overlap_cases_of_windowOverlaps`), Proposition 1 (`isStrongNonOverlappingSet_varDimMatrices`, `isStrongNonOverlappingSet_varDimMatrices_of_le`), uniform-width specialization (`isStrongNonOverlappingSet_fixedDimMatrices`), and sharpness of strong versus plain non-overlapping word sets.
- [`Papers/arxiv_2204_09365/Enumeration.lean`](Papers/arxiv_2204_09365/Enumeration.lean): exact cardinality formulas (`fixedDimMatricesFinset_eq_empty_of_lt_two`, `card_fixedDimMatricesFinset`, `card_varDimMatricesFinset`, `card_varDimMatricesFinset_of_two_le_card`, `card_varDimMatricesFinset_int_of_two_le_card`), worked quaternary example over `{0, 1, 2, 3}` (`card_varDimMatricesFinset_example = 10` and 6-slice disjoint decomposition), and unfiltered-sum discrepancy witnesses.
- [`Papers/arxiv_2204_09365/GrayCode.lean`](Papers/arxiv_2204_09365/GrayCode.lean): entrywise matrix and word Hamming distances (`matrixHammingDist`, `wordHammingDist`), `k`-Gray and strict `1`-Gray code predicates on canonical `List.IsGrayCode`, inner-row matrices $N_{h,s}$ and framing bijection onto $M_{h+2,s}$, recursive reflected Gray codes $GN_{h,s}$ (`grayCodeInner`) and $GM_{h+2,s}$ (`grayCodeFramed`), parity endpoint characterizations, main Gray code theorems, and quaternary witnesses.
- `## Formalization Notes`: statement discrepancies and formalization notes.

### Supporting Library Modules

- [`PaperLib/Combinatorics/Words/NonOverlapping.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/Words/NonOverlapping.lean): cross-bifix-free word pairs (`List.IsCrossBifixFree`), non-overlapping and strong non-overlapping word pairs and sets (`List.IsNonOverlapping`, `List.IsStrongNonOverlapping`, `List.IsNonOverlappingSet`, `List.IsStrongNonOverlappingSet`), decidability instances, boundary-aligned slice-overlap rigidity (`List.eq_of_isStrongNonOverlapping_slice_overlap`), and binary separation witnesses.
- [`PaperLib/Combinatorics/Words/GrayCode.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/Words/GrayCode.lean): single-position word Hamming steps (`List.IsHammingStep`) and canonical finite-word Gray codes (`List.IsGrayCode`).

## Main Results

| Source Result (`Revision_for_AFL_2023.tex`) | Lean Declaration (`namespace Papers.arxiv_2204_09365` / `List`) |
|:--- |:--- |
| Definition 1 (block frame, §2) | `FrameSide`, `BlockPartition.frame`, `BlockPartition.mem_frame_iff` |
| Definition 2 (overlapping & self-overlapping matrices, §2) | `BlockPartition`, `EqualBlock`, `IsOverlapping`, `IsSelfOverlapping`, `isSelfOverlapping_iff_proper_block` |
| Least fine $\le 3 \times \le 3$ partition & containment (§2) | `WindowOverlaps`, `isOverlapping_iff_exists_threeByThree`, `isOverlapping_of_contained` |
| Definitions 3–4 (strong non-overlapping matrices & sets, §2) | `IsStrongNonOverlapping`, `IsStrongNonOverlappingSet` |
| Definitions 5–6 (strong non-overlapping words & sets, §2) | `List.IsCrossBifixFree`, `List.IsNonOverlapping`, `List.IsStrongNonOverlapping`, `List.IsStrongNonOverlappingSet` |
| Definition 7 (variable-dimension construction, §3) | `fixedDimMatrices`, `varDimMatrices`, `fixedDimMatricesFinset`, `varDimMatricesFinset` |
| Proposition 1 (strong non-overlapping property, §3) | `rowWord_overlap_cases_of_windowOverlaps`, `isStrongNonOverlappingSet_varDimMatrices`, `isStrongNonOverlappingSet_varDimMatrices_of_le` |
| Cardinality Eq. (2) (§3) & worked example | `card_fixedDimMatricesFinset`, `card_varDimMatricesFinset`, `card_varDimMatricesFinset_of_two_le_card`, `card_varDimMatricesFinset_example` |
| Reflected matrix Gray codes $GN_{h,s}$ & $GM_{h+2,s}$ (§4) | `grayCodeInner`, `grayCodeFramed`, `isMatrixKGrayCode_grayCodeInner`, `isMatrixGrayCode_grayCodeFramed`, `isStrongNonOverlappingSet_and_isMatrixGrayCode_grayCodeFramed` |
