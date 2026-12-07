# Packing $1.35 \cdot 10^{11}$ Rectangles into a Unit Square

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the Meir–Moser rectangle packing results in Mingliang Zhu and Antal Joós, *"Packing $1.35\cdot 10^{11}$ rectangles into a unit square"* (`arXiv:2211.10356v1`).

## Formalization Notes

This section records the local proof-step adjustments and conditionalization choices made while formalizing Mingliang Zhu and Antal Joós, *"Packing $1.35\cdot 10^{11}$ rectangles into a unit square"* (`arXiv:2211.10356v1`, `packing_rectangles02.3.tex`).

### 1. Subsection 2.3 Proof-Step Exponent Typo and Equality Wording (`packing_rectangles02.3.tex:211`, `arXiv:2211.10356v1`)

- **Source location**: `packing_rectangles02.3.tex` (`arXiv:2211.10356v1`), Subsection 2.3 (*Theorem for estimating the area*), proof line 211:
  > *"The length of the $i$-th row is $\ln 2+\frac{1}{2^{i-1}n}<\ln 2+\frac{1}{2n}$ for $i=1,2,\ldots$."*

- **Note**:
  1. Applying lines 204–210 with $n$ replaced by $2^{i-1} n$ gives an upper bound of
     $$\frac{1}{2^{i-1}n} + \ln 2 - \frac{1}{2^i n} = \ln 2 + \frac{1}{2^i n},$$
     not $\ln 2 + \frac{1}{2^{i-1} n}$.
  2. With the printed exponent $2^{i-1} n$, the strict inequality fails at $i = 1$ for every $n \ge 1$ (including $n = 1000$ under Theorem 2.1's standing hypothesis $1000 \le n$), because
     $$\ln 2 + \frac{1}{2^{1-1} n} = \ln 2 + \frac{1}{n} > \ln 2 + \frac{1}{2n}.$$
     It also fails at $i = 2$, where $\ln 2 + \frac{1}{2^{2-1} n} = \ln 2 + \frac{1}{2n}$ holds with equality rather than strict inequality.
  3. Moreover, $\ln 2 + \frac{1}{2^i n}$ is a strict upper bound on the actual $i$-th row length $\sum_{k=2^{i-1} n}^{2^i n - 1} \frac{1}{k}$, rather than an equality.

- **Impact**: Theorem 2.1 (`packing_rectangles02.3.tex:182–185`) and Corollary 2.2 (`packing_rectangles02.3.tex:227–229`) are unaffected and remain completely true: replacing $2^{i-1} n$ by $2^i n$ yields the uniform bound $< \ln 2 + \frac{1}{2^i n} \le \ln 2 + \frac{1}{2n}$ for all $i \ge 1$ and $n \ge 1$ (and $< 1$ for all $n \ge 2$).

- **Lean verification and repair (`Papers/arxiv_2211_10356/Errata.lean`)**:
  - `Papers.arxiv_2211_10356.row_length_bound_typo_counterexample_at_one`: proves $\ln 2 + \frac{1}{2n} < \ln 2 + \frac{1}{2^{1-1} n}$ for every $n \ge 1$.
  - `Papers.arxiv_2211_10356.not_row_length_bound_typo_at_one_1000`: disproves the printed $i = 1$ strict inequality at $n = 1000$.
  - `Papers.arxiv_2211_10356.row_length_bound_typo_eq_at_two` and `Papers.arxiv_2211_10356.not_row_length_bound_typo_at_two_1000`: prove equality at $i = 2$ and disprove strict inequality at $n = 1000$.
  - `Papers.arxiv_2211_10356.row_length_strictly_lt_claimed`: verifies that the actual row-1 length is strictly smaller than $\ln 2 + \frac{1}{2^{1-1} n}$ for every $n \ge 1$ (including $n = 1000$).
  - `Papers.arxiv_2211_10356.row_length_lt_log_two_add_inv_pow_two_mul`: proves the sharp amended bound $\sum_{k=2^{i-1} n}^{2^i n - 1} \frac{1}{k} < \ln 2 + \frac{1}{2^i n} \le \ln 2 + \frac{1}{2n}$ for all $n \ge 1$ and $i \ge 1$.

### 2. Conditionalization of Corollary 2.2 on the Subsection 2.1 Computer Packing (`packing_rectangles02.3.tex:129–133, 225–229`)

- **Source location**: `packing_rectangles02.3.tex` (`arXiv:2211.10356v1`), Subsection 2.1 (lines 129–133) and Corollary 2.2 (lines 225–229).
- **Note**: The manuscript cites an external Julia computer search packing the first $10^{11}$ rectangles into $[0, 1]^2$ while leaving an empty box $E$ of dimensions $1.8888838763176668 \cdot 10^{-6} \times 1.8888938763438099 \cdot 10^{-6}$, and states Corollary 2.2 (*"From the computer program result of subsection 2.1, we have Corollary..."*) unconditionally on that computational output. Rather than introducing a custom axiom, the Lean formalization exposes that external search output as an explicit hypothesis `(hcomp : HasMeirMoserPackingWithEmptyBox juliaPackedCount emptyBoxWidth emptyBoxHeight)` in the $10^{11}$-specific theorems (`hasMeirMoserPrefixPacking_after_emptyBox`, `hasMeirMoserPrefixPacking_totalPackedTarget`, `pack_all_from_emptyBox_corollary`, `pack_all_from_emptyBox_epsilon_bound`, and `pack_all_from_emptyBox_lShaped_epsilon_bound`). Theorem 2.1 (`pack_all_of_pack_prefix`, `pack_all_of_pack_prefix_lShaped`, and their unconditional `n = 1000` instantiations) is proved unconditionally under standard Lean axioms.

## Source & Attribution

- **Title**: Packing $1.35\cdot 10^{11}$ rectangles into a unit square
- **Authors**: Mingliang Zhu, Antal Joós
- **Copyright**: Copyright © 2022 Mingliang Zhu and Antal Joós (retained under CC BY 4.0; no separate copyright line appears in `packing_rectangles02.3.tex`)
- **Source**: [https://arxiv.org/abs/2211.10356](https://arxiv.org/abs/2211.10356) (`arXiv:2211.10356v1`, 2022-11-17, `packing_rectangles02.3.tex`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0), [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) (legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: Provided without warranties as set forth in Section 5 of the CC BY 4.0 license ([https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv_2211_10356/*.lean` and `README.md`) is an AI-generated adaptation translated and formalized from `arXiv:2211.10356v1`. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Formalized Results

All declarations live in `namespace Papers.arxiv_2211_10356` and are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) using genuine geometric axis-parallel rotatable rectangle packings in $\mathbb{R}^2$ (`EuclideanGeometry.IsAxisParallelRotatableRectPacking` and `EuclideanGeometry.HasAxisParallelRotatableRectPacking`) and two-dimensional Lebesgue measure (`MeasureTheory.volume`).

- **Unconditional Lean formalizations**:
  - Telescoping area series $\sum_{i=1}^{\infty} \frac{1}{i(i+1)} = 1$, partial sums $\sum_{i=1}^{N} \frac{1}{i(i+1)} = 1 - \frac{1}{N+1}$, and tail remainders $\frac{1}{N+1}$.
  - Subsection 2.1 numerical and geometric bounds for $N = 10^{11}$: remaining area $< 10^{-11}$, empty-box side bounds $<\sqrt{10^{-11}} = \sqrt{10}\cdot 10^{-6}$, $188888^2 > 3.5\cdot 10^{10}$, the Subsection 2.2 Table 1 ratio $0.3568$ at $10^{11}$, the general empty-box grid-extension theorem (`hasMeirMoserPrefixPacking_add_grid`), and the unconditional $188888 \times 188888$ uniform grid packing of the rectangles $P_{10^{11}+1}, \dots, P_{10^{11}+188888^2}$ inside the empty box $E$.
  - Explicit kernel-verified packings of the first $999$ rectangles (leaving an empty $(5/252) \times (5/252)$ box), the first $1000$ rectangles (matching Section 2 Figure 1), and the first $1360 = 999 + 19^2$ rectangles (unconditionally instantiating `hasMeirMoserPrefixPacking_add_grid`) into $[0, 1]^2$, unconditionally discharging the $n \ge 1000$ hypothesis of Theorem 2.1 at $n = 1000$.
  - Full proof of Theorem 2.1 (`packing_rectangles02.3.tex:182–185`, both for $n \ge 2$ and for $n \ge 1000$): the tail rectangles $P_n, P_{n+1}, \dots$ pack into a single $(\ln 2 + \frac{1}{2n}) \times \frac{2}{n}$ box (`hasMeirMoserTail_rect_packing`), and any $[0, 1]^2$ packing of $P_1, \dots, P_{n-1}$ extends via dyadic horizontal/vertical strip stacking into an explicit $L$-shaped container `lShapedContainer (1 / n) L₁ L₂ ⊆ [0, 1 + 1/n]^2` (with $0 \le L_1, L_2 < \ln 2 + \frac{1}{2n} \le 1$) of finite Lebesgue area $< 1 + \frac{2}{n}(\ln 2 + \frac{1}{2n})$.
  - Unconditional $n = 1000$ instantiation (`pack_all_1000_unconditional`, `pack_all_1000_lShaped_unconditional`) and formalization of the Subsection 2.3 line-211 proof-step index discrepancy with adjusted formulation (`## Formalization Notes` and `Errata.lean`).
- **Conditional Corollary 2.2 (`packing_rectangles02.3.tex:227–229`, Subsection 2.1 external Julia program premise)**:
  - Subsection 2.1 reports that an external Julia program packed the first $10^{11}$ rectangles into $[0, 1]^2$ leaving an empty box $E$ of dimensions $1.8888838763176668 \cdot 10^{-6} \times 1.8888938763438099 \cdot 10^{-6}$ (and Table 1 lists summary ratios for $10^3$–$5 \cdot 10^{10}$ from that same program). Matching the preprint's explicit premise *"From the computer program result of subsection 2.1, we have Corollary..."* (see `## Formalization Notes` §2), the $10^{11}$-specific theorems (`hasMeirMoserPrefixPacking_after_emptyBox`, `hasMeirMoserPrefixPacking_totalPackedTarget`, `pack_all_from_emptyBox_corollary`, `pack_all_from_emptyBox_epsilon_bound`, and `pack_all_from_emptyBox_lShaped_epsilon_bound`) include `(hcomp : HasMeirMoserPackingWithEmptyBox juliaPackedCount emptyBoxWidth emptyBoxHeight)` directly in their statement signatures rather than introducing an axiom.

## Source-to-Module Mapping

All declarations below reside in `namespace Papers.arxiv_2211_10356`.

| Source section (`arXiv:2211.10356v1`) | Lean module | Main declarations |
|:--- |:--- |:--- |
| Abstract, Sec. 1, and Subsec. 2.1/2.3 constants | `Defs.lean` | `meirMoserWidth`, `meirMoserHeight`, `HasMeirMoserPrefixPacking`, `HasMeirMoserFullPacking`, `HasMeirMoserPackingWithEmptyBox`, `juliaPackedCount`, `emptyBoxWidth`, `emptyBoxHeight`, `gridSideCount`, `totalPackedTarget`, `corollarySide`, `corollaryEpsilonBound` |
| Sec. 2 (Fig. 1) & Subsec. 2.3 hypothesis at $n = 1000$ | `Witness.lean` | `hasMeirMoserPackingWithEmptyBox_999`, `hasMeirMoserPrefixPacking_999` |
| Abstract, Sec. 1 series, Subsec. 2.1 tail grid & Subsec. 2.2 ($10^{11}$ row) | `SeriesAndBox.lean` | `hasSum_meirMoser_area`, `tsum_meirMoser_area_eq_one`, `sum_meirMoser_area_prefix`, `sum_Icc_meirMoser_area`, `tsum_meirMoser_area_tail`, `remainingArea_juliaPackedCount_lt`, `emptyBoxWidth_lt_sqrt`, `emptyBoxHeight_lt_sqrt`, `sq_gridSideCount_gt`, `emptyBox_area_ratio_juliaPackedCount`, `hasMeirMoserTail_grid_packing`, `hasMeirMoserTail_grid_packing_emptyBox`, `hasMeirMoserPrefixPacking_add_grid`, `hasMeirMoserPrefixPacking_after_emptyBox`, `hasMeirMoserPrefixPacking_totalPackedTarget`, `corollarySide_sq_lt` |
| Sec. 2 (Fig. 1, 1000/1360 rects), Subsec. 2.3 Theorem 2.1 & Corollary 2.2 | `AreaEstimate.lean` | `integral_inv_ico_eq_log_two`, `sum_Ico_inv_lt_log_two_add`, `log_two_add_inv_lt_one`, `hasMeirMoserRowOnePacking`, `hasMeirMoserTailRowsPacking`, `hasMeirMoserTail_rect_packing`, `pack_all_of_pack_prefix_lShaped_ge_two`, `pack_all_of_pack_prefix_lShaped`, `pack_all_of_pack_prefix`, `hasMeirMoserPrefixPacking_1000`, `hasMeirMoserPrefixPacking_1360`, `pack_all_1000_lShaped_unconditional`, `pack_all_1000_unconditional`, `pack_all_from_emptyBox_corollary`, `pack_all_from_emptyBox_epsilon_bound`, `pack_all_from_emptyBox_lShaped_epsilon_bound` |
| Subsec. 2.3 (proof line 211 index note) | `Errata.lean` | `row_length_bound_typo_counterexample_at_one`, `not_row_length_bound_typo_at_one_1000`, `row_length_bound_typo_eq_at_two`, `not_row_length_bound_typo_at_two_1000`, `row_length_strictly_lt_claimed`, `row_length_lt_log_two_add_inv_pow_two_mul` |

## Verification

- `lake build`
- `lake exe runLinter --no-build`
- `lake exe axioms`
- `lake exe module-system Papers.arxiv_2211_10356`
