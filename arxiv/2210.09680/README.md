# Formalization of arXiv:2210.09680v1 — *On function $SX$ of additive complements*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Paper**: Jin-Hui Fang and Csaba Sándor, *On function $SX$ of additive complements* (`arXiv:2210.09680v1`, 2022-10-18)
- **Source**: `main.tex`
- **Root umbrella**: `Papers/arxiv_2210_09680.lean` (`Papers.arxiv_2210_09680`)
- **Reusable `PaperLib` foundations**:
  - `PaperLib/Combinatorics/Additive/AdditiveComplement.lean`: discrete and real counting functions (`Set.natCount`, `Set.realCount`), asymptotic additive complements (`Set.IsAdditiveComplement`), sum and upper-tail counts (`Set.sumRepCount`, `Set.upperTailCount`), and the rectangle counting identity.
  - `PaperLib/Combinatorics/Additive/PerfectComplement.lean`: mixed-radix place values and unique Cantor expansions (`Nat.mixedRadixProd`, `Nat.mixedRadixEval`), even- and odd-indexed Cantor sets (`Set.mixedRadixEvenSet`, `Set.mixedRadixOddSet`) with exact prefix and step-increment counting formulas, linear and `liminf` lower bounds for asymptotic additive complements, the De Bruijn–Fang–Sándor structural classification of infinite perfect additive complements (`Set.IsPerfectAdditiveComplement.eq_mixedRadix_of_infinite`), and finite-factor divergence of `max(A(x), B(x)) / √x`.
- **Scope**: Complete formalization of Theorems A, 1, 2, 3, and 4, Corollaries 1 and 2, the monotonicity and supremum remarks, and the statements of Problems 1 and 2 (as open `Prop` definitions) in `namespace Papers.arxiv_2210_09680`, with `0` `sorry`s.

## Source & Attribution

- **Title**: *On function $SX$ of additive complements*
- **Author(s)**: Jin-Hui Fang, Csaba Sándor
- **Source**: [https://arxiv.org/abs/2210.09680](https://arxiv.org/abs/2210.09680) (`arXiv:2210.09680v1`, 2022-10-18)
- **Copyright**: Copyright © 2022 Jin-Hui Fang and Csaba Sándor (retained by the original authors under CC BY 4.0).
- **Source Paper License**: [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/) ([legal code](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The original preprint is provided under CC BY 4.0 subject to its disclaimer of warranties and limitation of liability (Section 5 of [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_2210_09680.lean` and `Papers/arxiv_2210_09680/**/*.lean`) and accompanying `README.md` (`## Formalization Notes`) are a modified, adapted work generated autonomously by AI from the source preprint: informal definitions, lemmas, and theorems were translated into Lean 4 declarations with machine-checked proofs. Nothing in this formalization implies endorsement by, or affiliation with, the original authors or copyright holders.

## Source-to-Lean Correspondence

| Paper Item (`main.tex`) | Primary Lean Module(s) | Key Declarations |
| :--- | :--- | :--- |
| Sec. 1 — Additive complements, $A(x)$, $SX(A, B)$ (lines 243, 276–277) | `AdditiveComplement.lean`, `Defs.lean` | `Set.IsAdditiveComplement`, `Set.realCount`, `Papers.arxiv_2210_09680.sxValue`, `sxValue_eq_max_limsup` |
| Sec. 1 — Theorem A (Narkiewicz 1959, lines 245–246) | `TheoremTwo.lean` | `Papers.arxiv_2210_09680.tendsto_log_min_div_log_zero` |
| Sec. 1–2 — Theorem  & $C_0, f(\delta)$ (lines 251–258, 319–356) | `Defs.lean`, `TheoremOne.lean` | `constC0`, `fDelta`, `rootOne`, `rootTwo`, `limsup_log_min_div_log_le_fDelta`, `limsup_log_min_div_log_le_fDelta_real` |
| Sec. 1 — Remark on $f(0) = 0$, $f(C_0) = 0.5$, strict monotonicity (line 261) | `Defs.lean` | `fDelta_zero`, `fDelta_constC0`, `strictMonoOn_fDelta` |
| Sec. 1 — Corollary 1: $\min(A(x), B(x)) / \sqrt{x} \to 0$ (lines 266–268) | `TheoremTwo.lean` | `tendsto_min_div_sqrt_zero`, `tendsto_min_div_sqrt_zero_real` |
| Sec. 1 — Linear lower bound $A(x) B(x) \ge x - c_1$ & Corollary  (lines 270–274) | `PerfectComplement.lean`, `TheoremTwo.lean` | `Set.IsAdditiveComplement.exists_linear_lower_bound`, `tendsto_max_div_sqrt_atTop`, `tendsto_max_div_sqrt_atTop_real` |
| Sec. 1–2 — Theorem : $SX(A, B) \ge \sqrt{1 + C_0}$ (lines 279–281, 358–396) | `TheoremTwo.lean` | `sqrt_one_add_constC0_le_sxValue`, `sqrt_one_add_constC0_le_limsup_real`, `num_lt_sxValue` |
| Sec. 1 — Perfect additive complements & mixed-radix structure  (lines 283–287) | `PerfectComplement.lean` | `Set.IsPerfectAdditiveComplement`, `Set.mixedRadixEvenSet`, `Set.mixedRadixOddSet`, `Set.IsPerfectAdditiveComplement.eq_mixedRadix_of_infinite` |
| Sec. 1–2 — Theorem : $SX$ formula for Cantor complements (lines 289–296, 398–439) | `TheoremThree.lean` | `evenPeakRatio`, `oddPeakRatio`, `sxValue_mixedRadix`, `sxValue_mixedRadix_symm`, `sxValue_mixedRadix_real` |
| Sec. 1–2 — Theorem : infimum $\sqrt[4]{4.5}$ (lines 300–302, 441–538) | `TheoremFour.lean` | `fourthRoot_four_point_five_le_sxValue`, `tendsto_sxValue_approxOptimalRadix`, `sInf_sxValue_perfectAdditiveComplement`, `sInf_sxValue_perfectAdditiveComplement_real` |
| Sec. 1 — Remark: supremum $\infty$ via $m_{2i-1} = 2$, $m_{2i} = 3$ (lines 305–306) | `TheoremFour.lean` | `alternatingTwoThreeRadix`, `sxValue_alternatingTwoThreeRadix_eq_top`, `sSup_sxValue_perfectAdditiveComplement` |
| Sec. 1 — Open Problems 1 & 2 and subcritical witness (lines 310–316) | `TheoremFour.lean`, `OpenProblems.lean` | `isAdditiveComplement_witness_delta_one_fiftieth`, `problemOneProp`, `problemTwoProp`, `problemTwoProp_of_isPerfectAdditiveComplement`, `subcritical_witness_joint_verification` |

## Module Breakdown

| Module | Lines |
| :--- | ---: |
| `PaperLib/Combinatorics/Additive/PerfectComplement.lean` | 1,493 |
| `Papers/arxiv_2210_09680/Defs.lean` | 698 |
| `Papers/arxiv_2210_09680/TheoremOne.lean` | 989 |
| `Papers/arxiv_2210_09680/TheoremTwo.lean` | 459 |
| `Papers/arxiv_2210_09680/TheoremThree.lean` | 895 |
| `Papers/arxiv_2210_09680/TheoremFour.lean` | 1,146 |
| `Papers/arxiv_2210_09680/OpenProblems.lean` | 132 |
| `Papers/arxiv_2210_09680.lean` | 111 |

## Formalization Notes

None.
