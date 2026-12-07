# Unique Optima of the Delsarte Linear Program (`arXiv:2204.06090`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of:

- **Title**: *Unique Optima of the Delsarte Linear Program*
- **Author**: Rupert Li
- **Publication**: *Designs, Codes and Cryptography* 91 (2023), 2117–2140 (`DOI: 10.1007/s10623-023-01191-y`)
- **Preprint**: [`arXiv:2204.06090`](https://arxiv.org/abs/2204.06090)
- **Source**: `unique_optimum_LP.tex`
- **Umbrella Module**: [`Papers/arxiv-2204.06090.lean`](Papers/arxiv_2204_06090/)

## Source & Attribution

- **Title**: *Unique Optima of the Delsarte Linear Program*
- **Author(s)**: Rupert Li
- **Copyright**: Copyright © 2023 Rupert Li (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2204.06090 (`arXiv:2204.06090`); DOI: https://doi.org/10.1007/s10623-023-01191-y; Des. Codes Cryptogr. 91:2117-2140 (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all compiled mathematical definitions, lemmas, propositions, theorems, examples, remarks, and computational small-block-length classifications in `unique_optimum_LP.tex` (`arXiv:2204.06090v2`, stopping at `\end{document}` and excluding author draft comments), placed inside `namespace Papers.arxiv_2204_06090`. Every result is proved completely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no `sorry`, no custom axioms, and no unproved open-conjecture hypotheses.

Three minor boundary discrepancies in Section 3.1 of `unique_optimum_LP.tex` (`arXiv:2204.06090v2`)—concerning piecewise index overlaps at $n \in \{1, 2\}$ in the dual certificates and equality at odd $d = n$ in the Plotkin comparison—are documented alongside formal Lean counterexamples and sharp repaired theorems under [## Formalization Notes](#formalization-notes) below.

## Formalization Notes

1. **Boundary-index overlap in the even-$d$ upper-half dual certificate** (`unique_optimum_LP.tex:295`, `arXiv:2204.06090v2`, proof of Theorem 3.1):
   - *Source expression*: For even $d$ with $2d > n$, the dual candidate vector is written piecewise with mutually exclusive cases $j = 0$, $j = 1$, $j = n - 1$, and $0$ otherwise. At $(n, d) = (2, 2)$ (which satisfies $1 \le d \le n$ and $2d > n$), the indices $j = 1$ and $j = n - 1$ coincide ($1 = 2 - 1$). Taking only the $j = 1$ branch yields $c^{\mathrm{lit}} = (1, 3/8, 0)$ instead of adding both contributions to obtain $(1, 1/2, 0)$, which fails dual feasibility at $i = 2$ ($\sum_{j=0}^2 c^{\mathrm{lit}}_j K_j(2; 2) = 1/4 > 0$) and dual optimality ($\sum_{j=0}^2 c^{\mathrm{lit}}_j \binom{2}{j} = 7/4 \neq 2$).
   - *Counterexample*: `Papers.arxiv_2204_06090.erratum_theorem_3_1_even_dual_piecewise` in [`UpperHalfExamplesAndErrata.lean`](Papers/arxiv_2204_06090/UpperHalfExamplesAndErrata.lean) (proved under standard Lean axioms).
   - *Repair*: `Papers.arxiv_2204_06090.upperHalfDualOpt` in [`UpperHalf.lean`](Papers/arxiv_2204_06090/UpperHalf.lean) sums separate indicator terms for $j = 1$ and $j = n - 1$, establishing dual feasibility, dual optimality, and primal uniqueness across all $1 \le d \le n$ with $2d > n$ (`Papers.arxiv_2204_06090.unique_optimum_upper_half`).

2. **Boundary-index overlap in the odd-$d$ upper-half dual certificate** (`unique_optimum_LP.tex:333`, `arXiv:2204.06090v2`, proof of Theorem 3.1):
   - *Source expression*: For odd $d$ with $2d \ge n$, the dual candidate vector assigns $(2d - n + 1)^{-1}$ on $j \in \{1, n\}$ as a single set-membership branch. At $(n, d) = (1, 1)$ (which satisfies $1 \le d \le n$ and $2d \ge n$), the set $\{1, n\}$ collapses to $\{1\}$. Assigning $(2d - n + 1)^{-1} = 1/2$ rather than adding the $j = 1$ and $j = n$ contributions yields $c^{\mathrm{lit}} = (1, 1/2)$ instead of $(1, 1)$, failing dual feasibility at $i = 1$ ($\sum_{j=0}^1 c^{\mathrm{lit}}_j K_j(1; 1) = 1/2 > 0$) and dual optimality ($\sum_{j=0}^1 c^{\mathrm{lit}}_j \binom{1}{j} = 3/2 \neq 2$).
   - *Counterexample*: `Papers.arxiv_2204_06090.erratum_theorem_3_1_odd_dual_piecewise` in [`UpperHalfExamplesAndErrata.lean`](Papers/arxiv_2204_06090/UpperHalfExamplesAndErrata.lean) (proved under standard Lean axioms).
   - *Repair*: `Papers.arxiv_2204_06090.upperHalfDualOpt` in [`UpperHalf.lean`](Papers/arxiv_2204_06090/UpperHalf.lean) sums separate indicator terms for $j = 1$ and $j = n$, establishing dual feasibility, dual optimality, and primal uniqueness for all odd $d$ with $1 \le d \le n$ and $2d \ge n$ (`Papers.arxiv_2204_06090.unique_optimum_upper_half`).

3. **Non-strict Plotkin LP comparison at odd $d = n$** (`unique_optimum_LP.tex:374`, `arXiv:2204.06090v2`, Remark 3.3):
   - *Source expression*: For odd $d$ in the Plotkin range ($d \le n < 2d$), the remark writes the strict inequality $\frac{2d + 2}{2d - n + 1} < \frac{2d}{2d - n}$. At the boundary $d = n$ (for instance, the length-$3$ binary repetition code with $(n, d) = (3, 3)$), both quantities equal $2$, so strict inequality does not hold.
   - *Counterexample*: `Papers.arxiv_2204_06090.erratum_remark_3_3_strict_ineq` in [`UpperHalfExamplesAndErrata.lean`](Papers/arxiv_2204_06090/UpperHalfExamplesAndErrata.lean) (proved under standard Lean axioms on `TauCeti.repetitionCode (ZMod 2) (Fin 3)`).
   - *Repair*: `Papers.arxiv_2204_06090.plotkin_lp_comparison` and `Papers.arxiv_2204_06090.plotkin_optimalValue_comparison` in [`UpperHalfExamplesAndErrata.lean`](Papers/arxiv_2204_06090/UpperHalfExamplesAndErrata.lean) prove the non-strict inequality $\frac{2d + 2}{2d - n + 1} \le \frac{2d}{2d - n}$ throughout $d \le n < 2d$ and characterize strict inequality by `optimalValue n d < 2 * d / (2 * d - n) ↔ d < n`.

## Mathematical Overview and Section Mapping

| Paper Section | Topic & Main Results | Module(s) |
| :--- | :--- | :--- |
| Section 1 | Binary Delsarte primal (`IsQuasicode`) and dual (`IsDelsarteDualFeasible`) LPs, strong duality, complementary slackness, binary code distance distributions (`codeDistDist`) | [`DelsarteLP.lean`](Papers/arxiv_2204_06090/DelsarteLP.lean) |
| Section 2 | Binary Krawtchouk identities, reciprocity, column sums, recurrences, extension identity, submatrix row/column linear independence, Dumer–Kapralova interior bound | [`KrawtchoukPrelims.lean`](Papers/arxiv_2204_06090/KrawtchoukPrelims.lean), [`PaperLib/Combinatorics/Krawtchouk/Binary.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/Krawtchouk/Binary.lean) |
| Section 3.1 (Main Theorem) | Upper-half primal uniqueness (`2 * ⌈d/2⌉ > n - d`) and closed-form LP value | [`UpperHalf.lean`](Papers/arxiv_2204_06090/UpperHalf.lean) |
| Section 3.1 (Examples, Remark 3.3, & Boundary Notes) | Binary simplex & punctured simplex realizations, Plotkin bound comparison, and Section 3.1 boundary counterexamples | [`UpperHalfExamplesAndErrata.lean`](Papers/arxiv_2204_06090/UpperHalfExamplesAndErrata.lean) |
| Sections 3.2–3.4 | Non-uniqueness of dual optima at `d = n` (`n ≥ 3`), odd `d = n - 1`, and `d = 2` (`n ≥ 3`); complete `d = 1, 2` primal & dual characterizations | [`DualOptimaAndLowDist.lean`](Papers/arxiv_2204_06090/DualOptimaAndLowDist.lean) |
| Section 3.5 | Computable $O(n^2)$ Krawtchouk tables, exact strict-complementarity & 1D optimal-face LP certificates, uniqueness classification for `1 ≤ d ≤ n ≤ 23` | [`CertEngine.lean`](Papers/arxiv_2204_06090/CertEngine.lean), [`SmallCasesDist3.lean`](Papers/arxiv_2204_06090/SmallCasesDist3.lean), [`SmallCasesDist5And6.lean`](Papers/arxiv_2204_06090/SmallCasesDist5And6.lean), [`SmallCasesDistHigh.lean`](Papers/arxiv_2204_06090/SmallCasesDistHigh.lean), [`SmallCasesClassification.lean`](Papers/arxiv_2204_06090/SmallCasesClassification.lean) |
| Section 4 | Krawtchouk decomposition linear isomorphism (`krawtchoukDecomp` / `invKrawtchoukDecomp`), transformed LP (`IsDecompFeasible`), upper-half formula | [`KrawtchoukDecomp.lean`](Papers/arxiv_2204_06090/KrawtchoukDecomp.lean) |
| Section 5 & deferred Section 4 | Evenness vs Krawtchouk symmetry, quasicode & binary-code extension (`extendQuasicode`, `extendParityCode`, `TauCeti.parityExtend`, `TauCeti.parityExtension`), puncturing (`punctureQuasicode`), parity theorem, uniqueness transfer `(n - 1, 2e - 1) → (n, 2e)` | [`ExtendingAndPuncturing.lean`](Papers/arxiv_2204_06090/ExtendingAndPuncturing.lean) |
| Section 5 (Proposition 5.5) | Equivalence of symmetry-constrained LPs (`IsSymmDecompFeasible` / `IsTruncSymmDecompFeasible`) | [`SymmetryConstrainedLP.lean`](Papers/arxiv_2204_06090/SymmetryConstrainedLP.lean) |

## Highlighted Declarations

All declarations live in `namespace Papers.arxiv_2204_06090`:

- **Section 2 Krawtchouk Preliminaries**: `krawtchouk_reciprocity`, `krawtchouk_basic_properties`, `krawtchouk_orthogonality`, `krawtchouk_matrix_sq`, `linearIndependent_krawtchouk_rows`, `krawtchouk_column_sum_zero`, `krawtchouk_three_term_recurrence`, `krawtchouk_recurrence`, `krawtchouk_extension`, `krawtchouk_bound_one_pred`.
- **Primal/Dual LP & Duality**: `IsQuasicode`, `IsDelsarteDualFeasible`, `IsPrimalOptimal`, `IsDualOptimal`, `HasUniquePrimalOptimum`, `HasUniqueDualOptimum`, `optimalValue`, `convex_isIneqPrimalFeasible`, `exists_primalOptimal_and_dualOptimal`, `complementary_slackness_iff`, `code_card_le_optimalValue`, `mem_quasicodeSupport_codeDistDist`.
- **Upper Half, Low Distance, & Dual Classification**: `unique_optimum_upper_half`, `optimalValue_upper_half`, `two_mul_ceil_div_two_gt_sub_iff`, `simplexCode_isPrimalOptimal`, `simplexCode_realizes_upperHalf`, `plotkin_optimalValue_comparison`, `plotkin_lp_comparison`, `hasUniqueDualOptimum_self_iff`, `hasUniqueDualOptimum_pred_iff`, `unique_dual_optimum_pred`, `unique_optimum_dist_one`, `unique_optimum_dist_two`, `hasUniqueDualOptimum_dist_two_iff`.
- **Small-Parameter Classification (`1 ≤ d ≤ n ≤ 23`)**: `hasUniquePrimalOptimum_iff_of_le_23` (unique primal optimum if and only if `(n, d) ∉ {(17, 5), (21, 5), (23, 5)}`), `smallest_nonUniquePrimalOptimum`, explicit 1D optimal segments `segment_17_5`, `segment_21_5`, `segment_23_5`, and the non-converse parity-transfer witness `not_hasUniquePrimalOptimum_17_5_and_hasUnique_18_6`.
- **Krawtchouk Decomposition, Parity & Symmetry**: `krawtchoukDecompEquiv`, `isDecompFeasible_iff_isQuasicode`, `krawtchoukDecomp_upperHalfPrimalOpt`, `krawtchoukDecomp_of_isPrimalOptimal_upperHalf`, `isEvenQuasicode_iff_krawtchoukDecomp_symm`, `extendQuasicode_isQuasicode`, `hammingMinDist_extendParityCode`, `hammingMinDist_parityExtension`, `isEven_parityExtension`, `isEvenQuasicode_codeDistDist_of_isEven`, `codeDistDist_image_parityExtend`, `punctureQuasicode_isQuasicode`, `optimalValue_even_eq_pred_odd`, `exists_symm_primalOptimal_even`, `exists_primalOptimal_parity_agree`, `exists_primalOptimal_parity_implications`, `hasUniquePrimalOptimum_even_of_pred_odd`, `symmTrunc_isTruncSymmDecompFeasible_iff`, `isSymmDecompFeasible_symmExtend_iff`, `symmDecomp_optimalValue_eq`.

## Binary Krawtchouk Infrastructure

Reused general binary Krawtchouk polynomial theory (`TauCeti.krawtchouk 2 n j i`), including reciprocity, orthogonality, column sums, block-length recurrences, the extension identity (`Krawtchouk.tauCeti_two_extension`), the Dumer–Kapralova interior bound (`Krawtchouk.abs_tauCeti_two_le_abs_eval_one`), and deleted submatrix linear independence (`Krawtchouk.linearIndependent_tauCeti_two_dropZero`, `Krawtchouk.linearIndependent_tauCeti_two_dropZeroOne`), resides in [`PaperLib/Combinatorics/Krawtchouk/Binary.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/Krawtchouk/Binary.lean) and is recalled inside `namespace Papers.arxiv_2204_06090` in [`KrawtchoukPrelims.lean`](Papers/arxiv_2204_06090/KrawtchoukPrelims.lean).
