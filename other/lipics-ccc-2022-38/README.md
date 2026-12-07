# Formalization of *Improved Low-Depth Set-Multilinear Circuit Lower Bounds*

> This formalization is of the published version of the paper (DOI `10.4230/LIPIcs.CCC.2022.38`) — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then, e.g. in a subsequent revision or extended publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Deepanshu Kush and Shubhangi Saraf, *"Improved Low-Depth Set-Multilinear Circuit Lower Bounds"*, LIPIcs CCC 2022 (`doi:10.4230/LIPIcs.CCC.2022.38`).

All definitions and theorems are formalized inside `namespace Papers.lipics_ccc_2022_38` over canonical carriers from `Mathlib` and `PaperLib` (`PaperLib.AlgFormula`, `MvPolynomial`, `Matrix.rank`, `GaloisField 2 k`, `Lagrange.interpolate`), verified under standard Lean axioms.

## Modules

- [`Papers/lipics-ccc-2022-38.lean`](Papers/lipics_ccc_2022_38/): Umbrella module re-exporting all formalization submodules.
- [`Defs.lean`](Papers/lipics_ccc_2022_38/Defs.lean): Set-multilinear polynomials and formulas (`IsSetMultilinear`, `IsSetMultilinearFormulaOn`, `IsSetMultilinearFormula`), node count (`formulaNodeSize`), Nisan–Wigderson polynomials (`nwPoly`, `nwPolyTwoPow`, Definition 4), real-valued words and relative rank (`WordSpec`, `partialDerivMatrix`, `relrk`, Definitions 5–6), symmetric words (`symWord`, `signSum`), and finite uniform probability helpers (`unifProb`).
- [`RelativeRank.lean`](Papers/lipics_ccc_2022_38/RelativeRank.lean): Properties of `relrk_w` (Claim 7: imbalance `relrk_le_imbalance`, sub-additivity `relrk_add_le`, multiplicativity `relrk_mul` and `relrk_prod_fin`) and full relative rank of Nisan–Wigderson polynomials (Claim 8: `relrk_nwPoly_eq_one`, `relrk_nwPolyTwoPow_eq_one`, and odd-degree counterparts `relrk_nwPoly_of_odd`, `relrk_nwPolyTwoPow_of_odd`).
- [`ProbBounds.lean`](Papers/lipics_ccc_2022_38/ProbBounds.lean): Anti-concentration bounds for `signSum`, the partition clubbing procedure (`exists_clubbed_partition`), Claims 11 and 15 (`claim11_prob_bound`, `claim15_prob_bound`), and threshold inequalities (`depth_regime_bounds`, `unbounded_regime_bounds`).
- [`FormulaStructure.lean`](Papers/lipics_ccc_2022_38/FormulaStructure.lean): Semantic-to-syntactic set-multilinear pruning (`IsSyntacticSM`, `exists_syntacticSM_of_isSetMultilinearFormulaOn`), sum-of-products flattening (`SMProdTerm`, `exists_smProdTerm_decomp`), the Product Lemma (Lemma 13: `ProductLemmaTerm`, `lemma13_product_lemma`), and formula restriction (`restrictFormula_evalComm`).
- [`BoundedDepth.lean`](Papers/lipics_ccc_2022_38/BoundedDepth.lean): High-probability relative rank upper bound for bounded product-depth set-multilinear formulas (Lemma 10: `lemma10_relrk_bound`) and the bounded-depth lower bound for `NW_{2^k, d}` (Theorem 9: `theorem9_nw_depth_lower_bound_equiv`, `theorem9_nw_depth_lower_bound`).
- [`MainResults.lean`](Papers/lipics_ccc_2022_38/MainResults.lean): High-probability relative rank upper bound for unbounded-depth formulas (Lemma 14: `lemma14_relrk_bound`), the unbounded-depth lower bound for `NW_{2^k, d}` (Theorem 12: `theorem12_nw_unbounded_lower_bound_equiv`, `theorem12_nw_unbounded_lower_bound`), the explicit `N = n^2`-variate, degree-`n` hard polynomial `hardPoly` and its bounded-depth and unbounded-depth lower bounds (Theorem 1: `theorem1_depth_lower_bound`; Theorem 3: `theorem3_unbounded_lower_bound`), and unconditional non-vacuity witnesses (`nonvacuity_nw_formula`, `nonvacuity_hardPoly`).
- [`AppendixA.lean`](Papers/lipics_ccc_2022_38/AppendixA.lean): Word polynomials $P_w$ of Limaye–Srinivasan–Tavenas (Definition 16: `BitWordSpec`, `wordPoly`), exact rank and relative rank (`rank_partialDerivMatrix_wordPoly`, `relrk_wordPoly_eq`), and the depth-3 set-multilinear formula for balanced symmetric $P_w$ (`symWordPolyFormula`, `symWordPolyFormula_evalComm`, `symWordPolyFormula_isSetMultilinearFormula`, `symWordPolyFormula_depth_le`, `symWordPolyFormula_prodDepth_le`, `symWordPolyFormula_size`, `symWordPolyFormula_nodeSize_le`).

## Mapping to Paper Claims

| Paper Claim | Lean Declaration(s) |
|---|---|
| Definition 4 ($NW_{n,d}$) | `nwPoly`, `nwPolyTwoPow` |
| Definitions 5–6 ($\operatorname{relrk}_w$, $w_S$, $\mathbb{F}_{\mathrm{sm}}$) | `WordSpec`, `partialDerivMatrix`, `relrk`, `wordSum`, `IsSetMultilinear` |
| Claim 7 (imbalance, sub-additivity, multiplicativity) | `relrk_le_imbalance`, `relrk_add_le`, `relrk_mul`, `relrk_prod_fin` |
| Claim 8 ($\operatorname{relrk}_w(NW_{n,d})$) | `relrk_nwPoly_eq_one`, `relrk_nwPolyTwoPow_eq_one`, `relrk_nwPoly_of_odd`, `relrk_nwPolyTwoPow_of_odd` |
| Theorem 9 & Remark 2 (bounded-depth $NW_{n,d}$ lower bound) | `theorem9_nw_depth_lower_bound_equiv`, `theorem9_nw_depth_lower_bound` |
| Lemma 10 (bounded-depth $\operatorname{relrk}_w$ upper bound) | `lemma10_relrk_bound` |
| Claim 11 (bounded-depth partition anti-concentration) | `claim11_prob_bound` |
| Theorem 1 (bounded-depth $N^{\Omega(d^{1/\Delta}/\Delta)}$ lower bound) | `theorem1_depth_lower_bound` |
| Theorem 12 (unbounded-depth $NW_{n,d}$ lower bound) | `theorem12_nw_unbounded_lower_bound_equiv`, `theorem12_nw_unbounded_lower_bound` |
| Lemma 13 (Product Lemma) | `lemma13_product_lemma` |
| Lemma 14 (unbounded-depth $\operatorname{relrk}_w$ upper bound) | `lemma14_relrk_bound` |
| Claim 15 (geometric-decay partition anti-concentration) | `claim15_prob_bound` |
| Theorem 3 (unbounded-depth $N^{\Omega(\log N)}$ lower bound) | `theorem3_unbounded_lower_bound` |
| Appendix A / Definition 16 ($P_w$ rank & depth-3 formula) | `wordPoly`, `relrk_wordPoly_eq`, `wordPoly_symBitWord_eq_prod_sum`, `symWordPolyFormula` |

## Formalization Notes

- **Base-2 logarithms and explicit constants:** All occurrences of $\log$ in the paper are formalized as `Real.logb 2`, which matches the paper's `2 ^ (-k * ...)` and `log_3 d` comparisons across Lemmas 10 and 14, Claims 11 and 15, and Theorems 1, 3, 9, and 12. The informal "large enough $d$" / "large enough $N$" hypotheses and asymptotic $\Omega(\cdot)$ lower bounds are instantiated with explicit verified thresholds (`30 ≤ Real.logb 2 (Real.logb 2 d)` in Lemma 10 / Theorem 9, `30 ≤ Real.logb 2 (Real.logb 2 (n / 2))` in Theorem 1, `2 ^ 120 ≤ d` in Theorem 12, and `2 ^ 121 ≤ n` in Theorem 3).
- **Parity of $d$ in Claim 8, Theorem 9, and Theorem 12:** In the paper, Claim 8 is stated for balanced words $w \in \{k, -k\}^d$ with $w_{[d]} = 0$, which requires $d$ to be even. To prove Theorems 9 and 12 for all sufficiently large $d$ (both even and odd), `RelativeRank.lean` also establishes the odd-$d$ counterpart `relrk_nwPoly_of_odd` (conditioning on `signSum = 1`, where $\operatorname{relrk}_w(NW_{2^k, d}) = 2^{-k/2}$), and `ProbBounds.lean` bounds the corresponding probability `1 / (2 * Real.sqrt (2 * d + 1))` and absorbs the extra `1 / 2` factor in the exponent.
- **Arbitrary $n$ and full range of $\Delta$ in Theorems 1 and 3:** For general $n$ (not necessarily a power of $2$), `hardPoly F n` embeds $NW_{2^k, 2^k}$ with $k = \lfloor \log_2 n \rfloor$ on the first $2^k$ coordinates and pads the remaining coordinates $j \ge 2^k$ with $x_{0,j}$, so `restrictFormula_evalComm` reduces any set-multilinear formula computing `hardPoly F n` to one computing $NW_{2^k, 2^k}$ without increasing `size` or `prodDepth`. When $\Delta > \log_2(2^k) / \log_2(\log_2(2^k))$ (which can occur near the upper edge $\Delta \le \log_2 N / \log_2(\log_2 N)$), Theorem 1 invokes Theorem 12 together with $(2^k)^{1/\Delta} < \log_2(2^k)$.
- **Size metric:** Lower bounds are proved for leaf count `Φ.size`, which immediately yields the same lower bounds for total node count `formulaNodeSize Φ = Φ.size + Φ.gateCount` via `size_le_formulaNodeSize`.

## Source & Attribution

- **Title**: *Improved Low-Depth Set-Multilinear Circuit Lower Bounds*
- **Author(s)**: Deepanshu Kush, Shubhangi Saraf
- **Copyright**: Copyright © Deepanshu Kush, Shubhangi Saraf (retained under CC BY 4.0).
- **Source**: `lipics-ccc-2022-38`; DOI: https://doi.org/10.4230/LIPIcs.CCC.2022.38; LIPIcs CCC 2022
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the published LIPIcs CCC 2022 paper. No endorsement by or affiliation with the original authors or copyright holders is implied.
