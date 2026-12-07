# Formalization of `arXiv:2204.14023`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Clemens Heuberger, Sarah J. Selkirk, and Stephan Wagner, *Enumeration of Generalized Dyck Paths Based on the Height of Down-Steps Modulo $k$* (`arXiv:2204.14023v1`, The Electronic Journal of Combinatorics, 2023).

## Formalization Notes

Formalized source: Clemens Heuberger, Sarah J. Selkirk, Stephan Wagner, *Enumeration of Generalized Dyck Paths Based on the Height of Down-Steps Modulo $k$* (`arXiv:2204.14023v1`, The Electronic Journal of Combinatorics, 2023, DOI `10.37236/11218`).

None.

## Source & Attribution

- **Title**: *Enumeration of Generalized Dyck Paths Based on the Height of Down-Steps Modulo $k$*
- **Author(s)**: Clemens Heuberger, Sarah J. Selkirk, Stephan Wagner
- **Copyright**: Copyright © 2023 Clemens Heuberger, Sarah J. Selkirk, Stephan Wagner (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2204.14023 (`arXiv:2204.14023`); DOI: https://doi.org/10.37236/11218; The Electronic Journal of Combinatorics
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, intermediate lemmas, propositions, theorems, corollaries, combinatorial bijections, generating-series identities, Schur-positivity remarks, and worked figure/table benchmarks from `modk.tex` (`arXiv:2204.14023v1`) are formalized in Lean 4 (`namespace Papers.arxiv_2204_14023`) under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero extra axioms.

Division-based closed forms are paired with cleared-denominator identities and explicit boundary companions:
- Theorem 3 (`card_pathsWithModCounts_eq`, `cast_card_pathsWithModCounts_eq`) takes `1 ≤ n` (guarding division by `n = 0`), while `mul_card_pathsWithModCounts_eq` holds for all `n : ℕ` and `card_pathsWithModCounts_zero` handles `n = 0`.
- Theorem 4 (`totalDownStepsMod_lower_eq`, `totalDownStepsMod_upper_eq`, `cast_totalDownStepsMod_upper_eq`) takes `2 ≤ n` (guarding `n - 1 = 0` and `n - 2`), while `totalDownStepsMod_zero` and `totalDownStepsMod_one` give exact boundary values for `n = 0, 1`, and Corollary 5 (`avgDownStepsMod_upper_eq`, `avgDownStepsMod_lower_eq`) holds for all `n : ℕ`.
- Table 1 OEIS sequence checks are verified explicitly for `k = 1, 2, 3` (`n = 0..4`) alongside the general Raney enumeration theorem (`card_genDyckPath_eq`) for all `t < k` and `n : ℕ`, and all 45 entries plus row sums of Table 2 (`k = 3, n = 4`) are verified directly from Theorem 3.

## Module Map

- [`Papers/arxiv_2204_14023.lean`](Papers/arxiv_2204_14023/): top-level umbrella module exporting all 12 submodules.
- [`Defs.lean`](Papers/arxiv_2204_14023/Defs.lean): $k_t$-Dyck paths (`GenDyckPath`), prefix heights (`height`), indexed steps (`step`), `empty`, `topArch`, monotone boundary inclusion (`ofLe`), and `(1, 0)` equivalence with Mathlib's `DyckWord` (`equivDyckWord`).
- [`GridModel.lean`](Papers/arxiv_2204_14023/GridModel.lean): rectangular grid model (`IsValidUpSeq`, `equivUpSeq`), computable `Fintype`, down-step endpoint height statistics modulo $k$ (`downStepCountMod`), refined sets $\mathcal{K}_{k, t}^n(a_1, \ldots, a_k)$ (`pathsWithModCounts`), and Figure 1 ($\mathcal{K}_{3, 1}^3(1, 0, 2)$).
- [`DyckStats.lean`](Papers/arxiv_2204_14023/DyckStats.lean): classical `DyckWord` heights (`dyckHeight`), peaks (`IsPeak`, `MarkedPeak`), valleys (`IsValley`, `MarkedValley`), valley index sums (`valleyIndexSum`, `DoubleMarkedValley`), and Figure 5 (`fig5Word`).
- [`StepExpansion.lean`](Papers/arxiv_2204_14023/StepExpansion.lean): two-for-one up-step expansion (`expandSteps`), inverse reduction (`reduceEvenSteps`), `IsEvenUpList`, `expandStepsEquiv`, and `expandedStepIdx`.
- [`Symmetry.lean`](Papers/arxiv_2204_14023/Symmetry.lean): Lemma 1 ($S_k$-symmetry at $t = k - 1$), general-$t$ threshold symmetry (`PreservesThreshold`), blockwise residue shift bijection (`permuteResidues`), and Figure 2 ($3_2$-Dyck example).
- [`OddDownDecomp.lean`](Papers/arxiv_2204_14023/OddDownDecomp.lean): $2_0$-Dyck displacement (`disp2`), parity counter (`oddDownCountAux`), computable Case A / Case B decomposition (`OddTwoDecomp`, `parseOddTwo`), and rightmost return surgery (`lastReturn`, `surgery_lastReturn`).
- [`DoubleMarkedBijection.lean`](Papers/arxiv_2204_14023/DoubleMarkedBijection.lean): Section 3.2 three-case bijection between $\mathcal{K}_{2, 0}^n(2, n - 2)$ and `DoubleMarkedValley (n - 1)` for `2 ≤ n` (`equivTwoZeroDoubleMarkedValley`), `n < 2` vanishing (`card_pathsWithModCounts_two_zero_two_eq_zero_of_lt`), and Figures 6–8 benchmarks.
- [`StepInsertion.lean`](Papers/arxiv_2204_14023/StepInsertion.lean): Section 3 step-insertion bijection (`equivSuccKPathsWithModCounts`) from $\mathcal{K}_{k, t}^n(a_1, \ldots, a_k)$ to $\mathcal{K}_{k + 1, t}^n(0, a_1, \ldots, a_k)$ and $d$-fold extension (`equivAddKPathsWithModCounts`).
- [`SimpleBijections.lean`](Papers/arxiv_2204_14023/SimpleBijections.lean): Section 3.1 bijections for $\mathcal{K}_{2, 1}^n(1, n - 1)$ (`equivTwoOneMarkedPeak`, OEIS A001700, Figure 4), $\mathcal{K}_{2, 0}^n(1, n - 1)$ (`equivTwoZeroMarkedValley`, OEIS A002054), and $\mathcal{K}_{2, 0}^n(n - 1, 1)$ (`equivTwoZeroLastEvenDyckWord`, Catalan / OEIS A000108).
- [`Decomposition.lean`](Papers/arxiv_2204_14023/Decomposition.lean): weak right-to-left minima (`IsWeakRightToLeftMin`), first returns (`firstReturnAfter`), arch segments (`archSegment`), bijective decompositions (`decompZeroEquiv`, `decompStepEquiv`), generating series `genSeries`, and functional equations (3) and (5) (Figure 3).
- [`MainTheorem.lean`](Papers/arxiv_2204_14023/MainTheorem.lean): Proposition 2 (`card_pathsWithModCounts_pred`), Theorem 3 (`card_pathsWithModCounts_eq`), Schur-positivity expansion (`nsmul_coeff_genSeries_pred_eq_sum_schurPoly`, `coeff_genSeries_pred_eq_sum_schurPoly`), Table 2 (`table2_row_zero`, `table2_row_one`, `table2_row_two`, `table2_row_sums`), and OEIS A002740 closed form (`card_pathsWithModCounts_two_zero_two`, `sum_valleyIndexSum_eq_a002740`).
- [`TotalStats.lean`](Papers/arxiv_2204_14023/TotalStats.lean): Raney enumeration (`card_genDyckPath_eq`) and Fuss–Catalan specialization (`card_genDyckPath_zero_eq_fussCatalan`), Theorem 4 (`totalDownStepsMod_lower_eq`, `totalDownStepsMod_upper_eq`), multivariate Vandermonde remark (`vandermonde_choose_sum`, `sum_mul_mainFormula_lower_eq`), and Corollary 5 (`avgDownStepsMod_upper_eq`, `avgDownStepsMod_lower_eq`).
- `## Formalization Notes`: source discrepancy record (`None.`).

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2204_14023'
lake exe axioms --module 'Papers.arxiv_2204_14023'
```
