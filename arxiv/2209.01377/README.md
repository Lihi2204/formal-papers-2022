# Lean 4 Formalization of `arXiv:2209.01377v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Michael A. Allen, *"On a Two-Parameter Family of Generalizations of Pascal's Triangle"* (`arXiv:2209.01377v1`, *Journal of Integer Sequences*, Vol. 25, No. 9, Article 22.9.8, 2022), strictly inside `namespace Papers.arxiv_2209_01377` and proved completely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero custom axioms or `sorry`s.

## Source & Attribution

- **Title**: *On a Two-Parameter Family of Generalizations of Pascal's Triangle*
- **Author(s)**: Michael A. Allen
- **Copyright**: Copyright © 2022 Michael A. Allen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2209.01377 (`arXiv:2209.01377v1`); Journal of Integer Sequences 25(9) Article 22.9.8 (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Coverage

- **Axiom footprint**: Every theorem and construction in `Papers/arxiv_2209_01377/` uses only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms, zero conjecture hypotheses, and zero unverified external pillars.
- **Compiled-source and figure coverage**: All formalizable definitions, identities, lemmas, theorems, corollaries, metatile digraph constructions (matching Figures 1–4: `1+113mt.eps`, `dg1+114.eps`, `dg1+13.eps`, `dg1+115.eps` in the arXiv source), specific $(m, t)$ recurrences, and Appendix results in `GenFibPwrTri_00.tex` (`arXiv:2209.01377v1`) are formalized across 16 submodules. Non-theorem remarks in Section 7 (`GenFibPwrTri_00.tex:1213-1239`, referencing OEIS sequence-table entries, a future combinatorial proof for restricted permutations, and external Riordan-array results from earlier work) are outside the paper's proved theorem inventory.

## Formalization Notes

### 1. Row-Sum Recurrence for $(m, t) = (2, 3)$ (Identity 24)

- **Source location**: `GenFibPwrTri_00.tex:911-918` (`arXiv:2209.01377v1`), Identity 24.
- **Printed statement**:
  $$B_n = \delta_{n,0} - \delta_{n,1} - \delta_{n,2} + 2 B_{n-1} \qquad (B_{n < 0} = 0),$$
  where $B_n = \sum_k \langle n \mid k \rangle_{2,3}$.
- **Mathematical note**: At $n = 2$, the actual row sum of $\langle 2 \mid k \rangle_{2,3}$ is
  $$B_2 = \langle 2 \mid 0 \rangle_{2,3} + \langle 2 \mid 1 \rangle_{2,3} + \langle 2 \mid 2 \rangle_{2,3} = 1 + 0 + 1 = 2,$$
  agreeing with the sequence $(B_n)_{n \ge 0} = 1, 1, 2, 4, 8, 16, \dots$ (OEIS A011782) quoted immediately below at `GenFibPwrTri_00.tex:923`. Evaluating the printed right-hand side at $n = 2$ gives $0 - 0 - 1 + 2 B_1 = -1 + 2 \cdot 1 = 1 \ne 2$ because of the extraneous $-\delta_{n,2}$ term (summing Eq. (9) over $k$, or applying Eq. (7) of Theorem 22 directly, yields $\delta_{n,0} - \delta_{n,1} + 2 B_{n-1}$ with no $-\delta_{n,2}$ term).
- **Lean counterexample**: `Papers.arxiv_2209_01377.rowSum_2_3_eq_two_counterexample` (`Papers/arxiv_2209_01377/CommonNodeInstances.lean`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), establishes `(rowSum 2 3 2 : ℤ) = 2`, verifies that the printed right-hand side evaluates to `1`, and proves they are unequal.
- **Repaired statement**: Without the $-\delta_{n,2}$ term,
  $$B_n = \delta_{n,0} - \delta_{n,1} + 2 B_{n-1} \qquad (n \in \mathbb{Z}),$$
  which holds for all integers $n$ (with $B_0 = 1$, $B_1 = 1$, $B_2 = 2$, and $B_n = 2^{n-1}$ for $n \ge 1$) and is proved in `Papers.arxiv_2209_01377.rowSum_rec_2_3` (`Papers/arxiv_2209_01377/CommonNodeInstances.lean`). No downstream results in the paper depend on the extraneous $-\delta_{n,2}$ term.

### 2. Typographical Notes in Compiled Formulas and Proofs

None of the following typographical slips affect the Lean formalization, which proves the exact formulas directly:

1. **Upper summation bound in Theorem 36 (`GenFibPwrTri_00.tex:1317` and `1327`, `arXiv:2209.01377v1`)**: In Eqs. (13) and (14), the inner sum inside the outer-cycle term is printed as $\sum_{r=0}^N$ rather than $\sum_{r=0}^2$ over the three inner cycles $r \in \{0, 1, 2\}$ (errant loop, plain inner cycle, and non-plain inner cycle). Formalized with `r : Fin 3` in `Papers.arxiv_2209_01377.pseudoCommonNode_walkCountZ_rec`, `Papers.arxiv_2209_01377.pseudoCommonNode_walkCombsCountZ_rec`, and their `_fin` variants (`Papers/arxiv_2209_01377/PseudoCommonNodeDigraph.lean`).
2. **Product index in proof of Theorem 5 (`GenFibPwrTri_00.tex:436`)**: The second product is printed as $\prod_{i=1}^r f(t, j, k_i)$ instead of $\prod_{i=r+1}^m f(t, j, k_i)$ (as written in line 432).
3. **Column index in proof of Theorem 21 (`GenFibPwrTri_00.tex:821`)**: Writes $\langle n \ge 0 \mid 1 \rangle_{m,t} = 1$ by Identity 12 where $\langle n \ge 0 \mid 0 \rangle_{m,t} = 1$ is meant.
4. **Equation cross-references in common-node proofs (`GenFibPwrTri_00.tex:920, 938, 990, 1073`)**: The proofs of Identities 24, 25, 27, and 30 cite Eq. (13) (pseudo-common-node recurrence) where Eq. (7) (Theorem 22, common-node recurrence) applies.
5. **Common-circuit length subscript in proof of Identity 34 (`GenFibPwrTri_00.tex:1180`)**: Writes $l_{\mathrm{pc}2} = 9$ for the cell-weighted length of the non-plain common circuit $CS^4$; the intended symbol is $l_{\mathrm{c}2} = 9$ (the sole plain common circuit $CSCS$ has length $l_{\mathrm{pc}1} = l_{\mathrm{c}1} = 12$).
6. **Second index in the bivariate conditioning identity in the proof of Theorem 36 (`GenFibPwrTri_00.tex:1526`)**: In the proof of Eq. (14), the first sum writes $B_{n - l_{\mathrm{pc}} - j_1 L_1,\, n - k_{\mathrm{pc}} - j_1 K_1}$ with $n$ instead of $k$ in the second subscript ($k - k_{\mathrm{pc}} - j_1 K_1$).

## Canonical Upstream Carriers Reused

- Linear board tilings and $t$-ominoes: `Finpartition (Finset.Icc 1 N)` (`Mathlib.Order.Partition.Finpartition`) and `PaperLib.Combinatorics.BoardTiling.Basic` (`IsBoardTiling`, `boardWords`, `boardTilingOfWord`, `boardTilingsEquivWords`).
- Integer compositions & multinomial coefficients: `Composition` (`Mathlib.Combinatorics.Enumerative.Composition`) and `Nat.multinomial` (`Mathlib.Data.Nat.Choose.Multinomial`).
- Polynomials, generating series & directed pseudographs: `Polynomial ℤ`, `PowerSeries (Polynomial ℤ)`, `PowerSeries ℤ`, `Quiver`, `Quiver.Path`, and `Quiver.Path.vertices`.

## Module Map

- **`Papers/arxiv_2209_01377.lean`**: Root umbrella module re-exporting all 16 submodules below.
- **`Papers/arxiv_2209_01377/Basic.lean`** (§1–2): Definitions of $(w, g; t)$-combs (`comb`), $(1, m-1; t)$-combs (`unitComb`), valid comb tilings (`IsCombTile`, `IsCombTiling`, `boardCombTilings`), triangles $\binom{n}{k}_{m,t}$ (`ch`) and $\langle n \mid k \rangle_{m,t}$ (`chb`), row sums (`rowSum`), $(1, \mu)$-antidiagonal sums (`antidiagSum`), Identity 1 (`ch_eq_chb`, `ch_eq_chb_int`), and residue-class bijection Lemma 2 (`combBoardTupleEquiv`, `combTilingEquivTuple`, `ch_eq_sum_prod_omino`).
- **`Papers/arxiv_2209_01377/ElementaryIdentities.lean`** (§2, §6): Pascal specialization $m = 1$ (`chb_one_left`, `chb_one_left_int`), left column Identity 12 (`chb_zero_right`), leading diagonal Identity 13 (`chb_self`), and single-comb column Identity 14 (`chb_one_right`).
- **`Papers/arxiv_2209_01377/Polynomials.lean`** (§3): Generalized Fibonacci polynomials $f^{(t)}_n(x)$ (`genFibPoly`) and numbers $f^{(t)}_n$ (`genFibNum`), Lemma 3 (`genFibPoly_eval_one`, `sum_coeffs_genFibPoly`), Lemma 4 (`coeff_genFibPoly_eq_ch_one`, `coeff_genFibPoly_eq_choose`), Theorem 5 / Eq. (3) (`chb_eq_coeff_pow_mul`), and Identity 6 (`sum_chb_antidiag_eq_pow_mul`).
- **`Papers/arxiv_2209_01377/RestrictedCombinations.lean`** (§4, §7): Difference-avoiding subsets (`restrictedSubsets`, `restrictedSubsetCount`, `allRestrictedSubsets`), Lemma 7 (`restrictedSubsetEquivCombTiling`), Corollary 8 (`restrictedSubsetCount_eq_chb`), Corollary 9 (`antidiagSum_eq_card_restrictedSubsets`), polynomial/Fibonacci Corollaries 10–11 (`restrictedSubsetCount_eq_coeff_pow_mul`, `card_allRestrictedSubsets_eq_pow_mul`), and Section 7 $\mathcal{Q} = \{1, \dots, q\}$ binomial specialization (`restrictedSubsetCount_one_eq_choose`).
- **`Papers/arxiv_2209_01377/BoundaryIdentities.lean`** (§6): Maximum-comb board bound Eq. (4) (`maxCombsBoard`, `combCount_le_maxCombsBoard`), zero-band vanishing Identity 15 (`chb_zero_band`), vertical boundary Identity 16 (`chb_vertical_boundary`, `chb_vertical_boundary_rat`), diagonal boundary Identity 17 (`chb_diagonal_boundary`), and near-diagonal Identities 18–20 for $s = 1$, $s = 2$, and general $s \ge 1$ (`chb_near_diag_one`, `chb_near_diag_two`, `chb_near_diag_general`).
- **`Papers/arxiv_2209_01377/PascalRecurrence.lean`** (§6): Pascal recurrence Theorem 21 / Eq. (5) (`chb_pascal_recurrence`) for $n > (m - 1)(t - 1)k$.
- **`Papers/arxiv_2209_01377/WeightedQuiver.lean`** (§5–6, Appendix): Finite weighted directed pseudographs (`WeightedQuiver`), first-return cycle decompositions (`FirstReturnCycle`, `closedWalkEquivOptionFirstReturn`, `closedWalkEquivListFirstReturn`), closed-walk counts (`walkCountZ`, `walkCombsCountZ`), conditioning recurrences, induced subquivers (`SubVertex`), and single-loop deletion (`WithoutLoopVertex`, `WeightedQuiver.withoutLoop`).
- **`Papers/arxiv_2209_01377/WalkSeries.lean`** (§6, Appendix): Bivariate generating series in `(Polynomial ℤ)⟦T⟧` and univariate specialization in `ℤ⟦T⟧` (`weightedSeries`, `walkSeries`, `walkCountSeries`), coefficient extraction (`seriesCoeffZ`, `seriesCoeffZ₁`), and the fundamental first-return factorization `(1 - firstReturnSeries G v₀) * walkSeries G v₀ = 1`.
- **`Papers/arxiv_2209_01377/MetatileDigraph.lean`** (§5–6): Binary-string metatile digraph (`MetatileState`, `metatileZero`, `stepSquare`, `canPlaceComb`, `stepComb`, `MetatileArc`, `tileWeightedMetatileQuiver`, `cellWeightedMetatileQuiver`), walk-to-tiling bijection (`closedWalkEquivBoardCombTilings`), and walk-count identifications with `ch`, `chb`, `rowSum`, and `antidiagSum`.
- **`Papers/arxiv_2209_01377/CommonNodeDigraph.lean`** (§6): Common-node predicate (`HasCommonNode`, `hasCommonNode_of_rank`), outer/inner/half/common-circuit decompositions (`OuterCycle`, `InnerCycle`, `FirstHalf`, `SecondHalf`, `CommonCircuit`, `firstReturnEquivOuterOrCommon`), generating-series identity (`commonNode_walkSeries_eq`), and Theorem 22 / Eqs. (7)–(8) (`commonNode_walkCountZ_rec`, `commonNode_walkCombsCountZ_rec`, `*_fin`).
- **`Papers/arxiv_2209_01377/CommonNodeInstances.lean`** (§5–6): Metatile classifications for $m = 1$ (`firstReturnEquivFinTwo_one`) and $(2, 3)$ (`firstReturnEquivMetatiles23`), plus common-node digraph recurrences for $(2, 3)$ and $(2, 4)$ (`chb_rec_2_3` Identity 23, repaired `rowSum_rec_2_3` and counterexample `rowSum_2_3_eq_two_counterexample` for Identity 24, `antidiagSum_rec_2_3` Identity 25, `chb_rec_2_4` Identity 26, `rowSum_rec_2_4` Identity 27, `antidiagSum_rec_2_4` Identity 28).
- **`Papers/arxiv_2209_01377/CommonNodeInstances42.lean`** (§6): 8-state reachable subquiver `S42`, common-node proof (`hasCommonNode_4_2`), exact cycle/circuit enumerations (`innerCycleEquiv_4_2`, `outerCycleEquiv_4_2`, `commonCircuitEquiv_4_2`), and recurrences for $(4, 2)$ (`chb_rec_4_2` Identity 29, `rowSum_rec_4_2` Identity 30, `antidiagSum_rec_4_2` Identity 31).
- **`Papers/arxiv_2209_01377/ErrantLoopBijection.lean`** (Appendix): Expansion and stripping of errant self-loop traversals (`LoopSpec`, `expandPath`, `stripPath`, `pathEquivLoopSpec`, `firstReturnEquivLoopSpec`).
- **`Papers/arxiv_2209_01377/PseudoCommonNodeEquiv.lean`** (Appendix): Plain/non-plain cycle and circuit types (`PlainInnerCycle`, `NonPlainInnerCycle`, `PlainCommonCircuit`, `NonPlainCommonCircuit`), single-visit bounds on the errant-loop vertex, automatic plain-outer exclusion (`not_mem_both_halves_of_outer_plain`), and `firstReturnPseudoEquiv`.
- **`Papers/arxiv_2209_01377/PseudoCommonNodeDigraph.lean`** (Appendix): Multinomial–binomial identity Lemma 35 (`multinomial_pascal`, `multinomial_pascal_comb`, `choose_mul_choose_identity`), pseudo-common-node generating-series factorization (`pseudoCommonNode_walkSeries_eq`), and Theorem 36 / Eqs. (13)–(14) (`pseudoCommonNode_walkCountZ_rec`, `pseudoCommonNode_walkCombsCountZ_rec`, `*_fin`).
- **`Papers/arxiv_2209_01377/PseudoCommonNodeInstances.lean`** (§6): 5-state reachable subquiver `S25`, errant loop `errantLoop25`, pseudo-common node `hasCommonNode_2_5`, exact cycle/circuit classifications, and recurrences for $(2, 5)$ (`chb_rec_2_5` Identity 32, `rowSum_rec_2_5` Identity 33, `antidiagSum_rec_2_5` Identity 34).
