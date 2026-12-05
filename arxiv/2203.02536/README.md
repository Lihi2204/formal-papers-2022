# Beyond Time Complexity: Data Movement Complexity Analysis for Matrix Multiplication (`arXiv:2203.02536`)

Lean 4 formalization of Wesley Smith, Aidan Goldfarb, and Chen Ding,
*Beyond Time Complexity: Data Movement Complexity Analysis for Matrix Multiplication*
(`arXiv:2203.02536`), proved strictly under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) on top of `Mathlib` and `CslibFrontier.DataStructure.Paging.LRU`.

All compiled definitions, lemmas, theorems, algorithms, and summary asymptotic comparisons in
`main.tex` are formalized on explicit memory access traces. Where
literal constant bounds in Theorem 4 (`12.82 N^{3.5} < ~(D_{RMM}(N))`) and Theorem 6
(`< 6.51 N^{2 + \log_2(7)/2}`) do not hold on the algorithm's access trace, this formalization
provides public refutation theorems under standard Lean axioms together with verified symbolic
constants and sound repaired asymptotic bounds (see `## Refuted Key Results` and
`## Formalization Notes`).

## Source & Attribution

- **Title**: *Beyond Time Complexity: Data Movement Complexity Analysis for Matrix Multiplication*
- **Author(s)**: Wesley Smith, Aidan Goldfarb, Chen Ding
- **Copyright**: Original paper copyright (c) 2022 the author(s)
- **Source**: https://arxiv.org/abs/2203.02536 (`arXiv:2203.02536`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Upstream Reuse

- `CslibFrontier.DataStructure.Paging.LRU`: reuses the canonical LRU cache simulation (`lruRun`,
  `lruFaults`, `lruNext`) directly in `Framework.lean` to prove the equivalence between window
  reuse distance, unbounded LRU stack distance (`lruRun_eq_take_lruStack`,
  `reuseDist_eq_idxOf_lruStack`), and miss ratio (`missRatio_eq_prob_reuseDist_gt`).
- `Mathlib`: reuses `Finset`/`Multiset`, real square roots, logarithms, powers (`Real.rpow`),
  and asymptotic notation (`Asymptotics.IsEquivalent` `~` and `Asymptotics.IsLittleO` `=o`).

## Module Overview & Result Map

All declarations live inside `namespace Papers.arxiv_2203_02536` and are re-exported by
`Papers/arxiv_2203_02536.lean`.

| Source Item (`main.tex`) | Module | Lean Declaration(s) |
| :--- | :--- | :--- |
| §3 LRU stack & `MR(c) = P(rd > c)` (L190–239) | `Framework` | `lruRun_eq_take_lruStack`, `reuseDist_eq_idxOf_lruStack`, `missRatio_eq_prob_reuseDist_gt`, `example_abbca_b`, `example_abbca_a` |
| Definition 1: DMD (L241–247) | `Framework` | `dmd`, `traceDmd` |
| Theorem 1: General DMD bounds (L250–266) | `Framework` | `dmd_bounds_exact`, `traceDmd_bounds`, `dmd_bounds_asymptotic`, `dmd_bounds_asymptotic_nonvacuity` |
| §4 Definitions 2–3: RMM trace & counts (L300–345) | `RmmDefs`, `RmmFootprints` | `rmmTrace`, `tempCount`, `tempCountSum_eq_tempCount`, `nodeCount_eq_cube_div`, `rmmCall_toFinset_card` |
| Lemma 1: RMM addition symmetry (L347–356) | `RmmFootprints` | `rmm_add_symmetry` |
| Lemma 2: First temporary reuse `d_{t1}` (L358–391) | `RmmTemporaries` | `rmm_temp_first_eq_dt1` |
| Lemma 3: Second temporary reuse `d_{t2}` (L393–424) | `RmmTemporaries` | `rmm_temp_second_eq_dt2`, `rmm_add_crossReuseMultiset` |
| Lemmas 4–6: Input `A` reuse distances (L426–483) | `RmmInputRecs`, `RmmInputA`, `RmmInputReuses` | `rmmTrace_A_footprints`, `rmm_a_reuse_left`, `rmm_a_reuse_right` |
| Lemmas 7–8: Input `B` reuse & level counts (L484–534) | `RmmInputRecs`, `RmmInputB`, `RmmInputReuses`, `RmmTheorem2` | `rmmTrace_B_footprints`, `rmm_level_reuse_counts` |
| Theorem 2 & Algorithm 1: Exact RMM RDD (L536–571) | `RmmTheorem2` | `rmm_reuseDistMultiset_eq`, `computeRmmRdd_eq_trace_count` |
| §5.1 Naive MM exact DMD `~ N^4` (L576–614) | `NaiveMM` | `naiveMMTraceAB`, `dmdNaiveMMPaper`, `naiveMM_traceDmd_eq`, `dmdNaiveMMPaper_isEquivalent`, `naiveMM_traceDmd_isEquivalent` |
| §5.2 Theorem 3: Tiled MM DMD bounds (L615–646) | `TiledMMTrace`, `TiledMM` | `tiledMMTrace`, `tiledMM_dmd_bounds`, `tiledMM_sqrt_tile_bounds` |
| §5.3 Theorem 4: RMM DMD asymptotics (L647–741) | `RmmDmd` | `rmmDmdConst`, `rmmDmdConst_bounds`, `theorem4_paper_symbolic_bounds`, `rmm_traceDmd_approx`, `rmm_traceDmd_isEquivalent`, `theorem4_rmm_dmd_eventually_lt_12_82`, `theorem4_rmm_dmd_lower_bound_false`, `theorem4_rmm_dmd_upper_bound` |
| §5.3 Theorem 5: RMM with temp reuse (L743–789) | `RmmReuse` | `rmmReuseTrace`, `rmmReuseTrace_temp_card`, `rmmReuseTrace_dmd_le`, `theorem5_rmm_reuse_dmd_upper_bound` |
| §5.4 Lemma 9: Strassen temp count (L790–804) | `StrassenDefs` | `strassenTempCount`, `three_mul_strassenTempCount`, `strassen_tempCount_sum_eq`, `strassenTrace_temp_card` |
| §5.4 Theorem 6: Strassen DMD (L805–821) | `StrassenDefs`, `StrassenDmd` | `paperStrassenConst_lt_6_51`, `strassenM16LowerConst_gt_6_51`, `theorem6_strassen_eventually_gt_6_51`, `theorem6_strassen_literal_6_51_false`, `strassenTrace_dmd_le` |
| §5.4 Theorem 7: Strassen with temp reuse (L823–856) | `StrassenReuse` | `strassenReuseTrace`, `strassenReuseTrace_temp_card`, `strassenReuseTrace_dmd_le`, `theorem7_strassen_reuse_dmd_upper_bound`, `theorem7_paper_crossover_gt_323` |
| §5.6 Summary asymptotic comparisons (L857–865) | `StrassenReuse` | `rmm_dmd_isLittleO_naive`, `rmmReuse_dmd_isLittleO_rmm`, `strassen_dmd_isLittleO_rmm`, `strassenReuse_dmd_isLittleO_strassen`, `strassen_rmm_dmd_gap_lt_time_gap` |

## Refuted Key Results

- **Theorem 4 literal lower bound (`main.tex:738`, `arXiv:2203.02536`)** — refuted by
  `Papers.arxiv_2203_02536.theorem4_rmm_dmd_lower_bound_false` (proved under standard Lean
  axioms). On the explicit RMM access trace `rmmTrace k`, the exact leading asymptotic constant
  satisfies `traceDmd (rmmTrace k) ~ rmmDmdConst * (2^k)^{7/2}` with `8.27 < rmmDmdConst < 8.28`
  (`rmmDmdConst_bounds`, `rmm_traceDmd_isEquivalent`), so
  `traceDmd (rmmTrace k) < 12.82 * (2^k)^{7/2}` eventually
  (`theorem4_rmm_dmd_eventually_lt_12_82`), refuting `12.82 * N^{3.5} < ~(D_{RMM}(N))`. The stated
  upper bound `< 13.46 * N^{3.5}` holds (`theorem4_rmm_dmd_upper_bound`).
  Downstream results not formalized (depend on refuted Theorem 4 lower bound): None (all Section
  5.6 comparisons hold directly using `rmm_traceDmd_isEquivalent` and `rmmDmdConst_bounds`).
- **Theorem 6 literal `< 6.51` upper bound (`main.tex:816`, `arXiv:2203.02536`)** — refuted by
  `Papers.arxiv_2203_02536.theorem6_strassen_literal_6_51_false` (proved under standard Lean
  axioms). On the explicit Strassen trace `strassenTrace k` without temporary reuse, the post-call
  reads of `M₁..M₆` alone contribute at least `strassenM16LowerConst * N^{2 + log₂(7)/2}` with
  `6.51 < strassenM16LowerConst ≈ 7.1964` (`strassenM16LowerConst_gt_6_51`,
  `theorem6_strassen_eventually_gt_6_51`), refuting `< 6.51 * N^{2 + log₂(7)/2}`. The repaired
  `O(N^{2 + log₂(7)/2})` upper bound is proved in `strassenTrace_dmd_le`.
  Downstream results not formalized (depend on refuted Theorem 6 `< 6.51` constant): None (all
  Section 5.6 comparisons hold directly using `strassenTrace_dmd_le` and
  `theorem6_strassen_eventually_gt_6_51`).

## Formalization Notes

The following discrepancies in the compiled source `main.tex`
(`arXiv:2203.02536`) were encountered during formalization and are verified by compiling theorems
under standard Lean axioms:

1. **RMM pseudocode typo (`main.tex:308`)**: The recursive definition of `C21` prints `B12`
   instead of `B21` (`A21 * B11 + A22 * B21`). The formalized trace `rmmTrace` uses the standard
   block-multiplication submatrix `B21` matching Lemmas 7–8.
2. **Lemma 2 literal `d₁` expression (`main.tex:359, 363, 371`)**: `D_N` is used without prior
   definition (`D_N = T_N + 2 N^2`, formalized as `rmmDataSize`), the display for `d₁` has
   unbalanced parentheses, and the term `- n/2 - 1` has a sign slip relative to the trace reuse
   distance. Witness: `Papers.arxiv_2203_02536.lemma2_literal_d1_discrepancy_at_4`
   (`dt1D1Literal 4 = 276 ≠ 270 = dt1 4 0 0`); the exact trace formula is proved in
   `rmm_temp_first_eq_dt1`.
3. **Lemma 5 literal `f_temp` formula (`main.tex:446`)**: The summation index in the `i`-sum is
   printed as `k` with a missing factor of `2`. Witness:
   `Papers.arxiv_2203_02536.lemma5_literal_discrepancy_at_2`
   (`fTempLiteral 1 1 0 = 27 ≠ 28 = fTemp 1 1 0`); the exact formula is proved in
   `rmmTrace_A_footprints` and `rmm_a_reuse_left`/`rmm_a_reuse_right`.
4. **Lemma 6 literal `f_{A,B}` recurrence (`main.tex:466, 472-479`)**: The base/recursive display
   adds `+ 4 N^2` twice and recurses on `f_{A,B}` instead of `f'_{A,B}`. Witness:
   `Papers.arxiv_2203_02536.lemma6_literal_discrepancy_at_4`
   (`fABLiteralAt4 0 0 = 144 ≠ 64 = fAB 2 0 0`); the exact formula is proved via `preABCount` and
   `sufABCount` in `rmmTrace_A_footprints`.
5. **Theorem 2 & Algorithm 1 top-level index (`main.tex:542-544, 557`)**: Including the top level
   `l = N` in the sum/loop produces non-integer counts `#LN / 2 = 1/2` and `N / (2 N) = 1/2`
   because the root call has no sibling call above it. Witness:
   `Papers.arxiv_2203_02536.theorem2_top_level_arithmetic_discrepancy`; Theorem 2 and Algorithm 1
   hold identically over strict sub-levels `m < k` (`rmm_reuseDistMultiset_eq`,
   `computeRmmRdd_eq_trace_count`).
6. **Theorem 4 leading constant (`main.tex:647-741`)**: In the symbolic derivation at
   `main.tex:697-733`, omitting the factor `1/2` from `#Ll / 2` and summing `i = 0..k` instead of
   `i = 0..k-1` yields the symbolic constants `(12.8278, 13.4523)` verified in
   `Papers.arxiv_2203_02536.theorem4_paper_symbolic_bounds`. On `rmmTrace k`, the exact
   asymptotic constant is `rmmDmdConst ∈ (8.27, 8.28)` (`rmmDmdConst_bounds`,
   `rmm_traceDmd_isEquivalent`), refuting the `12.82 * N^{3.5}` lower bound
   (`theorem4_rmm_dmd_lower_bound_false`) while preserving the `< 13.46 * N^{3.5}` upper bound
   (`theorem4_rmm_dmd_upper_bound`).
7. **Theorem 5 intermediate temporary count (`main.tex:747`)**: The middle equality omits the
   top-level `+ N^2` output matrix (`(5 N^2 - 2)/3` versus `(2/3)(N^2 - 1)`), witnessed by
   `Papers.arxiv_2203_02536.line747_missing_n_sq_discrepancy`. Both the `< 2 N^2` temporary
   bound (`rmmReuseTrace_temp_card`) and Theorem 5's `< 11.85 * N^{10/3}` DMD upper bound
   (`theorem5_rmm_reuse_dmd_upper_bound`) hold on `rmmReuseTrace k`.
8. **Theorem 6 `< 6.51` constant (`main.tex:805-821`)**: Line 807 prints `78` where line 811
   evaluates `96`, yielding `paperStrassenConst = 4√34 / (4√7 - 7) < 6.51`
   (`paperStrassenConst_lt_6_51`). Moreover, combining all 31 reuse intervals inside a single
   square root underestimates the sum of square roots, so `< 6.51 * N^{2 + log₂(7)/2}` is refuted
   on `strassenTrace k` (`theorem6_strassen_literal_6_51_false`); the sound repaired
   `O(N^{2 + log₂(7)/2})` bound is proved in `strassenTrace_dmd_le`.
9. **Theorem 7 symbolic crossover exponent (`main.tex:829-856`)**: The capped symbolic sum at
   `main.tex:829` has crossover exponent `ω + 4/ω - 1 ≈ 3.232184 > 3.23` (`ω = log₂ 7`), verified
   in `Papers.arxiv_2203_02536.theorem7_paper_crossover_gt_323`. On the explicit Huss-Lederman
   reusable-buffer trace `strassenReuseTrace k`, DMD is `O(N^3)` (`strassenReuseTrace_dmd_le`),
   so Theorem 7's `< 15.36 * N^{3.23}` bound holds (`theorem7_strassen_reuse_dmd_upper_bound`).
