# Row-Column Factorial Designs with Strength at Least 2 (`arXiv:2207.02397`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Fahim Rahim and Nicholas J. Cavenagh, *"Row-column factorial designs with strength at least 2"* (`arXiv:2207.02397`), proved completely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Row-column factorial designs with strength at least 2*
- **Author(s)**: Fahim Rahim, Nicholas J. Cavenagh
- **Copyright**: Copyright © 2023 Fahim Rahim, Nicholas J. Cavenagh (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2207.02397 (`arXiv:2207.02397v3`); DOI: https://doi.org/10.1016/j.laa.2023.02.018; Linear Algebra and its Applications (Rank #116)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Conditional Hypotheses

- `OrthogonalArray.HadamardOrthogonalSubarrayConjecture` (`PaperLib.Combinatorics.OrthogonalArray.HadamardSubarray`): Conjecture 1 of Rahim and Cavenagh (2023), passed as an explicit `Prop` hypothesis to `Papers.arxiv_2207_02397.existsRCFD_four_mul_two_pow_mul_iff_of_hadamardOrthogonalSubarrayConjecture` (Theorem 8) and `Papers.arxiv_2207_02397.existsAbelianRCFD_four_mul_two_pow_sub_two_of_conjecture1`.
- `OrthogonalArray.BinaryStrengthTwoHadamardConjecture` (`PaperLib.Combinatorics.OrthogonalArray.FactorialDesign`): Conjecture 2 of Rahim and Cavenagh (2023), defined as a reusable `Prop` predicate and verified unconditionally in `Papers/arxiv_2207_02397/BinaryClassification.lean` for `1 ≤ m ≤ 5` (`conjecture2_of_le_five_unconditional`) as well as for `m = 6`, `12 ≤ k ≤ 20` (`existsRCFD_twentyFour_two_pow_add_three`).

## Repository Layout

### Paper modules (`namespace Papers.arxiv_2207_02397`)

- [`Papers/arxiv_2207_02397.lean`](Papers/arxiv_2207_02397/): Top-level export importing all ten paper modules.
- [`Defs.lean`](Papers/arxiv_2207_02397/Defs.lean): `IsRCFDEquiv`, `IsAdmissibleRCFD`, columnwise rearrangement invariance, Rao and Hadamard bounds (`Lemmas 1–4`), `Table 1` ($I_4(9,9,3,2)$), and abelian sum `boxplus` (`Lemmas 8–9`) over `OrthogonalArray.{IsRowColFactorialDesign, IsRCFD, ExistsRCFD}`.
- [`Closure.lean`](Papers/arxiv_2207_02397/Closure.lean): Subarray factor projections (`Lemma 5`), vertical/horizontal gluing (`Lemma 6`), Kronecker product closure (`Lemma 7`), and `1`-level blowup (`Corollary 1`).
- [`StrengthOne.lean`](Papers/arxiv_2207_02397/StrengthOne.lean): Complete repaired characterization of strength-`1` designs $I_k(m,n,q,1)$ (`Theorem 1`), using the Tarry and Bose–Shrikhande–Parker orthogonal Latin square theorems.
- [`Abelian.lean`](Papers/arxiv_2207_02397/Abelian.lean): Bose duality for full-rank linear orthogonal arrays (`Lemma 10`), binary systematic criterion (`Corollary 2`), `Examples 1–2`, nullspace characterizations (`Theorems 2–3`), and `t`-independent block-matrix design construction (`Theorem 4`).
- [`PrimePowerStrengthTwo.lean`](Papers/arxiv_2207_02397/PrimePowerStrengthTwo.lean): Block-matrix `2`-independence (`Lemma 11`), non-existence of $I_3(4, 4b, 2, 2)$ and $I_3(4b, 4, 2, 2)$ for odd `b` (`Lemma 12`), prime-power strength-`2` classification (`Theorem 5`), and composite prime-power extensions (`Corollary 3`).
- [`BinaryAbelian.lean`](Papers/arxiv_2207_02397/BinaryAbelian.lean): Orthogonal column-sum pair construction (`Theorem 6`), `Corollaries 4–6`, conditional abelian designs under Conjecture 1, parity counting (`Lemma 23`), and non-existence of abelian $I_5(4m, 8, 2, 2)$ for odd `m`.
- [`BinaryRearrangement.lean`](Papers/arxiv_2207_02397/BinaryRearrangement.lean): Coset-shift column rearrangements (`Lemmas 13–15`, `Example 3`, `Corollaries 7–9`), `Table` $I_7(12, 32, 2, 2)$, Hadamard doubling (`Lemma 16`), and $I_{k+\alpha}(2^\alpha b, 2^k, 2, 2)$ (`Theorem 7`).
- [`BinarySpecifics.lean`](Papers/arxiv_2207_02397/BinarySpecifics.lean): Explicit witnesses for $I_5(12, 8, 2, 2)$ (`Table 3`), $I_4(12, 12, 2, 2)$ (`Tables 4–5`), and $I_6(12, 16, 2, 2)$ (`Appendix`), proving `Lemma 17`.
- [`BinaryClassification.lean`](Papers/arxiv_2207_02397/BinaryClassification.lean): Section 5 classifications for $I_k(4m, 2^a b, 2, 2)$ (`Theorems 8–9`), sharpness and unconditional confirmation of Conjecture 2 (`OrthogonalArray.BinaryStrengthTwoHadamardConjecture`) for `1 ≤ m ≤ 5`, and $I_{k+3}(24, 2^k, 2, 2)$ (`12 ≤ k ≤ 20`).
- [`BinaryStrengthThree.lean`](Papers/arxiv_2207_02397/BinaryStrengthThree.lean): Admissibility (`Lemma 18`), Hadamard-code row-weight parity (`Lemma 19`), exceptions $I_4(8,8,2,3)$ and $I_8(16,16,2,3)$ (`Corollary 10`), circulant weight-`4` `3`-independence (`Lemma 20`, `Corollary 11`), `5 ≤ M ≤ N` (`Lemma 21`), small cases (`Lemma 22`), and complete classification of $I_k(2^M, 2^N, 2, 3)$ (`Theorem 10`).

### Supporting reusable library modules (`PaperLib/`)

- `PaperLib/Combinatorics/OrthogonalArray/Strength.lean`: Strength-indexed orthogonal arrays (`IsStrengthOA`, `ExistsOA`), equivalence bridges to fixed-index `IsOrthogonalArray` (`OrthogonalArray.Basic`), isotopism, column projections, vertical gluing, Bush products, and MOLS bridges.
- `PaperLib/Combinatorics/OrthogonalArray/Linear.lean`: `t`-independence (`IsTIndependent`), linear OAs (`Matrix.rowspaceEval`), systematic OAs, parity arrays, and binary Hadamard/linear existence.
- `PaperLib/Combinatorics/OrthogonalArray/RaoBound.lean`: Rao's strength-`2` and binary strength-`3` bounds (`rao_bound_two`, `rao_bound_three_binary`).
- `PaperLib/Combinatorics/OrthogonalArray/Hadamard.lean`: Hadamard matrices, Paley/Sylvester constructions (`existsHadamardMatrix_twelve`, `existsHadamardMatrix_four_mul_of_le_five`), and Hadamard code OAs (`existsOA_two_pow_three`, Hadamard equivalence for strength `2` and `3`).
- `PaperLib/Combinatorics/OrthogonalArray/HadamardSubarray.lean`: Binary column orthogonality (`HasOrthogonalColSumPair`), `Conjecture 1` (`HadamardOrthogonalSubarrayConjecture`), and explicit Paley witnesses of orders `12` and `20`.
- `PaperLib/Combinatorics/OrthogonalArray/FactorialDesign.lean`: Full-factorial row-column designs (`cellFiberCount`, `IsRowColFactorialDesign`, `IsRCFD`, `ExistsRCFD`), isotopism/carrier/transpose invariance, `Conjecture 2` (`BinaryStrengthTwoHadamardConjecture`), base $I_2(4, 4, 2, 2)$ design, and sharpness at $I_1(8, 8, 2, 2)$.
- `PaperLib/Combinatorics/LatinSquare/EulerConjecture.lean`: Tarry's theorem (`not_exists_orthogonal_fin_six`, `not_orthogonal_of_card_eq_six`) and the Bose–Shrikhande–Parker characterization (`exists_orthogonal_fin_iff`, `exists_orthogonal_iff`).

## Main Results Index

| Paper Item | Primary Lean Declaration(s) | Module |
| :--- | :--- | :--- |
| Table 1 ($I_4(9,9,3,2)$) | `existsRCFD_four_nine_nine_three_two` | `Defs.lean` |
| Lemmas 1–4 | `IsAdmissibleRCFD.triviality`, `existsOA_two_and_three_iff_existsHadamardMatrix`, `ExistsRCFD.rao_bound_two`, `two_mul_le_of_existsOA_three_binary`, `existsOA_two_pow_pred_three_iff_four_le` | `Defs.lean` |
| Theorem 1 (repaired) | `existsRCFD_strength_one_iff` | `StrengthOne.lean` |
| Lemmas 5–7, Cor. 1 | `IsRCFD.take_factors`, `ExistsRCFD.add_rows`, `ExistsRCFD.mul`, `existsRCFD_levels_one`, `ExistsRCFD.blowup` | `Closure.lean` |
| Lemmas 8–9 | `isRCFD_boxplus_iff_isRowColFactorialDesign`, `existsRCFD_pow_of_existsOA`, `existsAbelianRCFD_pow_of_existsOA` | `Defs.lean` |
| Lemma 10, Cor. 2, Ex. 1 | `isStrengthOA_rowspaceEval_and_card_of_rank_eq`, `isStrengthOA_two_sysBinaryMatrix_iff`, `existsOA_example1` | `Abelian.lean` |
| Theorems 2–3, Ex. 2 | `isRowColFactorialDesign_boxplus_rowspaceEval_iff_of_span_eq_ker`, `isRCFD_boxplus_rowspaceEval`, `existsAbelianRCFD_eight_twelve_sixtyFour` | `Abelian.lean` |
| Theorem 4 | `existsAbelianRCFD_of_tIndependent_matrices_of_card_eq` | `Abelian.lean` |
| Theorem 5 (repaired), Cor. 3 (repaired) | `existsRCFD_pow_two_iff`, `existsRCFD_prod_primePow_two` | `PrimePowerStrengthTwo.lean` |
| Lemmas 11–12 | `exists_tIndependent_two_block_matrices`, `not_existsRCFD_three_four_four_mul_odd`, `not_existsRCFD_three_four_mul_odd_four` | `PrimePowerStrengthTwo.lean` |
| Theorem 6, Cors. 4–6 | `existsAbelianRCFD_of_hasOrthogonalColSumPair`, `existsAbelianRCFD_twelve_two_pow_sub_two`, `existsAbelianRCFD_twenty_two_pow_sub_two`, `existsAbelianRCFD_four_mul_two_pow_sub_two_of_odd` | `BinaryAbelian.lean` |
| Lemmas 13–16, Ex. 3, Cors. 7–9 | `existsOA_of_finset_vecAppend_two`, `exists_rearrangeCols_four_isOrthogonalArray_two`, `exists_rearrangeCols_example3`, `existsRCFD_of_four_blocks`, `existsRCFD_seven_twelve_thirtyTwo_two_two`, `existsRCFD_of_oa_two_and_suffix_oa`, `exists_oa_two_and_suffix_oa_of_existsHadamardMatrix` | `BinaryRearrangement.lean` |
| Theorem 7 | `existsRCFD_of_existsHadamardMatrix_four_mul` | `BinaryRearrangement.lean` |
| Lemma 17 & Appendix | `existsRCFD_five_twelve_eight_two_two`, `existsRCFD_four_twelve_twelve_two_two`, `existsRCFD_six_twelve_sixteen_two_two`, `existsRCFD_specifics` | `BinarySpecifics.lean` |
| Theorems 8–9 | `existsRCFD_four_mul_two_pow_mul_iff_of_hadamardOrthogonalSubarrayConjecture`, `existsRCFD_four_mul_two_pow_mul_iff_of_le_five` | `BinaryClassification.lean` |
| Theorem 10, Lemmas 18–22, Cors. 10–11 | `existsRCFD_two_pow_three_iff` | `BinaryStrengthThree.lean` |
| Lemma 23, Sec. 7 non-abelian remark | `card_filter_colSum_mod_four`, `not_existsAbelianRCFD_five_twelve_eight` | `BinaryAbelian.lean` |
| Conjecture 2 & Sec. 7 cases | `OrthogonalArray.BinaryStrengthTwoHadamardConjecture`, `conjecture2_of_le_five_unconditional`, `existsRCFD_twentyFour_two_pow_add_three` | `PaperLib` (`FactorialDesign.lean`) & `BinaryClassification.lean` |

## Formalization Notes

The following minor statement adjustments in `main.tex` (`arXiv:2207.02397`) are repaired in the formalized theorems, each paired with a Lean-verified counterexample on genuine designs under standard Lean axioms:

1. **Theorem 1 (, `main.tex:178–186`, `arXiv:2207.02397`): missing divisibility condition $q^k \mid m n$**
   - **Printed statement**: For $m \le n$, an array $I_k(m, n, q, 1)$ exists iff (i) $q \mid m$ and $q \mid n$, (ii) $k = q = m = 2 \implies 4 \mid n$, and (iii) $(k, m, n, q) \ne (2, 6, 6, 6)$.
   - **Adjustment**: The full-factorial divisibility condition $q^k \mid m n$ (along with $1 \le k, 1 \le m, 1 \le q$) is omitted; when $k \ge 3$, $q \mid m$ and $q \mid n$ only give $q^2 \mid m n$.
   - **Counterexample**: `Papers.arxiv_2207_02397.erratum_prevresult_counterexample` at $(k, m, n, q) = (3, 2, 2, 2)$ (`¬ ExistsRCFD 3 2 2 2 1`).
   - **Repaired theorem**: `Papers.arxiv_2207_02397.existsRCFD_strength_one_iff`.

2. **Lemma 4 (, `main.tex:232–235`, `arXiv:2207.02397`): reversed bound $m \le 2^{n-1}$ and missing threshold $n \ge 4$**
   - **Printed statement**: (1) If $\mathrm{OA}(m, n, 2, 3)$ exists, then $m \le 2^{n-1}$; (2) $\mathrm{OA}(2^{n-1}, n, 2, 3)$ exists via all odd-weight binary vectors of length $n$.
   - **Adjustment**: Part (1) reverses Rao's binary strength-$3$ lower bound $2n \le m$ into an upper bound $m \le 2^{n-1}$ (whereas full-factorial arrays give $m = 2^n$), and part (2) requires $n \ge 4$.
   - **Counterexamples**: `Papers.arxiv_2207_02397.erratum_3strong_bound_counterexample` (`ExistsOA 8 3 2 3 ∧ ¬ (8 ≤ 2 ^ (3 - 1))`) and `Papers.arxiv_2207_02397.erratum_3strong_parity_counterexample` (`¬ ExistsOA (2 ^ (3 - 1)) 3 2 3`).
   - **Repaired theorems**: `Papers.arxiv_2207_02397.two_mul_le_of_existsOA_three_binary`, `Papers.arxiv_2207_02397.isStrengthOA_three_oddWeight_rcfd`, and `Papers.arxiv_2207_02397.existsOA_two_pow_pred_three_iff_four_le`.

3. **Lemma 5 (, `main.tex:271–272`, `arXiv:2207.02397`): missing bound $t' \le k'$**
   - **Printed statement**: From $I_k(m, n, q, t)$ there exists $I_{k'}(m, n, q, t')$ for each $1 \le k' \le k$ and $1 \le t' \le t$.
   - **Adjustment**: Strength-$t'$ arrays require at least $t'$ factors, i.e., $t' \le k'$.
   - **Counterexample**: `Papers.arxiv_2207_02397.erratum_subarrays_counterexample` using `RowColFactorialDesign.table1` at $(t', k') = (2, 1)$ (`¬ ExistsRCFD 1 9 9 3 2`).
   - **Repaired theorems**: `Papers.arxiv_2207_02397.IsRCFD.take_factors` and `Papers.arxiv_2207_02397.ExistsRCFD.mono_degree_strength`.

4. **Section 2 $1$-level design remark (`main.tex:345`, `arXiv:2207.02397`): reversed inequality $1 \le k \le t$**
   - **Printed statement**: The $m \times n$ matrix of $\mathbf{0}$ vectors of dimension $k$ is $I_k(m, n, 1, t)$ for any $1 \le k \le t$.
   - **Adjustment**: An $\mathrm{OA}(m, k, 1, t)$ requires $t \le k$ (together with $1 \le m, 1 \le n$).
   - **Counterexample**: `Papers.arxiv_2207_02397.erratum_levels_one_counterexample` at $k = 1, t = 2$ (`¬ ExistsRCFD 1 1 1 1 2`).
   - **Repaired theorem**: `Papers.arxiv_2207_02397.existsRCFD_levels_one`.

5. **Corollary 2 (, `main.tex:425–430`, `arXiv:2207.02397`): missing $n \ge 2$**
   - **Printed statement**: For a binary $m \times (n - m)$ matrix $K$, $\langle [I \mid K] \rangle$ is an $\mathrm{OA}(2^m, n, 2, 2)$ iff the columns of $K$ are distinct and each has weight at least $2$.
   - **Adjustment**: Strength-$2$ arrays require $n \ge 2$ columns (and $m \le n$); at $m = n = 1$, the empty $1 \times 0$ matrix $K$ vacuously satisfies the column conditions.
   - **Counterexample**: `Papers.arxiv_2207_02397.erratum_conditionsonk_counterexample` at $m = n = 1$.
   - **Repaired theorem**: `Papers.arxiv_2207_02397.isStrengthOA_two_sysBinaryMatrix_iff`.

6. **Theorem 5 (, `main.tex:609–614`, `arXiv:2207.02397`): exclusion `(k, M, q) ≠ (3, 2, 2)` vs. `(k, M, N, q) ≠ (3, 2, 2, 2)`**
   - **Printed statement**: For $2 \le M \le N$, prime power $q$, and $k \ge 2$, $I_k(q^M, q^N, q, 2)$ exists iff $k \le M + N$, $k \le (q^M - 1)/(q - 1)$, and $(k, M, q) \ne (3, 2, 2)$.
   - **Adjustment**: Only $N = 2$ (the $4 \times 4$ array $I_3(4, 4, 2, 2)$) fails; for $N \ge 3$, $I_3(4, 2^N, 2, 2)$ exists.
   - **Counterexample**: `Papers.arxiv_2207_02397.erratum_biggerthanelvis_counterexample` at $(k, M, N, q) = (3, 2, 3, 2)$ (`ExistsAbelianRCFD 3 (2 ^ 2) (2 ^ 3) 2 2`).
   - **Repaired theorem**: `Papers.arxiv_2207_02397.existsRCFD_pow_two_iff`.

7. **Corollary 3 (`main.tex:618–622`, `arXiv:2207.02397`): exclusion `q₁ ≠ 4` and denominator `q - 1`**
   - **Printed statement**: Assumes $q_1 \ne 4$ and $k \le (q_1^M - 1)/(q - 1)$ for $q = q_1 \cdots q_\alpha$.
   - **Adjustment**: The actual exception is $(k, M, N, q_1) \ne (3, 2, 2, 2)$ (not $q_1 \ne 4$), and the sharp factor bound uses denominator $q_1 - 1$.
   - **Counterexample**: `Papers.arxiv_2207_02397.erratum_cor3_counterexample` at $\alpha = 1, q = (2), M = N = 2, k = 3$ (`¬ ExistsRCFD 3 4 4 2 2`).
   - **Repaired theorem**: `Papers.arxiv_2207_02397.existsRCFD_prod_primePow_two`.

Additional proof and notation clarifications handled in the formalization (without affecting theorem validity):
- **Theorem 8 bound-variable scope (, `main.tex:1379`)**: Quantifies a fresh odd variable `r` in the excluded pairs `(3, 4r, 4, 2, 2)` and `(3, 4, 4r, 2, 2)` rather than reusing the outer parameter `m` (`Papers.arxiv_2207_02397.erratum_thisisalabel_boundvar_counterexample`).
- **Theorem 9 proof (, `main.tex:1448`)**: Replaces the impossible intermediate $I_7(8, 8, 2, 2)$ (`Papers.arxiv_2207_02397.erratum_section5main_counterexample`) with $I_6(8, 8, 2, 2)$ for $a = 3$ and $I_7(8, 16, 2, 2)$ for $a \ge 4$; Theorem 9 holds unconditionally as stated.
- **Lemma 11 Case IV (`main.tex:720–734`)**: Explicitly proves the $M = 2$ ($2 + N \le q + 1$) case for $q = 2^\ell \ge 4$ in `PrimePowerStrengthTwo.lean`.
- **Corollary 6 gluing alignment (, `main.tex:889–891`)**: Preserves the abelian structure by gluing underlying `OA(4m, k, 2, 2)` arrays sharing the same column subsets `(V, W)`.
- **Conjecture 2 standing bounds (`main.tex:1684–1686`)**: Explicitly includes `1 ≤ m` and `2 ≤ k` (`Papers.arxiv_2207_02397.erratum_conj2_k_lt_two_counterexample`).
- **Section 5 indexing/parameter slips (`main.tex:1006, 1140, 1177, 1212, 1228`)**: Uses blocks `K_0, …, K_{α - 1}`, `K_0`, $I_{k+\alpha}(2^\alpha b, 2^k, 2, 2)$, and strength-$2$ on all columns with suffix strength $\alpha / (\alpha + 1)$ (`BinaryRearrangement.lean`).
