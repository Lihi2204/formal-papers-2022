# Statistics on Almost-Fibonacci Pattern-Avoiding Permutations (`arXiv:2203.11416v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Brody Lynch** and **Yihan Qin**, *Statistics on Almost-Fibonacci Pattern-Avoiding Permutations*, `arXiv:2203.11416v1` (*Minnesota Journal of Undergraduate Mathematics*, 7 (2022)).

## Source & Attribution

- **Title**: *Statistics on Almost-Fibonacci Pattern-Avoiding Permutations*
- **Author(s)**: Brody Lynch, Yihan Qin
- **Copyright**: Copyright © 2022 Brody Lynch, Yihan Qin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2203.11416 (`arXiv:2203.11416v1`); Minnesota Journal of Undergraduate Mathematics, 7 (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- Every definition, structural decomposition, algebraic and tiling-bijective enumeration, statistic distribution, and bivariate generating-function identity from Sections 1–4 of `main.tex` is formalized in Lean 4 inside `namespace Papers.arxiv_2203_11416` under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and no additional axioms.
- Several source formulas, proofs, and inline examples in `arXiv:2203.11416v1` contain minor index, boundary, or exponent typos under the paper's `F_0 = F_1 = 1` convention; all source discrepancies are explicitly refuted by compiling counterexample theorems in `Errata.lean` and proved in repaired form in the main modules. See [Formalization Notes](#formalization-notes) for the full list.

## Canonical Shared Carriers

The formalization builds directly on canonical types and theorems from `Mathlib` and `PaperLib`:

- `Equiv.Perm (Fin n)` (`Mathlib.GroupTheory.Perm.Basic`) for permutations of length `n`.
- `PatternPerm`, `Equiv.Perm.ContainsPattern`, `Equiv.Perm.AvoidsPattern`, and length-3/4 patterns `perm123`–`perm321`, `perm1432`, `perm4123`, `perm4321` (`PaperLib.Combinatorics.PermutationPattern.{Defs,SmallPatterns,SchroderPatterns,SchroderOrbit}`).
- `Finpartition.boardWords ({1, 2} : Set ℕ) n`, `Finpartition.boardTilings ({1, 2} : Set ℕ) n`, and `card_boardTilings_one_two` (`PaperLib.Combinatorics.BoardTiling.{Basic,Counting}`) for domino-monomino board tilings.
- `Nat.fib (n + 1)` (`Mathlib.Data.Nat.Fib.Basic`) for the shifted Fibonacci sequence (`F_0 = F_1 = 1`), `Nat.sum_range_add_choose` (`Mathlib.Data.Nat.Choose.Sum`) for hockey-stick summation, and `Polynomial ℤ` / `MvPolynomial (Fin 2) ℤ` (`Mathlib.Algebra.{Polynomial,MvPolynomial}`) for generating functions.

## Module Map

| Module | Contents |
| :--- | :--- |
| [`Papers/arxiv_2203_11416.lean`](Papers/arxiv_2203_11416/) | Root export importing all ten submodules |
| [`Patterns.lean`](Papers/arxiv_2203_11416/Patterns.lean) | Patterns `1342`, `21543`, `21534`; avoidance finsets `avFib`, `avA1`, `avA2`, `avB1`, `avB2`; inversion number `invCount`; direct sum `permDirectSum` and skew sum `permSkewSum` |
| [`FibonacciPerms.lean`](Papers/arxiv_2203_11416/FibonacciPerms.lean) | Shifted `fibSeq` (`F_0 = F_1 = 1`), `sum_fibSeq_Icc` / `sum_fibSeq_Icc_one`, `castPerm`, `permOfList`, Goyt–Mathisen block splits, Simion–Schmidt `card_avFib` |
| [`StructureA.lean`](Papers/arxiv_2203_11416/StructureA.lean) | Direct-sum characterizations and decomposition equivalences `avA1DecompEquiv`, `avA2DecompEquiv` for `Av(A₁)` and `Av(A₂)` |
| [`StructureB.lean`](Papers/arxiv_2203_11416/StructureB.lean) | Skew-direct-sum characterizations, minimum-position equivalences, and decompositions `avB1DecompEquiv`, `avB2DecompEquiv` for `Av(B₁)` and `Av(B₂)` |
| [`FibonacciTilings.lean`](Papers/arxiv_2203_11416/FibonacciTilings.lean) | Goyt–Mathisen bijection `Φ` (`fibToBoardWordEquiv`, `fibToBoardTilingEquiv`) and Fibonacci inversion distribution `card_avFib_invCount` |
| [`Enumeration.lean`](Papers/arxiv_2203_11416/Enumeration.lean) | Algebraic enumerations `card_av*`, unbalanced Wilf-equivalence, and tiling bijections `φ` (`phiA1TilingEquiv`, `phiA2TilingEquiv`) and `ρ` (`rhoB1TilingEquiv`, `rhoB2TilingEquiv`) |
| [`FibStat.lean`](Papers/arxiv_2203_11416/FibStat.lean) | Ending Fibonacci suffix predicate `HasFibSuffix`, statistic `fibStat`, inline examples, and repaired `card_av*_fibStat` distribution |
| [`Statistics.lean`](Papers/arxiv_2203_11416/Statistics.lean) | `combChoose`, hockey-stick `sum_Icc_choose_eq`, inversion distributions `card_av*_invCount`, and repaired joint `(inv, Fib)` distributions `card_av*_invCount_fibStat` |
| [`GeneratingFunctions.lean`](Papers/arxiv_2203_11416/GeneratingFunctions.lean) | `fibPoly`, `fibPolyVQ`, `gfA1`–`gfB2`, addition formula `fibPoly_add`, `almostFibCount_recurrence`, and repaired closed forms, recurrences, and addition formulas |
| [`Errata.lean`](Papers/arxiv_2203_11416/Errata.lean) | Counterexample theorems for every source statement discrepancy and repaired `fibSeq_add` and `sum_Icc_two_sub_one_fibSeq` |

## Formalization Notes

This document records the minor mathematical discrepancies encountered in the compiled LaTeX source `main.tex` (`arXiv:2203.11416v1`) by Brody Lynch and Yihan Qin, together with the explicit counterexample disproofs and repaired theorems formalized in [`Errata.lean`](Papers/arxiv_2203_11416/Errata.lean) and the companion modules under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

All nine sections below record self-contained statement, proof, or typographical discrepancies whose intended mathematical results remain sound after minor index, domain, or exponent adjustments; the main formalization proves every repaired theorem in full.

---

### 1. Equation (1), Fibonacci Identity (`main.tex:241-244`)

- **Printed claim**: Under the convention `F_0 = F_1 = 1` (`main.tex:73`), Equation (1) states `\sum_{k=1}^n F_k = F_{n+2} - 1`.
- **Discrepancy**: Starting the sum at `k = 1` omits `F_0 = 1`, giving `F_{n+2} - 2` rather than `F_{n+2} - 1`. At `n = 1`, `∑ k ∈ Icc 1 1, F_k = F_1 = 1`, whereas `F_3 - 1 = 3 - 1 = 2`. Notably, the subsequent proof of Theorem 2.4 (`main.tex:250`) applies the identity starting at `j = 0`.
- **Disproof theorem**: `Papers.arxiv_2203_11416.erratum_eq1_sum_fibSeq_Icc_one` (`Errata.lean`).
- **Repaired theorems**: `sum_fibSeq_Icc` (summing from `0`, yielding `F_{n+2} - 1`) and `sum_fibSeq_Icc_one` (summing from `1`, yielding `F_{n+2} - 2`) in [`FibonacciPerms.lean`](Papers/arxiv_2203_11416/FibonacciPerms.lean).

### 2. Theorem 2.7, Proof 1 Summation Limit (`main.tex:368-369`)

- **Printed claim**: Summing over lengths `k ≥ 2` of the decreasing/increasing prefix `π` in `(π ⊖ 1) ⊕ σ` yields `\sum_{k=2}^n F_{n-k-1} = F_{n-1} - 1`.
- **Discrepancy**: Since `|π ⊖ 1| = k + 1 ≤ n`, the prefix length satisfies `k ≤ n - 1` (there is no `t` with `n + 1 + t = n`). Including `k = n` overshoots the maximum possible prefix length and makes the suffix index `n - k - 1 = -1` negative over `ℤ`.
- **Disproof theorem**: `Papers.arxiv_2203_11416.erratum_thm2_7_no_k_eq_n` (`Errata.lean`).
- **Repaired theorems**: `sum_Icc_two_sub_one_fibSeq` (summing `2 ≤ k ≤ n - 1` in [`Errata.lean`](Papers/arxiv_2203_11416/Errata.lean)) and `card_avB1` / `card_avB2` in [`Enumeration.lean`](Papers/arxiv_2203_11416/Enumeration.lean).

### 3. Definition 3.6 Inline Examples (`main.tex:466`)

- **Printed claim**: Inline examples assert `\Fib(132) = 2` and `\Fib(231) = 1`.
- **Discrepancy**: By Definition 3.6 (`main.tex:463`), `\Fib(π)` is the length of the longest ending Fibonacci subsequence containing `n` (with consecutive values `{n - k + 1, ..., n}`). The permutation `132` avoids `231`, `312`, and `321`, so it is Fibonacci of length `3` (`Fib(132) = 3 ≠ 2`). Conversely, `231` ends in `1 < 3`, so no ending subsequence contains `3` (`Fib(231) = 0 ≠ 1`).
- **Disproof theorems**: `Papers.arxiv_2203_11416.erratum_fibStat_132_ne_two` and `Papers.arxiv_2203_11416.erratum_fibStat_231_ne_one` (`Errata.lean`).
- **Exact evaluations**: `fibStat_example_132` (`= 3`) and `fibStat_example_231` (`= 0`) in [`FibStat.lean`](Papers/arxiv_2203_11416/FibStat.lean).

### 4. Theorem 3.7 Unrestricted `Fib` Distribution (`main.tex:468-470`)

- **Printed claim**: For each of `Av(A₁)`, `Av(A₂)`, `Av(B₁)`, and `Av(B₂)`, there are `F_k` permutations `π` of length `n` with `Fib(π) = k`.
- **Discrepancy**: Because non-Fibonacci permutations in all four classes have a non-empty pre-Fibonacci block of length at least `3` (the `321` or `312` block in `A₁`/`A₂`, or `(π ⊖ 1)` with `|π| ≥ 2` in `B₁`/`B₂`), there are zero permutations with `k ∈ {n - 2, n - 1}` (or `k > n`). At `n = 3, k = 1`, each count is `0 ≠ 1 = F_1`.
- **Disproof theorems**: `Papers.arxiv_2203_11416.erratum_thm3_7_avA1`, `erratum_thm3_7_avA2`, `erratum_thm3_7_avB1`, and `erratum_thm3_7_avB2` (`Errata.lean`).
- **Repaired theorems**: `card_avA1_fibStat`, `card_avA2_fibStat`, `card_avB1_fibStat`, and `card_avB2_fibStat` (exact value `if k = n ∨ k + 3 ≤ n then fibSeq k else 0`) in [`FibStat.lean`](Papers/arxiv_2203_11416/FibStat.lean).

### 5. Theorem 3.8 Joint `(inv, Fib)` Distribution (`main.tex:478-483`)

- **Printed claim**: For `k < n` and `j ∈ ℕ`, whenever the binomial coefficients are defined, the counts of length-`n` permutations with `inv(π) = j` and `Fib(π) = k` are `\binom{k-j+3}{j-3}`, `\binom{k-j+2}{j-2}`, `\binom{k-j+\binom{n-k}{2}}{j-\binom{n-k}{2}}`, and `\binom{2k+j+1-n}{j+k+1-n}` in `Av(A₁)`, `Av(A₂)`, `Av(B₁)`, and `Av(B₂)`.
- **Discrepancy (two parts)**:
  1. **Missing `k ≤ n - 3` boundary**: Under `k < n`, for `k ∈ {n - 2, n - 1}` the true count is `0`, yet the binomial coefficients can still be well-defined and strictly positive (at `n = 3, k = 1` and `j = 3, 2, 1, 1` respectively, all four formulas yield `\binom{1}{0} = 1 ≠ 0`).
  2. **`Av(B₂)` numerator**: When `k ≤ n - 3`, the pre-Fibonacci prefix of length `n - k` has `n - k - 1` inversions, leaving `j - (n - k - 1) = j + k + 1 - n` inversions in the length-`k` Fibonacci suffix. By Proposition 3.1, the top entry is `k - (j + k + 1 - n) = n - j - 1`, whereas `main.tex:480` prints `2k + j + 1 - n` (adding instead of subtracting `j + k + 1 - n`; at `n = 5, k = 2, j = 4`, the true count is `0` while `\binom{4}{2} = 6`).
- **Disproof theorems**: `Papers.arxiv_2203_11416.erratum_thm3_8_avA1_lt`, `erratum_thm3_8_avA2_lt`, `erratum_thm3_8_avB1_lt`, `erratum_thm3_8_avB2_lt`, and `erratum_thm3_8_avB2_formula` (`Errata.lean`).
- **Repaired theorems**: `card_avA1_invCount_fibStat`, `card_avA2_invCount_fibStat`, `card_avB1_invCount_fibStat`, `card_avB2_invCount_fibStat`, `card_av*_invCount_fibStat_eq_self`, and `card_av*_invCount_fibStat_eq_zero` in [`Statistics.lean`](Papers/arxiv_2203_11416/Statistics.lean).

### 6. Theorem 4.1 Generating-Function Closed Forms for `B₁` and `B₂` (`main.tex:505, 507, 513`)

- **Printed claim**: For `n ≥ 3`, `G_n^{B₁}(v, q)` has summand `q^{\binom{j}{2}} v^j F_j(q)` and `G_n^{B₂}(v, q)` has summand `q^{j-1} v^j F_j(q)`.
- **Discrepancy**: In both formulas, the length `n - j` of the pre-Fibonacci block `π ⊖ 1` was confused with the Fibonacci suffix length `j` (producing `q^{-1}` at `j = 0` for `B₂`). The true pre-Fibonacci inversion counts are `\binom{n - j}{2}` for `B₁` and `n - j - 1` for `B₂`. At `n = 3`: for `B₁`, evaluating at `(v, q) = (0, 2)` gives `8 ≠ 1`; for `B₂`, evaluating over `ℚ` at `(v, q) = (1, 2)` gives `9 ≠ 11/2`.
- **Disproof theorems**: `Papers.arxiv_2203_11416.erratum_thm4_1_gfB1` and `erratum_thm4_1_gfB2_laurent` (`Errata.lean`).
- **Repaired theorems**: `gfB1_eq`, `gfB1_eq_Icc`, `gfB2_eq`, and `gfB2_eq_Icc` in [`GeneratingFunctions.lean`](Papers/arxiv_2203_11416/GeneratingFunctions.lean).

### 7. Theorem 4.3 Generating-Function Recurrences at `n = 2` (`main.tex:536-549`)

- **Printed claim**: The four generating-function recurrences `G_n^S(v, q) = q^{c_S(n)} + v G_{n-1}^S(v, q) + q v^2 G_{n-2}^S(v, q)` hold for all `n ≥ 2`. In the proof (`main.tex:549`), the boundary permutation `\pi = 2, 3, ..., n, 1` in `\Av(B₂)` is claimed to have `\inv(\pi) = n - 1` and `\Fib(\pi) = n - 1`.
- **Discrepancy**:
  1. At `n = 2`, every permutation in all four classes is already Fibonacci (`G_2^S(v, q) = F_2(q) v^2 = (1 + q) v^2`), whereas the recurrence adds an extra non-Fibonacci `q^{c_S(2)}` term corresponding to a non-empty pre-Fibonacci block, which only exists for `n ≥ 3`. Evaluating at `n = 2, (v, q) = (0, 1)` gives `0 ≠ 1` in all four classes.
  2. In the proof (`main.tex:549`), for `n = m + 1 ≥ 3` (`2 ≤ m`), `\pi = 1_m \ominus 1 = 2, 3, ..., n, 1` ends in `1 < n`, so `\Fib(\pi) = 0 ≠ n - 1` (`fibStat_permSkewSum_one_one`, `erratum_thm4_3_proof_b2_fibStat`; at `n = 2`, `\Fib(21) = 2 ≠ 1`), giving the `v^0 q^{n-1} = q^{n-1}` boundary term. (Also `main.tex:546, 549` omit `n - 3` in printing the `321`/`312` boundary permutations.)
- **Disproof theorems**: `Papers.arxiv_2203_11416.erratum_thm4_3_gfA1`, `erratum_thm4_3_gfA2`, `erratum_thm4_3_gfB1`, `erratum_thm4_3_gfB2`, and `erratum_thm4_3_proof_b2_fibStat` (`Errata.lean`).
- **Repaired theorems**: `gfA1_recurrence`, `gfA2_recurrence`, `gfB1_recurrence`, and `gfB2_recurrence` (proved for all `3 ≤ n`) in [`GeneratingFunctions.lean`](Papers/arxiv_2203_11416/GeneratingFunctions.lean).

### 8. Section 4 Fibonacci Addition Identity (`main.tex:553`)

- **Printed claim**: `F_{n+m} = F_{n-1} F_m + F_n F_{m-1}`.
- **Discrepancy**: This identity holds under the classical indexing `F_0 = 0, F_1 = 1`, but under the paper's shifted convention `F_0 = F_1 = 1` (`main.tex:73`), the true identity is `F_{m+n} = F_m F_n + F_{m-1} F_{n-1}` (the `q = 1` specialization of `F_{m+n}(q) = F_m(q) F_n(q) + q F_{m-1}(q) F_{n-1}(q)`). At `m = n = 2`, `F_4 = 5 ≠ 4 = F_1 F_2 + F_2 F_1`.
- **Disproof theorem**: `Papers.arxiv_2203_11416.erratum_fibSeq_add_printed` (`Errata.lean`).
- **Repaired theorems**: `fibSeq_add` (`Errata.lean`) and the `q`-analog `fibPoly_add` / `fibPolyVQ_add` in [`GeneratingFunctions.lean`](Papers/arxiv_2203_11416/GeneratingFunctions.lean).

### 9. Theorem 4.4 Bivariate Addition Formulas (`main.tex:555-581`)

- **Printed claim**: For `m, n ≥ 2`, the four addition identities write:
  - `v^{n+2}` in the second term of all four identities;
  - in `B₁`, `v^{\binom{m}{2}} \sum_{i=0}^n v^i F_i(q) q^{\binom{i}{2} + i m}`;
  - in `B₂`, `v^n G_m^{B₂}(v, q) F_n(q) + q v^{n+2} G_{m-1}^{B₂}(v, q) F_{n-1}(v, q) + q^m v^{n-1} F_{n-1}(q) + q^m (G_n^{B₂}(v, q) - v^n F_n(q))`.
- **Discrepancy**:
  1. In the second term of all four identities, a cut between position `m` and position `m + 1` that splits a terminal `21` descent in the Fibonacci suffix pairs a non-Fibonacci (or Fibonacci) prefix of length `m - 1` with a Fibonacci suffix of length `n - 1` plus the split descent of length `2`. When the length-`(m - 1)` part contributes `v^j` (`j ≤ m - 3`), the total Fibonacci suffix has length `n - 1 + 2 = n + 1`, so `Fib` increases by `n + 1` rather than `n + 2`, giving `v^{n+1}` instead of `v^{n+2}` (and the same holds for the `v^{(m-1) + (n+1)} = v^{m+n}` all-Fibonacci term). At `m = n = 2, (v, q) = (2, 1)`, `A₁` and `A₂` evaluate to `83 ≠ 99`.
  2. In `B₁`, the non-Fibonacci suffix-prefix cross term has `q^{\binom{m}{2}}` (not `v^{\binom{m}{2}}`), sums over `0 ≤ i ≤ n - 1` (not `0 ≤ i ≤ n`), and carries exponent `\binom{n-i}{2} + (n-i)m` (not `\binom{i}{2} + im`), reflecting the `n - i` entries before the Fibonacci suffix of length `i`; at `m = n = 2, (v, q) = (1, 1)`, LHS `= 7 ≠ 9`.
  3. In `B₂`, the second term writes `F_{n-1}(v, q)` instead of `F_{n-1}(q)` and omits the `i = n - 2` term `q^{m+1} v^{n-2} F_{n-2}(q)`; at `m = n = 2, (v, q) = (1, 1)`, LHS `= 7 ≠ 6` under either reading of `F_{n-1}(v, q)`.
  4. In the proof for `A₁` (`main.tex:581`), Case 5 writes `G_n^{A_2}(v,q)` as a typographical slip for `G_n^{A_1}(v,q)`.
- **Disproof theorems**: `Papers.arxiv_2203_11416.erratum_thm4_4_gfA1`, `erratum_thm4_4_gfA2`, `erratum_thm4_4_gfB1`, `erratum_thm4_4_gfB2_const`, and `erratum_thm4_4_gfB2_mul` (`Errata.lean`).
- **Repaired theorems**: `gfA1_add`, `gfA2_add`, `gfB1_add`, `gfB1_add_Icc`, and `gfB2_add` in [`GeneratingFunctions.lean`](Papers/arxiv_2203_11416/GeneratingFunctions.lean).
