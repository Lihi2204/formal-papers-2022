# Jordan Types of Triangular Matrices over a Finite Field (`arXiv:2204.00066v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of Dmitry Fuchs and Alexandre Kirillov,
*"Jordan types of triangular matrices over a finite field"* (`main.tex`, `arXiv:2204.00066v1`), covering Sections 1–7 and all $137$ entries of the Appendix table ($2 \le n \le 10$) under standard Lean axioms.

## Formalization Notes

Statement discrepancies observed while formalizing `main.tex`
(`arXiv:2204.00066v1`, *"Jordan types of triangular matrices over a finite field"*, Dmitry Fuchs &
Alexandre Kirillov). Each entry includes the exact source location, a mathematical summary, a
compiling Lean counterexample satisfying all remaining hypotheses of the source claim, and the
amended Lean theorem.

### Discrepancy 1: Division by `2` in Section 1 Second-Difference Rank Formula

1. **Source location**: `main.tex` (`arXiv:2204.00066v1`),
   Section 1, line 55:
   $$\alpha_k = \frac{r_{k-1}(A) - 2 r_k(A) + r_{k+1}(A)}{2}.$$
2. **Counterexample**: Let $A = J_2 = \begin{pmatrix} 0 & 1 \\ 0 & 0 \end{pmatrix} \in
   \mathfrak{n}_+(2)$ over $\mathbb{F}_2$ (`ZMod 2`). Then $A$ has Jordan type $\lambda = (2)$,
   so $\alpha_2 = 1$, while $r_0 = 2$, $r_1 = 1$, $r_2 = r_3 = 0$. At $k = 2$, the printed formula
   yields $(r_1 - 2r_2 + r_3)/2 = (1 - 0 + 0)/2 = 1/2 \neq 1$. Every Jordan block of size $m$
   changes $r_{k-1} - 2r_k + r_{k+1}$ by $+1$ when $m = k$ and by $0$ otherwise, so no factor of
   $1/2$ is present.
3. **Lean 4 counterexample and formalization**: `Papers.arxiv_2204_00066.erratum_sec1_rank_half` in
   `Papers/arxiv_2204_00066/BorodinRecursion.lean`.
4. **Amended theorems**: `Papers.arxiv_2204_00066.intCast_count_jordanPartition_parts_succ` and
   `Papers.arxiv_2204_00066.ratCast_count_jordanPartition_parts_succ` in
   `Papers/arxiv_2204_00066/BorodinRecursion.lean` (built on
   `Matrix.count_jordanPartition_parts_succ` in
   `PaperLib/LinearAlgebra/Matrix/TriangularJordan.lean`).

### Discrepancy 2: Eq. `(1)` Corner-Reconstruction Formulas for $\lambda$ and $\lambda'$

1. **Source location**: `main.tex` (`arXiv:2204.00066v1`),
   Section 2, Eq. `(1)`, line 293:
   $$\lambda = (i'_1)^{i_s - i_{s-1}} (i'_2)^{i_{s-1}-i_{s-2}} \cdots (i'_{s-1})^{i_2 - i_1}
   (i'_s)^{i_1}, \qquad
   \lambda' = (i_1)^{i'_1 - i'_2} (i_2)^{i'_2 - i'_3} \cdots (i_{s-1})^{i'_{s-1} - i'_s}
   (i_s)^{i'_s - 1}.$$
2. **Counterexamples**:
   - In the first formula, the exponents are printed in reversed order relative to the parts $i'_1
     > i'_2 > \dots > i'_s$. On $\lambda = (2, 1, 1) \vdash 4$ (removable cells $(1, 2), (3, 1)$,
     0-based `[(0, 1), (2, 0)]`), the printed formula produces $2^{3-1} 1^1 = (2, 2, 1)$ of sum
     $5 \neq 4$; on Figure 1's partition $\lambda = (5, 5, 3, 3, 3, 2, 2, 1, 1) \vdash 25$, it
     produces a multiset of sum $24 \neq 25$. The true exponents are $(i'_1)^{i_1}
     (i'_2)^{i_2 - i_1} \cdots (i'_s)^{i_s - i_{s-1}}$.
   - In the second formula, the final exponent $i'_s - 1$ equals $1 - 1 = 0$ (since $i'_s = 1$),
     deleting all columns of height $i_s$. On $\lambda = (1) \vdash 1$, the printed formula gives
     the empty multiset (sum $0 \neq 1$); on $\lambda = (2, 1, 1) \vdash 4$, it gives sum $1 \neq
     4$. The true final factor is $(i_s)^{i'_s}$.
3. **Lean 4 counterexample and formalization**: `Papers.arxiv_2204_00066.erratum_eq1_printed_twoOneOne`,
   `Papers.arxiv_2204_00066.erratum_eq1_printed_fig1`, and
   `Papers.arxiv_2204_00066.erratum_eq1_dual_missing_one` in
   `Papers/arxiv_2204_00066/PartitionCombinatorics.lean`.
4. **Amended definitions and theorems**: `Papers.arxiv_2204_00066.reconstructPartsFromCorners`,
   `Papers.arxiv_2204_00066.reconstructConjugatePartsFromCorners`,
   `Papers.arxiv_2204_00066.parts_eq_reconstructPartsFromCorners`, and
   `Papers.arxiv_2204_00066.conjugate_parts_eq_reconstructConjugatePartsFromCorners` in
   `Papers/arxiv_2204_00066/PartitionCombinatorics.lean`.

### Discrepancy 3: Strict Positivity vs Nonnegativity of Coefficients of $Q^{-e(\lambda)} P_\lambda(q)$

1. **Source location**: `main.tex` (`arXiv:2204.00066v1`),
   Section 3, Proposition 3.3(b), line 322.
2. **Counterexample**: For $\lambda = (3) \vdash 3$, $n(\lambda) = 3$ and $N(\lambda) = 1$, so
   $e(3) = 2$ and $P_{(3)}(q) = q Q^2$. Hence $Q^{-2} P_{(3)}(q) = q$, whose constant term (and
   every coefficient of degree $< d(\lambda)$ in general) is $0$, not strictly positive. The true
   properties are nonnegativity of all integer coefficients of $Q^{-e(\lambda)} P_\lambda(q)$,
   strict positivity at $q = 1$, and strict positivity of every coefficient of $R_\lambda(q)$ up
   to degree $\deg R_\lambda$.
3. **Lean 4 counterexample and formalization**: `Papers.arxiv_2204_00066.erratum_prop33b_zero_coeff` in
   `Papers/arxiv_2204_00066/BorodinRecursion.lean`.
4. **Amended theorems**: `Papers.arxiv_2204_00066.coeff_pDivQPow_nonneg` and
   `Papers.arxiv_2204_00066.eval_one_pDivQPow_pos` (`Papers/arxiv_2204_00066/BorodinRecursion.lean`),
   together with `Papers.arxiv_2204_00066.coeff_rPoly_pos_of_le_degRStat` and
   `Papers.arxiv_2204_00066.coeff_rPoly_pos_iff_le_degRStat`
   (`Papers/arxiv_2204_00066/QuotientPoly.lean`).

### Discrepancy 4: Condition $\lambda_N = 1$ in Corollary 3.4 (and Proof Line 327)

1. **Source location**: `main.tex` (`arXiv:2204.00066v1`),
   Section 3, proof display on line 327 and Corollary 3.4 on line 369:
   $$e(\lambda \downarrow_j) = \begin{cases} e(\lambda) - 1, & \text{if } \lambda_N \neq 1, \\
   e(\lambda), & \text{if } \lambda_N = 1. \end{cases}$$
2. **Counterexample**: Consider $\lambda = (2, 1) \vdash 3$, which satisfies $\lambda_N = \lambda_2 =
   1$ and $e((2, 1)) = 3 - 2 = 1$. Removing the first removable cell $(1, 2)$ ($j = 1$, 0-based
   `(0, 1)`, $i'_1 = 2 \neq 1$) yields $\lambda \downarrow_1 = (1, 1)$, which has $e((1, 1)) = 2 -
   2 = 0 \neq 1 = e((2, 1))$. As the paper itself notes at line 330, preserving $e$ requires
   removing the bottom-most removable cell in column $1$ ($i'_j = 1$, equivalently $\lambda_N = 1$
   and $j = s$).
3. **Lean 4 counterexample and formalization**: `Papers.arxiv_2204_00066.erratum_cor34_two_one` in
   `Papers/arxiv_2204_00066/BorodinRecursion.lean`.
4. **Amended theorems**: `Papers.arxiv_2204_00066.cor34_repaired` and
   `Papers.arxiv_2204_00066.isCorner_snd_eq_zero_iff` in
   `Papers/arxiv_2204_00066/BorodinRecursion.lean`.

### Discrepancy 5: Printed $N' - 1$ vs $N - 1$ and $i'_1 > 1$ Guard in Eq. `(7)`

1. **Source location**: `main.tex` (`arXiv:2204.00066v1`),
   Section 4, Eq. `(7)`, line 386.
2. **Counterexamples**:
   - In the third line of Eq. `(7)` ($i'_s = 1$), the printed formula writes $d(\lambda \downarrow_s)
     = d'(\lambda) - (n - 1) + (N' - 1) + \lambda'_2$, using $N'$ (number of columns) instead of
     $N$ (number of rows) coming from $-\binom{N}{2} - \left(-\binom{N-1}{2}\right) = N - 1$. On
     $\lambda = (3, 1) \vdash 4$ ($n = 4, N = 2, N' = 3, d = 2, \lambda'_2 = 1$), removing corner
     $s = 2$ at $(2, 1)$ (`(1, 0)`) gives $\lambda \downarrow_2 = (3)$ with $d(3) = 1$, whereas
     the printed formula computes $2 - 3 + (3 - 1) + 1 = 2 \neq 1$.
   - The first line ($j = 1$) of Eq. `(7)` omits the condition $i'_1 > 1$. When $\lambda = 1^n$
     ($n \ge 1$), there is only $s = 1$ removable cell $(n, 1)$, so $j = 1$ coincides with
     $i'_s = 1$: at $\lambda = (1, 1) \vdash 2$, $d((1, 1)) = 0$ and $d((1)) = 0$, whereas the
     printed case-1 expression evaluates (under $\lambda'_0 = N$) to $0 - 1 + 2 = 1 \neq 0$.
3. **Lean 4 counterexample and formalization**: `Papers.arxiv_2204_00066.erratum_eq7_printed_three_one` and
   `Papers.arxiv_2204_00066.erratum_eq7_case1_guard` in
   `Papers/arxiv_2204_00066/PartitionStats.lean`.
4. **Amended theorems**: `Papers.arxiv_2204_00066.dStat_erasePartition_of_pos`,
   `Papers.arxiv_2204_00066.dStat_erasePartition_of_zero`,
   `Papers.arxiv_2204_00066.intCast_dStat_erasePartition_of_pos`, and
   `Papers.arxiv_2204_00066.intCast_dStat_erasePartition_of_zero` in
   `Papers/arxiv_2204_00066/PartitionStats.lean`.

### Discrepancy 6: Section 5 Example for $\lambda = 2^\alpha 1^\beta$ (Line 404)

1. **Source location**: `main.tex` (`arXiv:2204.00066v1`),
   Section 5, line 404 Example:
   $$R_{2^\alpha 1^\beta} = q^\alpha R_{2^\alpha 1^{\beta - 1}} + (1 + q + \dots + q^\beta)
   R_{2^{\alpha - 1} 1^{\beta - 1}}.$$
2. **Counterexample**: Removing a box from a row of length $2$ in $2^\alpha 1^\beta$ lowers that
   row's length to $1$, yielding $2^{\alpha - 1} 1^{\beta + 1}$ (a partition of $2\alpha + \beta -
   1$), rather than $2^{\alpha - 1} 1^{\beta - 1}$ (a partition of $2\alpha + \beta - 3$). At
   $\alpha = \beta = 2$ ($\lambda = 2^2 1^2 \vdash 6$), the true recursion yields $R_{2^2 1^2}(q) =
   1 + 3q + 7q^2 + 12q^3 + 13q^4 + 9q^5$, whereas the printed RHS evaluates to $1 + 3q + 4q^2 +
   5q^3 + 6q^4 + 5q^5 \neq R_{2^2 1^2}(q)$.
3. **Lean 4 counterexample and formalization**: `Papers.arxiv_2204_00066.erratum_line404_two_sq_one_sq` in
   `Papers/arxiv_2204_00066/QuotientPoly.lean`.
4. **Amended theorems**: `Papers.arxiv_2204_00066.rPoly_twoPowOnePow` (valid for $0 < \alpha,
   0 < \beta$, together with boundary identities `rPoly_twoPowOnePow_zero_left` and
   `rPoly_twoPowOnePow_zero_right`) in `Papers/arxiv_2204_00066/QuotientPoly.lean`.

### Discrepancy 7: Swapped $N$ and $k$ in Section 6 Example $R_{N^k 1^\infty}$ (Line 460)

1. **Source location**: `main.tex` (`arXiv:2204.00066v1`),
   Section 6, line 460, second bullet example:
   $$R_{N^k 1^\infty} = \frac{1}{(1 - q)^{N(k - 1) + 1} (1 - q^2)(1 - q^3)\cdots(1 - q^k)}.$$
2. **Counterexample**: For $\lambda = N^k \vdash kN$ ($k \ge 1, N \ge 2$), $n(\lambda) -
   N(\lambda) = kN - k = k(N - 1)$, and $S_{\alpha_N} = S_k = (1 - q)(1 - q^2)\cdots(1 - q^k)$, so
   the exponent of $(1 - q)$ in Theorem 6.2 is $k(N - 1) + 1$, not $N(k - 1) + 1$. At $N = 3, k =
   2$ ($\lambda = 3^2 \vdash 6$), the printed exponent is $3(2 - 1) + 1 = 4$ while the true
   exponent is $2(3 - 1) + 1 = 5$, differing already at the $q^1$-coefficient ($-4 \neq -5$), so
   the printed denominator fails to invert $R_{3^2 1^\infty}$ in both $\mathbb{Z}\llbracket
   q\rrbracket$ and $\mathbb{Q}\llbracket q\rrbracket$.
3. **Lean 4 counterexample and formalization**: `Papers.arxiv_2204_00066.erratum_bullet2_three_sq` in
   `Papers/arxiv_2204_00066/Stabilization.lean`.
4. **Amended theorems**: `Papers.arxiv_2204_00066.limitDenom_replicatePart`,
   `Papers.arxiv_2204_00066.limitRSeries_replicatePart`, and
   `Papers.arxiv_2204_00066.limitRSeriesRat_replicatePart` in
   `Papers/arxiv_2204_00066/Stabilization.lean`.

### Discrepancy 8: Six Numerical Coefficient Differences in Section 7 Appendix Table

1. **Source location**: `main.tex` (`arXiv:2204.00066v1`),
   Section 7 (Appendix table), lines 555, 577, 589, 594, 596, and 597.
2. **Counterexamples**: Checking all $137$ rows ($2 \le n \le 10$) via the proved corner recursion
   reveals six differing printed coefficients in $R_\lambda(q)$:
   - **Line 555 ($\lambda = 432 \vdash 9$)**: $q^5$-coefficient printed as `329`; true value is
     `357`.
   - **Line 577 ($\lambda = 721 \vdash 10$)**: $q^3$-coefficient printed as `136`; true value is
     `146`.
   - **Line 589 ($\lambda = 532 \vdash 10$)**: $q^5$-coefficient printed as `654`; true value is
     `682`.
   - **Line 594 ($\lambda = 4^2 2 \vdash 10$)**: $q^5$-coefficient printed as `404`; true value is
     `432`.
   - **Line 596 ($\lambda = 43^2 \vdash 10$)**: $q^6$-coefficient printed as `533`; true value is
     `561`.
   - **Line 597 ($\lambda = 4321 \vdash 10$)**: $q^3$-coefficient printed as `154` (true value is
     `155`) and $q^8$-coefficient printed as `3217` (true value is `3185`).
3. **Lean 4 counterexample and formalization**: `Papers.arxiv_2204_00066.erratum_appendix_432`, `erratum_appendix_721`,
   `erratum_appendix_532`, `erratum_appendix_442`, `erratum_appendix_433`, `erratum_appendix_4321`,
   and combined summary `erratum_appendix_all` in `Papers/arxiv_2204_00066/AppendixTable.lean`.
4. **Amended definitions and theorems**: `Papers.arxiv_2204_00066.appendixTable`,
   `Papers.arxiv_2204_00066.appendixEntries_verified`,
   `Papers.arxiv_2204_00066.appendixTable_sound`,
   `Papers.arxiv_2204_00066.pPoly_eq_of_mem_appendixTable`, and completeness theorem
   `Papers.arxiv_2204_00066.appendixTable_complete` in
   `Papers/arxiv_2204_00066/AppendixTable.lean`.

---

### Minor Formalization Notes (Non-Statement Typographical Slips)

For completeness, the following minor typographical slips appear in
`main.tex` (`arXiv:2204.00066v1`) without affecting their parent
theorem statements:

- **Section 3 (line 328)**: $q^{N - \lambda'_{i'_j}}$ is a slip for $q^{n - \lambda'_{i'_j}}$.
- **Section 5 (lines 396, 398, 412, 414)**: summation index slips `i-1` for `i=1`;
  `d(\lambda-e(\lambda)` for `d(\lambda)-e(\lambda)`; `\alpha'_{j-1}` for `\alpha_{i'_j-1}`; and
  `n'-1` for `N-1`.
- **Section 6 (lines 444–454)**: Eq. `(11)` prints $(1-q)(1-q^{\alpha_{i'_j}}) /
  (1-q^{\alpha_{i_j-1}+1})$ (prose also writes $1 - q^{i'_j}$) and Eq. `(12)` omits the
  $q$-power/limit substitution at $j = s + 1$ before inserting the correct value $q^{\lambda'_2}
  R_{\lambda 1^\infty}$ on line 452. Theorem 6.2 (Eq. `(10)`) itself holds verbatim and extends to
  arbitrary partitions in `Papers.arxiv_2204_00066.limitDenom_mul_limitRSeries`.
- **Section 7 (lines 467, 500, 524, 530, 535)**: line 467 prints `31\ q^21Q^2\ [1,3]` before
  reading $q^2 Q^2 (1 + 3q)$ (verified in `example_line467_three_one`), line 500 merges row `7`
  and `61` without a newline, and lines 524 (`51^3`), 530 (`3^2 2`), and 535 (`2^4`) omit the
  opening `[` of the coefficient list (verified in `appendix_bracket_typo_rows`).

## Source & Attribution

- **Title**: *Jordan types of triangular matrices over a finite field*
- **Author(s)**: Dmitry Fuchs, Alexandre Kirillov
- **Copyright**: Copyright © 2022 Dmitry Fuchs, Alexandre Kirillov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2204.00066 (`arXiv:2204.00066v1`); DOI: https://doi.org/10.1007/s40598-022-00214-1; Arnold Mathematical Journal
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Architecture

### Reusable Mathematical Infrastructure

- [`PaperLib/LinearAlgebra/Matrix/TriangularJordan.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/LinearAlgebra/Matrix/TriangularJordan.lean)
  (`PaperLib.LinearAlgebra.Matrix.TriangularJordan`):
  - Jordan partitions `Matrix.jordanPartition` of nilpotent `Matrix (Fin n) (Fin n) F` over any
    field `F`, conjugation invariance under `GL_n(F)`, kernel-dimension and rank-difference
    multiplicity formulas (`Matrix.colLen_ofPartition_jordanPartition`,
    `Matrix.count_jordanPartition_parts_succ`).
  - Upper-left bordering equivalence `Matrix.strictUpperEquivProd` for strictly upper-triangular
    matrices, ascending extension subspaces `Matrix.jordanExtendSubspace`, corner-erasure bijection
    `Matrix.strictUpperJordanPartitionEquiv`, Borodin polynomials `Matrix.strictUpperJordanPoly`,
    finite-field counting (`Matrix.card_strictUpperTriangular_jordanPartition_eq_eval`), and
    `Matrix.sum_strictUpperJordanPoly_eq`.

### Paper Modules (`Papers.arxiv_2204_00066`)

- [`Papers/arxiv_2204_00066.lean`](Papers/arxiv_2204_00066/) (`Papers.arxiv_2204_00066`):
  Umbrella re-export of all paper modules below.
- [`Papers/arxiv_2204_00066/PartitionCombinatorics.lean`](Papers/arxiv_2204_00066/PartitionCombinatorics.lean):
  Section 2 partition/Young-diagram API (`colLen`, `rowLen`, `sortedCorners`), repaired Eq. `(1)`
  corner reconstruction (`reconstructPartsFromCorners`, `reconstructConjugatePartsFromCorners`),
  Eq. `(2)` sums, $n = 6$ partition count and conjugates, Eq. `(3)` Specht branching (`dimRep`,
  `dimRep_branching`), and Note 2.
- [`Papers/arxiv_2204_00066/PartitionStats.lean`](Papers/arxiv_2204_00066/PartitionStats.lean):
  Combinatorial statistics `degPStat`, `eStat`, `dStat`, `degRStat`, corner-erasure recurrences,
  repaired Eq. `(7)`, and Note 5.
- [`Papers/arxiv_2204_00066/BorodinRecursion.lean`](Papers/arxiv_2204_00066/BorodinRecursion.lean):
  Sections 1 and 3 (`pPoly`, `qPoly`, repaired rank second-difference formula, finite-field
  counting, Borodin recursion Eq. `(4)` and `(2, 1)` example, Proposition 3.2 degree and Specht
  leading coefficient Eq. `(5)`, Proposition 3.3 $(q - 1)^{e(\lambda)}$-divisibility and
  nonnegativity, amended Corollary 3.4, `dVal`, `rPoly`, and Formalization notes 1, 3, and 4).
- [`Papers/arxiv_2204_00066/LowestPower.lean`](Papers/arxiv_2204_00066/LowestPower.lean):
  Section 4 (`Theorem 4.1`, Eq. `(6)`): exact proof that `rootMultiplicity 0` and
  `natTrailingDegree` of `Matrix.strictUpperJordanPoly lam` equal `dStat lam`, with $n = 2$ base
  cases and $n = 3$ witness.
- [`Papers/arxiv_2204_00066/QuotientPoly.lean`](Papers/arxiv_2204_00066/QuotientPoly.lean):
  Section 5 (`Theorem 5.1` Eq. `(8)`, `Theorem 5.2` Eq. `(9)`, `Corollary 5.3`), Proposition 3.3(b)
  strict positivity of `rPoly` coefficients up to `degRStat lam`, uniqueness of $q^d Q^e R$,
  repaired line 404 $2^\alpha 1^\beta$ example, and Note 6.
- [`Papers/arxiv_2204_00066/Stabilization.lean`](Papers/arxiv_2204_00066/Stabilization.lean):
  Section 6 (`Theorem 6.1`, `limitRSeries` coefficientwise and topological convergence,
  `qFactSeries`, limit recursion Eq. `(12)`, unconditional `Theorem 6.2` Eq. `(10)`
  `limitDenom_mul_limitRSeries`, all three Section 6 examples, and Note 7).
- [`Papers/arxiv_2204_00066/AppendixTable.lean`](Papers/arxiv_2204_00066/AppendixTable.lean):
  Section 7 Appendix table: proved-sound memoized table verifier in Lean's kernel confirming all
  $137$ rows (`2 ≤ n ≤ 10`), uniqueness and completeness against `Nat.Partition n`, worked
  examples, bracket-typo rows, and all six Note 8 disproofs (`erratum_appendix_all`).
- `## Formalization Notes`:
  Statement discrepancies observed in `arXiv:2204.00066v1` with compiling Lean counterexamples and
  proved sharp statements.

## Verification Commands

Run sequentially from repository root:

```bash
lake build --no-ansi -q PaperLib.LinearAlgebra.Matrix.TriangularJordan 'Papers.arxiv_2204_00066'
lake exe runLinter --no-build PaperLib.LinearAlgebra.Matrix.TriangularJordan 'Papers.arxiv_2204_00066'
lake exe module-system PaperLib.LinearAlgebra.Matrix.TriangularJordan 'Papers.arxiv_2204_00066'
lake exe axioms --module 'Papers.arxiv_2204_00066'
lake exe axioms --module PaperLib.LinearAlgebra.Matrix.TriangularJordan
```
