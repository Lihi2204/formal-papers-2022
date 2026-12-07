# A Geometric(1/2) Distribution Associated with Record Breaking (`arXiv:2210.08426`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`, `module` system) of:

> Daniel Q. Naiman and Fred Torcaso, *A Geometric(1/2) Distribution Associated with Record Breaking*,
> `arXiv:2210.08426` (2022-10-15), `Manuscript.tex` (lines 1–344).

## Formalization Notes

Formalization notes and statement discrepancies identified in
`Manuscript.tex` (`arXiv:2210.08426`, lines 1–344).

---

### 1. Lower Index Bound in Prose Restatement of `\mathcal{R}_n` (Line 41)

1. **Exact source location**: `Manuscript.tex`, Section 1, line 41:
   > *"These are the pairs $(i,X_i)$ for $i=1,\ldots,n$ for which $(i,X_i) \not\prec (j,X_j)$ for all
   > $1 \leq j\leq n$ with $j \neq i$."*
2. **Note**: Line 40 defines `\mathcal{R}_n` as the Pareto optimal elements of
   `{(i, X_i) : i = 0, ..., n}`, and line 55 states that `R_n` has support `{1, ..., n + 1}` (which
   requires `0` to be eligible). Line 41 instead restricts both `i` and `j` to `{1, ..., n}`. For a
   strictly decreasing sequence such as `x i = -i` at `n = 1`, `(0, 0)` is Pareto optimal in
   `{(0, 0), (1, -1)}`, giving `R_1 = 2`, whereas restricting `i` to `{1, ..., n}` yields only
   `{(1, -1)}` of size `1`.
3. **Compiling Lean counterexample** (`Papers/arxiv-2210.08426/GeometricLimit.lean`):
   `Papers.arxiv_2210_08426.paretoRecordCount_neg_cast_one_eq_two` proves
   `0 ∈ paretoRecordIndices x 1` and `paretoRecordCount x 1 = 2` for `x i = -(i : ℝ)`.
4. **Amended Lean definitions**: `Papers.arxiv_2210_08426.paretoCurrentRecords` and
   `Papers.arxiv_2210_08426.paretoRecordIndices` (`Papers/arxiv-2210.08426/ParetoRecords.lean`)
   range over `Finset.range (n + 1)` (`0 ≤ i ≤ n`).

---

### 2. Exact Finite-`n` Formula for `P[B_n = 1]` (Line 163)

1. **Exact source location**: `Manuscript.tex`, Proof of Theorem,
   lines 157–164 (specifically line 163):
   $$P[B_n=1] = \frac{1}{n(n+1)} + \sum_{j=1}^{n-1} \frac{1}{j(j+1)(j+2)} = \frac{1}{4} + \frac{2}{n(n+1)}.$$
2. **Note**: By the telescoping identity on line 153 with upper limit `n - 1`,
   $$\sum_{j=1}^{n-1} \frac{1}{j(j+1)(j+2)} = \frac{1}{4} - \frac{1}{2n(n+1)}.$$
   Adding the `R_{n-1} = 1` term `1 / (n(n + 1))` gives `1/4 + 1/(2n(n+1))`, whereas line 163 prints
   `1/4 + 2/(n(n+1))`. At `n = 1`, the true probability is `1/2`, while the printed expression gives
   `1/4 + 2/(1 · 2) = 5/4 > 1`.
3. **Compiling Lean counterexample** (`Papers/arxiv-2210.08426/GeometricLimit.lean`):
   `Papers.arxiv_2210_08426.probReal_paretoBrokenCount_eq_one_ne_printed` proves that for every
   i.i.d. atomless sequence `X` and every `n ≥ 1`,
   `P.real {ω | paretoBrokenCount (fun i ↦ X i ω) n = 1} ≠ 1 / 4 + 2 / ((n : ℝ) * (n + 1))`
   (instantiated on the canonical `Uniform(0, 1)` process in
   `Papers.arxiv_2210_08426.uniformInfinitePi_satisfies_paretoHypotheses`).
4. **Amended Lean theorems**: `Papers.arxiv_2210_08426.inv_mul_add_sum_range_cubicRecip`
   (`Papers/arxiv-2210.08426/CellIntegrals.lean`) and
   `Papers.arxiv_2210_08426.probReal_paretoBrokenCount_eq_one`
   (`Papers/arxiv-2210.08426/GeometricLimit.lean`) establish `P[B_n = 1] = 1 / 4 + (2 * n * (n + 1))⁻¹`
   for all `n ≥ 1`.

---

### 3. Limiting Ratio `R_n / \log(n)` in the Small-`R_{n-1}` Bound (Lines 170–173)

1. **Exact source location**: `Manuscript.tex`, Proof of Theorem,
   lines 170–173:
   > *"Since $R_n$ is the number of records in the classical sense for the reverse sequence
   > $X_{n-1},\ldots,X_0$ we have $R_n/\log(n)\stackrel{a.s.}{\rightarrow} 0$ (see \cite{Arnold} p. 25)
   > making the first probability $o(1)$."*
2. **Note**: Because `R_n` has the distribution of the sum of `n + 1`
   independent `Bernoulli(1/(j+1))` strict-record indicators (`j = 0, ..., n`), its mean is
   `H_{n+1} ~ \log n` and its variance is at most `H_{n+1}`. Hence `R_n / \log n → 1` (not `0`) in
   probability; convergence in probability to `1` precludes convergence in probability—and therefore
   almost sure convergence—to `0`. (Moreover, `R_n / \log n → 0` would not by itself force
   `P[R_{n-1} ≤ k] → 0`, whereas `R_n / \log n → 1` in probability does.)
3. **Compiling Lean counterexamples** (`Papers/arxiv-2210.08426/GeometricLimit.lean`):
   `Papers.arxiv_2210_08426.not_tendstoInMeasure_paretoRecordCount_div_log_zero` and
   `Papers.arxiv_2210_08426.not_ae_tendsto_paretoRecordCount_div_log_zero` prove that for every
   i.i.d. atomless real sequence `X`, `R_n / Real.log n` neither converges to `0` in probability
   nor converges to `0` almost surely.
4. **Amended Lean theorems**:
   `Papers.arxiv_2210_08426.identDistrib_paretoRecordCount_sum_recordIndicator`,
   `Papers.arxiv_2210_08426.integral_paretoRecordCount`,
   `Papers.arxiv_2210_08426.variance_paretoRecordCount_le`,
   `Papers.arxiv_2210_08426.tendstoInMeasure_paretoRecordCount_div_log`,
   `Papers.arxiv_2210_08426.tendsto_probReal_paretoRecordCount_le`, and
   `Papers.arxiv_2210_08426.tendsto_probReal_paretoBrokenCount_and_recordCount_le`
   (`Papers/arxiv-2210.08426/UniformReduction.lean`).

---

### 4. Event Expression Defining `p(i_0, \ldots, i_k)` (Lines 195–199)

1. **Exact source location**: `Manuscript.tex`, Proof of Theorem,
   lines 193–200:
   $$p(i_0,\ldots,i_k) = P\!\left[\left(\bigcap_{p=1}^{k} \{ X_{i_p}>X_{i_{p-1}}\}\right) \cap
   \left(\bigcap_{p=1}^{k-1} \bigcap_{j=i_{p-1}+1}^{i_p+1} \{X_j < X_{i_{p-1}-1}\}\right)
   \cap \{X_{i_{k-1}} < X_n < X_{i_k}\}\right].$$
2. **Note**: Comparing against conditions `(b)`–`(d)` at lines 179–181 and the
   conditioning integral at line 207, the middle intersection has three typographical discrepancies:
   (i) the outer index runs `p = 1, ..., k - 1` rather than `p = 1, ..., k` (omitting `p = k`, the
   interval between `i_k` and `i_{k-1}`), (ii) the inner bounds are reversed as `j = i_{p-1} + 1` to
   `i_p + 1` (since `i_p < i_{p-1}`, the literal range is empty), and (iii) the upper threshold is
   written `X_{i_{p-1}-1}` rather than `X_{i_{p-1}}`. At `n = 5, k = 3` (`k > 2`) with chain
   `(i_0, i_1, i_2, i_3) = (4, 3, 2, 0)`, the true cell event has probability `1 / 240`, whereas the
   literally printed event drops `X_1 < X_2` and evaluates to `P[X_4 < X_3 < X_2 < X_5 < X_0] = 1 / 120`.
3. **Compiling Lean counterexample** (`Papers/arxiv-2210.08426/GeometricLimit.lean`):
   `Papers.arxiv_2210_08426.probReal_printed_cellEvent_five_three_ne` proves for every i.i.d.
   atomless real sequence `X` that the true `(5, 3, ![3, 2, 0])` cell event has probability
   `1 / 240` while the literally printed event has probability `1 / 120 ≠ 1 / 240`.
4. **Amended Lean definitions and theorems**: `Papers.arxiv_2210_08426.paretoCellEvent`
   (`Papers/arxiv-2210.08426/CellDecompositions.lean`),
   `Papers.arxiv_2210_08426.measureReal_uniform_cellEvent`
   (`Papers/arxiv-2210.08426/CellIntegrals.lean`), and
   `Papers.arxiv_2210_08426.probReal_paretoBrokenCount_eq_and_recordCount_ge`
   (`Papers/arxiv-2210.08426/GeometricLimit.lean`).

---

### 5. Harmonic-Sum Subtraction Upper Limit (Line 304)

1. **Exact source location**: `Manuscript.tex`, Proof of Theorem,
   line 304:
   $$\sum_{i_p=k-p}^{i_{p-1}-1} \frac{1}{i_0-i_p} = \sum_{j=i_0-i_{p-1}+1}^{i_0-k+p}\frac{1}{j}
   = \sum_{j=1}^{i_0-k+p}\frac{1}{j} - \sum_{j=1}^{i_0-i_p}\frac{1}{j} \leq 1+\log(i_0-k+p).$$
2. **Note**: In the second equality, the upper bound of the subtracted sum is
   printed as `i_0 - i_p` (referencing the outer summation index `i_p`) instead of `i_0 - i_{p-1}`.
   For `i_0 = 3, k = 3, p = 2, i_1 = 2, i_2 = 1`, the LHS equals `1 / 2`, whereas replacing
   `i_0 - i_{p-1}` by `i_0 - i_p = 3 - 1 = 2` evaluates to `0`.
3. **Compiling Lean counterexample** (`Papers/arxiv-2210.08426/GeometricLimit.lean`):
   `Papers.arxiv_2210_08426.sum_Icc_inv_sub_printed_ne` proves `1 / 2 ≠ 0` for these concrete
   parameters.
4. **Amended Lean theorems**: `Papers.arxiv_2210_08426.sum_Icc_inv_le_one_add_log`
   (`Papers/arxiv-2210.08426/CellIntegrals.lean`) and
   `Papers.arxiv_2210_08426.sum_chainFinset_inv_prod_le`
   (`Papers/arxiv-2210.08426/NestedChainSums.lean`).

---

### 6. Intermediate Lower Summation Limits in Repeated Reduction (Line 326 vs. Lines 260, 291)

1. **Exact source location**: `Manuscript.tex`, Proof of Theorem,
   lines 260, 291, and 326.
2. **Formalization note**: Lines 260 and 291 accurately describe the outermost `k → k - 1` step,
   where `i_k` ranges down to `k - k = 0` and the subtracted boundary denominator is `2(i_0 + 1)(i_0 + 2)`.
   When iterating the reduction `k - 2` further times (line 326) for `1 ≤ j < k`, however, the
   lower limit of `i_{j+1}` in `\mathcal{I}_{j+1}` is `k - j - 1 > 0`, so the subtracted boundary
   denominator is `2(i_0 - (k - j - 1) + 1)(i_0 - (k - j - 1) + 2)` rather than `2(i_0 + 1)(i_0 + 2)`.
   For `k = 3, i_0 = 3, j = 1`, `nestedChainSum 3 3 2 = 1 / 24`, whereas using `2(i_0 + 1)(i_0 + 2)`
   yields `7 / 120`.
3. **Compiling Lean counterexample** (`Papers/arxiv-2210.08426/GeometricLimit.lean`):
   `Papers.arxiv_2210_08426.nestedChainSum_three_two_printed_bdry_ne` proves
   `nestedChainSum 3 3 2 = 1 / 24` versus `7 / 120`.
4. **Amended Lean theorem**: `Papers.arxiv_2210_08426.nestedChainSum_reduction`
   (`Papers/arxiv-2210.08426/NestedChainSums.lean`).

---

### 7. Telescoping Sign in Final Reduction Step (Line 336)

1. **Exact source location**: `Manuscript.tex`, Proof of Theorem,
   line 336:
   $$= \frac{1}{2^{k-1}} \frac{1}{4} + \frac{1}{2^{k-1}} \frac{1}{2(i_0-k+2)(i_0-k+3)} + o(1).$$
2. **Note**: Applying `\sum_{j=1}^m 1/(j(j+1)(j+2)) = 1/4 - 1/(2(m+1)(m+2))`
   with `m = i_0 - k + 1` gives `-` rather than `+` on the second term. At `k = 3, i_0 = 3`, the
   exact sum is `1 / 24`, whereas the printed `+` expression evaluates to `1 / 12`.
3. **Compiling Lean counterexample** (`Papers/arxiv-2210.08426/GeometricLimit.lean`):
   `Papers.arxiv_2210_08426.nestedChainSum_three_printed_sign_ne` proves `1 / 24 ≠ 1 / 12`.
4. **Amended Lean theorems**: `Papers.arxiv_2210_08426.sum_Icc_one_cubicRecip`
   (`Papers/arxiv-2210.08426/CellIntegrals.lean`) and
   `Papers.arxiv_2210_08426.tendsto_nestedChainSum`
   (`Papers/arxiv-2210.08426/NestedChainSums.lean`).

## Source & Attribution

- **Title**: *A Geometric(1/2) Distribution Associated with Record Breaking*
- **Authors**: Daniel Q. Naiman, Fred Torcaso
- **Copyright**: Copyright © 2022 Daniel Q. Naiman and Fred Torcaso (retained under CC BY 4.0)
- **Source**: <https://arxiv.org/abs/2210.08426> (`arXiv:2210.08426v1`, posted 2022-10-15)
- **License**: Creative Commons Attribution 4.0 International (CC BY 4.0) —
  <https://creativecommons.org/licenses/by/4.0/>
  (legal code: <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Warranty disclaimer**: The source work and this formalization are provided as-is without
  warranties of any kind (see Section 5 of CC BY 4.0 at
  <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / adaptation notice**: The Lean 4 modules (`Papers/arxiv-2210.08426.lean` and
  `Papers/arxiv-2210.08426/*.lean`), and `README.md` are an AI-generated
  formalization adapted from the source preprint, reorganizing proofs into Lean 4 and documenting
  the statement discrepancies repaired in [Formalization Notes](#formalization-notes).
- **Non-endorsement**: No endorsement of this adaptation by the original authors is implied.

## Scope

Covers all formalizable definitions, observations, exact finite-`n` laws, asymptotic reductions,
and the main `Geometric(1/2)` limit theorem in the compiled manuscript `Manuscript.tex` (lines
1–344), with all declarations in `namespace Papers.arxiv_2210_08426`. The brief motivating remark
in Section 1 (line 78) citing Fill (*Combin. Probab. Comput.* 2021) for bivariate Pareto records is
an external background reference rather than a theorem proved in this paper. While the compiled
proof text handles `k = 0`, `k = 1`, and `k > 2`, the formalization proves the `k ≥ 1` reduction
uniformly, establishing `k = 2` directly alongside `k > 2`.

## Module Architecture

| Module | Scope |
|:--- |:--- |
| [`Papers/arxiv-2210.08426.lean`](Papers/arxiv_2210_08426/) | Pure re-export umbrella for `Papers.arxiv_2210_08426`. |
| [`ParetoRecords.lean`](Papers/arxiv_2210_08426/ParetoRecords.lean) | Deterministic theory of Pareto current records (`\mathcal{R}_n`, `R_n`), broken records (`\mathcal{B}_n`, `B_n`), conservation law `R_n + B_n = R_{n-1} + 1`, reversed-sequence strict-record correspondence, and reverse-sorted record indices `I_p^{(n)}`. |
| [`CellDecompositions.lean`](Papers/arxiv_2210_08426/CellDecompositions.lean) | Index chains `\mathcal{I}_j` (`paretoIndexChains`), broken-record cell events (`paretoCellEvent`), exact cell decompositions for `B_n = 0`, `B_n = 1`, and `B_n = k`, and finite-prefix measurability. |
| [`UniformReduction.lean`](Papers/arxiv_2210_08426/UniformReduction.lean) | Continuous-CDF vs. atomless equivalence, almost-sure no-ties, probability integral transform `U_i = F(X_i)`, WLOG `Uniform(0, 1)` reduction for `(B_n, R_{n-1})` events, support `{1, ..., n + 1}` of `R_n`, law identity with reversed Rényi record indicators, exact `E[R_n] = H_{n+1}` and `Var(R_n) ≤ H_{n+1}`, convergence `R_n / \log n → 1` in probability, and `P[B_n = k, R_{n-1} ≤ k] → 0`. |
| [`CellIntegrals.lean`](Papers/arxiv_2210_08426/CellIntegrals.lean) | Exact telescoping cubic reciprocal sums, harmonic sum upper bounds, and `Uniform(0, 1)` cell integrals `p(i_0, ..., i_k)` via iterated `MeasureTheory.lmarginal` integration. |
| [`NestedChainSums.lean`](Papers/arxiv_2210_08426/NestedChainSums.lean) | Decreasing chain finsets (`chainFinset`), nested chain sums (`nestedChainSum`), iterative algebraic reduction (`nestedChainSum_reduction`), harmonic-logarithmic chain bounds, and limit `nestedChainSum (n - 1) k k → 1 / 2^{k+1}`. |
| [`GeometricLimit.lean`](Papers/arxiv_2210_08426/GeometricLimit.lean) | Exact finite-`n` formulas for `k = 0` and `k = 1`, general `k ≥ 1` cell probability decomposition, main `Geometric(1/2)` convergence theorem (`P[B_n = k] → 1 / 2^{k+1}` and setwise convergence to `geometricMeasure (1/2)`), concrete i.i.d. `Uniform(0, 1)` joint witness, and compiling formalization notes disproofs. |

## Source-to-Lean Correspondence

| Source item (`Manuscript.tex`, lines 1–344) | Module | Lean declaration(s) (`Papers.arxiv_2210_08426.*`) |
|:--- |:--- |:--- |
| Abstract & Section 1 (lines 22–60): Pareto partial order, `\mathcal{R}_n`, `R_n`, support `{1, ..., n+1}`, `(n, X_n) ∈ \mathcal{R}_n`, `\mathcal{R}_n \setminus \{(n, X_n)\} ⊂ \mathcal{R}_{n-1}`, `\mathcal{B}_n`, `B_n`, reversed-sequence record correspondence | `ParetoRecords.lean`, `UniformReduction.lean` | `paretoCurrentRecords`, `paretoRecordIndices`, `paretoRecordCount`, `paretoBrokenRecords`, `paretoBrokenCount`, `paretoRecordCount_pos`, `paretoRecordCount_le`, `exists_seq_paretoRecordCount_eq`, `last_mem_paretoCurrentRecords`, `paretoCurrentRecords_erase_subset`, `paretoRecordCount_add_paretoBrokenCount`, `mem_paretoRecordIndices_iff_isStrictRecord_rev`, `paretoRecordCount_eq_sum_recordIndicator_rev`, `probReal_paretoRecordCount_mem_Icc_eq_one`, `probReal_paretoRecordCount_eq_pos` |
| Main Theorem (lines 30–33, 72–76): `P[B_n = k] → 1 / 2^{k+1}` for all `k = 0, 1, 2, ...` | `GeometricLimit.lean` | `tendsto_probReal_paretoBrokenCount_eq`, `tendsto_probReal_paretoBrokenCount_eq_of_continuous_cdf`, `tendsto_probReal_paretoBrokenCount_eq_geometricMeasure`, `tendsto_probReal_paretoBrokenCount_mem_geometricMeasure`, `uniformInfinitePi_satisfies_paretoHypotheses` |
| Preliminaries (line 82): continuous distribution, almost-sure no-ties, and WLOG `Uniform(0, 1)` reduction | `UniformReduction.lean` | `continuous_cdf_iff_nullSingletonClass`, `ae_forall_ne_of_iIndepFun_noAtoms`, `hasLaw_prefix_cdf_comp_pi_uniformMeasure`, `ae_lt_iff_cdf_comp_lt`, `probReal_paretoBrokenCount_recordCount_mem_eq_pi_uniform`, `probReal_paretoBrokenCount_eq_pi_uniform` |
| Preliminaries (lines 83–91): reverse-ordered record indices `I_0^{(n-1)}, ..., I_{r-1}^{(n-1)}` and gap domination | `ParetoRecords.lean` | `paretoRevIndices`, `paretoRevIndex`, `paretoRevIndex_zero`, `paretoRevIndex_strictAnti`, `paretoRevIndex_value_strictMono`, `paretoRevIndex_gap_lt_of_injOn`, `lt_paretoRevIndex_last_of_injOn` |
| Proof of Theorem, `k = 0` (line 103): `{B_n = 0} = {X_n < X_{n-1}}` and `P[B_n = 0] = 1/2` | `CellDecompositions.lean`, `GeometricLimit.lean` | `paretoBrokenCount_eq_zero_iff`, `probReal_paretoBrokenCount_eq_zero`, `tendsto_probReal_paretoBrokenCount_eq_zero` |
| Proof of Theorem, `k = 1` (lines 105–164): `P[B_n = 1, R_{n-1} = 1] = 1/(n(n+1))`, `k = 1` cell integrals, telescoping cubic sum, and exact `P[B_n = 1]` formula (see `## Formalization Notes` #2) | `CellDecompositions.lean`, `CellIntegrals.lean`, `GeometricLimit.lean` | `paretoBrokenCount_eq_one_and_recordCount_eq_one_iff`, `paretoBrokenCount_eq_one_and_two_le_recordCount_iff`, `measureReal_uniform_orderStat_top_two`, `measureReal_uniform_cellEvent_one`, `sum_Icc_one_cubicRecip`, `inv_mul_add_sum_range_cubicRecip`, `probReal_paretoBrokenCount_eq_one_and_recordCount_eq_one`, `probReal_paretoBrokenCount_eq_one_and_two_le_recordCount`, `probReal_paretoBrokenCount_eq_one`, `tendsto_probReal_paretoBrokenCount_eq_one` |
| Proof of Theorem, general `k` (lines 166–174): split on `R_{n-1} ≤ k`, law of `R_n`, and `P[B_n = k, R_{n-1} ≤ k] → 0` (see `## Formalization Notes` #3) | `UniformReduction.lean` | `identDistrib_paretoRecordCount_sum_recordIndicator`, `integral_paretoRecordCount`, `variance_paretoRecordCount`, `variance_paretoRecordCount_le`, `tendstoInMeasure_paretoRecordCount_div_log`, `tendsto_probReal_paretoRecordCount_le`, `tendsto_probReal_paretoBrokenCount_and_recordCount_le` |
| Proof of Theorem, general `k` (lines 175–256, cell-sum and cell-probability equations): cell events, `p(i_0, ..., i_k)` integral, and sum representation (see [Formalization Notes](#formalization-notes) #4) | `CellDecompositions.lean`, `CellIntegrals.lean`, `GeometricLimit.lean` | `paretoIndexChains`, `paretoCellEvent`, `paretoCellEvent_inj_on_chains`, `paretoBrokenCount_eq_and_recordCount_ge_iff`, `measureReal_uniform_cellEvent`, `probReal_paretoBrokenCount_eq_and_recordCount_ge` |
| Proof of Theorem, general `k` (lines 257–340, iterated chain-sum reduction and remainder bound): chain sum reduction, harmonic bound, and `1 / 2^{k+1}` limit (see [Formalization Notes](#formalization-notes) #5–#7) | `CellIntegrals.lean`, `NestedChainSums.lean`, `GeometricLimit.lean` | `chainFinset`, `nestedChainSum`, `sum_Icc_cubicRecip`, `nestedChainSum_reduction`, `sum_Icc_inv_le_one_add_log`, `sum_chainFinset_inv_prod_nonneg`, `sum_chainFinset_inv_prod_le`, `tendsto_nestedChainSum`, `probReal_paretoBrokenCount_eq_add_nestedChainSum`, `tendsto_probReal_paretoBrokenCount_eq` |
