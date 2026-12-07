# Adapting Zeroth Order Algorithms for Comparison-Based Optimization (`arXiv:2210.05824`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of Isha Slavin and Daniel McKenzie,
*Adapting Zeroth Order Algorithms for Comparison-Based Optimization* (`arXiv:2210.05824`).

## Formalization Notes

Formalization notes for Isha Slavin and Daniel McKenzie, *Adapting Zeroth Order Algorithms for
Comparison-Based Optimization* (`arXiv:2210.05824`, `main.tex`).

### 1. Codomain of the Deterministic Comparison Oracle on Ties
- **Source location**: `main.tex`, Section 1, Definition 1 (*Comparison Oracle*, lines 96–101) vs.
  Section 3, Algorithm 4 (*Oracle Utility*, lines 396–410).
- **Note**: Definition 1 specifies the codomain of $\mathcal{C}_f$ as $\{-1, +1\}$ with
  $\mathcal{C}_f(x, y) = \mathrm{sign}(f(y) - f(x))$. Whenever $f(x) = f(y)$ (in particular, along
  the diagonal $x = y$ for every objective $f$), $\mathrm{sign}(f(y) - f(x)) = 0 \notin \{-1, +1\}$.
  Algorithm 4 explicitly returns `0` in its `else` branch, and Algorithm 2 (`CompMin`, line 237)
  relies on an `else` branch for ties.
- **Counterexamples**: `Papers.arxiv_2210_05824.real_sign_diag_notMem_neg_one_one`,
  `Papers.arxiv_2210_05824.comparisonOracle_diag_notMem_neg_one_one`, and
  `Papers.arxiv_2210_05824.not_isStrictComparisonOracle_comparisonOracle` in
  `Papers/arxiv_2210_05824/Oracles.lean`.
- **Formalized statement**: `Papers.arxiv_2210_05824.comparisonOracle` models Algorithm 4
  directly with codomain $\{-1, 0, 1\}$, and `Papers.arxiv_2210_05824.IsStrictComparisonOracle`
  separately captures arbitrary tie-breaking into $\{-1, 1\}$.

### 2. Tie Probability in the Noisy Comparison Oracle
- **Source location**: `main.tex`, Section 1, Definition 2 (*Noisy Comparison Oracle*,
  lines 105–111) vs. Section 3, Algorithm 5 (*Noisy Oracle Utility*, lines 412–438).
- **Note**: Definition 2 specifies $\mathcal{C}_f \colon \mathbb{R}^d \times \mathbb{R}^d \to
  \{-1, +1\}$ with $\mathbb{P}[\mathcal{C}_f(x, y) = \mathrm{sign}(f(y) - f(x))] = p$ for
  $p \in [0.5, 1]$. When $f(x) = f(y)$, Algorithm 5 deterministically outputs $0 \notin \{-1, +1\}$
  in both the $r < p$ and $r \ge p$ branches, matching $\mathrm{sign}(0) = 0$ with probability
  $1 \neq p$ whenever $p < 1$; conversely, any strictly $\{-1, +1\}$-valued oracle matches
  $\mathrm{sign}(0) = 0$ with probability $0 \neq p$.
- **Counterexamples**: `Papers.arxiv_2210_05824.noisyOracleSample_tie_prob_zero_ne`,
  `Papers.arxiv_2210_05824.noisyOracleSample_euclidean_tie_witness` (on
  `EuclideanSpace ℝ (Fin 2)` at $p = 7/10$), and
  `Papers.arxiv_2210_05824.strict_noisy_oracle_tie_prob_zero` in
  `Papers/arxiv_2210_05824/Oracles.lean`.
- **Formalized statement**: `Papers.arxiv_2210_05824.IsNoisyComparisonOracle` uses codomain
  $\{-1, 0, 1\}$ and restricts the probability-$p$ condition to pairs satisfying $f(x) \neq f(y)$,
  matching Algorithm 5 (`isNoisyComparisonOracle_noisyOracleSample`).

### 3. Inner Loop Bound in `CompSort`
- **Source location**: `main.tex`, Section 2, Algorithm 1 (`CompSort`, lines 213–219).
- **Note**: Algorithm 1 specifies outer loop $i = 1, \dots, m - 1$ and 1-indexed inner loop
  $j = 1, \dots, m - i - 2$. For $m = 3$, the inner bound $m - i - 2 \le 0$ executes zero
  comparisons and leaves descending inputs unsorted; for $m \ge 4$, the final entries of the list
  are never compared.
- **Counterexamples**: `Papers.arxiv_2210_05824.compSortLiteralAlg_not_sorted_fin3` and
  `Papers.arxiv_2210_05824.compSortLiteralAlg_euclidean_not_sorted` in
  `Papers/arxiv_2210_05824/CompAlgorithms.lean`.
- **Formalized statement**: `Papers.arxiv_2210_05824.compSortAlg` uses inner pass length
  $m - 1 - i$ (0-indexed, equivalent to 1-indexed $j = 1, \dots, m - i$), which sorts every list
  (`monotone_compSortAlg_run`, `compSortAlg_run_eq_tupleSort`) in $m(m - 1)/2 \le m^2$ oracle
  queries (`compSortAlg_queries`, `compSortAlg_queries_le_sq`).

### 4. Global Gradient Sparsity of `MaxK` at Coordinate Ties
- **Source location**: `main.tex`, Section 4, Definition 4 (`MaxK`, lines 454–461) and
  Equation (1) (lines 485–487).
- **Note**: The text writes $\|\nabla f(x)\|_0 := |\{i : \nabla_i f(x) \neq 0\}| \le 20$ for
  all $x \in \mathbb{R}^n$ in reference to `MaxK`. At coordinate tie points such as the all-ones
  vector $x_{\mathbf{1}} = (1, \dots, 1) \in \mathbb{R}^{200}$ (and for any $0 < k < n$), neither
  the coordinate-sorted `maxKLiteral` nor the magnitude-sorted `maxKAbs` is differentiable, because
  the right and left directional derivatives along $e_0$ are $2$ and $0$ respectively.
- **Counterexamples**: `Papers.arxiv_2210_05824.not_differentiableAt_maxKLiteral_ones`,
  `Papers.arxiv_2210_05824.not_differentiableAt_maxKAbs_ones`, and
  `Papers.arxiv_2210_05824.not_differentiableAt_paperMaxK_ones` in
  `Papers/arxiv_2210_05824/TestProblems.lean`.
- **Formalized statement**: `Papers.arxiv_2210_05824.l0Norm_gradient_maxKLiteral_le_of_strictGap`,
  `Papers.arxiv_2210_05824.l0Norm_gradient_paperMaxK_le_of_strictGap`, and
  `Papers.arxiv_2210_05824.l0Norm_gradient_maxKAbs_le_of_strictGap` prove differentiability and
  $\|\nabla f(x)\|_0 \le k$ ($20$ for $n = 200, k = 20$) on the open dense locus where the $k$-th
  and $(k+1)$-th sorted entries are strictly separated. For `SparseQuadratic` (Definition 3),
  global gradient sparsity holds everywhere (`l0Norm_gradient_sparseQuadratic_le`).

### 5. Rademacher Sampling Formula
- **Source location**: `main.tex`, Appendix A, Algorithm 10 (*Random Sampling Directions Cont'd.*,
  lines 903, 909).
- **Note**: The pseudocode computes $s_k = 2 \cdot \mathrm{round}([d_1, \dots, d_y]) + 1$ for
  $d_i \in [0, 1)$. Because $\mathrm{round}(d_i) \in \{0, 1\}$, every entry lies in $\{1, 3\}$ and
  can never take the Rademacher value $-1$.
- **Counterexample**: `Papers.arxiv_2210_05824.rademacherBuggyCoord_mem_and_ne_neg_one` in
  `Papers/arxiv_2210_05824/TestProblems.lean`.
- **Formalized statement**: `Papers.arxiv_2210_05824.rademacherRepairedCoord_mem` verifies
  $2 \cdot \mathrm{round}(d) - 1 \in \{-1, 1\}$, and
  `Papers.arxiv_2210_05824.rademacherDirectionMeasure` models the scaled Rademacher direction
  distribution directly via `TauCeti.Probability.rademacherMeasure`.

### Formalization Notes on Pseudocode Conventions
- In Algorithm 8 (`CMA-ES`, line 806), `CompSort(x_1, ..., x_n)` writes `x_n` instead of
  `x_\lambda`; `Papers/arxiv_2210_05824/CMAES.lean` sorts the $\lambda$-element candidate family
  matching line 804.
- In Algorithm 7 (`GLD`), line 764 writes $\mathcal{K} = \log(\mathcal{R}/r)$
  while line 768 halves radii as $r_k = 2^{-k} \mathcal{R}$, and line 772 abbreviates
  $\mathrm{CompMin}(x_t, x_t + v_k)$; `Papers/arxiv_2210_05824/DirectSearch.lean` uses
  `gldNumScales R r = Nat.ceil (Real.logb 2 (R / r))` and passes all $K + 2$ candidates
  $(x_t, x_t + v_0, \dots, x_t + v_K)$ to `CompMin`.
- Definition 4 (`MaxK`, line 455) sorts by coordinate value $x_{\pi(1)} \ge x_{\pi(2)} \ge \dots$;
  both the literal coordinate-sorted version (`maxKLiteral`) and the magnitude-sorted variant
  (`maxKAbs`) are formalized in `Papers/arxiv_2210_05824/TestProblems.lean`.

## Source & Attribution

- **Title**: Adapting Zeroth Order Algorithms for Comparison-Based Optimization
- **Authors**: Isha Slavin (New York University) and Daniel McKenzie (Colorado School of Mines,
  project advisor)
- **Copyright**: Copyright © 2022 the authors, retained under the license below.
- **Source**: [https://arxiv.org/abs/2210.05824](https://arxiv.org/abs/2210.05824)
  (`arXiv:2210.05824v2`, submitted 2022-10-11, revised 2023-03-23; formalized from `main.tex`).
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0),
  [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/)
  (legal code:
  [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Disclaimer of Warranties**: The source work and this adaptation are provided without
  warranties, as stated in Section 5 of CC BY 4.0
  ([https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: The Lean 4 formalization modules in
  `Papers/arxiv_2210_05824/` and `Papers/arxiv_2210_05824.lean`, together with this `README.md`,
  are an AI-generated formalization adapted from the source preprint, translating
  and formalizing its mathematical definitions, algorithms, statements, and proofs in Lean 4. No
  endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Mathematical coverage**: Formalizes all mathematical definitions, comparison-oracle constructions,
  the Comparison-Only ZOO-to-CBO compilation and query-complexity theorem, monotone invariance vs.
  `RSGF` separation, the Nelder–Mead quadratic query bound (including asymptotic $\mathcal{O}(n^2)$
  growth), the four random direction sampling measures, the synthetic benchmark objectives
  (`SparseQuadratic`, `MaxK`, `NonSparseQuadratic`) and gradient-sparsity analysis, the PyCUTEst
  problem-dimension table, Dolan–Moré performance-profile properties, relative function/gradient
  success criteria, and the concrete CBO algorithms (`STP`, `GLD`, `CMA-ES`), all strictly scoped
  inside `namespace Papers.arxiv_2210_05824`.
- **Empirical & unused template note**: Empirical PyCUTEst numerical experiments, plots, and
  hyperparameter tuning heatmaps in Sections 4–6, as well as the unused template file
  `siuro_article.tex`, are outside the scope of formal theorem
  proving.
- **Formalization notes**: Five statement and pseudocode discrepancies in `main.tex` are documented with
  machine-checked Lean counterexamples and adjusted formulations in [Formalization Notes](#formalization-notes).

## Module Structure & Source Mapping

| Source location (`main.tex`) | Mathematical content | Lean module |
|:--- |:--- |:--- |
| Section 1 (Definitions 1–2) & Section 3 (Algorithms 4–5) | Deterministic (`comparisonOracle`) & uniform `[0, 1)` noisy comparison oracles (`noisyOracleSample`, `IsNoisyComparisonOracle`) | [`Oracles.lean`](Papers/arxiv_2210_05824/Oracles.lean) |
| Section 2 (Property 1, Algorithms 1–2, Theorem 1, Remark 1, `RSGF`) | `compMinAlg`, `compSortAlg`, `ComparisonOnlyIter`, query-complexity bounds, monotone invariance, `RSGF` non-invariance, Nelder–Mead bound | [`CompAlgorithms.lean`](Papers/arxiv_2210_05824/CompAlgorithms.lean) |
| Section 4 (Definitions 3–5, Equation (1), Table 1, perf. profiles) & Appendix A (Algorithms 9–10) | Sampling probability measures (`basis`, `gaussian`, `sphere`, `rademacher`), objective gradients & $\ell_0$-sparsity, `CBOSolver`, success criteria & `MonotoneEquation.perfProfile` | [`TestProblems.lean`](Papers/arxiv_2210_05824/TestProblems.lean) |
| Section 2 (Algorithm 3) & Appendix A (Algorithms 6–7) | `STP` & `GLD` trajectories, query counts, descent on `L`-smooth & quadratic objectives, binary-search scale bounds | [`DirectSearch.lean`](Papers/arxiv_2210_05824/DirectSearch.lean) |
| Appendix A (Algorithm 8) | `CMA-ES` Gaussian sampling, recombination, step-size & covariance updates, query complexity, symmetry / PSD preservation | [`CMAES.lean`](Papers/arxiv_2210_05824/CMAES.lean) |
| Root paper umbrella | Re-exports all five modules | [`../arxiv_2210_05824.lean`](Papers/arxiv_2210_05824/) |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake env .lake/build/bin/module-system Papers.arxiv_2210_05824
```
