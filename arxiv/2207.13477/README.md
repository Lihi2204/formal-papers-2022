# An Improved Bound on Legendre Approximation (`arXiv:2207.13477v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All references below are to the compiled LaTeX source `Arxive-HS.tex` (`arXiv:2207.13477v1`).

### 1. Index Range and Strict Inequality in Pointwise Bounds for $\mathcal{L}_n(x)$ (Eqs. (23), (25), lines 322–333)

- **Source statement**: Lines 322–333 state for $n \ge 1$ and $-1 \le x \le 1$ that
  $$|L_{n-1}(x) - L_{n+1}(x)| < \frac{2\mathbf{A}(1 - x^2)^{1/4}}{\sqrt{n + 1/3}}, \qquad |\mathcal{L}_n(x)| < \frac{\mathbf{A}(1 - x^2)^{1/4}}{(n + 1/2)\sqrt{n + 1/3}}.$$
- **Note**:
  1. At $x = \pm 1$, both sides vanish ($0 < 0$ is false), so strict inequality holds on the open interval $x \in (-1, 1)$ and non-strict inequality holds on the closed interval $x \in [-1, 1]$.
  2. At $n = 1$, $L_0(x) - L_2(x) = 1 - \frac{1}{2}(3x^2 - 1) = \frac{3}{2}(1 - x^2)$, so at $x = 0$ one has $|L_0(0) - L_2(0)| = \frac{3}{2} \approx 1.500 > \frac{2\mathbf{A}}{\sqrt{4/3}} = \sqrt{3}\mathbf{A} \approx 1.429$ and $|\mathcal{L}_1(0)| = \frac{1}{2} = 0.500 > \frac{\mathbf{A}}{\frac{3}{2}\sqrt{4/3}} = \frac{\mathbf{A}}{\sqrt{3}} \approx 0.4763$. Thus Eqs. (23) and (25) require $n \ge 2$ (as in Antonov, Kholshevnikov, and Shaidulin, *Vestnik St. Petersb. Univ. Math.* 43 (2010), eq. (27)).
- **Formalization & boundary witness**:
  - `abs_legendreCurl_lt` (`AuxiliaryBounds.lean`) proves the strict inequality for $n \ge 2$ and $x \in (-1, 1)$.
  - `abs_legendreCurl_le` (`AuxiliaryBounds.lean`) proves the non-strict inequality for $n \ge 2$ and $x \in [-1, 1]$.
  - `not_abs_legendreCurl_le_one_at_zero` (`AuxiliaryBounds.lean`) proves $\neg\bigl(|\mathcal{L}_1(0)| \le \frac{\mathbf{A}}{(1 + 1/2)\sqrt{1 + 1/3}}\bigr)$.

### 2. Degree Condition $n \ge r + 2$ and Strict Inequality Condition $U_r > 0$ in Theorem 1 (Eq. (26), lines 335–341)

- **Source statement**: Theorem 1 states that for all $n \ge r$,
  $$|a_n| < \frac{\mathbf{A}(n + 1/2)U_r}{\sqrt{n - r + 1/3}\prod_{j=1}^{r+1}(n - r + 2j - 3/2)}.$$
- **Note**:
  1. For $f = L_r$ (the $r$-th Legendre polynomial), $a_r(L_r) = 1$ while $L_r^{(r+1)} \equiv 0$, so $U_r = 0$ and the inequality $1 < 0$ (or $1 \le 0$) fails at $n = r$.
  2. When $r \ge 1$ and $n = r + 1$, the binary tree expansion in Lemma 1 (valid for $1 \le r \le n - 1$, i.e., $n \ge r + 1$) includes the leftmost leaf $\mathcal{L}_{n - r} = \mathcal{L}_1$, where Eq. (25) fails at $n - r = 1$ (see Item 1 above). Requiring $n \ge r + 2$ ensures every leaf index $n + \text{shift} \ge n - r \ge 2$.
  3. When $U_r = 0$ (e.g., $f$ is a polynomial of degree $\le r$), $a_n = 0$ for all $n \ge r + 1$, so non-strict inequality $|a_n| \le \gamma_{n, r} U_r$ holds for all $U_r \ge 0$, while strict inequality $|a_n| < \gamma_{n, r} U_r$ holds whenever $U_r > 0$.
- **Formalization & boundary witness**:
  - `abs_legendreCoeffIcc_le_antonov_variationBound` and `abs_legendreCoeffIcc_le_antonov_integral_deriv` (`CoefficientBounds.lean`) prove the non-strict bound for $n \ge r + 2$.
  - `abs_legendreCoeffIcc_lt_antonov_variationBound` and `abs_legendreCoeffIcc_lt_antonov_integral_deriv` (`CoefficientBounds.lean`) prove the strict bound for $n \ge r + 2$ under $U_r > 0$.
  - `not_abs_legendreCoeffIcc_le_at_eq` (`CoefficientBounds.lean`) proves that the bound fails at $n = r$ for $f = L_r$.

### 3. Degree Condition $n \ge r + 1$ in Theorem 3 (lines 496–501)

- **Source statement**: Theorem 3 states that for all $n \ge r$,
  $$|a_n| \le \frac{U_r(n + 1/2)\Gamma((n - r)/2)}{2^r\sqrt{\pi}(n + r + 1)\Gamma((n + r + 1)/2)}.$$
- **Note**: At $n = r$, the numerator evaluates $\Gamma(0)$, and for $f = L_r$ one has $|a_r(L_r)| = 1 > 0 = U_r(L_r)$. For $n \ge r + 1$, every leaf index satisfies $n + \text{shift} \ge n - r \ge 1$, where Durand's bound (Eq. (39)) holds without singularity.
- **Formalization & boundary witness**:
  - `abs_legendreCoeffIcc_le_durand_variationBound` and `abs_legendreCoeffIcc_le_durand_integral_deriv` (`CoefficientBounds.lean`) prove Theorem 3 for $n \ge r + 1$.
  - `not_abs_legendreCoeffIcc_le_durand_at_eq` (`CoefficientBounds.lean`) proves that the bound fails at $n = r$ for $f = L_r$.

### 4. Total Variation Formulation in Example 1 (lines 552–564)

- **Source statement**: For $f_j(x) = \frac{1}{j!}(x - t)^{j-1}|x - t|$ ($j \ge 2$, $-1 < t < 1$), lines 554–562 write $f_j^{(j)}(x) = 2H(x - t) - 1$ and $f_j^{(j+1)}(x) = 2\delta(x - t)$ in the sense of distributions, evaluating $U_j = \int_{-1}^1 2\delta(x - t)\,dx = 2$.
- **Formalization note**: Since $f_j^{(j)}$ has a jump of height $2$ at $x = t$, it is a function of bounded variation on $[-1, 1]$ rather than a classical pointwise-differentiable function at $t$; its total variation on $[-1, 1]$ equals $2$, and the bounded-variation form of Theorem 2 (`abs_sub_legendreProjIcc_le_antonov_variationBound`) applies directly without distributional machinery.
- **Formalization**: `variationBound_iteratedDeriv_piecewisePowerEx` and `abs_sub_legendreProjIcc_piecewisePowerEx_le` (`ComparisonExamples.lean`) prove $V_{[-1, 1]}(f_j^{(j)}) = 2$ and $|f_j(x) - (S_N f_j)(x)| \le 2\beta_{N, j}$ for all $j \ge 2$, $N \ge j + 1$, $t \in (-1, 1)$, and $x \in [-1, 1]$.

## Source & Attribution

- **Title**: *An improved bound on Legendre approximation*
- **Authors**: Mehdi Hamzehnejad, Mohammad Mehdi Hosseini, Abbas Salemi
- **Copyright**: Copyright © 2022 the authors, retained under Creative Commons Attribution 4.0 International (CC BY 4.0)
- **Source**: <https://arxiv.org/abs/2207.13477> (`arXiv:2207.13477v1`, posted 2022-07-27)
- **Source Paper License**: Creative Commons Attribution 4.0 International (<https://creativecommons.org/licenses/by/4.0/>, legal code at <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind under Section 5 of CC BY 4.0 (<https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Modifications / Adaptation Notice**: This Lean 4 formalization and accompanying documentation (`Papers/arxiv_2207_13477.lean`, `Papers/arxiv_2207_13477/*.lean`, and `Papers/arxiv_2207_13477/README.md`) are an AI-generated adapted work translating the mathematical definitions, lemmas, theorems, numerical tables, and examples of `arXiv:2207.13477v1` into Lean 4. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all definitions, lemmas, main theorems, analytical comparisons, tabulated inequalities, and worked examples of `arXiv:2207.13477v1` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Legendre Polynomials, Coefficients & Projections**: Stated directly on canonical shared types: `Polynomial.legendre n : ℝ[X]` (`PaperLib.Analysis.SpecialFunctions.SphericalHarmonics.Legendre`), `Approximation.legendreCoeffIcc f n : ℝ` and `Approximation.legendreProjIcc N f : ℝ[X]` (`PaperLib.NumericalAnalysis.Approximation.HpProjector`), `AbsolutelyContinuousOnInterval`, and `BoundedVariationOn`.
- **External Literature Prerequisites**: Both external estimates used in the paper—the Antonov–Kholshevnikov–Shaidulin (2010) bound on $|L_{n-1}(x) - L_{n+1}(x)|$ (`PaperLib.Analysis.OrthogonalPolynomials.LegendreDerivBounds`) and Durand's (1975) Gegenbauer bound (`PaperLib.Analysis.OrthogonalPolynomials.GegenbauerDurand`)—are imported directly and proved under standard Lean axioms.
- **Boundary & Distributional Refinements**: Four minor boundary/distributional discrepancies in the source text (strict inequality at endpoints/zero variation, $n \ge r + 2$ vs. $n \ge r$ in Theorem 1, $n \ge r + 1$ vs. $n \ge r$ in Theorem 3, and total variation $V_{[-1, 1]}(f_j^{(j)}) = 2$ for the Heaviside jump in Example 1) are documented with compiling Lean 4 boundary witnesses in `## Formalization Notes`.

## Module Overview & Source Correspondence

| Module | Source Reference (`Arxive-HS.tex`) | Key Declarations (`namespace Papers.arxiv_2207_13477`) |
|:--- |:--- |:--- |
| [`Papers/arxiv_2207_13477.lean`](Papers/arxiv_2207_13477/) | Root export | Publicly exports all five formalization modules |
| [`DerivativeExpansion.lean`](Papers/arxiv_2207_13477/DerivativeExpansion.lean) | Eqs. (6)–(8), (10)–(11); Lemmas 1 (Eq. (9)), 2 (Eq. (15)), 3 (Eq. (20)), 5 | `legendreCurl`, `derivative_legendreCurl`, `legendreCurl_eq_deriv_diff`, `curlTreePoly`, `legendreCurl_eq_iterate_derivative_curlTreePoly`, `treeSum`, `treeSum_succ`, `treeSum_eq`, `gammaTreeSum`, `gammaTreeSum_eq` |
| [`AuxiliaryBounds.lean`](Papers/arxiv_2207_13477/AuxiliaryBounds.lean) | Eqs. (23)–(25), Lemma 4 (Eq. (36)), Eqs. (38)–(39), BV integration by parts | `abs_legendreCurl_lt`, `abs_legendreCurl_le`, `not_abs_legendreCurl_le_one_at_zero`, `derivative_legendre_eq_gegenbauerPoly`, `abs_legendreCurl_le_gamma`, `variationBound`, `abs_integral_mul_deriv_le_variationBound`, `legendreCoeffIcc_eq_integral_iteratedDeriv` |
| [`CoefficientBounds.lean`](Papers/arxiv_2207_13477/CoefficientBounds.lean) | Theorem 1 (Eq. (26)), Theorem 3, Eq. (35) | `legendreCoeffAntonovFactor`, `abs_legendreCoeffIcc_le_antonov_variationBound`, `abs_legendreCoeffIcc_lt_antonov_variationBound`, `not_abs_legendreCoeffIcc_le_at_eq`, `legendreCoeffDurandFactor`, `abs_legendreCoeffIcc_le_durand_variationBound`, `not_abs_legendreCoeffIcc_le_durand_at_eq` |
| [`SeriesBounds.lean`](Papers/arxiv_2207_13477/SeriesBounds.lean) | Theorem 2 (Eq. (32)), series expansion (Eq. (1)) | `legendreSeriesAntonovFactor`, `legendreCoeffAntonovFactor_le_sub`, `tendsto_legendreSeriesAntonovFactor_atTop`, `hasSum_legendreCoeffIcc_mul_legendre`, `abs_sub_legendreProjIcc_le_antonov_variationBound`, `abs_sub_legendreProjIcc_le_antonov_integral_deriv` |
| [`ComparisonExamples.lean`](Papers/arxiv_2207_13477/ComparisonExamples.lean) | Remark 1 (Eq. (40)), Table 1, Eq. (41), Table 2, Example 1 | `legendreCoeffWangFactor`, `legendreCoeffAntonovFactor_lt_wangFactor_of_sub_le_four`, `table1_comparison_pairs`, `legendreSeriesWangFactor`, `table2_comparison_pairs`, `piecewisePowerEx`, `variationBound_iteratedDeriv_piecewisePowerEx`, `abs_sub_legendreProjIcc_piecewisePowerEx_le` |
