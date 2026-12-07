# A Quadratic Harmonic Approximation (`arXiv:2204.09226`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Mark B. Villarino, *A Quadratic Harmonic Approximation* (`arXiv:2204.09226` / `arXiv:2204.09226v1`, 2022-04-20).

## Formalization Notes

The main theorem of Mark B. Villarino, *A Quadratic Harmonic Approximation* (`arXiv:2204.09226` / `arXiv:2204.09226v1`, `main.tex`, Theorem 1, lines 129–137), holds unconditionally as stated for every positive integer $n \ge 1$. Below we record four minor typographical and boundary discrepancies in intermediate displays of `arXiv:2204.09226v1`, together with formal counterexamples on the paper's canonical carriers and the corresponding amended statements.

---

### 1. Summation Lower Limit in Equation (5) and in the Definition of $\varepsilon_n$, and Integral-Test Indexing

- **Source location**: `main.tex` (`arXiv:2204.09226v1`), Section 2, lines 268–285 (Equation (5), line 282) and lines 300–302 (displayed definition of $\varepsilon_n$, line 301).
- **Note**:
  1. Earlier on line 231, the paper establishes $H_n = \ln n + \gamma + \frac{1}{2n} - \sum_{p=n}^\infty \sigma_p$, where the sliver-area series starts at $p = n$. In Equation (5) (line 282) and in the displayed definition of $\varepsilon_n$ (line 301), the series is written typographically as $\sum_{n=1}^\infty \sigma_n$, reusing the free integer $n$ as a dummy index starting at $1$. Taken literally as the unshifted constant $\sum_{k=1}^\infty \sigma_k = \gamma - \frac{1}{2} \approx 0.0772$, we have $\sum_{k=1}^\infty \sigma_k > \frac{1}{48} \ge \frac{1}{12n^2}$ for every integer $n \ge 2$, so the upper bound $\sum_{k=1}^\infty \sigma_k < \frac{1}{12n^2}$ in Equation (5) and the positivity $0 < \frac{1}{12n^2} - \sum_{k=1}^\infty \sigma_k$ in Equation (6) do not hold for $n \ge 2$.
  2. In lines 268–285, applying the integral-test remainder inequality $\int_{n+1}^\infty f(x)\,\mathrm{d}x < R_n < \int_n^\infty f(x)\,\mathrm{d}x$ for $R_n = \sum_{p=n+1}^\infty f(p)$ to Equation (4) ($\frac{1}{6p^3} - \frac{1}{4p^4} < \sigma_p < \frac{1}{6p^3}$) directly bounds the *shifted* remainder $\sum_{p=n+1}^\infty \sigma_p$, whereas for the full tail starting at $p = n$ the comparison series satisfies $\sum_{p=n}^\infty \frac{1}{6p^3} > \int_n^\infty \frac{1}{6x^3}\,\mathrm{d}x = \frac{1}{12n^2}$ for every $n \ge 1$.
- **Lean counterexamples**:
  - `Papers.arxiv_2204_09226.not_tsum_sliverArea_succ_lt_one_div_twelve_sq` and `Papers.arxiv_2204_09226.not_pos_literal_quadraticError` (`QuadraticApproximation.lean`): refute $\sum_{k=1}^\infty \sigma_k < \frac{1}{12n^2}$ and $0 < \frac{1}{12n^2} - \sum_{k=1}^\infty \sigma_k$ for all integers $n \ge 2$.
  - `Papers.arxiv_2204_09226.one_div_twelve_sq_lt_tsum_one_div_six_cube_add` (`SeriesEstimates.lean`): proves $\frac{1}{12n^2} < \sum_{k=0}^\infty \frac{1}{6(n + k)^3}$ for all integers $n \ge 1$.
- **Amended statements**:
  - `Papers.arxiv_2204_09226.sliverTail_succ_bounds` (`QuadraticApproximation.lean`) proves the integral-test enclosure on the shifted remainder $\sum_{p=n+1}^\infty \sigma_p$ for all $n \ge 1$.
  - Combining the lower bound $\sum_{p=n}^\infty \sigma_p > \sum_{p=n+1}^\infty \sigma_p$ with the sharper termwise telescoping bound $\sigma_p < \frac{1}{12p^2} - \frac{1}{12(p + 1)^2}$ (`Papers.arxiv_2204_09226.sliverArea_lt_quadratic_telescoping`) establishes the intended full-tail enclosure
    $$\frac{1}{12(n + 1)^2} - \frac{1}{12n^3} < \sum_{p=n}^\infty \sigma_p < \frac{1}{12n^2}$$
    (`Papers.arxiv_2204_09226.sliverTail_bounds` and `Papers.arxiv_2204_09226.tsum_sliverArea_subtype_bounds`) and $\varepsilon_n := \frac{1}{12n^2} - \sum_{p=n}^\infty \sigma_p \in \bigl(0, \frac{1}{4n^3}\bigr)$ (`Papers.arxiv_2204_09226.quadraticError_bounds`) for all $n \ge 1$.

---

### 2. Convergence Domain ($n \ge 2$ vs. $n = 1$) of Intermediate Power Series in $1 / n$ and Bracketed Signs for $\ln(1 + 1 / n)$

- **Source location**: `main.tex` (`arXiv:2204.09226v1`), Section 2, lines 242–250 and lines 288–299.
- **Note**:
  1. On lines 243–244, the intermediate bracket subtracted for $\ln(1 + 1 / n)$ is printed as $\frac{1}{n} + \frac{1}{2n^2} - \frac{1}{3n^3} + \frac{1}{4n^4} \mp \cdots$, with flipped signs from the quadratic term onward (for $n \ge 2$, that bracketed series sums to $\frac{2}{n} - \ln(1 + 1 / n)$ rather than $\ln(1 + 1 / n)$); line 246 then uses the standard Maclaurin signs $\ln(1 + 1 / n) = \frac{1}{n} - \frac{1}{2n^2} + \frac{1}{3n^3} - \frac{1}{4n^4} \pm \cdots$ to cancel the $\frac{1}{2n^2}$ term.
  2. On lines 246–250 and lines 288–299, the alternating series $\sum_{k=3}^\infty (-1)^{k-1}\bigl(\frac{1}{2} - \frac{1}{k}\bigr)\frac{1}{n^k}$ for $\sigma_n$ and $\sum_{k=4}^\infty (-1)^k \frac{k - 1}{12n^k}$ for the tail of $\frac{1}{12(n + 1)^2} - \frac{1}{12n^3}$ are stated to have unsigned terms decreasing monotonically to zero. That property holds for all integers $n \ge 2$, whereas at the boundary integer $n = 1$ (which belongs to the domain $n \ge 1$ of Theorem 1) the unsigned terms $\frac{1}{2} - \frac{1}{k} \to \frac{1}{2}$ and $\frac{k - 1}{12} \to +\infty$ are strictly increasing and both series diverge even in ordered partial sums.
- **Lean counterexamples** (`SeriesEstimates.lean`):
  - `Papers.arxiv_2204_09226.hasSum_literalLogBracketTerm` and `Papers.arxiv_2204_09226.tsum_literalLogBracketTerm_ne_log`: show that the literal bracketed series on lines 243–244 evaluates to $\frac{2}{n} - \ln(1 + 1 / n) \ne \ln(1 + 1 / n)$ for all $n \ge 2$.
  - `Papers.arxiv_2204_09226.strictMono_sliverSeriesTerm_one`, `Papers.arxiv_2204_09226.tendsto_sliverSeriesTerm_one`, `Papers.arxiv_2204_09226.not_exists_tendsto_sum_alternating_sliverSeriesTerm_one`, and `Papers.arxiv_2204_09226.not_summable_alternating_sliverSeriesTerm_one`: verify that at $n = 1$ the unsigned sliver series terms strictly increase to $\frac{1}{2}$ and the alternating series diverges.
  - `Papers.arxiv_2204_09226.not_exists_tendsto_sum_alternating_binomialTailTerm_one` and `Papers.arxiv_2204_09226.not_summable_alternating_binomialTailTerm_one`: verify divergence of the binomial tail series at $n = 1$.
- **Amended statements**:
  - For all integers $n \ge 2$, the alternating series expansions and Leibniz error-estimate derivations hold as stated (`Papers.arxiv_2204_09226.hasSum_alternating_sliverSeriesTerm_sliverArea`, `Papers.arxiv_2204_09226.sliverArea_bounds_of_two_le_via_leibniz`, `Papers.arxiv_2204_09226.hasSum_alternating_binomialTailTerm`, and `Papers.arxiv_2204_09226.quadraticError_lt_of_two_le_via_binomial`).
  - For all integers $n \ge 1$ (including $n = 1$), both target inequalities — Equation (4) ($\frac{1}{6n^3} - \frac{1}{4n^4} < \sigma_n < \frac{1}{6n^3}$) and $\frac{1}{12(n + 1)^2} - \frac{1}{12n^3} > \frac{1}{12n^2} - \frac{1}{4n^3}$ — hold unconditionally via the integral representation $\sigma_n = \int_0^{1/n} \frac{u^2}{2(1 + u)^2}\,\mathrm{d}u$ and exact rational algebra (`Papers.arxiv_2204_09226.sliverArea_bounds` and `Papers.arxiv_2204_09226.one_div_twelve_sq_sub_one_div_four_cube_lt`).

---

### 3. Off-by-One Upper Index in Young's Finite Partial-Sum Display

- **Source location**: `main.tex` (`arXiv:2204.09226v1`), Section 2, lines 210–214.
- **Note**: Line 210 writes the finite partial sum as $\sum_{p=n}^N \delta_p$, while the right-hand side on lines 211–213 expands $N - n$ terms ending at $\int_{N-1}^N \frac{1}{x}\,\mathrm{d}x - \frac{1}{N} = \delta_{N-1}$ and evaluates to $\bigl(\ln N - \sum_{r=1}^N \frac{1}{r}\bigr) - \bigl(\ln n - \sum_{r=1}^n \frac{1}{r}\bigr)$, which equals $\sum_{p=n}^{N-1} \delta_p$ rather than $\sum_{p=n}^N \delta_p$ (the two differ by $\delta_N > 0$). Since $\delta_N \to 0$ as $N \to \infty$, the infinite-series limit $\sum_{p=n}^\infty \delta_p = \gamma_n - \gamma$ on lines 206 and 217 is unaffected.
- **Lean counterexample**: `Papers.arxiv_2204_09226.sum_Icc_curvilinearArea_ne` (`PlanarRegions.lean`) proves that for all integers $1 \le n \le N$, $\sum_{p=n}^N \delta_p \ne (\ln N - H_N) - (\ln n - H_n)$.
- **Formalized statement**: `Papers.arxiv_2204_09226.sum_Ico_curvilinearArea` (`PlanarRegions.lean`) proves $\sum_{p \in [n, N)} \delta_p = (\ln N - H_N) - (\ln n - H_n)$ for all $1 \le n \le N$, and `Papers.arxiv_2204_09226.tsum_curvilinearArea_add` proves $\sum_{p=n}^\infty \delta_p = \gamma_n - \gamma$ for all $n \ge 1$.

---

### 4. Boundary Equality at $k \in \{0, 1\}$ in Oresme's Dyadic Inequality

- **Source location**: `main.tex` (`arXiv:2204.09226v1`), Section 1, line 94 (unnumbered display for Oresme's dyadic inequality).
- **Note**: The introductory display writes the strict inequality $H_{2^k} > 1 + \frac{k}{2}$ without specifying $k \ge 2$. At the positive integer $k = 1$ (as well as at $k = 0$), equality holds: $H_{2^1} = \frac{3}{2} = 1 + \frac{1}{2}$ (and $H_{2^0} = 1 = 1 + \frac{0}{2}$).
- **Lean counterexample**: `Papers.arxiv_2204_09226.not_one_add_div_two_lt_harmonic_two_pow_one` and `Papers.arxiv_2204_09226.harmonic_two_pow_eq_one_add_div_two_iff` (`PlanarRegions.lean`).
- **Amended statements**: `Papers.arxiv_2204_09226.one_add_div_two_le_harmonic_two_pow` proves $1 + \frac{k}{2} \le H_{2^k}$ for all $k \in \mathbb{N}$, and `Papers.arxiv_2204_09226.one_add_div_two_lt_harmonic_two_pow` proves the strict inequality $1 + \frac{k}{2} < H_{2^k}$ for all integers $k \ge 2$.

## Source & Attribution

- **Title**: *A Quadratic Harmonic Approximation*
- **Author(s)**: Mark B. Villarino
- **Copyright**: Copyright © 2022 Mark B. Villarino (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2204.09226 (`arXiv:2204.09226`, version `arXiv:2204.09226v1`, 2022-04-20); arXiv math.CA (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` form an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Canonical Carriers

All definitions, geometric constructions, intermediate identities, and theorems of `arXiv:2204.09226v1` are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external axiomatized pillars or unproven hypotheses.

The formalization models all objects directly on Mathlib's canonical carriers:
- harmonic numbers `(harmonic n : ℝ)` (`Mathlib.NumberTheory.Harmonic.Defs`) and the Euler–Mascheroni constant `Real.eulerMascheroniConstant` (`Mathlib.NumberTheory.Harmonic.EulerMascheroni`);
- genuine measurable subsets of the Euclidean plane `ℝ × ℝ` equipped with two-dimensional Lebesgue measure `MeasureTheory.volume` / `MeasureTheory.volume.real` for the trapezoid $T_n$, inscribed rectangle $r_n$, curvilinear right-angled triangle (area $\delta_n$), upper right-angled triangle, and hyperbolic-secant sliver (area $\sigma_n$).

The main theorem (**Theorem 1**, `Papers.arxiv_2204_09226.quadratic_harmonic_approximation` and `Papers.arxiv_2204_09226.harmonic_eq_quadratic_approx_add_error`) establishes for every integer $n \ge 1$:

$$H_n = \ln n + \gamma + \frac{1}{2n} - \frac{1}{12n^2} + \varepsilon_n, \qquad 0 < \varepsilon_n < \frac{1}{4n^3}.$$

Minor typographical and boundary discrepancies in intermediate displays of the preprint (such as $\sum_{n=1}^\infty \sigma_n$ written for the tail $\sum_{p=n}^\infty \sigma_p$ in Equation (5) and the definition of $\varepsilon_n$, and the $n \ge 2$ radius of convergence of intermediate power series in $1 / n$) are documented in `## Formalization Notes` alongside formal counterexamples and sharp amended statements. Section 3 (*Concluding remark*) consists solely of a brief qualitative remark on open directions for $O(1 / n^4)$ telescopic refinements and contains no formal definitions or claims.

## Section-to-Module Mapping

| Paper Section / Result | Lean Module | Principal Declarations |
|:--- |:--- |:--- |
| **Section 1** (*Introduction*): Harmonic numbers, Oresme's dyadic inequality, harmonic series divergence | `Papers/arxiv_2204_09226/PlanarRegions.lean` | `harmonic_cast_eq_sum_Icc`, `one_add_div_two_le_harmonic_two_pow`, `one_add_div_two_lt_harmonic_two_pow`, `not_summable_one_div_nat_add_one`, `tendsto_one_div_nat_add_one` |
| **Section 1** (*Introduction*): Young's linear approximation and **Theorem 1** (Equation (2)) | `Papers/arxiv_2204_09226/QuadraticApproximation.lean` | `youngTheta`, `youngTheta_bounds`, `young_linear_harmonic_approximation`, `quadraticError`, `harmonic_eq_quadratic_approx_add_error`, `quadratic_harmonic_approximation`, `harmonic_quadratic_bounds` |
| **Section 2** (*Geometrical proof*): Planar trapezoid $T_n$, rectangle $r_n$, curvilinear triangle ($\delta_n$), sliver ($\sigma_n$), diagram, Equation (3), Young's telescoping proof, sliver-tail formula | `Papers/arxiv_2204_09226/PlanarRegions.lean` | `secantLine`, `trapezoidRegion`, `rectRegion`, `curvilinearTriangle`, `sliverRegion`, `upperTriangle`, `trapezoidRegion_eq_union`, `trapezoidArea_eq_add`, `curvilinearArea`, `sliverArea`, `harmonicDiscrepancy`, `sum_Ico_curvilinearArea`, `tsum_curvilinearArea_add`, `sliverTail`, `harmonic_eq_log_add_euler_add_one_div_two_mul_sub_sliverTail` |
| **Section 2** (*Geometrical proof*): Sliver power series, Leibniz alternating-series estimate, integral-test remainder bounds, binomial tail expansion | `Papers/arxiv_2204_09226/SeriesEstimates.lean` | `sliverKernel`, `sliverKernel_eq_integral`, `leibniz_alternating_series`, `leibniz_alternating_remainder_le`, `leibniz_strict_bounds_of_strictAnti`, `sliverSeriesTerm`, `hasSum_alternating_sliverSeriesTerm`, `integral_Ioi_add_one_lt_tsum_lt_integral_Ioi`, `tsum_one_div_six_cube_add_one_bounds`, `tsum_one_div_four_fourth_add_one_bounds`, `one_div_twelve_sq_sub_one_div_four_cube_lt`, `binomialTailTerm`, `hasSum_alternating_binomialTailTerm` |
| **Section 2** (*Geometrical proof*): Equations (4), (5), and (6), plus `n = 2` benchmark | `Papers/arxiv_2204_09226/QuadraticApproximation.lean` | `sliverArea_bounds`, `sliverArea_bounds_of_two_le_via_leibniz`, `sliverTail_succ_bounds`, `sliverTail_bounds`, `quadraticError_bounds`, `quadraticError_lt_of_two_le_via_binomial`, `quadratic_approx_benchmark_two` |
| **Umbrella export** | `Papers/arxiv_2204_09226.lean` | Re-exports all three modules under `namespace Papers.arxiv_2204_09226` |
