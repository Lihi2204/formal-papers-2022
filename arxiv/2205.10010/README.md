# Some Identities on Degenerate Hyperharmonic Numbers (`arXiv:2205.10010`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Taekyun Kim** and **Dae San Kim**, *"Some identities on degenerate hyperharmonic numbers"* (`arXiv:2205.10010`).

## Formalization Notes

The following three statement discrepancies in the compiled LaTeX source `main.tex` of Taekyun Kim and Dae San Kim, *"Some identities on degenerate hyperharmonic numbers"* (`arXiv:2205.10010`, posted 2022-05-20), were identified during formalization. Each item below is accompanied by a compiling counterexample on canonical carriers and a proved sharp amended statement in `Papers/arxiv_2205_10010/Errata.lean` (namespace `Papers.arxiv_2205_10010`).

---

### 1. Intermediate Typographical Inversion in Section 2, Equation `(21)` (`main.tex`, line 190)

- **Source location**: `main.tex`, Section 2, Equation `(21)` (line 190) in `arXiv:2205.10010`.
- **Note**: Immediately after deriving Equation `(20)` (lines 184–186),
  $$\frac{\mathrm{d}}{\mathrm{d}z}\!\left(-\frac{\log_\lambda(1 - z)}{(1 - z)^r}\right) = \frac{r}{(1 - z)^{r+1}}\left\{\frac{1}{r} - \log_\lambda(1 - z)\left(1 - \frac{\lambda}{r}\right)\right\},$$
  Equation `(21)` restates the right-hand side with the inverted ratio $\left(1 - \frac{r}{\lambda}\right)$ in place of $\left(1 - \frac{\lambda}{r}\right)$. Subsequent lines (`(22)`–`(29)`) silently revert to the intended factor $\left(1 - \frac{\lambda}{r}\right)$, so Theorem 2 is unaffected.
- **Counterexample**: At $\lambda = 2$, $r = 1$, and $z = 1/2$ (strictly inside the $|z| < 1$ convergence disk), the true first derivative equals $\frac{5}{2}$, whereas the expression printed in Equation `(21)` evaluates to $\frac{19}{4} \ne \frac{5}{2}$ (`Papers.arxiv_2205_10010.derivative_degHyperHarmonicSeries_eq21_false` in `Papers/arxiv_2205_10010/Errata.lean`).
- **Amended statements**: Formalized with the intended factor $\left(1 - \frac{\lambda}{r}\right)$ both formally (`Papers.arxiv_2205_10010.derivative_degHyperHarmonicSeries` in `Papers/arxiv_2205_10010/Derivative.lean`) and analytically on $(-\infty, 1)$ (`Papers.arxiv_2205_10010.hasDerivAt_neg_degenerateLog_div_pow_of_pos` and `Papers.arxiv_2205_10010.iteratedDeriv_neg_degenerateLog_div_pow` in `Papers/arxiv_2205_10010/AnalyticDerivative.lean`).

---

### 2. Unstated Nonvanishing Denominator Condition $\binom{\lambda - 1}{k} \ne 0$ in Theorem 3 (`main.tex`, lines 290–295)

- **Source location**: `main.tex`, Section 2, Theorem 3 (lines 290–295) in `arXiv:2205.10010`.
- **Note**: Equation `(31)` (line 287) establishes the polynomial identity
  $$\binom{n + k}{k} H_{n + k, \lambda} = \binom{n + k}{n} H_{k, \lambda} + (-1)^k \binom{\lambda - 1}{k} H_{n, \lambda}^{(k + 1)}.$$
  Theorem 3 divides by $\binom{\lambda - 1}{k}$ to write
  $$H_{n, \lambda}^{(k + 1)} = \frac{(-1)^k}{\binom{\lambda - 1}{k}} \binom{n + k}{n}\big(H_{n + k, \lambda} - H_{k, \lambda}\big)$$
  for nonzero $\lambda \in \mathbb{R}$ and $n, k \in \mathbb{N}_+$ without excluding $\lambda \in \{1, 2, \dots, k\}$, where $\binom{\lambda - 1}{k} = 0$ vanishes while $H_{n, \lambda}^{(k + 1)}$ is nonzero.
- **Counterexample**: At $\lambda = 1 \ne 0$, $k = 1$, and $n = 1$, $\binom{\lambda - 1}{k} = \binom{0}{1} = 0$ and $H_{2, 1} - H_{1, 1} = 1 - 1 = 0$, whereas $H_{1, 1}^{(2)} = H_{1, 1}^{(1)} = 1 \ne 0$ (`Papers.arxiv_2205_10010.thm3_divided_false_at_one` in `Papers/arxiv_2205_10010/Errata.lean`).
- **Amended statements**: Both the unconditional denominator-cleared identity (`Papers.arxiv_2205_10010.choose_mul_degHyperHarmonic_eq_choose_mul_sub` / `Papers.arxiv_2205_10010.thm3_repaired_cleared`, valid for all $\lambda$) and the divided identity under the explicit guard `Ring.choose (lam - 1) k ≠ 0` (`Papers.arxiv_2205_10010.degHyperHarmonic_eq_inv_choose_mul_choose_mul_sub` / `Papers.arxiv_2205_10010.thm3_repaired_guarded`) are proved in `Papers/arxiv_2205_10010/Explicit.lean`.

---

### 3. Convergence Hypotheses and Exponent Misprint in Section 3, Equation `(32)` (`main.tex`, lines 312–322)

- **Source location**: `main.tex`, Section 3 ("Further Remark"), Equation `(32)` and the concluding unnumbered display (lines 312–322) in `arXiv:2205.10010`.
- **Note**:
  1. In line 314 of Equation `(32)`, the third summand prints $(k + 2)^{m + 1}$ in the denominator instead of $(k + 2)^m$; lines 315–318 use the intended exponent $m$.
  2. The concluding infinite-series identity (line 321),
     $$\sum_{n=1}^{\infty}\left(\frac{H_{n,\lambda}^{(r)}}{n^m}(1)_{n-1,\lambda} + H_{n,\lambda}^{(r-1)}\sum_{l=1}^{n-1}\frac{(1)_{l-1,\lambda}}{l^m}\right) = \zeta_{\lambda}(m)\sum_{n=1}^{\infty} H_{n,\lambda}^{(r-1)},$$
     is obtained by formally rearranging infinite double sums without restricting $(r, \lambda)$ to values for which the infinite series on both sides converge:
     - For **every** $r \ge 2$ and **every** $\lambda \in \mathbb{R}$, $\sum_{n=1}^{\infty} H_{n,\lambda}^{(r-1)}$ diverges (since convergence forces $H_{n,\lambda}^{(1)} = H_{n,\lambda} \to 0$ by repeated forward differencing, whereas $H_{n,\lambda} \to \lambda^{-1} \ne 0$ for $\lambda > 0$, $H_{n,0} = H_n \to +\infty$, and $H_{n,\lambda} \ge 1$ for $\lambda < 0$).
     - At $r = 1$ and $\lambda = 0$, $\sum_{n=1}^{\infty} H_{n,0}^{(0)} = \sum_{n=1}^{\infty} \frac{1}{n}$ diverges.
     - For **every** nonzero real $\lambda \notin \{1/N : N \in \mathbb{N}_+\}$ (for instance $\lambda = -1$, where $(1)_{n, -1} = n!$), the degenerate zeta series $\sum_{n=1}^{\infty} \frac{(1)_{n-1,\lambda}}{n^m}$ diverges for **every** $m \in \mathbb{R}$ (in particular for $m > 1$).
- **Counterexamples**: Proved in `Papers/arxiv_2205_10010/Errata.lean`:
  - `Papers.arxiv_2205_10010.eq32_line314_exponent_typo_false`: at $\lambda = 1/2, m = 1$, the printed third inner sum with $(k + 2)^{m + 1}$ equals $1/18$, whereas the intended $(k + 2)^m$ sum equals $1/6 \ne 1/18$.
  - `Papers.arxiv_2205_10010.not_summable_degHyperHarmonic_at_one_one`: explicit divergence at $\lambda = 1, r = 2$ ($H_{n, 1}^{(1)} = 1$ for all $n \ge 1$).
  - `Papers.arxiv_2205_10010.not_summable_degHyperHarmonic_of_two_le`: divergence of $\sum_{n=1}^{\infty} H_{n,\lambda}^{(r-1)}$ for every $\lambda \in \mathbb{R}$ and every $r \ge 2$.
  - `Papers.arxiv_2205_10010.not_summable_degHyperHarmonic_zero_at_zero`: divergence of $\sum_{n=1}^{\infty} H_{n,0}^{(0)}$ at $\lambda = 0, r = 1$.
  - `Papers.arxiv_2205_10010.not_summable_degZeta_of_ne_zero_ne_one_div` and `Papers.arxiv_2205_10010.not_summable_degZeta_at_neg_one`: divergence of $\sum_{n=1}^{\infty} \frac{(1)_{n-1, \lambda}}{n^m}$ for every $\lambda \ne 0$ outside $\{1/N : N \ge 1\}$ (including $\lambda = -1$) and every $m \in \mathbb{R}$ (in particular $m > 1$).
- **Amended statements**: Proved in `Papers/arxiv_2205_10010/Zeta.lean` and re-exported in `Papers/arxiv_2205_10010/Errata.lean`:
  - **Exact finite partial-sum identity** (`Papers.arxiv_2205_10010.sum_Icc_degHyperHarmonic_div_pow_add` / `Papers.arxiv_2205_10010.eq32_repaired_finite`), valid unconditionally for all truncations $M \in \mathbb{N}$, all $\lambda, s \in \mathbb{C}$, and all $r \ge 1$:
    $$\sum_{n=1}^{M}\left(\frac{H_{n,\lambda}^{(r)}}{n^s}(1)_{n-1,\lambda} + H_{n,\lambda}^{(r-1)}\sum_{l=1}^{n-1}\frac{(1)_{l-1,\lambda}}{l^s}\right) = \left(\sum_{n=1}^{M}\frac{(1)_{n-1,\lambda}}{n^s}\right)\left(\sum_{n=1}^{M} H_{n,\lambda}^{(r-1)}\right).$$
  - **Convergent infinite-series identity** (`Papers.arxiv_2205_10010.tsum_degHyperHarmonic_one_div_pow_add_eq_degZeta` / `Papers.arxiv_2205_10010.eq32_repaired_infinite_one_div_nat` and real counterpart `Papers.arxiv_2205_10010.tsum_degHyperHarmonic_one_div_rpow_add_eq_degZeta_real`): when $r = 1$ and $\lambda = 1 / N$ ($N \ge 1$), $(1)_{n, 1/N} = 0$ for $n > N$ so $\zeta_{1/N}(s)$ converges, $\sum_{n=1}^{\infty} H_{n, 1/N}^{(0)} = N$ converges (`Papers.arxiv_2205_10010.tsum_degHyperHarmonic_zero_eq_inv`), and both infinite series in Section 3 converge and are equal for every $s \in \mathbb{C}$ (in particular for $\mathrm{Re}(s) > 1$).

## Source & Attribution

- **Title**: *Some identities on degenerate hyperharmonic numbers*
- **Author(s)**: Taekyun Kim, Dae San Kim
- **Copyright**: Copyright © 2022 Taekyun Kim, Dae San Kim (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2205.10010 (`arXiv:2205.10010v1`, posted 2022-05-20); arXiv math.NT (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`, https://creativecommons.org/licenses/by/4.0/; legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules under `Papers/arxiv_2205_10010.lean` and `Papers/arxiv_2205_10010/*.lean`, together with `README.md`, constitute an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

Degenerate falling factorials `(x)_{n, λ}` and degenerate exponentials `e_λ^x(t)` are imported directly from `PaperLib.Combinatorics.Enumerative.DegenerateStirling`, formal degenerate logarithms `PowerSeries.compDegLog` from `PaperLib.Combinatorics.UmbralCalculus.DegenerateLog`, classical harmonic numbers `harmonic` from `Mathlib.NumberTheory.Harmonic.Defs`, and Conway–Guy hyperharmonic numbers `Harmonic.hyperharmonic` from `PaperLib.NumberTheory.QHyperharmonic.Basic`.

The formalization covers Sections 1–3 of `arXiv:2205.10010`:

- **Section 1 (Generating functions and recurrences)**: formal power-series degenerate logarithm $\log_\lambda(1 + X)$ (`PowerSeries.compDegLog`) and its mutual compositional inversion with $e_\lambda(X) - 1$; real degenerate logarithm $\log_\lambda(t)$, compositional inversion with $e_\lambda(t)$, limit $\lambda \to 0$, and convergent Taylor series on $(-1, 1)$; degenerate harmonic numbers $H_{n,\lambda}$, Conway–Guy hyperharmonic numbers $H_n^{(r)}$ (`Harmonic.hyperharmonic`), Conway–Guy's binomial-harmonic formula `(9)`, degenerate hyperharmonic numbers $H_{n,\lambda}^{(r)}$, explicit $r = 0$ formula `(13)`, and both formal power-series and convergent real-analytic generating functions on $(-1, 1)$ for `(1)`, `(3)`, `(5)`, `(7)`, `(10)`, and `(12)`.
- **Section 2 (Polynomials $q_n(\lambda)$, higher derivatives, Theorem 2, and Theorem 3)**: the polynomials $q_n(\lambda) \in \mathbb{Q}[\lambda]$ of degree $n - 1$, signed Stirling number expansion `(17)`, and **Lemma 1**; formal and real-analytic $k$-th derivatives of $-\frac{\log_\lambda(1 - z)}{(1 - z)^r}$ (`(19)`–`(29)`); **Theorem 2**; Equations `(30)`–`(31)`; **Theorem 3** in both unconditional denominator-cleared form and zero-denominator-guarded divided form ($\binom{\lambda - 1}{k} \ne 0$); and the $\lambda \to 0$ limit back to Conway–Guy's identity `(9)`.
- **Section 3 (Degenerate Hurwitz zeta function and Abel summation)**: the degenerate Hurwitz zeta series $\zeta_\lambda(s, \delta)$ and degenerate zeta series $\zeta_\lambda(s) = \zeta_\lambda(s, 1)$; the exact finite partial-sum Abel-summation identity behind Equation `(32)` for every truncation $M \in \mathbb{N}$; evaluation $\sum_{n=1}^{\infty} H_{n,\lambda}^{(0)} = \lambda^{-1}$ for $0 < \lambda \le 1$; and the convergent infinite-series identity of Section 3 when $r = 1$ and $\lambda = 1 / N$ ($N \ge 1$). Three statement discrepancies in the source text (an intermediate misprint in `(21)`, zero denominators $\binom{\lambda - 1}{k} = 0$ in Theorem 3, and convergence conditions plus an exponent misprint in Section 3 `(32)`) are documented with compiling counterexamples and sharp amended theorems in `## Formalization Notes` and `Errata.lean`.

## Section-to-Module Mapping

All paper declarations live in namespace `Papers.arxiv_2205_10010`.

| Paper Section / Result | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Umbrella export | `Papers/arxiv_2205_10010.lean` | Re-exports all 9 submodules below |
| §1 Eqs. `(1)`–`(3)`: $\log_\lambda(1 + X)$, $\log_\lambda(t)$, inversion with $e_\lambda(t)$ | `Papers/arxiv_2205_10010/Defs.lean` | `coeff_compDegLog_succ_eq_descPochhammer`, `coeff_compDegLog_succ_eq_choose`, `derivative_compDegLog_eq_oneAddPow`, `C_mul_compDegLog_eq_oneAddPow_sub_one`, `coeff_compDegLog_eq_degenerateDescFactorial`, `subst_degExp_sub_one_compDegLog`, `subst_compDegLog_degExp_sub_one`, `degenerateLog`, `degenerateLogOneAdd`, `degenerateLog_degenerateExp`, `degenerateExp_degenerateLog` |
| §1 Eqs. `(4)`–`(13)`: $H_{n,\lambda}$, $H_n^{(r)}$, $H_{n,\lambda}^{(r)}$ | `Papers/arxiv_2205_10010/Hyperharmonic.lean` | `degHarmonic`, `degHarmonic_eq_sum_choose`, `mul_degHarmonic_eq_one_sub`, `neg_compDegLog_neg_X_mul_invOneSub`, `neg_log_neg_X_mul_invOneSub`, `hyperHarmonic_eq_choose_mul_sub`, `degHyperHarmonic`, `degHyperHarmonic_succ_zero_eq_degenerateDescFactorial`, `neg_compDegLog_neg_X_mul_invOneSubPow`, `neg_log_neg_X_mul_invOneSubPow` |
| §1 Eqs. `(1)`, `(3)`, `(5)`, `(7)`, `(10)`, `(12)`, $\lambda \to 0$ limits | `Papers/arxiv_2205_10010/AnalyticSeries.lean` | `hasSum_degenerateExp_eq1`, `tendsto_degenerateExp_zero`, `tendsto_degenerateLogOneAdd_zero`, `tendsto_degHarmonic_zero`, `hasSum_degenerateLogOneAdd`, `hasSum_degenerateLogOneAdd_choose`, `hasSum_degenerateLogOneAdd_degenerateDescFactorial`, `hasSum_degHyperHarmonic_mul_pow`, `hasSum_degHyperHarmonic_succ_mul_pow`, `hasSum_degHarmonic_succ_mul_pow`, `hasSum_hyperHarmonic_succ_mul_pow`, `hasSum_harmonic_succ_mul_pow` |
| §2 Eqs. `(14)`–`(18)` & Lemma 1: $q_n(\lambda)$ | `Papers/arxiv_2205_10010/DegPolyQ.lean` | `degPolyQ`, `degPolyQ_def`, `one_add_X_mul_degPolyQ`, `natDegree_degPolyQ`, `degPolyQ_eq_sum_signedStirlingFirst`, `one_add_mul_aeval_degPolyQ_eq_choose`, `aeval_degPolyQ_of_ne_zero` |
| §2 Eqs. `(19)`–`(29)` & Theorem 2 (formal) | `Papers/arxiv_2205_10010/Derivative.lean` | `coeff_iterate_derivative_degHyperHarmonicSeries`, `derivative_degHyperHarmonicSeries`, `iterate_derivative_degHyperHarmonicSeries`, `choose_mul_degHyperHarmonic_add` |
| §2 Eqs. `(20)`–`(27)` (real-analytic on $(-\infty, 1)$) | `Papers/arxiv_2205_10010/AnalyticDerivative.lean` | `hasDerivAt_neg_degenerateLog_div_pow`, `hasDerivAt_neg_degenerateLog_div_pow_of_pos`, `iteratedDeriv_neg_degenerateLog_div_pow`, `iteratedDeriv_neg_degenerateLog_div_pow_eq_prod` |
| §2 Eqs. `(30)`–`(31)`, Theorem 3, $\lambda \to 0$ limit | `Papers/arxiv_2205_10010/Explicit.lean` | `choose_mul_degHyperHarmonic_add_eq_choose`, `choose_mul_degHarmonic_add_eq_add_choose_mul_degHyperHarmonic`, `choose_mul_degHyperHarmonic_eq_choose_mul_sub`, `degHyperHarmonic_eq_inv_choose_mul_choose_mul_sub`, `tendsto_degHyperHarmonic_zero_eq_hyperHarmonic` |
| §3 $\zeta_\lambda(s, \delta)$, $\zeta_\lambda(s)$, and Eq. `(32)` | `Papers/arxiv_2205_10010/Zeta.lean` | `degHurwitzZeta`, `degZeta`, `summable_degHurwitzZeta_of_one_div_nat`, `summable_degHurwitzZeta_zero_of_one_lt_re`, `sum_Icc_degHyperHarmonic_div_pow_add`, `tsum_degHyperHarmonic_zero_eq_inv`, `tsum_degHyperHarmonic_one_div_pow_add_eq_degZeta`, `exists_section3_eq32_witness` |
| Discrepancies, counterexamples & amended forms | `Papers/arxiv_2205_10010/Errata.lean` | `derivative_degHyperHarmonicSeries_eq21_false`, `thm3_divided_false_at_one`, `eq32_line314_exponent_typo_false`, `not_summable_degHyperHarmonic_of_two_le`, `not_summable_degHyperHarmonic_zero_at_zero`, `not_summable_degZeta_of_ne_zero_ne_one_div`, `not_summable_degZeta_at_neg_one`, `thm3_repaired_cleared`, `thm3_repaired_guarded`, `eq32_repaired_finite`, `eq32_repaired_infinite_one_div_nat` |
