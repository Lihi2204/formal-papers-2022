# Log-Convexity and the Overpartition Function (`arXiv:2201.07836`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Gargi Mukherjee,
*Log-convexity and the overpartition function*
(`arXiv:2201.07836`, published in *The Ramanujan Journal* (2022), DOI
`10.1007/s11139-022-00578-0`; source file `main.tex`, `NOTICE`
publication date `2022-05-13`).

## Formalization Notes

Reference source: `main.tex` (Gargi Mukherjee,
*Log-convexity and the overpartition function*, `arXiv:2201.07836`; `NOTICE` publication date
`2022-05-13`). Only active compiled TeX strictly preceding `\end{document}` (line 694) is
considered below.

### Proof-Step Discrepancies

#### 1. Omission of the $k = 3$ term in the $N = 3$ expansion (`arXiv:2201.07836`, Section 2, `lines 242–251` and `394–404`)

- **Source location**: `arXiv:2201.07836`, Section 2, Eqs. (2.4)–(2.6) (`lines 242–251`),
  and the proof of Lemma 2.3, Eqs. (2.38)–(2.39) (`lines 394–404`).
- **Note**: In Eq. (1.2) (`line 151`), the truncated Rademacher–Zuckerman
  main sum runs over odd moduli $1 \le k \le N$ ($2 \nmid k$). Setting $N = 3$ therefore includes
  both $k = 1$ and $k = 3$, whereas Eqs. (2.4)–(2.6) and Eq. (2.39) omit the
  $k = 3$ summand and apply Engel's $N = 3$ remainder bound
  $|R_2(n, 3)| < \frac{9\sqrt{3}}{2 n \overline{\mu}(n)} e^{\overline{\mu}(n)/3}$ directly to the
  $k = 1$ remainder
  $$\overline{p}(n) - \frac{1}{8n}\Bigl(1 - \frac{1}{\overline{\mu}(n)}\Bigr)e^{\overline{\mu}(n)} - \frac{1}{8n}\Bigl(1 + \frac{1}{\overline{\mu}(n)}\Bigr)e^{-\overline{\mu}(n)}.$$
  Because the omitted $k = 3$ term has magnitude $\asymp \frac{\sqrt{3}}{12n} e^{\overline{\mu}(n)/3}$
  for $n \not\equiv 1 \pmod{3}$, it exceeds Engel's $N = 3$ bound once $\overline{\mu}(n) > 54$ and
  the intermediate inequality fails starting at $n = 434$. Both Lemma 2.3 itself and its intermediate
  estimate $|\overline{e}(n)| < e^{-\overline{\mu}(n)/12}$ (Eq. (2.42)) remain valid.
- **Lean counterexample**: `Papers.arxiv_2201_07836.errata_k1_remainder_exceeds_engel_bound_at_434`
  in [`RemainderBounds.lean`](Papers/arxiv_2201_07836/RemainderBounds.lean) proves from the exact count
  $\overline{p}(434) = 7521961319721761451429856$ (`overpartitionCount_four_three_four`) that the
  $k = 1$ remainder at $n = 434$ has magnitude exceeding $819641$, whereas
  $\frac{9\sqrt{3}}{2 \cdot 434 \cdot \overline{\mu}(434)} e^{\overline{\mu}(434)/3} < 819641$
  (numerical values $\approx 819754.26$ vs. $818316.42$).
- **Amended formalization**: [`CircleMethodSetup.lean`](Papers/arxiv_2201_07836/CircleMethodSetup.lean),
  [`CircleMethodSaddle.lean`](Papers/arxiv_2201_07836/CircleMethodSaddle.lean), and [`CircleMethod.lean`](Papers/arxiv_2201_07836/CircleMethod.lean)
  prove the relative error bounds $|\overline{e}(n)| < 13 e^{-\overline{\mu}(n)/4}$ and
  $|\overline{e}(n)| < e^{-\overline{\mu}(n)/12}$ directly via the circle method for all $n \ge 25$,
  without invoking the $N = 3$ Rademacher–Zuckerman truncation; [`RemainderBounds.lean`](Papers/arxiv_2201_07836/RemainderBounds.lean)
  derives Lemma 2.3 (`fwdDiff_two_logError_div_abs_lt`) from these bounds.

#### 2. Non-strict lower-bound inner argument at $n = N(\alpha) = 6561$ (`arXiv:2201.07836`, Section 1, `line 189`, and Section 2, `line 554`)

- **Source location**: `arXiv:2201.07836`, proof of Corollary 1.2 (`line 189`) and
  proof of Lemma 2.6, Eq. (2.67) (`line 554`).
- **Note**: Both proofs state the strict inequality
  $1 + \frac{3\pi}{4n^{5/2}} - \frac{11 + 5\alpha}{n^{11/4}} > 1$ (equivalently
  $\frac{3\pi}{4n^{5/2}} - \frac{11 + 5\alpha}{n^{11/4}} > 0$) for all
  $n \ge N_3(\alpha) := \bigl\lceil\bigl(\frac{4(11 + 5\alpha)}{3\pi}\bigr)^4\bigr\rceil$ and
  $n \ge N(\alpha)$. Whenever $\frac{4(11 + 5\alpha)}{3\pi}$ is an integer $k \ge 9$, one has
  $N(\alpha) = N_3(\alpha) = k^4$, and at $n = k^4$ the left-hand side equals $1$ (so the difference
  equals $0$ rather than being strictly positive). Both Corollary 1.2 and Lemma 2.6 themselves hold
  unchanged at $n = k^4$ because $\log 1 = 0$ and the strict inequality in Lemma 2.6 still implies
  $\Delta^2 \log r_\alpha(n - 1) > 0$.
- **Lean counterexample**: `Papers.arxiv_2201_07836.errata_lower_bound_inner_eq_one_at_6561` in
  [`RemainderBounds.lean`](Papers/arxiv_2201_07836/RemainderBounds.lean) proves for $\alpha = \frac{27\pi - 44}{20} > 0$
  that $N(\alpha) = 6561$ and
  $1 + \frac{3\pi}{4 \cdot 6561^{5/2}} - \frac{11 + 5\alpha}{6561^{11/4}} = 1$.
- **Amended formalization**: `lem6_shift_bound` in [`MainTermBounds.lean`](Papers/arxiv_2201_07836/MainTermBounds.lean)
  and `strictLogConvexAt_overpartitionRoot_of_asymptoticThreshold_le` in
  [`RemainderBounds.lean`](Papers/arxiv_2201_07836/RemainderBounds.lean) use the sharp non-strict inequality $\ge 0$
  together with `Real.log_nonneg`.

## Source & Attribution

- **Title**: *Log-convexity and the overpartition function*
- **Author(s)**: Gargi Mukherjee
- **Copyright**: Copyright © 2022 Gargi Mukherjee (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2201.07836 (`arXiv:2201.07836v1`); DOI:
  https://doi.org/10.1007/s11139-022-00578-0; *The Ramanujan Journal*
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of
  CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md`
  files are an AI-generated mathematical formalization adapted from the source preprint. No
  endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Source version**: `arXiv:2201.07836` (`main.tex`, `NOTICE`
  publication date `2022-05-13`).
- **Compiled TeX coverage**: Covers all compiled definitions, Lemmas 2.1–2.6, Theorem 1.1,
  Corollaries 1.2–1.5, and the $r = 2$ case of Problem 3.1 up to `\end{document}` (line 694),
  excluding `%`-commented lines. (The open problem `HasHigherOrderDiffAsymptotic α r` for general
  $r \ge 1$ in Section 3 is formalized as a `Prop` predicate in [`FiniteChecks.lean`](Papers/arxiv_2201_07836/FiniteChecks.lean),
  with $r = 2$ proved in [`RemainderBounds.lean`](Papers/arxiv_2201_07836/RemainderBounds.lean).)
- **Proof methodology for Lemma 2.3**: Instead of quoting Engel's truncated Hardy–Ramanujan–Rademacher
  estimate with $N = 3$ (whose literal application in Section 2 omits the $k = 3$ summand; see
  `## Formalization Notes`), [`CircleMethod.lean`](Papers/arxiv_2201_07836/CircleMethod.lean) establishes the
  circle-method relative error bounds
  $|\overline{e}(n)| < 13 e^{-\overline{\mu}(n)/4} < e^{-\overline{\mu}(n)/12}$ directly from
  Cauchy's integral formula, modular inversion of $\eta$, and saddle-point contour deformation.

## Module Overview and Source Correspondence

Umbrella module: [`Papers/arxiv_2201_07836.lean`](Papers/arxiv_2201_07836/).

| Source section / result | Content | Formal declarations & modules |
|:--- |:--- |:--- |
| Section 1 | Overpartitions $\overline{p}(n)$, Gauss theta recurrence, and DP evaluator | [`overpartitionCount_pos`](Papers/arxiv_2201_07836/Defs.lean), [`overpartitionSeries_mul_rescale_neg_one_ramanujanPhi`](Papers/arxiv_2201_07836/LogBounds.lean), [`overpartFast_eq_overpartitionCount`](Papers/arxiv_2201_07836/FiniteChecks.lean) |
| Section 1, Theorem 1.1 | Normalized root sequence $r_\alpha(n)$, threshold $N(\alpha)$, and two-sided $\Delta^2 \log r_\alpha(n - 1)$ bounds | [`overpartitionRoot`](Papers/arxiv_2201_07836/Defs.lean), [`asymptoticThreshold`](Papers/arxiv_2201_07836/Defs.lean), [`fwdDiff_two_log_overpartitionRoot_bounds`](Papers/arxiv_2201_07836/RemainderBounds.lean), [`fwdDiff_two_log_overpartitionRoot_zero_bounds`](Papers/arxiv_2201_07836/RemainderBounds.lean) |
| Section 1, Corollary 1.2 | Log-convexity of $\{r_\alpha(n)\}_{n \ge N(\alpha)}$ for $\alpha \ge 0$ | [`strictLogConvexAt_overpartitionRoot_of_asymptoticThreshold_le`](Papers/arxiv_2201_07836/RemainderBounds.lean), [`logConvexAt_overpartitionRoot_of_asymptoticThreshold_le`](Papers/arxiv_2201_07836/RemainderBounds.lean), [`logConvexAt_overpartitionRoot_shift`](Papers/arxiv_2201_07836/RemainderBounds.lean) |
| Section 1, Corollary 1.3 | Log-convexity of $\{r_1(n)\}_{n \ge 19}$ and $\{r_0(n)\}_{n \ge 4}$, plus sharpness | [`strictLogConvexAt_overpartitionRoot_one`](Papers/arxiv_2201_07836/RemainderBounds.lean), [`strictLogConvexAt_overpartitionRoot_zero`](Papers/arxiv_2201_07836/RemainderBounds.lean), [`not_isLogConvexAt_overpartitionRoot_one_eighteen`](Papers/arxiv_2201_07836/FiniteChecks.lean), [`not_isLogConvexAt_overpartitionRoot_zero_three`](Papers/arxiv_2201_07836/FiniteChecks.lean) |
| Section 1, Corollary 1.4 | Ratio inequality $\frac{r_0(n)}{r_0(n+1)}\bigl(1 + \frac{3\pi}{4n^{5/2}}\bigr) > \frac{r_0(n-1)}{r_0(n)}$ for all $n \ge 2$ | [`overpartitionRoot_zero_upper_bound`](Papers/arxiv_2201_07836/RemainderBounds.lean), [`overpartitionRoot_zero_ratio_bound`](Papers/arxiv_2201_07836/RemainderBounds.lean) |
| Section 1, Corollary 1.5 | Asymptotic limit $\lim_{n \to \infty} n^{5/2}\Delta^2 \log r_\alpha(n) = \frac{3\pi}{4}$ | [`tendsto_rpow_fwdDiff_two_log_overpartitionRoot`](Papers/arxiv_2201_07836/RemainderBounds.lean), [`tendsto_rpow_fwdDiff_two_log_overpartitionRoot_pred`](Papers/arxiv_2201_07836/RemainderBounds.lean) |
| Section 2, Lemma 2.1 | Second-difference mean value theorem and monotonicity bounds | [`exists_fwdDiff_two_eq_iteratedDeriv_two`](Papers/arxiv_2201_07836/Defs.lean), [`exists_fwdDiff_two_eq_iteratedDerivWithin_two`](Papers/arxiv_2201_07836/Defs.lean), [`iteratedDeriv_two_lt_fwdDiff_two_of_strictMonoOn`](Papers/arxiv_2201_07836/Defs.lean), [`iteratedDeriv_two_lt_fwdDiff_two_of_strictAntiOn`](Papers/arxiv_2201_07836/Defs.lean), [`iteratedDerivWithin_two_lt_fwdDiff_two_of_strictMonoOn`](Papers/arxiv_2201_07836/Defs.lean), [`iteratedDerivWithin_two_lt_fwdDiff_two_of_strictAntiOn`](Papers/arxiv_2201_07836/Defs.lean) |
| Section 2, Lemma 2.2 | Two-sided main-term second-difference bounds $\overline{G}_1(n) < \Delta^2 \frac{\log \overline{T}(n-1)}{n-1} < \overline{G}_2(n)$ | [`fwdDiff_two_log_mainTerm_bounds`](Papers/arxiv_2201_07836/RemainderBounds.lean), [`mainTerm_log_fwdDiff_two_bounds`](Papers/arxiv_2201_07836/MainTermBounds.lean) |
| Section 2, Lemma 2.3 | Circle-method error estimate and second-difference remainder bound | [`overpartition_relError_lt_exp_div_twelve`](Papers/arxiv_2201_07836/CircleMethod.lean), [`overpartition_relError_lt_thirteen_mul_exp_div_four`](Papers/arxiv_2201_07836/CircleMethod.lean), [`fwdDiff_two_logError_div_abs_lt`](Papers/arxiv_2201_07836/RemainderBounds.lean), [`fwdDiff_two_logError_div_abs_lt_sixty_five`](Papers/arxiv_2201_07836/RemainderBounds.lean) |
| Section 2, Lemma 2.4 | Two-sided bounds for $-\alpha \Delta^2(\log(n-1)/(n-1))$ ($n \ge 7$) | [`neg_fwdDiff_two_log_div_bounds`](Papers/arxiv_2201_07836/Defs.lean), [`neg_mul_fwdDiff_two_log_div_bounds`](Papers/arxiv_2201_07836/Defs.lean) |
| Section 2, Lemma 2.5 | Upper bound $\Delta^2 \log r_\alpha(n-1) < \log\bigl(1 + \frac{3\pi}{4n^{5/2}}\bigr)$ for $n \ge 4021$ | [`fwdDiff_two_log_overpartitionRoot_lt`](Papers/arxiv_2201_07836/RemainderBounds.lean) |
| Section 2, Lemma 2.6 | Lower bound $\log\bigl(1 + \frac{3\pi}{4n^{5/2}} - \frac{11+5\alpha}{n^{11/4}}\bigr) < \Delta^2 \log r_\alpha(n-1)$ for $\alpha > 0$, $n \ge N(\alpha)$ | [`fwdDiff_two_log_overpartitionRoot_gt_of_pos`](Papers/arxiv_2201_07836/RemainderBounds.lean) |
| Section 3, Problem 3.1 | Higher-order difference asymptotic predicate and $r = 2$ case | [`HasHigherOrderDiffAsymptotic`](Papers/arxiv_2201_07836/FiniteChecks.lean), [`hasHigherOrderDiffAsymptotic_two`](Papers/arxiv_2201_07836/RemainderBounds.lean) |
