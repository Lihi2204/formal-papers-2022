# Some Identities Involving Degenerate Stirling Numbers (`arXiv:2205.01928`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

A Lean 4 formalization of all definitions, constructions, identities, and theorems from Taekyun Kim and Dae San Kim, *"Some identities involving degenerate Stirling numbers associated with several degenerate polynomials and numbers"* (`arXiv:2205.01928`), verified with zero `sorry`s under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

All declarations live inside `namespace Papers.arxiv_2205_01928` and are built on canonical shared carriers from `Mathlib`, `TauCeti`, and `PaperLib`. One minor prefactor discrepancy in the $x = 1$ specialization of Theorem 12 (`main.tex:509`, printing $\frac{1}{n!}$ in place of $\frac{1}{n}$) is formally refuted on $\mathbb{Q}$ (`degBell_stirlingSecond_one_erratum`) and repaired (`sum_stirlingSecond_div_eq_sum_degBellNumber`); see `## Formalization Notes`.

## Formalization Notes

Paper: Taekyun Kim and Dae San Kim, *"Some identities involving degenerate Stirling numbers associated with several degenerate polynomials and numbers"* (`arXiv:2205.01928`, DOI: `10.1134/S1061920823010041`, `main.tex`).

### Note

#### 1. Theorem 12 (`x = 1` specialization, `main.tex:509`)

In Theorem 12 (`main.tex:502-511`), the general identity (`main.tex:505`) states that for every integer $n \ge 1$,
$$\sum_{k=1}^{n} S_{2,\lambda}(n,k)\frac{x^{k}}{k} = \frac{1}{n}\sum_{j=0}^{n-1}\binom{n}{j}\beta_{j,\lambda}(1-\lambda)\phi_{n-j,\lambda}(x).$$
In the $x = 1$ specialization immediately below (`main.tex:509`), the leading factor is written as $\frac{1}{n!}$ rather than $\frac{1}{n}$:
$$\sum_{k=1}^{n}\frac{S_{2,\lambda}(n,k)}{k} = \frac{1}{n!}\sum_{j=0}^{n-1}\binom{n}{j}\beta_{j,\lambda}(1-\lambda)\phi_{n-j,\lambda}.$$
Since $n! = n$ for $n \in \{1, 2\}$, both formulas agree when $n = 1$ or $n = 2$, but they disagree for all $n \ge 3$ (assuming the sum is nonzero, as holds generically and at $\lambda = 0$). Taking $n = 3$ and $\lambda = 0$ over $\mathbb{Q}$, the left-hand side evaluates to
$$\sum_{k=1}^{3} \frac{S_{2}(3, k)}{k} = \frac{1}{1} + \frac{3}{2} + \frac{1}{3} = \frac{17}{6},$$
while the right-hand side of `main.tex:509` with prefactor $\frac{1}{3!} = \frac{1}{6}$ evaluates to $\frac{1}{6} \cdot \frac{17}{2} = \frac{17}{12} \ne \frac{17}{6}$. Note also that eq. (61) (`main.tex:514-516`) applies the general form of Theorem 12 with the true $\frac{1}{n}$ prefactor.

- **Counterexample theorem** (proved under standard Lean axioms in [`DegenerateBellIdentities.lean`](Papers/arxiv_2205_01928/DegenerateBellIdentities.lean)): `Papers.arxiv_2205_01928.degBell_stirlingSecond_one_erratum`.
- **Amended theorems** (in [`DegenerateBellIdentities.lean`](Papers/arxiv_2205_01928/DegenerateBellIdentities.lean)):
  - `Papers.arxiv_2205_01928.sum_stirlingSecond_smul_inv_eq_sum_degBellNumber` (over any commutative $\mathbb{Q}$-algebra $R$, with prefactor $\frac{1}{n}$),
  - `Papers.arxiv_2205_01928.sum_stirlingSecond_div_eq_sum_degBellNumber` (over any characteristic-zero field $K$, with prefactor $\frac{1}{n}$).

## Source & Attribution

- **Title**: *Some identities involving degenerate Stirling numbers associated with several degenerate polynomials and numbers*
- **Author(s)**: Taekyun Kim, Dae San Kim
- **Copyright**: Copyright © 2022 Taekyun Kim, Dae San Kim (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2205.01928 (`arXiv:2205.01928v1`); DOI: https://doi.org/10.1134/S1061920823010041; arXiv math.NT (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Coverage**: Formalizes every compiled equation (1)--(71), all 15 numbered theorems (Theorems 1--15), the remark following Theorem 14, and Corollary 16 of `main.tex`, together with non-vacuity and hypothesis-sharpness witnesses in each module.
- **Upstream canonical carriers reused**:
  - `Mathlib`: `Nat.stirlingFirst`, `Nat.stirlingSecond`, `harmonic`, `descPochhammer`, `BinomialRing`, `Ring.choose`, `Polynomial.bernoulli`, `bernoulli`, `PowerSeries.exp`, `PowerSeries.log`, `PowerSeries.subst`.
  - `PaperLib`: `degenerateDescFactorial`, `degenerateDescPochhammer`, `PowerSeries.degExp`, `Real.degenerateExp`, `Real.hasSum_degenerateExp`, `Real.tendsto_degenerateExp_zero`, `PowerSeries.oneAddPow`, `Polynomial.euler`, `PowerSeries.eulerPoly`, `Nat.signedStirlingFirst`, `Real.hasSum_signedStirlingFirst_div_factorial`, `Real.hasSum_choose_mul_pow`, `hasSum_descFactorial_mul_geometric_of_norm_lt_one'`.
  - `TauCeti`: `TauCeti.Polylog.polylog` (bridging $\mathrm{Li}_{2, 0}(t)$ to the classical complex dilogarithm $\mathrm{Li}_2(t)$).

## Module Map

| Module | Source Coverage | Key Declarations |
|:--- |:--- |:--- |
| [`DegenerateExpLog.lean`](Papers/arxiv_2205_01928/DegenerateExpLog.lean) | Eqs. (1)--(3), line 209 | `ascFactorial`, `degLogCoeff`, `logOneAddSeries`, `degExp_subst_logOneAddSeries`, `logOneAddSeries_subst_degExp_sub_one`, `realDegLog`, `tendsto_realDegLog_zero`, `hasSum_realDegLog_one_add` |
| [`DegenerateStirling.lean`](Papers/arxiv_2205_01928/DegenerateStirling.lean) | Eqs. (10)--(12), (25), (51) | `stirlingFirst`, `stirlingSecond`, `descPochhammer_eq_sum_stirlingFirst`, `degenerateDescPochhammer_eq_sum_stirlingSecond`, `stirling_inversion_iff`, `stirlingFirstEGF`, `stirlingSecondEGF`, `factorial_mul_coeff_subst_degExp_sub_one`, `factorial_mul_coeff_subst_logOneAddSeries` |
| [`DegenerateHyperharmonic.lean`](Papers/arxiv_2205_01928/DegenerateHyperharmonic.lean) | Eqs. (4)--(7), (19)--(26), **Thms. 1--3** | `degHarmonic`, `degHyperharmonic`, `degHyperharmonic_generating_function`, `hasSum_degHyperharmonic`, `sum_degHyperharmonic_mul_stirlingSecond`, `degHyperharmonic_eq_sum_stirlingFirst` |
| [`DegenerateEulerAndBernoulli.lean`](Papers/arxiv_2205_01928/DegenerateEulerAndBernoulli.lean) | Eqs. (15)--(16), (27)--(40), **Thms. 4--7** | `degEulerPoly`, `degEulerNumber`, `degBernoulliPoly`, `degBernoulliNumber`, `sum_stirlingFirst_mul_eval_degEulerPoly`, `eval_degEulerPoly_eq_sum_stirlingSecond`, `eval_degEulerPoly_half`, `eval_degBernoulliPoly_eq_sum_stirlingSecond_choose`, `sum_eval_degBernoulliPoly_mul_stirlingFirst`, `eval_degBernoulliPoly_eq_sum_stirlingSecond` |
| [`DegeneratePolylogIdentities.lean`](Papers/arxiv_2205_01928/DegeneratePolylogIdentities.lean) | Eqs. (14), (41)--(48), **Thms. 8--10** | `degPolylogSeries`, `realDegPolylog`, `ofReal_realDegPolylog_two_zero_eq_polylog`, `integral_neg_realDegLog_div`, `realDegPolylog_two_one_sub_degExp_neg_eq_integral`, `realDegPolylog_two_neg_div_one_sub_eq_integral`, `factorial_mul_degHarmonic_neg_eq_sum_stirlingFirst`, `eval_degBernoulliPoly_neg_two_mul_add_one`, `pow_div_mul_descFactorial_eq_sum_degBernoulli_mul_stirlingFirst` |
| [`DegenerateBellIdentities.lean`](Papers/arxiv_2205_01928/DegenerateBellIdentities.lean) | Eqs. (13), (49)--(61), **Thms. 11--12** | `degBellPoly`, `degBellNumber`, `degBellPoly_succ_eq_derivative`, `degBellPoly_succ_eq_sum`, `hasSum_degBellPoly_dobinski`, `degEulerDerivOp`, `sum_stirlingSecond_mul_pow_div_eq_sum_degBellPoly`, `sum_stirlingSecond_div_eq_sum_degBellNumber`, `degBell_stirlingSecond_one_erratum`, `sum_stirlingSecond_mul_pow_div_sq_eq_sum_degBellPoly` |
| [`DegenerateFubiniIdentities.lean`](Papers/arxiv_2205_01928/DegenerateFubiniIdentities.lean) | Eqs. (8)--(9), (17)--(18), (62)--(71), **Thms. 13--15**, Remark, **Cor. 16** | `fubiniPoly`, `degFubiniPoly`, `one_add_mul_eval_degFubiniPoly`, `integral_eval_degFubiniPoly_succ_add`, `degFubiniPoly_succ_eq_derivative`, `sum_stirlingSecond_mul_pred_factorial_add`, `hasSum_pow_mul_degenerateDescFactorial`, `eval_one_degFubiniPoly_eq_tsum`, `sum_degLogCoeff_mul_stirlingSecond`, `sum_degenerateDescFactorial_inv_mul_stirlingSecond`, `sum_neg_one_pow_factorial_mul_stirlingSecond` |

## Theorem-to-Declaration Correspondence

| Paper Result (`main.tex`) | Lean Declaration (`Papers.arxiv_2205_01928`) | Notes |
|:--- |:--- |:--- |
| Eq. (1) | `PowerSeries.degExp`, `Real.hasSum_degenerateExp` | Upstream `PaperLib` carrier |
| Eq. (2) & line 209 | `degenerateDescFactorial`, `ascFactorial` | Degenerate falling/rising factorials |
| Eq. (3) | `logOneAddSeries`, `realDegLog`, `hasSum_realDegLog_one_add` | Compositional inverses of $e_\lambda(t)$ |
| Eqs. (10)--(12), (25), (51) | `stirlingFirst`, `stirlingSecond`, `stirling_inversion_iff`, `stirlingFirstEGF`, `stirlingSecondEGF` | Kim--Kim conventions |
| **Theorem 1** (Eqs. (19)--(22)) | `degHyperharmonic_generating_function`, `hasSum_degHyperharmonic` | Power series and real `HasSum` |
| **Theorem 2** (Eqs. (23)--(24)) | `sum_degHyperharmonic_mul_stirlingSecond`, `inv_ascFactorial_mul_sum_degHarmonic_mul_stirlingSecond` | General $r \ge 1$ and $r = 1$ |
| **Theorem 3** (Eq. (26)) | `degHyperharmonic_eq_sum_stirlingFirst`, `degHyperharmonic_eq_div_factorial_sum_stirlingFirst`, `degHarmonic_eq_sum_stirlingFirst` | General $r \ge 1$ and $r = 1$ |
| **Theorem 4** (Eqs. (27)--(32)) | `sum_stirlingFirst_mul_eval_degEulerPoly`, `eval_degEulerPoly_eq_sum_stirlingSecond`, `eval_degEulerPoly_half` | Binomial ring form & $x = 1/2$ |
| **Theorem 5** (Eqs. (33)--(37)) | `eval_degBernoulliPoly_eq_sum_degLogCoeff`, `eval_degBernoulliPoly_eq_sum_stirlingSecond_choose` | All-$\lambda$ & field ($\lambda \ne 0$) forms |
| **Theorem 6** (Eqs. (38)--(39)) | `sum_eval_degBernoulliPoly_mul_stirlingFirst_all`, `sum_eval_degBernoulliPoly_mul_stirlingFirst` | All-$\lambda$ & field ($\lambda \ne 0$) forms |
| **Theorem 7** (Eq. (40)) | `eval_degBernoulliPoly_eq_sum_stirlingSecond_all`, `eval_degBernoulliPoly_eq_sum_stirlingSecond`, `degBernoulliNumber_eq_sum_factorial_stirlingSecond` | Polynomials and $x = 0$ numbers |
| **Theorem 8** (Eqs. (41)--(45)) | `factorial_mul_degHarmonic_neg_eq_sum_stirlingFirst` | Via $\mathrm{Li}_{2, \lambda}$ substitutions |
| **Theorem 9** (Eqs. (46)--(47)) | `eval_degBernoulliPoly_neg_two_mul_add_one` | Connects $\beta_{n-1,-\lambda}(2\lambda+1)$ & $H_{k,-\lambda}$ |
| **Theorem 10** (Eq. (48)) | `inv_mul_degLogCoeff_eq_sum_degBernoulli_mul_stirlingFirst`, `pow_div_mul_descFactorial_eq_sum_degBernoulli_mul_stirlingFirst` | All-$\lambda$ & field ($\lambda \ne 0$) forms |
| **Theorem 11** (Eqs. (49)--(53)) | `degBellPoly_succ_eq_derivative`, `degBellPoly_succ_eq_sum`, `eval_degBellPoly_succ_eq_deriv`, `hasSum_degBellPoly_dobinski` | Differential & convolution recurrences |
| **Theorem 12** (Eqs. (54)--(60)) | `sum_stirlingSecond_mul_pow_div_eq_sum_degBellPoly`, `sum_stirlingSecond_div_eq_sum_degBellNumber`, `degBell_stirlingSecond_one_erratum` | Repaired $x=1$ prefactor $1/n$ (`## Formalization Notes`) |
| Eq. (61) | `sum_stirlingSecond_mul_pow_div_sq_eq_sum_degBellPoly`, `sum_stirlingSecond_mul_pow_div_sq_eq_integral` | Iterated Bell integral identity |
| **Theorem 13** (Eq. (62)) | `one_add_mul_eval_degFubiniPoly`, `integral_eval_degFubiniPoly_succ_add` | Algebraic & integral forms |
| **Theorem 14** (Eqs. (63)--(64)) | `degFubiniPoly_succ_eq_derivative`, `eval_degFubiniPoly_succ_eq_deriv` | Differential recurrence |
| Remark after Thm. 14 | `sum_stirlingSecond_mul_pred_factorial_add` | $x = 1$ specialization |
| Eqs. (65)--(67) | `hasSum_pow_mul_degenerateDescFactorial`, `hasSum_degenerateDescFactorial_mul_half_pow_succ` | Convergent geometric-Pochhammer series |
| **Theorem 15** (Eqs. (68)--(71)) | `sum_degLogCoeff_mul_stirlingSecond`, `sum_degenerateDescFactorial_inv_mul_stirlingSecond` | All-$\lambda$ & field ($\lambda \ne 0$) forms |
| **Corollary 16** | `sum_neg_one_pow_factorial_mul_stirlingSecond` | Classical limit $\lambda = 0$ |

## Building

From the repository root:

```bash
lake build
```
