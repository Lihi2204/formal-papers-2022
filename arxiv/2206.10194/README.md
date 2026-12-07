# Degenerate $r$-Associated Stirling Numbers (`arXiv:2206.10194v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of Taekyun Kim and Dae San Kim, *"Degenerate $r$-associated
Stirling numbers"* ([`arXiv:2206.10194v1`](https://arxiv.org/abs/2206.10194)), verified entirely
under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`). Three minor source
discrepancies (`main.tex:89`, `main.tex:125`, `main.tex:206`) are repaired cleanly and accompanied
by explicit formal counterexamples in [Formalization Notes](#formalization-notes).

## Source & Attribution

- **Title**: *Degenerate r-associated Stirling numbers*
- **Author(s)**: Taekyun Kim, Dae San Kim
- **Copyright**: Copyright © 2022 Taekyun Kim, Dae San Kim (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2206.10194 (`arXiv:2206.10194v1`); arXiv math.NT (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Mathematical Content

Building on shared `Mathlib` and `PaperLib` enumerative and analytic libraries
(`DegenerateStirling`, `DegenerateBell`, `DegenerateStirlingSecond`, `RestrictedStirling`,
`StirlingGenerating`, `AssociatedStirling`, `AssociatedStirlingSeries`, `Stirling`, and
`TauCeti.taylorSeries`), this development covers:

1. **Section 1 Preliminaries & Analytic Taylor Bridges**
   ([Prelims.lean](Papers/arxiv_2206_10194/Prelims.lean), [Section1Series.lean](Papers/arxiv_2206_10194/Section1Series.lean)):
   - Formal and real inverse degenerate logarithms `degInvLog` and `realDegInvLog`, two-sided
     formal power-series inversion with $e_\lambda(X)$ (`subst_degExp_sub_one_degInvLog`,
     `subst_degInvLog_degExp_sub_one`), real inversion for nonzero and arbitrary $\lambda \in \mathbb{R}$
     (`realDegInvLog_degenerateExp_sub_one`, `degenerateExp_realDegInvLog`,
     `realDegInvLog_degenerateExp_sub_one_of_pos`, `degenerateExp_realDegInvLog_of_pos`), eq. (3)
     Taylor series on $|t| < 1$ for all $\lambda \in \mathbb{R}$ (`hasSum_realDegInvLog`,
     `hasSum_realDegInvLog_of_ne_zero`), and the $\lambda \to 0$ limit (`tendsto_realDegInvLog_zero`).
   - Convergent real exponential generating functions for eq. (7)
     (`hasSum_degenerateStirlingFirstInv_div_factorial`), eq. (8)
     (`hasSum_degenerateStirlingSecond_div_factorial`), and classical $S_2^{(r)}(n, k)$ eq. (10)
     (`exp_sub_trunc_pow_eq_factorial_smul`, `hasSum_stirlingSecondAssoc_div_factorial`,
     `hasSum_stirlingSecondAssoc_div_factorial_from_mul`).
2. **Section 2 Second-Kind Theory** ([SecondKind.lean](Papers/arxiv_2206_10194/SecondKind.lean)):
   - Truncated degenerate exponential `degAssocExpTrunc`, degenerate $r$-associated Stirling numbers
     of the second kind `degAssocStirlingSecond`, formal EGF eq. (12)
     (`degAssocExpTrunc_pow_eq_factorial_smul`), vanishing below $kr$
     (`degAssocStirlingSecond_eq_zero_of_lt_mul`), partial exponential Bell representation
     (`degAssocStirlingSecond_eq_partialBellPoly`), and both identities of eq. (14)
     (`degAssocStirlingSecond_eq_sum_piAntidiag`, `degAssocStirlingSecond_eq_sum_binomial`).
   - Degenerate $r$-associated Bell polynomials `degAssocBellPolynomial` and evaluations
     `degAssocBellPoly`, eq. (15) (`exp_C_mul_degAssocExpTrunc`), Theorem 1
     (`degAssocBellPoly_eq_sum`, `eval_degAssocBellPolynomial`), real convergent EGFs on
     $|\lambda t| < 1$ (`Real.hasSum_degAssocStirlingSecond_div_factorial`,
     `Real.hasSum_degAssocStirlingSecond_div_factorial_from_mul`, `Real.hasSum_degAssocBellPoly`),
     Theorem 2 (`degAssocStirlingSecond_succ_succ`, `degAssocStirlingSecond_succ`), Remark 3 at
     $r = 1$ (`degAssocStirlingSecond_one_left`, `degAssocStirlingSecond_one_rec`,
     `degAssocStirlingSecond_one_rec_guarded`), $\lambda \to 0$ reduction to
     `Nat.stirlingSecondAssoc` (`degAssocStirlingSecond_zero_left`,
     `tendsto_degAssocStirlingSecond_zero`), and witnesses.
3. **Section 2 First-Kind Theory** ([FirstKind.lean](Papers/arxiv_2206_10194/FirstKind.lean)):
   - Truncated degenerate logarithm `degInvLogTrunc`, degenerate $r$-associated Stirling numbers of
     the first kind `degAssocStirlingFirst`, repaired eq. (21) formal EGF
     (`degInvLogTrunc_pow_eq_factorial_smul`), vanishing below $kr$
     (`degAssocStirlingFirst_eq_zero_of_lt_mul`), convergent real EGF on $|t| < 1$ for all
     $\lambda \in \mathbb{R}$ (`Real.hasSum_degAssocStirlingFirst_div_factorial`,
     `Real.hasSum_degAssocStirlingFirst_div_factorial_from_mul`,
     `Real.hasSum_degAssocStirlingFirst_div_factorial_of_ne_zero`).
   - Formal ODE (`one_add_X_mul_deriv_degInvLogTrunc`), Theorem 4 recurrences over any commutative
     $\mathbb{Q}$-algebra (`degAssocStirlingFirst_succ_succ`, `degAssocStirlingFirst_succ`) and in
     literal $\lambda^{-1}$ field form (`degAssocStirlingFirst_rec_field_succ`,
     `degAssocStirlingFirst_rec_field`), Remark 5 at $r = 1$ (`degAssocStirlingFirst_one_left`,
     `degAssocStirlingFirst_one_rec_succ`, `degAssocStirlingFirst_one_rec`), $\lambda \to 0$
     reductions at $r = 1$ and $r = 2$ (`degAssocStirlingFirst_zero_one`,
     `tendsto_degAssocStirlingFirst_zero_one`, `degAssocStirlingFirst_zero_two`,
     `tendsto_degAssocStirlingFirst_zero_two`), and witnesses.

## Source Correspondence

| Paper item (`main.tex`) | Lean declaration(s) | Notes |
| :--- | :--- | :--- |
| Eq. (1)–(2) (`main.tex:73-80`) | `degenerateDescFactorial`, `PowerSeries.degExp`, `Real.degenerateExp`, `Real.hasSum_degenerateExp`, `degExp_one_deriv` | Formal and real degenerate exponentials + ODE |
| Inverse & Eq. (3) (`main.tex:81-86`) | `degInvLog`, `coeff_degInvLog_of_ne_zero`, `subst_degExp_sub_one_degInvLog`, `subst_degInvLog_degExp_sub_one`, `realDegInvLog`, `realDegInvLog_degenerateExp_sub_one`, `degenerateExp_realDegInvLog`, `realDegInvLog_degenerateExp_sub_one_of_pos`, `degenerateExp_realDegInvLog_of_pos`, `hasSum_realDegInvLog`, `hasSum_realDegInvLog_of_ne_zero`, `tendsto_realDegInvLog_zero` | Valid for all $\lambda \in \mathbb{R}$, $|t| < 1$ |
| Eq. (4) (`main.tex:87-90`) | `erratum_eq4_literal_counterexample`, `PowerSeries.log_pow_eq_factorial_smul_stirlingFirstPow`, `Real.hasSum_signedStirlingFirst_div_factorial` | Erratum 1: missing $t^n / n!$ repaired |
| Eq. (5)–(6) (`main.tex:91-100`) | `Real.hasSum_stirlingSecond_div_factorial`, `Nat.signedStirlingFirst_succ_succ`, `Nat.stirlingSecond_succ_succ` | Reused from `PaperLib` |
| Eq. (7)–(9) (`main.tex:101-116`) | `degInvLog_pow_eq_factorial_smul`, `hasSum_degenerateStirlingFirstInv_div_factorial`, `hasSum_degenerateStirlingSecond_div_factorial`, `degenerateStirlingFirstInv_succ_succ`, `degenerateStirlingSecond_succ_succ`, `Real.tendsto_degenerateStirlingFirstInv_zero`, `Real.tendsto_degenerateStirlingSecond_zero` | Formal and real EGFs for all $\lambda \in \mathbb{R}$ |
| Eq. (10)–(11) & initial conds (`main.tex:117-125`) | `stirlingSecondAssocPow`, `exp_sub_trunc_pow_eq_factorial_smul`, `hasSum_stirlingSecondAssoc_div_factorial`, `hasSum_stirlingSecondAssoc_div_factorial_from_mul`, `Nat.stirlingSecondAssoc_succ_succ_of_le`, `erratum_stirlingSecondAssoc_init_counterexample` | Erratum 2: $(0,0)$ and $n = rk$ values repaired |
| Eq. (12) (`main.tex:129-133`) | `degAssocExpTrunc`, `degAssocStirlingSecond`, `degAssocStirlingSecondPow`, `degAssocExpTrunc_pow_eq_factorial_smul`, `Real.hasSum_degAssocStirlingSecond_div_factorial`, `Real.hasSum_degAssocStirlingSecond_div_factorial_from_mul` | Formal and real ($|\lambda t| < 1$) EGFs |
| Eq. (14) & vanishing (`main.tex:134-140`) | `degAssocStirlingSecond_eq_sum_piAntidiag`, `degAssocStirlingSecond_eq_sum_binomial`, `degAssocStirlingSecond_eq_zero_of_lt_mul`, `degAssocStirlingSecond_eq_partialBellPoly` | Multinomial, binomial ($kr \le n$), Bell forms |
| Eq. (15) & Theorem 1 (`main.tex:141-158`) | `degAssocBellPoly`, `degAssocBellPolynomial`, `exp_C_mul_degAssocExpTrunc`, `degAssocBellPoly_eq_sum`, `eval_degAssocBellPolynomial`, `Real.hasSum_degAssocBellPoly` | Polynomial & value forms, formal & real ($|\lambda t| < 1$) |
| Eq. (16)–(18) & Theorem 2 (`main.tex:159-196`) | `degAssocStirlingSecond_succ_succ`, `degAssocStirlingSecond_succ` | Valid for $r \ge 1$ and all $n, k \in \mathbb{N}$ |
| Remark 3, eq. (20) (`main.tex:197-203`) | `degAssocStirlingSecond_one_left`, `degAssocStirlingSecond_one_rec`, `degAssocStirlingSecond_one_rec_guarded`, `degAssocStirlingSecond_zero_left`, `tendsto_degAssocStirlingSecond_zero` | $r = 1$ and $\lambda \to 0$ limits |
| Eq. (21) (`main.tex:204-208`) | `degInvLogTrunc`, `degAssocStirlingFirst`, `degAssocStirlingFirstPow`, `degInvLogTrunc_pow_eq_factorial_smul`, `degAssocStirlingFirst_eq_zero_of_lt_mul`, `Real.hasSum_degAssocStirlingFirst_div_factorial`, `Real.hasSum_degAssocStirlingFirst_div_factorial_from_mul`, `Real.hasSum_degAssocStirlingFirst_div_factorial_of_ne_zero`, `erratum_eq21_literal_counterexample` | Erratum 3: $(1)_{r, 1/\lambda} \to (1)_{l, 1/\lambda}$ repaired |
| Eq. (22)–(25) & Theorem 4 (`main.tex:209-254`) | `one_add_X_mul_deriv_degInvLogTrunc`, `degAssocStirlingFirst_succ_succ`, `degAssocStirlingFirst_succ`, `degAssocStirlingFirst_rec_field_succ`, `degAssocStirlingFirst_rec_field` | General $\mathbb{Q}$-algebra and $\lambda^{-1}$ field forms |
| Remark 5 (`main.tex:255-261`) | `degAssocStirlingFirst_one_left`, `degAssocStirlingFirst_one_rec_succ`, `degAssocStirlingFirst_one_rec`, `degAssocStirlingFirst_zero_one`, `tendsto_degAssocStirlingFirst_zero_one`, `degAssocStirlingFirst_zero_two`, `tendsto_degAssocStirlingFirst_zero_two` | $r = 1$ and $\lambda \to 0$ ($r = 1, 2$) reductions |
| Section 3 Conclusion (`main.tex:263-266`) | *(prose summary only; no mathematical claims)* | — |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake env .lake/build/bin/module-system 'Papers.arxiv_2206_10194'
```

## Formalization Notes

Source paper: Taekyun Kim and Dae San Kim, *Degenerate $r$-associated Stirling numbers*,
[`arXiv:2206.10194v1`](https://arxiv.org/abs/2206.10194) (`main.tex`).

Three minor source discrepancies in the compiled LaTeX source are documented below, together with
explicit formal counterexamples (proved under standard Lean axioms) and sharp repairs supporting all
downstream theorems.

### 1. Missing $t^n / n!$ factor in eq. (4) (`main.tex:89`, `arXiv:2206.10194v1`)

- **Compiled text**: For $k \ge 0$, eq. (4) states
  $$\frac{1}{k!}(\log(1 + t))^k = \sum_{n=k}^{\infty} S_1(n, k).$$
- **Discrepancy**: The factor $\frac{t^n}{n!}$ is omitted on the right-hand side. For $k = 1$,
  $|S_1(n, 1)| = (n - 1)! \ge 1$ for all $n \ge 1$, so the series $\sum_{n=1}^{\infty} S_1(n, 1)$
  does not converge to $0$ termwise and is not summable (in particular, it does not sum to
  $\log(1 + 1/2)$).
- **Formal counterexample**: `Papers.arxiv_2206_10194.erratum_eq4_literal_counterexample` in
  [Section1Series.lean](Papers/arxiv_2206_10194/Section1Series.lean).
- **Sharp repair**: Restoring $\frac{t^n}{n!}$ recovers the standard exponential generating function
  $\frac{1}{k!}(\log(1 + t))^k = \sum_{n=k}^{\infty} S_1(n, k)\frac{t^n}{n!}$ for $|t| < 1$,
  provided formally by `PowerSeries.log_pow_eq_factorial_smul_stirlingFirstPow` and analytically by
  `Real.hasSum_signedStirlingFirst_div_factorial`
  (`PaperLib.Combinatorics.Enumerative.StirlingGenerating`).

### 2. Initial conditions for classical $r$-associated Stirling numbers (`main.tex:125`, `arXiv:2206.10194v1`)

- **Compiled text**: Following eq. (11), the paper states *"with the initial condition
  $S_2^{(r)}(n, k) = 0$ if $k = 0$ or $n < kr$ and $S_2^{(r)}(n, k) = 1$ if $n = rk$."*
- **Discrepancy**:
  1. When $k = 0$ and $n = 0$, the generating function eq. (10) at $k = 0$ evaluates to $1$, giving
     $S_2^{(r)}(0, 0) = 1 \neq 0$ (only $S_2^{(r)}(n, 0) = 0$ for $n \ge 1$).
  2. When $n = rk$ with $r \ge 2$ and $k \ge 2$, a partition of $\{1, \dots, rk\}$ into $k$ blocks
     of size $r$ is counted by $\frac{(rk)!}{(r!)^k k!}$, which is strictly greater than $1$; for
     instance, $S_2^{(2)}(4, 2) = \frac{4!}{(2!)^2 \cdot 2!} = 3 \neq 1$.
- **Formal counterexample**:
  `Papers.arxiv_2206_10194.erratum_stirlingSecondAssoc_init_counterexample` in
  [Section1Series.lean](Papers/arxiv_2206_10194/Section1Series.lean), proving both `Nat.stirlingSecondAssoc r 0 0 = 1`
  and `Nat.stirlingSecondAssoc 2 (2 * 2) 2 = 3`.
- **Sharp repair**: Using `Nat.stirlingSecondAssoc_zero_zero`,
  `Nat.stirlingSecondAssoc_succ_zero`, `Nat.stirlingSecondAssoc_eq_zero_of_lt_mul`, and
  `Nat.stirlingSecondAssoc_mul_eq_factorial_div` (`PaperLib.Combinatorics.Enumerative.RestrictedStirling`),
  the formal and convergent generating series (eq. (10)) are proved in
  `Papers.arxiv_2206_10194.exp_sub_trunc_pow_eq_factorial_smul` and
  `Papers.arxiv_2206_10194.hasSum_stirlingSecondAssoc_div_factorial`.

### 3. Subscript $(1)_{r, 1/\lambda}$ instead of $(1)_{l, 1/\lambda}$ in eq. (21) (`main.tex:206`, `arXiv:2206.10194v1`)

- **Compiled text**: Eq. (21) defines $S_{1, \lambda}^{(r)}(n, k)$ by
  $$\frac{1}{k!}\left(\log_\lambda(1 + t) - \sum_{l=1}^{r-1} \frac{(1)_{r, 1/\lambda} \lambda^{l-1}}{l!} t^l\right)^k = \sum_{n=kr}^{\infty} S_{1, \lambda}^{(r)}(n, k) \frac{t^n}{n!}.$$
- **Discrepancy**: Inside the truncated sum over $1 \le l \le r - 1$, the index on $(1)_{l, 1/\lambda}$
  is misprinted as $r$; the subsequent derivation in `main.tex:212-234` uses $(1)_{l, 1/\lambda}$.
  Literally with $(1)_{r, 1/\lambda}$, choosing $r = 3$, $k = 1$, and $\lambda = 2$ gives
  $(1)_{3, 1/2} = 1 \cdot \frac{1}{2} \cdot 0 = 0$, so the subtracted polynomial is identically $0$.
  Hence the $X^1$ coefficient of the left-hand side is $1 \neq 0$ even though $n = 1 < kr = 3$, and
  evaluating at $t = 1/2$ sums to $\log_2(3/2) = 5/8 \neq 0$, disagreeing with the sum starting at
  $n = 3$.
- **Formal counterexample**: `Papers.arxiv_2206_10194.erratum_eq21_literal_counterexample` in
  [FirstKind.lean](Papers/arxiv_2206_10194/FirstKind.lean).
- **Sharp repair**: Replacing $(1)_{r, 1/\lambda}$ with $(1)_{l, 1/\lambda}$ (written uniformly as
  $\prod_{j=1}^{l-1}(\lambda - j)$ over any commutative $\mathbb{Q}$-algebra, matching
  `degInvLogTrunc_eq_of_ne_zero` for $\lambda \neq 0$ over a characteristic-zero field) gives
  divisibility by $X^r$ (`X_pow_dvd_degInvLogTrunc`), vanishing below $kr$
  (`degAssocStirlingFirst_eq_zero_of_lt_mul`), the formal and real generating series (repaired
  eq. (21)), and Theorem 4 (`degAssocStirlingFirst_succ_succ`, `degAssocStirlingFirst_rec_field`).

### 4. Minor Typographical Notes

- **`main.tex:137` (second line of eq. (14))**: Prints $\prod_{i=1}^m (1)_{l_j, \lambda}$ (index
  mismatch $i$ vs. $l_j$) and places $\lambda$ inside the index subscript of
  $(k - m)_{n - l_1 - \cdots - l_{m,\lambda}}$. Formalized as the intended
  $\prod_{j=1}^m (1)_{l_j, \lambda}$ and $(k - m)_{n - \sum l_j, \lambda}$ for $kr \le n$ in
  `degAssocStirlingSecond_eq_sum_binomial` ([SecondKind.lean](Papers/arxiv_2206_10194/SecondKind.lean)).
- **`main.tex:162` (eq. (16))**: Omits the superscript $(r)$ on $S_{2,\lambda}(n, k)$.
- **`main.tex:197` (Remark 3)**: Refers to Theorem 2 (`main.tex:189-196`) as *"Theorem 3"*.
- **`main.tex:211` (eq. (22))**: Prints $t^n$ rather than $t^{n-1}$ in the middle sum.
- **`main.tex:232`**: Contains an extraneous bracket in $l!]$.
- **Boundary conventions in Theorem 2 (`main.tex:190-195`) and Theorem 4 (`main.tex:248-254`)**:
  Written in the paper with $n - r + 1$ and $k - 1$ for $n \ge kr - 1$. In Lean, `n + 1 - r` avoids
  truncated natural-number subtraction when $n < r - 1$ (where $\binom{n}{r - 1} = 0$), and both
  `k + 1` recurrences and $k = 0$-guarded recurrences are provided across all $n, k \in \mathbb{N}$
  for $r \ge 1$.
