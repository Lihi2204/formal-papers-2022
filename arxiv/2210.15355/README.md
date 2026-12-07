# On the proportion of elements of prime order in finite symmetric groups (`arXiv:2210.15355v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Cheryl E. Praeger and Enoch Suleiman, *On the proportion of elements of
prime order in finite symmetric groups* (`arXiv:2210.15355v1`, `main.tex`).

## Scope

All definitions, intermediate constructions, lemmas, theorems, and algorithmic proportion bounds
in the compiled source (`main.tex`, `arXiv:2210.15355v1`) are
formalized inside `namespace Papers.arxiv_2210_15355` strictly under standard Lean axioms. Five
typographical and citation discrepancies in the abstract and Section 1 are accompanied by
machine-checked counterexamples and sharp repairs under [`## Formalization Notes`](#formalization-notes).

## Source & Attribution

- **Title**: *On the proportion of elements of prime order in finite symmetric groups*
- **Author(s)**: Cheryl E. Praeger, Enoch Suleiman
- **Copyright**: Copyright © 2022 Cheryl E. Praeger, Enoch Suleiman (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2210.15355 (`arXiv:2210.15355v1`); arXiv math.CO (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

| Module | Contents |
| :--- | :--- |
| [`Papers/arxiv_2210_15355.lean`](Papers/arxiv_2210_15355/) | Umbrella module exporting all nine sub-modules. |
| [`Defs.lean`](Papers/arxiv_2210_15355/Defs.lean) | Sets and proportions $\rho_p(n)$ (`primeOrderProp`) and $\rho_p^*(n)$ (`divPrimeOrderProp`), bridges to `Monoid.orderType`/`exponentType`, Lemma 2, $p$-cycles, and transposition proportions. |
| [`Recurrence.lean`](Papers/arxiv_2210_15355/Recurrence.lean) | Point-stabilizer/orbit partition, Lemma 3 recurrence `primeOrderProp_recurrence`, Theorem 1 sharp bound & equality characterization (`primeOrderProp_le_and_eq_iff`, `primeOrderProp_le_and_eq_iff_modEq`, `card_primeOrderSet_div_le_and_eq_iff`), regime non-vacuity witnesses, and the abstract `$p \le n < 2n$` refutations (`not_abstract_upper_bound_eq_iff`, `not_abstract_modEq_upper_bound_eq_iff`). |
| [`Jacobsthal.lean`](Papers/arxiv_2210_15355/Jacobsthal.lean) | Jacobsthal finite-sum identities (`primeOrderProp_eq_sum_jacobsthal`, `divPrimeOrderProp_eq_sum_jacobsthal`), formal power series and real/complex analytic generating functions (`hasSum_primeOrderProp_mul_pow`, `hasSum_divPrimeOrderProp_mul_pow`, `hasSum_divPrimeOrderProp_mul_pow_complex`), and line-88 misattribution refutations (`not_divPrimeOrderProp_eq_jacobsthalSum`, `not_hasSum_divPrimeOrderProp_succ_eq_exp_sub`, `powerSeries_divPrimeOrderProp_ne_exp_mul_sub_one`). |
| [`Asymptotics.lean`](Papers/arxiv_2210_15355/Asymptotics.lean) | Explicit Jacobsthal factorial bounds (`inv_factorial_mul_le_primeOrderProp`, `primeOrderProp_le_two_pow_div_factorial`), logarithmic asymptotic (`tendsto_log_primeOrderProp_div`), and line-96 Stirling-deduction refutations (`tendsto_primeOrderProp_div_rpow_atTop`, `not_isEquivalent_primeOrderProp_rpow`, `not_isEquivalent_moserWymanRHS_rpow`). |
| [`MoserWyman.lean`](Papers/arxiv_2210_15355/MoserWyman.lean) | Full Moser–Wyman asymptotic via Hayman admissibility for odd primes $p \ge 3$ (`isEquivalent_primeOrderProp_moserWymanRHS`), repaired $e^{-1/4}$ factor at $p = 2$ (`isEquivalent_primeOrderProp_two_repaired`), unified asymptotic (`isEquivalent_primeOrderProp_moserWyman`), and Stirling-substituted forms. |
| [`MoserWymanTwo.lean`](Papers/arxiv_2210_15355/MoserWymanTwo.lean) | Pointwise bound `primeOrderProp_two_div_moserWymanRHS_lt` ($\rho_2(n)/\mathrm{moserWymanRHS}(2, n) < 9/10$ for $n \ge 25$) and refutation of the line-94 Moser–Wyman display at $p = 2$ (`not_tendsto_primeOrderProp_two_div_moserWymanRHS`, `not_isEquivalent_primeOrderProp_two_moserWymanRHS`). |
| [`PrePCycle.lean`](Papers/arxiv_2210_15355/PrePCycle.lean) | $p$-regular (`pRegularSet`, `pRegularProp`), $p$-singular (`pSingularSet`, `pSingularProp`), and pre-$p$-cycle (`prePCycleSet`, `prePCycleProp`) proportions, cycle-type equivalence (`mem_pRegularSet_iff_cycleType`), `[NPP10, Lemma 3.1(ii)]` identity (`prePCycleProp_eq`), and inclusion bounds. |
| [`PRegularProduct.lean`](Papers/arxiv_2210_15355/PRegularProduct.lean) | Orbital recurrence (`pRegularProp_recurrence`), exact product formula (`pRegularProp_eq_prod`), and positivity (`pRegularProp_pos`) for $s_{\neg p}(n)$. |
| [`AlgorithmicBounds.lean`](Papers/arxiv_2210_15355/AlgorithmicBounds.lean) | Explicit sandwich bounds for $s_{\neg p}(m)$ and pre-$p$-cycles (`inv_four_mul_rpow_lt_pRegularProp`, `pRegularProp_lt_three_mul_rpow`, `prePCycleProp_bounds`), strict comparisons with $p$-cycles (`pCycleProp_lt_prePCycleProp_iff`, `div_pCycleProp_prePCycleProp_gt`), $p$-singular bounds and asymptotics (`pSingularProp_gt_one_sub_three_mul`, `primeOrderProp_lt_pSingularProp_iff`, `primeOrderProp_lt_one_sub_three_mul_lt_pSingularProp`, `tendsto_pSingularProp_atTop`, `tendsto_pSingularProp_div_primeOrderProp_atTop`), and the line-106 `[BLNPS, Theorem 5.1]` refutation and repaired lower bound (`proportion_lt_coeff_sqrt_of_ten_le`, `not_blnps_positive_exponent_bound`, `blnps_transpositionProp_ge`). |

## Formalization Notes

All notes below pertain to `main.tex` (`arXiv:2210.15355v1`,
Cheryl E. Praeger & Enoch Suleiman). Every main theorem and algorithmic comparison of the paper is
proved and repaired under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Abstract Equality Range Typo (`main.tex:60`, `arXiv:2210.15355v1`)

- **Compiled statement**: The abstract (`main.tex:60`) states that
  if $n \equiv k \pmod{p}$ with $0 \le k \le p - 1$, then $\rho_p(n) \le (p \cdot k!)^{-1}$ *"with
  equality if and only if $p \le n < 2n$."*
- **Mathematical note**: For all positive integers $n$, the condition $n < 2n$ holds automatically,
  whereas equality fails whenever $n \ge 2p$. Theorem 1 (`main.tex:75`) states
  the intended condition `$p \le n < 2p$` verbatim.
- **Formal counterexamples**: `Papers.arxiv_2210_15355.not_abstract_upper_bound_eq_iff` and
  `Papers.arxiv_2210_15355.not_abstract_modEq_upper_bound_eq_iff` show at $(p, n) = (2, 4)$
  ($k = 0$) that $2 \le 4 < 2 \cdot 4$ holds while $\rho_2(4) = 3/8 \ne 1/2 = (2 \cdot 0!)^{-1}$.
- **Repairs**: Proved with `$p \le n < 2p$` in `Papers.arxiv_2210_15355.primeOrderProp_le_and_eq_iff`,
  `Papers.arxiv_2210_15355.primeOrderProp_le_and_eq_iff_modEq`,
  `Papers.arxiv_2210_15355.primeOrderProp_le_mod`, and
  `Papers.arxiv_2210_15355.card_primeOrderSet_div_le_and_eq_iff`.

### 2. Jacobsthal Finite Sum and Generating Function Attribution (`main.tex:88`, `arXiv:2210.15355v1`)

- **Compiled statement**: Section 1.1 (`main.tex:88`) writes
  $$\rho_p^*(n) = \sum_{i=1}^{[n/p]} \frac{1}{(n-ip)! i! p^i}, \qquad \sum_{n=1}^\infty \rho_p^*(n) x^n = \exp(x)(\exp(x^p/p) - 1),$$
  where $\rho_p^*(n)$ is the proportion of elements in $S_n$ satisfying $x^p = 1$.
- **Mathematical note**: The right-hand sides count permutations of exact order $p$ ($\rho_p(n)$),
  omitting the $i = 0$ identity permutation term $1/n!$. Since $\rho_p^*(n) = 1/n! + \rho_p(n)$, the
  displayed finite sum strictly undercounts $\rho_p^*(n)$ by $1/n!$ for every $n \ge 0$, and the
  generating function for $\rho_p^*(n)$ (starting at $n = 0$ or $n = 1$) is $\exp(x)\exp(x^p/p)$
  (respectively $\exp(x)\exp(x^p/p) - 1$).
- **Formal counterexamples**:
  - `Papers.arxiv_2210_15355.jacobsthalSum_lt_divPrimeOrderProp` and
    `Papers.arxiv_2210_15355.not_divPrimeOrderProp_eq_jacobsthalSum` (at $(p, n) = (2, 2)$,
    $\rho_2^*(2) = 1$ whereas $\sum_{i=1}^1 ((2 - 2i)! i! 2^i)^{-1} = 1/2$).
  - `Papers.arxiv_2210_15355.tsum_divPrimeOrderProp_succ_ne`,
    `Papers.arxiv_2210_15355.not_hasSum_divPrimeOrderProp_succ_eq_exp_sub`, and
    `Papers.arxiv_2210_15355.powerSeries_divPrimeOrderProp_ne_exp_mul_sub_one` (at $x = 1$,
    $\sum_{n=1}^\infty \rho_p^*(n) = \exp(1 + 1/p) - 1 \ne \exp(1)(\exp(1/p) - 1)$).
- **Repairs**: Exact finite-sum, formal power series, and real/complex analytic generating function
  identities for both $\rho_p(n)$ and $\rho_p^*(n)$ are proved in
  `Papers.arxiv_2210_15355.primeOrderProp_eq_sum_jacobsthal`,
  `Papers.arxiv_2210_15355.divPrimeOrderProp_eq_sum_jacobsthal`,
  `Papers.arxiv_2210_15355.powerSeries_primeOrderProp`,
  `Papers.arxiv_2210_15355.powerSeries_divPrimeOrderProp`,
  `Papers.arxiv_2210_15355.hasSum_primeOrderProp_mul_pow`,
  `Papers.arxiv_2210_15355.hasSum_divPrimeOrderProp_mul_pow`,
  `Papers.arxiv_2210_15355.hasSum_divPrimeOrderProp_succ_mul_pow`, and
  `Papers.arxiv_2210_15355.hasSum_divPrimeOrderProp_mul_pow_complex`.

### 3. Moser–Wyman Asymptotic Expression at $p = 2$ (`main.tex:94`, `arXiv:2210.15355v1`)

- **Compiled statement**: Section 1.1 (`main.tex:94`), citing
  `[MW, (3.41)]`, writes
  $$\rho_p(n) \sim \frac{1}{\sqrt{p} \cdot n!} \left(\frac{n}{e}\right)^{n(1 - 1/p)} e^{n^{1/p}}.$$
- **Mathematical note**: While this expression holds asymptotically for every odd prime $p \ge 3$
  (matching `[MW, (3.41)]`), at $p = 2$ equation (3.41) of `[MW]` carries an extra factor $e^{-1/4}$
  arising from the $n^{2/p - 1} = n^0 = 1$ contribution in the saddle-point expansion around
  $r = \sqrt{n} - 1/2$, so the displayed right-hand side differs from $\rho_2(n)$ by a constant
  factor $e^{-1/4} \approx 0.7788$. (Also note the harmless extra closing parenthesis `n(1 - 1/p))`
  in `main.tex:94`.)
- **Formal counterexamples**: `Papers.arxiv_2210_15355.primeOrderProp_two_div_moserWymanRHS_lt`
  proves that $\rho_2(n) / \mathrm{moserWymanRHS}(2, n) < 9/10$ for every $n \ge 25$, from which
  `Papers.arxiv_2210_15355.not_tendsto_primeOrderProp_two_div_moserWymanRHS` and
  `Papers.arxiv_2210_15355.not_isEquivalent_primeOrderProp_two_moserWymanRHS` refute convergence
  to $1$ and asymptotic equivalence at $p = 2$.
- **Repairs**: `Papers.arxiv_2210_15355.isEquivalent_primeOrderProp_moserWymanRHS` proves the
  displayed formula verbatim for all odd primes $p \ge 3$,
  `Papers.arxiv_2210_15355.isEquivalent_primeOrderProp_two_repaired` and
  `Papers.arxiv_2210_15355.isEquivalent_divPrimeOrderProp_two_repaired` prove the exact
  $e^{-1/4}$-corrected asymptotic at $p = 2$, and
  `Papers.arxiv_2210_15355.isEquivalent_primeOrderProp_moserWyman` gives the unified asymptotic
  across all primes $p$.

### 4. Stirling Deduction $\rho_p(n) \sim n^{-n/p}$ (`main.tex:96`, `arXiv:2210.15355v1`)

- **Compiled statement**: Section 1.1 (`main.tex:96`) states that
  combining the line-94 display with Stirling's formula $n! \sim (2\pi n)^{1/2} (n/e)^n$ shows
  $\rho_p(n) \sim n^{-n/p}$ for fixed prime $p$ as $n \to \infty$.
- **Mathematical note**: Substituting Stirling's approximation into line 94 yields
  $n^{-n/p} \cdot e^{n/p + n^{1/p}} / \sqrt{2\pi p n}$ (for $p \ge 3$, and with $e^{-1/4}$ for
  $p = 2$) rather than $n^{-n/p}$; the omitted exponentially growing factor
  $e^{n/p + n^{1/p}} / \sqrt{2\pi p n}$ causes both $\rho_p(n) / n^{-n/p}$ and
  $\mathrm{moserWymanRHS}(p, n) / n^{-n/p}$ to diverge to $+\infty$ for every prime $p$. What holds
  is the logarithmic equivalence $\log \rho_p(n) \sim -\frac{n}{p} \log n$.
- **Formal counterexamples**:
  - `Papers.arxiv_2210_15355.tendsto_primeOrderProp_div_rpow_atTop`,
    `Papers.arxiv_2210_15355.not_tendsto_primeOrderProp_div_rpow_one`, and
    `Papers.arxiv_2210_15355.not_isEquivalent_primeOrderProp_rpow`.
  - `Papers.arxiv_2210_15355.tendsto_moserWymanRHS_div_rpow_atTop` and
    `Papers.arxiv_2210_15355.not_isEquivalent_moserWymanRHS_rpow`.
- **Repairs**: `Papers.arxiv_2210_15355.tendsto_log_primeOrderProp_div` proves
  $\log \rho_p(n) / \bigl(-\frac{n}{p} \log n\bigr) \to 1$ as $n \to \infty$ for every prime $p$, and
  `Papers.arxiv_2210_15355.isEquivalent_moserWymanRHS_stirling`,
  `Papers.arxiv_2210_15355.isEquivalent_primeOrderProp_stirling_of_three_le`, and
  `Papers.arxiv_2210_15355.isEquivalent_primeOrderProp_two_stirling` give the exact
  Stirling-substituted asymptotics.

### 5. Exponent Sign in `[BLNPS, Theorem 5.1]` Citation (`main.tex:106`, `arXiv:2210.15355v1`)

- **Compiled statement**: Section 1.2 (`main.tex:106`) refers to the
  proportion of elements $b \in S_n$ of order $2f$ (for odd positive $f \le n^{18 \log n}$) with
  $b^f$ a transposition as *"at least $0.318 n^{1/2}$, `[BLNPS, Theorem 5.1]`."*
- **Mathematical note**: The exponent should carry a minus sign ($0.318 n^{-1/2}$ as in
  `[BLNPS, Theorem 5.1]`), since every proportion of a subset of $S_n$ lies in $[0, 1]$, whereas
  $0.318 n^{1/2} > 1$ for all $n \ge 10$.
- **Formal counterexamples**: `Papers.arxiv_2210_15355.proportion_lt_coeff_sqrt_of_ten_le` proves
  that $|S| / n! < 0.318 \sqrt{n}$ for every $n \ge 10$ and every subset $S \subseteq S_n$, and
  `Papers.arxiv_2210_15355.not_blnps_positive_exponent_bound` refutes the positive-exponent bound
  for `Papers.arxiv_2210_15355.blnpsTranspositionProp`.
- **Repair**: `Papers.arxiv_2210_15355.blnps_transpositionProp_ge` proves the lower bound
  $0.318 n^{-1/2} \le \mathrm{blnpsTranspositionProp}(n)$ for all $n \ge 2$.

## Canonical Upstream Carriers

- `PaperLib.GroupTheory.Order.OrderType`: `Monoid.orderSlice`, `Monoid.orderType`, `Monoid.powSolSet`, `Monoid.exponentType`
- `PaperLib.Combinatorics.Analytic.Hayman`: `PowerSeries.isEquivalent_coeff_seq_of_exp_analytic`, `PowerSeries.norm_iteratedDeriv_three_comp_circle_le`
- `PaperLib.Combinatorics.Enumerative.CentralBinomial`: `Nat.four_pow_div_sqrt_pi_mul_lt_centralBinom`
- `Mathlib.GroupTheory.Perm.Cycle.Type`, `Mathlib.GroupTheory.Perm.Fin`, `Mathlib.GroupTheory.Perm.Centralizer`: `Equiv.Perm`, `Equiv.Perm.cycleType`, `Equiv.Perm.permCongrHom`, `Equiv.Perm.decomposeFin`, `Equiv.Perm.viaEmbeddingHom`
- `Mathlib.RingTheory.PowerSeries.Exp`, `Mathlib.RingTheory.PowerSeries.Expand`, `Mathlib.Analysis.SpecialFunctions.Exponential`, `Mathlib.Analysis.SpecialFunctions.Stirling`, `Mathlib.Analysis.Asymptotics.AsymptoticEquivalent`

## Verification

```bash
lake build
lake exe runLinter --no-build
lake env .lake/build/bin/module-system Papers.arxiv_2210_15355
```
