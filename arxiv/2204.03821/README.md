# Formalization of Reynolds & Stauffer (`arXiv:2204.03821v1`)

## Source & Attribution

- **Title**: *Sum of the Hurwitz-Lerch Zeta Function over Prime Numbers: Derivation and Evaluation*
- **Author(s)**: Robert Reynolds, Allan Stauffer
- **Copyright**: Copyright © 2022 Robert Reynolds, Allan Stauffer (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2204.03821 (`arXiv:2204.03821v1`); arXiv math.GM (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview & Scope

This formalization establishes the main theorem and every specialization in Section 5 of Reynolds and Stauffer (`arXiv:2204.03821v1`, `main.tex`) in Lean 4 (`v4.36.0`) **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), isolated inside `namespace Papers.arxiv_2204_03821` and stated on canonical `Mathlib` and `PaperLib` carriers:

- `hurwitzLerchZeta (z s a : ℂ) : ℂ` (`PaperLib.NumberTheory.LSeries.HurwitzLerchZeta`),
- `DirichletBeta.catalanConstant : ℝ` (`PaperLib.NumberTheory.DirichletBeta.Values`),
- `Complex.exp`, `Complex.log`, `Complex.cpow`, `Complex.cos`, `Complex.tan` (`Mathlib`).

### Scope & Domain Hypotheses

In the preprint, Theorem 5.1 (Eq. (5.1)) is derived heuristically via open contour integrals (Sections 3–4) and stated without convergence, branch-cut, or coprimality restrictions (`n ≠ 2`, `¬ n ∣ q`). In our formalization:

1. **Direct series & Abel-limit proofs under standard Lean axioms**: Rather than postulating unverified contour-integral transformations, we prove the reduced prime-indexed Hurwitz–Lerch sum (`sum_range_exp_mul_hurwitzLerchZeta_prime_shift`, `sum_range_exp_mul_hurwitzLerchZeta_prime`) and Theorem 5.1 / Eq. (5.1) (`theorem_fslf`) directly on the Hurwitz–Lerch series convergence domain `0 < m.im ∨ (0 ≤ m.im ∧ k.re < -1)` using prime root-of-unity orthogonality (`sum_exp_two_pi_I_mul_div_prime`) and residue-class `HasSum` re-indexing (`hasSum_reindex_dvd_succ`).
2. **Exact parameter hypotheses**: Following the analysis in [Formalization Notes](#formalization-notes), we require `Nat.Prime n`, `n ≠ 2` (odd prime), `¬ n ∣ q` (replacing the weaker `n ≠ q`), pole avoidance `(y : ℂ) + v ≠ 0` for all `y : ℕ`, and nonvanishing cosines in trigonometric specializations.
3. **Example 5.4 branch-cut treatment**: Because `(w ^ (2 * I * π))` uses the principal complex power (`Complex.cpow`), Example 5.4 is proved both under the general principal-logarithm phase alignment condition `∑ p ∈ Finset.range n, (Complex.log ...).im ∈ Set.Ioc (-π) π` (`example_exp_tan_cpow_prod_of_log_sum_im_mem`) and unconditionally on the real interval `|x| < π / (2 * n)` (`example_exp_tan_cpow_prod_of_abs_lt`).

## Module & Declaration Map

| Source (`main.tex`, `arXiv:2204.03821v1`) | Module | Lean Declaration(s) (`Papers.arxiv_2204_03821`) |
| :--- | :--- | :--- |
| Trigonometric notation (`sec`) & shifted parameters (`1 - i log(a)/2`, `1 - i log(a)/(2n)`) | [`Basic.lean`](Papers/arxiv_2204_03821/Basic.lean) | `sec`, `lerchShiftLeft`, `lerchShiftRight` |
| Prime root-of-unity sum & residue-class series re-indexing | [`Basic.lean`](Papers/arxiv_2204_03821/Basic.lean) | `sum_exp_two_pi_I_mul_div_prime`, `neg_one_pow_prime_mul_succ_sub_one`, `hasSum_reindex_dvd_succ` |
| Theorem 5.1 / Eq. (5.1) (`main.tex:195-204`) | [`MainTheorem.lean`](Papers/arxiv_2204_03821/MainTheorem.lean) | `sum_range_exp_mul_hurwitzLerchZeta_prime_shift`, `sum_range_exp_mul_hurwitzLerchZeta_prime`, `theorem_fslf` |
| Example 5.2 (`main.tex:209-214`, degenerate `k = 0` tangent sum) | [`MainTheorem.lean`](Papers/arxiv_2204_03821/MainTheorem.lean) | `one_sub_two_mul_exp_div_one_add_exp_eq_neg_I_mul_tan`, `sum_range_tan_prime_of_im_nonneg`, `sum_range_tan_prime` |
| Odd-prime cosine product & Example 5.3 (`main.tex:219-227`) | [`Examples.lean`](Papers/arxiv_2204_03821/Examples.lean) | `prod_range_cos_prime`, `example_cos_cubed_sec_sq_sec_prod` |
| Example 5.4 (`main.tex:232-240`) | [`Examples.lean`](Papers/arxiv_2204_03821/Examples.lean) | `tan_two_mul_sub_tan`, `example_exp_tan_cpow_prod_of_log_sum_im_mem`, `example_exp_tan_cpow_prod_of_abs_lt` |
| Example 5.5 (`main.tex:245-250`, repaired) | [`Examples.lean`](Papers/arxiv_2204_03821/Examples.lean) | `example_cos_sec_prod` |
| Example 5.6 (`main.tex:255-261`, Catalan's constant $K$) | [`Examples.lean`](Papers/arxiv_2204_03821/Examples.lean) | `example_catalan_constant_sum` |
| Example 5.7 (`main.tex:266-272`, 3-term recurrence) | [`Examples.lean`](Papers/arxiv_2204_03821/Examples.lean) | `example_three_step_recurrence` |
| Statement discrepancy counterexamples & non-vacuity witnesses | [`Counterexamples.lean`](Papers/arxiv_2204_03821/Counterexamples.lean) | `counterexample_even_prime_two`, `counterexample_prime_divides_q`, `counterexample_example_5_5_spurious_exp`, `counterexample_example_5_4_branch_cut`, `counterexample_example_5_4_ne`, `nonvacuity_theorem_fslf`, `nonvacuity_sum_range_tan_prime`, `nonvacuity_example_three_step_recurrence` |

See [Formalization Notes](#formalization-notes) for detailed mathematical notes on the statement discrepancies in `arXiv:2204.03821v1`.

## Formalization Notes

This section records mathematical discrepancies encountered when formalizing the compiled LaTeX source `main.tex` (`arXiv:2204.03821v1`, Robert Reynolds and Allan Stauffer, *"Sum of the Hurwitz-Lerch Zeta Function over Prime Numbers: Derivation and Evaluation"*, 2022). Each mathematical counterexample below is formally verified in Lean 4 in [`Counterexamples.lean`](Papers/arxiv_2204_03821/Counterexamples.lean) under standard Lean axioms.

### 1. Exclusion of the Even Prime $n = 2$ (Theorem 5.1 / Eq. (5.1), `main.tex:196`, and Examples 5.2–5.6)

- **Source statement**: Theorem 5.1 (Eq. (5.1), `main.tex:196`) and its specializations in Section 5 (`main.tex:209-261`) state the identities for "$n$ any prime number".
- **Discrepancy**: The parity identity $(-1)^{n(r+1)-1} = (-1)^r$ used in re-indexing the alternating series holds if and only if $n$ is odd (`n ≠ 2`). For the even prime $n = 2$, the identities fail. For instance, in Example 5.2 (`main.tex:212`) at $n = 2, q = 1, m = \pi / 6$:
  $$\tan\left(\frac{\pi}{6}\right) + \tan\left(\frac{\pi}{6} + \frac{\pi}{2}\right) = \frac{1}{\sqrt{3}} - \sqrt{3} = -\frac{2}{\sqrt{3}} \neq 2 \tan\left(\frac{\pi}{3}\right) = 2\sqrt{3}.$$
- **Resolution & Counterexample**: All prime-indexed theorems add the hypothesis `hn2 : n ≠ 2`. Verified in `counterexample_even_prime_two` ([`Counterexamples.lean`](Papers/arxiv_2204_03821/Counterexamples.lean)).

### 2. Coprimality Condition $\neg (n \mid q)$ vs. $n \neq q$ (Theorem 5.1 / Eq. (5.1), `main.tex:196`, and Examples 5.2–5.7)

- **Source statement**: Theorem 5.1 (Eq. (5.1), `main.tex:196`) assumes "$q \in \mathbb{Z}_+$, $n$ any prime number and $n \neq q$".
- **Discrepancy**: Whenever $n \mid q$ (even when $n \neq q$, such as $n = 3, q = 6$), the $n$-th roots of unity $e^{2\pi i p q / n}$ all equal $1$, so the root-of-unity sum $\sum_{p=0}^{n-1} e^{2\pi i (y+1) p q / n}$ equals $n$ for every $y \ge 0$ instead of filtering to $n \mid y + 1$. For example, in Example 5.2 (`main.tex:212`) at $n = 3, q = 6, m = \pi / 9$:
  $$\sum_{p=0}^{2} \tan\left(\frac{\pi}{9} + 2\pi p\right) = 3 \tan\left(\frac{\pi}{9}\right) \neq 3 \tan\left(\frac{\pi}{3}\right).$$
- **Resolution & Counterexample**: Theorem 5.1 and Examples 5.2–5.6 require `hq : ¬ n ∣ q` (matching the condition $q \neq 3n$ noted in Example 5.7 at `main.tex:274`). Verified in `counterexample_prime_divides_q` ([`Counterexamples.lean`](Papers/arxiv_2204_03821/Counterexamples.lean)).

### 3. Spurious Exponential Prefactor in Example 5.5 (`main.tex:247`)

- **Source statement**: Example 5.5 (`main.tex:247`) prints
  $$\prod_{p=0}^{n-1} \cos\left(m + \frac{\pi p q}{n}\right) \sec\left(\frac{\pi p q}{n} + r\right) = e^{i (n - 1)(m - r)} \cos(m n) \sec(n r).$$
- **Discrepancy**: By the odd-prime cosine product identity (`prod_range_cos_prime`),
  $$\prod_{p=0}^{n-1} \cos\left(z + \frac{\pi p q}{n}\right) = (-1)^{q(n-1)/2} 2^{1 - n} \cos(n z).$$
  Taking the ratio of this product at $z = m$ and $z = r$ cancels the common nonzero prefactor $(-1)^{q(n-1)/2} 2^{1 - n}$ completely, leaving $\cos(m n) \sec(n r)$ with **no** exponential factor $e^{i(n-1)(m-r)}$. At $n = 3, q = 1, m = 0, r = \pi / 9$, the left-hand side equals $\cos(0)\sec(\pi / 3) = 2$, whereas the printed right-hand side equals $2 e^{-2 i \pi / 9} \neq 2$.
- **Resolution & Counterexample**: `example_cos_sec_prod` ([`Examples.lean`](Papers/arxiv_2204_03821/Examples.lean)) proves the corrected identity $\prod_{p=0}^{n-1} \cos(m + \pi p q / n) \sec(\pi p q / n + r) = \cos(m n)\sec(n r)$, and `counterexample_example_5_5_spurious_exp` ([`Counterexamples.lean`](Papers/arxiv_2204_03821/Counterexamples.lean)) disproves the printed formula with the $e^{i(n-1)(m-r)}$ factor.

### 4. Principal-Branch Monodromy in Example 5.4 (`main.tex:233-239`)

- **Source statement**: Example 5.4 (`main.tex:233-239`) writes
  $$\prod_{p=0}^{n-1} e^{4 \tan(\frac{\pi p q}{n} + x) - 4 \tan(\frac{\pi p q}{n} + \frac{x}{2})} \left(\cos\left(\frac{\pi p q}{n} + \frac{x}{2}\right) \sec\left(\frac{\pi p q}{n} + x\right)\right)^{2 i \pi} = \left(\cos\left(\frac{n x}{2}\right) \sec(n x)\right)^{2 i \pi} e^{4 n \tan(\frac{n x}{2}) \sec(n x)}$$
  for unrestricted $x$.
- **Discrepancy**: For the single-valued principal complex power $w^{2 i \pi} = \exp(2 i \pi \operatorname{Log} w)$, the identity $\prod_{p=0}^{n-1} w_p^{2 i \pi} = (\prod_{p=0}^{n-1} w_p)^{2 i \pi}$ holds if and only if $\sum_{p=0}^{n-1} \operatorname{Im}(\operatorname{Log} w_p) \in (-\pi, \pi]$. Without a branch-cut restriction, individual factors $w_p$ can cross the negative real axis ($\arg w_p = \pi$), introducing factors of $e^{-2\pi^2}$. Specifically, at $n = 5, q = 1, x = 4\pi / 5$, the two factors $p = 0$ and $p = 4$ are strictly negative real numbers while $p = 1, 2, 3$ are strictly positive real numbers, so the left-hand side differs from the right-hand side by a factor of $e^{-4\pi^2} \neq 1$.
- **Resolution & Counterexample**: `example_exp_tan_cpow_prod_of_log_sum_im_mem` ([`Examples.lean`](Papers/arxiv_2204_03821/Examples.lean)) proves Example 5.4 under the exact principal-branch phase condition `∑ p, (Complex.log (w p)).im ∈ Set.Ioc (-π) π`, `example_exp_tan_cpow_prod_of_abs_lt` ([`Examples.lean`](Papers/arxiv_2204_03821/Examples.lean)) proves it unconditionally on the real interval `|x| < π / (2 * n)`, and `counterexample_example_5_4_branch_cut` / `counterexample_example_5_4_ne` ([`Counterexamples.lean`](Papers/arxiv_2204_03821/Counterexamples.lean)) verify the exact $e^{-4\pi^2}$ discrepancy and inequality at $n = 5, q = 1, x = 4\pi / 5$.

### 5. Additional Proof-Prose Typos in Section 5 (`main.tex:263` and `main.tex:274`)

- **Example 5.6 (`main.tex:263`)**: The proof prose instructs to "set $a = -n, m = \pi / n$" in Theorem 5.1 (Eq. (5.1)). Setting $a = -n$ gives third parameter $1 - \frac{i \log(-n)}{2n} = 1 + \frac{\pi}{2n} - \frac{i \log n}{2n} \neq 1 - \frac{n}{2}$; the intended substitution is $\log a = -i n$ (i.e., $a = e^{-i n}$), which yields $1 - \frac{i \log a}{2} = 1 - \frac{n}{2}$ on the left and $1 - \frac{i \log a}{2n} = \frac{1}{2}$ on the right, giving $4 K$. `example_catalan_constant_sum` ([`Examples.lean`](Papers/arxiv_2204_03821/Examples.lean)) proves the exact stated Eq. (5.6) (`main.tex:258-260`) cleanly.
- **Example 5.7 (`main.tex:274`)**: The proof prose sets "$n = 3, m = \log(z)/(2i), k = -s, a = e^{2i(a-1)}$", which introduces a singular logarithm at $z = 0$ and overwrites the symbol $a$. `example_three_step_recurrence` ([`Examples.lean`](Papers/arxiv_2204_03821/Examples.lean)) proves the three-term recurrence directly for all $z, s, a \in \mathbb{C}$ in the convergence region (`‖z‖ < 1 ∨ (‖z‖ ≤ 1 ∧ 1 < s.re)`) without taking $\log z$.
