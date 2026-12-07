# Balancing polynomials, Fibonacci numbers and some new series for $\pi$

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record the compiled mathematical statement discrepancies found while formalizing
Robert Frontczak and Kalika Prasad, *"Balancing polynomials, Fibonacci numbers and some new series
for $\pi$"* (main.tex, `arXiv:2207.09451`),
together with compiling Lean 4 counterexamples and sharp amended theorems.

### 1. Subsection 2.2: Specializations at $z = L_{2m+1}$ (`arXiv:2207.09451`)

- **Source location**: `main.tex`, Subsection 2.2, lines
  338–346, Eqs. (26)–(27) (the two specializations immediately following Eqs. (24) and (25)).
- **Note**: Substituting $z = L_{2m+1}$ into Eqs. (24) and (25),
  the source states that for $m \ge 0$,
  $$\sum_{n=0}^\infty \frac{(-1)^n}{2n+1}\frac{F_{(2m+1)(2n+1)}}{L_{2m+1}^{2n+1}}
    = \frac{1}{\sqrt{5}}\arctan\left(\sqrt{5}\frac{F_{4m+2}}{L_{2m+1}^2+1}\right)$$
  and
  $$\sum_{n=0}^\infty \frac{(-1)^n}{2n+1}\frac{L_{(2m+1)(2n+1)}}{L_{2m+1}^{2n+1}}
    = \arctan\left(\frac{L_{2m+1}^2}{L_{2m+1}^2-1}\right).$$
  Three issues arise here:
  1. By the Binet formula $L_{2m+1} = \varphi^{2m+1} - \varphi^{-(2m+1)} < \varphi^{2m+1}$ (where
     $\varphi = (1+\sqrt{5})/2$), the point $z = L_{2m+1}$ lies strictly inside the radius of
     divergence for every $m \ge 0$. Consequently, the terms grow exponentially and do not tend to
     $0$, so neither series is summable nor has convergent partial sums for any $m \in \mathbb{N}$.
  2. At $m = 0$, $L_1 = 1$, so the denominator $L_1^2 - 1$ in the second formula vanishes.
  3. Relative to Eq. (24) (denominator $z^2 - 1$) and Eq. (25)
     (denominator $z^2 + 1$), the denominator signs $+1$ and $-1$ are swapped between the two
     displays.
- **Lean counterexamples** (`Papers/arxiv_2207_09451/Section2Odd.lean`):
  - `not_summable_fib_odd_mul_odd_div_lucas_odd_pow`,
    `not_tendsto_fib_odd_mul_odd_div_lucas_odd_pow`
  - `not_summable_lucas_odd_mul_odd_div_lucas_odd_pow`,
    `not_tendsto_lucas_odd_mul_odd_div_lucas_odd_pow`
- **Amended statements** (`Papers/arxiv_2207_09451/Section2Odd.lean`): Replacing $z = L_{2m+1}$ by
  either $z = L_{2m+2}$ or $z = F_{2m+3}$ (both strictly greater than $\varphi^{2m+1}$ for all
  $m \in \mathbb{N}$) and keeping the matching denominators $z^2 - 1$ and $z^2 + 1$ yields the
  convergent identities `hasSum_fib_odd_mul_odd_div_lucas_succ_pow`,
  `hasSum_lucas_odd_mul_odd_div_lucas_succ_pow`,
  `hasSum_fib_odd_mul_odd_div_fib_odd_add_two_pow`, and
  `hasSum_lucas_odd_mul_odd_div_fib_odd_add_two_pow` (with corresponding `tsum_*` forms).

### 2. Section 3: Single-Arctangent Range for Eq. (32) (`arXiv:2207.09451`)

- **Source location**: `main.tex`, Section 3, lines 400–404, Eq. (32).
- **Note**: The source states that for all real $x > 1/3$ and $z > \lambda_1(x)^2$,
  $$\sum_{n=0}^\infty \frac{(-1)^n}{2n+1}\frac{C_{2n+1}^2(x)}{z^{2n+1}}
    = \frac{1}{4}\arctan\left(\frac{36x^2 z(z^2-1)}{z^4 - 2(36x^2-1)z^2 + 1}\right).$$
  The sum of the two component series equals $\frac{1}{4}(\arctan u_1 + \arctan u_2)$ with
  $u_k = \frac{6x\lambda_k(x)z}{z^2 - \lambda_k(x)^2} > 0$. Combining these two arctangents via
  $\arctan u_1 + \arctan u_2 = \arctan\frac{u_1 + u_2}{1 - u_1 u_2}$ requires $1 - u_1 u_2 > 0$,
  which is equivalent to $z^4 - 2(36x^2 - 1)z^2 + 1 > 0$. When
  $$\frac{1}{3} < x < \frac{1+\sqrt{5}}{6\sqrt{2}},$$
  this denominator vanishes and turns negative for values of $z$ strictly exceeding $\lambda_1(x)^2$,
  introducing a branch shift of $+\pi/4$ on the two-arctangent sum. At $(x, z) = (3/8, 11/4)$, both
  $1/3 < 3/8$ and $\lambda_1(3/8)^2 < 11/4$ hold, yet the series converges to a value strictly
  greater than $\pi/8 > 0$ while the single-arctangent right-hand side is strictly negative.
- **Lean counterexamples** (`Papers/arxiv_2207_09451/Section3.lean`):
  - `lucasBalancingPoly_sq_counterexample_admissible`
  - `not_hasSum_lucasBalancingPoly_sq_odd_div_pow_counterexample`
  - `tsum_lucasBalancingPoly_sq_odd_div_pow_ne_counterexample`
  - `exists_not_hasSum_lucasBalancingPoly_sq_odd_div_pow`
- **Amended statements** (`Papers/arxiv_2207_09451/Section3.lean`):
  - Unconditional two-arctangent identity for all $1/3 < x$ and $\lambda_1(x)^2 < \lVert z\rVert$
    (and real $\lambda_1(x)^2 < z$): `hasSum_lucasBalancingPoly_sq_odd_div_pow_two_arctan` and
    `hasSum_lucasBalancingPoly_sq_odd_div_pow_two_arctan_real`.
  - Sharp single-arctangent identity under denominator positivity
    $0 < z^4 - 2(36x^2 - 1)z^2 + 1$: `hasSum_lucasBalancingPoly_sq_odd_div_pow_real_of_pos`.
  - Unconditional single-arctangent identity for all $(1+\sqrt{5})/(6\sqrt{2}) \le x$ and
    $\lambda_1(x)^2 < z$: `hasSum_lucasBalancingPoly_sq_odd_div_pow_real`.

### 3. Section 3: Squared Even-Index Lucas Identity at $m = 0$ (`arXiv:2207.09451`)

- **Source location**: `main.tex`, Section 3, lines 437–446,
  Eq. (37).
- **Note**: Setting $x = L_{2m}/6$ in Eq. (32), Eq. (37) writes
  $$\sum_{n=0}^\infty \frac{(-1)^n}{2n+1}\frac{L_{2m(2n+1)}^2}{z^{2n+1}}
    = \arctan\left(\frac{L_{2m}^2 z(z^2-1)}{z^4 - 2(L_{2m}^2-1)z^2 + 1}\right)$$
  without excluding $m = 0$ or the regime $1 < z \le 1 + \sqrt{2}$. At $m = 0$, $L_0/6 = 1/3$ lies
  at the degenerate threshold $\lambda_1(1/3) = 1$, and for $1 < z \le 1 + \sqrt{2}$ we have
  $z^4 - 6z^2 + 1 \le 0$. In particular, at $(m, z) = (0, 2)$ we have $\varphi^{4\cdot 0} = 1 < 2$,
  yet the series sums to $4\arctan(1/2) > \pi/2 > 0$ whereas the right-hand side is negative.
  (The subsequent specialization at $m = 0$ in Theorem 7, Eq. (45),
  uses $z = 1 + \sqrt{2} + \sqrt{4 + 2\sqrt{2}} > 1 + \sqrt{2}$ and holds as stated.)
- **Lean counterexamples** (`Papers/arxiv_2207_09451/Section3.lean`):
  - `not_hasSum_lucas_even_sq_odd_div_pow_zero_two`
  - `tsum_lucas_even_sq_odd_div_pow_zero_two_ne`
  - `exists_not_hasSum_lucas_even_sq_odd_div_pow`
- **Amended statements** (`Papers/arxiv_2207_09451/Section3.lean`):
  - At $m = 0$ on the sharp range $1 + \sqrt{2} < z$:
    `hasSum_lucas_even_sq_odd_div_pow_real_zero`.
  - For all $m \in \mathbb{N}$ and $\varphi^{4m} < z$ under denominator positivity
    $0 < z^4 - 2(L_{2m}^2 - 1)z^2 + 1$: `hasSum_lucas_even_sq_odd_div_pow_real_of_pos`.
  - Unconditionally for all $1 \le m$ and $\varphi^{4m} < z$:
    `hasSum_lucas_even_sq_odd_div_pow_real`.

## Source & Attribution

- **Title**: *Balancing polynomials, Fibonacci numbers and some new series for $\pi$*
- **Author(s)**: Robert Frontczak, Kalika Prasad
- **Copyright**: Copyright © 2022 Robert Frontczak, Kalika Prasad (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2207.09451 (`arXiv:2207.09451v1`); arXiv math.NT (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Scope

This Lean 4 formalization covers all mathematical definitions, polynomial and Binet identities,
infinite series evaluations, quartic root analyses, theorems, corollaries, and remarks in
**Sections 1–4** of main.tex (`arXiv:2207.09451`),
inside `namespace Papers.arxiv_2207_09451` and proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

- **Omitted non-symbolic material**: **Section 6** (*Appendix: Numerical experiments*, Tables 1–4)
  consists of numerical partial-sum approximations computed in IEEE-754 double-precision MATLAB
  arithmetic rather than formal theorems, and is omitted from formalization.
- **Statement discrepancies and repairs**: Three compiled statements in `arXiv:2207.09451`
  (Subsection 2.2 Eqs. (26)–(27) at $z = L_{2m+1}$, Section 3 Eq. (32) for $1/3 < x < (1+\sqrt{5})/(6\sqrt{2})$,
  and Section 3 Eq. (37) at $m = 0$ on $1 < z \le 1 + \sqrt{2}$) fail as stated without extra
  domain restrictions; compiling Lean counterexamples and sharp amended theorems are documented in
  `## Formalization Notes`.

## Module Overview and Source Mapping

| Module | Contents & Source Correspondence |
|:--- |:--- |
| [Papers/arxiv_2207_09451.lean](Papers/arxiv_2207_09451/) | Umbrella module re-exporting all eight submodules |
| [ArctanLog.lean](Papers/arxiv_2207_09451/ArctanLog.lean) | Complex $\log$/$\arctan$ addition and subtraction identities on $\|w\| < 1$, Chen's modulo-4 subseries (Eq. (50)), special $\arctan$ evaluations, and real-part series transfer |
| [Balancing.lean](Papers/arxiv_2207_09451/Balancing.lean) | Section 1: balancing and Lucas-balancing polynomials $B_n(x), C_n(x)$ (Eq. (5)), integer sequences $B_n, C_n$, Chebyshev and Lucas-sequence identities, Binet formulas (Eq. (6)), Fibonacci/Lucas specializations (Eqs. (7)–(8)), Catalan identities, and golden-ratio bounds |
| [Section2.lean](Papers/arxiv_2207_09451/Section2.lean) | Section 2 & Subsection 2.1: Theorem 1 (Eqs. (9)–(10)), Corollary 2 (Eq. (13)), Remark 3 (including Mező's logarithmic Lucas series), even-index Fibonacci and Lucas series (Eqs. (14)–(15)), specializations at $z = L_{2m}$ and $z = F_{2m+2}$, quadratic root bounds, and Theorems 4–5 (Eqs. (20)–(23)) |
| [Section2Odd.lean](Papers/arxiv_2207_09451/Section2Odd.lean) | Subsection 2.2 & Section 1 Eq. (1): odd-index Fibonacci and Lucas series (Eqs. (24)–(25)), $z = L_{2m+1}$ divergence counterexamples and repaired $z = L_{2m+2}$, $z = F_{2m+3}$ theorems, root analyses, Castellanos' odd-Fibonacci series (Eq. (1)), and Theorem 6 (Eqs. (28)–(30)) |
| [Section3Quartics.lean](Papers/arxiv_2207_09451/Section3Quartics.lean) | Sections 1 & 3: generic skew-palindromic quartic solver, $x = 1$ quartic root characterizations and bounds (Eqs. (33)–(34)), even-index Lucas quartic (Eq. (38), Eq. (44)), even-index Fibonacci quartic (Eq. (39)), and Castellanos' squared odd-Fibonacci parameter (Eqs. (3)–(4)) |
| [Section3.lean](Papers/arxiv_2207_09451/Section3.lean) | Section 3: squared balancing series (Eq. (31)), squared Lucas-balancing series (Eq. (32): two-arctan form, sharp single-arctan repair, and `(3/8, 11/4)` counterexample), squared even-index Fibonacci/Lucas series (Eqs. (36)–(37), `(0, 2)` counterexample, and repairs), and squared odd-index Fibonacci general identity |
| [Section3Series.lean](Papers/arxiv_2207_09451/Section3Series.lean) | Section 3 & Sections 1–2: $x = 1$ squared Lucas-balancing $\pi/16$ series (Eq. (35)), non-convergence of arctangent-$1$ roots for $B_{2n+1}^2$ and $F_{2m(2n+1)}^2$, Castellanos' squared odd-Fibonacci $\pi/20$ series (Eqs. (3)–(4)), Remark 3 (unnumbered comparison display), and Theorem 7 (Eqs. (43)–(46)) |
| [Section4.lean](Papers/arxiv_2207_09451/Section4.lean) | Section 4: Theorem 8 (Eqs. (48)–(49)), degenerate $x = 1/3$ boundary, four $x = 1$ subseries for $\pi/3$ and $\pi/6$ (Eqs. (51)–(54)), and Theorems 9–12 (Eqs. (55)–(59)) |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2207_09451
lake exe axioms --module Papers.arxiv_2207_09451
```
