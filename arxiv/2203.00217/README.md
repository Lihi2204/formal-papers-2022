# Some Results on Degenerate Fubini and Degenerate Bell Polynomials

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Taekyun Kim** and **Dae San Kim**, *"Some results on degenerate Fubini and
degenerate Bell polynomials"*, `arXiv:2203.00217v1` (2022).

## Formalization Notes

The notes below record two minor typographical discrepancies in the displayed theorem statements of
Taekyun Kim and Dae San Kim, *"Some results on degenerate Fubini and degenerate Bell polynomials"*,
`arXiv:2203.00217v1` (`main.tex`, submitted 28 February 2022), along
with brief notes on standard analytic and algebraic domain conventions made explicit in Lean 4.

### Note

#### 1. Subscript in Theorem 1 (`main.tex`, line 184, `arXiv:2203.00217v1`)

- **Printed statement**: Theorem 1 displays
  $$\sum_{k=0}^{n} \binom{n}{k} \phi_{n,k}(x) (1)_{n-k,\lambda}
    = \frac{1}{x} \phi_{n+1,\lambda}(x)
      + n\lambda \sum_{k=0}^{n-1} \binom{n-1}{k} \phi_{k,\lambda}(x) (1)_{n-k,\lambda}.$$
- **Context and discrepancy**: In Eq. `(19)` (`main.tex`, lines 177–179) immediately preceding
  Theorem 1, the authors derive
  $$\phi_{n+1,\lambda}(x)
    = x \sum_{k=0}^{n} \binom{n}{k} \phi_{k,\lambda}(x) (1)_{n-k,\lambda}
      - n x \lambda \sum_{k=0}^{n-1} \binom{n-1}{k} \phi_{k,\lambda}(x) (1)_{n-k,\lambda},$$
  and Theorem 2 (`main.tex`, lines 187–193) immediately substitutes Eq. `(15)` for
  $\sum_{k=0}^{n} \binom{n}{k} \phi_{k,\lambda}(x) (1)_{n-k,\lambda}$ into the left-hand side of
  Theorem 1. In Theorem 1 itself, $\phi_{n,k}(x)$ is a typographical slip for $\phi_{k,\lambda}(x)$.
  If $\phi_{n,k}(x)$ is read literally as the degree-$n$ degenerate Bell polynomial with parameter
  $k$, then at $(n, \lambda, x) = (1, 0, 2)$ (with $x = 2 \neq 0$) the left-hand side equals
  $\phi_{1,0}(2) + \phi_{1,1}(2) = 2 + 2 = 4$, whereas the right-hand side equals
  $\frac{1}{2}\phi_{2,0}(2) = \frac{1}{2}(2 + 4) = 3$.
- **Lean counterexample and formalized statement**:
  - Disproof of the literal subscript reading:
    `Papers.arxiv_2203_00217.counterexample_theorem1_literal_subscript`
    (`Papers/arxiv_2203_00217/BellIdentities.lean`).
  - Formalized Theorem 1 (with $\phi_{k,\lambda}(x)$):
    `Papers.arxiv_2203_00217.sum_choose_degenerateBellPoly_mul_degenerateDescFactorial`
    (`Papers/arxiv_2203_00217/BellIdentities.lean`).

#### 2. Power-Series Variable on the Left-Hand Side of Theorem 4 (`main.tex`, line 244, `arXiv:2203.00217v1`)

- **Printed statement**: Theorem 4 displays
  $$\sum_{n=1}^{\infty} \Big((1)_{p,\lambda} + (2)_{p,\lambda} + \cdots + (n)_{p,\lambda}\Big)
      \frac{t^n}{n!}
    = e^x \phi_{p,\lambda}(x) + e^x \int_0^x \phi_{p,\lambda}(t)\,\mathrm{d}t.$$
- **Context and discrepancy**: Theorem 4 combines Eq. `(21)` (`main.tex`, lines 198–200, defining
  $Y_\lambda(x, p) = \sum_{n=1}^\infty ((1)_{p,\lambda} + \cdots + (n)_{p,\lambda}) \frac{x^n}{n!}$),
  Eq. `(24)` ($y_{p,\lambda}(x) = Y_\lambda(x, p) - e^x \phi_{p,\lambda}(x)$), and Eq. `(29)`
  ($y_{p,\lambda}(x) = e^x \int_0^x \phi_{p,\lambda}(t)\,\mathrm{d}t$), and is restated verbatim as
  Eq. `(32)` (`main.tex`, line 264) and used in Theorem 6 (`main.tex`, line 273) with $\frac{x^n}{n!}$.
  On the left-hand side of Theorem 4, $\frac{t^n}{n!}$ is a typographical slip for $\frac{x^n}{n!}$
  (on the right-hand side, $t$ is the dummy variable of integration). Treated with an independent
  variable $t$, the equality fails at $(p, \lambda, t, x) = (1, 0, 0, 1)$, where the left-hand side
  is $0$ and the right-hand side is $\frac{3}{2} e$.
- **Lean counterexample and formalized statement**:
  - Disproof of the independent-$t$ reading:
    `Papers.arxiv_2203_00217.counterexample_theorem4_literal_var`
    (`Papers/arxiv_2203_00217/BellIdentities.lean`).
  - Formalized Theorem 4 (with $\frac{x^n}{n!}$):
    `Papers.arxiv_2203_00217.hasSum_fallingFactorialSum_div_factorial_eq_bell_integral` and
    `Papers.arxiv_2203_00217.tsum_fallingFactorialSum_div_factorial_eq_bell_integral`
    (`Papers/arxiv_2203_00217/BellIdentities.lean`).

### Routine Formalization Conventions

- **Positive integers vs nonnegative integers**: Following standard Korean combinatorics usage, the
  preprint writes $p \in \mathbb{N}$ for positive integers ($p \ge 1$, cf. line 202 *"where $p$ is a
  positive integer"* and line 281 *"for $p \ge 1$"*) and writes $n \in \mathbb{Z}$ with $n \ge 0$
  for nonnegative integers. Since Lean's `ℕ` includes `0`, statements quantified over $p \in
  \mathbb{N}$ carry the explicit hypothesis `1 ≤ p` whenever $p = 0$ is excluded (Proposition 3,
  Theorems 4, 5, 6, the second identity of Theorem 8, Corollary 9, and Theorem 12). In Theorem 7
  (`main.tex`, line 293), the preprint prints $p \in \mathbb{Z}$ (omitting $p \ge 0$) after deriving
  Eq. `(34)` for $p \in \mathbb{N}$; since $(k)_{p,\lambda}$ and $\phi_{p,\lambda}$ in Eqs. `(1)`
  and `(3)` are defined for nonnegative integer indices $p \ge 0$, Theorems 7 and 11 hold for all
  nonnegative integers `p : ℕ` (including `p = 0`) and are proved in that generality.
- **Analytic convergence and nonzero denominators**: Standard tacit conditions are stated explicitly
  in Lean signatures: `x ≠ 0` when dividing by $x$ in Theorems 1 and 2; `lam ≠ 0` when writing
  $(1)_{n, 1/\lambda}$ explicitly in Eqs. `(7)`, `(8)`, and `(39)`; and `|x| < 1` (or `|t| < 1`) for
  convergent real ordinary generating series in Eqs. `(7)`–`(9)`, `(39)`, Theorem 8, Corollary 9,
  Theorem 11, and Theorem 12 (each provided in both `HasSum` and `tsum` forms). In Section 1 prose
  remarks, lines 99 and 110 print $\lim_{n \to \infty} \phi_{n,\lambda}(x) = \phi_n(x)$ and
  $\lim_{\lambda \to 9} S_{1,\lambda}(n,k) = S_1(n,k)$ for the classical $\lambda \to 0$ limits,
  which are formalized as `tendsto_degenerateBellPoly_zero` and
  `tendsto_kimDegenerateStirlingFirst_zero`.

## Source & Attribution

- **Title**: *Some results on degenerate Fubini and degenerate Bell polynomials*
- **Author(s)**: Taekyun Kim, Dae San Kim
- **Copyright**: Copyright © 2022 Taekyun Kim, Dae San Kim (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2203.00217 (`arXiv:2203.00217v1`, submitted 28 February 2022); arXiv `math.NT` (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, recalled generating-function and basis identities, propositions, theorems, and
corollaries in Sections 1 and 2 of `arXiv:2203.00217v1` (Section 3 consists solely of concluding
remarks) are formalized and proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`). No external megatheorems and no unproven conjecture hypotheses
are used.

All paper-specific declarations are placed in `namespace Papers.arxiv_2203_00217` and build
directly on canonical polynomial (`Polynomial`), formal power-series (`PowerSeries`), differential
(`deriv`, `iteratedDeriv`), integral (`intervalIntegral`), and infinite-series (`HasSum`, `tsum`)
structures over commutative rings, fields, and `ℝ`/`ℂ`.

## Module Layout & Source Correspondence

| Module | Source Coverage (`main.tex`) | Principal Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2203_00217/Preliminaries.lean` | Section 1, Eqs. `(1)`–`(12)` & Section 2, Eq. `(39)` | `ordinaryBellPoly`, `ordinaryBell`, `hasSum_ordinaryBellPoly`, `tendsto_degenerateBellPoly_zero`, `kimDegenerateStirlingFirst`, `descFactorial_eq_sum_kimDegenerateStirlingFirst`, `sum_kimDegenerateStirlingFirst_mul_degenerateStirlingSecond`, `degenerateLog`, `formalDegenerateLog`, `degenerateLog_degenerateExp`, `degenerateExp_degenerateLog`, `hasSum_degenerateLog_one_add`, `formalDegenerateLog_pow_eq_kimDegenerateStirlingFirst`, `hasSum_kimDegenerateStirlingFirst_div_factorial`, `degeneratePolylog`, `hasSum_degeneratePolylog`, `degeneratePolylog_one`, `tendsto_degeneratePolylog_zero`, `hasSum_inv_one_sub_mul_degeneratePolylog` |
| `Papers/arxiv_2203_00217/Operators.lean` | Section 1, Eq. `(13)`; Section 2, Eqs. `(30)`–`(31)` (**Theorem 5**), Eqs. `(40)`–`(41)` (**Theorem 10**) | `fallingFactorialSum`, `fallingFactorialSum_eq_sum_stirlingSecond`, `hasSum_dobinski_degenerateBellPoly`, `degenerateBellPoly_eq_exp_neg_mul_tsum`, `eulerDerivOp`, `degEulerDerivOp`, `degEulerDerivOpRight`, `degEulerDerivOpRight_eq_degEulerDerivOp`, `degEulerDerivOp_exp`, `degEulerDerivOp_exp_eq_tsum_and_bell`, `degEulerDerivOp_inv_one_sub_pow`, `pochhammerDerivOp`, `pochhammerDerivPoly`, `pochhammerDerivOp_degenerateFubiniPoly`, `pochhammerDerivOp_degenerateFubiniPoly_eq_order` |
| `Papers/arxiv_2203_00217/BellIdentities.lean` | Section 2, Eqs. `(14)`–`(29)`, `(32)`–`(34)`, **Theorems 1, 2**, **Proposition 3**, **Theorems 4, 6, 7** | `derivative_degenerateBell`, `deriv_degenerateBellPoly_eq_sum_sub`, `deriv_degenerateBellPoly_eq_sum_range`, `degenerateBellPoly_succ`, `degenerateDescFactorial_one_sub`, `degenerateBellPoly_succ_eq_sub`, `sum_choose_degenerateBellPoly_mul_degenerateDescFactorial`, `one_div_mul_degenerateBellPoly_succ`, `fallingFactorialSumEGF`, `hasSum_fallingFactorialSumEGF_exp_sub`, `shiftedFallingFactorialSumEGF`, `hasSum_shiftedFallingFactorialSumEGF`, `deriv_shiftedFallingFactorialSumEGF_sub`, `hasSum_fallingFactorialSum_div_factorial_eq_bell_integral`, `hasSum_fallingFactorialSum_div_factorial_eq_stirling`, `hasSum_fallingFactorialSum_div_factorial_eq_bell_div_integral` |
| `Papers/arxiv_2203_00217/FubiniIdentities.lean` | Section 2, Eqs. `(35)`–`(38)`, `(42)`–`(45)`, **Theorem 8**, **Corollary 9**, **Theorems 11, 12** | `degEulerDerivOp_one_div_one_sub_eq_tsum_and_fubini`, `hasSum_fallingFactorialSum_mul_pow`, `hasSum_degenerateDescFactorial_mul_inv_one_sub_sub_geom`, `degEulerDerivOp_inv_one_sub_pow_eq_tsum_and_pochhammerDerivOp`, `hasSum_fallingFactorialSum_mul_choose_pow`, `hasSum_degenerateFubini_diff_eq`, `degenerateFubini_diff_eq_tsum`, `exists_fubiniIdentities_witness` |
| `Papers/arxiv_2203_00217.lean` | Paper umbrella | Re-exports all four modules above |

## Statement Notes

Two minor typographical slips in the displayed statements of Theorem 1 ($\phi_{n,k}(x)$ printed for
$\phi_{k,\lambda}(x)$) and Theorem 4 ($\frac{t^n}{n!}$ printed on the left-hand side for
$\frac{x^n}{n!}$), together with concrete Lean counterexamples to the literal printed readings and
notes on explicit domain hypotheses, are documented in `## Formalization Notes`.
