module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taekyun Kim, Dae San Kim, "Some formulas for
   fully degenerate Bernoulli numbers and polynomials", arXiv:2202.04819,
   https://arxiv.org/abs/2202.04819. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2202_04819.DegenerateStirlingSecond
public import Papers.arxiv_2202_04819.DegenerateBernoulliSeries
public import Papers.arxiv_2202_04819.DegenerateBernoulliAnalytic
public import Papers.arxiv_2202_04819.DegenerateFubini
public import Papers.arxiv_2202_04819.FullyDegenerateFormulas
public import Papers.arxiv_2202_04819.DegeneratePolyBernoulliFormulas

/-!
# Some Formulas for Fully Degenerate Bernoulli Numbers and Polynomials

Complete Lean 4 formalization of Taekyun Kim and Dae San Kim,
*"Some formulas for fully degenerate Bernoulli numbers and polynomials"* (`arXiv:2202.04819v1`).

## Modules

- `Papers.arxiv_2202_04819.DegenerateStirlingSecond`: degenerate Stirling numbers and
  polynomials of the second kind ($S_{2,\lambda}(n, k)$, $S_{2,\lambda}^{(r)}(n, k)$,
  $S_{2,\lambda}(n, k \mid x)$), falling-factorial expansions, formal generating series,
  iterated forward differences (`Theorem 5`), and $\lambda \to 0$ limits.
- `Papers.arxiv_2202_04819.DegenerateBernoulliSeries`: formal exponential generating series,
  Appell expansions, and coefficient recurrences for Carlitz degenerate Bernoulli polynomials,
  fully degenerate Bernoulli polynomials, degenerate compositional-inverse logarithms,
  degenerate polylogarithms, and degenerate poly-Bernoulli polynomials (`Eqs. (1)–(3), (40)–(45)`).
- `Papers.arxiv_2202_04819.DegenerateBernoulliAnalytic`: complex and real analytic convergence of
  $\log(1 + \lambda t)/(\lambda(e_\lambda(t) - 1)) e_\lambda^x(t)$ (`Eq. (3)`), $\lambda \to 0$
  convergence to classical Bernoulli polynomials, and $p$-adic Volkenborn integral identities on
  $\mathbb{Z}_p$ (`Eq. (3-1)`).
- `Papers.arxiv_2202_04819.DegenerateFubini`: two-variable degenerate Fubini polynomials
  $F_{n,\lambda}(x \mid y)$, generating series, and definite-integral identities connecting
  $F_{n,\lambda}(-y \mid x)$ to $\beta_{n,\lambda}(x)$
  (`Eqs. (8)–(10), (15)–(18), (24)–(27), (36)–(37)`).
- `Papers.arxiv_2202_04819.FullyDegenerateFormulas`: explicit Stirling, alternating binomial,
  and forward-difference formulas for $\beta_{n,\lambda}$, $\beta_{n,\lambda}(r)$, and
  $\beta_{n,\lambda}(x)$
  (`Eqs. (19)–(20), (28), (38)–(39)`, `Theorems 1, 3, 6`, `Corollaries 2, 4`).
- `Papers.arxiv_2202_04819.DegeneratePolyBernoulliFormulas`: explicit Stirling, alternating
  binomial, and $r$-Stirling formulas for degenerate poly-Bernoulli polynomials
  $\beta_{n,\lambda}^{(p)}(x)$ and negative-integer evaluations $\beta_{n,\lambda}^{(p)}(-r)$
  (`Eqs. (46)–(50)`, `Theorems 7–10`).
-/

@[expose] public section

namespace Papers.arxiv_2202_04819

end Papers.arxiv_2202_04819
