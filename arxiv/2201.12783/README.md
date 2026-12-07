# On a Problem of Romanoff Type (`arXiv:2201.12783v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Yuchen Ding, *On a problem of Romanoff type*, `arXiv:2201.12783v3`
(*Acta Arithmetica* **205** (2022), 149–155), proving that the set of natural numbers representable
in the form $p + 2^{m_1^2} + 2^{m_2^2}$ ($p$ prime, $m_1, m_2 \in \mathbb{N}$) has positive lower
asymptotic density, resolving the 2014 problem of Chen and Yang with minimal parameter $k = 2$, and
establishing the corresponding eventual Schnirelmann additive-basis corollary.

All declarations live in `namespace Papers.arxiv_2201_12783` and are verified under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms.

## Formalization Notes

The notes below record minor statement boundary notes encountered while formalizing Yuchen Ding, *On a
problem of Romanoff type* (`arXiv:2201.12783v3`, `main.tex`). All
main theorems and proofs in the paper hold unconditionally under standard Lean axioms.

### 1. Lemma 2.2 (, `main.tex` line 159, `arXiv:2201.12783v3`) — Boundary Case $e = 2\ell$

- **Source statement (`main.tex` lines 150–160)**: For $f(z) = a z^2 + b z + c$ with discriminant
  $\Delta = b^2 - 4 a c \ne 0$, prime $p \nmid a$, and maximal $\ell \ge 0$ such that
  $\Delta = p^{2\ell} \Delta_0$ with $\Delta_0 \equiv 0 \text{ or } 1 \pmod{4}$, Lemma 2.2 states
  the prime-power root count $n_{p^e}(f)$ first for $e > 2\ell$ and then writes: *"On the other
  hand, if $e < 2\ell$ is written as $e = 2k + r$ with $r = 0$ or $1$, then $n_{p^e}(f) = p^k$."*
  (reproducing the wording of Lehman [2019, Theorem 0.3.4]).
- **Note**: The strict inequalities $e > 2\ell$ and $e < 2\ell$ leave the boundary exponent
  $e = 2\ell$ unstated, although Proposition 2.1 (`main.tex` lines 167–168) invokes Lemma 2.2 across
  all exponents $e = e_p(m) \ge 0$ (including $e = 2\ell$, where $f(z) \equiv a(z + \dots)^2 \equiv
  0 \pmod{p^{2\ell}}$ has $p^\ell = p^{e/2}$ solutions in $\mathbb{Z}/p^{2\ell}\mathbb{Z}$).
- **Resolution & Concrete Witness**: In `Papers/arxiv_2201_12783/QuadraticCongruence.lean`, we prove
  both the literal $e < 2\ell$ case (`quadModRootCount_of_lt_two_mul_add`) and the inclusive
  $e \le 2\ell$ formulas (`quadModRootCount_of_le_two_mul` and `quadModRootCount_of_le_two_mul_add`),
  together with the compiling boundary witness `quadModRootCount_boundary_two_mul_example`
  ($p = 3$, $f(z) = z^2 - 9$, $\Delta = 36$, $\ell = 1$, $e = 2 = 2\ell$, where neither $e < 2\ell$
  nor $e > 2\ell$ applies and $n_9(f) = 3 = 3^1$).

### Conventions Handled Without Formalization notes

- **Natural-number indexing ($\mathbb{N} = \{0, 1, 2, \dots\}$ vs. $\{1, 2, \dots\}$)**: Lean's `ℕ`
  includes `0`, whereas analytic number theory texts sometimes write $\mathbb{N}$ for positive
  integers. Both Theorem 1.1 (`romanoffSet` vs. `romanoffPosSet`, and `romanoffGenSet` vs.
  `romanoffGenPosSet`) and Corollary 1.2 (`exists_s_eventually_sum_primes_and_two_pow_sq` vs.
  `exists_s_eventually_sum_primes_and_two_pow_pos_sq`) are proved in `Papers/arxiv_2201_12783/MainResults.lean`
  under both conventions.
- **Modulus positivity in Proposition 2.1 (, `main.tex` lines 130–133)**: Following
  Lemma 2.1 (`main.tex` line 136, *"If $m$ is a positive integer"*), the congruence count in
  $\mathbb{Z}/m\mathbb{Z}$ in Proposition 2.1 carries the standard modulus assumption $1 \le m$
  (`not_sqModRootCount_le_four_mul_sqrt_zero` in `SquareCongruenceBounds.lean` records why $m = 0$
  fails in `ZMod 0 = ℤ`).

## Source & Attribution

- **Title**: *On a problem of Romanoff type*
- **Author(s)**: Yuchen Ding
- **Copyright**: Copyright © 2022 Yuchen Ding (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2201.12783 (`arXiv:2201.12783` / `arXiv:2201.12783v3`); DOI: https://doi.org/10.4064/aa220207-14-6; *Acta Arithmetica* **205** (2022), 149–155.
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Overview

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2201_12783/Defs.lean` | Representation sets `chenYangSet`, `romanoffSet` ($V$), `romanoffPosSet`, `romanoffGenSet` ($V_g$), counting functions $V(x)$ and $V_g(x)$, representation functions $r(n)$ and $r_g(n)$, $k = 1$ upper bound $\ll x / \sqrt{\log x}$, Cauchy–Schwarz inequality, first-moment lower bound, second-moment quadruple expansion, and diagonal characterization. |
| `Papers/arxiv_2201_12783/SchnirelmannBasis.lean` | Schnirelmann's sumset inequality, Schnirelmann's additive basis theorem on `ℕ`, shifted eventual additive basis theorem for sets containing two consecutive integers, and bridges to `ProbabilityTheory.lowerAsymptoticDensity` and `Dynamics.upperNaturalDensity`. |
| `Papers/arxiv_2201_12783/QuadraticCongruence.lean` | Chinese remainder multiplicativity and prime-power factorization of polynomial congruence root counts, Kronecker symbol at $2$, maximal discriminant level `quadDiscrLevel`, and complete prime-power evaluation of quadratic congruences. |
| `Papers/arxiv_2201_12783/SquareCongruenceBounds.lean` | Complete-residue bound $n_m(z^2 - a) < 4\sqrt{m}$, block interval bounds, and short-interval bound $N(y, m; a) \le 4 y^{2/3}$ for $2 \le y \le m$. |
| `Papers/arxiv_2201_12783/OrderSeries.lean` | Multiplicative order modulo $d$ (`mulOrderMod`) on `ZMod d` and proof of the Erdős–Turán (1935) convergence theorem $\sum_{\gcd(d, g) = 1} (d \, \mathrm{ord}_d(g)^\alpha)^{-1} < \infty$. |
| `Papers/arxiv_2201_12783/ShiftedPrimeSieve.lean` | Selberg $\Lambda^2$-sieve upper bound $\pi_2(x, h) \le 2^{12} \frac{x}{\log^2 x} \prod_{p \mid |h|} (1 + p^{-1})$ for shifted prime pairs. |
| `Papers/arxiv_2201_12783/SecondMoment.lean` | Diagonal Chebyshev estimate, large-prime Euler-product bound, smooth squarefree divisor identity, modular-order congruence fiber bounds (–), Mertens product estimate, singular-series bound, and linear second-moment estimate $\sum_{n \le x} r_g(n)^2 \ll_g x$. |
| `Papers/arxiv_2201_12783/MainResults.lean` | Theorem 1.1 (`romanoffSetCount_linear_lower`, `lowerAsymptoticDensity_romanoffSet_pos`), Remark 1.1 (`romanoffGenSetCount_linear_lower`, `lowerAsymptoticDensity_romanoffGenSet_pos`), complete solution to Problem 1.1 (`isLeast_chenYang_admissible`, `lowerAsymptoticDensity_chenYangSet_pos_iff`), and Corollary 1.2 (`exists_s_eventually_sum_primes_and_two_pow_sq`, `exists_s_eventually_sum_primes_and_two_pow_pos_sq`). |
| `Papers/arxiv_2201_12783.lean` | Top-level umbrella exporting all modules of the formalization. |

See `## Formalization Notes` for a note on the boundary exponent $e = 2\ell$ in Lemma 2.2.
