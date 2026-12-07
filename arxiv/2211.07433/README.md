# On Some Applications to the Newton--Raphson Method (`arXiv:2211.07433v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Treanungkur Mal, *On Some Applications to the Newton--Raphson Method* (`arXiv:2211.07433v2`, `newton.tex`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *On Some Applications to the Newton--Raphson Method*
- **Author(s)**: Treanungkur Mal
- **Copyright**: Copyright © 2026 Treanungkur Mal (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2211.07433 (`arXiv:2211.07433v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

None.

## Scope

- **Formalized version**: `arXiv:2211.07433v2` (`newton.tex`).
- **Coverage**: Formalizes all definitions, lemmas, propositions, theorems, and corollaries in Sections 2–5:
  1. **Section 2 — Newton-generated partitions**: the function class $\mathscr{C}^2_{m,M}(\Omega)$ on $\Omega = [a, b]$ (`C2NewtonClass`), Newton iteration $x_{n+1} = x_n - f(x_n)/f'(x_n)$ initialized at $x_0 = b$ (`newtonStep`, `newtonIter`), errors $e_n = x_n - a$ (`newtonError`), decrements $h_n = x_n - x_{n+1} = f(x_n)/f'(x_n)$ (`newtonDecrement`), **Lemma 2.1** (`lem:partition`: $x_n \in (a, b]$, strict monotone decrease, $x_n \to a$, and pairwise disjoint partition $[a, b] = \{a\} \cup \bigcup_{n=0}^{\infty} (x_{n+1}, x_n]$), and **Proposition 2.2** (`prop: 2,1`: exact remainder identity for $e_{n+1}$, $c := \min_{x \in \Omega} f'(x) > 0$, and quadratic bounds $e_{n+1} \le \frac{M}{2c} e_n^2$, $h_{n+1} \le \frac{M}{2c} h_n^2$).
  2. **Section 3 — Newton quadrature and local error**: local trapezoidal panels $T_n = \frac{h_n}{2}(f(x_n) + f(x_{n+1}))$ (`newtonTrapezoid`), composite quadrature sums $Q_N = \sum_{n=0}^{N-1} T_n$ (`newtonQuadrature`), local errors $E_n = T_n - \int_{x_{n+1}}^{x_n} f(x)\,dx$ (`newtonLocalError`), remainders $R_N = \int_a^{x_N} f(x)\,dx$ (`newtonRemainder`), **Proposition 3.1** (`prop: 3.1`: exact decomposition $\int_a^b f(x)\,dx = Q_N - \sum_{n=0}^{N-1} E_n + R_N$), **Proposition 3.2** (Peano-kernel representation $E_n = \frac{1}{2} \int_{x_{n+1}}^{x_n} (x - x_{n+1})(x_n - x) f''(x)\,dx$), and **Corollary 3.3** (`cor: 3.3`: $\frac{m}{12} h_n^3 \le E_n \le \frac{M}{12} h_n^3$ and strict overestimation $E_n > 0$).
  3. **Section 4 — Global convergence and limiting error**: **Theorem 4.1** (`thm: 4.1`: conditional on $\sum_{n=0}^\infty h_n^3 < \infty$, convergence $Q_N \to \int_a^b f(x)\,dx + \sum_{n=0}^\infty E_n$ with positive limiting bias), **Corollary 4.2** (unconditional convergence and $O(e_N^2)$ error estimate $|Q_N - (\int_a^b f(x)\,dx + E_\infty)| \le C e_N^2$ for $N \ge N_0$), and **Proposition 4.3** (initial panel lower bound $E_0 \ge \frac{m}{12}(f(b)/f'(b))^3 > 0$).
  4. **Section 5 — Error analysis under small Newton decrement**: $\rho := h_0 / (b - a)$ (`initDecrementRatio`), $E_{\mathrm{unif}} := T[f] - \int_a^b f(x)\,dx$ (`uniformTrapezoidalError`), **Theorem 5.1** (`thm:5.1`: explicit upper bounds on $E_\infty$ in terms of $h_0$ and $\rho$ under $\frac{M h_0}{2c} < 1$), uniform trapezoidal lower bound $E_{\mathrm{unif}} \ge \frac{m(b - a)^3}{12}$, and **Corollary 5.2** (strict comparison $E_\infty < E_{\mathrm{unif}}$ under $\frac{M}{m}\frac{\rho^3}{1 - (M(b-a)\rho/(2c))^3} < 1$).
  5. **Non-vacuity witnesses**: unconditional joint instantiation of all results on $f(x) = x^3 + 10x^2 + 40x$ over $[0, 1]$ ($m = 20$, $M = 26$, $c = 40$).

## Module Map

- [`Papers/arxiv-2211.07433.lean`](Papers/arxiv_2211_07433/): Umbrella module re-exporting all formalization components.
- [`Papers/arxiv-2211.07433/Defs.lean`](Papers/arxiv_2211_07433/Defs.lean): Class `C2NewtonClass`, `newtonStep`, `newtonIter`, `newtonError`, `newtonDecrement`, `minDeriv`, `initDecrementRatio`.
- [`Papers/arxiv-2211.07433/NewtonPartition.lean`](Papers/arxiv_2211_07433/NewtonPartition.lean): Section 2 (`C2NewtonClass` API, Lemma 2.1, Proposition 2.2).
- [`Papers/arxiv-2211.07433/PeanoTrapezoid.lean`](Papers/arxiv_2211_07433/PeanoTrapezoid.lean): Quadrature definitions (`newtonTrapezoid`, `newtonQuadrature`, `newtonLocalError`, `newtonRemainder`, `newtonLimitingError`, `uniformTrapezoidalError`), interior-$C^2$ Peano-kernel identities, uniform lower bound $E_{\mathrm{unif}} \ge \frac{m}{12}(b-a)^3$, and sequence decay bounds.
- [`Papers/arxiv-2211.07433/QuadratureRule.lean`](Papers/arxiv_2211_07433/QuadratureRule.lean): Section 3 (`exact_quadrature_decomposition`, `newtonLocalError_eq_peano`, `newtonLocalError_bounds`, `newtonLocalError_pos`, `integral_lt_newtonTrapezoid`).
- [`Papers/arxiv-2211.07433/ConvergenceAndError.lean`](Papers/arxiv_2211_07433/ConvergenceAndError.lean): Sections 4–5 (Theorem 4.1, Corollary 4.2, Proposition 4.3, Theorem 5.1, Corollary 5.2).
- [`Papers/arxiv-2211.07433/Witnesses.lean`](Papers/arxiv_2211_07433/Witnesses.lean): Non-degenerate joint non-vacuity witness (`cubicWitnessFun`, `witness_all_main_theorems`).
