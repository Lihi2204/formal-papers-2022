# On Large Sieve Inequalities Involving $p$th Powers of Trigonometric Polynomials (`arxiv-2209.12294`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system, standard Lean axioms) formalization of Saulius Norvidas,
*On large sieve inequalities involving $p$th powers of trigonometric polynomials*
(`main.tex`).

## Formalization Notes

None (see `## Formalization Notes`).

## Source & Attribution

- **Title**: *On large sieve inequalities involving $p$th powers of trigonometric polynomials*
- **Author(s)**: Saulius Norvidas
- **Source**: [https://arxiv.org/abs/2209.12294](https://arxiv.org/abs/2209.12294) (staged version: [`arXiv:2209.12294v1`](https://arxiv.org/abs/2209.12294v1), 2022-09-25)
- **Copyright**: Dedicated to the public domain by the author (2022) via CC0 1.0 (`SOURCE_LICENSE.txt`).
- **Source Paper License**: [CC0 1.0 Universal (CC0 1.0) Public Domain Dedication](https://creativecommons.org/publicdomain/zero/1.0/) ([legal code](https://creativecommons.org/publicdomain/zero/1.0/legalcode))
- **Disclaimer of Warranties**: The original preprint is made available under CC0 1.0 without warranties of any kind (Section 4(b) of [CC0 1.0](https://creativecommons.org/publicdomain/zero/1.0/legalcode)).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_2209_12294.lean` and `Papers/arxiv_2209_12294/*.lean`) and accompanying `README.md` files are a modified, adapted work generated autonomously by AI from the source preprint: informal definitions, propositions, theorems, corollaries, and proofs were translated into Lean 4 declarations with machine-checked proofs. Nothing in this formalization implies endorsement by, or affiliation with, the original author.

## Summary of Main Results & Scope

The formalization establishes all numbered results in Sections 1 and 2 of `main.tex` inside `namespace Papers.arxiv_2209_12294` on canonical harmonic-analytic and measure-theoretic types (`AddCircle (2 * π)`, `C(AddCircle (2 * π), ℂ)`, `Lp ℂ p volume`, and `VectorMeasure.regularSubmodule (AddCircle (2 * π)) ℂ`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Proposition 4 (`Papers.arxiv_2209_12294.proposition_four`)**: For any positive integer $N$ and any nonzero continuous, nonnegative, even function $u \in L^q(\mathbb{T})$ ($1 \le q \le \infty$) supported in $[-\pi/(2N), \pi/(2N)]$, constructs coefficients $\tau_m = \sum_{j \in \mathbb{Z}} a_{m + 2jN}$ satisfying $(-1)^m \tau_m > 0$ such that the trigonometric sum $p_u(x) = \sum_{m=-N+1}^N \tau_m e^{-i\pi m x / N}$ satisfies $p_u(n) = 1/\widehat{u}(n)$ for all $n \in \{-N, \dots, N\}$.
2. **Proposition 5 (`Papers.arxiv_2209_12294.proposition_five`, `Papers.arxiv_2209_12294.proposition_five_real`)**: Exhibits the discrete regular Borel measure $\mu = \sum_{m=-N+1}^N \tau_m \delta_{\pi m / N} \in M(\mathbb{T})$ such that convolution with $\mu$ is the two-sided bounded inverse $A_u^{-1}$ on $T_N^p$ for $1 \le p \le \infty$ (and real conjugate $p, q > 0$ with $1/p + 1/q = 1$), with exact norm identity
   $$\|A_u^{-1}\|_{T_N^p} = \|\mu\|_{M(\mathbb{T})} = \sum_{m=-N+1}^N |\tau_m| = \frac{1}{\widehat{u}(N)}.$$
   Joint-hypothesis non-vacuity is verified by `Papers.arxiv_2209_12294.proposition_four_five_nonvacuous`.
3. **Theorem 1 (`Papers.arxiv_2209_12294.large_sieve_rpow_trigPoly`, `_integral`)**: For any positive integer $N$, any sequence $x_1 < \dots < x_r$ ($r > 1$) in $(-\pi, \pi]$ with cyclic minimal spacing $\delta > 0$, any $s \in T_N$, and any $1 \le p < \infty$,
   $$\sum_{j=1}^r |s(x_j)|^p \le \frac{p N \sigma(\delta; N)}{2\sqrt{\pi}} \cdot \frac{\Gamma(p/2)}{\Gamma(p/2 + 1/2)} \|s\|_{L^p(\mathbb{T})}^p,$$
   proved both for $p > 1$ via the extremal cosine kernel $u_p(x) = c (\cos(Nx))^{p-1}\mathbf{1}_{[-\pi/(2N), \pi/(2N)]}$ and for $p = 1$ via a continuous trapezoidal approximation $u_\varepsilon$ tending to $\mathbf{1}_{[-\pi/(2N), \pi/(2N)]}$.
4. **Corollary 2 (`Papers.arxiv_2209_12294.large_sieve_rpow_trigPoly_even`, `_odd`)**: Explicit factorial and double-factorial closed forms for $p = 2l$ and $p = 2l + 1$ ($l \ge 1$).
5. **Corollary 3 (`Papers.arxiv_2209_12294.large_sieve_rpow_trigPoly_unit_dvd`, `_unit_not_dvd`)**: Strict bounds $\sum_{j=1}^r |s(x_j)|^p < (p + 1)/\delta$ when $\pi/(N\delta) \in \mathbb{Z}$ and $\sum_{j=1}^r |s(x_j)|^p < (p + 1)(N/\pi + 1/\delta)$ otherwise, whenever $\|s\|_{L^p(\mathbb{T})} = 1$ and $p \ge 1$.
   Joint-hypothesis non-vacuity for both divisibility regimes is verified by `Papers.arxiv_2209_12294.large_sieve_nonvacuous_dvd` and `Papers.arxiv_2209_12294.large_sieve_nonvacuous_not_dvd`.

Note on upstream dependencies: builds on `Mathlib`, `TauCeti`, and the shared real cosine-power Beta integral module `PaperLib.Analysis.SpecialFunctions.CosinePower`. Note on Proposition 4 and Proposition 5 hypotheses: in the formalization, $u$ is typed as a real-valued continuous function `C(AddCircle (2 * π), ℝ)` (matching all the paper's positivity, nonnegativity, and support hypotheses directly without coercion projections).

## Module Architecture

Umbrella module: `'Papers.arxiv_2209_12294'` (`Papers/arxiv_2209_12294.lean`), re-exporting five submodules (4,523 submodule lines; 0 `sorry`, standard Lean axioms `propext`, `Classical.choice`, `Quot.sound`):

| Module | Lines | Source Sections & Main Contents |
|:--- | ---: |:--- |
| `Papers.arxiv_2209_12294.TrigPoly` | 940 | `§2` trigonometric polynomials $T_N$, $L^p$ space $T_N^p$, torus/measure Fourier transforms, convolution CLMs `convCLM` and `measureConvCLM`, finite-Dirac operator and total-variation norm bounds |
| `Papers.arxiv_2209_12294.CosineBetaBounds` | 650 | `§1–§2` cosine-power Gamma ratios, even/odd factorial reductions, strict chord comparison $\pi/(p+1) < \int_{-\pi/2}^{\pi/2} \cos^p t\,dt$, cyclic spacing `cyclicMinGap`, overlap factor `sigmaVal`, and interval-covering bound |
| `Papers.arxiv_2209_12294.PropositionFour` | 1,339 | `§2` `Proposition 4`: strict signs of $\widehat{u}, (\widehat{u})', (\widehat{u})''$, convexity of $v = 1/\widehat{u}$, summable alternating Fourier coefficients $a_k$, coset sums $\tau_m$, and $p_u(n) = 1/\widehat{u}(n)$ |
| `Papers.arxiv_2209_12294.PropositionFive` | 402 | `§2` `Proposition 5`: discrete inverse measure `invDiracMeasure`, spectral action, operator/variation/coefficient norm equality $\|A_u^{-1}\|_{T_N^p} = \|\mu\| = \sum |\tau_m| = \widehat{u}(N)^{-1}$, and non-vacuity witness `proposition_four_five_nonvacuous` |
| `Papers.arxiv_2209_12294.LargeSieve` | 1,192 | `§1–§2` `Theorem 1`, `Corollary 2`, `Corollary 3` (both $p > 1$ extremal cosine and $p = 1$ trapezoidal kernels), and non-vacuity witnesses `large_sieve_nonvacuous_dvd` / `_not_dvd` |

## Fidelity Summary

| Source Item | Location | Lean Declaration(s) | Status | Fidelity Notes |
|:--- |:--- |:--- |:--- |:--- |
| Theorem 1 | `main.tex`:88–100, 288–385 | `Papers.arxiv_2209_12294.large_sieve_rpow_trigPoly`, `Papers.arxiv_2209_12294.large_sieve_rpow_trigPoly_integral` | Verified | Exact match for $N \ge 1$, $r > 1$, $-\pi < x_1 < \dots < x_r \le \pi$, $s \in T_N$, and $1 \le p < \infty$ |
| Corollary 2 | `main.tex`:106–117, 389–393 | `Papers.arxiv_2209_12294.large_sieve_rpow_trigPoly_even`, `Papers.arxiv_2209_12294.large_sieve_rpow_trigPoly_odd` | Verified | Exact closed-form Gamma-product identities for $p = 2l$ and $p = 2l + 1$ ($l \ge 1$) |
| Corollary 3 | `main.tex`:118–129 | `Papers.arxiv_2209_12294.large_sieve_rpow_trigPoly_unit_dvd`, `Papers.arxiv_2209_12294.large_sieve_rpow_trigPoly_unit_not_dvd` | Verified | Both divisibility cases ($\pi/(N\delta) \in \mathbb{Z}$ and $\notin \mathbb{Z}$) under $\|s\|_{L^p(\mathbb{T})} = 1$ and $p \ge 1$ |
| Proposition 4 | `main.tex`:153–239 | `Papers.arxiv_2209_12294.proposition_four`, `Papers.arxiv_2209_12294.sign_tauCoeff`, `Papers.arxiv_2209_12294.trigSumPu_eval_int` | Verified | Full real-valued continuous nonnegative even kernel $u \in L^q(\mathbb{T})$ ($1 \le q \le \infty$) supported in $[-\pi/(2N), \pi/(2N)]$ |
| Proposition 5 | `main.tex`:243–286 | `Papers.arxiv_2209_12294.proposition_five`, `Papers.arxiv_2209_12294.proposition_five_real` | Verified | Two-sided bounded inverse convolution measure operator $A_u^{-1} = s * \mu$ and exact norm equalities on $T_N^p$ |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2209_12294'
```
