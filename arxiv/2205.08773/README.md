# On a sum involving general arithmetic functions and the integral part function

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *On a sum involving general arithmetic functions and the integral part function*
- **Author(s)**: Jing Ma, Ronghui Wu
- **Copyright**: Copyright © 2022 Jing Ma, Ronghui Wu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2205.08773 (`arXiv:2205.08773v2`); arXiv math.NT (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This package formalizes all definitions, lemmas, propositions, theorems, and corollaries in Jing Ma and Ronghui Wu's preprint *On a sum involving general arithmetic functions and the integral part function* (`arXiv:2205.08773v2`). For any arithmetic function $f = \mathrm{id} \ast g$, the main results establish asymptotic formulas as $x \to \infty$ for
$$S_f(x) := \sum_{n \le x} \frac{f(\lfloor x / n \rfloor)}{\lfloor x / n \rfloor} = x \sum_{m \ge 1} \frac{f(m)}{m^2 (m + 1)} + E_f(x),$$
with $E_f(x) = O(x^{1/3} \log x)$ when $g(n) \ll 1$ (Theorem 1.1) and $E_f(x) = O_\varepsilon(x^{1/3 + \varepsilon})$ for every $\varepsilon > 0$ when $g(n) \ll_\varepsilon n^\varepsilon$ (Theorem 1.2), together with the prime-indicator specialization $f = \mathrm{id} \ast \mathbb{1}_{\mathbb{P}}$ (Corollary 1.3) and classical arithmetic function specializations ($\varphi$, $\sigma$, and $\beta$).

All proofs are completely verified in Lean 4 using canonical `Mathlib` (`ArithmeticFunction`, `Asymptotics.IsBigO`) and `PaperLib` (`CircleMethod.sawtooth`, `CircleMethod.vaalerSawtooth`, `CircleMethod.IsFiniteJetExponentPair`, `CircleMethod.trilinearMonomialSum`) carriers.

## Module Structure

- `Papers/arxiv_2205_08773.lean` — Top-level umbrella re-exporting all modules below.
- `Papers/arxiv_2205_08773/Defs.lean` — Definitions of `idArith`, `primeIndicator`, `floorDivSum`, `mainSeries`, `dyadicSawtoothSum`, `sawtoothRemainder`, `floorDivSumLow`, `floorDivSumHigh`, the split identity (4.1)/(5.1), and the divisor identity (3.1).
- `Papers/arxiv_2205_08773/Lemmas.lean` — Section 2: Vaaler's sawtooth approximation (Lemma 2.1), repaired trilinear monomial exponential sum bounds (Lemma 2.2), and counterexamples documenting minor source typos in Lemma 2.2.
- `Papers/arxiv_2205_08773/KeyEstimate.lean` — Section 3: bilinear decomposition (3.2) and the dyadic sawtooth sum estimate (Proposition 3.1).
- `Papers/arxiv_2205_08773/MainTheorems.lean` — Sections 1, 4, and 5: series convergence, Theorems 1.1 and 1.2, Corollary 1.3, and classical specializations ($\varphi = \mathrm{id} \ast \mu$, $\sigma = \mathrm{id} \ast \mathbb{1}$, $\beta = \mathrm{id} \ast (-1)^\Omega$).

## Paper-to-Lean Correspondence

| Paper Result (`main.tex`) | Lean Declaration (`Papers.arxiv_2205_08773`) | Module |
|---|---|---|
| Eq. (1.8) $\mathbb{1}_{\mathbb{P}}$ (`main.tex:319-323`) | `primeIndicator` | `Defs.lean` |
| $S_f(x)$ (`main.tex:194, 258`) | `floorDivSum` | `Defs.lean` |
| $\sum_{m \ge 1} \frac{f(m)}{m^2(m+1)}$ (`main.tex:280, 298`) | `mainSeries` | `Defs.lean` |
| $\mathfrak{S}_\delta^f(x, D)$ (`main.tex:387`) | `dyadicSawtoothSum` | `Defs.lean` |
| Eq. (3.1) (`main.tex:392`) | `div_self_eq_sum_divisors` | `Defs.lean` |
| Eq. (4.1)/(5.1) (`main.tex:460, 525`) | `floorDivSum_eq_low_add_high` | `Defs.lean` |
| Lemma 2.1 (, `main.tex:351-357`) | `lemma_2_1_vaaler`, `vaalerWeight_formula`, `vaalerError_eq_trigSum` | `Lemmas.lean` |
| Lemma 2.2 (, `main.tex:362-373`) | `lemma_2_2_trilinear_of_le_half`, `lemma_2_2_trilinear_of_one_le` | `Lemmas.lean` |
| Eq. (3.2) (, `main.tex:396`) | `dyadicSawtoothSum_eq_bilinear` | `KeyEstimate.lean` |
| Proposition 3.1, eq. (3.3) (`main.tex:400-410`) | `proposition_3_1_bounded` | `KeyEstimate.lean` |
| Proposition 3.1, eq. (3.4) (`main.tex:411-415`) | `proposition_3_1_eps`, `proposition_3_1_eps_of_bounded` | `KeyEstimate.lean` |
| Theorem 1.1 (, `main.tex:272-283`) | `theorem_1_1`, `mainSeries_summable_of_bounded` | `MainTheorems.lean` |
| Theorem 1.2 (, `main.tex:289-301`) | `theorem_1_2`, `mainSeries_summable_of_rpow_bound` | `MainTheorems.lean` |
| Corollary 1.3 (`main.tex:328-336`) | `corollary_1_3` | `MainTheorems.lean` |
| Classical cases $\varphi, \sigma, \beta$ (`main.tex:307-314`) | `corollary_totient`, `corollary_sigma`, `corollary_liouville_conv` | `MainTheorems.lean` |

## Formalization Notes

1. **Lemma 2.2 (`main.tex:362-373`, `arXiv:2205.08773v2`) — domain of $(X, \varepsilon)$ and weight subscripts:**
   - The literal statement of Lemma 2.2 allows arbitrary $X > 0$ and arbitrary $\varepsilon > 0$ with an overall factor $X^\varepsilon$ on the right-hand side of (2.3). When $\varepsilon > 1/2$ and $X \to 0^+$, the right-hand side vanishes while $|S_0(1, 1, 1)| = 1$ for unit weights. This is proved in `Papers.arxiv_2205_08773.lemma_2_2_counterexample_small_X_large_eps` (at $\alpha = \beta = \gamma = 1$, $(\kappa, \lambda) = (1/2, 1/2)$, $\varepsilon = 1$, $\delta = 0$). Restricting to either $0 < \varepsilon \le 1/2$ (for all $X > 0$) or $X \ge 1$ (for all $\varepsilon > 0$) repairs the bound, formalized in `lemma_2_2_trilinear_of_le_half` and `lemma_2_2_trilinear_of_one_le`.
   - Line 367 writes `$a_{h,m}, b_n \in \mathbb{C}$` with `$|a_{h,m}|, |b_n| \le 1$`, swapping the subscripts $m$ and $n$ relative to equation (2.2) (`$a_{h,n} b_m$`). If the sum actually used weights $a_{h,m} b_n$, the estimate (2.3) would fail even for $X \ge 1$ and small $\varepsilon$ (taking $N = 1$ and $H = M = X \to \infty$ with phase-cancelling $a_{h,m}$), as proved in `Papers.arxiv_2205_08773.lemma_2_2_counterexample_swapped_subscripts`. The repaired statements use the intended weights $a_{h,n} b_m$ from (2.2).
   - Also note that the implied constant in Lemma 2.2 depends on the chosen exponent pair $(\kappa, \lambda)$ in addition to $(\alpha, \beta, \gamma, \varepsilon)$. Lemma 2.2 is not used in the proofs of Proposition 3.1, Theorem 1.1, Theorem 1.2, or Corollary 1.3.

2. **Proposition 3.1, eq. (3.4) (`main.tex:411-415`, `arXiv:2205.08773v2`) — typographical hypothesis copy:**
   - Line 415 states the condition for (3.4) as `if $g(n) \ll 1$` (repeated from line 410), whereas Section 5 (`main.tex:558`) applies (3.4) under the Theorem 1.2 hypothesis $g(n) \ll_\varepsilon n^\varepsilon$. We prove (3.4) under the intended stronger hypothesis $g(n) \ll_\varepsilon n^\varepsilon$ (`proposition_3_1_eps`) and record the immediate $g(n) \ll 1$ special case (`proposition_3_1_eps_of_bounded`).
