# Euler's Limit — Revisited

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Bikash Chakraborty and Sagar Chakraborty, *Euler's Limit---Revisited* (`arXiv:2209.03141v1`, *The Mathematical Gazette*, Vol. 108, Issue 571, 2024).

## Source & Attribution

- **Title**: *Euler's Limit -- Revisited*
- **Author(s)**: Bikash Chakraborty, Sagar Chakraborty
- **Copyright**: Copyright © 2022 Bikash Chakraborty, Sagar Chakraborty (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2209.03141 (`arXiv:2209.03141v1`); The Mathematical Gazette, Vol. 108, Issue 571, (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

All results in this formalization are proved in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero additional axioms or `sorry` placeholders.

The formalization captures every mathematical step in `main.tex` (`arXiv:2209.03141v1`):

1. **Euler's sequence** (`Papers.arxiv_2209_03141.eulerSeq`): $e_n = (1 + 1/n)^n$, proved strictly increasing for $n \ge 1$ (`strictMonoOn_eulerSeq`), bounded below and above by $1 \le e_n \le e = \exp 1$ with $2 \le e_n$ for $n \ge 1$ (`one_le_eulerSeq`, `two_le_eulerSeq`, `eulerSeq_le_exp_one`, `bddBelow_range_eulerSeq`, `bddAbove_range_eulerSeq`), convergent by monotone convergence (`convergent_eulerSeq`), and convergent to $e$ (`tendsto_eulerSeq`).
2. **Auxiliary functions and logarithmic sandwich bounds**: strict monotonicity of $f(x) = x - 1 - \ln x$ (`upperLogAux`) and $g(x) = \ln x - 1 + 1/x$ (`lowerLogAux`) on $[1, \infty)$ via positive derivatives on $(1, \infty)$, yielding
   $$1 - \frac{1}{x} < \ln x < x - 1 \quad (x > 1)$$
   (`one_sub_inv_lt_log_and_log_lt_sub_one`) and
   $$\frac{b}{1 + a} < b \ln\!\left(1 + \frac{1}{a}\right) < \frac{b}{a} \quad (a, b > 0)$$
   (`div_one_add_lt_mul_log_lt_div`).
3. **Generalized Euler limit** (`euler_generalized_limit`): for positive sequences $(a_n), (b_n)$ with $a_n \to +\infty$ and $b_n \sim k \cdot a_n$ ($k > 0$),
   $$\lim_{n \to \infty} \left(1 + \frac{1}{a_n}\right)^{b_n} = e^k.$$
4. **Degenerate asymptotic regimes**: $\lim_{n \to \infty} (1 + 1/a_n)^{b_n} = 1$ when $b_n / a_n \to 0$ (`euler_generalized_limit_zero`) or equivalently $b_n = o(a_n)$ (`euler_generalized_limit_zero_of_isLittleO`), and $\lim_{n \to \infty} (1 + 1/a_n)^{b_n} = +\infty$ when $a_n \to +\infty$ and $a_n / b_n \to 0$ (`euler_generalized_limit_atTop`) or equivalently $a_n = o(b_n)$ (`euler_generalized_limit_atTop_of_isLittleO`).

In keeping with Lean 4's convention $0 \in \mathbb{N}$ (whereas the preprint uses $\mathbb{N} = \{1, 2, 3, \dots\}$), strict monotonicity of $(e_n)$ is stated on $\{n \in \mathbb{N} \mid 1 \le n\}$ (`Set.Ici 1`), `convergent_eulerSeq` and `tendsto_eulerSeq` shift indices by $1$, and the informal $o(1)$ notation $u_n \sim 0$ in the concluding remarks is stated both as convergence `Filter.Tendsto u atTop (𝓝 0)` and via Mathlib's `Asymptotics.IsLittleO`.

## Module Index

- `Papers/arxiv_2209_03141.lean`: root module re-exporting the formalization.
- `Papers/arxiv_2209_03141/EulersLimit.lean`: definitions, auxiliary derivative and inequality lemmas, main generalized limit theorem, asymptotic regime corollaries, and concrete instantiations.
- `## Formalization Notes`: formalization notes record (`None.`).
