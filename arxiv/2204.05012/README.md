# Primitives of Continuous Functions via Polynomials

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Patrik Lundström**, *"Primitives of continuous functions via polynomials"* (`arXiv:2204.05012v1`, 2022).

## Source & Attribution

- **Title:** Primitives of continuous functions via polynomials
- **Author:** Patrik Lundström (Department of Engineering Science, University West, Trollhättan, Sweden)
- **Copyright:** Copyright © 2022 Patrik Lundström (retained under CC BY 4.0)
- **Source:** https://arxiv.org/abs/2204.05012 (`arXiv:2204.05012v1`, submitted 2022-04-11, `math.CA`)
- **Source Paper License:** Creative Commons Attribution 4.0 International (CC BY 4.0) — https://creativecommons.org/licenses/by/4.0/ (legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties:** The original work is provided without warranties of any kind, as set forth in Section 5 of CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice:** The Lean 4 source files (`Papers/arxiv_2204_05012.lean` and `Papers/arxiv_2204_05012/*.lean`) and companion documentation (`README.md`) constitute an AI-generated formalization adapted from the original arXiv preprint, translating its definitions, statements, and proofs into Lean 4. No endorsement by or affiliation with the original author is implied.

## Mathematical Scope

This formalization covers all definitions, propositions, lemmas, and theorems in `arXiv:2204.05012v1` unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms, zero external megatheorems, and zero open-conjecture hypotheses.

For any real-valued function $f : \mathbb{R} \to \mathbb{R}$ continuous on $I = [0, 1]$, the paper constructs a primitive function $F$ on $J = (0, 1)$ directly from polynomial algebra and the mean value theorem—without Riemann sums or measure-theoretic integration—as the uniform limit on $[0, 1]$ of explicit Bernstein antiderivative polynomials

$$
F_n(x) = \sum_{m=0}^{n} \frac{f(m / n)}{n + 1} \sum_{j=m+1}^{n+1} p_{j, n+1}(x), \qquad p_{m, n}(x) = \binom{n}{m} x^m (1 - x)^{n - m}.
$$

Following the paper's proof, differentiability of $F(x) = \lim_{n \to \infty} F_n(x)$ at any $c \in (0, 1)$ is established by dividing $F_n(X) - F_n(c)$ by $X - c$ in $\mathbb{R}[X]$ to obtain polynomials $Q_n(X)$ satisfying $Q_n(c) = f_n(c)$ and $\|Q_m - Q_n\| \le \|f_m - f_n\|$ on $[0, 1]$, passing to the uniform continuous limit $Q = \lim_{n \to \infty} Q_n$, and concluding $F'(c) = Q(c) = f(c)$.

## Module Overview

| Source location (`main.tex`) | Lean module | Key declarations |
|:--- |:--- |:--- |
| Lines 144–151 (standing notation $I = [0, 1]$, $\|g\|$) and lines 153–184 (Proposition & proof) | `Papers/arxiv_2204_05012/UniformLimits.lean` | `Papers.arxiv_2204_05012.unitIntervalSupNorm`, `Papers.arxiv_2204_05012.tendsto_unitIntervalSupNorm_sub_iff`, `Papers.arxiv_2204_05012.tendstoUniformlyOn_limUnder_of_tendsto_unitIntervalSupNorm`, `Papers.arxiv_2204_05012.continuousOn_limUnder_of_tendsto_unitIntervalSupNorm` |
| Lines 188–198 ($p_{m, n}$, $F_n$) and lines 211–348 (Lemma parts (1)–(6) & proof) | `Papers/arxiv_2204_05012/BernsteinPrimitives.lean` | `Papers.arxiv_2204_05012.bernsteinBasisZ`, `Papers.arxiv_2204_05012.bernsteinPrimitivePoly`, `Papers.arxiv_2204_05012.derivative_bernsteinBasisZ`, `Papers.arxiv_2204_05012.sum_bernsteinBasisZ_eq_one`, `Papers.arxiv_2204_05012.sum_mul_bernsteinBasisZ_eq`, `Papers.arxiv_2204_05012.sum_sub_sq_mul_bernsteinBasisZ_eq`, `Papers.arxiv_2204_05012.bernsteinPrimitivePoly_eval_zero_and_derivative`, `Papers.arxiv_2204_05012.tendstoUniformlyOn_bernsteinOperator` |
| Lines 201–207 (Theorem) and lines 352–393 (proof via $Q_n$ & mean value theorem) | `Papers/arxiv_2204_05012/MainTheorem.lean` | `Papers.arxiv_2204_05012.bernsteinPrimitiveLimit`, `Papers.arxiv_2204_05012.bernsteinQuotientPoly`, `Papers.arxiv_2204_05012.unitIntervalSupNorm_bernsteinPrimitivePoly_sub_le`, `Papers.arxiv_2204_05012.unitIntervalSupNorm_bernsteinQuotientPoly_sub_le`, `Papers.arxiv_2204_05012.bernsteinPrimitiveLimit_hasDerivAt`, `Papers.arxiv_2204_05012.bernsteinPrimitiveLimit_deriv`, `Papers.arxiv_2204_05012.bernsteinPrimitiveLimit_spec`, `Papers.arxiv_2204_05012.exists_tendstoUniformlyOn_bernsteinPrimitivePoly`, `Papers.arxiv_2204_05012.bernsteinPrimitiveLimit_sq_eq` |
| Paper umbrella | `Papers/arxiv_2204_05012.lean` | Re-exports all modules for `arXiv:2204.05012v1` |
