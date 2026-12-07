# Two iterative formulas of largest and smallest singular value of nonsingular matrices

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Shun Xu, *Two iterative formulas of largest and smallest singular value of nonsingular matrices* (`arXiv:2204.01033`), proved with zero `sorry`s under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Two iterative formulas of largest and smallest singular value of nonsingular matrices*
- **Author(s)**: Shun Xu
- **Copyright**: Copyright © 2022 Shun Xu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2204.01033 (`arXiv:2204.01033v2`); arXiv math.NA (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview

For a nonsingular complex matrix $A \in M_n(\mathbb{C})$ ($n \ge 2$) with singular values $\sigma_0(A) \ge \sigma_1(A) \ge \cdots \ge \sigma_{n-1}(A) > 0$ (indexed 0-based on `Fin n`, corresponding to $\sigma_1 \ge \cdots \ge \sigma_n > 0$ in the paper):

1. **Classical lower bounds ($0 < l < l_0 < a \le \sigma_{n-1}(A)$)**:
   - Yu–Gu lower bound: $l = |\det A|\left(\frac{n-1}{\|A\|_F^2}\right)^{(n-1)/2}$.
   - Zou lower bound: $l_0 = |\det A|\left(\frac{n-1}{\|A\|_F^2 - l^2}\right)^{(n-1)/2}$.
   - Lin–Xie lower bound: $a$ is the smallest positive solution to $x^2(\|A\|_F^2 - x^2)^{n-1} = |\det A|^2 (n-1)^{n-1}$.
2. **Equality characterization**: $a = \sigma_{n-1}(A)$ if and only if $\sigma_0(A) = \sigma_1(A) = \cdots = \sigma_{n-2}(A)$.
3. **Increasing iteration for $\sigma_{n-1}(A)$**: Starting from any $0 < a_1 \le \sigma_{n-1}(A)$ (in particular $a_1 = a$),
   $$a_{k+1} = \left(a_k^2 + \left|\det(a_k^2 I_n - A^H A)\right|\left(\frac{n-1}{\|A\|_F^2 - (n-1)a_k^2}\right)^{n-1}\right)^{1/2}$$
   satisfies $0 < a_k \le a_{k+1} \le \sigma_{n-1}(A)$ and $\lim_{k \to \infty} a_k = \sigma_{n-1}(A)$.
4. **Decreasing iteration for $\sigma_0(A)$**: Starting from any $a_1 \ge \sigma_0(A)$ (in particular $a_1 = \|A\|_F > \sigma_0(A)$),
   $$a_{k+1} = \left(a_k^2 - \left|\det(a_k^2 I_n - A^H A)\right|\left(\frac{n-1}{(n+1)a_k^2 - \|A\|_F^2}\right)^{n-1}\right)^{1/2}$$
   satisfies $\sigma_0(A) \le a_{k+1} \le a_k$ and $\lim_{k \to \infty} a_k = \sigma_0(A)$.

## Module Map

- `Papers/arxiv_2204_01033.lean`: Top-level module importing all submodules below.
- `Papers/arxiv_2204_01033/Defs.lean`: Definitions of `yuGuBound`, `zouBound`, `linXieSolutionSet`, `linXieBound`, `smallestSVStep`, `smallestSVIter`, `largestSVStep`, `largestSVIter`, Frobenius/spectral identities (`frobenius_norm_sq_eq_sum_sq_singularValues`, `prod_singularValues_eq_norm_det_complex`, `norm_det_smul_one_sub_conjTranspose_mul_self`), and concrete benchmark matrices (`witnessMatrix2`, `witnessMatrix3`).
- `Papers/arxiv_2204_01033/PreliminaryBounds.lean`: Finite-index splitting, AM-GM with equality characterization (`prod_le_sum_div_card_pow`, `prod_eq_sum_div_card_pow_iff`), strict monotonicity of `linXiePoly`, and the comparison chain $0 < l < l_0 < a \le \sigma_{n-1}(A)$ (`linXieBound_chain`).
- `Papers/arxiv_2204_01033/SmallestSingularValue.lean`: Equality characterization (`proposition_1`), step bounds (`smallestSVStep_le_singularValues_last`, `le_smallestSVStep`), monotone convergence (`theorem_1`), Lin–Xie initialization (`corollary_1`), and the non-scalar equality witness `equalTopWitness3`.
- `Papers/arxiv_2204_01033/LargestSingularValue.lean`: Step bounds (`singularValues_zero_le_largestSVStep`, `largestSVStep_le_self`), antitone convergence (`theorem_2`), strict Frobenius norm upper bound (`singularValues_zero_lt_frobenius_norm`), and Frobenius initialization (`largestSVIter_frobenius_norm`).

## Formalized Statements

| Source item (`document.tex`) | Lean declaration (`Papers.arxiv_2204_01033`) |
|:--- |:--- |
| $\|A\|_F^2 = \mathrm{tr}(A^H A) = \sum_{i=1}^n \sigma_i^2$ (lines 42–46) | `frobenius_norm_sq_eq_re_trace_conjTranspose_mul`, `frobenius_norm_sq_eq_sum_sq_singularValues` |
| Lower bound chain $\sigma_n \ge a > l_0 > l > 0$ (lines 48–76) | `linXieBound_chain`, `isLeast_linXieBound` |
| Proposition 1 (, lines 77–86) | `proposition_1`, `proposition_1_iff_eq_zero` |
| Equation (1) (, lines 170–172) | `smallestSVStep_sq_le_singularValues_last_sq`, `smallestSVStep_le_singularValues_last` |
| Theorem 1 (, lines 139–145) | `theorem_1`, `smallestSVIter_mem_Icc`, `tendsto_smallestSVIter` |
| Corollary 1 (, lines 206–216) | `corollary_1` |
| Equation (2) (, lines 263–265) | `singularValues_zero_sq_le_largestSVStep_sq`, `singularValues_zero_le_largestSVStep` |
| Theorem 2 (, lines 228–234) | `theorem_2`, `largestSVIter_mem_Icc`, `tendsto_largestSVIter` |
| Frobenius norm upper bound & initialization (lines 296–300) | `singularValues_zero_lt_frobenius_norm`, `largestSVIter_frobenius_norm` |
