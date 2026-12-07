# On a Curious Integer Sequence (`arXiv:2204.10136v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of Bakir Farhi's paper *On a curious integer sequence* (`arXiv:2204.10136v1`).

## Formalization Notes

### 1. Domain restriction ($n \ge 1$) in Section 3.1, Remark 1 (Eq. (3.1))

- **Source location**: `main.tex` (`arXiv:2204.10136v1`), Section 3.1, Remark 1, Eq. (3.1) (lines 290–293).
- **Note**: Remark 1 substitutes $G_0 = 0$, $G_1 = 1$, $G_k = 0$ for odd $k \ge 3$, $s(n, 1) = (-1)^{n-1}(n - 1)!$ ($\forall n \ge 1$), $\operatorname{sgn}(G_{2\ell}) = (-1)^\ell$ ($\forall \ell \in \mathbb{N}^*$), and $\operatorname{sgn}(s(n, k)) = (-1)^{n+k}$ into Theorem 2.1 (Eq. (2.1)) and writes:
  $$a_n = (n - 1)! + \sum_{1 \leq \ell \leq \frac{n}{2}} (-1)^{\ell - 1} \left\lvert G_{2\ell} \, s(n, 2\ell) \right\rvert \qquad (\forall n \in \mathbb{N}).$$
  Separating the $k = 1$ term $(-1)^{n-1} G_1 s(n, 1) = (n - 1)!$ requires $n \ge 1$ ($n \in \mathbb{N}^*$) rather than $n \in \mathbb{N}$: for $n = 0$, the sum $\sum_{k=0}^0 G_k s(0, k)$ has no $k = 1$ summand ($s(0, 1) = 0$) and $(0 - 1)!$ is undefined (even under totalized natural-number subtraction $0 - 1 = 0$, the right-hand side evaluates to $0! + 0 = 1 \neq 0 = a_0$).
- **Lean counterexample**: `Papers.arxiv_2204_10136.remark_one_formula_false_at_zero` and `Papers.arxiv_2204_10136.not_forall_aSeq_eq_factorial_add_sum_abs` in `Papers/arxiv_2204_10136/Remarks.lean` prove that the displayed identity fails at $n = 0$ (and hence over all $n \in \mathbb{N}$).
- **Amended formalization**: `Papers.arxiv_2204_10136.aSeq_eq_factorial_add_sum_abs_of_pos` (and `Papers.arxiv_2204_10136.aInt_eq_factorial_add_sum_abs_of_pos` in $\mathbb{Z}$) in `Papers/arxiv_2204_10136/Remarks.lean` proves the exact identity for all $n \ge 1$.

## Source & Attribution

- **Title**: *On a curious integer sequence*
- **Author(s)**: Bakir Farhi
- **Copyright**: Copyright © 2022 Bakir Farhi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2204.10136 (`arXiv:2204.10136v1`); arXiv math.NT (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers all definitions, propositions, theorems, corollaries, numerical table values, and remarks across Sections 1–3 of `arXiv:2204.10136v1` under standard Lean axioms, with zero custom axioms:

- **Sequence definition & closed formula (`Proposition 2.2`)**: For the recurrence $a_0 = 0$, $a_n = \frac{n}{2} a_{n-1} + (n-1)!$ ($n \ge 1$), every $a_n$ is rational with denominator dividing $2^n$ and satisfies $a_n = \frac{n!}{2^n} \sum_{k=1}^n \frac{2^k}{k}$.
- **Exponential generating function (`Corollary 2.3`)**: Both as a formal power series identity $(2 - X)\widehat{\mathcal{E}}(a) = -2\log(1 - X)$ over any commutative $\mathbb{Q}$-algebra and as an analytic identity $\sum_{n=0}^\infty a_n \frac{x^n}{n!} = \frac{-2\log(1-x)}{2-x}$ for $\lvert x \rvert < 1$.
- **Genocchi–Stirling formula & integrality (`Theorem 2.1`, `Corollary 2.4`)**: Via the series composition $f = -g \circ h$ with $g(x) = \frac{2x}{e^x + 1}$ and $h(x) = \log(1 - x)$, we obtain $a_n = (-1)^{n-1} \sum_{k=0}^n G_k s(n, k)$ for all $n \in \mathbb{N}$, which together with Genocchi's theorem ($G_k \in \mathbb{Z}$) establishes $a_n \in \mathbb{Z}$.
- **$2$-adic valuation bound & Stirling inversion (`Corollary 2.5`, `Proposition 1`, `Corollary 2.6`, `Table 1`)**: Combining $a_n \in \mathbb{Z}$ with Legendre's factorial formula yields $\vartheta_2\left(\sum_{k=1}^n \frac{2^k}{k}\right) \ge s_2(n)$ for all $n \ge 1$, while Stirling inversion yields $G_n = \sum_{k=1}^n (-1)^{k-1} a_k S(n, k)$ for all $n \in \mathbb{N}$, alongside exact verification of $a_0, \dots, a_{12}$.
- **Asymptotics & remarks (`Section 3`)**: Exact sign identities $\operatorname{sgn}(G_{2\ell}) = (-1)^\ell$ and $\operatorname{sgn}(s(n, k)) = (-1)^{n+k}$, the alternating-sign representation of $a_n$ for $n \ge 1$ (see `## Formalization Notes` for the $n = 0$ boundary note), asymptotic equivalences $a_n \sim_{+\infty} 2(n - 1)!$ and $\sum_{k=1}^n \frac{2^k}{k} \sim_{+\infty} \frac{2^{n+1}}{n}$, and the Open Problem 2 counterexample at $n = 2$ for odd primes $p > 2$.

## Module Structure

| Module | Paper Section | Key Declarations |
|:--- |:--- |:--- |
| `Papers.arxiv_2204_10136.Sequence` | Section 1, Proposition 2.2, Corollary 2.3 | `legendre_factorial_eq`, `two_padicValNat_factorial`, `stirling_orthogonality_Icc`, `hasSum_log_pow_div_factorial_stirlingFirst`, `genocchi_theorem`, `genocchiInt`, `hasSum_genocchiNumber_mul_pow_div_factorial`, `aSeq`, `exists_int_aSeq_eq_div_two_pow`, `aSeq_eq_factorial_div_two_pow_mul_sum`, `aEgf`, `two_sub_X_mul_aEgf`, `hasSum_aSeq_mul_pow_div_factorial` |
| `Papers.arxiv_2204_10136.GenocchiIdentity` | Theorem 2.1, Corollary 2.4 | `farhiF`, `farhiG`, `farhiH`, `farhiF_eq_neg_farhiG_comp_farhiH`, `hasSum_farhiF_eq_neg_genocchi_log_one_sub`, `hasSum_farhiF_eq_double_sum_genocchi_stirlingFirst`, `aEgf_eq_neg_genocchi_subst_log_neg_X`, `aSeq_eq_neg_one_pow_mul_sum_genocchi_stirlingFirst`, `aSeq_is_integer`, `aInt`, `aInt_cast` |
| `Papers.arxiv_2204_10136.ValuationAndInversion` | Corollary 2.5, Proposition 1, Corollary 2.6, Table 1 | `padicValRat_two_aSeq_eq`, `s2_le_padicValRat_two_sum_two_pow_div`, `stirling_inversion_ring_iff`, `stirling_inversion_real_iff`, `genocchiNumber_eq_sum_neg_one_pow_mul_aSeq_stirlingSecond`, `genocchiInt_eq_sum_neg_one_pow_mul_aInt_stirlingSecond`, `aSeq_values_le_twelve` |
| `Papers.arxiv_2204_10136.Remarks` | Section 3 (Remarks 1–2, Open Problem 2) | `signedStirlingFirst_one_right_of_pos`, `sign_genocchiInt_two_mul`, `sign_signedStirlingFirst_of_pos`, `aSeq_eq_factorial_add_sum_abs_of_pos`, `aInt_eq_factorial_add_sum_abs_of_pos`, `remark_one_formula_false_at_zero`, `not_forall_aSeq_eq_factorial_add_sum_abs`, `tendsto_aSeq_div_two_mul_factorial_sub_one`, `isEquivalent_aSeq_two_mul_factorial_sub_one`, `isEquivalent_sum_two_pow_div_two_pow_succ_div`, `not_padicValRat_ge_digit_sum_of_odd_prime`, `not_forall_padicValRat_ge_digit_sum_of_odd_prime` |
