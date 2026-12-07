# Identities for combinatorial sums involving trigonometric functions (`arXiv:2212.14841`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Identities for combinatorial sums involving trigonometric functions*
- **Author(s)**: Horst Alzer, Semyon Yakubovich
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain
  Dedication.
- **Source**: https://arxiv.org/abs/2212.14841 (`arXiv:2212.14841v1`); arXiv math.CA (2022)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication
  (https://creativecommons.org/publicdomain/zero/1.0/, legal code:
  https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of
  CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` /
  `## Formalization Notes` files are an AI-generated mathematical formalization adapted from the source
  preprint. No endorsement by or affiliation with the original authors or copyright holders is
  implied.

## Formalization Scope

This repository provides a complete, `sorry`-free Lean 4 formalization of the source preprint
`arXiv:2212.14841` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
All definitions, the main theorem (`(i)`–`(iv)`), the integral corollary for `C_{m,n}`, and both
complete proofs from Sections 2 and 3 are formalized unconditionally.

## Module Mapping

| Source section / result | Lean module | Key declarations |
|:--- |:--- |:--- |
| Section 1: definitions of $A_{m,n}(a)$, $B_{m,n}(a)$, $C_{m,n}$, $G_{n,a}(x)$ | `Papers.arxiv_2212_14841.Basic` | `A`, `B`, `C`, `G`, `A_def`, `B_def`, `C_def`, `G_def` |
| Section 1 `(1.1)`–`(1.2)` and Section 2: generating function & Taylor coefficient comparison | `Papers.arxiv_2212_14841.FirstProof` | `hasSum_sin_mul_pow`, `sum_sin_div_eq_G`, `S`, `G_eq_tsum_sum_S`, `sum_S_even`, `sum_S_odd`, `hasFPowerSeriesOnBall_G_AB`, `G_eq_tsum_A_add_tsum_B`, `A_eq_iteratedDeriv_G`, `B_eq_iteratedDeriv_G`, `G_eq_tsum_sin_mul_pow`, `hasFPowerSeriesOnBall_G_sin`, `iteratedDeriv_G_zero_of_not_dvd`, `iteratedDeriv_G_zero_of_eq_mul_sub_one`, `theorem_part_i_firstProof`–`theorem_part_iv_firstProof` |
| Section 3 `(3.1)`–`(3.10)`, Chebyshev proof, unified Theorem `(i)`–`(iv)`, Section 1 integral corollary `C_{m,n}`, and witnesses | `Papers.arxiv_2212_14841.SecondProof` | `T_two_mul_add_one_real_sin`, `cos_mul_U_two_mul_add_one_real_sin`, `cos_odd_mul_arcsin_cos`, `sin_two_mul_arcsin_cos`, `sum_sin_arithmetic`, `sum_choose_even_pow_eq_S`, `sum_choose_odd_pow_eq_S`, `sum_choose_even_pow_eq_cos_arcsin_div`, `sum_choose_odd_pow_eq_sin_arcsin_div`, `A_eq_sum_T_sin`, `A_eq_neg_one_pow_mul_sum_sin`, `B_eq_half_sum_cos_mul_U_sin`, `B_eq_half_neg_one_pow_mul_sum_sin`, `theorem_part_i_secondProof`–`theorem_part_iv_secondProof`, `main_theorem_i`–`main_theorem_iv`, `integral_A_eq_C`, `C_eq_of_modEq`, `C_eq_zero_of_not_modEq`, `C_eq_ite`, `A_one_three_eq`, `A_one_two_eq`, `B_zero_two_eq`, `B_zero_three_eq`, `C_one_three_eq`, `C_one_two_eq` |
| Umbrella export | `Papers.arxiv_2212_14841` | Re-exports `Basic`, `FirstProof`, and `SecondProof` |
