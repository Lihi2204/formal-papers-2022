# Some Identities on Generalized Harmonic Numbers and Generalized Harmonic Functions

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Dae San Kim, Hyekyung Kim (Hye Kyung Kim), and Taekyun Kim, *Some identities on generalized harmonic numbers and generalized harmonic functions* (`arXiv:2212.14850v1`).

## Source & Attribution

- **Title**: Some identities on generalized harmonic numbers and generalized harmonic functions
- **Authors**: Dae San Kim, Hyekyung Kim (Hye Kyung Kim), and Taekyun Kim
- **Copyright**: Copyright © 2022 Dae San Kim, Hyekyung Kim, and Taekyun Kim (retained under the source license)
- **Source**: [https://arxiv.org/abs/2212.14850](https://arxiv.org/abs/2212.14850) (formalized version: `arXiv:2212.14850v1`, `math.NT`, 2022-12-30; no DOI supplied)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) — [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) (legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The source work and this formalization are provided without warranties of any kind (see Section 5, Disclaimer of Warranties and Limitation of Liability, of the CC BY 4.0 legal code).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv_2212_14850.lean` and `Papers/arxiv_2212_14850/*.lean`) and documentation (`README.md`) are an AI-generated adapted work translating and formalizing the mathematical definitions, equations, lemmas, theorems, corollaries, and proofs of `arXiv:2212.14850v1` into Lean 4. No endorsement by or affiliation with the original authors or licensors is implied.

## Scope

- **Formalized version**: `arXiv:2212.14850v1` (`main.tex`).
- **Coverage**: Formalizes all mathematical content of Sections 1 and 2, including equations `(1)`–`(32)`, Lemma 2.1(a)–(c), Theorems 1.1, 2.2, 2.3, 2.5, and 2.6, Corollary 2.4, and all unnumbered Hurwitz zeta, Riemann zeta, and factorial series displays. Generalized harmonic numbers $H_p^{(\alpha)}$ are imported from `PaperLib.NumberTheory.Harmonic.Defs` (`Harmonic.genHarmonic`), while the generalized harmonic function $H_n(x, \alpha)$ and shifted beta sequence $F_n(x) = B(x + 1, n + 1)$ are constructed canonically in `Papers/arxiv_2212_14850/Defs.lean` under `namespace Papers.arxiv_2212_14850`.
- **Natural-number domain generality**: Throughout the preprint, $\mathbb{N}$ denotes positive integers in several places (`r ∈ ℕ`, `α ∈ ℕ`). Where valid at zero, the Lean formalization naturally generalizes to all `r : ℕ` or `α : ℕ` (such as `Papers.arxiv_2212_14850.genHarmonicFun`, Lemma 2.1(a)/(c), and Theorem 2.6), while keeping explicit positivity (`1 ≤ n`, `2 ≤ r`, `-1 < x`) wherever required for convergence or division.

## Formalization Notes

None.

## Module Structure & Source Mapping

| Source (`main.tex`, `arXiv:2212.14850v1`) | Lean Module | Key Declarations (`namespace Papers.arxiv_2212_14850`) |
| :--- | :--- | :--- |
| Section 1, `(1)`–`(10)`, Theorem 1.1 | `Preliminaries.lean` | `hurwitzZetaSeries`, `hurwitzZetaReal`, `riemannZeta_eq_tsum_pnat`, `riemannZeta_two_mul_nat_eq`, `hasSum_bernoulli_generating_complex`, `bernoulli_values_small`, `riemannZeta_special_values_complex`, `hasSum_harmonic_mul_pow`, `gamma_integral_and_functional`, `betaIntegral_eq_gamma_mul_div_gamma`, `binomial_inversion_le_iff`, `binomial_inversion_forall_iff` |
| Section 2, `(11)`–`(14)` | `Defs.lean` | `genHarmonicFun`, `hasDerivAt_genHarmonicFun`, `iteratedDeriv_genHarmonicFun_one`, `betaSeq`, `betaSeq_eq_beta`, `betaSeq_eq_gamma_div`, `betaSeq_eq_factorial_div_prod`, `betaSeq_eq_one_div_choose`, `betaSeq_eq_sum_choose`, `contDiffAt_betaSeq` |
| Section 2, Lemma 2.1(a)–(c) | `BetaDerivatives.lean` | `integral_log_pow_mul_rpow`, `integral_one_sub_pow_mul_log_pow_mul_rpow`, `iteratedDeriv_betaSeq_eq_sum`, `iteratedDeriv_betaSeq_eq_sum_zpow`, `iteratedDeriv_betaSeq_eq_integral`, `hasDerivAt_betaSeq`, `deriv_betaSeq`, `hasSum_pnat_one_div_mul_alternating_sum_pow`, `tsum_pnat_one_div_mul_alternating_sum_pow` |
| Section 2, `(15)`–`(23)`, Theorems 2.2, 2.3, Corollary 2.4, unnumbered zeta & factorial series ($r = 2, 3, 4$) | `LowOrderIdentities.lean` | `alternating_sum_inv_sq_eq_mul_betaSeq`, `alternating_sum_inv_sq_zero_x`, `tsum_pnat_harmonic_add_one_div_mul_succ`, `alternating_sum_genHarmonicFun_one_div_choose`, `alternating_sum_harmonic_div_succ`, `tsum_alternating_sum_genHarmonicFun_one_div_choose_eq_hurwitzZetaReal`, `tsum_alternating_sum_harmonic_div_succ_eq_pi_sq_div_six`, `iteratedDeriv_two_betaSeq_eq_mul_betaSeq`, `iteratedDeriv_three_betaSeq_eq_mul_betaSeq`, `genHarmonicFun_order_two_div_choose_eq_alternating_sum`, `genHarmonicFun_order_three_div_choose_eq_alternating_sum`, `alternating_sum_inv_cube_zero_x`, `alternating_sum_inv_pow_four_zero_x`, `inv_two_factorial_mul_alternating_sum_order_two`, `inv_three_factorial_mul_alternating_sum_order_three`, `tsum_pnat_genHarmonic_two_add_harmonic_sq_div_mul_succ`, `tsum_pnat_genHarmonic_three_comb_div_mul_succ` |
| Section 2, `(24)`–`(29)`, Theorem 2.5, unnumbered zeta & factorial series ($r = 5$) | `OrderFiveIdentities.lean` | `iteratedDeriv_four_betaSeq_eq_mul_betaSeq`, `iteratedDeriv_four_betaSeq_zero`, `alternating_sum_inv_pow_five_eq_integral`, `alternating_sum_inv_pow_five_eq_div_choose`, `alternating_sum_inv_pow_five_zero_x_eq_div_succ`, `alternating_sum_genHarmonicFun_order_four_div_choose`, `inv_four_factorial_mul_alternating_sum_genHarmonic_order_four`, `tsum_alternating_sum_order_four_eq_hurwitzZetaReal`, `tsum_alternating_sum_order_four_zero_x_eq_riemannZeta`, `tsum_pnat_genHarmonic_four_comb_div_mul_succ` |
| Section 2, `(30)`–`(32)`, Theorem 2.6 | `GeneralIdentities.lean` | `iteratedDeriv_genHarmonicFun_mul_betaSeq_eq_sum_zpow`, `iteratedDeriv_genHarmonicFun_mul_betaSeq_eq_leibniz`, `alternating_sum_inv_pow_add_two_eq_sum_integral`, `alternating_sum_inv_pow_add_two_zero_x_eq_sum_integral`, `alternating_sum_leibniz_beta_eq_inv_pow`, `tsum_alternating_leibniz_beta_eq_hurwitzZetaReal`, `tsum_alternating_leibniz_beta_zero_x_eq_riemannZeta`, `summable_pnat_one_div_mul_genHarmonic_mul_integral_log_pow`, `tsum_pnat_leibniz_beta_eq_add_two`, `sum_leibniz_beta_tsum_pnat_eq_factorial` |
| Umbrella re-export | `Papers/arxiv_2212_14850.lean` | Publicly imports all six modules above |

## Building & Auditing

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2212_14850'
```
