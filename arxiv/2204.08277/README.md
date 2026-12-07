# Formalization of Xu--Zhao (`arXiv:2204.08277v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Ce Xu and Jianqiang Zhao, *A Note on Sun's Conjectures on Apéry-like Sums Involving Lucas Sequences and Harmonic Numbers* (`arXiv:2204.08277v1`, dated 2022-04-11; published in *J. Combinat. and Number Thy.* Vol. 12 (3) (2023), pp. 209–216).

## Formalization Notes

### 1. Coefficient of $\log 2$ in Theorem 1.1, Eq. (1.4)

- **Source location**: `main.tex` (`arXiv:2204.08277v1`, dated 2022-04-11), Theorem 1.1, Eq. (1.4), and its Section 2 evaluation.
- **Printed statement**:
  $$\sum_{n=1}^\infty \frac{v_n(4, 2)}{n^2 \binom{2n}{n}} (H_{2n} - H_{n-1}) = \frac{259\zeta(3) + 2\pi^2\bigl(4\log(2) + 8\log(1 + \sqrt{2})\bigr)}{128}.$$
- **Note**: Substituting $\theta_+ = \frac{3\pi}{4}$ ($u_+ = 2 + \sqrt{2}$, $2\sin(\frac{3\pi}{8}) = \sqrt{2 + \sqrt{2}}$) and $\theta_- = \frac{\pi}{4}$ ($u_- = 2 - \sqrt{2}$, $2\sin(\frac{\pi}{8}) = \sqrt{2 - \sqrt{2}}$) into Eq. (2.6) gives the logarithmic contribution
  $$\frac{1}{2}\left(\frac{9\pi^2}{16}\log\sqrt{2 + \sqrt{2}} + \frac{\pi^2}{16}\log\sqrt{2 - \sqrt{2}}\right) = \frac{\pi^2}{64}\bigl(9\log(2 + \sqrt{2}) + \log(2 - \sqrt{2})\bigr).$$
  Using $(2 + \sqrt{2})(2 - \sqrt{2}) = 2$ and $2 + \sqrt{2} = \sqrt{2}(1 + \sqrt{2})$, this simplifies to
  $$9\log(2 + \sqrt{2}) + \log(2 - \sqrt{2}) = 8\log(2 + \sqrt{2}) + \log 2 = \bigl(4\log 2 + 8\log(1 + \sqrt{2})\bigr) + \log 2 = 5\log 2 + 8\log(1 + \sqrt{2}).$$
  Thus the coefficient of $\log 2$ inside the parenthesized expression is $5$ rather than $4$, and the printed right-hand side is smaller than the true sum by $\pi^2 \log(2) / 64 \approx 0.106892$.
- **Lean verification**:
  - Amended statement: `Papers.arxiv_2204_08277.lucasV_four_two_harmonic_sum_eq` in [MainTheorem.lean](Papers/arxiv_2204_08277/MainTheorem.lean), establishing
    $$\sum_{n=1}^\infty \frac{v_n(4, 2)}{n^2 \binom{2n}{n}} (H_{2n} - H_{n-1}) = \frac{259\zeta(3) + 2\pi^2\bigl(5\log 2 + 8\log(1 + \sqrt{2})\bigr)}{128}.$$
  - Exact gap and refutation of the printed value: `Papers.arxiv_2204_08277.lucasV_four_two_harmonic_sum_sub_printed_eq` and `Papers.arxiv_2204_08277.lucasV_four_two_harmonic_sum_ne_printed` in [MainTheorem.lean](Papers/arxiv_2204_08277/MainTheorem.lean).

## Source & Attribution

- **Title**: A Note on Sun's Conjectures on Apéry-like Sums Involving Lucas Sequences and Harmonic Numbers
- **Authors**: Ce Xu and Jianqiang Zhao
- **Copyright**: Copyright © 2022 Ce Xu and Jianqiang Zhao (retained by the authors under CC BY 4.0)
- **Source**: [https://arxiv.org/abs/2204.08277](https://arxiv.org/abs/2204.08277) (`arXiv:2204.08277v1`, dated 2022-04-11; published in *J. Combinat. and Number Thy.*, Vol. 12 (3) (2023), pp. 209–216)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0), [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) (legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The source preprint and this adapted formalization are provided without warranties of any kind (see Section 5 of the CC BY 4.0 license at [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv_2204_08277.lean`, `Papers/arxiv_2204_08277/**/*.lean`, and `README.md`) is an AI-generated work adapted from the source preprint, translating and formalizing its mathematical definitions, lemmas, and theorems in Lean 4, with one correction to the $\log 2$ coefficient in Theorem 1.1, Eq. (1.4) documented in `## Formalization Notes`. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Conventions

All definitions, Section 2 analytic and trigonometric identities, and all four series evaluations in Theorem 1.1 (Eqs. (1.1)–(1.4), with Eq. (1.4) repaired as documented in `## Formalization Notes`) are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and no additional axioms.

- The classical Lucas numbers $L_n = \mathrm{lucasV}(1, -1)_n$ and general Lucas sequences $v_n(A, B) = \mathrm{lucasV}(A, B)_n$ use `LinearRecurrence.lucasV`.
- Harmonic numbers $H_n$ use `harmonic`.
- Infinite sums are indexed over $\mathbb{N}^+$ (`ℕ+`) to represent $\sum_{n=1}^\infty$ directly without index-zero junk values.
- The odd-weight Clausen special values $\mathrm{Cl}_{2m-1}(0) = \zeta(2m-1)$, $\mathrm{Cl}_{2m-1}(\pi) = (2^{2-2m} - 1)\zeta(2m-1)$, and $\mathrm{Cl}_{2m-1}(\pi/2) = \mathrm{Cl}_{2m-1}(\pi)/2^{2m-1}$ from Section 2, Eq. (2.1) are stated on the convergent range $2m - 1 \ge 3$ ($m \ge 2$).

## Module Map

| Source section / result | Lean module | Key declarations |
|:--- |:--- |:--- |
| Section 1 (Lucas numbers $L_n$, sequences $v_n(A,B)$, Binet formulas, harmonic numbers) | [LucasSequences.lean](Papers/arxiv_2204_08277/LucasSequences.lean) | `Papers.arxiv_2204_08277.lucasNumber_eq_add_pow`, `Papers.arxiv_2204_08277.lucasV_int_eq_add_pow_real`, `Papers.arxiv_2204_08277.lucasV_three_one_eq_goldenRatio`, `Papers.arxiv_2204_08277.lucasV_four_one_eq_real`, `Papers.arxiv_2204_08277.lucasV_four_two_eq_real`, `Papers.arxiv_2204_08277.lucasV_five_five_eq_real`, `Papers.arxiv_2204_08277.harmonic_zero_real`, `Papers.arxiv_2204_08277.harmonic_eq_sum_Icc_real` |
| Section 2 (Clausen symmetries, special values Eq. (2.1), and Lewin multiplication identities Eqs. (2.2)–(2.5) — upstream) | `PaperLib.Analysis.SpecialFunctions.ClausenIdentities` | `Real.multipleClausen_odd_zero`, `Real.multipleClausen_odd_pi`, `Real.multipleClausen_odd_pi_div_two`, `Real.sum_multipleClausen_three_odd_pi_div`, `Real.sum_multipleClausen_three_even_pi_div`, `Real.multipleClausen_three_pi_div_four_add`, `Real.multipleClausen_three_pi_div_five_add`, `Real.multipleClausen_three_pi_div_six_add`, `Real.multipleClausen_three_two_pi_div_five_add` |
| Section 2 (Inverse central binomial summability, ODE reduction, and arcsine series — upstream) | `PaperLib.Analysis.SpecialFunctions.InverseBinomialArcsin` | `Real.summable_harmonic_two_mul_sub_pred_mul_pow_div_sq_mul_centralBinom`, `Real.ode_odd_invBinom`, `Real.tsum_pow_div_mul_centralBinom_eq_arcsin_div_sqrt`, `Real.tsum_pow_div_sq_mul_centralBinom_eq` |
| Section 2 (Davydychev--Kalmykov inverse central binomial series, Eq. (2.6) — upstream) | `PaperLib.Analysis.SpecialFunctions.InverseBinomialSeries` | `Real.tsum_pow_div_cube_mul_centralBinom_eq`, `Real.tsum_harmonic_pred_mul_pow_div_sq_mul_centralBinom_eq`, `Real.tsum_harmonic_two_mul_pred_mul_pow_div_sq_mul_centralBinom_eq`, `Real.tsum_harmonic_two_mul_sub_pred_mul_pow_div_sq_mul_centralBinom_eq` |
| Section 2 (1-to-1 Clausen & Davydychev--Kalmykov recalls, Eqs. (2.1)–(2.6), rational-angle trigonometric values & two-angle bridge) | [SpecialAngles.lean](Papers/arxiv_2204_08277/SpecialAngles.lean) | `Papers.arxiv_2204_08277.clausen_odd_eq_tsum_pnat`, `Papers.arxiv_2204_08277.clausen_even_eq_tsum_pnat`, `Papers.arxiv_2204_08277.clausen_odd_zero`, `Papers.arxiv_2204_08277.clausen_odd_pi`, `Papers.arxiv_2204_08277.clausen_odd_pi_div_two`, `Papers.arxiv_2204_08277.sum_clausen_three_odd_pi_div`, `Papers.arxiv_2204_08277.sum_clausen_three_even_pi_div`, `Papers.arxiv_2204_08277.clausen_three_pi_div_four_add`, `Papers.arxiv_2204_08277.clausen_three_pi_div_five_add`, `Papers.arxiv_2204_08277.clausen_three_pi_div_six_add`, `Papers.arxiv_2204_08277.clausen_three_two_pi_div_five_add`, `Papers.arxiv_2204_08277.tsum_pnat_pow_div_cube_mul_centralBinom_eq`, `Papers.arxiv_2204_08277.tsum_pnat_harmonic_pred_mul_pow_div_sq_mul_centralBinom_eq`, `Papers.arxiv_2204_08277.tsum_pnat_harmonic_two_mul_pred_mul_pow_div_sq_mul_centralBinom_eq`, `Papers.arxiv_2204_08277.tsum_pnat_pow_harmonic_sub_eq`, `Papers.arxiv_2204_08277.tsum_pnat_add_pow_harmonic_sub_eq`, `Papers.arxiv_2204_08277.four_sin_sq_pi_div_five`, `Papers.arxiv_2204_08277.four_sin_sq_three_pi_div_five`, `Papers.arxiv_2204_08277.four_sin_sq_two_pi_div_five`, `Papers.arxiv_2204_08277.four_sin_sq_four_pi_div_five`, `Papers.arxiv_2204_08277.four_sin_sq_pi_div_six`, `Papers.arxiv_2204_08277.four_sin_sq_five_pi_div_six`, `Papers.arxiv_2204_08277.four_sin_sq_pi_div_four`, `Papers.arxiv_2204_08277.four_sin_sq_three_pi_div_four` |
| Theorem 1.1 (Eqs. (1.1)–(1.3), repaired Eq. (1.4), and formalization note refutation) | [MainTheorem.lean](Papers/arxiv_2204_08277/MainTheorem.lean) | `Papers.arxiv_2204_08277.sun_conjectures`, `Papers.arxiv_2204_08277.lucasNumber_two_mul_harmonic_sum_eq`, `Papers.arxiv_2204_08277.lucasV_five_five_harmonic_sum_eq`, `Papers.arxiv_2204_08277.lucasV_four_one_harmonic_sum_eq`, `Papers.arxiv_2204_08277.lucasV_four_two_harmonic_sum_eq`, `Papers.arxiv_2204_08277.lucasV_four_two_harmonic_sum_sub_printed_eq`, `Papers.arxiv_2204_08277.lucasV_four_two_harmonic_sum_ne_printed` |
| Paper umbrella | [`Papers.arxiv_2204_08277`](Papers/arxiv_2204_08277/) | Re-exports `LucasSequences`, `SpecialAngles`, and `MainTheorem` |
