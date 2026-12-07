# Gosper's Algorithm and Bell Numbers (`arXiv:2210.13520v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Robert Dougherty-Bliss, *"Gosper's algorithm and Bell numbers"* (`arXiv:2210.13520v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, and `Quot.sound`).

## Source & Attribution

- **Title**: *Gosper's algorithm and Bell numbers*
- **Author(s)**: Robert Dougherty-Bliss
- **Copyright**: Copyright © 2022 Robert Dougherty-Bliss (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2210.13520 (`arXiv:2210.13520v1`); arXiv cs.SC (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers all mathematical definitions, propositions, equations, parameter specializations, and explicit finite-sum evaluations in the compiled text of `main.tex` (`arXiv:2210.13520v1`). Every theorem is proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) over arbitrary characteristic-zero fields `K` (and specialized to `ℚ`, `ℝ`, and `ℂ` where analytic derivatives or numerical evaluations appear).

## Module Map

- [`Papers/arxiv_2210_13520.lean`](Papers/arxiv_2210_13520/): Public root module re-exporting all six submodules.
- [`GosperSummability.lean`](Papers/arxiv_2210_13520/GosperSummability.lean): Forward-difference Gosper summability (`IsGosperSummable`), Gosper's polynomial equation and kernel-shell decision theorem (`gosper_theorem_iff`), rising-factorial difference operators (`gosperOpInvPoch`, `gosperOpPoch`), degree rigidity, existence and uniqueness of summable constant offsets, and the introductory examples `∑_{k=0}^n (k - 1)/k! = -1/n!` (`gosper_example_sub_one_div_factorial`) and non-summability of `1/k!` (`not_isGosperSummable_inv_factorial`).
- [`PolyNormalForm.lean`](Papers/arxiv_2210_13520/PolyNormalForm.lean): Section 1 polynomial normal form (`IsPolyNormalForm`), rational function decomposition (`exists_polyNormalForm`), multiplicative shell-kernel product representation (`hypergeometric_eq_const_mul_shell_mul_prod`), Gosper's algorithm in polynomial normal form (`gosper_antidifference_of_polyNormalForm`, `gosper_theorem_of_polyNormalForm_iff`), and concrete Section 1 normal-form and antidifference witnesses.
- [`ExponentialGenerating.lean`](Papers/arxiv_2210_13520/ExponentialGenerating.lean): Formal power series differential equations and uniqueness (`eq_C_mul_expSubst_of_derivative_eq_mul`), exponential generating series for Bell numbers (`bellSeries`, linked to `PowerSeries.completeBellSeries`) and rising-factorial hypergeometric terms (`egfF`, `egfG`), binomial coefficient recurrences, integer-exponent Bell-number factorizations (`egfF_eq_exp_mul_bellSeries_zpow`, `egfG_inv_eq_exp_mul_bellSeries_neg_zpow` and real/complex analytic forms), and real/complex `iteratedDeriv` bridges at `0`.
- [`SummabilityTheorems.lean`](Papers/arxiv_2210_13520/SummabilityTheorems.lean): Section 2 main results:
  - **Proposition 1** (`gosperSummable_pow_sub_bell_div_factorial_iff`, `gosperSummable_pow_sub_seq_div_factorial_iff`): `(k^d - β) / k!` is Gosper summable iff `β = b(d)`.
  - **Proposition 2** (`gosperSummable_pow_sub_mul_pow_div_ascPochhammer_iff`, `gosperSummable_real_invPoch_iff_iteratedDeriv`, `gosperSummable_complex_invPoch_iff_iteratedDeriv`): `(k^d - β) z^k / a^{\overline{k}}` is Gosper summable iff `β = d! [X^d] f_{a, z}(X)`.
  - **Proposition 3** (`gosperSummable_pow_sub_mul_pow_mul_ascPochhammer_iff`, `gosperSummable_real_poch_iff_iteratedDeriv`, `gosperSummable_complex_poch_iff_iteratedDeriv`): `(k^d - β) z^k a^{\overline{k}}` is Gosper summable iff `β = d! [X^d] g_{a, z}(X)`.
- [`ExplicitGouldFormulas.lean`](Papers/arxiv_2210_13520/ExplicitGouldFormulas.lean): Section 3 Gosper basis polynomials `p_d(X) = X^{d+1} - (X + 1)^d` (`bellBasisPoly`), unit-lower-triangular change-of-basis matrix `A` (`bellChangeMatrix`, `bellBasisPoly_eq_sum_bellChangeMatrix`), inverse Gould matrix `B` (`gouldMatrix`) and 0-indexed OEIS A121207 / A040027 correspondence (`oeisA121207`, `gouldMatrix_eq_oeisA121207`), closed-form partial sums (**Proposition 4**, `sum_pow_sub_bell_div_factorial`), and the falling-factorial Bell number ratio formula (`bell_eq_ratio_descFactorial`).
- [`BellConnections.lean`](Papers/arxiv_2210_13520/BellConnections.lean): Section 4 binomial and multinomial convolutions (`factorial_mul_coeff_egfF_nat`, `factorial_mul_coeff_egfG_neg_inv_nat`, `factorial_mul_coeff_bellSeries_pow`, `factorial_mul_coeff_evalNegHom_bellSeries_pow`), all five parameter specializations (`(a, z) ∈ {(1, 2), (1/2, 1), (1, -1), (1, -1/2), (1/2, -1)}`), all nine concrete partial-sum evaluations from the Introduction and Section 4, and formalized counterexamples for typographical discrepancies in the preprint.

## Formalization Notes

All references below are to the compiled LaTeX source `main.tex` (`arXiv:2210.13520v1`) of Robert Dougherty-Bliss, *"Gosper's algorithm and Bell numbers"*. Every numbered theorem and proposition in `arXiv:2210.13520v1` holds as stated; five displayed equations in the proof of Proposition 3 and in Section 4 contain minor typographical slips that have been sharply repaired alongside public zero-`sorry` standard-Lean-axioms disproofs and counterexamples. No downstream results are omitted, as all subsequent identities and numerical partial sums in Section 4 use the repaired expressions.

1. **Omitted Term $z c(d + 1)$ in the Rearranged Recurrence (Section 2, Proof of Proposition 3, `main.tex:291`, `arXiv:2210.13520v1`)**:
   - **Printed statement**: Moving the sum in $z c(d + 1) = c(d) - z \sum_{0 \le j \le d} \bigl(a \binom{d}{j} + \binom{d}{j - 1}\bigr) c(j)$ (`main.tex:287`) to the left-hand side is printed as $c(d) = z \sum_j \bigl(a \binom{d}{j} + \binom{d}{j - 1}\bigr) c(j)$.
   - **Mathematical discrepancy and repair**: Moving the sum yields $c(d) = z c(d + 1) + z \sum_{j = 0}^d \bigl(a \binom{d}{j} + \binom{d}{j - 1}\bigr) c(j) = z \sum_{j = 0}^d \binom{d}{j} (a c(j) + c(j + 1))$.
   - **Lean declarations**: Sharp repaired identities `Papers.arxiv_2210_13520.factorial_mul_coeff_egfG_lhs_rec`; concrete counterexample at $a = 2, z = 1, d = 0$ over `ℚ` (`-1 ≠ -2`) `Papers.arxiv_2210_13520.erratum_prop3_rec_lhs_counterexample` and general quantified disproof `Papers.arxiv_2210_13520.not_prop3_rec_lhs` (`ExponentialGenerating.lean`).

2. **Omitted Factor $a$ in the Differential Equation for $C(x)$ (Section 2, Proof of Proposition 3, `main.tex:296`, `arXiv:2210.13520v1`)**:
   - **Printed statement**: For $C(x) = -\exp(z^{-1} - a x - z^{-1} e^{-x})$, the intermediate display in the proof of Proposition 3 states $C(x) = z (e^x C(x) + e^x C'(x))$.
   - **Mathematical discrepancy and repair**: Differentiating yields $C'(x) = (-a + z^{-1} e^{-x}) C(x)$, so $C(x) = z e^x (a C(x) + C'(x))$ (matching both the recurrence on `main.tex:287` and the solution $C(x)$ on `main.tex:298`).
   - **Lean declarations**: Sharp repaired ODE `Papers.arxiv_2210_13520.prop3_egf_ode` and uniqueness `Papers.arxiv_2210_13520.eq_neg_egfG_of_ode`; concrete counterexample at $a = 2, z = 1$ over `ℚ` `Papers.arxiv_2210_13520.erratum_prop3_unscaled_ode_counterexample` and general quantified disproof `Papers.arxiv_2210_13520.not_prop3_unscaled_ode` (`ExponentialGenerating.lean`).

3. **Binomial Self-Convolution Index at $a = 1, z = 2$ (Section 4, `main.tex:461`, `arXiv:2210.13520v1`)**:
   - **Printed statement**: For $f_{1, 2}(x) = B(x)^2$, the summability constant for $((k^d - c(d)) 2^k) / k!$ is printed as $c(d) = \sum_j \binom{d}{j} b(d) b(d - j)$.
   - **Mathematical discrepancy and repair**: By the binomial product rule for exponential generating functions, $c(d) = \sum_{j = 0}^d \binom{d}{j} b(j) b(d - j)$ with $b(j)$ in the first factor (matching the sequence $2, 6, 22, 94$ for $d = 1, 2, 3, 4$ on `main.tex:462` and all four partial sums on `main.tex:464–467`).
   - **Lean declarations**: Sharp repaired formula and summability equivalence `Papers.arxiv_2210_13520.factorial_mul_coeff_egfF_one_two` and `Papers.arxiv_2210_13520.gosperSummable_two_pow_div_factorial_iff`; counterexample at $d = 2$ (`10 ≠ 6`) `Papers.arxiv_2210_13520.erratum_f_one_two_conv_counterexample` and quantified disproof `Papers.arxiv_2210_13520.not_gosperSummable_two_pow_div_factorial_imp_printed` (`BellConnections.lean`).

4. **Generating-Function Label and Convolution Index at $a = 1/2, z = 1$ (Section 4, `main.tex:469` and `main.tex:474`, `arXiv:2210.13520v1`)**:
   - **Printed statement**: Under the examples for $z^k / a^{\overline{k}}$, setting $a = 1/2, z = 1$ is printed as $g_{1/2, 1}(x) = e^{x/2} B(x)$ (`main.tex:469`), and the summability constant for $(k^d - c(d)) / (1/2)^{\overline{k}}$ is printed as $c(d) = \sum_j \binom{d}{j} b(d) / 2^{d - j}$ (`main.tex:474`).
   - **Mathematical discrepancy and repair**: Terms with $a^{\overline{k}}$ in the denominator correspond to $f_{a, z}(x)$ (`\eqref{feqn}`), so $f_{1/2, 1}(x) = e^{x/2} B(x)$ (whereas $g_{1/2, 1}(x) = \exp(1 - x/2 - e^{-x})$) and $c(d) = \sum_{j = 0}^d \binom{d}{j} b(j) / 2^{d - j}$.
   - **Lean declarations**: Repaired generating function, coefficient identity, and summability equivalences `Papers.arxiv_2210_13520.egfF_half_one`, `Papers.arxiv_2210_13520.factorial_mul_coeff_egfF_half_one`, `Papers.arxiv_2210_13520.gosperSummable_div_ascPochhammer_half_iff`, and `Papers.arxiv_2210_13520.gosperSummable_four_pow_mul_factorial_div_two_mul_factorial_iff`; formal and real analytic counterexamples `Papers.arxiv_2210_13520.erratum_g_half_one_counterexample` and `Papers.arxiv_2210_13520.erratum_g_half_one_real_counterexample`; $d = 2$ convolution counterexample (`9/2 ≠ 13/4`) `Papers.arxiv_2210_13520.erratum_f_half_one_conv_counterexample` and quantified disproof `Papers.arxiv_2210_13520.not_gosperSummable_div_ascPochhammer_half_imp_printed` (`BellConnections.lean`).

5. **Alternating Binomial Convolution Index at $a = 1/2, z = -1$ (Section 4, `main.tex:497`, `arXiv:2210.13520v1`)**:
   - **Printed statement**: For $g_{1/2, -1}(x) = e^{-x/2} B(-x)$, the summability constant for $(k^d - c(d)) (-1)^k (1/2)^{\overline{k}}$ is printed as $c(d) = (-1)^d \sum_j \binom{d}{j} b(d) / 2^{d - j}$.
   - **Mathematical discrepancy and repair**: Expanding $e^{-x/2} B(-x)$ yields $c(d) = (-1)^d \sum_{j = 0}^d \binom{d}{j} b(j) / 2^{d - j}$ with $b(j)$ rather than $b(d)$.
   - **Lean declarations**: Repaired coefficient identity and summability equivalences `Papers.arxiv_2210_13520.factorial_mul_coeff_egfG_half_neg_one`, `Papers.arxiv_2210_13520.gosperSummable_neg_one_pow_mul_ascPochhammer_half_iff`, and `Papers.arxiv_2210_13520.gosperSummable_neg_one_pow_mul_two_mul_factorial_div_iff`; counterexample at $d = 2$ (`9/2 ≠ 13/4`) `Papers.arxiv_2210_13520.erratum_g_half_neg_one_conv_counterexample` and quantified disproof `Papers.arxiv_2210_13520.not_gosperSummable_neg_one_pow_mul_ascPochhammer_half_imp_printed` (`BellConnections.lean`).

6. **OEIS A121207 Prose Recurrence Display (Section 3, `main.tex:362`, `arXiv:2210.13520v1`)**:
   - **Note**: The introductory display for OEIS A121207 writes $T_{(d+1)j} = \sum_{i=0}^{d-j-1} \binom{r}{i} T_{(d-i)j}$, whereas Proposition 4 (`main.tex:376`) and the inverse derivation (`main.tex:402–407`) state the exact recurrence $B_{jj} = 1$, $B_{(d+1)j} = \sum_{k=0}^{d-j} \binom{d}{k} B_{(d-k)j}$ ($d \ge j$), formalized in `Papers.arxiv_2210_13520.gouldMatrix` and `Papers.arxiv_2210_13520.oeisA121207` (`Papers.arxiv_2210_13520.gouldMatrix_eq_oeisA121207` in `ExplicitGouldFormulas.lean`).
