# The $q$-Binomial Coefficient for Negative Arguments and Some $q$-Binomial Summation Identities

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of M. J. Kronenburg, *The q-Binomial Coefficient for Negative Arguments and Some q-Binomial Summation Identities* (`arXiv:2211.08256`).

## Source & Attribution

- **Title**: *The q-Binomial Coefficient for Negative Arguments and Some q-Binomial Summation Identities*
- **Author(s)**: M. J. Kronenburg
- **Copyright**: Copyright © 2022 M. J. Kronenburg (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2211.08256 (`arXiv:2211.08256v4`); arXiv math.CO (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All definitions, theorems, corollaries, and intermediate derivations across Sections 1–4 of `arXiv:2211.08256` are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero external megatheorems and zero open-conjecture hypotheses. All paper-specific declarations reside inside `namespace Papers.arxiv_2211_08256`.

- **Complex and integer $q$-binomial coefficients**: Jackson's complex $q$-Gamma functional equation away from poles, the complex $q$-binomial quotient $\binom{x}{y}_q$, complex symmetry and absorption, agreement with `QAnalogue.qBinom` at natural numbers, and the two-integer extension `qBinomInt` on $\mathbb{Z} \times \mathbb{Z}$ over arbitrary fields alongside primary and dual $q$-Pascal recurrences, $q$-Pochhammer quotient and product formulas, and boundary vanishing.
- **Negative-argument transformations, uniqueness, and self-reciprocity**: the finite $q$-Pochhammer reversal identity, upper- and lower-argument negation transformations (`qBinomInt_eq_neg_upper`, `qBinomInt_eq_neg_lower`), integer absorption, the three-branch negative-upper formula (`qBinomInt_of_neg`), axiomatic uniqueness from nonnegative quotient values, symmetry, and negative-upper absorption (`eq_qBinomInt_of_symm_of_absorption`), classical $q = 1$ reduction to `Ring.choose`, explicit evaluations at $n = -1$ and $(-3, -5)$, Gaussian polynomial palindromicity (`coeff_polyQBinom_palindromic`), and self-reciprocity (`qBinomInt_self_reciprocal`) together with $q^{-1}$ negation laws.
- **$q$-Binomial summation identities and negative-argument transformations**: finite and analytic negative-power $q$-binomial expansions (including $n = 0$), shifted product rules, full integer-argument $q$-Chu–Vandermonde (`sum_qBinomInt_chuVandermonde`), upper-index $q$-binomial convolution (`sum_qBinomInt_upper_conv`), alternating mixed summation (`sum_alt_qBinomInt_mul_upper`) with Kronecker-delta specializations, shifted alternating summation (`sum_alt_qBinomInt_shifted`), commutative-ring specializations for natural parameters, and the Section 4 negative-argument derivations transforming the summation identities into one another.

## Section-to-Module Mapping

| Source Section (`arXiv:2211.08256`) | Lean Module | Key Declarations (`Papers.arxiv_2211_08256.*`) |
|:--- |:--- |:--- |
| Umbrella export | `Papers/arxiv_2211_08256.lean` | Re-exports all four section modules |
| §1 Definitions and Basic Identities | `Papers/arxiv_2211_08256/BasicIdentities.lean` | `qGamma_add_one_of_ne_zero`, `qBinomComplex`, `qBinomComplex_symm`, `qBinomComplex_absorption`, `qBinomUpper`, `qBinomInt`, `qBinomInt_eq_qPochhammer_div`, `qBinomInt_eq_prod_Icc`, `qBinomInt_add_eq_prod_Icc`, `qBinomInt_eq_zero_of_gt`, `qBinomInt_eq_zero_of_neg` |
| §2 The $q$-Binomial Coefficient for Negative Arguments | `Papers/arxiv_2211_08256/NegativeArguments.lean` | `qPochhammer_eq_neg_pow_mul_inv`, `qBinomInt_eq_neg_upper`, `qBinomInt_sub_self`, `qBinomInt_eq_neg_lower`, `qBinomInt_of_neg`, `eq_qBinomInt_of_symm_of_absorption`, `qBinomInt_one_ofNat_eq_ringChoose`, `qBinomInt_neg_one`, `qBinomInt_neg_three_neg_five`, `coeff_polyQBinom_palindromic`, `qBinomInt_self_reciprocal`, `qBinomInt_inv_eq_neg_upper`, `qBinomInt_inv_eq_neg_lower` |
| §3 Some $q$-Binomial Summation Identities | `Papers/arxiv_2211_08256/SummationIdentities.lean` | `prod_one_add_mul_pow_eq_sum`, `hasSum_qBinomInt_neg_pow`, `inv_prod_one_sub_eq_tsum_qBinomInt`, `prod_one_add_mul_pow_add`, `sum_qBinomInt_chuVandermonde`, `sum_qBinomInt_chuVandermonde_dual`, `sum_qBinomInt_upper_conv`, `sum_qBinom_upper_conv`, `sum_alt_qBinomInt_mul_upper`, `sum_alt_qBinom_mul_upper`, `sum_alt_qBinomInt_pred`, `sum_alt_qBinomInt_self_zero` |
| §4 Transforming $q$-Binomial Summation Identities | `Papers/arxiv_2211_08256/SummationTransforms.lean` | `qBinomInt_neg_add_self`, `sum_alt_qBinomInt_shifted_eq`, `qBinomInt_sub_add_eq_neg_upper`, `sum_alt_qBinomInt_shifted`, `sum_alt_qBinom_shifted`, `qBinomInt_neg_eq_pred_upper`, `sum_qBinomInt_pred_upper_mul_upper`, `sum_qBinomInt_upper_conv_of_pred_upper`, `qBinomInt_neg_shift_eq_pred`, `exponent_transform_qbinsum3_to_qbinsum1`, `sum_qBinomInt_chuVandermonde_dual_of_alt`, `sum_qBinomInt_chuVandermonde_of_alt` |
