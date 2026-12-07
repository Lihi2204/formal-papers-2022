# The Integrality of the Genocchi Numbers Obtained Through a New Identity and Other Results

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Bakir Farhi, *"The integrality of the Genocchi numbers obtained through a new identity and other results"*, `arXiv:2204.12760` (2022).

## Formalization Notes

Paper: Bakir Farhi, *"The integrality of the Genocchi numbers obtained through a new identity and other results"*, `arXiv:2204.12760` (2022).

None.

## Source & Attribution

- **Title**: *The integrality of the Genocchi numbers obtained through a new identity and other results*
- **Author(s)**: Bakir Farhi
- **Copyright**: Copyright © 2022 Bakir Farhi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2204.12760 (`arXiv:2204.12760v1`); arXiv math.NT (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every definition, proposition, corollary, theorem, cited identity, and counterexample observation across Sections 1–3 of `arXiv:2204.12760` is formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry` declarations and zero external axiomatized pillars:

- Classical Genocchi numbers (`genocchiNumber : ℕ → ℚ`), Bernoulli numbers (`bernoulli : ℕ → ℚ`), signed Stirling numbers of the first kind (`Nat.signedStirlingFirst : ℕ → ℕ → ℤ`), Stirling numbers of the second kind (`Nat.stirlingSecond : ℕ → ℕ → ℕ`), `Nat.lcmUpto`, and rational $p$-adic valuations (`padicValRat`) are represented directly on their canonical library types, with all paper-specific definitions and theorems placed inside `namespace Papers.arxiv_2204_12760`.
- Exponential generating function identities are formalized both as formal power series identities over commutative $\mathbb{Q}$-algebras and as convergent real analytic power series expansions (`HasSum` and `HasFPowerSeriesOnBall` on the open unit interval $(-1, 1)$).
- Section 3 poses two open-ended research problems ("find a generalization of Theorem 2.5 to primes $p > 2$" and "find a combinatorial interpretation for Formula `(2.1)`"), which ask for new mathematical constructions rather than closed logical propositions; the concrete mathematical statement in Problem 1—that the naive inequality $\vartheta_p(\sum_{k=1}^n p^k / k) \ge s_p(n)$ fails at $n = 2$ for every prime $p > 2$—is formalized and proved in full generality.

## Module Structure and Source Mapping

| Module | Source Coverage (`arXiv:2204.12760`) | Key Declarations (`Papers.arxiv_2204_12760`) |
|:--- |:--- |:--- |
| `Papers/arxiv_2204_12760/Sequence.lean` | Section 1 (, , , , Bernoulli bridge, Seidel's identity, ); Section 2 (, Proposition 2.2  / , Rockett's identity ) | `padicValNat_factorial_eq_div`, `sum_Icc_signedStirlingFirst_mul_stirlingSecond`, `hasSum_Ici_signedStirlingFirst_div_factorial`, `sum_choose_mul_genocchiNumber_add`, `seqA`, `seqA_rat_recurrence`, `seqA_eq_factorial_div_two_pow_mul_sum`, `sum_inv_choose_eq` |
| `Papers/arxiv_2204_12760/GenocchiIdentity.lean` | Section 2 (Corollary 2.3  / , Corollary 2.4  /  / , Proposition 1 , Theorem 2.1  / ) | `seqAEgf`, `two_sub_X_mul_seqAEgf`, `hasSum_seqA_div_factorial`, `hasFPowerSeriesOnBall_seqA`, `seqAEgf_eq_neg_subst_genocchi`, `seqA_rat_eq_signed_sum_genocchi_mul_signedStirlingFirst`, `stirling_inversion_real_iff`, `genocchiNumber_eq_sum_Icc_factorial_mul_stirlingSecond`, `genocchiNumber_eq_sum_triangle_factorial_mul_stirlingSecond`, `genocchiInt`, `exists_int_eq_genocchiNumber`, `genocchiNumber_identity_and_integrality` |
| `Papers/arxiv_2204_12760/BinomialLcm.lean` | Section 2 (Farhi's binomial-LCM identity , LCM-scaled reciprocal binomial sum, $\vartheta_2(2^n / \mathrm{lcm}(1, \dots, n))$, bound comparison); Section 3 (Problem 1 counterexample for primes $p > 2$) | `binomialRowLcm`, `mul_binomialRowLcm_eq_lcmUpto`, `binomialRowLcm_rat_eq`, `scaledInvChooseSumNat`, `padicValRat_two_pow_div_lcmUpto`, `digits_two_sum_le_sub_floor_log`, `digits_two_sum_lt_sub_floor_log_of_four_le`, `not_digits_sum_le_padicValRat_sum_pow_div_two` |
| `Papers/arxiv_2204_12760/DyadicValuations.lean` | Section 2 (Theorem 2.5 , Equations  and , tightness benchmark at $n = 7$) | `sum_two_pow_div_pos`, `digits_two_sum_le_padicValRat_sum_two_pow_div`, `sum_two_pow_div_eq_two_pow_div_lcmUpto_mul`, `sub_floor_log_le_padicValRat_sum_two_pow_div`, `padicValRat_sum_two_pow_div_bounds`, `sharpness_witness_seven` |
| `Papers/arxiv_2204_12760.lean` | Paper umbrella re-exporting all submodules | Re-exports `Sequence`, `GenocchiIdentity`, `BinomialLcm`, and `DyadicValuations` |

## Verification

Build and check this formalization from the repository root with:

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module 'Papers.arxiv_2204_12760'
```
