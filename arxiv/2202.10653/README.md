# Multiplicative Functions Commutable with Binary Quadratic Forms $x^2 \pm xy + y^2$

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, unconditional Lean 4 formalization under standard Lean axioms of Poo-Sung Park's classification (`arXiv:2202.10653v1`) of complex-valued multiplicative arithmetic functions commuting with the binary quadratic forms $x^2 + xy + y^2$ and $x^2 - xy + y^2$ of discriminant $-3$.

## Formalization Notes

See `## Formalization Notes` (`None.`).

## Source & Attribution

- **Title**: *Multiplicative functions commutable with binary quadratic forms $x^2 \pm xy + y^2$*
- **Author(s)**: Poo-Sung Park
- **Copyright**: Copyright © 2022 Poo-Sung Park (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2202.10653 (`arXiv:2202.10653v1`); arXiv math.NT (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

Every theorem and proof in `arXiv:2202.10653v1` is formalized unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero external megatheorems, and zero omitted sections.

Arithmetic functions $f : \mathbb{N} \to \mathbb{C}$ on positive integers are modeled on Mathlib's canonical `ArithmeticFunction ℂ` carrier (`f 0 = 0`) with `ArithmeticFunction.IsMultiplicative f`. On positive integers $x, y > 0$, the quadratic form $x^2 - xy + y^2$ is written as `x ^ 2 + y ^ 2 - x * y` in `ℕ`, accompanied by explicit order and cast lemmas (`mul_le_sq_add_sq`, `sq_add_sq_sub_mul_pos`, `intCast_sq_add_sq_sub_mul`, `complexCast_sq_add_sq_sub_mul`) verifying $x y < x^2 + y^2$ so that natural subtraction never truncates.

The two main classification theorems in `namespace Papers.arxiv_2202_10653` are:

1. **Classification for $x^2 + xy + y^2$** (`eq_id_of_map_sq_add_mul_add_sq`, `map_sq_add_mul_add_sq_iff_eq_id`, `isMultiplicative_and_map_sq_add_mul_add_sq_iff`): if `f : ArithmeticFunction ℂ` is multiplicative and satisfies
   $$f(x^2 + xy + y^2) = f(x)^2 + f(x) f(y) + f(y)^2 \qquad (\forall\, x, y > 0),$$
   then `f = (ArithmeticFunction.id : ArithmeticFunction ℂ)`.
2. **Classification for $x^2 - xy + y^2$** (`map_sq_sub_mul_add_sq_iff`, `isMultiplicative_and_map_sq_sub_mul_add_sq_iff`): a multiplicative function `f : ArithmeticFunction ℂ` satisfies
   $$f(x^2 - xy + y^2) = f(x)^2 - f(x) f(y) + f(y)^2 \qquad (\forall\, x, y > 0)$$
   if and only if `f` is one of three pairwise distinct families:
   - the identity function `(ArithmeticFunction.id : ArithmeticFunction ℂ)` ($f(n) = n$ for $n > 0$),
   - the constant-$1$ function `(ArithmeticFunction.zeta : ArithmeticFunction ℂ)` ($f(n) = 1$ for $n > 0$), or
   - the non-multiple indicator `nonDvdIndicator p` ($f_p(n) = 0$ if $p \mid n$, $1$ if $p \nmid n$) for some prime $p \equiv 2 \pmod{3}$.

## Section-to-Module Mapping

| Paper section (`main.tex`, `arXiv:2202.10653v1`) | Lean module | Main declarations |
|:--- |:--- |:--- |
| §2, Theorem 2.2(3) definition & prime representation preliminaries (lines 231–246, 330) | `Papers/arxiv_2202_10653/Defs.lean` | `nonDvdIndicator`, `isMultiplicative_nonDvdIndicator`, `id_ne_zeta_complex`, `id_ne_nonDvdIndicator`, `zeta_ne_nonDvdIndicator_of_ne_zero`, `nonDvdIndicator_inj_of_prime`, `mul_le_sq_add_sq`, `sq_add_sq_sub_mul_pos`, `dvd_sq_add_sq_sub_mul_iff_of_prime_modEq_two`, `exists_pos_sq_add_sq_sub_mul_eq_prime_iff` |
| §2, Theorem 2.1 (lines 72–219) | `Papers/arxiv_2202_10653/PlusForm.lean` | `map_three_eq_three_of_map_sq_add_mul_add_sq`, `map_sq_eq_sq_of_not_dvd_three`, `map_eq_natCast_of_le_twenty_eight`, `map_eq_natCast_of_map_sq_add_mul_add_sq`, `eq_id_of_map_sq_add_mul_add_sq`, `map_sq_add_mul_add_sq_iff_eq_id`, `isMultiplicative_and_map_sq_add_mul_add_sq_iff` |
| §2, Theorem 2.2 (lines 222–347) | `Papers/arxiv_2202_10653/MinusForm.lean` | `map_sq_sub_mul_add_sq_id`, `map_sq_sub_mul_add_sq_zeta`, `map_sq_sub_mul_add_sq_nonDvdIndicator`, `map_sq_eq_sq_of_map_sq_sub_mul_add_sq`, `map_two_cases_of_map_sq_sub_mul_add_sq`, `eq_one_or_map_succ_eq_add_one`, `eq_id_of_map_two_eq_two`, `eq_nonDvdIndicator_two_of_map_two_eq_zero`, `eq_zeta_or_nonDvdIndicator_of_map_two_eq_one`, `map_sq_sub_mul_add_sq_iff`, `isMultiplicative_and_map_sq_sub_mul_add_sq_iff` |
| Umbrella re-export | `Papers/arxiv_2202_10653.lean` | Re-exports `Defs`, `PlusForm`, and `MinusForm` |
