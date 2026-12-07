# Descartes's "Rule of Signs'' and Poincaré's Positivstellensatz

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`) under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) of:

> Melvyn B. Nathanson, *Descartes's "Rule of Signs'' and Poincaré's Positivstellensatz*,
> `arXiv:2209.15599` (2022).

## Source & Attribution

- **Title**: *Descartes's "Rule of Signs'' and Poincaré's Positivstellensatz*
- **Author(s)**: Melvyn B. Nathanson
- **Copyright**: Copyright © 2022 Melvyn B. Nathanson (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2209.15599 (`arXiv:2209.15599v1`); arXiv math.AG (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every definition, lemma, and theorem compiled in main.tex is formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no custom axioms, external pillars, or open-conjecture hypotheses.

## Module Map

| Module | Source correspondence | Main declarations |
|:--- |:--- |:--- |
| [TrigIdentity.lean](Papers/arxiv_2209_15599/TrigIdentity.lean) | Appendix A (Equations (1)–(3), Lemma 1), Section 2 root-pair multipliers | `trigIdentity_aux_mid`, `trigIdentity_aux_two`, `trigIdentity_aux_last`, `poincareQuadratic`, `poincareMultiplier`, `poincare_trigIdentity`, `rootPairQuadratic`, `rootPairMultiplier`, `coeff_rootPairMultiplier_nonneg`, `coeff_rootPairQuadratic_mul_rootPairMultiplier_nonneg` |
| [PositiveCoeffs.lean](Papers/arxiv_2209_15599/PositiveCoeffs.lean) | Section 1 (`V(F)`, `Z(F)`, `ν(F)`, positive coefficients via `Polynomial.HasNonnegCoeffs`, Descartes's parity) | `hasNonnegCoeffs_iff_ne_zero_pos`, `hasNonnegCoeffs_signVariations_eq_zero`, `hasNonnegCoeffs_posRootCount_eq_zero`, `posRootCount`, `descartesDefect`, `posRootCount_le_signVariations`, `even_descartesDefect` |
| [SignVariations.lean](Papers/arxiv_2209_15599/SignVariations.lean) | Appendix A (Lemma 2, Lemma 3) | `signVariations_prod_X_sub_C`, `poincare_signVariations_mul_expand`, `signVariations_expand`, `poincare_signVariations_mul_expand_eq_expand` |
| [Positivstellensatz.lean](Papers/arxiv_2209_15599/Positivstellensatz.lean) | Section 1 & Section 2 (Theorem 1, Theorem 2) | `poincare_positivstellensatz_exists_multiplier`, `poincare_positivstellensatz`, `poincare_positivstellensatz_rule_of_signs`, `poincare_remove_descartesDefect`, `example_no_pos_roots_certificate`, `example_remove_descartesDefect_cubic` |
| [../arxiv-2209.15599.lean](Papers/arxiv_2209_15599/) | Root export umbrella | Exports all four modules |
