# Lean 4 Formalization of `arXiv:2212.13305`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete Lean 4 formalization of John M. Campbell, *"Applications of a
class of transformations of complex sequences"* (`arXiv:2212.13305`,
`ComplexV8.tex`), placed in namespace
`Papers.arxiv_2212_13305`.

## Formalization Notes

None.

All compiled mathematical definitions, equations, theorems, and examples in
`ComplexV8.tex` (`arXiv:2212.13305`, John M. Campbell,
*"Applications of a class of transformations of complex sequences"*) are formalized faithfully as
stated (with tacit non-pole and convergence hypotheses made explicit where needed for real and
complex series).

## Source & Attribution

- **Title**: *Applications of a class of transformations of complex sequences*
- **Author(s)**: John M. Campbell
- **Copyright**: Copyright © 2022 John M. Campbell (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2212.13305 (`arXiv:2212.13305v1`); arXiv math.NT (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All original mathematical definitions, constructions, lemmas, theorems, examples, and derived
equations in `ComplexV8.tex` are formalized and verified under
**standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with no `sorry`s and no
additional axioms. (Equation `\label{expandedGuillera}` is a previously published external identity
of Guillera (2013) cited in Section 3.2; for the closing remark on `H'_{2i}` and `O_i`,
`sum_range_altHarmonic_two_mul_eq` and `sum_range_oddHarmonic_eq` formalize the exact partial-sum
reductions to `theorem_newRamanujan` and Guillera's `H_i` series.)

Where a series converges conditionally (such as Ramanujan's formula for `2 / π`, Levrie's `k = 0`
case, and Campbell's harmonic Ramanujan-like series for `-2 ln 2 / π`), results are stated via
convergence of partial sums (`Tendsto`); where the excess exceeds `1`, unconditional `HasSum` and
`Hypergeometric.generalized` identities are also proved.

## Module Map

- `Papers/arxiv_2212_13305.lean` — Top-level umbrella re-exporting all eight modules.
- `Papers/arxiv_2212_13305/MishevTransform.lean` — Section 1.1 Mishev sequence transform
  (`mishevTransform`, `mishev_inversion_field`, `mishev_inversion`), Section 2 inner `₂F₁(1)`
  evaluations (`mishevTransform_inv_sq_factorial`, `tsum_inv_sq_factorial_eq`), terminating
  three-parameter `₄F₃(-1)` evaluations (`terminating_fourThree_eval_field`,
  `terminating_fourThree_eval_complex`, `terminating_generalizedZeilberger`), and Section 3.2
  Jacobi polynomial representation (`mishevTransform_pow_div_sq_factorial`).
- `Papers/arxiv_2212_13305/FourThreeTerms.lean` — Alternating-pairing convergence principle
  (`tendsto_sum_range_neg_one_pow_of_pair`), series terms and pair differences (`fourThreeTerm`,
  `fourThreePairTerm`, `fourThreePairSum`), ratio recurrence, joint continuity, and compact-set
  `O((k+1)^{-δ})` decay (`exists_norm_fourThreeTerm_le_on_compact`).
- `Papers/arxiv_2212_13305/FourThreeBounds.lean` — Uniform `O((k+1)^{-1-δ})` pair-difference decay
  (`exists_norm_fourThreePairTerm_le_on_compact`), partial-sum and `HasSum` convergence
  (`tendsto_sum_range_fourThree_eq_pairSum`, `hasSum_fourThree_of_one_lt`), and holomorphy in each
  parameter (`differentiableOn_fourThreePairSum_{n,b,a}`).
- `Papers/arxiv_2212_13305/FourThreeCarlson.lean` — Closed-form Gamma ratio (`fourThreeRHS`),
  holomorphy of `fourThreeRHS`, Blaschke and Euler Beta half-plane bounds, Carlson uniqueness step
  (`fourThreePairSum_eq_rhs_of_real_pos`), and punctured-half-plane domain connectedness.
- `Papers/arxiv_2212_13305/FourThreeAnalytic.lean` — Full analytic continuation
  (`fourThreePairSum_eq_rhs_complex`), Theorem `\label{threereal}` (`theorem_threereal_complex`,
  `theorem_threereal_hasSum`, `theorem_threereal_real`), Equation `\label{generalizedZeilberger}`
  (`generalizedZeilberger_complex`, `generalizedZeilberger_real`), and complex paired-sum form of
  Equation `\label{Levriegeneralization}` (`levrie_generalization_pairSum_complex`).
- `Papers/arxiv_2212_13305/RamanujanAndExamples.lean` — Equation `\label{preciselysame}`
  (`preciselysame_real`, `preciselysame_complex`), Ramanujan's formula for `2 / π`
  (`theorem_maintheorem`), Section 3 Example 1 (`example1_{real,complex,nat}`), Section 3 Example 2
  (`example2_{real,complex,nat}`), and the exotic `2 √2 / 3` evaluation
  (`example2_exotic_{hasSum,generalized}`, `example2_exotic_{hasSum,generalized}_complex`).
- `Papers/arxiv_2212_13305/LevrieIdentity.lean` — Section 3.1 Equation
  `\label{Levriegeneralization}` (`levrie_generalization_{complex,real}`,
  `levrie_generalization_{hasSum,generalized}_{complex,real}`),
  Equation `\label{bPochhammerquotient}` (`bPochhammerquotient_eq`), and Theorem
  `\label{theoremLevrie2010}` (`theorem_levrie2010`, `theorem_levrie2010_hasSum`,
  `theorem_levrie2010_tsum`, `theorem_levrie2010_zero`).
- `Papers/arxiv_2212_13305/HarmonicRamanujan.lean` — Section 3.2 odd and alternating harmonic
  numbers (`Harmonic.oddHarmonic _ 1`, `altHarmonic`), Equation `\label{psidef}`
  (`digamma_eq_series`), digamma identities (`digamma_nat_add_half`, `real_digamma_nat_add_{half,one}`),
  termwise derivative at `b = 1` (`hasDerivAt_pochhammer_quotient_b`, `hasDerivAt_fourThreeTerm_b_at_one`),
  rigorous series differentiation (`hasDerivAt_levrie_rhs_at_one`, `hasSum_pair_harmonic_term`),
  Theorem `\label{newRamanujan}` / Equation `\label{20211214947PM1A}` (`theorem_newRamanujan`),
  and partial-sum reductions for `H'_{2i}` and `O_i` (`sum_range_altHarmonic_two_mul_eq`,
  `sum_range_oddHarmonic_eq`).
