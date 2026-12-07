# Upper Bound of the Information Flow From Children to Parent Node on Trees (`arXiv:2204.10618v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Cassius Manuel's *"An Upper Bound of the Information Flow From Children to
Parent Node on Trees"* (`arXiv:2204.10618v1`), proven under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *An Upper Bound of the Information Flow From Children to Parent Node on Trees*
- **Author(s)**: Cassius Manuel
- **Copyright**: Copyright © 2022 Cassius Manuel (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2204.10618 (`arXiv:2204.10618v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, constructions, lemmas, propositions, theorems, and
corollaries in the compiled TeX source `aap-template.tex`
(`arXiv:2204.10618v1`). Every declaration is formalized in `namespace Papers.arxiv_2204_10618`
reusing canonical finite-state Markov chain, Perron–Frobenius, reversible spectral, and
singular-value definitions from `Mathlib`, `TauCeti`, and `PaperLib`.

## Formalization Notes

Three minor statement divergences in `aap-template.tex`
(`arXiv:2204.10618v1`) are accompanied by compiling counterexamples and repaired formulations inside
`namespace Papers.arxiv_2204_10618` under all standing assumptions of the paper:

1. **Threshold `4ε / (1 + 2ε)` vs. `2ε / (1 + ε)` in Section 6 and the proof step of Proposition 9.1**
   (`aap-template.tex:418-591, 752-772`, `arXiv:2204.10618v1`):
   - *Context*: In the proof of Lemma 6.1 (Eq. (32),
     `aap-template.tex:431-433`), the binomial series term `1 / c!`
     for `c ≥ 2` is bounded by `1 / 2 ^ c` rather than `1 / 2 ^ (c - 1)` (at `c = 2`,
     `1 / 2! = 1 / 2` exceeds `1 / 2 ^ 2 = 1 / 4`), yielding the permissive threshold
     `S ≤ 4ε / (1 + 2ε)` (and the associated error term `4ε² / (1 + 2ε)` with positivity threshold
     `ε < (1 + √5) / 4` in Theorems 6.3(b) and 6.4(b)).
   - *Counterexamples*:
     - `Papers.arxiv_2204_10618.not_poly_inequality_four_div` and
       `Papers.arxiv_2204_10618.not_poly_inequality_literal`
       (`InformationFlowCounterexamples.lean`): at `d = 3`, `S = 1 / 10`, and `ε = 3 / 100`,
       `S ≤ 4ε / (1 + 2ε)` holds while `(1 + S / d) ^ d ≤ 1 + (1 + ε) * S` fails.
     - `Papers.arxiv_2204_10618.not_mixing_dependence_four_div`
       (`InformationFlowCounterexamples.lean`): on `Fin 2` with `d = 3`, `π = (1/2, 1/2)`,
       `P_c = (99/100) Π + (1/100) I`, `ε = 3 / 394`, and leaf pattern `(0, 0, 0)`,
       `∑ c, ‖m_c‖_∞ ≤ 4ε / (1 + 2ε)` holds while both `|D(∂) - 1| ≤ ε ∑ c, ‖m_c‖_∞` and
       `|D(∂) - 1| ≤ 4ε² / (1 + 2ε)` fail.
     - `Papers.arxiv_2204_10618.not_hadamard_and_rootByChildren_four_div`
       (`InformationFlowCounterexamples.lean`): on `Fin 2` with `d = 3`, `π = (1/100, 99/100)`,
       `P_c = (9899/9900) Π + (1/9900) I`, `C_c = 1 / 9900`, `ε = 1 / 126`, and leaf pattern
       `(0, 0, 0)`, the `4ε / (1 + 2ε)` hypotheses of Theorem 6.3 and
       Theorem 6.4 hold while all four conclusions (6.3a, 6.3b,
       6.4a, 6.4b) with `4ε² / (1 + 2ε)` fail.
   - *Repairs and preservation of Section 8–9 thresholds*:
     - Lemma 6.1, Lemma 6.2, Theorem 6.3, and Theorem 6.4 are
       formalized in `InformationFlow.lean` under the sharp threshold `2ε / (1 + ε)` (and error
       term `2ε² / (1 + ε)` with positivity condition `ε < 1` in parts `(b)`).
     - All downstream Section 8–9 threshold constants (`Theorem 8.1`,
       `Corollary 8.2` for `P - Π` as noted in item 3, `Corollary 8.3`, `Proposition 9.1`
       with strictness qualified as in item 2, and `Proposition 9.2`) hold with their exact
       published expressions (`4ε / (1 + 2ε)` in Proposition 9.1 via direct telescoping and
       Cauchy–Schwarz in `UnsolvabilityExpectation.lean`, `min (1 / 3) (π_min / √(1 - π_min))` in
       Theorem 8.1 and Corollary 8.3 via direct Bernoulli–Weierstrass and exponential-convexity
       bounds in `InformationFlow.lean` and `UnsolvabilityPatternwise.lean`, and
       `min (1 / 3) ((8 / 5) * (π_min / √(1 - π_min)))` in Proposition 9.2 by instantiating
       Proposition 9.1 at `ε = 2`).

2. **Strict inequality `<` vs. `≤` when `d = 0` or all child memory vectors vanish**
   (`aap-template.tex:452-591, 752-772`, `arXiv:2204.10618v1`):
   - *Context*: Lemma 6.2, Theorem 6.3,
     Theorem 6.4, and Proposition 9.1
     (`aap-template.tex:752-756`) write strict `<` without excluding `d = 0` or the degenerate case
     where all child memory vectors vanish (`m_c = 0`), in which case both sides equal `0`.
   - *Counterexamples*:
     - `Papers.arxiv_2204_10618.not_strict_at_uniform_likelihood` and
       `Papers.arxiv_2204_10618.not_strict_at_uniform_likelihood_dary`
       (`InformationFlowCounterexamples.lean`) and
       `Papers.arxiv_2204_10618.not_expectedMemDist_node_strict_at_uninformative`
       (`UnsolvabilityWitnesses.lean`) exhibit depth-2 trees on `Fin 2` with stationary-projection
       child subtrees where all hypotheses hold and both sides vanish.
   - *Repairs*: Nonstrict `≤` is proved unconditionally for all `d : ℕ` and `0 ≤ C_c`, while strict
     `<` is proved for all `1 ≤ d` with `0 < C_c` and nontrivial child memory (`∃ c, m_c ≠ 0` or
     an observable informative child pattern).

3. **Centered matrix `P - Π` vs. `P` in Corollary 8.2**
   (`aap-template.tex:737-739`, `arXiv:2204.10618v1`):
   - *Context*: Corollary 8.2 refers to "the largest singular value `σ₁`" without repeating from
     Subsection 4.6 (`aap-template.tex:342-352`) that `σ₁` is the
     largest singular value of the centered matrix `P - Π` (`Π = 1 π^T`) rather than `P` itself.
   - *Counterexample and repair*: `Papers.arxiv_2204_10618.not_singularValue_zero_mul_lt_cor82`
     (`UnsolvabilityPatternwise.lean`) proves `P.singularValue 0 * d ≥ 1` for every nonempty
     row-stochastic matrix `P` and `d ≥ 1` (while the right-hand side is at most `1 / 3`), and
     `Papers.arxiv_2204_10618.isUnsolvable_of_singularValue_sub_stationaryProj` proves the
     intended criterion for `(P - stationaryProj π).singularValue 0`.

## Paper-to-Lean Correspondence

| TeX Item (`aap-template.tex`) | Lean Declaration(s) |
| --- | --- |
| Section 3 | `ChannelTree`, `Pattern`, `NodeAssignment`, `likelihood`, `condPatternProb_eq_likelihood`, `patternProb_eq_dotProduct` |
| Proposition 4.1 | `existsUnique_pos_stationary_of_isIrreducible`, `primitive_spectrum_properties`, `reversible_spectral_decomposition`, `sup'_abs_meanZeroEigenvalues_eq_secondEigenvalueAbs` |
| Proposition 4.2 | `weightedL2Norm_sub_l2Inner_one_sq`, `weightedL2Norm_sub_l2Inner_one_le`, `weightedL2Norm_sub_smul_one_le` |
| Definition 4.3 (`subsec:memory_vector`) | `normLikelihood`, `posteriorDist`, `memoryVec`, `weightedL2Norm_memoryVec_sq_bounds`, `weightedL2Norm_mulVec_sub_one_le_secondEigenvalueAbs`, `weightedL2Norm_mulVec_sub_one_le_singularValue` |
| Section 5 | `indepProb`, `dependenceFactor`, `patternProb_node_eq_dependenceFactor_mul_indepProb`, `mulVec_prod_div_indepProb_eq_expansion`, `dependenceFactor_eq_expansion` |
| Lemma 6.1 | `one_add_div_pow_le`, `one_add_div_pow_lt`, `not_poly_inequality_four_div`, `not_poly_inequality_literal` |
| Lemma 6.2 | `abs_dependenceFactor_sub_one_le`, `abs_dependenceFactor_sub_one_le_two_mul_sq`, `abs_dependenceFactor_sub_one_lt`, `not_mixing_dependence_four_div` |
| Theorem 6.3 | `dependenceFactor_mul_weightedL2Norm_le`, `dependenceFactor_mul_weightedL2Norm_lt`, `weightedL2Norm_hadamard_le`, `weightedL2Norm_hadamard_lt` |
| Theorem 6.4 | `dependenceFactor_mul_weightedL2Norm_rootByChildren_le`, `dependenceFactor_mul_weightedL2Norm_rootByChildren_lt`, `weightedL2Norm_rootByChildren_le`, `weightedL2Norm_rootByChildren_lt`, `not_hadamard_and_rootByChildren_four_div`, `not_strict_at_uniform_likelihood`, `not_strict_at_uniform_likelihood_dary` |
| Definition 7.1 (`aap-template.tex:603-605`) | `IsUninformative`, `IsInformative`, `isUninformative_iff_normLikelihood_eq_one` |
| Definition 7.2 | `IsUnsolvableSeq`, `IsUnsolvable`, `isUnsolvableSeq_iff_seminorm`, `tendsto_posteriorDist_and_sup_of_isUnsolvableSeq` |
| Definition 7.3 | `expectedMemDist`, `IsUnsolvableInExpectationSeq`, `IsUnsolvableInExpectation`, `expectedMemDist_seminorm_equiv` |
| Definition 7.4 | `IsTVUnsolvableSeq`, `IsTVUnsolvable` |
| Proposition 7.5 | `exists_pos_mul_le_of_posDef_seminorms`, `tfae_isUnsolvableInExpectationSeq`, `tfae_isUnsolvableInExpectation`, `isUnsolvableInExpectation_iff_stationary`, `isUnsolvableInExpectation_iff_isTVUnsolvable` |
| Theorem 8.1 | `weightedL2Norm_memoryVec_le_of_isDaryDepth`, `isUnsolvable_of_contraction` |
| Corollary 8.2 (`aap-template.tex:737-739`) | `isUnsolvable_of_singularValue_sub_stationaryProj`, `not_singularValue_zero_mul_lt_cor82` |
| Corollary 8.3 | `isUnsolvable_of_secondEigenvalueAbs` |
| Proposition 9.1 | `expectedMemDist_node_le_sqrt_one_add_sq`, `expectedMemDist_node_le`, `expectedMemDist_node_lt`, `not_expectedMemDist_node_strict_at_uninformative` |
| Proposition 9.2 (`aap-template.tex:775-778`) | `expectedMemDist_le_of_isDaryDepth`, `isUnsolvableInExpectation_of_contraction`, `isTVUnsolvable_of_contraction`, `witnessChannel_satisfies_all_bounds`, `witnessChannel_satisfies_section6_and_prior_bounds` |

## Module Map

- [`Papers.arxiv_2204_10618`](Papers/arxiv_2204_10618/): root export module.
- [`Defs.lean`](Papers/arxiv_2204_10618/Defs.lean): tree broadcasting models (`ChannelTree`, `Pattern`, `NodeAssignment`,
  `completeDaryTree`), Felsenstein pruning (`likelihood`, `condPatternProb_eq_likelihood`),
  normalized likelihoods (`normLikelihood`), posteriors (`posteriorDist`), memory vectors
  (`memoryVec`), independence probabilities (`indepProb`), dependence factors (`dependenceFactor`),
  and multilinear expansions (`mulVec_prod_div_indepProb_eq_expansion`,
  `dependenceFactor_eq_expansion`).
- [`SpectralAndNorms.lean`](Papers/arxiv_2204_10618/SpectralAndNorms.lean): irreducible/aperiodic Perron–Frobenius
  properties (`existsUnique_pos_stationary_of_isIrreducible`, `primitive_spectrum_properties`),
  reversible `L²(π)` spectral decomposition (`reversible_spectral_decomposition`), norm comparisons
  (`infNorm_eq_norm`, `infNorm_le_l2Norm`, `l2Norm_le_weightedL2Norm_div_sqrt_inf'`), centralizing
  identity and inequality (`weightedL2Norm_sub_l2Inner_one_sq`, `weightedL2Norm_sub_smul_one_le`),
  memory-vector bounds, and contraction via `P.secondEigenvalueAbs` and
  `(P - stationaryProj π).singularValue 0`.
- [`InformationFlow.lean`](Papers/arxiv_2204_10618/InformationFlow.lean): repaired polynomial inequality
  (`one_add_div_pow_le`, `one_add_div_pow_lt`), dependence-factor mixing bounds
  (`abs_dependenceFactor_sub_one_le`, `abs_dependenceFactor_sub_one_lt`), Hadamard-product bounds
  (`dependenceFactor_mul_weightedL2Norm_le`, `weightedL2Norm_hadamard_le`), root-by-children
  contraction bounds (`dependenceFactor_mul_weightedL2Norm_rootByChildren_le`,
  `weightedL2Norm_rootByChildren_le`), and sharp direct single-level linear bounds at `S_node ≤ 1`
  and `S_node ≤ 8 / 5` (`weightedL2Norm_rootByChildren_direct_le`,
  `dependenceFactor_mul_weightedL2Norm_rootByChildren_eight_fifths_le`).
- [`InformationFlowCounterexamples.lean`](Papers/arxiv_2204_10618/InformationFlowCounterexamples.lean): compiling
  counterexamples on `Fin 2` refuting the unadjusted `4ε / (1 + 2ε)` threshold in Section 6
  (`not_poly_inequality_four_div`, `not_poly_inequality_literal`,
  `not_mixing_dependence_four_div`, `not_hadamard_and_rootByChildren_four_div`) and unconditional
  strict `<` at vanishing child memory (`not_strict_at_uniform_likelihood`,
  `not_strict_at_uniform_likelihood_dary`).
- [`UnsolvabilityDefs.lean`](Papers/arxiv_2204_10618/UnsolvabilityDefs.lean): uninformative/informative patterns
  (`IsUninformative`, `IsInformative`, `isUninformative_iff_normLikelihood_eq_one`), patternwise
  unsolvability (`IsUnsolvableSeq`, `IsUnsolvable`, `isUnsolvableSeq_iff_seminorm`,
  `tendsto_posteriorDist_and_sup_of_isUnsolvableSeq`), expected-norm and TV unsolvability
  (`expectedMemDist`, `IsUnsolvableInExpectation`, `IsTVUnsolvable`), and their equivalence
  (`expectedMemDist_seminorm_equiv`, `tfae_isUnsolvableInExpectation`,
  `isUnsolvableInExpectation_iff_stationary`, `isUnsolvableInExpectation_iff_isTVUnsolvable`,
  `IsUnsolvable.isUnsolvableInExpectation`).
- [`UnsolvabilityPatternwise.lean`](Papers/arxiv_2204_10618/UnsolvabilityPatternwise.lean): depth-`g` patternwise
  exponential decay and unsolvability (`weightedL2Norm_memoryVec_le_of_isDaryDepth`,
  `isUnsolvable_of_contraction`, `isUnsolvable_of_singularValue_sub_stationaryProj`,
  `not_singularValue_zero_mul_lt_cor82`, `isUnsolvable_of_secondEigenvalueAbs`).
- [`UnsolvabilityExpectation.lean`](Papers/arxiv_2204_10618/UnsolvabilityExpectation.lean): expected-norm root-children
  bounds under the exact `4ε / (1 + 2ε)` threshold (`expectedMemDist_node_le`,
  `expectedMemDist_node_lt`) and expectation/TV unsolvability under the `8 / 5` threshold
  (`expectedMemDist_le_of_isDaryDepth`, `isUnsolvableInExpectation_of_contraction`,
  `isTVUnsolvable_of_contraction`).
- [`UnsolvabilityWitnesses.lean`](Papers/arxiv_2204_10618/UnsolvabilityWitnesses.lean): strict-inequality counterexample
  for Proposition 9.1 (`not_expectedMemDist_node_strict_at_uninformative`) and concrete asymmetric
  non-vacuity witnesses on `Fin 2` (`witnessDist`, `witnessChannel`,
  `witnessChannel_satisfies_all_bounds`, `witnessChannel_satisfies_section6_and_prior_bounds`).
- [`Unsolvability.lean`](Papers/arxiv_2204_10618/Unsolvability.lean): umbrella module re-exporting
  `UnsolvabilityPatternwise`, `UnsolvabilityExpectation`, and `UnsolvabilityWitnesses`.
