# Formalization of `arXiv:2203.03416`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

**Paper**: *The classification of $n$-dimensional nilpotent non-Tortkara anticommutative algebras with $(n-4)$-dimensional annihilator*  
**Author**: Shun Xu  
**Identifier**: `arXiv:2203.03416` ([https://arxiv.org/abs/2203.03416](https://arxiv.org/abs/2203.03416))

## Overview & Scope

This directory contains a complete Lean 4 formalization of every definition, lemma, and theorem in Shun Xu's paper (`arXiv:2203.03416`), proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms.

Over any field `K` (for `NonAssocAlg.IsAnticommutativeMul`, which over fields with `2 ≠ 0` — and in particular over `ℂ` in Theorem 1 of the paper — is equivalent to `x * y + y * x = 0`), an `n`-dimensional nilpotent non-Tortkara anticommutative algebra `A` with `dim Ann(A) = n - 4` exists if and only if `n ≥ 5`, and up to `K`-algebra isomorphism there are:
- `0` isomorphism classes for `n = 4` (and `n < 4`),
- `1` isomorphism class (`A_{5,1}`) for `n = 5`,
- `5` isomorphism classes (`A_{6,1}, …, A_{6,5}`) for `n = 6`,
- `9` isomorphism classes (`A_{7,1}, …, A_{7,9}`) for `n = 7`,
- `10` isomorphism classes (`A_{8,1}, …, A_{8,10}`) for `n = 8`,
- `10` isomorphism classes (`A_{n,i} = A_{8,i} ⊕ K e_9 ⊕ ⋯ ⊕ K e_n`, `i = 1, …, 10`) for every `n ≥ 9`.

## Module Map

| Module | Contents & Source Correspondence |
|:--- |:--- |
| [`Papers/arxiv_2203_03416.lean`](Papers/arxiv_2203_03416/) | Top-level entry module importing all submodules of `Papers.arxiv_2203_03416`. |
| [`Basic.lean`](Papers/arxiv_2203_03416/Basic.lean) | Section 2 preliminaries: annihilator submodule `annihilator K A`, skew-symmetric `2`-cocycles `twoCocycle`, `2`-coboundaries `twoCoboundary`, second cohomology `secondCohomology`, cocycle radical `cocycleRadical`, central extension `CentralExt θ`, nilpotency invariance (`isNilpotentAlg_centralExt`), annihilator dimension formula (`finrank_annihilator_centralExt`), and cohomology invariance (`centralExtEquivOfSub`). |
| [`SkjelbredSund.lean`](Papers/arxiv_2203_03416/SkjelbredSund.lean) | Section 2 Skjelbred-Sund method: quotient algebra `QuotientAnn K A`, Lemma 1 (`exists_centralExt_of_annihilator_ne_bot`, `quotientAnn_equiv_of_centralExt_equiv`), annihilator components (`HasAnnihilatorComponent`), coordinate decomposition, `Aut(A)` action on `H²(A, K)` and `Grassmannian K s (H²(A, K))`, Theorem 2 (`skjelbredSundEquiv`), and Theorem 3 (`tortkaraSecondCohomology`, `skjelbredSundTortkaraEquiv`, `skjelbredSundNonTortkaraEquiv`). |
| [`DimFourBase.lean`](Papers/arxiv_2203_03416/DimFourBase.lean) | Section 3 base step: `4`-dimensional nilpotent anticommutative model algebras `Alg4_1`, `Alg4_2`, `Alg4_3`, exhaustive classification (`dimFour_nilpotent_anticommutative_classification`), Tortkara property of all central extensions of `Alg4_1` and `Alg4_2` (`isTortkaraAlg_centralExt_alg4_1`, `isTortkaraAlg_centralExt_alg4_2`), explicit basis `[Δ₁₄], [Δ₂₃], [Δ₂₄], [Δ₃₄]` of `H²(Alg4_3 K, K)` (`secondCohomologyAlg4_3Equiv`), Tortkara cocycle characterization (`twoCocycle_alg4_3_tortkara_iff`), and surjective parameterization of `Aut(Alg4_3 K)` (`autAlg4_3OfParam`, `autAlg4_3_surjective_param`, `autAlg4_3OfParam_cohomAction`). |
| [`OrbitClassification.lean`](Papers/arxiv_2203_03416/OrbitClassification.lean) | Subsections 3.2–3.3: coordinate characterization of `U_s(Alg4_3 K)` (`mem_nonTortkaraAdmissibleGrassmannian_alg4_3_iff`), orbit index type `UOrbitIndex`, representatives `repUCocycle` / `repU`, and `Aut(Alg4_3 K)`-orbit classification on `U_1(Alg4_3 K)` (`orbit_U1_exhaustive`, `1` orbit) and `U_2(Alg4_3 K)` (`orbit_U2_exhaustive`, `orbit_U2_pairwise_disjoint`, `4` orbits). |
| [`OrbitThreeClassification.lean`](Papers/arxiv_2203_03416/OrbitThreeClassification.lean) | Subsections 3.4–3.5 & `n ≥ 9`: `Aut(Alg4_3 K)`-orbit classification on `U_3(Alg4_3 K)` (`orbit_U3_exhaustive`, `orbit_U3_pairwise_disjoint`, `4` orbits), `U_4(Alg4_3 K)` (`orbit_U4_exhaustive`, `1` orbit), emptiness for `s = 0` and `s ≥ 5` (`nonTortkaraAdmissibleGrassmannian_alg4_3_eq_empty_of_five_le`), and unified orbit equivalence `orbit_U_equiv`. |
| [`Classification.lean`](Papers/arxiv_2203_03416/Classification.lean) | Section 1 & Section 3 explicit models: `classifiedAlgCount`, `classifiedAlg K n i` (`A_{n, i + 1}`), anticommutativity, nilpotency, non-Tortkara property, annihilator dimension `n - 4`, annihilator-component characterization (`hasAnnihilatorComponent_classifiedAlg_iff`), split-extension decomposition (`classifiedAlgSuccEquiv`), and central-extension realization over `Alg4_3 K` (`classifiedAlgCentralExtEquiv`). |
| [`MainTheorem.lean`](Papers/arxiv_2203_03416/MainTheorem.lean) | Section 1 & Section 3 main synthesis: isomorphism between `CentralExt (repUCocycle K (n - 4) idx)` and `classifiedAlg K n i`, split-extension cancellation, pairwise non-isomorphism `classifiedAlg_not_equiv_of_ne`, general-field classification (`classification_nilpotent_nonTortkara_anticommutative`), and Theorem 1 (`theorem_1`, `theorem_1_cases`, `theorem_1_nonvacuous`) over `ℂ`. |

## Source & Attribution

- **Title**: *The classification of $n$-dimensional nilpotent non-Tortkara anticommutative algebras with $(n-4)$-dimensional annihilator*
- **Author(s)**: Shun Xu
- **Copyright**: Copyright © 2022 Shun Xu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2203.03416 (`arXiv:2203.03416v2`); arXiv math.RA (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
