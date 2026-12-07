# Left or Right Centralizers on $\star$-Algebras through Orthogonal Elements

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Left or right centralizers on $ \star $-algebras through orthogonal elements*
- **Author(s)**: Hamid Farhadi
- **Copyright**: Copyright © 2022 Hamid Farhadi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2204.14266 (`arXiv:2204.14266v1`); arXiv math.FA (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory contains a complete formalization of the mathematical definitions, theorems, and corollaries of Hamid Farhadi (`arXiv:2204.14266v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

All declarations live inside `namespace Papers.arxiv_2204_14266` and are stated directly on canonical shared types (`Ring.IsLeftCentralizer`, `Ring.IsRightCentralizer`, `Ring.IsCentralizer`, `Algebra.IsZeroProductDetermined`, `Algebra.IsIdempotentGenerated`, `StarSubalgebra`, `ContinuousLinearMap.adjoint`, and `LinearMap.IsFiniteRank`).

## Module Structure

| Source Section / Label | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 1 (`main.tex`, lines 73–90) | [`Defs.lean`](Papers/arxiv_2204_14266/Defs.lean) | `isLeftCentralizer_iff_apply_eq_apply_one_mul`, `isRightCentralizer_iff_apply_eq_mul_apply_one`, `isCentralizer_iff_apply_eq_mul_apply_one`, `apply_one_eq_one_apply_of_isZeroProductDetermined`, `apply_eq_apply_mul_one_of_isZeroProductDetermined`, `IsStandardOperatorAlgebra` |
| Section 2, Theorem 2.1 | [`ZeroProductDetermined.lean`](Papers/arxiv_2204_14266/ZeroProductDetermined.lean) | `isLeftCentralizer_iff_mul_star_eq_zero` |
| Section 2, Theorem 2.2 | [`ZeroProductDetermined.lean`](Papers/arxiv_2204_14266/ZeroProductDetermined.lean) | `isRightCentralizer_iff_star_mul_eq_zero` |
| Section 2, Remark 2.3 (`main.tex`, lines 139–147) | [`Defs.lean`](Papers/arxiv_2204_14266/Defs.lean), [`ZeroProductDetermined.lean`](Papers/arxiv_2204_14266/ZeroProductDetermined.lean) | `isZeroProductDetermined_of_span_idempotentElem_eq_top`, `isIdempotentGenerated_of_isSimpleRing_of_exists_idempotentElem`, `isLeftCentralizer_iff_mul_star_eq_zero_of_span_idempotentElem`, `isRightCentralizer_iff_star_mul_eq_zero_of_span_idempotentElem`, `isLeftCentralizer_iff_mul_star_eq_zero_of_isSimpleRing`, `isRightCentralizer_iff_star_mul_eq_zero_of_isSimpleRing` |
| Section 2, Theorem 2.4 | [`StandardOperatorAlgebra.lean`](Papers/arxiv_2204_14266/StandardOperatorAlgebra.lean) | `isFiniteRank_rankOne`, `mem_span_idempotent_finiteRank_of_isFiniteRank`, `eq_zero_of_isFiniteRank_comp_eq_zero`, `isLeftCentralizer_iff_mul_star_eq_zero_of_standardOperatorAlgebra` |
| Section 2, Theorem 2.5 | [`StandardOperatorAlgebra.lean`](Papers/arxiv_2204_14266/StandardOperatorAlgebra.lean) | `eq_zero_of_comp_isFiniteRank_eq_zero`, `isRightCentralizer_iff_star_mul_eq_zero_of_standardOperatorAlgebra` |
| Root export | [`../arxiv-2204.14266.lean`](Papers/arxiv_2204_14266/) | Re-exports `Defs`, `ZeroProductDetermined`, and `StandardOperatorAlgebra` |
