# Leveraging the Cayley–Hamilton Theorem for Solving the Jordan Canonical Form Problem

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Lloyd Nesbitt, *Leveraging the Cayley Hamilton Theorem For Efficiently Solving The Jordan Canonical Form Problem* (`arXiv:2203.00177`).

## Source & Attribution

- **Title**: *Leveraging the Cayley Hamilton Theorem For Efficiently Solving The Jordan Canonical Form Problem*
- **Author(s)**: Lloyd Nesbitt
- **Copyright**: Copyright © 2022 Lloyd Nesbitt (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2203.00177 (`arXiv:2203.00177v1`); arXiv math.RA (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, lemmas, main theorems, block-reduction and incremental LU update steps, and the Section 8 concrete `10 × 10` matrix calculation are formalized completely and unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Module Map

- `Papers/arxiv_2203_00177.lean` — Root entry point importing all seven submodules.
- `Papers/arxiv_2203_00177/JordanChains.lean` — Jordan chains (`IsJordanChain`), reversed transition column packing (`jordanChainReversedCols`), intertwining with `Matrix.upperJordanBlock`, maximal Jordan chains (`IsMaximalJordanChain`), generalized eigenspace filtration stabilization (`genEigenspace_strictMono_below_stabilization`), and multiplicity bounds for multiple maximal chains (`two_mul_len_le_finrank_of_two_maximalChains`, `len_le_half_finrank_of_two_maximalChains`) corresponding to Sections 2–4 and 7.
- `Papers/arxiv_2203_00177/SpectralProjection.lean` — Complementary Cayley–Hamilton spectral filter (`complementaryCharFactor`), matrix-vector iteration loop identities (`iterate_sub_algebraMap_mulVec`, `foldr_iterate_eq_complementaryCharFactor_mulVec`, `foldl_iterate_eq_complementaryCharFactor_mulVec`), generalized eigenspace direct-sum decomposition (`directSum_isInternal_maxGenEigenspace`), subspace invariance and scalar-shift commutativity (Lemmas 1–4), nilpotency-exponent preservation (`pow_sub_mulVec_complementaryCharFactor_eq_zero_iff`), Main Theorem 5 (`main_theorem`, `main_theorem_basis`), and maximal-chain extraction (`isMaximalJordanChain_complementaryCharFactor_of_coord_ne_zero`).
- `Papers/arxiv_2203_00177/MeasureGenericity.lean` — Lebesgue measure-zero exclusion of coordinate hyperplanes (`volume_repr_eq_zero_eq_zero`, `volume_exists_repr_eq_zero_eq_zero`), probability-one coordinate genericity (`prob_forall_repr_ne_zero_eq_one`, `unitBallProbMeasure`), and almost-everywhere / probability-one maximal Jordan chain extraction (`ae_isMaximalJordanChain_complementaryCharFactor`, `prob_isMaximalJordanChain_complementaryCharFactor_eq_one`) corresponding to Theorem 6.
- `Papers/arxiv_2203_00177/PartialTransition.lean` — Partial transition matrices `P_i` (`partialTransitionMatrix`, plus general standard-basis completion `partialTransitionMatrixGen` for the Section 5 special case), Steinitz column completion (`exists_isUnit_partialTransitionMatrixGen`), determinant and invertibility criteria (`det_partialTransitionMatrix`, `isUnit_partialTransitionMatrix_iff`), partial Jordan matrices `J_i` (`partialJordanMatrix`), and unique solvability for the right-hand block `U` (`existsUnique_rightBlock_partialJordanMatrix`) corresponding to Step B.1 and Section 5.
- `Papers/arxiv_2203_00177/BlockReduction.lean` — Similarity translation of generalized eigenspaces (`mem_genEigenspace_iff_mulVec_mem`, `finrank_genEigenspace_eq_of_intertwine`), iterative Jordan block-diagonal extension (`intertwine_append_upperJordanBlock`), and terminal similarity (`isSimilar_of_intertwine_eq_n`) corresponding to Steps B.2–B.4.
- `Papers/arxiv_2203_00177/IncrementalLU.lean` — Lower unitriangular matrices (`IsLowerUnitriangular`), LU factorizations (`IsLUFactorization`), contiguous column replacement (`replaceColsRange`, `replaceTwoCols`), the identity-tail invariant (`HasIdentityColsFrom`), incremental LU factorization updates (`incremental_lu_update`, `incremental_lu_update_two`), triangular inversion (`inv_eq_of_isLUFactorization`), and a `3 × 3` rational benchmark corresponding to Steps B.3–B.4 and Section 5.
- `Papers/arxiv_2203_00177/IllustrativeExample.lean` — Complete verification of the Section 8 `10 × 10` complex matrix example (`illustrativeMatrix`), its characteristic polynomial `(X - C 2)^4 * (X - C 3)^6`, absence of standard-basis generalized eigenvectors, Step A maximal Jordan chains of lengths `4` and `3`, and terminal similarity `P⁻¹ * A * P = J₄(3) ⊕ J₃(2) ⊕ J₁(2) ⊕ J₂(3)` (`illustrativeExample_complete`).
