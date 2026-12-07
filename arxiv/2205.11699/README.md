# A Free Group of Rotations of Rank 2 (`arXiv:2205.11699`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the free group of three-dimensional rotations of rank 2 constructed by
Jagadish Bapanapally and Ruben Gamboa.

## Formalization Notes

All mathematical definitions, lemmas, and theorems in Sections 2–4 of the paper are formalized
faithfully without substantive mathematical divergences. Two minor points of alignment with the
source text are noted:

- **Section 3 notation slip**: In the proof sketch showing that $\mathit{rotation}(w)(0, 1, 0)
  \neq (0, 1, 0)$ for nonempty reduced words, the source text briefly writes "$w \in R(a, b)$"
  where "$w \in W(a, b)$" (a reduced word) is intended. The formalization states and proves this
  result for reduced words $w \in W(a, b)$ (`FreeGroup.IsReduced w`).
- **Generalization to weak words**: In Section 2.2, the prose states
  $\mathit{word\text{-}fix}(\mathrm{rev}(x)) = \mathrm{rev}(\mathit{word\text{-}fix}(x))$ for
  reduced words while the displayed associativity derivation applies it to general weak words;
  `wordFix_reverse` and `wordCompose_assoc` are proved for all weak words.

## Source & Attribution

- **Title**: *A Free Group of Rotations of Rank 2*
- **Authors**: Jagadish Bapanapally and Ruben Gamboa
- **Copyright**: Copyright © 2022 J. Bapanapally & R. Gamboa (retained under the Creative Commons
  Attribution 4.0 International License)
- **Source**: <https://arxiv.org/abs/2205.11699v1> (`arXiv:2205.11699v1`, submitted 2022-05-23;
  published in EPTCS 359, 2022, pp. 76–82; DOI: <https://doi.org/10.4204/EPTCS.359.8>)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) —
  <https://creativecommons.org/licenses/by/4.0/> (full legal code:
  <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: The source work is provided without warranties of any kind (see
  Section 5 of the CC BY 4.0 legal code at
  <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation Notice**: The Lean 4 modules under `Papers/arxiv_2205_11699/` and
  `Papers/arxiv_2205_11699.lean`, together with this `README.md`, are an
  AI-generated formalization adapted from the source preprint, translating and formally verifying
  its mathematical definitions, statements, and proofs in Lean 4. No endorsement by or affiliation
  with the original authors or copyright holders is implied.

## Scope & Carriers

All mathematical definitions, lemmas, and theorems in Sections 2–4 of `arXiv:2205.11699` are
formalized inside `namespace Papers.arxiv_2205_11699` and proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and no additional axioms or
open-conjecture hypotheses:

- Reduced words on two generators are modeled on `List (Fin 2 × Bool)` with Mathlib's
  `FreeGroup.IsReduced` and canonically identified with `FreeGroup (Fin 2)` (with branch
  decompositions linked to `TauCeti`'s `FreeGroup.startsWith`).
- Three-dimensional rotations are modeled on `Matrix (Fin 3) (Fin 3) ℝ` and Mathlib's
  `Matrix.specialOrthogonalGroup (Fin 3) ℝ`, acting isometrically on `EuclideanSpace ℝ (Fin 3)`.
- Section 1 (introduction) and Section 5 (conclusion, outlining future work on Hausdorff's
  paradox and the Banach–Tarski theorem) are expository and contain no formal statements.

## Section-to-Module Mapping

All declarations below reside in `namespace Papers.arxiv_2205_11699`.

| Paper section | Lean module | Main results |
|:--- |:--- |:--- |
| Section 2 (A Free Group of Reduced Words) | `Papers.arxiv_2205_11699.ReducedWords` | `wordFlip`, `wordInverse`, `wordFix`, `wordCompose`, `isReduced_wordFix`, `isReduced_wordCompose`, `wordFix_append_wordFix_right`, `wordFix_reverse`, `wordCompose_assoc`, `wordCompose_wordInverse`, `wordInverse_wordCompose`, `setOf_isReduced_eq_union`, `pairwise_disjoint_wordBranches`, `RankTwoReducedWord`, `instGroupRankTwoReducedWord`, `rankTwoReducedWordEquivFreeGroup` |
| Section 3 (A Free Group of 3D Matrices: generators `A⁺, A⁻, B⁺, B⁻`) | `Papers.arxiv_2205_11699.RotationMatrices` | `rotA`, `rotAInv`, `rotB`, `rotBInv`, `letterMatrix`, `rotA_transpose`, `rotA_mul_rotAInv`, `det_rotA`, `rotA_inv`, `rotASO3`, `rotAInvSO3`, `rotBSO3`, `rotBInvSO3`, `letterSO3`, `rotA_ne_one`, `rotB_ne_one` |
| Section 4 (3D matrix algebra, `r3-rotationp`, closure, and distance preservation) | `Papers.arxiv_2205_11699.RotationTheory` | `mul_inv_of_det_ne_zero`, `inv_mul_of_det_ne_zero`, `mul_inv_rev_of_det_ne_zero`, `IsRotationMatrix`, `isRotationMatrix_iff_mem_specialOrthogonalGroup`, `isRotationMatrix_one`, `isRotationMatrix_letterMatrix`, `IsRotationMatrix.mul`, `IsRotationMatrix.inv`, `IsRotationMatrix.dotProduct_mulVec_self`, `IsRotationMatrix.sum_sq_mulVec`, `IsRotationMatrix.sum_sq_sub_mulVec`, `so3LinearIsometryEquiv`, `norm_so3LinearIsometryEquiv`, `dist_so3LinearIsometryEquiv` |
| Section 3 (A Free Group of 3D Matrices: word-to-matrix map and mod-3 faithfulness) | `Papers.arxiv_2205_11699.WordRotations` | `wordRotation`, `wordRotationSO3`, `wordRotation_wordFix`, `wordRotation_wordCompose`, `wordRotation_wordInverse`, `orbitTriple`, `wordRotation_mulVec_e2`, `scaled_wordRotation_mulVec_e2`, `orbitTriple_mod_three_of_isReduced`, `orbitTriple_not_dvd_three_of_isReduced`, `wordRotation_mulVec_e2_ne_e2_of_isReduced_ne_nil`, `wordRotation_ne_one_of_isReduced_ne_nil` |
| Section 3 (injectivity, `W(a,b) ≃ R(a,b)`, branch partition) & Section 4 (rank-2 free group in `SO(3)`) | `Papers.arxiv_2205_11699.FreeRotationGroup` | `isRotationMatrix_wordRotation`, `wordRotation_mem_specialOrthogonalGroup`, `wordRotation_injective_on_isReduced`, `rotationMatrixSet`, `rankTwoReducedWordEquivRotationMatrixSet`, `rotationMatrixSet_eq_union`, `pairwise_disjoint_rotationMatrixBranches`, `rotationSO3Hom`, `rotationSO3Hom_injective`, `rotationSubgroupSO3`, `freeGroupEquivRotationSubgroupSO3`, `rotationSubgroupSO3FreeGroupBasis`, `isFreeGroup_rotationSubgroupSO3`, `rotASO3_mul_rotBSO3_ne_rotBSO3_mul_rotASO3`, `not_isMulCommutative_rotationSubgroupSO3` |
| Umbrella re-export | `Papers.arxiv_2205_11699` | Re-exports all five modules above |
