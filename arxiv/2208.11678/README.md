# Closedness of Convex Cones and Farkas' Lemma (`arXiv:2208.11678v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free Lean 4 (`v4.36.0`) formalization of Wouter Kager, *A Short Simple Proof of Closedness of Convex Cones and Farkas' Lemma* (`arXiv:2208.11678v2`, `main.tex`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: A short simple proof of closedness of convex cones and Farkas' lemma
- **Author**: Wouter Kager
- **Copyright**: Copyright © 2022 Wouter Kager (retained by the author under the CC BY 4.0 license)
- **Source**: `https://arxiv.org/abs/2208.11678` (`arXiv:2208.11678v2`), published in *The American Mathematical Monthly* 131:1 (2024), 74–75, DOI `10.1080/00029890.2023.2261816`
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`), `https://creativecommons.org/licenses/by/4.0/` (full legal code: `https://creativecommons.org/licenses/by/4.0/legalcode`)
- **Disclaimer of Warranties**: The source work and this adaptation are provided as-is without warranties of any kind (see Section 5 of CC BY 4.0 at `https://creativecommons.org/licenses/by/4.0/legalcode`).
- **Modifications / Adaptation Notice**: This directory (`Papers/arxiv_2208_11678.lean` and `Papers/arxiv_2208_11678/*`) is an AI-generated Lean 4 formalization adapted from the source preprint, translating and formalizing its mathematical definitions, counterexamples, lemmas, remarks, and theorems. No endorsement by or affiliation with the original author is implied.

## Formalization Scope and Module Structure

- Umbrella module: [`Papers/arxiv_2208_11678.lean`](Papers/arxiv_2208_11678/) (`'Papers.arxiv_2208_11678'`, declarations in `namespace Papers.arxiv_2208_11678`).
- Every definition, lemma, remark, and theorem is proved unconditionally directly from Mathlib's `Matrix`, `EuclideanSpace ℝ (Fin _)`, `Real.log`, and `InnerProductSpace` API together with `PaperLib.Optimization.Conic.ProperCone` (`ProperCone.nonnegOrthant`).
- The formalization also removes the paper's non-degeneracy assumptions `A ≠ 0` and `a₁ ≠ 0` in the main closedness lemma (`isClosed_matrixCone`) and Farkas' lemma (`farkas_lemma`), while retaining `hA : A ≠ 0` where genuinely needed (`exists_optimal_representation` and `pos_sInf_norm_image_isOptimal`).

| Module | Source section (`main.tex`) | Key Lean declarations |
| :--- | :--- | :--- |
| [`Counterexample.lean`](Papers/arxiv_2208_11678/Counterexample.lean) | Counterexample (lines 52–60) | `motivatingSet`, `motivatingCone`, `motivatingProj`, `convex_motivatingSet`, `isClosed_motivatingSet`, `coe_pointedCone_hull_motivatingSet`, `convex_motivatingCone`, `motivatingCone_eq`, `not_isClosed_motivatingCone`, `motivatingProj_image_motivatingSet`, `not_isClosed_motivatingProj_image_motivatingSet` |
| [`OptimalVector.lean`](Papers/arxiv_2208_11678/OptimalVector.lean) | Optimal vectors, Lemma, Remark 2 (lines 32–36, 62–93, 144–149) | `colVec`, `nonnegOrthant`, `unitCube`, `matrixCone`, `coe_pointedCone_hull_colVec`, `supportCard`, `supportCard_eq_card_filter`, `IsOptimal`, `exists_unitCube_norm_one_not_isOptimal`, `map_ne_zero_of_isOptimal`, `exists_optimal_of_ne_zero`, `exists_optimal_representation`, `map_limit_ne_zero_of_isOptimal_seq`, `mem_matrixCone_of_tendsto`, `isClosed_matrixCone`, `isClosed_pointedCone_hull_colVec`, `pos_sInf_norm_image_isOptimal`, `exists_pos_le_norm_of_isOptimal` |
| [`Farkas.lean`](Papers/arxiv_2208_11678/Farkas.lean) | Farkas' lemma and Remark 1 (lines 38–42, 104–142) | `exists_closest_in_matrixCone`, `closest_in_matrixCone_sq_bound`, `unique_closest_in_matrixCone`, `existsUnique_closest_in_matrixCone`, `exists_separating_of_not_mem_matrixCone`, `not_exists_separating_of_mem_matrixCone`, `farkas_lemma`, `mem_matrixCone_iff_forall_inner_nonneg`, `exists_intended_domain_farkas_witness` |

## Formalization Notes

None.

## Verification Commands

```bash
lake build
lake exe runLinter --no-build
lake env .lake/build/bin/module-system 'Papers.arxiv_2208_11678'
```
