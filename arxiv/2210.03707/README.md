# Rigidity Results for Mean Curvature Flow Graphical Translators Moving in Non-Graphical Direction

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **John Man Shun Ma, Yuan Shyong Ooi, and Juncheol Pyo**, *"Rigidity results for mean curvature flow graphical translators moving in non-graphical direction"*, `arXiv:2210.03707v1` (submitted 2022-10-07; published in *Proceedings of the American Mathematical Society*, 2023, DOI: `https://doi.org/10.1090/proc/16546`).

## Formalization Notes

- **Completeness as proper embeddedness (Proposition 2.2 & Theorem 1.2 / 4.1)**: In `Preliminaries.lean` (`proposition_2_2_no_bounded_domain_nonvertical_translator` and its `_of_isClosed` / `_of_isProperMap` variants) and `SmallEntropy.lean` (`theorem_1_2_small_entropy_rigidity` and its `_closed` / `_proper` variants), the paper's hypothesis that $\Sigma = \{(x, u(x)) : x \in \Omega\}$ is a "complete graphical translator" (`main.tex:106–108, 202–207, 259–263`) is formalized as extrinsic completeness `IsComplete (graphImmersion u '' Ω)` (equivalently `IsClosed (graphImmersion u '' Ω)` or `IsProperMap`, i.e., proper embeddedness) rather than bare intrinsic Riemannian completeness `IsIntrinsicCompleteGraphOn`. While intrinsic completeness is strictly weaker for general graphs, this matches the paper's own proofs, which rely on proper embeddedness (`main.tex:146`) and half-space / blow-down arguments.

## Source & Attribution

- **Title**: *Rigidity results for mean curvature flow graphical translators moving in non-graphical direction*
- **Author(s)**: John Man Shun Ma, Yuan Shyong Ooi, Juncheol Pyo
- **Copyright**: Copyright © 2022 John Man Shun Ma, Yuan Shyong Ooi, Juncheol Pyo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2210.03707v1 (`arXiv:2210.03707v1`, submitted 2022-10-07), DOI: https://doi.org/10.1090/proc/16546 (*Proc. Amer. Math. Soc.*, 2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` documentation are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Exports

Every section, lemma, proposition, theorem, corollary, and higher-dimensional counterexample in `arXiv:2210.03707v1` is formalized in `namespace Papers.arxiv_2210_03707` across the modules under `Papers/arxiv_2210_03707/`.

All declarations are verified under the standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) plus two external `PaperLib` background-literature megatheorem axioms declared in `formalization.yaml`:
- `PaperLib.TranslatingSoliton.hoffman_ilmanen_martin_white_complete_vertical_translator_2d` (Hoffman–Ilmanen–Martín–White 2D complete vertical graphical translator classification, used in `MeanConvex.lean`),
- `TranslatingSoliton.ilmanen_white_brendle_small_entropy_blowdown_2d` (Ilmanen–White–Brendle small-entropy blow-down classification, used in `SmallEntropy.lean`).

## Module & Theorem Map

| Paper Reference (`main.tex`) | Module | Lean Declaration(s) |
|---|---|---|
| §1 Vertical strict mean-convexity & grim reaper / tilted grim reaper / minimal product examples (`L66–83`) | `Preliminaries.lean`, `Counterexample.lean` | `section_1_vertical_translator_strictly_meanConvex`, `section_1_grimReaper_is_vertical_translator`, `section_1_tiltedGrimReaper_is_vertical_translator`, `section_1_minimal_product_horizontal_translator`, `section_1_bdgg_horizontal_translator_fin_nine` |
| §2.1 Eq. (2.3) Parabolic rescaling invariance of entropy (`L149–151`) | `Preliminaries.lean` | `eq_2_3_entropy_parabolic_rescaling` |
| §2.1 Lemma 2.1 & Eq. (2.4) Extrinsic Euclidean area growth (`L154–175`) | `Preliminaries.lean` | `lemma_2_1_area_growth_ennreal`, `lemma_2_1_area_growth_explicit`, `lemma_2_1_area_growth_of_finite_entropy`, `lemma_2_1_area_growth_gt_one`, `eq_2_4_rescaled_area_growth_2d` |
| §2.2 Proposition 2.2 Bounded-domain non-existence (`L202–211`) | `Preliminaries.lean` | `proposition_2_2_no_bounded_domain_nonvertical_translator`, `proposition_2_2_no_bounded_domain_nonvertical_translator_of_isClosed`, `proposition_2_2_no_bounded_domain_nonvertical_translator_of_isProperMap` |
| §3 Theorem 1.1 / 3.1 Entire mean-convex non-vertical rigidity in `ℝ³` (`L92–96`, `L215–237`) | `MeanConvex.lean` | `eq_3_1_meanCurvature_structural_pde`, `isAffineGraphFun_and_parallel_of_minimal_translator_2d`, `not_pos_graphMeanCurvature_of_nonvertical_entire_translator_2d`, `theorem_1_1_mean_convex_rigidity` |
| §3 Corollary 3.2 Arbitrary-direction entire mean-convex classification (`L240–242`) | `MeanConvex.lean` | `corollary_3_2_arbitrary_direction_mean_convex` |
| §3 Corollary 3.3 Mean-convexity outside a compact set (`L245–252`) | `MeanConvex.lean` | `gt_neg_one_graphMeanCurvature_of_nonneg_vertical_velocity`, `corollary_3_3_mean_convex_outside_compact`, `corollary_3_3_mean_convex_outside_compact_nonvertical` |
| §4 Theorem 1.2 / 4.1 Small-entropy (`λ(Σ) < 2`) rigidity in `ℝ³` (`L106–108`, `L259–276`) | `SmallEntropy.lean` | `horizontalProj_eq_zero_of_normalGraphConvergingToCylinder2D`, `not_normalGraphConvergingToVerticalCylinder_of_rescaledTranslator`, `theorem_1_2_small_entropy_rigidity`, `theorem_1_2_small_entropy_rigidity_closed`, `theorem_1_2_small_entropy_rigidity_proper` |
| §5 Theorem 1.3 / 5.1 Horizontal translator with `O(√|⟨q, T⟩|)` growth (`L112–118`, `L280–324`) | `GrowthRigidity.lean` | `theorem_1_3_horizontal_subroot_growth_rigidity`, `theorem_1_3_horizontal_subroot_growth_rigidity_ambient` |
| §5 Theorem 1.4 / 5.3 Slow gradient growth `|Du(x)| = o(|x|^{1/4})` (`L121–127`, `L329–358`) | `GrowthRigidity.lean` | `theorem_1_4_slow_gradient_growth_rigidity`, `theorem_1_4_slow_gradient_growth_rigidity_eps`, `slow_gradient_growth_rigidity_any_direction` |
| §6 Higher-dimensional counterexamples `M = R(𝓑 × ℝ^{n-2})` & `M̄ = √2 M` for `n ≥ 3` (`L360–382`) | `Counterexample.lean` | `section6Rotation`, `rotatedBowlTranslatorFun`, `section_6_rotated_bowl_counterexample`, `rescaledHorizontalBowlTranslatorFun`, `section_6_rescaled_horizontal_bowl_counterexample` |
| Joint non-vacuity witnesses (standard Lean axioms) | `Preliminaries.lean`, `MeanConvex.lean`, `SmallEntropy.lean`, `GrowthRigidity.lean` | `tiltedPlane_oblique_translator_entropy_witness`, `rotatedGrimReaper_nonvertical_translator_witness`, `section_3_oblique_plane_joint_witness`, `section_4_small_entropy_joint_witness`, `section_5_theorem_1_3_joint_witness`, `section_5_theorem_1_4_joint_witness` |
