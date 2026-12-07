# Sparse change detection in high-dimensional linear regression

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`, `module` system) of Fengnan Gao and Tengyao Wang, *Sparse change detection in high-dimensional linear regression* (`arXiv:2208.06326v2`, math.ST, 2022).

## Formalization Notes

During formalization of `arXiv:2208.06326v2` (`cpreg.tex`), several statements in the manuscript required minor repairs, disambiguations, or explicit counterexamples under edge parameters:

1. **Lemma 8 Part 1 (`cpreg.tex:1192–1194`)**: The inequality `sup_{u, v ∈ B_0(k)} u^\top A v ≤ sup_{v ∈ B_0(2k)} v^\top A v` without absolute values fails for negative-definite matrices such as `A = -I_3` with `k = 1` (where the left-hand side is `1` and the right-hand side is `0`; verified in `exists_symmetric_kOpNorm_part1_counterexample` in `AncillaryNorms.lean`). Inserting absolute values (`sup_{u, v ∈ B_0(k)} |u^\top A v| ≤ sup_{w ∈ B_0(2k)} |w^\top A w|`, proved in `iSup_sparseUnitBall_bilinear_le` and `iSup_sparseUnitBall_signed_bilinear_le`) repairs both parts and suffices for all downstream spectral bounds.
2. **Lemma 11 (`cpreg.tex:1296–1300, 1347`)**: For `t ≤ z`, while the algebraic identity `W_t^\top W_z = 4 S_{0,t} S_{0,n}^{-1} S_{z,n}` holds verbatim (`sketchedDesign_transpose_mul_of_le`), the printed expectation formula `𝔼[W_t^\top W_z] = 4 t (n - z) n η(n, p) I_p` (`cpreg.tex:1299`) has an extraneous `n` factor in place of `n⁻¹`: at `(n, p, z, t) = (2, 1, 1, 1)` under standard Gaussian design, `η(2, 1) = 1/2` and `𝔼[W_1^\top W_1] = I_1 ≠ 4 I_1` (`exists_lemma_WtWz_expectation_counterexample` in `SketchedGram.lean`). The exact finite-sample expectation is `(4 t (n - z) / n) η(n, p) I_p` with `η(n, p) = n (n - p) / ((n - 1)(n + 2))` (`sketchedGramEta_eq`, `integral_sketchedDesign_transpose_mul`), which satisfies `η(n, p) / ((n - p)/n) → 1` (`tendsto_sketchedGramEta_div`) and `η(n, p) → η` (`tendsto_sketchedGramEta`), preserving Proposition 1 and all downstream theorems. The CUSUM signal scale in Section 3 (Equation (6), `cpreg.tex:410–416`) correspondingly carries `(n - p) / n` (`expectedGramScale` and `cusumFactor` in `Algorithms.lean`).
3. **Corollary 10 (`cpreg.tex:1256–1277`)**: When `x_i ~ N_p(0, Σ)` are the rows of `X = Z Σ^{1/2}` (`Z` having i.i.d. `N(0, 1)` entries), right-multiplying by `Σ^{1/2}` preserves column spaces (`X = Z Σ^{1/2}`), so `(X_{(0,t]}^\top X_{(0,t]}) (X^\top X)^{-1}` has law `Σ^{-1/2} B Σ^{1/2}` rather than `Σ^{1/2} B Σ^{-1/2}` (whereas `(X^\top X)^{-1} (X_{(0,t]}^\top X_{(0,t]})` has law `Σ^{-1/2} B Σ^{1/2}` and `(X_{(0,t]}^\top X_{(0,t]}) (X^\top X)^{-1}` in transpose has law `Σ^{1/2} B Σ^{-1/2}`). Both conventions and the symmetric whitened form `Σ^{-1/2} (X_{(0,t]}^\top X_{(0,t]}) Σ^{-1/2}` are proved in `GeneralizedMatrixBeta.lean` (`hasLaw_generalizedMatrixBeta`, `hasLaw_generalizedMatrixBeta_transpose`, `hasLaw_and_indepFun_generalizedMatrixBeta_mul_sqrt`).
4. **Burn-in Boundary Condition (`min(τ, 1 - τ) ≥ α` vs. `> α` in Theorem 2, Proposition 3, Theorem 4, and Theorem 5; `cpreg.tex:441–482`)**: At equality `α = min(τ, 1 - τ)`, `burnInGrid n α` can be empty (`exists_burnInGrid_empty_at_half_counterexample` at `τ = α = 1/2`), or `z(p) = ⌊α n(p)⌋` can remain strictly outside `burnInGrid n α` for all `p` (`exists_thm_localisationRate2_boundary_counterexample` in `SingleChangepointDet.lean`). Replacing `min(τ, 1 - τ) ≥ α` by the strict inequality `0 < α < min(τ, 1 - τ)` ensures `z(p)` stays strictly inside `burnInGrid n α` for all large `p`. Furthermore, in Proposition 3, Theorem 4, and Theorem 5, the non-degeneracy hypothesis `θ ≠ 0` is explicit so `‖θ‖` in the denominator is nonzero, and the extra assumption `k ≤ p / 2` in Proposition 3 and Theorem 4 is unnecessary when `log p ≤ α n` and is dropped.
5. **Theorem 6 (`cpreg.tex:490–510`) and Corollary 7 (`cpreg.tex:531–537`)**:
   - The finite-sample probability lower bound `1 - ℙ(Ω_1^c) - ℙ(Ω_2^c) - ℙ(Ω_3^c) - ν exp(-Δ_τ^2 M / 36)` fails for small `n` such as `n = 2, Δ_τ = 1/2` (where a discrete interval `(s, e] ⊆ {1, 2}` has `e - s = 1` and cannot contain both `s < z - 1` and `e > z`, so `Ω_0 = ∅` while `1 - ν exp(-Δ_τ^2 M / 36) > 0` for `M = 100`; verified in `exists_thm_multiple_small_n_counterexample` in `NotAlgorithm.lean`). Adding `12 ≤ n Δ_τ` (`thm_multiple_prob_ge_of_twelve_le`) repairs the discrete uniform distribution bound, while for the continuous unit-triangle interval coupling `([⌊n s̃⌋₊, ⌈n ẽ⌉₊])` used in Corollary 7 (Equation (7), `cpreg.tex:522–527`), the continuous open seeded event avoids integer rounding loss (`measureReal_unitTriangle_and_coupledOpenSeededEvent_ge`).
   - In Corollary 7 (`cpreg.tex:533`), the trimming fraction passed to single-changepoint testing on each candidate interval is `ϖ = Δ_τ / 6` (matching Algorithm 3 line 5 `cpreg.tex:346` and the proof at `cpreg.tex:1174`, rather than `ϖ = τ / 6` in the display at `cpreg.tex:533`; formalized in `cor_multiple` in `MultipleChangepoints.lean`).

## Source & Attribution

- **Title**: *Sparse change detection in high-dimensional linear regression*
- **Author(s)**: Fengnan Gao, Tengyao Wang
- **Copyright**: Copyright © 2022 Fengnan Gao, Tengyao Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2208.06326 (`arXiv:2208.06326v2`); arXiv math.ST
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` documentation are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Source Mapping

All compiled definitions, assumptions, algorithms, lemmas, propositions, theorems, and corollaries in `cpreg.tex` (1,435 compiled lines; Figures 1–5 are numerical simulation/real-data plots and `fig/img.tex` is an uncompiled orphan file) are formalized in `namespace Papers.arxiv_2208_06326` (plus reusable library infrastructure promoted to `PaperLib`), with unconditional non-degenerate joint-hypothesis witnesses (`nonvacuity_cor_multiple_hypotheses`, `nonvacuity_singleChangepoint_hypotheses`, and `nonvacuity_thm_multiple_hypotheses`) verified in `NonVacuityWitnesses.lean`:

| Source Item | Source Location | Lean Declaration(s) | Module |
| --- | --- | --- | --- |
| Model (Equation (1)) | `cpreg.tex:112–129` | `IsChangepointGrid`, `segmentCoeff`, `regressionResponse`, `singleRegressionResponse`, `multiChangeDiff` | `Defs.lean` |
| Notation (Section 1.2) | `cpreg.tex:205–216` | `l0Support`, `l0Norm`, `sparseUnitBall`, `restrictVec`, `hardThresholdVec`, `softThresholdMatrix` | `Defs.lean` |
| Complementary Sketch (Equation (3)) | `cpreg.tex:224–253` | `IsComplementarySketch`, `exists_isComplementarySketch`, `canonicalSketch`, `sketchedDesign`, `sketchedResponse` | `Defs.lean`, `MeasurableSelectors.lean` |
| Single-Change Test (Equation (4)) | `cpreg.tex:260–271` | `singleChangeTest`, `singleChangeTestPrime` | `Algorithms.lean` |
| Algorithm 1 | `cpreg.tex:279–297` | `charcoalProj`, `charcoalProjPrime` (`charcoal`), `sampleSplitBurnInEstimator`, `sampleSplitEstimator` | `Algorithms.lean` |
| Algorithm 2 | `cpreg.tex:305–321` | `lassoObjective`, `IsLassoMinimizer`, `bicScore`, `charcoalLassoBic` | `Algorithms.lean` |
| Algorithm 3 | `cpreg.tex:331–356` | `notRejectSet`, `selectNarrowest`, `notSearch`, `narrowestOverThreshold`, `trimmedEndpoints` | `Algorithms.lean` |
| Condition 1 | `cpreg.tex:363–366` | `IsGaussianDesign` | `Algorithms.lean` |
| Condition 2 | `cpreg.tex:367–370` | `IsSingleChangepointRegime` | `Algorithms.lean` |
| Proposition 1 (Equation (5)) | `cpreg.tex:375–389` | `prop_WtWz`, `prop_WtWz_uniform_sparsity`, `exists_prop_WtWz_badEvent_bound` | `PropositionWtWz.lean` |
| Theorem 2 | `cpreg.tex:441–449` | `thm_test`, `thm_test_of_const_ge`, `measureReal_singleChangeTestPrime_null_ne_zero_le`, `exists_measureReal_singleChangeTestPrime_alt_ne_one_le` | `SingleChangepoint.lean` |
| Proposition 3 | `cpreg.tex:454–460` | `prop_projAngle`, `exists_measureReal_sinAngle_charcoalProjPrime_gt_le` | `SingleChangepoint.lean` |
| Theorem 4 | `cpreg.tex:462–468` | `thm_localisationRate2`, `exists_measureReal_charcoalProjPrime_sub_gt_le` | `SingleChangepoint.lean` |
| Theorem 5 | `cpreg.tex:476–482` | `thm_localisationRate3`, `thm_localisationRate3_burnIn`, `exists_measureReal_sampleSplitEstimator_sharp_sub_gt_le` | `SingleChangepointSampleSplit.lean` |
| Theorem 6 | `cpreg.tex:490–510` | `thm_multiple_deterministic`, `thm_multiple_prob_ge_of_twelve_le`, `exists_thm_multiple_small_n_counterexample` | `NotAlgorithm.lean` |
| Condition 3 & Interval Coupling (Equation (7)) | `cpreg.tex:516–527` | `IsMultipleChangepointRegime`, `coupledInterval`, `uniformUnitTriangle`, `measureReal_unitTriangle_and_coupledOpenSeededEvent_ge` | `Algorithms.lean`, `NotAlgorithm.lean` |
| Corollary 7 | `cpreg.tex:531–537` | `sliceSingleTest`, `sliceSampleSplit`, `cor_multiple` | `SlicedEstimators.lean`, `MultipleChangepoints.lean` |
| Lemma 8 | `cpreg.tex:1189–1196` | `iSup_sparseUnitBall_bilinear_le`, `iSup_sparseUnitBall_signed_bilinear_le`, `iSup_norm_toEuclideanLin_sparseUnitBall_le`, `exists_symmetric_kOpNorm_part1_counterexample` | `AncillaryNorms.lean` |
| Lemma 9 | `cpreg.tex:1219–1225` | `matrixBetaMeasure`, `hasLaw_generalizedMatrixBeta`, `indepFun_generalizedMatrixBeta` | `MatrixBeta.lean`, `GeneralizedMatrixBeta.lean` |
| Corollary 10 | `cpreg.tex:1256–1262` | `hasLaw_generalizedMatrixBeta_transpose`, `indepFun_generalizedMatrixBeta_transpose`, `hasLaw_and_indepFun_generalizedMatrixBeta_mul_sqrt` | `GeneralizedMatrixBeta.lean` |
| Marchal–Arbel Beta Concentration | `cpreg.tex:1268` | `betaSubgaussianProxy`, `hasSubgaussianMGF_betaMeasure`, `HasLaw.measureReal_abs_sub_mean_ge_le_of_betaMeasure` | `PaperLib/Probability/Distributions/BetaMarchalArbel.lean` |
| Lemma 11 | `cpreg.tex:1294–1303` | `partialGram`, `sketchedDesign_transpose_mul_of_le`, `sketchedGramEta`, `integral_sketchedDesign_transpose_mul`, `exists_lemma_WtWz_expectation_counterexample` | `Defs.lean`, `SketchedGram.lean` |
| Lemma 12 | `cpreg.tex:1351–1358` | `lem_S0t_S0z_condExp`, `measureReal_S0t_S0z_inter_le` | `SketchedGram.lean` |
| Lemma 13 | `cpreg.tex:1391–1398` | `lem_sphere_linf_tail` | `AncillaryNorms.lean` |
| Lemma 14 | `cpreg.tex:1412–1418` | `exists_sparseUnitBall_net` | `AncillaryNorms.lean` |
| Non-Vacuity Witnesses | — | `nonvacuity_cor_multiple_hypotheses`, `nonvacuity_singleChangepoint_hypotheses`, `nonvacuity_thm_multiple_hypotheses` | `NonVacuityWitnesses.lean` |
