# Formalization of `arXiv:2210.04043v1` — *Compactification of Perception Pairs and Spaces of Group Equivariant non-Expansive Operators*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

None. (See `## Formalization Notes`.)

## Source & Attribution

- **Title**: *Compactification of Perception Pairs and Spaces of Group Equivariant non-Expansive Operators*
- **Author(s)**: Faraz Ahmad
- **Copyright**: Copyright © 2022 Faraz Ahmad (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2210.04043 (`arXiv:2210.04043v1`, `CompConjec01.tex`); arXiv math.GN (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Root module**: `Papers/arxiv_2210_04043.lean` (`namespace Papers.arxiv_2210_04043`)
- **Shared foundations**: `Mathlib`, `TauCeti.Topology.MetricSpace.Isometry.Group`, and `PaperLib.Topology.MetricSpace.IsometryGroup`
- **Verification**: All compiled definitions, remarks, propositions, corollaries, theorems, and Appendix A supplementary proofs in `CompConjec01.tex` (`arXiv:2210.04043v1`) are formalized with zero `sorry`s under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom or external axioms and zero assumed open-conjecture hypotheses.

## Mathematical Overview

1. **Reusable Metric Isometry Group Theory (`PaperLib/Topology/MetricSpace/IsometryGroup.lean`)**:
   - Establishes dense-subset invariance of suprema of bounded-above continuous real-valued functions (`Dense.csSup_range_eq_csSup_image`, `Dense.csSup_range_eq_csSup_image_of_compactSpace`), unique $K$-Lipschitz extension to topological closures (`LipschitzWith.closureExtend`, `Metric.existsUnique_lipschitzWith_extension_closure`), Freudenthal–Hurewicz bijectivity and sharpness counterexamples (`Isometry.bijective_of_compactSpace`), and the uniform metric and topological group structure on `Metric.UniformIsometryEquiv X Y`, including functorial isometric lifting to metric completions and Arzelà–Ascoli compactness (`Metric.UniformIsometryEquiv.instCompactSpace`).
2. **Perception Pairs, Automorphism Groups, and GENEOs (`Defs.lean`)**:
   - Models bounded signal spaces via `ℓ^∞(X, ℝ)`, the signal-induced extended pseudometric $D_X$ (`PerceptionPair.SignalDomain`) and metric condition (`PerceptionPair.IsSignalMetric`), $\Phi$-operations and $\mathrm{Aut}_\Phi(X)$ (`PerceptionPair.signalAut`), the coincidence $D_{\mathrm{Aut}} = d_\infty$ (`PerceptionPair.autEDist_eq_uniformEDist`), perception pairs (`PerceptionPair`), the natural pseudo-distance $d_G$ (`PerceptionPair.natPseudoDist`), bundled GENEOs (`GENEO`), and the operator/observer pseudo-distances $D_{\mathrm{GENEO}}$, $D_{\mathrm{GENEO}, H}$, and $D_{\mathcal{F}, \Phi}$.
3. **Topological Group Properties and Arzelà–Ascoli Compactness (`BasicResults.lean`)**:
   - Proves all ten foundational results of Section 3 together with the supplementary proofs of Appendix A, including $\tau_{D_X} = \tau_{\mathrm{in}}$ under total boundedness (`signalTopology_eq_initialTopology`), total boundedness of $(X, D_X)$ and $(G, D_{\mathrm{Aut}})$ via diagonal subsequence extraction, continuity of the right action $\Phi \times \mathrm{Aut}_\Phi(X) \to \Phi$, Hausdorff non-expansivity $d_{\mathcal{H}}(\Phi g, \Phi h) \le d_\infty(g, h)$ and closedness/compactness of $\mathrm{Aut}_\Phi(X)$ in $\mathrm{Iso}(X)$, and compactness of $(\mathcal{F}_T^{\mathrm{all}}, D_{\mathrm{GENEO}})$ when $\Phi$ and $\Psi$ are compact (`GENEO.instCompactSpace`).
4. **Compactification of Perception Pairs (`PerceptionCompactification.lean`)**:
   - Constructs the tower $(\Phi, G) \hookrightarrow (\hat{\Phi}, \hat{G}) \hookrightarrow (\overline{\hat{\Phi}}, \hat{G}) \hookrightarrow (\overline{\hat{\Phi}}, \overline{\hat{G}})$ over the metric completion $\hat{X} = \mathrm{Completion}(X, D_X)$, proving $D_{\hat{X}} = \hat{D}_{\hat{X}}$ (`signalDist_extendedSignals_eq_dist`), $\overline{D}_{\hat{X}} = D_{\hat{X}}$ (`signalDist_closedExtendedSignals_eq_extendedSignals`), closedness of $\mathrm{Aut}_{\overline{\hat{\Phi}}}(\hat{X})$ containing $\overline{\hat{G}}$, and the perception-pair compactification theorem (`isCompactification_compactification`, `exists_compactification`).
5. **Induced GENEOs and Compactification of GENEO Spaces (`InducedGENEO.lean`, `GENEOCompactification.lean`)**:
   - Lifts GENEOs across $(\hat{F}, \hat{T})$ (`GENEO.extend`, `GENEO.toExtendedSpaceIso`) and $(\overline{\hat{F}}, \hat{T})$ (`GENEO.closureLift`, `GENEO.semiCompactExtend`, `GENEO.toSemiCompactSpaceIso`).
   - Formalizes collectionwise surjectivity (`GENEO.IsCollectionwiseSurjective`), proves non-expansivity of $T$ and $\hat{T}$ (`lipschitzWith_one_of_isCollectionwiseSurjective`, `lipschitzWith_one_extendHom`), extends $\hat{T}$ to the group homomorphism $\overline{\hat{T}} : \overline{\hat{G}} \to \overline{\hat{H}}$ (`GENEO.compactifyHom`), proves $\overline{\hat{T}}$-equivariance (`isGEO_semiCompactExtend_compactifyHom`), and proves the main compactification theorem for collectionwise surjective spaces of GENEOs (`GENEO.isCompactification_compactifiedSpace`, `GENEO.exists_compactification`). (In Definition 7, line 1181 of `CompConjec01.tex`, the second printed `$(\Phi^*, G^*)$` is read as the codomain perception pair `$(\Psi^*, H^*)$` introduced earlier in the sentence and in Section 4, lines 370–373.)
6. **Non-Compactness and Incompleteness Benchmarks (`CircleExample.lean`, `GENEOCompactification.lean`)**:
   - Formalizes Remark 4 on the Euclidean unit circle $S^1$ with $1$-Lipschitz $[0, 1]$-valued signals and rational rotations (`circleRatRotPair`: compact $\Phi$ and $S^1$, incomplete and non-compact $G$).
   - Constructs the incomplete rational-interval perception pair `ratIntervalPair` on $\mathbb{Q} \cap [0, 1]$ and the infinite, non-compact, collectionwise surjective affine-reflection GENEO family `ratAffineGENEOSpace`, verifying all hypotheses and the conclusion of the main theorem simultaneously (`ratAffineGENEOSpace_compactification_witness`).

## Source-to-Lean Correspondence

| Source Item (`CompConjec01.tex`) | Module | Key Declarations (in `Papers.arxiv_2210_04043`) |
|:--- |:--- |:--- |
| Sec. 2, Defs. 1–4 & pseudo-metrics (`lines 223–290`) | `Defs.lean` | `PerceptionPair.IsSignalOperation`, `PerceptionPair.signalAut`, `PerceptionPair`, `PerceptionPair.IsCompact`, `PerceptionPair.natPseudoDist`, `PerceptionPair.autEDist_eq_uniformEDist`, `GENEO`, `GENEO.natPseudoDist`, `GENEO.observerPseudoDist`, `PerceptionPair.tendsto_dist_completion` |
| Sec. 3, Prop. 1 & App. A | `BasicResults.lean` | `PerceptionPair.lipschitzWith_one_signal_of_mem`, `PerceptionPair.uniformContinuous_signal_of_mem`, `PerceptionPair.signalTopology_le_initialTopology` |
| Sec. 3, Thm. 2 | `BasicResults.lean` | `PerceptionPair.signalTopology_eq_initialTopology` |
| Sec. 3, Thm. 3 & App. A | `BasicResults.lean` | `PerceptionPair.totallyBounded_signalDomain`, `PerceptionPair.totallyBounded_domain` |
| Sec. 3, Prop. 4 | `BasicResults.lean` | `PerceptionPair.isometry_signalDomain_of_mem_signalAut`, `PerceptionPair.autToUniformIso`, `PerceptionPair.isometry_autToUniformIso` |
| Sec. 3, Prop. 5 | `BasicResults.lean` | `PerceptionPair.isTopologicalGroup_topologicalClosure` |
| Sec. 3, Thm. 6 | `BasicResults.lean` | `PerceptionPair.instIsTopologicalGroupAutGroup`, `PerceptionPair.continuous_signalRightAction`, `PerceptionPair.continuous_act` |
| Sec. 3, Thm. 7 & App. A | `BasicResults.lean` | `PerceptionPair.totallyBounded_autGroup`, `PerceptionPair.totallyBounded_groupSpace` |
| Sec. 3, Prop. 8 & App. A | `BasicResults.lean` | `PerceptionPair.compactSpace_uniformIsometryEquiv_signalDomain`, `PerceptionPair.compactSpace_domainUniformIso` |
| Sec. 3, Thm. 9 & App. A | `BasicResults.lean` | `PerceptionPair.hausdorffDist_image_compRight_le`, `PerceptionPair.isClosed_range_autToUniformIso`, `PerceptionPair.compactSpace_autGroup_of_isCompact`, `PerceptionPair.instCompactSpaceAutGroup` |
| Sec. 3, Thm. 10 | `BasicResults.lean` | `GENEO.instCompactSpace`, `GENEO.isCompact_univ_of_isCompact` |
| Sec. 4.1 | `PerceptionCompactification.lean` | `PerceptionPair.existsUnique_nonexpansive_extension_closure`, `PerceptionPair.extendSignal`, `PerceptionPair.sup_image_eq_of_compact_of_dense`, `PerceptionPair.isometry_extendSignal`, `PerceptionPair.toExtendedSignals`, `PerceptionPair.totallyBounded_extendedSignals`, `PerceptionPair.toExtendedSignals_comp_toCompletionDomain`, `PerceptionPair.signalDist_extendedSignals_eq_dist` |
| Sec. 4.2.1 | `PerceptionCompactification.lean` | `PerceptionPair.bijective_extendGroupPerm`, `PerceptionPair.extendGroupPerm_inv`, `PerceptionPair.compRight_extendSignal_extendGroupPerm`, `PerceptionPair.extendGroupPerm_mem_signalAut`, `PerceptionPair.extendGroupPerm_mul`, `PerceptionPair.extendedGroup_le_signalAut`, `PerceptionPair.extendedPair`, `PerceptionPair.isometry_toExtendedGroup`, `PerceptionPair.compactSpace_extendedGroup_of_completeSpace`, `PerceptionPair.toExtendedGroup_comm_toCompletionDomain`, `PerceptionPair.eq_extendGroupPerm_of_mem_signalAut` |
| Sec. 4.2.1, Rem. 4 | `CircleExample.lean` | `PerceptionPair.circleRatRotPair`, `PerceptionPair.instCompactSpaceCircleRatRotSignals`, `PerceptionPair.not_completeSpace_circleRatRotGroup`, `PerceptionPair.not_compactSpace_circleRatRotGroup` |
| Sec. 4.2.2 (, , , , , , , , Def. 5, ) | `PerceptionCompactification.lean` | `PerceptionPair.isCompact_closedExtendedSignals`, `PerceptionPair.signalDist_closedExtendedSignals_eq_extendedSignals`, `PerceptionPair.signalAut_extendedSignals_le_closedExtendedSignals`, `PerceptionPair.semiCompactPair`, `PerceptionPair.topologicalClosure_extendedGroup_le_extendedAut`, `PerceptionPair.topologicalClosure_extendedAut_le_range_closedExtendedSignals`, `PerceptionPair.compactification`, `PerceptionPair.isCompact_compactification`, `PerceptionPair.IsCompactification`, `PerceptionPair.isCompactification_compactification`, `PerceptionPair.exists_compactification` |
| Sec. 4.3 | `InducedGENEO.lean` | `GENEO.extendHom`, `GENEO.extend`, `GENEO.injective_extend_iff`, `GENEO.isometry_toExtendedSpace`, `GENEO.toExtendedSpaceIso`, `GENEO.comm_extendedSpace` |
| Sec. 4.4 | `InducedGENEO.lean` | `GENEO.closureLift`, `GENEO.semiCompactExtend`, `GENEO.isometry_toSemiCompactSpace`, `GENEO.toSemiCompactSpaceIso`, `GENEO.comm_semiCompactSpace` |
| Sec. 4.4 (Def. 6, , , , , , , , , Def. 7, Main Theorem) | `GENEOCompactification.lean` | `GENEO.IsCollectionwiseSurjective`, `GENEO.lipschitzWith_one_of_isCollectionwiseSurjective`, `GENEO.lipschitzWith_one_extendHom`, `GENEO.compactifyHom`, `GENEO.compactifyHom_toCompactificationGroup`, `GENEO.isGEO_semiCompactExtend_compactifyHom`, `GENEO.compactify`, `GENEO.toCompactifiedImageSpaceIso`, `GENEO.comm_compactifiedImageSpace`, `GENEO.isCompact_compactifiedSpace`, `GENEO.IsCompactification`, `GENEO.isCompactification_compactifiedSpace`, `GENEO.exists_compactification`, `PerceptionPair.ratAffineGENEOSpace_compactification_witness` |
