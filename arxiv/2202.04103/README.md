# Outer Approximations of Classical Multi-Network Correlations (`arXiv:2202.04103v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Victor Gitton, *"Outer approximations of classical multi-network
correlations"* (`arXiv:2202.04103v1`). All definitions, intermediate lemmas, propositions,
theorems, and corollaries are formalized inside `namespace Papers.arxiv_2202_04103` under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Outer approximations of classical multi-network correlations*
- **Author(s)**: Victor Gitton
- **Copyright**: Copyright © 2022 Victor Gitton (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2202.04103 (`arXiv:2202.04103v1`); arXiv quant-ph (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Coverage**: All compiled mathematical definitions, claims, lemmas, propositions, theorems,
  and corollaries in `general_convex_out_approx.tex` are formalized
  under standard Lean axioms. Numerical LP scan visualizations (`main_plot.pdf`,
  `bound_lambda_plot.pdf`), the parenthetical numerical orbit-count observation (`317`), and the
  prose discussion in Section 9 (Outlook) are computational/expository remarks rather than
  formalized theorem statements.

## Module Structure

| Module | Coverage (`general_convex_out_approx.tex`) |
| :--- | :--- |
| [`TensorNorms.lean`](Papers/arxiv_2202_04103/TensorNorms.lean) | , , , ,  |
| [`NetworkDefs.lean`](Papers/arxiv_2202_04103/NetworkDefs.lean) | Section 4: `SingleNetwork`, `MultiNetworkScenario`, Lebesgue sources,  |
| [`BilocalMotivation.lean`](Papers/arxiv_2202_04103/BilocalMotivation.lean) | Section 5: global randomness ($\mathcal{L} \subsetneq \mathcal{I}_{\mathrm{GR}}$), doubled game,  |
| [`PostselectedInflationDefs.lean`](Papers/arxiv_2202_04103/PostselectedInflationDefs.lean) | Section 6.1–6.2: `uniformDistinctPMF`, , finite LP equivalence, discretization |
| [`PostselectedInflationMain.lean`](Papers/arxiv_2202_04103/PostselectedInflationMain.lean) | Section 6.3 & App. B.2–B.3: ,  |
| [`PostselectedInflationConvergence.lean`](Papers/arxiv_2202_04103/PostselectedInflationConvergence.lean) | Section 6.3 & App. B.4: , ,  |
| [`CorrelatedSleeperDefs.lean`](Papers/arxiv_2202_04103/CorrelatedSleeperDefs.lean) | Sections 2, 4.1, 7.1 & App. C.1: `pStar`, `pStarDet`, $3/4$ strategy, multi-network formulations, ,  |
| [`CorrelatedSleeperExtractor.lean`](Papers/arxiv_2202_04103/CorrelatedSleeperExtractor.lean) | App. A.1: modulo-$n$ extractor decoupling identities |
| [`CorrelatedSleeperDetApprox.lean`](Papers/arxiv_2202_04103/CorrelatedSleeperDetApprox.lean) | Section 3.4 & App. A.1–A.3: , ,  |
| [`CorrelatedSleeperOuterDefs.lean`](Papers/arxiv_2202_04103/CorrelatedSleeperOuterDefs.lean) | Section 7.2–7.3 & App. C.2: , LP reduction,  |
| [`CorrelatedSleeperOpt.lean`](Papers/arxiv_2202_04103/CorrelatedSleeperOpt.lean) | Section 7.4 & App. C.2: , , , ,  |
| [`CorrelatedSleeperFanout.lean`](Papers/arxiv_2202_04103/CorrelatedSleeperFanout.lean) | Section 8.2:  ($\mathcal{I}^{(s)}_{\mathrm{alt}} = \mathcal{I}^{(s)}$) |
| [`TriangleFanout.lean`](Papers/arxiv_2202_04103/TriangleFanout.lean) | Sections 8.3–8.4: three-strategy and one-strategy triangle fanout correspondences + three-copy marginal equivalence |

## Source-to-Lean Index

- **Norms & Average Two-Norm Lemma**: `pNorm`, `l1Norm_le_sqrt_mul_l2Norm`, `pmfL1Dist_map_fst_le`, `integral_pmfL2Dist_sq_le_three_mul_pmfL1Dist`, `closure_image_closure_eq`.
- **Networks & Causal Compatibility**: `SingleNetwork`, `MultiNetworkScenario`, `sourceMeasure`, `singleNetworkPMF`, `multiNetworkPMF`, `causalCompatibleSet`.
- **Bilocal Motivation (Section 5)**: `bilocalGlobalRandSet`, `singleCausalCompatibleSet_ssubset_bilocalGlobalRandSet` (via `ghzBilocalPMF`), `bilocalDoubledSet_eq_singleCausalCompatibleSet`, `bilocalRestrictedSet_subset_singleCausalCompatibleSet`, `bilocalPostselectedDistinctSet_eq_general`, `singleCausalCompatibleSet_subset_bilocalPostselectedDistinctSet`.
- **Postselected Inflation Framework (Section 6)**: `postselectedInflationSet`, `postselectedInflationSet_eq_LP`, `causalCompatibleSet_subset_postselectedInflationSet`, `postselectedInflationSet_mono_m`, `postselectedInflationSet_mono_n`, `pmfL1Dist_postselected_unpostselected_le` and `postselection_approx`, `convergence_rate_nonasymp` and `convergence_rate`, `corollary_convergence` and `corollary_convergence_of_pos_sources`.
- **Correlated Sleeper & Exact Value $p^* = 3/4$ (Sections 2, 3.4, 7, App. A & C)**: `pStar`, `pStarDet`, `three_fourths_le_pStar`, `mem_sleeperDetFeasible_iff_causalCompatible3`, `mem_sleeperDetFeasible_iff_causalCompatible4`, `sleeper_param_eq`, `sleeper_lambda_ge_quarter`, `sleeper_det_approx_no_marg`, `sleeper_det_approx_with_marg`, `pStar_eq_pStarDet`, `sleeperInfOuterSet`, `sleeperDetFeasible_subset_sleeperInfOuterSet`, `pStar_le_pInfPrimal`, `pInfPrimal_le_dInfDual`, `optimalDualZ_feasible`, `pStar_eq_three_fourths`.
- **Fanout Inflation Correspondences (Section 8)**: `sleeperFanoutAltSet_eq_sleeperInfOuterSet`, `triangle3FanoutAltSet_eq_minPostselectedSet`, `mem_triangle1PostselectedSet_iff_postselectedInflationSet`, `triangle1FanoutAltSet_eq_postselectedSet`, `triangle1FanoutAugmentedSet_eq_postselectedAugmentedSet`.

## Build & Check

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2202_04103'
lake exe axioms --module 'Papers.arxiv_2202_04103'
```

## Formalization Notes

Source: Victor Gitton, *"Outer approximations of classical multi-network correlations"*,
`arXiv:2202.04103v1` (`general_convex_out_approx.tex`).
