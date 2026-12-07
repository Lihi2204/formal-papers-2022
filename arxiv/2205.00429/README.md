# Closed-Form Max-Min Power Control for Cellular and Cell-Free Massive MIMO Networks (`arXiv:2205.00429v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory and cell-free/cellular massive MIMO power control applications in Miretti et al. (`arXiv:2205.00429v2`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

All five formal propositions and corollaries of `arXiv:2205.00429v2` (Propositions 1–4 and Corollary 1), together with Assumption 1, Remarks 1–6, Examples 1–2, and the Section III cell-free and cellular MIMO power-control results, are formalized faithfully with no mathematical divergences or source discrepancies. Minor formalization conventions (such as stating Proposition 2 for arbitrary `lam : ℝ`, where nonnegativity follows from `M ≥ 0` and `x > 0`, and parameterizing Corollary 1 by `PowerConstraintAssumption A 1`, which is equivalent to `PowerConstraintAssumption A pMax` for every `pMax > 0`) are equivalent to or strictly generalize the paper's statements.

## Source & Attribution

- **Title**: *Closed-form max-min power control for some cellular and cell-free massive MIMO networks*
- **Author(s)**: Lorenzo Miretti, Renato L. G. Cavalcante, Slawomir Stanczak, Martin Schubert, Ronald Boehnke, Wen Xu
- **Copyright**: Copyright © 2022 Lorenzo Miretti, Renato L. G. Cavalcante, Slawomir Stanczak, Martin Schubert, Ronald Boehnke, Wen Xu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2205.00429 (`arXiv:2205.00429v2`); arXiv cs.IT (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all mathematical definitions, propositions, remarks, examples, and corollaries of Sections I-B, II, and III-A–III-C of `arXiv:2205.00429v2` (including the weak-Pareto boundary recovery characterizations for UL and DL power control and the Remark 4 boundary-point separation), together with positive definiteness and invertibility of the regularized MMSE Gram matrices appearing in the combiner constructions of Section III-D. Every theorem is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero additional axioms, conjectures, or `sorry` placeholders. The empirical Monte Carlo simulations, 3GPP path-loss parameters, and numerical plots in Section III-D (Figures 1–3) are outside the formalization scope.

Supporting foundational theory on monotone norms, polyhedral weighted-`ℓ¹` maximum seminorms, positive concave mappings, and Nuzman's conditional eigenvalue theorem (proved via Brouwer's fixed-point theorem) is provided in `PaperLib.Optimization.MonotoneOperator.ConditionalEigenvalue`, building on standard interference function axioms and fixed-point uniqueness from `PaperLib.Optimization.MonotoneOperator.StandardInterference`. Spectral radius and nonnegative matrix theory reuse `PaperLib.LinearAlgebra.Matrix.PerronReducible`, `PaperLib.LinearAlgebra.Matrix.SmallGain`, and `TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Nonnegative`.

## Module Map

| Paper section & items | Lean module | Main declarations |
|:--- |:--- |:--- |
| Section I-B: preliminaries, Prop. 1 (Eq. (1)), Prop. 2 | `Papers/arxiv_2205_00429/SpectralPreliminaries.lean` | `posOrthant`, `fixSet`, `subsingleton_fixSet`, `positiveConcave_isStandardInterference`, `existsUnique_conditionalEigenvalue`, `perronRoot_le_of_mulVec_le`, `perronRoot_eq_of_mulVec_eq`, `perronRoot_lt_of_mulVec_lt` |
| Sections II-A–II-B: Problem (P1) (Eq. (2)), Assumption 1, Remarks 1–2 (Eq. (3)), Examples 1–2, Problem (P2) (Eq. (4)), Prop. 3, Prop. 4 (Eqs. (6)–(8)) | `Papers/arxiv_2205_00429/MaxMinPowerControl.lean` | `feasibleSet`, `userUtility`, `minUtility`, `IsP1Solution`, `PowerConstraintAssumption`, `powerConstraintAssumption_iff_exists_pos_entry`, `isCompact_feasibleSet`, `convex_feasibleSet`, `downwardComprehensive_feasibleSet`, `nonempty_interior_feasibleSet`, `constraintNorm`, `isMonotoneNorm_constraintNorm`, `feasibleSet_eq_nonneg_unitBall`, `constraintNorm_one_eq_piNorm`, `constraintNorm_allOnes_eq_l1Norm`, `IsP2Feasible`, `IsP2Solution`, `isP1Solution_of_isP2Solution`, `augmentedMatrix`, `optimalUtility`, `optimalPower`, `existsUnique_isP2Solution_closedForm`, `isP1Solution_optimalPower` |
| Section II-C: Corollary 1 (Eq. (14)), Remark 3 | `Papers/arxiv_2205_00429/UtilityBounds.lean` | `unscaledConstraintNorm`, `transitionPoint`, `utilityUpperBound`, `utilityUpperBound_eq_min`, `optimalUtility_le_div_unscaledNorm`, `optimalUtility_lt_inv_perronRoot`, `optimalUtility_le_utilityUpperBound`, `optimalUtility_mono`, `tendsto_optimalUtility_div_utilityUpperBound_zero`, `tendsto_utilityUpperBound_sub_optimalUtility_zero`, `tendsto_optimalUtility_atTop`, `corollary_maxminbound` |
| Section III: cell-free MIMO system model, UL per-UE power control (Eq. (15)) & boundary recovery, Remark 4 (rate-based formulation, Eq. (16)), DL sum power control (Eq. (17)) & boundary recovery, Remark 6 (cellular per-AP DL), Section III-D MMSE Gram invertibility & Bernoulli-fading joint witness | `Papers/arxiv_2205_00429/CellFreeMIMO.lean` | `complexExpectation`, `complexVariance`, `complexVariance_eq_sub`, `channelGainMatrix`, `desiredSignalVec`, `sinrUL`, `sinrDL`, `rateUL`, `rateDL`, `ul_maxMin_closedForm`, `ul_boundary_point_of_maxMin_closedForm`, `ul_rate_maxMin_iff_sinr_maxMin_of_unitWeights`, `exists_distinct_rate_and_sinr_maximizers_finTwo`, `ul_sinr_maximizer_unique_and_distinct_rate_finTwo`, `dl_maxMin_closedForm`, `dl_boundary_point_of_maxMin_closedForm`, `cellularConstraintMatrix`, `cellular_dl_maxMin_closedForm`, `posDef_mmseGram`, `isUnit_mmseGram`, `exists_cellFree_fading_joint_witness_finTwo` |
| Root re-export | `Papers/arxiv_2205_00429.lean` | Re-exports all four modules above |

## Verification

```bash
lake build
lake exe runLinter --no-build
```
