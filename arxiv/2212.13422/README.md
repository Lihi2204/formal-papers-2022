# Global aspects of the continuous reformulation for cardinality-constrained optimization problems

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Sebastian Lämmel and Vladimir Shikhman, *"Global aspects of the continuous reformulation for cardinality-constrained optimization problems"* (`arXiv:2212.13422`). All definitions, theorems, propositions, corollaries, remarks, and examples are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Global aspects of the continuous reformulation for cardinality-constrained optimization problems*
- **Author(s)**: Sebastian Lämmel, Vladimir Shikhman
- **Copyright**: Copyright © 2022 Sebastian Lämmel, Vladimir Shikhman (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2212.13422 (`arXiv:2212.13422v1`); arXiv math.OC (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and this companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

None.

## Module Map

- [`Papers/arxiv_2212_13422.lean`](Papers/arxiv_2212_13422/): root module exporting all formalization files under `namespace Papers.arxiv_2212_13422`.
- [`EuclideanTools.lean`](Papers/arxiv_2212_13422/EuclideanTools.lean): `PairSpace n` ($\mathbb{R}^n \times \mathbb{R}^n$), block linear independence, first- and second-order Fréchet calculus identities, and Sylvester negative inertia characterization via negative eigenvalues.
- [`CCOP.lean`](Papers/arxiv_2212_13422/CCOP.lean): cardinality-constrained optimization problems (`CCOP`), active sets $Q_0(\bar x)$ and $I_0(\bar x)$, CC-LICQ (`CCOP.HasCCLICQ`), M-stationarity (`CCOP.IsMStationary`), multiplier uniqueness, nondegenerate M-stationarity (NDM1–NDM4, `CCOP.IsNondegenerateMStat`), M-index ($MI = SI + QI$, `CCOP.mIndex`), and vanishing of $MI$ at nondegenerate local minimizers.
- [`CCOPWitnesses.lean`](Papers/arxiv_2212_13422/CCOPWitnesses.lean): concrete finite-dimensional CCOP non-vacuity witnesses (`exists_ccop_fin2_witnesses`, `exists_ccop_fin3_saddle_witness`, `exists_ccop_fin3_active_min_witness`).
- [`RegularizedBasic.lean`](Papers/arxiv_2212_13422/RegularizedBasic.lean): regularized continuous reformulation $\mathcal{R}(c, \varepsilon)$ (`CCOP.regObj`, `CCOP.IsRegFeasible`), orthogonality index sets $a_{00}, a_{01}, a_{10}, \mathcal{E}$, Assumption 1 (`CCOP.IsAssump1`), MPOC-LICQ (`CCOP.HasMPOCLICQ`), and Theorem 1 (`CCOP.hasCCLICQ_iff_hasMPOCLICQ`).
- [`Regularized.lean`](Papers/arxiv_2212_13422/Regularized.lean): T-stationarity (`CCOP.IsTStationary`), multiplier uniqueness under MPOC-LICQ, nondegenerate T-stationarity (NDT1–NDT5, `CCOP.IsNondegenerateTStat`, `CCOP.SatisfiesNDT5`), T-index ($TI = QI + BI$, `CCOP.tIndex`), Lemma 1 (`CCOP.IsTStationaryAt.sum_y_eq_of_isAssump1`, `card_a01_eq_of_isAssump1`, `card_upperSet_and_unique_middle_of_isAssump1`), and tangent-space collapse (`CCOP.regTangentSpaceEquiv`).
- [`Correspondence.lean`](Papers/arxiv_2212_13422/Correspondence.lean): unified Lemma 1 (`CCOP.IsTStationaryAt.lemma1_auxiliary_y_variables`), Theorem 2 (`CCOP.IsMStationary.card_tStationary_lifts_ge`, `CCOP.IsNondegenerateMStat.isNondegenerateTStat_and_tIndex_eq`, `CCOP.IsNondegenerateMStat.ncard_tStationary_lifts`, `CCOP.IsNondegenerateMStat.ncard_nondegenerateTStat_lifts`), and Theorem 3 (`CCOP.IsTStationary.isMStationary_toCCOP`, `CCOP.IsNondegenerateTStat.isNondegenerateMStat_and_mIndex_eq`).
- [`LocalMinimizers.lean`](Papers/arxiv_2212_13422/LocalMinimizers.lean): vanishing T-index at nondegenerate local minimizers of $\mathcal{R}(c, \varepsilon)$ (`CCOP.IsNondegenerateTStatAt.a00_eq_empty_of_isLocalMinOn`, `CCOP.IsNondegenerateTStatAt.tIndex_eq_zero_of_isLocalMinOn`) and Corollary 1 (`CCOP.IsNondegenerateMStat.existsUnique_isLocalMinOn_reg`, `CCOP.IsNondegenerateTStat.isNondegenerateMStat_isLocalMinOn_of_isLocalMinOn`).
- [`OriginalRelaxation.lean`](Papers/arxiv_2212_13422/OriginalRelaxation.lean): comparison with the unregularized continuous reformulation $(1) = \mathcal{R}(0, 0)$ bridged to `PaperLib.Optimization.CardinalityConstrained.Basic`, covering Proposition 1 (`CCOP.exists_origRelax_isMinOn_of_ccop_isMinOn`, `CCOP.exists_origRelax_isLocalMinOn_of_ccop_isLocalMinOn`, `CCOP.unique_origRelax_y_of_l0Norm_eq_s`, `CCOP.ccop_isMinOn_of_origRelax_isMinOn`, `CCOP.ccop_isLocalMinOn_of_origRelax_isLocalMinOn_of_l0Norm_eq_s`), Proposition 2 (`CCOP.isTStationary_origRelax_iff_isMStationary`), Proposition 3 (`CCOP.not_isNondegenerateTStat_origRelax`), and Example 2 (`example2_mStationary_points`, `example2_origRelax_continuum_tStat`).
- [`ExamplesAndRemarks.lean`](Papers/arxiv_2212_13422/ExamplesAndRemarks.lean): Example 1 (`example1_tStat_not_ndt5_and_mStat_degenerate`), Remarks 1–3 (`CCOP.forall_isRegFeasible_hasMPOCLICQ_of_forall_isFeasible_hasCCLICQ`, `CCOP.forall_isTStationary_isNondegenerate_and_satisfiesNDT5_of_forall_isMStationary`, `CCOP.tIndex_eq_one_iff`, `choose_lifts_eq_choose_cells`), and joint non-vacuity witnesses (`exists_joint_nondegenerate_ccop_and_reg_witness`).
