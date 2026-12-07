# A Mathematical Theory for Mass Lumping and Its Generalization with Applications to Isogeometric Analysis

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free Lean 4 formalization of the mathematical theory in `arXiv:2212.03614v4`
(*Computer Methods in Applied Mechanics and Engineering* 410C (2023), 116033), proved entirely
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero external
megatheorems.

## Formalization Notes

None.

All mathematical definitions, lemmas, propositions, theorems, corollaries, examples, and proof
arguments compiled in `Article.tex` (`arXiv:2212.03614v4`, DOI
`10.1016/j.cma.2023.116033`) were formalized faithfully without requiring corrections or
statement repairs.

## Source & Attribution

- **Title**: A mathematical theory for mass lumping and its generalization with applications to
  isogeometric analysis
- **Authors**: Yannis Voet, Espen Sande, Annalisa Buffa
- **arXiv Identifier & Version**: `arXiv:2212.03614v4` (pinned to the single source version in
  `Article.tex`, dated 2022-12-07),
  https://arxiv.org/abs/2212.03614
- **Published Journal Version (DOI)**: *Computer Methods in Applied Mechanics and Engineering*
  410C (2023), 116033, https://doi.org/10.1016/j.cma.2023.116033
- **Copyright & Source License**: Original paper copyright (c) 2022 the author(s), distributed
  under the Creative Commons Attribution 4.0 International License (CC BY 4.0):
  https://creativecommons.org/licenses/by/4.0/ (full legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties as
  described in Section 5 of the legal code.
- **Modifications & Non-Endorsement**: This directory contains an AI-generated Lean 4
  formalization adapting and translating the mathematical definitions, lemmas, propositions,
  theorems, corollaries, examples, and proofs of the source paper into Lean 4. No endorsement by
  the original authors is implied.

## Scope

- All declarations reside inside `namespace Papers.arxiv_2212_03614` and are exported via
  `Papers/arxiv_2212_03614.lean`.
- Every theorem, lemma, proposition, corollary, and concrete non-vacuity witness is proved
  strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- Canonical `Mathlib`, `TauCeti`, and `PaperLib` matrix, spectral, Loewner order,
  Kronecker product, SVD, Frobenius norm, L2 operator norm, condition number, and order-3 tensor
  carriers are reused directly.
- Numerical/empirical experiments and figures from isogeometric B-spline discretizations
  (`Example 3.13` (`ex: prec_comp`), `Examples 3.14, 3.17, 3.22, 3.24, 3.29–3.31`, `Example 4.3`
  (`ex: low_rank_2D`), and empirical plots in Appendix A) are non-theorem numerical
  illustrations; every analytical definition, theorem, lemma, corollary, algebraic counterexample,
  and structure-preserving proof (including `Example 3.29`'s analytical identity `P_1 = P_{11}`,
  Van Loan–Pitsianis 1993 Theorems 5.1, 5.3, and 5.8, and the Appendix eigenfrequency and
  spectral-equivalence analysis) is formalized faithfully.

## Module Structure

| Module | Source Sections | Key Formalized Results |
|:--- |:--- |:--- |
| `Papers/arxiv_2212_03614/GeneralizedPencil.lean` | §3.1, §3.2, §3.3 | `pencilSpectrum`, `IsSingularPencil`, `IsEquivalentPencil`, `IsCongruentPencil`, `pencilEigenvalues`, `exists_pencilEigenpairs_basis`, `exists_isPencilEigenbasis_diagonal`, `pencilSpectrum_subset_pos_of_posDef` |
| `Papers/arxiv_2212_03614/VariationalBounds.lean` | §3.2 | `rayleighPencil`, Courant–Fischer (`pencilEigenvalues_eq_minMaxFunctional`, `pencilEigenvalues_eq_maxMinFunctional`), `pencilEigenvalues_le_mul`, `mul_le_pencilEigenvalues`, `pencilEigenvalues_div_bounds`, `loewner_iff_pencilSpectrum_subset_Ioc`, `indefinite_error_example` |
| `Papers/arxiv_2212_03614/PerturbationBounds.lean` | §3.2 | `eigenAngle`, `bauerFike_eigenpair`, `exists_isPencilEigenbasis_bauerFike`, `crawford_eigenvalue_bound`, `bauerFike_eigenpair_weightedNorm`, `pencil_eig_bounds_fin_two_witness` |
| `Papers/arxiv_2212_03614/RowSumLumping.lean` | §3.2, §3.3 | `lumpingOperator`, `lumpingOperator_loewner_bounds`, `pencilSpectrum_lumpingOperator_subset_Ioc`, `pencilEigenvalues_last_lumpingOperator_eq_one`, `lumpedPrecond`, `loewner_lumpedPrecond_antitone`, `pencilEigenvalues_lumpedPrecond_mono`, `pencilEigenvalues_lumpedPrecond_right_chain` |
| `Papers/arxiv_2212_03614/NewmarkDynamics.lean` | §2, §3.3 | `NewmarkState`, `newmarkStep`, `newmarkRun`, `centralDiffStep`, `newmarkStep_equilibrium`, `criticalTimeStep`, `criticalTimeStep_lumpedPrecond_antitone`, `lumping_precond_fin_three_witness` |
| `Papers/arxiv_2212_03614/MultidimensionalPrecond.lean` | §3.4 | `matrixSpectrum_kronecker`, `pencilSpectrum_kronecker`, `lumpingOperator_kronecker`, `lumpedPrecond2D`, `lumpedPrecond_one_reindex_eq_lumpedPrecond2D`, `pencilSpectrum_lumpedPrecond2D_subset_Ioc`, `pencilEigenvalues_lumpedPrecond2D_mono`, `pencilEigenvalues_last_lumpedPrecond2D_eq_one`, `lumpedPrecond3D`, `lumpedPrecond3D_of_le`, `pencilEigenvalues_last_lumpedPrecond3D_eq_one`, `congrLumpedPrecond2D`, `vectorPrecondLeft`, `vectorPrecondRight`, `lumpedPrecond2D_fin_two_witness` |
| `Papers/arxiv_2212_03614/KroneckerRearrangement.lean` | §4.1 | `nkpRearrange`, `nkpVec`, `nkpRearrangeFin`, `nkpRearrange_kronecker`, `frobenius_norm_nkpRearrange`, `HasKroneckerRankLe`, `rank_nkpRearrange_le_iff_hasKroneckerRankLe`, `unit_maximizer_posDef_up_to_sign`, `isBanded_of_isNearestKroneckerPair`, `exists_posDef_nearestKronecker`, `exists_banded_nonneg_posDef_nearestKronecker` |
| `Papers/arxiv_2212_03614/KroneckerApproximation.lean` | §4.1, §4.2 | `nkpModeSign`, `orderedCompactSVD_posDef_and_nearestKronecker`, `nkpFactorLeft`, `nkpFactorRight`, `nkpRankOneApprox`, `PosDef.nkpFactorLeft`, `PosDef.nkpFactorRight`, `PosDef.nkpRankOneApprox`, `isNearestKroneckerPair_nkpFactor`, `twoLevelNkpPrecond`, `frobenius_norm_sub_nkpRankOneApprox_sq`, `sum_sq_eigenvalues_sub_nkpRankOneApprox_le`, `twoLevelNkpPrecond_spectral_bounds`, `twoLevelNkpPrecond_nkpRankOneApprox_spectral_bounds`, `nkpRearrange3D`, `nkpRearrange3D_kronecker`, `frobeniusNorm_nkpRearrange3D` |
| `Papers/arxiv_2212_03614/KroneckerConditionBounds.lean` | §4.1, Appendix A | `cfcSqrt_kronecker`, `isSymm_svdModes_of_sum_symm_kronecker`, `exists_posDef_orderedReducedSVD`, `nkpDelta`, `abs_pencilEigenvalues_sub_one_le_nkpDelta`, `l2CondNumber_nkp_precond_le`, `nkp_cond_bound_rank_two_witness`, `relative_eigenfrequency_error_identity`, `spectral_equivalence_eigenvalue_and_freq_bounds` |

## Verification

Build and verify the full formalization from the repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2212_03614
lake exe axioms --module Papers.arxiv_2212_03614
```
