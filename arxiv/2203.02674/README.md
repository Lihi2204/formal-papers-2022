# Multi-Step Hermitization of Crypto-Hermitian Quantum Hamiltonians (`arXiv:2203.02674v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Miloslav Znojil, *"Feasibility and method of multi-step Hermitization
of crypto-Hermitian quantum Hamiltonians"* (`arXiv:2203.02674v1`, *Eur. Phys. J. Plus* 137 (2022)
335), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Feasibility and method of multi-step Hermitization of crypto-Hermitian quantum Hamiltonians*
- **Author(s)**: Miloslav Znojil
- **Copyright**: Copyright © 2022 Miloslav Znojil (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2203.02674 (`arXiv:2203.02674v1`); DOI: https://doi.org/10.1140/epjp/s13360-022-02567-0; Eur. Phys. J. Plus 137 (2022) 335
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers the mathematical definitions, algebraic recurrences, observability
criteria, and multi-step Dyson factorization results (Lemma 1 , Lemma 2
, and Theorem 3 —which follows Lemmas 1–2 under the shared theorem
counter in the source LaTeX) in Sections 2–6 of `arXiv:2203.02674v1`, proved under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Bounded-operator and finite-dimensional matrix scope**: Following Section 4.1 and the
   post-Theorem 3 discussion of `arXiv:2203.02674v1`, the formalization proves all results both for
   bounded operators `E →L[𝕜] E` on an arbitrary complete Hilbert space `E` over `𝕜 ∈ {ℝ, ℂ}`
   (where metric operators `Θ_{(N, j)}` and factors `Z_j` are bounded and invertible) and for
   finite-dimensional matrices `Matrix n n 𝕜` on `EuclideanSpace 𝕜 n` (via Mathlib's canonical
   `Matrix.toEuclideanCLM`). Unbounded differential operators and domain-extension subtleties
   mentioned qualitatively in the paper lie outside bounded-operator scope.
2. **Sections 1 and 7**: Introductory historical motivation (including the differential-operator
   Buslaev–Grecchi and Bender–Boettcher illustrations in Section 1) and concluding physical
   discussion (Section 7) present motivating context and outlook rather than formal mathematical
   theorems and are not formalized separately.

## Section-to-Module Mapping

| Source Section | Lean Module | Key Formalized Results |
|:--- |:--- |:--- |
| Sections 4 & 5.1–5.2 (Hierarchy foundations) | [ChainedHierarchy.lean](Papers/arxiv_2203_02674/ChainedHierarchy.lean) | `levelMetric`, `levelInner`, `levelBra`, `levelAdjoint`, `IsLevelSelfAdjoint`, `IsLevelStrictlyPositive`, `isStrictlyPositive_levelMetric`, `levelAdjoint_succ_right`, `isLevelSelfAdjoint_iff_quasiHermitian`, `isLevelSelfAdjoint_prefixProd`, `isLevelSelfAdjoint_zero_levelMetric`, `isLevelSelfAdjoint_zero_iff_commute` |
| Section 2 (`N = 1, K = 2`) | [TwoAndThreeSpaces.lean](Papers/arxiv_2203_02674/TwoAndThreeSpaces.lean) | `DeformedHilbert`, `dysonTransform`, `dysonInvTransform`, `spectrum_dysonTransform_eq`, `IsCryptoHermitian`, `isSelfAdjoint_conj_of_adjoint_comp_eq`, `isSelfAdjoint_dysonTransform_iff`, `dysonUnitaryEquiv`, `physicalRieszDual`, `isStrictlyPositive_benderMetric`, `isCryptoHermitian_bender_iff_selfAdjoint_parityMul` |
| Section 3 (`N = 2, K = 3` ISP) | [TwoAndThreeSpaces.lean](Papers/arxiv_2203_02674/TwoAndThreeSpaces.lean) | `levelSpace`, `isp_bra_eq_physicalRieszDual`, `isp_metrics_strictlyPositive`, `isp_bra_triplet`, `isp_inner_triplet`, `isp_adjoint_triplet`, `isp_charge_and_hamiltonian_observable` |
| Section 4 (`K = N + 1` GSP & Tables 1–2) | [MultiSpaceHierarchy.lean](Papers/arxiv_2203_02674/MultiSpaceHierarchy.lean) | `antilexY`, `antilexX`, `antilexW`, `antilex_inverse_recurrences`, `gsp_bra_recursion`, `gsp_inner_recursion`, `gsp_table1_hermiticities`, `gsp_neighbor_quasiHermitian`, `gsp_relegation_rounds`, `gsp_table2_quasiHermiticity` |
| Section 5.1 (Observability of charges) | [ObservabilityAndRecurrences.lean](Papers/arxiv_2203_02674/ObservabilityAndRecurrences.lean) | `gsp_physical_inner_eq`, `observability_iff_cryptoHermitian`, `gsp_hamiltonian_and_charge_observable`, `gsp_higher_charge_observable_iff`, `gsp_k4_charge_observability` |
| Section 5.2 (Recurrences & states) | [ObservabilityAndRecurrences.lean](Papers/arxiv_2203_02674/ObservabilityAndRecurrences.lean) | `gsp_conjugation_recurrence`, `gsp_conjugation_closedForm`, `k3_relegation_to_hmath`, `k4_relegation_to_hmath`, `general_k_hamiltonian_relegation`, `pureStateProjector`, `pureStateProjector_idem`, `isLevelSelfAdjoint_pureStateProjector`, `densityOperator`, `isLevelSelfAdjoint_densityOperator`, `trace_densityOperator`, `densityOperator_inner_nonneg` |
| Section 6.2 (Refactorization & matrix bridge) | [RefactorizationAndMatrixBridge.lean](Papers/arxiv_2203_02674/RefactorizationAndMatrixBridge.lean) | `adjoint_descendProd_comp_descendProd`, `exists_chainedFactorization_of_isLevelStrictlyPositive`, `exists_chainedFactorization_eq_of_factor`, `chainedFactorization_iff`, `chainedFactorization_iff_unrestricted`, `matrixLevelMetric`, `matrixLevelAdjoint`, `IsMatrixLevelPosDef`, `isMatrixLevelPosDef_iff_operator` |
| Section 6 (Lemma 1, Lemma 2, Theorem 3) | [DysonComposition.lean](Papers/arxiv_2203_02674/DysonComposition.lean) | `dysonStep_implies_isLevelStrictlyPositive`, `lemma1_k3_dysonComposition`, `lemma1_k3_matrix`, `lemma2_k4_dysonComposition`, `lemma2_k4_matrix`, `theorem1_general_k_operators`, `theorem1_constructive_refactorization_operators`, `theorem1_unrestricted_operators`, `theorem1_hermitization_operators`, `theorem1_general_k_matrices`, `theorem1_constructive_refactorization_matrices`, `theorem1_hermitization_matrices` |
| Sections 2–3, 5.2, 6 (Non-commuting realizations) | [NonCommutingExamples.lean](Papers/arxiv_2203_02674/NonCommutingExamples.lean) | `noncommutingChain_satisfies_theorem1`, `noncommutingChain_charge_nonHermitian`, `noncommutingChain_second_charge_nonObservable`, `k3_noncommuting_example`, `k4_noncommuting_example`, `noncommutingChain_deformedHilbert_and_states`, `bender_noncommuting_realization`, `complex_k3_noncommuting_example` |

## Shared Library Modules

Paper-independent mathematical infrastructure for descending products, metric-twisted operator
adjoints, deformed inner products, and twisted Gram square-root factorizations resides in
`PaperLib/Analysis/InnerProductSpace/ChainedMetric/`:

* [Basic.lean](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/InnerProductSpace/ChainedMetric/Basic.lean): descending
  monoid and prefix products `ChainedMetric.descendProd` and `ChainedMetric.prefixProd`,
  metric-twisted adjoints `ContinuousLinearMap.metricAdjoint`, deformed inner-product cores
  `ContinuousLinearMap.metricInnerProductCore`, antilinear duality equivalences
  `ContinuousLinearMap.metricDualEquiv`, and twisted Gram square-root factorizations.
