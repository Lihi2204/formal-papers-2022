# A Local Search Algorithm for the Min-Sum Submodular Cover Problem (`arXiv:2209.03054`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This package formalizes the mathematical definitions, local search algorithm, and approximation
guarantees of Lisa Hellerstein, Thomas Lidbetter, and R. Teal Witter, *A Local Search Algorithm for
the Min-Sum Submodular Cover Problem* (`arXiv:2209.03054v2`, ISAAC 2022), unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *A Local Search Algorithm for the Min-Sum Submodular Cover Problem*
- **Author(s)**: Lisa Hellerstein, Thomas Lidbetter, R. Teal Witter
- **Copyright**: Copyright © 2022 Lisa Hellerstein, Thomas Lidbetter, and R. Teal Witter
- **Source**: https://arxiv.org/abs/2209.03054v2 (`arXiv:2209.03054v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization License & Authorship

- **Formalization Authors**: Google DeepMind
- **Formalization Code License**: Apache License 2.0 (`Apache-2.0`, https://www.apache.org/licenses/LICENSE-2.0)

## Scope & Overview

All formal mathematical definitions and results in `main.tex`
(Sections 1–3 and Appendix B) are formalized unconditionally under standard Lean axioms inside
`namespace Papers.arxiv_2209_03054`, building directly on
`Cslib.Algorithms.Lean.Submodular` (`IsSubmodular`, `marginalGain`, `modularSum`,
`weightedCoverage`) from `CslibFrontier` and Mathlib (`Equiv.Perm`, `Finset`, `Monotone`,
`Tuple.sort`, `Real.log`, `Real.exp`).

The LP duality steps cited from Munagala et al. (ICDT 2005) in the proofs of Theorem 1 and Fact 3
are proved directly and self-containedly by exhibiting an explicit feasible dual weighting
(`lp_dual_bound`, `lp_four_approx_bound`). The empirical experiments and histograms in Section 4
(`sec:experiments`, `fig:experiments`) and the synthetic random-instance generator in Appendix C
(`app:babuexp`) are empirical evaluation components outside mathematical formalization.

## Modules

- `Papers/arxiv_2209_03054/Defs.lean`: Set-function properties (`def:properties`), Min-Sum
  Submodular Cover objective (`eq:mspp`), summation-by-parts and two-term adjacent-swap update
  identities, move neighbors, insertion pseudo-neighbors, and Algorithm 1 (`alg:local`).
- `Papers/arxiv_2209_03054/FourApprox.lean`: Observation 1 (`obs:ineq`), shared-utility variables
  `b_{ij}` and telescoping identities (`eq:identities`), Lemma 1 (`lemma:localrule`), explicit
  weak-duality proof of the Munagala et al. LP bounds (`eq:lp4approx`), and Theorem 1
  (`thm:4approx`).
- `Papers/arxiv_2209_03054/Convergence.lean`: Fact 3 (`fact:improvement`), Theorem 4 (`thm:cost`)
  in both modular and general subadditive-cost forms, Appendix B (`app:mainproof`) recurrence and
  round-count bounds, and Theorem 2 (`thm:4epsapprox`) together with its non-decreasing-cost
  initialization corollary.
- `Papers/arxiv_2209_03054/Applications.lean`: Second-order supermodularity of weighted/unweighted
  set coverage (Pipelined Set Cover) and facility-location utilities (Min-Sum Facility Location)
  from Section 1, plus concrete 3-element joint-hypothesis witnesses.
- `Papers/arxiv_2209_03054.lean`: Package entrypoint exporting all four modules.

## Statement Correspondence

| Source item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2209_03054` | Notes |
| :--- | :--- | :--- |
| Objective Eq. (1) (`eq:mspp`, L108–111) | `objective`, `objective_summation_by_parts`, `objective_swap_adjacent` | 0-indexed `Fin n`; includes the 2-term adjacent-swap identity from Proof of Theorem 2 |
| Pipelined Set Cover & Min-Sum Facility Location (Section 1, L197–237) | `pipelinedSetCoverUtility`, `isSecondOrderSupermodular_weightedCoverage`, `facilityLocationUtility`, `isSubmodular_facilityLocationUtility`, `isSecondOrderSupermodular_facilityLocationUtility` | Built on `Cslib.Algorithms.Lean.Submodular.weightedCoverage` and `maxUtility` |
| Definition 1 (`def:properties`, L264–317) | `IsPointwiseMonotone`, `IsDiminishingReturns`, `IsSecondOrderSupermodular`, `IsModular`, `IsSubadditive`, `isPointwiseMonotone_iff_monotone`, `isDiminishingReturns_iff` | Connects directly to `Monotone`, `Cslib.Algorithms.Lean.Submodular.IsSubmodular`, and `modularSum` |
| Algorithm 1 (`alg:local`, L380–398) & insertions (L459–486) | `movePerm`, `pseudoObjective`, `objective_movePerm_le_pseudoObjective`, `IsMoveLocalOpt`, `IsInsertionLocalOpt`, `localSearchStep`, `localSearch`, `LocalSearchConverges` | Deterministic scan over all `Fin n × Fin n` move neighbors |
| Theorem 1 (`thm:4approx`, L405–414) | `theorem_4approx`, `isFourApprox_of_isMoveLocalOpt`, `isFourApprox_of_isInsertionLocalOpt`, `lp_four_approx_bound` | Proved unconditionally via explicit dual weights for `eq:lp4approx` |
| Theorem 2 (`thm:4epsapprox`, L421–429) | `theorem_4epsapprox`, `theorem_4epsapprox_of_rounds`, `theorem_4epsapprox_from_nonDecreasingCost` | Holds for any integer budget `T ≥ 2n log(d/ε)`, in particular `⌈2n³ log(d/ε)⌉₊` and `⌈2n log(n/ε)⌉₊` |
| Observation 1 (`obs:ineq`, L502–515) | `observation_ineq`, `observation_ineq_finset` | Strictly generalizes Observation 1 (nonnegativity and `Y 0 ≤ X 0` are unneeded) |
| Lemma 1 (`lemma:localrule`, `eq:constraint`, L533–561) | `sharedUtility`, `sum_sharedUtility_opt`, `sum_sharedUtility_local_from`, `sum_sharedUtility_opt_erase`, `lemma_localrule`, `lemma_localrule_relaxed` | Includes `Δ`-relaxed version used in Fact 3 |
| Fact 3 (`fact:improvement`, L738–745) | `fact_improvement`, `fact_improvement_dichotomy`, `localSearchStep_progress`, `lp_dual_bound` | Proved via the same explicit dual weighting with additive slack `Δ` |
| Theorem 4 (`thm:cost`, L797–805, L854–859) | `IsNonDecreasingCost`, `exists_isNonDecreasingCost`, `theorem_cost`, `theorem_cost_subadditive` | Proved for both modular and general monotone subadditive normalized cost functions |
| Appendix B (`app:mainproof`, L1011–1054) | `appendixRecurrence`, `appendixRecurrence_closed_form`, `mul_log_div_sub_one_ge_one`, `appendixRecurrence_ge_of_rounds` | Exact closed form `T(ℓ) = ε (2n / (2n - 1))^ℓ + 4` and round-count bound |
| Joint-hypothesis witnesses | `pipelinedSetCover_joint_witness`, `facilityLocation_joint_witness` | Non-degenerate 3-element strictly non-modular witnesses exercising all main theorems |
