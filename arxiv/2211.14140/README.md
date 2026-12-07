# Hausdorff Dimension of the Exceptional Set of Interval Piecewise Affine Contractions

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of José Pedro Gaivão, *Hausdorff dimension of the exceptional set of interval piecewise affine contractions* (`arXiv:2211.14140v1`, 2022-11-25).

## Source & Attribution

- **Title**: *Hausdorff dimension of the exceptional set of interval piecewise affine contractions*
- **Author(s)**: José Pedro Gaivão
- **Copyright**: Copyright © 2022 José Pedro Gaivão (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2211.14140 (`arXiv:2211.14140v1`); arXiv math.DS (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Coverage

- All main results (**Theorem A** and **Theorem B**) and all intermediate lemmas proved in the paper (**Lemmas 2.1–2.6**) are formalized in `namespace Papers.arxiv_2211_14140`, with zero `sorry`s and concrete intended-domain instantiations for Lemma 2.3, Lemma 2.4, Theorem B, and Theorem A.
- Theorem 1.1 in the introduction (`[NPR18, Theorem 1.4]`, generic full-measure asymptotic periodicity) is cited background motivation from the literature and is not used in the proofs of Theorem A or Theorem B.
- In Lemma 2.1(3), finite-time entry into the compact attracting interval $K_\Phi = [-2 r_\Phi, 2 r_\Phi]$ holds under the non-degeneracy condition $r_\Phi > 0$ (i.e., not all branches share the fixed point $0$); see [Formalization Notes](#formalization-notes) for the $r_\Phi = 0$ boundary case. Lemma 2.1(4) ($\omega(f_{\Phi, a}, x) \subseteq K_\Phi$) and all subsequent lemmas and main theorems hold unconditionally for all $r_\Phi \ge 0$.

## Module Structure

| Source Section / Result | Lean Module | Key Declarations |
| :--- | :--- | :--- |
| Section 1–2 (core definitions) | [Defs.lean](Papers/arxiv_2211_14140/Defs.lean) | `Papers.arxiv_2211_14140.IsAsymptoticallyPeriodic`, `IsInjectiveIFS`, `omegaSimplex`, `shiftBreakpoints`, `piecewiseContraction`, `HasSingularConnection`, `preimageInCompact`, `thickenedItinerarySet`, `omegaCodingSet`, `IsPiecewiseLambdaAffine`, `intervalRot`, `rotPerturb`, `exceptionalSet` |
| Section 1 & Section 4 (periodic orbits, conjugacy, rotations) | [PeriodicAndRot.lean](Papers/arxiv_2211_14140/PeriodicAndRot.lean) | `Papers.arxiv_2211_14140.omegaLimitPt_eq_orbit_of_tendsto_mod`, `isAsymptoticallyPeriodic_conj_iff`, `intervalRotEquiv`, `exceptionalSet_rotPerturb_add` |
| Section 1–2 (`def of f`, contraction parameters, word maps) | [IFSAPI.lean](Papers/arxiv_2211_14140/IFSAPI.lean) | `Papers.arxiv_2211_14140.isHyperbolicIFS_iff_forall_exists_contractingWith`, `piecewiseContraction_of_lt_first`, `piecewiseContraction_of_mem_Ico`, `piecewiseContraction_of_last_le`, `dist_wordMap_le`, `contractingWith_wordMap` |
| Section 2 (singular sets, open pieces, preimage traces, itineraries) | [SymbolicAPI.lean](Papers/arxiv_2211_14140/SymbolicAPI.lean) | `Papers.arxiv_2211_14140.iUnion_openPiece_eq_compl_singularSet`, `continuousAt_piecewiseContraction_of_notMem_singularSet`, `finite_preimageUnion`, `iterate_eq_wordMap_of_forall_mem_openPiece` |
| Section 2 (`lem:compact`, `lem:sing`, `lem:Omega cover`, `lem:Omega`) | [Preliminaries.lean](Papers/arxiv_2211_14140/Preliminaries.lean) | `Papers.arxiv_2211_14140.wordMap_mapsTo_attractingInterval`, `piecewiseContraction_mapsTo_attractingInterval`, `exists_iterate_mem_attractingInterval`, `not_exists_iterate_mem_attractingInterval_of_ifsRadius_eq_zero`, `omegaLimitPt_subset_attractingInterval`, `countable_setOf_hasSingularConnection`, `isCompact_omegaCodingSet`, `omegaCodingSet_subset_iUnion_Icc`, `finite_preimageInCompact_of_disjoint_omegaCodingSet` |
| Section 2 (continuous branch tracking for `lem:entropy`) | [PreimageCurves.lean](Papers/arxiv_2211_14140/PreimageCurves.lean) | `Papers.arxiv_2211_14140.exists_branch_curves_preimageUnion` |
| Section 2 (`lem:finite`) | [FinitePreimage.lean](Papers/arxiv_2211_14140/FinitePreimage.lean) | `Papers.arxiv_2211_14140.isAsymptoticallyPeriodic_of_finite_preimageInCompact`, `isAsymptoticallyPeriodic_halfContractionIFS_three` |
| Section 2 (`lem:entropy`) | [ItineraryEntropy.lean](Papers/arxiv_2211_14140/ItineraryEntropy.lean) | `Papers.arxiv_2211_14140.exists_pos_eventually_ncard_thickenedItinerarySet_le`, `tendsto_nhdsGT_zero_limsup_log_ncard_thickenedItinerarySet`, `tendsto_nhdsGT_zero_limsup_log_ncard_thickenedItinerarySet_halfContractionIFS` |
| Sections 1 & 3 (`thmB`, `proof thmB`) | [TheoremB.lean](Papers/arxiv_2211_14140/TheoremB.lean) | `Papers.arxiv_2211_14140.dimH_setOf_not_isAsymptoticallyPeriodic_piecewiseContraction`, `dimH_setOf_not_isAsymptoticallyPeriodic_halfContractionIFS` |
| Section 4 (gap existence and rotational conjugacy) | [GapRotation.lean](Papers/arxiv_2211_14140/GapRotation.lean) | `Papers.arxiv_2211_14140.exists_gap_ball_rotPerturb`, `isPiecewiseLambdaAffine_conj_intervalRot_of_gap`, `isAsymptoticallyPeriodic_rotPerturb_of_conj_gap` |
| Sections 1 & 4 (`thmA`, `proof thmA`) | [TheoremA.lean](Papers/arxiv_2211_14140/TheoremA.lean) | `Papers.arxiv_2211_14140.dimH_exceptionalSet_eq_zero`, `contractedRotationHalfThreeQuarters`, `isPiecewiseLambdaAffine_contractedRotationHalfThreeQuarters`, `dimH_exceptionalSet_contractedRotationHalfThreeQuarters` |
| Umbrella export | [arxiv-2211.14140.lean](Papers/arxiv_2211_14140/) | Re-exports all eleven modules |

## Formalization Notes

### 1. Boundary Case $r_\Phi = 0$ in Lemma 2.1(3) (`lem:compact`)

- **Source location**: `arXiv:2211.14140v1` (`main2.tex`, Section 2, Lemma 2.1(3), , lines 191 and 215).
- **Discrepancy**: Lemma 2.1(3) states that for every injective iterated function system $\Phi = \{\phi_1, \dots, \phi_k\}$ ($k \ge 2$), every $a \in \Omega_k$, and every $x \in \mathbb{R}$, there exists $n \ge 0$ such that $f_{\Phi, a}^n(x) \in K_\Phi := [-2 r_\Phi, 2 r_\Phi]$, where
  $$r_\Phi := \frac{1 + \lambda_\Phi}{1 - \lambda_\Phi} \max_{1 \le i \le k} |z_i|$$
  and $z_i$ is the unique fixed point of $\phi_i$. In the proof, $n \ge 1$ is chosen so that $\lambda_\Phi^n < \frac{r_\Phi}{|x| + r_\Phi}$, which requires $r_\Phi > 0$. When all contractions share the fixed point $0$ ($z_1 = \dots = z_k = 0$), we have $r_\Phi = 0$ and $K_\Phi = \{0\}$. In that boundary case, forward orbits starting outside $\{0\}$ converge asymptotically to $0$ without necessarily reaching $\{0\}$ in finitely many steps.
- **Counterexample**: Take $k = 2$, $\phi_1(x) = x / 2$, $\phi_2(x) = x / 3$, $a = (0) \in \Omega_2$, and $x = 1$. Then $\Phi$ is an injective contracting IFS with $z_1 = z_2 = 0$, $r_\Phi = 0$, and $K_\Phi = \{0\}$, whereas $f_{\Phi, a}^n(1) = 3^{-n} \notin K_\Phi$ for every $n \ge 0$. Formalized in `Papers.arxiv_2211_14140.not_exists_iterate_mem_attractingInterval_of_ifsRadius_eq_zero` ([Preliminaries.lean](Papers/arxiv_2211_14140/Preliminaries.lean)).
- **Repaired statement**: Adding the hypothesis $0 < r_\Phi$ (equivalently, at least one branch fixed point $z_i$ is nonzero) restores finite-time entry into $K_\Phi$, proved in `Papers.arxiv_2211_14140.exists_iterate_mem_attractingInterval` ([Preliminaries.lean](Papers/arxiv_2211_14140/Preliminaries.lean)). Moreover, Lemma 2.1(4) ($\omega(f_{\Phi, a}, x) \subseteq K_\Phi$ for every $x \in \mathbb{R}$) and all subsequent lemmas and main theorems (Lemmas 2.2–2.6, Theorem B, and Theorem A) hold unconditionally without assuming $0 < r_\Phi$.
