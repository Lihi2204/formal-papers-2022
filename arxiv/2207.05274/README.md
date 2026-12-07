# Hypercyclic and Mixing Composition Operators on $H^p$ (`arXiv:2207.05274`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Hypercyclic and mixing composition operators on $H^{p}$*
- **Author(s)**: Zhen Rong
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2207.05274 (`arXiv:2207.05274v2`); arXiv math.FA (2022)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory formalizes Zhen Rong's paper *Hypercyclic and mixing composition operators on $H^p$* (`arXiv:2207.05274v2`, `main.tex`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

For every exponent $1 \le p < \infty$ (`p : ℝ` with `[Fact (1 ≤ p)]`) and every biholomorphic automorphism $\varphi \in \mathrm{Aut}(\mathbb{D})$ (`TauCeti.unitDiscAut`), the main theorem (`compositionOperator_hypercyclic_tfae`, corresponding to **Theorem 1.1**) proves the equivalence of:

1. $C_\varphi$ is hypercyclic on $H^p(\mathbb{D})$ (`Complex.DiskHardySpace p`),
2. $C_\varphi$ is topologically mixing on $H^p(\mathbb{D})$, and
3. $\varphi$ has no fixed point in the open unit disc $\mathbb{D}$ (`Complex.UnitDisc`).

## Section-to-Module Map

| Source Section & Item (`main.tex`) | Lean Module | Key Declarations |
| :--- | :--- | :--- |
| Section 2, Proof of Theorem 1.1 (annihilators & preannihilators) | `FunctionalPrelims.lean` | `annihilator`, `preannihilator`, `annihilator_eq_singleton_zero_iff_dense_span` |
| Section 2, Proof of Theorem 1.1 (reflexivity & weak-star double annihilator) | `FunctionalPrelims.lean` | `reflexive_banach_iff_forall_isClosed_weakStar`, `bipolar_annihilator_eq_weakStarClosure_span`, `dense_of_isClosed_of_annihilator_eq_singleton_zero_via_reflexive` |
| Section 2, Proof of Theorem 1.1 (Kitai's criterion) | `FunctionalPrelims.lean` | `kitai_criterion_mixing` |
| Section 2, Proof of Theorem 1.1 (continuity of point evaluations) | `HardyPrelims.lean` | `pointEvalCLM`, `pointEvalCLM_apply`, `continuous_pointEval` |
| Section 2, Proof of Theorem 1.1 (reflexivity of $H^p$ for $1 < p < \infty$) | `HardyPrelims.lean` | `reflexive_diskHardySpace`, `reflexive_banach_diskHardySpace` |
| Section 2, Proposition 2.1 (radial $L^p$ limits & boundary circle integral) | `HardyPrelims.lean` | `ae_tendsto_radialLimit_diskHardySpace`, `tendsto_radialNorm_diskHardySpace`, `tendsto_intervalIntegral_radialNorm_diskHardySpace`, `tendsto_radialIntegral_rpow_eq_radialLimit`, `tendsto_intervalIntegral_rpow_eq_radialLimit`, `tendsto_radialIntegral_sub_radialLimit_eq_zero`, `tendsto_intervalIntegral_sub_radialLimit_eq_zero`, `norm_rpow_eq_integral_circle_of_continuousOn` |
| Section 2, Proof of Theorem 1.1 (polynomial density & separability) | `HardyPrelims.lean` | `dense_polynomials_diskHardySpace`, `separableSpace_diskHardySpace` |
| Section 2, Proposition 2.2 (Hausdorff--Young for Taylor coefficients) | `HardyPrelims.lean` | `memℓp_taylorCoeff_diskHardySpace` |
| Section 2, Definition 2.3 (classification of linear fractional maps) | `LinearFractionalClassification.lean`, `LinearFractionalOrbits.lean` | `IsParabolicLFT`, `IsEllipticLFT`, `IsHyperbolicLFT`, `IsLoxodromicLFT`, `parabolic_normal_form`, `lft_classification_exhaustive`, `parabolic_orbit_tendsto`, `hyperbolic_orbit_tendsto` |
| Section 2, Proposition 2.4 (classification of $\mathrm{Aut}(\mathbb{D})$) | `DiskAutomorphismRep.lean`, `DiskAutomorphismMultiplier.lean`, `DiskAutomorphismDynamics.lean` | `unitDiscAutMatrix`, `smul_coe_unitDiscAutMatrix`, `unitDiscAut_bijOn_sphere`, `unitDiscAut_classification`, `exists_boundary_fixedPts_and_orbit_limits_of_no_disc_fixedPt`, `exists_nonId_elliptic_unitDiscAut`, `exists_nonId_hyperbolic_unitDiscAut`, `exists_nonId_parabolic_unitDiscAut` |
| Section 2, Claim 1 (density of $X_0(w_0)$ for $1 \le p < \infty$) | `HardyCompositionClaimOne.lean` | `compOpOfUnitDiscAut`, `analyticNhdClosedDiskVanishingAt`, `dense_analyticNhdClosedDiskVanishingAt_of_one_lt`, `dense_analyticNhdClosedDiskVanishingAt` |
| Section 2, Claim 2 (orbital convergence $(C_\varphi)^n f \to 0$ on $X_0(w_0)$) | `MainTheorem.lean` | `tendsto_compOpOfUnitDiscAut_pow_zero_of_mem` |
| Section 1 & Section 2, Theorem 1.1 | `MainTheorem.lean` | `compositionOperator_hypercyclic_tfae`, `compositionOperator_isHypercyclic_iff_no_fixedPt`, `compositionOperator_isTopologicallyMixing_iff_no_fixedPt`, `hyperbolicHalfAut_compOp_isHypercyclic_and_mixing`, `idAut_compOp_not_isHypercyclic` |

## Formalization Notes

None.
