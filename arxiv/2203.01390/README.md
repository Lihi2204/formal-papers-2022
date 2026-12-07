# Formalizing Elements of Probabilistic Mechanics (`arXiv:2203.01390v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free Lean 4 (`v4.36.0`) formalization of Farida Kachapova and Ilias
Kachapov, *Formalizing Elements of Probabilistic Mechanics* (`arXiv:2203.01390v1`,
`Ilias12.tex`).

## Source & Attribution

- **Title**: Formalizing Elements of Probabilistic Mechanics
- **Authors**: Farida Kachapova, Ilias Kachapov
- **Copyright**: Copyright © 2022 Farida Kachapova and Ilias Kachapov (retained under the Creative
  Commons Attribution 4.0 International License)
- **Source**: <https://arxiv.org/abs/2203.01390> (`arXiv:2203.01390v1`, 2022-03-02)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`),
  <https://creativecommons.org/licenses/by/4.0/> (legal code:
  <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: The source preprint and this adapted formalization are provided
  as-is, without warranties of any kind (see Section 5 of CC BY 4.0,
  <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation Notice**: These Lean 4 modules, and `README.md` are
  an AI-generated formalization adapted from the source preprint (mathematical definitions,
  statements, and proofs translated and formalized in Lean 4). No endorsement by or affiliation
  with the original authors or copyright holders is implied.

## Formalization Scope and Module Structure

- Umbrella module: [`Papers/arxiv_2203_01390.lean`](Papers/arxiv_2203_01390/)
  (`'Papers.arxiv_2203_01390'`, declarations in `namespace Papers.arxiv_2203_01390`).
- Trajectory sample space `ℕ → Fin 7` and 3-dimensional lattice states in
  `EuclideanSpace ℝ (Fin 3)`, building on Mathlib's `Measure.infinitePi`, `ProbabilityTheory.variance`,
  and `TauCeti`'s coordinate independence for infinite product measures alongside symbolic word
  cylinder foundations in `PaperLib.MeasureTheory.Constructions.Basic`.

| Module | Source section (`Ilias12.tex`) | Key Lean declarations |
|:--- |:--- |:--- |
| [`Defs.lean`](Papers/arxiv_2203_01390/Defs.lean) | Sections 2.1, 2.2.1 (lines 108–289) | `hyperplane`, `hyperplaneSet`, `eventAlgebra`, `eventSigma`, `eventSigma_eq_pi`, `plane`, `IsPlane`, `planeLength`, `planeCode`, `inter_eq_empty_or_isPlane_of_isPlane`, `eq_empty_or_exists_pairwise_disjoint_iUnion_plane_of_mem_eventAlgebra` |
| [`ProbabilitySpace.lean`](Papers/arxiv_2203_01390/ProbabilitySpace.lean) | Sections 2.2.2, 2.2.3 (lines 291–515) | `planeWeight`, `planePremeasure`, `stepPMF`, `trajProbMeasure`, `planePremeasure_eq_sum_of_iUnion`, `sum_planePremeasure_eq_of_iUnion_eq`, `premeasure`, `premeasure_iInter_hyperplane`, `trajProbMeasure_eq_premeasure`, `eq_trajProbMeasure_of_eq_premeasure`, `trajProbMeasure_iInter_hyperplane` |
| [`RandomWalk.lean`](Papers/arxiv_2203_01390/RandomWalk.lean) | Section 3 (lines 517–703) | `traceVar`, `traceVar_eq_integral_inner`, `traceVar_sum_of_iIndepFun`, `stdBasis3`, `posDir`, `negDir`, `lattice`, `stepVec`, `traceVar_le_sq_of_mem_range_stepVec`, `stepRV`, `particleWalk`, `trajProbMeasure_real_stepRV_eq`, `iIndepFun_stepRV`, `traceVar_particleWalk_le`, `velocity`, `acceleration`, `velocity_eq_c_smul` |
| [`NewtonFirstLaw.lean`](Papers/arxiv_2203_01390/NewtonFirstLaw.lean) | Section 4 (lines 705–781) | `StepProbConstantOn`, `NetDriftConstantOn`, `netDriftConstantOn_of_stepProbConstantOn`, `velocity_eq_of_netDriftConstantOn`, `integral_particleWalk_eq_of_netDriftConstantOn`, `traceVar_particleWalk_le_div`, `tendsto_traceVar_particleWalk_zero`, `newton_first_law`, `nonVacuity_newtonFirstLaw` |
| [`NewtonSecondLaw.lean`](Papers/arxiv_2203_01390/NewtonSecondLaw.lean) | Section 5 (lines 783–935) | `integral_particleWalk_recurrence`, `resultantForce`, `ProbIncrementPropToForce`, `resultantForce_eq_mass_smul_acceleration`, `newton_second_law`, `netDrift_eq_linear_of_const_force`, `parabolic_motion_of_const_force`, `nonVacuity_newtonSecondLaw` |

## Verification Commands

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2203_01390'
lake exe axioms --module 'Papers.arxiv_2203_01390'
```
