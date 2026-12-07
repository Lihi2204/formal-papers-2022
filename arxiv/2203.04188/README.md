# Extrapolated Proportional-Integral Projected Gradient Method for Conic Optimization

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Yue Yu, Purnanand Elango, Behçet Açıkmeşe, and Ufuk Topcu,
*"Extrapolated Proportional-Integral Projected Gradient Method for Conic Optimization"*
(`arXiv:2203.04188v3`).

## Source & Attribution

- **Title**: *Extrapolated Proportional-Integral Projected Gradient Method for Conic Optimization*
- **Author(s)**: Yue Yu, Purnanand Elango, Behçet Açıkmeşe, Ufuk Topcu
- **Copyright**: Copyright © 2022 Yue Yu, Purnanand Elango, Behçet Açıkmeşe, Ufuk Topcu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2203.04188 (`arXiv:2203.04188v3`); arXiv math.OC (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Scope

All declarations live in `namespace Papers.arxiv_2203_04188`, exported via
`Papers/arxiv_2203_04188.lean`, and every theorem is proved under standard Lean axioms.

Every mathematical definition, assumption, algorithm specification, lemma, remark, theorem,
corollary, and termination-criterion proposition in Sections I–IV and Appendices A–B of
`arXiv:2203.04188v3` is formalized and proved without `sorry`. The numerical benchmark timings,
random sampling experiments, and solver comparisons (OSQP, SCS, ECOS, MOSEK, and the C
implementation of xPIPG in Section IV, Figs. 2–3, and Table I) and the concluding discussion
(Section V) are empirical/descriptive prose and are not formalized as theorems; the oscillating
masses stiffness, continuous-time generator, cost matrix `P`, zero cone `K`, and box-domain
setup (together with Assumption 1 verification, rather than the full discrete-time matrix
exponential and Kronecker-product matrices in Eqs. (16)–(17)) and the exact mathematical
implications of the feasible and infeasible termination criteria (Eqs. (18)–(19)) are formally
proved in `OptimalControlAndWitnesses.lean`.

## Module Map

| Module | Contents |
| --- | --- |
| `Papers/arxiv_2203_04188/Defs.lean` | Conic optimization problem (1), primal/dual infeasibility proofs (2)–(3), matrix-weighted inner products and norms (built on `PaperLib.Analysis.FixedPoint.Defs`), projections, normal/polar cones (built on `PaperLib.Optimization.TrustRegion.ProjectedGradient`), recession cones (built on `TauCeti.Analysis.Convex.Recession.Basic`), support functions, `γ`-averaged operators, Assumption 1, Algorithm 1 (`xPIPG`), block metric matrix `M`, and primal-dual optimality conditions (15). |
| `Papers/arxiv_2203_04188/AveragedOperator.lean` | Minimal-displacement convergence of `M`-averaged operators (Lemma 1), step-size parameterization equivalence (Remark 1), positive definiteness of `M`, and `(ρ / 2)`-averagedness of the `xPIPG` operator `T` (Lemma 2, Appendix A). |
| `Papers/arxiv_2203_04188/InfeasibilityDetection.lean` | Asymptotic projection onto recession cones (Banjac–Lygeros Lemma 3.2), normal-cone distance bounds, asymptotic convergence and infeasibility detection for `xPIPG` (Theorem 1, Appendix B), and primal/dual infeasibility certificate corollaries. |
| `Papers/arxiv_2203_04188/OptimalControlAndWitnesses.lean` | Box constraint set `D = [z_a, z_b]` and normal-cone characterization, feasible termination criterion (18) implying optimality (15), infeasible termination criterion (19) and closed-form box infimum, oscillating masses stiffness/generator/`P`/`K`/box-domain setup and Assumption 1 verification, and concrete 2D non-vacuity witnesses. |
| `Papers/arxiv_2203_04188.lean` | Public umbrella exporting all four modules. |

## Paper-to-Lean Correspondence

| Source Item | File / Line | Lean Declaration (`Papers.arxiv_2203_04188.*`) |
| --- | --- | --- |
| Conic optimization problem (1) | `introduction.tex:4-9` | `conicObjective`, `conicFeasibleSet` |
| Primal infeasibility certificate (2) | `introduction.tex:13-16` | `IsPrimalInfeasibilityProof`, `IsPrimalInfeasible`, `conicFeasibleSet_eq_empty_of_isPrimalInfeasibilityProof` |
| Dual infeasibility certificate (3) | `introduction.tex:17-22` | `IsDualInfeasibilityProof`, `IsDualInfeasible`, `conicObjective_ray_eq_of_isDualInfeasibilityProof` |
| Weighted norm, cones, projection, averaged operator | `preliminary.tex:1-40` | `weightedInner`, `weightedNorm`, `IsConvexCone`, `setDist`, `proj`, `normalCone`, `recessionCone`, `supportFun`, `polarCone`, `IsWeightedAveraged` |
| **Lemma 1** (`lem: min dis`) | `preliminary.tex:42-45` | `exists_minimal_displacement_tendsto` |
| Algorithm 1 (`xPIPG`) & Assumption 1 | `method.tex:5-41` | `BasicAssumption`, `StepSizeCondition`, `xpipgZStep`, `xpipgWStep`, `xpipgState`, `xpipgXi`, `xpipgEta`, `xpipgZ`, `xpipgW`, `xpipgTerminate` |
| **Lemma 2** (`lem: nonexpansive`, Appendix A) | `method.tex:45-54`, `appendix/lem.tex:1-77` | `blockMetricMatrix`, `posDef_blockMetricMatrix`, `xpipg_isWeightedAveraged` |
| **Remark 1** (`rem: alpha beta`, Eq. (11)) | `method.tex:60-65` | `stepSize_iff_exists_omega` |
| **Theorem 1** (`thm: inf detect`, Appendix B) | `method.tex:69-89`, `appendix/thm.tex:1-155` | `asymptotic_proj_recession_decomp`, `xpipg_infeasibility_detection`, `isPrimalInfeasibilityProof_of_xpipg_wBar_ne_zero`, `isDualInfeasibilityProof_of_xpipg_zBar_ne_zero` |
| Optimality conditions (15) | `method.tex:96-98` | `IsPrimalDualOptimal` |
| Oscillating masses stiffness/generator/`P`/`K`/box-domain setup (16)–(17) | `numerical/numerical.tex:6-48` | `tridiagLaplacian`, `oscillatingMassesGenerator`, `oscillatingMassesP`, `oscillatingMassesK`, `basicAssumption_oscillatingMasses` |
| Feasible termination (18) → optimality (15) | `numerical/numerical.tex:59-65` | `FeasibleTerminationCondition`, `isPrimalDualOptimal_of_feasibleTerminationCondition_zero` |
| Infeasible termination (19) & closed-form box inf | `numerical/numerical.tex:66-70` | `InfeasibleTerminationCondition`, `csInf_boxSet_inner_eq_boxInfValue`, `isPrimalInfeasibilityProof_of_infeasibleTerminationCondition_zero` |
| Non-vacuity witnesses (`n = m = 2`) | — | `exists_2d_xpipg_witness`, `exists_2d_primalDualOptimal_witness`, `exists_2d_primalInfeasible_witness`, `exists_2d_dualInfeasible_witness` |

## Formalization Notes

- **Remark 1 non-degeneracy side-condition (`stepSize_iff_exists_omega`)**: The formalized step-size equivalence for Eq. (11) includes the explicit non-degeneracy side-condition `P ≠ 0 ∨ H ≠ 0`. This ensures that the denominator `√(‖P‖² + 4 ω ‖H‖²) + ‖P‖` is strictly positive and avoids division by zero in the degenerate case `P = 0` and `H = 0`.
- **Feasible termination iterate invariant (`isPrimalDualOptimal_of_feasibleTerminationCondition_zero`)**: The theorem deducing the primal-dual optimality conditions (15) from the feasible termination criterion (18) at `ε_fea = 0` explicitly takes the Algorithm 1 iterate invariant `z ∈ boxSet z_a z_b`, which is maintained by projection onto the box constraint set `D = [z_a, z_b]`.
- **Standing nonemptiness assumptions (`BasicAssumption`)**: The `BasicAssumption` structure bundles the Section II standing nonemptiness assumptions for `D` and `K` together with Assumption 1 (symmetry and positive semidefiniteness of `P`, closedness and convexity of `D`, and closedness and convexity of the cone `K`).
