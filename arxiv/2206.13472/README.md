# On the Sample Complexity of Entropic Optimal Transport (`arXiv:2206.13472`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free, under standard Lean axioms Lean 4 (`v4.36.0`, `module` system) formalization of
Philippe Rigollet and Austin J. Stromme, *On the sample complexity of entropic optimal transport*
(`main.tex`, 1,614 lines).

All theorems depend **exclusively** on standard Lean axioms `[propext, Classical.choice, Quot.sound]`
— zero `PaperLib` `megatheorem`s and zero open-conjecture hypotheses are used anywhere in the
formalization.

## Formalization Notes

1. **Proposition `prop:sc_pl` (`main.tex`, lines 1530–1551)**:
   - *Source claim*: Let $C \subset \mathcal{H}$ be a convex subset of a Hilbert space $\mathcal{H}$
     and let $\rho : \mathcal{H} \to \mathbb{R}$ be $\alpha$-strongly convex on $C$. Then
     $\rho(v) - \inf_{\mathcal{H}} \rho \le \frac{1}{2\alpha} \|\nabla \rho(v)\|^2$ for all
     $v \in C$.
   - *Why not holding as written*: Strong convexity of $\rho$ restricted to $C \subsetneq \mathcal{H}$
     only bounds $\rho(w)$ from below for $w \in C$, giving no control over $\rho$ outside $C$. In
     the source proof, the unconstrained minimizer $w = v - \nabla \rho(v) / \alpha$ need not lie
     in $C$, and even when $\rho$ is smooth and bounded below globally on $\mathcal{H}$,
     $\inf_{\mathcal{H}} \rho$ can be strictly smaller than $\inf_C \rho$. Concrete smooth
     counterexample on $\mathcal{H} = \mathbb{R}$: $\rho(x) = x^4 - 6x^3 + 8x^2$ with
     $\rho'(x) = 4x^3 - 18x^2 + 16x$, $C = [0, 1/4]$, $\alpha = 7$, and $v = 0 \in C$. On $C$,
     $\rho''(x) = 12x^2 - 36x + 16 \ge 7$, so $\rho$ is $7$-strongly convex on $C$; globally
     $\rho$ is bounded below ($\rho(x) \ge -10$) and attains $\rho(3) = -9 < 0$, so at $v = 0$
     we have $\rho(0) - \inf_{\mathbb{R}} \rho \ge 9 > 0 = \frac{1}{2\alpha} \|\rho'(0)\|^2$.
   - *Compiling Lean disproof*:
     `Papers.arxiv_2206_13472.not_pl_ineq_sInf_range_of_isStronglyConvexOn` in
     `Papers/arxiv_2206_13472/Optimization.lean`.
   - *Sharp amended theorems*:
     - `Papers.arxiv_2206_13472.pl_ineq_sInf_of_isStronglyConvexOn` (replaces
       $\inf_{\mathcal{H}} \rho$ by $\inf_C \rho = \mathrm{sInf}(\rho '' C)$),
     - `Papers.arxiv_2206_13472.pl_ineq_sInf_range_of_isStronglyConvexOn` (global strong
       convexity $C = \mathrm{Set.univ}$),
     - `Papers.arxiv_2206_13472.pl_ineq_sInf_range_of_le` (retains $\inf_{\mathcal{H}} \rho$
       under `BddBelow (Set.range ρ)` and $\inf_{\mathcal{H}} \rho = \inf_C \rho$).

## Source & Attribution

- **Title**: *On the sample complexity of entropic optimal transport*
- **Author(s)**: Philippe Rigollet, Austin J. Stromme
- **Source**: [https://arxiv.org/abs/2206.13472](https://arxiv.org/abs/2206.13472) (latest arXiv record: [`arXiv:2206.13472v1`](https://arxiv.org/abs/2206.13472v1), 2022-06-27)
- **Copyright**: Copyright © 2022 Philippe Rigollet, Austin J. Stromme (retained by the original author(s) / copyright holder(s) under CC BY 4.0).
- **Source Paper License**: [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/) ([legal code](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The original preprint is provided under CC BY 4.0 subject to its disclaimer of warranties and limitation of liability (Section 5 of [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv-2206.13472.lean` and `Papers/arxiv-2206.13472/**/*.lean`) and accompanying `README.md` is a modified, adapted work generated autonomously by AI from the source preprint: informal definitions, lemmas, and theorems were translated into Lean 4 declarations with machine-checked proofs (and any formalization discrepancies recorded in `## Formalization Notes`). Nothing in this formalization implies endorsement by, or affiliation with, the original authors or copyright holders.

## Reused Layer 1–3 Infrastructure

This formalization builds directly on canonical Layer 1–3 carriers (`Mathlib`, `TauCeti`, and
`PaperLib`) without duplicating general theory:
- `TauCeti.MeasureTheory.OptimalTransport.Entropic.{Basic, Duality}`: entropic optimal transport
  primal/dual problems, KL divergence, and Schrödinger potentials.
- `TauCeti.Analysis.SpecialFunctions.Log.BirkhoffCrossRatio`: Birkhoff projective metric and
  contraction for finite-sample Sinkhorn iterations.
- `TauCeti.Probability.Process.EmpiricalMeasure` and `TauCeti.Probability.Moments.SampleMean`:
  empirical measures and sample-mean moment identities.
- `PaperLib.Probability.Concentration.{BoundedDifferences, VectorBernstein}`: McDiarmid's
  bounded-differences inequality and Hilbert-space vector concentration.
- `Mathlib.Probability.Moments.SubGaussian`: sub-Gaussian MGF and Chernoff bounds.

## Layer 4 Paper Modules (`Papers/arxiv-2206.13472/`)

All 12 submodules are re-exported by the umbrella module
[`Papers/arxiv-2206.13472.lean`](Papers/arxiv_2206_13472/) (`Papers.arxiv_2206_13472`):

| File | Paper Sections / Labels | LOC | Key Declarations |
| --- | --- | ---: | --- |
| `EOTDuality.lean` | Sec. 2, Sec. 5.1, App. B.1 (`thm:entropic_ot_main`, `prop:bded_dual` pop., Eq. (19)) | 994 | `quadCost`, `entropicCost`, `entropicDualObj`, `gibbsDensity`, `existsUnique_optimalCoupling_quadCost`, `isGreatest_entropicDualObj`, `isGreatest_entropicDualObj_memLp_top`, `isOptimal_iff_isCoupling_gibbsDensity`, `isOptimal_iff_isCoupling_gibbsDensity_memLp_top`, `popOptimalCoupling`, `popDualPotentialF`, `popDualPotentialG`, `popDensity`, `popBarycentricMap`, `exp_neg_five_eta_le_popDensity`, `popDensity_le_exp_five_eta`, `popBarycentricMap_isMin_L2` |
| `EmpiricalDual.lean` | Sec. 2.2–2.3, Sec. 5.1, App. B.1 (eqs. (11)–(15), `prop:bded_dual` emp.) | 899 | `empMeasure`, `empPotVecF`, `empPotVecG`, `empDualPotentialF`, `empDualPotentialG`, `empDensity`, `empBarycentricMap`, `empEntropicCost`, `empOptimalCoupling`, `empOptimalCoupling_isOptimal`, `exp_neg_five_eta_le_empDensity`, `empDensity_le_exp_five_eta` |
| `Optimization.lean` | Sec. 2.1, Sec. 5.1, App. B.2 (`lem:emp_dual_sc`, `prop:emp_objective_PL`, `eq:EB`, `prop:sc_pl`) | 868 | `IsStronglyConvexOn`, `IsStronglyConcaveOn`, `pl_ineq_of_isStronglyConvexOn`, `pl_ineq_sInf_of_isStronglyConvexOn`, `not_pl_ineq_sInf_range_of_isStronglyConvexOn`, `empDualObjMat`, `empDualGradNormSqMat`, `empPotBall`, `empDualObjMat_strongly_concave`, `empDualObjMat_pl`, `empDualObjMat_error_bound` |
| `Concentration.lean` | Sec. 4.3, App. A.1 (`lem:bounded_differences`, `lem:u_statistics_trick`) | 769 | `measureReal_norm_average_sq_gt_le`, `one_sub_two_exp_le_measureReal_norm_average_sq_le`, `hasSubgaussianMGF_empiricalProduct_avg`, `measureReal_abs_empiricalProduct_avg_gt_le` |
| `ClassificationMargin.lean` | Sec. 3.2 (Def. 7, excess-risk identity, Audibert–Tsybakov Lem. 3.1) | 692 | `IsMammenTsybakov`, `measureReal_margin_le_all`, `bayesPlugIn`, `abs_sub_half_le_of_bayesPlugIn_ne`, `excessRisk_eq_integral_margin`, `audibert_tsybakov_excess_risk` |
| `StabilityCore.lean` | Sec. 5.1–5.2, App. B.3 (`eq:EB`, `prop:lipschitz`, `lem:emp_dev_gradphi`, `lem:pop_to_emp_norms_expectation`) | 1,193 | `barFStar`, `barGStar`, `empDualGradNormSqStar`, `abs_barFStar_sub_empDualPotentialF_le`, `abs_barGStar_sub_empDualPotentialG_le`, `abs_popDensity_sub_empDensity_le`, `integral_empDualGradNormSqStar_le`, `popToEmpConst`, `integral_integral_empDualPotentialF_sub_barFStar_sq_le`, `integral_integral_empDualPotentialG_sub_barGStar_sq_le` |
| `TailBounds.lean` | App. A.1–A.2, A.4 (`lem:eps_sub_g`, `lem:extended_control` kernel tails) | 884 | `measureReal_empDualGradNormSqMat_gt_le`, `exists_const_empDualGradNormSqMat_tail`, `measureReal_integral_normSq_average_gt_le`, `measureReal_integral_kernelExpG_sq_gt_le`, `measureReal_integral_kernelExpF_sq_gt_le`, `measureReal_integral_empBarycentricStar_sq_gt_le` |
| `SampleComplexityCost.lean` | Sec. 3.1, Sec. 4.2, App. A.3 (`thm:sample_complexity_cost`) | 722 | `entropicCost_bias_nonneg`, `entropicCost_bias_le`, `sampleComplexity_cost_bias`, `sampleComplexity_cost_mse`, `sampleComplexity_cost_tail` |
| `SampleComplexityMap.lean` | Sec. 3.1, Sec. 4.2, App. A.2, A.4 (`lem:extended_control`, `thm:sample_complexity_map`) | 1,294 | `extendedControl_F_tail`, `extendedControl_G_tail`, `sampleComplexity_map_mse`, `sampleComplexity_map_tail`, shared potential & density stability helpers |
| `SampleComplexity.lean` | Sec. 3.1, Sec. 4.2–4.3, App. A.5 (`thm:sample_complexity_density`, `thm:main_conv`) | 652 | `sampleComplexity_density_mse`, `sampleComplexity_density_tail`, `sampleComplexity_coupling_tail` |
| `TransferLearning.lean` | Sec. 3.2, Sec. 5.3 (`thm:sample_complexity_npls`, `eqn:devbdclassif`, `thm:classif`) | 1,486 | `transferJointLaw`, `popTransferReg`, `popTransferReg_isMin_L2`, `empTransferReg`, `empTransferReg_isMin_emp`, `transferRegression_L2_rate`, `measureReal_abs_empTransferReg_sub_popTransferReg_gt_le`, `transferClassification_excessRisk_le` |
| `Witnesses.lean` | Joint non-vacuity witnesses for Theorems 1–7 | 723 | `witnessMu`, `witnessNu`, `witnessKernel`, `isMammenTsybakov_witness`, `witness_thm1_duality_and_empirical`–`witness_thm7_transfer_classification` |
| `Papers/arxiv-2206.13472.lean` | Umbrella re-export | 116 | Re-exports all 12 submodules under `Papers.arxiv_2206_13472` |

## Verification

All modules compile cleanly (`0` `sorry`, `0` warnings) under Lean `v4.36.0` (`module` system),
pass `lake exe runLinter --no-build`, pass
`lake exe module-system PaperLib Papers`, depend exclusively on standard Lean axioms
`[propext, Classical.choice, Quot.sound]` (`lake exe axioms --module 'Papers.arxiv_2206_13472'`),
and pass `standard verification checks`, `standard verification checks`,
