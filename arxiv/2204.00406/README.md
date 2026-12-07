# Formalization of `arXiv:2204.00406v3`

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Title:** A Semismooth Newton Stochastic Proximal Point Algorithm with Variance Reduction
- **Authors:** Andre Milzarek, Fabian Schaipp, Michael Ulbrich
- **Publication / E-print:** *SIAM Journal on Optimization* (2024), [`arXiv:2204.00406v3`](https://arxiv.org/abs/2204.00406), DOI [`10.1137/22m1488181`](https://doi.org/10.1137/22m1488181)
- **Root Module:** [`Papers/arxiv_2204_00406.lean`](Papers/arxiv_2204_00406/) (`namespace Papers.arxiv_2204_00406`)

## Source & Attribution

- **Original Work:** *A Semismooth Newton Stochastic Proximal Point Algorithm with Variance Reduction* by Andre Milzarek, Fabian Schaipp, and Michael Ulbrich (`arXiv:2204.00406v3`, <https://arxiv.org/abs/2204.00406>, DOI: <https://doi.org/10.1137/22m1488181>).
- **Original Copyright & License:** Original paper copyright (c) 2024 the author(s), licensed under the Creative Commons Attribution 4.0 International License (**CC BY 4.0**, <https://creativecommons.org/licenses/by/4.0/>; full legal code at <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Disclaimer of Warranties (CC BY 4.0 §5):** The original work and this adapted formalization are provided without warranties of any kind (as-is, without express, implied, statutory, or other warranties; see <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Adaptation & Non-Endorsement:** This directory contains an AI-generated Lean 4 formalization adapting the definitions, theorems, proofs, and analytical models of the paper into machine-checked Lean 4 code. No endorsement by the original authors or publisher is implied.

## Module Structure

| Module | Scope |
| --- | --- |
| `PaperLib.Optimization.FirstOrder.OrderSemismooth` | Paper-independent `ν`-order semismoothness (`Optimization.IsOrderSemismoothWrtAt`), heterogeneous `PiLp 2` block-diagonal operators (`Optimization.depBlockDiagCLM`), local inexact semismooth Newton step bounds (`Optimization.ssn_local_step_littleO`, `Optimization.ssn_local_step_order_bound`, `Optimization.ssn_local_step_order`), and rectified-power sharpness witnesses. |
| `Papers.arxiv_2204_00406.ProximalAndConjugate` | Section 2 weighted-metric Moreau envelopes (`moreauEnvMetric`), variable-metric proximal maps (`proxMetric`), nonexpansiveness (`lipschitzWith_proxMetric_one`), Moreau envelope gradients (`hasGradientAt_moreauEnvMetric_one_one`, `hasGradientAt_moreauEnvMetric_scaleEReal`), and three-point inequalities (`three_point_proximalMap_sub_le`). |
| `Papers.arxiv_2204_00406.NaturalResidualAndConjugate` | Proposition 2.2 (`fenchelConjugate_prop_strongly_convex`), natural residual `F_nat^α` (`naturalResidual`, `fNat`, `norm_naturalResidual_mono`, `div_norm_naturalResidual_anti`), Proposition 4.1 (`clarkeJacobian_proximalMap_isSymm_and_posSemidef`), and Lemma A.1 (`conjugateDeriv_c2`). |
| `Papers.arxiv_2204_00406.Defs` | Problem (1.1) (`CompositeProblem`, `psiObj`, `psiObjReal`), `hatFI`, Assumptions `(A1)–(A5)` and `(Ã3), (Ã5)` (`MainAssumptions`, `ConjugateAssumptions`, `OrderConjugateAssumptions`), `unifPosDef_of_main`, Definition 3.4 (`IsAdmissibleSampling`), constants `aBar`, `lBar`, `mBar`, `fullM`, and Algorithm 3.1 (`SNSPPParams`, `snsppUpdate`, `snsppOuterOptionI`, `snsppOuterOptionII`). |
| `Papers.arxiv_2204_00406.AuxiliaryVariance` | Nonlinear system equivalence (`snsppUpdate_exact_iff`), with- and without-replacement admissible samplings (`uniformWithReplacementSampling`, `uniformWithoutReplacementSampling`), Lemma A.2 (`avg_norm_compGradDiff_sq_le_lipschitz`, `avg_norm_compGradDiff_sq_le_convex`, `condExp_norm_compGradDiff_sq_le_convex`), Lemma A.3 (`integral_norm_vrGrad_sub_sq_withReplacement_le`, `integral_norm_vrGrad_sub_sq_withoutReplacement_le`), and Corollary A.4 (`condExp_norm_vrGrad_sub_sq_cor_c1_lipschitz`, `condExp_norm_vrGrad_sub_sq_cor_c1_convex`). |
| `Papers.arxiv_2204_00406.SubproblemObjective` | Dual subproblem domain `domainD`, primal recovery `subprobZ`, residual operator `subprobV`, surrogate generalized differential `hatSurrogateJac`, coercivity (`hatSurrogateJac_coercive`), Proposition 4.2 semismoothness and order semismoothness (`subprobV_isSemismoothWrtAt`, `subprobV_isOrderSemismoothWrtAt`), and Proposition 4.3 dual merit objective `subprobUEreal` / `subprobU` (`hasGradientAt_subprobU`, `existsUnique_minimizer_subprobUEreal`). |
| `Papers.arxiv_2204_00406.SubproblemInexactness` | Proposition 5.1 subproblem termination-to-iterate error bound (`norm_sub_minimizer_le_of_norm_subprobV_le`, `inexactness_bound_prop`, `isInexactSNSSPStep_of_norm_subprobV_le`, `norm_snsppUpdate_sub_exact_le`). |
| `Papers.arxiv_2204_00406.SubproblemNewton` | Algorithm 4.1 Armijo line search (`subprobArmijoExp`, `exists_subprobArmijo`, `exists_iter_norm_subprobV_le`) and Theorem 4.4 Q-superlinear and order-`(1 + min τ ν)` subproblem Newton convergence (`ssn_subprob_convergence`, `ssn_subprob_order_convergence`, `ssn_subprob_convergence_univ`). |
| `Papers.arxiv_2204_00406.StochasticProcess` | Adapted filtered probability space process `SNSPPProcess`, deterministic proximal reference step `detProxUpdate`, `L²` integrability propagation (`SNSPPProcess.memLp_of_detTol`, `SNSPPProcess.memLp_of_relTol`), and Section 6 Lipschitz/metric constants (`fFullLip`, `sampledLip`). |
| `Papers.arxiv_2204_00406.WeaklyConvexDescent` | Appendix B single-step Young descent (`weaklyConvexOneStepRaw_le`, `weaklyConvexOneStepYoung_le`) and single-epoch expected descent lemma (`epoch_expected_descent`). |
| `Papers.arxiv_2204_00406.WeaklyConvexConvergence` | Theorem 6.1 almost sure and `L¹`/`L²` convergence (`weaklyConvex_snspp_convergence`, `weaklyConvex_snspp_convergence_of_le_hatAlpha`) and Corollary 6.2 non-asymptotic complexity rate (`weaklyConvex_snspp_rate`). |
| `Papers.arxiv_2204_00406.StronglyConvexStep` | Appendix C single-step primal recursion (`strongConvex_snspp_step_pointwise_general`, `strongConvex_snspp_step_pointwise_le`), zero-mean stochastic step error (`condExp_stochStepErr_ae_eq_zero`), and variance bounds (`integral_vrGrad_norm_sq_lipschitz_le`, `integral_vrGrad_norm_sq_convex_le`). |
| `Papers.arxiv_2204_00406.StronglyConvexObjectiveConvergence` | Theorem 6.3 Q-linear expected objective gap convergence (`stronglyConvex_snspp_obj_convergence`), epoch contractions (`stronglyConvex_snspp_obj_epoch_explicit_le`), and Remark C.1 (`stronglyConvex_snspp_obj_epoch_le_of_phi_strongConvex`). |
| `Papers.arxiv_2204_00406.StronglyConvexConvergence` | Theorem 6.4 Q-linear expected squared iterate distance convergence (`stronglyConvex_snspp_iterate_convergence`, `stronglyConvex_snspp_optionI_epoch_le`). |
| `Papers.arxiv_2204_00406.ModelsAndCounterexamples` | Section 7.2 `ℓ₁`-logistic regression (`logisticLoss`, `logisticRegressionProblem`, `logisticRegression_assumptions`), Section 7.3 Student-t regression (`studentTLoss`, `studentTRegressionProblem`, `studentTRegression_assumptions`), non-degeneracy witness `exists_nondegenerate_snspp_assumptions`, and counterexample/step-bound checks (`logisticLoss_fenchelConjugate_literal_false`, `exists_ssn_residual_without_galerkin_ascent`, `appendixB_nu3_le_zero_of_step_bound`). |
| `Papers.arxiv_2204_00406.WitnessesAndNewtonCounterexamples` | Canonical product process constructor `mkExactSNSPPProcess`, unconditional joint witnesses for Sections 4–6 (`exists_nondegenerate_weaklyConvex_witness`, `exists_nondegenerate_stronglyConvex_witness`, `exists_nondegenerate_ssn_subprob_witness`), and in-problem subproblem ascent counterexample `exists_compositeProblem_ssn_residual_ascent`. |
| `Papers.arxiv_2204_00406.NewtonBoundaryCounterexample` | Boundary-trap composite model `boundaryTrapProblem` (`𝒟 = B(0, 1)`) and theorem `exists_compositeProblem_ssn_boundary_trap_without_sublevel` showing necessity of sublevel containment in Theorem 4.4. |

## Statement Mapping (Source-to-Lean)

All citations below refer to `spp_article.tex` (`arXiv:2204.00406v3`):

| Source Item | Location | Lean 4 Declaration(s) |
| --- | --- | --- |
| Problem (1.1) (`prob:deterministic`) | `spp_article.tex:62-68` | `CompositeProblem`, `fFull`, `gradFFull`, `psiObj`, `psiObjReal` |
| Definition 2.1 (`def:prox`, `eqn:defn_prox`, `eqn:defn_moreau`) | `spp_article.tex:115-129` | `moreauEnvMetric`, `proxMetric`, `lipschitzWith_proxMetric_one`, `hasGradientAt_moreauEnvMetric_one_one`, `hasGradientAt_moreauEnvMetric_scaleEReal`, `three_point_proximalMap_sub_le` |
| Proposition 2.2 (`prop:strongly_convex_lipschitz`) | `spp_article.tex:155-163` | `fenchelConjugate_prop_strongly_convex` |
| Definition 2.3 (Semismoothness & Order `ν`) | `spp_article.tex:168-180` | `Optimization.IsSemismoothWrtAt`, `Optimization.IsOrderSemismoothWrtAt` |
| Assumption 3.1 (`asum:main`, `(A1)–(A3)`) | `spp_article.tex:195-201` | `MainAssumptions`, `hatFI`, `muStar`, `hatFI_fenchelConjugate_stronglyConvex` |
| Assumption 3.2 (`asum:conjugate`, `(A4)–(A5)`) | `spp_article.tex:205-218` | `ConjugateAssumptions`, `effDomConj`, `intDomConj`, `unifPosDef_of_main` |
| Assumption 3.3 (`asum:semismooth_alternative`, `(Ã3), (Ã5)`) | `spp_article.tex:221-227` | `OrderConjugateAssumptions` |
| Definition 3.4 (`def:admissible_sampling`) | `spp_article.tex:310-321` | `IsAdmissibleSampling`, `sampledF`, `sampledGradF`, `admissible_sampledF_expectation`, `admissible_sampledGradF_expectation` |
| Algorithm 3.1 (`alg:snspp`) & Remark 3.5 | `spp_article.tex:325-357` | `SNSPPOption`, `SNSPPParams`, `vrShift`, `hatVShift`, `snsppUpdate`, `snsppOuterOptionI`, `snsppOuterOptionII`, `SNSPPProcess`, `mkExactSNSPPProcess` |
| Proposition 4.1 (`prop:prox_phi_semidef`) | `spp_article.tex:397-400` | `clarkeJacobian_proximalMap_isSymm_and_posSemidef` |
| Proposition 4.2 (Subproblem Semismoothness) | `spp_article.tex:402-407` | `subprobV_isSemismoothWrtAt`, `subprobV_isOrderSemismoothWrtAt` |
| Proposition 4.3 (`prop:derive_U`) | `spp_article.tex:409-433` | `subprobUEreal`, `subprobU`, `subprobUEreal_isStrongConvexEReal`, `hasGradientAt_subprobU`, `existsUnique_minimizer_subprobUEreal` |
| Algorithm 4.1 (`alg:semismooth_newton`) | `spp_article.tex:436-462` | `subprobArmijoExp`, `exists_subprobArmijo`, `exists_iter_norm_subprobV_le` |
| Theorem 4.4 (`thm:ssn_convergence`) | `spp_article.tex:464-497` | `ssn_subprob_convergence`, `ssn_subprob_order_convergence`, `ssn_subprob_convergence_univ` |
| Proposition 5.1 (`prop:inexactness_bound`) | `spp_article.tex:515-534` | `inexactness_bound_prop`, `isInexactSNSSPStep_of_norm_subprobV_le`, `norm_snsppUpdate_sub_exact_le` |
| Equation (6.1) (`eqn:definition_of_constants`) | `spp_article.tex:539-546` | `aBar`, `lBar`, `mBar`, `fullM`, `hasLipschitzGrad_fFull`, `hasLipschitzGrad_sampledF` |
| Appendix B Epoch Descent (`eqn:for_complexity_cor`) | `spp_article.tex:1238-1280` | `weaklyConvexOneStepRaw_le`, `weaklyConvexOneStepYoung_le`, `epoch_expected_descent` |
| Theorem 6.1 (`thm:general_case`) | `spp_article.tex:553-570` | `weaklyConvex_snspp_convergence`, `weaklyConvex_snspp_convergence_of_le_hatAlpha` |
| Corollary 6.2 (`cor:general_case_rate`) | `spp_article.tex:572-585` | `weaklyConvex_snspp_rate` |
| Theorem 6.3 (`thm:str_convex_case_obj`) | `spp_article.tex:608-623` | `stronglyConvex_snspp_obj_convergence`, `stronglyConvex_snspp_obj_epoch_explicit_le` |
| Theorem 6.4 (`thm:str_convex_case`) | `spp_article.tex:626-640` | `stronglyConvex_snspp_iterate_convergence`, `stronglyConvex_snspp_optionI_epoch_le` |
| Section 7.2 (`ℓ₁`-Logistic Regression) | `spp_article.tex:660-684` | `logisticLoss`, `logisticLossConjReal`, `l1NormEReal`, `logisticRegressionProblem`, `logisticRegression_assumptions` |
| Section 7.3 (Sparse Student-t Regression) | `spp_article.tex:762-799` | `studentTLoss`, `isWeaklyConvex_studentTLoss`, `studentTHat_conjugate_c2`, `studentTRegressionProblem`, `studentTRegression_assumptions` |
| Lemma A.1 (`lem:conjugate_deriv`) | `spp_article.tex:915-938` | `conjugateDeriv_c2` |
| Lemma A.2 (`lem:bound_zeta_i`) | `spp_article.tex:946-965` | `avg_norm_compGradDiff_sq_le_lipschitz`, `avg_norm_compGradDiff_sq_le_convex`, `condExp_norm_compGradDiff_sq_le_convex` |
| Lemma A.3 (`lem:variance_replacement`) | `spp_article.tex:967-996` | `integral_norm_vrGrad_sub_sq_withReplacement_le`, `integral_norm_vrGrad_sub_sq_withoutReplacement_le` |
| Corollary A.4 (`cor:c1`) | `spp_article.tex:1000-1007` | `condExp_norm_vrGrad_sub_sq_cor_c1_lipschitz`, `condExp_norm_vrGrad_sub_sq_cor_c1_convex` |
| Remark C.1 | `spp_article.tex:1538-1540` | `stronglyConvex_snspp_obj_epoch_le_of_phi_strongConvex` |

## Non-Degeneracy Witnesses

To confirm joint satisfiability of all standing and convergence hypotheses across non-trivial problems (`A_0 ≠ 0`, `A_1 ≠ 0`, `x^0 ≠ 0`, `hatXi ≠ 0`), the formalization provides unconditional joint witness theorems:

- `Papers.arxiv_2204_00406.exists_nondegenerate_snspp_assumptions` (`ModelsAndCounterexamples.lean`)
- `Papers.arxiv_2204_00406.exists_nondegenerate_weaklyConvex_witness` (`WitnessesAndNewtonCounterexamples.lean`)
- `Papers.arxiv_2204_00406.exists_nondegenerate_stronglyConvex_witness` (`WitnessesAndNewtonCounterexamples.lean`)
- `Papers.arxiv_2204_00406.exists_nondegenerate_ssn_subprob_witness` (`WitnessesAndNewtonCounterexamples.lean`)

## Formalization Notes

1. **Semismooth Newton Line-Search Descent & Sublevel Containment (Algorithm 4.1, Theorem 4.4, `spp_article.tex:443-497`)**:
   - *CG Galerkin orthogonality*: The regularized linear residual condition `‖(W_j + η_j I) d^j + 𝒱(ξ^j)‖ ≤ min{η, ‖𝒱(ξ^j)‖^{1+τ}}` in Algorithm 4.1 does not by itself force `⟪𝒱(ξ^j), d^j⟫ < 0` when `W_j` is ill-conditioned; the convergence proof (`spp_article.tex:474-497`) relies on conjugate gradient Galerkin orthogonality `⟪(W_j + η_j I) d^j + 𝒱(ξ^j), d^j⟫ ≤ 0` (citing Zhao, Sun & Toh 2010, Proposition 3.3). This is demonstrated operator-theoretically in `exists_ssn_residual_without_galerkin_ascent` (`ModelsAndCounterexamples.lean`) and on an explicit `CompositeProblem 2 1 (fun _ ↦ 1)` instance in `exists_compositeProblem_ssn_residual_ascent` and `subprobArmijo_fails_of_inner_pos` (`WitnessesAndNewtonCounterexamples.lean`). The formalized theorems `ssn_subprob_convergence`, `exists_iter_norm_subprobV_le`, and `ssn_subprob_order_convergence` (`SubproblemNewton.lean`) make the Galerkin orthogonality hypothesis explicit.
   - *Sublevel containment inside `𝒟`*: When the open interior conjugate domain `𝒟` (`domainD`) is a proper subset of `ℝ^{m_S}`, uniform local Lipschitz continuity of `∇ 𝒰` and upper semicontinuity of `∂̂ 𝒱` along the iterates (`spp_article.tex:493-496`) require the initial sublevel set `{ζ | 𝒰(ζ) ≤ 𝒰(ξ^0)}` to remain inside `𝒟`. On `boundaryTrapProblem` (`N = 1, n = 1, b = 1`, `f_0(w) = √(1 + ‖w - (-3, 0)‖²)`, `A_0 = 0`, `φ ≡ 0`, so `𝒟 = B(0, 1)`), `exists_compositeProblem_ssn_boundary_trap_without_sublevel` (`NewtonBoundaryCounterexample.lean`) exhibits an exact regularized Newton sequence (`r^j = 0`, Galerkin equality `0 ≤ 0`, `τ₁ = τ₂ = 1/2 ∈ (0, 1)`) with Armijo backtracking whose iterates stay in `B(0, 1)` while `‖𝒱(ξ^j)‖ → +∞` and `ξ^j` approaches the boundary `‖ζ‖ = 1` outside `𝒟`. The repaired statements `ssn_subprob_convergence` and `ssn_subprob_order_convergence` include `{ζ | 𝒰(ζ) ≤ 𝒰(ξ^0)} ⊆ 𝒟`, and `ssn_subprob_convergence_univ` establishes the unconstrained statement when `𝒟 = ℝ^{m_S}`.
2. **Logistic Loss Fenchel Conjugate Boundary Values (Section 7.2, Eq. (7.1), `spp_article.tex:671-676`)**:
   - Equation (7.1) writes `f_log*(z) = -z log(-z) + (1 + z) log(1 + z)` for `z ∈ (-1, 0)` and `+∞` otherwise. At the boundary points `z = 0` and `z = -1`, the Fenchel conjugate takes the finite value `0` (`fenchelConjugate_logisticLoss_zero`, `fenchelConjugate_logisticLoss_neg_one`, and `logisticLoss_fenchelConjugate_literal_false` in `ModelsAndCounterexamples.lean`), while equaling `+∞` outside `[-1, 0]` (`fenchelConjugate_logisticLoss_eq_top_of_not_mem_Icc`).
3. **Explicit Positivity, Domain, and Edge-Case Conditions**:
   - *Subproblem dual equation (`spp_article.tex:293-297`)*: Subgradient reciprocity under `(A1)` yields `y = ∇ f̂_i(z) ↔ z ∈ ∂ f̂_i*(y)` (`snsppUpdate_subdifferential_exact_iff`); replacing `∂ f̂_i*` with `∇ f̂_i*` uses `(A4)` on `𝒟_i` (`snsppUpdate_exact_iff`) or global strong convexity (`snsppUpdate_exact_iff_of_strongConvex`).
   - *Subproblem merit gradient (Proposition 4.3, `spp_article.tex:411`)*: The statement writes `x, d ∈ ℝ^n` where the formula uses `x, v ∈ ℝ^n` (matching line 364) and assumes `0 < b` (`hasGradientAt_subprobU`, `existsUnique_minimizer_subprobUEreal`).
   - *Sampling without replacement (Lemma A.3, Corollary A.4, `spp_article.tex:967-1007`)*: The variance factor `(N - b) / (N - 1)` assumes `2 ≤ N`; for `N = b = 1`, the without-replacement estimator equals `gradFFull` with zero variance (`integral_norm_vrGrad_sub_sq_withoutReplacement_eq_zero_of_one`).
   - *Soft-thresholding threshold (Section 7.2, `spp_article.tex:683`)*: Section 7.2 writes `prox_{λ ‖·‖₁}` (for `α = 1`) with threshold `|x_i| > λ`, whereas for general step size `α > 0` the proximal operator `prox_{α λ ‖·‖₁}(x)` uses threshold `α λ` (`proximalMap_l1NormEReal`, `softThresholdDiagCLM_mem_clarkeJacobian`).
   - *Appendix B & C step-size guards (`spp_article.tex:1251, 1259`, Theorem 6.4)*: In Appendix B (`spp_article.tex:1251`), nonnegativity of `ν_3` (`appendixB_nu3_le_zero_of_step_bound`) uses `0 < m`, `0 < b`, and `0 < L̄`; in Theorem 6.4 (`spp_article.tex:626-640`), the step-size bound `α ≤ (L + √(2 / b) m L̄)⁻¹` is written multiplicatively as `α (L + √(2 / b) m L̄) ≤ 1` (`stronglyConvex_snspp_iterate_convergence`, `stronglyConvex_snspp_optionI_epoch_le`) to cover `L̄ = 0`.
   - *Empirical benchmarks (Section 7, `spp_article.tex:709-814`)*: The Section 7 numerical plots evaluate empirical runtime/objective trajectories on benchmark datasets (`mnist`, `gisette`, `sido`, synthetic Student-t) and contain no mathematical claims; the underlying optimization models and assumption verifications are formalized in `ModelsAndCounterexamples.lean`.
