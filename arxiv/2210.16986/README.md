# A Practical Distributed ADMM Solver for Billion-Scale Generalized Assignment Problems

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of the mathematical formulations, derivations, algorithmic
reductions, and convexity proofs in Jun Zhou, Feng Qi, Zhigang Hua, Daohong Jian, Ziqi Liu, Hua Wu,
Xingwen Zhang, and Shuang Yang, *"A Practical Distributed ADMM Solver for Billion-Scale
Generalized Assignment Problems"* (`arXiv:2210.16986`, CIKM '22).

All mathematical results are proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms or megatheorems.
Empirical benchmark tables and production plots (Sections 4.2–4.5 and Section 5.2) are experimental
evaluations outside the theorem-proving scope; all mathematical formulations, algebraic reductions,
duality theorems, and convexity analyses across Sections 1.1, 2.1, 3.1–3.4, 4.1, and 5.1 are
formalized in full, including four clarified statement discrepancies documented with compiling
counterexamples and sharp repairs under `## Formalization Notes`.

## Source & Attribution

- **Title**: *A Practical Distributed ADMM Solver for Billion-Scale Generalized Assignment Problems*
- **Author(s)**: Jun Zhou, Feng Qi, Zhigang Hua, Daohong Jian, Ziqi Liu, Hua Wu, Xingwen Zhang, Shuang Yang
- **Copyright**: Copyright © 2022 the author(s) (original paper carries `\copyrightyear{2022}`)
- **Source**: https://arxiv.org/abs/2210.16986 (`arXiv:2210.16986v1`, DOI: `10.1145/3511808.3557148`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

| Module | Paper Coverage | Key Contents |
| :--- | :--- | :--- |
| `Papers/arxiv_2210_16986/Defs.lean` | §§1.1, 2.1, 3, 3.1 | `GeneralizedAssignmentProblem`, `StandardGAP`, `nonposIndicator` (`Φ`), `entryIndicator` (`Ψ`), `augmentedLagrangian`, `ADMMState`, `MergedConstraints` |
| `Papers/arxiv_2210_16986/FormulationAndADMM.lean` | §§2.1, 3, 3.1 | GAP embedding, slack-indicator equivalence, Step 1 merging, Step 2 unique closed-form `ξ` update, Step 3–4 complementary slackness |
| `Papers/arxiv_2210_16986/BregmanDecomposition.lean` | §3.2 | Matrix Bregman divergence (`bregmanDiv` + `TauCeti` Frobenius inner product), `HasGradientAt` for `Ω₂`, exact `ADMMS1c` ↔ `ADMMS1z` ↔ `ADMMS1y` decomposition, `Ω₂` convexity criterion + Note 1 counterexample |
| `Papers/arxiv_2210_16986/SimplexQP.lean` | §3.3 | Partial Lagrangian, dual objective (`ADMMS1j`), differentiability & concavity, KKT strong duality, piecewise-quadratic reduction (`ADMMS1k`–`ADMMS1m`), exact sorted-breakpoint solver (`≤ \|J\|` intervals) + Note 2 counterexample |
| `Papers/arxiv_2210_16986/ObjectivesAndRounding.lean` | §§3.4, 4.1, 5.1 | Quadratic & logarithmic objectives and `Ω₁` convexity (with Note 3 & Note 4 counterexamples), unbiased `PMF` simplex rounding, marketing PSI via `InformationTheory.klFun` |
| `Papers/arxiv_2210_16986/MainTheorem.lean` | §§3.2–5.1 | End-to-end exactness of parallel `solveSimplexQP` Step 1 update, total Bregman generator convexity, joint non-vacuity witness |
| `Papers/arxiv_2210_16986.lean` | Umbrella | Re-exports all six submodules |

## Upstream Libraries Reused

- **Mathlib**: `Matrix`, `Matrix.hadamard`, `ConvexOn`, `ConcaveOn`, `IsMinOn`, `IsMaxOn`, `EReal`, `HasDerivAt`, `HasGradientAt`, `PMF.ofFintype`, `InformationTheory.klFun`, `Finset.sort`, `sq_sum_le_card_mul_sum_sq`, `strictConcaveOn_log_Ioi`, `Real.strictConvexOn_mul_log`.
- **TauCeti**: `TauCeti.Analysis.Matrix.Frobenius` (`Matrix.frobeniusInnerProductSpace`, `Matrix.frobenius_real_inner_eq_sum_mul`, `Matrix.frobenius_inner_eq_trace_conjTranspose_mul`, `Matrix.frobenius_inner_smul_left`).
- **CslibFrontier**: `CslibFrontier.MachineLearning.OnlineLearning.OnlineMirrorDescent` (`Cslib.MachineLearning.OnlineLearning.OCO.bregmanDiv`) and `CslibFrontier.Foundations.Analysis.Convex.FirstOrder` (`ConvexOn.add_inner_le_of_hasGradientAt`).

## Formalized Results

- **GAP as a special case (Section 2.1, `main.tex:246–267`)**: `StandardGAP.toGeneralized`, `StandardGAP.toGeneralized_feasible_iff`, `StandardGAP.toGeneralized_obj_convex`, `StandardGAP.toGeneralized_localConstr_convex`.
- **Slack-indicator reformulation equivalence (Section 3, Eqs. `ObjectiveAL`–`EqualityAL`, `main.tex:286–305`)**: `feasible_iff_exists_slack_finite`, `isMinOn_original_iff_slack`.
- **ADMM Step 1 constraint merging (Section 3.1, Eqs. `ADMMS1`–`ADMMS1b`, `main.tex:340–355`)**: `augmentedLagrangian_eq_step1Obj_of_nonneg`, `step1_isMin_iff_merged`.
- **ADMM Step 2 closed-form slack update (Section 3.1, Eqs. `ADMMs2`–`XIUpdate`, `main.tex:359–378`)**: `slackUpdate_isMin_step2`, `slackUpdate_unique_min_step2`, `slackUpdate_isMin_augmentedLagrangian`.
- **ADMM Step 3–4 dual update & complementary slackness (Section 3.1, `main.tex:382–390`)**: `lamUpdate_closed_form`, `lamUpdate_eq_zero_of_slackUpdate_pos`, `lamUpdate_nonneg`, `lamUpdate_mul_slackUpdate_eq_zero`.
- **Bregman divergence cancellation & cluster decomposition (Section 3.2, Eqs. `BregmanDivergence`–`ADMMS1y`, `main.tex:394–437`)**: `matrixBregmanDiv_eq_hadamard`, `matrixBregmanDiv_nonneg_of_convex`, `hasGradientAt_omega2`, `bregmanStep1SmoothObj_eq_decomposed_add_const`, `bregmanStep1_isMin_iff_decomposed`, `decomposedStep1SmoothObj_eq_sum_cluster`, `decomposedStep1_separable_iff`, `omega2_convexOn_iff_quadForm`, `omega2_convexOn_of_sum_norm_sq_le`, `omega2_convexOn_of_abs_le_one`.
- **Accelerated exact sub-simplex QP solver (Section 3.3, Eqs. `ADMMS1g`–`ADMMS1m`, `main.tex:440–505`)**: `itemSubproblem_isMin_iff_simplexQP`, `simplexQPLagrangian_gap`, `simplexQPLagrangian_primalFromDual_eq_dualObj`, `simplexQP_weak_duality`, `hasDerivAt_simplexQPDualObj`, `simplexQPDualObj_concaveOn`, `simplexQP_kkt_optimality`, `simplexQPDualObj_eq_intervalQuadObj`, `intervalQuadObj_expanded`, `intervalOptPi_isMaxOn`, `candidatePis_length_le`, `solveDualPi_isMaxOn`, `solveSimplexQP_mem_subSimplex`, `solveSimplexQP_strong_duality`, `solveSimplexQP_isMinOn`, `solveSimplexQP_unique`.
- **Concrete non-separable objectives (Section 4.1, `main.tex:547–585`)**: `quadObj_convexOn`, `quadSurrogate_separable`, `quadOmega1_convexOn`, `logObj_convexOn`, `logOmega1_convexOn`, `logOmega1_convexOn_unitBox`.
- **Post-processing randomized rounding (Section 3.4, `main.tex:507–508`)**: `rowRoundingPMF`, `optionToBinaryVec_feasible`, `rowRoundingPMF_expected_entry`, `rounding_preserves_linear_constraints_in_expectation`.
- **Financial product marketing PSI (Section 5.1, `main.tex:765–794`)**: `psiTerm_eq_symm_klFun`, `psiTerm_nonneg`, `psiTerm_eq_zero_iff`, `psiTerm_convexOn`, `marketingGroupShare_sum_eq_one`, `marketingPSI_nonneg`, `marketingPSI_eq_zero_iff`, `marketingPSI_convexOn`.
- **End-to-end exact parallel Step 1 & joint witnesses**: `bregmanStep1_quadSurrogate_exact_solution`, `bregman_quadObj_generator_convex`, `bregman_logObj_generator_convex`, `formulation_and_admm_nonvacuous`, `endToEnd_badmm_nonvacuous`.

## Formalization Notes

All references below refer to the compiled source of `arXiv:2210.16986` (`main.tex`).

1. **Feature-magnitude hypothesis in the convexity bound for `Ω₂` (`main.tex:425`, Section 3.2)**:
   The text specifies `β ≥ (ρ / 2) I (M + N)` to ensure that `Ω₂(X) = β tr(Xᵀ X) - (ρ / 2) ∑_s w_sᵀ X Xᵀ w_s` is convex. For general feature vectors `w_s ∈ ℝ^I`, the exact necessary and sufficient condition is `β I_I - (ρ / 2) ∑_s w_s w_sᵀ ⪰ 0` (`Papers.arxiv_2210_16986.omega2_convexOn_iff_quadForm`), with sharp trace-type sufficient condition `β ≥ (ρ / 2) ∑_s ‖w_s‖₂²` (`omega2_convexOn_of_sum_norm_sq_le`). The stated threshold `β ≥ (ρ / 2) I (M + N)` suffices whenever `|w_{s,i}| ≤ 1` for all `s, i` (as in Section 4.2, `main.tex:588`), proved in `omega2_convexOn_of_abs_le_one`. Without a magnitude bound on `w_s`, `β = (ρ / 2) I (M + N)` can fail to make `Ω₂` convex; see the counterexample `Papers.arxiv_2210_16986.omega2_not_convex_of_unbounded_features` (`I = 2, J = 2, S = 1, ρ = 1, w₀ = (2, 2), β = 1`).

2. **Initial interval `[0, min(-η_{ij})]` in the sub-simplex QP dual sweep (`main.tex:478–494`, Section 3.3)**:
   The breakpoint description considers intervals `[−η_{ij'}, −η_{ij'+1}]` between consecutive sorted non-negative values `{−η_{ij'}}` (and writes `[η_{ij'}, η_{ij'+1}]` in prose before correcting the minus signs in Eq. `ADMMS1k`). When the unconstrained nonnegative minimizer already satisfies `∑_j max(0, −η_{ij} / (2 γ_{ij})) < 1`, the unique optimal multiplier is `π* = 0`, which lies strictly below all positive thresholds `{−η_{ij} > 0}` (and if all `η_{ij} ≥ 0`, no positive thresholds exist). Prepending `0` to the sorted positive breakpoints (`sortedBreakpoints`) covers `[0, min(−η_{ij} > 0)]` and yields global optimality (`solveDualPi_isMaxOn`, `solveSimplexQP_isMinOn`). Omitting `[0, min(−η_{ij})]` misses the optimum; see `Papers.arxiv_2210_16986.simplexQP_omitting_zero_interval_misses_optimum` (`J = 2, γ = (1, 1), η = (−1/2, −1)`). In addition, `main.tex:478` describes Eq. (`ADMMS1j`) as non-differentiable; it is in fact continuously differentiable everywhere (`hasDerivAt_simplexQPDualObj`, with piecewise-linear derivative `∑_j x_j(π) − 1`), failing only to be twice differentiable at breakpoints `π = −η_{ij}`.

3. **Dimension factor `I` vs. `N` in the quadratic Bregman component `Ω₁` (`main.tex:566`, Section 4.1.1)**:
   The quadratic choice of `Ω₁` is printed with coefficient `N / 2` (`∑_j (N / 2) ω_jᵀ diag(x_j ∘ x_j) ω_j − (1 / 2) ∑_j (ω_jᵀ x_j + α_j)^2`), where `N` denotes the number of equality constraints while each column `x_j` has dimension `I` (number of items). By Cauchy–Schwarz, convexity holds whenever the coefficient `c` satisfies `c ≥ I` (`Papers.arxiv_2210_16986.quadOmega1_convexOn`). With the literal `N < I`, `Ω₁` is not convex even on `[0, 1]^{I × J}`; see `Papers.arxiv_2210_16986.quadOmega1_not_convex_of_lt_card` (`I = 3, J = 2, N = 2`).

4. **Dimension factor `I` vs. `N` in the logarithmic Bregman component `Ω₁` (`main.tex:583`, Section 4.1.2)**:
   Similarly, the logarithmic choice of `Ω₁` is printed with `N / (2 α_j^2)` (and uses `a_j` in `ln(ω_jᵀ x_j + a_j)` alongside `α_j` in the denominator and Section 4.2). With consistent `a_j = α_j > 0`, `ω_{j,i} ≥ 0`, and coefficient `c ≥ I`, `Ω₁` is convex on `ℝ_{\ge 0}^{I × J}` and `[0, 1]^{I × J}` (`Papers.arxiv_2210_16986.logOmega1_convexOn`, `logOmega1_convexOn_unitBox`). With the literal `N < I`, `Ω₁` fails convexity on `[0, 1]^{I × J}`; see `Papers.arxiv_2210_16986.logOmega1_not_convex_of_lt_card` (`I = 3, J = 2, N = 2`).

5. **Minor notational clarifications**:
   In `main.tex:221`, row `x_i` has length `J` (printed as `{0, 1}^I`); in `main.tex:285`, each slack vector `ξ_m` has length `J` (printed as `ℝ_{\ge 0}^M`); in `main.tex:265–266`, embedding GAP into finite-real linear constraints sets off-diagonal bounds `b_{m,j} = ∑_i q_{im}` (`m ≠ j`) and takes `N = 0` equality constraints (`Empty`), with convex per-item constraint `h_i(x_i) = (∑_j x_{ij} − 1)^2 ≤ 0` (`StandardGAP.toGeneralized`).
