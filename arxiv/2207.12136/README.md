# Formalization of `arXiv:2207.12136`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Rosa Donat** and **Sergio López Ureña**, *"A Multiresolution approach to solve large-scale optimization problems"* (`arXiv:2207.12136`, math.OC).

## Source & Attribution

- **Title**: *A Multiresolution approach to solve large-scale optimization problems*
- **Author(s)**: Rosa Donat, Sergio López Ureña
- **Copyright**: Copyright © 2022 Rosa Donat, Sergio López Ureña (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2207.12136 (`arXiv:2207.12136v1`); arXiv math.OC
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Empirical Experiments

- **Mathematical coverage**: All definitions, frameworks, theorems, propositions, lemmas, corollaries, and model-problem properties in Sections 2, 3, and 4 and Appendix A of `MRoptimization_final.tex` are formalized inside `namespace Papers.arxiv_2207_12136`.
- **Empirical experiments**: The MATLAB (`fminunc`, `patternsearch`) function-evaluation tables, timings, tolerance/stopping-criterion benchmarks, and numerical plots in Section 4 (Tables/Figures) and Appendices B–C (limit-function plots, numerical finite-difference peaks, and MOREBV suboptimal solution visualizations) are computational experiments rather than mathematical theorems; the formalization verifies the underlying mathematical models (1D/2D Poisson BVPs, minimal surface MINS, and MOREBV), their convexity/smoothness properties, boundary preservation, and theoretical convergence rates.
- **Source discrepancies**: Two discrepancies in the source preprint are formalized with explicit counterexamples and verified sharp repairs in [Formalization Notes](#formalization-notes) and [`Errata.lean`](Papers/arxiv_2207_12136/Errata.lean):
  1.  (`MRoptimization_final.tex:415`): literal prediction formula shifts the centered stencil by $+1$, causing out-of-bounds grid accesses and failing linear exactness; repaired in `interp1DOddVal`/`interp1DPred` (`Interpolatory1D.lean`).
  2.  (`MRoptimization_final.tex:313-317, 326, 444-445, 526-529`): Property S alone yields uniform forward stability `‖M_{m,j}‖_∞ ≤ C` and fixed-horizon inverse bounds `‖M_{m,j}^{-1}‖_∞ ≤ C_inv(L)`, but not an `L`-independent inverse bound (`not_uniform_mrTransformInv_bound_of_hasPropertyS`). The sharp level-`ℓ₁` estimate `mrTransformInv_norm_le` avoids any `L`-dependent factor from `M_{m,j}^{-1}` and yields `thm:bound3` and `cor:distance1` with `L`-independent geometric/interpolation constants multiplied by the explicit Hessian conditioning factor `√(ρ_max / ρ_min)`.

## Module Map

| Module | Paper Sections / Labels | Key Declarations |
| --- | --- | --- |
| [`Papers/arxiv_2207_12136.lean`](Papers/arxiv_2207_12136/) | Root export | Public re-export of all 10 submodules |
| [`MRFramework.lean`](Papers/arxiv_2207_12136/MRFramework.lean) | Sec. 2: , ,  | `LinearMultiresolution`, `mrTransform`, `HasPropertyS`, `HasPropertySUpTo`, `mrTransformInv_norm_le`, `mrTransformInv_norm_le_fixed` |
| [`MROptAlgorithm.lean`](Papers/arxiv_2207_12136/MROptAlgorithm.lean) | Sec. 3: , , ,  | `mrOptApproxSpace`, `mrOptAuxObj`, `mrOptIter`, `IsMROptMinimizerSeq`, `mrOptApproxSpace_subset_succ`, `mrOptApproxSpace_eq_of_le`, `mrOptIter_antitone`, `mrOptIter_last_isMin` |
| [`Interpolatory1D.lean`](Papers/arxiv_2207_12136/Interpolatory1D.lean) | Sec. 2.1: , ,  (repaired),  | `InterpOrder`, `gridCount`, `gridStep`, `gridPoint`, `interp1DPred`, `interp1DMRF`, `interp1DOddVal_eval_poly`, `interp1D_detailMap_norm_le_of_contDiffOn`, `interp1D_detailMap_norm_le_of_contDiffOn_two` |
| [`QuadraticAndConvexTheory.lean`](Papers/arxiv_2207_12136/QuadraticAndConvexTheory.lean) | Sec. 3.1: , ,  | `quadObj`, `auxQuadMatrix_posDef`, `mrOptAuxObj_convexOn`, `mrOptAuxObj_contDiff`, `mrOptAuxObj_hessianPosDef`, `mrOptAuxObj_coercive`, `mrOptUniqueIter`, `hessian_bound_lemma` |
| [`NumericalModels.lean`](Papers/arxiv_2207_12136/NumericalModels.lean) | Sec. 4: , , ,  | `poisson1DMatrix_posDef`, `poisson1DObj`, `poisson2DMatrix_posDef`, `poisson2DObj`, `minsObj_convexOn`, `minsObj_contDiff`, `morebvObj_nonneg`, `morebvObj_contDiff`, `morebvObj_not_convexOn` |
| [`SubdivisionStability.lean`](Papers/arxiv_2207_12136/SubdivisionStability.lean) | Appendix A | `interp1D_predIter_lower`, `interp1D_predIter_upper`, `interp1DMRF_hasPropertyS` (proved for `n ∈ {1, 3, 5}`) |
| [`Interpolatory2D.lean`](Papers/arxiv_2207_12136/Interpolatory2D.lean) | Sec. 2.1 & 4 (2D tensor MRF, , ) | `interp2DMRF`, `interp2DToGrid`, `interp2DMRF_predIter_eq`, `interp2DMRF_hasPropertyS_of_1D`, `interp2DPred_eval_mvPoly`, `interp2D_detailMap_norm_le_of_contDiffOn`, `interp2D_detailMap_norm_le_of_contDiffOn_two` |
| [`Errata.lean`](Papers/arxiv_2207_12136/Errata.lean) | Sec. 2 | `erratum_eqPkdef_out_of_bounds`, `erratum_eqPkdef_not_linear_exact`, `repair_eqPkdef_in_bounds_and_linear_exact`, `not_uniform_mrTransformInv_bound_of_hasPropertyS`, `not_uniform_mrTransformInv_opNorm_of_hasPropertyS` |
| [`ConvergenceRates.lean`](Papers/arxiv_2207_12136/ConvergenceRates.lean) | Sec. 2 ( forward) & Sec. 3.1 | `interp1DMRF_mrTransform_norm_le`, `interp2DMRF_mrTransform_norm_le`, `mrOpt_dist_iter_le_infDist`, `mrOpt_dist_iter_le_sum_liftDetail`, `mrOpt_dist_iter_le_detail_norm`, `mrOpt_interp1D_convergence`, `mrOpt_interp2D_convergence`, `mrOpt_interp1D_convergence_two`, `mrOpt_interp2D_convergence_two` |
| [`NumericalApplications.lean`](Papers/arxiv_2207_12136/NumericalApplications.lean) | Sec. 4 (, , , non-vacuity) | `interp1DDirichletMRF`, `interp1DDirichletMRF_hasPropertyS`, `interp2DDirichletMRF`, `interp2DDirichletMRF_hasPropertyS`, `mins_mrOptIter_boundary`, `poisson1DObj_mrOpt_convergence`, `poisson2DFlatObj_mrOpt_convergence`, `nonvacuity_mrOpt_interp1D_convergence` |

## Upstream Carrier Reuse

- Multiresolution discrete vectors and operators use `Fin n → ℝ` (`Pi.normedAddCommGroup` for `ℓ_∞`), `ContinuousLinearMap ℝ` (`→L[ℝ]`), and `ContinuousLinearEquiv ℝ` (`≃L[ℝ]`) from Mathlib.
- Smoothness, convexity, Taylor bounds, coercivity, and positive-definite Hessians use `ContDiff`, `ConvexOn`, `StrictConvexOn`, `Matrix.PosDef`, `Filter.Tendsto ... (Bornology.cobounded _) Filter.atTop`, `Metric.infDist`, `TauCeti.hessianQuadraticForm`, and `PaperLib.Analysis.Variational.DirectMethod`.
- Polynomial interpolation exactness and `O(h^{n+1})` remainder bounds use `Lagrange.nodalReconstruct` and `Lagrange.norm_sub_nodalReconstruct_le_pow` from `PaperLib.NumericalAnalysis.Quadrature.LagrangeInterpolation`.

## Formalization Notes

**Source**: Rosa Donat and Sergio López-Ureña, *A Multiresolution approach to solve large-scale optimization problems*, `arXiv:2207.12136` (`MRoptimization_final.tex`).

This formalization identifies and proves two discrepancies in the source text and verifies sharp repairs under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) across `Papers/arxiv_2207_12136/Errata.lean`, `Papers/arxiv_2207_12136/Interpolatory1D.lean`, `Papers/arxiv_2207_12136/MRFramework.lean`, and `Papers/arxiv_2207_12136/ConvergenceRates.lean`.

### 1. Shifted Odd-Index Prediction Stencil

- **Location**: `MRoptimization_final.tex:415` (`arXiv:2207.12136`).
- **Discrepancy**: For odd polynomial degree $n \in \{1, 3, 5\}$ and 1-based fine odd indices $2i - 1$ ($1 \le i \le J_{k-1}$), equation  writes
  $$(P_{k-1}^k z^{k-1})_{2i-1} = \sum_{\ell=1}^{(n+1)/2} \beta_\ell (z^{k-1}_{i+\ell} + z^{k-1}_{i+1-\ell}), \qquad \frac{n+1}{2} \le i \le J_{k-1} - \frac{n-1}{2}.$$
  Because $z^{k-1}_{i} = z^k_{2i}$ (for $0 \le i \le J_{k-1}$), the odd fine grid point $2i - 1$ lies midway between coarse points $i - 1$ and $i$, whereas $z^{k-1}_{i+\ell} + z^{k-1}_{i+1-\ell}$ is centered between $i$ and $i + 1$. Consequently:
  1. At the upper boundary of the stated range ($i = J_{k-1}$ for $n = 1$, or $i = J_{k-1} - 1$ for $n = 3$), the term $\ell = (n+1)/2$ accesses index $J_{k-1} + 1$ outside $\{0, \dots, J_{k-1}\}$, so the value depends on undefined entries outside the grid (`Papers.arxiv_2207_12136.erratum_eqPkdef_out_of_bounds`, `Papers.arxiv_2207_12136.erratum_eqPkdef_depends_outside_grid`, `Papers.arxiv_2207_12136.erratum_eqPkdef_out_of_bounds_deg3`).
  2. Even strictly inside bounds (for instance $n = 1$, $J = 4$, $i = 1$), evaluating on the affine function $u(x) = x$ produces $3/8$ rather than the target midpoint value $1/8$, violating polynomial exactness (`Papers.arxiv_2207_12136.erratum_eqPkdef_not_linear_exact`).
- **Sharp repair**: Shift the centered stencil indices by $-1$ in 1-based indexing (equivalently, in 0-based indexing $0 \le i < J_{k-1}$, predict at $2i + 1$ using $\sum_{\ell=1}^{(n+1)/2} \beta_\ell (z^{k-1}_{i+\ell} + z^{k-1}_{i+1-\ell})$). This is formalized in `Papers.arxiv_2207_12136.interp1DOddVal` and `Papers.arxiv_2207_12136.interp1DPred`, verified to remain within $\{0, \dots, J_{k-1}\}$ and reproduce all polynomials of degree $\le n$ (`Papers.arxiv_2207_12136.repair_eqPkdef_in_bounds_and_linear_exact`, `Papers.arxiv_2207_12136.interp1DOddVal_eval_poly`), restoring the detail decay estimate .

### 2. Non-Uniformity of $\|M_{m,j}^{-1}\|_\infty$ Under Property S

- **Location**: `MRoptimization_final.tex:313-317, 326, 444-445, 526-529` (`arXiv:2207.12136`).
- **Discrepancy**: Equation  (and lines 326, 444–445, 526–529) asserts that Property S implies uniform $\ell_\infty$-stability $\|M_{m,j}\|_\infty \le C$ and $\|M_{m,j}^{-1}\|_\infty \le \tilde C$ with constants $C, \tilde C$ independent of $m, j,$ and $L$ for all $0 \le m \le j \le L$. While uniform forward stability holds for the 1D and 2D interpolatory multiresolution frameworks (`Papers.arxiv_2207_12136.interp1DMRF_mrTransform_norm_le`, `Papers.arxiv_2207_12136.interp2DMRF_mrTransform_norm_le`), the uniform $L$-independent inverse bound $\|M_{m,j}^{-1}\|_\infty \le \tilde C$ does not hold under Property S alone:
  - The piecewise-linear 1D interpolatory framework `interp1DMRF .deg1 1 le_rfl` satisfies Property S with optimal constants $d_1 = d_2 = 1$ (`Papers.arxiv_2207_12136.erratum_interp1DMRF_deg1_hasPropertyS`), yet applying $M_{0,L}^{-1}$ to unit details `(0, 1, ..., 1)` across $L$ levels produces $\|M_{0,L}^{-1}(0, 1, \dots, 1)\|_\infty \ge L / 2$, refuting any uniform $L$-independent constant (`Papers.arxiv_2207_12136.not_uniform_mrTransformInv_bound_of_hasPropertyS`, `Papers.arxiv_2207_12136.not_uniform_mrTransformInv_opNorm_of_hasPropertyS`).
- **Sharp repair**:
  1. For any `LinearMultiresolution` satisfying Property S up to level $L$, the inverse transform obeys the sharp level-$\ell_1$ stability bound `Papers.arxiv_2207_12136.LinearMultiresolution.mrTransformInv_norm_le`,
     $$\|M_{m,j}^{-1}(c, d)\|_\infty \le \max(d_2, 1) \left(\|c\|_\infty + \sum_{r=m}^{j-1} \|E_r^{r+1} d^r\|_\infty\right),$$
     and the fixed-horizon bound `Papers.arxiv_2207_12136.LinearMultiresolution.mrTransformInv_norm_le_fixed` gives $\|M_{m,j}^{-1}\|_\infty \le C_{\mathrm{inv}}(L)$ independent of $0 \le m \le j \le L$ for fixed $L$, which preserves Theorem  as stated for fixed $L$ (`Papers.arxiv_2207_12136.mrOpt_dist_iter_le_detail_norm`).
  2. Applying `mrTransformInv_norm_le` directly yields the level-$\ell_1$ version of Theorem  (`Papers.arxiv_2207_12136.mrOpt_dist_iter_le_sum_liftDetail_explicit`, `mrOpt_dist_iter_le_sum_liftDetail`) and proves all three estimates of Corollary  (`Papers.arxiv_2207_12136.mrOpt_interp1D_convergence`, `Papers.arxiv_2207_12136.mrOpt_interp2D_convergence`, and their `C^2` variants) uniformly over all horizons $L \in \mathbb{N}$ and all uniformly conditioned objectives by summing the geometrically decaying detail series $\sum_{r=\ell}^{L-1} h_{r+1}^{n+1} \le 2 h_{\ell+1}^{n+1}$.
