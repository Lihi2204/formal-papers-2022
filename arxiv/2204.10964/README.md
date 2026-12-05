# Formalization of `arXiv:2204.10964v1`

## Source & Attribution

- **Title**: *Statistical inference of travelers' route choice preferences with system-level data*
- **Author(s)**: Pablo Guarda, Sean Qian
- **Copyright**: Copyright © 2022 Pablo Guarda, Sean Qian (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2204.10964 (`arXiv:2204.10964v1`); arXiv stat.AP (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Summary

This directory formalizes the mathematical definitions, derivations, and propositions of Guarda & Qian (`arXiv:2204.10964v1`) in Lean 4 inside `namespace Papers.arxiv_2204_10964`, built entirely under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with no external axioms or megatheorems.

**Important note on refuted propositions**: Five compiled propositions in `arXiv:2204.10964v1` (Proposition 3, Proposition 4, Proposition 6, Proposition 13, and Proposition 14) are mathematically false as stated under the paper's standing hypotheses. For each of these five results, this formalization provides (i) a formal disproof on a genuine uncongested LUE network satisfying all standing and local hypotheses (`Refutations.lean`, detailed below in `## Refuted Key Results` and `## Formalization Notes`) and (ii) sharp repaired theorems characterizing the exact regimes (single observed link, 1D, joint pseudo-convexity, strict quasi-convexity, slice-wise range) in which the conclusions do hold (`CoordinateWiseRepairs.lean`). All eleven sound propositions, the multi-attribute SUE-Logit KKT/Gibbs derivation, analytical first and second derivatives, NLLS covariance algebra, OLS-NLLS Taylor linearization, and the illustrative example are formalized faithfully; empirical simulation sections (Sections 6–7 and Appendix C) carry no theorem obligations.

## Refuted Key Results

Each refuted literal statement is disproved under standard Lean axioms on an explicit `ExogenousLUE` network retaining all standing hypotheses:

- **Proposition 13 (sections/appendix.tex:611)** (`prop:pseudoconvexity-uncongested-network`, `arXiv:2204.10964v1`):
  Refuted by `Papers.arxiv_2204_10964.refute_prop_pseudoconvexity_uncongested_network` (1D two-link counterexample with strictly monotone link flows and counts strictly inside their ranges) and `Papers.arxiv_2204_10964.refute_prop_pseudoconvexity_zero_error` (2D zero-measurement-error counterexample). Sharp repairs: `Papers.arxiv_2204_10964.pseudoconvex_of_single_obsLink`, `Papers.arxiv_2204_10964.pseudoconvex_1d_no_error`.
  Downstream impact: all remaining propositions are proved unconditionally of this refuted statement (Proposition 8 / `prop:convergence-ngd-uncongested-network` takes pseudo-convexity as an explicit hypothesis and is independently proved).

- **Proposition 3 (sections/methodology.tex:547)** (`prop:global-optimality-pseudo-convexity-uncongested-network`, `arXiv:2204.10964v1`):
  Refuted for $|D| \ge 2$ by `Papers.arxiv_2204_10964.refute_prop_global_optimality_coordinate_wise_pseudoconvex` on a coordinate-wise pseudo-convex 2D three-link LUE network admitting a non-global stationary point. Sharp repairs: `Papers.arxiv_2204_10964.isMinOn_of_pseudoconvexOn_of_fderiv_eq_zero`, `Papers.arxiv_2204_10964.isMinOn_of_coordinateWisePseudoconvex_unique`.
  Downstream impact: no sound proposition depends on this refuted statement.

- **Proposition 4 (sections/methodology.tex:593)** (`prop:uniqueness-uncongested-network`, `arXiv:2204.10964v1`):
  Refuted by `Papers.arxiv_2204_10964.refute_prop_uniqueness_jointly_pseudoconvex` (jointly pseudo-convex 2D LUE network with non-unique global minima) and `Papers.arxiv_2204_10964.refute_prop_uniqueness_coordinate_wise_pseudoconvex` (coordinate-wise pseudo-convex 2D LUE network with two distinct isolated global minima). Sharp repairs: `Papers.arxiv_2204_10964.unique_global_min_of_strictlyQuasiconvexOn`, `Papers.arxiv_2204_10964.StrictlyPseudoconvexOn.unique_global_min`, `Papers.arxiv_2204_10964.unique_global_min_1d_of_pseudoconvexOn_not_const_Icc`.
  Downstream impact: no sound proposition depends on this refuted statement.

- **Proposition 6 (sections/methodology.tex:675)** (`prop:gradients-direction-small-uncongested-network`, `arXiv:2204.10964v1`):
  Refuted for $|D| \ge 2$ by `Papers.arxiv_2204_10964.refute_prop_gradients_direction_coordinate_wise_pseudoconvex` (failure of $\langle -\nabla \ell(\bar{\theta}), \theta^\star - \bar{\theta}\rangle > 0$ for every global minimum $\theta^\star$) and `Papers.arxiv_2204_10964.counterexNetJointPC2D_coordinateWise_descent_counterexample` (failure of coordinate-wise Eq. `eq:coordinate-wise-pseudoconvexity-congested-case` even under joint pseudo-convexity). Sharp repairs: `Papers.arxiv_2204_10964.neg_fderiv_pos_toward_global_min_of_pseudoconvexOn`, `Papers.arxiv_2204_10964.neg_deriv_direction_1d_of_coordinateWisePseudoconvex`.
  Downstream impact: no sound proposition depends on this refuted statement.

- **Proposition 14 (sections/appendix.tex:865)** (`prop:existence-local-optima-uncongested-network-with-error`, `arXiv:2204.10964v1`):
  Refuted for $|D| \ge 2$ by `Papers.arxiv_2204_10964.refute_prop_existence_local_optima_multidim` on a 2D four-O-D-pair LUE network whose first partial derivative is strictly negative everywhere on $\mathbb{R}^2$ despite coordinate-wise monotonicity and full range coverage. Sharp repairs: `Papers.arxiv_2204_10964.exists_deriv_eq_zero_1d_of_range`, `Papers.arxiv_2204_10964.exists_partialDeriv_eq_zero_of_slice_range`.
  Downstream impact: no sound proposition depends on this refuted statement.

## Formalization Notes

### Refuted Propositions (Mathematical Details)

1. **Proposition 13 (sections/appendix.tex:611–792, `prop:pseudoconvexity-uncongested-network`, `arXiv:2204.10964v1`)**:
   - **Claimed**: The uncongested LUE objective $\ell(\theta) = \|x(\theta) - \bar{x}\|_2^2$ is coordinate-wise pseudo-convex whenever the link traffic flow functions $x_a(\theta)$ are coordinate-wise monotonic.
   - **Mathematical analysis**: The proof (`sections/appendix.tex:650-738`) infers termwise nonnegativity of each summand $2(x_j(\theta^1) - \bar{x}_j)\frac{\partial x_j}{\partial \theta_d}(\theta_d^2 - \theta_d^1)$ from nonnegativity of their sum across links. In general, a sum of squared monotone residuals need not be pseudo-convex (or quasi-convex) once $|A^o| \ge 2$.
   - **Formal disproofs**:
     - `Papers.arxiv_2204_10964.refute_prop_pseudoconvexity_uncongested_network` on the 1D single-attribute network `counterexNet1D` with two O-D pairs, two parallel links per O-D pair, demands $q_1 = q_2 = 1$, strictly increasing link flows $x_1(\theta) = \sigma(\theta)$ and $x_2(\theta) = \sigma(10\theta)$, and observed counts $\bar{x}_1 = 9/10, \bar{x}_2 = 1/10$ strictly inside their ranges ($\ell(0) < \ell(1)$ while $\ell'(1)(0 - 1) > 0$).
     - `Papers.arxiv_2204_10964.refute_prop_pseudoconvexity_zero_error` on the 2D network `counterexNetZeroErr2D`, demonstrating failure even with zero measurement error $\bar{x} = x(\theta^\star)$.
   - **Sharp repairs**: Holds for a single observed link (`|A^o| = 1`, `Papers.arxiv_2204_10964.pseudoconvex_of_single_obsLink`) and in 1D with zero measurement error (`Papers.arxiv_2204_10964.pseudoconvex_1d_no_error`).

2. **Proposition 3 (sections/methodology.tex:547–555, `prop:global-optimality-pseudo-convexity-uncongested-network`, `arXiv:2204.10964v1`)**:
   - **Claimed**: If the exogenous LUE objective $\ell : \mathbb{R}^{|D|} \to \mathbb{R}$ is coordinate-wise pseudo-convex and $\nabla \ell(\theta^\star) = 0$, then $\theta^\star$ is a global minimizer.
   - **Mathematical analysis**: Coordinate-wise pseudo-convexity implies global minimality along each coordinate axis through $\theta^\star$ (`Papers.arxiv_2204_10964.isMinOn_coordSlice_of_coordinateWisePseudoconvex_of_partialDeriv_eq_zero`), but not off-axis when $|D| \ge 2$; a coordinate-wise pseudo-convex objective can admit a non-global saddle point.
   - **Formal disproof**: `Papers.arxiv_2204_10964.refute_prop_global_optimality_coordinate_wise_pseudoconvex` on the 2D three-link LUE network `counterexNet2D3Link` with objective $\ell(\theta_1, \theta_2) = 100(\sigma(\theta_1)\sigma(\theta_2) - 7/100)^2 + (\sigma(\theta_1) - 9/10)^2 + (\sigma(\theta_2) - 9/10)^2$, which is coordinate-wise pseudo-convex (`counterexNet2D3Link_coordinateWisePseudoconvex`) and satisfies $\nabla \ell(\ln(3/7), \ln(3/7)) = 0$ with value $0.76 > 0.6728$.
   - **Sharp repairs**: Holds under joint pseudo-convexity (`Papers.arxiv_2204_10964.isMinOn_of_pseudoconvexOn_of_fderiv_eq_zero`) and in 1D (`Papers.arxiv_2204_10964.isMinOn_of_coordinateWisePseudoconvex_unique`).

3. **Proposition 4 (sections/methodology.tex:593–608, `prop:uniqueness-uncongested-network`, `arXiv:2204.10964v1`)**:
   - **Claimed**: If the LUE objective is (coordinate-wise) pseudo-convex and a global minimizer exists, then the global minimizer is unique.
   - **Mathematical analysis**: Pseudo-convexity does not rule out flat sets of global minima, and coordinate-wise pseudo-convexity does not rule out isolated distinct global minima in $\mathbb{R}^2$.
   - **Formal disproofs**:
     - `Papers.arxiv_2204_10964.refute_prop_uniqueness_jointly_pseudoconvex` on the 2D single-link LUE network `counterexNetJointPC2D` with jointly pseudo-convex objective $\ell(\theta_1, \theta_2) = (\sigma(\theta_1 + \theta_2) - 1/2)^2$ and distinct global minima $(0, 0)$ and $(1, -1)$.
     - `Papers.arxiv_2204_10964.refute_prop_uniqueness_coordinate_wise_pseudoconvex` on the coordinate-wise pseudo-convex 2D three-link LUE network `counterexNet2D3Link`, which admits two distinct global minima $(\theta_1^\star, \theta_2^\star)$ and $(\theta_2^\star, \theta_1^\star)$ with $\theta_1^\star \ne \theta_2^\star$.
   - **Sharp repairs**: Holds under strict quasi-convexity (`Papers.arxiv_2204_10964.unique_global_min_of_strictlyQuasiconvexOn`), strict pseudo-convexity (`Papers.arxiv_2204_10964.StrictlyPseudoconvexOn.unique_global_min`), and 1D pseudo-convexity without flat intervals (`Papers.arxiv_2204_10964.unique_global_min_1d_of_pseudoconvexOn_not_const_Icc`).

4. **Proposition 6 (sections/methodology.tex:675–692, `prop:gradients-direction-small-uncongested-network`, `arXiv:2204.10964v1`)**:
   - **Claimed**: If the outer LUE objective is coordinate-wise pseudo-convex and admits a global minimum $\theta^\star$, then $-\nabla \ell(\bar{\theta})$ points in the global descent direction (with Eq. `eq:coordinate-wise-pseudoconvexity-congested-case`, line 686, claiming $\frac{\partial \ell(\bar{\theta})}{\partial \theta_i}(\theta_i^\star - \bar{\theta}_i) < 0$ for every coordinate $i \in D$).
   - **Mathematical analysis**: Definition `def:coordinate-wise-pseudo-convexity` constrains only pairs of points agreeing on all coordinates $j \ne i$. For $|D| \ge 2$, the coordinate-wise inequality fails even under joint pseudo-convexity, and under coordinate-wise pseudo-convexity even the inner-product descent inequality $\langle -\nabla \ell(\bar{\theta}), \theta^\star - \bar{\theta}\rangle > 0$ can fail simultaneously for every global minimizer $\theta^\star$.
   - **Formal disproofs**:
     - `Papers.arxiv_2204_10964.counterexNetJointPC2D_coordinateWise_descent_counterexample` (failure of Eq. `eq:coordinate-wise-pseudoconvexity-congested-case` on `counterexNetJointPC2D`).
     - `Papers.arxiv_2204_10964.refute_prop_gradients_direction_coordinate_wise_pseudoconvex` (failure of $\langle -\nabla \ell(\bar{\theta}), \theta^\star - \bar{\theta}\rangle > 0$ for every global minimizer $\theta^\star$ on `counterexNet2D3Link` at $\bar{\theta} = (\ln(31/69), \ln(31/69))$).
   - **Sharp repairs**: Holds under joint pseudo-convexity (`Papers.arxiv_2204_10964.neg_fderiv_pos_toward_global_min_of_pseudoconvexOn`) and in 1D (`Papers.arxiv_2204_10964.neg_deriv_direction_1d_of_coordinateWisePseudoconvex`).

5. **Proposition 14 (sections/appendix.tex:865–950, `prop:existence-local-optima-uncongested-network-with-error`, `arXiv:2204.10964v1`)**:
   - **Claimed**: If every traffic flow function $x_n(\theta)$ is coordinate-wise monotonic and its range includes $\bar{x}_n$ (Assumption `assumption:traffic-count-functions-reach-link-counts`), then the gradient of the uncongested LUE objective vanishes coordinate-wise at least once.
   - **Mathematical analysis**: In dimension $|D| \ge 2$, knowing $\bar{x}_i \in \mathrm{range}(x_i)$ over $\mathbb{R}^{|D|}$ does not guarantee that a fixed 1D coordinate slice $\theta_d \mapsto x_i(\theta_d, \theta_{-d})$ reaches $\bar{x}_i$, and $\partial \ell / \partial \theta_1$ can be strictly negative everywhere on $\mathbb{R}^2$.
   - **Formal disproof**: `Papers.arxiv_2204_10964.refute_prop_existence_local_optima_multidim` on the 2D four-O-D-pair, two-observed-link LUE network `counterexNetNoZeroGrad2D` with $x_1(\theta_1, \theta_2) = \sigma(\theta_1) + \sigma(\theta_2)$, $x_2(\theta_1, \theta_2) = \sigma(\theta_1) + \sigma(-\theta_2)$, and $\bar{x}_1 = \bar{x}_2 = 19/10 \in (0, 2)$: $\partial \ell / \partial \theta_1 < 0$ everywhere on $\mathbb{R}^2$.
   - **Sharp repairs**: Holds in 1D (matching the paper's own remark at `sections/methodology.tex:559`, `Papers.arxiv_2204_10964.exists_deriv_eq_zero_1d_of_range`) and in any dimension along slices where every observed count lies in the 1D slice range (`Papers.arxiv_2204_10964.exists_partialDeriv_eq_zero_of_slice_range`).

### Minor Formula, Hypothesis, and Proof Discrepancies

- **Eqs. `eq:objective-function-illustrative-example`, `eq:sue-solution-small-uncongested-network`, and `eq:inverse-sue-solution-uncongested-small-network` (`sections/methodology.tex:52, 269, 275-277`, `arXiv:2204.10964v1`)**:
  Under the paper's logit utility sign conventions ($x_1(\theta) = \bar{q}\,\sigma(V_1(\theta) - V_2(\theta))$, Eq. `eq:link-flow-solution-illustrative-example`), solving $\sigma(\theta_c^\star) = \bar{x}_1 / \bar{q}$ for $\bar{x}_1 \in (0, \bar{q})$ yields $\theta_c^\star = -\ln(\bar{q}/\bar{x}_1 - 1) = \ln(\bar{x}_1 / (\bar{q} - \bar{x}_1))$, rather than $+\ln(\bar{q}/\bar{x}_1 - 1)$ as printed on line 52 (`Papers.arxiv_2204_10964.illustrativeLUE_opt_eq_neg_log`, `Papers.arxiv_2204_10964.illustrativeLUE_paper_sign_discrepancy`). Similarly, lines 269 and 275–277 omit the minus sign in $1 + \exp(-(V_1 - V_2))$ (and write $t_2(\bar{x}_1) - t_1(\bar{x}_2)$ for $t_2(\bar{x}_2) - t_1(\bar{x}_1)$ on line 277); the exact linear-dependence conclusion holds under consistent signs (`Papers.arxiv_2204_10964.twoLinkLUE_linkFlow_zero_eq_iff`, `Papers.arxiv_2204_10964.twoLinkLUE_linkFlow_one_eq_iff`, `Papers.arxiv_2204_10964.twoSensorTwoLinkLUE_system_dependent`).
- **Eq. `eq:bound-loss-function` (`sections/methodology.tex:428-432`, `arXiv:2204.10964v1`)**:
  In the proof of Proposition 1 (`prop:upper-lower-bounds-uncongested-network`), the factor $x_i(\theta)$ is omitted from $-2\bar{x}_i x_i(\theta)$, giving the invalid intermediate bound $(x_i(\theta) - \bar{x}_i)^2 \le (Q - \bar{x}_i)^2$ (counterexample at $Q = 1, \bar{x}_i = 2, x_i = 0$ in `Papers.arxiv_2204_10964.eq_bound_loss_function_counterexample`). The proposition statement itself holds with the sharp bound $0 \le \ell(\theta) \le \sum_{a \in A^o} \max(\bar{x}_a^2, (Q - \bar{x}_a)^2)$ (`Papers.arxiv_2204_10964.ExogenousLUE.lueObjective_le_sum_max_sq`).
- **Proof step in Proposition 2 (`prop:non-convexity`, `sections/methodology.tex:443, 461`, `arXiv:2204.10964v1`)**:
  Line 461 asserts that identifiability of $\theta$ implies the objective $\ell(\theta)$ is non-constant. This inference holds whenever $|A^o| = 1$ (`Papers.arxiv_2204_10964.ExogenousLUE.lueObjective_nonconst_of_single_obsLink_injective` and `Papers.arxiv_2204_10964.ExogenousLUE.lueObjective_not_convexOn_of_single_obsLink_injective`), but fails once $|A^o| \ge 2$: `Papers.arxiv_2204_10964.sphereConstObjectiveNet` constructs a two-observed-link 1D LUE network whose link flows $x_0(\theta)$ and $x_1(\theta)$ are strictly antitone and strictly monotone (`sphereConstObjectiveNet_identifiable`), yet $(x_0(\theta) - 5)^2 + (x_1(\theta) - 5)^2 = 25$ identically (`sphereConstObjectiveNet_lueObjective_eq_const`), making $\ell$ constant and convex (`sphereConstObjectiveNet_convexOn`). Thus, in the multi-link setting, non-constancy of $\ell$ is stated as an explicit hypothesis (`Papers.arxiv_2204_10964.ExogenousLUE.lueObjective_not_convexOn`).
- **Definitions `def:strict-quasi-convexity` and `def:coordinate-wise-strict-quasi-convexity` (`sections/methodology.tex:569, 584`, `arXiv:2204.10964v1`)**:
  The first displayed implication prints $f(\lambda x_1 + (1 - \lambda_1) x_2) < f(x_1)$ instead of $< f(x_2)$ (the second displayed form $f(\lambda x_1 + (1 - \lambda) x_2) < \max(f(x_1), f(x_2))$ matches canonical `Optimization.StrictlyQuasiconvexOn`).
- **Proof of Proposition 7 (`prop:lipschitzness-uncongested-network`, `sections/methodology.tex:818, 832`, `arXiv:2204.10964v1`)**:
  Line 818 squares the reverse triangle inequality ($|\|a\|_2^2 - \|b\|_2^2| \le \|a - b\|_2^2$), and line 832 sets $G = N Q^2 / \delta$ depending on $\delta = |\theta^1_t - \theta^2_t|$. The proposition statement itself holds and is proved via a uniform derivative bound and the mean value theorem (`Papers.arxiv_2204_10964.ExogenousLUE.exists_lipschitzWith_lueObjective_unique` and `Papers.arxiv_2204_10964.ExogenousLUE.exists_lipschitzWith_lueObjective`).
- **Proof of Proposition 8 (`prop:convergence-ngd-uncongested-network`, `sections/methodology.tex:854-857`, `arXiv:2204.10964v1`)**:
  The proof cites Theorem 4.2 of Hazan & Levy (2015), which assumes an attained global minimizer and local Lipschitzness around it, whereas a logit LUE objective may approach its infimum only asymptotically as $|\theta| \to \infty$ (Remark at `sections/methodology.tex:285-291`). The statement holds unconditionally via global Lipschitzness and exponential-tail logit asymptotics (`Papers.arxiv_2204_10964.ExogenousLUE.ngd_convergence_lueObjective_unique`, reaching `sInf (Set.range M.lueObjective) + ε` within `⌈C₁ / ε + C₂ / ε²⌉` iterations at fixed Lipschitz step size `ε / (2 G)`), sharpening to `O(1/ε)` when a finite minimizer exists (`Papers.arxiv_2204_10964.ExogenousLUE.ngd_convergence_lueObjective_unique_of_isMinOn`).
- **Eq. `eq:asymptotical-distribution-nlls-estimator` (`sections/methodology.tex:1086`, `arXiv:2204.10964v1`)**:
  The displayed asymptotic variance formula omits the matrix inverse exponent `^{-1}` on $(D_\theta x(\theta_0)^\top D_\theta x(\theta_0))^{-1}$ (present in lines 1062 and 1097).
- **Proof step in Proposition 16 (`prop:uniqueness-uncongested-network-no-error`, `sections/appendix.tex:1018`, `arXiv:2204.10964v1`)**:
  For a tall full-column-rank Jacobian $J \in \mathbb{R}^{n \times d}$ with $n > d$, $J^\top r = 0$ does not imply $r = 0$ (`Papers.arxiv_2204_10964.exists_nonzero_ker_transpose_of_tall`); global optimality $\ell(\theta) = 0 \iff x(\theta) = \bar{x}$ directly bypasses this step.

## Module Map

| Module | Contents |
|---|---|
| `Papers/arxiv-2204.10964.lean` | Umbrella module re-exporting all six submodules. |
| `Papers/arxiv-2204.10964/Defs.lean` | `Network`, `ExogenousLUE`, `Finset.softmax`/`Real.sigmoid` path probabilities and link flows, `CoordinateWisePseudoconvex`, `CoordinateWiseStrictlyQuasiconvex`, `CoordinateWiseMonotone`, and exact partial/Fréchet derivative formulas. |
| `Papers/arxiv-2204.10964/SUELogit.lean` | Multi-attribute SUE-Logit inner problem (`eq:multi-attribute-sue-logit`), `prop:uniqueness-sue-logit-multi-attribute utility function`, logit path-flow KKT/Gibbs optimality (`eq:sue-logit-path-flows-solution`), and the Section 2.1 illustrative example. |
| `Papers/arxiv-2204.10964/MonotonicityAndBounds.lean` | `prop:upper-lower-bounds-uncongested-network`, `prop:non-convexity` (plus `sphereConstObjectiveNet` multi-link tightness), `prop:monotonocity-softmax`, `prop:monotonicity-softmax-sum`, `prop:monotonicity-sigmoid-sum`, `prop:lipschitzness-uncongested-network`, and `prop:convergence-ngd-uncongested-network` (1D NGD convergence with fixed Lipschitz step size: unconditional `O(1/ε + 1/ε²)` / `poly(1/ε)` rate via exponential-tail logit asymptotics in `ExogenousLUE.ngd_convergence_lueObjective_unique`, and `O(1/ε)` rate when a finite global minimizer exists in `ExogenousLUE.ngd_convergence_lueObjective_unique_of_isMinOn`). |
| `Papers/arxiv-2204.10964/StatisticalInference.lean` | Analytical first and second derivatives (`appendix:sssec:gradients`, `appendix:sssec:second-derivatives`), `prop:full-rank-jabobian` (`Matrix.PosDef`), NLLS spherical covariance simplification, OLS-NLLS first-order Taylor expansion, test statistics (`estimatedVariance`, `tStatistic`, `fStatistic`), and noise-free `prop:existence-uncongested-network-no-error` & `prop:uniqueness-uncongested-network-no-error`. |
| `Papers/arxiv-2204.10964/CoordinateWiseRepairs.lean` | Sharp repaired theorems for the five refuted propositions (single-link, 1D, jointly pseudo-convex, strictly quasi-convex, strictly pseudo-convex, and slice-range settings). |
| `Papers/arxiv-2204.10964/Refutations.lean` | Five explicit genuine `ExogenousLUE` counterexample networks with standing-hypothesis verifications and standard-Lean-axioms disproofs of all five refuted literal propositions. |
