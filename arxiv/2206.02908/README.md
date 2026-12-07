# A Non-Convex Variational Model for Joint Polyenergetic CT Reconstruction, Sensor Denoising and Material Decomposition

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Georgios Papanikos and Benedikt Wirth, *"A non-convex variational model for joint polyenergetic CT reconstruction, sensor denoising and material decomposition"* (`arXiv:2206.02908v1`).

## Formalization Notes

All statement discrepancies below were identified while formalizing Georgios Papanikos and Benedikt Wirth, *"A non-convex variational model for joint polyenergetic CT reconstruction, sensor denoising and material decomposition"* (`paper_Georgios_Papanikos_Wirth_Benedikt.tex`, `arXiv:2206.02908v1`). Every discrepancy is verified under standard Lean axioms by a concrete counterexample theorem in `namespace Papers.arxiv_2206_02908`, paired with its sharp amended theorem.

### 1. $L^\infty$ Photon-Count Regularity in Theorem 2.6

- **Source location**: Section 2.3, Theorem 2.6 (*Existence of minimizers*), `paper_Georgios_Papanikos_Wirth_Benedikt.tex:781–783` (`arXiv:2206.02908v1`); also proof lower-bound display at `.tex:789`.
- **Note**: Theorem 2.6 states that for *every* $f \in L^2(\Sigma)$ there exists a finite-energy minimizer $(y, \boldsymbol{w}) \in L^\infty((E_{\min}, E_{\max}) \times \Sigma) \times (\mathrm{BV}(\Omega))^{N_{\mathrm{mat}}}$. While $F(y, \boldsymbol{w}) < \infty$ forces $y \in L^1([E_{\min}, E_{\max}] \times \Sigma)$ and $Y_{\boldsymbol{w}} = \int_{E_{\min}}^{E_{\max}} y\,\mathrm{d}E \in L^2(\Sigma)$, unbounded $f \in L^2(\Sigma)$ forces the optimal photon count $y_{\boldsymbol{w}}$ to diverge like $\exp(f/\sigma^2 - W_0(\cdots)) \sim f/\mathscr{F}(\boldsymbol{w})$, so $y \notin L^\infty([E_{\min}, E_{\max}] \times \Sigma)$.
- **Counterexample theorem**: `Papers.arxiv_2206_02908.exists_L2_data_no_Linf_minimizer` (`Papers/arxiv_2206_02908/VariationalModel.lean`) constructs an explicit $f \in L^2(\Sigma)$ on the 2D unit disk with circular source curve of radius $2$, $[E_{\min}, E_{\max}] = [0, 1]$, $I_0 \equiv 1$, $g_1 \equiv 1$, $g_2 \equiv 2$, and $\sigma = 1$ (for any $\alpha > 0$, $\beta \ge 0$) such that global minimizers of `variationalEnergy` exist yet no global minimizer satisfies $y \in L^\infty([0, 1] \times \Sigma)$.
- **Formalization**:
  - `Papers.arxiv_2206_02908.exists_minimizer_variationalEnergy` establishes unconditional existence of a finite-energy global minimizer $(y^\star, \boldsymbol{w}^\star) \in L^1([E_{\min}, E_{\max}] \times \Sigma) \times (\mathrm{BV}(\Omega))^{N_{\mathrm{mat}}}$.
  - `Papers.arxiv_2206_02908.exists_minimizer_variationalEnergy_memLp_top` proves $y^\star \in L^\infty([E_{\min}, E_{\max}] \times \Sigma)$ under the sharp additional hypotheses that $I_0$ and $f$ are essentially bounded above.
- **Additional coercivity note (`.tex:789`)**: The proof of Theorem 2.6 states the coarser lower bound $F(y, \boldsymbol{w}) \ge -\beta \mathcal{L}^n(\Omega) N_{\mathrm{mat}}(N_{\mathrm{mat}} - 1)$ (`variationalEnergy_ge_paper_lower_bound`), whereas the sharp pointwise simplex lower bound is $F(y, \boldsymbol{w}) \ge -\frac{\beta}{2}(1 - N_{\mathrm{mat}}^{-1})\mathcal{L}^n(\Omega)$ (`variationalEnergy_ge_lower_bound`).

### 2. Coercivity Lower Bound in Theorem 3.8 (Step 1)

- **Source location**: Section 3.6, Theorem 3.8, Step 1 of the proof, `paper_Georgios_Papanikos_Wirth_Benedikt.tex:1935` (`arXiv:2206.02908v1`).
- **Note**: Line 1935 writes
  $$\sum_{i=1}^{N_{\mathrm{mat}}}\mathrm{TV}(w_i^k) - \frac{1}{2}\mathcal{L}^n(\Omega)(1 - 1/N_{\mathrm{mat}})^2 \le F(y^k, \boldsymbol{w}^k),$$
  omitting the regularization weights $\alpha, \beta$ and squaring the factor $(1 - 1/N_{\mathrm{mat}})$ in the lower bound for $\beta R_2(\boldsymbol{w}^k)$. The true simplex lower bound is $\alpha \sum_i \mathrm{TV}(w_i^k) - \frac{\beta}{2}(1 - 1/N_{\mathrm{mat}})\mathcal{L}^n(\Omega) \le F(y^k, \boldsymbol{w}^k)$ (`variationalEnergy_ge_lower_bound`); even when $\alpha = \beta = 1$ and $N_{\mathrm{mat}} = 2$, $(1 - 1/2)^2 = 1/4 < 1/2 = 1 - 1/2$.
- **Counterexample theorem**: `Papers.arxiv_2206_02908.not_paper_coercivity_bound_circularCT2D` (`Papers/arxiv_2206_02908/ConvergenceAnalysis.lean`) exhibits a concrete 2D circular CT instance satisfying all hypotheses of `dampedEM_constant_damping_converges` (with $\alpha = \beta = \sigma = \varepsilon = 1$, $\eta = 1/2$, $N_{\mathrm{mat}} = 2$, $\boldsymbol{w}_0 = \boldsymbol{e}_0$) in which the literal bound from `.tex:1935` is strictly violated at every iterate $k \in \mathbb{N}$.
- **Formalization**: `Papers.arxiv_2206_02908.variationalEnergy_ge_lower_bound` (built from `regR2_bounds_of_isSimplexAdmissible`), which yields the uniform $\mathrm{BV}$ bound in `dampedEM_subseq_converges_and_critical` and `dampedEM_constant_damping_converges`.

### 3. Scaling by $\sigma^2$ in Equation (3.1) and Appendix B (`eqn:yOfZ`)

- **Source location**: Section 3.1, Eq. (3.1), `paper_Georgios_Papanikos_Wirth_Benedikt.tex:1005–1009`, and Appendix B, `.tex:2768` (`arXiv:2206.02908v1`).
- **Note**: Eq. (3.1) writes
  $$y^k = \mathscr{I}(\boldsymbol{w}^{k-1}) \exp\!\left(\frac{f}{\sigma^2} - W_0\!\left(\mathscr{F}(\boldsymbol{w}^{k-1}) \exp\!\left(\frac{f}{\sigma^2}\right)\right)\right) = \mathscr{I}(\boldsymbol{w}^{k-1}) \frac{W_0\!\left(\mathscr{F}(\boldsymbol{w}^{k-1}) \exp\!\left(\frac{f}{\sigma^2}\right)\right)}{\mathscr{F}(\boldsymbol{w}^{k-1})},$$
  omitting the $1/\sigma^2$ factor inside $W_0(\cdot)$ (and $\sigma^2$ in the fraction) relative to Lemma 2.5. The middle expression in `\eqref{eqn:yOfZ}` at `.tex:2768` omits the same $1/\sigma^2$ factor inside $W_0(\cdot)$, whereas its rightmost expression at `.tex:2769` includes it correctly. The two forms coincide at $\sigma = 1$ and differ whenever $\sigma > 0$, $\sigma \neq 1$.
- **Counterexample theorems**: `Papers.arxiv_2206_02908.lambertW_lt_four_mul_lambertW_div_four` ($W_0(z) < 4 W_0(z/4)$ for all $z > 0$) and `Papers.arxiv_2206_02908.stepY_unscaled_not_optimal_for_sigma_two` (`Papers/arxiv_2206_02908/OptimalPhotonCount.lean`), showing on 2D circular CT at $\sigma = 2$, $I_0 \equiv 1$, $f \equiv 0$ (both at $\boldsymbol{w} = 0$ and at the simplex-admissible unit field $w_0 = \mathbf{1}_\Omega$) that `unscaledStepYRaw` achieves strictly larger `dataFidelity` than the true minimizer.
- **Formalization**: `Papers.arxiv_2206_02908.optimalPhotonCount_identities_and_minimality` (`OptimalPhotonCount.lean`) and `Papers.arxiv_2206_02908.lambertW_exp_sub_eq_div` (`SimplexProjection.lean`).

### 4. Positive Definiteness and Lower Semicontinuity in Lemma 3.1

- **Source location**: Section 3.4, Lemma 3.1, `paper_Georgios_Papanikos_Wirth_Benedikt.tex:1619–1624` (`arXiv:2206.02908v1`).
- **Note**: Lemma 3.1 assumes only that $A \in \mathbb{R}^{m \times m}$ is positive semidefinite and $f : \mathbb{R}^m \to (-\infty, \infty]$ is proper and convex, while its conclusion invokes $A^{-1}$ and evaluates proximal `argmin`s. Without strict positive definiteness ($A \succ 0$), $A^{-1}$ fails to invert $A$; without lower semicontinuity of $f$, the proximal `argmin` set can be empty even when $A = I$.
- **Counterexample theorems**:
  - `Papers.arxiv_2206_02908.not_moreau_identity_of_posSemidef_singular` (`SimplexProjection.lean`): on `EuclideanSpace ℝ (Fin 1)`, $A = 0$ and $f(w) = \frac{1}{2}\|w\|^2$ have unique proximal minimizer $0$, yet $v = e_0 \neq 0$ violates the Moreau identity.
  - `Papers.arxiv_2206_02908.empty_variableMetricProxSet_of_not_lsc` (`SimplexProjection.lean`): for $A = I$ on `EuclideanSpace ℝ (Fin 1)`, the proper convex non-lsc function $f(w) = 0$ ($w_0 > 0$), $1$ ($w_0 = 0$), $+\infty$ ($w_0 < 0$) has empty proximal minimizer set at $v = -e_0$.
- **Formalization**: `Papers.arxiv_2206_02908.variableMetricProx_moreau_identity` and `variableMetricProx_moreau_identity_fin` (`SimplexProjection.lean`), proved under `A.PosDef` and `LowerSemicontinuous f`.

### 5. Missing Full-Support Cutoff Index in Proposition 3.2

- **Source location**: Section 3.4, Proposition 3.2, `paper_Georgios_Papanikos_Wirth_Benedikt.tex:1656–1666` (`arXiv:2206.02908v1`).
- **Note**: When sorting $r_{j_1} v_{j_1} \le \dots \le r_{j_m} v_{j_m}$ (1-based indexing), Proposition 3.2 restricts the cutoff index $k$ to $\{1, \dots, m - 1\}$, omitting the index $k = 0$ corresponding to all coordinates remaining strictly positive after thresholding. For points in the strict interior of $\Delta$ (e.g., $\boldsymbol{r} = (1, 1)$, $\boldsymbol{v} = (1/2, 1/2)$), every positive cutoff produces a threshold below the minimum coordinate, whereas $k = 0$ gives threshold $\tilde{t} = t_0 = 0$ and recovers the projection.
- **Counterexample theorem**: `Papers.arxiv_2206_02908.no_nonzero_threshold_index_for_interior_simplex_point` (`SimplexProjection.lean`) proves that for $m = 2$, $\boldsymbol{r} = (1, 1)$, $\boldsymbol{v} = (1/2, 1/2)$, and every sorting permutation $\sigma$, `k = 1` gives threshold $-1/2 < 1/2$ so no index with $1 \le k$ satisfies the bracket condition, whereas `k = 0` yields `simplexThreshold r v σ 0 = 0` and recovers $\boldsymbol{v}$.
- **Formalization**: `Papers.arxiv_2206_02908.weightedSimplexProj_eq_max_sub_threshold` (`SimplexProjection.lean`), allowing $k \in \mathrm{Fin}\,m$ (with no lower bracket constraint at $k = 0$).

## Source & Attribution

- **Title**: *A non-convex variational model for joint polyenergetic CT reconstruction, sensor denoising and material decomposition*
- **Author(s)**: Georgios Papanikos, Benedikt Wirth
- **Copyright**: Copyright © 2022 Georgios Papanikos, Benedikt Wirth (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2206.02908 (`arXiv:2206.02908v1`); arXiv math.OC (2022), 2022-06-06
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- All Lean declarations live inside `namespace Papers.arxiv_2206_02908` and are exported via `Papers/arxiv_2206_02908.lean`.
- Every theorem and lemma is verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no custom axioms or external axiomatized theorems.
- All compiled analytical definitions, lemmas, propositions, theorems, remarks, and pointwise optimization formulas in `paper_Georgios_Papanikos_Wirth_Benedikt.tex` (`arXiv:2206.02908v1`) are formalized, with five source-statement discrepancies repaired sharply and witnessed by formal counterexample theorems in `## Formalization Notes`:
  1. **Theorem 2.6**: $L^1 \times (\mathrm{BV})^{N_{\mathrm{mat}}}$ existence unconditionally; $y \in L^\infty$ regularity holds when $I_0$ and $f$ are essentially bounded above, and fails for general $f \in L^2(\Sigma)$.
  2. **Theorem 3.8 (Step 1)**: sharp coercivity lower bound retains $\alpha, \beta$ and $(1 - N_{\mathrm{mat}}^{-1})$ instead of the unscaled squared bound.
  3. **Eq. (3.1) and Appendix B (`eqn:yOfZ`)**: restore the $\sigma^2$ and $1/\sigma^2$ factors in the Lambert-$W$ photon-count update when $\sigma \neq 1$.
  4. **Lemma 3.1**: require positive definiteness (`A.PosDef`) and lower semicontinuity (`LowerSemicontinuous f`) for the variable-metric Moreau identity.
  5. **Proposition 3.2**: include the all-positive cutoff index `k = 0` (`Fin m`) in the weighted probability-simplex projection threshold search.
- **Outside the compiled mathematical scope**: Section 4 numerical phantom experiments/plots, the heuristic outer discrete primal-dual and preconditioned-GMRES/ADMM numerical loops in Appendices A–B (which carry no convergence theorems in the preprint; their pointwise proximal, soft-thresholding, Newton-Hessian positivity, and $y(\boldsymbol{z})$ identities are formalized in `SimplexProjection.lean`), and `\notinclude{...}`-omitted draft passages in the source `.tex` (`lines 122–193`, `984–996`, `1278–1548`, `2807–3020`, `3122–3205`).

## Module Structure

1. **`Papers/arxiv_2206_02908/ForwardOperator.lean`** — Smooth source trajectory geometry (`IsSmoothSourceCurve`, `circularSourceCurve`, `rayDomain`), Hausdorff-weighted ray measure `rayMeasure` on `RaySpace n`, domain measure `domainMeasure`, and polar integral identities.
2. **`Papers/arxiv_2206_02908/ForwardOperators.lean`** — Divergent X-ray transform `divXRay` ($\mathscr{D} : L^q(\Omega) \to L^q(\Sigma)$) and dual backprojection `divXRayDual` ($\mathscr{D}^* : L^p(\Sigma) \to L^p(\Omega)$) with pairing, $L^2$ adjointness, positivity preservation, diameter norm bound, and constant non-annihilation (Definition 2.1, Lemma 2.2).
3. **`Papers/arxiv_2206_02908/PolyCTForward.lean`** — Energy measure `energyMeasure`, product measure `energyRayMeasure`, expected intensity $\mathscr{I}(\boldsymbol{w})$ (`expectedIntensity`), polyenergetic forward operator $\mathscr{F}(\boldsymbol{w})$ (`polyCTForward`), unclamped $L^\infty$ bounds, $L^1$ Lipschitz continuity, and 2D circular source curve witness `circularSourceCurve2D` (Definition 2.3, Lemma 2.4).
4. **`Papers/arxiv_2206_02908/DataFidelity.lean`** — Discrete Poisson–Gaussian Bayesian MAP objective (`detectorGaussianDensity`, `poissonCountPMF`, `gibbsPriorDensity`, `discreteMAPObjective`), extended-real Kullback–Leibler divergence `klDivReal` (positivity, coercivity, joint lower semicontinuity), $2 \times 2$ attenuation-KL Hessian non-convexity (`not_convexOn_klAttenuationReal`), and continuum `dataFidelity` (Section 2.2–2.3).
5. **`Papers/arxiv_2206_02908/OptimalPhotonCount.lean`** — Closed-form Lambert-$W$ optimal photon counts `optimalTotalPhotonCount` ($Y_{\boldsymbol{w}}$) and `optimalPhotonCount` ($y_{\boldsymbol{w}}$), Bregman global uniqueness (`optimalPhotonCount_identities_and_minimality`, Lemma 2.5), $\sigma = 2$ counterexample to unscaled Eq. (3.1) (`stepY_unscaled_not_optimal_for_sigma_two`), and scalar second-order KL Taylor bound (`klDivReal_exp_taylor_upper`).
6. **`Papers/arxiv_2206_02908/SimplexProjection.lean`** — Variable-metric Moreau decomposition (`variableMetricProx_moreau_identity`, Lemma 3.1 + sharpness counterexamples), weighted probability-simplex projection (`weightedSimplexProj_eq_max_sub_threshold`, Proposition 3.2 + interior-point counterexample), Lambert-$W$ Newton step (Section 3.2), unit-ball projection and primal-dual ROF step (Section 3.3), pure-material reinitialization (Section 3.5), exponential-sum proximal/Newton Hessian positivity (Appendix A), vector soft-thresholding and `lambertW_exp_sub_eq_div` (Appendix B).
7. **`Papers/arxiv_2206_02908/SimplexRegularizer.lean`** — Finite-measure embeddings (`lpToL1`, `matLpToL1`, `boxAdmissibleToLp`), `IsSimplexAdmissible`, `pureMaterialLp`, TV/purity regularizers `regR1`, `regR2`, `regAlphaBeta`, sharp lower bounds, $L^1$-lower semicontinuity, and global $\mathrm{BV}(\Omega) \cap L^\infty(\Omega) \hookrightarrow L^q(\Omega)$ compactness (`exists_subseq_tendsto_Lq_of_boxAdmissible_totalVariationOn_le`).
8. **`Papers/arxiv_2206_02908/VariationalModel.lean`** — Full variational energy `variationalEnergy` ($F(y, \boldsymbol{w})$), sharp and coarse lower bounds, direct-method existence of minimizers (`exists_minimizer_variationalEnergy`), sharp $L^\infty$ regularity (`exists_minimizer_variationalEnergy_memLp_top`), and $L^2$-data $L^\infty$-failure counterexample (`exists_L2_data_no_Linf_minimizer`, Theorem 2.6).
9. **`Papers/arxiv_2206_02908/WeightedROF.lean`** — Weighted ROF subproblem (`regR1L2`, `weightedL2Quad`, `weightedROFObj`), $L^2$-subdifferential predicate `IsSubgradientR1L2` with sequential demiclosedness, unique minimizer `weightedROFMinimizer`, and subgradient optimality (`isSubgradientR1L2_weightedROFMinimizer`).
10. **`Papers/arxiv_2206_02908/PhotonCountStability.lean`** — Attenuation Gram matrix `attenuationGramMatrix` and positive definiteness (`posDef_attenuationGramMatrix`, Lemma 3.4), continuum second-order KL Taylor bound (`klFidelity_taylor_upper`), strong $L^1$/$L^2$/$L^q$ continuity of $Y_{\boldsymbol{w}}$, $y_{\boldsymbol{w}}$, $\int \mathscr{I}(\boldsymbol{w}) g_i\,\mathrm{d}E$, and $\int y_{\boldsymbol{w}} g_i\,\mathrm{d}E$.
11. **`Papers/arxiv_2206_02908/Algorithm.lean`** — Uniform positivity and boundedness of $y_{\boldsymbol{w}}$ and backprojected weights (`exists_pos_lower_bound_backprojWeightedY`, `exists_upper_bound_backprojWeightedY`, Lemma 3.5), damped alternating minimization Algorithm 1 (`emStepW`, `dampedEMWSeq`, `dampedEMYSeq`, `dampedEMIterates`), and simplified/rearranged optimality conditions (`coeFn_emStepSubgrad_simplified`, `coeFn_emStepSubgrad_rearranged`).
12. **`Papers/arxiv_2206_02908/DampingBound.lean`** — Damping quadratic form `dampingQuadForm`, spectral norm `dampingQuadFormNorm`, descent/curvature terms `descentTermA` ($A_k^\varepsilon$) and `curvatureTermC` ($C_k$), lower bound on the damping ratio (`damping_lower_bound_of_Linf`, Lemma 3.6), and existence of a constant uniform feasible damping $\omega_* \in (0, 1)$ (`exists_uniform_feasible_damping`, Remark 3.7).
13. **`Papers/arxiv_2206_02908/MonotoneDescent.lean`** — $L^1$/$L^q$ compatibility lemmas, one-step and full-sequence monotone energy descent (`monotone_descent_step`, `monotone_descent_iterates`, Proposition 3.3), and summability/vanishing of $A_k^\varepsilon$ (`summable_descentTermA`, `tendsto_descentTermA_zero`).
14. **`Papers/arxiv_2206_02908/ConvergenceAnalysis.lean`** — Critical-point predicate `IsCriticalPointVariationalEnergy`, limit criticality (`dampedEM_limit_isCritical`), subsequential strong $L^1 \times (L^q)^{N_{\mathrm{mat}}}$ convergence (`dampedEM_subseq_converges_and_critical`, `dampedEM_constant_damping_converges`, Theorem 3.8), concrete 2D circular CT joint non-vacuity witness (`circularCT2D_joint_convergence_witness`), and counterexample to the literal Step-1 coercivity inequality (`not_paper_coercivity_bound_circularCT2D`).

## Source-to-Lean Correspondence

| Paper item (`arXiv:2206.02908v1`) | Primary Lean declarations (`Papers.arxiv_2206_02908`) | Module |
|:--- |:--- |:--- |
| Definition 2.1 | `divXRayRaw`, `divXRay`, `IsSmoothSourceCurve`, `rayMeasure` | `ForwardOperator.lean`, `ForwardOperators.lean` |
| Lemma 2.2 | `divXRayDual`, `divXRay_dual_pairing`, `inner_divXRayDual_eq_inner_divXRay`, `divXRay_nonneg`, `divXRayDual_nonneg`, `norm_divXRay_top_le_diam`, `divXRay_const_one_ne_zero` | `ForwardOperators.lean` |
| Definition 2.3 | `expectedIntensityGen`, `polyCTForwardGen`, `expectedIntensity`, `polyCTForward` | `PolyCTForward.lean` |
| Lemma 2.4 | `lipschitz_expectedIntensity_L1`, `continuousOn_expectedIntensity_L1`, `lipschitz_polyCTForward_L1`, `continuousOn_polyCTForward_L1` | `PolyCTForward.lean` |
| Section 2.2 MAP & KL model | `neg_log_posterior_eq_discreteMAPObjective`, `klDivReal`, `dataFidelity`, `regR1`, `regR2`, `regAlphaBeta`, `variationalEnergy` | `DataFidelity.lean`, `SimplexRegularizer.lean`, `VariationalModel.lean` |
| Section 2.3 KL non-convexity | `hessianMatrix_klAttenuationReal`, `det_hessianMatrix_klAttenuationReal`, `not_convexOn_klAttenuationReal` | `DataFidelity.lean` |
| Lemma 2.5 | `optimalTotalPhotonCount`, `optimalPhotonCount`, `optimalPhotonCount_identities_and_minimality` | `OptimalPhotonCount.lean` |
| Theorem 2.6 (existence & regularity) | `exists_minimizer_variationalEnergy`, `exists_minimizer_variationalEnergy_memLp_top`, `exists_L2_data_no_Linf_minimizer` | `VariationalModel.lean` |
| Section 3.1 & Algorithm 1 | `emStepW`, `dampedEMWSeq`, `dampedEMYSeq`, `weightedROFMinimizer`, `stepY_unscaled_not_optimal_for_sigma_two` | `WeightedROF.lean`, `Algorithm.lean`, `OptimalPhotonCount.lean` |
| Section 3.2 Lambert-$W$ Newton | `lambertWRootFun_eq_zero_iff`, `sub_div_deriv_eq_lambertWNewtonStep`, `lambertWNewtonStep_fixedPoint`, `lambertWNewtonInit_pos` | `SimplexProjection.lean` |
| Section 3.3 | `projUnitBall_eq_proximalMap`, `isMinOn_pdRofPrimalObj_iff` | `SimplexProjection.lean` |
| Lemma 3.1 | `variableMetricProx_moreau_identity`, `not_moreau_identity_of_posSemidef_singular`, `empty_variableMetricProxSet_of_not_lsc` | `SimplexProjection.lean` |
| Proposition 3.2 | `weightedSimplexProj_eq_max_sub_threshold`, `no_nonzero_threshold_index_for_interior_simplex_point` | `SimplexProjection.lean` |
| Section 3.5 | `effectiveAttenuation`, `reinitPureMaterial`, `reinitPureMaterial_single_eq_self` | `SimplexProjection.lean` |
| Proposition 3.3 | `klFidelity_taylor_upper`, `monotone_descent_step`, `monotone_descent_iterates`, `summable_descentTermA` | `PhotonCountStability.lean`, `MonotoneDescent.lean` |
| Lemma 3.4 (positivity of $G$) | `attenuationGramMatrix`, `posDef_attenuationGramMatrix` | `PhotonCountStability.lean` |
| Lemma 3.5 | `exists_pos_lower_bound_optimalPhotonCount`, `exists_pos_lower_bound_backprojWeightedY`, `exists_upper_bound_backprojWeightedY` | `Algorithm.lean` |
| Lemma 3.6 | `damping_lower_bound_of_weights`, `damping_lower_bound_ratio_of_weights`, `damping_lower_bound_of_Linf` | `DampingBound.lean` |
| Remark 3.7 | `dampingQuadFormNorm_le_of_le`, `exists_uniform_feasible_damping` | `DampingBound.lean` |
| Theorem 3.8 | `dampedEM_limit_isCritical`, `dampedEM_subseq_converges_and_critical`, `dampedEM_constant_damping_converges`, `circularCT2D_joint_convergence_witness`, `not_paper_coercivity_bound_circularCT2D` | `ConvergenceAnalysis.lean` |
| Appendix A–B pointwise operators | `expVecProxObj_unique_minimizer_eq_proximalMap`, `posDef_expVecNewtonHessian`, `vecSoftThreshold_unique_minimizer`, `admmXUpdate_unique_minimizer`, `lambertW_exp_sub_eq_div` | `SimplexProjection.lean` |

## Verification

On a clean repository state, verify from the workspace root with:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2206_02908'
lake exe axioms --module 'Papers.arxiv_2206_02908'
```
