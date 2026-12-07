# Projection Pursuit Adaptation on Polynomial Chaos Expansions (`arXiv:2211.13420`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record two statement discrepancies in the compiled LaTeX source
`PPA.tex` of Xiaoshu Zeng and Roger Ghanem, *Projection pursuit
adaptation on polynomial chaos expansions*, *Comput. Methods Appl. Mech. Engrg.* **405** (2023),
115845 (`arXiv:2211.13420v1`, submitted 2022-11-24). Each
item cites the exact compiled location, describes the discrepancy, references a compiling Lean
counterexample on canonical carriers, and links to the amended formulation.

---

### 1. Index Shift in Classical Gaussian Adaptation (Algorithm 1, Section 2.2.2)

* **Source location**: `PPA.tex`, Section 2.2.2 ("Classical Gaussian adaptation"), lines 278–299,
  Algorithm 1 (specifically lines 292–295).
* **Printed statement**: After setting the first row of $\bm{A} \in \mathbb{R}^{d \times d}$ from
  the first-order Gaussian coefficients $\{Y_{\bm{e}_i}\}_{i=1}^d$ via $\eta_1 = \sum_{i=1}^d
  Y_{\bm{e}_i} \xi_i$ and ranking $\{|Y_{\bm{e}_i}|\}$ in descending order with original coordinate
  indices $\{\kappa_j\}_{j=1}^d$, Algorithm 1 specifies:
  > For $j = 2, \ldots, d$ construct the $j^{\text{th}}$ row of $\bm{A}$ such that
  > $\eta_j = \xi_{\kappa_{j-1}}$. Perform Gram-Schmidt procedure on $\bm{A}$ to make it a rotation
  > matrix.
* **Note**: Indexing rows $j = 2, \dots, d$ by $\kappa_{j-1}$ inserts the $d-1$
  standard basis vectors $\bm{e}_{\kappa_1}, \dots, \bm{e}_{\kappa_{d-1}}$ and omits the
  least-sensitive coordinate $\bm{e}_{\kappa_d}$. Whenever at least one first-order PCE coefficient
  vanishes ($Y_{\bm{e}_i} = 0$), the descending sort places a zero entry at the final position
  $Y_{\bm{e}_{\kappa_d}} = 0$, so the first row $\sum_{i=1}^d Y_{\bm{e}_i} \bm{e}_i =
  \sum_{m=1}^{d-1} Y_{\bm{e}_{\kappa_m}} \bm{e}_{\kappa_m}$ lies in the linear span of rows
  $2, \dots, d$. Consequently, the pre-Gram–Schmidt rows are linearly dependent and normalized
  Gram–Schmidt produces a zero row rather than an orthogonal rotation matrix $\bm{A}\bm{A}^{\mathsf{T}}
  = \bm{I}_d$. (For example, when $d = 2$ and $Y(\bm{\xi}) = \xi_1$, one has
  $(Y_{\bm{e}_1}, Y_{\bm{e}_2}) = (1, 0)$ with $\kappa_1 = 1$, so row 1 and row 2 of the raw matrix
  both equal $(1, 0)$.)
* **Compiling Lean counterexample**:
  `Papers.arxiv_2211_13420.classicalRawMatrix_degenerate_fin2` in
  `Papers/arxiv-2211.13420/ClassicalGaussianAdaptation.lean` (along with the exact
  characterization `Papers.arxiv_2211_13420.linearIndependent_classicalRawRows_iff`, proving
  linear independence of the printed raw rows if and only if $\forall i,\, v_i \neq 0$). On
  $L^2(\gamma^2)$ with $Y = \psi_{\bm{e}_0}$, $v = (1, 0) \neq 0$, yet row `0` and row `1` of
  `classicalRawRows v` coincide, `classicalAdaptMatrix v 1 = 0`, and
  `classicalAdaptMatrix v * (classicalAdaptMatrix v)ᵀ ≠ 1`.
* **Formalization**: Replacing $\kappa_{j-1}$ (`k.castSucc`) by $\kappa_j$ (`k.succ`) for
  $j = 2, \dots, d$ drops the most-sensitive coordinate $\bm{e}_{\kappa_1}$ (whose coefficient
  $Y_{\bm{e}_{\kappa_1}}$ is guaranteed nonzero whenever $v \neq 0$) instead of $\bm{e}_{\kappa_d}$.
  This is formalized as `Papers.arxiv_2211_13420.repairedClassicalRawRows` and
  `Papers.arxiv_2211_13420.repairedClassicalAdaptMatrix`, with
  `Papers.arxiv_2211_13420.linearIndependent_repairedClassicalRawRows_iff` proving linear
  independence if and only if $v \neq 0$ and
  `Papers.arxiv_2211_13420.repairedClassicalAdaptMatrix_mul_transpose` proving
  `repairedClassicalAdaptMatrix v * (repairedClassicalAdaptMatrix v)ᵀ = 1` for every nonzero $v$
  (while `Papers.arxiv_2211_13420.classicalAdaptMatrix_mul_transpose` also records orthogonality
  of the printed construction under the stronger condition $\forall i,\, v_i \neq 0$).

---

### 2. Unshifted Target Vector in the Stage-Wise PPA WLS Update (Eq. (37), Section 3.2)

* **Source location**: `PPA.tex`, Section 3.2 ("Integration of projection pursuit and basis
  adaptation"), lines 520–529, comparing Eq. (36) (lines 521–524) with
  lines 525–529 and Eq. (37) (lines 527–529).
* **Printed statement**: Substituting the multivariate first-order Taylor expansion
  Eq. (35) into Eq. (34) yields Eq. (36):
  $$\arg\min_{\bm{c}_r} \sum_{i=1}^N \left(\frac{\partial g_r(\bm{z}_{\mathrm{old}}^i)}{\partial
    z_{r,\mathrm{old}}^i}\right)^2 \left[\left(\bm{c}_{r,\mathrm{old}}^{\mathsf{T}} \bm{x}^i +
    \frac{y^i - g_r(\bm{z}_{\mathrm{old}}^i)}{\partial g_r(\bm{z}_{\mathrm{old}}^i) / \partial
    z_{r,\mathrm{old}}^i}\right) - \bm{c}_r^{\mathsf{T}} \bm{x}^i\right]^2.$$
  Immediately afterward, lines 525–529 state:
  > Again, the optimization problem (36) can be solved by the weighted least
  > squares regression with target $\hat{u} = \frac{y^i - g_r(\bm{z}_{\mathrm{old}}^i)}{\partial
  > g_r(\bm{z}_{\mathrm{old}}^i)/\partial z_{r,\mathrm{old}}^i}$, regressors $\bm{x}^i$, weight
  > $\hat{\omega} = (\partial g_r(\bm{z}_{\mathrm{old}}^i)/\partial z_{r,\mathrm{old}}^i)^2$, and no
  > bias term. ... $\arg\min_{\bm{c}_r} \|\hat{\bm{u}} - \bm{X}\bm{c}_r\|_{\hat{\bm{W}}}^2 =
  > (\bm{X}^{\mathsf{T}} \hat{\bm{W}} \bm{X})^{-1} \bm{X}^{\mathsf{T}} \hat{\bm{W}} \hat{\bm{u}}$.
* **Note**: In contrast to Section 3.1 line 450 (where the analogous univariate
  PPR target $u$ retains the shift $\bm{c}_{j,\mathrm{old}}^{\mathsf{T}} \bm{x}^i$), line 525 omits
  $\bm{c}_{r,\mathrm{old}}^{\mathsf{T}} \bm{x}^i$ from $\hat{u}$ while Eq. (37) still
  minimizes $\|\hat{\bm{u}} - \bm{X}\bm{c}_r\|_{\hat{\bm{W}}}^2$ over the updated direction
  $\bm{c}_r$ rather than over the Gauss–Newton step increment $\Delta \bm{c}_r = \bm{c}_r -
  \bm{c}_{r,\mathrm{old}}$. At a zero-residual fixed point where $y^i = g_r(\bm{z}_{\mathrm{old}}^i)$
  for all $i$ and $\bm{c}_{r,\mathrm{old}} \neq \bm{0}$ with invertible $\bm{X}^{\mathsf{T}}
  \hat{\bm{W}} \bm{X}$, the printed formula gives $\hat{\bm{u}} = \bm{0}$ and hence returns
  $(\bm{X}^{\mathsf{T}} \hat{\bm{W}} \bm{X})^{-1}\bm{X}^{\mathsf{T}} \hat{\bm{W}} \hat{\bm{u}} =
  \bm{0} \neq \bm{c}_{r,\mathrm{old}}$, strictly increasing the linearized objective
  Eq. (36).
* **Compiling Lean counterexample**:
  `Papers.arxiv_2211_13420.unshifted_ppa_wls_counterexample` in
  `Papers/arxiv-2211.13420/PpaGaussNewtonAndGramSchmidt.lean`. For $r = 1 \to 2$, $d = 2$, $N = 2$,
  $\bm{X} = \bm{I}_2$, $\bm{C}_1 = \begin{bmatrix} 1 & 0 \end{bmatrix}$, $\bm{c}_{\mathrm{old}} =
  (0, 1)$, $g(z_0, z_1) = z_0 + z_1$, and $y = (1, 1)$, the stacked projection matrix is orthogonal,
  $\bm{c}_{\mathrm{old}}$ uniquely minimizes `ppaLinearizedLoss` with value `0`, and `wlsEstimate`
  with the shifted target `ppaWlsTarget` recovers $\bm{c}_{\mathrm{old}}$, whereas `wlsEstimate` with
  the unshifted target `ppaWlsIncrementTarget` evaluates to $(0, 0) \neq \bm{c}_{\mathrm{old}}$ with
  linearized loss $1 > 0$.
* **Formalization**: Formalized both targets explicitly: `Papers.arxiv_2211_13420.ppaWlsTarget`
  (including the shift $\bm{c}_{r,\mathrm{old}}^{\mathsf{T}} \bm{x}^i$ from
  Eq. (36)) and `Papers.arxiv_2211_13420.ppaWlsIncrementTarget` (the
  unshifted ratio on line 525). Unconditional global-minimizer equivalence for
  Eq. (36) is proved in
  `Papers.arxiv_2211_13420.isMinOn_ppaLinearizedLoss_iff_wlsObjective` and
  `Papers.arxiv_2211_13420.isMinOn_ppaLinearizedLoss_iff_eq_wlsEstimate`, and the exact affine
  relationship between the two estimators is proved in
  `Papers.arxiv_2211_13420.wlsEstimate_ppaWlsTarget_eq_add_increment`:
  $$\mathrm{wlsEstimate}(\bm{X}, \hat{\bm{\omega}}, \bm{u}_{\mathrm{shifted}}) =
    \bm{c}_{r,\mathrm{old}} + \mathrm{wlsEstimate}(\bm{X}, \hat{\bm{\omega}}, \hat{\bm{u}})$$
  whenever $\det(\bm{X}^{\mathsf{T}} \hat{\bm{W}} \bm{X})$ is invertible.

## Source & Attribution

- **Title**: *Projection pursuit adaptation on polynomial chaos expansions*
- **Author(s)**: Xiaoshu Zeng, Roger Ghanem
- **Copyright**: Copyright © 2022 Xiaoshu Zeng, Roger Ghanem (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2211.13420 (`arXiv:2211.13420v1`); DOI: https://doi.org/10.1016/j.cma.2022.115845; Comput. Methods Appl. Mech. Engrg. 405 (2023) 115845
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

* **Publication**: *Computer Methods in Applied Mechanics and Engineering* **405** (2023), 115845
  (`DOI: 10.1016/j.cma.2022.115845`)
* **arXiv Source**: `arXiv:2211.13420v1` (`PPA.tex`, submitted 2022-11-24)
* **Umbrella Module**: `Papers.arxiv_2211_13420` (`Papers/arxiv-2211.13420.lean`)

## Scope

* All mathematical definitions, identities, variational/least-squares characterizations, Taylor
  linearizations, Gram–Schmidt orthogonality maintenance properties, isoprobabilistic
  transformations, density-to-distribution convergence theorems, and analytical benchmark formulas
  across Sections 2.1–2.2, 3.1–3.2, and 4.1–4.2 of `PPA.tex` are formalized.
* In Section 4 ("Applications"), empirical Monte Carlo histogram curves and the external commercial
  finite-element structural dynamics solver generating impulse-response acceleration/velocity time
  histories (Figures 1–16) are numerical simulation experiments rather than formal theorems and lie
  outside the scope of formal proof. Every closed-form equation, parameter law, physical domain
  property, PCE term count, and quadrature count in Sections 4.1–4.2 is proved.

## Section-to-Module Mapping

| Paper Section (`PPA.tex`) | Lean Module | Mathematical Highlights |
|:--- |:--- |:--- |
| Section 2.1 (lines 200–236, Eqs. (2), (3), (5)) & Section 4.1 term counts (line 664) | `Papers/arxiv-2211.13420/PolynomialChaos.lean` | Degree-bounded multi-index set `pceIndexSet` of cardinality $\binom{d+p}{p}$ (`120` at $(7,3)$, `35` at $(4,3)$); multivariate probabilists' Hermite polynomials `hermiteMvPoly` and normalized $L^2(\gamma^d)$-orthonormal basis `normHermiteFun`; truncated PCE `truncatedPCE` and pullback `truncatedPCEOn`; best $L^2$ approximation, Parseval's identity, and mean-square convergence as $p \to \infty$; empirical OLS PCE regression (`pceDesignMatrix`, `pceOlsObjective`, `pceOlsCoeffs`). |
| Section 2.2.1 (lines 239–269, Eqs. (8), (11)) | `Papers/arxiv-2211.13420/BasisAdaptation.lean` | Row-orthonormality equivalences (`A * Aᵀ = 1`); rotational and projection invariance of the standard product Gaussian measure (`measurePreserving_mulVec_gaussian`, `hasLaw_mulVec_of_rowOrthonormal`) and isometric $L^2$ pullback `rowOrthonormalL2Isometry`; unitary equivalence `rotatedL2Equiv`, rotated QoI `rotatedPCE`, and rotated Hilbert basis `rotatedHilbertBasis`; invariance of `pceSubmodule d p` and commutation with `truncatedPCE`; forward and backward coefficient transfer and Parseval invariance. |
| Section 2.2.2 (lines 270–302, Eq. (12), Algorithm 1) | `Papers/arxiv-2211.13420/ClassicalGaussianAdaptation.lean` | First-order Gaussian coefficients `gaussianCoeffs` and descending magnitude permutation `sensitivityPerm`; Algorithm 1 (`classicalAdaptMatrix`), sparse degeneracy analysis (`classicalRawMatrix_degenerate_fin2`), and repaired indexing (`repairedClassicalAdaptMatrix`) with first-order energy concentration in $\eta_1$. |
| Section 2.2.2 (lines 303–324, Eqs. (14), (15)) | `Papers/arxiv-2211.13420/ReducedAdaptationAndStopping.lean` | Reduced $r$-dimensional adaptation via `subRowMatrix`, `zeroPadVec`, `zeroPadLift`, `zeroPadAdaptedQoI`, and `liftAdaptedCoeffs`; coefficient and Gaussian KDE `relL2Diff` stopping criteria. |
| Section 2.2.3 (lines 326–408, Eqs. (17), (18), Figure 1) | `Papers/arxiv-2211.13420/AcceleratedAdaptation.lean` | Method 1 first-order projection (`projFirstOrderForward`, `projFirstOrderBack`, `gaussianCoeffs_rowOrthonormalL2Isometry_truncatedPCE_one`, `rankOneGaussianCoeffError_eq`, `correctOrderOneCoeffs`, `zeroPadAdaptedQoI_bias_and_method1_correction_witness`) and Method 2 sequentially optimized adaptation (`soaL2Objective`, `soaL2Objective_eq_reduced_sub_of_mem_rowSpan`, `soaStageStep`, `soaConverged`). |
| Section 3.1 (lines 413–460, Eqs. (27)–(30)) | `Papers/arxiv-2211.13420/ProjectionPursuitRegression.lean` | General weighted least squares (`wlsObjective`, `wlsGramMatrix`, `wlsRhs`, `wlsEstimate`) via $\sqrt{\omega}$-rescaled OLS reduction; additive ridge expansion `pprEval`, greedy stage residual `pprResidual`, and stage loss `pprStageLoss` with loss non-increase; chain rule `hasFDerivAt_comp_dotProduct`, Taylor remainder `isLittleO_sub_pprLinearizedPred`, and unconditional Gauss–Newton WLS minimizer equivalence (`isMinOn_pprLinearizedLoss_iff_wlsObjective`). |
| Section 3.2 (lines 463–519, Eqs. (33)–(35)) & Section 4.2.1 (line 866) | `Papers/arxiv-2211.13420/PpaObjectiveAndTaylor.lean` | Orthonormal projection matrices (`ppaProj`, `ppaProjMatrix`), smooth multivariate PCE evaluation `adaptedPceEval` with explicit Fréchet derivative `hasFDerivAt_adaptedPceEval`, and fixed-direction PCE OLS reduction; stage-$r$ row extension `appendRow` and single-coordinate Taylor collapse (`appendRow_mulVec_sub_eq_single`, `hasFDerivAt_ppaStagePred`, `hasFDerivAt_ppaStageAdaptedPce`); univariate-PCE PPR specialization (`pprUnivariatePceEval`), embedding `exists_adaptedPceEval_eq_pprEval_univariatePce`, and strict cross-term separation `exists_adaptedPceEval_not_pprEval_fin2`; multi-QoI design matrix and Gram-inverse reuse (`ppaMultiQoi_shared_design`). |
| Section 3.2 (lines 520–565, Eqs. (36), (37), Algorithm 2) | `Papers/arxiv-2211.13420/PpaGaussNewtonAndGramSchmidt.lean` | Gauss–Newton WLS reduction (`ppaWlsTarget` vs. `ppaWlsIncrementTarget`, `unshifted_ppa_wls_counterexample`); Gram–Schmidt orthogonality maintenance (`gramSchmidtAppendRow`), general Algorithm 2 inner-loop step (`ppaInnerStepProj`, `ppaInnerStepCoeffs`, `ppaInnerStep_fixedPoint_of_exact_fit`), and concrete stage-wise PPA witness (`ppa_algorithm_stage_witness`). |
| Section 3.1 (line 457) & Section 4.1 (lines 571–663) | `Papers/arxiv-2211.13420/IsoprobabilisticAndConvergence.lean` | Forward input-to-Gaussian (`toStandardGaussian`, `toStandardGaussianPi`) and inverse Gaussian-to-uniform (`normalToUniform`) / moment-matched Gaussian-to-lognormal (`normalToLogNormal`) isoprobabilistic transformations; discrete relative $\ell^2$ difference `relL2Diff`; Gaussian Parzen–Rosenblatt KDE regularity (`isDensityKernel_gaussianPDFReal`, `isSecondOrderKernel_gaussianPDFReal`, `memLp_parzenRosenblattKDE_gaussian`) and $L^2(\mathbb{R})$-to-$L^1$/uniform-CDF/weak-law convergence (`tendsto_l1_and_cdf_and_law_of_l2_density`). |
| Sections 4.1–4.2 (lines 569–768, Section 4, Eq. (38), Tables 1–2) | `Papers/arxiv-2211.13420/BenchmarkModels.lean` | Analytical borehole flow model `boreholeFlow` (positivity, strict monotonicity/antitonicity in all 7 inputs, $C^\infty$ smoothness on `boreholeDomain`, joint Table 1 pushforward); 24D space-structure lognormal transform `spaceStructureGaussianTransform` and pilot quadrature counts (`pilotQuadraturePoints 24 = 49`). |
| Cross-section synthesis | `Papers/arxiv-2211.13420/IntendedDomainWitnesses.lean` | Joint non-vacuity witnesses on concrete $d \in \{2, 3, 7, 24\}$ domains connecting basis rotation, repaired classical adaptation, stopping criteria, nonlinear stage-wise PPA with Gram–Schmidt maintenance, multi-QoI reuse, borehole physics, concrete KDE weak convergence, and univariate-PPR vs. multivariate-PPA separation. |

## Verification

From the repository root, build and check the umbrella module with:

```bash
lake build
lake exe runLinter --no-build
lake env .lake/build/bin/module-system 'Papers.arxiv_2211_13420'
```

See `## Formalization Notes` for statement discrepancies identified during formalization along with
their counterexamples and amended formulations.
