# Functionals with Extrema at Reproducing Kernels (`arXiv:2203.12349v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Aleksei Kulikov, *"Functionals with extrema at reproducing kernels"*,
Geometric and Functional Analysis 32 (2022), 938–949 (`arXiv:2203.12349v1`).

## Source & Attribution

- **Title**: *Functionals with extrema at reproducing kernels*
- **Author(s)**: Aleksei Kulikov
- **Copyright**: Copyright © 2022 Aleksei Kulikov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2203.12349 (`arXiv:2203.12349v1`); DOI: https://doi.org/10.1007/s00039-022-00608-5; Geometric and Functional Analysis
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

- **Explicit $G(0^+) = 0$ and Bochner integrability hypotheses in Theorems 1.1 and 1.2 (`main.tex:346, 357`)**:
  In the source paper, Theorems 1.1 and 1.2 state the extremal inequalities for general increasing (respectively convex) functions $G : [0, \infty) \to \mathbb{R}$, observing in the proofs (`main.tex:346, 357`) that if $\lim_{t \to 0^+} G(t) \ne 0$ then the hyperbolic integral diverges to $\pm \infty$, so the finite-value comparison restricts to $\lim_{t \to 0^+} G(t) = 0$.
  - In Lean, this convention is made explicit via `hG0 : Tendsto G (𝓝[>] 0) (𝓝 0)` in [`hardy_functional_lintegral_le`](Papers/arxiv_2203_12349/HardyWeakType.lean), [`hardy_functional_integral_le`](Papers/arxiv_2203_12349/HardyWeakType.lean), [`bergman_functional_integral_le`](Papers/arxiv_2203_12349/BergmanConvex.lean), and [`bergman_functional_integral_le_of_monotone`](Papers/arxiv_2203_12349/BergmanConvex.lean), while the divergent cases $\lim_{t \to 0^+} G(t) > 0$ and $< 0$ are formalized separately in `hardy_lintegral_eq_top_of_tendsto_pos`, `hardy_lintegral_neg_eq_top_of_tendsto_neg` (`HardyWeakType.lean`), `bergman_lintegral_eq_top_of_tendsto_pos`, and `bergman_lintegral_neg_eq_top_of_tendsto_neg` (`BergmanExtrema.lean`).
  - Because Mathlib's Bochner integral `∫` evaluates to `0` on non-integrable functions, the Bochner-integral statements [`hardy_functional_integral_le`](Papers/arxiv_2203_12349/HardyWeakType.lean) and [`bergman_functional_integral_le`](Papers/arxiv_2203_12349/BergmanConvex.lean) include explicit `Integrable` hypotheses (`hG_1` at `hardyConstOne`, and `hG_f`, `hG_1` for general convex `G`). These integrability hypotheses are omitted in the `ENNReal` Lebesgue-integral formulation [`hardy_functional_lintegral_le`](Papers/arxiv_2203_12349/HardyWeakType.lean) (Theorem 1.1) and automatically discharged for monotone convex `G` in [`bergman_functional_integral_le_of_monotone`](Papers/arxiv_2203_12349/BergmanConvex.lean) and [`bergman_functional_lintegral_le_of_monotone`](Papers/arxiv_2203_12349/BergmanConvex.lean) (Theorem 1.2).

- **Missing square in multidimensional Hardy inequality Eq. (5.2) (`main.tex:428` of `arXiv:2203.12349v1`)**:
  Equation (5.2) in Section 5 prints
  $$\sum_{n_1, \ldots, n_k \ge 0} \frac{|a_{n_1, n_2, \ldots, n_k}|^2}{c_{2/p}(n_1)\cdots c_{2/p}(n_k)} \le \|f\|_{H^p(\mathbb{D}^k)},$$
  omitting the square on $\|f\|_{H^p(\mathbb{D}^k)}$ on the right-hand side (in contrast to the 1D inequality Eq. (5.1) at line 422 and Theorem 5.1 at line 434, both of which carry the square).
  - **Refutation of the literal unsquared print statement**: [`Papers.arxiv_2203_12349.not_polydisc_coeff_le_norm_without_sq`](Papers/arxiv_2203_12349/HelsonInduction.lean) proves under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) that for every $0 < p < 2$ and every dimension $d \in \mathbb{N}$, the inequality without the square fails, witnessed explicitly by the constant function $f(z) \equiv 2$ (where the left-hand side equals $4$ and $\|f\|_{H^p(\mathbb{D}^d)} = 2$). Non-vacuity of `PolydiscHardy p d` is witnessed by [`Papers.arxiv_2203_12349.exists_polydiscHardy_unit`](Papers/arxiv_2203_12349/CoefficientEstimates.lean).
  - **Sharp repair and downstream completion**: [`Papers.arxiv_2203_12349.polydiscHardy_coeff_ineq`](Papers/arxiv_2203_12349/CoefficientEstimates.lean), [`Papers.arxiv_2203_12349.summable_polydiscHardy_coeff`](Papers/arxiv_2203_12349/CoefficientEstimates.lean), and [`Papers.arxiv_2203_12349.tsum_polydiscHardy_coeff_ineq`](Papers/arxiv_2203_12349/CoefficientEstimates.lean) prove the repaired inequality with $\|f\|_{H^p(\mathbb{D}^d)}^2$ on the right-hand side, and [`Papers.arxiv_2203_12349.dirichletPoly_coeff_ineq`](Papers/arxiv_2203_12349/CoefficientEstimates.lean) proves the downstream Dirichlet polynomial coefficient inequality (Theorem 5.1) in full.

## Modules & Source Correspondence

All paper-specific declarations live in `namespace Papers.arxiv_2203_12349` across the following modules, re-exported by [`Papers/arxiv-2203.12349.lean`](Papers/arxiv_2203_12349/):

| Module | Paper Section & Content | Key Declarations |
| --- | --- | --- |
| [`WeightedBergman.lean`](Papers/arxiv_2203_12349/WeightedBergman.lean) | §1 Def. 2: hyperbolic measure $m$, weighted Bergman spaces $A^p_\alpha$ | `hypMeasure`, `weightedBergmanMeasure`, `WeightedBergman`, `WeightedBergman.norm_constOne` |
| [`WeightedBergmanKernel.lean`](Papers/arxiv_2203_12349/WeightedBergmanKernel.lean) | §1 Eq. (1.1), boundary decay, Möbius invariance, reproducing kernels, $A^2_\alpha$ Parseval | `WeightedBergman.moebiusAct`, `WeightedBergman.reproKernel`, `WeightedBergman.weightedBergman_point_bound`, `WeightedBergman.hasSum_norm_sq_weightedBergman_two` |
| [`HardySpaces.lean`](Papers/arxiv_2203_12349/HardySpaces.lean) | §1 Def. 1, Eq. (1.2), Möbius invariance, $H^2$ Blaschke majorant reduction | `hardyConstOne`, `hardyMoebiusAct`, `hardyReproKernel`, `hardy_point_bound`, `tendsto_hardy_weight_zero` |
| [`HardyRadialDilation.lean`](Papers/arxiv_2203_12349/HardyRadialDilation.lean) | §1 Strong radial dilation approximation $f_r \to f$ in $H^p$ ($0 < p < \infty$) | `exists_zeroFree_diskHardySpaceTwo_majorant`, `tendsto_norm_sub_hardyRadDil` |
| [`HardyBergmanLimit.lean`](Papers/arxiv_2203_12349/HardyBergmanLimit.lean) | §1 (`main.tex:220, 326`) Limit $\lim_{\alpha \to 1^+} \|f\|_{A^{p\alpha}_\alpha} = \|f\|_{H^p}$ | `hardyToWeightedBergman`, `tendsto_norm_rpow_hardyToWeightedBergman`, `tendsto_norm_hardyToWeightedBergman` |
| [`RegularLevelCurves.lean`](Papers/arxiv_2203_12349/RegularLevelCurves.lean) | §2 Regular level-curve decomposition and arc-length/Hausdorff measure identities | `exists_regularLevel_curvesOn`, `exists_regularLevel_curves` |
| [`SuperlevelMeasure.lean`](Papers/arxiv_2203_12349/SuperlevelMeasure.lean) | §2 Hyperbolic superlevel distribution $\mu(t)$ and coarea derivative bound | `superlevelWeight`, `hypDistFun`, `continuousOn_hypDistFun`, `ae_hyp_levelIntegral_le_ofReal_neg_deriv` |
| [`SuperlevelMonotonicity.lean`](Papers/arxiv_2203_12349/SuperlevelMonotonicity.lean) | §2 **Theorem 2.1**: Monotonicity of $t^{1/b}(\mu(t) + 1)$ | `monotoneFunc`, `antitoneOn_monotoneFunc`, `monotoneFunc_const_one_eq_one` |
| [`HardyWeakType.lean`](Papers/arxiv_2203_12349/HardyWeakType.lean) | §3 **Theorem 3.1**, **Remark 3.2**, **Theorem 1.1**, Hardy–Bergman contractivity | `hardy_weakType_bound`, `hardy_weakType_eq_reproKernel`, `tendsto_mul_hypDistFun_add_one`, `sSup_mul_hypDistFun_add_one`, `hardy_lintegral_eq_stieltjes`, `hardy_functional_integral_le`, `hardy_functional_integral_reproKernel`, `norm_hardyToWeightedBergman_le` |
| [`StarShapedMax.lean`](Papers/arxiv_2203_12349/StarShapedMax.lean) | §4 **Lemma 4.1** (Eq. (4.3)), $C(x_0)$, $A(x_0)$, **Remark 4.2** | `integral_mul_le_const_of_integral_le_mul_self`, `bergmanConstProfile`, `bergmanMaxProfile`, `monotoneOn_bergmanMaxProfile` |
| [`BergmanExtrema.lean`](Papers/arxiv_2203_12349/BergmanExtrema.lean) | §4 Star-shaped Bergman functional extremum (**Remark 4.2**) | `integral_hypDistFun_weightedBergman`, `bergmanChangeOfVar_norm_identity`, `bergman_functional_le_maxProfile_of_starShaped`, `bergman_integral_eq_reproKernel` |
| [`BergmanConvex.lean`](Papers/arxiv_2203_12349/BergmanConvex.lean) | §4 **Theorem 1.2**, **Remark 4.3** (uniqueness), Bergman-to-Bergman contractivity, `DiskWeightedBergmanSpace` bridge | `bergman_functional_integral_le`, `bergman_functional_lintegral_le_of_monotone`, `bergman_functional_eq_iff_reproKernel_of_strictConvex`, `bergmanToWeightedBergman`, `norm_bergmanToWeightedBergman_le`, `ofDiskWeightedBergmanSpace`, `toDiskWeightedBergmanSpace` |
| [`DirichletBohr.lean`](Papers/arxiv_2203_12349/DirichletBohr.lean) | §5 Weights $c_\alpha(n)$, zeta coefficients $d_\alpha(n)$, Bohr correspondence | `genBinom`, `integral_rpow_mul_one_sub_rpow_eq_inv_genBinom`, `divisorCoeff`, `ofReal_tsum_divisorCoeff_div_rpow_eq_riemannZeta_cpow`, `dirichletPoly`, `dirichletHardyNorm`, `bohrHardy`, `dirichletHardyNorm_dirichletPoly_eq_norm_bohrHardy` |
| [`HelsonInduction.lean`](Papers/arxiv_2203_12349/HelsonInduction.lean) | §5 Multidimensional Helson induction and refutation of unsquared Eq. (5.2) | `polydiscTaylorCoeff`, `polydiscPoly_coeff_ineq_of_oneDim`, `not_polydisc_coeff_le_norm_without_sq` |
| [`CoefficientEstimates.lean`](Papers/arxiv_2203_12349/CoefficientEstimates.lean) | §1 **Corollary 1.3**, §5 unconditional Eq. (5.1), sharpness, repaired Eq. (5.2), **Theorem 5.1** | `norm_bergmanToWeightedBergman_le_and_hardy`, `corollary_1_3_constOne_smul_eq`, `corollary_1_3_reproKernel_eq`, `finset_hardy_coeff_ineq`, `tsum_hardy_coeff_ineq`, `iteratedDeriv_hardyReproKernel`, `tsum_hardyReproKernel_coeff_eq`, `polydiscHardy_coeff_ineq`, `tsum_polydiscHardy_coeff_ineq`, `dirichletPoly_coeff_ineq`, `exists_polydiscHardy_unit` |

Reusable paper-independent hyperbolic isoperimetric infrastructure was also contributed to [`PaperLib/Geometry/Hyperbolic/PoincareIsoperimetric/`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Geometry/Hyperbolic/PoincareIsoperimetric/Inequality.lean):
- [`PaperLib.Geometry.Hyperbolic.PoincareIsoperimetric.Measure`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Geometry/Hyperbolic/PoincareIsoperimetric/Measure.lean)
- [`PaperLib.Geometry.Hyperbolic.PoincareIsoperimetric.CayleyTransfer`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Geometry/Hyperbolic/PoincareIsoperimetric/CayleyTransfer.lean)
- [`PaperLib.Geometry.Hyperbolic.PoincareIsoperimetric.Inequality`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Geometry/Hyperbolic/PoincareIsoperimetric/Inequality.lean)
- [`PaperLib.Geometry.Hyperbolic.PoincareIsoperimetric.Witnesses`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Geometry/Hyperbolic/PoincareIsoperimetric/Witnesses.lean)
