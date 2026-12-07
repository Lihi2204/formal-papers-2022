# Formalization of `arXiv:2211.10610v1`: On the slow roll expansion of one-field cosmological models

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Calin Iuliu Lazaroiu, *On the slow roll expansion of one-field cosmological models* (`arXiv:2211.10610v1`), covering Sections 1–5 and Appendices A–B in full.

## Formalization Notes

Source file: single.tex (`arXiv:2211.10610v1`, Calin Iuliu Lazaroiu, *On the slow roll expansion of one-field cosmological models*).

### 1. Regularity Threshold and Singularity Locus (`single.tex:1615, 1622, 1655`)

- **Source statement**: In Section 3.2, `single.tex:1615` writes $H(x) > \frac{\sqrt{2\Phi(x)}}{2 M_0}$, `single.tex:1622` writes $H(x_0) = \frac{\sqrt{2\Phi(x_0)}}{2 M_0}$ at a singularity $H'(x_0) = 0$, and the definition of regular Hamilton–Jacobi functions at `single.tex:1655` states $H > 2\Phi$ (i.e. $H' \neq 0$).
- **Note**: From the Hamilton–Jacobi equation $H = \sqrt{M_0^2 (H')^2 + 2\Phi / M_0^2}$, one always has $H(x) \geq \sqrt{2\Phi(x)} / M_0 = H_0(x)$ with equality $H(x) = H_0(x)$ if and only if $H'(x) = 0$. The factor $2$ in the denominator at `1615, 1622` is spurious, and the inequality $H > 2\Phi$ at `1655` is neither necessary nor sufficient for regularity ($H' \neq 0$).
- **Lean counterexamples** ([HamiltonJacobiFormalism.lean](Papers/arxiv_2211_10610/HamiltonJacobiFormalism.lean)):
  - `erratum_hjRegular_not_gt_two_phi`: for $M_0 = 1$, $\Phi \equiv 1$, and $H(x) = \sqrt{2}\cosh x$ on $(0, 1)$, $H$ is a regular Hamilton–Jacobi function, yet $H(1/10) \leq 2\Phi(1/10) = 2$.
  - `erratum_gt_two_phi_not_hjRegular`: for $M_0 = 1$, $\Phi \equiv 1/4$, and $H \equiv \sqrt{1/2}$ on $\mathbb{R}$, $H$ satisfies the Hamilton–Jacobi equation and $H(x) > 2\Phi(x) = 1/2$ everywhere, yet $H' = 0$ so $H$ is not regular.
  - `erratum_hjSing_ne_half_threshold`: for $M_0 = 1$, $\Phi \equiv 1$, and $H \equiv \sqrt{2}$ on $\mathbb{R}$, $H$ satisfies the Hamilton–Jacobi equation with $H'(0) = 0$, yet $H(0) = \sqrt{2} \neq \sqrt{2} / 2$.
- **Amended formalization**: `hjThreshold_le_of_isHJFunction`, `derivWithin_eq_zero_iff_eq_hjThreshold`, and `isRegularHJFunction_iff_gt_threshold` in [HamiltonJacobiFormalism.lean](Papers/arxiv_2211_10610/HamiltonJacobiFormalism.lean) establish the sharp condition $H(x) > \sqrt{2\Phi(x)} / M_0$.

### 2. Variable Count and Uniqueness of Slow-Roll Polynomials (`single.tex:2897–2900`, `cor:vsigma`)

- **Source statement**: Corollary `cor:vsigma` states that there exist unique polynomials $\sigma_n \in \mathbb{Q}[X_0, \ldots, X_n]$ ($n \geq 1$) satisfying $M_0^{2n} v_n(X_0, \ldots, X_n) = \sigma_n(\beta_0, \beta_1, \ldots, \beta_{n-1})$. (Similarly, `single.tex:2914–2916` prints $\sigma_0$, $\sigma_1$, $\sigma_n$ where $\beta_0$, $\beta_1$, $\beta_j$ are meant in the definition of $\upbeta_j$.)
- **Note**: Only the $n$ slow-roll functions $\beta_0, \ldots, \beta_{n-1}$ are passed as arguments to $\sigma_n$. Because the $(n+1)$-st indeterminate $X_n$ is never evaluated when substituting $(\beta_0, \ldots, \beta_{n-1})$, uniqueness fails in $\mathbb{Q}[X_0, \ldots, X_n]$: adding any nonzero multiple of $X_n$ preserves all evaluations on $(\beta_0, \ldots, \beta_{n-1})$. Existence and uniqueness hold in the $n$-variable polynomial ring $\mathbb{Q}[X_0, \ldots, X_{n-1}]$.
- **Lean counterexample** ([SlowRollExpansion.lean](Papers/arxiv_2211_10610/SlowRollExpansion.lean)): `erratum_cor_vsigma_nonunique` constructs, for every $n \geq 1$, two distinct polynomials `slowRollPoly n` and `slowRollPoly n + MvPolynomial.X n` both belonging to $\mathbb{Q}[X_0, \ldots, X_n]$ (`hasVarsLe _ n`) whose evaluations on $(\beta_0, \ldots, \beta_{n-1}, 0, \ldots)$ both equal $M_0^{2n} v_n(w)$ for all $w$ with $w_0 \neq 0$.
- **Amended formalization**: `cor_vsigma` and `slowRollPoly_unique` in [SlowRollExpansion.lean](Papers/arxiv_2211_10610/SlowRollExpansion.lean) establish existence and uniqueness of `slowRollPoly n` in $\mathbb{Q}[X_0, \ldots, X_{n-1}]$ (`hasVarsLe _ (n - 1)`).

### 3. Fourth-Order Liddle–Parsons–Barrow Expansion (`single.tex:2959–2966`)

- **Source statement**: Section 4.5 displays
  $$\left(\frac{V_{\mathrm{IR}}}{V_0}\right) = \frac{\upepsilon}{3} - \frac{\upepsilon^2}{3} + \cdots + \frac{2\upepsilon\upsigma^3}{81} + \mathcal{O}(M_0^{10}),$$
  citing Liddle–Parsons–Barrow eq. (5.4).
- **Note**: The displayed equation omits the square on the left-hand side $(V_{\mathrm{IR}} / V_0)^2$, omits the leading $1 +$ on the right-hand side, and writes $\upsigma^3$ in place of $\upzeta^3 = ({}^3\upbeta)^3$ in the final term.
- **Lean counterexample** ([SlowRollExpansion.lean](Papers/arxiv_2211_10610/SlowRollExpansion.lean)): `erratum_lpb_fourth_order` tests the concrete potential $\Phi(x) = \exp x$ at $x = 0$: at $M_0 = 1$, $V_{\mathrm{IR}}^{(1)}(0)/V_0(0) = 9/8 \neq 1/4 = \upepsilon(0)/3$, and $V_{\mathrm{IR}}^{(4)}(0)/V_0(0) = 37827/32768$ disagrees with both the un-offset RHS ($85/256$) and the $1+$-offset RHS ($341/256$). Moreover, as $M_0 \to 0^+$, neither the literal RHS nor the $1+$-offset RHS agrees with the unsquared ratio $V_{\mathrm{IR}}^{(4)}(0)/V_0(0)$ to order $\mathcal{O}(M_0^{10})$.
- **Amended formalization**: `lpb_fourth_order_eq` and `lpb_fourth_order_bound` in [SlowRollExpansion.lean](Papers/arxiv_2211_10610/SlowRollExpansion.lean) prove the exact fourth-order squared identity for $(V_{\mathrm{IR}}^{(4)} / V_0)^2$ with leading $1 +$ and $\upzeta^3$ plus an explicit $\mathcal{O}(M_0^{10})$ remainder bound.

### 4. Series Powers and Leibniz Summation Range in Formal Jets (`single.tex:3076, 3087, 3163, 3172–3175`)

- **Source statement**: Subsection 4.7 defines $j_x^\infty(u) = \sum_{n \geq 0} j_x^\infty(u_n) \otimes_{\mathbb{R}} \epsilon^n$ (`single.tex:3076`) and $\mathrm{e}(w) = \sum_{n \geq 0} M_0^{2n-1}\sqrt{2 w_0}\, e_n(w) \otimes_{\mathbb{R}} \epsilon^n$ (`single.tex:3087`), then states $j_x^\infty(\Phi) = \uprho(j_x^\infty(u))$ and $\uprho \circ \mathrm{e} = \iota$ (`single.tex:3175`) where $\uprho$ applies the polynomials $\mathrm{P}_n$ in $\epsilon^2$ (`single.tex:3119`). In addition, `single.tex:3163` writes $\frac{\mathrm{d}^n}{\mathrm{d}x^n}[(u')^2] = \sum_{k+l=n;\, k,l \geq 1} \frac{n!}{k!l!} u^{(k+1)} u^{(l+1)}$.
- **Note**:
  1. Because $u = \sum_{n \geq 0} u_n \epsilon^{2n}$ (`single.tex:2235`) and $\mathrm{P}_n$ (`single.tex:3119`) advance in powers of $\epsilon^2$, defining $j_x^\infty(u)$ and $\mathrm{e}(w)$ with $\epsilon^n$ instead of $\epsilon^{2n}$ causes the $\epsilon^1$ coefficient of $\uprho(\mathrm{e}(w))$ to be nonzero whenever $w_0 > 0$ and $w_1 \neq 0$, falsifying $\uprho \circ \mathrm{e} = \iota$ and $j_x^\infty(\Phi) = \uprho(j_x^\infty(u))$.
  2. In `single.tex:3163`, restricting $k, l \geq 1$ leaves the $n = 0$ sum empty ($0$), whereas $\frac{\mathrm{d}^0}{\mathrm{d}x^0}[(u')^2] = (u')^2$; the next line (`single.tex:3167`) uses the correct range $k, l \geq 0$.
- **Lean counterexamples** ([FormalJetExpansion.lean](Papers/arxiv_2211_10610/FormalJetExpansion.lean)):
  - `erratum_pow_n_rho_comp_e_ne_iota`: for $M_0 = 1$ and $w = (1, 1, 0, 0, \ldots)$ ($w_0 > 0$), the $\epsilon^n$ definition `formalJetFamilyMapErrata` gives $\mathrm{coeff}_1(\uprho(\mathrm{e}_{\mathrm{err}}(w)))_0 = 1/4 \neq 0 = \mathrm{coeff}_1(\iota(w))_0$.
  - `erratum_deriv_sq_sum_range_false`: for $u = \mathrm{id}$ and $n = 0$, the restricted sum over $k + l = 0$ with $k, l \geq 1$ gives $0 \neq 1 = (\mathrm{id}'(0))^2$.
- **Amended formalization**: `formalJetU`, `formalJetFamilyMap`, `prop_jeteps`, and `cor_rho_comp_e_eq_iota` in [FormalJetExpansion.lean](Papers/arxiv_2211_10610/FormalJetExpansion.lean) use $\epsilon^{2n}$ powers and the full antidiagonal $k + l = n$ ($k, l \geq 0$) in `rPoly`, establishing $\uprho \circ \mathrm{e} = \iota$ across the positive jet cone.

## Source & Attribution

- **Title**: *On the slow roll expansion of one-field cosmological models*
- **Author(s)**: Calin Iuliu Lazaroiu
- **Copyright**: Copyright © 2022 Calin Iuliu Lazaroiu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2211.10610 (`arXiv:2211.10610v1`); DOI: https://doi.org/10.1016/j.nuclphysb.2024.116466; Nucl Phys B 1000 (2024) 116466
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Namespace**: All declarations are scoped strictly inside `namespace Papers.arxiv_2211_10610`.
- **Coverage**: All compiled definitions, remarks, lemmas, propositions, corollaries, and Appendix A–B formulas in `single.tex` (`arXiv:2211.10610v1`) are formalized. Four compiled source discrepancies discovered during formalization are documented with compiling Lean counterexamples and verified repairs in `## Formalization Notes`.

## Module Map

| Module | Source Scope (`single.tex`) | Key Declarations |
|:--- |:--- |:--- |
| [ModelDefs.lean](Papers/arxiv_2211_10610/ModelDefs.lean) | Sections 1–4 core carriers | `PosReal`, `SmoothPosPotential`, `SmoothCurve`, `rescaledHubble`, `cosmoVectorField`, `IsCosmoCurve`, `IsRegularCurve`, `speedFn`, `timeParamFn`, `hjThreshold`, `hjRegion`, `hjLocus`, `hjMap`, `IsHJFunction`, `IsRegularHJFunction`, `IsDeformedHJFunction`, `CosmoSimilarityGroup`, `rhoPar`, `rhoCurve`, `hatRho0`, `hjScaleAction` |
| [PhaseSpaceManifold.lean](Papers/arxiv_2211_10610/PhaseSpaceManifold.lean) | Section 1.3 (`prop:cO`) & 3.2 | `exists_contDiffOn_open_eqOn`, `exists_smoothEmbedding_graph`, `isRegularSubmanifold_graph`, `isRegularSubmanifold_vertical_Ioo` |
| [PolyAlgebra.lean](Papers/arxiv_2211_10610/PolyAlgebra.lean) | Section 4 jet algebra | `binomHalf`, `binomialSeries_half_sq`, `IsBihomogeneous`, `jetDeriv`, `opD`, `opDelta`, `hjPoly` (`Q_n`), `sqrtJetPoly` (`R_n`), `ratJetPoly` (`S_n`), `fRatFn`, `gRatFn`, `vRatFn`, `betaRatFn`, `rPoly` |
| [VariationalAndDissipation.lean](Papers/arxiv_2211_10610/VariationalAndDissipation.lean) | Section 1 (`sec:models`, 1.2–1.5) | `flrwLagrangian`, `flrw_isActionStationary_iff`, `scaleFactorOfCurve`, `isCosmoCurve_iff_isCosmoFlowCurve`, `cosmoFlowCurve_unique_on`, `cosmoCurve_unique_on`, `countable_singularTimes`, `prop_cO`, `prop_floworbiteq`, `prop_dissip`, `hubble_inequality`, `prop_regdissip` |
| [SimilarityAndRG.lean](Papers/arxiv_2211_10610/SimilarityAndRG.lean) | Section 2, 3.4, 4.0 (`sec:sim`) | `simGroupMulEquiv`, `cosmoSimExp`, `prop_sim`, `cosmoParOrbitEquiv`, `cosmoRenormEquiv`, `rhoRen_eliminate_M0`, `prop_hjSim`, `prop_hatHJepsilon`, `prop_hjEpsilon_a`, `prop_hjEpsilon_b` |
| [PolynomialStructure.lean](Papers/arxiv_2211_10610/PolynomialStructure.lean) | Section 4.1, 4.3, 4.4 (`Dfrac`, `prop:HJpoly`, `lemma:DerSqrtPhi`) | `evalJet`, `evalJetQ`, `opDeltaGen`, `iteratedDeriv_evalJet_div_zpow_opDelta`, `isBihomogeneous_hjPoly`, `hasX0ExponentLt_hjPoly`, `fRatFn_bihomogeneous`, `lemma_DerSqrtPhi`, `cor_jsqrt`, `hasX0ExponentLt_ratJetPoly`, `vRatFn_bihomogeneous` |
| [HamiltonJacobiFormalism.lean](Papers/arxiv_2211_10610/HamiltonJacobiFormalism.lean) | Section 3.1–3.3 (`sec:HJ`) | `hjUpperInv`, `hjLowerInv`, `phiHMap`, `phiHInv`, `isRegularHJFunction_iff_gt_threshold`, `isRegularHJFunction_contDiffOn_infty`, `prop_regflow_forward`, `prop_regflow_backward`, `prop_varphirec`, `rem_speedHsol`, `isCosmoCurve_iff_gradientFlow_hjPotential`, `erratum_hjRegular_not_gt_two_phi`, `erratum_gt_two_phi_not_hjRegular`, `erratum_hjSing_ne_half_threshold`, `exists_regularHJFunction_and_isCosmoCurve` |
| [DeformedHJAndPowerSeries.lean](Papers/arxiv_2211_10610/DeformedHJAndPowerSeries.lean) | Sections 4.1–4.4, 4.6 (`sec:deformed`) | `SmoothFun`, `smoothDeriv`, `seriesDeriv`, `IsFormalDeformedHJ`, `formalIRFamily`, `formalDeformedHJ_existsUnique`, `prop_un`, `formalDeformedHJ_sq_eq`, `prop_unpoly`, `prop_uuprimeseries`, `lemma_unscalings`, `prop_subs`, `cor_IRsim`, `prop_ExpPhi`, `cor_IRexpansions`, `irHJApprox`, `irEffPotApprox`, `irApproxOrbit`, `IsIRApproxCosmoCurve` |
| [JetsAndBorel.lean](Papers/arxiv_2211_10610/JetsAndBorel.lean) | Appendix A & Section 4.2 (`app:jets`) | `smoothGerm`, `germMaximalIdeal`, `germFlatIdeal`, `smoothGermQuotEquivInfJet`, `smoothGermQuotEquivFinJet`, `reducedInfJet`, `reducedFinJet`, `infJetToReducedEquiv`, `finJetToReducedEquiv`, `exists_smoothPosPotential_reducedInfJet_eq` |
| [SlowRollExpansion.lean](Papers/arxiv_2211_10610/SlowRollExpansion.lean) | Section 4.5 | `lemma_monSR`, `slowRollPoly`, `slowRollPoly_unique`, `cor_vsigma`, `erratum_cor_vsigma_nonunique`, `potSlowRoll`, `reducedSlowRoll`, `prop_SR`, `lpb_fourth_order_eq`, `lpb_fourth_order_bound`, `erratum_lpb_fourth_order` |
| [FormalJetExpansion.lean](Papers/arxiv_2211_10610/FormalJetExpansion.lean) | Section 4.7 | `formalJetExpComp`, `prop_unjet`, `cor_IRjet`, `formalJetU`, `formalJetFamilyMap`, `cor_jetIR`, `invJetMap`, `prop_jeteps`, `cor_rho_comp_e_eq_iota`, `erratum_pow_n_rho_comp_e_ne_iota`, `erratum_deriv_sq_sum_range_false` |
| [ExplicitTables.lean](Papers/arxiv_2211_10610/ExplicitTables.lean) | Appendix B (`app:list`) | `hjPoly_sq_recurrence`, `sqrtJetPoly_sq_recurrence`, `sqrtJetPoly_two`..`_four`, `hjPoly_two`..`_four`, `toMvPoly_explicitQ` (`Q_0..Q_{10}`), `toMvPoly_explicitS` (`S_0..S_{10}`), `vRatFn_eq_explicitS`, `vRatFn_table_one`..`_four`, `veff_truncation_four` |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2211_10610'
lake exe axioms --module 'Papers.arxiv_2211_10610'
```
