# Static Solutions to the Spherically Symmetric Einstein--Vlasov System: A Particle Number--Casimir Approach (`arXiv:2202.01835`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Source examined: `main.tex` (Håkan Andréasson and Markus Kunze,
*Static solutions to the spherically symmetric Einstein-Vlasov system: a particle-number-Casimir
approach*, `arXiv:2202.01835`, DOI `10.1137/22m1522887`).

All main theorems (Theorems 3.3 and 3.4) and all supporting lemmas and
corollaries hold and are proved unconditionally under standard Lean axioms. Below we record two
minor boundary-case precisions encountered during formalization, together with their compiling Lean
witnesses, and note a few typographical misprints in proof text that do not affect any statements.

### Statement Boundary Precisions

#### 1. Boundary density `a = 0` in Lemma 5.3 (`main.tex:1461-1473`)

**Source statement**: For `r > 0` and `a \in [0, \eta]`,
`\sup_{\varepsilon \in [\alpha/\sqrt{2}, \alpha]} \tilde{h}(r, a, \varepsilon) = \sup_{\varepsilon \in \mathbb{R}} \tilde{h}(r, a, \varepsilon)`,
"and the supremum is uniquely attained at `\varepsilon_\ast = (G')^{-1}(-4 \pi \kappa a) \in [\alpha/\sqrt{2}, \alpha]`."

**Clarification**:
- On the compact interval `[\alpha/\sqrt{2}, \alpha]`, the supremum is indeed uniquely attained at
  `\varepsilon_\ast` for **every** `a \in [0, \eta]`, including `a = 0` where `\varepsilon_\ast = \alpha`
  (`Papers.arxiv_2202_01835.infLagrangianH_lt_of_ne_Icc`).
- Over all of `\mathbb{R}`, strict uniqueness at `\varepsilon_\ast` holds for every `a \in (0, \eta]`
  (`Papers.arxiv_2202_01835.infLagrangianH_lt_of_ne`). At the boundary `a = 0`, however,
  `G(\varepsilon) = 0` for all `\varepsilon \ge \alpha`, so `\tilde{h}(r, 0, \varepsilon) = 0` is
  constant on the entire ray `[\alpha, \infty)` and every `\varepsilon \ge \alpha` attains the
  global supremum `0`.

**Compiling witness**: `Papers.arxiv_2202_01835.infLagrangianH_zero_of_ge` proves that for all
`\alpha > 0`, `\sigma > 0`, `r > 0`, and `\varepsilon \ge \alpha`,
`infLagrangianH σ α r 0 ε = 0`, which equals
`sSup (Set.range (infLagrangianH σ α r 0))` by
`Papers.arxiv_2202_01835.infLagrangianH_epsStar_eq_sSup_range`. In particular, for `\alpha = 1`,
`\sigma = 1`, `r = 1`, `a = 0`, both `\varepsilon = 1` and `\varepsilon = 2` attain the global
supremum `0`.

#### 2. Non-vacuum hypothesis in the strict-decrease corollary of Remark 3.1 (`main.tex:454-468`)

**Source statement**: "if `l(r) = 0` for `r` in some interval `I \subset (0, \infty)`, then `\rho`
is strictly decreasing on `I`."

**Clarification**: The proof notes `-\zeta(r) = -\mathcal{G}'(4 \pi \kappa \rho(r)) \in (0, \alpha)`,
which requires `\rho(r) > 0` (since `-\mathcal{G}'(0) = \alpha`). For the constant vacuum profile
`\rho \equiv 0` (with `m \equiv 0`), `l(r) = 0` holds identically for all `r`, yet `\rho` is
constant rather than strictly decreasing. Under the non-vacuum hypothesis `\rho(r) > 0` on `I`,
strict decrease holds as stated (`Papers.arxiv_2202_01835.strictAntiOn_of_eulerLagrangeResidual_eq_zero`),
and `\zeta'(r) < 0` holds pointwise whenever `\rho(r) > 0` or `m(r) > 0`
(`Papers.arxiv_2202_01835.deriv_polytropicZeta_neg_of_eulerLagrangeResidual_eq_zero`).

**Compiling witness**: `Papers.arxiv_2202_01835.eulerLagrangeResidual_zero_eq_zero` proves
`eulerLagrangeResidual α σ 0 r = 0` for every `\alpha > 0`, `\sigma > 0`, and `r \in \mathbb{R}`.

### Minor Proof-Text Typographical Notes

The following typographical misprints occur only inside proof derivations in `main.tex` and do not
affect any theorem or lemma statements:

- `main.tex:694` (proof of Lemma 4.1(c)): `\alpha^{\frac{2\eta}{3+2\sigma}}` should read
  `\alpha^{\frac{2\sigma}{3+2\sigma}}` (as correctly stated in line 630).
- `main.tex:761, 778` (proof of Lemma 4.1(d)): `\tilde{m}(r) = 4\pi \int_0^r s^2 \rho(s)\,ds`
  has `\tilde{\rho}(s)` in the integrand, and the bound on `|G''(-\zeta(r))|` uses `\rho(r)` rather
  than `\tilde{\rho}(r)`.
- `main.tex:900` (proof of Lemma 4.3): `(F\rho)(0) = 0` should read `(F\rho)(0) = \eta`
  (as correctly stated in line 889).
- `main.tex:1504` (proof of Lemma 5.4): `\varphi(\varepsilon) = \tilde{h}(r, a, \varepsilon)`
  has a maximum (rather than minimum) at `\varepsilon_\ast`, with `\varphi'(\varepsilon_\ast) = 0`.
- `main.tex:1858` (proof of Corollary 7.2): the differentiated formula writes
  `\Phi_{a,b}(\theta)` on the left-hand side for `\Phi'_{a,b}(\theta)`.

## Source & Attribution

- **Title**: *Static Solutions to the Spherically Symmetric Einstein–Vlasov System: A Particle Number–Casimir Approach*
- **Author(s)**: Håkan Andréasson, Markus Kunze
- **Copyright**: Copyright © 2023 Håkan Andréasson, Markus Kunze (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2202.01835 (`arXiv:2202.01835v1`); DOI: https://doi.org/10.1137/22m1522887; SIAM Journal on Mathematical Analysis 55, 4843–4879 (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Mathematical Scope

This directory contains a complete, `sorry`-free Lean 4 formalization of the paper by Håkan
Andréasson and Markus Kunze (`main.tex`, `arXiv:2202.01835`),
proved unconditionally **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`),
with zero external axiomatized theorems and zero open-conjecture assumptions.

All declarations live strictly inside `namespace Papers.arxiv_2202_01835` and are exported
through the umbrella module [`Papers/arxiv_2202_01835.lean`](Papers/arxiv_2202_01835/).

The formalization establishes:
1. **Polytropic Casimir ansatz & cutoff Legendre duality** (`PolytropicAnsatz.lean`, `AuxPhi.lean`,
   `PolytropicKernel.lean`, `KernelAsymptotics.lean`): sharp two-sided asymptotics and Lipschitz
   regularity for `\Phi_{a,b}`, `G`, `G'`, `G''`, and the dual kernel `\mathcal{G}(s) = \hat{G}(-s)`,
   explicit `\alpha`-independent constants `c_1, \dots, c_8` and threshold `\eta_0(\alpha, \sigma)`,
   and the massless contrast `\tilde{G}` showing why the argument breaks down in the massless case.
2. **Reduced phase-fiber variational problem & Legendre duality** (`VariationalProblem.lean`,
   `DualityBridge.lean`): existence and uniqueness of the constrained `L^{1+1/\sigma}` minimizer
   `\chi(\cdot, \cdot; r, a) \in \Xi_r`, penalized Lagrangian minimization, dual maximization over
   `\varepsilon`, explicit identification `\chi = \chi_\ast(\cdot, \cdot; r, a, \varepsilon_\ast)`,
   and Wolansky's identity `\hat{\Psi}(-r^2 a / \pi, r) = H(\chi)`.
3. **Spherical phase space, macroscopic moments & Einstein metric calculus**
   (`SphericalPhaseSpace.lean`): 3D-to-spherical coordinate Jacobian `dx\,dv = 4\pi^2\,dr\,d\beta\,dw`,
   equivalence of 3D and reduced phase-fiber moments (`\rho`, `p`, `p_T`, `j`), dominant-energy
   trace inequality `p + 2 p_T \le \rho`, and metric potential calculus (`\lambda`, `\mu`, first and
   second Einstein equations, Schwarzschild exterior, asymptotic flatness).
4. **Euler--Lagrange fixed-point existence** (`EulerLagrangeLagrangian.lean`,
   `FixedPointIntegrand.lean`, `EulerLagrangeFixedPoint.lean`, `EulerLagrangeMaximal.lean`,
   `EulerLagrangeFiniteSupport.lean`, `EulerLagrangeExistence.lean`): Lagrangian derivatives,
   residual reformulation `l(r)`, integrand estimates (`c_9`, `c_{10}`, `\hat{C}`, `\bar{C}`),
   Gronwall uniqueness, Banach local existence and right-extension, maximal solution construction,
   finite support `R_\ast < \infty` via `s = r^3`, horizon exclusion `2 m_\ast(R_\ast)/R_\ast < 1`,
   boundary vanishing `\rho_\ast(R_\ast) = 0`, `C^2([0, R_\ast])` regularity, and unconditional
   **Theorem 3.3**.
5. **Static Einstein--Vlasov solutions & Casimir--Lagrangian stability bridge**
   (`StaticSolution.lean`, `CasimirFunctional.lean`, `MainTheorems.lean`): construction of
   `(f_\ast, \lambda_\ast, \mu_\ast, p_\ast)`, multiplier-to-lapse proportionality
   `\tilde{\varepsilon}(r) = c_\ast e^{\mu_\ast(r)}` with `c_\ast = \alpha / \sqrt{1 - 2M/R_\ast}`,
   exact spatial support `[0, R_\ast]`, all four static Einstein field equations and the TOV
   equation, stationary Vlasov PDE and characteristic conservation, unconditional
   **Theorem 3.4**, unconditional **Lemma 6.1(a)–(b)** (in both spherical
   and 6D phase-space `\mathbb{R}^3 \times \mathbb{R}^3` form), stability decomposition (Section 6),
   and concrete non-degenerate relativistic polytrope witnesses.

## Module Map

| Module | Contents |
|:--- |:--- |
| `PolytropicAnsatz.lean` | Polytropic ansatz `\phi`, `\Phi`, `\hat{\Phi}` (eq. (3.1)), Young duality, abstract 1D cutoff Legendre duality (`IsCutoffConvexProfile`, Appendix Legendre-transform identities). |
| `VariationalProblem.lean` | Phase-fiber set `\Xi_r`, functionals `H`, `F` (eq. (5.1)), constrained minimizer `\chi` (Lemma 5.1), `\Psi` (eqs. (3.2), (3.5)), penalized Lagrangian (Lemma 5.2). |
| `SphericalPhaseSpace.lean` | Radial reduction, 3D-to-`(r, w, \beta)` Jacobian (eq. (2.1)), 3D & fiber moments (eqs. (2.5)–(2.8)), dominant energy `p + 2 p_T \le \rho`, Einstein metric calculus (eqs. (2.2), (2.3), (2.9)–(2.11), and exterior metric formula). |
| `AuxPhi.lean` | Auxiliary integral `\Phi_{a,b}` (Section 7), two-sided asymptotics (Lemma 7.1), Lipschitz continuity on `[0, 1]` (Corollary 7.2), differentiability. |
| `PolytropicKernel.lean` | Kernel `G` (eq. (3.3)), asymptotics and derivatives `G`, `G'`, `G''` (Lemmas 7.3, 7.4, 7.5), `IsCutoffConvexProfile` proof, Lipschitz bound for `G''` (Corollary 7.6), `\alpha`-independence (Remark 7.7). |
| `KernelAsymptotics.lean` | Quantitative dual kernel `\mathcal{G}` bounds (Lemma 7.8), constants `c_1 \dots c_8`, threshold `etaThreshold` (eq. (3.15)), Lemma 3.2, massless kernel contrast `\tilde{G}` (Remark 4.4(b), eq. (4.28)). |
| `DualityBridge.lean` | `\Psi`–`G` identity (eq. (3.4)), `\hat{\Psi}`–`\hat{G}` duality (eq. (3.6)), Lemmas 5.3, 5.4, Corollaries 5.5, 5.6. |
| `EulerLagrangeLagrangian.lean` | Reduced Lagrangian `L(r, q, p)`, partial derivatives (eq. (3.7)), Euler--Lagrange equation (eq. (3.9)) & residual `l(r)` (Remark 3.1, eq. (3.10), strict decrease & vacuum sharpness). |
| `FixedPointIntegrand.lean` | Fixed-point integrand `I_\rho` (eq. (4.2)) and integral equation (eq. (4.1)), Lemma 4.1(a)–(e) (eqs. (4.3), (4.4), `c_9`, `c_{10}`, `\hat{C}`, `\bar{C}`). |
| `EulerLagrangeFixedPoint.lean` | Gronwall uniqueness (Lemma 4.2), Banach contraction local existence (Lemma 4.3, eq. (4.11)), right-extension beyond admissible radii. |
| `EulerLagrangeMaximal.lean` | Maximal admissible radius set, glued maximal density `\rho_\ast`, differential equation for `\zeta_\ast` (eqs. (4.12)–(4.14)), Euler--Lagrange vanishing on `(0, R_\ast)`. |
| `EulerLagrangeFiniteSupport.lean` | Concavity and ODE bounds in `s = r^3` (eqs. (4.15)–(4.26)), proof that `R_\ast < \infty`, definition of `maximalRadius`. |
| `EulerLagrangeExistence.lean` | Horizon exclusion `2 m_\ast(R_\ast)/R_\ast < 1` (eq. (4.27)), boundary vanishing `\rho_\ast(R_\ast) = 0`, `C^1([0, R_\ast])` & `C^2([0, R_\ast])` regularity, **Theorem 3.3** (`exists_eulerLagrange_solution`). |
| `StaticSolution.lean` | Static tuple `(f_\ast, \lambda_\ast, p_\ast, \mu_\ast)` (eqs. (5.5)–(5.7) and exterior metric), pressure isotropy, `j_\ast = 0`, multiplier ODE (Section 5), polytropic ansatz (eq. (5.17)), all four Einstein equations + TOV, stationary Vlasov PDE (eq. (2.4)) & characteristic conservation. |
| `CasimirFunctional.lean` | Reduced functional `\mathcal{L}(m)` (eqs. (3.8), (1.2)), particle-number--Casimir functional `\mathcal{D}(f)` (eq. (1.1) in fiber and 6D form), Lemma 6.1(a)–(b), stability decomposition (Section 6). |
| `MainTheorems.lean` | Unconditional **Theorem 3.4** (`exists_static_einsteinVlasov_solution_of_le`, `exists_static_einsteinVlasov_solution`), exact spatial support `[0, R_\ast]`, 3D moments, dominant energy (Remark 4.4(c)), unconditional **Lemma 6.1(a)** (`maximalSolution_casimir_eq`, `maximalSolution_casimir3D_eq`), stability bridge, and non-degenerate witnesses. |

## Statement Correspondence

| Source Item (`main.tex`) | Lean Declaration(s) (`Papers.arxiv_2202_01835.*`) |
|:--- |:--- |
| Section 2 (eqs. (2.1), (2.2)–(2.11)) | `integral_phaseSpace_coords`, `energyDensity3D_eq_energyDensity`, `radialPressure_add_two_tangentialPressure_le_energyDensity`, `einsteinField1_deriv`, `einsteinField2_deriv`, `static_einsteinField4`, `static_vlasov_pde_of_ne`, `staticF_const_along_characteristic` |
| Section 3 (eqs. (3.1)–(3.7), (3.9)) | `polytropicLegendre_eq_ite`, `polytropicPsi_eq_mul_polytropicG`, `polytropicPsi_eq_weighted_phi`, `polytropicGConj_eq_mul_polytropicPsiConj`, `hasDerivAt_reducedLagrangian_q`, `hasDerivAt_reducedLagrangian_p` |
| Remark 3.1 (eq. (3.10), strict decrease) | `eulerLagrangeResidual_eq`, `deriv_polytropicZeta_neg_of_eulerLagrangeResidual_eq_zero`, `strictAntiOn_of_eulerLagrangeResidual_eq_zero`, `eulerLagrangeResidual_zero_eq_zero` |
| Lemma 3.2 (eqs. (3.15)–(3.19)) | `polytropicZeta_bounds`, `neg_polytropicZeta_mem_Icc`, `polytropicG_neg_polytropicZeta_bounds`, `deriv2_polytropicG_neg_polytropicZeta_bounds` |
| **Theorem 3.3** | `exists_eulerLagrange_solution` |
| **Theorem 3.4** | `exists_static_einsteinVlasov_solution_of_le`, `exists_static_einsteinVlasov_solution` |
| Lemma 4.1(a)–(e) (eqs. (4.2)–(4.4)) | `fixedPointIntegrand_pos`, `contDiffOn_of_isFixedPointSol`, `derivWithin_neg_of_isFixedPointSol`, `fixedPointIntegrand_le_c9`, `abs_fixedPointIntegrand_sub_le`, `abs_fixedPointIntegrand_sub_le_cBar` |
| Lemma 4.2 | `eqOn_of_isFixedPointSol` |
| Lemma 4.3 (eq. (4.11)) | `exists_isFixedPointSol_local`, `eqOn_of_isFixedPointSol_local`, `exists_extension_of_isFixedPointSol` |
| Remark 4.4(b)–(c) (eq. (4.28)) | `masslessTildeG_eq`, `masslessTildeG_pos_at_cutoff`, `maximalSolution_dominantEnergy` |
| Lemma 5.1 (eqs. (5.2), (5.3)) | `existsUnique_isMinOn_xiConstraintSet`, `sInf_functionalH_xiConstraintSet`, `functionalF_variationalChi`, `variationalChi_zero` |
| Lemma 5.2 | `infLagrangianH_eq`, `lagrangianH_chiStarLp_eq_infLagrangianH` |
| Lemma 5.3 (eq. (5.16)) | `sSup_infLagrangianH_Icc_eq_sSup_univ`, `infLagrangianH_lt_of_ne_Icc`, `infLagrangianH_lt_of_ne`, `infLagrangianH_at_epsStar_eq`, `infLagrangianH_zero_of_ge` |
| Lemma 5.4 | `functionalF_chiStarLp_epsStar` |
| Corollary 5.5 (eq. (5.17)) | `chiStarLp_eq_variationalChi`, `coeFn_variationalChi_eq_chiStar`, `maximalSolution_fastform` |
| Corollary 5.6 | `polytropicPsiConj_eq_functionalH_variationalChi` |
| Lemma 6.1(a)–(b) & stability decomposition | `maximalSolution_casimir_eq`, `maximalSolution_casimir3D_eq`, `reducedFunctionalL_le_casimirKappa_mul_casimirFunctionalD`, `maximalSolution_casimir_stability_decomp` |
| Lemma 7.1 & Corollary 7.2 | `auxPhi_bounds_Icc`, `auxPhi_bounds_Ici`, `abs_auxPhi_sub_le` |
| Lemmas 7.3, 7.4, 7.5, Corollary 7.6, Remark 7.7 | `polytropicG_bounds_near`, `polytropicG_bounds_far`, `deriv_polytropicG_eq_integral`, `deriv_polytropicG_bounds_near`, `deriv_polytropicG_bounds_far`, `deriv2_polytropicG_eq_integral`, `deriv2_polytropicG_bounds_near`, `deriv2_polytropicG_bounds_far`, `abs_deriv2_polytropicG_sub_le` |
| Lemma 7.8 & Appendix Legendre-transform identities | `cutoffCalG_zero`, `hasDerivWithinAt_cutoffCalG_zero`, `tendsto_deriv_cutoffCalG_atTop`, `tendsto_cutoffCalG_atTop`, `deriv2_polytropicCalG_bounds_of_bounds`, `deriv_cutoffCalG`, `fenchelConjugate_flip_cutoffLegendre`, `cutoffCalG_sub_mul_deriv`, `deriv2_cutoffCalG` |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2202_01835
lake exe axioms --module Papers.arxiv_2202_01835
```
