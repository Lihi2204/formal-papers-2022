# Formalization of `arXiv:2203.16035`

Lean 4 formalization of Lina Zhao and Eric Chung, *"Constraint energy minimizing generalized multiscale finite element method for convection diffusion equation"* (`arXiv:2203.16035`, `paper2.tex`).

## Overview

The paper develops and analyzes the Constraint Energy Minimizing Generalized Multiscale Finite Element Method (CEM-GMsFEM) for the stationary convection–diffusion equation
$$-\nabla \cdot (\kappa \nabla u) + \bm{\beta} \cdot \nabla u = f \quad \text{in } \Omega, \qquad u = 0 \quad \text{on } \partial \Omega$$
on a bounded open domain $\Omega \subset \mathbb{R}^2$, with multiscale elliptic diffusion $1 \le \kappa_0 \le \kappa \le \kappa_1$ and incompressible drift $\nabla \cdot \bm{\beta} = 0$ satisfying $1 \le \beta_0 \le |\bm{\beta}| \le \beta_1$.

The formalization builds on `TauCeti` Sobolev spaces (`TauCeti.W1p0`, `TauCeti.W1p`), `TauCeti.PDE` bilinear forms, and `PaperLib.NumericalAnalysis.FiniteElement.Galerkin`, proving:

- Well-posedness and coercivity of the diffusion form $a(\cdot,\cdot)$ and convection–diffusion form $A(\cdot,\cdot)$, skew-symmetry of the divergence-free convection term, and existence-uniqueness of weak and multiscale Galerkin solutions (`Defs.lean`, `MultiscaleBasis.lean`).
- Local spectral spaces $V_{\text{aux}}^{(i)}$ and $V_{\text{aux}}$, projections $\pi_i$ and $\pi$, kernel $\widetilde{V}$, the $a$-orthogonal splitting $H^1_0(\Omega) = V_{\text{glo}} \oplus \widetilde{V}$, constrained energy minimization (3.4) and (3.6), and the Lagrange-multiplier saddle-point equivalence of Remark 3.1 (`MultiscaleBasis.lean`, `SaddlePointBasis.lean`).
- Lemma 4.1 (`energyNorm_sub_energyProjection_le`), Lemma 4.2 (`exists_rightInverse_globalProj` and `exists_rightInverse_of_mem_globalAuxSubmodule` via bubble stabilization and coercive local Gram systems), Lemma 4.3 (`energyNorm_globalMultiscaleBasis_sub_local_sq_le`, exponential oversampling decay), Lemma 4.4 (`energyNorm_basisErrorSum_sq_le`), and Theorem 4.1 (`energyNorm_weakSolution_sub_multiscaleSolution_le`, `energyNorm_sub_multiscale_le_of_oversampling`, and `exists_oversampling_optimal_convergence`).
- A joint non-vacuity instantiation on $\Omega = (0,1)^2$ (`nonvacuous_convectionDiffusion_system` in `NonVacuity.lean`) and explicit concrete counterexamples documenting minor statement and proof-step discrepancies (`ErrataSmallDomain.lean`, `ErrataLargeDomain.lean`, `ErrataBasisScaling.lean`).

Section 5 (`Numerical experiments`, `paper2.tex:838-1313`) reports computational FEM benchmarks (`Example 1`–`Example 3`) and contains no mathematical theorem statements.

## Source & Attribution

- **Title**: *Constraint energy minimizing generalized multiscale finite element method for convection diffusion equation*
- **Authors**: Lina Zhao, Eric Chung
- **Copyright**: Original paper copyright (c) 2022 the author(s)
- **Source Identifier**: `arXiv:2203.16035` ([https://arxiv.org/abs/2203.16035](https://arxiv.org/abs/2203.16035))
- **Source License**: CC BY 4.0 ([https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/)); full legal code at [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode).
- **Disclaimer of Warranties**: The original paper is provided under CC BY 4.0 without warranties (see Section 5 of [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

- `Papers/arxiv_2203_16035.lean`: Root umbrella exporting all formalization modules under `Papers.arxiv_2203_16035`.
- `Papers/arxiv_2203_16035/Defs.lean`: Problem setup (`ConvectionDiffusionPDE`), coarse partition & oversampling hierarchy (`CoarseMeshHierarchy`), local spectral system (`LocalSpectralSystem`), bilinear forms $a$, $A$, $s_i$, $s$, and weak solution (`weakSolution`).
- `Papers/arxiv_2203_16035/MultiscaleBasis.lean`: Global $s$-norm spectral inequality on $\widetilde{V}$, constrained energy minimization predicates (`IsLocalMultiscaleBasis`, `IsGlobalMultiscaleBasis`), multiscale spaces $V_{\text{ms}}, V_{\text{glo}}$, multiscale solution (`multiscaleSolution`), and global energy projection (`energyProjection`).
- `Papers/arxiv_2203_16035/BubbleStability.lean`: Element bubble multiplication (`bubbleMul`) and local inf-sup / energy bounds (Lemma 4.2, eqs. (4.2)–(4.3)).
- `Papers/arxiv_2203_16035/AuxiliaryInverse.lean`: Mesh-independent bounded right inverse of $\pi$ via coercive bubble-stabilized local Gram systems (Lemma 4.2, `exists_rightInverse_globalProj`).
- `Papers/arxiv_2203_16035/SaddlePointBasis.lean`: Remark 3.1 Lagrange-multiplier saddle-point equivalence (`isLocalMultiscaleBasis_iff_exists_saddlePoint`), basis selection (`localMultiscaleBasis`, `globalMultiscaleBasis`), direct-sum decomposition $H^1_0(\Omega) = V_{\text{glo}} \oplus \widetilde{V}$, and $V_{\text{aux}}$-restricted Lemma 4.2 (`exists_rightInverse_of_mem_globalAuxSubmodule`).
- `Papers/arxiv_2203_16035/BasisDecay.lean`: Lemma 4.1 (`energyNorm_sub_energyProjection_le`).
- `Papers/arxiv_2203_16035/DecaySteps.lean`: Steps 1–2 of Lemma 4.3 (`step1_cutoff_residual_energy_le`, `step2_rightInverse_exists`).
- `Papers/arxiv_2203_16035/ExponentialDecayStep.lean`: Decay factor `decayFactor`, localized lifting witness `exists_phiTilde_witness`, and cell-wise energy Cauchy–Schwarz (`abs_localABilin_le_sqrt_mul_sqrt`).
- `Papers/arxiv_2203_16035/ExponentialDecay.lean`: Lemma 4.3 (`energyNorm_globalMultiscaleBasis_sub_local_sq_le`).
- `Papers/arxiv_2203_16035/Convergence.lean`: Lemma 4.4 (`energyNorm_basisErrorSum_sq_le`).
- `Papers/arxiv_2203_16035/Theorem41.lean`: Stability of $\tilde{u}$ (`sNorm_energyProjection_le`) and Theorem 4.1 (`energyNorm_weakSolution_sub_multiscaleSolution_le`, `energyNorm_sub_multiscale_le_of_oversampling`, `exists_oversampling_optimal_convergence`).
- `Papers/arxiv_2203_16035/WitnessDomain.lean` & `Papers/arxiv_2203_16035/NonVacuity.lean`: Concrete $2 \times 2$ partition of $\Omega = (0,1)^2$ verifying joint non-vacuity (`nonvacuous_convectionDiffusion_system`).
- `Papers/arxiv_2203_16035/ErrataSmallDomain.lean`, `Papers/arxiv_2203_16035/ErrataLargeDomain.lean`, `Papers/arxiv_2203_16035/StripMeshSystem.lean`, `Papers/arxiv_2203_16035/StripSpectralSystem.lean`, & `Papers/arxiv_2203_16035/ErrataBasisScaling.lean`: Explicit counterexamples on $(0,1)^2$ and $(0,10)^2$ demonstrating the minor statement and proof-step discrepancies noted below.

## Source-to-Lean Correspondence

| Compiled Source Item (`paper2.tex`) | Lean Declaration (`Papers.arxiv_2203_16035.`) |
|---|---|
| Section 1, eq. (1.1) | `ConvectionDiffusionPDE` |
| Section 2, eq. (2.1) | `CoarseMeshHierarchy`, `ConvectionDiffusionPDE.convDiffBilin`, `ConvectionDiffusionPDE.weakSolution` |
| Section 3, eqs. (3.1)–(3.3) | `CoarseMeshHierarchy.localSpace`, `LocalSpectralSystem`, `LocalSpectralSystem.localProj`, `LocalSpectralSystem.globalProj`, `LocalSpectralSystem.auxKernel` |
| Section 3, eqs. (3.4)–(3.5) | `LocalSpectralSystem.IsLocalMultiscaleBasis`, `LocalSpectralSystem.localMultiscaleBasis`, `LocalSpectralSystem.multiscaleSubmodule`, `LocalSpectralSystem.multiscaleSolution` |
| Section 3, Remark 3.1 & eq. (3.6) | `LocalSpectralSystem.IsLocalMultiscaleSaddlePoint`, `LocalSpectralSystem.isLocalMultiscaleBasis_iff_exists_saddlePoint`, `LocalSpectralSystem.IsGlobalMultiscaleBasis`, `LocalSpectralSystem.globalMultiscaleBasis`, `LocalSpectralSystem.globalMultiscaleSubmodule` |
| Section 3, eq. (3.7) & $V = V_{\text{glo}} \oplus \widetilde{V}$ | `LocalSpectralSystem.energyProjection`, `LocalSpectralSystem.disjoint_globalMultiscaleSubmodule_auxKernel`, `LocalSpectralSystem.sup_globalMultiscaleSubmodule_auxKernel` |
| Section 4, Lemma 4.1 | `LocalSpectralSystem.energyNorm_sub_energyProjection_le` |
| Section 4, Lemma 4.2 | `LocalSpectralSystem.exists_rightInverse_globalProj`, `LocalSpectralSystem.exists_rightInverse_of_mem_globalAuxSubmodule` |
| Section 4, Lemma 4.3 | `LocalSpectralSystem.decayFactor`, `LocalSpectralSystem.energyNorm_globalMultiscaleBasis_sub_local_sq_le` |
| Section 4, Lemma 4.4 | `LocalSpectralSystem.basisErrorSum`, `LocalSpectralSystem.energyNorm_basisErrorSum_sq_le` |
| Section 4, Theorem 4.1 (`paper2.tex:623-644`) | `LocalSpectralSystem.energyNorm_weakSolution_sub_multiscaleSolution_le`, `LocalSpectralSystem.energyNorm_sub_multiscale_le_of_oversampling`, `LocalSpectralSystem.exists_oversampling_optimal_convergence` |

## Formalization Notes

Five minor statement and proof-step discrepancies in `paper2.tex` (`arXiv:2203.16035`) were identified—four accompanied by explicit counterexample theorems under standard Lean axioms and one constant prefactor clarification—and repaired so that all main statements hold unconditionally:

1. **Unnormalized saddle-point constraint in Remark 3.1 (`paper2.tex:199`)**: The paper does not assume $s_i(\phi_j^{(i)}, \phi_j^{(i)}) = 1$ (explicitly normalizing by $s_i(\phi_j^{(i)}, \phi_j^{(i)})$ in lines `171, 175`), yet Remark 3.1 writes $s(\psi_{j,\text{ms}}^{(i)} - \phi_j^{(i)}, q) = 0$. When $s_i(\phi_j^{(i)}, \phi_j^{(i)}) \neq 1$, this conflicts with $\phi_j^{(i)}$-orthogonality $s(\psi_{j,\text{ms}}^{(i)}, \phi_j^{(i)}) = 1$, as proved by `Papers.arxiv_2203_16035.erratum_remark31_unnormalized_saddlePoint_counterexample` (`ErrataSmallDomain.lean`). `LocalSpectralSystem.IsLocalMultiscaleSaddlePoint` (`SaddlePointBasis.lean`) uses the normalized constraint $s(\psi_{j,\text{ms}}^{(i)} - s_i(\phi_j^{(i)}, \phi_j^{(i)})^{-1}\phi_j^{(i)}, q) = 0$.
2. **Missing square-root exponent in Lemma 4.2 (`paper2.tex:381`)**: In the proof of Lemma 4.2, the paper writes $\|v_{\text{aux}}\|_{a(K_i)} \le (\max_{1 \le j \le l_i} \lambda_j^{(i)}) \|v_{\text{aux}}\|_{s(K_i)}$, omitting the $1/2$ exponent on the maximum eigenvalue. When $\lambda_{\max} < 1$, this intermediate inequality fails, as proved by `Papers.arxiv_2203_16035.erratum_lemma42_eigenval_sqrt_counterexample` on $\Omega = (0,1)^2$ (`ErrataSmallDomain.lean`). The formalization uses the exact quadratic inequality $a_i(v_{\text{aux}}, v_{\text{aux}}) \le (\max_j \lambda_j^{(i)}) s_i(v_{\text{aux}}, v_{\text{aux}})$ (`LocalSpectralSystem.cellABilin_sum_eigenfun_le` in `BubbleStability.lean`), proving Lemma 4.2 unconditionally.
3. **Inverted $s$-norm scaling of $\phi_j^{(i)}$ in Lemma 4.3 (`paper2.tex:404`)**: Since $\psi_j^{(i)}, \psi_{j,\text{ms}}^{(i)}$ satisfy $s(\psi, \phi_j^{(i)}) = 1$, rescaling $\phi_j^{(i)} \mapsto t\phi_j^{(i)}$ scales $\|\psi_j^{(i)} - \psi_{j,\text{ms}}^{(i)}\|_a^2$ by $t^{-2}$ while scaling $\|\phi_j^{(i)}\|_{s(K_i)}^2$ by $t^2$. Thus the literal numerator bound $\|\psi_j^{(i)} - \psi_{j,\text{ms}}^{(i)}\|_a^2 \le E \|\phi_j^{(i)}\|_{s(K_i)}^2$ fails when $\psi_j^{(i)} \neq \psi_{j,\text{ms}}^{(i)}$ and $\|\phi_j^{(i)}\|_{s(K_i)}$ is small, as proved by `Papers.arxiv_2203_16035.erratum_lemma43_s_norm_numerator_counterexample` on a $4 \times 1$ strip partition of $\Omega = (0,1)^2$ (`ErrataBasisScaling.lean`). `LocalSpectralSystem.energyNorm_globalMultiscaleBasis_sub_local_sq_le` (`ExponentialDecay.lean`) proves the exact inverse-norm bound $E(k)\|\phi_j^{(i)}\|_{s(K_i)}^{-2}$ (which coincides with the paper's formula under unit normalization $s_i(\phi_j^{(i)}, \phi_j^{(i)}) = 1$).
4. **Prefactor adjustment in Lemma 4.3 (`paper2.tex:406, 498, 514-519`)**: Combining Step 1 and Step 2 via $(a + b)^2 \le 2a^2 + 2b^2$ gives $3 D (1 + \Lambda^{-1})$ rather than $2 D (1 + \Lambda^{-1})$ at `paper2.tex:498`, yielding prefactor $12 D^2 (1 + \Lambda^{-1})$ in `LocalSpectralSystem.decayFactor` (`ExponentialDecayStep.lean`) in place of $8 D^2 (1 + \Lambda^{-1})$ at `paper2.tex:406` (no separate counterexample theorem is required, as the exponential base $(1 + \Lambda^{1/2}/(2 D^{1/2}))^{1-k}$ and Theorem 4.1's logarithmic oversampling scaling are unaffected).
5. **Omitted convection and Poincaré factors in Theorem 4.1's proof of $\|\tilde{u}\|_s$ (`paper2.tex:699, 702-708`)**:
   - At `paper2.tex:704`, the identity $a(\tilde{u}, \tilde{u}) = (f, \tilde{u}) - (\bm{\beta} \cdot \nabla \tilde{u}, \tilde{u}) = (f, \tilde{u})$ substitutes $\nabla \tilde{u}$ for $\nabla u$ in $A(u, \tilde{u}) = (f, \tilde{u})$, omitting $-(\bm{\beta} \cdot \nabla u, \tilde{u})$. On $\Omega = (0,1)^2$, choosing $u = \phi + w_0$ with $\tilde{u} = \phi$ and $(\bm{\beta} \cdot \nabla w_0, \phi) \neq 0$ violates $a(\tilde{u}, \tilde{u}) = (f, \tilde{u})$, as proved by `Papers.arxiv_2203_16035.erratum_theorem41_projection_identity_counterexample` (`ErrataSmallDomain.lean`).
   - At `paper2.tex:699, 708`, $\|\tilde{u}\|_{L^2(\Omega)}$ is bounded by $\kappa_0^{-1/2} \|\tilde{u}\|_a$ without the domain Poincaré constant $C_P$, which fails on domains with $C_P > 1$, as proved by `Papers.arxiv_2203_16035.erratum_theorem41_poincare_omission_counterexample` on $\Omega = (0,10)^2$ (`ErrataLargeDomain.lean`).
   - Both omissions are repaired in `LocalSpectralSystem.sNorm_energyProjection_le` (`Theorem41.lean`), giving $\|\tilde{u}\|_s \le H^{-1} C_P^2 \kappa_1 \kappa_0^{-1} \beta_1^2 (\|\kappa^{-1/2}|\bm{\beta}|^{-1} f\|_{L^2(\Omega)} + \|\kappa^{-1/2}\nabla u\|_{L^2(\Omega)})$, which preserves both the general and logarithmic oversampling convergence bounds of Theorem 4.1.
