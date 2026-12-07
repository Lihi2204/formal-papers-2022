# Impact of Radiation and Slip Conditions on MHD Flow of Nanofluid Past an Exponentially Stretched Surface

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All items below refer to the compiled preprint `Second_Paper.tex` (`arXiv:2211.04028v1`, submission date `2022-11-08`). Each entry documents a formula discrepancy under the paper's own standing positivity and physical assumptions, provides a compiling Lean 4 counterexample on genuine physical or discrete configurations in [`Errata.lean`](Papers/arxiv_2211_04028/Errata.lean), and records the repaired formalization used across the development.

---

### 1. Forchheimer Parameter (`Fr` vs. `2 L F`)

- **Source location**: Section 2 (line 116) and Section 2.2 (line 234) of `Second_Paper.tex` (`arXiv:2211.04028v1`).
- **Note**: Under Eq. (2), the text defines $F = \frac{c_b}{\sqrt{K_1} L}$, under which the similarity substitution $u = U_w(x) f'(\eta)$ maps the Forchheimer term $-F u^2$ in Eq. (2) to $-Fr (f')^2$ in Eq. (9) with $Fr = 2 L F = \frac{2 c_b}{\sqrt{K_1}}$. Section 2.2 instead writes $F_r = \frac{c_b}{2 \sqrt{K_1}}$, which differs by a factor of $4$ from $2 L F$ whenever $c_b \neq 0$.
- **Lean witness & repair**:
  - Amended definition: `effectiveODEParams` uses `Fr := 2 * cfg.L * cfg.F` (`BoundaryLayerPDE.lean`), which satisfies the exact PDE–ODE bridge (`similarity_reduction_iff`).
  - Counterexamples (`Errata.lean`): `effectiveODEParams_Fr_eq_four_mul_paperForchheimer` proves `(effectiveODEParams cfg Kval).Fr = 4 * paperForchheimer cfg x` whenever $F = c_b / (\sqrt{K_1(x)} L)$, and `errataPorousConfig_forchheimer_ne` instantiates this on `errataPorousConfig` (`errataPorousConfig_isPositive`) showing `paperForchheimer errataPorousConfig 0 = 1 / 2 ≠ 2 = (effectiveODEParams errataPorousConfig Kval).Fr`.

### 2. Magnetic Field Parameter (`ρ_f` vs. `ρ_{nf}` in `M`)

- **Source location**: Section 2, Eq. (2) (line 109), and Section 2.2, Eq. (9) (line 221) and line 234 of `Second_Paper.tex` (`arXiv:2211.04028v1`).
- **Note**: Eq. (2) includes the Lorentz damping term $-\frac{\sigma B^2}{\rho_{nf}} u$ divided by the nanofluid density $\rho_{nf}$. Dividing the momentum PDE by $\frac{U_w^2}{2L}$ yields $-M f'$ in Eq. (9) with $M = \frac{2 \sigma B_0^2 L}{\rho_{nf} U_0}$, whereas line 234 prints $M = \frac{2 \sigma B^2 L}{\rho_f U_w}$ using the base-fluid density $\rho_f$ instead of $\rho_{nf}$.
- **Lean witness & repair**:
  - Amended definition: `effectiveODEParams.M` (`BoundaryLayerPDE.lean`) divides by `nanoDensity cfg.base cfg.cnt cfg.φ`.
  - Counterexamples (`Errata.lean`): `paperMagnetic_ne_effectiveODEParams_M` proves strict inequality whenever $0 < \phi$, $\rho_f \neq \rho_s$, $\sigma \neq 0$, and $B_0 \neq 0$; `swcntKerosene_magnetic_erratum` instantiates this on the coupled physical witness `swcntKeroseneConfig` and `swcntKerosenePDE_sol`, proving that replacing `p.M` by `paperMagnetic swcntKeroseneConfig` makes `momentumODEResidual` nonzero at $\eta = 0$.

### 3. Thermal Radiation Coefficient (`(4/3) R` in Eq. (9))

- **Source location**: Section 2, Eqs. (3)–(4) (lines 113–125), and Section 2.2, Eq. (9) (line 222) and line 234 of `Second_Paper.tex` (`arXiv:2211.04028v1`).
- **Note**: Under the Rosseland approximation, Eq. (4) adds the diffusive term $\frac{16 \sigma^* T_\infty^3}{3 (\rho C_p)_{nf} K^*} \frac{\partial^2 T}{\partial y^2}$. Under the similarity transformation Eq. (7), multiplying by $\frac{2 L}{U_w T_0 e^{x/(2L)}}$ yields the coefficient $\frac{16 \sigma^* T_\infty^3}{3 K^* \nu_f (\rho C_p)_{nf}}$. Eq. (9) instead prints $\left[\frac{1}{Pr} \frac{K_{nf}/K_f}{(\rho C_p)_{nf}/(\rho C_p)_f} + \frac{4}{3} R\right] \theta''$ with $R = \frac{4 \sigma^* T_\infty^3}{K_{nf} K^*}$, omitting the factor $\frac{K_{nf}}{\nu_f (\rho C_p)_{nf}}$ in the radiative contribution.
- **Lean witness & repair**:
  - Amended definition: `effectiveODEParams.Cθ` (`BoundaryLayerPDE.lean`) uses `energyDiffusivityCoeff ... + rosselandFluxCoeff ... / (baseKinematicViscosity cfg.base * nanoHeatCapacity ...)`.
  - Counterexamples (`Errata.lean`): `effectiveODEParams_Cθ_sub_eq_paperRadiationCoeff_mul` establishes the exact discrepancy factor $\frac{K_{nf}}{\nu_f (\rho C_p)_{nf}}$, and `swcntKerosene_radiation_erratum` proves on `swcntKerosenePDE_sol` that replacing the radiative term in `Cθ` by `paperRadiationCoeff swcntKeroseneConfig 0` breaks `Cθ` and makes `energyODEResidual` nonzero at $\eta = 0$.

### 4. Local Reynolds Number Scaling in Skin Friction and Nusselt Number

- **Source location**: Section 2.2, Eqs. (11)–(13) (lines 239–257) and line 259 of `Second_Paper.tex` (`arXiv:2211.04028v1`).
- **Note**: Line 259 defines $Re_x = \frac{U_0 e^{x/L}}{\nu_f} = \frac{U_w(x)}{\nu_f}$ (missing a length scale). With $C_{fx} = \frac{\tau_w}{\rho_f U_w^2}$ and $Nu_x = \frac{x q_w}{k_f (T_w - T_\infty)}$ from Eq. (11), the reduced identity $\sqrt{Re} \, C_{fx} = (1-\phi)^{-5/2} f''(0)$ requires $Re = \frac{2 L U_w(x)}{\nu_f}$ (`reynoldsSheet`), while $Re_x^{-1/2} Nu_x = -(K_{nf}/K_f)\sqrt{x/(2L)}\theta'(0)$ requires $Re_x = \frac{x U_w(x)}{\nu_f}$ (`reynoldsLocalX`).
- **Lean witness & repair**:
  - Amended theorems: `sqrt_reynolds_skinFriction_eq` and `inv_sqrt_reynolds_nusselt_eq` (`BoundaryLayerPDE.lean`) prove both reduced identities using `reynoldsSheet` and `reynoldsLocalX`, respectively.
  - Counterexample (`Errata.lean`): `swcntKerosene_reynolds_erratum` proves at $x = 3$ on `swcntKerosenePDE_sol` that `paperReynolds` differs from both `reynoldsSheet` and `reynoldsLocalX` and shows that neither Eq. (13) identity holds with `paperReynolds`.

### 5. First-Order `bvp4c` Energy Equation

- **Source location**: Section 3.1, lines 280–282 of `Second_Paper.tex` (`arXiv:2211.04028v1`).
- **Note**: In the five-component `bvp4c` system, line 282 writes
  $$\theta'' = \left(Pr \frac{(\rho C_p)_{nf}/(\rho C_p)_f}{K_{nf}/K_f} + \frac{3}{4} R\right)(h(2)h(4) - h(1)h(5)),$$
  inverting the thermal diffusivity and $(4/3)R$ summands individually rather than taking the reciprocal $\frac{1}{C_\theta}$ of the entire sum (and line 280 repeats $\theta = h(4)$ in place of an ODE component).
- **Lean witness & repair**:
  - Amended formulation: `bvp4cVectorField` and `isReducedODEBVPSol_iff_isBvp4cSol` (`QualitativeODE.lean`) divide by `p.Cθ`.
  - Counterexamples (`Errata.lean`): `inv_add_radiation_lt` proves $\frac{1}{E_0 + (4/3)r} < \frac{1}{E_0} + \frac{3}{4} r$ for all $E_0, r > 0$, and `swcntKerosene_bvp4c_erratum` proves on `swcntKerosenePDE_sol` that `bvp4cVectorField p h0 4 = θ''(0)` whereas `paperBvp4cThetaSecond` strictly exceeds `θ''(0)` under both the effective radiation term and the paper's `R` formula.

### 6. Keller-Box First-Order Momentum Equation Eq. (15) and Slip BC Eq. (17)

- **Source location**: Section 3.2.1, Eq. (15) (line 311) and Eq. (17) (line 325) of `Second_Paper.tex` (`arXiv:2211.04028v1`).
- **Note**: Under $f' = m$ and $m' = n$ (Eq. (14)), the magnetic term $-M f'$ in Eq. (9) becomes $-M m$, whereas Eq. (15) prints $-M n$. Similarly, Eq. (17) writes the wall velocity-slip boundary condition as $m(0) = 1 + \lambda n(0)$, omitting the viscosity-density factor $A_1$ present in Eq. (10) and Eq. (24). (In Section 3.2.2, line 361 also lists $j = 1, \dots, J-1$ although a $J$-cell grid reaching $(m_J, \theta_J)$ uses $j = 1, \dots, J$.)
- **Lean witness & repair**:
  - Amended formulation: `IsKellerFirstOrderSol` and `isReducedODEBVPSol_iff_isKellerFirstOrderSol` (`KellerBox.lean`) use `- p.M * m` and `1 + p.A1 * p.lam * n 0`.
  - Counterexample (`Errata.lean`): `swcntKerosene_keller_first_order_erratum` proves on `swcntKerosenePDE_sol` that $A_1 \neq 1$, $\lambda > 0$, and $f''(0) < 0 < f'(0)$, so both `paperKellerMomentumFirstOrder` and `paperKellerSlipBC` fail on the exact first-order solution.

### 7. Keller-Box Finite-Difference Momentum Equation Eq. (22)

- **Source location**: Section 3.2.2, line 356 (equation preceding Eq. (23)) of `Second_Paper.tex` (`arXiv:2211.04028v1`).
- **Note**: The centered finite-difference momentum display prints $(\mu_{nf}/\mu_f)/(\rho_{nf}\rho_f)$ instead of $A_1 = (\mu_{nf}/\mu_f)/(\rho_{nf}/\rho_f)$ (missing fraction bar), $-Fr [h_j/2] (m_j + m_{j-1})^2$ instead of $-Fr [h_j/4] (m_j + m_{j-1})^2$, and $-M [h_j/2] (n_j + n_{j-1})$ instead of $-M [h_j/2] (m_j + m_{j-1})$.
- **Lean witness & repair**:
  - Amended formulation: `kellerCellResidual` (`KellerBox.lean`) uses `p.A1`, `p.Fr * (g.h j / 4)`, and `p.M * (g.h j / 2) * (kM w j.succ + kM w j.castSucc)`, satisfying `kellerCellResidual_truncation_o_h2`.
  - Counterexamples (`Errata.lean`): `tendsto_paperKellerMomentumFD_div_h` proves that dividing `paperKellerMomentumFD` by $h$ on `[0, h]` converges as $h \to 0^+$ to a non-consistent residual `(A_1 / ρ_f^2 - A_1) f'''(0) - Fr f'(0)^2 - M (f''(0) - f'(0))`; `swcntKerosene_keller_fd_erratum` verifies on `swcntKerosenePDE_sol` that this mismatch occurs at $h = 1$ and that the $h \to 0^+$ limit $L$ is strictly nonzero.

### 8. Newton Linearization Coefficients and Residuals

- **Source location**: Section 3.2.3, lines 398–414 of `Second_Paper.tex` (`arXiv:2211.04028v1`).
- **Note**: Relative to the exact Fréchet linearization $D R_{\mathrm{cell}}(w)\delta = -R_{\mathrm{cell}}(w)$ of the centered Keller-box residual `kellerCellResidual`, the printed displays in lines 398–414 exhibit:
  - `(d_1)_j, (d_2)_j`: missing division bar in $\rho_{nf}\rho_f$.
  - `(d_5)_j = (d_6)_j`: inverted sign $+ h_j (2 + Fr) m_{j-1/2}$ instead of $- h_j (2 + Fr) m_{j-1/2}$.
  - `(e_1)_j, (e_2)_j`: an overall minus sign in $(e_1)_j$ and $-2 C_\theta$ subtracted in $(e_2)_j$.
  - `(e_5)_j = (e_6)_j`: an extra factor $h_j$ and positive sign ($\frac{h_j}{2} h_j \theta_{j-1/2}$) instead of $-\frac{h_j}{2} \theta_{j-1/2}$.
  - `(e_7)_j = (e_8)_j`: positive sign $\frac{h_j}{2} m_{j-1/2}$ instead of $-\frac{h_j}{2} m_{j-1/2}$.
  - `(R_4)_j, (R_5)_j`: inverted coefficient factors ($(\rho_{nf}/\rho_f)/(\mu_{nf}/\mu_f)$ and $Pr (\rho C_p)_{nf}/(\rho C_p)_f / (K_{nf}/K_f) + \frac{3}{4} R$), $o$ written in place of $n$ in $(R_4)_j$, and mismatched signs relative to $-R_{\mathrm{cell}}$.
- **Lean witness & repair**:
  - Amended formulation: `newtonD1`–`newtonD6`, `newtonE1`–`newtonE8`, `kellerCellLinearMap`, and `hasFDerivAt_kellerCellResidual` (`KellerBox.lean`).
  - Counterexample (`Errata.lean`): `concreteBlock_newton_coeffs_erratum` proves on `(concreteBlockParams, concreteBlockGrid, concreteBlockState)` at cell `0` that `paperNewtonD5`, `paperNewtonE1`, `paperNewtonE2`, `paperNewtonE5`, `paperNewtonE7`, `paperNewtonR4`, and `paperNewtonR5` all strictly differ from the exact Fréchet Jacobian entries and negated residual `-kellerCellResidual`.

### 9. Homogeneous Increment BCs Eq. (27) and Wall Block `[D_1]`

- **Source location**: Section 3.2.3, Eq. (27) (lines 417–424), and Section 3.2.4, `[D_1]` display (lines 503–513) of `Second_Paper.tex` (`arXiv:2211.04028v1`).
- **Note**: Eq. (27) specifies seven homogeneous conditions $\delta f_0 = \delta m_0 = \delta n_0 = \delta \theta_0 = \delta o_0 = \delta m_J = \delta \theta_J = 0$. Enforcing $\delta m_0 = \delta n_0 = \delta \theta_0 = \delta o_0 = 0$ simultaneously overdetermines the $(5J) \times (5J)$ linearized Keller-box system instead of maintaining the linearized slip relations $\delta m_0 = A_1 \lambda \delta n_0$ and $\delta \theta_0 = \delta \, \delta o_0$. Consistently with freezing $\delta n_0, \delta o_0$, the printed `[D_1]` matrix in Section 3.2.4 omits the $-A_1 \lambda$ and $-\delta$ slip couplings in columns `0` and `1`.
- **Lean witness & repair**:
  - Amended formulation: `SatisfiesLinearizedKellerBC` (`KellerBox.lean`), `kellerBlockD ... 0`, `unpackKellerDelta`, and `kellerCellLinearMap_eq_iff_blockTridiag` (`BlockSolver.lean`).
  - Counterexamples (`Errata.lean`): `concreteBlock_zeroIncrementBC_no_solution` proves no Newton increment satisfies `paperKellerZeroIncrementBC`, and `concreteBlock_paperBlockD1_erratum` proves on `(concreteBlockParams, concreteBlockGrid, concreteBlockState)` that `paperBlockD1 ≠ kellerBlockD ... 0`, substituting `paperBlockD1` does not satisfy the matrix-vector equation for the unique Newton solution, and no solution of the `paperBlockD1` system unpacks to a linearized Newton step.

### 10. Block LU Forward Recursion Eq. (30)

- **Source location**: Section 3.2.4, Eq. (30) (lines 595–602) of `Second_Paper.tex` (`arXiv:2211.04028v1`).
- **Note**: In the block LU factorization `[D] = [L][U]` of a block-tridiagonal matrix, matching the $(j, j+1)$ block for $j \ge 2$ yields $[\alpha_j][\Gamma_j] = [F_j]$ (and subdiagonal $[\beta_j] = [E_j]$). Line 600 instead prints $[D_j][\Gamma_j] = [F_j]$ using the original diagonal block $[D_j]$ instead of the Schur pivot $[\alpha_j]$ (and writes $j = 2, 3, \dots, J$ even though $[F_J]$ is absent for $J$ blocks).
- **Lean witness & repair**:
  - Amended formulation: `kellerAlpha`, `kellerBeta`, `kellerGamma`, `kellerAlpha_mul_kellerGamma`, and `kellerBlockTridiag_eq_L_mul_U` (`BlockSolver.lean`).
  - Counterexample (`Errata.lean`): `errataThreeCell_blockLU_recursion_erratum` constructs a 3-cell (`m = 2`) system `(concreteBlockParams, errataThreeCellGrid, errataThreeCellState)` satisfying `SatisfiesKellerBC`, verifies invertibility of `α₀` and `α₁` and the amended identity `α₁ Γ₁ = F₁`, and proves `(D₁ Γ₁) 0 0 = -(73 / 114) ≠ -(1 / 2) = F₁ 0 0`.

### Similarity-Reduction Hypotheses and Witness Configuration

- **Exact self-similarity hypotheses (`similarity_reduction_iff`)**: In `BoundaryLayerPDE.lean`, reducing the 2D momentum PDE (Eq. (2)) to the autonomous ODE (Eq. (9)) with constant porosity and Forchheimer parameters requires the porous-medium permeability to vary exponentially as $K_1(x) = K_{1,0} e^{-x/L}$ (so that $K = \frac{2 \nu_{nf} L}{K_1(x) U_w(x)}$ is independent of $x$) and the inertia coefficient $F$ to be spatially constant (decoupled from the $x$-dependent expression $\frac{c_b}{\sqrt{K_1(x)} L}$ written under Eq. (2)).
- **Closed-form exponential witness (`swcntKeroseneConfig`)**: To instantiate the closed-form exponential similarity solution (`exactExpSol_isReducedODEBVPSol`) on a concrete coupled SWCNT–kerosene PDE/ODE configuration (`swcntKerosenePDE_sol`), `swcntKeroseneConfig` sets $F = -1/2$ (yielding $Fr = 2 L F = -1$).

## Source & Attribution

- **Title**: *Impact of Radiation and Slip Conditions on MHD Flow of Nanofluid Past an Exponentially Stretched Surface*
- **Author(s)**: Diksha Sharma, Shilpa Sood
- **Copyright**: Copyright © 2022 Diksha Sharma, Shilpa Sood (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2211.04028v1 (`arXiv:2211.04028v1`, submitted 2022-11-08); arXiv math.DS (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization models the analytical model, similarity PDE–ODE reduction, qualitative ODE bounds, numerical discretization, and linear-solver algebra from `Second_Paper.tex` (`arXiv:2211.04028v1`, 2022-11-08) in Lean 4 (`v4.36.0`), **proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) only**.

Specifically, the Lean development covers:

1. **Thermophysical nanofluid relations** (Section 2, Eq. (5), Table 1, $Pr = 21$): Brinkman viscosity, effective density, kinematic viscosity, volumetric heat capacity, Maxwell–Garnett thermal conductivity, positivity on $\phi \in [0, 1)$, strict monotonicity in $\phi$, and exact strict SWCNT vs. MWCNT comparisons on $\phi \in (0, 1)$.
2. **2D MHD Darcy–Forchheimer boundary-layer PDEs and similarity reduction** (Sections 2, 2.1, 2.2, Eqs. (1)–(4), (6)–(13)): Rosseland $T^4$ Taylor linearization with exact remainder, 2D boundary-layer PDEs with exponentially stretching wall velocity, transverse magnetic field, Darcy–Forchheimer drag, wall suction/blowing, velocity slip, and thermal jump, bidirectional similarity reduction (`similarity_reduction_iff`), skin-friction and local Nusselt number identities, and a non-degenerate coupled SWCNT–kerosene PDE/ODE witness (`swcntKerosenePDE_sol`).
3. **Reduced similarity ODE BVP, `bvp4c` reformulation, and qualitative bounds** (Sections 2.2 and 3.1, Eqs. (9)–(10)): equivalence with the 5-component first-order `bvp4c` system (`isReducedODEBVPSol_iff_isBvp4cSol`), momentum integral identity, wall shear-stress sign $f''(0) < 0$ and velocity bound $f'(\eta) \le 1$ via the maximum principle, strict temperature positivity $\theta(\eta) > 0$, negative wall gradient $\theta'(0) < 0$, and strict antitonicity of $\theta$ via integrating factors and backward uniqueness, plus explicit exponential BVP solutions.
4. **Keller-box discretization and Newton linearization** (Sections 3.2.1–3.2.3, Eqs. (14)–(27)): first-order ODE system equivalence, nonuniform positive-step grid and centered finite-difference residual (`kellerCellResidual`), second-order $O(h_j^2)$ local truncation error bound (`kellerCellResidual_truncation_o_h2`), exact Fréchet derivative (`hasFDerivAt_kellerCellResidual`) with quadratic error bound (`kellerCellQuadError_bound`), and linearized slip-BC preservation (`satisfiesKellerBC_add_of_linearBC`).
5. **Cebeci–Bradshaw $5 \times 5$ block-tridiagonal solver** (Section 3.2.4, Eqs. (28)–(35)): wall-slip-coupled `[D_1]` and interior blocks, block LU factorization `[D] = [L][U]` (`kellerBlockTridiag_eq_L_mul_U`), determinant formula (`det_kellerBlockTridiag_eq_prod_alpha`), Thomas forward/backward sweep existence and uniqueness (`kellerBlockSystem_solve_eq`, `kellerBlockSystem_unique`), quadratic one-step Newton residual decay (`kellerNewtonStep_residual_bound`), and an explicit invertible $J = 2$ witness (`concreteBlockWitness`).
6. **Source discrepancy witnesses** (`## Formalization Notes`): compiling Lean disproofs on positive physical configurations, exact PDE/ODE solutions, and discrete Keller-box grids for ten formula discrepancies in `Second_Paper.tex`, together with the amended statements.

**Explicitly unformalized parts**:
- General analytical existence and uniqueness of global solutions to the coupled nonlinear boundary value problem across arbitrary parameter choices (the paper obtains numerical profiles via MATLAB rather than proving a general existence theorem; this formalization establishes qualitative a priori properties for any classical solution alongside explicit closed-form exponential and SWCNT–kerosene witnesses).
- Section 4 MATLAB numerical tables (Tables 2–4), parameter-variation figures (Figures 2–3), and empirically reported parameter sweeps; additionally, the external image files referenced in `Second_Paper.tex` are not present in the source archive.

## Module Structure

| Source Section / Equations | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Root umbrella | [`Papers/arxiv_2211_04028.lean`](Papers/arxiv_2211_04028/) | Public re-export of all six submodules |
| Sec. 2, Eq. (5), Table 1, Eqs. (9)–(10) | [`Thermophysical.lean`](Papers/arxiv_2211_04028/Thermophysical.lean) | `BaseFluidSpec`, `NanoparticleSpec`, `keroseneOilPr21`, `swcntSpec`, `mwcntSpec`, `viscDensityRatioA1`, `energyDiffusivityCoeff`, `nanoThermalConductivity_strictMonoOn`, `nanoThermalConductivity_swcnt_gt_mwcnt` |
| Sec. 2.2 & 3.1, Eqs. (9)–(10), `bvp4c` | [`QualitativeODE.lean`](Papers/arxiv_2211_04028/QualitativeODE.lean) | `ODEParams`, `IsReducedODEBVPSol`, `isReducedODEBVPSol_iff_isBvp4cSol`, `momentum_integral_identity`, `rayDeriv2_zero_neg_of_momentum`, `theta_pos_and_strictAnti_of_energy`, `exactExpSol_isReducedODEBVPSol` |
| Sec. 2, 2.1, 2.2, Eqs. (1)–(4), (6)–(8), (11)–(13) | [`BoundaryLayerPDE.lean`](Papers/arxiv_2211_04028/BoundaryLayerPDE.lean) | `rosselandTaylorRemainder_eq`, `BoundaryLayerConfig`, `effectiveODEParams`, `IsBoundaryLayerPDESol`, `similarity_reduction_iff`, `sqrt_reynolds_skinFriction_eq`, `inv_sqrt_reynolds_nusselt_eq`, `swcntKerosenePDE_sol` |
| Sec. 3.2.1–3.2.3, Eqs. (14)–(27) | [`KellerBox.lean`](Papers/arxiv_2211_04028/KellerBox.lean) | `isReducedODEBVPSol_iff_isKellerFirstOrderSol`, `KellerGrid`, `KellerState`, `kellerCellResidual`, `kellerCellResidual_truncation_o_h2`, `kellerCellLinearMap`, `hasFDerivAt_kellerCellResidual`, `satisfiesKellerBC_add_of_linearBC` |
| Sec. 3.2.4, Eqs. (28)–(35) | [`BlockSolver.lean`](Papers/arxiv_2211_04028/BlockSolver.lean) | `kellerBlockD`, `kellerBlockTridiag`, `kellerBlockTridiag_eq_L_mul_U`, `det_kellerBlockTridiag_eq_prod_alpha`, `kellerBlockSystem_solve_eq`, `kellerBlockSystem_unique`, `kellerNewtonStep_residual_bound`, `concreteBlockWitness` |
| Sec. 2, 2.2, 3.1, 3.2 discrepancies | [`Errata.lean`](Papers/arxiv_2211_04028/Errata.lean) | `errataPorousConfig_forchheimer_ne`, `swcntKerosene_magnetic_erratum`, `swcntKerosene_radiation_erratum`, `swcntKerosene_reynolds_erratum`, `swcntKerosene_bvp4c_erratum`, `swcntKerosene_keller_first_order_erratum`, `swcntKerosene_keller_fd_erratum`, `concreteBlock_newton_coeffs_erratum`, `concreteBlock_paperBlockD1_erratum`, `errataThreeCell_blockLU_recursion_erratum` |

## Verification

Built and checked against Lean `v4.36.0` using:

- `lake build`
- `lake exe runLinter --no-build`
- `lake exe module-system Papers.arxiv_2211_04028`
- `lake exe axioms --module Papers.arxiv_2211_04028` (all declarations use only `[propext, Classical.choice, Quot.sound]`)
