# LoMaC Low-Rank Tensor Nodal DG Method for Vlasov Dynamics (`arXiv:2210.07208v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Wei Guo, Jannatul Ferdous Ema, and Jing-Mei Qiu, *A Local Macroscopic Conservative (LoMaC) low rank tensor method with the discontinuous Galerkin method for the Vlasov dynamics* (`arXiv:2210.07208v1`), proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.

## Source & Attribution

- **Title**: *A Local Macroscopic Conservative (LoMaC) low rank tensor method with the discontinuous Galerkin method for the Vlasov dynamics*
- **Author(s)**: Wei Guo, Jannatul Ferdous Ema, Jing-Mei Qiu
- **Copyright**: Copyright © 2022 Wei Guo, Jannatul Ferdous Ema, Jing-Mei Qiu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2210.07208 (`arXiv:2210.07208v1`); arXiv math.NA (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Axioms**: Every theorem in `Papers.arxiv_2210_07208` depends solely on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- **Compiled TeX scope (`main_conser_DG.tex`)**: Covers the active compiled text (`title.tex`, `intro.tex`, `algorithm.tex` lines 1–405, `numerical.tex`, `conclusion.tex`), including the interplay summarized in Figure 1.1 (`kineticmacro.png`), Sections 2–3, and the analytical benchmark setups, PDEs, moments, conservation identities, and low-rank / Hierarchical Tucker factorizations of Section 4 (`\label{ex:linear}`–`\label{ex:two2d}`). Section 4 convergence tables and time-evolution plots (`Table 4.1`, `Table 4.2`, Figures 4.1–4.15) report computational experiment outputs and are not numerically simulated inside Lean.
- **Errata and repairs**: Five statement/sign discrepancies in the compiled preprint (`\eqref{eq:ener}`, `\eqref{eq:DG_1}` line 118, `\eqref{eq:f1}`, `\eqref{eq: weighted_SVD}`–`\eqref{eq: weighted_T}`, and `\eqref{eq:lowrankmethod}`) are documented with compiling counterexamples and sharp repairs in [Formalization Notes](#formalization-notes).

## Module Map

- [Papers/arxiv_2210_07208.lean](Papers/arxiv_2210_07208/): Root export module importing all six submodules in `namespace Papers.arxiv_2210_07208`.
- [ContinuousVlasov.lean](Papers/arxiv_2210_07208/ContinuousVlasov.lean): Section 2 continuous $d$-dimensional and 1D1V Vlasov–Poisson macroscopic moments (`\eqref{eq: mass_d}`–`\eqref{eq: energy_d}`), velocity integration by parts, local mass/momentum/kinetic/total-energy balance laws (`\eqref{eq:mass}`–`\eqref{eq:ener}`), 1D periodic global energy conservation, low-rank Schmidt moment factorization (`\eqref{eq: fn1}`), `erratum_eq_ener_counterexample`, and joint non-vacuity witness `liftScalar1D_fEx_balance_witness`.
- [NodalDG.lean](Papers/arxiv_2210_07208/NodalDG.lean): Section 3.1 shifted $(k+1)$-point Gauss–Legendre quadrature on $[-1/2, 1/2]$, Cartesian 1D/1D1V partitions (`GridPartition1D`, `PhaseMesh1D1V`), piecewise $Q^k$ nodal Lagrange basis (`nodalCellPoly`), one-sided traces (`tendsto_nodalCellPoly_left`, `tendsto_nodalCellPoly_right`), exact weak-to-nodal DG equivalence (`weakDG_iff_nodalDG0`, `nodalDG0_iff_repairedDG1`), 1D upwind DG differentiation operators with SBP cell-integral identities (`sum_weighted_upwindNegDivPos`, `sum_weighted_upwindNegDivNeg`) and periodic conservation (`sum_periodicNegDiv_add_eq_zero`), plus `erratum_eq_DG1_sign_counterexample`.
- [WeightedProjection.lean](Papers/arxiv_2210_07208/WeightedProjection.lean): Section 3.2 (items 1–2) discrete quadrature weights (`\eqref{eq: weight}`), unweighted and weighted discrete inner products (`\eqref{eq: inner}`, `\eqref{eq: inner_prod_d}`, `\eqref{eq: inner_xv}`), discrete macroscopic observables and low-rank evaluation (`\eqref{eq:rho_j_kappa}`), three-term weighted Gram–Schmidt orthogonal projection `projN` onto $\mathrm{span}\{1_v, v, v^2\}$ (`\eqref{eq: proj}`), conservative decomposition `f = f₁ + f₂` preserving discrete mass, momentum, and kinetic energy for arbitrary meshes with at least 3 velocity nodes (`discreteMoments_lomacProjGeneral_and_remainder`), reflection-symmetry specialization (`lomacMacroReconSymm_eq_general_of_zero_odd_moments`), and `erratum_eq_f1_asymmetric_grid_counterexample`.
- [WeightedSVD.lean](Papers/arxiv_2210_07208/WeightedSVD.lean): Section 3.2 (item 3) weighted SVD truncation `weightedSvdTrunc` (`\eqref{eq: weighted_T}`) and `\eqref{eq: inner_xv}`-isometric `weightedSvdTruncIso` built on `Matrix.truncSvdTol`, Frobenius isometry `xvWeightedInner_eq_frobenius_rescale`, `erratum_weighted_svd_scale_not_isometric`, right-kernel preservation (`truncSvdTol_mulVec_eq_zero`), factorwise low-rank scaling, and zero-moment preservation of the truncated remainder (`discreteMoments_weightedSvdTrunc_eq_zero`, `discreteMoments_weightedSvdTruncIso_eq_zero`).
- [LoMaCScheme.lean](Papers/arxiv_2210_07208/LoMaCScheme.lean): Section 3.3 explicit 3-step SSP2 multistep integrator (`sspMultistep3`) with normalization, order-2 consistency, and Dahlquist root condition; Step 1 low-rank kinetic update matching full 2D upwind nodal DG (`lowRankStep1Update_eq_dg2dUpwindSspStep`); Step 3 KFVS fluxes (`\eqref{eq:Fpm}`), low-rank evaluation, flux-sum consistency (`kfvsFlux_add_eq_macroFlux`), conservative macroscopic DG update (`\eqref{eq:Uupdate_0}`), periodic 1D LDG Poisson solver (`IsPeriodicLDGPoisson`) with charge neutrality and witness `isPeriodicLDGPoisson_witness`; Step 4 full LoMaC update (`lomacStep`); local and global conservation (`lomac_local_and_global_conservation`, Section 3.3 Proposition); non-degenerate intended-domain witness `lomacStep_intended_domain_witness`; and `erratum_lowrankmethod_sign_counterexample`.
- [Benchmarks.lean](Papers/arxiv_2210_07208/Benchmarks.lean): Section 4 analytical properties for all seven examples (`\label{ex:linear}`–`\label{ex:two2d}`): 2D linear advection exact PDE & rank-2 decomposition, forced 1D1V Vlasov–Poisson PDE, Poisson equation, macroscopic balance laws, global conservation, periodicity & rank-1 separability, 1D1V weak/strong Landau damping & bump-on-tail initial moments/periodicity/neutrality, and 2D2V weak Landau damping & two-stream instability 3-way Hierarchical Tucker rank-1 factorizations and 2D charge neutrality.

## Reused Shared Carriers

- `KineticTransport.{vlasovMacroscopicDensity, vlasovTransportEval}` (`PaperLib.Analysis.KineticTransport.VlasovPoisson`)
- `Quadrature.{gaussLegendreUnitNodes, gaussLegendreUnitRule}` and exactness, positivity, strict monotonicity, and reflection properties (`PaperLib.NumericalAnalysis.Quadrature.GaussLegendreLobatto`)
- `Quadrature.UnitRule`, `Lagrange.basis` (`PaperLib.NumericalAnalysis.Quadrature.LagrangeInterpolation`)
- `NumericalAnalysis.DiscontinuousGalerkin.{diffMatrix1D, nodalExpansion2D, diffMatrix1D_affine, IsIntervalMesh, meshStep}` (`PaperLib.NumericalAnalysis.DiscontinuousGalerkin.NodalAdvection`)
- `Matrix.{truncSvdTol, truncSvdPinv, truncSvdTol_def, truncSvdPinv_mul_self, truncSvdTol_eq_self_of_nonpos}` (`PaperLib.NumericalAnalysis.LinearAlgebra.TruncatedSVD`)
- `LinearMultistep` with `IsNormalized`, `IsExplicit`, `IsConsistentOfOrder`, `SatisfiesDahlquistRootCondition`, `rhoPoly`, and `multistepDefect` (`PaperLib.NumericalAnalysis.TimeIntegration.Multistep.Basic`)

## Main Formalized Results

1. **Continuous Vlasov–Poisson & Balance Laws** (`ContinuousVlasov.lean`):
   - `vlasov_dd_mass_balance`, `vlasov_dd_momentum_balance`, `vlasov_dd_kinetic_energy_balance`, and `vlasov_dd_total_energy_balance` establish the $d$-dimensional macroscopic balance equations, matching the continuous-level system illustrated in Figure 1.1 (`kineticmacro.png`) up to the repaired local energy source $\mathbf{E}\cdot(\partial_t\mathbf{E}+\mathbf{J})$ for `\eqref{eq:ener}`.
   - `vlasov_1d_periodic_global_energy_conservation` recovers global total energy conservation under periodic boundary conditions and spatially constant Ampère residual $\partial_t E + J$.
2. **Nodal DG Equivalence & Discrete Conservation** (`NodalDG.lean`):
   - `weakDG_iff_nodalDG0` and `nodalDG0_iff_repairedDG1` establish exact algebraic equivalence between the weak piecewise-$Q^k$ DG scheme (`\eqref{eq:DG}`) and the Gauss–Legendre nodal upwind scheme (for degree-$\le 1$ electric field $E$ and degree-$\le k$ numerical flux traces).
   - `sum_weighted_upwindNegDivPos`, `sum_weighted_upwindNegDivNeg`, `sum_periodicNegDivPos_eq_zero`, and `sum_periodicNegDivNeg_eq_zero` establish local flux-difference summation by parts and global periodic conservation.
3. **Conservative Projection & Weighted SVD** (`WeightedProjection.lean`, `WeightedSVD.lean`):
   - `lomacProjGeneral_eq_lomacMacroReconGeneral` and `discreteMoments_lomacProjGeneral_and_remainder` prove that the Gram–Schmidt conservative projection $f_1 = w_M \star P_{\mathcal{N}}(\tilde{f})$ preserves discrete mass, momentum, and kinetic energy pointwise in space while the remainder $f_2 = f - f_1$ has identically zero macroscopic moments.
   - `discreteMoments_weightedSvdTrunc_eq_zero` and `discreteMoments_weightedSvdTruncIso_eq_zero` prove that applying `Matrix.truncSvdTol` under either weight convention keeps the discrete mass, momentum, and kinetic energy of $f_2$ identically zero.
4. **Full LoMaC Algorithm & Conservation Proposition** (`LoMaCScheme.lean`):
   - `sspMultistep3_isNormalized`, `sspMultistep3_isExplicit`, `sspMultistep3_isConsistentOfOrder_two`, and `sspMultistep3_dahlquistRootCondition` certify the 3-step SSP2 time integrator.
   - `lowRankStep1Update_eq_dg2dUpwindSspStep` verifies that the Step 1 low-rank tensor update equals the full 2D upwind nodal DG SSP2 kinetic step.
   - `lomac_local_and_global_conservation` proves the paper's Proposition (`algorithm.tex:399-402`): after Step 4 (`\eqref{eq: f_update}`), the updated kinetic solution reproduces $(\rho^{n+1, M}, J^{n+1, M}, \kappa^{n+1, M}, e^{n+1, M})$ nodewise, obeys exact cell-level conservative flux-difference updates on every cell $i$, and globally conserves total mass and total energy under periodic boundary conditions (and total momentum when the discrete electrostatic force sums to zero).
   - `lomacStep_intended_domain_witness` instantiates `lomac_local_and_global_conservation` on a concrete non-degenerate $2 \times 3$ Cartesian mesh of degree $k = 1$ with positive Maxwellian weights and positive truncation tolerance $\varepsilon = 10^{-3}$.
5. **Analytical Properties of Numerical Benchmarks** (`Benchmarks.lean`):
   - `linearAdvectionExact_pde`, `linearAdvectionExact_rank_two`.
   - `forcedVp_pde`, `forcedVp_poisson`, `forcedVp_macro_mass_balance`, `forcedVp_macro_momentum_balance`, `forcedVp_macro_energy_balance`, `forcedVp_global_conservation`, `forcedVpExactF_periodic_and_rank_one`.
   - `vlasovMass1D_landau1DInit`, `vlasovCurrent1D_landau1DInit`, `vlasovKineticEnergy1D_landau1DInit`, `landau1DInit_period_and_neutrality`, `landau1DInit_rank_one`.
   - `vlasovMass1D_bumpOnTail1DInit`, `bumpOnTail1DInit_period_and_rank_one`.
   - `landau2D2VInit_ht_factorization_and_density`, `landau2D2VInit_period_and_neutrality`.
   - `twoStream2D2VInit_ht_factorization_and_density`, `twoStream2D2VInit_period_and_neutrality`.

## Formalization Notes

All notes below concern the active compiled LaTeX source of Wei Guo, Jannatul Ferdous Ema, and Jing-Mei Qiu, *A Local Macroscopic Conservative (LoMaC) low rank tensor method with the discontinuous Galerkin method for the Vlasov dynamics*, `arXiv:2210.07208v1` (`main_conser_DG.tex` -> `intro.tex`, `algorithm.tex` lines 1–405, `numerical.tex`, `conclusion.tex`). Each substantive statement or sign discrepancy has an explicit counterexample theorem proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in `namespace Papers.arxiv_2210_07208`, together with a sharp repaired formulation used downstream.

### Discrepancies with Compiling Counterexamples and Repairs

### 1. Local total energy balance equation (`\eqref{eq:ener}`, `algorithm.tex:46`)

- **Compiled source**: Equation `\eqref{eq:ener}` (`algorithm.tex:46`) writes
  $\partial_t e + \nabla_{\mathbf{x}} \cdot \mathbf{Q} = 0$,
  where $e = \kappa + \frac{1}{2}|\mathbf{E}|^2$ (`algorithm.tex:38`).
- **Discrepancy**: Because $\partial_t \kappa + \nabla_{\mathbf{x}} \cdot \mathbf{Q} = \mathbf{E} \cdot \mathbf{J}$, adding $\partial_t (\frac{1}{2}|\mathbf{E}|^2) = \mathbf{E} \cdot \partial_t \mathbf{E}$ yields the pointwise balance law
  $\partial_t e + \nabla_{\mathbf{x}} \cdot \mathbf{Q} = \mathbf{E} \cdot (\partial_t \mathbf{E} + \mathbf{J})$.
  The right-hand side vanishes pointwise only when $\mathbf{E} \cdot (\partial_t \mathbf{E} + \mathbf{J}) = 0$ (for example, in spatial integrals under periodic boundary conditions when $\partial_t \mathbf{E} + \mathbf{J}$ is spatially constant by Ampère's law), not identically for arbitrary smooth Vlasov–Poisson solutions.
- **Counterexample (`ContinuousVlasov.lean`)**:
  `Papers.arxiv_2210_07208.erratum_eq_ener_counterexample` constructs the smooth 1D1V Vlasov–Poisson solution `fEx t x v = (2π)^{-1/2} exp(-(v - t)^2 / 2)`, `φEx t x = -x`, `EEx t x = 1`, `ρ0Ex = 1`, verifies `\eqref{vlasov1}` and `\eqref{poisson}` everywhere, and proves $\partial_t e + \partial_x Q = 1 \neq 0$ at $(t, x) = (1, 0)$. The companion witness `Papers.arxiv_2210_07208.liftScalar1D_fEx_balance_witness` verifies that all regularity, integrability, and decay hypotheses of the balance theorems hold jointly on this solution.
- **Repair (`ContinuousVlasov.lean`)**:
  `Papers.arxiv_2210_07208.vlasov_dd_total_energy_balance` proves $\partial_t e + \nabla_{\mathbf{x}} \cdot \mathbf{Q} = \langle \mathbf{E}, \partial_t \mathbf{E} + \mathbf{J} \rangle$ in arbitrary dimension $d$, and `Papers.arxiv_2210_07208.vlasov_1d_periodic_global_energy_conservation` recovers global periodic conservation $\int_a^b \partial_t e\,dx = 0$ whenever $\phi$ and $Q$ are periodic and $\partial_t E + J$ is spatially constant.

### 2. Inflow boundary sign in the $v^+$ upwind nodal DG term (`\eqref{eq:DG_1}`, `algorithm.tex:118`)

- **Compiled source**: In `\eqref{eq:DG_1}` (`algorithm.tex:118`), the $v^+_{j,jg}$ upwind term is written as
  $\frac{v^+_{j,jg}}{\omega_{ig} h_{x,i}} \bigl(\dots - f^{ig'', jg}_{h, i, j} L_{ig''}(\frac{1}{2}) L_{ig}(\frac{1}{2}) - f^{ig'', jg}_{h, i-1, j} L_{ig''}(\frac{1}{2}) L_{ig}(-\frac{1}{2})\bigr)$.
- **Discrepancy**: In the weak-to-nodal DG identity `\eqref{eq:DG}` (`algorithm.tex:110`), the upwind trace at the left interface $x_{i-1/2}$ carries $+ \hat{f}_{i-1/2, jg} L_{ig}(-1/2)$ (consistent with the $E^+$ term at `algorithm.tex:123`). With the minus sign on line 118, the operator fails to annihilate constants and is not conservative.
- **Counterexample (`NodalDG.lean`)**:
  `Papers.arxiv_2210_07208.erratum_eq_DG1_sign_counterexample` evaluates the literal line-118 term (`erratum_literalDG1RhsPos`) on a $k = 0$ mesh of cell width $h = 1$ with symmetric velocity domain $[-2, 2]$ (`[-2, 0, 2]`), cell $(1, 1)$ ($v = 1 > 0$), $E = 0$, and constant $f \equiv 1$, yielding $-2 \neq 0$, whereas `repairedDG1RHS` evaluates to $0$.
- **Repair (`NodalDG.lean`)**:
  `Papers.arxiv_2210_07208.nodalRes1D` and `Papers.arxiv_2210_07208.repairedDG1RHS` restore the `+` sign on the $i - 1$ inflow trace, proved equivalent to `\eqref{eq:DG}` in `weakDG_iff_nodalDG0` and `nodalDG0_iff_repairedDG1` and verified conservative in `sum_weighted_upwindNegDivPos` and `sum_periodicNegDivPos_eq_zero`.

### 3. Orthogonalization assumption in the explicit rank-three projection (`\eqref{eq:f1}`, `algorithm.tex:273-278`)

- **Compiled source**: Equation `\eqref{eq:f1}` (`algorithm.tex:273-278`) writes the projected distribution $\mathbf{f}_1$ as a three-term expansion in $\{1_v, \mathbf{v}, \mathbf{v}^2 - c \mathbf{1}_v\}$ with $c = \langle \mathbf{1}_v, \mathbf{v}^2 \rangle_{\mathbf{w}_M} / \|\mathbf{1}_v\|_{\mathbf{w}_M}^2$, claiming that $\{1_v, \mathbf{v}, \mathbf{v}^2 - c \mathbf{1}_v\}$ is orthogonal in $\langle \cdot, \cdot \rangle_{\mathbf{w}_M}$ and preserves discrete mass, momentum, and kinetic energy.
- **Discrepancy**: $\{1_v, \mathbf{v}, \mathbf{v}^2 - c \mathbf{1}_v\}$ is orthogonal only when the odd weighted moments $\langle \mathbf{v}, \mathbf{1}_v \rangle_{\mathbf{w}_M}$ and $\langle \mathbf{v}^2, \mathbf{v} \rangle_{\mathbf{w}_M}$ vanish (which holds on reflection-symmetric velocity grids with even weights, as used in the examples, but can fail on general non-uniform asymmetric partitions even over a symmetric interval $[-v_{\max}, v_{\max}]$).
- **Counterexample (`WeightedProjection.lean`)**:
  `Papers.arxiv_2210_07208.erratum_eq_f1_asymmetric_grid_counterexample` takes the symmetric velocity domain $[-10, 10]$ with non-uniform asymmetric partition `[-10, 0, 2, 10]` ($k = 0$) and standard Maxwellian weight $w_M(v) = \exp(-v^2/2)$, proving that the literal formula `lomacMacroReconSymm` (`\eqref{eq:f1}`) strictly violates discrete mass ($\rho$) and discrete momentum ($J$) conservation.
- **Repair (`WeightedProjection.lean`)**:
  `Papers.arxiv_2210_07208.lomacProjGeneral` and `Papers.arxiv_2210_07208.lomacMacroReconGeneral` implement the full three-term weighted Gram–Schmidt basis (`gsPhi1`, `gsPhi2`, `gsPhi3`). `discreteMoments_lomacMacroReconGeneral` and `discreteMoments_lomacProjGeneral_and_remainder` prove exact conservation of $(\rho, J, \kappa)$ on arbitrary Cartesian DG grids with at least 3 velocity nodes, while `zero_odd_moments_of_reflection_symm` and `lomacMacroReconSymm_eq_general_of_zero_odd_moments` prove agreement with `\eqref{eq:f1}` on reflection-symmetric grids.

### 4. Scaling vs. rescaling inner-product correspondence in weighted SVD (`\eqref{eq: weighted_SVD}`–`\eqref{eq: weighted_T}`, `algorithm.tex:282-296`)

- **Compiled source**: Equations `\eqref{eq: weighted_SVD}`–`\eqref{eq: weighted_T}` (`algorithm.tex:288-296`) scale $\mathbf{f}_2$ via $\tilde{\mathbf{f}}_2 = \mathbf{f}_2 / \sqrt{\bm{\omega} \star \mathbf{w}_M}$ before standard SVD truncation $\mathcal{T}_{\varepsilon}(\tilde{\mathbf{f}}_2)$ and rescale back by multiplying by $\sqrt{\bm{\omega} \star \mathbf{w}_M}$, right after defining the $\bm{\omega} \star \mathbf{w}_M$-weighted inner product `\eqref{eq: inner_xv}` (`algorithm.tex:285`).
- **Discrepancy**: The map sending `\eqref{eq: inner_xv}` isometrically to the unweighted Frobenius inner product is multiplication by $\sqrt{\bm{\omega} \star \mathbf{w}_M}$ (`xvWeightedInner_eq_frobenius_rescale`), whereas division by $\sqrt{\bm{\omega} \star \mathbf{w}_M}$ maps the inverse-weight inner product to Frobenius (`xvWeightedInner_weightedSvdScale`).
- **Counterexample (`WeightedSVD.lean`)**:
  `Papers.arxiv_2210_07208.erratum_weighted_svd_scale_not_isometric` constructs a $1 \times 1$ symmetric mesh $[0, 1] \times [-1, 1]$ with $w_M(v) = \exp(-v^2/2)$ and proves that the Frobenius norm squared of `weightedSvdScale PM wM F` differs from `xvWeightedInner PM wM F F`.
- **Clarification and verification (`WeightedSVD.lean`)**:
  We formalize both `weightedSvdTrunc` (the literal `\eqref{eq: weighted_T}` operator) and `weightedSvdTruncIso` (the `\eqref{eq: inner_xv}`-isometric counterpart). Because `Matrix.truncSvdTol` preserves right kernels (`truncSvdTol_mulVec_eq_zero`), **both** `discreteMoments_weightedSvdTrunc_eq_zero` and `discreteMoments_weightedSvdTruncIso_eq_zero` prove that zero discrete mass, momentum, and kinetic energy of $\mathbf{f}_2$ are preserved exactly under truncation.

### 5. Sign convention in the Step 1 low-rank update (`\eqref{eq:lowrankmethod}`, `algorithm.tex:320-331`)

- **Compiled source**: Equation `\eqref{eq:lowrankmethod}` (`algorithm.tex:320-325`) writes
  $\mathbf{f}^{n+1,*} = \frac{1}{4}\sum C_l^{n-2}(\cdots) + \frac{3}{4}\sum C_l^n(\cdots) - \frac{3}{2}\Delta t (\cdots)$
  and refers directly to `\eqref{eq: x-der-dg}` (`algorithm.tex:331`) for the upwind operators $D_x^\pm$, $D_v^\pm$.
- **Discrepancy**: In `\eqref{eq:DG_1}`–`\eqref{eq: v-der-dg}` (`algorithm.tex:116-157`), the operators $D_x^\pm, D_v^\pm$ have the negative sign from integrating $-v \partial_x f - E \partial_v f$ already absorbed (`\partial_t f = v^+ D_x^+ f + \cdots`). Pairing those negative-derivative DG operators with $-\frac{3}{2}\Delta t$ in `\eqref{eq:lowrankmethod}` flips the advection velocity sign. (As noted below, lines 322–324 also omit the summation $\sum_{l=1}^{r^n} C_l^n$ on the $\Delta t$ term.)
- **Counterexample (`LoMaCScheme.lean`)**:
  `Papers.arxiv_2210_07208.erratum_lowrankmethod_sign_counterexample` compares `erratum_literalLowRankStep1Update` against `lowRankStep1Update` on a 2-cell periodic $k=0$ mesh with $v = 1 > 0$, $E = 0$, $\Delta t = 1$, and initial spatial vector $(1, 0)$, obtaining $5/2$ instead of $-1/2$.
- **Repair (`LoMaCScheme.lean`)**:
  `Papers.arxiv_2210_07208.lowRankStep1Update` uses the positive upwind transport increment $+ \frac{3}{2}\Delta t$ with `periodicNegDivPos` / `periodicNegDivNeg` (equivalently $- \frac{3}{2}\Delta t$ with true derivative approximations `+∂_x`, `+∂_v`) and restores $\sum_{l=1}^{r^n} C_l^n$, proved entrywise equal to the full 2D upwind nodal DG SSP2 step `dg2dUpwindSspStep` in `lowRankStep1Update_eq_dg2dUpwindSspStep`.

### Minor Typographical and Notational Notes

The following minor notational typos in `algorithm.tex` and `numerical.tex` (`arXiv:2210.07208v1`) do not affect the mathematical arguments and are interpreted according to context:

- `algorithm.tex:38`: $\frac{1}{2}\mathbf{E}(\mathbf{x})^2$ omits time dependence and norm notation for $\frac{1}{2}|\mathbf{E}(\mathbf{x}, t)|^2$.
- `algorithm.tex:101, 103, 109, 111`: $\frac{d}{dx} L_{ig}(\xi_{ig''})$ and $\frac{d}{dv} L_{jg}(\eta_{jg''})$ omit the Jacobian factors $1/h_{x,i}$ and $1/h_{v,j}$ relative to the reference derivative (which appear explicitly in `\eqref{eq:DG_1}` as $\frac{1}{h_{x,i}} \frac{dL_{ig}}{d\xi}$ and $\frac{1}{h_{v,j}} \frac{dL_{jg}}{d\eta}$).
- `algorithm.tex:116`: `\xi_{ig'}` in $\frac{dL_{ig}}{d\xi}(\xi_{ig'})$ is a subscript typo for `\xi_{ig''}`, and the sums over $ig''$ and $jg''$ in `\eqref{eq:DG_1}` (`algorithm.tex:116-125`) apply to the trace sums as well as the volume quadrature sums.
- `algorithm.tex:150`: $D^-_{v, i, ig}$ is a subscript typo for $D^-_{v, j, jg}$.
- `algorithm.tex:185`: `\eqref{eq: x_grid}-\eqref{eq: x_grid}` repeats `\eqref{eq: x_grid}` in place of `\eqref{eq: x_grid}-\eqref{eq: v_grid}`.
- `algorithm.tex:322-324`: the $\Delta t$ increment in `\eqref{eq:lowrankmethod}` omits the outer $\sum_{l=1}^{r^n} C_l^n$.
- `algorithm.tex:326`: $\mathbf{v} \in \mathbb{R}^{N_v}$ should read $\mathbf{v} \in \mathbb{R}^{(k+1)N_v}$.
- `algorithm.tex:338`: $\mathbf{f}_2 = \mathbf{f} - \mathbf{f}_1$ denotes $\mathbf{f}^{n+1,*} - \mathbf{f}_1$ (`\eqref{eq: decomp}`).
- `algorithm.tex:349`: `\eqref{eq:Uupdate_0}` writes $+ \frac{3}{2}\Delta t (D^+_{x,i,ig}\mathbf{F}^{n,+}_{i,:} + D^-_{x,i,ig}\mathbf{F}^{n,-}_{i,:} + S^n_{i,ig})$ using the same negative-divergence convention as `\eqref{eq: x-der-dg}` (`periodicNegDivPos` / `periodicNegDivNeg` approximating $-\partial_x \mathbf{F}$).
- `numerical.tex:192`: the bump-on-tail experiment chooses a tailored weight $w(v) = \exp(-v^2/7)$ while Section 3 uses $w_M(v) = \exp(-v^2/2)$; `WeightedProjection.lean`, `WeightedSVD.lean`, and `LoMaCScheme.lean` are stated and proved for any strictly positive weight vector `wM`.
