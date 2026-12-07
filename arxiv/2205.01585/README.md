# Water Wave Problem with Inclined Walls (`arXiv:2205.01585v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`module` system) formalization of *Water wave problem with inclined walls* by
P. Panayotaros and R. M. Vargas-Magaña (`arXiv:2205.01585v2`, Section 2, Section 3, and Appendix),
verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

All entries below document typographical or sign/numerical discrepancies identified while formalizing
the compiled source text `Beach-Model-1-May19-2022-Text.tex` of
`arXiv:2205.01585v2` (*Water wave problem with inclined walls*, P. Panayotaros and
R. M. Vargas-Magaña). Each mathematical statement discrepancy has been proved explicitly under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in `Papers.arxiv_2205_01585`
alongside the amended definition or statement.

1. **Kinetic-energy sign in flat-surface dynamic equation** (`Beach-Model-1-May19-2022-Text.tex:1166–1171`,
   Eq. `(2.50)` / , `arXiv:2205.01585v2`):
   - **Printed text**: Line 1170 prints
     $+\frac{1}{2}\bigl((\partial_s \zeta)^2 + (\hat{\partial}_y \zeta)^2\bigr)$ on the right-hand
     side of $\partial_t \zeta$.
   - **Exact relation**: Expanding the Bernoulli term $-\frac{1}{2}\|\nabla \psi(s, B, t)\|^2$ from
     the weakly nonlinear system (`weaklyNonlinearEq2Rhs`) on the flat surface yields
     $-\frac{1}{2}\bigl((\partial_s \zeta)^2 + (\hat{\partial}_y \zeta)^2\bigr)$ (captured in
     `Papers.arxiv_2205_01585.flatSurfaceEq2Rhs` and
     `Papers.arxiv_2205_01585.SatisfiesFlatSurfaceSystem`, which is proved equivalent to
     `SatisfiesWeaklyNonlinearSystem` in
     `Papers.arxiv_2205_01585.flatSurfaceSystem_iff_weaklyNonlinearSystem`).
   - **Counterexample and formalization**: `Papers.arxiv_2205_01585.eq_2_50_sign_disproof_of_sol`,
     `Papers.arxiv_2205_01585.eq_2_50_rhs_ne_weaklyNonlinearEq2Rhs`, and the explicit witness
     `Papers.arxiv_2205_01585.eq_2_50_sign_disproof` in `FlatSurfaceAndParity.lean`.

2. **Variable symbol in flat-surface kinematic equation** (`Beach-Model-1-May19-2022-Text.tex:1162–1165`,
   Eq. `(2.49)` / , `arXiv:2205.01585v2`):
   - **Printed text**: Line 1165 prints $-(\partial_s^2 \psi)\,\hat{\partial}_y \beta$ alongside
     $\partial_s \hat{\partial}_y \zeta$, although line 1157 sets $\zeta(s, t) = \psi(s, B, t)$.
   - **Formalization note**: `Papers.arxiv_2205_01585.flatSurfaceEq1Rhs` uses $\partial_s^2 \zeta$
     (matching $\partial_{yy}\psi = -\partial_{xx}\psi$ on the rest surface).

3. **Parity selection rule and odd–odd–even triple overlaps**
   (`Beach-Model-1-May19-2022-Text.tex:1135–1136`, Remark , and
   `Beach-Model-1-May19-2022-Text.tex:1521–1523`, `arXiv:2205.01585v2`):
   - **Printed text**: Line 1136 writes that the triple overlap integrals vanish "for $m$ even and
     odd $n_1, n_2$", and lines 1521–1523 write that "for $n_3$ even, and $n_1, n_2$ of opposite
     parity the triple integrals ... vanish, therefore
     $\mathcal{A}(n_1, n_3, n_3) = \mathcal{B}(n_1, n_1, n_3) = 0$".
   - **Exact relation**: Triple overlap integrals vanish whenever $n_1 + n_2 + m$ is odd
     (`Papers.arxiv_2205_01585.tripleIntegral0_eq_zero_of_odd_sum`,
     `Papers.arxiv_2205_01585.tripleIntegralDeriv_eq_zero_of_odd_sum`,
     `Papers.arxiv_2205_01585.tripleIntegralSecondDeriv_eq_zero_of_odd_sum`,
     `Papers.arxiv_2205_01585.interactionA_eq_zero_of_odd_sum`,
     `Papers.arxiv_2205_01585.interactionB_eq_zero_of_odd_sum`). Thus
     $\mathcal{A}(n_1, n_3, n_3) = 0$ holds when $n_1$ is odd and $n_3$ is even, whereas when
     $n_1, n_2$ are both odd and $m$ is even, $n_1 + n_2 + m$ is even and the integrals need not
     vanish.
   - **Counterexample and formalization**: For $(n_1, n_2, m) = (1, 1, 2)$, `Papers.arxiv_2205_01585.tripleIntegral0_1_1_2_eq`
     and `Papers.arxiv_2205_01585.tripleIntegral0_1_1_2_neg` establish $I_{1,1,2} < 0$,
     `Papers.arxiv_2205_01585.interactionB_1_1_2_neg` proves $\mathcal{B}(1, 1, 2) < 0$ for all
     $B > 0, g > 0$, and `Papers.arxiv_2205_01585.odd_subspace_not_invariant` proves that the pure
     odd-mode subspace is not invariant under `spectralRhsA` (while `weaklyNonlinear_even_invariance`,
     `spectralRhsB_even_invariant`, and `spectralRhsA_even_invariant` confirm even-subspace
     invariance).

4. **Mode-index typo in the `{2, 4}` equation for $\dot{b}_4$**
   (`Beach-Model-1-May19-2022-Text.tex:1535–1536`, Eq. , `arXiv:2205.01585v2`):
   - **Printed text**: Line 1536 prints $\mathcal{A}(4, 2, 2)\,a_4 b_2$ in the equation for
     $\dot{b}_4$.
   - **Exact relation**: Galerkin projection onto mode $m = 4$ requires $\mathcal{A}(4, 2, 4)\,a_4 b_2$
     (`Papers.arxiv_2205_01585.spectralRhsB_twoMode_4`).
   - **Counterexample and formalization**: `Papers.arxiv_2205_01585.interactionA_4_2_2_pos` and
     `Papers.arxiv_2205_01585.interactionA_4_2_4_neg` prove
     $\mathcal{A}(4, 2, 2) > 0 > \mathcal{A}(4, 2, 4)$ for all $B > 0, g > 0$, and
     `Papers.arxiv_2205_01585.eq_3_3_b4_disproof` disproves the printed right-hand side whenever
     $\epsilon \neq 0$, $a_4 \neq 0$, and $b_2 \neq 0$.

5. **Sign and numerical discrepancies in printed entries of Tables  and **
   (`Beach-Model-1-May19-2022-Text.tex:1573, 1594–1601, 1609`, `arXiv:2205.01585v2`):
   - **Printed text**: Table  (line 1573) prints a positive value
     $+0.173666012259148$ (analytic) / $+0.173673159164457$ (Clenshaw–Curtis) for
     $\mathcal{A}(4, 2, 4)$ at $B = h = \pi, g = 1$. Table  (lines 1594–1595,
     1599–1601) lists $(2, 4, 2) = 4.881518557581592$ versus $(4, 2, 2) = 4.839883447581593$, and
     $(2, 4, 4) = -0.757159525024813$ versus $(4, 2, 4) = -0.717331695024813$, despite line 1524
     stating exact symmetry $\mathcal{B}(n_2, n_1, n_3) = \mathcal{B}(n_1, n_2, n_3)$.
   - **Formal verification & refutation**: `Papers.arxiv_2205_01585.interactionA_4_2_4_neg` in
     `TwoModeTruncation.lean` proves $\mathcal{A}(4, 2, 4) < 0$ for all $B > 0, g > 0$ (in
     particular at $B = \pi, g = 1$, where the exact value is $\approx -0.205897$), and
     `Papers.arxiv_2205_01585.interactionB_comm` and
     `Papers.arxiv_2205_01585.table_B_symmetry_vs_242_422` in `FlatSurfaceAndParity.lean` prove
     $\mathcal{B}(4, 2, 2) = \mathcal{B}(2, 4, 2)$ and
     $\mathcal{B}(4, 2, 4) = \mathcal{B}(2, 4, 4)$ for all $B, g \in \mathbb{R}$.

6. **Gravity rescaling of the nonlinear spectral system in §3.1**
   (`Beach-Model-1-May19-2022-Text.tex:1710–1712`, `arXiv:2205.01585v2`):
   - **Printed text**: Lines 1710–1712 state that results for $g \sim 9.8\,\mathrm{m}/\mathrm{s}^2$
     can be obtained from the $g = 1$ solutions of `(3.2)`–`(3.5)` "by dividing the time $t$ and $V$
     by $\sqrt{9.8}$, i.e. the value of $g$."
   - **Exact relation**: Dividing $t$ and $V$ (the $b$-coefficients) by $\sqrt{g}$ while leaving
     $\psi$ (the $a$-coefficients) unchanged rescales only the linearized ($\epsilon = 0$) system.
     Because $\omega_n^2(g) = g\,\omega_n^2(1)$, $\mathcal{A}_g = g\,\mathcal{A}_1$, and
     $\mathcal{B}_g = \mathcal{B}_1$, the exact nonlinear rescaling symmetry leaves $V$ ($b$)
     unchanged and multiplies $\psi$ ($a$) by $\sqrt{g}$:
     $b(t) = b_1(\sqrt{g}\,t)$, $a(t) = \sqrt{g}\,a_1(\sqrt{g}\,t)$ (proved in
     `Papers.arxiv_2205_01585.spectralODE_gravity_rescaling` in `OneModeAndRunup.lean`).
   - **Counterexample and formalization**: `Papers.arxiv_2205_01585.gravity_rescaling_divide_V_disproof` in
     `OneModeAndRunup.lean` proves that replacing $(b_1, a_1)$ by $((\sqrt{g})^{-1} b_1, a_1)$
     fails the nonlinear $\dot{b}_2$ equation for every mode set $S \ni 2$ (including
     $S = \{2, 4\}$) and every $B > 0$, $g > 0$ with $g \neq 1$, and $\epsilon \neq 0$.

7. **Omitted `1/2` factor on integration-by-parts boundary brackets in the Appendix**
   (`Beach-Model-1-May19-2022-Text.tex:2305–2307, 2321–2325`, , `arXiv:2205.01585v2`):
   - **Printed text**: When integrating $\frac{1}{2}\int_{-h}^h (\cdots)\,ds$ by parts in the
     displays for $I_1$ (lines 2305–2307) and $I_2$ (lines 2324–2325), the factor $\frac{1}{2}$ is
     dropped from the boundary evaluation brackets (in $I_1$ the bracket vanishes by the wall
     Neumann condition, whereas in $I_2$ it equals
     $\frac{1}{2}[\partial_x V(s, B)\,\partial_y V(s, B)]_{-B}^{B}$).
   - **Exact relation & formal refutation**: `Papers.arxiv_2205_01585.eulerVolumeQuadCoeff_eq_ibp`
     proves the exact formula with the $\frac{1}{2}$ factor, and
     `Papers.arxiv_2205_01585.appendix_ibp_unhalved_disproof` evaluates `literalAppendixI2Rhs` on
     $V(x, y) = x y$ to `0` while `eulerVolumeQuadCoeff B V = -B^2 ≠ 0` for every $B > 0$.

## Source & Attribution

- **Title**: *Water wave problem with inclined walls*
- **Author(s)**: P. Panayotaros, R. M. Vargas-Magaña
- **Copyright**: Copyright © 2022 P. Panayotaros, R. M. Vargas-Magaña (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2205.01585 (`arXiv:2205.01585v2`); DOI: https://doi.org/10.1016/j.euromechflu.2022.07.008; arXiv physics.flu-dyn (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Scope**: Formalizes all mathematical definitions, geometric invariants, PDE/ODE asymptotic
  expansions, normal-mode dispersion properties, $L^2([-B, B])$ spectral projections, parity
  selection laws, $\{2, 4\}$ and one-mode spectral truncations, $n = 2$ equilibrium existence,
  gravity rescaling symmetry, and truncated beach wave run-up from compiled TeX source
  `Beach-Model-1-May19-2022-Text.tex`, together with explicit
  disproofs and repairs for seven minor equation/table/rescaling discrepancies documented in
  `## Formalization Notes`.
  Numerical root-finding and Clenshaw–Curtis quadrature tables in Section 3.1 (`Tables 1–3`)
  and fourth-order Runge–Kutta numerical time-integration plots in Section 3.2 (`Figures 2–8`:
  mode trajectories, surface profiles, spatiotemporal patterns, and wave run-up curves) lie outside
  mathematical theorem scope, while all underlying algebraic formulas, wavenumber enclosures,
  symmetries, and sign separations are formalized.

## Module Structure

- [`Papers/arxiv_2205_01585.lean`](Papers/arxiv_2205_01585/): root entry module re-exporting all 14
  submodules.
- [`Defs.lean`](Papers/arxiv_2205_01585/Defs.lean): Euclidean plane coordinates and partials bridged to `gradient`,
  `HarmonicOnNhd`, and `Δ`; $45^\circ$ wedge channel `wedgeDomain`/`wedgeBoundary`/`restTriangle`;
  `SatisfiesWallNeumann`, `IsWedgePotential`, `fluidVolume`, `eulerSurface`, and the nonlinear and
  linearized water-wave equations.
- [`GreenIdentities.lean`](Papers/arxiv_2205_01585/GreenIdentities.lean): Green's 1st and 2nd identities and zero
  rest-surface vertical flux on `restTriangle B`.
- [`SurfaceFlow.lean`](Papers/arxiv_2205_01585/SurfaceFlow.lean): ODE flow free-surface representation
  (`IsWedgeFlowCurve`, `IsSurfaceFlowFamily`, `IsSurfaceFlowMap`), uniqueness,
  non-self-intersection (`surfaceFlowMap_injOn`), wall-ray permanence, interior wall avoidance,
  local small-$|\epsilon|$ existence, and exact fluid area conservation (`fluidVolume_surfaceFlow_eq`).
- [`EulerApproximation.lean`](Papers/arxiv_2205_01585/EulerApproximation.lean): second-order Taylor remainder between exact
  surface flow and Euler map (`surfaceFlow_sub_eulerSurface_isBigO`), quadratic fluid-volume
  expansion (`fluidVolume_eulerSurface_eq`), small-amplitude graph monotonicity and wall avoidance
  (`proposition_2_5_approximate_volume_conservation`), $I_2 \neq 0$ sharpness for $V(x, y) = x y$,
  and a joint non-vacuity witness.
- [`DispersionModes.lean`](Papers/arxiv_2205_01585/DispersionModes.lean): time-harmonic linearized solutions, symmetric,
  antisymmetric, and lowest Kirchhoff–Lamb modes (`symMode`, `antisymMode`, `lowestMode`),
  existence/uniqueness, enclosures, and asymptotics of dimensionless wavenumbers `scaledWavenumber`,
  and strict monotonicity of linear dispersion frequencies
  (`proposition_2_2_dispersionFreq_strictMono`).
- [`SurfaceBasis.lean`](Papers/arxiv_2205_01585/SurfaceBasis.lean): normalized modes (`normalMode`, `surfaceMode`),
  closed-form normalizations (`tildeCSq_eq_closedForm`), rest-surface partial derivative formulas,
  $L^2([-B, B])$ orthonormality (`orthonormal_surfaceModeLp`), triple overlap integrals, cubic
  interaction tensors `interactionA`/`interactionB`, and finite-mode spectral ODE right-hand sides
  (`spectralRhsB`/`spectralRhsA`).
- [`ModalFlow.lean`](Papers/arxiv_2205_01585/ModalFlow.lean): finite-mode linear combinations `modalPotential` and uniform
  $\epsilon_0$ existence of ODE surface flow maps over coefficient balls
  (`exists_surfaceFlowMap_modalPotential_uniform`).
- [`WeaklyNonlinearModel.lean`](Papers/arxiv_2205_01585/WeaklyNonlinearModel.lean): weakly nonlinear PDE systems
  (`SatisfiesWeaklyNonlinearSystem`, `SatisfiesHorizWeaklyNonlinearSystem`), $O(\epsilon^2)$
  kinematic and Bernoulli Taylor expansions, Banach-space formal inverse
  (`remark_implicit_psi_evol_inverse`), and reduction to `SatisfiesLinearizedEvolution` at
  $\epsilon = 0$ (`satisfiesLinearizedEvolution_of_weaklyNonlinearSystem_zero`).
- [`SpectralProjection.lean`](Papers/arxiv_2205_01585/SpectralProjection.lean): exact finite-mode
  (`spectral_projection_finite`) and convergent infinite-series (`spectral_projection_tsum`)
  Galerkin projections onto the surface eigenbasis.
- [`FlatSurfaceAndParity.lean`](Papers/arxiv_2205_01585/FlatSurfaceAndParity.lean): flat-surface Dirichlet–Neumann
  operator `flatSurfaceDN`, corrected $(\beta, \zeta)$ system (`SatisfiesFlatSurfaceSystem`)
  equivalent to `SatisfiesWeaklyNonlinearSystem`, parity selection rules, even-subspace
  invariance, `(1, 1, 2)` counterexamples (`tripleIntegral0_1_1_2_neg`,
  `interactionB_1_1_2_neg`, `odd_subspace_not_invariant`), index symmetry of `interactionB`, and
  formal refutations for Eq. `(2.50)` and the Appendix boundary bracket.
- [`SymmetricModes.lean`](Papers/arxiv_2205_01585/SymmetricModes.lean): simplified symmetric normalizations, large-mode
  $O(1)$ limit, flat-surface derivatives, and domain scaling identities for $B > 0$.
- [`ModeIntervalArithmetic.lean`](Papers/arxiv_2205_01585/ModeIntervalArithmetic.lean): rigorous wavenumber enclosures and
  computable interval-arithmetic certificates for the signs of the $\{2, 4\}$ cubic coupling terms.
- [`TwoModeTruncation.lean`](Papers/arxiv_2205_01585/TwoModeTruncation.lean): explicit $\{2, 4\}$ spectral truncation
  equations, linear ($\epsilon = 0$) harmonic-oscillator solution, analytic evaluation of the
  $\{2, 4\}$ overlap integrals, sign proofs $\mathcal{A}(4, 2, 2) > 0 > \mathcal{A}(4, 2, 4)$
  (refuting the positive sign in Table ), and refutation of the printed
  $\dot{b}_4$ equation (`eq_3_3_b4_disproof`).
- [`OneModeAndRunup.lean`](Papers/arxiv_2205_01585/OneModeAndRunup.lean): complete $O(\epsilon^{-1})$ classification of
  single-mode fixed points (`oneMode_fixedPoint_iff`), exact self-interaction formulas and existence
  of four distinct equilibria for $n = 2$ (`exists_four_oneMode_fixedPoints_mode2`), exact gravity
  rescaling symmetry (`spectralODE_gravity_rescaling`) and disproof of the text's `V / √g` remark
  (`gravity_rescaling_divide_V_disproof`), and truncated Euler surface properties and inclined-wall
  run-up (`truncatedEulerSurface_approximate_volume_conservation`, `waveRunup_twoMode_pi`).

## Building & Checking

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2205_01585'
lake exe axioms --module 'Papers.arxiv_2205_01585'
```
