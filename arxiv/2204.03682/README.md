# Formalization of Nakao–Chen–Qiu (`arXiv:2204.03682v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *An Eulerian-Lagrangian Runge-Kutta finite volume (EL-RK-FV) method for solving convection and convection-diffusion equations*
- **Author(s)**: Joseph Nakao, Jiajie Chen, Jingmei Qiu
- **Copyright**: Copyright © 2022 Joseph Nakao, Jiajie Chen, Jingmei Qiu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2204.03682v1 (`arXiv:2204.03682v1`); DOI: https://doi.org/10.1016/j.jcp.2022.111589
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` documentation are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory formalizes the mathematical constructions, propositions, algorithms, exact test-problem solutions, Butcher tableaus, and operator-splitting identities of Nakao–Chen–Qiu (`arXiv:2204.03682`, `ELRKFV_paper.tex`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero extra axioms and zero `sorry`s.

Every result is built on shared canonical `Mathlib` and `PaperLib` carriers (interval integrals, `ZMod N` periodic meshes, `Matrix.PosDef`, `ButcherTableau`, `IMEXButcherTableau`, `cwenoRecon`, `weno5SubPoly`, `gaussLegendreUnitRule`, `strangSplitStep`, and `yoshidaTripleStep`), with all paper-specific definitions and proofs living inside `namespace Papers.arxiv_2204_03682`.

All theoretical claims in Sections 1–3 and Appendices A–D, together with all discrete error norms and analytical benchmark PDEs/equilibria in Section 4 (`Examples 4.1–4.15`), are formally proved. Empirical convergence tables and error/snapshot plots from floating-point simulations in Section 4 (`Tables 1–16`, `Table 18`, and `Figures 4–20`) are numerical experiment outputs rather than analytical theorem statements, while the underlying norm inequality (`discreteL1Error_le_domain_mul_discreteLInfError`), analytical PDE solutions (`Examples 4.1–4.15`), Cole–Hopf Fourier series (`Example 4.9`), and two-Maxwellian mixture conservation parameters (`Table 17`, `Example 4.15`) are formally proved. Verified formula and notation discrepancies in the source TeX are documented alongside Lean counterexamples and repairs under `## Formalization Notes` below.

## Module Map

- [Papers/arxiv-2204.03682.lean](Papers/arxiv_2204_03682/): Root umbrella re-exporting all formalization modules.
- [Defs.lean](Papers/arxiv_2204_03682/Defs.lean): Uniform periodic mesh (`uniformMeshStep`, `gridFace`, `gridCellCenter`), CFL numbers (`cflTimeStep1D`, `cflTimeStep2D`), Rankine–Hugoniot speed and space-time tracelines (`rankineHugoniotSpeed`, `tracebackFace`, `charTraceline`, `tracebackCellAvg`), affine pullback (`affineInterpCorrected`, `affineInterpPaper`, `auxiliaryUniformAvg`), modified Lax–Friedrichs flux (`modifiedFlux`, `laxFriedrichsModifiedFlux`), 5-point cell-average Laplacian (`fivePointCellLaplacian`, `fivePointCellLaplacianZMod`), and discrete $L^1$/$L^2$/$L^\infty$ norms (`Section 2.1–2.3, 2.5, 3.1, 4`).
- [SpaceTimeAndWENO.lean](Papers/arxiv_2204_03682/SpaceTimeAndWENO.lean): Moving-boundary Leibniz rule and semi-discrete convection / convection-diffusion identities (Equations (2.5), (2.4), and (3.2)), Remark 1 zero-speed reduction, WENO-AO(5,3) reconstruction and Algorithm 1 remapping with arbitrary-CFL periodic mass conservation (Equation (2.11)), pullback average identity (Equation (2.12)), and 4th-order Taylor accuracy and SPD linear-system solvability for `I - α D₄` (Equation (3.4), `Sections 2.1–2.4, 3.1`).
- [Tableaus.lean](Papers/arxiv_2204_03682/Tableaus.lean): Appendix A explicit Butcher tableaus (`SSP RK3`, `RK4`) and all seven Appendix C IMEX Butcher tableaus (`IMEX(1,1,1)`, `IMEX(1,2,2)`, `IMEX(2,2,2)`, `IMEX(2,3,3)`, `IMEX(2,3,2)`, `IMEX(3,4,3)`, `IMEX(4,4,3)`), including exact algebraic order verifications and `IMEX(3,4,3)` decimal rounding residual bounds.
- [SSPRK3And2DSplitting.lean](Papers/arxiv_2204_03682/SSPRK3And2DSplitting.lean): Algorithm 2 interface point limits (`alg2LeftLimit`, `alg2RightLimit`), 1D SSP-RK3 stage equivalence to `shuOsherRK3Tableau`, strong stability, periodic mass conservation, and zero-speed Eulerian reduction (`Section 2.3–2.4`), 2D Fubini identities, Gauss–Legendre bridge (Equation (2.24)), Algorithm 3 exact recovery, Algorithm 4 Strang splitting with 2D mass conservation (`Section 2.5`), and Appendix B 7-stage 4th-order Forest–Ruth / Yoshida splitting.
- [IMEXAndMassConservation.lean](Papers/arxiv_2204_03682/IMEXAndMassConservation.lean): Sub-space-time regions `{}_{\mu}\Omega_j`, Algorithm 5 Step 0 initial WENO-AO remapping (`alg5InitCellIntegral`), implicit matrix positive definiteness, unique substage and step solvability (`Section 3.2`), Proposition 1 continuous and discrete periodic mass conservation (`Section 3.3`), and Appendix D `IMEX(2,2,2)` walkthrough with Step 2 `\hat{K}_1` source-note disproof and repair.
- [NumericalBenchmarks.lean](Papers/arxiv_2204_03682/NumericalBenchmarks.lean): Exact solutions, PDE derivations (`HasDerivAt`), spatial periodicity, divergence-free velocity fields, `modifiedFlux` cancellation, 1D/2D Maxwellian equilibria, and two-Maxwellian mixture macro-parameter conservation for Examples 4.1–4.8 and 4.10–4.15 (`Section 4`).
- [ViscousBurgers.lean](Papers/arxiv_2204_03682/ViscousBurgers.lean): Example 4.9 (`1D_viscous_burgers`) Cole–Hopf Fourier series analysis: uniform continuity on `ℝ × [0, ∞)`, termwise smoothness for `t > 0`, strict positivity via a periodic parabolic minimum principle, Fourier inversion at `t = 0`, spatial periodicity, and exact satisfaction of `u_t + (u^2 / 2)_x = ε u_{xx}`.

## Formalization Notes

### 1. Statement & Formula Discrepancies (with Formal Lean Witnesses)

1. **Nonuniform-to-uniform linear interpolant constant term (`ELRKFV_paper.tex:233`, Section 2.3)**
   - **Printed formula**: Inside the Jacobian computation $|J|$, the linear map $x(\xi) : I_j \to \tilde{I}_j(t)$ is written as
     $$\frac{\Delta\tilde{x}_j(t)}{\Delta x}\xi - \frac{x_{j+\frac{1}{2}}\tilde{x}_{j-\frac{1}{2}}(t) + x_{j-\frac{1}{2}}\tilde{x}_{j+\frac{1}{2}}(t)}{\Delta x}.$$
   - **Discrepancy**: The constant term carries sign errors and fails to map the endpoints $x_{j-\frac{1}{2}}$ and $x_{j+\frac{1}{2}}$ to $\tilde{x}_{j-\frac{1}{2}}(t)$ and $\tilde{x}_{j+\frac{1}{2}}(t)$ (whereas the derivative $|J| = \Delta\tilde{x}_j(t)/\Delta x$ for non-crossing cells $\Delta\tilde{x}_j(t) > 0$ is unaffected). The affine interpolant mapping $x_{j-\frac{1}{2}} \mapsto \tilde{x}_{j-\frac{1}{2}}(t)$ and $x_{j+\frac{1}{2}} \mapsto \tilde{x}_{j+\frac{1}{2}}(t)$ has constant term $+(x_{j+\frac{1}{2}}\tilde{x}_{j-\frac{1}{2}}(t) - x_{j-\frac{1}{2}}\tilde{x}_{j+\frac{1}{2}}(t))/\Delta x$.
   - **Lean verification**:
     - `Papers.arxiv_2204_03682.not_affineInterpPaper_endpoint` verifies the failure on the concrete instance `(xL, xR, xTildeL, xTildeR) = (0, 1, 1, 2)` (where the literal formula maps `0` to `-1 ≠ 1`). Algebraically, for `xL ≠ xR`, `affineInterpPaper` misses the target endpoints by $-2 x_{j+\frac{1}{2}}\tilde{x}_{j-\frac{1}{2}}(t)/\Delta x$, failing whenever `xR ≠ 0` and `xTildeL ≠ 0` (independent of `xTildeR`).
     - `Papers.arxiv_2204_03682.affineInterpCorrected` gives the corrected bijection, and `Papers.arxiv_2204_03682.auxiliaryUniformAvg_eq_tracebackCellAvg` proves $\check{u}_j(t) = \tilde{u}_j(t)$ (Equation (2.12)) using the repaired pullback.

2. **Discrete $L^2$ error normalization (`ELRKFV_paper.tex:649`, Section 4)**
   - **Printed formula**:
     $$\norm{\overline{u}-\overline{u}_{exact}}_2 = \Delta x \sqrt{\sum_{j=1}^{N_x} |\overline{u}_j - \overline{u}_{exact,j}|^2}.$$
   - **Discrepancy**: Placing $\Delta x$ outside the square root produces $\Delta x \sqrt{N_x} |c| = ((b - a)/\sqrt{N_x})|c|$ for a constant cellwise residual $c$ on $[a,b]$, rather than the mesh-independent quadrature norm $\sqrt{\Delta x \sum_{j=1}^{N_x} |\overline{u}_j - \overline{u}_{exact,j}|^2} = \sqrt{b-a}\,|c|$. (Note that the inequality $\norm{\overline{u}-\overline{u}_{exact}}_1 \leq |\mathcal{D}|\norm{\overline{u}-\overline{u}_{exact}}_\infty$ stated at `ELRKFV_paper.tex:656` involves only $L^1$ and $L^\infty$ and holds unconditionally.)
   - **Lean verification**:
     - `Papers.arxiv_2204_03682.discreteL2ErrorPaper_ne_discreteL2ErrorQuad` exhibits an explicit counterexample (`N = 1`, `Δx = 2`, `u ≡ 1`, `v ≡ 0`) separating the printed formula `discreteL2ErrorPaper` from the quadrature norm `discreteL2ErrorQuad`.
     - `Papers.arxiv_2204_03682.discreteL2ErrorPaper_vs_quad_const` establishes the exact scaling discrepancy under uniform mesh refinement (`√(b - a) * |c|` vs `((b - a) / √N) * |c|`).

3. **Missing spatial derivative subscript in 1D viscous Burgers' equation (`ELRKFV_paper.tex:1146`, Example 4.9)**
   - **Printed formula**: Equation (4.12) is printed as $u_t + \left(\frac{u^2}{2}\right) = \epsilon u_{xx}$.
   - **Discrepancy**: The spatial derivative subscript `_x` on $(u^2/2)_x$ is omitted in print; the Cole–Hopf Fourier series solution on `ELRKFV_paper.tex:1149` and the 2D Burgers equation at `ELRKFV_paper.tex:1417` use $(u^2/2)_x$.
   - **Lean verification**: `Papers.arxiv_2204_03682.burgersExactSol_pde` and `Papers.arxiv_2204_03682.burgersExactSol_paper_params` prove that the exact Cole–Hopf Fourier cosine series satisfies $u_t + (u^2/2)_x = \epsilon u_{xx}$ on $\mathbb{R} \times (0, \infty)$.

4. **Appendix D `IMEX(2,2,2)` Step 2 right-hand side (`ELRKFV_paper.tex:1898`, Appendix D)**
   - **Printed formula**:
     $$\left(\mathbf{I}-\frac{\gamma\epsilon\Delta t}{\Delta x^2}\mathbf{D}_4\right)\vv{U}^{n+1} = \vv{U}^n + (1-\gamma)\Delta t\vv{\hat{K}}_1 + \Delta t(\delta\vv{\hat{K}}_1 + (1-\delta)\vv{\hat{K}}_2) + \gamma\Delta t\vv{g}(x,t^{n+1}).$$
   - **Discrepancy**: Consistent with Equation (3.7a) (`ELRKFV_paper.tex:505`) and the implicit weight $b_1 = 1 - \gamma$ of `IMEX(2,2,2)` (Appendix C), the second term on the right-hand side should be $(1-\gamma)\Delta t \vv{K}_1$ (from Step 1g) rather than $(1-\gamma)\Delta t \vv{\hat{K}}_1$.
   - **Lean verification**:
     - `Papers.arxiv_2204_03682.imex222_step2_printed_sub_corrected` computes the exact difference `((1 - dirk2Nu) * dt) • (Khat1 - K1)`.
     - `Papers.arxiv_2204_03682.not_imex222_step2_printed_eq_corrected` and `Papers.arxiv_2204_03682.imex222_step2_printed_ne_corrected_witness` prove the two formulas differ whenever `dt ≠ 0` and `K1 ≠ Khat1`.
     - `Papers.arxiv_2204_03682.imex222_step2_corrected_eq_imex` and `Papers.arxiv_2204_03682.imex222_step2_existsUnique` prove that `imex222Step2CorrectedRHS` matches `alg5FinalUpdate ars222Tableau` and yields a uniquely solvable system.

### 2. Minor Typographical & Rounding Notes

- **Flux argument notation (`ELRKFV_paper.tex:109`, Section 2)**: writes `$f(x)$` where `$f(u)$` (as in Equations (3.1) and (2.2)) is intended.
- **Quadrature node count index (`ELRKFV_paper.tex:361`, Section 2.5)**: Algorithm 3 writes `l = 1, 2, ..., N_x` at the end of the block instead of `l = 1, ..., L` (as at line 351 and 356).
- **Substage index (`ELRKFV_paper.tex:577`, Section 3.2)**: writes `{}_{\mu}K_1` on the left-hand side with `t^{(\nu)}` on the right-hand side instead of `{}_{\mu}K_{\nu}`.
- **Time-coefficient symbol across swirling examples (`ELRKFV_paper.tex:934-936, 1379-1381`, Examples 4.6 and 4.13)**: Example 4.6 (Equation (4.7)) denotes the swirling time coefficient by `$g(t)$`, whereas Example 4.13 (Equation (4.17)) writes `$f(t)$` consistently in both the PDE at line 1379 and `$f(t)=\cos(\pi t/T_f)\pi$` at line 1381 (avoiding collision with the source-term symbol `$g$` in Section 3 and Examples 4.8, 4.12, and 4.14).
- **Rounded Butcher table entries for `IMEX(3,4,3)` (`ELRKFV_paper.tex:1803-1831`, Appendix C)**: Appendix C prints 6-digit decimal approximations of the algebraic ARS(3,4,3) constants (`ars343ApproxTableau`, residuals bounded strictly below `10⁻⁵` in `ars343ApproxTableau_residuals`), alongside which `Tableaus.lean` verifies the exact algebraic family `ars343Family` / `ars343ExactTableau` satisfying exact third-order IMEX conditions and matching every printed entry within `2 × 10⁻⁶` (`ars343ExactTableau_approx_dist_lt`).
- **Appendix D typographical slips (`ELRKFV_paper.tex:1876-1878`, Appendix D)**: Step 1a refers to `"step 1a"` instead of `"Step 0a"`, and Steps 0b and 1b have trailing double closing parentheses in `\mathcal{F}(U^n;t^n))` and `\mathcal{F}({}_{1}U^n;t^n))`.
