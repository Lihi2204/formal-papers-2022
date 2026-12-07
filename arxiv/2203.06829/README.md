# Formalization of `arxiv-2203.06829`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Stabilized Exponential-SAV Schemes Preserving Energy Dissipation Law and Maximum Bound Principle for The Allen–Cahn Type Equations*
- **Author(s)**: Lili Ju, Xiao Li, Zhonghua Qiao
- **Copyright**: Copyright © 2022 Lili Ju, Xiao Li, Zhonghua Qiao (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2203.06829 (`arXiv:2203.06829v1`); DOI: https://doi.org/10.1007/s10915-022-01921-9; Journal of Scientific Computing
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This directory contains a complete Lean 4 formalization of the mathematical theory in `sESAV_MBP_rev1.tex` (`arXiv:2203.06829v1`), proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and no additional axioms.

- **Value-domain generality**: All PDE, semidiscrete, stability, and convergence results are proved in convex open-domain versions (`U ⊆ ℝ` convex and open with `[-β, β] ⊆ U`, covering singular potentials such as the Flory–Huggins logarithmic potential on `(-1, 1)`) as well as global `C^2` versions on `ℝ`.
- **Second-order CFL threshold note**: In Theorem 3.5 (Eq. (3.36)), the source paper states the 1D CFL coefficient `τ ≤ (κ G^* / 2 + ε² / h²)⁻¹` for the 2D five-point periodic mesh. `SecondOrderErratum.lean` proves a counterexample (`not_sESAV2_mbp_under_unamended_cfl`) on `ZMod 3 × ZMod 3`, and the second-order MBP, stability, and error analysis use the repaired 2D periodic threshold `sESAV2TimeStepBound` (`(κ G^* / 2 + 2 ε² / h²)⁻¹`); see [Formalization Notes](#formalization-notes).
- **Explicit regularity instantiation**: The source paper's qualitative regularity hypotheses (*"enough regularity as needed"* in Section 3 and *"smooth enough"* in Theorems 3.3 and 3.6) are instantiated explicitly as `ContDiff ℝ 4` for `uInit` and `uExact`, together with `ContDiffOn ℝ 2` for `f` on convex open `U ⊇ [-β, β]` (plus global `ContDiff ℝ 2 f`); see [Formalization Notes](#formalization-notes).
- **Section 4 numerical experiments**: Section 4 (Numerical experiments) presents floating-point FFT simulations, convergence plots, and phase-coarsening benchmarks. The empirical runtime simulations and plots lie outside formal mathematical theorem scope, whereas all analytical potential definitions, equilibrium-root and derivative-norm enclosures (`0.9575 < β < 0.95753`, `8.016 < ‖f'‖ < 8.02`), and joint Section 4.1 scheme instantiations (`doubleWell_section4_benchmark`, `floryHuggins_section4_benchmark`) are proved in `Potentials.lean`.

## Module Overview

Shared 2D periodic finite-difference matrix operators (`Matrix.periodicDiffX`, `Matrix.periodicDiffY`, `Matrix.periodicLaplacian2D`) are imported from `PaperLib.NumericalAnalysis.FiniteDifference.PeriodicLaplacian2D`.

| Module | Summary |
| :--- | :--- |
| [`ContinuousProblem.lean`](Papers/arxiv_2203_06829/ContinuousProblem.lean) | Continuous 2D periodic Allen–Cahn PDE, Green's identity, energy dissipation, MBP, Lemma 2 |
| [`SpatialDiscretization.lean`](Papers/arxiv_2203_06829/SpatialDiscretization.lean) | Periodic mesh `ZMod M × ZMod M`, discrete operators, summation by parts, Lemma 1, exact 2D `∞`-norm |
| [`SpatialConsistency.lean`](Papers/arxiv_2203_06829/SpatialConsistency.lean) | `O(h²)` Laplacian consistency, `O(h)` gradient consistency, `O(h²)` periodic trapezoidal quadrature |
| [`ClassicSchemes.lean`](Papers/arxiv_2203_06829/ClassicSchemes.lean) | Semidiscrete ODE, classic SAV1/SAV2, ESAV1/ESAV2, and MBP counterexamples (Remark 3) |
| [`FirstOrderScheme.lean`](Papers/arxiv_2203_06829/FirstOrderScheme.lean) | Initial mesh threshold `h₀`, `savWeight`, `sESAV1` unique solvability, Theorem 3.1, Corollary 1, Theorem 3.2, Remark 1 |
| [`FirstOrderStability.lean`](Papers/arxiv_2203_06829/FirstOrderStability.lean) | `savWeightUpperBound` (Corollary 2), `sESAV1H2Bound` (Lemma 3), `savWeightLowerBound` (Corollary 3), joint witness |
| [`FirstOrderTruncation.lean`](Papers/arxiv_2203_06829/FirstOrderTruncation.lean) | `sESAV1` truncation residuals and `O(τ + h²)` bounds, nonlinear Lipschitz bounds (Lemma 4) |
| [`FirstOrderError.lean`](Papers/arxiv_2203_06829/FirstOrderError.lean) | Discrete Gronwall lemma, `sESAV1` `O(τ + h²)` convergence (Theorem 3.3) & `O(τ)` semidiscrete convergence (Remark 4) |
| [`SecondOrderScheme.lean`](Papers/arxiv_2203_06829/SecondOrderScheme.lean) | `sESAV2` predictor–corrector solvability, Theorem 3.4, repaired 2D MBP threshold `sESAV2TimeStepBound` (Theorem 3.5) |
| [`SecondOrderStability.lean`](Papers/arxiv_2203_06829/SecondOrderStability.lean) | Uniform `savWeight` upper bounds (Remark 5), `sESAV2H2Bound` (Lemma 5), `sESAV2WeightLowerBound` (Corollary 4) |
| [`SecondOrderErratum.lean`](Papers/arxiv_2203_06829/SecondOrderErratum.lean) | Explicit `ZMod 3 × ZMod 3` counterexample (`not_sESAV2_mbp_under_unamended_cfl`) to the unamended 1D CFL bound |
| [`SecondOrderTruncation.lean`](Papers/arxiv_2203_06829/SecondOrderTruncation.lean) | Crank–Nicolson truncation residuals (Section 3.2.2) and `O(τ² + h²)` consistency bounds |
| [`SecondOrderPredictorError.lean`](Papers/arxiv_2203_06829/SecondOrderPredictorError.lean) | Half-step predictor error (Lemma 6), midpoint Lipschitz bounds, abstract Crank–Nicolson Gronwall driver |
| [`SecondOrderError.lean`](Papers/arxiv_2203_06829/SecondOrderError.lean) | Global `O(τ² + h²)` `sESAV2` convergence (Theorem 3.6) and joint continuous-solution witnesses |
| [`SecondOrderSemidiscrete.lean`](Papers/arxiv_2203_06829/SecondOrderSemidiscrete.lean) | Fixed-mesh semidiscrete `O(τ²)` `sESAV2` convergence toward `IsSemidiscreteAllenCahnSolution` |
| [`Potentials.lean`](Papers/arxiv_2203_06829/Potentials.lean) | Double-well & Flory–Huggins analytical theory, `C₀` split-energy bounds, Section 4.1 joint benchmarks |

## Paper-to-Lean Result Index

| Source item | Primary Lean declaration(s) | Module |
| :--- | :--- | :--- |
| Continuous PDE, Energy & MBP (Eqs. (1.1), (1.2), (1.4)) | `IsClassicalAllenCahnSolution`, `allenCahnEnergy_antitone{_on_open}`, `continuous_allenCahn_mbp{_on_interval}` | `ContinuousProblem.lean` |
| Lemma 1 (Section 2.1) | `norm_inv_smul_one_sub_discreteLaplacianMatrix_le` | `SpatialDiscretization.lean` |
| Lemma 2 (Section 2.1) | `abs_reaction_add_smul_le`, `abs_inv_dt_add_weight_reaction_le` | `ContinuousProblem.lean` |
| Semidiscrete ODE, SAV1/SAV2, ESAV1/ESAV2 (Section 2) | `IsSemidiscreteAllenCahnSolution`, `existsUnique_classicSAV*`, `existsUnique_esav*`, `*_modifiedEnergy_le` | `ClassicSchemes.lean` |
| Theorem 3.1 (Section 3.1.1) | `savModifiedEnergy_sub_of_isSESAV1Step`, `savModifiedEnergy_antitone_of_isSESAV1Rollout` | `FirstOrderScheme.lean` |
| Corollary 1 (Section 3.1.1) | `s_le_discreteAllenCahnEnergy_of_isSESAV1Rollout` | `FirstOrderScheme.lean` |
| Theorem 3.2 (Section 3.1.1) | `norm_uNext_le_of_isSESAV1Step`, `norm_le_of_isSESAV1Rollout` | `FirstOrderScheme.lean` |
| Remark 1 (Section 3.1.1) | `norm_uNext_le_of_isSESAV1Step_of_inv_dt_cond`, `norm_le_of_isSESAV1Rollout_zero_stab` | `FirstOrderScheme.lean` |
| Remark 3 (Section 3.1.1) | `classicSAV1_doubleWell_not_mbp`, `esav1_doubleWell_not_mbp` | `ClassicSchemes.lean` |
| Corollary 2 (Section 3.1.1) | `savWeightUpperBound`, `savWeight_le_savWeightUpperBound` | `FirstOrderStability.lean` |
| Lemma 3 (Section 3.1.1) | `sESAV1H2Bound`, `sESAV1_h2_and_timeDiff_le` | `FirstOrderStability.lean` |
| Corollary 3 (Section 3.1.1) | `savWeightLowerBound`, `savWeightLowerBound_le_savWeight` | `FirstOrderStability.lean` |
| Lemma 4 (Section 3.1.2, Eqs. (3.17)–(3.18)) | `sESAV1_nonlinear_lipschitz{_on_open}` | `FirstOrderTruncation.lean` |
| Theorem 3.3 (Section 3.1.2) | `sESAV1_error_estimate{_on_open}` | `FirstOrderError.lean` |
| Remark 4 (Section 3.1.2) | `sESAV1_semidiscrete_error_estimate{_on_open}` | `FirstOrderError.lean` |
| Theorem 3.4 (Section 3.2.1) | `savModifiedEnergy_antitone_of_isSESAV2Rollout`, `s_le_*`, `sHat_le_*` | `SecondOrderScheme.lean` |
| Theorem 3.5 (Section 3.2.1, repaired) | `sESAV2TimeStepBound`, `norm_le_of_isSESAV2Rollout`, `norm_uHat_le_of_isSESAV2Rollout` | `SecondOrderScheme.lean` |
| Eq. (3.36) counterexample (Theorem 3.5) | `not_sESAV2_mbp_under_unamended_cfl` | `SecondOrderErratum.lean` |
| Remark 5 (Section 3.2.1) | `savWeight_le_savWeightUpperBound_of_isSESAV2Rollout`, `savWeight_hat_le_...` | `SecondOrderStability.lean` |
| Lemma 5 (Section 3.2.1) | `sESAV2H2Bound`, `sESAV2_h2_and_timeDiff_le`, `sESAV2_hat_h2_and_timeDiff_le` | `SecondOrderStability.lean` |
| Corollary 4 (Section 3.2.1) | `sESAV2WeightLowerBound`, `sESAV2WeightLowerBound_le_savWeight` | `SecondOrderStability.lean` |
| Lemma 6 (Section 3.2.2, half-step predictor error bound) | `sESAV2_predictor_step_error_bound`, `sESAV2_predictor_error_bound{_on_open}` | `SecondOrderPredictorError.lean` |
| Theorem 3.6 (Section 3.2.2, repaired) | `sESAV2_error_estimate{_on_open}` | `SecondOrderError.lean` |
| Semidiscrete `sESAV2` convergence (Section 3.2.2) | `sESAV2_semidiscrete_error_estimate{_on_open}` | `SecondOrderSemidiscrete.lean` |
| Potentials & Section 4.1 benchmarks | `doubleWell_*`, `floryHugginsBeta_benchmark_bounds`, `*_section4_benchmark` | `Potentials.lean` |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2203_06829
lake exe axioms --root Papers
```

## Formalization Notes

Source: Lili Ju, Xiao Li, and Zhonghua Qiao, *"Stabilized Exponential-SAV Schemes Preserving Energy Dissipation Law and Maximum Bound Principle for The Allen–Cahn Type Equations"*, `arXiv:2203.06829v1`, compiled source `sESAV_MBP_rev1.tex`.

### 1. Statement Discrepancy: 1D vs. 2D CFL Coefficient in the `sESAV2` MBP Condition

- **Compiled location**: Theorem 3.5 (Section 3.2.1), specifically Eq. (3.36) and the matrix `∞`-norm identity in its proof; propagated to Remark 6 (the practical step-size remark following Theorem 3.5), Lemma 5 (Section 3.2.1), Corollary 4 (Section 3.2.1), and Theorem 3.6 (Section 3.2.2).

- **Discrepancy**: Throughout Section 2.1, the spatial domain is the two-dimensional square $\Omega = (0, L) \times (0, L)$ equipped with the five-point central finite-difference Laplacian
  $$\Delta_h v_{ij} = \frac{1}{h^2}(v_{i+1,j} + v_{i-1,j} + v_{i,j+1} + v_{i,j-1} - 4 v_{ij}).$$
  In Theorem 3.5, Eq. (3.36) states the time-step condition for discrete maximum bound principle preservation as
  $$\tau \le \left(\frac{\kappa G^*}{2} + \frac{\varepsilon^2}{h^2}\right)^{-1},$$
  and its proof writes
  $$\left\|\left(\frac{2}{\tau} - \kappa g(\widehat{u}^{n+\frac{1}{2}}, \widehat{s}^{n+\frac{1}{2}})\right) I + \varepsilon^2 \Delta_h\right\|_\infty = \frac{2}{\tau} - \kappa g(\widehat{u}^{n+\frac{1}{2}}, \widehat{s}^{n+\frac{1}{2}})$$
  under the resulting lower bound $2/\tau - \kappa g(\widehat{u}^{n+1/2}, \widehat{s}^{n+1/2}) \ge 2\varepsilon^2 / h^2$. That threshold reflects the 1D three-point Laplacian (diagonal $-2/h^2$), whereas on the 2D five-point periodic mesh ($M \ge 3$) the diagonal entry of $c I + \varepsilon^2 \Delta_h$ is $c - 4\varepsilon^2/h^2$ and its four off-diagonal entries sum to $4\varepsilon^2/h^2$. Consequently, the row $\ell^1$-norm is $|c - 4\varepsilon^2/h^2| + 4\varepsilon^2/h^2$, which equals $c$ if and only if $c \ge 4\varepsilon^2/h^2$ (`norm_smul_one_add_sq_smul_discreteLaplacianMatrix_eq` in `Papers/arxiv_2203_06829/SpatialDiscretization.lean`), and equals $8\varepsilon^2/h^2 - c > c$ whenever $c < 4\varepsilon^2/h^2$ (`norm_smul_one_add_sq_smul_discreteLaplacianMatrix_of_lt`, evaluated at $c = 2\varepsilon^2/h^2$ in `norm_two_sq_div_meshStep_add_discreteLaplacianMatrix_one_three`). Remark 6 similarly states the practical step-size heuristic with $\varepsilon^2/h^2$ in place of $2\varepsilon^2/h^2$.

- **Lean counterexample**: `not_sESAV2_mbp_under_unamended_cfl` in `Papers/arxiv_2203_06829/SecondOrderErratum.lean` exhibits an explicit smooth $L$-periodic cubic double-well initial datum (`erratumInit`) on the $3 \times 3$ periodic grid (`ZMod 3 × ZMod 3`, $L = 100000$, $\varepsilon = 10^{-4}$, $\beta = 1$, $F(u) = 10^{-24}(u^2 - 1)^2/4$, $f(u) = 10^{-24}(u - u^3)$, $\kappa = \|f'\|_{C[-1,1]}$) satisfying every hypothesis of Theorem 3.5—including `meshStep L M ≤ initMeshThreshold L ε F uInit` and equality in the unamended bound $\tau = (\kappa G^* / 2 + \varepsilon^2 / h^2)^{-1}$—whose first `sESAV2` step satisfies $1 < u^1_{(0,0)} \le \|u^1\|_\infty$, violating the discrete MBP.

- **Repaired formulation**: The formalization uses the sharp 2D periodic CFL threshold `sESAV2TimeStepBound` in `Papers/arxiv_2203_06829/SecondOrderScheme.lean`:
  $$\tau \le \left(\frac{\kappa G^*}{2} + \frac{2\varepsilon^2}{h^2}\right)^{-1},$$
  matching $2/\tau - \kappa G^* \ge 4\varepsilon^2/h^2$. Under `τ ≤ sESAV2TimeStepBound L ε β κ M F uInit`, the discrete MBP (`norm_le_of_isSESAV2Rollout`, `norm_uHat_le_of_isSESAV2Rollout`), discrete $H^2$ and time-difference bounds (`sESAV2_h2_and_timeDiff_le`, `sESAV2_hat_h2_and_timeDiff_le`), uniform positive weight lower bounds (`sESAV2WeightLowerBound_le_savWeight`), and global $O(\tau^2 + h^2)$ convergence (`sESAV2_error_estimate_on_open`, `sESAV2_error_estimate`) hold under standard Lean axioms; for fixed-mesh semidiscrete $O(\tau^2)$ convergence (`sESAV2_semidiscrete_error_estimate_on_open`, `sESAV2_semidiscrete_error_estimate`), the corresponding fixed-mesh 2D CFL bound $(\kappa G_h^* / 2 + 2\varepsilon^2 / h^2)^{-1}$ is incorporated directly into the step-size threshold $\tau_0 > 0$.

### 2. Explicit Regularity Instantiation for Qualitative Smoothness Hypotheses

- **Compiled locations**: Section 3 (`sESAV_MBP_rev1.tex:557`, assuming $u_{\mathrm{init}}$ *"has the enough regularity as needed"*), Section 3.1.2 (`sESAV_MBP_rev1.tex:926`, *"smooth sufficiently"*), Theorem 3.3 (`sESAV_MBP_rev1.tex:1011`, *"smooth enough on $[0, T] \times \overline{\Omega}$"*), and Theorem 3.6 (`sESAV_MBP_rev1.tex:1727`, *"smooth enough on $[0, T] \times \overline{\Omega}$"*), alongside Section 1 (`sESAV_MBP_rev1.tex:182`, *"smooth potential function"* $F$) and Section 2.1 (`sESAV_MBP_rev1.tex:322`, $C^4_{\mathrm{per}}(\overline{\Omega})$).
- **Lean instantiation**: In `sESAV1_error_estimate_on_open`, `sESAV1_error_estimate` (`Papers/arxiv_2203_06829/FirstOrderError.lean`), `sESAV2_error_estimate_on_open`, and `sESAV2_error_estimate` (`Papers/arxiv_2203_06829/SecondOrderError.lean`), those qualitative smoothness assumptions are stated explicitly as `ContDiff ℝ 4 uInit`, `ContDiff ℝ 4 (Function.uncurry uExact)`, and `ContDiffOn ℝ 2 f U` on a convex open value domain $U \supseteq [-\beta, \beta]$ (with global `ContDiff ℝ 2 f` corollaries).
- **Mathematical rationale**: Four spatial derivatives on $u_e$ (and $u_{\mathrm{init}}$) are required for $O(h^2)$ consistency of the five-point Laplacian $\Delta_h I_h u_e - \Delta u_e$ and Eq. (3.1); fourth-order mixed space-time regularity supplies $(u_e)_{ttt}$ and $(\Delta u_e)_{tt}$ in the Crank–Nicolson truncation proof of Theorem 3.6; and $f \in C^2(U)$ ($F \in C^3(U)$) is required both for $O(h^2)$ periodic trapezoidal quadrature of $\langle f(u_e), (u_e)_t \rangle$ in Theorem 3.3 and for the third-order time derivative of $E_1(u_e(t))$ in Theorem 3.6. Stating $f \in C^2(U)$ on any convex open $U \supseteq [-\beta, \beta]$ strictly generalizes the smooth polynomial case so that singular potentials such as the Flory–Huggins potential on $(-1, 1)$ are also covered directly.
