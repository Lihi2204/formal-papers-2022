# Formalization of `arXiv:2205.05077v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Unconditional Stability Of A Two-Step Fourth-Order Modified Explicit Euler/Crank-Nicolson Approach For Solving Time-Variable Fractional Mobile-Immobile Advection-Dispersion Equation*
- **Author(s)**: Eric Ngondiep
- **Copyright**: Copyright © 2022 Eric Ngondiep (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2205.05077 (`arXiv:2205.05077v1`); arXiv math.NA
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory formalizes the mathematical results of Eric Ngondiep (`arXiv:2205.05077v1`) in Lean 4 strictly inside `namespace Papers.arxiv_2205_05077` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external axioms or open-conjecture hypotheses.

The formalization covers the continuous time-variable fractional mobile-immobile advection-dispersion initial-boundary value problem (Eqs. (1)–(4)), the fourth-order spatial and quadratic-interpolation Caputo temporal discretizations, the two-step modified explicit Euler/Crank–Nicolson scheme and its pentadiagonal `(2, 2)`-banded Toeplitz matrices (Eqs. (46)–(47) and (51)–(52)), spatial and temporal Taylor consistency, Lemmas 3.1–3.6, unique solvability of the discrete scheme, repaired Theorem 3.1 (Eqs. (78)–(79)) establishing unconditional stability and $O(k + h^4)$ convergence in discrete $L^\infty(0, T; L^2)$ norm on $\alpha \in [1/5, 1/2)$ with uniform time-step threshold $k \le k_0(\bar\beta)$ (for both constant fractional order $\bar\beta \in (0, 2/3)$ and purely time-varying order $\beta(x, t) = \beta(t) \in (0, \bar\beta]$), joint intended-domain non-vacuity on Section 4 Example 1, and formal counterexamples plus sharp repairs for each compiled source discrepancy documented in [Formalization Notes](#formalization-notes) below (including instability of the literal scheme at $\alpha = 1/16$).

Figures 1–4 (`fig1`–`fig16`) and Tables 1–4 in Section 4 are numerical MATLAB simulation outputs and plots; they contain no mathematical definitions or proofs and are not simulated numerically, while the analytical PDE examples of Section 4 (Example 1 and Example 2) and the reverse-triangle-inequality discrepancy in Table 2 row 4 are formally verified in `Section4Examples.lean`.

## Canonical Shared Carriers Reused

- `MeasureTheory.caputoDeriv` (`PaperLib.Analysis.SpecialFunctions.RiemannLiouville`) for the continuous Caputo fractional derivative ${}^c D_{0t}^{\beta(x,t)} u(x,t)$.
- `NumericalAnalysis.evenCenteredDiff` (`PaperLib.NumericalAnalysis.FiniteDifference.CenteredExpansion.Basic`) for the fourth-order centered second difference operator.
- `NumericalAnalysis.centeredAdvectionDiff4` (`PaperLib.NumericalAnalysis.SemiLagrangian.GridNorm`) for the fourth-order centered first difference operator.
- `Matrix`, `Matrix.toeplitz`, and `Matrix.IsBanded` (`Mathlib.Data.Matrix.Mul`, `PaperLib.NumericalAnalysis.LinearAlgebra.DiagonalSparsity.Diagonals`) for the pentadiagonal Toeplitz system matrices `A₀`, `A₁`, `A`, `A₂`.

## Module Map

All modules export into `Papers.arxiv_2205_05077` via [`Papers/arxiv-2205.05077.lean`](Papers/arxiv_2205_05077/):

| Module | Contents |
|---|---|
| `Defs.lean` | Uniform space-time grids, continuous PDE solution predicate `IsMobileImmobilePdeSolOn`, `C^{6,3}` regularity predicate `IsBoundedContDiff63On`, discrete operators (`fourthOrderFirstDiff`, `fourthOrderSecondDiff`, `discreteAdvDiffOp`), inner products, norms (`gridNorm`, `gridGradNorm`, `gridMaxNorm`), Cauchy–Schwarz, triangle inequalities, and stencil bridges. |
| `CaputoWeights.lean` | Unscaled quadratic-interpolation Caputo weights (`caputoTD`, `caputoTF`, `caputoCoeffFull`, `caputoCoeffHalfRepaired`, `caputoCoeffHalfPaper`), telescoping sum identities, scaled/extended weights (`thetaWeightFull`, `thetaWeightHalfRepaired`, `thetaWeightInitAlpha`, `thetaHatStep1`, `thetaHatStep2`), discrete Caputo operators, and Section 2 parity/initial-weight discrepancy witnesses. |
| `SchemeAndMatrices.lean` | Consistent and verbatim printed two-step schemes (`IsTwoStepEulerCNSol`, `IsTwoStepEulerCNSolPaper`), pentadiagonal `(2, 2)`-banded Toeplitz matrices (`matrixA₀`, `matrixA₁`, `matrixA`, `matrixA₂`), operator-matrix equivalences, and linear-in-time discrepancy witness (`not_isTwoStepEulerCNSolPaper_linear_time`). |
| `TaylorConsistency.lean` | Fourth-order spatial truncation bounds (`abs_fourthOrderFirstDiff_sub_deriv_le`, `abs_fourthOrderSecondDiff_sub_iteratedDeriv_le`, `abs_discreteAdvDiffOp_sub_continuousAdvDiffOp_le`), forward Euler and Crank–Nicolson half-step temporal Taylor bounds, and linear temporal interpolation/extrapolation bounds. |
| `SpatialOperators.lean` | Skew-symmetry of `fourthOrderFirstDiff`, symmetry and coercivity of `-fourthOrderSecondDiff`, discrete Poincaré–Friedrichs inequality, Lemma 3.5 (`abs_gridInner_discreteAdvDiffOp_le_mul_gridGradNorm`), repaired Lemma 3.6 (`gridGradNormSq_le_gridInner_neg_discreteAdvDiffOp`), smooth finite-`h` counterexamples (`not_lemma36_without_twoLayerBC`, `not_lemma36_continuous_with_twoLayerBC`), resolvent contraction, matrix invertibility (`isUnit_matrixA₀`, `isUnit_matrixA`), and unique discrete solvability (`existsUnique_isTwoStepEulerCNSol`). |
| `CaputoMonotonicity.lean` | Repaired Lemma 3.2 (`caputoCoeffFull_strictMono`, `caputoCoeffHalfRepaired_strictMono` on `α ∈ [1/5, 1/2)`, `caputoCoeffFull_gt_lower`, `caputoCoeffHalfRepaired_gt_lower` on the paper-stated range `l ≤ n + s - 1/2` for all `α > 0`, and top-index extensions `caputoCoeffFull_gt_lower_all`, `caputoCoeffHalfRepaired_gt_lower_all`) and `(89)`, small-`α` witnesses (`not_caputoCoeffFull_strictMono_small_alpha`, `not_caputoCoeffFull_gt_lower_small_alpha`), Lemma 3.4 summation by parts, Lemma 3.3 (`mul_discreteCaputoFull_eq`, `mul_discreteCaputoHalfRepaired_eq`, `mul_discreteCaputoHalfRepaired_zero_eq`, `not_lemma33_eq_half_zero`), and `(82)` discrete Caputo coercivity. |
| `CaputoConsistency.lean` | Pointwise and discrete `L^2` $O(k^{2 - \beta})$ Caputo quadrature bounds for Lemma 3.1 (`gridNorm_caputoDeriv_sub_discreteCaputoFull_le`, `gridNorm_caputoDeriv_sub_discreteCaputoHalfRepaired_le`, `gridNorm_caputoDeriv_sub_discreteCaputoInitAlpha_le`, `sup_gridNorm_caputoDeriv_sub_discreteCaputoFull_le`, `sup_gridNorm_caputoDeriv_sub_discreteCaputoHalfRepaired_le`) and the `discreteCaputoHalfPaper` inconsistency witness (`not_lemma31_discreteCaputoHalfPaper`). |
| `ErrorEquations.lean` | Sampled exact grid solution `exactGrid`, grid error `gridError`, exact two-layer boundary condition `HasExactTwoLayerBC`, exact algebraic error equations (`gridError_step0_eq`, `gridError_step1_eq`, `gridError_step2_eq`), and uniform `O(k (k + k^{2 - β̄} + k^2 + h^4))` residual `L^2` bounds for arbitrary space-time variable `β(x, t) ∈ (0, β̄]` (`gridNorm_step0Residual_le`, `gridNorm_step1Residual_le`, `gridNorm_step2Residual_le`). |
| `EnergyHelpers.lean` | Uniform time-step threshold `stabilityK0`, tail-weight bounds, Young inequalities, discrete energy functionals (`dispEnergy`, `stepEnergy`, `maxStepEnergy`), weighted Caputo inner-product bounds, mixed advection-dispersion cross-term absorption, and spatially-varying-`β` telescoping counterexample (`not_spatial_var_beta_weighted_sum_le_maxStepEnergy`). |
| `StepwiseEnergy.lean` | Stepwise energy estimates for the initial step, odd half-steps, and Crank–Nicolson full steps for time-variable `βt`, combined two-step recursion `maxStepEnergy_two_mul_step_le`, and discrete Gronwall inequality `gronwall_two_step`. |
| `EnergyStability.lean` | Repaired Theorem 3.1 (`theorem31_error_estimate`, `theorem31_unconditional_stability`) and its time-variable extension (`theorem31_error_estimate_timeVar`, `theorem31_unconditional_stability_timeVar`) on `α ∈ [1/5, 1/2)` for `k ≤ stabilityK0 βbar`, together with the half-step vs. integer-step max-norm discrepancy witness (`not_theorem31_halfStep_maxNorm_integer_only`). |
| `InstabilityCounterexamples.lean` | Refutation of the simultaneous `α → 1/2` and `α → 1/4` limit remarks (`invalid_limit_alpha_dissipation_coeffs`), smooth standing-hypothesis non-vacuity (`instabilityCounterexample_standing_nonvacuity`), and full-scheme instability counterexamples refuting literal Theorem 3.1 at `α = 1/16`, `β̄ = 1/2` (`not_theorem31_literal_err_α_one_sixteenth`, `not_theorem31_literal_stability_α_one_sixteenth`). |
| `Section4Examples.lean` | Section 4 Example 1 classical PDE verification (`example1_isMobileImmobilePdeSolOn`, `example1_variableOrder_pdeSol`, `example1Beta_one_one_gt_two_thirds`), `C^{6,3}` bound (`example1_isBoundedContDiff63On`), unique variable-order discrete solvability (`example1_variableOrder_existsUnique_sol`), joint intended-domain non-vacuity of Theorem 3.1 for both constant and non-constant time-variable order (`theorem31_example1_nonvacuity`, `theorem31_example1_concrete_witness`, `example1TimeBeta`, `theorem31_timeVar_example1_nonvacuity`, `theorem31_timeVar_example1_concrete_witness`), and Example 2 / Table 2 discrepancy witnesses and repair (`example2Beta_gt_one`, `not_example2UPaper_ic`, `not_example2URepaired_pdeSol_paperForcing`, `example2URepaired_pdeSol_repairedForcing`, `table2_row4_triangle_inconsistent`). |

## Formalization Notes

During formalization of the compiled source `A_two_step_explicit_Euler_Crank_Nicolson_mobile_immobile_model.tex` (`arXiv:2205.05077v1`), several literal formulas and statements required minor repairs to hold mathematically. In every case, we proved both a concrete counterexample to the literal compiled statement under standard Lean axioms and the corresponding sharp repaired theorem and all downstream proofs.

### 1. Section 2: Half-Step Caputo Quadrature Weights (Eqs. (14)–(15), lines 295–305)

- **Source location**: `A_two_step_explicit_Euler_Crank_Nicolson_mobile_immobile_model.tex:295–305` (Eqs. (14)–(15), `arXiv:2205.05077v1`).
- **Mathematical note**:
  1. For $n = 0$, Eq. (14) prints $a_{1/2, 0} = \frac{1}{2}\alpha^{-\beta}$ (the $t_\alpha$ initial weight from Eq. (18), line 346) instead of $\tilde{f}_{1/2, 0} = (\frac{1}{2} + \alpha)^{1 - \beta}$ from Eq. (16) (line 331).
  2. For $n \ge 1$, Eq. (15) swaps the integer and half-integer parity branches in the definition of $a_{n+1/2, r}$, so the weights fail to telescope to $(n + \frac{1}{2} + \alpha)^{1 - \beta}$ and the resulting discrete Caputo operator `discreteCaputoHalfPaper` is inconsistent with ${}^c D_{0t}^\beta u$ even on $u(t) = t$.
- **Formal witnesses**:
  - `Papers.arxiv_2205_05077.caputoCoeffHalfPaper_zero_zero_ne` (`CaputoWeights.lean`)
  - `Papers.arxiv_2205_05077.caputoCoeffHalfPaper_sum_two_ne` (`CaputoWeights.lean`)
  - `Papers.arxiv_2205_05077.not_lemma31_discreteCaputoHalfPaper` (`CaputoConsistency.lean`)
- **Repair**: `caputoCoeffHalfRepaired` (`CaputoWeights.lean`) restores the derivation-consistent parity branches and $n = 0$ weight $(\frac{1}{2} + \alpha)^{1 - \beta}$, satisfies the exact telescoping sum identity `caputoCoeffHalfRepaired_sum_eq`, and yields $O(k^{2 - \beta})$ Caputo consistency (`gridNorm_caputoDeriv_sub_discreteCaputoHalfRepaired_le`, `CaputoConsistency.lean`).

### 2. Section 2: Printed Matrix-Form Scheme Summary vs. Derivation (Eqs. (44), (46), (51), (53), (54)–(57), lines 523–669)

- **Source location**: `A_two_step_explicit_Euler_Crank_Nicolson_mobile_immobile_model.tex:523–536, 609–669` (Eqs. (44), (46), (51), (53), (54), (55), (57), `arXiv:2205.05077v1`).
- **Mathematical note**:
  1. Eqs. (44) / (54) omit the factor $\alpha$ present in Eqs. (38) / (40) (lines 491, 500) on $k \theta_0^\alpha \delta_t U^0$, and Eqs. (53) / (55) / (57) insert an extraneous factor $(1 + 2\alpha)^{-1}$ on the Caputo sum absent from Eqs. (49) / (50) (lines 594, 605). Consequently, the verbatim summary `IsTwoStepEulerCNSolPaper` is inconsistent even on the spatially constant linear-in-time exact solution $u(x, t) = t$.
  2. Eqs. (46) and (51) (lines 532, 609) describe the interior unknown index set $\{2, \dots, M - 2\}$ as having matrix size $(M - 2) \times (M - 2)$ instead of $(M - 3) \times (M - 3)$ (also repeated in Section 5, line 1475), and repeat diagonal symbols in row 2.
  3. Eq. (33) (line 456) prints a stray factor of $k$ in $(1 - 2\alpha) k u_{mx, j}^n$, absent in Eq. (34) (line 465).
- **Formal witness**:
  - `Papers.arxiv_2205_05077.not_isTwoStepEulerCNSolPaper_linear_time` (`SchemeAndMatrices.lean`)
- **Repair**: `IsTwoStepEulerCNSol` (`SchemeAndMatrices.lean`) uses the derivation-consistent coefficients from Eqs. (40), (41), and (50) together with the exact $(M - 3) \times (M - 3)$ pentadiagonal Toeplitz matrices `matrixA₀`, `matrixA₁`, `matrixA`, `matrixA₂`.

### 3. Section 3, Lemma 3.2: Sharp Lower Bound $\alpha \ge 1/5$ for Monotonicity (Lemma 3.2, Eqs. (60)–(61), lines 702–715)

- **Source location**: `A_two_step_explicit_Euler_Crank_Nicolson_mobile_immobile_model.tex:702–715` (Lemma 3.2, Eqs. (60)–(61), `arXiv:2205.05077v1`).
- **Mathematical note**: Lemma 3.2 states strict monotonicity Eq. (60) for all $\alpha \in (0, 1/2)$ and $\beta \in (0, 2/3)$ without a positive lower bound on $\alpha$. For sufficiently small $\alpha > 0$ (e.g., $\alpha = 1/64$, $\beta = 1/2$, $n = 1$, $s = 1$), monotonicity fails between $l = 1$ and $l = 3/2$ ($a_{2, 3/2} < a_{2, 1}$). By contrast, the lower bound Eq. (61) holds on its stated range $l \in \{\frac{1}{2}, 1, \dots, n + s - \frac{1}{2}\}$ for all $\alpha > 0$ and $\beta \in (0, 2/3)$, while extending Eq. (61) to the top index $l = n + s$ also requires a positive lower bound on $\alpha$ (failing at $\alpha = 1/256$, $\beta = 1/2$, $n = 0$, $l = 1$).
- **Formal witnesses**:
  - `Papers.arxiv_2205_05077.not_caputoCoeffFull_strictMono_small_alpha` (`CaputoMonotonicity.lean`)
  - `Papers.arxiv_2205_05077.not_caputoCoeffFull_gt_lower_small_alpha` (top-index extension sharpness witness, `CaputoMonotonicity.lean`)
- **Repair**: Monotonicity (`caputoCoeffFull_strictMono`, `caputoCoeffHalfRepaired_strictMono`) and the top-index-extended lower bound (`caputoCoeffFull_gt_lower_all`, `caputoCoeffHalfRepaired_gt_lower_all`) hold uniformly on $\alpha \in [1/5, 1/2)$ and $\beta \in (0, 2/3)$, while Eq. (61) on its stated range $l \le n + s - 1/2$ (`caputoCoeffFull_gt_lower`, `caputoCoeffHalfRepaired_gt_lower`) holds for all $\alpha > 0$ and $\beta \in (0, 2/3)$ (`CaputoMonotonicity.lean`).

### 4. Section 3, Lemma 3.3: Edge Case $s = 1/2, n = 0$ (Lemma 3.3, Eq. (62), lines 717–736)

- **Source location**: `A_two_step_explicit_Euler_Crank_Nicolson_mobile_immobile_model.tex:717–736` (Lemma 3.3, Eq. (62), `arXiv:2205.05077v1`).
- **Mathematical note**: Eq. (62) splits out the $r = 0$ term alongside $(a_{n+s, n+s})^{-1} (W^{n+s-1/2})^2$ and references $(a_{n+s, 1})^{-1}$. When $s = 1/2$ and $n = 0$, the index $l = 1$ lies outside the half-step weight range $\{1/2\}$ (zero-padded as $0$), and for any nonzero substitute $a_1 \neq 0$ in Eq. (62), equality on $u_m = m$ holds if and only if $a_1 = a_{1/2, 1/2}$.
- **Formal witness**:
  - `Papers.arxiv_2205_05077.not_lemma33_eq_half_zero` (`CaputoMonotonicity.lean`)
- **Repair**: `mul_discreteCaputoFull_eq` (`n ≥ 0`, full steps, all $\alpha > 0$), `mul_discreteCaputoHalfRepaired_eq` (`n ≥ 1`, half-steps, all $\alpha > 0$), and `mul_discreteCaputoHalfRepaired_zero_eq` (`n = 0`, single-term identity) establish Lemma 3.3 cleanly for all indices (`CaputoMonotonicity.lean`).

### 5. Section 3, Lemma 3.6: Two-Layer Boundary Conditions and Discrete vs. Continuous Coercivity (Lemma 3.6, Eq. (75), lines 870–880)

- **Source location**: `A_two_step_explicit_Euler_Crank_Nicolson_mobile_immobile_model.tex:870–880` (Lemma 3.6, Eq. (75), `arXiv:2205.05077v1`).
- **Mathematical note**:
  1. Lemma 3.6 states only single-layer homogeneous Dirichlet boundary conditions $u(L_0, t) = u(L, t) = 0$, whereas the five-point spatial operator $L_h$ on $\{2, \dots, M - 2\}$ depends on $U_1$ and $U_{M-1}$; without $U_1 = U_{M-1} = 0$, coercivity fails even for smooth $u$ vanishing at $x = 0, 1$.
  2. Even when two-layer homogeneous boundary conditions `HasHomogeneousTwoLayerBC U` hold, the continuous operator sampled inner product $(-L u(\cdot, 0), U)$ can be strictly negative at finite mesh size $h$ while $\|\delta_x U\|_2^2 > 0$.
- **Formal witnesses**:
  - `Papers.arxiv_2205_05077.not_lemma36_without_twoLayerBC` (`SpatialOperators.lean`)
  - `Papers.arxiv_2205_05077.not_lemma36_continuous_with_twoLayerBC` (`SpatialOperators.lean`)
- **Repair**: For the discrete advection-dispersion operator `discreteAdvDiffOp h` under `HasHomogeneousTwoLayerBC u`, exact coercivity holds without any mesh restriction (`gridGradNormSq_le_gridInner_neg_discreteAdvDiffOp` and `half_gridGradNormSq_le_gridInner_neg_discreteAdvDiffOp`, `SpatialOperators.lean`).

### 6. Section 3, Theorem 3.1: Small-$\alpha$ Instability, Proof Steps Eqs. (80), (83), (84), (91)–(92), (103)–(104), and Half-Step Max Norm (Theorem 3.1, Eqs. (78)–(79), lines 924–1315)

- **Source location**: `A_two_step_explicit_Euler_Crank_Nicolson_mobile_immobile_model.tex:924–1315` (Theorem 3.1, Eqs. (78)–(79), (80), (83), (84), (91)–(92), (103)–(104), and lines 1301–1309, `arXiv:2205.05077v1`).
- **Mathematical notes**:
  1. **Instability for small $\alpha \in (0, 1/2)$**: Literal Theorem 3.1 claims unconditional stability Eq. (78) and $O(k + h^4)$ convergence Eq. (79) for every $\alpha \in (0, 1/2)$ and $\beta \in (0, 2/3)$. At $\alpha = 1/16$ and $\bar\beta = 1/2$, the scheme is unstable as $h \to 0$ with $k$ small: for the smooth exact solution $u(x, t) = t^2 x(1 - x)$ on $[0, 1] \times [0, 1]$ (with exact two-layer boundary traces), both the error bound Eq. (79) and the stability bound Eq. (78) fail for every choice of constants $C, h_0, k_0 > 0$.
  2. **Simultaneous limit remarks Eqs. (91)–(92) and (103)–(104)**: The proof discards $O(k \|\delta_x e\|_2^2)$ terms by passing to $\alpha \to 1/2$ in Eqs. (91)–(92) and $\alpha \to 1/4$ in Eqs. (103)–(104) for the same fixed scheme parameter $\alpha$, whereas $(1 - 2\alpha)^2 / \alpha + (1 - 4\alpha)^2 / (1 + 4\alpha) > 0$ for all $\alpha \in (0, 1/2)$.
  3. **Factor of $k$ vs. $k / 2$ in Eqs. (80), (83), and (84)**: Eqs. (80) (line 958), (83) (line 987), and (84) (line 1014) write $k$ (resp. $2$ after doubling) instead of $k / 2$ (resp. $1$) in front of the Caputo sum in the odd half-step error equation (cf. Eqs. (35), (41)).
  4. **Half-step vs. integer-step max norm (`L1301–1309`)**: The stability step at lines 1301–1309 bounds $\max_{0 \le n < N} \|U^{n+1/2}\|_2$ by the integer-step maximum $\||u|\|_{\infty, 2} = \max_{0 \le n \le N} \|u^n\|_2$ as though $\|u^{n+1/2}\|_2 \le \||u|\|_{\infty, 2}$, which fails for smooth solutions $u(x, t) = t(1 - t) x^2 (1 - x)^2$ on every odd temporal grid $N = 2r + 1$.
- **Formal witnesses**:
  - `Papers.arxiv_2205_05077.invalid_limit_alpha_dissipation_coeffs` (`InstabilityCounterexamples.lean`)
  - `Papers.arxiv_2205_05077.instabilityCounterexample_standing_nonvacuity` (`InstabilityCounterexamples.lean`)
  - `Papers.arxiv_2205_05077.not_theorem31_literal_err_α_one_sixteenth` (`InstabilityCounterexamples.lean`)
  - `Papers.arxiv_2205_05077.not_theorem31_literal_stability_α_one_sixteenth` (`InstabilityCounterexamples.lean`)
  - `Papers.arxiv_2205_05077.not_theorem31_halfStep_maxNorm_integer_only` (`EnergyStability.lean`)
- **Repair**: `theorem31_error_estimate` and `theorem31_unconditional_stability` (together with their time-variable-order extensions `theorem31_error_estimate_timeVar` and `theorem31_unconditional_stability_timeVar`, `EnergyStability.lean`) establish unconditional stability (with no CFL coupling between $k$ and $h$) and $O(k + h^4)$ convergence uniformly on $\alpha \in [1/5, 1/2)$, $\bar\beta \in (0, 2/3)$, $k \le \mathrm{stabilityK0}(\bar\beta)$, $T + \alpha k < T_{\text{ext}}$, `IsBoundedContDiff63On`, and `HasExactTwoLayerBC`, proving both the half-step-inclusive `gridMaxNorm` estimate and the integer-step `gridIntMaxNorm` estimate (with adjusted constant `stabilityIntConst` for odd half-steps via the mean value theorem). Joint intended-domain non-vacuity is established on Example 1 for both constant and non-constant time-variable order (`theorem31_example1_nonvacuity`, `theorem31_example1_concrete_witness`, `theorem31_timeVar_example1_nonvacuity`, `theorem31_timeVar_example1_concrete_witness`, `Section4Examples.lean`), while `not_spatial_var_beta_weighted_sum_le_maxStepEnergy` (`EnergyHelpers.lean`) documents why the energy telescoping step does not directly factor spatially varying $\beta(x)$ outside the spatial sum.

### 7. Section 4: Example 2 and Table 2 Discrepancies (Section 4, lines 1335, 1398, 1404–1421, 1460)

- **Source location**: `A_two_step_explicit_Euler_Crank_Nicolson_mobile_immobile_model.tex:1335, 1398, 1404–1421, 1460` (`arXiv:2205.05077v1`).
- **Mathematical notes**:
  1. **Order $\beta_2 > 1$ (`L1335`, `L1404`)**: Example 2 defines $\beta_2(x, t) = \frac{4}{3} - 5 \times 10^{-3} \cos(xt) \sin(xt)$, which strictly exceeds $1$ everywhere on $\mathbb{R}^2$, violating the standing fractional-order requirement $0 < \beta(x, t) < 1$ of Eq. (1).
  2. **Initial condition mismatch (`L1411` vs. `L1420`)**: The printed exact solution $u(x, t) = 5(1 + t) x^2 \sin(\pi x)$ evaluates at $(x, t) = (1/2, 0)$ to $5/4 \neq 5 = u_0(1/2)$ for the printed initial condition $u_0(x) = 5 \sin(\pi x)$.
  3. **Advection sign in forcing $f_2$ (`L1417`)**: Even after dropping the stray $x^2$ factor to obtain the IC-consistent profile $u_2'(x, t) = 5(1 + t) \sin(\pi x)$ and taking any valid order $\beta(x, t) \in (0, 1)$, the printed forcing $f_2$ has $-5\pi(1 + t)\cos(\pi x)$ instead of $+5\pi(1 + t)\cos(\pi x)$ (for $u_t + {}^c D_{0t}^\beta u = -u_x + u_{xx} + f$).
  4. **Table 2 row 4 (`L1398`) and line 1460**: Row 4 of Table 2 prints $\||u|\|_{\infty, 2} = 1.9925 \times 10^{-2}$, $\||U|\|_{\infty, 2} = 1.9727 \times 10^{-1}$, and $\||E(h)|\|_{\infty, 2} = 1.1488 \times 10^{-6}$, violating the reverse triangle inequality $|\||u|\|_{\infty, 2} - \||U|\|_{\infty, 2}| \le \||E(h)|\|_{\infty, 2}$ (an exponent typo $10^{-2}$ for $10^{-1}$; cf. Table 1 row 4). In addition, Tables 1–4 label the first column $k$ with entries $h^{-1}, \dots, h^{-4}$ where $h = 2^{-i}$ and $k = h^4$, and line 1460 describes Table 4 as "temporal second order convergent" rather than temporal first order (contrast line 1343 and Section 5 line 1466).
- **Formal witnesses & repair**:
  - `Papers.arxiv_2205_05077.example2Beta_gt_one` (`Section4Examples.lean`)
  - `Papers.arxiv_2205_05077.not_example2UPaper_ic` (`Section4Examples.lean`)
  - `Papers.arxiv_2205_05077.not_example2URepaired_pdeSol_paperForcing` (`Section4Examples.lean`)
  - `Papers.arxiv_2205_05077.example2URepaired_pdeSol_repairedForcing` (`Section4Examples.lean`)
  - `Papers.arxiv_2205_05077.table2_row4_triangle_inconsistent` (`Section4Examples.lean`)
