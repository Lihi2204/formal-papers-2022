# Generalized SAV-Exponential Integrator Schemes for Allen--Cahn Type Gradient Flows (`arXiv:2203.04532`)

Lean 4 formalization of the mathematical theory in Lili Ju, Xiao Li, and Zhonghua Qiao,
*Generalized SAV-Exponential Integrator Schemes for Allen--Cahn Type Gradient Flows*
(`arXiv:2203.04532`, SIAM Journal on Numerical Analysis, 2022).

## Scope

This formalization covers all analytical results in Sections 2, 3, and Appendices A--B of the
compiled source `GSAV-EI_f.tex` (`arXiv:2203.04532`), together with
the double-well and Flory--Huggins reaction-potential models used in Section 4 (numbering below
follows the compiled `siamltex` document, where theorems, lemmas, and corollaries share one
per-section counter and remarks use a separate per-section counter):

- **Spatial discretization & semidiscrete theory (Section 2)**: 2D periodic five-point discrete
  Laplacian $\Delta_h$ and forward gradient $\nabla_h$, exact Fourier spectrum (Eq. (2.1)),
  matrix-exponential $L^\infty$ contraction (Lemma 2.3), discrete energy dissipation (Eq. (2.3)),
  and the semidiscrete maximum bound principle (Eq. (2.4)).
- **Nonlinear & matrix-function preliminaries (Lemmas 2.1, 2.2, 3.4)**: $C^0$ stabilization bound,
  similarity-invariant matrix functions for diagonalizable matrices, and scalar/spectral estimates
  for $1 - e^{-a}$ and $\varphi_1(-a)$.
- **First-order GSAV-EI1 scheme (Section 3.1)**: unconditional modified-energy dissipation
  (Theorem 3.1), auxiliary-variable upper bound (Corollary 3.2), unconditional discrete maximum
  bound principle (Theorem 3.3), uniform lower/upper bounds on $s^n$ and $g(u^n, s^n)$
  (Corollary 3.5), local Lipschitz estimate for $g(u^n, s^n) f(u^n)$ (Lemma 3.6), and optimal
  $O(\tau)$ temporal convergence (Theorem 3.7).
- **Stabilized GSAV1 scheme (Remark 3.3)**: unique solvability, unconditional modified-energy
  dissipation, and discrete maximum bound principle for the corrected stabilized scheme, together
  with a counterexample to the literal sign printed in Eq. (3.9) (see `## Formalization Notes`).
- **Second-order GSAV-EI2 scheme (Section 3.2, Appendices A--B)**: unconditional modified-energy
  dissipation (Theorem 3.8), auxiliary-variable upper bounds (Corollary 3.9), unconditional
  discrete maximum bound principle (Theorem 3.10), uniform bounds on $s^n$, $\widetilde{s}^{n+1}$,
  $\widetilde{s}^{n+1/2}$, and $g$ (Corollary 3.11), second-order truncation error bounds
  (Lemma 3.12 / Appendix A), predictor error estimate (Lemma 3.13 / Appendix B), and optimal
  $O(\tau^2)$ temporal convergence (Theorem 3.14).
- **Section 4 models & non-vacuity**: double-well and Flory--Huggins potentials/reactions
  (Eqs. (4.1)--(4.2)) and joint non-vacuity witnesses on a nonconstant `ZMod 4 × ZMod 4`
  double-well semidiscrete solution.

Prose remarks without formal proofs (the integral construction in Remark 3.1, the Dirichlet
boundary-condition discussion in Remark 3.4) and Section 4 numerical experiments (empirical plots
and convergence tables) are not formalized. All theorems are proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) with no additional axioms or `sorry`s.

## Section-to-Module Map

| Paper section / result | Lean module (`Papers.arxiv_2203_04532.*`) | Key declarations |
|---|---|---|
| Sec. 2: Spatial discretization, Fourier spectrum, Lemma 2.3, semidiscrete MBP & energy | `SpatialDiscretization` | `discreteLaplacian`, `spectrum_discreteLaplacian_eq`, `linfty_opNorm_exp_laplacian_sub_le`, `hasDerivAt_discEnergy_of_semidiscrete`, `discLinfNorm_le_of_isSemidiscreteSolutionOn` |
| Lemmas 2.1, 2.2, 3.4 & matrix-function spectral estimates | `Preliminaries` | `abs_add_mul_le_of_deriv_le`, `diagMatFun_conj`, `spectrum_diagMatFun`, `expfuns_inequalities`, `dotProduct_energyDissipOp_nonpos` |
| Sec. 3: GSAV framework, Remark 3.1 $\sigma$ examples, modified energy, $L_\kappa$, $N_\kappa$ | `SchemeCore` | `IsGSAVSigma`, `isGSAVSigma_exp_mul`, `isGSAVSigma_pi_div_two_add_arctan`, `isGSAVSigma_one_add_tanh`, `gsavFactor`, `modifiedEnergy`, `isSemidiscreteGSAVSolutionOn_iff_semidiscrete` |
| Sec. 4: Double-well & Flory--Huggins potentials and reactions | `Models` | `doubleWellPotential`, `doubleWellReaction`, `floryHugginsPotential`, `floryHugginsReaction`, `c0NormOn_deriv_doubleWellReaction_le` |
| Thms. 3.1, 3.3, 3.8, 3.10; Cors. 3.2, 3.5, 3.9, 3.11; Remark 3.3 | `Schemes` | `gsavEI1_energy_dissipation`, `gsavEI1_mbp`, `gsavEI1_g_bounds`, `gsav1Stab_energy_dissipation`, `gsav1Stab_mbp`, `exists_counterexample_literal_GSAV1_sign`, `gsavEI2_energy_dissipation`, `gsavEI2_mbp`, `gsavEI2_g_bounds` |
| Discrete Gronwall, Duhamel, one-step error & quadrature helpers | `ErrorAnalysisHelpers` | `discrete_gronwall_implicit_zero`, `exists_sav_nonlinear_lipschitz`, `duhamel_step_of_hasDerivAt_Icc`, `oneStep_u_error_energy_le`, `oneStep_s_error_sq_sub_sq_le`, `exists_midpoint_quadrature_bounds` |
| Lemma 3.6, Thm. 3.7 (GSAV-EI1 error), Lemma 3.13 / App. B (predictor bound) | `ErrorAnalysisEI1` | `gsavEI1_nonlinear_lipschitz`, `gsavEI1_trunc_error_bounds`, `gsavEI1_error_estimate`, `gsavEI2_pred_error_sq_le` |
| Lemma 3.12 / App. A (GSAV-EI2 truncation bounds) | `ErrorAnalysisEI2` | `gsavEI2TruncU`, `gsavEI2TruncUAt`, `gsavEI2TruncS`, `gsavEI2_truncation_bounds`, `gsavEI2_truncation_bounds_at` |
| Thm. 3.14 (GSAV-EI2 error) & joint non-vacuity witness | `ErrorAnalysisEI2Conv` | `gsavEI2_error_estimate`, `gsavEI2_error_estimate_of_le_floor`, `doubleWell_error_analysis_witness` |

## Formalization Notes

### 1. Sign of the stabilization term in Remark 3.3, Eq. (3.9)

- **Source location**: `GSAV-EI_f.tex` (`arXiv:2203.04532`),
  Remark 3.3, Eq. (3.9), lines 706--717.
- **Note**: Applying the first-order approximation $e^{-\tau L_\kappa^n} \approx (I + \tau L_\kappa^n)^{-1}$
  to Eq. (3.5a) gives the implicit linear system
  $(I + \tau L_\kappa^n) u^{n+1} = u^n + \tau N_\kappa^n(u^n, s^n)$ with
  $L_\kappa^n = \kappa g(u^n, s^n) I - \varepsilon^2 \Delta_h$ and
  $N_\kappa^n(u^n, s^n) = g(u^n, s^n) f(u^n) + \kappa g(u^n, s^n) u^n$, which rearranges to
  $$\frac{u^{n+1} - u^n}{\tau} = \varepsilon^2 \Delta_h u^{n+1} + g(u^n, s^n) f(u^n) - \kappa g(u^n, s^n)(u^{n+1} - u^n),$$
  with a **minus** sign on the stabilization term. Eq. (3.9) in Remark 3.3 prints
  $+\kappa g(u^n, s^n)(u^{n+1} - u^n)$ instead. With the printed plus sign, the implicit linear
  system is
  $(I - \tau \kappa g(u^n, s^n) I - \tau \varepsilon^2 \Delta_h) u^{n+1} = u^n + \tau g(u^n, s^n)(f(u^n) - \kappa u^n)$,
  which fails to be unconditionally solvable when $\tau \kappa g(u^n, s^n) = 1$ and violates both
  the maximum bound principle and modified-energy dissipation when $\tau \kappa g(u^n, s^n) > 1$.
- **Lean counterexample**: `Papers.arxiv_2203_04532.exists_counterexample_literal_GSAV1_sign` in
  `Papers/arxiv_2203_04532/Schemes.lean` constructs an explicit counterexample on the double-well
  model ($f(u) = u - u^3$, $\beta = 1$, $\kappa = 2$, $M = 2$, $h = 1/2$, $\varepsilon = 1/100$,
  admissible constant choice $\sigma(x) \equiv 1$ from Remark 3.1, constant initial state
  $u^0 \equiv 1/2$ with $\|u^0\|_\infty = 1/2 \le 1$, and $g(u^0, s^0) = 1$) proving both:
  1. at $\tau = 1/2$, no grid function $u^1$ satisfies the literal Eq. (3.9);
  2. at $\tau = 11/20$, the explicit solution $u^1 \equiv -25/16$ solves the literal Eq. (3.9)
     together with Eq. (3.5b) yet violates both the maximum bound principle
     ($\|u^1\|_\infty = 25/16 > 1$) and modified-energy dissipation
     ($\mathcal{E}_h(u^1, s^1) > \mathcal{E}_h(u^0, s^0)$).
- **Corrected formalization**: The sign-corrected stabilized scheme $(I + \tau L_\kappa^n) u^{n+1} =
  u^n + \tau N_\kappa^n(u^n, s^n)$ is formalized in `Papers/arxiv_2203_04532/Schemes.lean` via
  `gsav1StabStep`, `gsav1StabIter`, `gsav1StabStep_unique_sol`, `gsav1StabStep_diff_quotient`,
  `gsav1Stab_energy_dissipation`, and `gsav1Stab_mbp`, establishing unique solvability, unconditional
  modified-energy dissipation, and the unconditional discrete maximum bound principle as stated in
  Remark 3.3.

### 2. Index upper bound in Lemma 3.13, Eq. (3.37)

- **Source location**: `GSAV-EI_f.tex` (`arXiv:2203.04532`), Lemma 3.13, Eq. (3.37).
- **Note**: Eq. (3.37) states the one-step predictor error bound for
  $\widetilde{e}_u^{n+1} = \widetilde{u}^{n+1} - u_{h,e}(t_{n+1})$ and
  $\widetilde{e}_s^{n+1} = \widetilde{s}^{n+1} - s_{h,e}(t_{n+1})$ over
  $0 \le n \le \lfloor T / \tau \rfloor$. At the upper endpoint $n = \lfloor T / \tau \rfloor$,
  this evaluates the exact solution $u_{h,e}$ at $t_{n+1} = (\lfloor T / \tau \rfloor + 1)\tau > T$,
  outside the interval $[0, T]$ on which $u_{h,e}$ is assumed to exist, whereas Corollary 3.11
  and the proof of Theorem 3.14 only require the bound for $0 \le n \le \lfloor T / \tau \rfloor - 1$
  (i.e., $n + 1 \le \lfloor T / \tau \rfloor$).
- **Formalization**: `Papers.arxiv_2203_04532.gsavEI2_pred_error_sq_le` and
  `Papers.arxiv_2203_04532.gsavEI2_pred_error_sq_le_of_le_floor` in
  `Papers/arxiv_2203_04532/ErrorAnalysisEI1.lean` state the bound for $t_{n+1} \le T$
  (equivalently $n + 1 \le \lfloor T / \tau \rfloor$), matching the range used in Corollary 3.11
  and Theorem 3.14.

## Source & Attribution

- **Title**: *Generalized SAV-Exponential Integrator Schemes for Allen--Cahn Type Gradient Flows*
- **Author(s)**: Lili Ju, Xiao Li, Zhonghua Qiao
- **Copyright**: Copyright © 2022 Lili Ju, Xiao Li, Zhonghua Qiao (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2203.04532 (`arXiv:2203.04532`); DOI: https://doi.org/10.1137/21m1446496; SIAM Journal on Numerical Analysis
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` form an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
