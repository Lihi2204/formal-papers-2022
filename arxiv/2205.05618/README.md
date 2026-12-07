# A Mathematical Modeling Study of COVID-19 With Reference to Immigration from Urban to Rural Population

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of D. K. K. Vamsi, C. Bishal Chhetri, D. Bhanu Prakash, Seshasainath Ch.,
and D. Surabhi Pandey, *A Mathematical Modeling Study of COVID-19 With Reference to Immigration
from Urban to Rural Population* (`arXiv:2205.05618`).

All mathematical statements across the compiled paper (`Main.tex`, covering Chapters 2–5 and the
quantitative claims in Chapter 6) are proved under **standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`) with zero `sorry` declarations and zero custom or megatheorem
axioms. Where the compiled LaTeX source (`arXiv:2205.05618`) contains typographical, algebraic,
matrix-entry, or numerical discrepancies (including the printed expression for $\mathcal{R}_0$ in
Chapter 3, the printed degree-3 polynomial and coordinate formulas for $E_1$, Table 4.2/4.3
numerical values, the sensitivity classification of $\beta$, and the pooled $\mathcal{R}_E$
denominator and Recommendations 1–2 in Chapter 5), the formalization commits both explicit
counterexample witnesses and the sharp repaired definitions and theorems (see `## Formalization
Notes` below; `Downstream results not formalized: None.`).

## Source & Attribution

- **Title**: *A Mathematical Modeling Study of COVID-19 With Reference to Immigration from Urban to Rural Population*
- **Author(s)**: D. K. K. Vamsi, C. Bishal Chhetri, D. Bhanu Prakash, Seshasainath Ch., D. Surabhi Pandey
- **Copyright**: Copyright © 2022 D. K. K. Vamsi, C. Bishal Chhetri, D. Bhanu Prakash, Seshasainath Ch., D. Surabhi Pandey (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2205.05618 (`arXiv:2205.05618v1`); arXiv math.DS
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Architecture

| Module | Scope |
| :--- | :--- |
| `Papers/arxiv_2205_05618/Model.lean` | Nine-compartment state space, parameter space, fixed-`N` and variable-`N` SEIR vector fields, positivity, total-population bounds, compact feasible simplex (Ch. 2, Secs. 2.1–2.2) |
| `Papers/arxiv_2205_05618/WellPosedness.lean` | Exact `9 × 9` Jacobians, Fréchet differentiability, local Lipschitz regularity, Theorem 2.3.1 local and global existence/uniqueness on `[0, ∞)` (Ch. 2, Sec. 2.3) |
| `Papers/arxiv_2205_05618/ReproductionNumber.lean` | Disease-free equilibrium `dfe`, `4 × 4` and `2 × 2` next-generation matrices, urban/rural reproduction numbers `R0u`, `R0r`, and spectral radius `R0 = max R0u R0r` (Ch. 3, Secs. 3.1–3.2) |
| `Papers/arxiv_2205_05618/Equilibria.lean` | Descartes' rule of signs (`Polynomial.signVariations`) for `endemicIrPolyFixedN`, fixed-`N` and variable-`N` endemic and rural-only equilibria, and complete equilibrium classifications (Ch. 3, Sec. 3.1) |
| `Papers/arxiv_2205_05618/DFEStability.lean` | `9 × 9` characteristic polynomial at `dfe`, Hurwitz characterization `IsHurwitzStable ↔ R0 < 1`, local exponential stability, instability when `R0 > 1`, and global asymptotic stability (Ch. 4, Secs. 4.1–4.2) |
| `Papers/arxiv_2205_05618/CoupledBlockHurwitz.lean` | Unconditional Hurwitz root criterion (`coupledFivePoly_roots_re_neg`) for the coupled `5 × 5` variable-population urban/quarantine endemic characteristic polynomial without decoupling assumptions (Ch. 4, Sec. 4.3) |
| `Papers/arxiv_2205_05618/EndemicStability.lean` | Cubic Routh–Hurwitz stability of the `3 × 3` urban/rural endemic blocks, `9 × 9` Jacobian factorizations (`4 × 4` block-triangular + `5 × 5` coupled), and unconditional nonlinear local exponential stability of fixed-`N` and variable-`N` infected equilibria (Ch. 4, Sec. 4.3) |
| `Papers/arxiv_2205_05618/Sensitivity.lean` | Exact derivatives and normalized forward sensitivity indices (`sensitivityIndex`) of `R0u` and `R0r` across `b₁, β, k, γ, m, d₁, μc`, uniform bounds across `p ∈ [0, 1]`, Section 4.4 infected-trajectory mean/MSE analysis (`totalInfected`, `trajectoryMean`, `trajectoryMSE`), and parameter thresholds for `R0 < 1` (Ch. 4, Sec. 4.4; Ch. 6) |
| `Papers/arxiv_2205_05618/Interventions.lean` | Controlled SEIR vector field under six-parameter vaccination/antiviral/immunotherapy profiles, `controlledR0` and `effectiveR0Pooled`, Table 5.1–5.2 comparative effectiveness, and optimal-control dominance (Ch. 5) |

## Paper-to-Lean Correspondence

All declarations below reside in namespace `Papers.arxiv_2205_05618`.

### Chapter 1 — Introduction (`Chapters/chapter01.tex`)

- Epidemiology background and literature survey (prose only; no mathematical definitions or theorems).

### Chapter 2 — Mathematical Model Formulation (`Chapters/chapter02.tex`)

| Paper Item | Source Location | Lean Declarations |
| :--- | :--- | :--- |
| Nine compartments `(Su, Eu, Iu, Ru, Qr, Sr, Er, Ir, Rr)` & Table 2.1 parameters | `chapter02.tex:5–78` | `Compartment`, `Params`, `Params.IsBiological`, `Params.IsPos`, `totalPop`, `mkState` |
| Governing 9-ODE system, Eqs. (2.1.1)–(2.1.9) | `chapter02.tex:15–25` | `seirFieldFixedN`, `seirField`, `IsSEIRSolOn`, `IsGlobalSEIRSol`, `erratum_sec2equ8_lhs_discrepancy` |
| Section 2.2 Positivity of solutions | `chapter02.tex:84–105` | `seirField_inward`, `seirSolOn_mem_nonnegOrthant`, `globalSEIRSol_mem_nonnegOrthant`, `seirSolOn_pos`, `globalSEIRSol_pos` |
| Section 2.2 Boundedness & feasible region `Ω` | `chapter02.tex:108–131` | `Params.minDeathRate`, `hasDerivWithinAt_totalPop_seirSolOn`, `totalPop_seirSolOn_le`, `totalPop_globalSEIRSol_le`, `limsup_totalPop_le_globalSEIRSol`, `feasibleRegion`, `posFeasibleRegion`, `isCompact_feasibleRegion`, `seirSolOn_mem_feasibleRegion`, `globalSEIRSol_mem_posFeasibleRegion` |
| Section 2.3 Partial derivatives & `9 × 9` Jacobian | `chapter02.tex:136–296` | `seirJacobianFixedN`, `seirJacobian`, `hasFDerivAt_seirFieldFixedN`, `hasFDerivAt_seirField`, `locallyLipschitzOn_seirField`, `erratum_sec2_jacobian_discrepancies` |
| **Theorem 2.3.1** (Existence & uniqueness on `[0, t₀]` and `[0, ∞)`) | `chapter02.tex:146–157` | `existsUnique_seirSolOn`, `existsUnique_globalSEIRSol`, `existsUnique_globalSEIRSol_in_posFeasibleRegion`, `existsUnique_globalSEIRSol_pos` |

### Chapter 3 — Equilibrium Points and Basic Reproduction Number (`Chapters/chapter03.tex`)

| Paper Item | Source Location | Lean Declarations |
| :--- | :--- | :--- |
| Disease-free equilibrium `E₀` & DFE uniqueness when `Iu = Ir = 0` | `chapter03.tex:13–21` | `dfe`, `totalPop_dfe`, `dfe_mem_posFeasibleRegion`, `seirFieldFixedN_dfe`, `seirField_dfe`, `eq_dfe_of_infected_zero`, `erratum_chapter03_dfe_discrepancy` |
| Endemic equilibrium `E₁`, quadratic for `Ir*`, and Descartes' rule of signs | `chapter03.tex:21–48` | `fixedNUrbanEndemicSu`, `fixedNUrbanEndemicIu`, `fixedNUrbanEndemicEu`, `endemicIrPolyFixedN`, `fixedNUrbanEndemicIr`, `fixedNUrbanEndemic`, `fixedNRuralEndemic`, `fixedNUrbanEndemicIr_root`, `seirFieldFixedN_fixedNUrbanEndemic`, `endemicIrPolyFixedN_signVariations`, `endemicIrPolyFixedN_pos_roots_le_one`, `fixedN_equilibria_classification`, `endemicPop`, `endemicEquilibrium`, `ruralEndemicEquilibrium`, `seirField_endemicEquilibrium`, `seirField_ruralEndemicEquilibrium`, `seirField_equilibria_classification`, `erratum_chapter03_endemic_discrepancies` |
| Section 3.2 Next-generation matrices `T`, `Σ`, `-T Σ⁻¹`, `K_S` & eigenvalues `R0u`, `R0r`, `R0` | `chapter03.tex:52–131` | `dfePropUrban`, `dfePropRural`, `infectedJacobianAtDFE`, `ngmTransmission`, `ngmTransition`, `ngmTransitionInv`, `ngmFull`, `ngmSmall`, `R0u`, `R0r`, `R0`, `infectedJacobianAtDFE_eq_transmission_add_transition`, `ngmTransition_mul_inv`, `ngmSmall_eq`, `charpoly_ngmSmall`, `charpoly_ngmFull`, `ngmSmall_eigenvalues`, `ngmFull_eigenvalues`, `erratum_chapter03_ngm_discrepancies`, `erratum_chapter03_R0_not_dominant` |

### Chapter 4 — Stability and Sensitivity Analysis (`Chapters/chapter04.tex`)

| Paper Item | Source Location | Lean Declarations |
| :--- | :--- | :--- |
| Section 4.1 Baseline Indian parameter calibration (Table 4.1) | `chapter04.tex:8–41` | `paperParams`, `paperParams_isPos`, `paperBaselineParams`, `paperBaselineInitialState` |
| Section 4.2 Local & global stability of `E₀` when `R₀ < 1` (Table 4.2) | `chapter04.tex:47–126` | `dfeUrbanInfectedBlock`, `dfeRuralInfectedBlock`, `charpoly_seirJacobian_dfe`, `isHurwitzStable_seirJacobian_dfe_iff`, `exists_pos_eigenvalue_seirJacobian_dfe_of_R0_gt_one`, `dfe_localExpStable`, `dfe_localExpStable_globalSEIRSol`, `dfe_nonlinear_unstable_of_R0_gt_one`, `dfe_globalAttractor_of_R0_lt_one`, `dfe_globalAttractor_of_beta_k_lt`, `paperParams_dfe_globalAttractor`, `sec421_baseline_converges_to_dfe`, `sec422_trajectories_converge_to_dfe`, `erratum_sec42_dfe_discrepancies` |
| Section 4.3 Local stability of infected equilibrium `E₁` when `R₀ > 1` (Table 4.3) | `chapter04.tex:130–247` | `endemicUrbanBlockAt`, `endemicRuralBlockAt`, `endemicCoupledBlock5`, `coupledFivePoly_roots_re_neg`, `isHurwitzStable_endemicUrbanBlock`, `isHurwitzStable_endemicRuralBlock_fixedNUrban`, `isHurwitzStable_endemicRuralBlock_ruralEndemic`, `isHurwitzStable_endemicCoupledBlock5`, `charpoly_seirJacobianFixedN`, `isHurwitzStable_seirJacobianFixedN_fixedNUrbanEndemic`, `fixedNUrbanEndemic_localExpStable`, `charpoly_seirJacobian_ruralEndemicEquilibrium`, `isHurwitzStable_seirJacobian_ruralEndemicEquilibrium_iff`, `ruralEndemicEquilibrium_localExpStable_globalSEIRSol`, `charpoly_seirJacobian_endemicEquilibrium`, `charpoly_seirJacobian_endemicEquilibrium_general`, `isHurwitzStable_seirJacobian_endemicEquilibrium`, `endemicEquilibrium_localExpStable_globalSEIRSol`, `exists_endemicEquilibrium_localExpStable_witness`, `exists_nondecoupled_endemicEquilibrium_localExpStable_witness`, `sec43InitialStates`, `sec43PrintedE1`, `erratum_sec43_table43_and_E1_discrepancies` |
| Section 4.4 Normalized sensitivity indices, trajectory mean/MSE, & parameter thresholds (Tables 4.4–4.5) | `chapter04.tex:291–649` | `sensitivityIndex`, `hasDerivAt_R0uWithb₁`, `hasDerivAt_R0rWithb₁`, `hasDerivAt_R0uWithβ`, `hasDerivAt_R0rWithβ`, `hasDerivAt_R0uWithk`, `hasDerivAt_R0uWithγ`, `hasDerivAt_R0rWithk_and_γ`, `sensitivityIndex_R0rWithk`, `sensitivityIndex_R0rWithγ`, `hasDerivAt_R0uWithd₁`, `sensitivityIndex_R0uWithd₁`, `hasDerivAt_R0rWithd₁`, `hasDerivAt_R0uWithm`, `sensitivityIndex_R0uWithm`, `hasDerivAt_R0rWithm`, `hasDerivAt_R0uWithμc`, `sensitivityIndex_R0uWithμc`, `hasDerivAt_R0rWithμc`, `betaThresholdUrban`, `betaThresholdRural`, `betaThreshold`, `R0u_threshold_iff_beta`, `R0_threshold_iff_beta`, `R0u_threshold_iff_k_μc`, `totalInfected`, `trajectoryMean`, `trajectoryMSE`, `trajectoryMSE_two`, `tendsto_trajectoryMean_and_mse_zero_of_tendsto_dfe`, `tendsto_trajectoryMean_and_mse_zero_of_beta_k_lt`, `paperParams_table44_beta_k_lt`, `R0u_paperParams_beta_one_tenth_gt_one`, `erratum_chapter04_sensitivity_discrepancies`, `erratum_chapter04_trajectory_mse_discrepancies` |

### Chapter 5 — Comparative Effectiveness Study (`Chapters/chapter05.tex`)

| Paper Item | Source Location | Lean Declarations |
| :--- | :--- | :--- |
| Controlled 9-ODE system with vaccination `(ε₁₁, ε₁₂)`, antiviral `(ε₂₁, ε₂₂)`, and immunotherapy `(ε₃₁, ε₃₂)` | `chapter05.tex:5–25` | `InterventionControls`, `InterventionControls.IsAdmissible`, `InterventionControls.IsEfficacyBounded`, `controlledSEIRField`, `controlledSEIRField_zero`, `sum_controlledSEIRField`, `controlledSEIRField_inward` |
| Effective reproduction number `ℛ_E` & percentage reduction | `chapter05.tex:27–55` | `controlledR0u`, `controlledR0r`, `controlledR0`, `effectiveR0Pooled`, `effectiveR0PaperPrinted`, `percentReductionR0`, `controlledR0_antitone_of_dominates`, `effectiveR0Pooled_antitone_of_dominates`, `effectiveR0Pooled_strict_antitone` |
| Tables 5.1–5.2 (17 intervention combinations) & Section 5.1 recommendations | `chapter05.tex:58–160` | `table51Controls`, `table51Controls_isEfficacyBounded`, `table51_row17_dominates_all`, `maxNine_strictly_beats_table51_row17`, `erratum_chapter05_discrepancies` |

### Chapter 6 — Discussion and Conclusions (`Appendices/Discussion and Conclusions/discuission.tex`)

- Qualitative public-health summary of Chapters 2–5; its quantitative claims on parameter
  sensitivity and combined intervention efficacy are formalized in `Sensitivity.lean`
  (`hasDerivAt_R0uWithβ`, `hasDerivAt_R0uWithk`, `hasDerivAt_R0uWithγ`,
  `erratum_chapter04_sensitivity_discrepancies`, `erratum_chapter04_trajectory_mse_discrepancies`)
  and `Interventions.lean` (`table51_row17_dominates_all`, `maxNine_strictly_beats_table51_row17`,
  `erratum_chapter05_discrepancies`).
- Numerical trajectory, sensitivity, and 2D heat-plot figures in Chapter 4 (Figures 4.1–4.16;
  Chapter 5 contains Tables 5.1–5.2 and no figures) are covered analytically via convergence
  theorems (`sec421_baseline_converges_to_dfe`, `sec422_trajectories_converge_to_dfe`,
  `tendsto_trajectoryMean_and_mse_zero_of_beta_k_lt`, `paperParams_table44_beta_k_lt`), exact
  monotonicity/elasticity theorems, and parameter threshold equivalences
  (`R0_threshold_iff_beta`, `R0u_threshold_iff_k_μc`).

## Formalization Notes

1. **Fixed-`N` vs. variable-`N` formulations**: Sections 2.3 and 3.1 of the paper differentiate
   and solve the compartment equations while treating total population `N` as constant, whereas
   Section 2.2 (`Chapters/chapter02.tex:115–131`) evolves `N(t) = ∑_c x_c(t)` dynamically. Both
   `seirFieldFixedN params N` and `seirField params` (together with their Jacobians, equilibria,
   and local stability theorems) are formalized explicitly so that both conventions are covered
   without ambiguity.
2. **Total-population dissipation rate**: In Section 2.2 (`Chapters/chapter02.tex:115–131`),
   summing Eqs. (2.1.1)–(2.1.9) yields `dN/dt = b₁ - μc (N - Qr) - d₁ Qr` (`sum_seirField`).
   Defining the effective minimum per-capita removal rate `μ := Params.minDeathRate = min μc d₁`
   gives the exact differential inequality `dN/dt ≤ b₁ - μ N` and forward-invariant simplex
   `feasibleRegion params` across all nonnegative states, specializing to `μ = μc` whenever
   `μc ≤ d₁` (including the paper's baseline `μc = 0.0062 < 0.013 = d₁`).
3. **Analytical stability regimes beyond numerical simulations**: Chapter 4 (`Chapters/chapter04.tex:49, 102, 132`)
   only demonstrates stability numerically on Table 4.2/4.3. In addition to formalizing those
   numerical initial-value runs, the Lean development proves general analytical stability theorems:
   - `dfe_globalAttractor_of_R0_lt_one` establishes global convergence to `dfe`
     **unconditionally** for every `params.IsPos` with `R0 params < 1` (covering both `μc ≤ d₁`
     such as Table 4.2 and `d₁ < μc` such as Table 4.5's `μc ∈ [0.1, 1]` regime in Fig. 4.16),
     alongside `dfe_globalAttractor_of_beta_k_lt` and `paperParams_dfe_globalAttractor`.
   - `fixedNUrbanEndemic_localExpStable` (fixed-`N`),
     `ruralEndemicEquilibrium_localExpStable_globalSEIRSol` (variable-`N`, `Iu = 0, Ir > 0`), and
     the variable-`N` urban-active theorems `isHurwitzStable_seirJacobian_endemicEquilibrium` and
     `endemicEquilibrium_localExpStable_globalSEIRSol` all hold unconditionally for every
     `params.IsPos` with `1 < R0u params` (using `charpoly_seirJacobian_endemicEquilibrium_general`
     and `coupledFivePoly_roots_re_neg`, without requiring `(d₁ - μc) * (p * m) = 0`; the
     5-factor formula `charpoly_seirJacobian_endemicEquilibrium` is also kept for the decoupled case).
     In addition, `exists_nondecoupled_endemicEquilibrium_localExpStable_witness` exhibits an
     explicit coupled non-decoupled parameter regime (`params.d₁ ≠ params.μc`, `0 < params.p < 1`,
     `0 < params.m`) with `1 < R0u`, `Iu > 0`, `Ir > 0`, Hurwitz-stable variable-`N` Jacobian, and
     nonlinear local exponential stability of `endemicEquilibrium params` for `IsGlobalSEIRSol params`.
4. **Source scope**: Only files input by `Main.tex` (`Abstract.tex`, `Chapters/chapter01.tex`
   through `Chapters/chapter05.tex`, and `Appendices/Discussion and Conclusions/discuission.tex`)
   belong to the compiled paper.
5. **Verified formula, matrix, and numerical discrepancies in `arXiv:2205.05618` (repairs & counterexample witnesses)**:
   - **Eq. (2.1.8) LHS (`Chapters/chapter02.tex:23`)**: Prints `\frac{dI_u}{dt}`
     instead of `\frac{dI_r}{dt}` (witnessed by `Papers.arxiv_2205_05618.erratum_sec2equ8_lhs_discrepancy`;
     repaired in `seirField` and `seirFieldFixedN`).
   - **Section 2.3 partial derivatives (`Chapters/chapter02.tex:179–265`)**: Several printed partials
     omit linear loss terms, swap variables, or flip signs (`\partial f_1/\partial S_u` at `:179`,
     `\partial f_2/\partial S_u` at `:192`, `\partial f_5/\partial I_u` at `:233`,
     `\partial f_6/\partial I_u` at `:246`, `|\partial f_6/\partial I_r| = -\beta s_r/N` at `:251`,
     and `\partial f_7/\partial S_r, \partial f_7/\partial I_r` at `:262, :264`). Witnessed by
     `Papers.arxiv_2205_05618.erratum_sec2_jacobian_discrepancies` and
     `erratum_sec2_jacobian_discrepancies_baseline`; repaired in `seirJacobianFixedN`,
     `seirJacobian`, `hasFDerivAt_seirFieldFixedN`, `hasFDerivAt_seirField`, and
     `existsUnique_globalSEIRSol`.
   - **Disease-free equilibrium `E₀` (`Chapters/chapter03.tex:17–20`)**: Printed as a 10-tuple
     placing `S_r^*` and `Q_r^*` into slots 2–3 (`Eu, Iu`) and writing `\mu + m_c` in slot 1.
     Witnessed by `Papers.arxiv_2205_05618.erratum_chapter03_dfe_discrepancy`; repaired in `dfe`
     and `eq_dfe_of_infected_zero`.
   - **Endemic equilibrium `E₁` & degree of `I_{r1}^*` polynomial (`Chapters/chapter03.tex:28–40`)**:
     Printed `I_{u1}^*` (`:30`) has `+` instead of `-`, an extra `N`, and omits
     `(\gamma + \mu_c)(k + m + \mu_c)` in the denominator; `S_{r1}^*` (`:33`) prints `-\mu_c`
     instead of `+\mu_c`; `R_{r1}^*` (`:38`) is inverted; and the printed cubic (`:36–37`) does
     not vanish at the true equilibrium whereas the exact fixed-`N` equation for `I_{r1}^*` is the
     quadratic `endemicIrPolyFixedN` (at most 1 positive root). Witnessed by
     `Papers.arxiv_2205_05618.erratum_chapter03_endemic_discrepancies` and
     `paperPrintedCubicPoly_pos_roots_le_two`; repaired in `fixedNUrbanEndemic`, `endemicEquilibrium`,
     `ruralEndemicEquilibrium`, and `seirField_equilibria_classification`.
   - **Next-generation matrices `\Sigma`, `\Sigma^{-1}`, `K_S` (`Chapters/chapter03.tex:92, 103, 105, 122–123`)**:
     `\Sigma_{2,2}` prints `-(k + m + \mu_c)` instead of `-(k + \mu_c)`; two first-column entries
     of `\Sigma^{-1}` omit `m` or flip sign; and `(K_S)_{2,1}` is printed as `0` despite positive
     urban-to-rural coupling when `(1-p)m > 0`. Witnessed by
     `Papers.arxiv_2205_05618.erratum_chapter03_ngm_discrepancies`; repaired in `ngmTransition`,
     `ngmTransitionInv`, and `ngmSmall`.
   - **Dominant eigenvalue `R₀ = max(R_{0,u}, R_{0,r})` (`Chapters/chapter03.tex:128–131`)**:
     `Chapters/chapter03.tex:131` sets `R_0 = R_{0,u}` unconditionally, whereas `R_{0,u} < 1 < R_{0,r}`
     can occur (with `dfe` unstable). Witnessed by
     `Papers.arxiv_2205_05618.erratum_chapter03_R0_not_dominant`; repaired by `R0 = max R0u R0r`
     and `isHurwitzStable_seirJacobian_dfe_iff`.
   - **Section 4.2 numerical `R₀`, `E₀`, and caption (`Chapters/chapter04.tex:49, 122`)**: Table 4.2
     (`paperParams p`) gives `R0 < 0.01 ≠ 0.15` and `S_u^* > 54,800 ≠ 487.05` (while setting
     `\mu_c = 0.62` gives `R0 < 0.001 ≠ 0.15` and `S_u^* ≈ 564.35 ≠ 487.05`), and `:122` prints `E_1`
     instead of `E_0` for `R_0 < 1`. Witnessed by
     `Papers.arxiv_2205_05618.erratum_sec42_dfe_discrepancies`; repaired in
     `paperParams_dfe_globalAttractor` and `sec422_trajectories_converge_to_dfe`.
   - **Section 4.3 Table 4.3 & printed `E₁` (`Chapters/chapter04.tex:135–167, 175–240`)**: Table 4.3
     repeats Table 4.2 (`R_0 < 0.01 < 1`), so all four initial states converge to `E_0`, and the
     printed vector `sec43PrintedE1` (`:167`) violates `k E_u = (\gamma + \mu_c) I_u` and
     `\gamma I_u = \mu_c R_u` for any parameter set sharing Table 4.3's `(\gamma, \mu_c, k)`.
     Witnessed by `Papers.arxiv_2205_05618.erratum_sec43_table43_and_E1_discrepancies`.
   - **Sensitivity classification of `\beta`, trajectory-MSE protocol, and endemic existence (`Chapters/chapter04.tex:292–620`; `Appendices/Discussion and Conclusions/discuission.tex:13`)**:
     Across all `params.IsPos`, `\beta` has normalized forward sensitivity index `+1`, strictly
     exceeding `|\Upsilon_k^{R_{0,u}}| < 1` and `|\Upsilon_\gamma^{R_{0,u}}| < 1`; moreover
     `R_{0,u} < 1 < R_{0,r} = R_0` admits `ruralEndemicEquilibrium` (`I_u = 0`) rather than `E_1`
     (`I_u > 0`) (witnessed by `Papers.arxiv_2205_05618.erratum_chapter04_sensitivity_discrepancies`).
     Under Section 4.4's numerical infected-trajectory mean/MSE protocol (`chapter04.tex:297`),
     for all `p ∈ [0, 1]` and all Table 4.4 parameter sweeps around `paperParams p` except
     `\beta` Interval II (`[0.00028, 0.1]`)—including Fig. 4.11's plotted `[0.0001, 0.0005]` and
     `[0.0005, 0.001]` and Table 4.4's `\mu_c ∈ [0.1, 1]` (matching `chapter04.tex:355` vs
     Table 4.5 / `discuission.tex:13`)—every finite sample grid satisfies `trajectoryMSE → 0`
     (`tendsto_trajectoryMean_and_mse_zero_of_beta_k_lt`, `paperParams_table44_beta_k_lt`);
     however, at `\beta = 0.1` (upper endpoint of Table 4.4 Interval II and Table 4.5
     `[0.0028, 0.1]`), `1 < R0u` and endpoint ensembles from `endemicEquilibrium` satisfy
     `trajectoryMSE → (totalInfected x₀)^2 / 4 > 0`, refuting Table 4.5's classification of
     `\beta` as insensitive, alongside the interval-endpoint mismatches across Table 4.4,
     Table 4.5, and Figs. 4.9–4.13 (witnessed by
     `Papers.arxiv_2205_05618.erratum_chapter04_trajectory_mse_discrepancies`).
   - **Effective reproduction number `\mathcal{R}_E`, Table 5.1 Row 7, Table 5.2, and Chapter 5 recommendations (`Chapters/chapter05.tex:32, 76, 114–136, 155–157`)**:
     Table 5.1 Row 7 (`Chapters/chapter05.tex:76`) prints `06.`, formalized as `0.6` (`3 / 5`) in
     `table51Controls 6`; `\mathcal{R}_E` (`:32`) includes an uncancelled factor `N(m + \mu_c)`; at
     `paperBaselineParams`, Table 5.2 Row 2 achieves `> 60%` reduction (not `4.00%`), Row 5
     achieves `> 85%` reduction (not `15.35%`) and strictly outperforms Rows 10–12 (vs printed
     ranks `CE = 8` for Row 5 and `CE = 10, 11, 12` for Rows 10–12, alongside duplicate `CE = 4` on
     Rows 4 and 6 and Row 4 strictly beating Row 7 vs `CE = 4` and `CE = 6`); and uniform `0.9`
     (`InterventionControls.maxNine`) strictly outperforms Row 17 (`table51Controls 16`, which is the
     strict optimum among the 17 rows of Table 5.1). Witnessed by
     `Papers.arxiv_2205_05618.erratum_chapter05_discrepancies`, `table51_row17_dominates_all`, and
     `maxNine_strictly_beats_table51_row17`.
